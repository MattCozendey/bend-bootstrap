# usage: trusted17.py REPO OLD: writes .cache/merge/trusted-17.txt: for each generated Lean copy that differs from OLD's, the Bend text of main, of OLD and of now, and every word
# that differs between the two Lean copies
import re,subprocess,sys,difflib,os
R,OLD=sys.argv[1:3]; M='@REPO@/.cache/merge'; G='src/Joining/Generated'
sh=lambda *a:subprocess.run(['git','-C',R,*a],capture_output=True).stdout.decode('utf8')
def defs(t):
    out={}
    for d in re.split(r'\n\n(?=def «)',t):
        m=re.match(r'def «(\w+)\.([^»]+)» : (Def|String × Term)',d)
        if m and not re.search(r'\.(prefixes|names)$',m[2]): out[(m[1],m[2])]=d.split('\n\n')[0]
    return out
files=[f for f in os.listdir(f'{R}/{G}') if f.endswith('.lean')]
old,new={}, {}
for f in files:
    old|=defs(sh('show',f'{OLD}:{G}/{f}')); new|=defs(open(f'{R}/{G}/{f}',encoding='utf8').read().replace('\r',''))
dec=lambda n:re.sub(r'__','_',re.sub(r'_2f_','/',re.sub(r'_2e_','.',n)))
def src(rev,f,k):
    t=open(f'{R}/src/{f}.bend',encoding='utf8').read().replace('\r','') if rev is None else sh('show',f'{rev}:src/{f}.bend')
    m=re.search(r'^(?:law|def|type) '+re.escape(k)+r'(?=[(:< ]).*\n(?:(?:[ \t]+.*|\).*|)\n)*',t,re.M); return m[0].rstrip() if m else None
MAIN={'Targets/Wasm/':'Compiler/Wasm/','Targets/Spirv/Model/':'Spirv/','Targets/Wasm/Model/':'Wasm/'}
WHY=eval(open(f'{M}/t4-review/trusted17-why.txt',encoding='utf8').read()) if os.path.exists(f'{M}/t4-review/trusted17-why.txt') else {}
# a copy of a def (~) has a name with one v for each ~ parameter and a number, so a new parameter gives it another name: old and new are one pair
PAIR={k:next((n for n in new if n not in old and n[1].split('.qv')[0]==k[1].split('.qv')[0]),None) for k in old if k not in new}
for a,b in PAIR.items():
    if b: old[b]=old.pop(a)
ch=[(k,old.get(k),new.get(k)) for k in sorted({*old,*new},key=lambda k:k[1]) if old.get(k)!=new.get(k)]
o=[f'{len(ch)} Lean copies in {G} differ from those of {OLD}.\n']
for (v,n),a,b in ch:
    p,_,k=n.partition('_3a_'); f=dec(p) if _ else ''; k=dec(k if _ else n); base=re.sub(r'\.arms$','',re.sub(r'\.qv+[_\d]*$','',k))
    o.append('='*110+f'\n{f}: {k}    ({v})\nWHY: {WHY.get(k,"-")}')
    mf=next((f.replace(x,y,1) for x,y in sorted(MAIN.items(),key=lambda z:-len(z[0])) if f.startswith(x)),f)
    tm,t0,t1=src('44b0df73',mf,base),src(OLD,f,base),src(None,f,base)
    if tm and tm!=t0: o.append(f'MAIN (44b0df73, src/{mf}.bend)\n{tm}')
    if t0==t1: o.append(f'BEND TEXT, the same in both\n{t0}')
    else:
        d=[l for l in difflib.unified_diff((t0 or '').split('\n'),(t1 or '').split('\n'),lineterm='',n=0) if not l.startswith(('---','+++','@@'))]
        o.append(f'OLD ({OLD})\n{t0}\nNEW\n{t1}\nLINES THAT DIFFER (- old, + new)\n'+'\n'.join(d))
    w=lambda t:re.findall(r'"[^"]*"|[\w.«»]+|\S',t or ''); x,y=w(a),w(b); seen={}
    for t,i1,i2,j1,j2 in difflib.SequenceMatcher(None,x,y,False).get_opcodes():
        if t!='equal':
            e=(' '.join(x[i1:i2]),' '.join(y[j1:j2])); seen[e]=seen.get(e,0)+1
    o.append('IN THE LEAN COPY, every difference ('+str(sum(seen.values()))+')\n'+'\n'.join(f'  {c} x  {dec(p) or "(nothing)"}  =>  {dec(q) or "(nothing)"}' for (p,q),c in seen.items()))
o.append('='*110+'\nTHE SETTINGS (t4-review/settings.py): each field of Tune.limits() for WASM and SPIR-V, and the lines of main 44b0df73 with the number\n'+open(f'{M}/t4-review/settings.txt',encoding='utf8').read())
if os.path.exists(f'{M}/t4-review/layout.txt'): o.append('='*110+'\n'+open(f'{M}/t4-review/layout.txt',encoding='utf8').read())
open(f'{M}/trusted-17.txt','w',encoding='utf8',newline='\n').write('\n'.join(o)+'\n'); print(len(ch)); [print(k) for (v,k),*_ in ch]
