# parts.py COUNT PLACE     writes src/part.bend with a share of the imports of src/main.bend, all shares of about equal source
# parts.py --root FILE     writes src/part.bend with this one file
# A law without its proof stops the compiler, so each share also imports the files that prove the laws in it
import re,sys,posixpath as P,os,subprocess
files=[f for f in subprocess.run(['git','ls-files','src'],capture_output=True,text=True).stdout.split('\n') if f.endswith('.bend') and os.path.exists(f) and '/tests/' not in f]
T={f:open(f,encoding='utf8').read() for f in files}; size={f:len(t.encode()) for f,t in T.items()}
al={f:[(P.normpath(P.join(P.dirname(f),m)),a) for m,a in re.findall(r'^import (\.\S+) as (\w+)',t,re.M)] for f,t in T.items()}
laws={f:set(re.findall(r'^law ([\w.~]+)',t,re.M)) for f,t in T.items()}
fill={}
for f,t in T.items():
    names=dict((a,g) for g,a in al[f]); 
    for d in re.findall(r'^def ([\w.]+)',t,re.M):
        a,_,r=d.partition('.')
        if a in names and r in laws.get(names[a],()): fill.setdefault((names[a],r),[]).append(f)
        if d in laws[f]: fill.setdefault((f,d),[]).append(f)
def reach(fs,seen=()):
    seen=set(seen); st=list(fs)
    while st:
        g=st.pop()
        if g in T and g not in seen: seen.add(g); st+=[x for x,_ in al[g]]
    return seen
main=reach(['src/main.bend'])
def close(fs):
    s=reach(fs); extra=[]
    while True:
        miss=[(f,l) for f in s for l in laws[f] if not any(g in s for g in fill.get((f,l),[]))]
        miss=[m for m in miss if fill.get(m)]
        if not miss: return s,extra
        g=min((x for x in fill[miss[0]]),key=lambda x:(x not in main,size[x])); extra.append(g); s=reach([g],s)
w=lambda s: sum(size[f] for f in s)
def write(fs,extra): open('src/part.bend','w',encoding='utf8').write('import Base\n'+''.join(f'import ./{f[4:]} as P{i}\n' for i,f in enumerate(list(fs)+extra)))
if __name__=='__main__':
    if sys.argv[1]=='--root':
        s,x=close([sys.argv[2]]); write([sys.argv[2]],x); print(f'{sys.argv[2]}: {w(s)/1e6:.1f} MB with {len(x)} files for open laws')
    else:
        n,k=int(sys.argv[1]),int(sys.argv[2]); I=[f for f,_ in al['src/main.bend']]; R={f:close([f]) for f in I}
        sh=[(set(),[],[]) for _ in range(n)]
        for f in sorted(I,key=lambda f:-w(R[f][0])):
            i=min(range(n),key=lambda i:(w(sh[i][0]|R[f][0]),i)); sh[i]=(sh[i][0]|R[f][0],sh[i][1]+[f],sh[i][2]+[x for x in R[f][1] if x not in sh[i][2]])
        for i,(s,fs,x) in enumerate(sh): print(f'part {i}: {w(s)/1e6:.1f} MB, {len(fs)} imports, {len(x)} files for open laws')
        write(sh[k][1],sh[k][2]); print('all of main.bend is in some part:', set().union(*[s for s,_,_ in sh])>=main-{'src/main.bend'})
