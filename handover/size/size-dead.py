# size-dead.py BOOK SRC FROZEN OUT: defs of proof files that neither main, nor a law, nor a name that Lean or frozen uses, reaches
import sys,re,glob,os,collections
H=re.compile(r'^(?:opaque )?([^ ]+) : '); W=re.compile(r"[^\s(){}\[\],;*%:=<>~λ∀Σ!&]+")
refs={};size=collections.Counter();cur=None
for l in open(sys.argv[1],encoding='utf8'):
    m=H.match(l)
    if m: cur=m[1]; refs[cur]=set()
    size[cur]+=len(l.encode())
    for w in W.findall(l):
        w=w.lstrip('+-.')
        if w!=cur: refs[cur].add(w)
base=lambda w:re.sub(r'\.qv+(_\d+)?$','',w).split('_7e_')[0]
src=sys.argv[2]; laws=set(); lean=''
for p in glob.glob(src+'/**/*',recursive=True):
    if p.endswith('.lean') or p.endswith('.ts'): lean+=open(p,encoding='utf8',errors='ignore').read()
    if p.endswith('.bend'):
        e=os.path.relpath(p,src).replace(os.sep,'/')[:-5].replace('_','__').replace('/','_2f_')
        for m in re.finditer(r'^law\s+([\w.]+)',open(p,encoding='utf8').read(),re.M): laws.add(e+'_3a_'+m[1].replace('_','__'))
lean+=open(sys.argv[3]).read(); used=set(re.findall(r'[A-Za-z][\w.]*',lean))
proof=lambda w:'_2f_proofs_2f_' in w or '_2f_proof_3a_' in w
roots=[k for k in refs if not proof(k) or base(k) in laws or k in used or base(k) in used or k.replace('_3a_','.') in used]
top={os.path.normpath(os.path.join(src,m)).replace(os.sep,'/') for m in re.findall(r'^import (\./\S+)',open(src+'/main.bend').read(),re.M)}
top={os.path.relpath(p,src).replace(os.sep,'/')[:-5].replace('_','__').replace('/','_2f_') for p in top}
roots=list(set(roots)|{k for k in refs if k.split('_3a_')[0] in top or k.split('_3a_')[0].endswith('_2f_proof')})
print('laws',len(laws),'in book',sum(base(k) in laws for k in refs),'roots',len(roots))
seen=set(roots);todo=list(roots)
while todo:
    for x in refs[todo.pop()]:
        if x in refs and x not in seen: seen.add(x); todo.append(x)
dead=[k for k in refs if k not in seen]
liveb={base(k) for k in seen}
d2=[k for k in dead if base(k) not in liveb]
print('not reached',len(dead),sum(size[k] for k in dead),'bytes; with no reached copy',len(d2),sum(size[k] for k in d2))
open(sys.argv[4],'w').write('\n'.join(sorted({base(k) for k in d2}))+'\n')
f=collections.Counter()
for k in d2: f[k.split('_3a_')[0]]+=size[k]
for k,v in f.most_common(30): print(v,k)
