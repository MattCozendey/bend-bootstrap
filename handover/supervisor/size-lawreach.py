# size-lawreach.py BOOK SRC OUT: the defs that the meaning of a law reaches: names in the type of each def that the source calls a law,
# then names in type and body of those. Out: source names, one per line
import sys,re,glob,os
H=re.compile(r'^(?:opaque )?([^ ]+) : ')
T=re.compile(r'[A-Za-z_][\w.~]*')
src=sys.argv[2]
laws=set()
for p in glob.glob(src+'/**/*.bend',recursive=True):
    f=os.path.relpath(p,src).replace(os.sep,'/')[:-5]
    e=f.replace('_','__').replace('/','_2f_')
    for m in re.finditer(r'^law\s+([\w.]+)',open(p,encoding='utf8').read(),re.M): laws.add(e+'_3a_'+m[1].replace('_','__'))
typ={};body={};cur=None
def nm(t): return {w for w in T.findall(t) if '_3a_' in w}
for l in open(sys.argv[1],encoding='utf8'):
    m=H.match(l)
    if m: cur=m[1]; typ[cur]=nm(l[m.end():]); body[cur]=set()
    elif cur: body[cur]|=nm(l)
base=lambda w:re.sub(r'\.qv+(_\d+)?$','',w).split('_7e_')[0]
print('laws in source',len(laws),'in book',sum(1 for k in typ if base(k) in laws),file=sys.stderr)
todo=[x for k in typ if base(k) in laws for x in typ[k]]; seen=set()
while todo:
    x=todo.pop()
    if x.startswith('.'): x=x[1:]
    if x in seen: continue
    seen.add(x)
    if x in typ: todo+=typ[x]|body[x]
out=sorted({base(x) for x in seen}); open(sys.argv[3],'w').write('\n'.join(out)+'\n'); print(len(out),file=sys.stderr)
