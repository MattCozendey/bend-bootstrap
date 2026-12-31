#!/usr/bin/env python3
# size-audit.py REPO BASE: judges what size-nums.py did, with its own reading of the source (it shares no code with it).
# Fails when a changed def is a law, a type, in an impl file, a spec or a model, outside the proofs, or in size-lawreach.txt (the defs
# that the meaning of a law reaches), and when a file differs from BASE in anything but the names of numbers. Prints each changed def.
import sys,re,os,subprocess
HERE=os.path.dirname(os.path.abspath(__file__))
repo,base=sys.argv[1],sys.argv[2]
quiet='-q' in sys.argv
git=lambda *a:subprocess.run(['git','-C',repo,*a],capture_output=True,check=True).stdout.decode('utf8')
reach=set(open(os.path.join(HERE,'size-lawreach.txt')).read().split())
bad=[]; defs=0; stm=0
files=[l.split('\t') for l in git('diff','--no-renames','--name-status',base,'--','.').splitlines()]
nums='src/Shared/proofs/nums.bend'
MOVED='src/Compiler/Flat/proofs/weight_nums.bend'
KIND=re.compile(r'^(?:opaque\s+)?(def|law|type|import)\s+([\w.]+)?')
def items(t):
    # (kind, name, text) for each top item; what stands before the first is an item too
    out=[('head','','')]
    for l in t.split('\n'):
        m=KIND.match(l)
        if m and m[1]!='import' : out.append((m[1],m[2],''))
        k,n,s=out[-1]; out[-1]=(k,n,s+l+'\n')
    return out
def body(s):
    # the part after the first line that ends the statement
    p=re.search(r':[ ]*(#[^\n]*)?\n(?=  )',s); return (s[:p.end()],s[p.end():]) if p else (s,'')
for st,f in files:
    if f in(nums,MOVED): continue
    if f.startswith(('src/solver_contract/','src/Book/','bend')) and f!=MOVED: bad.append(f'{f}: basal or quiet folder, no byte may change'); continue
    if st!='M': bad.append(f'{f}: {st}'); continue
    if not f.endswith('.bend') or '/proofs/' not in f and not f.endswith('/proof.bend'): bad.append(f'{f}: no proof file')
    if '/impl' in f or '/Model/' in f or f.endswith('spec.bend') or '/shared/Model' in f: bad.append(f'{f}: impl, spec or model')
    a=git('show',f'{base}:{f}'); b=open(os.path.join(repo,f),encoding='utf8',newline='').read()
    here=lambda q:os.path.normpath(os.path.join(os.path.dirname(f),q)).replace(os.sep,'/') in(nums,MOVED)
    al=lambda t:next((m[2] for m in re.finditer(r'^import (\S+) as (\w+)$',t,re.M) if here(m[1])),None)
    def plain(t):
        x=al(t)
        if x: t=re.sub(r'(?<![\w.])'+x+r'\.n(\d+)\(\)',r'\1n',t); t=re.sub(r'^import (\S+) as \w+\n',lambda m:'' if here(m[1]) else m[0],t,flags=re.M)
        return t
    if plain(a)!=plain(b): bad.append(f'{f}: differs in more than names of numbers')
    imp=lambda t:re.sub(r'^import .*\n','',t,flags=re.M)
    A,B=items(imp(a)),items(imp(b))
    if [x[:2] for x in A]!=[x[:2] for x in B]: bad.append(f'{f}: other defs'); continue
    enc=f[4:-5].replace('_','__').replace('/','_2f_')+'_3a_'
    for (k,n,s),(_,_,r) in zip(A,B):
        if s==r: continue
        w=enc+(n or '').replace('_','__')
        if k!='def': bad.append(f'{f}: {k} {n}')
        if w in reach: bad.append(f'{f}: {n} is in the meaning of a law')
        defs+=1; c=body(s)[0]!=body(r)[0]; stm+=c
        if not quiet: print('statement' if c else 'body     ',f,n)
for v,w in re.findall(r'^def n(\d+)\(\) -> Nat:\n  (\d+)n$',open(os.path.join(repo,nums),encoding='utf8').read(),re.M):
    if v!=w: bad.append(f'{nums}: n{v} is {w}')
t=re.sub(r'^\s*#.*$|^import Base$|^def n\d+\(\) -> Nat:\n  \d+n$','',open(os.path.join(repo,nums),encoding='utf8').read(),flags=re.M).strip()
if t: bad.append(f'{nums}: holds more than numbers: {t[:80]}')
print('files',len(files),'changed defs',defs,'changed statements (only names of numbers)',stm)
for x in bad: print('BAD',x)
sys.exit(1 if bad else 0)
