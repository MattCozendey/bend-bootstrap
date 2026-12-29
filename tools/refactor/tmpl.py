# the tree's default becomes a compile-time value: Tree.at(A, t, k, z) -> Tree.at(~A, ~z, t, k), and so on, in all files that import the tree
import re,os
def close(s,i):
    d=1
    while d: d+=(s[i] in '([{')-(s[i] in ')]}'); i+=1
    return i
def split(s):
    out=[];d=0;a=0
    for i,c in enumerate(s):
        if c in '([{<' and not (c=='<' and s[i-1:i]==' '): d+=1
        elif c in ')]}' or (c=='>' and s[i-1] not in '-='): d-=1
        elif c==',' and d==0: out.append(s[a:i].strip()); a=i+1
    out.append(s[a:].strip()); return out
def conv(s,pre):
    for name in ('at','set','put','get','add','drop'):
        pat=re.compile(r'(?<![\w.])'+re.escape(pre+'Tree.'+name)+r'\('); i=0
        while True:
            m=pat.search(s,i)
            if not m: break
            e=close(s,m.end()); a=split(s[m.end():e-1]); i=m.end()
            if s[max(0,m.start()-4):m.start()]=='def ' or a[0].startswith('~'): continue
            if name in('at','set'): assert len(a)=={'at':4,'set':5}[name],(name,a); a=['~'+a[0],'~'+a[-1]]+a[1:-1]
            elif name=='put': assert len(a)==6,a; a=['~'+a[0],'~'+a[-1]]+a[1:-1]
            else: a[0]='~'+a[0]
            s=s[:m.end()]+', '.join(a)+s[e-1:]
    return s
n=[]
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x!='solver_contract']
    for f in fs:
        p=os.path.join(d,f).replace('\\','/')
        if not p.endswith('.bend'): continue
        s=q=open(p,encoding='utf8',newline='').read()
        if p=='src/Shared/tree.bend':
            s=conv(s,'')
            s=s.replace('def Tree.at(-A: Data, t: Tree<A>, +k: U32, +z: A)','def Tree.at(~A: Data, ~z: A, t: Tree<A>, +k: U32)').replace('def Tree.put(-A: Data, n: Nat, t: Tree<A>, +k: U32, +x: A, +z: A)','def Tree.put(~A: Data, ~z: A, n: Nat, t: Tree<A>, +k: U32, +x: A)').replace('def Tree.set(-A: Data, t: Tree<A>, k: U32, x: A, z: A)','def Tree.set(~A: Data, ~z: A, t: Tree<A>, k: U32, x: A)')
            s=re.sub(r'def Tree\.(get|add|drop)\(-V',r'def Tree.\1(~V',s).replace("z is what a number has when nothing was put at it.","z is what a number has when nothing was put at it: a\n# compile-time value, so no step passes it on.")
        else:
            m=re.search(r'^import (\S*)Shared/tree\.bend as (\w+)$|^import \.\./tree\.bend as (\w+)$',s,re.M)
            if not m or (m.group(3) and not p.startswith('src/Shared/proofs/')): continue
            s=conv(s,(m.group(2) or m.group(3))+'.')
        if s!=q: open(p,'w',encoding='utf8',newline='').write(s); n.append(p)
print(len(n),'files'); print('\n'.join(x for x in n if 'Targets' in x or 'Shared' in x))
