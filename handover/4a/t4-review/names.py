# usage: names.py REPO OLD NEW: the theorems (Lean) and laws (Bend) of OLD whose name is not in NEW
import re,subprocess,sys
repo,old,new=sys.argv[1:]
def files(c,ext):
    fs=[f for f in subprocess.run(['git','-C',repo,'ls-tree','-r','--name-only',c,'src'],capture_output=True,text=True).stdout.split('\n') if f.endswith(ext)]
    p=subprocess.run(['git','-C',repo,'cat-file','--batch'],input=''.join(f'{c}:{f}\n' for f in fs).encode(),capture_output=True).stdout
    i=0
    for f in fs:
        j=p.index(b'\n',i); n=int(p[i:j].split()[2]); yield f,p[j+1:j+1+n].decode('utf8'); i=j+2+n
def names(c,ext,pat):
    out={}
    for f,t in files(c,ext):
        ns=[]
        for l in t.split('\n'):
            m=re.match(r'namespace (\S+)',l)
            if m: ns.append(m.group(1))
            m=re.match(r'end (\S+)',l)
            if m and ns and ns[-1]==m.group(1): ns.pop()
            m=re.match(pat,l)
            if m:
                n=m.group(2); private='private' in l.split('theorem')[0]
                n=n[7:] if n.startswith('_root_.') else '.'.join(ns+[n])
                out.setdefault(n,[]).append((f,private,'sound' in l.split('theorem')[0]))
    return out
for ext,pat in (('.lean',r'\s*((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|sound|noncomputable)\s+)*(?:theorem|lemma))\s+(\S+)'),('.bend',r'(law) ([^:\s]+):')):
    a,b=names(old,ext,pat),names(new,ext,pat)
    gone=[n for n in a if n not in b]
    print(f'{ext}: {len(a)} names in {old}, {len(b)} in {new}; {len(gone)} gone, {len([n for n in b if n not in a])} new')
    last={n.split('.')[-1] for n in b}
    for n in sorted(gone): print('  gone',n,a[n][0], '(same last name exists)' if n.split('.')[-1] in last else '')
    for n in sorted(n for n in b if n not in a): print('  new ',n,b[n][0])
