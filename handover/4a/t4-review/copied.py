# usage: copied.py REPO BOOK..: each def main.* of a written book against main's file in git, read apart from the reader of model-compare.py:
# the words of both, each name cut to its last part. Prints what is not the same
import re,subprocess,sys
sh=lambda *a:subprocess.run(['git','-C',sys.argv[1],*a],capture_output=True,text=True,encoding='utf8').stdout
defs={}
for f in sh('ls-tree','-r','--name-only','44b0df73','src').split('\n'):
    if f.endswith('.bend') and '/proofs/' not in f and '/tests/' not in f:
        for d in re.split(r'\n(?=[^\s)])',sh('show','44b0df73:'+f)):
            m=re.match(r'(?:def|type) ([\w.]+)',d)
            if m: defs.setdefault(m[1],[]).append((f,d))
def words(d,last=True):
    d=re.sub(r'#[^\n]*','',d); return [w.split('.')[-1] if last and re.match(r'[A-Za-z_]',w) else w for w in re.findall(r'[A-Za-z_][\w.]*|\d+n?|\S',d)]
for book in sys.argv[2:]:
    n=0; diff=[]
    for d in re.split(r'\n(?=[^\s)])',open(book,encoding='utf8').read()):
        m=re.match(r'def main\.[A-Z]\w*\.([\w.]+)',d)
        if not m: continue
        n+=1; got=words(d); best=None
        for f,o in defs.get(m[1],[]):
            w=words(o); k=[(a,b) for a,b in zip(w,got) if a!=b] if len(w)==len(got) else None
            if k is not None and (best is None or len(k)<len(best)): best=k
        if best is None or best: diff.append((m[1],best and sorted(set(best))))
    print(book.split('/')[-1],n,'defs; word for word',n-len(diff)); [print('  ',x) for x in diff]
