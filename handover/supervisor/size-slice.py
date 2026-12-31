# size-slice.py BOOK OUT ROOTREGEX: the part of a book that the defs matching the regex rest on, in the order of the book
import sys,re
H=re.compile(r'^(?:opaque )?([^ ]+) : ')
names=[];text={};refs={};cur=None
for l in open(sys.argv[1],encoding='utf8'):
    m=H.match(l)
    if m: cur=m[1]; names.append(cur); text[cur]=[]
    text[cur].append(l)
known=set(names); T=re.compile(r"[^\s(){}\[\],;+\-*%:=<>~λ∀Σ!&]+")
def refs(n):
    out=set()
    for l in text[n]:
        for w in T.findall(l):
            for x in (w,w.lstrip('.')):
                while x and x not in known and '.' in x and x[0]!='.': x=x.rsplit('.',1)[0] if False else ''
                if x in known: out.add(x)
    return out
rx=re.compile(sys.argv[3]); todo=[n for n in names if rx.search(n)]; print('roots',len(todo)); seen=set(todo)
while todo:
    for x in refs(todo.pop()):
        if x not in seen: seen.add(x); todo.append(x)
b=0
with open(sys.argv[2],'w',encoding='utf8') as f:
    for n in names:
        if n in seen: s=''.join(text[n]); b+=len(s.encode()); f.write(s)
print('defs',len(seen),'of',len(names),'bytes',b)
