# size-shape.py BOOK: where the bytes of a book are, with number literals of 16 or more counted as a name
import sys,re,collections,hashlib
L=re.compile(r'(?:\(\.Succ, ){16,}\(\.Zero, \(\)\)(?:, \(\)\))*'); H=re.compile(r'^(?:opaque )?([^ ]+) : ')
W=re.compile(r'\.?[A-Za-z_][^\s(){}\[\],;*%:=<>~λ∀Σ!&]*')
tot=nm=0; f=collections.Counter(); fi=collections.Counter(); g=collections.Counter(); gc=collections.Counter(); rep=collections.Counter(); reps=collections.Counter(); nmc=collections.Counter()
cur='';dups=collections.Counter(); seen={}
kind=collections.Counter()
def subs(l):
    # repeated closed or open subterms in one line: bytes of the copies after the first
    st=[];c={};o=0
    for i,ch in enumerate(l):
        if ch=='(' : st.append(i)
        elif ch==')' and st:
            j=st.pop(); n=i+1-j
            if n>=80: s=l[j:i+1]; k=hash(s); c.setdefault(k,[]).append((j,i+1))
    # greedy, largest first, without overlaps
    done=bytearray(len(l)) if c else b''
    for k,v in sorted(c.items(),key=lambda x:-(x[1][0][1]-x[1][0][0])):
        if len(v)<2: continue
        first=True
        for a,b in v:
            if done[a]: continue
            if first: first=False; continue
            o+=b-a-6
            done[a:b]=b'\1'*(b-a)
    return o
for l in open(sys.argv[1],encoding='utf8'):
    l=L.sub('Nu.n000000000000000000000000000()',l)
    m=H.match(l)
    if m: cur=m[1]; base=re.sub(r'\.qv+(_\d+)?$','',cur).split('_7e_')[0]; fl=base.split('_3a_')[0]; isi='.qv' in cur or '_7e_' in cur; gc[base]+=1
    n=len(l.encode()); tot+=n; f[fl]+=n; g[base]+=n
    if isi: fi[fl]+=n
    kind['type line' if m else 'body']+=n
    for w in W.findall(l):
        nm+=len(w); nmc[w]+=len(w)
    r=subs(l) if len(l)>400 else 0; rep[base]+=r; reps[fl]+=r
P=lambda t,c,k=30:(print('==',t),[print(v,x) for x,v in c.most_common(k)])
print('total',tot,'names',nm,'repeated subterms',sum(rep.values()),'copies of templates',sum(fi.values())); print(dict(kind))
P('files',f,40);P('copies by file',fi,25);print('== defs, copies together');[print(v,gc[x],x) for x,v in g.most_common(45)]
P('repeated inside one def, by file',reps,30);P('by def',rep,30);P('names',nmc,30)
