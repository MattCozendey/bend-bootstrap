# Bytes and defs of a book per source file. usage: perfile.py BOOK > out.tsv
import sys,re,collections
n=collections.Counter(); c=collections.Counter(); cur=''
H=re.compile(rb'^(?:opaque )?([^ ]+) : ')
big=collections.Counter()
for l in open(sys.argv[1],'rb'):
    m=H.match(l)
    if m: w=m[1].decode('utf8','replace'); cur=w.split('_3a_')[0]; c[cur]+=1; name=w
    n[cur]+=len(l); big[name if m or cur else '']+=len(l)
for f,b in n.most_common(): print(f'F\t{b}\t{c[f]}\t{f}')
for f,b in big.most_common(60): print(f'D\t{b}\t\t{f[:200]}')
