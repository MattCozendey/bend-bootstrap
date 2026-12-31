# size-litfiles.py BOOK: bytes in number literals of at least MIN (default 8), by file
import sys,re,collections
MIN=int(sys.argv[2]) if len(sys.argv)>2 else 8
R=re.compile(rb"(?:\(\.Succ, ){%d,}\(\.Zero, \(\)\)(?:, \(\)\))*"%MIN)
H=re.compile(rb"^(?:opaque )?([^ ]+) : ")
f=collections.Counter();cur=b""
for l in open(sys.argv[1],"rb"):
    m=H.match(l)
    if m: cur=m[1].split(b"_3a_")[0].split(b"_7e_")[0]
    for r in R.finditer(l): f[cur]+=len(r[0])
isp=lambda k:b"_2f_proofs_2f_" in k or k.endswith(b"_2f_proof")
print("all",sum(f.values()),"proofs",sum(v for k,v in f.items() if isp(k)))
for k,v in f.most_common():
    if v>20000: print(v,"P" if isp(k) else "-",k.decode().replace("_2f_","/").replace("__","_"))
