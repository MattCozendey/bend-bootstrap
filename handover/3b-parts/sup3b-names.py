# sup3b-names.py BOOK SRC FILE...: for each def of the files: is it in the book, is it a template, and has it an instance with real arguments
import sys,re
b=open(sys.argv[1],encoding="utf8").read(); src=sys.argv[2]
esc=lambda s:"".join(c if re.match(r"[A-Za-z0-9.]",c) else ("__" if c=="_" else "_%02x_"%ord(c)) for c in s)
names=re.findall(r"^(\S+) : ",b,re.M); print("defs in the book",len(names))
tot=miss=tem=only=0; ms=[]; os=[]
by={}
for n in names: by.setdefault(re.split(r"\.(?=q)|_7e_|\.tt",n)[0],[]).append(n)
for f in sys.argv[3:]:
    t=open(src+"/"+f,encoding="utf8").read(); p=esc(f[:-5])+"_3a_"
    for d,a in re.findall(r"^(?:def|type) ([\w.]+)([(<][~+\-]?)?",t,re.M):
        tot+=1; k=p+esc(d); xs=by.get(k,[])
        if not xs: miss+=1; ms.append(k)
        if a=="(~":
            tem+=1
            if len(xs)<2: only+=1; os.append((k,xs[:2]))
print("in the source",tot,"not in the book",miss,"templates",tem,"with less than two forms",only); print([a.replace("Targets_2f_Pair_2f_","") for a in ms]); print([(a.replace("Targets_2f_Pair_2f_",""),len(b)) for a,b in os])
print([x for x in names if "launch.gets" in x][:6])
