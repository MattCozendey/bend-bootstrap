import re,os
t=open("src/main.bend").read().split("\n"); o=[]
for l in t:
    m=re.match(r"import (\S+\.bend) as",l)
    if m and not os.path.exists(os.path.join("src",m[1])): print("GONE FROM ROOT",m[1])
    else: o.append(l)
open("src/main.bend","w").write("\n".join(o))
