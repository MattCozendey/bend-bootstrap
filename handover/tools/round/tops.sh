S=${WORK:-/tmp/round}
python3 $S/reach.py | grep ^TOP | cut -d' ' -f2 | sort > $S/top; comm -23 $S/top $S/top0 | grep -v "_case.bend\|lanes_counted_proof\|lanes_follow.bend\|solver_contract" | grep -vFf $S/skip > $S/add
python3 - <<'P'
import re
S="${WORK:-/tmp/round}/"
t=open("src/main.bend").read()
al=set(re.findall(r"^import \S+ as (\S+)",t,re.M)); n=[]
for f in open(S+"add").read().split():
    b=f.split("/"); a={"Compiler":"Comp"}.get(b[1],"Spirv" if "Spirv" in f else b[1])
    a=("Machine" if "Machine" in b else "Link" if "Link" in b else "Seen" if "seen" in b else a)+"".join(x.capitalize() for x in b[-1][:-5].split("_"))
    while a in al: a+="File"
    al.add(a); n.append(f"import ./{f[4:]} as {a}")
i=t.rindex("\nimport "); j=t.index("\n",i+1)
open("src/main.bend","w").write(t[:j+1]+"\n".join(n)+"\n"+t[j+1:]); print(len(n),"new imports")
P
