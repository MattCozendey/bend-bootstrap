# files that src/main.bend does not reach; import cycles
import re,os,subprocess,sys
sys.setrecursionlimit(100000)
fs=subprocess.check_output(["git","ls-files","src/*.bend"],text=True).split()
im={f:[os.path.normpath(os.path.join(os.path.dirname(f),m)) for m in re.findall(r"^import (\S+\.bend) as",open(f).read(),re.M)] for f in fs if os.path.exists(f)}
for f,l in im.items():
    for q in l:
        if not os.path.exists(q): print("MISSING",f,"->",q)
col={}
def v(f,st):
    col[f]=1
    for q in im.get(f,[]):
        if col.get(q)==1: print("CYCLE",[*st[st.index(q):]] if q in st else q,f)
        elif q not in col and q in im: v(q,st+[q])
    col[f]=2
for f in im:
    if f not in col: v(f,[f])
seen=set()
st=["src/main.bend"]
while st:
    f=st.pop()
    if f in seen: continue
    seen.add(f); st+=im.get(f,[])
used={q for l in im.values() for q in l}
for f in sorted(im):
    if f not in seen and (f not in used or "-a" in sys.argv) and "/proofs/" in f: print("TOP",f)
