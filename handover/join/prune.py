# prints root imports that reach a broken file; -w removes them from src/main.bend
import re,os,sys
sys.setrecursionlimit(100000)
P="src/Targets/Spirv/Build/proofs/"
bad={P+f+".bend" for f in sys.argv[2:]}
memo={}
def ims(f): return [os.path.normpath(os.path.join(os.path.dirname(f),m)) for m in re.findall(r"^import (\S+\.bend) as",open(f).read(),re.M)] if os.path.exists(f) else []
def hit(f):
    if f in memo: return memo[f]
    memo[f]=False; memo[f]=f in bad or not os.path.exists(f) or any([hit(q) for q in ims(f)]); return memo[f]
out=[]; t=open("src/main.bend").read().split("\n")
for l in t:
    m=re.match(r"import (\S+\.bend) as",l)
    if m and hit(os.path.normpath("src/"+m[1])): print("OUT",m[1])
    else: out.append(l)
if sys.argv[1]=="-w": open("src/main.bend","w").write("\n".join(out))
