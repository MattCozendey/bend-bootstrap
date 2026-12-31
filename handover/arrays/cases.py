import random,sys
seed=int(sys.argv[1]); N=int(sys.argv[2]); R=random.Random(seed)
KS=["Nt.Name.succ()","Nt.Name.zero()","Nt.Name.u32()","Fl.Name.leaf()"]
def sc(kind):
  if kind==0: return f"Fl.Val.u32{{{R.choice([0,1,7,2**32-1,R.randrange(2**32)])}}}"
  if kind==1: return f"Fl.Val.nat{{{R.choice([0,1,5,R.randrange(3000)])}n}}"
  if kind==2:
    n=R.choice([1,8,13,32]); return f"Fl.Val.word{{{n}n, Sd.Word.from_nat({n}n, {R.randrange(min(2**n,2000))}n)}}"
  if kind==3: return f"Fl.Val.lab{{{R.choice(KS)}}}"
  if kind==4: return f"Fl.Val.ctor{{{R.choice(KS)}, Fl.Val.nil{{}}}}"
  if kind==5: return "Fl.Val.nil{}"
  return "Fl.Val.rfl{}"
cs=[]
for i in range(N):
  k=R.choice([0,0,1,1,2,2,3,3,4]); r=R.choice([0,0,0,1,2,3,5,8]) if k<4 else R.choice([0,1,2]); w=max(r,1); n=2**k
  cols=[]
  for c in range(w):
    if R.randrange(3): kd=R.randrange(7); wd=R.choice([8]); cols.append([kd]*n)
    else: cols.append([R.randrange(7) for _ in range(n)])
  es="["+", ".join("["+", ".join(sc(cols[c][e]) for c in range(w))+"]" for e in range(n))+"]"
  j=R.choice([k,k,k,R.randrange(k+1)]); s=R.randrange(2**(k-j))*2**j
  cs.append(f"Case{{{k}n, {r}n, {R.choice(KS)}, {es}, {s}n, {j}n, {R.choice(['False{}','False{}','True{}'])}}}")
BODY=open("arr_body.bend").read()
open("cmp/new/scratch/arr.bend","w").write(BODY.replace("@CASES@",",\n    ".join(cs)))
