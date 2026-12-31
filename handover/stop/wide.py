# wide.py W [E]: a program whose function f keeps W values over two calls beside each other, and E more that it only passes on; with the third argument t there are three calls beside each other. The largest function has 2 W + 7 values. With o there is one more. Input: d n i. To src/Targets/shared/tests/progs/wide_W.bend
import sys
w=int(sys.argv[1]); x0=int(sys.argv[2]) if len(sys.argv)>2 else 0; es=[f"e{i}" for i in range(x0)]; v=[f"v{i}" for i in range(w)]
ps=", ".join(f"+{x}: U32" for x in v+es)
s=["# made by handover/stop/wide.py","import Base","import ../../../../Compiler/bench/shared.bend as S","import ./shared.bend as G","import ./work.bend as W","",
"def got(g: W.Got) -> U32:","  match g:","    case W.Got{m, _}:","      m","",
f"def f(d: Nat, +n: Nat, {ps}) -> U32:","  match d:","    case 0n:","      got(W.leaf(n, "+(f"U32.add({v[-1]}, {es[0]})" if es else v[-1])+"))","    case 1n+p:","      +q = p"]
a=", ".join(["U32.shl(v0)"]+[f"U32.xor({v[i]}, {v[i-1]})" for i in range(1,w)]+es)
b=", ".join([f"U32.add({v[i]}, {v[(i+1)%w]})" for i in range(w)]+[f"U32.add({e}, v0)" for e in es])
mode=sys.argv[3] if len(sys.argv)>3 else ''; three=mode=='t'
s+=[f"      x y t = f(q, n, {a}) f(q, n, {b}) got(W.leaf(n, v1))","      z = G.mix(x, U32.xor(y, t))"] if three else [f"      x y = f(q, n, {a}) f(q, n, {b})","      z = G.mix(x, y)"]
e="z"
for x in v: e=f"U32.add({e}, {x})"
if mode=='o': e=f"U32.xor({e}, 1)"
# all values are used after both calls, so the frame keeps them
s+=[f"      {e}","",
"def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:","  match xs:","    case Con{d, Con{n, Con{+i, _}}}:",
"      S.u32_bytes(f(U32.to_nat(d), U32.to_nat(n), "+", ".join(f"U32.add(i, {k})" for k in range(w+x0))+"))","    case _:","      Nil{}","",
"def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:","  start(G.numbers(i))",""]
print("\n".join(s))
