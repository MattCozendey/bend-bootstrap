# writes Machine/proofs/owner_wishes.bend; from the repo root
P='src/Targets/Spirv/Machine/proofs/owner_wishes.bend'
ws=["top","hp","end","start","lim","all","base","many","used","used2","full","live","cl","less","ep","ground","hole","need","short"]
par=", ".join("+%s: U32"%w for w in ws)
xs="+links: Nat, "+par+", +pc: U32, +w: U32"
xa="links, "+", ".join(ws)+", pc, w"
def W(**k): return "Words("+", ".join(k.get(w,w) for w in ws)+")"
FA="Facts(pc, w)"; AR="Y.Areas(links)"
ar="top, hp, end, start, lim, all, used, base, many, ground, hole, pc"
ND=f"E.Need({ar})"
out=f'''import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./owner_start_text.bend as Y
import ./early_text.bend as E
import ./wishes.bend as Wi

# The first lane starts, with pieces: the end of Owner.start
# ==========================================================
#
# Y.Last of ./owner_start_text.bend in Mode.many is Wishes, with Early, of ../group.bend: one computation. ./wishes_text.bend and ./early_text.bend say what the words mean. used2: the pages of full pieces; full: whether this lane
# needs more; less: how many bits fewer pieces than lanes; ep: the epoch
def Words({par}) -> V.Cells():
  [V.Cell{{0n, 24, A.Num{{top}}}}, V.Cell{{0n, 16, A.Num{{hp}}}}, V.Cell{{0n, 18, A.Num{{end}}}}, V.Cell{{0n, G.Reg.start(), A.Num{{start}}}}, V.Cell{{0n, G.Reg.lim(), A.Num{{lim}}}}, V.Cell{{0n, G.Pages.all(), A.Num{{all}}}}, V.Cell{{1n, G.At.base(), A.Num{{base}}}},
    V.Cell{{1n, G.At.many(), A.Num{{many}}}}, V.Cell{{1n, G.At.used(), A.Num{{used}}}}, V.Cell{{1n, U32.inc(G.At.used()), A.Num{{used2}}}}, V.Cell{{1n, G.At.full(), A.Num{{full}}}}, V.Cell{{1n, G.At.live(), A.Num{{live}}}}, V.Cell{{1n, G.At.class(), A.Num{{cl}}}},
      V.Cell{{1n, G.At.less(), A.Num{{less}}}}, V.Cell{{1n, G.At.epoch(), A.Num{{ep}}}}, V.Cell{{1n, G.At.ground(), A.Num{{ground}}}}, V.Cell{{1n, G.At.hole(), A.Num{{hole}}}}, V.Cell{{1n, G.At.need(), A.Num{{need}}}}, V.Cell{{1n, G.At.short(), A.Num{{short}}}}]

# pc: the pages of a piece. w: the lanes of the dispatch
def Facts(+pc: U32, +w: U32) -> V.Facts():
  [V.Fact{{G.Rel(), A.Wrd{{1n, 0}}}}, V.Fact{{G.Base(), A.Num{{0}}}}, V.Fact{{G.Me(), A.Num{{0}}}}, V.Fact{{G.Mode(), A.Num{{G.Mode.many()}}}}, V.Fact{{G.Piece(), A.Num{{pc}}}}, V.Fact{{G.Vars(), A.Num{{w}}}}]

# the bytes that were filled since the last stop
def Filled(+top: U32, +base: U32, +many: U32, +used: U32, +pc: U32, +cl: U32) -> U32:
  U32.add(U32.sub(U32.sub(top, O.Left(U32.add(base, U32.mul(many, pc)), 16n)), O.Right(U32.shln(G.Nursery(), 3n), U32.to_nat(U32.and(cl, 31)))), O.Left(used, 16n))

# as many pieces as there may be
def Most(+w: U32, +less: U32, +ep: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(less, 31)))), 0)

# whether a stop pays now
def Pays(+x: U32, +many: U32, +used2: U32, +full: U32, +live: U32, +most: U32) -> Bool:
  U32.is_lt(U32.add(U32.add(O.Right(live, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right(x, 2n)) || ((U32.is_ne(U32.add(full, used2), 0) || U32.is_lt(many, most)) && U32.is_lt(O.Right(live, 1n), x))

# x: the bytes. q: a stop pays. little: a stop needs all pages that there are, or more. no: the host refused more; new: it was not asked
def Wished(+q: Bool, +live: U32, +x: U32) -> V.Facts():
  [V.Fact{{G.Wish(), A.Num{{Me.Bit(q)}}}}, V.Fact{{G.T2(), A.Num{{live}}}}, V.Fact{{G.T(), A.Num{{x}}}}]

def Sets(little: Bool, no: Bool, +q: Bool, +live: U32, +x: U32) -> V.Facts():
  match little no:
    case True{{}} True{{}}:
      Con{{V.Fact{{G.Wish(), A.Num{{1}}}}, Wished(q, live, x)}}
    case True{{}} False{{}}:
      Wished(q, live, x)
    case False{{}} _:
      Wished(q, live, x)

def Short(little: Bool, no: Bool, new: Bool, +short: U32) -> U32:
  match little no new:
    case True{{}} False{{}} True{{}}:
      1
    case True{{}} False{{}} False{{}}:
      short
    case True{{}} True{{}} _:
      short
    case False{{}} _ _:
      short

def After(+little: Bool, +no: Bool, +new: Bool, +q: Bool, {xs}) -> R.State:
  R.State{{Sets(little, no, q, live, Filled(top, base, many, used, pc, cl)), {W(need=ND,short="Short(little, no, new, short)")}}}

# Proof
# -----

'''
U="Wished(q, live, Filled(top, base, many, used, pc, cl))"
P1=W(need=ND)
def go(q,t,a,b,d,us,ps,v,z,w_,hq,hz,hw): return f"T.go.if({q}, {t}, {a}, {b}, {d}, {us}, {FA}, {ps}, {AR}, {v}, {z}, {w_}, {{==}}, {hq}, {hz}, {hw})"
END="Ma.End()"
SH="G.Hold(G.K(G.At.full()), G.K(1), Ma.End())"
def z(l,n,e): return f"After({l}{{}}, {n}, {e}, q, {xa})"
cond="Ma.Ge(G.M(G.K(G.At.need())), G.Reg(G.Pages.all()))"
eq3="Ma.Eq(G.M(G.K(G.At.short())), G.K(3))"; eq0="Ma.Eq(G.M(G.K(G.At.short())), G.K(0))"
wh="Ma.Let(G.Wish(), G.K(1), Ma.End())"
inner=f"Sh.Code.if{{{eq3}, {wh}, G.Short(), Ma.End()}}"
s2=f"G.When({eq0}, G.Hold(G.K(G.At.short()), G.K(1), Ma.End()))"
s1=f"Sh.Code.if{{{eq3}, {SH}, {s2}, Ma.End()}}"
HE=f"+e1: {{U32.is_ge({ND}, all) == little : Bool}}, +e2: {{U32.is_eq(short, 3) == no : Bool}}, +e3: {{U32.is_eq(short, 0) == new : Bool}}"
v3="A.Num{Me.Bit(U32.is_eq(short, 3))}"; v0="A.Num{Me.Bit(U32.is_eq(short, 0))}"; vc=f"A.Num{{Me.Bit(U32.is_ge({ND}, all))}}"
out+=f'''def yes(+x: Bool, +q: Bool, e: {{x == q : Bool}}) -> {{U32.is_ne(Me.Bit(x), 0) == q : Bool}}:
  %e : {{U32.is_ne(Me.Bit(x), 0) == _ : Bool}}
  T.bit(x)

# is there enough memory, and may the host be asked
def early(little: Bool, no: Bool, new: Bool, +q: Bool, {xs}, {HE}) -> {{R.Go(G.When({cond}, {inner}), {U}, {FA}, {P1}, {AR}) == Some{{After(little, no, new, q, {xa})}} : Maybe<&2, R.State>}}:
  match little no new:
'''
def lit(zz,hz): return go("True{}",cond,inner,END,END,U,P1,vc,zz,zz,f"yes(U32.is_ge({ND}, all), True{{}}, e1)",hz,"{==}")
for n in("True{}","False{}"):
    zz=z("True","True{}",n)
    out+=f"    case True{{}} True{{}} {n}:\n      "+lit(zz,go("True{}",eq3,wh,"G.Short()",END,U,P1,v3,zz,zz,"yes(U32.is_eq(short, 3), True{}, e2)","{==}","{==}"))+"\n"
for n in("True{}","False{}"):
    zz=z("True","False{}",n)
    h0=go(n,eq0,"G.Hold(G.K(G.At.short()), G.K(1), Ma.End())",END,END,U,P1,v0,zz,zz,f"yes(U32.is_eq(short, 0), {n}, e3)","{==}","{==}")
    h1=go("False{}",eq3,SH,s2,END,U,P1,v3,zz,zz,"yes(U32.is_eq(short, 3), False{}, e2)",h0,"{==}")
    h2=go("False{}","G.V(G.Me())",SH,s1,END,U,P1,"A.Num{0}",zz,zz,"{==}",h1,"{==}")
    out+=f"    case True{{}} False{{}} {n}:\n      "+lit(zz,go("False{}",eq3,wh,"G.Short()",END,U,P1,v3,zz,zz,"yes(U32.is_eq(short, 3), False{}, e2)",h2,"{==}"))+"\n"
for n,m in[(x,y) for x in("True{}","False{}") for y in("True{}","False{}")]:
    zz=z("False",n,m)
    out+=f"    case False{{}} {n} {m}:\n      "+go("False{}",cond,inner,END,END,U,P1,vc,zz,zz,f"yes(U32.is_ge({ND}, all), False{{}}, e1)","{==}","{==}")+"\n"
X="Filled(top, base, many, used, pc, cl)"
QQ=f"Pays({X}, many, used2, full, live, Most(w, less, ep))"
a=f"U32.is_lt(U32.add(U32.add(O.Right(live, 1n), U32.shrn(G.Stop.bytes(), 2n)), O.Left(many, 17n)), O.Right({X}, 2n))"; c="U32.is_ne(U32.add(full, used2), 0)"; d="U32.is_lt(many, Most(w, less, ep))"; e=f"U32.is_lt(O.Right(live, 1n), {X})"
ZZ=f"After(U32.is_ge({ND}, all), U32.is_eq(short, 3), U32.is_eq(short, 0), {QQ}, {xa})"
out+=f'''
# LAW: the end of Owner.start, with pieces
def last({xs}) -> {{R.Go(Y.Last(), Nil{{}}, {FA}, {W()}, {AR}) == Some{{{ZZ}}} : Maybe<&2, R.State>}}:
  +z = {{{ZZ} : R.State}}
  T.go.if(True{{}}, Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Wishes(), Ma.Let(G.Allowed(), G.K(0), Ma.End()), Ma.End(), Nil{{}}, {FA}, {W()}, {AR}, A.Num{{1}}, z, z, {{==}}, {{==}},
    (%Equal.sym(U32, U32.or(Me.Bit({a}), U32.and(U32.or(Me.Bit({c}), Me.Bit({d})), Me.Bit({e}))), Me.Bit({QQ}), Wi.bits({a}, {c}, {d}, {e})) : {{R.Go(G.When({cond}, {inner}), [V.Fact{{G.Wish(), A.Num{{_}}}}, V.Fact{{G.T2(), A.Num{{live}}}}, V.Fact{{G.T(), A.Num{{{X}}}}}], {FA}, {P1}, {AR}) == Some{{z}} : Maybe<&2, R.State>}};
      early(U32.is_ge({ND}, all), U32.is_eq(short, 3), U32.is_eq(short, 0), {QQ}, {xa}, {{==}}, {{==}}, {{==}})), {{==}})
'''
open(P,'w').write(out)
