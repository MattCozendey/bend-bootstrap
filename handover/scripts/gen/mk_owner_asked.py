P='src/Targets/Spirv/Machine/proofs/owner_asked.bend'
A0="Y.Ask.none{}"
def W(k,c0,c3,c4,al,tw,many,md,cl,le): return f"Words({k}, {c0}, {c3}, {c4}, {al}, {tw}, {many}, ba, {md}, {cl}, {le}, sh)"
par="+links: Nat, +c0: U32, +c3: U32, +r4: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +md: U32, +cl: U32, +le: U32, +sh: U32"
arg="links, c0, c3, r4, al, tw, many, ba, md, cl, le, sh"
F="Facts(Pt.Piece.of(cl))"
def st(us,ps): return "R.State{%s, %s}"%(us,ps)
def L(xs): 
    return "Nil{}" if not xs else "["+", ".join(xs)+"]"
def fa(i,v): return "V.Fact{%s, A.Num{%s}}"%(i,v)
NO=fa("G.Mode()","G.Mode.none()"); AS=fa("G.Mode()","G.Mode.asked()"); OF=fa("G.Mode()","G.Mode.off()"); RU=fa("Ma.Run()","0"); AL=fa("G.Allowed()","0"); PI=fa("G.Piece()","Pt.Piece.of(U32.add(cl, 1))")
def go(q,t,a,b,d,us,ps,v,z,w,hq,hz,hw,ht="{==}"):
    return f"T.go.if({q}, {t}, {a}, {b}, {d}, {L(us)}, {F}, {ps}, Y.Areas(links), {v}, {z}, {w}, {ht}, {hq}, {hz}, {hw})"
def goal(c,us,ps,z): return f"{{R.Go({c}, {L(us)}, {F}, {ps}, Y.Areas(links)) == Some{{{z}}} : Maybe<&2, R.State>}}"
E="Ma.End()"
HALF="O.Right(many, 1n)"; LES=f"U32.sub(6, Me.Ones({HALF}))"
W1=W(A0,"c0","c3","r4","r4","tw","many","G.Mode.none()","cl","le")
T1=W(A0,"c0","c3","r4","r4","tw","many","G.Mode.none()","U32.add(cl, 1)","le"); T2=W(A0,"c0","c3","r4","r4","tw",HALF,"G.Mode.none()","cl",LES)
def need(t): return f"Pt.Need(ba, {'U32.add(cl, 1)' if t else 'cl'}, {'many' if t else HALF}, {'Pt.Piece.of(U32.add(cl, 1))' if t else 'Pt.Piece.of(cl)'})"
N0="Pt.Need(ba, cl, many, Pt.Piece.of(cl))"
out=f'''import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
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
import ./pieces_text.bend as Pt

# The first lane starts, after it asked for the memory of its pieces
# ==================================================================
#
# Owner.start of ../group.bend in Mode.asked: Pieces.answer runs in the middle. It is a computation, after a few questions. The areas are those of ./owner_start_text.bend.

# c0, c3, r4: what the host and the lane say to each other. al, tw: the pages of the memory and of the arrays. ba: the first page of the pieces, many: how many, cl: their class. le: how many bits fewer pieces than lanes. sh: whether the
# lane waits for memory to show cells
def Words(k: Y.Ask, +c0: U32, +c3: U32, +r4: U32, +al: U32, +tw: U32, +many: U32, +ba: U32, +md: U32, +cl: U32, +le: U32, +sh: U32) -> V.Cells():
  [V.Cell{{0n, 0, A.Num{{c0}}}}, V.Cell{{0n, 3, A.Num{{c3}}}}, V.Cell{{0n, 4, A.Num{{r4}}}}, V.Cell{{0n, 34, A.Num{{al}}}}, V.Cell{{0n, 38, A.Num{{tw}}}}, V.Cell{{1n, G.At.asks(), A.Num{{Y.Ask.num(k)}}}}, V.Cell{{1n, G.At.many(), A.Num{{many}}}}, V.Cell{{1n, G.At.base(), A.Num{{ba}}}},
    V.Cell{{1n, G.At.mode(), A.Num{{md}}}}, V.Cell{{1n, G.At.class(), A.Num{{cl}}}}, V.Cell{{1n, G.At.less(), A.Num{{le}}}}, V.Cell{{1n, G.At.short(), A.Num{{sh}}}}]

# pc: the pages of a piece
def Facts(+pc: U32) -> V.Facts():
  [V.Fact{{G.Rel(), A.Wrd{{1n, 0}}}}, V.Fact{{G.Base(), A.Num{{0}}}}, V.Fact{{G.Mode(), A.Num{{G.Mode.asked()}}}}, V.Fact{{G.Piece(), A.Num{{pc}}}}]

# k: there is memory for the pieces. t: they may still be smaller. e: some are left. h: there is memory for these
'''
cases=[("True{} _ _ _",None)]+[(f"False{{}} {t}{{}} {e}{{}} {h}",(t,e,h)) for t in("True","False") for e,h in(("True","True{}"),("True","False{}"),("False","_"))]
def endst(c):
    if c is None: return [NO],W1
    t,e,h=c; T0=t=="True"; b=([PI] if T0 else [])+[NO]
    m="many" if T0 else HALF; cc="U32.add(cl, 1)" if T0 else "cl"; ll="le" if T0 else LES
    if e=="False": return [OF]+b,W(A0,"c0","c3","r4","r4","tw",m,"G.Mode.off()",cc,ll)
    if h=="True{}": return b,(T1 if T0 else T2)
    return [RU,AS]+b,W(A0,"4","1",f"U32.sub({need(T0)}, r4)","r4","tw",m,"G.Mode.asked()",cc,ll)
sig="k: Bool, t: Bool, e: Bool, h: Bool, "+par
out+=f"def Answered({sig}) -> R.State:\n  match k t e h:\n"
for p,c in cases:
    us,ps=endst(c); out+=f"    case {p}:\n      {st(L(us),ps)}\n"
out+=f"\n# with that no offer goes out in this dispatch\ndef Started({sig}) -> R.State:\n  match k t e h:\n"
for p,c in cases:
    us,ps=endst(c); out+=f"    case {p}:\n      {st(L([AL]+us),ps)}\n"
M1="Bool.pick(U32, t, many, O.Right(many, 1n))"; C1="Bool.pick(U32, t, U32.add(cl, 1), cl)"
out+=f'''
def Fits(+r4: U32, +ba: U32, +cl: U32, +many: U32) -> Bool:
  U32.is_ge(r4, Pt.Need(ba, cl, many, Pt.Piece.of(cl)))

# The parts
# ---------

# what it does when there is not enough memory: smaller pieces, or fewer; then it asks again
def Shrink() -> Sh.Code:
  Sh.Code.if{{Ma.Lt(G.M(G.K(G.At.class())), G.K(3)), G.Class.put(Ma.Add(G.M(G.K(G.At.class())), G.K(1)), Ma.End()), G.Hold(G.K(G.At.many()), Ma.Shr(G.M(G.K(G.At.many())), 1), G.Hold(G.K(G.At.less()), Ma.Sub(G.K(6), Sh.Exp.ones{{G.M(G.K(G.At.many()))}}), Ma.End())), Ma.End()}}

def Again() -> Sh.Code:
  Sh.Code.if{{G.M(G.K(G.At.many())), G.When(Ma.Eq(G.Pieces.fit(), G.K(0)), G.Pieces.ask()), G.Mode.put(G.Mode.off(), Ma.End()), Ma.End()}}

def yes(+x: Bool, +q: Bool, e: {{x == q : Bool}}) -> {{U32.is_ne(Me.Bit(x), 0) == q : Bool}}:
  %e : {{U32.is_ne(Me.Bit(x), 0) == _ : Bool}}
  T.bit(x)

def flip(x: Bool) -> {{U32.is_ne(Me.Bit(U32.is_eq(Me.Bit(x), 0)), 0) == Bool.not(x) : Bool}}:
  match x:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def no(+x: Bool, +q: Bool, e: {{x == q : Bool}}) -> {{U32.is_ne(Me.Bit(U32.is_eq(Me.Bit(x), 0)), 0) == Bool.not(q) : Bool}}:
  %e : {{U32.is_ne(Me.Bit(U32.is_eq(Me.Bit(x), 0)), 0) == Bool.not(_) : Bool}}
  flip(x)

def seq(+links: Nat, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +c: Sh.Code, +d: Sh.Code, +z: R.State, +w: R.State, hz: {{R.Go(c, us, fs, ps, Y.Areas(links)) == Some{{z}} : Maybe<&2, R.State>}}, +hw: {{R.Go(d, R.State.us(z), fs, R.State.ps(z), Y.Areas(links)) == Some{{w}} : Maybe<&2, R.State>}}) -> {{R.Go(G.Seq(c, d), us, fs, ps, Y.Areas(links)) == Some{{w}} : Maybe<&2, R.State>}}:
  T.go.if(True{{}}, G.K(1), c, Ma.End(), d, us, fs, ps, Y.Areas(links), A.Num{{1}}, z, w, {{==}}, {{==}}, hz, hw)

'''
WK="Words(k, c0, c3, r4, al, tw, many, ba, md, cl, le, sh)"; WN=W(A0,"c0","c3","r4","al","tw","many","md","cl","le")
WA=W(A0,"c0","c3","r4","Y.All(k, r4, al)","Y.Two(k, r4, tw)","many","md","cl","le")
out+=f"def asks(k: Y.Ask, {par}) -> {goal('Y.Asks()',[],WK,st('Nil{}',WA))}:\n  match k:\n"+"".join(f"    case Y.Ask.{x}{{}}:\n      {{==}}\n" for x in('none','memory','flat'))
out+=f"\ndef hears({par}) -> {goal('Y.Hears()',[],WN,st('Nil{}',WN))}:\n  {{==}}\n\n"
FIT="Ma.Eq(G.Pieces.fit(), G.K(0))"
def bits(x): return f"A.Num{{Me.Bit({x})}}"
sh_c="Ma.Lt(G.M(G.K(G.At.class())), G.K(3))"; sh_a="G.Class.put(Ma.Add(G.M(G.K(G.At.class())), G.K(1)), Ma.End())"
sh_b="G.Hold(G.K(G.At.many()), Ma.Shr(G.M(G.K(G.At.many())), 1), G.Hold(G.K(G.At.less()), Ma.Sub(G.K(6), Sh.Exp.ones{G.M(G.K(G.At.many()))}), Ma.End()))"
hy=f"+e2: {{U32.is_lt(cl, 3) == t : Bool}}"
# shrink
out+=f"def shrink(t: Bool, {par}, {hy}) -> {goal('Shrink()',[NO],W1,'Bool.pick(R.State, t, %s, %s)'%(st(L([PI,NO]),T1),st(L([NO]),T2)))}:\n  match t:\n"
for t,z in(("True{}",st(L([PI,NO]),T1)),("False{}",st(L([NO]),T2))):
    out+=f"    case {t}:\n      "+go(t,sh_c,sh_a,sh_b,E,[NO],W1,bits("U32.is_lt(cl, 3)"),z,z,f"yes(U32.is_lt(cl, 3), {t}, e2)","{==}","{==}")+"\n"
# again, for each t
for nm,T0 in(("small",True),("fewer",False)):
    b=([PI] if T0 else [])+[NO]; ps=T1 if T0 else T2; m="many" if T0 else HALF
    x=f"U32.is_ge(r4, {need(T0)})"
    def z(e,h): u,p=endst(("True" if T0 else "False",e,h)); return st(L(u),p)
    ti="True{}" if T0 else "False{}"
    out+=f"\ndef {nm}(e: Bool, h: Bool, {par}, +e3: {{U32.is_ne({m}, 0) == e : Bool}}, +e4: {{{x} == h : Bool}}) -> {goal('Again()',b,ps,'Answered(False{}, %s, e, h, %s)'%(ti,arg))}:\n  match e h:\n"
    for e,h in(("True","True{}"),("True","False{}"),("False","_")):
        zz=z(e,h)
        if e=="False":
            inner="{==}"
        else:
            nh="False{}" if h=="True{}" else "True{}"
            inner=go(nh,FIT,"G.Pieces.ask()",E,E,b,ps,f"A.Num{{Me.Bit(U32.is_eq(Me.Bit({x}), 0))}}",zz,zz,f"no({x}, {h}, e4)","{==}","{==}")
        out+=f"    case {e}{{}} {h}:\n      "+go(e+"{}","G.M(G.K(G.At.many()))",f"G.When({FIT}, G.Pieces.ask())","G.Mode.put(G.Mode.off(), Ma.End())",E,b,ps,f"A.Num{{{m}}}",zz,zz,"e3",inner,"{==}")+"\n"
# answer
H=f"+e1: {{Fits(r4, ba, cl, many) == k : Bool}}, +e2: {{U32.is_lt(cl, 3) == t : Bool}}, +e3: {{U32.is_ne({M1}, 0) == e : Bool}}, +e4: {{Fits(r4, ba, {C1}, {M1}) == h : Bool}}"
z0="Answered(k, t, e, h, %s)"%arg
x0=f"U32.is_ge(r4, {N0})"
out+=f"\ndef answer(k: Bool, t: Bool, +e: Bool, +h: Bool, {par}, {H}) -> {goal('G.Pieces.answer()',[],WN,z0)}:\n  match k t:\n"
z1=st(L([NO]),W1)
out+=f"    case True{{}} _:\n      "+go("False{}",FIT,"G.Seq(Shrink(), Again())",E,E,[NO],W1,f"A.Num{{Me.Bit(U32.is_eq(Me.Bit({x0}), 0))}}",z1,z1,f"no({x0}, True{{}}, e1)","{==}","{==}")+"\n"
for t,nm,mid,b in(("True{}","small",T1,[PI,NO]),("False{}","fewer",T2,[NO])):
    zz=f"Answered(False{{}}, {t}, e, h, {arg})"
    sq=f"seq(links, {L([NO])}, {F}, {W1}, Shrink(), Again(), {st(L(b),mid)}, {zz}, shrink({t}, {arg}, e2), {nm}(e, h, {arg}, e3, e4))"
    out+=f"    case False{{}} {t}:\n      "+go("True{}",FIT,"G.Seq(Shrink(), Again())",E,E,[NO],W1,f"A.Num{{Me.Bit(U32.is_eq(Me.Bit({x0}), 0))}}",zz,zz,f"no({x0}, False{{}}, e1)",sq,f"ended({t}, e, h, {arg})")+"\n"
en=f"def ended(t: Bool, e: Bool, h: Bool, {par}) -> {{R.Go(Ma.End(), R.State.us(Answered(False{{}}, t, e, h, {arg})), {F}, R.State.ps(Answered(False{{}}, t, e, h, {arg})), Y.Areas(links)) == Some{{Answered(False{{}}, t, e, h, {arg})}} : Maybe<&2, R.State>}}:\n  match t e h:\n"
for t in("True{}","False{}"):
    for e,h in(("True{}","True{}"),("True{}","False{}"),("False{}","_")): en+=f"    case {t} {e} {h}:\n      {{==}}\n"
i=out.index("\ndef answer("); out=out[:i]+"\n"+en+out[i:]
# the tail
hs="+hs: {U32.is_eq(sh, 2) == False{} : Bool}"
TL="G.Seq(Y.Shorts(), Y.Last())"
out+=f"\n# the lane does not wait for memory to show cells, and offers nothing\ndef tail(k: Bool, t: Bool, e: Bool, h: Bool, {par}, {hs}) -> {{R.Go({TL}, R.State.us({z0}), {F}, R.State.ps({z0}), Y.Areas(links)) == Some{{Started(k, t, e, h, {arg})}} : Maybe<&2, R.State>}}:\n  match k t e h:\n"
SA="Sh.Code.if{Ma.Lt(G.Reg(G.Pages.all()), Sh.Exp.at{0, G.K(4)}), Ma.Put(0, G.K(G.Pages.all()), Sh.Exp.at{0, G.K(4)}, G.Hold(G.K(G.At.short()), G.K(0), Ma.End())), G.Hold(G.K(G.At.short()), G.K(3), Ma.End()), Ma.End()}"
for p,c in cases:
    us,ps=endst(c); s0=st(L(us),ps); s1=st(L([AL]+us),ps)
    out+=f"    case {p}:\n      seq(links, {L(us)}, {F}, {ps}, Y.Shorts(), Y.Last(), {s0}, {s1}, "+go("False{}","Ma.Eq(G.M(G.K(G.At.short())), G.K(2))",SA,E,E,us,ps,bits("U32.is_eq(sh, 2)"),s0,s0,"yes(U32.is_eq(sh, 2), False{}, hs)","{==}","{==}")+", {==})\n"
al2="links, c0, c3, r4, Y.All(ka, r4, al), Y.Two(ka, r4, tw), many, ba, md, cl, le, sh"
S2=f"Started(k, t, e, h, {al2})"; AN=f"Answered(k, t, e, h, {al2})"
WKA=WK.replace("Words(k","Words(ka"); WAA=WA.replace("(k, r4","(ka, r4")
H2=H
out+=f"""
# LAW: the start of the first lane, when it had asked for the memory of its pieces
def start(+ka: Y.Ask, +k: Bool, +t: Bool, +e: Bool, +h: Bool, {par}, {H2}, {hs}) -> {goal('G.Owner.start()',[],WKA,S2)}:
  seq(links, Nil{{}}, {F}, {WKA}, Y.Asks(), G.Seq(Y.Hears(), G.Seq(Y.Answers(), {TL})), {st('Nil{}',WAA)}, {S2}, asks(ka, {arg}),
    seq(links, Nil{{}}, {F}, {WAA}, Y.Hears(), G.Seq(Y.Answers(), {TL}), {st('Nil{}',WAA)}, {S2}, hears({al2}),
      seq(links, Nil{{}}, {F}, {WAA}, Y.Answers(), {TL}, {AN}, {S2},
        {go("True{}","Ma.Eq(G.V(G.Mode()), G.K(G.Mode.asked()))","G.Pieces.answer()",E,E,[],WAA,"A.Num{1}",AN,AN,"{==}",f"answer(k, t, e, h, {al2}, e1, e2, e3, e4)",f"all.ended(k, t, e, h, {al2})")}, tail(k, t, e, h, {al2}, hs))))
"""
en2=f"def all.ended(k: Bool, t: Bool, e: Bool, h: Bool, {par}) -> {{R.Go(Ma.End(), R.State.us({z0}), {F}, R.State.ps({z0}), Y.Areas(links)) == Some{{{z0}}} : Maybe<&2, R.State>}}:\n  match k t e h:\n"+"".join(f"    case {p}:\n      {{==}}\n" for p,c in cases)
i=out.index("\n# LAW: the start of the first lane"); out=out[:i]+"\n"+en2+out[i:]
open(P,'w').write(out)
