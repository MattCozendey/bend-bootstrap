# writes Build/proofs/lanes_owner_start.bend; from the repo root
P='src/Targets/Spirv/Build/proofs/lanes_owner_start.bend'
AR="Ln.Areas(Ln.Halves(two))"
wc=["k","r4","al","tw","many","us","fu","fr","aw","sh"]; wp="+k: Y.Ask, "+", ".join(f"+{x}: U32" for x in wc[1:]); wa=", ".join(wc)
fp="+t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32"; fa="t2, u0, fl, fh, w"
imps='''import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/owner_start_text.bend as Y
import ../../Machine/proofs/owner_start.bend as Os
import ../../Machine/proofs/owner_wishes.bend as Ow
import ../../Machine/proofs/owner_asked.bend as Oa
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_epoch.bend as Le
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_starts.bend as Lt
import ./lanes_asks.bend as La
'''
W1=["0n, 34","0n, 38","1n, G.At.asks()","1n, G.At.short()"]; W2=["1n, G.At.used()","1n, U32.inc(G.At.used())","1n, G.At.free()","1n, G.At.away.now()"]; WN=["1n, G.At.need()"]
def cells(l): return "["+", ".join("V.Cell{%s, Ar.Num{0}}"%x for x in l)+"]"
def tup(n): return "({==}, "*n+"Unit{}"+")"*n
out=imps+f'''
# The first lane starts, in each mode, said of the state
# ======================================================
#
# All of Owner.start of ../../Machine/group.bend: ./lanes_starts.bend and ../../Machine/proofs/owner_wishes.bend when no answer for pieces is due, ./lanes_asks.bend when one is.

# plain: no pieces. many: with pieces; pays: a stop pays; little: a stop needs all pages that there are, or more; no: the host refused more; new: it was not asked. asked: ./lanes_asks.bend, cl: the class of the pieces before
type End is Data:
  End.plain{{}}
  End.many{{little: Bool, no: Bool, new: Bool, pays: Bool, live: U32, x: U32}}
  End.asked{{how: La.How, cl: U32}}

# the variables that change, the last one first
def End.sets(e: End) -> V.Facts():
  match e:
    case End.plain{{}}:
      [V.Fact{{G.Allowed(), Ar.Num{{0}}}}]
    case End.many{{little, no, _, +pays, +live, +x}}:
      Ow.Sets(little, no, pays, live, x)
    case End.asked{{how, +cl}}:
      La.How.sets(how, cl)

# the words that may change
def Plain.words() -> V.Cells():
  {cells(W1)}

def Many.words() -> V.Cells():
  {cells(W1+W2+WN)}

def End.words(e: End) -> V.Cells():
  match e:
    case End.plain{{}}:
      Plain.words()
    case End.many{{_, _, _, _, _, _}}:
      Many.words()
    case End.asked{{_, _}}:
      La.Written()

def End.mode(e: End, +m: U32) -> U32:
  match e:
    case End.asked{{how, _}}:
      La.How.mode(how)
    case End.plain{{}}:
      m
    case End.many{{_, _, _, _, _, _}}:
      m

# the word i says how many pages the buffer b has: as before, or as the host said
def Pages.now(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32) -> Data:
  Gc.Alt({{Me.Read(cs, 0, i) == Me.Read(bs, 0, i) : Maybe<&2, U32>}}, Hp.Ex(U32, p => Gc.And(S.Control.is(bs, 4, p), Gc.And(S.Control.is(cs, i, p), {{W.Size(cs, b) == Some{{U32.mul(p, 16384)}} : Maybe<&2, U32>}}))))

# in each mode: no question for a buffer is open, and the lane has the answer when it waited for more memory
def Common(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +md: U32) -> Data:
  Gc.And(S.Link.is(cs, two, G.At.asks(), 0), Gc.And(S.Link.is(cs, two, G.At.mode(), md), Gc.And(Hp.Ex(U32, q => Gc.And(S.Link.is(cs, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}})), Gc.And(Pages.now(bs, cs, 34, 1), Pages.now(bs, cs, 38, 2)))))

# what is so of a kind only
def End.says(e: End, +n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  match e:
    case End.plain{{}}:
      Gc.And({{U32.is_eq(m, G.Mode.asked()) == False{{}} : Bool}}, {{U32.is_eq(m, G.Mode.many()) == False{{}} : Bool}})
    case End.many{{_, _, _, _, _, _}}:
      Gc.And({{m == G.Mode.many() : U32}}, Gc.And(S.Link.is(cs, two, G.At.used(), t2), Gc.And(S.Link.is(cs, two, U32.inc(G.At.used()), u0), Gc.And(S.Link.is(cs, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh))), Hp.Ex(U32, x => S.Link.is(cs, two, G.At.need(), x))))))
    case End.asked{{+how, +cl}}:
      Gc.And({{m == G.Mode.asked() : U32}}, Hp.Ex(U32, p => Hp.Ex(U32, ba => Hp.Ex(U32, many => Hp.Ex(U32, le => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(bs, 4, p), Gc.And(S.Link.is(bs, two, G.At.base(), ba), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(S.Link.is(bs, two, G.At.many(), many), S.Link.is(bs, two, G.At.less(), le))))),
        Gc.And(La.How.why(how, p, ba, cl, many), Gc.And(La.How.said(how, bs, cs, p, ba, cl, many), La.After(two, bs, cs, how, p, ba, cl, many, le, q))))))))))

def Goal(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  Hp.Ex(End, e => Hp.Ex(Nat, k => Hp.Ex(Mm.Buffers, cs => Gc.And({{Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == Some{{Me.St{{L.Puts(V.Un(End.sets(e), {AR}), vs), cs}}}} : Maybe<&2, Me.St>}},
    Gc.And(Nr.Near(k, {AR}, 0, End.words(e), bs, cs), Gc.And(Common(two, bs, cs, End.mode(e, m)), End.says(e, n, vs, two, bs, cs, m, t2, u0, fl, fh)))))))

# m: the mode. cl: the class of the pieces. t2, u0, fl, fh: what the boards gave. w: the lanes of the dispatch
def Facts(+m: U32, +cl: U32, {fp}) -> V.Facts():
  [V.Fact{{G.Rel(), Ar.Wrd{{1n, 0}}}}, V.Fact{{G.Base(), Ar.Num{{0}}}}, V.Fact{{G.Me(), Ar.Num{{0}}}}, V.Fact{{G.Mode(), Ar.Num{{m}}}}, V.Fact{{G.Piece(), Ar.Num{{Pt.Piece.of(cl)}}}}, V.Fact{{G.T2(), Ar.Num{{t2}}}}, V.Fact{{G.U0(), Ar.Num{{u0}}}}, V.Fact{{G.FL(), Ar.Num{{fl}}}}, V.Fact{{G.FH(), Ar.Num{{fh}}}}, V.Fact{{G.Vars(), Ar.Num{{w}}}}]

# STATEMENT. A lane that asked for its pieces does not wait for memory of its own (N.Question.now)
def Law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+n: U32 -> @+v: Mm.Buffers -> @+m: U32 -> @+cl: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> Sw.Small(two) -> L.Room(vs) -> L.Has.all(V.Un(Facts(m, cl, {fa}), {AR}), vs) -> S.View.of(bs, 0n, two, v) ->
    S.Link.is(bs, two, G.At.mode(), m) -> S.Link.is(bs, two, G.At.class(), cl) -> Gc.Alt({{U32.is_eq(m, G.Mode.asked()) == False{{}} : Bool}}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}}))) -> N.Asks.now(bs, two) -> Mn.Answered(two, bs) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh)

# Proof
# -----

def yes(+x: Bool, +q: Bool, e: {{x == q : Bool}}) -> {{U32.is_ne(Me.Bit(x), 0) == q : Bool}}:
  %e : {{U32.is_ne(Me.Bit(x), 0) == _ : Bool}}
  T.bit(x)

# the word i of the area r is none of ws: it stays
def keep(+k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: Nat, +i: U32, +sm: Sw.Small(two), +g: {{Ar.Has({AR}, r, i) == True{{}} : Bool}}, +c: {{Ar.Buf({AR}, r) == 0 : U32}}, +f: {{Mw.Free(ws, r, i, {AR}) == True{{}} : Bool}}, +h: Nr.Near(k, {AR}, 0, ws, bs, cs)) -> {{Me.Read(cs, 0, Ar.Addr({AR}, 0, r, i)) == Me.Read(bs, 0, Ar.Addr({AR}, 0, r, i)) : Maybe<&2, U32>}}:
  K.p2.fst({{Me.Read(cs, 0, Ar.Addr({AR}, 0, r, i)) == Me.Read(bs, 0, Ar.Addr({AR}, 0, r, i)) : Maybe<&2, U32>}}, {{W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}},
    Nr.kept(k, {AR}, 0, ws, bs, cs, Ln.fine(two, sm), 0, Ar.Addr({AR}, 0, r, i), Mw.misses(ws, r, i, {AR}, Ln.fine(two, sm), g, c, f), h))

def link(+k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +x: U32, +sm: Sw.Small(two), +g: {{Ar.Has({AR}, 1n, i) == True{{}} : Bool}}, +f: {{Mw.Free(ws, 1n, i, {AR}) == True{{}} : Bool}}, +h: Nr.Near(k, {AR}, 0, ws, bs, cs), +e: S.Link.is(bs, two, i, x)) -> S.Link.is(cs, two, i, x):
  Le.root.back(cs, two, Ln.Halves(two), i, x, Ln.halves(two), (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr({AR}, 0, 1n, i)), Me.Read(bs, 0, Ar.Addr({AR}, 0, 1n, i)), Some{{x}}, keep(k, two, ws, bs, cs, 1n, i, sm, g, {{==}}, f, h),
    K.p2.fst({{Me.Read(bs, 0, Ar.Addr({AR}, 0, 1n, i)) == Some{{x}} : Maybe<&2, U32>}}, {{Ar.Has({AR}, 1n, i) == True{{}} : Bool}}, Le.root(bs, two, Ln.Halves(two), i, x, Ln.halves(two), g, e))), g))

# Up to Y.Last
# ------------

def First.words(b: Bool) -> V.Cells():
  match b:
    case True{{}}:
      {cells(W1+W2)}
    case False{{}}:
      Plain.words()

def first.same(q: Bool, l: Bool, b: Bool, +g: Bool, {wp}, +m: U32, {fp}) -> On.Same.but(Y.Words({wa}), Y.Known(q, l, b, g, {wa}, m, {fa}), First.words(b)):
  match q l b:
'''
def same(ks): 
    o="Unit{}"
    for c in reversed(ks): o=f"({'Inl' if c=='r' else 'Inr'}{{{{==}}}}, {o})"
    return o
for q in("True{}","False{}"):
    for l in("True{}","False{}"):
        for b in("True{}","False{}"):
            out+=f"    case {q} {l} {b}:\n      {same('rwwwrwwwww' if b[0]=='T' else 'rwwwrrrrrw')}\n"
Q="U32.is_eq(sh, 2)"; Lq="U32.is_lt(Y.All(k, r4, al), r4)"; Bq="U32.is_eq(m, G.Mode.many())"; Gq="U32.is_ge(many, w)"
YF=f"Y.Facts(m, {fa})"; KN=f"Os.Known.now({wa}, m, {fa})"
hw="+h4: {Me.Read(bs, 0, 4) == Some{r4} : Maybe<&2, U32>}, +h34: {Me.Read(bs, 0, 34) == Some{al} : Maybe<&2, U32>}, +h38: {Me.Read(bs, 0, 38) == Some{tw} : Maybe<&2, U32>}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +gmany: S.Link.is(bs, two, G.At.many(), many), +gus: S.Link.is(bs, two, G.At.used(), us), +gfu: S.Link.is(bs, two, U32.inc(G.At.used()), fu), +gfr: S.Link.is(bs, two, G.At.free(), fr), +gaw: S.Link.is(bs, two, G.At.away.now(), aw), +gsh: S.Link.is(bs, two, G.At.short(), sh)"
hwa="h4, h34, h38, ga, gmany, gus, gfu, gfr, gaw, gsh"
FR=f"Nr.Runs(Lt.Front(), Y.Last(), n, Nil{{}}, vs, {KN}, {AR}, 0, First.words({Bq}), bs)"
out+=f'''
# what is known after it
def Mid(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({{Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, cs) : Maybe<&2, Me.St>}}, Gc.And(Nr.One({AR}, 0, First.words({Bq}), bs, cs), Gc.And(Lt.Opened(two, bs, cs, m, t2, u0, fl, fh), {{W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}}))))

def mid.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, {wp}, +m: U32, {fp}, {hw}, +tk: Lt.Told(k, bs), +tq: Gc.Alt({{{Q} == False{{}} : Bool}}, N.Pages.said(bs, 1)), x: {FR}) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match x:
    case (+cs, (+o, (+run, (+goes, +al1)))):
      +e1 = {{Sz.sizes(Lt.Front(), 1, {{==}})(n)(vs)(bs)(vs)(cs)(run) : {{W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}}}}
      +e2 = {{Sz.sizes(Lt.Front(), 2, {{==}})(n)(vs)(bs)(vs)(cs)(run) : {{W.Size(cs, 2) == W.Size(bs, 2) : Maybe<&2, U32>}}}}
      +c4 = {{Lt.four({Q}, {Lq}, {Bq}, two, cs, {Gq}, {wa}, m, {fa}, al1) : {{Me.Read(cs, 0, 4) == Some{{r4}} : Maybe<&2, U32>}}}}
      (cs, (goes, (o, (Lt.opened({Q}, {Lq}, {Bq}, two, bs, cs, {Gq}, {wa}, m, {fa}, {{==}}, {{==}}, h4, h34, h38, Lt.told.on(k, bs, cs, r4, h4, c4, e1, e2, tk), Lt.due.on({Q}, bs, cs, r4, h4, c4, e1, tq), al1), Sz.sizes(Lt.Front(), 0, {{==}})(n)(vs)(bs)(vs)(cs)(run)))))

'''
prem=f"+sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un({YF}, {AR}), vs), +hm: {{U32.is_eq(m, G.Mode.asked()) == False{{}} : Bool}}"
sg=lambda t,c: f"Sigma<&2, &2, U32, x => {c}>"
xs=[("r4",'{Me.Read(bs, 0, 4) == Some{x} : Maybe<&2, U32>}'),("al",'{Me.Read(bs, 0, 34) == Some{x} : Maybe<&2, U32>}'),("tw",'{Me.Read(bs, 0, 38) == Some{x} : Maybe<&2, U32>}')]+[(a,f"S.Link.is(bs, two, {b}, x)") for a,b in(("many","G.At.many()"),("us","G.At.used()"),("fu","U32.inc(G.At.used())"),("fr","G.At.free()"),("aw","G.At.away.now()"),("sh","G.At.short()"))]
xp=", ".join(f"x{a}: Sigma<&2, &2, U32, x => {c}>" for a,c in xs)
names={"r4":"h4","al":"h34","tw":"h38","many":"gmany","us":"gus","fu":"gfu","fr":"gfr","aw":"gaw","sh":"gsh"}
HM=f"(%Equal.sym(Bool, U32.is_eq(m, G.Mode.asked()), False{{}}, hm) : L.Yes(Bool.not(_)); {{==}})"
AN=f"Lt.answered(bs, two, k, sh, ga, gsh, an)"; ANT=f"Lt.Told(k, bs), Gc.Alt({{{Q} == False{{}} : Bool}}, N.Pages.said(bs, 1))"
SU=f"Lt.sure(vs, bs, two, n, {wa}, m, {fa}, ha, Lt.all.bs(vs, bs, two, n, {wa}, m, {fa}, {hwa}))"
out+=f'''def mid.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +k: Y.Ask, +m: U32, {fp}, {prem}, +ga: S.Link.is(bs, two, G.At.asks(), Y.Ask.num(k)), +an: Mn.Answered(two, bs), {xp}) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match {" ".join("x"+a for a,_ in xs)}:
    case {" ".join("Tuple{+%s, +%s}"%(a,names[a]) for a,_ in xs)}:
      +a = {{{AN} : K.P2({ANT})}}
      mid.of(n, vs, two, bs, {wa}, m, {fa}, {hwa}, K.p2.fst({ANT}, a), K.p2.snd({ANT}, a),
        Nr.runs(Lt.Front(), Y.Last(), n, Nil{{}}, vs, {YF}, Y.Words({wa}), {KN}, {AR}, 0, First.words({Bq}), bs, r, Ln.fine(two, sm), {SU}, {{==}}, {{==}}, first.same({Q}, {Lq}, {Bq}, {Gq}, {wa}, m, {fa}), Lt.front(k, Ln.Halves(two), {", ".join(wc[1:])}, m, {fa}, {HM})))

def mid.ask(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, {fp}, {prem}, +vw: S.View.of(bs, 0n, two, v), +an: Mn.Answered(two, bs), +x: U32, +hx: S.Link.is(bs, two, G.At.asks(), x), s: Sigma<&2, &2, Y.Ask, k => {{Y.Ask.num(k) == x : U32}}>) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match s:
    case (+k, +e):
      mid.words(n, vs, two, bs, k, m, {fa}, sm, r, ha, hm, (%Equal.sym(U32, Y.Ask.num(k), x, e) : S.Link.is(bs, two, G.At.asks(), _); hx), an, Lt.reg(bs, two, v, 4n, {{==}}, sm, vw), Lt.reg(bs, two, v, 34n, {{==}}, sm, vw), Lt.reg(bs, two, v, 38n, {{==}}, sm, vw), {", ".join("Lt.link(bs, two, v, %dn, {==}, sm, vw)"%i for i in(55,80,81,106,84,89))})

def mid(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, {fp}, {prem}, +vw: S.View.of(bs, 0n, two, v), ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs)) -> Mid(n, vs, two, bs, m, t2, u0, fl, fh):
  match ak:
    case (+x, (+hx, +l)):
      mid.ask(n, vs, two, bs, v, m, {fa}, sm, r, ha, hm, vw, an, x, hx, Lt.ask.of(x, U32.to_nat(x), Ar.as.nat(x), No.lt.nat(x, 3, l)))

# the answer of the host, in the memory after the last part
def pages(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +e: {{Me.Read(cs, 0, i) == Me.Read(ds, 0, i) : Maybe<&2, U32>}}, +e4: {{Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}}, +z: {{W.Size(cs, b) == W.Size(ds, b) : Maybe<&2, U32>}}, h: N.Page.puts(bs, ds, i, b)) -> Pages.now(bs, cs, i, b):
  match h:
    case Inl{{a}}:
      Inl{{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Me.Read(ds, 0, i), Me.Read(bs, 0, i), e, a)}}
    case Inr{{(a, (+p, (+c, +d)))}}:
      Inr{{(p, (Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 4), Me.Read(ds, 0, 4), Some{{p}}, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, 4), Me.Read(bs, 0, 4), e4), c),
        (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Me.Read(ds, 0, i), Some{{p}}, e, Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, i), Me.Read(ds, 0, 4), Some{{p}}, a, c)), Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(ds, b), Some{{U32.mul(p, 16384)}}, z, d))))}}

'''
# ---- plain
GP=f"T.go.if(False{{}}, Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), G.Wishes(), Ma.Let(G.Allowed(), G.K(0), Ma.End()), Ma.End(), Nil{{}}, {YF}, Nil{{}}, {AR}, Ar.Num{{Me.Bit({Bq})}}, R.State{{[V.Fact{{G.Allowed(), Ar.Num{{0}}}}], Nil{{}}}}, R.State{{[V.Fact{{G.Allowed(), Ar.Num{{0}}}}], Nil{{}}}}, {{==}}, yes({Bq}, False{{}}, hb), {{==}}, {{==}})"
sub4=tup(4)
def near2(cs1,w1,s1,o1,w2,s2,o2): return f"({cs1}, ({w1}, ({s1}, ({o1}, (cs, ({w2}, ({s2}, ({o2}, {{==}}))))))))"
def szz(): return "Sz.sizes(Y.Last(), %d, {==})(n)(vs)(ds)(WS)(cs)(run)"
def common(ws,md,mdlink,shortq,wsX):
    k=lambda i: f"keep(1n, two, {ws}, ds, cs, 0n, {i}, sm, {{==}}, {{==}}, {{==}}, n2)"
    s=lambda b: f"Sz.sizes(Y.Last(), {b}, {{==}})(n)(vs)(ds)({wsX})(cs)(run)"
    return f"(link(1n, two, {ws}, ds, cs, G.At.asks(), 0, sm, {{==}}, {{==}}, n2, oa), ({mdlink}, ({shortq}, (pages(bs, ds, cs, 34, 1, {k(34)}, c4, {s(1)}, p34), pages(bs, ds, cs, 38, 2, {k(38)}, c4, {s(2)}, p38)))))"
def ml(ws,m): return f"link(1n, two, {ws}, ds, cs, G.At.mode(), {m}, sm, {{==}}, {{==}}, n2, link(1n, two, First.words(B), bs, ds, G.At.mode(), {m}, sm, {{==}}, {{==}}, n1, hx))"
def nr(w,o): return f"(XX, ({w}, (SS, ({o}, {{==}}))))"
AS="[V.Fact{G.Allowed(), Ar.Num{0}}]"
WSP=f"L.Puts(V.Un({AS}, {AR}), vs)"
def c4(B): return f"keep(1n, two, First.words({B}), bs, ds, 0n, 4, sm, {{==}}, {{==}}, {{==}}, n1)"
def n1(B,k): return f"(ds, (First.words({B}), ({tup(k)}, (o, {{==}}))))"
nD=lambda w: f"Nr.Near(1n, {AR}, 0, {w}"
OP="(+oa, ((+sq, (+osh, +nsh)), (+p34, (+p38, +more))))"
out+=f'''# Without pieces
# --------------

def plain.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +m: U32, {fp}, {prem}, +hx: S.Link.is(bs, two, G.At.mode(), m), +hb: {{{Bq} == False{{}} : Bool}}, +goes: {{Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}}, +o: Nr.One({AR}, 0, Plain.words(), bs, ds), op: Lt.Opened(two, bs, ds, m, t2, u0, fl, fh),
    x: Nr.Runs(Y.Last(), Ma.End(), n, {AS}, vs, Nil{{}}, {AR}, 0, Nil{{}}, ds)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match op x:
    case Tuple{{+oa, Tuple{{Tuple{{+sq, Tuple{{+osh, +nsh}}}}, Tuple{{+p34, Tuple{{+p38, _}}}}}}}} Tuple{{+cs, (+o2, (+run, _))}}:
      +n1 = {{{n1("False{}",4)} : {nD("Plain.words()")}, bs, ds)}}
      +n2 = {{(cs, (Nil{{}}, (Unit{{}}, (o2, {{==}})))) : {nD("Nil{}")}, ds, cs)}}
      +c4 = {{{c4("False{}")} : {{Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}}}}
      (End.plain{{}}, (2n, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), T.Code(Y.Last(), n, vs, ds), Some{{Me.St{{{WSP}, cs}}}}, goes, run),
        ({near2("ds","Plain.words()",tup(4),"o","Nil{}","Unit{}","o2")},
          ({common("Nil{}","m",ml("Nil{}","m").replace("(B)","(False{})"),"(sq, (link(1n, two, Nil{}, ds, cs, G.At.short(), sq, sm, {==}, {==}, n2, osh), nsh))",WSP)}, (hm, hb)))))))

def plain.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +m: U32, {fp}, {prem}, +hx: S.Link.is(bs, two, G.At.mode(), m), +hb: {{{Bq} == False{{}} : Bool}}, x: Mid(n, vs, two, bs, m, t2, u0, fl, fh)) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match x:
    case (+ds, (+goes, (+o, (+op, _)))):
      plain.end(n, vs, two, bs, ds, m, {fa}, sm, r, ha, hm, hx, hb, goes, (%hb : Nr.One({AR}, 0, First.words(_), bs, ds); o), op,
        Nr.runs(Y.Last(), Ma.End(), n, {AS}, vs, {YF}, Nil{{}}, Nil{{}}, {AR}, 0, Nil{{}}, ds, r, Ln.fine(two, sm), (ha, ({{==}}, (V.known({YF}, vs, G.Base(), Ar.Num{{0}}, {AR}, ha, {{==}}), Unit{{}}))), {{==}}, {{==}}, Unit{{}}, {GP}))

'''
# ---- many
ow=["top","hp","end","start","lim","all","base","many","used","used2","full","live","cl","less","ep","ground","hole","need","short"]
oa=", ".join(ow); MM="G.Mode.many()"
OF="Ow.Facts(Pt.Piece.of(ca), w)"; OW=f"Ow.Words({oa})"
ND="E.Need(top, hp, end, start, lim, all, used, base, many, ground, hole, Pt.Piece.of(ca))"
FX="Ow.Filled(top, base, many, used, Pt.Piece.of(ca), cl)"
LI=f"U32.is_ge({ND}, all)"; NO="U32.is_eq(short, 3)"; NE="U32.is_eq(short, 0)"; PY=f"Ow.Pays({FX}, many, used2, full, live, Ow.Most(w, less, ep))"
AF=f"Ow.After({LI}, {NO}, {NE}, {PY}, Ln.Halves(two), {oa}, Pt.Piece.of(ca), w)"
US=f"Ow.Sets({LI}, {NO}, {PY}, live, {FX})"
PP=f"R.State.ps({AF})"
WM="Many.last()"
kinds="r"*17+"ww"
YM=f"Y.Facts({MM}, {fa})"
premM=prem.replace(YF,YM).replace(", +hm: {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}","")
owp=", ".join("+%s: U32"%x for x in ow)
locs=[("0n","24"),("0n","16"),("0n","18"),("0n","G.Reg.start()"),("0n","G.Reg.lim()"),("0n","34"),("1n","G.At.base()"),("1n","G.At.many()"),("1n","G.At.used()"),("1n","U32.inc(G.At.used())"),("1n","G.At.full()"),("1n","G.At.live()"),("1n","G.At.class()"),("1n","G.At.less()"),("1n","G.At.epoch()"),("1n","G.At.ground()"),("1n","G.At.hole()"),("1n","G.At.need()"),("1n","G.At.short()")]
nums=[24,16,18,None,None,34,54,55,80,81,87,126,100,57,47,124,125,101,89]
def ty(i,x="x"):
    r,q=locs[i]
    return f"{{Me.Read(ds, 0, {q}) == Some{{{x}}} : Maybe<&2, U32>}}" if r=="0n" else f"S.Link.is(ds, two, {q}, {x})"
hyo=", ".join(f"+y{i}: {ty(i,ow[i])}" for i in range(19)); hyoa=", ".join(f"y{i}" for i in range(19))
al="Unit{}"
for i in reversed(range(19)):
    c=f"(y{i}, {{==}})" if locs[i][0]=="0n" else f"Le.root(ds, two, Ln.Halves(two), {locs[i][1]}, {ow[i]}, Ln.halves(two), {{==}}, y{i})"
    al=f"({c}, {al})"
WSM=f"L.Puts(V.Un({US}, {AR}), vs)"
E_="End.many{%s, %s, %s, %s, live, %s}"%(LI,NO,NE,PY,FX)
out+=f'''# With pieces
# -----------

def Many.last() -> V.Cells():
  {cells(WN+["1n, G.At.short()"])}

# the lane may ask the host for more from now on
def short.no(little: Bool, no: Bool, new: Bool, +x: U32, e: {{U32.is_eq(x, 2) == False{{}} : Bool}}) -> {{U32.is_eq(Ow.Short(little, no, new, x), 2) == False{{}} : Bool}}:
  match little no new:
    case True{{}} False{{}} True{{}}:
      {{==}}
    case True{{}} False{{}} False{{}}:
      e
    case True{{}} True{{}} True{{}}:
      e
    case True{{}} True{{}} False{{}}:
      e
    case False{{}} True{{}} True{{}}:
      e
    case False{{}} True{{}} False{{}}:
      e
    case False{{}} False{{}} True{{}}:
      e
    case False{{}} False{{}} False{{}}:
      e

def many.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ca: U32, {fp}, +sm: Sw.Small(two), +hx: S.Link.is(bs, two, G.At.mode(), {MM}), +goes: {{Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}}, +o: Nr.One({AR}, 0, First.words(True{{}}), bs, ds), +oa: S.Link.is(ds, two, G.At.asks(), 0), +p34: N.Page.puts(bs, ds, 34, 1), +p38: N.Page.puts(bs, ds, 38, 2), +ou: S.Link.is(ds, two, G.At.used(), t2), +ou2: S.Link.is(ds, two, U32.inc(G.At.used()), u0), +ofr: S.Link.is(ds, two, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh))), {owp}, +nsh: {{U32.is_eq(short, 2) == False{{}} : Bool}},
    x: Nr.Runs(Y.Last(), Ma.End(), n, {US}, vs, {PP}, {AR}, 0, Many.last(), ds)) -> Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh):
  match x:
    case (+cs, (+o2, (+run, (_, {"(_, "*17}(+wn, (+wsh, _{")"*18}))))):
      +n1 = {{{n1("True{}",8)} : {nD("First.words(True{})")}, bs, ds)}}
      +n2 = {{(cs, (Many.last(), ({tup(2)}, (o2, {{==}})))) : {nD("Many.last()")}, ds, cs)}}
      +c4 = {{{c4("True{}")} : {{Me.Read(ds, 0, 4) == Me.Read(bs, 0, 4) : Maybe<&2, U32>}}}}
      ({E_}, (2n, (cs, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs), T.Code(Y.Last(), n, vs, ds), Some{{Me.St{{{WSM}, cs}}}}, goes, run),
        ({near2("ds","First.words(True{})",tup(8),"o","Many.last()",tup(2),"o2")},
          ({common("Many.last()",MM,ml("Many.last()",MM).replace("(B)","(True{})"),"(Ow.Short(%s, %s, %s, short), (Le.root.back(cs, two, Ln.Halves(two), G.At.short(), Ow.Short(%s, %s, %s, short), Ln.halves(two), wsh), short.no(%s, %s, %s, short, nsh)))"%((LI,NO,NE)*3),WSM)},
            ({{==}}, (link(1n, two, Many.last(), ds, cs, G.At.used(), t2, sm, {{==}}, {{==}}, n2, ou), (link(1n, two, Many.last(), ds, cs, U32.inc(G.At.used()), u0, sm, {{==}}, {{==}}, n2, ou2), (link(1n, two, Many.last(), ds, cs, G.At.free(), U32.add(Me.Ones(fl), Me.Ones(fh)), sm, {{==}}, {{==}}, n2, ofr), ({ND}, Le.root.back(cs, two, Ln.Halves(two), G.At.need(), {ND}, Ln.halves(two), wn))))))))))))

'''
exs=[i for i in range(19) if i!=18]
xx=", ".join(f"z{i}: Sigma<&2, &2, U32, x => {ty(i)}>" for i in exs)
def got(i):
    r,q=locs[i]
    if r=="0n": return f"Lt.reg(ds, two, u, %s, {{==}}, sm, uw)"%({24:"24n",16:"16n",18:"18n",34:"34n"}.get(nums[i]) or ("U32.to_nat(%s)"%q))
    return f"Lt.link(ds, two, u, {nums[i]}n, {{==}}, sm, uw)"
FH2=f"+hf: L.Has.all(V.Un({OF}, {AR}), vs)"
base=f"+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ca: U32, {fp}, +sm: Sw.Small(two), +r: L.Room(vs), {FH2}, +hx: S.Link.is(bs, two, G.At.mode(), {MM}), +goes: {{Me.Code.run(G.Group.slice(G.Owner.start()), n, 0, 0, vs, bs) == T.Code(Y.Last(), n, vs, ds) : Maybe<&2, Me.St>}}, +o: Nr.One({AR}, 0, First.words(True{{}}), bs, ds), +op: Lt.Opened(two, bs, ds, {MM}, t2, u0, fl, fh)"
basea=f"n, vs, two, bs, ds, ca, {fa}, sm, r, hf, hx, goes, o, op"
out+=f'''def many.words({base}, +short: U32, +y18: S.Link.is(ds, two, G.At.short(), short), +nsh: {{U32.is_eq(short, 2) == False{{}} : Bool}}, {xx}) -> Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh):
  match op {" ".join(f"z{i}" for i in exs)}:
    case Tuple{{+oa, Tuple{{_, Tuple{{+p34, Tuple{{+p38, Inr{{(+ou, (+ou2, +ofr))}}}}}}}}}} {" ".join("Tuple{+%s, +y%d}"%(ow[i],i) for i in exs)}:
      many.end(n, vs, two, bs, ds, ca, {fa}, sm, hx, goes, o, oa, p34, p38, ou, ou2, ofr, {oa}, nsh,
        Nr.runs(Y.Last(), Ma.End(), n, {US}, vs, {OF}, {OW}, {PP}, {AR}, 0, Many.last(), ds, r, Ln.fine(two, sm), (hf, ({{==}}, (V.known({OF}, vs, G.Base(), Ar.Num{{0}}, {AR}, hf, {{==}}), {al}))), {{==}}, {{==}}, {same(kinds)}, Ow.last(Ln.Halves(two), {oa}, Pt.Piece.of(ca), w)))
    case Tuple{{_, Tuple{{_, Tuple{{_, Tuple{{_, Inl{{e}}}}}}}}}} {" ".join("_" for i in exs)}:
      K.ft(Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh), e)

def many.view({base}, s: Hp.Ex(U32, q => Gc.And(S.Link.is(ds, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}})), v1: Sigma<&2, &2, Mm.Buffers, u => S.View.of(ds, 0n, two, u)>) -> Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh):
  match s v1:
    case Tuple{{+short, (+y18, +nsh)}} Tuple{{+u, +uw}}:
      many.words({basea}, short, y18, nsh, {", ".join(got(i) for i in exs)})

def shorts(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, op: Lt.Opened(two, bs, cs, m, t2, u0, fl, fh)) -> Hp.Ex(U32, q => Gc.And(S.Link.is(cs, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}})):
  match op:
    case (_, (s, _)):
      s

def many.of(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +ca: U32, {fp}, +sm: Sw.Small(two), +r: L.Room(vs), {FH2}, +hx: S.Link.is(bs, two, G.At.mode(), {MM}), +vw: S.View.of(bs, 0n, two, v), x: Mid(n, vs, two, bs, {MM}, t2, u0, fl, fh)) -> Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh):
  match x:
    case (+ds, (+goes, (+o, (+op, +z)))):
      many.view({basea}, shorts(two, bs, ds, {MM}, t2, u0, fl, fh, op), Sw.view.move(0n, two, v, bs, ds, sm, vw, z))

'''
# ---- asked
AK="G.Mode.asked()"
out+=f'''# After it asked for pieces
# -------------------------

def pages.one(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +p: U32, +h4: S.Control.is(bs, 4, p), h: La.Pages.are(cs, i, b, p)) -> Pages.now(bs, cs, i, b):
  match h:
    case (a, z):
      Inr{{(p, (h4, (a, z)))}}

def pages.or(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +b: U32, +p: U32, +h4: S.Control.is(bs, 4, p), h: Gc.Alt({{Me.Read(cs, 0, i) == Me.Read(bs, 0, i) : Maybe<&2, U32>}}, La.Pages.are(cs, i, b, p))) -> Pages.now(bs, cs, i, b):
  match h:
    case Inl{{e}}:
      Inl{{e}}
    case Inr{{x}}:
      pages.one(bs, cs, i, b, p, h4, x)

def common.of(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +how: La.How, +p: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32, +h4: S.Control.is(bs, 4, p), +hq: {{U32.is_eq(q, 2) == False{{}} : Bool}}, h: La.After(two, bs, cs, how, p, ba, cl, many, le, q)) -> Common(two, bs, cs, La.How.mode(how)):
  match h:
    case (a, (m, (_, (_, (_, (_, (s, (x, y)))))))):
      (a, (m, ((q, (s, hq)), (pages.one(bs, cs, 34, 1, p, h4, x), pages.or(bs, cs, 38, 2, p, h4, y)))))

def asked.end(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +ba: U32, +cl: U32, +many: U32, +le: U32, +q: U32, +hq: {{U32.is_eq(q, 2) == False{{}} : Bool}}, +gb: S.Link.is(bs, two, G.At.base(), ba), +gc: S.Link.is(bs, two, G.At.class(), cl), +gn: S.Link.is(bs, two, G.At.many(), many), +gl: S.Link.is(bs, two, G.At.less(), le), x: La.Goal(n, vs, two, bs, ba, cl, many, le, q)) -> Goal(n, vs, two, bs, {AK}, t2, u0, fl, fh):
  match x:
    case (+p, (+h4, (+cs, ((+how, (run, (why, (said, +af)))), near)))):
      (End.asked{{how, cl}}, (1n, (cs, (run, (near, (common.of(two, bs, cs, how, p, ba, cl, many, le, q, h4, hq, af), ({{==}}, (p, (ba, (many, (le, (q, ((h4, (gb, (gc, (gn, gl)))), (why, (said, af)))))))))))))))

def asked.words(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +sm: Sw.Small(two), +r: L.Room(vs), +ha: L.Has.all(V.Un(Oa.Facts(Pt.Piece.of(cl)), {AR}), vs), +vw: S.View.of(bs, 0n, two, v), +hx: S.Link.is(bs, two, G.At.mode(), {AK}), +gc: S.Link.is(bs, two, G.At.class(), cl), +ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs), s: Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}})), xb: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.base(), x)>, xn: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.many(), x)>, xl: Sigma<&2, &2, U32, x => S.Link.is(bs, two, G.At.less(), x)>) -> Goal(n, vs, two, bs, {AK}, t2, u0, fl, fh):
  match s xb xn xl:
    case Tuple{{+q, (+gq, +hq)}} Tuple{{+ba, +gb}} Tuple{{+many, +gn}} Tuple{{+le, +gl}}:
      asked.end(n, vs, two, bs, t2, u0, fl, fh, ba, cl, many, le, q, hq, gb, gc, gn, gl, La.asks()(vs)(bs)(two)(n)(v)(ba)(cl)(many)(le)(q)(sm)(r)(ha)(vw)(hx)(gb)(gc)(gn)(gl)(gq)(hq)(ak)(an))

# Each mode
# ---------

def Premises(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}) -> Data:
  Gc.And(Sw.Small(two), Gc.And(L.Room(vs), Gc.And(L.Has.all(V.Un(Facts(m, cl, {fa}), {AR}), vs), Gc.And(S.View.of(bs, 0n, two, v), Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(Gc.Alt({{U32.is_eq(m, G.Mode.asked()) == False{{}} : Bool}}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {{U32.is_eq(q, 2) == False{{}} : Bool}}))), Gc.And(N.Asks.now(bs, two), Mn.Answered(two, bs)))))))))

def by.many(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, {fp}, h: Premises(n, vs, two, bs, v, {MM}, cl, {fa})) -> Goal(n, vs, two, bs, {MM}, t2, u0, fl, fh):
  match h:
    case (+sm, (+r, ((+f0, (+f1, (+f2, (+f3, (+f4, (+f5, (+f6, (+f7, (+f8, (+f9, _)))))))))), (+vw, (+hx, (_, (_, (+ak, +an)))))))):
      many.of(n, vs, two, bs, v, cl, {fa}, sm, r, (f0, (f1, (f2, (f3, (f4, (f9, Unit{{}})))))), hx, vw, mid(n, vs, two, bs, v, {MM}, {fa}, sm, r, (f0, (f1, (f3, (f5, (f6, (f7, (f8, (f9, Unit{{}})))))))), {{==}}, vw, ak, an))

def by.asked(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +cl: U32, {fp}, h: Premises(n, vs, two, bs, v, {AK}, cl, {fa})) -> Goal(n, vs, two, bs, {AK}, t2, u0, fl, fh):
  match h:
    case (_, (_, (_, (_, (_, (_, (Inl{{e}}, _))))))):
      K.ft(Goal(n, vs, two, bs, {AK}, t2, u0, fl, fh), e)
    case (+sm, (+r, ((+f0, (+f1, (_, (+f3, (+f4, _))))), (+vw, (+hx, (+gc, (Inr{{s}}, (+ak, +an)))))))):
      asked.words(n, vs, two, bs, v, cl, t2, u0, fl, fh, sm, r, (f0, (f1, (f3, (f4, Unit{{}})))), vw, hx, gc, ak, an, s, Lt.link(bs, two, v, 54n, {{==}}, sm, vw), Lt.link(bs, two, v, 55n, {{==}}, sm, vw), Lt.link(bs, two, v, 57n, {{==}}, sm, vw))

def by.plain(+n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, +hm: {{U32.is_eq(m, G.Mode.asked()) == False{{}} : Bool}}, +hb: {{{Bq} == False{{}} : Bool}}, h: Premises(n, vs, two, bs, v, m, cl, {fa})) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match h:
    case (+sm, (+r, ((+f0, (+f1, (_, (+f3, (_, (+f5, (+f6, (+f7, (+f8, (+f9, _)))))))))), (+vw, (+hx, (_, (_, (+ak, +an)))))))):
      +hf = {{(f0, (f1, (f3, (f5, (f6, (f7, (f8, (f9, Unit{{}})))))))) : L.Has.all(V.Un({YF}, {AR}), vs)}}
      plain.of(n, vs, two, bs, m, {fa}, sm, r, hf, hm, hx, hb, mid(n, vs, two, bs, v, m, {fa}, sm, r, hf, hm, vw, ak, an))

def by(a: Bool, b: Bool, +n: U32, +vs: List<&2, U32>, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +cl: U32, {fp}, +ea: {{U32.is_eq(m, G.Mode.asked()) == a : Bool}}, +eb: {{{Bq} == b : Bool}}, +h: Premises(n, vs, two, bs, v, m, cl, {fa})) -> Goal(n, vs, two, bs, m, t2, u0, fl, fh):
  match a b:
    case True{{}} True{{}}:
      +e = {{No.eq.of(m, {AK}, ea) : {{m == {AK} : U32}}}}
      %Equal.sym(U32, m, {AK}, e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.asked(n, vs, two, bs, v, cl, {fa}, (%e : Premises(n, vs, two, bs, v, _, cl, {fa}); h))
    case True{{}} False{{}}:
      +e = {{No.eq.of(m, {AK}, ea) : {{m == {AK} : U32}}}}
      %Equal.sym(U32, m, {AK}, e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.asked(n, vs, two, bs, v, cl, {fa}, (%e : Premises(n, vs, two, bs, v, _, cl, {fa}); h))
    case False{{}} True{{}}:
      +e = {{No.eq.of(m, {MM}, eb) : {{m == {MM} : U32}}}}
      %Equal.sym(U32, m, {MM}, e) : Goal(n, vs, two, bs, _, t2, u0, fl, fh)
      by.many(n, vs, two, bs, v, cl, {fa}, (%e : Premises(n, vs, two, bs, v, _, cl, {fa}); h))
    case False{{}} False{{}}:
      by.plain(n, vs, two, bs, v, m, cl, {fa}, ea, eb, h)

def starts() -> Law():
  +vs => +bs => +two => +n => +v => +m => +cl => +t2 => +u0 => +fl => +fh => +w => +sm => +r => +ha => +vw => +hx => +gc => +sq => +ak => +an =>
    by(U32.is_eq(m, G.Mode.asked()), {Bq}, n, vs, two, bs, v, m, cl, {fa}, {{==}}, {{==}}, (sm, (r, (ha, (vw, (hx, (gc, (sq, (ak, an)))))))))
'''
out=out.replace("import ../../Machine/proofs/owner_wishes.bend as Ow\n","import ../../Machine/proofs/owner_wishes.bend as Ow\nimport ../../Machine/proofs/early_text.bend as E\n")
open(P,'w').write(out)
