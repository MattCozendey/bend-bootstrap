import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/banks_peers.bend as Pe
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/width_text.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as La
import ./lanes_lane_known.bend as Kn
import ./lanes_lane_looks.bend as Lo
import ./lanes_links.bend as Ln

# The first lane, from the variables of the host to where it decides
# ==================================================================
#
# The run of Start.law of ./lanes_lane.bend for the lane 0, and what it then has in its variables. The buffers: bs before the lane, cs with its clock, ds when it has said the word that it still had to say (Echo).

def Xs() -> Data:
  List<&2, U32>

def Zeros() -> L.Sets():
  [L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Taken(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Late.var(), 0}]

def Is(+me: Nat, +two: Nat, +tn: U32, +w: Kn.Words, +b: U32) -> V.Facts():
  Kn.Facts(Gr.U(Nat.mul(me, Sl.Slice.size(two))), Gr.U(me), tn, Pe.Top(Gr.U(me)), two, b, w)

# all that the first lane knows
def Knows(+two: Nat, +tn: U32, +w: Kn.Words, +b: U32, +nw: Nat) -> L.Sets():
  +rs = Y.Areas(two)
  L.And.more(V.Un(Is(0n, two, tn, w, b), rs), L.And.more(V.Un(Kn.Early(0, w), rs), L.And.more(V.Un(Kn.Loads(w), rs), L.And.more(V.Un(Kn.Root(w), rs), Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()}))))

def first(us: L.Sets(), +ws: L.Sets(), +vs: Xs(), h: L.Has.all(L.And.more(us, ws), vs)) -> L.Has.all(us, vs):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h0, h1}:
      (h0, first(rest, ws, vs, h1))

def then(us: L.Sets(), +ws: L.Sets(), +vs: Xs(), h: L.Has.all(L.And.more(us, ws), vs)) -> L.Has.all(ws, vs):
  match us h:
    case Nil{} h0:
      h0
    case Con{L.Known{+i, +x}, +rest} Tuple{_, h1}:
      then(rest, ws, vs, h1)

def vars(+vs: Xs(), +nw: Nat, h: L.Has.all(Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()}, vs)) -> Bt.Vars.has(vs, G.Vars(), Gr.U(nw)):
  match h:
    case (a, _):
      a

def zeros(+vs: Xs(), +nw: Nat, h: L.Has.all(Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()}, vs)) -> L.Has.all(Zeros(), vs):
  match h:
    case (_, a):
      a

# What it knows is what Decides asks
# ----------------------------------

def Here(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +nw: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, sp, r, e, nw}, d, 0n, w0, most, a, j, bs}

def Decides(+h: La.Here, +x: Me.St) -> Data:
  Gc.And(La.Var(x, Ma.Run(), 1), Gc.And(La.Fresh(h, x), Gc.And(La.Known(h, x), La.Loaded(h, x))))

def decides(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +nw: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +two: Nat, +tn: U32, +w: Kn.Words, +b: U32, +vs: Xs(), +ds: Mm.Buffers,
    +c2: {Me.Read(ds, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(two)), +rm: L.Room(vs), +al: V.All(Kn.Cells(w), Y.Areas(two), 0, ds), +eb: {b == N.Other(r) : U32}, +ln: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat},
    +h: L.Has.all(Knows(two, tn, w, b, nw), vs)) -> Decides(Here(g, q, sp, r, e, nw, d, w0, most, a, j, bs), Me.St{vs, ds}):
  +rs = Y.Areas(two)
  +k4 : L.Sets() = Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()}
  +k3 = L.And.more(V.Un(Kn.Root(w), rs), k4)
  +k2 = L.And.more(V.Un(Kn.Loads(w), rs), k3)
  +k1 = L.And.more(V.Un(Kn.Early(0, w), rs), k2)
  +u0 = V.Un(Is(0n, two, tn, w, b), rs)
  +u1 = V.Un(Kn.Early(0, w), rs)
  +u2 = V.Un(Kn.Loads(w), rs)
  +u3 = V.Un(Kn.Root(w), rs)
  +h0 = first(u0, k1, vs, h)
  +h1 = then(u0, k1, vs, h)
  +h2 = then(u1, k2, vs, h1)
  +h3 = then(u2, k3, vs, h2)
  +h4 = then(u3, k4, vs, h3)
  +he = first(u1, k2, vs, h1)
  +hl = first(u2, k3, vs, h2)
  +hr = first(u3, k4, vs, h3)
  +has = {(c4, (fi, (rm, (h0, al)))) : Kn.Has(vs, ds, 0, 0, tn, Pe.Top(0), two, b, w)}
  +fs = Is(0n, two, tn, w, b)
  (Kn.var(vs, two, fs, Ma.Run(), A.Num{1}, h0, {==}), ((Kn.resume(0, vs, ds, 0, 0, tn, Pe.Top(0), two, b, w, has), (Kn.early(0, vs, ds, 0, 0, tn, Pe.Top(0), two, b, w, he, has), zeros(vs, nw, h4))),
    ((Kn.fixed(0n, vs, ds, tn, Pe.Top(0), two, b, w, {==}, c2, has), (Kn.root(0, vs, ds, 0, 0, tn, Pe.Top(0), two, b, w, hr, has), ((%eb : La.Var(Me.St{vs, ds}, G.Bank(), _); Kn.var(vs, two, fs, G.Bank(), A.Num{b}, h0, {==})), (vars(vs, nw, h4), ln)))),
      Inl{Kn.loads(0, vs, ds, 0, 0, tn, Pe.Top(0), two, b, w, hl, has)})))

# The run
# -------

# the variables after Group.start, up to Echo. x: the clock
def Started(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, w: Kn.Words) -> Xs():
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{Me.Bit(U32.is_eq(md, G.Mode.many()))}}, Con{V.Fact{G.Piece(), A.Num{O.Right(G.Helper.pages(), U32.to_nat(U32.and(cl, 31)))}}, Con{V.Fact{G.Aside(), A.Num{pk}}, Con{V.Fact{G.Mode(), A.Num{md}},
        Y.Resumed(two, 0, tn, pc, kp, ax, sp, ac, en, jo, se, rd, fc, rp, bk, gd, md, pk, cl)}}}}, Y.Areas(two)), Op.Vars(n, size, 0n, two, x, tn))

def Mode(w: Kn.Words) -> U32:
  match w:
    case Kn.Words{_, _, _, _, _, _, _, _, _, _, _, _, _, +md, _, _}:
      md

def Bank(w: Kn.Words) -> U32:
  match w:
    case Kn.Words{_, _, _, _, _, _, _, _, _, _, _, +bk, _, _, _, _}:
      bk

def Echo.code() -> Sh.Code:
  G.Group.slice(G.Echo())

def Run(+c: Sh.Code, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, 0, 0, 0, vs, bs)

# the first lane reads the boards when there are many lanes
def Sees(+w: Kn.Words) -> Bool:
  U32.is_eq(Mode(w), G.Mode.many())

def Ends(+h: La.Here, +n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, +w: Kn.Words, +bs: Mm.Buffers, +ds: Mm.Buffers, +xs: Xs()) -> Data:
  Hp.Ex(Me.St, z => Hp.Ex(Nat, j => Hp.Ex(Xs(), ws => Gc.And({Run(Pa.Start(), W.Vars(n, size), bs) == Some{z} : Maybe<&2, Me.St>}, Gc.And(La.Passes(j, 0, z, Me.St{ws, ds}), Gc.And(La.Var(Me.St{ws, ds}, G.Stage(), 9), Gc.And(Decides(h, Me.St{ws, ds}), Lo.Seen(Sees(w), Started(n, size, two, x, tn, w), ws, xs))))))))

# what is read of the buffers
def Reads(+two: Nat, +tn: U32, +w: Kn.Words, +ds: Mm.Buffers) -> Data:
  Gc.And({Me.Read(ds, 0, 2) == Some{tn} : Maybe<&2, U32>}, Gc.And({Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, V.All(Kn.Cells(w), Y.Areas(two), 0, ds)))

# STATEMENT. b: the bank that the lane reads. u: how many lanes the last dispatch had. xs: the boards. e: the epoch
def Law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+sp: Fl.Step -> @+r: U32 -> @+e: U32 -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+n: Nat -> @+size: U32 -> @+two: Nat -> @+x: U32 -> @+tn: U32 -> @+w: Kn.Words -> @+b: Bool -> @+u: Nat -> @+xs: Xs() ->
    @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+ds: Mm.Buffers -> A.Areas.fine(Y.Areas(two)) -> Gc.Le(1n, n) -> {Nat.is_lt(0n, W.Wide(n)) == True{} : Bool} -> Gc.Le(W.Wide(n), 64n) -> Gc.Le(u, 64n) -> {Bank(w) == Me.Bit(b) : U32} -> {Bank(w) == N.Other(r) : U32} -> Bt.Slot.is(bs, two, 0n, 23n, x) ->
      {Bt.Hold.go(bs, two, 0n, 23n, Op.Clock(W.Wide(n), 0n, x)) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Reads(two, tn, w, cs) -> {Run(Echo.code(), Started(n, size, two, x, tn, w), cs) == Some{Me.St{Started(n, size, two, x, tn, w), ds}} : Maybe<&2, Me.St>} -> Reads(two, tn, w, ds) -> Bt.Slot.is(ds, two, 0n, 47n, e) ->
        Gc.Alt({Sees(w) == False{} : Bool}, Gc.And(Bt.Slot.is(ds, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, ds, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, W.Wide(n)) : Nat}))) -> W.Fits(n, size, two, bs) ->
          Ends(Here(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, k}, w0, most, a, j, bs), n, size, two, x, tn, w, bs, ds, xs)

# Its proof
# ---------

def rel(+two: Nat) -> {A.Real(A.Wrd{1n, 0}, Y.Areas(two)) == Gr.U(Sl.Slice.links(two)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(Y.Halves(two))), 0), Gr.U(Nat.double(Y.Halves(two))), Gr.U(Sl.Slice.links(two)), Gr.zero(Gr.U(Nat.double(Y.Halves(two)))), Equal.cong(Nat, U32, m => Gr.U(m), Nat.double(Y.Halves(two)), Sl.Slice.links(two), Ln.halves(two)))

# it knows all of Knows, and none of it is a variable that the passes set
def all(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, w: Kn.Words) -> L.Has.all(Knows(two, tn, w, Bank(w), W.Wide(n)), Started(n, size, two, x, tn, w)):
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def not(+two: Nat, +tn: U32, w: Kn.Words, +b: U32, +nw: Nat) -> L.Sets.not(Knows(two, tn, w, b, nw), Lo.Sets()):
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def few(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, w: Kn.Words) -> K.P2(L.Room(Started(n, size, two, x, tn, w)), K.P2(Le.Enough(Started(n, size, two, x, tn, w)), {List.length(&2, U32, Started(n, size, two, x, tn, w)) == List.length(&2, U32, W.Vars(n, size)) : Nat})):
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, ({==}, {==}))

def three(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, w: Kn.Words) -> K.P2(Bt.Vars.has(Started(n, size, two, x, tn, w), G.T(), Me.Bit(Sees(w))), Bt.Vars.has(Started(n, size, two, x, tn, w), G.Stage(), 9)):
  match w:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl}:
      ({==}, {==})

# Group.start up to Echo
def root(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, w: Kn.Words, +cs: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(two)), +c4: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +al: V.All(Kn.Cells(w), Y.Areas(two), 0, cs)) ->
    {Run(G.Group.slice(G.Group.start()), Op.Vars(n, size, 0n, two, x, tn), cs) == Run(G.Group.slice(Y.Rest()), Started(n, size, two, x, tn, w), cs) : Maybe<&2, Me.St>}:
  match w al:
    case Kn.Words{+pc, +kp, +ax, +sp, +ac, +en, +jo, +se, +rd, +fc, +rp, +bk, +gd, +md, +pk, +cl} al0:
      Fi.root()(Op.Vars(n, size, 0n, two, x, tn))(cs)(two)(0)(0)(0)(tn)(Pe.Top(0))(pc)(kp)(ax)(sp)(ac)(en)(jo)(se)(rd)(fc)(rp)(bk)(gd)(md)(pk)(cl)({==})((c4, (fi, ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), al0)))))

def knows(+vs: Xs(), +ds: Mm.Buffers, +two: Nat, +tn: U32, +w: Kn.Words, +b: Bool, +e: U32, +hb: {Bank(w) == Me.Bit(b) : U32}, +rm: L.Room(vs), +ep: Bt.Slot.is(ds, two, 0n, 47n, e), +h: L.Has.all(V.Un(Is(0n, two, tn, w, Bank(w)), Y.Areas(two)), vs)) -> Bt.Knows(vs, ds, two, 0n, b, e):
  +fs = Is(0n, two, tn, w, Bank(w))
  (rm, (Kn.var(vs, two, fs, G.Me(), A.Num{0}, h, {==}), (Kn.var(vs, two, fs, G.Base(), A.Num{0}, h, {==}), ((%rel(two) : Bt.Vars.has(vs, G.Rel(), _); Kn.var(vs, two, fs, G.Rel(), A.Wrd{1n, 0}, h, {==})),
    (Kn.var(vs, two, fs, Ma.Two(), A.Num{Gr.U(two)}, h, {==}), ((%hb : Bt.Vars.has(vs, G.Bank(), _); Kn.var(vs, two, fs, G.Bank(), A.Num{Bank(w)}, h, {==})), ep))))))

def ends(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, +w: Kn.Words, +bs: Mm.Buffers, +ds: Mm.Buffers, +xs: Xs(), +fi: A.Areas.fine(Y.Areas(two)), +hr: {Bank(w) == N.Other(r) : U32},
    +run: {Run(Pa.Start(), W.Vars(n, size), bs) == Run(Lo.Code(), Started(n, size, two, x, tn, w), ds) : Maybe<&2, Me.St>}, +ln: {List.length(&2, U32, Started(n, size, two, x, tn, w)) == List.length(&2, U32, W.Vars(n, size)) : Nat}, +rd: Reads(two, tn, w, ds), o: Lo.Ends(Sees(w), 0n, Started(n, size, two, x, tn, w), ds, xs, Knows(two, tn, w, Bank(w), W.Wide(n)))) ->
      Ends(Here(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, k}, w0, most, a, j, bs), n, size, two, x, tn, w, bs, ds, xs):
  match rd o:
    case Tuple{+c2, (+c4, +al)} Tuple{+us, (+i, (+ws, (go, (ps, ((+rm, +n1), (+has, (st, se)))))))}:
      +vs = Started(n, size, two, x, tn, w)
      (Me.St{us, ds}, (i, (ws, (Equal.trans(Maybe<&2, Me.St>, Run(Pa.Start(), W.Vars(n, size), bs), Run(Lo.Code(), vs, ds), Some{Me.St{us, ds}}, run, go), (ps, (st,
        (decides(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, k}, w0, most, a, j, bs, two, tn, w, Bank(w), ws, ds, c2, c4, fi, rm, al, hr, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, W.Vars(n, size)), n1, ln), has), se)))))))

def run(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, +w: Kn.Words, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: A.Areas.fine(Y.Areas(two)), +n1: Gc.Le(1n, n), +hw: {Nat.is_lt(0n, W.Wide(n)) == True{} : Bool}, +hx: Bt.Slot.is(bs, two, 0n, 23n, x), +go: {Bt.Hold.go(bs, two, 0n, 23n, Op.Clock(W.Wide(n), 0n, x)) == Some{cs} : Maybe<&2, Mm.Buffers>},
    +rc: Reads(two, tn, w, cs), +ec: {Run(Echo.code(), Started(n, size, two, x, tn, w), cs) == Some{Me.St{Started(n, size, two, x, tn, w), ds}} : Maybe<&2, Me.St>}, ft: W.Fits(n, size, two, bs)) -> {Run(Pa.Start(), W.Vars(n, size), bs) == Run(Lo.Code(), Started(n, size, two, x, tn, w), ds) : Maybe<&2, Me.St>}:
  match rc:
    case (+c2, (+c4, +al)):
      +vs = Started(n, size, two, x, tn, w)
      +v1 = Op.Vars(n, size, 0n, two, x, tn)
      +st = G.Group.slice(G.Group.start())
      +re = G.Group.slice(Y.Rest())
      Equal.trans(Maybe<&2, Me.St>, Run(Pa.Start(), W.Vars(n, size), bs), Run(st, v1, cs), Run(Lo.Code(), vs, ds), Op.opens()(n)(size)(two)(0n)(x)(tn)(bs)(cs)({==})(n1)(hw)(ft)(c4)(c2)(hx)(go),
        Equal.trans(Maybe<&2, Me.St>, Run(st, v1, cs), Run(re, vs, cs), Run(Lo.Code(), vs, ds), root(n, size, two, x, tn, w, cs, fi, c4, al), L.seq(Echo.code(), Lo.Code(), 0, vs, cs, vs, ds, ec)))

# what Knows has after the first part
def More(+two: Nat, +w: Kn.Words, +nw: Nat) -> L.Sets():
  +rs = Y.Areas(two)
  L.And.more(V.Un(Kn.Early(0, w), rs), L.And.more(V.Un(Kn.Loads(w), rs), L.And.more(V.Un(Kn.Root(w), rs), Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()})))

def number(+two: Nat, +w: Kn.Words, +nw: Nat, +vs: Xs(), +tn: U32, +h: L.Has.all(Knows(two, tn, w, Bank(w), nw), vs)) -> Bt.Vars.has(vs, G.Vars(), Gr.U(nw)):
  +rs = Y.Areas(two)
  +k4 : L.Sets() = Con{L.Known{G.Vars(), Gr.U(nw)}, Zeros()}
  +k3 = L.And.more(V.Un(Kn.Root(w), rs), k4)
  +k2 = L.And.more(V.Un(Kn.Loads(w), rs), k3)
  +k1 = L.And.more(V.Un(Kn.Early(0, w), rs), k2)
  vars(vs, nw, then(V.Un(Kn.Root(w), rs), k4, vs, then(V.Un(Kn.Loads(w), rs), k3, vs, then(V.Un(Kn.Early(0, w), rs), k2, vs, then(V.Un(Is(0n, two, tn, w, Bank(w)), rs), k1, vs, h)))))

def starts() -> Law():
  +g => +q => +sp => +r => +e => +k => +w0 => +most => +a => +j => +n => +size => +two => +x => +tn => +w => +b => +u => +xs => +bs => +cs => +ds => +fi => +n1 => +hw => +w64 => +u64 => +hb => +hr => +hx => +go => +rc => +ec => +rd => +ep => o => ft =>
    (+vs = Started(n, size, two, x, tn, w);
     +nw = W.Wide(n);
     +kn = Knows(two, tn, w, Bank(w), nw);
     +has = all(n, size, two, x, tn, w);
     +fw = few(n, size, two, x, tn, w);
     +tw = three(n, size, two, x, tn, w);
     +rm = {K.p2.fst(L.Room(vs), K.P2(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}), fw) : L.Room(vs)};
     +mr = {K.p2.snd(L.Room(vs), K.P2(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}), fw) : K.P2(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat})};
     +si = first(V.Un(Is(0n, two, tn, w, Bank(w)), Y.Areas(two)), More(two, w, nw), vs, has);
     +fs = Is(0n, two, tn, w, Bank(w));
     ends(g, q, sp, r, e, k, w0, most, a, j, n, size, two, x, tn, w, bs, ds, xs, fi, hr, run(n, size, two, x, tn, w, bs, cs, ds, fi, n1, hw, hx, go, rc, ec, ft), K.p2.snd(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, mr), rd,
       Lo.looks()(vs)(ds)(two)(0n)(b)(e)(nw)(u)(Me.Bit(Sees(w)))(Sees(w))(xs)(kn)(K.p2.fst(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}, mr))(w64)(u64)(knows(vs, ds, two, tn, w, b, e, hb, rm, ep, si))(number(two, w, nw, vs, tn, has))(Kn.var(vs, two, fs, Ma.Run(), A.Num{1}, si, {==}))(K.p2.snd(Bt.Vars.has(vs, G.T(), Me.Bit(Sees(w))), Bt.Vars.has(vs, G.Stage(), 9), tw))(K.p2.fst(Bt.Vars.has(vs, G.T(), Me.Bit(Sees(w))), Bt.Vars.has(vs, G.Stage(), 9), tw))(L.bit.ne(Sees(w)))(o)(has)(not(two, tn, w, Bank(w), nw))))
