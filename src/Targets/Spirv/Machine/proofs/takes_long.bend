import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./assign.bend as A
import ./board_text.bend as Bt
import ./finds.bend as Fs
import ./gives.bend as Gi
import ./lens.bend as Le
import ./lets.bend as L
import ./questions.bend as Q
import ./rooms.bend as Ro
import ./search.bend as S
import ./takes.bend as W
import ./takes_run.bend as Tr
import ./takes_text.bend as T

# A lane that takes an offer has all its variables
# ================================================
#
# Enters of ./takes_text.bend, and there are as many variables as before. What comes behind it needs their number, and the statement there has only the values of the others.

def Xs() -> Data:
  List<&2, U32>

def Len(+vs: Xs()) -> Nat:
  List.length(&2, U32, vs)

def Enters(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: Xs()) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, j => Sigma<Nat, k => Gc.And(A.Takes(xs, l, j, k), {Len(ws) == Len(vs) : Nat}) & Bt.Vars.but(T.First.vars(), vs, ws) &
    (@+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), a) -> {Me.Code.run(G.Group.slice(T.First()), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Enter()), Gr.U(l), 0, 0, Me.With(U32, ws, G.T(), 0, a), bs) : Maybe<&2, Me.St>})>>>

def puts(us: L.Sets(), +vs: Xs()) -> {Len(L.Puts(us, vs)) == Len(vs) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{L.Known{+i, +x}, +rest}:
      Equal.trans(Nat, Len(L.Puts(Con{L.Known{i, x}, rest}, vs)), Len(L.Puts(rest, vs)), Len(vs), Le.with(L.Puts(rest, vs), i, 0, x), puts(rest, vs))

def find(+us: Xs(), +bs: Mm.Buffers, +l: Nat, +zs: Xs(), run: {Me.Code.run(G.Bits.find(), Gr.U(l), 0, 0, us, bs) == Some{Me.St{zs, bs}} : Maybe<&2, Me.St>}) -> {Len(zs) == Len(us) : Nat}:
  Le.lens(G.Bits.find(), {==})(Gr.U(l))(us)(bs)(zs)(bs)((%W.find.same() : {Me.Code.run(_, Gr.U(l), 0, 0, us, bs) == Some{Me.St{zs, bs}} : Maybe<&2, Me.St>}; run))

def found(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +us: Xs(), +r: L.Room(us), +pre: Tr.Pre(us, l, xs), +kf: L.Has.all(Tr.Kf(l, two, b), us), +len: Li.Le(Len(xs), 64n), +n: {Len(us) == Len(vs) : Nat},
    +go: Tr.Same(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Search(W.En()), l, us, bs)), but: Bt.Vars.but(T.First.vars(), vs, us), o: Fs.Done(Gr.U(l), l, us, bs, xs)) -> Enters(vs, bs, two, l, b, xs):
  match o:
    case (+zs, (+j, (+k, (tk, (+inn, (+run, (+hj, (+ht, b2)))))))):
      +m = Len(xs)
      +sj = {K.le.trans(j, m, 448n, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), K.lt.le(j, m, inn)), K.le.trans(m, 64n, 448n, len, {==})) : S.Small(j)}
      +rz = {Ro.room(G.Bits.find(), Gr.U(l), 0, 0, us, bs, zs, bs, r, run) : L.Room(zs)}
      +kz = {Tr.search.keep(Tr.Kf(l, two, b), us, bs, l, xs, zs, pre, run, kf, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : L.Has.all(Tr.Kf(l, two, b), zs)}
      (zs, (j, (k, ((tk, Equal.trans(Nat, Len(zs), Len(us), Len(vs), find(us, bs, l, zs, run), n)), (Tr.but.join(T.First.vars(), vs, us, zs, but, L.but.wide(Bt.Find.vars(), T.First.vars(), us, zs, {==}, b2)),
        +a => +sl => Tr.first.run(vs, bs, l, Tr.Run(W.En(), l, Me.With(U32, zs, G.T(), 0, a), bs), Tr.join(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Search(W.En()), l, us, bs), Tr.Run(W.En(), l, Me.With(U32, zs, G.T(), 0, a), bs), go,
          Tr.join(Tr.Run(W.Search(W.En()), l, us, bs), Tr.Run(W.Take(W.En()), l, zs, bs), Tr.Run(W.En(), l, Me.With(U32, zs, G.T(), 0, a), bs), L.seq(G.Bits.find(), W.Take(W.En()), Gr.U(l), us, bs, zs, bs, run), Tr.rec(zs, bs, l, two, b, j, k, a, W.En(), rz, (ht, (hj, kz)), sj, sl)))))))))

def given(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +ws: Xs(), run: {Me.Code.run(Gi.Code(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {Len(ws) == Len(vs) : Nat}:
  Le.lens(G.Given(), {==})(Gr.U(l))(vs)(bs)(ws)(cs)(run)

def after(+vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, +n: {Len(ws) == Len(vs) : Nat}, but: Bt.Vars.but(T.First.vars(), vs, ws), +ey: {W.Lent.is(l, p) == True{} : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == True{} : Bool},
    +eq: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool}, a: Tr.Aft(vs, bs, ws, cs, l, two, b, xs, f, p)) -> Enters(vs, bs, two, l, b, xs):
  match a:
    case Tuple{+r, (+kp, (+len, (+l64, (_, (+go, (fine, mk))))))}:
      +kn = Tr.kp.two(ws, l, two, b, xs, p, kp)
      +us = Tr.third(l, p, xs, ws)
      +kz = {L.keep.known(Tr.Kp(l, two, b, xs, p), Tr.T2.new(l, xs), W.Kn2(l, p, xs), [G.T2()], ws, r, kn, {==}, {==}, kp, Tr.kp.t2(l, two, b, xs, p)) : L.Has.all(Tr.Kp(l, two, b, xs, p), us)}
      +ro = {L.room.puts(W.Kn3(l, p, xs), ws, r) : L.Room(us)}
      +pre = {Tr.pre.of(l, two, b, xs, p, ws, r, kn, len, ex, eq, kz) : Tr.Pre(us, l, xs)}
      +an = {Tr.join(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Ask1(W.En()), l, ws, cs), Tr.Third(ws, cs, l, p, xs, True{}), go,
        Tr.join(Tr.Run(W.Ask1(W.En()), l, ws, cs), Tr.Ways(l, ws, cs, True{}, True{}), Tr.Third(ws, cs, l, p, xs, True{}), Tr.asked(ws, cs, l, p, xs, True{}, True{}, r, kn, len, l64, ey, ex),
          (%eq : Tr.Same(Tr.Ways(l, ws, cs, True{}, True{}), Tr.Third(ws, cs, l, p, xs, _)); W.ask.offer(ws, cs, l, p, xs, W.En(), r, kn, len, Q.answers(l, ws, cs, xs, len, l64))))) : Tr.Same(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Search(W.En()), l, us, cs))}
      +sm = {Tr.marked.none(A.Gives(xs, l), f, bs, cs, two, l, W.none.given(xs, l, Tr.free.none(Gr.Nth(l, xs), fine, ex)), mk) : {bs == cs : Mm.Buffers}}
      +gs = {(%Equal.sym(Mm.Buffers, bs, cs, sm) : Tr.Same(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Search(W.En()), l, us, _)); an) : Tr.Same(Tr.Run(W.Whole(W.En()), l, vs, bs), Tr.Run(W.Search(W.En()), l, us, bs))}
      found(vs, bs, l, two, b, xs, us, ro, pre, Tr.kf.of(us, l, two, b, xs, p, kz), len, Equal.trans(Nat, Len(us), Len(ws), Len(vs), puts(W.Kn3(l, p, xs), ws), n), gs, Tr.but.join(T.First.vars(), vs, ws, us, but, Tr.third.but(T.First.vars(), l, p, xs, ws, r, kn, {==})), Tr.search(us, bs, l, xs, pre))

def shown(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w), +t: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool}, +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool},
    +ey: {W.Lent.is(l, p) == True{} : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == True{} : Bool}, +eq: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool}, o: Gi.Out(vs, bs, cs, l, f, A.Gives(xs, l))) -> Enters(vs, bs, two, l, b, xs):
  match o:
    case (+ws, (+run, (+fc, but))):
      after(vs, bs, ws, cs, l, two, b, xs, f, p, given(vs, bs, cs, l, ws, run), L.but.wide(Bt.Give.vars(), T.First.vars(), vs, ws, {==}, but), ey, ex, eq, Tr.fine.of(vs, bs, cs, l, two, b, e, xs, f, p, w, a, t, fine, ws, run, fc, a))

# a lane that shows nothing itself is not free
def none.of(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +t: {U32.is_ne(U32.and(w, 29), 0) == False{} : Bool}, a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w)) -> Tr.Nothing(Gr.Nth(l, xs)):
  match a:
    case (_, (_, (_, (_, (_, (+hw, (_, (+sh, _)))))))):
      Tr.nothing.of(Nat.is_lt(l, Len(xs)), xs, bs, l, two, b, e, w, hw, W.quiet(w, t), sh, {==})

def none(+x: U32, -A: Type, n: Tr.Nothing(x), e: {A.Free(x) == True{} : Bool}) -> A:
  (nf, _) = n
  K.ff(A, Equal.trans(Bool, False{}, A.Free(x), True{}, Equal.sym(Bool, A.Free(x), False{}, nf), e))

def enters.if(t: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w), +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool},
    +ey: {W.Lent.is(l, p) == True{} : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == True{} : Bool}, +eq: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool}, +t1: {U32.is_ne(U32.and(w, 29), 0) == t : Bool}) -> Enters(vs, bs, two, l, b, xs):
  match t:
    case True{}:
      shown(vs, bs, cs, l, two, b, e, xs, f, p, w, a, t1, fine, ey, ex, eq, W.given(vs, bs, cs, l, two, b, e, xs, f, p, w, a))
    case False{}:
      none(Gr.Nth(l, xs), Enters(vs, bs, two, l, b, xs), none.of(vs, bs, cs, l, two, b, e, xs, f, p, w, t1, a), ex)

# LEMMA. g: the boards give the lane an offer. The premises are those of Works of ./takes_text.bend, for a lane without entries
def enters(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +len: Li.Le(Len(xs), 64n), +l64: A.Yes(Nat.is_lt(l, 64n)), +o4: Li.Le(A.Open(Gr.Nth(l, xs)), 4n), +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool},
    +k: Bt.Knows(vs, bs, two, l, b, e), +bo: Bt.Board.read(vs, xs), +fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), +ap: Bt.Vars.has(vs, G.Aside(), p), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{bs} : Maybe<&2, Mm.Buffers>}, +g: {T.Goes(xs, l, p) == True{} : Bool}) -> Enters(vs, bs, two, l, b, xs):
  +y = W.Lent.is(l, p)
  +x = A.Free(Gr.Nth(l, xs))
  +q = Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))
  +r = {K.and.r(y, x && q, g) : {(x && q) == True{} : Bool}}
  enters.if(U32.is_ne(U32.and(w, 29), 0), vs, bs, bs, l, two, b, e, xs, f, p, w, (Fs.room(vs, bs, two, l, b, e, k), ((ap, Gi.known(vs, bs, l, two, b, e, xs, f, k, bo, fc)), (len, (K.lt.le(l, 64n, l64), (o4, (hw, (Gi.epoch(vs, bs, l, two, b, e, k), (sh, mk)))))))), fine, K.and.l(y, x && q, g), K.and.l(x, q, r), K.and.r(x, q, r), {==})
