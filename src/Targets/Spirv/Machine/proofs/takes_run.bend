import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./finds.bend as Fs
import ./questions.bend as Q
import ./places.bend as P
import ./shown.bend as Sw
import ./rooms.bend as Ro
import ./marks.bend as M
import ./gives.bend as Gi
import ./takes_text.bend as T
import ./takes.bend as W

# Work.start up to Enter: the steps together
# ==========================================

def Xs() -> Data:
  List<&2, U32>

def Run(+c: Sh.Code, +l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(c, Gr.U(l), 0, 0, vs, bs)

def Same(+a: Maybe<&2, Me.St>, +b: Maybe<&2, Me.St>) -> Data:
  {a == b : Maybe<&2, Me.St>}

def join(+a: Maybe<&2, Me.St>, +b: Maybe<&2, Me.St>, +c: Maybe<&2, Me.St>, h: Same(a, b), g: Same(b, c)) -> Same(a, c):
  Equal.trans(Maybe<&2, Me.St>, a, b, c, h, g)

def first.run(+vs: Xs(), +bs: Mm.Buffers, +l: Nat, +r: Maybe<&2, Me.St>, h: Same(Run(W.Whole(W.En()), l, vs, bs), r)) -> Same(Run(G.Group.slice(T.First()), l, vs, bs), r):
  %W.whole.is() : Same(Run(_, l, vs, bs), r)
  h

# Without an offer
# ----------------

def Nothing(+x: U32) -> Data:
  K.P2({A.Free(x) == False{} : Bool}, {A.Open(x) == 0n : Nat})

def nothing.pick(c: Bool, +w: U32, h: Nothing(w)) -> Nothing(Bool.pick(U32, c, w, 0)):
  match c:
    case True{}:
      h
    case False{}:
      ({==}, {==})

def nothing.at(+xs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +w: U32, +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), n: Nothing(w), h: Sw.Word.at(xs, 0n, l, bs, two, b, e)) -> Nothing(Gr.Nth(l, xs)):
  match h:
    case (+v, (s, c)):
      %Equal.sym(U32, Gr.Nth(l, xs), Bt.Counted(v, e), c) : Nothing(_)
      %K.some.inj(U32, w, v, Equal.trans(Maybe<&2, U32>, Some{w}, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{v}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{w}, hw), s)) : Nothing(Bt.Counted(_, e))
      nothing.pick(U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), w, n)

def nothing.of(q: Bool, +xs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +w: U32, +hw: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), n: Nothing(w), sh: Bt.Shown(xs, 0n, bs, two, b, e), +e1: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}) -> Nothing(Gr.Nth(l, xs)):
  match q:
    case True{}:
      nothing.at(xs, bs, l, two, b, e, w, hw, n, Sw.word.at(l, xs, 0n, bs, two, b, e, sh, K.lt.le(l, List.length(&2, U32, xs), e1)))
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, W.nth.out(l, xs, K.lt.not(l, List.length(&2, U32, xs), e1))) : Nothing(_)
      ({==}, {==})

def marked.none(+g: Nat, +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, z: {g == 0n : Nat}, mk: {Bt.Marked(g, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {bs == cs : Mm.Buffers}:
  K.some.inj(Mm.Buffers, bs, cs, (%z : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; mk))

def zero.of(n: Nat, h: {Bool.not(Nat.is_eq(n, 0n)) == False{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.ft({1n+p == 0n : Nat}, h)

def free.none(+x: U32, h: {A.Free(x) && Bool.not(Nat.is_eq(A.Open(x), 0n)) == False{} : Bool}, f: {A.Free(x) == True{} : Bool}) -> {A.Open(x) == 0n : Nat}:
  zero.of(A.Open(x), (%f : {_ && Bool.not(Nat.is_eq(A.Open(x), 0n)) == False{} : Bool}; h))

def no.free(y: Bool, +q: Bool) -> {y && (False{} && q) == False{} : Bool}:
  match y:
    case True{}:
      {==}
    case False{}:
      {==}

def but.self(+ks: Xs(), +vs: Xs()) -> Bt.Vars.but(ks, vs, vs):
  +i => +h => {==}

def but.join(+ks: Xs(), +us: Xs(), +vs: Xs(), +ws: Xs(), a: Bt.Vars.but(ks, us, vs), b: Bt.Vars.but(ks, vs, ws)) -> Bt.Vars.but(ks, us, ws):
  +i => +h => Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), b(i)(h), a(i)(h))

# What stays known
# ----------------

def Kp(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32) -> L.Sets():
  Con{L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, Con{L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Con{L.Known{Ma.Two(), Gr.U(two)}, Con{L.Known{G.Bank(), Me.Bit(b)},
    Con{L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, Con{L.Known{G.Aside(), p}, Q.Known(l, xs)}}}}}}

def kp.of(+vs: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, h: L.Has.all(Con{L.Known{G.Aside(), p}, Gi.Kn(l, two, b, xs, f)}, vs)) -> L.Has.all(Kp(l, two, b, xs, p), vs):
  match h:
    case (a, (ba, (re, (tw, (bk, (j, (_, q))))))):
      (ba, (re, (tw, (bk, (j, (a, q))))))

def kp.give(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32) -> L.Sets.not(Kp(l, two, b, xs, p), Bt.Give.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

def kp.t2(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32) -> L.Sets.not(Kp(l, two, b, xs, p), [G.T2()]):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

def kp.two(+ws: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32, h: L.Has.all(Kp(l, two, b, xs, p), ws)) -> L.Has.all(W.Kn2(l, p, xs), ws):
  match h:
    case (_, (_, (_, (_, (_, (a, q)))))):
      (a, q)

def kp.board(+ws: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32, h: L.Has.all(Kp(l, two, b, xs, p), ws)) -> Bt.Board.read(ws, xs):
  match h:
    case (_, (_, (_, (_, (j, (_, (_, (f1, (f2, (a1, (a2, (b1, (b2, (c1, (c2, _))))))))))))))):
      (j, ((f1, f2), ((a1, a2), ((b1, b2), (c1, c2)))))

def Kf(+l: Nat, +two: Nat, +b: Bool) -> L.Sets():
  [L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}]

def kf.of(+ws: Xs(), +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32, h: L.Has.all(Kp(l, two, b, xs, p), ws)) -> L.Has.all(Kf(l, two, b), ws):
  match h:
    case (ba, (re, (tw, (bk, _)))):
      (ba, (re, (tw, (bk, Unit{}))))

# The search and the record
# -------------------------

# what the search needs
def Pre(+us: Xs(), +l: Nat, +xs: Xs()) -> Data:
  K.P2(L.Room(us), K.P2(Li.Le(List.length(&2, U32, xs), 64n), K.P2(Bt.Board.read(us, xs), K.P2(Bt.Vars.has(us, G.T2(), Gr.U(A.Frees(A.First(l, xs)))), K.P2(A.Yes(A.Free(Gr.Nth(l, xs))), Li.Le(1n+A.Frees(A.First(l, xs)), A.Opens(xs)))))))

def search(+us: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), h: Pre(us, l, xs)) -> Fs.Done(Gr.U(l), l, us, bs, xs):
  match h:
    case (ro, (g, (bo, (t, (fr, o))))):
      Fs.finds.of(us, bs, l, xs, g, ro, bo, t, fr, o)

def search.one(+us: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), +zs: Xs(), +i: U32, +x: U32, +run: Same(Run(G.Bits.find(), l, us, bs), Some{Me.St{zs, bs}}), +h: Bt.Vars.has(us, i, x), +n: {Bt.Numbers.has(Bt.Find.vars(), i) == False{} : Bool}, o: Fs.Done(Gr.U(l), l, us, bs, xs)) -> Bt.Vars.has(zs, i, x):
  match o:
    case (+ys, (_, (_, (_, (_, (go, (_, (_, but)))))))):
      %W.one.end(Run(G.Bits.find(), l, us, bs), ys, zs, bs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(Bt.Find.vars(), us, ys, i, x, but, h, n)

def search.keep(kp: L.Sets(), +us: Xs(), +bs: Mm.Buffers, +l: Nat, +xs: Xs(), +zs: Xs(), +pre: Pre(us, l, xs), +run: Same(Run(G.Bits.find(), l, us, bs), Some{Me.St{zs, bs}}), h: L.Has.all(kp, us), n: L.Sets.not(kp, Bt.Find.vars())) -> L.Has.all(kp, zs):
  match kp h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h1, h2} Tuple{n1, n2}:
      (search.one(us, bs, l, xs, zs, i, x, run, h1, n1, search(us, bs, l, xs, pre)), search.keep(rest, us, bs, l, xs, zs, pre, run, h2, n2))

def rec.next(+k: Nat) -> {Gr.U(1n+k) == U32.add(Gr.U(k), 1) : U32}:
  Equal.trans(U32, Gr.U(1n+k), U32.add(1, Gr.U(k)), U32.add(Gr.U(k), 1), Gr.nat(1n, k), Gr.eq(Nil{}, [1, Gr.U(k)], Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{0n}}, {==}))

def rec.place(+base: U32, +j: Nat, +two: Nat, +b: Bool, +k: Nat, +sj: S.Small(j)) -> {P.Board(base, Gr.U(j), two, b, U32.add(Gr.U(k), 1)) == P.At(j, two, Bt.Place(b, 1n+k)) : U32}:
  %rec.next(k) : {P.Board(base, Gr.U(j), two, b, _) == P.At(j, two, Bt.Place(b, 1n+k)) : U32}
  P.board(base, j, two, b, 1n+k, sj)

def Kr(+l: Nat, +two: Nat, +b: Bool, +j: Nat, +k: Nat) -> L.Sets():
  Con{L.Known{G.T2(), Gr.U(k)}, Con{L.Known{G.J(), Gr.U(j)}, Kf(l, two, b)}}

def rec(+zs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +j: Nat, +k: Nat, +a: U32, +d: Sh.Code, +r: L.Room(zs), +kn: L.Has.all(Kr(l, two, b, j, k), zs), +sj: S.Small(j), +sl: Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), a)) ->
    Same(Run(W.Take(d), l, zs, bs), Run(d, l, Me.With(U32, zs, G.T(), 0, a), bs)):
  +us = Kr(l, two, b, j, k)
  +ba = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  %L.selfs(us, zs, kn) : Same(Run(W.Take(d), l, _, bs), Run(d, l, Me.With(U32, _, G.T(), 0, a), bs))
  L.set(G.T(), W.Rec.exp(), d, Gr.U(l), us, zs, bs, a, r, {==}, P.read.at(bs, P.Board(ba, Gr.U(j), two, b, U32.add(Gr.U(k), 1)), P.At(j, two, Bt.Place(b, 1n+k)), a, rec.place(ba, j, two, b, k, sj), sl))

# from the state us, after the third question, into Enter
def Found(+us: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: Xs(), +d: Sh.Code) -> Type:
  Sigma<Xs(), ws => Sigma<Nat, j => Sigma<Nat, k => A.Takes(xs, l, j, k) & Bt.Vars.but(Bt.Find.vars(), us, ws) &
    (@+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), a) -> Same(Run(W.Search(d), l, us, bs), Run(d, l, Me.With(U32, ws, G.T(), 0, a), bs)))>>>

def found.of(+us: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: Xs(), +d: Sh.Code, +r: L.Room(us), +pre: Pre(us, l, xs), +kf: L.Has.all(Kf(l, two, b), us), +len: Li.Le(List.length(&2, U32, xs), 64n), o: Fs.Done(Gr.U(l), l, us, bs, xs)) -> Found(us, bs, two, l, b, xs, d):
  match o:
    case (+zs, (+j, (+k, (tk, (+inn, (+go, (+hj, (+ht, but)))))))):
      +m = List.length(&2, U32, xs)
      +sj = {K.le.trans(j, m, 448n, K.le.trans(j, 1n+j, m, K.le.succ(j, j, K.le.refl(j)), K.lt.le(j, m, inn)), K.le.trans(m, 64n, 448n, len, {==})) : S.Small(j)}
      +rz = {Ro.room(G.Bits.find(), Gr.U(l), 0, 0, us, bs, zs, bs, r, go) : L.Room(zs)}
      +kz = {search.keep(Kf(l, two, b), us, bs, l, xs, zs, pre, go, kf, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : L.Has.all(Kf(l, two, b), zs)}
      (zs, (j, (k, (tk, (but, +a => +sl => join(Run(W.Search(d), l, us, bs), Run(W.Take(d), l, zs, bs), Run(d, l, Me.With(U32, zs, G.T(), 0, a), bs),
        L.seq(G.Bits.find(), W.Take(d), Gr.U(l), us, bs, zs, bs, go), rec(zs, bs, l, two, b, j, k, a, d, rz, (ht, (hj, kz)), sj, sl)))))))

# After Given
# -----------

# what is known behind Given, in ws and cs
def Aft(+vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32) -> Data:
  K.P2(L.Room(ws), K.P2(L.Has.all(Kp(l, two, b, xs, p), ws), K.P2(Li.Le(List.length(&2, U32, xs), 64n), K.P2(Li.Le(1n+l, 64n), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l)))),
    K.P2(Same(Run(W.Whole(W.En()), l, vs, bs), Run(W.Ask1(W.En()), l, ws, cs)), K.P2({A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>})))))))

def Ways(+l: Nat, +ws: Xs(), +cs: Mm.Buffers, +y: Bool, +x: Bool) -> Maybe<&2, Me.St>:
  L.Branch(y && x, Ma.Let(G.T2(), W.Before.exp(), W.Ask2(W.En())), Ma.End(), Gr.U(l), ws, cs)

# the second question, with its answer
def asked(+ws: Xs(), +cs: Mm.Buffers, +l: Nat, +p: U32, +xs: Xs(), +y: Bool, +x: Bool, +r: L.Room(ws), +kn: L.Has.all(W.Kn2(l, p, xs), ws), +len: Li.Le(List.length(&2, U32, xs), 64n), +l64: Li.Le(1n+l, 64n), +ey: {W.Lent.is(l, p) == y : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == x : Bool}) ->
    Same(Run(W.Ask1(W.En()), l, ws, cs), Ways(l, ws, cs, y, x)):
  %ey : Same(Run(W.Ask1(W.En()), l, ws, cs), Ways(l, ws, cs, _, x))
  %ex : Same(Run(W.Ask1(W.En()), l, ws, cs), Ways(l, ws, cs, W.Lent.is(l, p), _))
  W.ask.free(ws, cs, l, p, xs, W.En(), r, kn, Q.answers(l, ws, cs, xs, len, l64))

def stays(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +f: Nat, +xs: Xs(), +ws: Xs(), run: Same(Run(W.Whole(W.En()), l, vs, bs), Some{Me.St{ws, cs}}), fc: Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l)))), but: Bt.Vars.but(T.First.vars(), vs, ws)) -> T.Stays(vs, bs, cs, l, f, xs):
  (ws, (first.run(vs, bs, l, Some{Me.St{ws, cs}}, run), (fc, but)))

# it is not free, or takes no work
def aft.no(+vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, +y: Bool, +x: Bool, a: Aft(vs, bs, ws, cs, l, two, b, xs, f, p), but: Bt.Vars.but(T.First.vars(), vs, ws),
    +ey: {W.Lent.is(l, p) == y : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == x : Bool}, +no: {y && x == False{} : Bool}) -> T.Stays(vs, bs, cs, l, f, xs):
  match a:
    case (r, (+kp, (len, (l64, (fc, (go, _)))))):
      stays(vs, bs, cs, l, f, xs, ws, join(Run(W.Whole(W.En()), l, vs, bs), Run(W.Ask1(W.En()), l, ws, cs), Some{Me.St{ws, cs}}, go,
        (%no : Same(Run(W.Ask1(W.En()), l, ws, cs), L.Branch(_, Ma.Let(G.T2(), W.Before.exp(), W.Ask2(W.En())), Ma.End(), Gr.U(l), ws, cs)); asked(ws, cs, l, p, xs, y, x, r, kp.two(ws, l, two, b, xs, p, kp), len, l64, ey, ex))), fc, but)

def T2.new(+l: Nat, +xs: Xs()) -> L.Sets():
  [L.Known{G.T2(), Gr.U(A.Frees(A.First(l, xs)))}]

# the variables behind the third question
def third(+l: Nat, +p: U32, +xs: Xs(), +ws: Xs()) -> Xs():
  L.Puts(W.Kn3(l, p, xs), ws)

def third.but(+ks: Xs(), +l: Nat, +p: U32, +xs: Xs(), +ws: Xs(), +r: L.Room(ws), +kn: L.Has.all(W.Kn2(l, p, xs), ws), +a: L.Yes(L.Sets.of(T2.new(l, xs), ks))) -> Bt.Vars.but(ks, ws, third(l, p, xs, ws)):
  L.but.known(T2.new(l, xs), W.Kn2(l, p, xs), ks, ws, r, kn, {==}, a)

def Third(+ws: Xs(), +cs: Mm.Buffers, +l: Nat, +p: U32, +xs: Xs(), +q: Bool) -> Maybe<&2, Me.St>:
  L.Branch(q, W.Search(W.En()), Ma.End(), Gr.U(l), third(l, p, xs, ws), cs)

def pre.of(+l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +p: U32, +ws: Xs(), +r: L.Room(ws), +kn: L.Has.all(W.Kn2(l, p, xs), ws), +len: Li.Le(List.length(&2, U32, xs), 64n), +ex: {A.Free(Gr.Nth(l, xs)) == True{} : Bool}, +eq: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool},
    +kz: L.Has.all(Kp(l, two, b, xs, p), third(l, p, xs, ws))) -> Pre(third(l, p, xs, ws), l, xs):
  (L.room.puts(W.Kn3(l, p, xs), ws, r), (len, (kp.board(third(l, p, xs, ws), l, two, b, xs, p, kz), (L.knows(W.Kn3(l, p, xs), ws, G.T2(), Gr.U(A.Frees(A.First(l, xs))), r, {==}, {==}), (ex, K.lt.le(A.Frees(A.First(l, xs)), A.Opens(xs), eq))))))

def enters(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: Xs(), +us: Xs(), +go: Same(Run(W.Whole(W.En()), l, vs, bs), Run(W.Search(W.En()), l, us, bs)), but: Bt.Vars.but(T.First.vars(), vs, us), o: Found(us, bs, two, l, b, xs, W.En())) -> T.Enters(vs, bs, two, l, b, xs):
  match o:
    case (+zs, (+j, (+k, (tk, (+b2, run))))):
      (zs, (j, (k, (tk, (but.join(T.First.vars(), vs, us, zs, but, L.but.wide(Bt.Find.vars(), T.First.vars(), us, zs, {==}, b2)),
        +a => +sl => first.run(vs, bs, l, Run(W.En(), l, Me.With(U32, zs, G.T(), 0, a), bs), join(Run(W.Whole(W.En()), l, vs, bs), Run(W.Search(W.En()), l, us, bs), Run(W.En(), l, Me.With(U32, zs, G.T(), 0, a), bs), go, run(a)(sl))))))))

# it is free and takes work. q: is there an offer for it
def aft.yes(q: Bool, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, a: Aft(vs, bs, ws, cs, l, two, b, xs, f, p), but: Bt.Vars.but(T.First.vars(), vs, ws),
    +ey: {W.Lent.is(l, p) == True{} : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == True{} : Bool}, +eq: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == q : Bool}) -> T.Outcome(q, vs, bs, cs, two, l, b, f, xs):
  match q a:
    case True{} Tuple{+r, (+kp, (+len, (+l64, (_, (+go, (fine, mk))))))}:
      +kn = kp.two(ws, l, two, b, xs, p, kp)
      +us = third(l, p, xs, ws)
      +kz = {L.keep.known(Kp(l, two, b, xs, p), T2.new(l, xs), W.Kn2(l, p, xs), [G.T2()], ws, r, kn, {==}, {==}, kp, kp.t2(l, two, b, xs, p)) : L.Has.all(Kp(l, two, b, xs, p), us)}
      +ro = {L.room.puts(W.Kn3(l, p, xs), ws, r) : L.Room(us)}
      +pre = {pre.of(l, two, b, xs, p, ws, r, kn, len, ex, eq, kz) : Pre(us, l, xs)}
      +an = {join(Run(W.Whole(W.En()), l, vs, bs), Run(W.Ask1(W.En()), l, ws, cs), Third(ws, cs, l, p, xs, True{}), go,
        join(Run(W.Ask1(W.En()), l, ws, cs), Ways(l, ws, cs, True{}, True{}), Third(ws, cs, l, p, xs, True{}), asked(ws, cs, l, p, xs, True{}, True{}, r, kn, len, l64, ey, ex),
          (%eq : Same(Ways(l, ws, cs, True{}, True{}), Third(ws, cs, l, p, xs, _)); W.ask.offer(ws, cs, l, p, xs, W.En(), r, kn, len, Q.answers(l, ws, cs, xs, len, l64))))) : Same(Run(W.Whole(W.En()), l, vs, bs), Run(W.Search(W.En()), l, us, cs))}
      +sm = {marked.none(A.Gives(xs, l), f, bs, cs, two, l, W.none.given(xs, l, free.none(Gr.Nth(l, xs), fine, ex)), mk) : {bs == cs : Mm.Buffers}}
      +gs = {(%Equal.sym(Mm.Buffers, bs, cs, sm) : Same(Run(W.Whole(W.En()), l, vs, bs), Run(W.Search(W.En()), l, us, _)); an) : Same(Run(W.Whole(W.En()), l, vs, bs), Run(W.Search(W.En()), l, us, bs))}
      enters(vs, bs, two, l, b, xs, us, gs, but.join(T.First.vars(), vs, ws, us, but, third.but(T.First.vars(), l, p, xs, ws, r, kn, {==})),
        found.of(us, bs, two, l, b, xs, W.En(), ro, pre, kf.of(us, l, two, b, xs, p, kz), len, search(us, bs, l, xs, pre)))
    case False{} Tuple{+r, (+kp, (+len, (+l64, (fc, (+go, _)))))}:
      +kn = kp.two(ws, l, two, b, xs, p, kp)
      +us = third(l, p, xs, ws)
      stays(vs, bs, cs, l, f, xs, us, join(Run(W.Whole(W.En()), l, vs, bs), Run(W.Ask1(W.En()), l, ws, cs), Third(ws, cs, l, p, xs, False{}), go,
        join(Run(W.Ask1(W.En()), l, ws, cs), Ways(l, ws, cs, True{}, True{}), Third(ws, cs, l, p, xs, False{}), asked(ws, cs, l, p, xs, True{}, True{}, r, kn, len, l64, ey, ex),
          (%eq : Same(Ways(l, ws, cs, True{}, True{}), Third(ws, cs, l, p, xs, _)); W.ask.offer(ws, cs, l, p, xs, W.En(), r, kn, len, Q.answers(l, ws, cs, xs, len, l64))))),
        L.keep.one([G.T2()], ws, us, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l))), third.but([G.T2()], l, p, xs, ws, r, kn, {==}), fc, {==}), but.join(T.First.vars(), vs, ws, us, but, third.but(T.First.vars(), l, p, xs, ws, r, kn, {==})))

def aft(y: Bool, x: Bool, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, +a: Aft(vs, bs, ws, cs, l, two, b, xs, f, p), but: Bt.Vars.but(T.First.vars(), vs, ws),
    +ey: {W.Lent.is(l, p) == y : Bool}, +ex: {A.Free(Gr.Nth(l, xs)) == x : Bool}) -> T.Outcome(y && (x && Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))), vs, bs, cs, two, l, b, f, xs):
  match y x:
    case True{} True{}:
      aft.yes(Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)), vs, bs, ws, cs, l, two, b, xs, f, p, a, but, ey, ex, {==})
    case True{} False{}:
      aft.no(vs, bs, ws, cs, l, two, b, xs, f, p, True{}, False{}, a, but, ey, ex, {==})
    case False{} +x:
      aft.no(vs, bs, ws, cs, l, two, b, xs, f, p, False{}, x, a, but, ey, ex, {==})

# The first question
# ------------------

def fine.of(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w), +t: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool},
    +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, +ws: Xs(), +run: Same(Run(Gi.Code(), l, vs, bs), Some{Me.St{ws, cs}}), +fc: Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l)))), h: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w)) -> Aft(vs, bs, ws, cs, l, two, b, xs, f, p):
  match h:
    case (+r, ((+ap, +kn), (+len, (+l64, (_, (+hw, (_, (_, +mk)))))))):
      +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), l64), {==}) : S.Small(l)}
      (Ro.room(Gi.Code(), Gr.U(l), 0, 0, vs, bs, ws, cs, r, run), (W.given.keep(Kp(l, two, b, xs, p), vs, bs, cs, l, two, b, e, xs, f, p, w, a, ws, run, kp.of(vs, l, two, b, xs, f, p, (ap, kn)), kp.give(l, two, b, xs, p)), (len, (l64, (fc,
        (join(Run(W.Whole(W.En()), l, vs, bs), Run(G.Seq(Gi.Code(), W.Ask1(W.En())), l, vs, bs), Run(W.Ask1(W.En()), l, ws, cs),
          (%t : Same(Run(W.Whole(W.En()), l, vs, bs), L.Branch(_, G.Seq(Gi.Code(), W.Ask1(W.En())), Ma.End(), Gr.U(l), vs, bs)); W.some(vs, bs, l, two, b, xs, f, w, W.En(), r, kn, W.words(vs, bs, l, two, b, sl, w, hw))),
          L.seq(Gi.Code(), W.Ask1(W.En()), Gr.U(l), vs, bs, ws, cs, run)), (fine, mk)))))))

def shows(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w), +t: {U32.is_ne(U32.and(w, 29), 0) == True{} : Bool},
    +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, o: Gi.Out(vs, bs, cs, l, f, A.Gives(xs, l))) -> T.Outcome(T.Goes(xs, l, p), vs, bs, cs, two, l, b, f, xs):
  match o:
    case (+ws, (+run, (+fc, but))):
      aft(W.Lent.is(l, p), A.Free(Gr.Nth(l, xs)), vs, bs, ws, cs, l, two, b, xs, f, p, fine.of(vs, bs, cs, l, two, b, e, xs, f, p, w, a, t, fine, ws, run, fc, a), L.but.wide(Bt.Give.vars(), T.First.vars(), vs, ws, {==}, but), {==}, {==})

# it shows nothing itself: neither free nor with an offer
def quiet.end(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +xs: Xs(), +f: Nat, +p: U32, +fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), +mk: {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>},
    run: Same(Run(W.Whole(W.En()), l, vs, bs), Some{Me.St{vs, bs}}), n: Nothing(Gr.Nth(l, xs))) -> T.Outcome(T.Goes(xs, l, p), vs, bs, cs, two, l, b, f, xs):
  match n:
    case (+nf, +no):
      +g = A.Gives(xs, l)
      +z = {W.none.given(xs, l, no) : {A.Gives(xs, l) == 0n : Nat}}
      +q = Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))
      %Equal.sym(Bool, A.Free(Gr.Nth(l, xs)), False{}, nf) : T.Outcome(W.Lent.is(l, p) && (_ && q), vs, bs, cs, two, l, b, f, xs)
      %Equal.sym(Bool, W.Lent.is(l, p) && (False{} && q), False{}, no.free(W.Lent.is(l, p), q)) : T.Outcome(_, vs, bs, cs, two, l, b, f, xs)
      stays(vs, bs, cs, l, f, xs, vs, (%marked.none(g, f, bs, cs, two, l, z, mk) : Same(Run(W.Whole(W.En()), l, vs, bs), Some{Me.St{vs, _}}); run),
        (%Equal.sym(Nat, g, 0n, z) : Bt.Vars.has(vs, G.Fc(), Gr.U(Nat.add(f, _))); %Equal.sym(Nat, Nat.add(f, 0n), f, K.add.zero(f)) : Bt.Vars.has(vs, G.Fc(), Gr.U(_)); fc), but.self(T.First.vars(), vs))

def quietly(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w), +t: {U32.is_ne(U32.and(w, 29), 0) == False{} : Bool}) -> T.Outcome(T.Goes(xs, l, p), vs, bs, cs, two, l, b, f, xs):
  match a:
    case (+r, ((_, +kn), (_, (+l64, (_, (+hw, (_, (+sh, +mk)))))))):
      +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), l64), {==}) : S.Small(l)}
      quiet.end(vs, bs, cs, l, two, b, xs, f, p, fc, mk,
        (%t : Same(Run(W.Whole(W.En()), l, vs, bs), L.Branch(_, G.Seq(Gi.Code(), W.Ask1(W.En())), Ma.End(), Gr.U(l), vs, bs)); W.some(vs, bs, l, two, b, xs, f, w, W.En(), r, kn, W.words(vs, bs, l, two, b, sl, w, hw))),
        nothing.of(Nat.is_lt(l, List.length(&2, U32, xs)), xs, bs, l, two, b, e, w, hw, W.quiet(w, t), sh, {==}))

def works.if(t: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +p: U32, +w: U32, +fc: Bt.Vars.has(vs, G.Fc(), Gr.U(f)), +a: W.All(vs, bs, cs, l, two, b, e, xs, f, p, w),
    +fine: {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}, +e1: {U32.is_ne(U32.and(w, 29), 0) == t : Bool}) -> T.Outcome(T.Goes(xs, l, p), vs, bs, cs, two, l, b, f, xs):
  match t:
    case True{}:
      shows(vs, bs, cs, l, two, b, e, xs, f, p, w, a, e1, fine, W.given(vs, bs, cs, l, two, b, e, xs, f, p, w, a))
    case False{}:
      quietly(vs, bs, cs, l, two, b, e, xs, f, p, w, fc, a, e1)

def works() -> T.Works():
  +vs => +bs => +cs => +two => +l => +b => +e => +xs => +f => +p => +w => +len => +l64 => +o4 => +fine => +k => +bo => +fc => +ap => +sh => +hw => +mk =>
    works.if(U32.is_ne(U32.and(w, 29), 0), vs, bs, cs, l, two, b, e, xs, f, p, w, fc,
      (Fs.room(vs, bs, two, l, b, e, k), ((ap, Gi.known(vs, bs, l, two, b, e, xs, f, k, bo, fc)), (len, (K.lt.le(l, 64n, l64), (o4, (hw, (Gi.epoch(vs, bs, l, two, b, e, k), (sh, mk)))))))), fine, {==})
