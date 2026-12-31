import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/max.bend as Mx
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./operand.bend as O
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C
import ./search.bend as S
import ./lets.bend as L
import ./find.bend as F
import ./finds.bend as Fs
import ./questions.bend as Q
import ./places.bend as P
import ./words_board.bend as Wb

# A lane marks the offers that others take
# ========================================

def Xs() -> Data:
  List<&2, U32>

def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

# One mark
# --------

def One() -> Sh.Code:
  Ma.Put(0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Add(G.K(65), Ma.Shl(G.V(G.Fc()), 1)))), G.K(1), Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End()))

def Mark(+i: U32) -> Sh.Code:
  G.When(Ma.Lt(G.K(i), G.V(G.KL())), One())

# g: how many to mark; f: the number of the next entry
def Known(+l: Nat, +two: Nat, +g: Nat, +f: Nat) -> L.Sets():
  [L.Known{G.Fc(), Gr.U(f)}, L.Known{G.KL(), Gr.U(g)}, L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

def At(+vs: Xs(), +l: Nat, +two: Nat, +g: Nat, +f: Nat) -> Data:
  K.P2(L.Room(vs), L.Has.all(Known(l, two, g, f), vs))

# the code c marks n entries from the number f on
def Marks(+c: Sh.Code, +n: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & At(ws, l, two, g, Nat.add(n, f)) & Bt.Vars.but([G.Fc()], vs, ws)>

def place(+l: Nat, +two: Nat, +f: Nat) -> {Some{U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), U32.add(65, O.Left(Gr.U(f), 1n))))} == Some{P.At(l, two, Nat.add(65n, Nat.double(f)))} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(65, O.Left(Gr.U(f), 1n)), Gr.U(Nat.add(65n, Nat.double(f))), P.twice(65n, f)) :
    {Some{U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), _))} == Some{P.At(l, two, Nat.add(65n, Nat.double(f)))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(Nat.add(65n, Nat.double(f))))), P.At(l, two, Nat.add(65n, Nat.double(f))), P.own(l, two, Nat.add(65n, Nat.double(f))))

def next(+f: Nat) -> {Some{U32.add(Gr.U(f), 1)} == Some{Gr.U(1n+f)} : Maybe<&2, U32>}:
  %K.add.comm(f, 1n) : {Some{U32.add(Gr.U(f), 1)} == Some{Gr.U(_)} : Maybe<&2, U32>}
  %Equal.sym(U32, Gr.U(Nat.add(f, 1n)), U32.add(Gr.U(f), Gr.U(1n)), Gr.nat(f, 1n)) : {Some{U32.add(Gr.U(f), 1)} == Some{_} : Maybe<&2, U32>}
  {==}

def at.puts(+us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +g: Nat, +f: Nat, +r: L.Room(vs), +o: L.Yes(L.Sets.ok(us)), a: {L.Look(us, vs, G.Fc()) == Some{Gr.U(f)} : Maybe<&2, U32>}, b: {L.Look(us, vs, G.KL()) == Some{Gr.U(g)} : Maybe<&2, U32>},
    c: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>}, d: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}) -> At(L.Puts(us, vs), l, two, g, f):
  (L.room.puts(us, vs, r), (L.knows(us, vs, G.Fc(), Gr.U(f), r, o, a), (L.knows(us, vs, G.KL(), Gr.U(g), r, o, b), (L.knows(us, vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, o, c), (L.knows(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), r, o, d), Unit{})))))

def mark.yes(+c: Sh.Code, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, g, f), vs), +w: {Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1) == Some{cs} : Maybe<&2, Mm.Buffers>},
    +run: {Me.Code.run(c, Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) == Me.Code.run(One(), Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) : Maybe<&2, Me.St>}) -> Marks(c, 1n, l, two, g, f, vs, bs, cs):
  +us = Known(l, two, g, f)
  +n = Gr.U(l)
  +new : L.Sets() = [L.Known{G.Fc(), Gr.U(1n+f)}]
  +ws = L.Puts(new, L.Puts(us, vs))
  +d = Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End())
  (ws, ((%L.selfs(us, vs, kn) : {Me.Code.run(c, n, 0, 0, _, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>};
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(c, n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(One(), n, 0, 0, L.Puts(us, vs), bs), Some{Me.St{ws, cs}}, run,
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(One(), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(d, n, 0, 0, L.Puts(us, vs), cs), Some{Me.St{ws, cs}},
          L.put(0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Add(G.K(65), Ma.Shl(G.V(G.Fc()), 1)))), G.K(1), d, n, us, vs, bs, P.At(l, two, Nat.add(65n, Nat.double(f))), 1, cs, r, {==}, place(l, two, f), {==}, w),
          L.set(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End(), n, us, vs, cs, Gr.U(1n+f), r, {==}, next(f))))),
    (at.puts(Con{L.Known{G.Fc(), Gr.U(1n+f)}, us}, vs, l, two, g, 1n+f, r, {==}, {==}, {==}, {==}, {==}),
      (%Equal.sym(Xs(), L.Puts(us, vs), vs, L.selfs(us, vs, kn)) : Bt.Vars.but([G.Fc()], vs, L.Puts(new, _)); L.but(new, [G.Fc()], vs, r, {==}, {==})))))

def mark.no(+c: Sh.Code, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, g, f), vs),
    +run: {Me.Code.run(c, Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) == Some{Me.St{L.Puts(Known(l, two, g, f), vs), bs}} : Maybe<&2, Me.St>}) -> Marks(c, 0n, l, two, g, f, vs, bs, bs):
  +us = Known(l, two, g, f)
  (vs, ((%L.selfs(us, vs, kn) : {Me.Code.run(c, Gr.U(l), 0, 0, _, bs) == Some{Me.St{_, bs}} : Maybe<&2, Me.St>}; run), ((r, kn), L.but.same([G.Fc()], vs))))

# Four marks at most
# ------------------

# the code c marks what is still to mark but one, m. After it q are to mark
def Went(+c: Sh.Code, +m: Nat, +q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => Sigma<Mm.Buffers, ds => Sigma<Nat, h => {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} & At(ws, l, two, g, h) &
    {Bt.Marked(q, h, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} & {Nat.add(q, h) == Nat.add(m, f) : Nat} & Bt.Vars.but([G.Fc()], vs, ws)>>>

def went.yes(+c: Sh.Code, +q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +w: {Bt.Marked(q, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, m: Marks(c, 1n, l, two, g, f, vs, bs, ds)) ->
    Went(c, 1n+q, q, l, two, g, f, vs, bs, cs):
  match m:
    case (+ws, (run, (at, but))):
      (ws, (ds, (1n+f, (run, (at, (w, (K.add.succ(q, f), but)))))))

def split(m: Maybe<&2, Mm.Buffers>, +q: Nat, +f: Nat, +two: Nat, +l: Nat, +cs: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, ds => Bt.Marked(q, 1n+f, ds, two, l)) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    Sigma<Mm.Buffers, ds => {m == Some{ds} : Maybe<&2, Mm.Buffers>} & {Bt.Marked(q, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>:
  match m:
    case None{}:
      K.none.some(Mm.Buffers, (Sigma<Mm.Buffers, ds => {None{} == Some{ds} : Maybe<&2, Mm.Buffers>} & {Bt.Marked(q, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>), cs, h)
    case Some{+ds}:
      (ds, ({==}, h))

def went.split(+c: Sh.Code, +q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, g, f), vs),
    +run: {Me.Code.run(c, Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) == Me.Code.run(One(), Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) : Maybe<&2, Me.St>},
    s: Sigma<Mm.Buffers, ds => {Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1) == Some{ds} : Maybe<&2, Mm.Buffers>} & {Bt.Marked(q, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>) -> Went(c, 1n+q, q, l, two, g, f, vs, bs, cs):
  match s:
    case (+ds, (+w, +more)):
      went.yes(c, q, l, two, g, f, vs, bs, cs, ds, more, mark.yes(c, l, two, g, f, vs, bs, ds, r, kn, w, run))

def went.no(+c: Sh.Code, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, h: {Bt.Marked(0n, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, m: Marks(c, 0n, l, two, g, f, vs, bs, bs)) -> Went(c, 0n, 0n, l, two, g, f, vs, bs, cs):
  match m:
    case (+ws, (run, (at, but))):
      (ws, (bs, (f, (run, (at, (h, ({==}, but)))))))

def sub.next(g: Nat, i: Nat, h: Li.Le(1n+i, g)) -> {Nat.sub(g, i) == 1n+Nat.sub(g, 1n+i) : Nat}:
  match g i:
    case 0n +i:
      K.ff({Nat.sub(0n, i) == 1n+Nat.sub(0n, 1n+i) : Nat}, h)
    case 1n+(+g) 0n:
      Equal.cong(Nat, Nat, n => 1n+n, g, Nat.sub(g, 0n), Equal.sym(Nat, Nat.sub(g, 0n), g, K.sub.zero(g)))
    case 1n+(+g) 1n+(+i):
      sub.next(g, i, h)

def step.if(b: Bool, +i: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, g, f), vs), +e: {Nat.is_lt(i, g) == b : Bool},
    +run: {Me.Code.run(Mark(Gr.U(i)), Gr.U(l), 0, 0, L.Puts(Known(l, two, g, f), vs), bs) == L.Branch(b, One(), Ma.End(), Gr.U(l), L.Puts(Known(l, two, g, f), vs), bs) : Maybe<&2, Me.St>},
    h: {Bt.Marked(Nat.sub(g, i), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Went(Mark(Gr.U(i)), Nat.sub(g, i), Nat.sub(g, 1n+i), l, two, g, f, vs, bs, cs):
  match b:
    case True{}:
      +s = sub.next(g, i, K.lt.le(i, g, e))
      %Equal.sym(Nat, Nat.sub(g, i), 1n+Nat.sub(g, 1n+i), s) : Went(Mark(Gr.U(i)), _, Nat.sub(g, 1n+i), l, two, g, f, vs, bs, cs)
      went.split(Mark(Gr.U(i)), Nat.sub(g, 1n+i), l, two, g, f, vs, bs, cs, r, kn, run, split(Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1), Nat.sub(g, 1n+i), f, two, l, cs, (%s : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; h)))
    case False{}:
      +a = Wb.sub.none(g, i, K.lt.not(i, g, e))
      +c = Wb.sub.none(g, 1n+i, K.le.trans(g, i, 1n+i, K.lt.not(i, g, e), K.le.succ(i, i, K.le.refl(i))))
      %Equal.sym(Nat, Nat.sub(g, i), 0n, a) : Went(Mark(Gr.U(i)), _, Nat.sub(g, 1n+i), l, two, g, f, vs, bs, cs)
      %Equal.sym(Nat, Nat.sub(g, 1n+i), 0n, c) : Went(Mark(Gr.U(i)), 0n, _, l, two, g, f, vs, bs, cs)
      went.no(Mark(Gr.U(i)), l, two, g, f, vs, bs, cs, (%a : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; h), mark.no(Mark(Gr.U(i)), l, two, g, f, vs, bs, r, kn, run))

def step(+i: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +si: S.Small(i), +sg: S.Small(g), a: At(vs, l, two, g, f),
    h: {Bt.Marked(Nat.sub(g, i), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Went(Mark(Gr.U(i)), Nat.sub(g, i), Nat.sub(g, 1n+i), l, two, g, f, vs, bs, cs):
  match a:
    case (+r, +kn):
      +b = Nat.is_lt(i, g)
      step.if(b, i, l, two, g, f, vs, bs, cs, r, kn, {==},
        L.if(Ma.Lt(G.K(Gr.U(i)), G.V(G.KL())), One(), Ma.End(), Gr.U(l), Known(l, two, g, f), vs, bs, Me.Bit(b), b, r, {==}, Equal.cong(Bool, Maybe<&2, U32>, x => Some{Me.Bit(x)}, U32.is_lt(Gr.U(i), Gr.U(g)), b, F.lt.small(i, g, si, sg)), L.bit.ne(b)), h)

def went.join(+c: Sh.Code, +d: Sh.Code, +m: Nat, +p: Nat, +q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +h: Nat, +vs: Xs(), +us: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers,
    +run: {Me.Code.run(c, Gr.U(l), 0, 0, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +e: {Nat.add(p, h) == Nat.add(m, f) : Nat}, but: Bt.Vars.but([G.Fc()], vs, us), w: Went(d, p, q, l, two, g, h, us, ds, cs)) -> Went(G.Seq(c, d), m, q, l, two, g, f, vs, bs, cs):
  match w:
    case (+ws, (+es, (+k, (go, (at, (more, (+i, still))))))):
      (ws, (es, (k, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Seq(c, d), Gr.U(l), 0, 0, vs, bs), Me.Code.run(d, Gr.U(l), 0, 0, us, ds), Some{Me.St{ws, es}}, L.seq(c, d, Gr.U(l), vs, bs, us, ds, run), go), (at, (more,
        (Equal.trans(Nat, Nat.add(q, k), Nat.add(p, h), Nat.add(m, f), i, e), L.but.trans([G.Fc()], vs, us, ws, but, still))))))))

def went.then(+c: Sh.Code, +d: Sh.Code, +m: Nat, +p: Nat, +q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, w: Went(c, m, p, l, two, g, f, vs, bs, cs),
    next: @+us: Xs() -> @+ds: Mm.Buffers -> @+h: Nat -> At(us, l, two, g, h) -> {Bt.Marked(p, h, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Went(d, p, q, l, two, g, h, us, ds, cs)) -> Went(G.Seq(c, d), m, q, l, two, g, f, vs, bs, cs):
  match w:
    case (+us, (+ds, (+h, (run, (at, (more, (e, but))))))):
      went.join(c, d, m, p, q, l, two, g, f, h, vs, us, bs, ds, cs, run, e, but, next(us)(ds)(h)(at)(more))

def went.end(+q: Nat, +l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, a: At(vs, l, two, g, f), h: {Bt.Marked(q, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Went(Ma.End(), q, q, l, two, g, f, vs, bs, cs):
  (vs, (bs, (f, ({==}, (a, (h, ({==}, L.but.same([G.Fc()], vs))))))))

def Four() -> Sh.Code:
  G.Seq(Mark(0), G.Seq(Mark(1), G.Seq(Mark(2), G.Seq(Mark(3), Ma.End()))))

def four(+l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +sg: S.Small(g), a: At(vs, l, two, g, f), h: {Bt.Marked(Nat.sub(g, 0n), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    Went(Four(), Nat.sub(g, 0n), Nat.sub(g, 4n), l, two, g, f, vs, bs, cs):
  went.then(Mark(0), G.Seq(Mark(1), G.Seq(Mark(2), G.Seq(Mark(3), Ma.End()))), Nat.sub(g, 0n), Nat.sub(g, 1n), Nat.sub(g, 4n), l, two, g, f, vs, bs, cs, step(0n, l, two, g, f, vs, bs, cs, {==}, sg, a, h),
    +v1 => +b1 => +f1 => +a1 => +h1 => went.then(Mark(1), G.Seq(Mark(2), G.Seq(Mark(3), Ma.End())), Nat.sub(g, 1n), Nat.sub(g, 2n), Nat.sub(g, 4n), l, two, g, f1, v1, b1, cs, step(1n, l, two, g, f1, v1, b1, cs, {==}, sg, a1, h1),
      +v2 => +b2 => +f2 => +a2 => +h2 => went.then(Mark(2), G.Seq(Mark(3), Ma.End()), Nat.sub(g, 2n), Nat.sub(g, 3n), Nat.sub(g, 4n), l, two, g, f2, v2, b2, cs, step(2n, l, two, g, f2, v2, b2, cs, {==}, sg, a2, h2),
        +v3 => +b3 => +f3 => +a3 => +h3 => went.then(Mark(3), Ma.End(), Nat.sub(g, 3n), Nat.sub(g, 4n), Nat.sub(g, 4n), l, two, g, f3, v3, b3, cs, step(3n, l, two, g, f3, v3, b3, cs, {==}, sg, a3, h3),
          +v4 => +b4 => +f4 => +a4 => +h4 => went.end(Nat.sub(g, 4n), l, two, g, f4, v4, b4, cs, a4, h4)))))

# all g of them
def All(+l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Xs(), ws => {Me.Code.run(Four(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, g))) & Bt.Vars.but([G.Fc()], vs, ws)>

def all.of(+l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +z: {Nat.sub(g, 4n) == 0n : Nat}, w: Went(Four(), Nat.sub(g, 0n), Nat.sub(g, 4n), l, two, g, f, vs, bs, cs)) -> All(l, two, g, f, vs, bs, cs):
  match w:
    case (+ws, (+ds, (+h, (+run, ((_, (fc, _)), (+more, (+e, but))))))):
      +d = {K.some.inj(Mm.Buffers, ds, cs, (%z : {Bt.Marked(_, h, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; more)) : {ds == cs : Mm.Buffers}}
      +i = {Equal.trans(Nat, h, Nat.add(Nat.sub(g, 0n), f), Nat.add(f, g), (%z : {Nat.add(_, h) == Nat.add(Nat.sub(g, 0n), f) : Nat}; e),
        (%Equal.sym(Nat, Nat.sub(g, 0n), g, K.sub.zero(g)) : {Nat.add(_, f) == Nat.add(f, g) : Nat}; K.add.comm(g, f))) : {h == Nat.add(f, g) : Nat}}
      (ws, ((%d : {Me.Code.run(Four(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, _}} : Maybe<&2, Me.St>}; run), ((%i : Bt.Vars.has(ws, G.Fc(), Gr.U(_)); fc), but)))

def all(+l: Nat, +two: Nat, +g: Nat, +f: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +g4: Li.Le(g, 4n), a: At(vs, l, two, g, f), h: {Bt.Marked(g, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> All(l, two, g, f, vs, bs, cs):
  all.of(l, two, g, f, vs, bs, cs, Wb.sub.none(g, 4n, g4), four(l, two, g, f, vs, bs, cs, K.le.trans(g, 4n, 448n, g4, {==}), a, (%Equal.sym(Nat, Nat.sub(g, 0n), g, K.sub.zero(g)) : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; h)))
