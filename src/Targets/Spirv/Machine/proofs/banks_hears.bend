import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./lets.bend as L
import ./places.bend as P
import ./banks_text.bend as T
import ./banks_run.bend as R

# A lane hears of a new epoch
# ===========================

def Xs() -> Data:
  List<&2, U32>

def Ns() -> Data:
  List<&2, Nat>

# Zeros in some words of the slice
# --------------------------------

def Zs(ps: Ns(), d: Sh.Code) -> Sh.Code:
  match ps:
    case Nil{}:
      d
    case Con{i, rest}:
      Ma.Put(0, R.Place.of(G.K(Gr.U(i))), G.K(0), Zs(rest, d))

def holds.none(ps: Ns(), +two: Nat, +l: Nat) -> {T.Holds(ps, 0, None{}, two, l) == None{} : Maybe<&2, Mm.Buffers>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+i, rest}:
      holds.none(rest, two, l)

# the first write of some is there when all are
def first(m: Maybe<&2, Mm.Buffers>, +ps: Ns(), +two: Nat, +l: Nat, +cs: Mm.Buffers, h: {T.Holds(ps, 0, m, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    Sigma<Mm.Buffers, ds => {m == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Holds(ps, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>:
  match m:
    case None{}:
      K.none.some(Mm.Buffers, (Sigma<Mm.Buffers, ds => {None{} == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Holds(ps, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>), cs,
        Equal.trans(Maybe<&2, Mm.Buffers>, None{}, T.Holds(ps, 0, None{}, two, l), Some{cs}, Equal.sym(Maybe<&2, Mm.Buffers>, T.Holds(ps, 0, None{}, two, l), None{}, holds.none(ps, two, l)), h))
    case Some{+ds}:
      (ds, ({==}, h))

def Two(a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +i: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, b, y => Some{U32.add(y, i)}), y => Some{U32.add(x, y)}))

def word(+us: L.Sets(), +vs: Xs(), +n: U32, +bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +a: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>}, +b: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}) ->
    {L.Ev(R.Place.of(G.K(Gr.U(i))), n, us, vs, bs) == Some{P.At(l, two, i)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, L.Look(us, vs, G.Base()), Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, a) : {Two(_, L.Look(us, vs, G.Rel()), Gr.U(i)) == Some{P.At(l, two, i)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, L.Look(us, vs, G.Rel()), Some{Gr.U(Sl.Slice.links(two))}, b) : {Two(Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))}, _, Gr.U(i)) == Some{P.At(l, two, i)} : Maybe<&2, U32>}
  R.mine(l, two, i)

def zero.then(+c: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +ps: Ns(), +end: Maybe<&2, Me.St>, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +a: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>},
    +b: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, s: Sigma<Mm.Buffers, ds => {Bt.Hold.go(bs, two, l, i, 0) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Holds(ps, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>,
    next: @+ds: Mm.Buffers -> {T.Holds(ps, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(c, n, 0, 0, L.Puts(us, vs), ds) == end : Maybe<&2, Me.St>}) -> {Me.Code.run(Ma.Put(0, R.Place.of(G.K(Gr.U(i))), G.K(0), c), n, 0, 0, L.Puts(us, vs), bs) == end : Maybe<&2, Me.St>}:
  match s:
    case (+ds, (w, h)):
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Ma.Put(0, R.Place.of(G.K(Gr.U(i))), G.K(0), c), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(c, n, 0, 0, L.Puts(us, vs), ds), end,
        L.put(0, R.Place.of(G.K(Gr.U(i))), G.K(0), c, n, us, vs, bs, P.At(l, two, i), 0, ds, r, g, word(us, vs, n, bs, l, two, i, a, b), {==}, w), next(ds)(h))

# some zeros, and then d with those that are left
def zeros(ps: Ns(), +qs: Ns(), +d: Sh.Code, +n: U32, +us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +end: Maybe<&2, Me.St>, +cs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +a: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>},
    +b: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, +bs: Mm.Buffers, h: {T.Holds(List.append(&2, Nat, ps, qs), 0, Some{bs}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>},
    next: @+ds: Mm.Buffers -> {T.Holds(qs, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(d, n, 0, 0, L.Puts(us, vs), ds) == end : Maybe<&2, Me.St>}) -> {Me.Code.run(Zs(ps, d), n, 0, 0, L.Puts(us, vs), bs) == end : Maybe<&2, Me.St>}:
  match ps:
    case Nil{}:
      next(bs)(h)
    case Con{+i, +rest}:
      zero.then(Zs(rest, d), n, us, vs, bs, cs, l, two, i, List.append(&2, Nat, rest, qs), end, r, g, a, b, first(Bt.Hold.go(bs, two, l, i, 0), List.append(&2, Nat, rest, qs), two, l, cs, h),
        +ds => e => zeros(rest, qs, d, n, us, vs, l, two, end, cs, r, g, a, b, ds, e, next))

# The code
# --------

def E1() -> Sh.Exp:
  T.X(G.First(Ma.Add(G.K(G.At.epochs()), G.V(G.Bank()))))

def Ask() -> Sh.Exp:
  Ma.Ne(G.V(G.T()), Sh.Exp.at{0, R.Place.of(G.K(47))})

def Lets() -> Sh.Code:
  Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Aged(), G.K(0), Ma.Let(G.Spec(), G.K(0), Ma.Let(G.Late.var(), G.K(0), Ma.Let(G.Join(), G.K(0), Ma.Let(G.Ready(), G.K(0), Zs([104n, 80n, 81n, 84n], Ma.End()))))))))

def Fin() -> Sh.Code:
  Zs([17n], Ma.End())

def Both() -> Sh.Code:
  G.Seq(Lets(), Fin())

def Forgets() -> Sh.Code:
  Zs([96n, 97n, 87n], Ma.Let(G.Ent(), G.K(0), Both()))

def Body() -> Sh.Code:
  Ma.Put(0, R.Place.of(G.K(47)), G.V(G.T()), Forgets())

def Code() -> Sh.Code:
  Ma.Let(G.T(), E1(), G.When(Ask(), Body()))

def code.is() -> {Code() == G.Group.slice(G.Epoch.see()) : Sh.Code}:
  {==}

# The run
# -------

def Known(+l: Nat, +two: Nat, +b: Bool) -> L.Sets():
  Con{L.Known{G.Bank(), Me.Bit(b)}, R.Known(l, two)}

def Heard(+e: U32, +us: L.Sets()) -> L.Sets():
  Con{L.Known{G.T(), e}, us}

def New(+us: L.Sets()) -> L.Sets():
  Con{L.Known{G.Ready(), 0}, Con{L.Known{G.Join(), 0}, Con{L.Known{G.Late.var(), 0}, Con{L.Known{G.Spec(), 0}, Con{L.Known{G.Aged(), 0}, Con{L.Known{G.Ripe(), 0}, Con{L.Known{G.Fc(), 0}, Con{L.Known{G.Ent(), 0}, us}}}}}}}}

def Kept() -> Xs():
  [G.T(), G.Ent(), G.Fc(), G.Ripe(), G.Aged(), G.Spec(), G.Late.var(), G.Join(), G.Ready()]

def lets(+n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers) -> {Me.Code.run(Lets(), n, 0, 0, L.Puts(Con{L.Known{G.Ent(), 0}, us}, vs), bs) == Me.Code.run(Zs([104n, 80n, 81n, 84n], Ma.End()), n, 0, 0, L.Puts(New(us), vs), bs) : Maybe<&2, Me.St>}:
  {==}

# zeros at the end of a piece of code: the buffers after them, and the zeros that are left
def Zeroed(+ps: Ns(), +qs: Ns(), +n: U32, +ws: Xs(), +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, ds => {Me.Code.run(Zs(ps, Ma.End()), n, 0, 0, ws, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} & {T.Holds(qs, 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>

def zeroed.join(+i: Nat, +rest: Ns(), +qs: Ns(), +n: U32, +us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +bs: Mm.Buffers, +es: Mm.Buffers, +cs: Mm.Buffers, +w: {Me.Code.run(Zs(Con{i, rest}, Ma.End()), n, 0, 0, L.Puts(us, vs), bs) == Me.Code.run(Zs(rest, Ma.End()), n, 0, 0, L.Puts(us, vs), es) : Maybe<&2, Me.St>},
    z: Zeroed(rest, qs, n, L.Puts(us, vs), l, two, es, cs)) -> Zeroed(Con{i, rest}, qs, n, L.Puts(us, vs), l, two, bs, cs):
  match z:
    case (+ds, (run, h)):
      (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Zs(Con{i, rest}, Ma.End()), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(Zs(rest, Ma.End()), n, 0, 0, L.Puts(us, vs), es), Some{Me.St{L.Puts(us, vs), ds}}, w, run), h))

def zeroed.first(+i: Nat, +rest: Ns(), +qs: Ns(), +n: U32, +us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +a: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>},
    +b: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, s: Sigma<Mm.Buffers, ds => {Bt.Hold.go(bs, two, l, i, 0) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Holds(List.append(&2, Nat, rest, qs), 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>,
    next: @+es: Mm.Buffers -> {T.Holds(List.append(&2, Nat, rest, qs), 0, Some{es}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Zeroed(rest, qs, n, L.Puts(us, vs), l, two, es, cs)) -> Zeroed(Con{i, rest}, qs, n, L.Puts(us, vs), l, two, bs, cs):
  match s:
    case (+es, (w, h)):
      zeroed.join(i, rest, qs, n, us, vs, l, two, bs, es, cs, L.put(0, R.Place.of(G.K(Gr.U(i))), G.K(0), Zs(rest, Ma.End()), n, us, vs, bs, P.At(l, two, i), 0, es, r, g, word(us, vs, n, bs, l, two, i, a, b), {==}, w), next(es)(h))

def zeros.all(ps: Ns(), +qs: Ns(), +n: U32, +us: L.Sets(), +vs: Xs(), +l: Nat, +two: Nat, +cs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +a: {L.Look(us, vs, G.Base()) == Some{Gr.U(Nat.mul(l, Sl.Slice.size(two)))} : Maybe<&2, U32>},
    +b: {L.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, +bs: Mm.Buffers, h: {T.Holds(List.append(&2, Nat, ps, qs), 0, Some{bs}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Zeroed(ps, qs, n, L.Puts(us, vs), l, two, bs, cs):
  match ps:
    case Nil{}:
      (bs, ({==}, h))
    case Con{+i, +rest}:
      zeroed.first(i, rest, qs, n, us, vs, l, two, bs, cs, r, g, a, b, first(Bt.Hold.go(bs, two, l, i, 0), List.append(&2, Nat, rest, qs), two, l, cs, h), +es => e => zeros.all(rest, qs, n, us, vs, l, two, cs, r, g, a, b, es, e))

# the word that says what the lane does is the last one
def fin(+l: Nat, +two: Nat, +n: U32, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, z: Zeroed([17n], Nil{}, n, L.Puts(us, vs), l, two, bs, cs)) -> {Me.Code.run(Fin(), n, 0, 0, L.Puts(us, vs), bs) == Some{Me.St{L.Puts(us, vs), cs}} : Maybe<&2, Me.St>}:
  match z:
    case (+ds, (run, h)):
      %K.some.inj(Mm.Buffers, ds, cs, h) : {Me.Code.run(Fin(), n, 0, 0, L.Puts(us, vs), bs) == Some{Me.St{L.Puts(us, vs), _}} : Maybe<&2, Me.St>}
      run

def last(+l: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +cs: Mm.Buffers, +r: L.Room(vs), +bs: Mm.Buffers, z: Zeroed([104n, 80n, 81n, 84n], [17n], Gr.U(l), L.Puts(New(Heard(e, Known(l, two, b))), vs), l, two, bs, cs)) ->
    {Me.St.then(Me.Code.run(Zs([104n, 80n, 81n, 84n], Ma.End()), Gr.U(l), 0, 0, L.Puts(New(Heard(e, Known(l, two, b))), vs), bs), us => ds => Me.Code.run(Fin(), Gr.U(l), 0, 0, us, ds)) == Some{Me.St{L.Puts(New(Heard(e, Known(l, two, b))), vs), cs}} : Maybe<&2, Me.St>}:
  match z:
    case (+ds, (+run, h)):
      +n = Gr.U(l)
      +us = New(Heard(e, Known(l, two, b)))
      +ws = L.Puts(us, vs)
      %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Zs([104n, 80n, 81n, 84n], Ma.End()), n, 0, 0, ws, bs), Some{Me.St{ws, ds}}, run) : {Me.St.then(_, us => ds => Me.Code.run(Fin(), n, 0, 0, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}
      fin(l, two, n, us, vs, ds, cs, zeros.all([17n], Nil{}, n, us, vs, l, two, cs, r, {==}, {==}, {==}, ds, h))

# after the first three zeros
def later(+l: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +cs: Mm.Buffers, +r: L.Room(vs), +bs: Mm.Buffers, h: {T.Holds([104n, 80n, 81n, 84n, 17n], 0, Some{bs}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    {Me.Code.run(Both(), Gr.U(l), 0, 0, L.Puts(Con{L.Known{G.Ent(), 0}, Heard(e, Known(l, two, b))}, vs), bs) == Some{Me.St{L.Puts(New(Heard(e, Known(l, two, b))), vs), cs}} : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +us = Heard(e, Known(l, two, b))
  +ws = L.Puts(New(us), vs)
  +end = {Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}
  +u1 : L.Sets() = Con{L.Known{G.Ent(), 0}, us}
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Lets(), n, 0, 0, L.Puts(u1, vs), bs), Me.Code.run(Zs([104n, 80n, 81n, 84n], Ma.End()), n, 0, 0, ws, bs), lets(n, us, vs, bs)) : {Me.St.then(_, us => ds => Me.Code.run(Fin(), n, 0, 0, us, ds)) == end : Maybe<&2, Me.St>}
  last(l, two, b, e, vs, cs, r, bs, zeros.all([104n, 80n, 81n, 84n], [17n], n, New(us), vs, l, two, cs, r, {==}, {==}, {==}, bs, h))

def body(+l: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +cs: Mm.Buffers, +r: L.Room(vs), +bs: Mm.Buffers, s: Sigma<Mm.Buffers, ds => {Bt.Hold.go(bs, two, l, 47n, e) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Holds([96n, 97n, 87n, 104n, 80n, 81n, 84n, 17n], 0, Some{ds}, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}>) ->
    {Me.Code.run(Body(), Gr.U(l), 0, 0, L.Puts(Heard(e, Known(l, two, b)), vs), bs) == Some{Me.St{L.Puts(New(Heard(e, Known(l, two, b))), vs), cs}} : Maybe<&2, Me.St>}:
  match s:
    case (+ds, (w, h)):
      +n = Gr.U(l)
      +us = Heard(e, Known(l, two, b))
      +end = {Some{Me.St{L.Puts(New(us), vs), cs}} : Maybe<&2, Me.St>}
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Body(), n, 0, 0, L.Puts(us, vs), bs), Me.Code.run(Forgets(), n, 0, 0, L.Puts(us, vs), ds), end, L.put(0, R.Place.of(G.K(47)), G.V(G.T()), Forgets(), n, us, vs, bs, P.At(l, two, 47n), e, ds, r, {==}, R.mine(l, two, 47n), {==}, w),
        zeros([96n, 97n, 87n], [104n, 80n, 81n, 84n, 17n], Ma.Let(G.Ent(), G.K(0), Both()), n, us, vs, l, two, end, cs, r, {==}, {==}, {==}, ds, h, +es => g => later(l, two, b, e, vs, cs, r, es, g)))

def hears.if(q: Bool, +l: Nat, +two: Nat, +b: Bool, +e: U32, +f: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b), vs), h: {T.Heard(q, bs, two, l, e) == Some{cs} : Maybe<&2, Mm.Buffers>},
    +run: {Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs) == L.Branch(Bool.not(q), Body(), Ma.End(), Gr.U(l), L.Puts(Heard(e, Known(l, two, b)), vs), bs) : Maybe<&2, Me.St>}) ->
    Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.but(Kept(), vs, ws)>:
  match q:
    case True{}:
      +ws = L.Puts(Heard(e, Known(l, two, b)), vs)
      (ws, ((%K.some.inj(Mm.Buffers, bs, cs, h) : {Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, _}} : Maybe<&2, Me.St>}; run), L.but.known(Heard(e, Nil{}), Known(l, two, b), Kept(), vs, r, kn, {==}, {==})))
    case False{}:
      +us = Heard(e, Known(l, two, b))
      (L.Puts(New(us), vs), (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs), Me.Code.run(Body(), Gr.U(l), 0, 0, L.Puts(us, vs), bs), Some{Me.St{L.Puts(New(us), vs), cs}}, run,
        body(l, two, b, e, vs, cs, r, bs, first(Bt.Hold.go(bs, two, l, 47n, e), [96n, 97n, 87n, 104n, 80n, 81n, 84n, 17n], two, l, cs, h))), L.but.known(New(Heard(e, Nil{})), Known(l, two, b), Kept(), vs, r, kn, {==}, {==})))

def hears.of(+l: Nat, +two: Nat, +b: Bool, +e: U32, +f: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r: L.Room(vs), +kn: L.Has.all(Known(l, two, b), vs), +he: Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e), +hf: Bt.Slot.is(bs, two, l, 47n, f),
    h: {T.Heard(U32.is_eq(e, f), bs, two, l, e) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.but(Kept(), vs, ws)>:
  +n = Gr.U(l)
  +kk = Known(l, two, b)
  +us = Heard(e, kk)
  +q = Bool.not(U32.is_eq(e, f))
  +base = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +end = L.Branch(q, Body(), Ma.End(), n, L.Puts(us, vs), bs)
  hears.if(U32.is_eq(e, f), l, two, b, e, f, vs, bs, cs, r, kn, h, (%code.is() : {Me.Code.run(_, n, 0, 0, vs, bs) == end : Maybe<&2, Me.St>};
    %L.selfs(kk, vs, kn) : {Me.Code.run(Code(), n, 0, 0, _, bs) == end : Maybe<&2, Me.St>};
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Code(), n, 0, 0, L.Puts(kk, vs), bs), Me.Code.run(G.When(Ask(), Body()), n, 0, 0, L.Puts(us, vs), bs), end,
      L.set(G.T(), E1(), G.When(Ask(), Body()), n, kk, vs, bs, e, r, {==}, (%Equal.sym(U32, U32.add(50, Me.Bit(b)), Gr.U(Nat.add(50n, A.One(b))), R.bank.word(b)) : {Me.Read(bs, 0, P.First(base, two, _)) == Some{e} : Maybe<&2, U32>};
        P.read.at(bs, P.First(base, two, Gr.U(Nat.add(50n, A.One(b)))), P.At(0n, two, Nat.add(50n, A.One(b))), e, P.first(base, two, Nat.add(50n, A.One(b))), he))),
      L.if(Ask(), Body(), Ma.End(), n, us, vs, bs, Me.Bit(q), q, r, {==}, (%Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, R.Mine(l, two, 47)), Some{f}, R.slot(bs, l, two, 47n, f, hf)) : {Maybe.bind(&2, U32, U32, _, y => Some{Me.Bit(U32.is_ne(e, y))}) == Some{Me.Bit(q)} : Maybe<&2, U32>}; {==}), L.bit.ne(q)))))

def hears() -> T.Hears():
  +vs => +bs => +two => +l => +b => +e => +f => +cs => +r => ep => +hf => ba => re => bk => h =>
    hears.of(l, two, b, e, f, vs, bs, cs, r, (bk, (ba, (re, Unit{}))), K.p2.snd(Bt.Slot.is(bs, two, 0n, 47n, e), Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e), ep), hf, h)
