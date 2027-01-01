# Top, once more
# ==============
#
# Top of ../group.bend writes two words before the memory of the lane, and sets seven variables. LEMMA facts: what is so after it (Topped). LEMMA back: where Topped holds, Top changes nothing. So Top changes nothing when it
# runs a second time, and Topped can be moved to other buffers, which only need the words that Top reads.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Solver/Core/proofs/facts.bend as Fa
import ../../Link/proofs/ops_arr.bend as Oa
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./rooms.bend as Ro
import ./leaves.bend as Lv

def Vs() -> Data:
  List<&2, U32>

def Is(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

# The text of Top, on the slice
# -----------------------------

def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

# the word where the memory of the lane begins
def First() -> Sh.Exp:
  X(Ma.Shr(G.Reg(54), 2))

def Place(+k: U32) -> Sh.Exp:
  Ma.Sub(First(), G.K(k))

def Keeps() -> Sh.Exp:
  G.Pick(Ma.Join(G.V(G.Me()), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many())), Ma.Join(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.stop())), Ma.Eq(G.V(G.Mode()), G.K(G.Mode.new()))))), G.K(0), G.K(24))

def Clip(+i: U32) -> Sh.Exp:
  G.Pick(Ma.Lt(G.V(G.Ent()), G.V(i)), G.V(G.Ent()), G.V(i))

def Spec() -> Sh.Exp:
  Ma.Or0(Ma.Ge(G.V(G.Ent()), G.V(G.Spec())), G.V(G.Spec()))

def Mask() -> Sh.Exp:
  Ma.Sub(Ma.Shift(Sh.Bin.shl{}, G.K(1), G.Pick(Ma.Lt(G.V(G.Ent()), G.K(8)), G.V(G.Ent()), G.K(8))), G.K(1))

def Ready() -> Sh.Exp:
  Ma.And(G.V(G.Ready()), Mask())

# the frame of the last entry
def Root() -> Sh.Exp:
  X(Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))})

# and its phase
def Phase() -> Sh.Exp:
  X(G.M(G.Last(1)))

def Older() -> Sh.Exp:
  Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))

def Phases() -> Sh.Code:
  G.When(Older(), Ma.Let(G.Phase(), Phase(), Ma.End()))

def Entry() -> Sh.Code:
  Ma.Let(G.Watch(), Root(), Phases())

def Tail() -> Sh.Code:
  Ma.Let(G.Watch(), G.None32(), Ma.Let(G.Phase(), G.K(0), G.When(G.V(G.Ent()), Entry())))

def D5() -> Sh.Code:
  Ma.Let(G.Ready(), Ready(), Tail())

def D4() -> Sh.Code:
  Ma.Let(G.Spec(), Spec(), D5())

def D3() -> Sh.Code:
  Ma.Let(G.Ripe(), Clip(G.Ripe()), D4())

def D2() -> Sh.Code:
  Ma.Let(G.Fc(), Clip(G.Fc()), D3())

def Seven() -> Sh.Code:
  Ma.Let(G.Aged(), Clip(G.Aged()), D2())

def Top() -> Sh.Code:
  Ma.Put(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()))

def top.is() -> {G.Group.slice(G.Top()) == Top() : Sh.Code}:
  {==}

# What is so after it
# -------------------

# the variable i has the value of e
def Fix(+i: U32, +e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({Lv.Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, Is(vs, i, x)))

# r: the frame of the last entry, q: whether it is an offer
def Phased(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_ne(q, 0) == False{} : Bool}, Is(vs, G.Phase(), 0)), Gc.And({U32.is_ne(q, 0) == True{} : Bool}, Fix(G.Phase(), Phase(), n, vs, bs)))

def Watched(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_ne(e, 0) == False{} : Bool}, Gc.And(Is(vs, G.Watch(), 4294967295), Is(vs, G.Phase(), 0))),
    Gc.And({U32.is_ne(e, 0) == True{} : Bool}, Gc.And(Fix(G.Watch(), Root(), n, vs, bs), Hp.Ex(U32, q => Gc.And({Lv.Eval(Older(), n, vs, bs) == Some{q} : Maybe<&2, U32>}, Phased(n, vs, bs, q))))))

def Five(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Fix(G.Aged(), Clip(G.Aged()), n, vs, bs), Gc.And(Fix(G.Fc(), Clip(G.Fc()), n, vs, bs), Gc.And(Fix(G.Ripe(), Clip(G.Ripe()), n, vs, bs), Gc.And(Fix(G.Spec(), Spec(), n, vs, bs), Fix(G.Ready(), Ready(), n, vs, bs)))))

def Two(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Hp.Ex(U32, t => Gc.And({Lv.Eval(First(), n, vs, bs) == Some{t} : Maybe<&2, U32>}, Gc.And(Lv.Held(bs, 1, U32.sub(t, 1920), e), Hp.Ex(U32, k => Gc.And({Lv.Eval(Keeps(), n, vs, bs) == Some{k} : Maybe<&2, U32>}, Lv.Held(bs, 1, U32.sub(t, 2), k))))))

def Topped(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, e => Gc.And(Is(vs, G.Ent(), e), Gc.And(Two(n, vs, bs, e), Gc.And(Five(n, vs, bs), Watched(n, vs, bs, e)))))

# Back: Top changes nothing
# -------------------------

def Stays(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  Lv.Ran(c, n, vs, bs, vs, bs)

def set.stays(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, f: Fix(i, e, n, vs, bs), h: Stays(d, n, vs, bs)) -> Stays(Sh.Code.set{i, e, d}, n, vs, bs):
  match f:
    case (+x, (v, a)):
      Lv.bind(U32, Me.St, Lv.Eval(e, n, vs, bs), y => Lv.Run(d, n, Me.With(U32, vs, i, 0, y), bs), x, Some{Me.St{vs, bs}}, v, (%Equal.sym(Vs(), Me.With(U32, vs, i, 0, x), vs, L.with.self(vs, i, 0, x, a)) : Lv.Ran(d, n, _, bs, vs, bs); h))

# after a question, one of the two codes; then nothing
def when.no(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, v: {Lv.Eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, q: {U32.is_ne(x, 0) == False{} : Bool}) -> Stays(G.When(t, a), n, vs, bs):
  Lv.bind(U32, Me.St, Lv.Eval(t, n, vs, bs), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), a, Ma.End(), n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{vs, bs}}, v,
    (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Me.St.then(Lv.Arm(_, a, Ma.End(), n, vs, bs), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}; {==}))

def when.yes(+t: Sh.Exp, +a: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +x: U32, v: {Lv.Eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, q: {U32.is_ne(x, 0) == True{} : Bool}, r: Lv.Ran(a, n, vs, bs, ws, cs)) -> Lv.Ran(G.When(t, a), n, vs, bs, ws, cs):
  Lv.bind(U32, Me.St, Lv.Eval(t, n, vs, bs), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), a, Ma.End(), n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{ws, cs}}, v,
    (%Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {Me.St.then(Lv.Arm(_, a, Ma.End(), n, vs, bs), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}; Lv.then(Lv.Run(a, n, vs, bs), us => ds => Some{Me.St{us, ds}}, ws, cs, Some{Me.St{ws, cs}}, r, {==})))

# the variables when the watched frame is set again
def Zero(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Phase(), 0, 0)

def Cleared(+vs: Vs()) -> Vs():
  Zero(Me.With(U32, vs, G.Watch(), 0, 4294967295))

def cleared.watch(+vs: Vs(), +r: U32, h: Is(vs, G.Watch(), r)) -> {Me.With(U32, Cleared(vs), G.Watch(), 0, r) == Zero(vs) : Vs()}:
  %Equal.sym(Vs(), Me.With(U32, Cleared(vs), G.Watch(), 0, r), Zero(Me.With(U32, Me.With(U32, vs, G.Watch(), 0, 4294967295), G.Watch(), 0, r)), Lv.swap(Me.With(U32, vs, G.Watch(), 0, 4294967295), G.Phase(), G.Watch(), 0, 0, r, {==})) : {_ == Zero(vs) : Vs()}
  %Equal.sym(Vs(), Me.With(U32, Me.With(U32, vs, G.Watch(), 0, 4294967295), G.Watch(), 0, r), Me.With(U32, vs, G.Watch(), 0, r), Lv.twice(vs, G.Watch(), 0, 4294967295, r)) : {Zero(_) == Zero(vs) : Vs()}
  Equal.cong(Vs(), Vs(), z => Zero(z), Me.With(U32, vs, G.Watch(), 0, r), vs, L.with.self(vs, G.Watch(), 0, r, h))

# a value after the two are cleared
def cleared.eval(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +w1: {Lv.Exp.free(e, G.Phase()) == True{} : Bool}, +w2: {Lv.Exp.free(e, G.Watch()) == True{} : Bool}, h: {Lv.Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {Lv.Eval(e, n, Cleared(vs), bs) == Some{x} : Maybe<&2, U32>}:
  Lv.eval.to(e, G.Phase(), 0, n, Me.With(U32, vs, G.Watch(), 0, 4294967295), bs, x, w1, Lv.eval.to(e, G.Watch(), 4294967295, n, vs, bs, x, w2, h))

def phases.back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: U32, v: {Lv.Eval(Older(), n, vs, bs) == Some{q} : Maybe<&2, U32>}, p: Phased(n, vs, bs, q)) -> Lv.Ran(Phases(), n, Zero(vs), bs, vs, bs):
  match p:
    case Inl{(h, z)}:
      %Equal.sym(Vs(), Zero(vs), vs, L.with.self(vs, G.Phase(), 0, 0, z)) : Lv.Ran(Phases(), n, _, bs, vs, bs)
      when.no(Older(), Ma.Let(G.Phase(), Phase(), Ma.End()), n, vs, bs, q, v, h)
    case Inr{(h, (+m, (+e, +a)))}:
      when.yes(Older(), Ma.Let(G.Phase(), Phase(), Ma.End()), n, Zero(vs), bs, vs, bs, q, Lv.eval.to(Older(), G.Phase(), 0, n, vs, bs, q, {==}, v), h,
        Lv.bind(U32, Me.St, Lv.Eval(Phase(), n, Zero(vs), bs), y => Lv.Run(Ma.End(), n, Me.With(U32, Zero(vs), G.Phase(), 0, y), bs), m, Some{Me.St{vs, bs}}, Lv.eval.to(Phase(), G.Phase(), 0, n, vs, bs, m, {==}, e),
          (%Equal.sym(Vs(), Me.With(U32, Zero(vs), G.Phase(), 0, m), Me.With(U32, vs, G.Phase(), 0, m), Lv.twice(vs, G.Phase(), 0, 0, m)) : Lv.Ran(Ma.End(), n, _, bs, vs, bs);
            %Equal.sym(Vs(), Me.With(U32, vs, G.Phase(), 0, m), vs, L.with.self(vs, G.Phase(), 0, m, a)) : Lv.Ran(Ma.End(), n, _, bs, vs, bs); {==})))

def entry.back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +r: U32, +e: {Lv.Eval(Root(), n, vs, bs) == Some{r} : Maybe<&2, U32>}, +a: Is(vs, G.Watch(), r), +q: U32, v: {Lv.Eval(Older(), n, vs, bs) == Some{q} : Maybe<&2, U32>}, p: Phased(n, vs, bs, q)) -> Lv.Ran(Entry(), n, Cleared(vs), bs, vs, bs):
  Lv.bind(U32, Me.St, Lv.Eval(Root(), n, Cleared(vs), bs), y => Lv.Run(Phases(), n, Me.With(U32, Cleared(vs), G.Watch(), 0, y), bs), r, Some{Me.St{vs, bs}}, cleared.eval(Root(), n, vs, bs, r, {==}, {==}, e),
    (%Equal.sym(Vs(), Me.With(U32, Cleared(vs), G.Watch(), 0, r), Zero(vs), cleared.watch(vs, r, a)) : Lv.Ran(Phases(), n, _, bs, vs, bs); phases.back(n, vs, bs, q, v, p)))

def tail.back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +he: Is(vs, G.Ent(), e), w: Watched(n, vs, bs, e)) -> Stays(Tail(), n, vs, bs):
  match w:
    case Inl{(h, (a, z))}:
      %Equal.sym(Vs(), Me.With(U32, vs, G.Watch(), 0, 4294967295), vs, L.with.self(vs, G.Watch(), 0, 4294967295, a)) : Lv.Ran(G.When(G.V(G.Ent()), Entry()), n, Zero(_), bs, vs, bs)
      %Equal.sym(Vs(), Zero(vs), vs, L.with.self(vs, G.Phase(), 0, 0, z)) : Lv.Ran(G.When(G.V(G.Ent()), Entry()), n, _, bs, vs, bs)
      when.no(G.V(G.Ent()), Entry(), n, vs, bs, e, he, h)
    case Inr{(h, ((+r, (+er, +ar)), (+q, (+v, p))))}:
      when.yes(G.V(G.Ent()), Entry(), n, Cleared(vs), bs, vs, bs, e, cleared.eval(G.V(G.Ent()), n, vs, bs, e, {==}, {==}, he), h, entry.back(n, vs, bs, r, er, ar, q, v, p))

def seven.back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +he: Is(vs, G.Ent(), e), f: Five(n, vs, bs), w: Watched(n, vs, bs, e)) -> Stays(Seven(), n, vs, bs):
  match f:
    case (a, (b, (c, (d, g)))):
      set.stays(G.Aged(), Clip(G.Aged()), D2(), n, vs, bs, a, set.stays(G.Fc(), Clip(G.Fc()), D3(), n, vs, bs, b, set.stays(G.Ripe(), Clip(G.Ripe()), D4(), n, vs, bs, c, set.stays(G.Spec(), Spec(), D5(), n, vs, bs, d, set.stays(G.Ready(), Ready(), Tail(), n, vs, bs, g, tail.back(n, vs, bs, e, he, w))))))

def put.stays(+i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, vi: {Lv.Eval(i, n, vs, bs) == Some{j} : Maybe<&2, U32>}, ve: {Lv.Eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, h: Lv.Held(bs, 1, j, x), r: Stays(d, n, vs, bs)) -> Stays(Sh.Code.put{1, i, e, d}, n, vs, bs):
  Lv.bind(U32, Me.St, Lv.Eval(i, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Lv.Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 1, j, x), ds => Lv.Run(d, n, vs, ds))), j, Some{Me.St{vs, bs}}, vi,
    Lv.bind(U32, Me.St, Lv.Eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 1, j, x), ds => Lv.Run(d, n, vs, ds)), x, Some{Me.St{vs, bs}}, ve,
      Lv.bind(Mm.Buffers, Me.St, Me.Write(bs, 1, j, x), ds => Lv.Run(d, n, vs, ds), bs, Some{Me.St{vs, bs}}, Lv.held.write(bs, 1, j, x, h), r)))

def place.at(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +t: U32, +k: U32, h: {Lv.Eval(First(), n, vs, bs) == Some{t} : Maybe<&2, U32>}) -> {Lv.Eval(Place(k), n, vs, bs) == Some{U32.sub(t, k)} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Lv.Eval(First(), n, vs, bs), a => Some{U32.sub(a, k)}, t, Some{U32.sub(t, k)}, h, {==})

# LEMMA
def back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, h: Topped(n, vs, bs)) -> Stays(Top(), n, vs, bs):
  match h:
    case (+e, (+he, ((+t, (+ht, (h1, (+k, (+hk, h2))))), (f, w)))):
      put.stays(Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()), n, vs, bs, U32.sub(t, 1920), e, place.at(n, vs, bs, t, 1920, ht), he, h1,
        put.stays(Place(2), Keeps(), Seven(), n, vs, bs, U32.sub(t, 2), k, place.at(n, vs, bs, t, 2, ht), hk, h2, seven.back(n, vs, bs, e, he, f, w)))

# What is so after Top
# --------------------

def Some.of(m: Maybe<&2, U32>, h: L.Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, x => {m == Some{x} : Maybe<&2, U32>}):
  match m:
    case None{}:
      K.ff(Hp.Ex(U32, x => {None{} == Some{x} : Maybe<&2, U32>}), h)
    case Some{+x}:
      (x, {==})

def same(+m: Maybe<&2, U32>, +x: U32, +y: U32, +a: {m == Some{x} : Maybe<&2, U32>}, +b: {m == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, m, Some{y}, Equal.sym(Maybe<&2, U32>, m, Some{x}, a), b))

# The smaller one of two, once more
def pick.bool(q: Bool, +x: U32) -> {Bool.pick(U32, q, x, x) == x : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.one(+c: U32, +x: U32) -> {Me.Pick(c, x, x) == x : U32}:
  pick.bool(U32.is_ne(c, 0), x)

def Min(+q: Bool, +e: U32, +a: U32) -> U32:
  Me.Pick(Me.Bit(q), e, a)

def min.again(q: Bool, +e: U32, +a: U32, +h: {U32.is_lt(e, a) == q : Bool}) -> {Min(U32.is_lt(e, Min(q, e, a)), e, Min(q, e, a)) == Min(q, e, a) : U32}:
  match q:
    case True{}:
      pick.one(Me.Bit(U32.is_lt(e, e)), e)
    case False{}:
      %Equal.sym(Bool, U32.is_lt(e, a), False{}, h) : {Min(_, e, a) == a : U32}
      {==}

# x when e is not below it, else 0
def Low(+q: Bool, +x: U32) -> U32:
  Me.Pick(Me.Bit(q), x, 0)

def low.again(q: Bool, +e: U32, +a: U32, +h: {U32.is_ge(e, a) == q : Bool}) -> {Low(U32.is_ge(e, Low(q, a)), Low(q, a)) == Low(q, a) : U32}:
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_ge(e, a), True{}, h) : {Low(_, a) == a : U32}
      {==}
    case False{}:
      pick.one(Me.Bit(U32.is_ge(e, 0)), 0)

def and.again(x: U32, m: U32) -> {U32.and(U32.and(x, m), m) == U32.and(x, m) : U32}:
  match x m:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, a, b), b), Word.and(32n, a, b),
        Equal.trans(Word(32n), Word.and(32n, Word.and(32n, a, b), b), Word.and(32n, a, Word.and(32n, b, b)), Word.and(32n, a, b), Fa.and_assoc(32n, a, b, b), Equal.cong(Word(32n), Word(32n), w => Word.and(32n, a, w), Word.and(32n, b, b), b, Oa.and.self(32n, b))))

# Values
def clip.eval(+i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +a: U32, +he: Is(vs, G.Ent(), e), +ha: Is(vs, i, a)) -> {Lv.Eval(Clip(i), n, vs, bs) == Some{Min(U32.is_lt(e, a), e, a)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Ent(), 0), Some{e}, he) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Me.At(U32, vs, i, 0), q => Me.Bin.eval(Sh.Bin.lt{}, p, q))), +c => Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Me.At(U32, vs, i, 0), y => Some{Me.Pick(c, x, y)}))) == Some{Min(U32.is_lt(e, a), e, a)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{a}, ha) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(Sh.Bin.lt{}, e, q)), +c => Maybe.bind(&2, U32, U32, _, y => Some{Me.Pick(c, e, y)})) == Some{Min(U32.is_lt(e, a), e, a)} : Maybe<&2, U32>}
  {==}

def spec.eval(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +a: U32, +he: Is(vs, G.Ent(), e), +ha: Is(vs, G.Spec(), a)) -> {Lv.Eval(Spec(), n, vs, bs) == Some{Low(U32.is_ge(e, a), a)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Ent(), 0), Some{e}, he) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +p => Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Spec(), 0), q => Me.Bin.eval(Sh.Bin.ge{}, p, q))), +c => Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Spec(), 0), +x => Some{Me.Pick(c, x, 0)})) == Some{Low(U32.is_ge(e, a), a)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Spec(), 0), Some{a}, ha) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, q => Me.Bin.eval(Sh.Bin.ge{}, e, q)), +c => Maybe.bind(&2, U32, U32, _, +x => Some{Me.Pick(c, x, 0)})) == Some{Low(U32.is_ge(e, a), a)} : Maybe<&2, U32>}
  {==}

def ready.eval(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +a: U32, +m: U32, +ha: Is(vs, G.Ready(), a), +hm: {Lv.Eval(Mask(), n, vs, bs) == Some{m} : Maybe<&2, U32>}) -> {Lv.Eval(Ready(), n, vs, bs) == Some{U32.and(a, m)} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Me.At(U32, vs, G.Ready(), 0), +p => Maybe.bind(&2, U32, U32, Lv.Eval(Mask(), n, vs, bs), q => Some{U32.and(p, q)}), a, Some{U32.and(a, m)}, ha, Lv.bind(U32, U32, Lv.Eval(Mask(), n, vs, bs), q => Some{U32.and(a, q)}, m, Some{U32.and(a, m)}, hm, {==}))

# the value that a step has set is the value that it would set again
def clip.fix(+i: U32, +n: U32, +us: Vs(), +ws: Vs(), +bs: Mm.Buffers, +e: U32, +x: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +ex: {Lv.Eval(Clip(i), n, us, bs) == Some{x} : Maybe<&2, U32>}, +hx: Is(ws, i, x), s: Hp.Ex(U32, a => Is(us, i, a))) -> Fix(i, Clip(i), n, ws, bs):
  match s:
    case (+a, +ha):
      +q = same(Lv.Eval(Clip(i), n, us, bs), Min(U32.is_lt(e, a), e, a), x, clip.eval(i, n, us, bs, e, a, he, ha), ex)
      (x, (Equal.trans(Maybe<&2, U32>, Lv.Eval(Clip(i), n, ws, bs), Some{Min(U32.is_lt(e, x), e, x)}, Some{x}, clip.eval(i, n, ws, bs, e, x, hw, hx), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Min(U32.is_lt(e, x), e, x), x, (%q : {Min(U32.is_lt(e, _), e, _) == _ : U32}; min.again(U32.is_lt(e, a), e, a, {==})))), hx))

def spec.fix(+n: U32, +us: Vs(), +ws: Vs(), +bs: Mm.Buffers, +e: U32, +x: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +ex: {Lv.Eval(Spec(), n, us, bs) == Some{x} : Maybe<&2, U32>}, +hx: Is(ws, G.Spec(), x), s: Hp.Ex(U32, a => Is(us, G.Spec(), a))) -> Fix(G.Spec(), Spec(), n, ws, bs):
  match s:
    case (+a, +ha):
      +q = same(Lv.Eval(Spec(), n, us, bs), Low(U32.is_ge(e, a), a), x, spec.eval(n, us, bs, e, a, he, ha), ex)
      (x, (Equal.trans(Maybe<&2, U32>, Lv.Eval(Spec(), n, ws, bs), Some{Low(U32.is_ge(e, x), x)}, Some{x}, spec.eval(n, ws, bs, e, x, hw, hx), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Low(U32.is_ge(e, x), x), x, (%q : {Low(U32.is_ge(e, _), _) == _ : U32}; low.again(U32.is_ge(e, a), e, a, {==})))), hx))

def ready.fix(+n: U32, +us: Vs(), +ws: Vs(), +bs: Mm.Buffers, +x: U32, +ex: {Lv.Eval(Ready(), n, us, bs) == Some{x} : Maybe<&2, U32>}, +hx: Is(ws, G.Ready(), x), mask: @+m: U32 -> {Lv.Eval(Mask(), n, us, bs) == Some{m} : Maybe<&2, U32>} -> {Lv.Eval(Mask(), n, ws, bs) == Some{m} : Maybe<&2, U32>}, s: Hp.Ex(U32, a => Is(us, G.Ready(), a)), t: Hp.Ex(U32, m => {Lv.Eval(Mask(), n, us, bs) == Some{m} : Maybe<&2, U32>})) -> Fix(G.Ready(), Ready(), n, ws, bs):
  match s t:
    case Tuple{+a, +ha} Tuple{+m, +hm}:
      +q = same(Lv.Eval(Ready(), n, us, bs), U32.and(a, m), x, ready.eval(n, us, bs, a, m, ha, hm), ex)
      (x, (Equal.trans(Maybe<&2, U32>, Lv.Eval(Ready(), n, ws, bs), Some{U32.and(x, m)}, Some{x}, ready.eval(n, ws, bs, x, m, hx, mask(m)(hm)), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(x, m), x, (%q : {U32.and(_, m) == _ : U32}; and.again(a, m)))), hx))

def mask.value(+m: Maybe<&2, U32>, +a: U32, +x: U32, s: Sigma<U32, q => {m == Some{q} : Maybe<&2, U32>} & {Some{U32.and(a, q)} == Some{x} : Maybe<&2, U32>}>) -> Hp.Ex(U32, q => {m == Some{q} : Maybe<&2, U32>}):
  match s:
    case (+q, (e, _)):
      (q, e)

def mask.there(+n: U32, +us: Vs(), +bs: Mm.Buffers, +x: U32, s: Sigma<U32, a => Is(us, G.Ready(), a) & {Maybe.bind(&2, U32, U32, Lv.Eval(Mask(), n, us, bs), q => Some{U32.and(a, q)}) == Some{x} : Maybe<&2, U32>}>) -> Hp.Ex(U32, q => {Lv.Eval(Mask(), n, us, bs) == Some{q} : Maybe<&2, U32>}):
  match s:
    case (+a, (_, h)):
      mask.value(Lv.Eval(Mask(), n, us, bs), a, x, Ro.bind.split(U32, U32, Lv.Eval(Mask(), n, us, bs), q => Some{U32.and(a, q)}, x, h))

def mask.of(+n: U32, +us: Vs(), +bs: Mm.Buffers, +x: U32, ex: {Lv.Eval(Ready(), n, us, bs) == Some{x} : Maybe<&2, U32>}) -> Hp.Ex(U32, q => {Lv.Eval(Mask(), n, us, bs) == Some{q} : Maybe<&2, U32>}):
  mask.there(n, us, bs, x, Ro.bind.split(U32, U32, Me.At(U32, us, G.Ready(), 0), +a => Maybe.bind(&2, U32, U32, Lv.Eval(Mask(), n, us, bs), q => Some{U32.and(a, q)}), x, ex))

# The steps
# ---------

def Step(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({Lv.Eval(e, n, us, bs) == Some{x} : Maybe<&2, U32>}, Lv.Ran(d, n, Me.With(U32, us, i, 0, x), bs, ws, cs)))

def set.of(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<U32, x => {Lv.Eval(e, n, us, bs) == Some{x} : Maybe<&2, U32>} & Lv.Ran(d, n, Me.With(U32, us, i, 0, x), bs, ws, cs)>) -> Step(i, e, d, n, us, bs, ws, cs):
  match s:
    case (+x, (a, b)):
      (x, (a, b))

def set.split(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, r: Lv.Ran(Sh.Code.set{i, e, d}, n, us, bs, ws, cs)) -> Step(i, e, d, n, us, bs, ws, cs):
  set.of(i, e, d, n, us, bs, ws, cs, Ro.bind.split(U32, Me.St, Lv.Eval(e, n, us, bs), x => Lv.Run(d, n, Me.With(U32, us, i, 0, x), bs), Me.St{ws, cs}, r))

def room(+us: Vs(), +i: U32, +x: U32, h: L.Room(us)) -> L.Room(Me.With(U32, us, i, 0, x)):
  L.room.puts([L.Known{i, x}], us, h)

def there(+us: Vs(), +i: U32, +x: U32, h: L.Room(us), o: L.Yes(L.Ok(i))) -> Is(Me.With(U32, us, i, 0, x), i, x):
  L.with.same(us, i, 0, x, L.there(us, i, h, o))

# a question at the end, with nothing behind it
def Asked(+a: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: Bool) -> Data:
  Gc.Alt(Gc.And({q == False{} : Bool}, {us == ws : Vs()}), Gc.And({q == True{} : Bool}, Lv.Ran(a, n, us, bs, ws, cs)))

def asked.arm(q: Bool, +a: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, h: {Lv.Arm(q, a, Ma.End(), n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Asked(a, n, us, bs, ws, cs, q):
  match q:
    case True{}:
      Inr{({==}, h)}
    case False{}:
      Inl{({==}, Lv.end.vs(us, bs, ws, cs, h))}

def asked.then(+q: Bool, +a: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<Vs(), vs => Sigma<Mm.Buffers, ds => {Lv.Arm(q, a, Ma.End(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>} & {Some{Me.St{vs, ds}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>) -> Asked(a, n, us, bs, ws, cs, q):
  match s:
    case (+vs, (+ds, (h, e))):
      asked.arm(q, a, n, us, bs, ws, cs, Equal.trans(Maybe<&2, Me.St>, Lv.Arm(q, a, Ma.End(), n, us, bs), Some{Me.St{vs, ds}}, Some{Me.St{ws, cs}}, h, e))

def asked.of(+t: Sh.Exp, +a: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<U32, x => {Lv.Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>} & {Me.St.then(Lv.Arm(U32.is_ne(x, 0), a, Ma.End(), n, us, bs), vs => ds => Some{Me.St{vs, ds}}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>) ->
    Hp.Ex(U32, x => Gc.And({Lv.Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>}, Asked(a, n, us, bs, ws, cs, U32.is_ne(x, 0)))):
  match s:
    case (+x, (e, h)):
      (x, (e, asked.then(U32.is_ne(x, 0), a, n, us, bs, ws, cs, Ro.then.split(Lv.Arm(U32.is_ne(x, 0), a, Ma.End(), n, us, bs), vs => ds => Some{Me.St{vs, ds}}, Me.St{ws, cs}, h))))

def asked(+t: Sh.Exp, +a: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, r: Lv.Ran(G.When(t, a), n, us, bs, ws, cs)) -> Hp.Ex(U32, x => Gc.And({Lv.Eval(t, n, us, bs) == Some{x} : Maybe<&2, U32>}, Asked(a, n, us, bs, ws, cs, U32.is_ne(x, 0)))):
  asked.of(t, a, n, us, bs, ws, cs, Ro.bind.split(U32, Me.St, Lv.Eval(t, n, us, bs), x => Me.St.then(Lv.Arm(U32.is_ne(x, 0), a, Ma.End(), n, us, bs), vs => ds => Some{Me.St{vs, ds}}), Me.St{ws, cs}, r))

# the last entry
def phase.fix(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), s: Step(G.Phase(), Phase(), Ma.End(), n, us, bs, ws, cs)) -> Fix(G.Phase(), Phase(), n, ws, bs):
  match s:
    case (+m, (+e, +r)):
      (m, (Lv.after(Ma.Let(G.Phase(), Phase(), Ma.End()), Lv.Fact.exp{Phase(), n, bs, Some{m}}, n, us, bs, ws, cs, {==}, Lv.bind(U32, Me.St, Lv.Eval(Phase(), n, us, bs), x => Lv.Run(Ma.End(), n, Me.With(U32, us, G.Phase(), 0, x), bs), m, Some{Me.St{ws, cs}}, e, r), e),
        Lv.after(Ma.End(), Lv.Fact.exp{G.V(G.Phase()), n, bs, Some{m}}, n, Me.With(U32, us, G.Phase(), 0, m), bs, ws, cs, {==}, r, there(us, G.Phase(), m, rm, {==}))))

def phased(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: U32, +rm: L.Room(us), +z: Is(us, G.Phase(), 0), a: Asked(Ma.Let(G.Phase(), Phase(), Ma.End()), n, us, bs, ws, cs, U32.is_ne(q, 0))) -> Phased(n, ws, bs, q):
  match a:
    case Inl{(h, e)}:
      Inl{(h, (%e : Is(_, G.Phase(), 0); z))}
    case Inr{(h, r)}:
      Inr{(h, phase.fix(n, us, bs, ws, cs, rm, set.split(G.Phase(), Phase(), Ma.End(), n, us, bs, ws, cs, r)))}

def older(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +z: Is(us, G.Phase(), 0), +r: Lv.Ran(Phases(), n, us, bs, ws, cs), s: Hp.Ex(U32, q => Gc.And({Lv.Eval(Older(), n, us, bs) == Some{q} : Maybe<&2, U32>}, Asked(Ma.Let(G.Phase(), Phase(), Ma.End()), n, us, bs, ws, cs, U32.is_ne(q, 0))))) ->
    Hp.Ex(U32, q => Gc.And({Lv.Eval(Older(), n, ws, bs) == Some{q} : Maybe<&2, U32>}, Phased(n, ws, bs, q))):
  match s:
    case (+q, (v, a)):
      (q, (Lv.after(Phases(), Lv.Fact.exp{Older(), n, bs, Some{q}}, n, us, bs, ws, cs, {==}, r, v), phased(n, us, bs, ws, cs, q, rm, z, a)))

# us: the two are cleared
def entry(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +z: Is(us, G.Phase(), 0), +r: Lv.Ran(Entry(), n, us, bs, ws, cs), s: Step(G.Watch(), Root(), Phases(), n, us, bs, ws, cs)) ->
    Gc.And(Fix(G.Watch(), Root(), n, ws, bs), Hp.Ex(U32, q => Gc.And({Lv.Eval(Older(), n, ws, bs) == Some{q} : Maybe<&2, U32>}, Phased(n, ws, bs, q)))):
  match s:
    case (+x, (+e, +p)):
      ((x, (Lv.after(Entry(), Lv.Fact.exp{Root(), n, bs, Some{x}}, n, us, bs, ws, cs, {==}, r, e), Lv.after(Phases(), Lv.Fact.exp{G.V(G.Watch()), n, bs, Some{x}}, n, Me.With(U32, us, G.Watch(), 0, x), bs, ws, cs, {==}, p, there(us, G.Watch(), x, rm, {==})))),
        older(n, Me.With(U32, us, G.Watch(), 0, x), bs, ws, cs, room(us, G.Watch(), x, rm), Lv.eval.to(G.V(G.Phase()), G.Watch(), x, n, us, bs, 0, {==}, z), p, asked(Older(), Ma.Let(G.Phase(), Phase(), Ma.End()), n, Me.With(U32, us, G.Watch(), 0, x), bs, ws, cs, p)))

def watched.arm(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +rm: L.Room(us), +w: Is(us, G.Watch(), 4294967295), +z: Is(us, G.Phase(), 0), a: Asked(Entry(), n, us, bs, ws, cs, U32.is_ne(e, 0))) -> Watched(n, ws, bs, e):
  match a:
    case Inl{(h, +q)}:
      Inl{(h, ((%q : Is(_, G.Watch(), 4294967295); w), (%q : Is(_, G.Phase(), 0); z)))}
    case Inr{(h, +r)}:
      Inr{(h, entry(n, us, bs, ws, cs, rm, z, r, set.split(G.Watch(), Root(), Phases(), n, us, bs, ws, cs, r)))}

def watched.of(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +rm: L.Room(us), +w: Is(us, G.Watch(), 4294967295), +z: Is(us, G.Phase(), 0), s: Hp.Ex(U32, x => Gc.And({Lv.Eval(G.V(G.Ent()), n, us, bs) == Some{x} : Maybe<&2, U32>}, Asked(Entry(), n, us, bs, ws, cs, U32.is_ne(x, 0))))) -> Watched(n, ws, bs, e):
  match s:
    case (+x, (h, a)):
      watched.arm(n, us, bs, ws, cs, e, rm, w, z, (%same(Me.At(U32, us, G.Ent(), 0), x, e, h, he) : Asked(Entry(), n, us, bs, ws, cs, U32.is_ne(_, 0)); a))

def watched(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +rm: L.Room(us), r: Lv.Ran(Tail(), n, us, bs, ws, cs)) -> Watched(n, ws, bs, e):
  +rw = room(us, G.Watch(), 4294967295, rm)
  watched.of(n, Cleared(us), bs, ws, cs, e, cleared.eval(G.V(G.Ent()), n, us, bs, e, {==}, {==}, he), room(Me.With(U32, us, G.Watch(), 0, 4294967295), G.Phase(), 0, rw), Lv.eval.to(G.V(G.Watch()), G.Phase(), 0, n, Me.With(U32, us, G.Watch(), 0, 4294967295), bs, 4294967295, {==}, there(us, G.Watch(), 4294967295, rm, {==})),
    there(Me.With(U32, us, G.Watch(), 0, 4294967295), G.Phase(), 0, rw, {==}), asked(G.V(G.Ent()), Entry(), n, Cleared(us), bs, ws, cs, r))

# the five values, and the last entry
def At5(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Fix(G.Ready(), Ready(), n, ws, bs), Watched(n, ws, bs, e))

def at5(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +rm: L.Room(us), s: Step(G.Ready(), Ready(), Tail(), n, us, bs, ws, cs)) -> At5(n, ws, bs, e):
  match s:
    case (+x, (+v, +r)):
      (ready.fix(n, us, ws, bs, x, v, Lv.after(Tail(), Lv.Fact.exp{G.V(G.Ready()), n, bs, Some{x}}, n, Me.With(U32, us, G.Ready(), 0, x), bs, ws, cs, {==}, r, there(us, G.Ready(), x, rm, {==})),
        +m => h => Lv.after(Tail(), Lv.Fact.exp{Mask(), n, bs, Some{m}}, n, Me.With(U32, us, G.Ready(), 0, x), bs, ws, cs, {==}, r, Lv.eval.to(Mask(), G.Ready(), x, n, us, bs, m, {==}, h)), Some.of(Me.At(U32, us, G.Ready(), 0), L.there(us, G.Ready(), rm, {==})), mask.of(n, us, bs, x, v)),
        watched(n, Me.With(U32, us, G.Ready(), 0, x), bs, ws, cs, e, Lv.eval.to(G.V(G.Ent()), G.Ready(), x, n, us, bs, e, {==}, he), room(us, G.Ready(), x, rm), r))

def At4(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Fix(G.Spec(), Spec(), n, ws, bs), At5(n, ws, bs, e))

def at4(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +rm: L.Room(us), s: Step(G.Spec(), Spec(), D5(), n, us, bs, ws, cs)) -> At4(n, ws, bs, e):
  match s:
    case (+x, (+v, +r)):
      (spec.fix(n, us, ws, bs, e, x, he, hw, v, Lv.after(D5(), Lv.Fact.exp{G.V(G.Spec()), n, bs, Some{x}}, n, Me.With(U32, us, G.Spec(), 0, x), bs, ws, cs, {==}, r, there(us, G.Spec(), x, rm, {==})), Some.of(Me.At(U32, us, G.Spec(), 0), L.there(us, G.Spec(), rm, {==}))),
        at5(n, Me.With(U32, us, G.Spec(), 0, x), bs, ws, cs, e, Lv.eval.to(G.V(G.Ent()), G.Spec(), x, n, us, bs, e, {==}, he), room(us, G.Spec(), x, rm), set.split(G.Ready(), Ready(), Tail(), n, Me.With(U32, us, G.Spec(), 0, x), bs, ws, cs, r)))

def At3(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Fix(G.Ripe(), Clip(G.Ripe()), n, ws, bs), At4(n, ws, bs, e))

def at3(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +rm: L.Room(us), s: Step(G.Ripe(), Clip(G.Ripe()), D4(), n, us, bs, ws, cs)) -> At3(n, ws, bs, e):
  match s:
    case (+x, (+v, +r)):
      (clip.fix(G.Ripe(), n, us, ws, bs, e, x, he, hw, v, Lv.after(D4(), Lv.Fact.exp{G.V(G.Ripe()), n, bs, Some{x}}, n, Me.With(U32, us, G.Ripe(), 0, x), bs, ws, cs, {==}, r, there(us, G.Ripe(), x, rm, {==})), Some.of(Me.At(U32, us, G.Ripe(), 0), L.there(us, G.Ripe(), rm, {==}))),
        at4(n, Me.With(U32, us, G.Ripe(), 0, x), bs, ws, cs, e, Lv.eval.to(G.V(G.Ent()), G.Ripe(), x, n, us, bs, e, {==}, he), hw, room(us, G.Ripe(), x, rm), set.split(G.Spec(), Spec(), D5(), n, Me.With(U32, us, G.Ripe(), 0, x), bs, ws, cs, r)))

def At2(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Fix(G.Fc(), Clip(G.Fc()), n, ws, bs), At3(n, ws, bs, e))

def at2(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +rm: L.Room(us), s: Step(G.Fc(), Clip(G.Fc()), D3(), n, us, bs, ws, cs)) -> At2(n, ws, bs, e):
  match s:
    case (+x, (+v, +r)):
      (clip.fix(G.Fc(), n, us, ws, bs, e, x, he, hw, v, Lv.after(D3(), Lv.Fact.exp{G.V(G.Fc()), n, bs, Some{x}}, n, Me.With(U32, us, G.Fc(), 0, x), bs, ws, cs, {==}, r, there(us, G.Fc(), x, rm, {==})), Some.of(Me.At(U32, us, G.Fc(), 0), L.there(us, G.Fc(), rm, {==}))),
        at3(n, Me.With(U32, us, G.Fc(), 0, x), bs, ws, cs, e, Lv.eval.to(G.V(G.Ent()), G.Fc(), x, n, us, bs, e, {==}, he), hw, room(us, G.Fc(), x, rm), set.split(G.Ripe(), Clip(G.Ripe()), D4(), n, Me.With(U32, us, G.Fc(), 0, x), bs, ws, cs, r)))

def At1(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Fix(G.Aged(), Clip(G.Aged()), n, ws, bs), At2(n, ws, bs, e))

def at1(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +hw: Is(ws, G.Ent(), e), +rm: L.Room(us), s: Step(G.Aged(), Clip(G.Aged()), D2(), n, us, bs, ws, cs)) -> At1(n, ws, bs, e):
  match s:
    case (+x, (+v, +r)):
      (clip.fix(G.Aged(), n, us, ws, bs, e, x, he, hw, v, Lv.after(D2(), Lv.Fact.exp{G.V(G.Aged()), n, bs, Some{x}}, n, Me.With(U32, us, G.Aged(), 0, x), bs, ws, cs, {==}, r, there(us, G.Aged(), x, rm, {==})), Some.of(Me.At(U32, us, G.Aged(), 0), L.there(us, G.Aged(), rm, {==}))),
        at2(n, Me.With(U32, us, G.Aged(), 0, x), bs, ws, cs, e, Lv.eval.to(G.V(G.Ent()), G.Aged(), x, n, us, bs, e, {==}, he), hw, room(us, G.Aged(), x, rm), set.split(G.Fc(), Clip(G.Fc()), D3(), n, Me.With(U32, us, G.Aged(), 0, x), bs, ws, cs, r)))

def Seven.done(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Five(n, ws, bs), Watched(n, ws, bs, e))

def seven.join(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +e: U32, h: At1(n, ws, bs, e)) -> Seven.done(n, ws, bs, e):
  match h:
    case (a, (b, (c, (d, (f, w))))):
      ((a, (b, (c, (d, f)))), w)

def seven(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +rm: L.Room(us), +r: Lv.Ran(Seven(), n, us, bs, ws, cs)) -> Seven.done(n, ws, bs, e):
  seven.join(n, ws, bs, e, at1(n, us, bs, ws, cs, e, he, Lv.after(Seven(), Lv.Fact.exp{G.V(G.Ent()), n, bs, Some{e}}, n, us, bs, ws, cs, {==}, r, he), rm, set.split(G.Aged(), Clip(G.Aged()), D2(), n, us, bs, ws, cs, r)))

# The two words
# -------------

def apart.no(+t: U32, e: {U32.sub(t, 1920) == U32.sub(t, 2) : U32}) -> {1920 == 2 : U32}:
  +u = U32.sub(t, 2)
  +a : {U32.add(1920, u) == t : U32} = Equal.trans(U32, U32.add(1920, U32.sub(t, 2)), U32.add(U32.sub(t, 2), 1920), t, Gr.comm(1920, U32.sub(t, 2)), (%e : {U32.add(_, 1920) == t : U32}; Gr.back(t, 1920)))
  +b : {U32.add(2, u) == t : U32} = Equal.trans(U32, U32.add(2, U32.sub(t, 2)), U32.add(U32.sub(t, 2), 2), t, Gr.comm(2, U32.sub(t, 2)), Gr.back(t, 2))
  Equal.trans(U32, 1920, U32.sub(t, U32.sub(t, 2)), 2, Equal.sym(U32, U32.sub(t, U32.sub(t, 2)), 1920, (%a : {U32.sub(_, U32.sub(t, 2)) == 1920 : U32}; Gr.forth(1920, U32.sub(t, 2)))), (%b : {U32.sub(_, U32.sub(t, 2)) == 2 : U32}; Gr.forth(2, U32.sub(t, 2))))

def apart.if(q: Bool, +t: U32, +e: {U32.is_eq(U32.sub(t, 1920), U32.sub(t, 2)) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ff({True{} == False{} : Bool}, (%Equal.sym(U32, 1920, 2, apart.no(t, No.eq.of(U32.sub(t, 1920), U32.sub(t, 2), e))) : {U32.is_eq(2, _) == True{} : Bool}; {==}))
    case False{}:
      {==}

def apart(+t: U32) -> {U32.is_eq(U32.sub(t, 1920), U32.sub(t, 2)) == False{} : Bool}:
  apart.if(U32.is_eq(U32.sub(t, 1920), U32.sub(t, 2)), t, {==})

def base.at(+k: U32, +j: U32, +n: U32, +us: Vs(), +bs: Mm.Buffers, s: Sigma<U32, t => {Lv.Eval(First(), n, us, bs) == Some{t} : Maybe<&2, U32>} & {Some{U32.sub(t, k)} == Some{j} : Maybe<&2, U32>}>) -> Hp.Ex(U32, t => Gc.And({Lv.Eval(First(), n, us, bs) == Some{t} : Maybe<&2, U32>}, {U32.sub(t, k) == j : U32})):
  match s:
    case (+t, (e, h)):
      (t, (e, K.some.inj(U32, U32.sub(t, k), j, h)))

# us, b0: before; b1, b2: after the first and the second write
def two(+n: U32, +us: Vs(), +b0: Mm.Buffers, +b1: Mm.Buffers, +b2: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: U32, +j: U32, +i: U32, +k: U32, +w1: {Me.Write(b0, 1, j, e) == Some{b1} : Maybe<&2, Mm.Buffers>}, +w2: {Me.Write(b1, 1, i, k) == Some{b2} : Maybe<&2, Mm.Buffers>}, +hk: {Lv.Eval(Keeps(), n, us, b1) == Some{k} : Maybe<&2, U32>}, +hi: {Lv.Eval(Place(2), n, us, b1) == Some{i} : Maybe<&2, U32>}, +r: Lv.Ran(Seven(), n, us, b2, ws, cs),
    s: Hp.Ex(U32, t => Gc.And({Lv.Eval(First(), n, us, b0) == Some{t} : Maybe<&2, U32>}, {U32.sub(t, 1920) == j : U32}))) -> Two(n, ws, b2, e):
  match s:
    case (+t, (+ht, +ej)):
      +h1 = Equal.trans(Maybe<&2, U32>, Lv.Eval(First(), n, us, b1), Lv.Eval(First(), n, us, b0), Some{t}, Lv.eval.off(First(), 1, j, e, n, us, b0, b1, w1, {==}), ht)
      +h2 = Equal.trans(Maybe<&2, U32>, Lv.Eval(First(), n, us, b2), Lv.Eval(First(), n, us, b1), Some{t}, Lv.eval.off(First(), 1, i, k, n, us, b1, b2, w2, {==}), h1)
      +ei = same(Lv.Eval(Place(2), n, us, b1), U32.sub(t, 2), i, place.at(n, us, b1, t, 2, h1), hi)
      +g2 = Lv.held.new(b1, 1, i, k, b2, w2)
      +g1 = Lv.held.other(b1, 1, j, e, i, k, b2, (%ej : {U32.is_eq(_, i) == False{} : Bool}; %ei : {U32.is_eq(U32.sub(t, 1920), _) == False{} : Bool}; apart(t)), Lv.held.new(b0, 1, j, e, b1, w1), w2)
      (t, (Lv.after(Seven(), Lv.Fact.exp{First(), n, b2, Some{t}}, n, us, b2, ws, cs, {==}, r, h2), ((%Equal.sym(U32, U32.sub(t, 1920), j, ej) : Lv.Held(b2, 1, _, e); g1),
        (k, (Lv.after(Seven(), Lv.Fact.exp{Keeps(), n, b2, Some{k}}, n, us, b2, ws, cs, {==}, r, Equal.trans(Maybe<&2, U32>, Lv.Eval(Keeps(), n, us, b2), Lv.Eval(Keeps(), n, us, b1), Some{k}, Lv.eval.off(Keeps(), 1, i, k, n, us, b1, b2, w2, {==}), hk)), (%Equal.sym(U32, U32.sub(t, 2), i, ei) : Lv.Held(b2, 1, _, k); g2))))))

def topped.join(+n: U32, +us: Vs(), +ws: Vs(), +b2: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +he: Is(us, G.Ent(), e), +r: Lv.Ran(Seven(), n, us, b2, ws, cs), t: Two(n, ws, b2, e), s: Seven.done(n, ws, b2, e)) -> Topped(n, ws, cs):
  match s:
    case (f, w):
      %Equal.sym(Mm.Buffers, cs, b2, Lv.after(Seven(), Lv.Fact.all{b2}, n, us, b2, ws, cs, {==}, r, {==})) : Topped(n, ws, _)
      (e, (Lv.after(Seven(), Lv.Fact.exp{G.V(G.Ent()), n, b2, Some{e}}, n, us, b2, ws, cs, {==}, r, he), (t, (f, w))))

def topped.two(+n: U32, +us: Vs(), +b0: Mm.Buffers, +b1: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +e: U32, +j: U32, +vj: {Lv.Eval(Place(1920), n, us, b0) == Some{j} : Maybe<&2, U32>}, +he: Is(us, G.Ent(), e), +w1: {Me.Write(b0, 1, j, e) == Some{b1} : Maybe<&2, Mm.Buffers>}, s: Lv.Wrote(1, Place(2), Keeps(), Seven(), n, us, b1, ws, cs)) -> Topped(n, ws, cs):
  match s:
    case (+i, (+k, (+b2, (+vi, (+vk, (+w2, +r)))))):
      topped.join(n, us, ws, b2, cs, e, he, r, two(n, us, b0, b1, b2, ws, cs, e, j, i, k, w1, w2, vk, vi, r, base.at(1920, j, n, us, b0, Ro.bind.split(U32, U32, Lv.Eval(First(), n, us, b0), a => Some{U32.sub(a, 1920)}, j, vj))), seven(n, us, b2, ws, cs, e, he, rm, r))

def topped.one(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), s: Lv.Wrote(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()), n, us, bs, ws, cs)) -> Topped(n, ws, cs):
  match s:
    case (+j, (+e, (+b1, (+vj, (+he, (+w1, r)))))):
      topped.two(n, us, bs, b1, ws, cs, rm, e, j, vj, he, w1, Lv.wrote(1, Place(2), Keeps(), Seven(), n, us, b1, ws, cs, r))

# LEMMA
def facts(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), r: Lv.Ran(Top(), n, us, bs, ws, cs)) -> Topped(n, ws, cs):
  topped.one(n, us, bs, ws, cs, rm, Lv.wrote(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()), n, us, bs, ws, cs, r))

# LEMMA. Top a second time changes nothing
def again(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), r: Lv.Ran(Top(), n, us, bs, ws, cs)) -> Stays(Top(), n, ws, cs):
  back(n, ws, cs, facts(n, us, bs, ws, cs, rm, r))

# With no entry, no entry is old: Aged stays 0
def aged.set(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +he: Is(us, G.Ent(), 0), +ha: Is(us, G.Aged(), 0), s: Step(G.Aged(), Clip(G.Aged()), D2(), n, us, bs, ws, cs)) -> Is(ws, G.Aged(), 0):
  match s:
    case (+x, (+v, +r)):
      +e = same(Lv.Eval(Clip(G.Aged()), n, us, bs), x, 0, v, clip.eval(G.Aged(), n, us, bs, 0, 0, he, ha))
      Lv.after(D2(), Lv.Fact.exp{G.V(G.Aged()), n, bs, Some{0}}, n, Me.With(U32, us, G.Aged(), 0, x), bs, ws, cs, {==}, r, (%e : Is(Me.With(U32, us, G.Aged(), 0, x), G.Aged(), _); there(us, G.Aged(), x, rm, {==})))

def aged.two(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +he: Is(us, G.Ent(), 0), +ha: Is(us, G.Aged(), 0), s: Lv.Wrote(1, Place(2), Keeps(), Seven(), n, us, bs, ws, cs)) -> Is(ws, G.Aged(), 0):
  match s:
    case (_, (_, (+b2, (_, (_, (_, r)))))):
      aged.set(n, us, b2, ws, cs, rm, he, ha, set.split(G.Aged(), Clip(G.Aged()), D2(), n, us, b2, ws, cs, r))

def aged.one(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +he: Is(us, G.Ent(), 0), +ha: Is(us, G.Aged(), 0), s: Lv.Wrote(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()), n, us, bs, ws, cs)) -> Is(ws, G.Aged(), 0):
  match s:
    case (_, (_, (+b1, (_, (_, (_, r)))))):
      aged.two(n, us, b1, ws, cs, rm, he, ha, Lv.wrote(1, Place(2), Keeps(), Seven(), n, us, b1, ws, cs, r))

def aged(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), +he: Is(us, G.Ent(), 0), +ha: Is(us, G.Aged(), 0), r: Lv.Ran(Top(), n, us, bs, ws, cs)) -> Is(ws, G.Aged(), 0):
  aged.one(n, us, bs, ws, cs, rm, he, ha, Lv.wrote(1, Place(1920), G.V(G.Ent()), Ma.Put(1, Place(2), Keeps(), Seven()), n, us, bs, ws, cs, r))

# The phase of the last entry, as the slice has it now
# ----------------------------------------------------

def Last.ask() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Older())

def Last.phase() -> Sh.Exp:
  Ma.Or0(Last.ask(), Phase())

def last.eval(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +q: U32, +m: U32, +he: Is(vs, G.Ent(), e), +hq: {Lv.Eval(Older(), n, vs, bs) == Some{q} : Maybe<&2, U32>}, +hm: {Lv.Eval(Phase(), n, vs, bs) == Some{m} : Maybe<&2, U32>}) -> {Lv.Eval(Last.phase(), n, vs, bs) == Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), q), m, 0)} : Maybe<&2, U32>}:
  +a = Lv.bind(U32, U32, Lv.Eval(Ma.Ne(G.V(G.Ent()), G.K(0)), n, vs, bs), +x => Maybe.bind(&2, U32, U32, Lv.Eval(Older(), n, vs, bs), y => Some{U32.and(x, y)}), Me.Bit(U32.is_ne(e, 0)), Some{U32.and(Me.Bit(U32.is_ne(e, 0)), q)}, Lv.bind(U32, U32, Me.At(U32, vs, G.Ent(), 0), x => Some{Me.Bit(U32.is_ne(x, 0))}, e, Some{Me.Bit(U32.is_ne(e, 0))}, he, {==}),
    Lv.bind(U32, U32, Lv.Eval(Older(), n, vs, bs), y => Some{U32.and(Me.Bit(U32.is_ne(e, 0)), y)}, q, Some{U32.and(Me.Bit(U32.is_ne(e, 0)), q)}, hq, {==}))
  Lv.bind(U32, U32, Lv.Eval(Last.ask(), n, vs, bs), +c => Maybe.bind(&2, U32, U32, Lv.Eval(Phase(), n, vs, bs), +x => Some{Me.Pick(c, x, 0)}), U32.and(Me.Bit(U32.is_ne(e, 0)), q), Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), q), m, 0)}, a,
    Lv.bind(U32, U32, Lv.Eval(Phase(), n, vs, bs), x => Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), q), x, 0)}, m, Some{Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), q), m, 0)}, hm, {==}))

def older.is(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +f: U32, +he: Is(vs, G.Ent(), e), +hf: Is(vs, G.Fc(), f)) -> {Lv.Eval(Older(), n, vs, bs) == Some{Me.Bit(U32.is_eq(e, f))} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Me.At(U32, vs, G.Ent(), 0), +x => Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Fc(), 0), y => Some{Me.Bit(U32.is_eq(x, y))}), e, Some{Me.Bit(U32.is_eq(e, f))}, he, Lv.bind(U32, U32, Me.At(U32, vs, G.Fc(), 0), y => Some{Me.Bit(U32.is_eq(e, y))}, f, Some{Me.Bit(U32.is_eq(e, f))}, hf, {==}))

# a: there is an entry; b: it is the first that no lane has
def picked(a: Bool, b: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +m: U32, +hm: {Lv.Eval(Phase(), n, vs, bs) == Some{m} : Maybe<&2, U32>}, w: Gc.Alt(Gc.And({a == False{} : Bool}, Is(vs, G.Phase(), 0)), Gc.And({a == True{} : Bool}, Phased(n, vs, bs, Me.Bit(b))))) -> Is(vs, G.Phase(), Me.Pick(U32.and(Me.Bit(a), Me.Bit(b)), m, 0)):
  match a b w:
    case False{} False{} Inl{Tuple{_, z}}:
      z
    case False{} True{} Inl{Tuple{_, z}}:
      z
    case False{} _ Inr{Tuple{h, _}}:
      K.ff(Is(vs, G.Phase(), Me.Pick(U32.and(Me.Bit(False{}), Me.Bit(b)), m, 0)), h)
    case True{} _ Inl{Tuple{h, _}}:
      K.ft(Is(vs, G.Phase(), Me.Pick(U32.and(Me.Bit(True{}), Me.Bit(b)), m, 0)), h)
    case True{} False{} Inr{Tuple{_, Inl{Tuple{_, z}}}}:
      z
    case True{} False{} Inr{Tuple{_, Inr{Tuple{h, _}}}}:
      K.ff(Is(vs, G.Phase(), 0), h)
    case True{} True{} Inr{Tuple{_, Inl{Tuple{h, _}}}}:
      K.ft(Is(vs, G.Phase(), m), h)
    case True{} True{} Inr{Tuple{_, Inr{Tuple{_, Tuple{+x, Tuple{+v, +z}}}}}}:
      (%same(Lv.Eval(Phase(), n, vs, bs), x, m, v, hm) : Is(vs, G.Phase(), _); z)

def with.older(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: U32, +q: U32, +hq: {Lv.Eval(Older(), n, vs, bs) == Some{q} : Maybe<&2, U32>}, w: Watched(n, vs, bs, e)) -> Gc.Alt(Gc.And({U32.is_ne(e, 0) == False{} : Bool}, Is(vs, G.Phase(), 0)), Gc.And({U32.is_ne(e, 0) == True{} : Bool}, Phased(n, vs, bs, q))):
  match w:
    case Inl{(h, (_, z))}:
      Inl{(h, z)}
    case Inr{(h, (_, (+p, (v, r))))}:
      Inr{(h, (%same(Lv.Eval(Older(), n, vs, bs), p, q, v, hq) : Phased(n, vs, bs, _); r))}

# LEMMA. m: the word is there
def last.fix(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +m: U32, +hm: {Lv.Eval(Phase(), n, vs, bs) == Some{m} : Maybe<&2, U32>}, h: Topped(n, vs, bs)) -> Fix(G.Phase(), Last.phase(), n, vs, bs):
  match h:
    case (+e, (+he, (_, ((_, ((+f, (_, +hf)), _)), w)))):
      +hq = older.is(n, vs, bs, e, f, he, hf)
      (Me.Pick(U32.and(Me.Bit(U32.is_ne(e, 0)), Me.Bit(U32.is_eq(e, f))), m, 0), (last.eval(n, vs, bs, e, Me.Bit(U32.is_eq(e, f)), m, he, hq, hm), picked(U32.is_ne(e, 0), U32.is_eq(e, f), n, vs, bs, m, hm, with.older(n, vs, bs, e, Me.Bit(U32.is_eq(e, f)), hq, w))))
