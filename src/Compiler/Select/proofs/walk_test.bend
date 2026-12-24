# selection: the tests of a function of arrays
# ============================================
#
# When the test says that an array is flat and has the element i, the numbers are those that Flow
# needs to go down to this element.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_num.bend as Su
import ./sim_seen.bend as Sk
import ./sim_open.bend as So
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_spec.bend as A

def None1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.none{}}

def Nil1() -> Maybe<&2, Nt.Wd>:
  Some{Nt.Wd.nil{}}

# Values
# ------

def Is.u32(+v: Fl.Val) -> Data:
  Hp.Ex(U32, u => {v == Fl.Val.u32{u} : Fl.Val})

def u32.of(v: Fl.Val, h: {Fl.Val.is_num(Nt.Num.u32{}, v) == True{} : Bool}) -> Is.u32(v):
  match v:
    case Fl.Val.u32{+u}:
      (u, {==})
    case Fl.Val.lab{+a}:
      K.ff(Is.u32(Fl.Val.lab{a}), h)
    case Fl.Val.rfl{}:
      K.ff(Is.u32(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(Is.u32(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff(Is.u32(Fl.Val.tup{q, a, b}), h)
    case Fl.Val.ctor{+k, +vs}:
      K.ff(Is.u32(Fl.Val.ctor{k, vs}), h)
    case Fl.Val.nat{+n}:
      K.ff(Is.u32(Fl.Val.nat{n}), h)
    case Fl.Val.word{+n, +w}:
      K.ff(Is.u32(Fl.Val.word{n, w}), h)
    case Fl.Val.odd{+k}:
      K.ff(Is.u32(Fl.Val.odd{k}), h)
    case Fl.Val.fun{+f, +vs}:
      K.ff(Is.u32(Fl.Val.fun{f, vs}), h)
    case Fl.Val.exp{+f, +vs}:
      K.ff(Is.u32(Fl.Val.exp{f, vs}), h)
    case Fl.Val.nil{}:
      K.ff(Is.u32(Fl.Val.nil{}), h)
    case Fl.Val.con{+a, +b}:
      K.ff(Is.u32(Fl.Val.con{a, b}), h)

def Is.nat(+v: Fl.Val) -> Data:
  Hp.Ex(Nat, u => {v == Fl.Val.nat{u} : Fl.Val})

def nat.of(v: Fl.Val, h: {Fl.Val.is_num(Nt.Num.nat{}, v) == True{} : Bool}) -> Is.nat(v):
  match v:
    case Fl.Val.nat{+u}:
      (u, {==})
    case Fl.Val.lab{+a}:
      K.ff(Is.nat(Fl.Val.lab{a}), h)
    case Fl.Val.rfl{}:
      K.ff(Is.nat(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(Is.nat(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff(Is.nat(Fl.Val.tup{q, a, b}), h)
    case Fl.Val.ctor{+k, +vs}:
      K.ff(Is.nat(Fl.Val.ctor{k, vs}), h)
    case Fl.Val.u32{+n}:
      K.ff(Is.nat(Fl.Val.u32{n}), h)
    case Fl.Val.word{+n, +w}:
      K.ff(Is.nat(Fl.Val.word{n, w}), h)
    case Fl.Val.odd{+k}:
      K.ff(Is.nat(Fl.Val.odd{k}), h)
    case Fl.Val.fun{+f, +vs}:
      K.ff(Is.nat(Fl.Val.fun{f, vs}), h)
    case Fl.Val.exp{+f, +vs}:
      K.ff(Is.nat(Fl.Val.exp{f, vs}), h)
    case Fl.Val.nil{}:
      K.ff(Is.nat(Fl.Val.nil{}), h)
    case Fl.Val.con{+a, +b}:
      K.ff(Is.nat(Fl.Val.con{a, b}), h)

# whether v is the constructor b of Bool
def Exact(+b: Bool, +v: Fl.Val) -> Bool:
  Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Nt.Name.bool(b)) && Nat.is_eq(0n, Sv.View.count(Fl.Val.view(v)))

def len.zero(+n: Nat, h: Ss.T(Nat.is_eq(0n, n))) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({1n+p == 0n : Nat}, h)

def bool.ctor(+b: Bool, +k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{})), +h: {Exact(b, Fl.Val.ctor{k, vs}) == True{} : Bool}) -> {Fl.Val.ctor{k, vs} == Fl.Val.bool(b) : Fl.Val}:
  %Np.name.eq(k, Nt.Name.bool(b), K.and.l(Sd.Name.is_eq(k, Nt.Name.bool(b)), Nat.is_eq(0n, Fl.Val.length(vs)), h)) : {Fl.Val.ctor{k, vs} == Fl.Val.ctor{_, Fl.Val.nil{}} : Fl.Val}
  Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.ctor{k, x}, vs, Fl.Val.nil{}, So.no.fields(vs, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), good), len.zero(Fl.Val.length(vs), K.and.r(Sd.Name.is_eq(k, Nt.Name.bool(b)), Nat.is_eq(0n, Fl.Val.length(vs)), h))))

def bool.of(b: Bool, v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +h: {Exact(b, v) == True{} : Bool}) -> {v == Fl.Val.bool(b) : Fl.Val}:
  match b v:
    case True{} Fl.Val.ctor{+k, +vs}:
      bool.ctor(True{}, k, vs, good, h)
    case False{} Fl.Val.ctor{+k, +vs}:
      bool.ctor(False{}, k, vs, good, h)
    case True{} Fl.Val.lab{+a}:
      K.ff({Fl.Val.lab{a} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.lab{+a}:
      K.ff({Fl.Val.lab{a} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.rfl{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.rfl{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.opq{}:
      K.ff({Fl.Val.opq{} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.opq{}:
      K.ff({Fl.Val.opq{} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.tup{+q, +a, +c}:
      K.ff({Fl.Val.tup{q, a, c} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.tup{+q, +a, +c}:
      K.ff({Fl.Val.tup{q, a, c} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.nat{0n}:
      K.ff({Fl.Val.nat{0n} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.nat{0n}:
      K.ff({Fl.Val.nat{0n} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.nat{1n+(+n)}:
      K.ff({Fl.Val.nat{1n+n} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.nat{1n+(+n)}:
      K.ff({Fl.Val.nat{1n+n} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.u32{U32{+w}}:
      K.ff({Fl.Val.u32{U32{w}} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.u32{U32{+w}}:
      K.ff({Fl.Val.u32{U32{w}} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.word{0n, +w}:
      K.ff({Fl.Val.word{0n, w} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.word{0n, +w}:
      K.ff({Fl.Val.word{0n, w} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.word{1n+(+n), WCon{+c, +w}}:
      K.ff({Fl.Val.word{1n+n, WCon{c, w}} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.word{1n+(+n), WCon{+c, +w}}:
      K.ff({Fl.Val.word{1n+n, WCon{c, w}} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.odd{+k}:
      K.ff({Fl.Val.odd{k} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.odd{+k}:
      K.ff({Fl.Val.odd{k} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.fun{+f, +vs}:
      K.ff({Fl.Val.fun{f, vs} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.fun{+f, +vs}:
      K.ff({Fl.Val.fun{f, vs} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.exp{+f, +vs}:
      K.ff({Fl.Val.exp{f, vs} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.exp{+f, +vs}:
      K.ff({Fl.Val.exp{f, vs} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.nil{}:
      K.ff({Fl.Val.nil{} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.nil{}:
      K.ff({Fl.Val.nil{} == Fl.Val.bool(False{}) : Fl.Val}, h)
    case True{} Fl.Val.con{+a, +c}:
      K.ff({Fl.Val.con{a, c} == Fl.Val.bool(True{}) : Fl.Val}, h)
    case False{} Fl.Val.con{+a, +c}:
      K.ff({Fl.Val.con{a, c} == Fl.Val.bool(False{}) : Fl.Val}, h)

# The test
# --------

def When(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(t, r, Nil1())

def T1(+o: Nt.Test, +w: Nt.Wd) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, Some{w}, None1())

def T2(+r: Nt.Rel, +w: Nt.Wd, +y: Maybe<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(Nt.Test.rel{r}, Some{w}, y)

def Count(+c: U32) -> Maybe<&2, Nt.Wd>:
  Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{c}))

# the test of the word wa of the array, and of the words of n, i and z. r: what it gives then
def Inside(+c: U32, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(T1(Nt.Test.num{Nt.Num.u32{}}, wn), When(T1(Nt.Test.num{Nt.Num.u32{}}, wi), When(T2(Nt.Rel.eq{}, wn, Count(c)), When(T2(Nt.Rel.lt{}, wi, Some{wn}),
    Nt.Exp.if.run(T2(Nt.Rel.lt{}, wi, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{wn}, None1())), When(T1(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, wz), r), When(T1(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, wz), r))))))

# r is what q gives when P is so, else it is nil
def Says(+r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data) -> Data:
  Gc.Alt({r == Nil1() : Maybe<&2, Nt.Wd>}, K.P2(P, {r == q : Maybe<&2, Nt.Wd>}))

def when(b: Bool, +t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, e: {t == Some{b} : Maybe<&2, Bool>}, go: {b == True{} : Bool} -> Says(r, q, P)) -> Says(When(t, r), q, P):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{True{}}, e) : Says(When(_, r), q, P)
      go({==})
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, e) : Says(When(_, r), q, P)
      Inl{{==}}

def pick(b: Bool, +t: Maybe<&2, Bool>, +r1: Maybe<&2, Nt.Wd>, +r2: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, e: {t == Some{b} : Maybe<&2, Bool>}, go: {b == True{} : Bool} -> Says(r1, q, P), no: {b == False{} : Bool} -> Says(r2, q, P)) -> Says(Nt.Exp.if.run(t, r1, r2), q, P):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{True{}}, e) : Says(Nt.Exp.if.run(_, r1, r2), q, P)
      go({==})
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, e) : Says(Nt.Exp.if.run(_, r1, r2), q, P)
      no({==})

# Numbers
# -------

# the word of a U32
def Wu(+u: U32) -> Nt.Wd:
  Sl.Wd.of(Fl.Val.u32{u})

def rel.count(u: U32, c: U32) -> {T2(Nt.Rel.eq{}, Wu(u), Count(c)) == Some{U32.is_eq(u, c)} : Maybe<&2, Bool>}:
  match u c:
    case U32{_} U32{_}:
      {==}

def rel.lt(u: U32, c: U32) -> {T2(Nt.Rel.lt{}, Wu(u), Some{Wu(c)}) == Some{U32.is_lt(u, c)} : Maybe<&2, Bool>}:
  match u c:
    case U32{_} U32{_}:
      {==}

def shr.by(u: U32, c: U32) -> {T2(Nt.Rel.lt{}, Wu(u), Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{c}))) == Some{U32.is_lt(u, c)} : Maybe<&2, Bool>}:
  match u c:
    case U32{_} U32{_}:
      {==}

def shr.exp(c: U32) -> {Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{Wu(c)}, None1()) == Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{U32.shr(c)})) : Maybe<&2, Nt.Wd>}:
  match c:
    case U32{_}:
      {==}

def rel.half(+u: U32, +c: U32) -> {T2(Nt.Rel.lt{}, Wu(u), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{Wu(c)}, None1())) == Some{U32.is_lt(u, U32.shr(c))} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{Wu(c)}, None1()), Nt.Wd.fit(Nt.Number.wd(Nt.Number.u32{U32.shr(c)})), shr.exp(c)) : {T2(Nt.Rel.lt{}, Wu(u), _) == Some{U32.is_lt(u, U32.shr(c))} : Maybe<&2, Bool>}
  shr.by(u, U32.shr(c))

def u32.word(u: U32, +b: Sv.Ad) -> {Sv.Val.word(Fl.Val.u32{u}, b) == Wu(u) : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

# What the test says
# ------------------

def when.no(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, no: {t == Some{False{}} : Maybe<&2, Bool>}) -> {When(t, r) == Nil1() : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Bool>, t, Some{False{}}, no) : {When(_, r) == Nil1() : Maybe<&2, Nt.Wd>}
  {==}

# the word of a value
def Vs(+w: Nt.Wd) -> Data:
  {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}

def Sort.is_value(s: Nt.Sort) -> Bool:
  match s:
    case Nt.Sort.value{}:
      True{}
    case _:
      False{}

def bad(+w: Nt.Wd, n: {Sort.is_value(Nt.Wd.sort(w)) == False{} : Bool}, h: Vs(w)) -> {False{} == True{} : Bool}:
  %n : {_ == True{} : Bool}
  %Equal.sym(Nt.Sort, Nt.Wd.sort(w), Nt.Sort.value{}, h) : {Sort.is_value(_) == True{} : Bool}
  {==}

def Num.says(+w: Nt.Wd) -> Data:
  Gc.Alt({T1(Nt.Test.num{Nt.Num.u32{}}, w) == Some{False{}} : Maybe<&2, Bool>}, K.P2({T1(Nt.Test.num{Nt.Num.u32{}}, w) == Some{True{}} : Maybe<&2, Bool>}, Hp.Ex(U32, u => {w == Wu(u) : Nt.Wd})))

def num.says(w: Nt.Wd, h: Vs(w)) -> Num.says(w):
  match w:
    case Nt.Wd.ptr{+a, +b, +c}:
      Inl{{==}}
    case Nt.Wd.ctor{+a}:
      Inl{{==}}
    case Nt.Wd.odd{+a}:
      Inl{{==}}
    case Nt.Wd.lab{+a}:
      Inl{{==}}
    case Nt.Wd.rfl{}:
      Inl{{==}}
    case Nt.Wd.opq{}:
      Inl{{==}}
    case Nt.Wd.nil{}:
      Inl{{==}}
    case Nt.Wd.nat{+a}:
      Inl{{==}}
    case Nt.Wd.word{+a, +b}:
      Inl{{==}}
    case Nt.Wd.u32{+a}:
      Inr{({==}, (U32{a}, {==}))}
    case Nt.Wd.fun{+a}:
      Inl{{==}}
    case Nt.Wd.exp{+a}:
      Inl{{==}}
    case Nt.Wd.none{}:
      K.ff(Num.says(Nt.Wd.none{}), bad(Nt.Wd.none{}, {==}, h))
    case Nt.Wd.hdr{+a, +b}:
      K.ff(Num.says(Nt.Wd.hdr{a, b}), bad(Nt.Wd.hdr{a, b}, {==}, h))
    case Nt.Wd.fwd{+a}:
      K.ff(Num.says(Nt.Wd.fwd{a}), bad(Nt.Wd.fwd{a}, {==}, h))
    case Nt.Wd.adr{+a}:
      K.ff(Num.says(Nt.Wd.adr{a}), bad(Nt.Wd.adr{a}, {==}, h))
    case Nt.Wd.num{+a}:
      K.ff(Num.says(Nt.Wd.num{a}), bad(Nt.Wd.num{a}, {==}, h))
    case Nt.Wd.arr{+a, +b, +c}:
      Inl{{==}}
    case Nt.Wd.flat{+a, +b}:
      K.ff(Num.says(Nt.Wd.flat{a, b}), bad(Nt.Wd.flat{a, b}, {==}, h))
    case Nt.Wd.slot{+a, +b}:
      K.ff(Num.says(Nt.Wd.slot{a, b}), bad(Nt.Wd.slot{a, b}, {==}, h))
    case Nt.Wd.raw{+a}:
      K.ff(Num.says(Nt.Wd.raw{a}), bad(Nt.Wd.raw{a}, {==}, h))

def Exact.says(+b: Bool, +w: Nt.Wd) -> Data:
  Hp.Ex(Bool, q => {T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, w) == Some{q} : Maybe<&2, Bool>})

def exact.says(w: Nt.Wd, +b: Bool, h: Vs(w)) -> Exact.says(b, w):
  match w:
    case Nt.Wd.ptr{+a, +e, +c}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.ptr{a, e, c}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.ptr{a, e, c})), {==})
    case Nt.Wd.ctor{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.ctor{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.ctor{a})), {==})
    case Nt.Wd.odd{+a}:
      (False{}, {==})
    case Nt.Wd.lab{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.lab{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.lab{a})), {==})
    case Nt.Wd.rfl{}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.rfl{}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.rfl{})), {==})
    case Nt.Wd.opq{}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.opq{}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.opq{})), {==})
    case Nt.Wd.nil{}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.nil{}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.nil{})), {==})
    case Nt.Wd.nat{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.nat{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.nat{a})), {==})
    case Nt.Wd.word{+a, +c}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.word{a, c}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.word{a, c})), {==})
    case Nt.Wd.u32{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.u32{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.u32{a})), {==})
    case Nt.Wd.fun{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.fun{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.fun{a})), {==})
    case Nt.Wd.exp{+a}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.exp{a}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.exp{a})), {==})
    case Nt.Wd.none{}:
      K.ff(Exact.says(b, Nt.Wd.none{}), bad(Nt.Wd.none{}, {==}, h))
    case Nt.Wd.hdr{+a, +e}:
      K.ff(Exact.says(b, Nt.Wd.hdr{a, e}), bad(Nt.Wd.hdr{a, e}, {==}, h))
    case Nt.Wd.fwd{+a}:
      K.ff(Exact.says(b, Nt.Wd.fwd{a}), bad(Nt.Wd.fwd{a}, {==}, h))
    case Nt.Wd.adr{+a}:
      K.ff(Exact.says(b, Nt.Wd.adr{a}), bad(Nt.Wd.adr{a}, {==}, h))
    case Nt.Wd.num{+a}:
      K.ff(Exact.says(b, Nt.Wd.num{a}), bad(Nt.Wd.num{a}, {==}, h))
    case Nt.Wd.arr{+a, +e, +c}:
      (Nt.Label.is(Nt.Wd.label(Nt.Wd.arr{a, e, c}), Nt.Name.bool(b)) && Nat.is_eq(0n, Nt.Wd.count(Nt.Wd.arr{a, e, c})), {==})
    case Nt.Wd.flat{+a, +e}:
      K.ff(Exact.says(b, Nt.Wd.flat{a, e}), bad(Nt.Wd.flat{a, e}, {==}, h))
    case Nt.Wd.slot{+a, +e}:
      K.ff(Exact.says(b, Nt.Wd.slot{a, e}), bad(Nt.Wd.slot{a, e}, {==}, h))
    case Nt.Wd.raw{+a}:
      K.ff(Exact.says(b, Nt.Wd.raw{a}), bad(Nt.Wd.raw{a}, {==}, h))

# the numbers of an array of c elements, and what the test says of the word of the Bool
def Fits(+c: U32, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd) -> Data:
  Hp.Ex(U32, j => K.P2({wn == Wu(c) : Nt.Wd}, K.P2({wi == Wu(j) : Nt.Wd}, K.P2({U32.is_lt(j, c) == True{} : Bool}, {T1(Nt.Test.exact{Nt.Name.bool(U32.is_lt(j, U32.shr(c))), 0n}, wz) == Some{True{}} : Maybe<&2, Bool>}))))

def F2(+c: U32, +u: U32, +j: U32, +wz: Nt.Wd) -> Data:
  Fits(c, Wu(u), Wu(j), wz)

# the test of the Bool
def bool.says.of(+b: Bool, +c: U32, +j: U32, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +lt: {U32.is_lt(j, c) == True{} : Bool}, +e: {U32.is_lt(j, U32.shr(c)) == b : Bool}, +q0: Bool, +eq: {T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, wz) == Some{q0} : Maybe<&2, Bool>}) -> Says(When(T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, wz), r), r, F2(c, c, j, wz)):
  when(q0, T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, wz), r, r, F2(c, c, j, wz), eq,
    h => Inr{((j, ({==}, ({==}, (lt, (%Equal.sym(Bool, U32.is_lt(j, U32.shr(c)), b, e) : {T1(Nt.Test.exact{Nt.Name.bool(_), 0n}, wz) == Some{True{}} : Maybe<&2, Bool>}; Equal.trans(Maybe<&2, Bool>, T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, wz), Some{q0}, Some{True{}}, eq, Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, q0, True{}, h))))))), {==})})

def bool.says(+b: Bool, +c: U32, +j: U32, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +lt: {U32.is_lt(j, c) == True{} : Bool}, +e: {U32.is_lt(j, U32.shr(c)) == b : Bool}, q: Exact.says(b, wz)) -> Says(When(T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, wz), r), r, F2(c, c, j, wz)):
  match q:
    case Tuple{+q0, eq}:
      bool.says.of(b, c, j, wz, r, lt, e, q0, eq)

def Half2(+u: U32, +j: U32, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(T2(Nt.Rel.lt{}, Wu(j), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{Wu(u)}, None1())), When(T1(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, wz), r), When(T1(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, wz), r))

# the test of the place
def inside.lt(+c: U32, +j: U32, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +vz: Vs(wz)) -> Says(When(T2(Nt.Rel.lt{}, Wu(j), Some{Wu(c)}), Half2(c, j, wz, r)), r, F2(c, c, j, wz)):
  when(U32.is_lt(j, c), T2(Nt.Rel.lt{}, Wu(j), Some{Wu(c)}), Half2(c, j, wz, r), r, F2(c, c, j, wz), rel.lt(j, c), +lt =>
    pick(U32.is_lt(j, U32.shr(c)), T2(Nt.Rel.lt{}, Wu(j), Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{Wu(c)}, None1())), When(T1(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, wz), r), When(T1(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, wz), r), r, F2(c, c, j, wz), rel.half(j, c),
      +e => bool.says(True{}, c, j, wz, r, lt, e, exact.says(wz, True{}, vz)), +e => bool.says(False{}, c, j, wz, r, lt, e, exact.says(wz, False{}, vz))))

def inside.eq(+c: U32, +u: U32, +j: U32, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +vz: Vs(wz)) -> Says(When(T2(Nt.Rel.eq{}, Wu(u), Count(c)), When(T2(Nt.Rel.lt{}, Wu(j), Some{Wu(u)}), Half2(u, j, wz, r))), r, F2(c, u, j, wz)):
  when(U32.is_eq(u, c), T2(Nt.Rel.eq{}, Wu(u), Count(c)), When(T2(Nt.Rel.lt{}, Wu(j), Some{Wu(u)}), Half2(u, j, wz, r)), r, F2(c, u, j, wz), rel.count(u, c), h =>
    (%Equal.sym(U32, u, c, Q.eq.of(u, c, h)) : Says(When(T2(Nt.Rel.lt{}, Wu(j), Some{Wu(_)}), Half2(_, j, wz, r)), r, F2(c, _, j, wz)); inside.lt(c, j, wz, r, vz)))

def when.off(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, no: {t == Some{False{}} : Maybe<&2, Bool>}) -> Says(When(t, r), q, P):
  Inl{when.no(t, r, no)}

def when.on(+t: Maybe<&2, Bool>, +r: Maybe<&2, Nt.Wd>, +q: Maybe<&2, Nt.Wd>, -P: Data, on: {t == Some{True{}} : Maybe<&2, Bool>}, go: Says(r, q, P)) -> Says(When(t, r), q, P):
  %Equal.sym(Maybe<&2, Bool>, t, Some{True{}}, on) : Says(When(_, r), q, P)
  go

def Rest(+c: U32, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(T2(Nt.Rel.eq{}, wn, Count(c)), When(T2(Nt.Rel.lt{}, wi, Some{wn}),
    Nt.Exp.if.run(T2(Nt.Rel.lt{}, wi, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Some{wn}, None1())), When(T1(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, wz), r), When(T1(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, wz), r))))

def inside.i(+c: U32, +u: U32, +wn: Nt.Wd, +en: {wn == Wu(u) : Nt.Wd}, +wi: Nt.Wd, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +vz: Vs(wz), g: Num.says(wi)) -> Says(When(T1(Nt.Test.num{Nt.Num.u32{}}, wi), Rest(c, wn, wi, wz, r)), r, Fits(c, wn, wi, wz)):
  match g:
    case Inl{no}:
      when.off(T1(Nt.Test.num{Nt.Num.u32{}}, wi), Rest(c, wn, wi, wz, r), r, Fits(c, wn, wi, wz), no)
    case Inr{Tuple{yes, Tuple{+j, ei}}}:
      when.on(T1(Nt.Test.num{Nt.Num.u32{}}, wi), Rest(c, wn, wi, wz, r), r, Fits(c, wn, wi, wz), yes,
        (%Equal.sym(Nt.Wd, wn, Wu(u), en) : Says(Rest(c, _, wi, wz, r), r, Fits(c, _, wi, wz)); %Equal.sym(Nt.Wd, wi, Wu(j), ei) : Says(Rest(c, Wu(u), _, wz, r), r, Fits(c, Wu(u), _, wz)); inside.eq(c, u, j, wz, r, vz)))

def inside.n(+c: U32, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +vi: Vs(wi), +vz: Vs(wz), g: Num.says(wn)) -> Says(Inside(c, wn, wi, wz, r), r, Fits(c, wn, wi, wz)):
  match g:
    case Inl{no}:
      when.off(T1(Nt.Test.num{Nt.Num.u32{}}, wn), When(T1(Nt.Test.num{Nt.Num.u32{}}, wi), Rest(c, wn, wi, wz, r)), r, Fits(c, wn, wi, wz), no)
    case Inr{Tuple{yes, Tuple{+u, en}}}:
      when.on(T1(Nt.Test.num{Nt.Num.u32{}}, wn), When(T1(Nt.Test.num{Nt.Num.u32{}}, wi), Rest(c, wn, wi, wz, r)), r, Fits(c, wn, wi, wz), yes, inside.i(c, u, wn, en, wi, wz, r, vz, num.says(wi, vi)))

# LAW: the test gives r when the numbers fit an array of c elements, else nil
def inside(+c: U32, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd, +r: Maybe<&2, Nt.Wd>, +vn: Vs(wn), +vi: Vs(wi), +vz: Vs(wz)) -> Says(Inside(c, wn, wi, wz, r), r, Fits(c, wn, wi, wz)):
  inside.n(c, wn, wi, wz, r, vi, vz, num.says(wn, vn))

def exact.test(b: Bool, +z: Fl.Val, +a: Sv.Ad, +t: Ss.T(Fl.Val.is_term(z))) -> {T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, Sv.Val.word(z, a)) == Some{Exact(b, z)} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      Sk.test.exact(z, Nt.Name.bool(True{}), 0n, a, t)
    case False{}:
      Sk.test.exact(z, Nt.Name.bool(False{}), 0n, a, t)

# Expressions
# -----------

def when.exp(h: Ss.Here, +o: Nt.Test, +a: Nt.Exp, +b: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.when(o, a, b, x), ls) == When(Nt.State.test(Ss.Here.state(h), o, a, b, ls), Nt.State.exp(Ss.Here.state(h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def Raw(+a: Maybe<&2, Nt.Wd>, +n: Maybe<&2, Nt.Wd>, +i: Maybe<&2, Nt.Wd>, +z: Maybe<&2, Nt.Wd>, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(Nt.Exp.test.run(Nt.Test.arr{}, a, None1()), When(Nt.Exp.test.run(Nt.Test.num{Nt.Num.u32{}}, n, None1()), When(Nt.Exp.test.run(Nt.Test.num{Nt.Num.u32{}}, i, None1()), When(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, n, Nt.Exp.op.run(Nt.Op.count{}, a, None1())), When(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, i, n),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, i, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, n, None1())), When(Nt.Exp.test.run(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, z, None1()), r), When(Nt.Exp.test.run(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, z, None1()), r)))))))

# the first test: a is a flat array of 2^k elements
def inside.exp(h: Ss.Here, +a: Nt.Exp, +n: Nt.Exp, +i: Nt.Exp, +z: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +p: Nat, +s: Nat, +k: Nat, +wn: Nt.Wd, +wi: Nt.Wd, +wz: Nt.Wd, +ga: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{Nt.Wd.arr{p, s, k}} : Maybe<&2, Nt.Wd>}, +gn: {Nt.State.exp(Ss.Here.state(h), n, ls) == Some{wn} : Maybe<&2, Nt.Wd>},
  +gi: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{wi} : Maybe<&2, Nt.Wd>}, +gz: {Nt.State.exp(Ss.Here.state(h), z, ls) == Some{wz} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Sl.Exp.inside(a, n, i, z, x), ls) == Inside(U32.from_nat(Nt.Flat.size(k)), wn, wi, wz, Nt.State.exp(Ss.Here.state(h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(Ss.Here{m, r, g, new, old})
      +ma = {Nt.State.exp(st, a, ls) : Maybe<&2, Nt.Wd>}
      +mn = {Nt.State.exp(st, n, ls) : Maybe<&2, Nt.Wd>}
      +mi = {Nt.State.exp(st, i, ls) : Maybe<&2, Nt.Wd>}
      +mz = {Nt.State.exp(st, z, ls) : Maybe<&2, Nt.Wd>}
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, ma, Some{Nt.Wd.arr{p, s, k}}, ga) : {Raw(_, mn, mi, mz, mx) == Inside(U32.from_nat(Nt.Flat.size(k)), wn, wi, wz, mx) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, mn, Some{wn}, gn) : {Raw(Some{Nt.Wd.arr{p, s, k}}, _, mi, mz, mx) == Inside(U32.from_nat(Nt.Flat.size(k)), wn, wi, wz, mx) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, mi, Some{wi}, gi) : {Raw(Some{Nt.Wd.arr{p, s, k}}, Some{wn}, _, mz, mx) == Inside(U32.from_nat(Nt.Flat.size(k)), wn, wi, wz, mx) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, mz, Some{wz}, gz) : {Raw(Some{Nt.Wd.arr{p, s, k}}, Some{wn}, Some{wi}, _, mx) == Inside(U32.from_nat(Nt.Flat.size(k)), wn, wi, wz, mx) : Maybe<&2, Nt.Wd>}
      {==}

def raw.no(+a: Maybe<&2, Nt.Wd>, +n: Maybe<&2, Nt.Wd>, +i: Maybe<&2, Nt.Wd>, +z: Maybe<&2, Nt.Wd>, +r: Maybe<&2, Nt.Wd>, no: {Nt.Exp.test.run(Nt.Test.arr{}, a, None1()) == Some{False{}} : Maybe<&2, Bool>}) -> {Raw(a, n, i, z, r) == Nil1() : Maybe<&2, Nt.Wd>}:
  when.no(Nt.Exp.test.run(Nt.Test.arr{}, a, None1()), When(Nt.Exp.test.run(Nt.Test.num{Nt.Num.u32{}}, n, None1()), When(Nt.Exp.test.run(Nt.Test.num{Nt.Num.u32{}}, i, None1()), When(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.eq{}}, n, Nt.Exp.op.run(Nt.Op.count{}, a, None1())), When(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, i, n),
    Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.rel{Nt.Rel.lt{}}, i, Nt.Exp.op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, n, None1())), When(Nt.Exp.test.run(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, z, None1()), r), When(Nt.Exp.test.run(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, z, None1()), r)))))), no)

# it is no flat array
def inside.no(h: Ss.Here, +a: Nt.Exp, +n: Nt.Exp, +i: Nt.Exp, +z: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: {Nt.Exp.test.run(Nt.Test.arr{}, Some{w}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Nt.State.exp(Ss.Here.state(h), Sl.Exp.inside(a, n, i, z, x), ls) == Nil1() : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(Ss.Here{m, r, g, new, old})
      +mn = {Nt.State.exp(st, n, ls) : Maybe<&2, Nt.Wd>}
      +mi = {Nt.State.exp(st, i, ls) : Maybe<&2, Nt.Wd>}
      +mz = {Nt.State.exp(st, z, ls) : Maybe<&2, Nt.Wd>}
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(st, a, ls), Some{w}, ga) : {Raw(_, mn, mi, mz, mx) == Nil1() : Maybe<&2, Nt.Wd>}
      raw.no(Some{w}, mn, mi, mz, mx, no)

# The value that goes in the array
# --------------------------------

# v can be an element, and its word w too; or it has a cell
def Kept(+v: Fl.Val, +w: Nt.Wd) -> Data:
  K.P2(Ss.T(Fl.Val.is_data(v)), Gc.Alt(K.P2({Re.Tree.of(v) == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}), Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, p => {w == Nt.Wd.ptr{t, d, p} : Nt.Wd})))))

def Keep(+w: Nt.Wd, +r: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  When(T1(Nt.Test.data{}, w), Nt.Exp.if.run(T1(Nt.Test.arr{}, w), Nil1(), r))

def Is.ptr(+w: Nt.Wd) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, p => {w == Nt.Wd.ptr{t, d, p} : Nt.Wd})))

def kind.ptr(t: Sl.Tree, f: Bool, +c: Nt.Cell, +d: Bool, +a: Nat, +s: Nat, +j: Nat, h: {A.Wd.is_arr(Sv.Ad.word(t, Sv.Ad{a, s, j, f}, Nt.Wd.ptr{c, d, a})) == False{} : Bool}) -> Is.ptr(Sv.Ad.word(t, Sv.Ad{a, s, j, f}, Nt.Wd.ptr{c, d, a})):
  match t f:
    case Sl.Tree.none{} +g:
      (c, (d, (a, {==})))
    case Sl.Tree.leaf{} True{}:
      K.ft(Is.ptr(Nt.Wd.arr{a, s, 0n}), h)
    case Sl.Tree.node{} True{}:
      K.ft(Is.ptr(Nt.Wd.arr{a, s, 1n+j}), h)
    case Sl.Tree.leaf{} False{}:
      (c, (d, (a, {==})))
    case Sl.Tree.node{} False{}:
      (c, (d, (a, {==})))

def cell.ptr(t: Nt.Cell, +d: Bool, p: Sv.Ad, h: {A.Wd.is_arr(Sv.Cell.word(t, d, p)) == False{} : Bool}) -> Is.ptr(Sv.Cell.word(t, d, p)):
  match t p:
    case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f}:
      kind.ptr(Sl.Tree.if(d, Sl.Tree.of(k, n)), f, Nt.Cell.ctor{k, n}, d, a, s, j, h)
    case Nt.Cell.con{} Sv.Ad{+a, _, _, _}:
      (Nt.Cell.con{}, (d, (a, {==})))
    case Nt.Cell.pair{+q} Sv.Ad{+a, _, _, _}:
      (Nt.Cell.pair{q}, (d, (a, {==})))
    case Nt.Cell.fun{} Sv.Ad{+a, _, _, _}:
      (Nt.Cell.fun{}, (d, (a, {==})))
    case Nt.Cell.exp{} Sv.Ad{+a, _, _, _}:
      (Nt.Cell.exp{}, (d, (a, {==})))
    case Nt.Cell.frame{} Sv.Ad{+a, _, _, _}:
      (Nt.Cell.frame{}, (d, (a, {==})))

# the same for the word of a value
def scalar.is(+w: Nt.Wd, d: {Nt.Wd.is_data(w) == True{} : Bool}, p: {Gc.Wd.is_plain(w) == True{} : Bool}, n: {A.Wd.is_arr(w) == False{} : Bool}) -> {A.Wd.is_scalar(w) == True{} : Bool}:
  K.and.i(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(A.Wd.is_arr(w)), d, K.and.i(Gc.Wd.is_plain(w), Bool.not(A.Wd.is_arr(w)), p, (%Equal.sym(Bool, A.Wd.is_arr(w), False{}, n) : {Bool.not(_) == True{} : Bool}; {==})))

def leaf.scalar.of(-m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, +u: Nt.Wd, +w: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{u}, m, new, old, w), d: {Nt.Wd.is_data(w) == True{} : Bool}, n: {A.Wd.is_arr(w) == False{} : Bool}) -> K.P2({Gc.Tree.leaf{u} == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}):
  (e, p) = h
  (Equal.cong(Nt.Wd, Gc.Tree, x => Gc.Tree.leaf{x}, u, w, e), scalar.is(w, d, p, n))

def leaf.scalar(h: Ss.Here, +u: Nt.Wd, +w: Nt.Wd, +holds: Ss.Here.holds(h, Gc.Tree.leaf{u}, w), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {A.Wd.is_arr(w) == False{} : Bool}) -> K.P2({Gc.Tree.leaf{u} == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      leaf.scalar.of(m, new, old, u, w, Ah.leaf(u, m, new, old, w, holds), d, n)

def tree.shape(z: Gc.Tree, h: Ss.Here, +w: Nt.Wd, +holds: Ss.Here.holds(h, z, w), +p: Sv.Ad, +e: {w == Sv.Tree.word(z, p) : Nt.Wd}, +whole: Ss.T(Nd.Is.whole(z)), +d: {Nt.Wd.is_data(w) == True{} : Bool}, +n: {A.Wd.is_arr(w) == False{} : Bool}) ->
  Gc.Alt(K.P2({z == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}), Is.ptr(w)):
  match z:
    case Gc.Tree.leaf{+u}:
      Inl{leaf.scalar(h, u, w, holds, d, n)}
    case Gc.Tree.cell{+t, +b, +zs}:
      Inr{(%Equal.sym(Nt.Wd, w, Sv.Cell.word(t, b, p), e) : Is.ptr(_); cell.ptr(t, b, p, (%e : {A.Wd.is_arr(_) == False{} : Bool}; n)))}
    case Gc.Tree.nil{}:
      K.ff(Gc.Alt(K.P2({Gc.Tree.nil{} == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}), Is.ptr(w)), whole)
    case Gc.Tree.con{+a, +b}:
      K.ff(Gc.Alt(K.P2({Gc.Tree.con{a, b} == Gc.Tree.leaf{w} : Gc.Tree}, {A.Wd.is_scalar(w) == True{} : Bool}), Is.ptr(w)), whole)

def test.arr(w: Nt.Wd, h: {Nt.Wd.is_data(w) == True{} : Bool}) -> {T1(Nt.Test.arr{}, w) == Some{A.Wd.is_arr(w)} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.ptr{_, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.none{}) == Some{A.Wd.is_arr(Nt.Wd.none{})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.hdr{+a, +b}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.hdr{a, b}) == Some{A.Wd.is_arr(Nt.Wd.hdr{a, b})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.fwd{+a}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.fwd{a}) == Some{A.Wd.is_arr(Nt.Wd.fwd{a})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.adr{+a}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.adr{a}) == Some{A.Wd.is_arr(Nt.Wd.adr{a})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.num{+a}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.num{a}) == Some{A.Wd.is_arr(Nt.Wd.num{a})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.arr{_, _, _}:
      {==}
    case Nt.Wd.flat{+a, +b}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.flat{a, b}) == Some{A.Wd.is_arr(Nt.Wd.flat{a, b})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.slot{+a, +b}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.slot{a, b}) == Some{A.Wd.is_arr(Nt.Wd.slot{a, b})} : Maybe<&2, Bool>}, h)
    case Nt.Wd.raw{+a}:
      K.ff({T1(Nt.Test.arr{}, Nt.Wd.raw{a}) == Some{A.Wd.is_arr(Nt.Wd.raw{a})} : Maybe<&2, Bool>}, h)

def run.inj(ok: Bool, +a: Bool, +b: Bool, e: {Nt.Test.run.if(ok, Some{a}) == Some{b} : Maybe<&2, Bool>}) -> {a == b : Bool}:
  match ok:
    case True{}:
      K.some.inj(Bool, a, b, e)
    case False{}:
      K.none.some(Bool, {a == b : Bool}, b, e)

def data.word(+w: Nt.Wd, +b: Bool, e: {T1(Nt.Test.data{}, w) == Some{b} : Maybe<&2, Bool>}, d: {b == True{} : Bool}) -> {Nt.Wd.is_data(w) == True{} : Bool}:
  Equal.trans(Bool, Nt.Wd.is_data(w), b, True{}, run.inj(Nt.Test.is_ok(Nt.Test.data{}, Nt.Wd.sort(w)), Nt.Wd.is_data(w), b, e), d)

def keep(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, +a: Sv.Ad, +ew: {w == Sv.Val.word(v, a) : Nt.Wd}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r: Maybe<&2, Nt.Wd>) -> Says(Keep(w, r), r, Kept(v, w)):
  +ed = {(%Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), ew) : {T1(Nt.Test.data{}, _) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}; Sv.test.data(v, a, term, good)) : {T1(Nt.Test.data{}, w) == Some{Fl.Val.is_data(v)} : Maybe<&2, Bool>}}
  when(Fl.Val.is_data(v), T1(Nt.Test.data{}, w), Nt.Exp.if.run(T1(Nt.Test.arr{}, w), Nil1(), r), r, Kept(v, w), ed, +d =>
    pick(A.Wd.is_arr(w), T1(Nt.Test.arr{}, w), Nil1(), r, r, Kept(v, w), test.arr(w, data.word(w, Fl.Val.is_data(v), ed, d)), _ => Inl{{==}}, n =>
      Inr{((d, tree.shape(Re.Tree.of(v), h, w, holds, a, ew, Mk.tree.whole(v), data.word(w, Fl.Val.is_data(v), ed, d), n)), {==})}))

def kept.exp(h: Ss.Here, +a: Nt.Exp, +x: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +ga: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.kept(a, x), ls) == Keep(w, Nt.State.exp(Ss.Here.state(h), x, ls)) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      +st = Ss.Here.state(Ss.Here{m, r, g, new, old})
      +mx = {Nt.State.exp(st, x, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(st, a, ls), Some{w}, ga) : {When(Nt.Exp.test.run(Nt.Test.data{}, _, None1()), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, _, None1()), Nil1(), mx)) == Keep(w, mx) : Maybe<&2, Nt.Wd>}
      {==}

# Values from their words
# -----------------------

def number.no(v: Fl.Val, h: {Fl.Val.is_term(v) == False{} : Bool}) -> {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>}:
  match v:
    case Fl.Val.lab{+a}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +c}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      K.ft({Fl.Val.number(Fl.Val.nat{n}) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.word{+n, +w}:
      K.ft({Fl.Val.number(Fl.Val.word{n, w}) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.u32{+n}:
      K.ft({Fl.Val.number(Fl.Val.u32{n}) == None{} : Maybe<&2, Nt.Number>}, h)
    case Fl.Val.odd{+k}:
      {==}
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +c}:
      {==}

def Wd.w32(w: Nt.Wd) -> Word(32n):
  match w:
    case Nt.Wd.u32{x}:
      x
    case _:
      Word.zero(32n)

def u32.inj(a: U32, b: U32, h: {Wu(a) == Wu(b) : Nt.Wd}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, Equal.cong(Nt.Wd, Word(32n), Wd.w32, Wu(U32{x}), Wu(U32{y}), h))

# the value of a word of a U32 is it, or no number at all
def Known(+v: Fl.Val, +u: U32) -> Data:
  Gc.Alt({v == Fl.Val.u32{u} : Fl.Val}, {Fl.Val.number(v) == None{} : Maybe<&2, Nt.Number>})

def num.yes(u: U32) -> {Some{True{}} == T1(Nt.Test.num{Nt.Num.u32{}}, Wu(u)) : Maybe<&2, Bool>}:
  match u:
    case U32{_}:
      {==}

def known.eq(+v: Fl.Val, +a: Sv.Ad, +u: U32, +e: {Sv.Val.word(v, a) == Wu(u) : Nt.Wd}, +x: U32, +ex: {v == Fl.Val.u32{x} : Fl.Val}) -> {v == Fl.Val.u32{u} : Fl.Val}:
  %u32.inj(x, u, Equal.trans(Nt.Wd, Wu(x), Sv.Val.word(v, a), Wu(u), Equal.sym(Nt.Wd, Sv.Val.word(v, a), Wu(x), Equal.trans(Nt.Wd, Sv.Val.word(v, a), Sv.Val.word(Fl.Val.u32{x}, a), Wu(x), Equal.cong(Fl.Val, Nt.Wd, y => Sv.Val.word(y, a), v, Fl.Val.u32{x}, ex), u32.word(x, a))), e)) : {v == Fl.Val.u32{_} : Fl.Val}
  ex

def known.of(+v: Fl.Val, +a: Sv.Ad, +u: U32, +e: {Sv.Val.word(v, a) == Wu(u) : Nt.Wd}, i: Is.u32(v)) -> {v == Fl.Val.u32{u} : Fl.Val}:
  match i:
    case Tuple{+x, ex}:
      known.eq(v, a, u, e, x, ex)

def known.go(b: Bool, +v: Fl.Val, +a: Sv.Ad, +u: U32, +e: {Sv.Val.word(v, a) == Wu(u) : Nt.Wd}, +t: {Fl.Val.is_term(v) == b : Bool}) -> Known(v, u):
  match b:
    case False{}:
      Inr{number.no(v, t)}
    case True{}:
      Inl{known.of(v, a, u, e, u32.of(v, Equal.sym(Bool, True{}, Fl.Val.is_num(Nt.Num.u32{}, v), K.some.inj(Bool, True{}, Fl.Val.is_num(Nt.Num.u32{}, v),
        Equal.trans(Maybe<&2, Bool>, Some{True{}}, T1(Nt.Test.num{Nt.Num.u32{}}, Wu(u)), Some{Fl.Val.is_num(Nt.Num.u32{}, v)}, num.yes(u), (%e : {T1(Nt.Test.num{Nt.Num.u32{}}, _) == Some{Fl.Val.is_num(Nt.Num.u32{}, v)} : Maybe<&2, Bool>}; Sv.test.num(v, Nt.Num.u32{}, a, Nt.Wd.none{}, t)))))))}

def known(+v: Fl.Val, +a: Sv.Ad, +u: U32, +e: {Sv.Val.word(v, a) == Wu(u) : Nt.Wd}) -> Known(v, u):
  known.go(Fl.Val.is_term(v), v, a, u, e, {==})

# the same for a Bool
def Flag(+v: Fl.Val, +b: Bool) -> Data:
  Gc.Alt({v == Fl.Val.bool(b) : Fl.Val}, {Fl.Val.is_term(v) == False{} : Bool})

def flag.go(c: Bool, +v: Fl.Val, +a: Sv.Ad, +b: Bool, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +e: {T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, Sv.Val.word(v, a)) == Some{True{}} : Maybe<&2, Bool>}, +t: {Fl.Val.is_term(v) == c : Bool}) -> Flag(v, b):
  match c:
    case False{}:
      Inr{t}
    case True{}:
      Inl{bool.of(b, v, good, K.some.inj(Bool, Exact(b, v), True{}, Equal.trans(Maybe<&2, Bool>, Some{Exact(b, v)}, T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, Sv.Val.word(v, a)), Some{True{}}, Equal.sym(Maybe<&2, Bool>, T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, Sv.Val.word(v, a)), Some{Exact(b, v)}, exact.test(b, v, a, t)), e)))}

def flag(+v: Fl.Val, +a: Sv.Ad, +b: Bool, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +e: {T1(Nt.Test.exact{Nt.Name.bool(b), 0n}, Sv.Val.word(v, a)) == Some{True{}} : Maybe<&2, Bool>}) -> Flag(v, b):
  flag.go(Fl.Val.is_term(v), v, a, b, good, e, {==})

# the word of a value
def whole.vs(w: Nt.Wd, whole: Ss.T(Nd.Wd.is_whole(w))) -> Vs(w):
  match w:
    case Nt.Wd.ptr{+a, +b, +c}:
      {==}
    case Nt.Wd.ctor{+a}:
      {==}
    case Nt.Wd.odd{+a}:
      {==}
    case Nt.Wd.lab{+a}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{+a}:
      {==}
    case Nt.Wd.word{+a, +b}:
      {==}
    case Nt.Wd.u32{+a}:
      {==}
    case Nt.Wd.fun{+a}:
      {==}
    case Nt.Wd.exp{+a}:
      {==}
    case Nt.Wd.none{}:
      K.ff(Vs(Nt.Wd.none{}), whole)
    case Nt.Wd.hdr{+a, +b}:
      K.ff(Vs(Nt.Wd.hdr{a, b}), whole)
    case Nt.Wd.fwd{+a}:
      K.ff(Vs(Nt.Wd.fwd{a}), whole)
    case Nt.Wd.adr{+a}:
      K.ff(Vs(Nt.Wd.adr{a}), whole)
    case Nt.Wd.num{+a}:
      K.ff(Vs(Nt.Wd.num{a}), whole)
    case Nt.Wd.arr{+a, +b, +c}:
      K.ff(Vs(Nt.Wd.arr{a, b, c}), whole)
    case Nt.Wd.flat{+a, +b}:
      K.ff(Vs(Nt.Wd.flat{a, b}), whole)
    case Nt.Wd.slot{+a, +b}:
      K.ff(Vs(Nt.Wd.slot{a, b}), whole)
    case Nt.Wd.raw{+a}:
      K.ff(Vs(Nt.Wd.raw{a}), whole)

def kind.vs(t: Sl.Tree, f: Bool, +c: Nt.Cell, +d: Bool, +a: Nat, +s: Nat, +j: Nat) -> Vs(Sv.Ad.word(t, Sv.Ad{a, s, j, f}, Nt.Wd.ptr{c, d, a})):
  match t f:
    case Sl.Tree.none{} +g:
      {==}
    case Sl.Tree.leaf{} True{}:
      {==}
    case Sl.Tree.node{} True{}:
      {==}
    case Sl.Tree.leaf{} False{}:
      {==}
    case Sl.Tree.node{} False{}:
      {==}

def cell.vs(t: Nt.Cell, +d: Bool, p: Sv.Ad) -> Vs(Sv.Cell.word(t, d, p)):
  match t p:
    case Nt.Cell.ctor{+k, +n} Sv.Ad{+a, +s, +j, +f}:
      kind.vs(Sl.Tree.if(d, Sl.Tree.of(k, n)), f, Nt.Cell.ctor{k, n}, d, a, s, j)
    case Nt.Cell.con{} Sv.Ad{+a, _, _, _}:
      {==}
    case Nt.Cell.pair{+q} Sv.Ad{+a, _, _, _}:
      {==}
    case Nt.Cell.fun{} Sv.Ad{+a, _, _, _}:
      {==}
    case Nt.Cell.exp{} Sv.Ad{+a, _, _, _}:
      {==}
    case Nt.Cell.frame{} Sv.Ad{+a, _, _, _}:
      {==}

def tree.vs(z: Gc.Tree, +p: Sv.Ad, whole: Ss.T(Nd.Is.whole(z))) -> Vs(Sv.Tree.word(z, p)):
  match z:
    case Gc.Tree.leaf{+w}:
      whole.vs(w, whole)
    case Gc.Tree.cell{+t, +d, _}:
      cell.vs(t, d, p)
    case Gc.Tree.nil{}:
      K.ff(Vs(Sv.Tree.word(Gc.Tree.nil{}, p)), whole)
    case Gc.Tree.con{+a, +b}:
      K.ff(Vs(Sv.Tree.word(Gc.Tree.con{a, b}, p)), whole)

def word.vs(+v: Fl.Val, +a: Sv.Ad) -> Vs(Sv.Val.word(v, a)):
  tree.vs(Re.Tree.of(v), a, Mk.tree.whole(v))
