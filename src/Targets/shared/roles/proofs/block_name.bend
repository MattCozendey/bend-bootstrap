# roles: the label that Native code finds for a number
# ====================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ./name_bits.bend as Nb

# the number of each of ks is that of its label in all
def Known(ks: List<&2, Bl.Numbered>, +all: List<&2, B.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Bl.Numbered{+n, +k}, rest}:
      Gc.And({B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}, Known(rest, all))

def known.if(b: Bool, +n: U32, +k: Nm.Name(), +more: List<&2, Bl.Numbered>, +all: List<&2, B.Label>, +h: {B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}, +g: Known(more, all)) ->
  Known(Bool.pick(List<&2, Bl.Numbered>, b, Con{Bl.Numbered{n, k}, more}, more), all):
  match b:
    case True{}:
      (h, g)
    case False{}:
      g

def known.with(ks: List<&2, Bl.Numbered>, +bit: U32, +set: Bool, +all: List<&2, B.Label>, h: Known(ks, all)) -> Known(Bl.Numbered.with(ks, bit, set), all):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Bl.Numbered{+n, +k}, +rest} Tuple{h1, h2}:
      known.if(Bool.xor(U32.is_eq(U32.and(n, bit), 0), set), n, k, Bl.Numbered.with(rest, bit, set), all, h1, known.with(rest, bit, set, all, h2))

def known.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +all: List<&2, B.Label>, h: Ns.Labels.apart(ks, all, ns)) -> Known(Bl.Names.numbered(ks, ns), all):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{h1, Tuple{_, h3}}:
      (h1, known.all(rest, ns, all, h3))

# w is none, and the law reads no label for the number n; or it is the label that the law reads for the number n
def Label.is(+w: Nt.Wd, +n: U32, +all: List<&2, B.Label>) -> Data:
  Gc.Alt(Gc.And({w == Nt.Wd.none{} : Nt.Wd}, {B.Labels.find(all, n) == None{} : Maybe<&2, Nm.Name()>}), Hp.Ex(Nm.Name(), k => Gc.And({w == Nt.Wd.lab{k} : Nt.Wd}, {B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>})))

def Does(+c: Nt.Ins, +q: Nat, +n: U32, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, n, all), Do.Does(c, q, [S.Wd.u32(n)], Hp.State.of(m, r, g), fs, Nt.Res.ret{w, Hp.State.of(m, r, g)})))

def no(+q: Nat, +n: U32, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +e: {B.Labels.find(all, n) == None{} : Maybe<&2, Nm.Name()>}) -> Does(Bl.No(), q, n, all, m, r, g, fs):
  (Nt.Wd.none{}, (Inl{({==}, e)}, (Nt.Wd.none{}, ({==}, {==}))))

def gone(+w: Word(32n), +v: Word(32n), +all: List<&2, B.Label>, e: {U32.is_eq(U32{w}, U32{v}) == False{} : Bool}, d: Gc.Alt({U32{v} == U32{w} : U32}, {B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>})) -> {B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>}:
  match d:
    case Inl{x}: K.ft({B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>}, Equal.trans(Bool, True{}, U32.is_eq(U32{w}, U32{w}), False{}, Equal.sym(Bool, U32.is_eq(U32{w}, U32{w}), True{}, Q.eq.same(U32{w})), (%x : {U32.is_eq(U32{w}, _) == False{} : Bool}; e)))
    case Inr{x}: x

def last(b: Bool, +q: Nat, +w: Word(32n), +v: Word(32n), +k: Nm.Name(), +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +h: {B.Labels.find(all, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}, +e: {U32.is_eq(U32{w}, U32{v}) == b : Bool}, +d: Gc.Alt({U32{v} == U32{w} : U32}, {B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>})) ->
  Does(Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cd.Exp.u32(U32{v}), Rt.Ret(Nt.Wd.lab{k}), Bl.No()), q, U32{w}, all, m, r, g, fs):
  match b:
    case True{}:
      (Nt.Wd.lab{k}, (Inr{(k, ({==}, (%Equal.sym(U32, U32{w}, U32{v}, U.u32.eq(U32{w}, U32{v}, e)) : {B.Labels.find(all, _) == Some{k} : Maybe<&2, Nm.Name()>}; h)))},
        Inl{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32{w}, U32{v}), True{}, e), (Nt.Wd.lab{k}, ({==}, {==})))}))
    case False{}:
      (Nt.Wd.none{}, (Inl{({==}, gone(w, v, all, e, d))}, Inr{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32{w}, U32{v}), False{}, e), (Nt.Wd.none{}, ({==}, {==})))}))

def Bit(+n: U32, +bit: U32) -> Bool:
  U32.is_eq(U32.and(n, bit), 0)

def left(+q: Nat, +w: Word(32n), +t: Word(32n), +c: Nt.Ins, +d: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: Does(c, q, U32{w}, all, m, r, g, fs), +e: {U32.is_eq(U32.and(U32{w}, U32{t}), 0) == True{} : Bool}) -> Does(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(U32{t})), Cd.Exp.u32(0), c, d), q, U32{w}, all, m, r, g, fs):
  (+v, (i, h1)) = h
  (v, (i, Inl{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32.and(U32{w}, U32{t}), 0), True{}, e), h1)}))

def right(+q: Nat, +w: Word(32n), +t: Word(32n), +c: Nt.Ins, +d: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, h: Does(d, q, U32{w}, all, m, r, g, fs), +e: {U32.is_eq(U32.and(U32{w}, U32{t}), 0) == False{} : Bool}) -> Does(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(U32{t})), Cd.Exp.u32(0), c, d), q, U32{w}, all, m, r, g, fs):
  (+v, (i, h1)) = h
  (v, (i, Inr{(Equal.cong(Bool, Maybe<&2, Bool>, x => Some{x}, U32.is_eq(U32.and(U32{w}, U32{t}), 0), False{}, e), h1)}))

def split(b: Bool, +q: Nat, +w: Word(32n), +bit: U32, +c: Nt.Ins, +d: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, hc: {Bit(U32{w}, bit) == True{} : Bool} -> Does(c, q, U32{w}, all, m, r, g, fs), hd: {Bit(U32{w}, bit) == False{} : Bool} -> Does(d, q, U32{w}, all, m, r, g, fs),
  +e: {Bit(U32{w}, bit) == b : Bool}) -> Does(Rt.If.rel(Nt.Rel.eq{}, Cd.Exp.and(Rt.L(0n), Cd.Exp.u32(bit)), Cd.Exp.u32(0), c, d), q, U32{w}, all, m, r, g, fs):
  match b bit hc hd e:
    case True{} U32{+t} h1 _ +e1: left(q, w, t, c, d, all, m, r, g, fs, h1(e1), e1)
    case False{} U32{+t} _ h1 +e1: right(q, w, t, c, d, all, m, r, g, fs, h1(e1), e1)

# The label is never lost
# -----------------------

# the number w is there
def Has(ks: List<&2, Bl.Numbered>, +w: U32) -> Bool:
  match ks:
    case Nil{}: False{}
    case Con{Bl.Numbered{n, _}, rest}: Bool.or(U32.is_eq(n, w), Has(rest, w))

# it is there when the law reads a label for it
def Miss(+ks: List<&2, Bl.Numbered>, +w: U32, +all: List<&2, B.Label>) -> Data:
  Gc.Alt({Has(ks, w) == True{} : Bool}, {B.Labels.find(all, w) == None{} : Maybe<&2, Nm.Name()>})

def Past.u(+j: Nat, n: U32, w: U32) -> Data:
  match n w:
    case U32{+v} U32{+x}: Nb.Past(32n, j, v, x)

# each number has 24 bits, and its first j bits are those of w
def Kept(ks: List<&2, Bl.Numbered>, +w: U32, +j: Nat) -> Data:
  match ks:
    case Nil{}: Unit
    case Con{Bl.Numbered{+n, _}, rest}: Gc.And({U32.is_lt(n, 16777216) == True{} : Bool}, Gc.And(Past.u(j, n, w), Kept(rest, w, j)))

def miss.if(b: Bool, +k: Nm.Name(), +a: Bool, +f: Maybe<&2, Nm.Name()>, h: Gc.Alt({a == True{} : Bool}, {f == None{} : Maybe<&2, Nm.Name()>})) -> Gc.Alt({Bool.or(b, a) == True{} : Bool}, {Bool.pick(Maybe<&2, Nm.Name()>, b, Some{k}, f) == None{} : Maybe<&2, Nm.Name()>}):
  match b h:
    case True{} _: Inl{{==}}
    case False{} Inl{e}: Inl{e}
    case False{} Inr{e}: Inr{e}

def miss.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +w: U32) -> Miss(Bl.Names.numbered(ks, ns), w, Ns.Labels.of(ks, ns)):
  match ks:
    case Nil{}: Inr{{==}}
    case Con{+k, +rest}: miss.if(U32.is_eq(Nm.Names.label(ns, k), w), k, Has(Bl.Names.numbered(rest, ns), w), B.Labels.find(Ns.Labels.of(rest, ns), w), miss.all(rest, ns, w))

def none.past(n: U32, w: U32) -> Past.u(0n, n, w):
  match n w:
    case U32{_} U32{_}: Unit{}

def kept.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +all: List<&2, B.Label>, +w: U32, h: Ns.Labels.apart(ks, all, ns)) -> Kept(Bl.Names.numbered(ks, ns), w, 0n):
  match ks h:
    case Nil{} _: Unit{}
    case Con{+k, +rest} Tuple{_, Tuple{lt, more}}: (lt, (none.past(Nm.Names.label(ns, k), w), kept.all(rest, ns, all, w, more)))

# One bit more
# ------------

def has.if(b: Bool, +n: U32, +k: Nm.Name(), +more: List<&2, Bl.Numbered>, +w: U32, h: {Has(more, w) == True{} : Bool}) -> {Has(Bool.pick(List<&2, Bl.Numbered>, b, Con{Bl.Numbered{n, k}, more}, more), w) == True{} : Bool}:
  match b:
    case True{}: (%Equal.sym(Bool, Has(more, w), True{}, h) : {Bool.or(U32.is_eq(n, w), _) == True{} : Bool}; K.or.t(U32.is_eq(n, w)))
    case False{}: h

def xor.not(b: Bool) -> {Bool.xor(b, Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def xor.eq(a: Bool, b: Bool, h: {Bool.xor(a, Bool.not(b)) == True{} : Bool}) -> {a == b : Bool}:
  match a b h:
    case True{} True{} _: {==}
    case False{} False{} _: {==}
    case True{} False{} e: K.ff({True{} == False{} : Bool}, e)
    case False{} True{} e: K.ff({False{} == True{} : Bool}, e)

def not.eq(a: Bool, b: Bool, h: {Bool.not(a) == Bool.not(b) : Bool}) -> {a == b : Bool}:
  match a b h:
    case True{} True{} _: {==}
    case False{} False{} _: {==}
    case True{} False{} e: K.ff({True{} == False{} : Bool}, e)
    case False{} True{} e: K.ft({False{} == True{} : Bool}, e)

def here.if(t: Bool, +n: U32, +k: Nm.Name(), +rest: List<&2, Bl.Numbered>, +more: List<&2, Bl.Numbered>, +w: U32, +bit: U32, +b: Bool, +eb: {Bit(w, bit) == b : Bool}, +e: {U32.is_eq(n, w) == t : Bool}, h: {Bool.or(t, Has(rest, w)) == True{} : Bool}, ih: {Has(rest, w) == True{} : Bool} -> {Has(more, w) == True{} : Bool}) ->
  {Has(Bool.pick(List<&2, Bl.Numbered>, Bool.xor(Bit(n, bit), Bool.not(b)), Con{Bl.Numbered{n, k}, more}, more), w) == True{} : Bool}:
  match t h:
    case True{} _:
      %Equal.sym(U32, n, w, U.u32.eq(n, w, e)) : {Has(Bool.pick(List<&2, Bl.Numbered>, Bool.xor(Bit(_, bit), Bool.not(b)), Con{Bl.Numbered{n, k}, more}, more), w) == True{} : Bool}
      %Equal.sym(Bool, Bit(w, bit), b, eb) : {Has(Bool.pick(List<&2, Bl.Numbered>, Bool.xor(_, Bool.not(b)), Con{Bl.Numbered{n, k}, more}, more), w) == True{} : Bool}
      %Equal.sym(Bool, Bool.xor(b, Bool.not(b)), True{}, xor.not(b)) : {Has(Bool.pick(List<&2, Bl.Numbered>, _, Con{Bl.Numbered{n, k}, more}, more), w) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(n, w), True{}, e) : {Bool.or(_, Has(more, w)) == True{} : Bool}
      {==}
    case False{} h1: has.if(Bool.xor(Bit(n, bit), Bool.not(b)), n, k, more, w, ih(h1))

def has.with(ks: List<&2, Bl.Numbered>, +w: U32, +bit: U32, +b: Bool, +eb: {Bit(w, bit) == b : Bool}, h: {Has(ks, w) == True{} : Bool}) -> {Has(Bl.Numbered.with(ks, bit, Bool.not(b)), w) == True{} : Bool}:
  match ks h:
    case Nil{} e: K.ff({False{} == True{} : Bool}, e)
    case Con{Bl.Numbered{+n, +k}, +rest} h1: here.if(U32.is_eq(n, w), n, k, rest, Bl.Numbered.with(rest, bit, Bool.not(b)), w, bit, b, eb, {==}, h1, +h2 => has.with(rest, w, bit, b, eb, h2))

def miss.with(+ks: List<&2, Bl.Numbered>, +w: U32, +bit: U32, +b: Bool, +eb: {Bit(w, bit) == b : Bool}, +all: List<&2, B.Label>, h: Miss(ks, w, all)) -> Miss(Bl.Numbered.with(ks, bit, Bool.not(b)), w, all):
  match h:
    case Inl{e}: Inl{has.with(ks, w, bit, b, eb, e)}
    case Inr{e}: Inr{e}

def past.next(n: U32, w: U32, +j: Nat, +bit: U32, +et: {bit == U32{Nb.One(32n, j)} : U32}, h: Past.u(j, n, w), e: {Bit(n, bit) == Bit(w, bit) : Bool}) -> Past.u(1n+j, n, w):
  match n w h e:
    case U32{+v} U32{+x} h1 +e1:
      (not.eq(Nb.At(32n, v, j), Nb.At(32n, x, j), (%Nb.zero(v, j) : {_ == Bool.not(Nb.At(32n, x, j)) : Bool}; %Nb.zero(x, j) : {Bit(U32{v}, U32{Nb.One(32n, j)}) == _ : Bool}; %et : {Bit(U32{v}, _) == Bit(U32{x}, _) : Bool}; e1)), h1)

def kept.if(t: Bool, +n: U32, +k: Nm.Name(), +more: List<&2, Bl.Numbered>, +w: U32, +j: Nat, +bit: U32, +et: {bit == U32{Nb.One(32n, j)} : U32}, +b: Bool, +eb: {Bit(w, bit) == b : Bool}, +e: {Bool.xor(Bit(n, bit), Bool.not(b)) == t : Bool}, +lt: {U32.is_lt(n, 16777216) == True{} : Bool}, +h: Past.u(j, n, w), +ih: Kept(more, w, 1n+j)) ->
  Kept(Bool.pick(List<&2, Bl.Numbered>, t, Con{Bl.Numbered{n, k}, more}, more), w, 1n+j):
  match t e:
    case True{} +e1: (lt, (past.next(n, w, j, bit, et, h, Equal.trans(Bool, Bit(n, bit), b, Bit(w, bit), xor.eq(Bit(n, bit), b, e1), Equal.sym(Bool, Bit(w, bit), b, eb))), ih))
    case False{} _: ih

def kept.with(ks: List<&2, Bl.Numbered>, +w: U32, +j: Nat, +bit: U32, +et: {bit == U32{Nb.One(32n, j)} : U32}, +b: Bool, +eb: {Bit(w, bit) == b : Bool}, h: Kept(ks, w, j)) -> Kept(Bl.Numbered.with(ks, bit, Bool.not(b)), w, 1n+j):
  match ks h:
    case Nil{} _: Unit{}
    case Con{Bl.Numbered{+n, +k}, +rest} Tuple{+lt, Tuple{+p, +more}}:
      kept.if(Bool.xor(Bit(n, bit), Bool.not(b)), n, k, Bl.Numbered.with(rest, bit, Bool.not(b)), w, j, bit, et, b, eb, {==}, lt, p, kept.with(rest, w, j, bit, et, b, eb, more))

# The ends
# --------

def small.if(t: Bool, +n: U32, +w: U32, +rest: Bool, +lt: {U32.is_lt(n, 16777216) == True{} : Bool}, +e: {U32.is_eq(n, w) == t : Bool}, h: {Bool.or(t, rest) == True{} : Bool}, ih: {rest == True{} : Bool} -> {U32.is_lt(w, 16777216) == True{} : Bool}) -> {U32.is_lt(w, 16777216) == True{} : Bool}:
  match t h:
    case True{} _:
      %U.u32.eq(n, w, e) : {U32.is_lt(_, 16777216) == True{} : Bool}
      lt
    case False{} h1: ih(h1)

# a number that is there has 24 bits
def small(ks: List<&2, Bl.Numbered>, +w: U32, +j: Nat, k: Kept(ks, w, j), h: {Has(ks, w) == True{} : Bool}) -> {U32.is_lt(w, 16777216) == True{} : Bool}:
  match ks k h:
    case Nil{} _ e: K.ff({U32.is_lt(w, 16777216) == True{} : Bool}, e)
    case Con{Bl.Numbered{+n, +k1}, +rest} Tuple{+lt, Tuple{_, +more}} h1: small.if(U32.is_eq(n, w), n, w, Has(rest, w), lt, {==}, h1, +h2 => small(rest, w, j, more, h2))

# one label is left
def one.end(+v: Word(32n), +k: Nm.Name(), +w: Word(32n), +all: List<&2, B.Label>, h: Miss(Con{Bl.Numbered{U32{v}, k}, Nil{}}, U32{w}, all)) -> Gc.Alt({U32{v} == U32{w} : U32}, {B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>}):
  match h:
    case Inl{+e}: Inl{U.u32.eq(U32{v}, U32{w}, (%K.or.f(U32.is_eq(U32{v}, U32{w})) : {_ == True{} : Bool}; e))}
    case Inr{e}: Inr{e}

def first.end(+v: Word(32n), +k: Nm.Name(), +rest: List<&2, Bl.Numbered>, +w: Word(32n), +lw: {U32.is_lt(U32{w}, 16777216) == True{} : Bool}, kp: Kept(Con{Bl.Numbered{U32{v}, k}, rest}, U32{w}, 24n)) -> {U32{v} == U32{w} : U32}:
  (lv, (p, _)) = kp
  Nb.same(v, w, lv, lw, p)

def nil.none(+w: U32, +all: List<&2, B.Label>, h: Miss(Nil{}, w, all)) -> {B.Labels.find(all, w) == None{} : Maybe<&2, Nm.Name()>}:
  match h:
    case Inl{e}: K.ff({B.Labels.find(all, w) == None{} : Maybe<&2, Nm.Name()>}, e)
    case Inr{e}: e

# no bit is left
def bits.end(+v: Word(32n), +k: Nm.Name(), +rest: List<&2, Bl.Numbered>, +w: Word(32n), +all: List<&2, B.Label>, +kp: Kept(Con{Bl.Numbered{U32{v}, k}, rest}, U32{w}, 24n), h: Miss(Con{Bl.Numbered{U32{v}, k}, rest}, U32{w}, all)) -> Gc.Alt({U32{v} == U32{w} : U32}, {B.Labels.find(all, U32{w}) == None{} : Maybe<&2, Nm.Name()>}):
  match h:
    case Inl{e}: Inl{first.end(v, k, rest, w, small(Con{Bl.Numbered{U32{v}, k}, rest}, U32{w}, 24n, kp, e), kp)}
    case Inr{e}: Inr{e}

def place.lt(+p: Nat, +j: Nat, e: {Nat.add(1n+p, j) == 24n : Nat}) -> {Nat.is_lt(j, 24n) == True{} : Bool}:
  K.le.lt(j, 24n, (%e : Gc.Le(1n+j, _); K.le.right(p, j)))

def bit.next(+bit: U32, +j: Nat, +lt: {Nat.is_lt(j, 24n) == True{} : Bool}, +et: {bit == U32{Nb.One(32n, j)} : U32}) -> {U32.shl(bit) == U32{Nb.One(32n, 1n+j)} : U32}:
  %Equal.sym(U32, bit, U32{Nb.One(32n, j)}, et) : {U32.shl(_) == U32{Nb.One(32n, 1n+j)} : U32}
  Nb.next(j, lt)

# m0 bits are left after the first j
def tests(m0: Nat, +bit: U32, ks: List<&2, Bl.Numbered>, +q: Nat, +w: Word(32n), +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +j: Nat, +ej: {Nat.add(m0, j) == 24n : Nat}, +et: {bit == U32{Nb.One(32n, j)} : U32}, kp: Kept(ks, U32{w}, j), ms: Miss(ks, U32{w}, all), h: Known(ks, all)) ->
  Does(Bl.Name.tests(m0, bit, ks), q, U32{w}, all, m, r, g, fs):
  match m0 ks ej kp ms h:
    case 0n Nil{} _ _ +s _: no(q, U32{w}, all, m, r, g, fs, nil.none(U32{w}, all, s))
    case 1n+_ Nil{} _ _ +s _: no(q, U32{w}, all, m, r, g, fs, nil.none(U32{w}, all, s))
    case 0n Con{Bl.Numbered{U32{+v}, +k}, Nil{}} _ _ +s Tuple{h1, _}: last(U32.is_eq(U32{w}, U32{v}), q, w, v, k, all, m, r, g, fs, h1, {==}, one.end(v, k, w, all, s))
    case 1n+_ Con{Bl.Numbered{U32{+v}, +k}, Nil{}} _ _ +s Tuple{h1, _}: last(U32.is_eq(U32{w}, U32{v}), q, w, v, k, all, m, r, g, fs, h1, {==}, one.end(v, k, w, all, s))
    case 0n Con{Bl.Numbered{U32{+v}, +k}, Con{+x, +rest}} +e +kp1 +s Tuple{h1, _}:
      last(U32.is_eq(U32{w}, U32{v}), q, w, v, k, all, m, r, g, fs, h1, {==}, bits.end(v, k, Con{x, rest}, w, all, (%e : Kept(Con{Bl.Numbered{U32{v}, k}, Con{x, rest}}, U32{w}, _); kp1), s))
    case 1n+(+p) Con{Bl.Numbered{+n1, +k1}, Con{+x2, +rest}} +e +kp1 +s +h0:
      +more = {Con{Bl.Numbered{n1, k1}, Con{x2, rest}} : List<&2, Bl.Numbered>}
      +et1 = bit.next(bit, j, place.lt(p, j, e), et)
      +ej1 = {Equal.trans(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), 24n, K.add.succ(p, j), e) : {Nat.add(p, 1n+j) == 24n : Nat}}
      split(Bit(U32{w}, bit), q, w, bit, Bl.Name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, False{})), Bl.Name.tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, True{})), all, m, r, g, fs,
        +eb => tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, False{}), q, w, all, m, r, g, fs, 1n+j, ej1, et1, kept.with(more, U32{w}, j, bit, et, True{}, eb, kp1), miss.with(more, U32{w}, bit, True{}, eb, all, s), known.with(more, bit, False{}, all, h0)),
        +eb => tests(p, U32.shl(bit), Bl.Numbered.with(more, bit, True{}), q, w, all, m, r, g, fs, 1n+j, ej1, et1, kept.with(more, U32{w}, j, bit, et, False{}, eb, kp1), miss.with(more, U32{w}, bit, False{}, eb, all, s), known.with(more, bit, True{}, all, h0)), {==})

def run.of(+b: Nat, +q: Nat, +n: Word(32n), +c: Nt.Ins, +all: List<&2, B.Label>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +find: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.name(b)}) == Some{Rt.Def(Bl.Code.name(b), 1n, c)} : Maybe<&2, Nt.Fun>},
  h: Does(c, q, U32{n}, all, m, r, g, fs)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, U32{n}, all), {Gc.Fn.run(1n+q, Nt.Fn.rt{Bl.Code.name(b)}, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, Hp.State.of(m, r, g)} : Nt.Res})):
  (+w, (i, d)) = h
  (w, (i, Do.fun.run(Rt.Def(Bl.Code.name(b), 1n, c), q, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs, Nt.Res.ret{w, Hp.State.of(m, r, g)}, find, {==}, d)))

# FACT: the function Code.name gives the label that the law reads for the number n, or none when there is none
def found(+b: Nat, +q: Nat, +n: Word(32n), +ks: List<&2, Nm.Name()>, +ns: Nm.Names, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +find: {Nt.Fun.find(fs, Nt.Fn.rt{Bl.Code.name(b)}) == Some{Rt.Def(Bl.Code.name(b), 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)))} : Maybe<&2, Nt.Fun>}, +h: Ns.Labels.apart(ks, Ns.Labels.of(ks, ns), ns)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Label.is(w, U32{n}, Ns.Labels.of(ks, ns)), {Gc.Fn.run(1n+q, Nt.Fn.rt{Bl.Code.name(b)}, [Nt.Wd.u32{n}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, Hp.State.of(m, r, g)} : Nt.Res})):
  +all = Ns.Labels.of(ks, ns)
  run.of(b, q, n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), all, m, r, g, fs, find,
    tests(24n, 1, Bl.Names.numbered(ks, ns), q, n, all, m, r, g, fs, 0n, {==}, {==}, kept.all(ks, ns, all, U32{n}, h), miss.all(ks, ns, U32{n}), known.all(ks, ns, all, h)))
