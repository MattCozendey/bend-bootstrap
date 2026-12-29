import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re

# Label numbering and function places
# ===================================
#
# Labels.of assigns each label a unique U32 in [64, n) while keeping False -> 64 and True -> 65.
# Range, Inj, LabelsOk, and Extends are all Data so downstream proofs can reuse them freely.
# Fn.key is injective on functions whose index fits in 24 bits, Places.of places every distinct-key
# body at its running offset, and Bodies.lack == False ensures every Word32.fn resolves to a Place.

# U32 order, equality, and increment helpers
# ------------------------------------------

def u32.lt.to_nat(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  %Na.lt.to(a, b) : {_ == True{} : Bool}
  h

def nat.lt.u32(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Na.lt.to(a, b)) : {_ == True{} : Bool}
  h

def u32.lt.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_lt(a, b) == True{} : Bool}, h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  nat.lt.u32(a, c, K.lt.le.lt(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    u32.lt.to_nat(a, b, h1), K.lt.weak(U32.to_nat(b), U32.to_nat(c), u32.lt.to_nat(b, c, h2))))

def u32.lt.irrefl(+a: U32, h: {U32.is_lt(a, a) == True{} : Bool}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), False{},
    Equal.sym(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), True{}, K.eq.refl(U32.to_nat(a))),
    K.lt.ne(U32.to_nat(a), U32.to_nat(a), u32.lt.to_nat(a, a, h))))

def u32.inc.nat(+n: U32, +h: {N.fits(32n, 1n+U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat}:
  %Na.from.to(n) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(n) : Nat}
  U321.to.from(1n+U32.to_nat(n), h)

def u32.lt.inc(+n: U32, +h: {N.fits(32n, 1n+U32.to_nat(n)) == True{} : Bool}) -> {U32.is_lt(n, U32.inc(n)) == True{} : Bool}:
  nat.lt.u32(n, U32.inc(n),
    (%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), u32.inc.nat(n, h)) : {Nat.is_lt(U32.to_nat(n), _) == True{} : Bool};
     K.le.lt(U32.to_nat(n), 1n+U32.to_nat(n), K.le.refl(1n+U32.to_nat(n)))))

def u32.ne.sym.go(b: Bool, +x: U32, +y: U32, e: {U32.is_eq(y, x) == b : Bool}, h: {U32.is_eq(x, y) == False{} : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} et:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(x, x), False{},
        Equal.sym(Bool, U32.is_eq(x, x), True{}, Nmp.u32.refl(x)),
        (%U321.u32.eq(y, x, et) : {U32.is_eq(x, _) == False{} : Bool}; h)))

def u32.ne.sym(+x: U32, +y: U32, h: {U32.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(y, x) == False{} : Bool}:
  u32.ne.sym.go(U32.is_eq(y, x), x, y, {==}, h)

def u32.lt.ne.go(b: Bool, +x: U32, +y: U32, e: {U32.is_eq(y, x) == b : Bool}, h: {U32.is_lt(x, y) == True{} : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} et:
      Empty.absurd({True{} == False{} : Bool}, u32.lt.irrefl(x, (%U321.u32.eq(y, x, et) : {U32.is_lt(x, _) == True{} : Bool}; h)))

def u32.lt.ne(+x: U32, +y: U32, h: {U32.is_lt(x, y) == True{} : Bool}) -> {U32.is_eq(y, x) == False{} : Bool}:
  u32.lt.ne.go(U32.is_eq(y, x), x, y, {==}, h)

def not.f(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def or.f.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.f.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def or.true.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.excl(a: Bool, -b: Bool, h: {Bool.or(Bool.not(a), b) == True{} : Bool}, ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a h ha:
    case True{} h0 _:
      h0
    case False{} _ hf:
      K.ff({b == True{} : Bool}, hf)

def or.not.self(a: Bool) -> {Bool.or(Bool.not(a), a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# Structural Data predicates on Nm.Trie<U32>
# ------------------------------------------

def Labels.n(ls: Lk.Labels) -> U32:
  match ls:
    case Lk.Labels{_, n}:
      n

def Maybe.in_range(v: Maybe<&2, U32>, +n: U32) -> Bool:
  match v:
    case None{}:
      True{}
    case Some{+x}:
      U32.is_lt(63, x) && U32.is_lt(x, n)

def Trie.in_range(t: Nm.Trie<U32>, +n: U32) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, _, v, lo, hi}:
      Maybe.in_range(v, n) && (Trie.in_range(lo, n) && Trie.in_range(hi, n))

def Trie.no_val(t: Nm.Trie<U32>, +x: U32) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, _, v, lo, hi}:
      match v:
        case None{}:
          Trie.no_val(lo, x) && Trie.no_val(hi, x)
        case Some{y}:
          Bool.not(U32.is_eq(x, y)) && (Trie.no_val(lo, x) && Trie.no_val(hi, x))

def Trie.disjoint(a: Nm.Trie<U32>, +b: Nm.Trie<U32>) -> Bool:
  match a:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, _, v, lo, hi}:
      match v:
        case None{}:
          Trie.disjoint(lo, b) && Trie.disjoint(hi, b)
        case Some{x}:
          Trie.no_val(b, x) && (Trie.disjoint(lo, b) && Trie.disjoint(hi, b))

def Trie.unique(t: Nm.Trie<U32>) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, _, v, +lo, +hi}:
      match v:
        case None{}:
          Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))
        case Some{+x}:
          Trie.no_val(lo, x) && (Trie.no_val(hi, x) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))))

def Maybe.eq_u32(m: Maybe<&2, U32>, x: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{y}:
      U32.is_eq(y, x)

def Trie.sub(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, +k, v, lo, hi}:
      match v:
        case None{}:
          Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2)
        case Some{+x}:
          (Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)) || Maybe.eq_u32(Nm.Trie.get(U32, k, t2), x)) &&
            (Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2))

# (a) Range: every (k, x) in t satisfies 63 < x < n
def Range(+t: Nm.Trie<U32>, +n: U32) -> Data:
  {Trie.in_range(t, n) == True{} : Bool}

# (b) Injectivity: distinct keys map to distinct numbers
def Inj(+t: Nm.Trie<U32>) -> Data:
  {Trie.unique(t) == True{} : Bool}

# (c) Booleans: False -> 64 and True -> 65
def Bools(+t: Nm.Trie<U32>) -> Data:
  K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), t) == Some{64} : Maybe<&2, U32>},
       {Nm.Trie.get(U32, Nt.Name.bool(True{}), t) == Some{65} : Maybe<&2, U32>})

# Full label-table invariant
def LabelsOk(+t: Nm.Trie<U32>, +n: U32) -> Data:
  K.P2(Range(t, n), K.P2(Inj(t), Bools(t)))

# Monotonicity: every entry in t1 keeps its number in t2
def Extends(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>) -> Data:
  {Trie.sub(t1, t1, t2) == True{} : Bool}

def Has(+t: Nm.Trie<U32>, +k: Re.Bs()) -> Data:
  Sigma<&2, &2, U32, x => {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}>

def WordsHas(ws: List<&2, Cd.Word32>, +t: Nm.Trie<U32>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.label{k}, rest}:
      K.P2(Has(t, k), WordsHas(rest, t))
    case Con{Cd.Word32.high{k, _}, rest}:
      K.P2(Has(t, k), WordsHas(rest, t))
    case Con{_, rest}:
      WordsHas(rest, t)

def BodiesHas(bs: List<&2, Cd.Body>, +t: Nm.Trie<U32>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      K.P2(WordsHas(ws, t), BodiesHas(rest, t))

def WordsLabels(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.label{k}, rest}:
      K.P2(Re.Label(n, k), WordsLabels(rest, n))
    case Con{Cd.Word32.high{k, _}, rest}:
      K.P2(Re.Label(n, k), WordsLabels(rest, n))
    case Con{_, rest}:
      WordsLabels(rest, n)

def BodiesLabels(bs: List<&2, Cd.Body>, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      K.P2(WordsLabels(ws, n), BodiesLabels(rest, n))

def Bodies.words_len(bs: List<&2, Cd.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest))

# Soundness of Range, Inj, and Extends on Nm.Trie.get
# ---------------------------------------------------

def range.find.if(has: Bool, zero: Bool, v: Maybe<&2, U32>, +n: U32, +x: U32,
  +hv: {Maybe.in_range(v, n) == True{} : Bool},
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  plo: {lo == Some{x} : Maybe<&2, U32>} -> K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}),
  phi: {hi == Some{x} : Maybe<&2, U32>} -> K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}),
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) ->
  K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}):
  match has zero hg:
    case True{} _ ev:
      match v hv ev:
        case None{} _ e0:
          K.none.some(U32, K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}), x, e0)
        case Some{+y} +hvy e0:
          +eyx = K.some.inj(U32, y, x, e0)
          %eyx : K.P2({U32.is_lt(63, _) == True{} : Bool}, {U32.is_lt(_, n) == True{} : Bool})
          (K.and.l(U32.is_lt(63, y), U32.is_lt(y, n), hvy), K.and.r(U32.is_lt(63, y), U32.is_lt(y, n), hvy))
    case False{} True{} el:
      plo(el)
    case False{} False{} eh:
      phi(eh)

def range.find(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32, +x: U32,
  +hr: Range(t, n), hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) ->
  K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}):
  match t hr hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}), x, e0)
    case Nm.Trie.node{+i, +l, +v, +lo, +hi} +hr0 hg0:
      +hv = K.and.l(Maybe.in_range(v, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr0)
      +hsub = K.and.r(Maybe.in_range(v, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr0)
      +hlo = K.and.l(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub)
      +hhi = K.and.r(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub)
      range.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), v, n, x, hv,
        Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k),
        e => range.find(lo, U32.shr(b), h, k, n, x, hlo, e),
        e => range.find(hi, U32.shr(b), h, k, n, x, hhi, e), hg0)

# LAW: Range implies every (k, x) in t satisfies 63 < x < n
def range.get(+t: Nm.Trie<U32>, +n: U32, +k: Re.Bs(), +x: U32,
  +hr: Range(t, n), hg: {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}) ->
  K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}):
  range.find(t, Nm.Name.hash(k), Nm.Name.hash(k), k, n, x, hr,
    Nmp.to.find(U32, m => {m == Some{x} : Maybe<&2, U32>}, k, t, hg))

def no_val.find.if(has: Bool, zero: Bool, v: Maybe<&2, U32>, +x: U32,
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  hv: {v == Some{x} : Maybe<&2, U32>} -> Empty,
  plo: {lo == Some{x} : Maybe<&2, U32>} -> Empty,
  phi: {hi == Some{x} : Maybe<&2, U32>} -> Empty,
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) -> Empty:
  match has zero hg:
    case True{} _ ev:
      hv(ev)
    case False{} True{} el:
      plo(el)
    case False{} False{} eh:
      phi(eh)

def no_val.find(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +x: U32,
  +hnv: {Trie.no_val(t, x) == True{} : Bool}, hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) -> Empty:
  match t hnv hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, Empty, x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hnv0 hg0:
      match v hnv0 hg0:
        case None{} +hn1 hg1:
          no_val.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), None{}, x,
            Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k),
            e => K.none.some(U32, Empty, x, e),
            e => no_val.find(lo, U32.shr(b), h, k, x, K.and.l(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1), e),
            e => no_val.find(hi, U32.shr(b), h, k, x, K.and.r(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1), e), hg1)
        case Some{+y} +hn1 hg1:
          +hne = K.not.t(U32.is_eq(x, y), K.and.l(Bool.not(U32.is_eq(x, y)), Trie.no_val(lo, x) && Trie.no_val(hi, x), hn1))
          +hsub = K.and.r(Bool.not(U32.is_eq(x, y)), Trie.no_val(lo, x) && Trie.no_val(hi, x), hn1)
          no_val.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), Some{y}, x,
            Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k),
            e => K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(x, x), False{},
              Equal.sym(Bool, U32.is_eq(x, x), True{}, Nmp.u32.refl(x)),
              (%K.some.inj(U32, y, x, e) : {U32.is_eq(x, _) == False{} : Bool}; hne))),
            e => no_val.find(lo, U32.shr(b), h, k, x, K.and.l(Trie.no_val(lo, x), Trie.no_val(hi, x), hsub), e),
            e => no_val.find(hi, U32.shr(b), h, k, x, K.and.r(Trie.no_val(lo, x), Trie.no_val(hi, x), hsub), e), hg1)

def disjoint.find.if(has: Bool, zero: Bool, v: Maybe<&2, U32>, +b2: Nm.Trie<U32>, +x: U32,
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  hv: {v == Some{x} : Maybe<&2, U32>} -> {Trie.no_val(b2, x) == True{} : Bool},
  plo: {lo == Some{x} : Maybe<&2, U32>} -> {Trie.no_val(b2, x) == True{} : Bool},
  phi: {hi == Some{x} : Maybe<&2, U32>} -> {Trie.no_val(b2, x) == True{} : Bool},
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) ->
  {Trie.no_val(b2, x) == True{} : Bool}:
  match has zero hg:
    case True{} _ ev:
      hv(ev)
    case False{} True{} el:
      plo(el)
    case False{} False{} eh:
      phi(eh)

def disjoint.find(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +x: U32,
  +hd: {Trie.disjoint(a, b2) == True{} : Bool}, hg: {Nm.Trie.find(U32, a, bb, h, k) == Some{x} : Maybe<&2, U32>}) ->
  {Trie.no_val(b2, x) == True{} : Bool}:
  match a hd hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, {Trie.no_val(b2, x) == True{} : Bool}, x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hd0 hg0:
      match v hd0 hg0:
        case None{} +hd1 hg1:
          disjoint.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(bb), None{}, b2, x,
            Nm.Trie.find(U32, lo, U32.shr(bb), h, k), Nm.Trie.find(U32, hi, U32.shr(bb), h, k),
            e => K.none.some(U32, {Trie.no_val(b2, x) == True{} : Bool}, x, e),
            e => disjoint.find(lo, b2, U32.shr(bb), h, k, x, K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), e),
            e => disjoint.find(hi, b2, U32.shr(bb), h, k, x, K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), e), hg1)
        case Some{+y} +hd1 hg1:
          +hnv = K.and.l(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          +hsub = K.and.r(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          disjoint.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(bb), Some{y}, b2, x,
            Nm.Trie.find(U32, lo, U32.shr(bb), h, k), Nm.Trie.find(U32, hi, U32.shr(bb), h, k),
            e => (%K.some.inj(U32, y, x, e) : {Trie.no_val(b2, _) == True{} : Bool}; hnv),
            e => disjoint.find(lo, b2, U32.shr(bb), h, k, x, K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub), e),
            e => disjoint.find(hi, b2, U32.shr(bb), h, k, x, K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub), e), hg1)

def node.has.eq(+i: U32, +l: Re.Bs(), +h: U32, +k: Re.Bs(), eh: {Nm.Node.has(i, l, h, k) == True{} : Bool}) -> {l == k : Re.Bs()}:
  Nmp.name.eq(l, k, Nmp.same.t(U32.is_eq(i, h), l, k, eh))

def inj.find.node(has1: Bool, has2: Bool, z1: Bool, z2: Bool,
  +i: U32, +l: Re.Bs(), v: Maybe<&2, U32>, +lo: Nm.Trie<U32>, +hi: Nm.Trie<U32>,
  +b1: U32, +h1: U32, +j: Re.Bs(), +b2: U32, +h2: U32, +k: Re.Bs(), +x: U32,
  eh1: {Nm.Node.has(i, l, h1, j) == has1 : Bool}, eh2: {Nm.Node.has(i, l, h2, k) == has2 : Bool},
  +hd: {Trie.disjoint(lo, hi) == True{} : Bool},
  hv_lo: {v == Some{x} : Maybe<&2, U32>} -> {Trie.no_val(lo, x) == True{} : Bool},
  hv_hi: {v == Some{x} : Maybe<&2, U32>} -> {Trie.no_val(hi, x) == True{} : Bool},
  plo: {Nm.Trie.find(U32, lo, U32.shr(b1), h1, j) == Some{x} : Maybe<&2, U32>} -> {Nm.Trie.find(U32, lo, U32.shr(b2), h2, k) == Some{x} : Maybe<&2, U32>} -> {j == k : Re.Bs()},
  phi: {Nm.Trie.find(U32, hi, U32.shr(b1), h1, j) == Some{x} : Maybe<&2, U32>} -> {Nm.Trie.find(U32, hi, U32.shr(b2), h2, k) == Some{x} : Maybe<&2, U32>} -> {j == k : Re.Bs()},
  hg1: {Nm.Find.if(U32, has1, z1, v, u => Nm.Trie.find(U32, lo, U32.shr(b1), h1, j), u => Nm.Trie.find(U32, hi, U32.shr(b1), h1, j)) == Some{x} : Maybe<&2, U32>},
  hg2: {Nm.Find.if(U32, has2, z2, v, u => Nm.Trie.find(U32, lo, U32.shr(b2), h2, k), u => Nm.Trie.find(U32, hi, U32.shr(b2), h2, k)) == Some{x} : Maybe<&2, U32>}) ->
  {j == k : Re.Bs()}:
  match has1 has2 z1 z2 eh1 eh2 hg1 hg2:
    case True{} True{} _ _ e1 e2 _ _:
      Equal.trans(Re.Bs(), j, l, k, Equal.sym(Re.Bs(), l, j, node.has.eq(i, l, h1, j, e1)), node.has.eq(i, l, h2, k, e2))
    case True{} False{} _ True{} _ _ ev el:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(lo, U32.shr(b2), h2, k, x, hv_lo(ev), el))
    case True{} False{} _ False{} _ _ ev eh:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(hi, U32.shr(b2), h2, k, x, hv_hi(ev), eh))
    case False{} True{} True{} _ _ _ el ev:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(lo, U32.shr(b1), h1, j, x, hv_lo(ev), el))
    case False{} True{} False{} _ _ _ eh ev:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(hi, U32.shr(b1), h1, j, x, hv_hi(ev), eh))
    case False{} False{} True{} True{} _ _ e1 e2:
      plo(e1)(e2)
    case False{} False{} False{} False{} _ _ e1 e2:
      phi(e1)(e2)
    case False{} False{} True{} False{} _ _ e1 e2:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(hi, U32.shr(b2), h2, k, x, disjoint.find(lo, hi, U32.shr(b1), h1, j, x, hd, e1), e2))
    case False{} False{} False{} True{} _ _ e1 e2:
      Empty.absurd({j == k : Re.Bs()}, no_val.find(hi, U32.shr(b1), h1, j, x, disjoint.find(lo, hi, U32.shr(b2), h2, k, x, hd, e2), e1))

def inj.find(t: Nm.Trie<U32>, +b1: U32, +h1: U32, +j: Re.Bs(), +b2: U32, +h2: U32, +k: Re.Bs(), +x: U32,
  +hu: Inj(t), hg1: {Nm.Trie.find(U32, t, b1, h1, j) == Some{x} : Maybe<&2, U32>},
  hg2: {Nm.Trie.find(U32, t, b2, h2, k) == Some{x} : Maybe<&2, U32>}) -> {j == k : Re.Bs()}:
  match t hu hg1 hg2:
    case Nm.Trie.empty{} _ e1 _:
      K.none.some(U32, {j == k : Re.Bs()}, x, e1)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hu0 hg10 hg20:
      match v hu0 hg10 hg20:
        case None{} +hu1 g1 g2:
          +hd = K.and.l(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hu1)
          +hsub = K.and.r(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hu1)
          +hlo = K.and.l(Trie.unique(lo), Trie.unique(hi), hsub)
          +hhi = K.and.r(Trie.unique(lo), Trie.unique(hi), hsub)
          inj.find.node(Nm.Node.has(i, l, h1, j), Nm.Node.has(i, l, h2, k), Nm.Bit.is_zero(b1), Nm.Bit.is_zero(b2),
            i, l, None{}, lo, hi, b1, h1, j, b2, h2, k, x, {==}, {==}, hd,
            e => K.none.some(U32, {Trie.no_val(lo, x) == True{} : Bool}, x, e),
            e => K.none.some(U32, {Trie.no_val(hi, x) == True{} : Bool}, x, e),
            e1 => e2 => inj.find(lo, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hlo, e1, e2),
            e1 => e2 => inj.find(hi, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hhi, e1, e2), g1, g2)
        case Some{+y} +hu1 g1 g2:
          +hnlo = K.and.l(Trie.no_val(lo, y), Trie.no_val(hi, y) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))), hu1)
          +hr1 = K.and.r(Trie.no_val(lo, y), Trie.no_val(hi, y) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))), hu1)
          +hnhi = K.and.l(Trie.no_val(hi, y), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hr1)
          +hr2 = K.and.r(Trie.no_val(hi, y), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hr1)
          +hd = K.and.l(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hr2)
          +hsub = K.and.r(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hr2)
          +hlo = K.and.l(Trie.unique(lo), Trie.unique(hi), hsub)
          +hhi = K.and.r(Trie.unique(lo), Trie.unique(hi), hsub)
          inj.find.node(Nm.Node.has(i, l, h1, j), Nm.Node.has(i, l, h2, k), Nm.Bit.is_zero(b1), Nm.Bit.is_zero(b2),
            i, l, Some{y}, lo, hi, b1, h1, j, b2, h2, k, x, {==}, {==}, hd,
            e => (%K.some.inj(U32, y, x, e) : {Trie.no_val(lo, _) == True{} : Bool}; hnlo),
            e => (%K.some.inj(U32, y, x, e) : {Trie.no_val(hi, _) == True{} : Bool}; hnhi),
            e1 => e2 => inj.find(lo, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hlo, e1, e2),
            e1 => e2 => inj.find(hi, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hhi, e1, e2), g1, g2)

# LAW: Inj implies distinct keys cannot share the same number in t
def inj.get(+t: Nm.Trie<U32>, +j: Re.Bs(), +k: Re.Bs(), +x: U32,
  +hu: Inj(t), hj: {Nm.Trie.get(U32, j, t) == Some{x} : Maybe<&2, U32>},
  hk: {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}) -> {j == k : Re.Bs()}:
  inj.find(t, Nm.Name.hash(j), Nm.Name.hash(j), j, Nm.Name.hash(k), Nm.Name.hash(k), k, x, hu,
    Nmp.to.find(U32, m => {m == Some{x} : Maybe<&2, U32>}, j, t, hj),
    Nmp.to.find(U32, m => {m == Some{x} : Maybe<&2, U32>}, k, t, hk))

# Eliminators on LabelsOk
def labels.range(+t: Nm.Trie<U32>, +n: U32, +k: Re.Bs(), +x: U32,
  hok: LabelsOk(t, n), hg: {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}) ->
  K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, n) == True{} : Bool}):
  (hr, _) = hok
  range.get(t, n, k, x, hr, hg)

def labels.inj(+t: Nm.Trie<U32>, +n: U32, +j: Re.Bs(), +k: Re.Bs(), +x: U32,
  hok: LabelsOk(t, n), hj: {Nm.Trie.get(U32, j, t) == Some{x} : Maybe<&2, U32>},
  hk: {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}) -> {j == k : Re.Bs()}:
  (_, (hu, _)) = hok
  inj.get(t, j, k, x, hu, hj, hk)

def labels.bools(+t: Nm.Trie<U32>, +n: U32, hok: LabelsOk(t, n)) -> Bools(t):
  (_, (_, hb)) = hok
  hb

def maybe.eq_u32.some(m: Maybe<&2, U32>, +x: U32, h: {Maybe.eq_u32(m, x) == True{} : Bool}) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} hf:
      K.ff({None{} == Some{x} : Maybe<&2, U32>}, hf)
    case Some{+y} heq:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, U321.u32.eq(y, x, heq))

def maybe.eq_u32.of(+m: Maybe<&2, U32>, +x: U32, h: {m == Some{x} : Maybe<&2, U32>}) -> {Maybe.eq_u32(m, x) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, h) : {Maybe.eq_u32(_, x) == True{} : Bool}
  Nmp.u32.refl(x)

def ext.find.if(has: Bool, zero: Bool, +i: U32, +l: Re.Bs(), v: Maybe<&2, U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +h: U32, +k: Re.Bs(), +x: U32,
  eh: {Nm.Node.has(i, l, h, k) == has : Bool},
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  hv: @+elk: {l == k : Re.Bs()} -> {v == Some{x} : Maybe<&2, U32>} -> {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>},
  plo: {lo == Some{x} : Maybe<&2, U32>} -> {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>},
  phi: {hi == Some{x} : Maybe<&2, U32>} -> {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>},
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) ->
  {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}:
  match has zero eh hg:
    case True{} _ e1 ev:
      hv(node.has.eq(i, l, h, k, e1))(ev)
    case False{} True{} _ el:
      plo(el)
    case False{} False{} _ er:
      phi(er)

def ext.find(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +x: U32,
  +hs: {Trie.sub(t, t1, t2) == True{} : Bool}, +hg1: {Nm.Trie.get(U32, k, t1) == Some{x} : Maybe<&2, U32>},
  hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) ->
  {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}:
  match t hs hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}, x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hs0 hg0:
      match v hs0 hg0:
        case None{} +hs1 g0:
          ext.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, None{}, t1, t2, h, k, x, {==},
            Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k),
            _ => e => K.none.some(U32, {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}, x, e),
            e => ext.find(lo, t1, t2, U32.shr(b), h, k, x, K.and.l(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), hg1, e),
            e => ext.find(hi, t1, t2, U32.shr(b), h, k, x, K.and.r(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), hg1, e), g0)
        case Some{+y} +hs1 g0:
          +himp = K.and.l(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, l, t1), y)) || Maybe.eq_u32(Nm.Trie.get(U32, l, t2), y),
            Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2), hs1)
          +hsub = K.and.r(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, l, t1), y)) || Maybe.eq_u32(Nm.Trie.get(U32, l, t2), y),
            Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2), hs1)
          ext.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, Some{y}, t1, t2, h, k, x, {==},
            Nm.Trie.find(U32, lo, U32.shr(b), h, k), Nm.Trie.find(U32, hi, U32.shr(b), h, k),
            +elk => ev =>
              +eyx = K.some.inj(U32, y, x, ev)
              +hg1_l : {Nm.Trie.get(U32, l, t1) == Some{y} : Maybe<&2, U32>} =
                (%Equal.sym(Re.Bs(), l, k, elk) : {Nm.Trie.get(U32, _, t1) == Some{y} : Maybe<&2, U32>};
                 %Equal.sym(U32, y, x, eyx) : {Nm.Trie.get(U32, k, t1) == Some{_} : Maybe<&2, U32>}; hg1)
              +hg2_l : {Nm.Trie.get(U32, l, t2) == Some{y} : Maybe<&2, U32>} =
                maybe.eq_u32.some(Nm.Trie.get(U32, l, t2), y,
                  or.excl(Maybe.eq_u32(Nm.Trie.get(U32, l, t1), y), Maybe.eq_u32(Nm.Trie.get(U32, l, t2), y),
                    himp, maybe.eq_u32.of(Nm.Trie.get(U32, l, t1), y, hg1_l)))
              (%elk : {Nm.Trie.get(U32, _, t2) == Some{x} : Maybe<&2, U32>};
               %eyx : {Nm.Trie.get(U32, l, t2) == Some{_} : Maybe<&2, U32>}; hg2_l),
            e => ext.find(lo, t1, t2, U32.shr(b), h, k, x, K.and.l(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hsub), hg1, e),
            e => ext.find(hi, t1, t2, U32.shr(b), h, k, x, K.and.r(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hsub), hg1, e), g0)

# LAW: Extends preserves every existing key-value entry
def ext.get(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +k: Re.Bs(), +x: U32,
  +hext: Extends(t1, t2), +hg: {Nm.Trie.get(U32, k, t1) == Some{x} : Maybe<&2, U32>}) ->
  {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}:
  ext.find(t1, t1, t2, Nm.Name.hash(k), Nm.Name.hash(k), k, x, hext, hg,
    Nmp.to.find(U32, m => {m == Some{x} : Maybe<&2, U32>}, k, t1, hg))

def sub.refl(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>) -> {Trie.sub(t, t1, t1) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, v, +lo, +hi}:
      match v:
        case None{}:
          K.and.i(Trie.sub(lo, t1, t1), Trie.sub(hi, t1, t1), sub.refl(lo, t1), sub.refl(hi, t1))
        case Some{+x}:
          K.and.i(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)) || Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x),
            Trie.sub(lo, t1, t1) && Trie.sub(hi, t1, t1),
            or.not.self(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)),
            K.and.i(Trie.sub(lo, t1, t1), Trie.sub(hi, t1, t1), sub.refl(lo, t1), sub.refl(hi, t1)))

def ext.refl(+t: Nm.Trie<U32>) -> Extends(t, t):
  sub.refl(t, t)

def sub.trans.if(b: Bool, +k: Re.Bs(), +x: U32, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +t3: Nm.Trie<U32>,
  eb: {Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x) == b : Bool},
  h12: {Bool.or(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)), Maybe.eq_u32(Nm.Trie.get(U32, k, t2), x)) == True{} : Bool},
  +e23: Extends(t2, t3)) ->
  {Bool.or(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)), Maybe.eq_u32(Nm.Trie.get(U32, k, t3), x)) == True{} : Bool}:
  match b eb:
    case False{} ef:
      %Equal.sym(Bool, Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x), False{}, ef) :
        {Bool.or(Bool.not(_), Maybe.eq_u32(Nm.Trie.get(U32, k, t3), x)) == True{} : Bool}
      {==}
    case True{} et:
      +h2 = maybe.eq_u32.some(Nm.Trie.get(U32, k, t2), x,
        or.excl(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x), Maybe.eq_u32(Nm.Trie.get(U32, k, t2), x), h12, et))
      +h3 = ext.get(t2, t3, k, x, e23, h2)
      or.true.r(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)), Maybe.eq_u32(Nm.Trie.get(U32, k, t3), x),
        maybe.eq_u32.of(Nm.Trie.get(U32, k, t3), x, h3))

def sub.trans(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +t3: Nm.Trie<U32>,
  +hs: {Trie.sub(t, t1, t2) == True{} : Bool}, +e23: Extends(t2, t3)) -> {Trie.sub(t, t1, t3) == True{} : Bool}:
  match t hs:
    case Nm.Trie.empty{} _:
      {==}
    case Nm.Trie.node{_, +k, v, +lo, +hi} +hs0:
      match v hs0:
        case None{} +hs1:
          K.and.i(Trie.sub(lo, t1, t3), Trie.sub(hi, t1, t3),
            sub.trans(lo, t1, t2, t3, K.and.l(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), e23),
            sub.trans(hi, t1, t2, t3, K.and.r(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), e23))
        case Some{+x} +hs1:
          +h1 = K.and.l(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)) || Maybe.eq_u32(Nm.Trie.get(U32, k, t2), x),
            Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2), hs1)
          +hsub = K.and.r(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)) || Maybe.eq_u32(Nm.Trie.get(U32, k, t2), x),
            Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2), hs1)
          K.and.i(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)) || Maybe.eq_u32(Nm.Trie.get(U32, k, t3), x),
            Trie.sub(lo, t1, t3) && Trie.sub(hi, t1, t3),
            sub.trans.if(Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x), k, x, t1, t2, t3, {==}, h1, e23),
            K.and.i(Trie.sub(lo, t1, t3), Trie.sub(hi, t1, t3),
              sub.trans(lo, t1, t2, t3, K.and.l(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hsub), e23),
              sub.trans(hi, t1, t2, t3, K.and.r(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hsub), e23)))

def ext.trans(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +t3: Nm.Trie<U32>,
  +e12: Extends(t1, t2), +e23: Extends(t2, t3)) -> Extends(t1, t3):
  sub.trans(t1, t1, t2, t3, e12, e23)

# Preservation of Range, Inj, and Extends under Trie.set(k, Some{n}, t)
# ---------------------------------------------------------------------

def range.mono(t: Nm.Trie<U32>, +n: U32, +m: U32, +hlt: {U32.is_lt(n, m) == True{} : Bool}, +hr: Range(t, n)) -> Range(t, m):
  match t hr:
    case Nm.Trie.empty{} _:
      {==}
    case Nm.Trie.node{_, _, v, +lo, +hi} +hr0:
      match v hr0:
        case None{} +hr1:
          K.and.i(Trie.in_range(lo, m), Trie.in_range(hi, m),
            range.mono(lo, n, m, hlt, K.and.l(Trie.in_range(lo, n), Trie.in_range(hi, n), hr1)),
            range.mono(hi, n, m, hlt, K.and.r(Trie.in_range(lo, n), Trie.in_range(hi, n), hr1)))
        case Some{+x} +hr1:
          +hvx = K.and.l(U32.is_lt(63, x) && U32.is_lt(x, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr1)
          +hsub = K.and.r(U32.is_lt(63, x) && U32.is_lt(x, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr1)
          +h63 = K.and.l(U32.is_lt(63, x), U32.is_lt(x, n), hvx)
          +hxn = K.and.r(U32.is_lt(63, x), U32.is_lt(x, n), hvx)
          K.and.i(U32.is_lt(63, x) && U32.is_lt(x, m), Trie.in_range(lo, m) && Trie.in_range(hi, m),
            K.and.i(U32.is_lt(63, x), U32.is_lt(x, m), h63, u32.lt.trans(x, n, m, hxn, hlt)),
            K.and.i(Trie.in_range(lo, m), Trie.in_range(hi, m),
              range.mono(lo, n, m, hlt, K.and.l(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub)),
              range.mono(hi, n, m, hlt, K.and.r(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub))))

def range.no_val(t: Nm.Trie<U32>, +n: U32, +hr: Range(t, n)) -> {Trie.no_val(t, n) == True{} : Bool}:
  match t hr:
    case Nm.Trie.empty{} _:
      {==}
    case Nm.Trie.node{_, _, v, +lo, +hi} +hr0:
      match v hr0:
        case None{} +hr1:
          K.and.i(Trie.no_val(lo, n), Trie.no_val(hi, n),
            range.no_val(lo, n, K.and.l(Trie.in_range(lo, n), Trie.in_range(hi, n), hr1)),
            range.no_val(hi, n, K.and.r(Trie.in_range(lo, n), Trie.in_range(hi, n), hr1)))
        case Some{+y} +hr1:
          +hvy = K.and.l(U32.is_lt(63, y) && U32.is_lt(y, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr1)
          +hsub = K.and.r(U32.is_lt(63, y) && U32.is_lt(y, n), Trie.in_range(lo, n) && Trie.in_range(hi, n), hr1)
          +hyn = K.and.r(U32.is_lt(63, y), U32.is_lt(y, n), hvy)
          K.and.i(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n),
            not.f(U32.is_eq(n, y), u32.lt.ne(y, n, hyn)),
            K.and.i(Trie.no_val(lo, n), Trie.no_val(hi, n),
              range.no_val(lo, n, K.and.l(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub)),
              range.no_val(hi, n, K.and.r(Trie.in_range(lo, n), Trie.in_range(hi, n), hsub))))

def put.if.prop(-P: Nm.Trie<U32> -> Data, has: Bool, zero: Bool,
  +a: Nm.Trie<U32>, +b: Nm.Trie<U32>, +c: Nm.Trie<U32>,
  pa: P(a), pb: P(b), pc: P(c)) ->
  P(Nm.Put.if(U32, has, zero, x => a, x => b, x => c)):
  match has zero:
    case True{} _:
      pa
    case False{} True{}:
      pb
    case False{} False{}:
      pc

def range.put(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32, +m: U32,
  +hv: {Maybe.in_range(Some{n}, m) == True{} : Bool}, +hr: Range(t, m)) ->
  Range(Nm.Trie.put(U32, t, b, h, k, Some{n}), m):
  match t hr:
    case Nm.Trie.empty{} _:
      K.and.i(Maybe.in_range(Some{n}, m), True{}, hv, {==})
    case Nm.Trie.node{+i, +j, +u, +lo, +hi} +hr0:
      +hu = K.and.l(Maybe.in_range(u, m), Trie.in_range(lo, m) && Trie.in_range(hi, m), hr0)
      +hsub = K.and.r(Maybe.in_range(u, m), Trie.in_range(lo, m) && Trie.in_range(hi, m), hr0)
      +hlo = K.and.l(Trie.in_range(lo, m), Trie.in_range(hi, m), hsub)
      +hhi = K.and.r(Trie.in_range(lo, m), Trie.in_range(hi, m), hsub)
      put.if.prop(s => Range(s, m), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
        Nm.Trie.node{i, j, Some{n}, lo, hi},
        Nm.Trie.node{i, j, u, Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi},
        Nm.Trie.node{i, j, u, lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})},
        K.and.i(Maybe.in_range(Some{n}, m), Trie.in_range(lo, m) && Trie.in_range(hi, m), hv, hsub),
        K.and.i(Maybe.in_range(u, m), Trie.in_range(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), m) && Trie.in_range(hi, m),
          hu, K.and.i(Trie.in_range(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), m), Trie.in_range(hi, m),
            range.put(lo, U32.shr(b), h, k, n, m, hv, hlo), hhi)),
        K.and.i(Maybe.in_range(u, m), Trie.in_range(lo, m) && Trie.in_range(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), m),
          hu, K.and.i(Trie.in_range(lo, m), Trie.in_range(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), m),
            hlo, range.put(hi, U32.shr(b), h, k, n, m, hv, hhi))))

def no_val.put(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32, +x: U32,
  +hne: {U32.is_eq(x, n) == False{} : Bool}, +hnv: {Trie.no_val(t, x) == True{} : Bool}) ->
  {Trie.no_val(Nm.Trie.put(U32, t, b, h, k, Some{n}), x) == True{} : Bool}:
  match t hnv:
    case Nm.Trie.empty{} _:
      K.and.i(Bool.not(U32.is_eq(x, n)), True{}, not.f(U32.is_eq(x, n), hne), {==})
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hnv0:
      match u hnv0:
        case None{} +hn1:
          +hlo = K.and.l(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1)
          +hhi = K.and.r(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1)
          put.if.prop(s => {Trie.no_val(s, x) == True{} : Bool}, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, None{}, Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, None{}, lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})},
            K.and.i(Bool.not(U32.is_eq(x, n)), Trie.no_val(lo, x) && Trie.no_val(hi, x), not.f(U32.is_eq(x, n), hne), hn1),
            K.and.i(Trie.no_val(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), x), Trie.no_val(hi, x), no_val.put(lo, U32.shr(b), h, k, n, x, hne, hlo), hhi),
            K.and.i(Trie.no_val(lo, x), Trie.no_val(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), x), hlo, no_val.put(hi, U32.shr(b), h, k, n, x, hne, hhi)))
        case Some{+y} +hn1:
          +hxy = K.and.l(Bool.not(U32.is_eq(x, y)), Trie.no_val(lo, x) && Trie.no_val(hi, x), hn1)
          +hsub = K.and.r(Bool.not(U32.is_eq(x, y)), Trie.no_val(lo, x) && Trie.no_val(hi, x), hn1)
          +hlo = K.and.l(Trie.no_val(lo, x), Trie.no_val(hi, x), hsub)
          +hhi = K.and.r(Trie.no_val(lo, x), Trie.no_val(hi, x), hsub)
          put.if.prop(s => {Trie.no_val(s, x) == True{} : Bool}, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, Some{y}, Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, Some{y}, lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})},
            K.and.i(Bool.not(U32.is_eq(x, n)), Trie.no_val(lo, x) && Trie.no_val(hi, x), not.f(U32.is_eq(x, n), hne), hsub),
            K.and.i(Bool.not(U32.is_eq(x, y)), Trie.no_val(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), x) && Trie.no_val(hi, x),
              hxy, K.and.i(Trie.no_val(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), x), Trie.no_val(hi, x), no_val.put(lo, U32.shr(b), h, k, n, x, hne, hlo), hhi)),
            K.and.i(Bool.not(U32.is_eq(x, y)), Trie.no_val(lo, x) && Trie.no_val(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), x),
              hxy, K.and.i(Trie.no_val(lo, x), Trie.no_val(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), x), hlo, no_val.put(hi, U32.shr(b), h, k, n, x, hne, hhi))))

def disjoint.put.l(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hd: {Trie.disjoint(a, b2) == True{} : Bool}, +hnv: {Trie.no_val(b2, n) == True{} : Bool}) ->
  {Trie.disjoint(Nm.Trie.put(U32, a, bb, h, k, Some{n}), b2) == True{} : Bool}:
  match a hd:
    case Nm.Trie.empty{} _:
      K.and.i(Trie.no_val(b2, n), True{}, hnv, {==})
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hd0:
      match u hd0:
        case None{} +hd1:
          +hlo = K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1)
          +hhi = K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1)
          put.if.prop(s => {Trie.disjoint(s, b2) == True{} : Bool}, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(bb),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, None{}, Nm.Trie.put(U32, lo, U32.shr(bb), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, None{}, lo, Nm.Trie.put(U32, hi, U32.shr(bb), h, k, Some{n})},
            K.and.i(Trie.no_val(b2, n), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hnv, hd1),
            K.and.i(Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(bb), h, k, Some{n}), b2), Trie.disjoint(hi, b2), disjoint.put.l(lo, b2, U32.shr(bb), h, k, n, hlo, hnv), hhi),
            K.and.i(Trie.disjoint(lo, b2), Trie.disjoint(Nm.Trie.put(U32, hi, U32.shr(bb), h, k, Some{n}), b2), hlo, disjoint.put.l(hi, b2, U32.shr(bb), h, k, n, hhi, hnv)))
        case Some{+y} +hd1:
          +hy = K.and.l(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          +hsub = K.and.r(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          +hlo = K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub)
          +hhi = K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub)
          put.if.prop(s => {Trie.disjoint(s, b2) == True{} : Bool}, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(bb),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, Some{y}, Nm.Trie.put(U32, lo, U32.shr(bb), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, Some{y}, lo, Nm.Trie.put(U32, hi, U32.shr(bb), h, k, Some{n})},
            K.and.i(Trie.no_val(b2, n), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hnv, hsub),
            K.and.i(Trie.no_val(b2, y), Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(bb), h, k, Some{n}), b2) && Trie.disjoint(hi, b2),
              hy, K.and.i(Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(bb), h, k, Some{n}), b2), Trie.disjoint(hi, b2), disjoint.put.l(lo, b2, U32.shr(bb), h, k, n, hlo, hnv), hhi)),
            K.and.i(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(Nm.Trie.put(U32, hi, U32.shr(bb), h, k, Some{n}), b2),
              hy, K.and.i(Trie.disjoint(lo, b2), Trie.disjoint(Nm.Trie.put(U32, hi, U32.shr(bb), h, k, Some{n}), b2), hlo, disjoint.put.l(hi, b2, U32.shr(bb), h, k, n, hhi, hnv))))

def disjoint.put.r(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hd: {Trie.disjoint(a, b2) == True{} : Bool}, +hnv: {Trie.no_val(a, n) == True{} : Bool}) ->
  {Trie.disjoint(a, Nm.Trie.put(U32, b2, bb, h, k, Some{n})) == True{} : Bool}:
  match a hd hnv:
    case Nm.Trie.empty{} _ _:
      {==}
    case Nm.Trie.node{_, _, u, +lo, +hi} +hd0 +hnv0:
      match u hd0 hnv0:
        case None{} +hd1 +hn1:
          K.and.i(Trie.disjoint(lo, Nm.Trie.put(U32, b2, bb, h, k, Some{n})), Trie.disjoint(hi, Nm.Trie.put(U32, b2, bb, h, k, Some{n})),
            disjoint.put.r(lo, b2, bb, h, k, n, K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), K.and.l(Trie.no_val(lo, n), Trie.no_val(hi, n), hn1)),
            disjoint.put.r(hi, b2, bb, h, k, n, K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), K.and.r(Trie.no_val(lo, n), Trie.no_val(hi, n), hn1)))
        case Some{+y} +hd1 +hn1:
          +hy = K.and.l(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          +hsub = K.and.r(Trie.no_val(b2, y), Trie.disjoint(lo, b2) && Trie.disjoint(hi, b2), hd1)
          +hny = K.not.t(U32.is_eq(n, y), K.and.l(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n), hn1))
          +hnsub = K.and.r(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n), hn1)
          K.and.i(Trie.no_val(Nm.Trie.put(U32, b2, bb, h, k, Some{n}), y),
            Trie.disjoint(lo, Nm.Trie.put(U32, b2, bb, h, k, Some{n})) && Trie.disjoint(hi, Nm.Trie.put(U32, b2, bb, h, k, Some{n})),
            no_val.put(b2, bb, h, k, n, y, u32.ne.sym(n, y, hny), hy),
            K.and.i(Trie.disjoint(lo, Nm.Trie.put(U32, b2, bb, h, k, Some{n})), Trie.disjoint(hi, Nm.Trie.put(U32, b2, bb, h, k, Some{n})),
              disjoint.put.r(lo, b2, bb, h, k, n, K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub), K.and.l(Trie.no_val(lo, n), Trie.no_val(hi, n), hnsub)),
              disjoint.put.r(hi, b2, bb, h, k, n, K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hsub), K.and.r(Trie.no_val(lo, n), Trie.no_val(hi, n), hnsub))))

def unique.put(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hu: Inj(t), +hnv: {Trie.no_val(t, n) == True{} : Bool}) ->
  Inj(Nm.Trie.put(U32, t, b, h, k, Some{n})):
  match t hu hnv:
    case Nm.Trie.empty{} _ _:
      {==}
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hu0 +hnv0:
      match u hu0 hnv0:
        case None{} +hu1 +hn1:
          +hd = K.and.l(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hu1)
          +hsub = K.and.r(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hu1)
          +hlo = K.and.l(Trie.unique(lo), Trie.unique(hi), hsub)
          +hhi = K.and.r(Trie.unique(lo), Trie.unique(hi), hsub)
          +hnlo = K.and.l(Trie.no_val(lo, n), Trie.no_val(hi, n), hn1)
          +hnhi = K.and.r(Trie.no_val(lo, n), Trie.no_val(hi, n), hn1)
          put.if.prop(s => Inj(s), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, None{}, Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, None{}, lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})},
            K.and.i(Trie.no_val(lo, n), Trie.no_val(hi, n) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))),
              hnlo, K.and.i(Trie.no_val(hi, n), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hnhi, hu1)),
            K.and.i(Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi),
              Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})) && Trie.unique(hi),
              disjoint.put.l(lo, hi, U32.shr(b), h, k, n, hd, hnhi),
              K.and.i(Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})), Trie.unique(hi), unique.put(lo, U32.shr(b), h, k, n, hlo, hnlo), hhi)),
            K.and.i(Trie.disjoint(lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})),
              Trie.unique(lo) && Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})),
              disjoint.put.r(lo, hi, U32.shr(b), h, k, n, hd, hnlo),
              K.and.i(Trie.unique(lo), Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})), hlo, unique.put(hi, U32.shr(b), h, k, n, hhi, hnhi))))
        case Some{+y} +hu1 +hn1:
          +hnylo = K.and.l(Trie.no_val(lo, y), Trie.no_val(hi, y) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))), hu1)
          +hr1 = K.and.r(Trie.no_val(lo, y), Trie.no_val(hi, y) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))), hu1)
          +hnyhi = K.and.l(Trie.no_val(hi, y), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hr1)
          +hr2 = K.and.r(Trie.no_val(hi, y), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hr1)
          +hd = K.and.l(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hr2)
          +hsub = K.and.r(Trie.disjoint(lo, hi), Trie.unique(lo) && Trie.unique(hi), hr2)
          +hlo = K.and.l(Trie.unique(lo), Trie.unique(hi), hsub)
          +hhi = K.and.r(Trie.unique(lo), Trie.unique(hi), hsub)
          +hny = K.not.t(U32.is_eq(n, y), K.and.l(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n), hn1))
          +hnsub = K.and.r(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n), hn1)
          +hnlo = K.and.l(Trie.no_val(lo, n), Trie.no_val(hi, n), hnsub)
          +hnhi = K.and.r(Trie.no_val(lo, n), Trie.no_val(hi, n), hnsub)
          put.if.prop(s => Inj(s), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, Some{y}, Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi},
            Nm.Trie.node{i, j, Some{y}, lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})},
            K.and.i(Trie.no_val(lo, n), Trie.no_val(hi, n) && (Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi))),
              hnlo, K.and.i(Trie.no_val(hi, n), Trie.disjoint(lo, hi) && (Trie.unique(lo) && Trie.unique(hi)), hnhi, hr2)),
            K.and.i(Trie.no_val(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), y),
              Trie.no_val(hi, y) && (Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi) && (Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})) && Trie.unique(hi))),
              no_val.put(lo, U32.shr(b), h, k, n, y, u32.ne.sym(n, y, hny), hnylo),
              K.and.i(Trie.no_val(hi, y), Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi) && (Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})) && Trie.unique(hi)),
                hnyhi, K.and.i(Trie.disjoint(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n}), hi), Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})) && Trie.unique(hi),
                  disjoint.put.l(lo, hi, U32.shr(b), h, k, n, hd, hnhi),
                  K.and.i(Trie.unique(Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})), Trie.unique(hi), unique.put(lo, U32.shr(b), h, k, n, hlo, hnlo), hhi)))),
            K.and.i(Trie.no_val(lo, y),
              Trie.no_val(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), y) && (Trie.disjoint(lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})) && (Trie.unique(lo) && Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})))),
              hnylo, K.and.i(Trie.no_val(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}), y),
                Trie.disjoint(lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})) && (Trie.unique(lo) && Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n}))),
                no_val.put(hi, U32.shr(b), h, k, n, y, u32.ne.sym(n, y, hny), hnyhi),
                K.and.i(Trie.disjoint(lo, Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})), Trie.unique(lo) && Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})),
                  disjoint.put.r(lo, hi, U32.shr(b), h, k, n, hd, hnlo),
                  K.and.i(Trie.unique(lo), Trie.unique(Nm.Trie.put(U32, hi, U32.shr(b), h, k, Some{n})), hlo, unique.put(hi, U32.shr(b), h, k, n, hhi, hnhi))))))

def sub.set.none.if(b: Bool, +l: Re.Bs(), +x: U32, +k: Re.Bs(), +n: U32, +t: Nm.Trie<U32>,
  eb: {Maybe.eq_u32(Nm.Trie.get(U32, l, t), x) == b : Bool},
  +hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>}) ->
  {Bool.or(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, l, t), x)), Maybe.eq_u32(Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), x)) == True{} : Bool}:
  match b eb:
    case False{} ef:
      %Equal.sym(Bool, Maybe.eq_u32(Nm.Trie.get(U32, l, t), x), False{}, ef) :
        {Bool.or(Bool.not(_), Maybe.eq_u32(Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), x)) == True{} : Bool}
      {==}
    case True{} et:
      +hl = maybe.eq_u32.some(Nm.Trie.get(U32, l, t), x, et)
      +hl2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), Nm.Trie.get(U32, l, t), Some{x},
        Nmp.get.ne(U32, l, k, Some{n}, t, elk =>
          K.none.some(U32, Empty, x, Equal.trans(Maybe<&2, U32>, None{}, Nm.Trie.get(U32, k, t), Some{x},
            Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, t), None{}, hnone),
            (%elk : {Nm.Trie.get(U32, _, t) == Some{x} : Maybe<&2, U32>}; hl)))), hl)
      or.true.r(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, l, t), x)), Maybe.eq_u32(Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), x),
        maybe.eq_u32.of(Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), x, hl2))

def sub.set.none(s: Nm.Trie<U32>, +k: Re.Bs(), +n: U32, +t: Nm.Trie<U32>,
  +hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>}) ->
  {Trie.sub(s, t, Nm.Trie.set(U32, k, Some{n}, t)) == True{} : Bool}:
  match s:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +l, v, +lo, +hi}:
      match v:
        case None{}:
          K.and.i(Trie.sub(lo, t, Nm.Trie.set(U32, k, Some{n}, t)), Trie.sub(hi, t, Nm.Trie.set(U32, k, Some{n}, t)),
            sub.set.none(lo, k, n, t, hnone), sub.set.none(hi, k, n, t, hnone))
        case Some{+x}:
          K.and.i(Bool.not(Maybe.eq_u32(Nm.Trie.get(U32, l, t), x)) || Maybe.eq_u32(Nm.Trie.get(U32, l, Nm.Trie.set(U32, k, Some{n}, t)), x),
            Trie.sub(lo, t, Nm.Trie.set(U32, k, Some{n}, t)) && Trie.sub(hi, t, Nm.Trie.set(U32, k, Some{n}, t)),
            sub.set.none.if(Maybe.eq_u32(Nm.Trie.get(U32, l, t), x), l, x, k, n, t, {==}, hnone),
            K.and.i(Trie.sub(lo, t, Nm.Trie.set(U32, k, Some{n}, t)), Trie.sub(hi, t, Nm.Trie.set(U32, k, Some{n}, t)),
              sub.set.none(lo, k, n, t, hnone), sub.set.none(hi, k, n, t, hnone)))

def ext.set.none(+k: Re.Bs(), +n: U32, +t: Nm.Trie<U32>,
  +hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>}) ->
  Extends(t, Nm.Trie.set(U32, k, Some{n}, t)):
  sub.set.none(t, k, n, t, hnone)

# Labels.new
# ----------

def labels.new.eq() -> {Lk.Labels.new() == Lk.Labels{Nm.Trie.set(U32, Nt.Name.bool(True{}), Some{65}, Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})), 66} : Lk.Labels}:
  +t1 = Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})
  +eg : {Nm.Trie.get(U32, Nt.Name.bool(True{}), t1) == None{} : Maybe<&2, U32>} =
    Nmp.get.other(U32, Nt.Name.bool(True{}), Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{}, {==})
  Equal.cong(Maybe<&2, U32>, Lk.Labels, m => Lk.Labels.add(m, Nt.Name.bool(True{}), t1, 65),
    Nm.Trie.get(U32, Nt.Name.bool(True{}), t1), None{}, eg)

# LAW: Labels.new() has counter 66
def labels.new.n() -> {Labels.n(Lk.Labels.new()) == 66 : U32}:
  Equal.cong(Lk.Labels, U32, ls => Labels.n(ls), Lk.Labels.new(),
    Lk.Labels{Nm.Trie.set(U32, Nt.Name.bool(True{}), Some{65}, Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})), 66},
    labels.new.eq())

# LAW: Labels.new() satisfies LabelsOk at counter 66
def labels.new() -> LabelsOk(Lk.Labels.trie(Lk.Labels.new()), 66):
  +t1 = Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})
  +t2 = Nm.Trie.set(U32, Nt.Name.bool(True{}), Some{65}, t1)
  +hr1 : Range(t1, 65) = range.put(Nm.Trie.empty{}, Nm.Name.hash(Nt.Name.bool(False{})), Nm.Name.hash(Nt.Name.bool(False{})), Nt.Name.bool(False{}), 64, 65, {==}, {==})
  +hu1 : Inj(t1) = unique.put(Nm.Trie.empty{}, Nm.Name.hash(Nt.Name.bool(False{})), Nm.Name.hash(Nt.Name.bool(False{})), Nt.Name.bool(False{}), 64, {==}, {==})
  +hr2 : Range(t2, 66) = range.put(t1, Nm.Name.hash(Nt.Name.bool(True{})), Nm.Name.hash(Nt.Name.bool(True{})), Nt.Name.bool(True{}), 65, 66, {==}, range.mono(t1, 65, 66, {==}, hr1))
  +hu2 : Inj(t2) = unique.put(t1, Nm.Name.hash(Nt.Name.bool(True{})), Nm.Name.hash(Nt.Name.bool(True{})), Nt.Name.bool(True{}), 65, hu1, range.no_val(t1, 65, hr1))
  +hfalse : {Nm.Trie.get(U32, Nt.Name.bool(False{}), t2) == Some{64} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, Nt.Name.bool(False{}), t2), Nm.Trie.get(U32, Nt.Name.bool(False{}), t1), Some{64},
      Nmp.get.other(U32, Nt.Name.bool(False{}), Nt.Name.bool(True{}), Some{65}, t1, {==}),
      Nmp.get.same(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{}))
  +htrue : {Nm.Trie.get(U32, Nt.Name.bool(True{}), t2) == Some{65} : Maybe<&2, U32>} =
    Nmp.get.same(U32, Nt.Name.bool(True{}), Some{65}, t1)
  +et : {Lk.Labels.trie(Lk.Labels.new()) == t2 : Nm.Trie<U32>} =
    Equal.cong(Lk.Labels, Nm.Trie<U32>, ls => Lk.Labels.trie(ls), Lk.Labels.new(), Lk.Labels{t2, 66}, labels.new.eq())
  %Equal.sym(Nm.Trie<U32>, Lk.Labels.trie(Lk.Labels.new()), t2, et) : LabelsOk(_, 66)
  (hr2, (hu2, (hfalse, htrue)))

# Labels.with, Labels.words, Labels.of
# ------------------------------------

def gt63.of(+n: U32, r: K.P2({U32.is_lt(63, 64) == True{} : Bool}, {U32.is_lt(64, n) == True{} : Bool})) -> {U32.is_lt(63, n) == True{} : Bool}:
  (_, hlt) = r
  u32.lt.trans(63, 64, n, {==}, hlt)

def WithRes(+ls1: Lk.Labels, +ls2: Lk.Labels, +k: Re.Bs()) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(Has(Lk.Labels.trie(ls2), k),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(ls2)), 1n+U32.to_nat(Labels.n(ls1))) == True{} : Bool}))))

def labels.with.of(old: Maybe<&2, U32>, +k: Re.Bs(), +t: Nm.Trie<U32>, +n: U32,
  +eold: {Nm.Trie.get(U32, k, t) == old : Maybe<&2, U32>},
  +hfit: {N.fits(32n, 1n+U32.to_nat(n)) == True{} : Bool},
  +hok: LabelsOk(t, n)) -> WithRes(Lk.Labels{t, n}, Lk.Labels.add(old, k, t, n), k):
  match old:
    case Some{+x}:
      (hok,
       (ext.refl(t),
        ((x, eold),
         (K.le.refl(U32.to_nat(n)), K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))))))
    case None{}:
      (+hr, (+hu, (+hf, +ht))) = hok
      +h63 = gt63.of(n, range.get(t, n, Nt.Name.bool(False{}), 64, hr, hf))
      +hlt = u32.lt.inc(n, hfit)
      +einc = u32.inc.nat(n, hfit)
      +ext = ext.set.none(k, n, t, eold)
      +hr2 : Range(Nm.Trie.set(U32, k, Some{n}, t), U32.inc(n)) =
        range.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, n, U32.inc(n), K.and.i(U32.is_lt(63, n), U32.is_lt(n, U32.inc(n)), h63, hlt),
          range.mono(t, n, U32.inc(n), hlt, hr))
      +hu2 : Inj(Nm.Trie.set(U32, k, Some{n}, t)) =
        unique.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, n, hu, range.no_val(t, n, hr))
      +hb2 : Bools(Nm.Trie.set(U32, k, Some{n}, t)) =
        (ext.get(t, Nm.Trie.set(U32, k, Some{n}, t), Nt.Name.bool(False{}), 64, ext, hf),
         ext.get(t, Nm.Trie.set(U32, k, Some{n}, t), Nt.Name.bool(True{}), 65, ext, ht))
      ((hr2, (hu2, hb2)),
       (ext,
        ((n, Nmp.get.same(U32, k, Some{n}, t)),
         ((%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) : {Nat.is_le(U32.to_nat(n), _) == True{} : Bool};
           K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) : {Nat.is_le(_, 1n+U32.to_nat(n)) == True{} : Bool};
           K.le.refl(1n+U32.to_nat(n)))))))

# LAW: Labels.with preserves LabelsOk, extends the trie, and registers k
def labels.with(ls: Lk.Labels, +k: Re.Bs(),
  +hfit: {N.fits(32n, 1n+U32.to_nat(Labels.n(ls))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> WithRes(ls, Lk.Labels.with(ls, k), k):
  match ls hok:
    case Lk.Labels{+t, +n} +hok0:
      labels.with.of(Nm.Trie.get(U32, k, t), k, t, n, {==}, hfit, hok0)

def WordsRes(+ws: List<&2, Cd.Word32>, +ls1: Lk.Labels, +ls2: Lk.Labels) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(WordsHas(ws, Lk.Labels.trie(ls2)),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(ls2)), Nat.add(U32.to_nat(Labels.n(ls1)), List.length(&2, Cd.Word32, ws))) == True{} : Bool}))))

def words.has.ext(ws: List<&2, Cd.Word32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +ext: Extends(t1, t2), h: WordsHas(ws, t1)) -> WordsHas(ws, t2):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest} Tuple{Tuple{+x, hx}, more}:
      ((x, ext.get(t1, t2, k, x, ext, hx)), words.has.ext(rest, t1, t2, ext, more))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{Tuple{+x, hx}, more}:
      ((x, ext.get(t1, t2, k, x, ext, hx)), words.has.ext(rest, t1, t2, ext, more))
    case Con{Cd.Word32.k{_}, +rest} more:
      words.has.ext(rest, t1, t2, ext, more)
    case Con{Cd.Word32.fn{_}, +rest} more:
      words.has.ext(rest, t1, t2, ext, more)

def bodies.has.ext(bs: List<&2, Cd.Body>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +ext: Extends(t1, t2), h: BodiesHas(bs, t1)) -> BodiesHas(bs, t2):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{hw, more}:
      (words.has.ext(ws, t1, t2, ext, hw), bodies.has.ext(rest, t1, t2, ext, more))

def le.add.r(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  %K.add.comm(c, a) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool}
  %K.add.comm(c, b) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool}
  K.le.mono(c, a, b, h)

def le.succ.add(+a: Nat, +b: Nat) -> {Nat.is_le(Nat.add(a, b), Nat.add(a, 1n+b)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : {Nat.is_le(Nat.add(a, b), _) == True{} : Bool}
  K.le.succ(Nat.add(a, b), Nat.add(a, b), K.le.refl(Nat.add(a, b)))

def labels.words.join(+k: Re.Bs(), +rest: List<&2, Cd.Word32>, +ls: Lk.Labels,
  +x: U32, hx: {Nm.Trie.get(U32, k, Lk.Labels.trie(Lk.Labels.with(ls, k))) == Some{x} : Maybe<&2, U32>},
  +ext1: Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.with(ls, k))),
  le1: {Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.with(ls, k)))) == True{} : Bool},
  hbound: {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest)), Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool},
  s2: WordsRes(rest, Lk.Labels.with(ls, k), Lk.Labels.words(rest, Lk.Labels.with(ls, k)))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))),
      K.P2(K.P2(Has(Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), k), WordsHas(rest, Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))))),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k))))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))), Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool})))):
  (hok2, (+ext2, (hw2, (le2, up2)))) = s2
  (hok2,
   (ext.trans(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.with(ls, k)), Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), ext1, ext2),
    (((x, ext.get(Lk.Labels.trie(Lk.Labels.with(ls, k)), Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), k, x, ext2, hx)), hw2),
     (K.le.trans(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))), le1, le2),
      K.le.trans(U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))),
        Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest)),
        Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)), up2, hbound)))))

def labels.words.with(+k: Re.Bs(), +rest: List<&2, Cd.Word32>, +ls: Lk.Labels,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool},
  s1: WithRes(ls, Lk.Labels.with(ls, k), k),
  go: @+hfit1: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest))) == True{} : Bool} ->
    @+hok1: LabelsOk(Lk.Labels.trie(Lk.Labels.with(ls, k)), Labels.n(Lk.Labels.with(ls, k))) ->
    WordsRes(rest, Lk.Labels.with(ls, k), Lk.Labels.words(rest, Lk.Labels.with(ls, k)))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))),
      K.P2(K.P2(Has(Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))), k), WordsHas(rest, Lk.Labels.trie(Lk.Labels.words(rest, Lk.Labels.with(ls, k))))),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k))))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.words(rest, Lk.Labels.with(ls, k)))), Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool})))):
  (+hok1, (+ext1, ((+x, hx), (le1, up1)))) = s1
  +hbound : {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest)), Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)), 1n+Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)),
       K.add.succ(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest))) :
       {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest)), _) == True{} : Bool};
     le.add.r(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), 1n+U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest), up1))
  +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), List.length(&2, Cd.Word32, rest)),
    Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)), hbound, hfit)
  labels.words.join(k, rest, ls, x, hx, ext1, le1, hbound, go(hfit1)(hok1))

def labels.words.skip(+rest: List<&2, Cd.Word32>, +ls: Lk.Labels,
  s: WordsRes(rest, ls, Lk.Labels.words(rest, ls))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(rest, ls)), Labels.n(Lk.Labels.words(rest, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(rest, ls))),
      K.P2(WordsHas(rest, Lk.Labels.trie(Lk.Labels.words(rest, ls))),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(rest, ls)))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.words(rest, ls))), Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest))) == True{} : Bool})))):
  (hok, (ext, (hw, (le, up)))) = s
  (hok, (ext, (hw, (le, K.le.trans(U32.to_nat(Labels.n(Lk.Labels.words(rest, ls))),
    Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)),
    Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)),
    up, le.succ.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)))))))

def fits.one(+a: Nat, +b: Nat, h: {N.fits(32n, Nat.add(a, 1n+b)) == True{} : Bool}) -> {N.fits(32n, 1n+a) == True{} : Bool}:
  +he : {Nat.is_le(1n+a, Nat.add(a, 1n+b)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : {Nat.is_le(1n+a, _) == True{} : Bool};
     K.le.both(a, Nat.add(a, b), K.le.add(a, b)))
  N.fits.le(32n, 1n+a, Nat.add(a, 1n+b), he, h)

# LAW: Labels.words preserves LabelsOk, extends the trie, and registers every label in ws
def labels.words(ws: List<&2, Cd.Word32>, +ls: Lk.Labels,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> WordsRes(ws, ls, Lk.Labels.words(ws, ls)):
  match ws:
    case Nil{}:
      (hok,
       (ext.refl(Lk.Labels.trie(ls)),
        (Unit{},
         (K.le.refl(U32.to_nat(Labels.n(ls))), K.le.add(U32.to_nat(Labels.n(ls)), 0n)))))
    case Con{Cd.Word32.label{+k}, +rest}:
      +hfit0 = fits.one(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest), hfit)
      labels.words.with(k, rest, ls, hfit, labels.with(ls, k, hfit0, hok),
        +hfit1 => +hok1 => labels.words(rest, Lk.Labels.with(ls, k), hfit1, hok1))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      +hfit0 = fits.one(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest), hfit)
      labels.words.with(k, rest, ls, hfit, labels.with(ls, k, hfit0, hok),
        +hfit1 => +hok1 => labels.words(rest, Lk.Labels.with(ls, k), hfit1, hok1))
    case Con{Cd.Word32.k{_}, +rest}:
      +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)),
        Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)),
        le.succ.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)), hfit)
      labels.words.skip(rest, ls, labels.words(rest, ls, hfit1, hok))
    case Con{Cd.Word32.fn{_}, +rest}:
      +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)),
        Nat.add(U32.to_nat(Labels.n(ls)), 1n+List.length(&2, Cd.Word32, rest)),
        le.succ.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, rest)), hfit)
      labels.words.skip(rest, ls, labels.words(rest, ls, hfit1, hok))

def BodiesRes(+bs: List<&2, Cd.Body>, +ls1: Lk.Labels, +ls2: Lk.Labels) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(BodiesHas(bs, Lk.Labels.trie(ls2)),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(ls2)), Nat.add(U32.to_nat(Labels.n(ls1)), Bodies.words_len(bs))) == True{} : Bool}))))

def labels.of.join(+ws: List<&2, Cd.Word32>, +rest: List<&2, Cd.Body>, +ls: Lk.Labels,
  +ext1: Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(ws, ls))),
  hw1: WordsHas(ws, Lk.Labels.trie(Lk.Labels.words(ws, ls))),
  le1: {Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(ws, ls)))) == True{} : Bool},
  hbound: {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest)), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)))) == True{} : Bool},
  s2: BodiesRes(rest, Lk.Labels.words(ws, ls), Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))), Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))),
      K.P2(K.P2(WordsHas(ws, Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))), BodiesHas(rest, Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))))),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)))) == True{} : Bool})))):
  (hok2, (+ext2, (hb2, (le2, up2)))) = s2
  (hok2,
   (ext.trans(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(ws, ls)), Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))), ext1, ext2),
    ((words.has.ext(ws, Lk.Labels.trie(Lk.Labels.words(ws, ls)), Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))), ext2, hw1), hb2),
     (K.le.trans(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))), le1, le2),
      K.le.trans(U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))),
        Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest)),
        Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest))), up2, hbound)))))

def labels.of.step(+ws: List<&2, Cd.Word32>, +rest: List<&2, Cd.Body>, +ls: Lk.Labels,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)))) == True{} : Bool},
  s1: WordsRes(ws, ls, Lk.Labels.words(ws, ls)),
  go: @+hfit1: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest))) == True{} : Bool} ->
    @+hok1: LabelsOk(Lk.Labels.trie(Lk.Labels.words(ws, ls)), Labels.n(Lk.Labels.words(ws, ls))) ->
    BodiesRes(rest, Lk.Labels.words(ws, ls), Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))), Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))),
      K.P2(K.P2(WordsHas(ws, Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))), BodiesHas(rest, Lk.Labels.trie(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))))),
        K.P2({Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls))))) == True{} : Bool},
             {Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.of(rest, Lk.Labels.words(ws, ls)))), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)))) == True{} : Bool})))):
  (+hok1, (+ext1, (hw1, (le1, up1)))) = s1
  +hbound : {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest)),
    Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)))) == True{} : Bool} =
    (%K.add.assoc(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)) :
      {Nat.is_le(Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest)), _) == True{} : Bool};
     le.add.r(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws)), Bodies.words_len(rest), up1))
  +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.words(ws, ls))), Bodies.words_len(rest)),
    Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest))), hbound, hfit)
  labels.of.join(ws, rest, ls, ext1, hw1, le1, hbound, go(hfit1)(hok1))

# LAW: Labels.of preserves LabelsOk, extends the trie, and registers every label in bs
def labels.of(bs: List<&2, Cd.Body>, +ls: Lk.Labels,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), Bodies.words_len(bs))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> BodiesRes(bs, ls, Lk.Labels.of(bs, ls)):
  match bs:
    case Nil{}:
      (hok,
       (ext.refl(Lk.Labels.trie(ls)),
        (Unit{},
         (K.le.refl(U32.to_nat(Labels.n(ls))), K.le.add(U32.to_nat(Labels.n(ls)), 0n)))))
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      +hfit0 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws)),
        Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest))),
        K.le.mono(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws), Nat.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest)),
          K.le.add(List.length(&2, Cd.Word32, ws), Bodies.words_len(rest))), hfit)
      labels.of.step(ws, rest, ls, hfit, labels.words(ws, ls, hfit0, hok),
        +hfit1 => +hok1 => labels.of(rest, Lk.Labels.words(ws, ls), hfit1, hok1))

# Converting Has + Labels.fit into Re.Label
# -----------------------------------------

def labels.fit.lt(ls: Lk.Labels, h: {Lk.Labels.fit(ls) == True{} : Bool}) -> {U32.is_lt(Labels.n(ls), 16777216) == True{} : Bool}:
  match ls h:
    case Lk.Labels{_, _} hf:
      hf

def label.of.range(+ps: Nm.Trie<U32>, +ls: Lk.Labels, +k: Re.Bs(), +x: U32,
  hfit: {Lk.Labels.fit(ls) == True{} : Bool}, hx: {Nm.Trie.get(U32, k, Lk.Labels.trie(ls)) == Some{x} : Maybe<&2, U32>},
  r: K.P2({U32.is_lt(63, x) == True{} : Bool}, {U32.is_lt(x, Labels.n(ls)) == True{} : Bool})) ->
  Re.Label(Re.Nums{ps, Lk.Labels.trie(ls)}, k):
  (h63, hlt) = r
  (x, (hx, (h63, u32.lt.trans(x, Labels.n(ls), 16777216, hlt, labels.fit.lt(ls, hfit)))))

def label.of(+ps: Nm.Trie<U32>, +ls: Lk.Labels, +k: Re.Bs(),
  hfit: {Lk.Labels.fit(ls) == True{} : Bool}, +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), hh: Has(Lk.Labels.trie(ls), k)) ->
  Re.Label(Re.Nums{ps, Lk.Labels.trie(ls)}, k):
  (+x, +hx) = hh
  label.of.range(ps, ls, k, x, hfit, hx, range.get(Lk.Labels.trie(ls), Labels.n(ls), k, x, hr, hx))

def words.labels.of(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +hfit: {Lk.Labels.fit(ls) == True{} : Bool}, +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), h: WordsHas(ws, Lk.Labels.trie(ls))) ->
  WordsLabels(ws, Re.Nums{ps, Lk.Labels.trie(ls)}):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.label{+k}, +rest} Tuple{hk, more}:
      (label.of(ps, ls, k, hfit, hr, hk), words.labels.of(rest, ps, ls, hfit, hr, more))
    case Con{Cd.Word32.high{+k, _}, +rest} Tuple{hk, more}:
      (label.of(ps, ls, k, hfit, hr, hk), words.labels.of(rest, ps, ls, hfit, hr, more))
    case Con{Cd.Word32.k{_}, +rest} more:
      words.labels.of(rest, ps, ls, hfit, hr, more)
    case Con{Cd.Word32.fn{_}, +rest} more:
      words.labels.of(rest, ps, ls, hfit, hr, more)

def bodies.labels.of(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +hfit: {Lk.Labels.fit(ls) == True{} : Bool}, +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), h: BodiesHas(bs, Lk.Labels.trie(ls))) ->
  BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(ls)}):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{hw, more}:
      (words.labels.of(ws, ps, ls, hfit, hr, hw), bodies.labels.of(rest, ps, ls, hfit, hr, more))

def labels.with.fit.of(+ls: Lk.Labels, +k: Re.Bs(), +ps: Nm.Trie<U32>,
  +hres: {Lk.Labels.fit(Lk.Labels.with(ls, k)) == True{} : Bool},
  r: WithRes(ls, Lk.Labels.with(ls, k), k)) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.with(ls, k)), Labels.n(Lk.Labels.with(ls, k))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.with(ls, k))),
      Re.Label(Re.Nums{ps, Lk.Labels.trie(Lk.Labels.with(ls, k))}, k))):
  ((+hr, (hu, hb)), (ext, (hk, _))) = r
  ((hr, (hu, hb)), (ext, label.of(ps, Lk.Labels.with(ls, k), k, hres, hr, hk)))

# LAW: when Labels.fit holds after Labels.with, k satisfies Re.Label
def labels.with.fit(+ls: Lk.Labels, +k: Re.Bs(), +ps: Nm.Trie<U32>,
  +hfit: {N.fits(32n, 1n+U32.to_nat(Labels.n(ls))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls)),
  +hres: {Lk.Labels.fit(Lk.Labels.with(ls, k)) == True{} : Bool}) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.with(ls, k)), Labels.n(Lk.Labels.with(ls, k))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.with(ls, k))),
      Re.Label(Re.Nums{ps, Lk.Labels.trie(Lk.Labels.with(ls, k))}, k))):
  labels.with.fit.of(ls, k, ps, hres, labels.with(ls, k, hfit, hok))

def labels.words.fit.of(+ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +ps: Nm.Trie<U32>,
  +hres: {Lk.Labels.fit(Lk.Labels.words(ws, ls)) == True{} : Bool},
  r: WordsRes(ws, ls, Lk.Labels.words(ws, ls))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(ws, ls)), Labels.n(Lk.Labels.words(ws, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(ws, ls))),
      WordsLabels(ws, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.words(ws, ls))}))):
  ((+hr, (hu, hb)), (ext, (hw, _))) = r
  ((hr, (hu, hb)), (ext, words.labels.of(ws, ps, Lk.Labels.words(ws, ls), hres, hr, hw)))

# LAW: when Labels.fit holds after Labels.words, every label in ws satisfies Re.Label
def labels.words.fit(+ws: List<&2, Cd.Word32>, +ls: Lk.Labels, +ps: Nm.Trie<U32>,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), List.length(&2, Cd.Word32, ws))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls)),
  +hres: {Lk.Labels.fit(Lk.Labels.words(ws, ls)) == True{} : Bool}) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(ws, ls)), Labels.n(Lk.Labels.words(ws, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(ws, ls))),
      WordsLabels(ws, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.words(ws, ls))}))):
  labels.words.fit.of(ws, ls, ps, hres, labels.words(ws, ls, hfit, hok))

def labels.of.fit.of(+bs: List<&2, Cd.Body>, +ls: Lk.Labels, +ps: Nm.Trie<U32>,
  +hres: {Lk.Labels.fit(Lk.Labels.of(bs, ls)) == True{} : Bool},
  r: BodiesRes(bs, ls, Lk.Labels.of(bs, ls))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(bs, ls)), Labels.n(Lk.Labels.of(bs, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.of(bs, ls))),
      BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(bs, ls))}))):
  ((+hr, (hu, hb)), (ext, (hbh, _))) = r
  ((hr, (hu, hb)), (ext, bodies.labels.of(bs, ps, Lk.Labels.of(bs, ls), hres, hr, hbh)))

# LAW: when Labels.fit holds after Labels.of, every label in bs satisfies Re.Label
def labels.of.fit(+bs: List<&2, Cd.Body>, +ls: Lk.Labels, +ps: Nm.Trie<U32>,
  +hfit: {N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), Bodies.words_len(bs))) == True{} : Bool},
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls)),
  +hres: {Lk.Labels.fit(Lk.Labels.of(bs, ls)) == True{} : Bool}) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(bs, ls)), Labels.n(Lk.Labels.of(bs, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.of(bs, ls))),
      BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(bs, ls))}))):
  labels.of.fit.of(bs, ls, ps, hres, labels.of(bs, ls, hfit, hok))

def labels.program.of(+bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>,
  r: K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new())), Labels.n(Lk.Labels.of(bs, Lk.Labels.new()))),
    K.P2(Extends(Lk.Labels.trie(Lk.Labels.new()), Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new()))),
      BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new()))})))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new())), Labels.n(Lk.Labels.of(bs, Lk.Labels.new()))),
    BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new()))})):
  (hok, (_, hbl)) = r
  (hok, hbl)

# LAW: Labels.of starting from Labels.new()
def labels.program(+bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>,
  +hfit: {N.fits(32n, Nat.add(66n, Bodies.words_len(bs))) == True{} : Bool},
  +hres: {Lk.Labels.fit(Lk.Labels.of(bs, Lk.Labels.new())) == True{} : Bool}) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new())), Labels.n(Lk.Labels.of(bs, Lk.Labels.new()))),
    BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Lk.Labels.of(bs, Lk.Labels.new()))})):
  +en = labels.new.n()
  +hfit0 : {N.fits(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.new())), Bodies.words_len(bs))) == True{} : Bool} =
    (%Equal.sym(U32, Labels.n(Lk.Labels.new()), 66, en) : {N.fits(32n, Nat.add(U32.to_nat(_), Bodies.words_len(bs))) == True{} : Bool}; hfit)
  +hok0 : LabelsOk(Lk.Labels.trie(Lk.Labels.new()), Labels.n(Lk.Labels.new())) =
    (%Equal.sym(U32, Labels.n(Lk.Labels.new()), 66, en) : LabelsOk(Lk.Labels.trie(Lk.Labels.new()), _); labels.new())
  labels.program.of(bs, ps, labels.of.fit(bs, Lk.Labels.new(), ps, hfit0, hok0, hres))

# Fn.key injectivity
# ------------------

def Fn.valid(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, u}:
      N.fits(24n, u)
    case Nt.Fn.rt{u}:
      N.fits(24n, u)

def Bs.head(xs: Re.Bs(), d: Word(8n)) -> Word(8n):
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def Bs.tail(xs: Re.Bs()) -> Re.Bs():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def bs.con.hd(+x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {x == y : Word(8n)}:
  Equal.cong(Re.Bs(), Word(8n), l => Bs.head(l, x), Con{x, xs}, Con{y, ys}, h)

def bs.con.tl(-x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {xs == ys : Re.Bs()}:
  Equal.cong(Re.Bs(), Re.Bs(), l => Bs.tail(l), Con{x, xs}, Con{y, ys}, h)

def CatB(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) -> Word(32n):
  W.cat(8n, 24n, b0, W.cat(8n, 16n, b1, W.cat(8n, 8n, b2, b3)))

def byte0.cat(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32{CatB(b0, b1, b2, b3)}) == b0 : Word(8n)}:
  W.low.cat(8n, 24n, b0, W.cat(8n, 16n, b1, W.cat(8n, 8n, b2, b3)))

def byte1.cat(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32.shrn(U32{CatB(b0, b1, b2, b3)}, 8n)) == b1 : Word(8n)}:
  match b0 b1 b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def byte2.cat(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) ->
  {Sd.Byte.from_u32(U32.shrn(U32{CatB(b0, b1, b2, b3)}, 16n)) == b2 : Word(8n)}:
  match b0 b1 b2 b3:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def catb.eta(w: Word(24n)) -> {W.cat(24n, 8n, w, Word.zero(8n)) == CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def u24.catb(+u: Nat, +h: {N.fits(24n, u) == True{} : Bool}) ->
  {U32.from_nat(u) == U32{CatB(Sd.Word.low(8n, 16n, N.from(24n, u)), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Word.zero(8n))} : U32}:
  +w = N.from(24n, u)
  Equal.trans(U32, U32.from_nat(u), U32{N.from(32n, u)}, U32{CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n))},
    N.u32.from(u),
    Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, u), CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)),
      Equal.trans(Word(32n), N.from(32n, u), W.cat(24n, 8n, w, Word.zero(8n)),
        CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)),
        Equal.trans(Word(32n), N.from(32n, u), Sd.Word.pad(24n, 8n, w), W.cat(24n, 8n, w, Word.zero(8n)),
          Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, w), N.from(32n, u), N.pad(u, 24n, 8n, h)),
          W.pad.cat(24n, 8n, w)),
        catb.eta(w))))

def u24.bytes.inj(+u1: Nat, +u2: Nat,
  +h1: {N.fits(24n, u1) == True{} : Bool}, +h2: {N.fits(24n, u2) == True{} : Bool},
  eb0: {Sd.Byte.from_u32(U32.from_nat(u1)) == Sd.Byte.from_u32(U32.from_nat(u2)) : Word(8n)},
  eb1: {Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)) == Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)) : Word(8n)},
  eb2: {Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)) == Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)) : Word(8n)}) ->
  {u1 == u2 : Nat}:
  +w1 = N.from(24n, u1)
  +w2 = N.from(24n, u2)
  +a0 = Sd.Word.low(8n, 16n, w1)
  +a1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w1))
  +a2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w1))
  +c0 = Sd.Word.low(8n, 16n, w2)
  +c1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w2))
  +c2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w2))
  +e1 = u24.catb(u1, h1)
  +e2 = u24.catb(u2, h2)
  +e0 : {a0 == c0 : Word(8n)} =
    Equal.trans(Word(8n), a0, Sd.Byte.from_u32(U32.from_nat(u1)), c0,
      Equal.trans(Word(8n), a0, Sd.Byte.from_u32(U32{CatB(a0, a1, a2, Word.zero(8n))}), Sd.Byte.from_u32(U32.from_nat(u1)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32{CatB(a0, a1, a2, Word.zero(8n))}), a0, byte0.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(x), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)), c0,
        eb0,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.from_nat(u2)), Sd.Byte.from_u32(U32{CatB(c0, c1, c2, Word.zero(8n))}), c0,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(x), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte0.cat(c0, c1, c2, Word.zero(8n)))))
  +em1 : {a1 == c1 : Word(8n)} =
    Equal.trans(Word(8n), a1, Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), c1,
      Equal.trans(Word(8n), a1, Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 8n)), a1, byte1.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 8n)), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), c1,
        eb1,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Sd.Byte.from_u32(U32.shrn(U32{CatB(c0, c1, c2, Word.zero(8n))}, 8n)), c1,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 8n)), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte1.cat(c0, c1, c2, Word.zero(8n)))))
  +em2 : {a2 == c2 : Word(8n)} =
    Equal.trans(Word(8n), a2, Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), c2,
      Equal.trans(Word(8n), a2, Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(U32{CatB(a0, a1, a2, Word.zero(8n))}, 16n)), a2, byte2.cat(a0, a1, a2, Word.zero(8n))),
        Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 16n)), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, e1))),
      Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), c2,
        eb2,
        Equal.trans(Word(8n), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), Sd.Byte.from_u32(U32.shrn(U32{CatB(c0, c1, c2, Word.zero(8n))}, 16n)), c2,
          Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 16n)), U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2),
          byte2.cat(c0, c1, c2, Word.zero(8n)))))
  +ecat : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(c0, c1, c2, Word.zero(8n))} : U32} =
    (%e0 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(_, c1, c2, Word.zero(8n))} : U32};
     %em1 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(a0, _, c2, Word.zero(8n))} : U32};
     %em2 : {U32{CatB(a0, a1, a2, Word.zero(8n))} == U32{CatB(a0, a1, _, Word.zero(8n))} : U32};
     {==})
  +eu : {U32.from_nat(u1) == U32.from_nat(u2) : U32} =
    Equal.trans(U32, U32.from_nat(u1), U32{CatB(a0, a1, a2, Word.zero(8n))}, U32.from_nat(u2),
      e1, Equal.trans(U32, U32{CatB(a0, a1, a2, Word.zero(8n))}, U32{CatB(c0, c1, c2, Word.zero(8n))}, U32.from_nat(u2),
        ecat, Equal.sym(U32, U32.from_nat(u2), U32{CatB(c0, c1, c2, Word.zero(8n))}, e2)))
  Equal.trans(Nat, u1, U32.to_nat(U32.from_nat(u1)), u2,
    Equal.sym(Nat, U32.to_nat(U32.from_nat(u1)), u1, U321.to.from(u1, N.fits.more(24n, 8n, u1, h1))),
    Equal.trans(Nat, U32.to_nat(U32.from_nat(u1)), U32.to_nat(U32.from_nat(u2)), u2,
      Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(u1), U32.from_nat(u2), eu),
      U321.to.from(u2, N.fits.more(24n, 8n, u2, h2))))

def key.of.inj(+s1: U32, +s2: U32, +u1: Nat, +u2: Nat, +k1: Re.Bs(), +k2: Re.Bs(),
  +h1: {N.fits(24n, u1) == True{} : Bool}, +h2: {N.fits(24n, u2) == True{} : Bool},
  +heq: {Lk.Key.of(s1, U32.from_nat(u1), k1) == Lk.Key.of(s2, U32.from_nat(u2), k2) : Re.Bs()}) ->
  K.P2({Sd.Byte.from_u32(s1) == Sd.Byte.from_u32(s2) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()})):
  +es = bs.con.hd(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{Sd.Byte.from_u32(U32.from_nat(u1)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}}},
    Con{Sd.Byte.from_u32(U32.from_nat(u2)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}}, heq)
  +t1 = bs.con.tl(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{Sd.Byte.from_u32(U32.from_nat(u1)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}}},
    Con{Sd.Byte.from_u32(U32.from_nat(u2)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}}, heq)
  +eb0 = bs.con.hd(Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}, t1)
  +t2 = bs.con.tl(Sd.Byte.from_u32(U32.from_nat(u1)), Sd.Byte.from_u32(U32.from_nat(u2)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1}},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)), Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}}, t1)
  +eb1 = bs.con.hd(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}, t2)
  +t3 = bs.con.tl(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 8n)),
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), k1},
    Con{Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k2}, t2)
  +eb2 = bs.con.hd(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k1, k2, t3)
  +ek = bs.con.tl(Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n)), Sd.Byte.from_u32(U32.shrn(U32.from_nat(u2), 16n)), k1, k2, t3)
  (es, (u24.bytes.inj(u1, u2, h1, h2, eb0, eb1, eb2), ek))

def side.byte.inj(s1: Nt.Side, s2: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}) -> {s1 == s2 : Nt.Side}:
  match s1 s2 h:
    case Nt.Side.call{} Nt.Side.call{} _:
      {==}
    case Nt.Side.value{} Nt.Side.value{} _:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} Nt.Side.value{} e:
      K.ft({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), e))
    case Nt.Side.call{} Nt.Side.tree{} e:
      K.ft({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(2), e))
    case Nt.Side.value{} Nt.Side.call{} e:
      K.ft({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0), e))
    case Nt.Side.value{} Nt.Side.tree{} e:
      K.ft({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(2), e))
    case Nt.Side.tree{} Nt.Side.call{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(0), e))
    case Nt.Side.tree{} Nt.Side.value{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(1), e))

def side.not.rt(-G: Type, s: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s)) == Sd.Byte.from_u32(3) : Word(8n)}) -> G:
  match s h:
    case Nt.Side.call{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(3), e))
    case Nt.Side.value{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(3), e))
    case Nt.Side.tree{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(3), e))

def fn.key.inj.def(+s1: Nt.Side, +s2: Nt.Side, +k1: Re.Bs(), +k2: Re.Bs(), +u1: Nat, +u2: Nat,
  r: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()}))) ->
  {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}:
  (es, (eu, ek)) = r
  %side.byte.inj(s1, s2, es) : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{_, k2, u2} : Nt.Fn}
  %ek : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, _, u2} : Nt.Fn}
  %eu : {Nt.Fn.def{s1, k1, u1} == Nt.Fn.def{s1, k1, _} : Nt.Fn}
  {==}

def fn.key.inj.rt(+u1: Nat, +u2: Nat,
  r: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == Nil{} : Re.Bs()}))) ->
  {Nt.Fn.rt{u1} == Nt.Fn.rt{u2} : Nt.Fn}:
  (_, (eu, _)) = r
  Equal.cong(Nat, Nt.Fn, u => Nt.Fn.rt{u}, u1, u2, eu)

def fn.key.inj.def_rt(-G: Type, +s1: Nt.Side, +u1: Nat, +u2: Nat, +k1: Re.Bs(),
  r: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == Nil{} : Re.Bs()}))) -> G:
  (es, _) = r
  side.not.rt(G, s1, es)

def fn.key.inj.rt_def(-G: Type, +s2: Nt.Side, +u1: Nat, +u2: Nat, +k2: Re.Bs(),
  r: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == k2 : Re.Bs()}))) -> G:
  (es, _) = r
  side.not.rt(G, s2, Equal.sym(Word(8n), Sd.Byte.from_u32(3), Sd.Byte.from_u32(Lk.Side.byte(s2)), es))

# LAW: Fn.key is injective on valid functions (whose index fits in 24 bits)
def fn.key.inj(f1: Nt.Fn, f2: Nt.Fn,
  +h1: {Fn.valid(f1) == True{} : Bool}, +h2: {Fn.valid(f2) == True{} : Bool},
  heq: {Lk.Fn.key(f1) == Lk.Fn.key(f2) : Re.Bs()}) -> {f1 == f2 : Nt.Fn}:
  match f1 f2 h1 h2 heq:
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      fn.key.inj.def(s1, s2, k1, k2, u1, u2, key.of.inj(Lk.Side.byte(s1), Lk.Side.byte(s2), u1, u2, k1, k2, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      fn.key.inj.rt(u1, u2, key.of.inj(3, 3, u1, u2, Nil{}, Nil{}, hf1, hf2, e))
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      fn.key.inj.def_rt({Nt.Fn.def{s1, k1, u1} == Nt.Fn.rt{u2} : Nt.Fn}, s1, u1, u2, k1, key.of.inj(Lk.Side.byte(s1), 3, u1, u2, k1, Nil{}, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      fn.key.inj.rt_def({Nt.Fn.rt{u1} == Nt.Fn.def{s2, k2, u2} : Nt.Fn}, s2, u1, u2, k2, key.of.inj(3, Lk.Side.byte(s2), u1, u2, Nil{}, k2, hf1, hf2, e))

def fn.key.ne(+f1: Nt.Fn, +f2: Nt.Fn,
  +h1: {Fn.valid(f1) == True{} : Bool}, +h2: {Fn.valid(f2) == True{} : Bool},
  hne: {f1 != f2 : Nt.Fn}) -> {Sd.Name.is_eq(Lk.Fn.key(f1), Lk.Fn.key(f2)) == False{} : Bool}:
  Nmp.name.ne(Lk.Fn.key(f1), Lk.Fn.key(f2), ek => hne(fn.key.inj(f1, f2, h1, h2, ek)))

# Places.of
# ---------

# key k does not occur as any body's Fn.key in bs
def KeyAbsent(bs: List<&2, Cd.Body>, +k: Re.Bs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2({Sd.Name.is_eq(k, Lk.Fn.key(f)) == False{} : Bool}, KeyAbsent(rest, k))

# all bodies in bs have pairwise distinct Fn.keys
def DistinctKeys(bs: List<&2, Cd.Body>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2(KeyAbsent(rest, Lk.Fn.key(f)), DistinctKeys(rest))

# every body in bs has Place.at at its running offset from at
def PlacesAt(bs: List<&2, Cd.Body>, +at: U32, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, len, _}, rest}:
      K.P2(Re.Place.at(n, f, at), PlacesAt(rest, U32.add(at, len), n))

# Places.of leaves keys absent from bs untouched
def places.absent(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +k: Re.Bs(), ha: KeyAbsent(bs, k)) ->
  {Nm.Trie.get(U32, k, Lk.Places.of(bs, at, t)) == Nm.Trie.get(U32, k, t) : Maybe<&2, U32>}:
  match bs ha:
    case Nil{} _:
      {==}
    case Con{Cd.Body{+f, _, +len, _}, +rest} Tuple{+hne, hrest}:
      Equal.trans(Maybe<&2, U32>,
        Nm.Trie.get(U32, k, Lk.Places.of(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))),
        Nm.Trie.get(U32, k, Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)),
        Nm.Trie.get(U32, k, t),
        places.absent(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), k, hrest),
        Nmp.get.other(U32, k, Lk.Fn.key(f), Some{at}, t, hne))

# LAW: Places.of assigns every distinct-key body its exact running offset
def places.of(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +ls: Nm.Trie<U32>, hd: DistinctKeys(bs)) ->
  PlacesAt(bs, at, Re.Nums{Lk.Places.of(bs, at, t), ls}):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, +len, _}, +rest} Tuple{habs, hd_r}:
      +t1 = Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)
      +hp : {Nm.Trie.get(U32, Lk.Fn.key(f), Lk.Places.of(rest, U32.add(at, len), t1)) == Some{at} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>,
          Nm.Trie.get(U32, Lk.Fn.key(f), Lk.Places.of(rest, U32.add(at, len), t1)),
          Nm.Trie.get(U32, Lk.Fn.key(f), t1), Some{at},
          places.absent(rest, U32.add(at, len), t1, Lk.Fn.key(f), habs),
          Nmp.get.same(U32, Lk.Fn.key(f), Some{at}, t))
      (hp, places.of(rest, U32.add(at, len), t1, ls, hd_r))

# Bodies.lack == False -> Re.Place for every Word32.fn
# ----------------------------------------------------

def WordsPlaces(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Cd.Word32.fn{f}, rest}:
      K.P2(Re.Place(n, f), WordsPlaces(rest, n))
    case Con{_, rest}:
      WordsPlaces(rest, n)

def BodiesPlaces(bs: List<&2, Cd.Body>, +n: Re.Nums) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{_, _, _, ws}, rest}:
      K.P2(WordsPlaces(ws, n), BodiesPlaces(rest, n))

def is_none.some(m: Maybe<&2, U32>, h: {Maybe.is_none(&2, U32, m) == False{} : Bool}) ->
  Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>:
  match m h:
    case None{} hf:
      K.ft(Sigma<&2, &2, U32, x => {None{} == Some{x} : Maybe<&2, U32>}>, hf)
    case Some{x} _:
      (x, {==})

# LAW: Words.lack == False implies every Word32.fn in ws has a Re.Place
def words.lack(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>,
  +h: {Lk.Words.lack(ws, ps) == False{} : Bool}) -> WordsPlaces(ws, Re.Nums{ps, ls}):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Word32.fn{+f}, +rest} hl:
      +h1 = or.f.l(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), ps)), Lk.Words.lack(rest, ps), hl)
      +h2 = or.f.r(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), ps)), Lk.Words.lack(rest, ps), hl)
      (is_none.some(Nm.Trie.get(U32, Lk.Fn.key(f), ps), h1), words.lack(rest, ps, ls, h2))
    case Con{Cd.Word32.k{_}, +rest} hl:
      words.lack(rest, ps, ls, hl)
    case Con{Cd.Word32.label{_}, +rest} hl:
      words.lack(rest, ps, ls, hl)
    case Con{Cd.Word32.high{_, _}, +rest} hl:
      words.lack(rest, ps, ls, hl)

# LAW: Bodies.lack == False implies every Word32.fn in bs has a Re.Place
def bodies.lack(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>,
  +h: {Lk.Bodies.lack(bs, ps) == False{} : Bool}) -> BodiesPlaces(bs, Re.Nums{ps, ls}):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} hl:
      +h1 = or.f.l(Lk.Words.lack(ws, ps), Lk.Bodies.lack(rest, ps), hl)
      +h2 = or.f.r(Lk.Words.lack(ws, ps), Lk.Bodies.lack(rest, ps), hl)
      (words.lack(ws, ps, ls, h1), bodies.lack(rest, ps, ls, h2))
