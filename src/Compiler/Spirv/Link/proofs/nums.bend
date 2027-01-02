import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Nmp
import ../../../Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Label numbering and function places
# ===================================
#
# Labels.of assigns each label a unique U32 in [64, n) while keeping False -> 64 and True -> 65.
# Range, Inj, LabelsOk, and Extends are all Data so downstream proofs can reuse them freely.
# Fn.key is injective on functions whose index fits in 24 bits, Places.of places every distinct-key
# body at its running offset, and Bodies.lack == False ensures every Word32.fn resolves to a Place.

# U32 order, equality, and increment helpers
# ------------------------------------------

def find.of2(lo: Nm.Trie<U32>, b: U32, h: U32, k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  Nm.Trie.find(U32, lo, U32.shr(b), h, k)

def words.with(rest: List<&2, Cd.Word32>, ls: Lk.Labels, k: List<&2, Word(8n)>) -> Lk.Labels:
  Lk.Labels.words(rest, Lk.Labels.with(ls, k))

def from_u32.of3(u1: Nat) -> Word(8n):
  Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 8n))

def from_u32.of2(u1: Nat) -> Word(8n):
  Sd.Byte.from_u32(U32.shrn(U32.from_nat(u1), 16n))

def put.of2(lo: Nm.Trie<U32>, b: U32, h: U32, k: List<&2, Word(8n)>, n: U32) -> Nm.Trie<U32>:
  Nm.Trie.put(U32, lo, U32.shr(b), h, k, Some{n})

def nat.lt.u32(+a: U32, +b: U32, h: K.Yes(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)))) -> K.Yes(U32.is_lt(a, b)):
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Na.lt.to(a, b)) : K.Yes(_)
  h

def u32.inc.nat(+n: U32, +h: K.Yes(N.fits(32n, 1n+U32.to_nat(n)))) -> {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat}:
  %U321.back(n) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(n) : Nat}
  U321.to.from(1n+U32.to_nat(n), h)

def u32.ne.sym(+x: U32, +y: U32, h: K.No(U32.is_eq(x, y))) -> K.No(U32.is_eq(y, x)):
  {\{False: _ => {==}; \{True: et => K.ft(K.No(True{}), (%Q.eq.same(x) : {_ == False{} : Bool}; (%Q.eq.of(y, x, et) : K.No(U32.is_eq(x, _)); h))); \{}}} : @b2: Bool -> @e2: {U32.is_eq(y, x) == b2 : Bool} -> K.No(b2)}(U32.is_eq(y, x), {==})

# Structural Data predicates on Nm.Trie<U32>
# ------------------------------------------

def Labels.n(ls: Lk.Labels) -> U32:
  match ls:
    case Lk.Labels{_, n}:
      n

def add.of4(ls: Lk.Labels, rest: List<&2, Cd.Word32>) -> Nat:
  Nat.add(U32.to_nat(Labels.n(ls)), 1n+Te.length.of4(rest))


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

def eq_u32.get(k: List<&2, Word(8n)>, t1: Nm.Trie<U32>, x: U32) -> Bool:
  Maybe.eq_u32(Nm.Trie.get(U32, k, t1), x)


def Trie.sub(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>) -> Bool:
  match t:
    case Nm.Trie.empty{}:
      True{}
    case Nm.Trie.node{_, +k, v, lo, hi}:
      match v:
        case None{}:
          Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2)
        case Some{+x}:
          (Bool.not(eq_u32.get(k, t1, x)) || eq_u32.get(k, t2, x)) &&
            (Trie.sub(lo, t1, t2) && Trie.sub(hi, t1, t2))

# (a) Range: every (k, x) in t satisfies 63 < x < n
def Range(+t: Nm.Trie<U32>, +n: U32) -> Data:
  K.Yes(Trie.in_range(t, n))

# (b) Injectivity: distinct keys map to distinct numbers
def Inj(+t: Nm.Trie<U32>) -> Data:
  K.Yes(Trie.unique(t))

# (c) Booleans: False -> 64 and True -> 65
def Bools(+t: Nm.Trie<U32>) -> Data:
  K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), t) == Some{64} : Maybe<&2, U32>},
       {Nm.Trie.get(U32, Nt.Name.bool(True{}), t) == Some{65} : Maybe<&2, U32>})

# Full label-table invariant
def LabelsOk(+t: Nm.Trie<U32>, +n: U32) -> Data:
  K.P2(Range(t, n), K.P2(Inj(t), Bools(t)))

# Monotonicity: every entry in t1 keeps its number in t2
def Extends(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>) -> Data:
  K.Yes(Trie.sub(t1, t1, t2))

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
      Nat.add(Te.length.of4(ws), Bodies.words_len(rest))

# Soundness of Range, Inj, and Extends on Nm.Trie.get
# ---------------------------------------------------

def range.find.if(has: Bool, zero: Bool, v: Maybe<&2, U32>, +n: U32, +x: U32,
  +hv: K.Yes(Maybe.in_range(v, n)),
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  plo: {lo == Some{x} : Maybe<&2, U32>} -> K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))),
  phi: {hi == Some{x} : Maybe<&2, U32>} -> K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))),
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) ->
  K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))):
  match has zero hg:
    case True{} _ ev:
      match v hv ev:
        case None{} _ e0:
          K.none.some(U32, K.P2({U32.is_lt(63, x) == has : Bool}, {U32.is_lt(x, n) == has : Bool}), x, e0)
        case Some{+y} +hvy e0:
          +eyx = K.some.inj(U32, y, x, e0)
          %eyx : K.P2({U32.is_lt(63, _) == has : Bool}, {U32.is_lt(_, n) == has : Bool})
          (K.and.l(U32.is_lt(63, y), U32.is_lt(y, n), hvy), K.and.r(U32.is_lt(63, y), U32.is_lt(y, n), hvy))
    case False{} True{} el:
      plo(el)
    case False{} False{} eh:
      phi(eh)

def range.find(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32, +x: U32,
  +hr: Range(t, n), hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) ->
  K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))):
  match t hr hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))), x, e0)
    case Nm.Trie.node{+i, +l, +v, +lo, +hi} +hr0 hg0:
      -t2 = Trie.in_range(hi, n)
      +t1 = Trie.in_range(lo, n)
      +hv = K.and.l(Maybe.in_range(v, n), t1 && t2, hr0)
      +hsub = K.and.r(Maybe.in_range(v, n), t1 && t2, hr0)
      +hlo = K.and.l(t1, t2, hsub)
      +hhi = K.and.r(t1, t2, hsub)
      range.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), v, n, x, hv,
        find.of2(lo, b, h, k), find.of2(hi, b, h, k),
        e => range.find(lo, U32.shr(b), h, k, n, x, hlo, e),
        e => range.find(hi, U32.shr(b), h, k, n, x, hhi, e), hg0)

# LAW: Range implies every (k, x) in t satisfies 63 < x < n
def range.get(+t: Nm.Trie<U32>, +n: U32, +k: Re.Bs(), +x: U32,
  +hr: Range(t, n), hg: {Nm.Trie.get(U32, k, t) == Some{x} : Maybe<&2, U32>}) ->
  K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, n))):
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
  +hnv: K.Yes(Trie.no_val(t, x)), hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) -> Empty:
  match t hnv hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, Empty, x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hnv0 hg0:
      match v hnv0 hg0:
        case None{} +hn1 hg1:
          no_val.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), v, x,
            find.of2(lo, b, h, k), find.of2(hi, b, h, k),
            e => K.none.some(U32, Empty, x, e),
            e => no_val.find(lo, U32.shr(b), h, k, x, K.and.l(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1), e),
            e => no_val.find(hi, U32.shr(b), h, k, x, K.and.r(Trie.no_val(lo, x), Trie.no_val(hi, x), hn1), e), hg1)
        case Some{+y} +hn1 hg1:
          -t2 = Trie.no_val(hi, x)
          +t1 = Trie.no_val(lo, x)
          +hne = K.not.t(U32.is_eq(x, y), K.and.l(Bool.not(U32.is_eq(x, y)), t1 && t2, hn1))
          +hsub = K.and.r(Bool.not(U32.is_eq(x, y)), t1 && t2, hn1)
          no_val.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), v, x,
            find.of2(lo, b, h, k), find.of2(hi, b, h, k),
            e => K.ft(Empty, (%Q.eq.same(x) : {_ == False{} : Bool}; (%K.some.inj(U32, y, x, e) : K.No(U32.is_eq(x, _)); hne))),
            e => no_val.find(lo, U32.shr(b), h, k, x, K.and.l(t1, t2, hsub), e),
            e => no_val.find(hi, U32.shr(b), h, k, x, K.and.r(t1, t2, hsub), e), hg1)

def disjoint.find.if(has: Bool, zero: Bool, v: Maybe<&2, U32>, +b2: Nm.Trie<U32>, +x: U32,
  -lo: Maybe<&2, U32>, -hi: Maybe<&2, U32>,
  hv: {v == Some{x} : Maybe<&2, U32>} -> K.Yes(Trie.no_val(b2, x)),
  plo: {lo == Some{x} : Maybe<&2, U32>} -> K.Yes(Trie.no_val(b2, x)),
  phi: {hi == Some{x} : Maybe<&2, U32>} -> K.Yes(Trie.no_val(b2, x)),
  hg: {Nm.Find.if(U32, has, zero, v, u => lo, u => hi) == Some{x} : Maybe<&2, U32>}) ->
  K.Yes(Trie.no_val(b2, x)):
  match has zero hg:
    case True{} _ ev:
      hv(ev)
    case False{} True{} el:
      plo(el)
    case False{} False{} eh:
      phi(eh)

def disjoint.find(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +x: U32,
  +hd: K.Yes(Trie.disjoint(a, b2)), hg: {Nm.Trie.find(U32, a, bb, h, k) == Some{x} : Maybe<&2, U32>}) ->
  K.Yes(Trie.no_val(b2, x)):
  match a hd hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, K.Yes(Trie.no_val(b2, x)), x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hd0 hg0:
      match v hd0 hg0:
        case None{} +hd1 hg1:
          disjoint.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(bb), v, b2, x,
            find.of2(lo, bb, h, k), find.of2(hi, bb, h, k),
            e => K.none.some(U32, K.Yes(Trie.no_val(b2, x)), x, e),
            e => disjoint.find(lo, b2, U32.shr(bb), h, k, x, K.and.l(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), e),
            e => disjoint.find(hi, b2, U32.shr(bb), h, k, x, K.and.r(Trie.disjoint(lo, b2), Trie.disjoint(hi, b2), hd1), e), hg1)
        case Some{+y} +hd1 hg1:
          -t2 = Trie.disjoint(hi, b2)
          +t1 = Trie.disjoint(lo, b2)
          +hnv = K.and.l(Trie.no_val(b2, y), t1 && t2, hd1)
          +hsub = K.and.r(Trie.no_val(b2, y), t1 && t2, hd1)
          disjoint.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(bb), v, b2, x,
            find.of2(lo, bb, h, k), find.of2(hi, bb, h, k),
            e => (%K.some.inj(U32, y, x, e) : K.Yes(Trie.no_val(b2, _)); hnv),
            e => disjoint.find(lo, b2, U32.shr(bb), h, k, x, K.and.l(t1, t2, hsub), e),
            e => disjoint.find(hi, b2, U32.shr(bb), h, k, x, K.and.r(t1, t2, hsub), e), hg1)

def node.has.eq(+i: U32, +l: Re.Bs(), +h: U32, +k: Re.Bs(), eh: K.Yes(Nm.Node.has(i, l, h, k))) -> {l == k : Re.Bs()}:
  Nmp.name.eq(l, k, Nmp.same.t(U32.is_eq(i, h), l, k, eh))

def inj.find.node(has1: Bool, has2: Bool, z1: Bool, z2: Bool,
  +i: U32, +l: Re.Bs(), v: Maybe<&2, U32>, +lo: Nm.Trie<U32>, +hi: Nm.Trie<U32>,
  +b1: U32, +h1: U32, +j: Re.Bs(), +b2: U32, +h2: U32, +k: Re.Bs(), +x: U32,
  eh1: {Nm.Node.has(i, l, h1, j) == has1 : Bool}, eh2: {Nm.Node.has(i, l, h2, k) == has2 : Bool},
  +hd: K.Yes(Trie.disjoint(lo, hi)),
  hv_lo: {v == Some{x} : Maybe<&2, U32>} -> K.Yes(Trie.no_val(lo, x)),
  hv_hi: {v == Some{x} : Maybe<&2, U32>} -> K.Yes(Trie.no_val(hi, x)),
  plo: {find.of2(lo, b1, h1, j) == Some{x} : Maybe<&2, U32>} -> {find.of2(lo, b2, h2, k) == Some{x} : Maybe<&2, U32>} -> {j == k : Re.Bs()},
  phi: {find.of2(hi, b1, h1, j) == Some{x} : Maybe<&2, U32>} -> {find.of2(hi, b2, h2, k) == Some{x} : Maybe<&2, U32>} -> {j == k : Re.Bs()},
  hg1: {Nm.Find.if(U32, has1, z1, v, u => find.of2(lo, b1, h1, j), u => find.of2(hi, b1, h1, j)) == Some{x} : Maybe<&2, U32>},
  hg2: {Nm.Find.if(U32, has2, z2, v, u => find.of2(lo, b2, h2, k), u => find.of2(hi, b2, h2, k)) == Some{x} : Maybe<&2, U32>}) ->
  {j == k : Re.Bs()}:
  match has1 has2 z1 z2 eh1 eh2 hg1 hg2:
    case True{} True{} _ _ e1 e2 _ _:
      %node.has.eq(i, l, h1, j, e1) : {_ == k : Re.Bs()}
      node.has.eq(i, l, h2, k, e2)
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
            i, l, v, lo, hi, b1, h1, j, b2, h2, k, x, {==}, {==}, hd,
            e => K.none.some(U32, K.Yes(Trie.no_val(lo, x)), x, e),
            e => K.none.some(U32, K.Yes(Trie.no_val(hi, x)), x, e),
            e1 => e2 => inj.find(lo, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hlo, e1, e2),
            e1 => e2 => inj.find(hi, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hhi, e1, e2), g1, g2)
        case Some{+y} +hu1 g1 g2:
          +t4 = Trie.no_val(hi, y)
          -t3 = Trie.unique(hi)
          +t2 = Trie.unique(lo)
          +t1 = Trie.disjoint(lo, hi)
          +hnlo = K.and.l(Trie.no_val(lo, y), t4 && (t1 && (t2 && t3)), hu1)
          +hr1 = K.and.r(Trie.no_val(lo, y), t4 && (t1 && (t2 && t3)), hu1)
          +hnhi = K.and.l(t4, t1 && (t2 && t3), hr1)
          +hr2 = K.and.r(t4, t1 && (t2 && t3), hr1)
          +hd = K.and.l(t1, t2 && t3, hr2)
          +hsub = K.and.r(t1, t2 && t3, hr2)
          +hlo = K.and.l(t2, t3, hsub)
          +hhi = K.and.r(t2, t3, hsub)
          inj.find.node(Nm.Node.has(i, l, h1, j), Nm.Node.has(i, l, h2, k), Nm.Bit.is_zero(b1), Nm.Bit.is_zero(b2),
            i, l, v, lo, hi, b1, h1, j, b2, h2, k, x, {==}, {==}, hd,
            e => (%K.some.inj(U32, y, x, e) : K.Yes(Trie.no_val(lo, _)); hnlo),
            e => (%K.some.inj(U32, y, x, e) : K.Yes(Trie.no_val(hi, _)); hnhi),
            e1 => e2 => inj.find(lo, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hlo, e1, e2),
            e1 => e2 => inj.find(hi, U32.shr(b1), h1, j, U32.shr(b2), h2, k, x, hhi, e1, e2), g1, g2)

def maybe.eq_u32.some(m: Maybe<&2, U32>, +x: U32, h: K.Yes(Maybe.eq_u32(m, x))) -> {m == Some{x} : Maybe<&2, U32>}:
  match m h:
    case None{} hf:
      K.ff({m == Some{x} : Maybe<&2, U32>}, hf)
    case Some{+y} heq:
      %Q.eq.of(y, x, heq) : {Some{y} == Some{_} : Maybe<&2, U32>}
      {==}

def maybe.eq_u32.of(+m: Maybe<&2, U32>, +x: U32, h: {m == Some{x} : Maybe<&2, U32>}) -> K.Yes(Maybe.eq_u32(m, x)):
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, h) : K.Yes(Maybe.eq_u32(_, x))
  Q.eq.same(x)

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
  +hs: K.Yes(Trie.sub(t, t1, t2)), +hg1: {Nm.Trie.get(U32, k, t1) == Some{x} : Maybe<&2, U32>},
  hg: {Nm.Trie.find(U32, t, b, h, k) == Some{x} : Maybe<&2, U32>}) ->
  {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}:
  match t hs hg:
    case Nm.Trie.empty{} _ e0:
      K.none.some(U32, {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}, x, e0)
    case Nm.Trie.node{+i, +l, v, +lo, +hi} +hs0 hg0:
      match v hs0 hg0:
        case None{} +hs1 g0:
          ext.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, v, t1, t2, h, k, x, {==},
            find.of2(lo, b, h, k), find.of2(hi, b, h, k),
            _ => e => K.none.some(U32, {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}, x, e),
            e => ext.find(lo, t1, t2, U32.shr(b), h, k, x, K.and.l(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), hg1, e),
            e => ext.find(hi, t1, t2, U32.shr(b), h, k, x, K.and.r(Trie.sub(lo, t1, t2), Trie.sub(hi, t1, t2), hs1), hg1, e), g0)
        case Some{+y} +hs1 g0:
          -t4 = Trie.sub(hi, t1, t2)
          +t3 = Trie.sub(lo, t1, t2)
          +himp = K.and.l(Bool.not(eq_u32.get(l, t1, y)) || eq_u32.get(l, t2, y),
            t3 && t4, hs1)
          +hsub = K.and.r(Bool.not(eq_u32.get(l, t1, y)) || eq_u32.get(l, t2, y),
            t3 && t4, hs1)
          ext.find.if(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, v, t1, t2, h, k, x, {==},
            find.of2(lo, b, h, k), find.of2(hi, b, h, k),
            +elk => ev =>
              +eyx = K.some.inj(U32, y, x, ev)
              +hg1_l : {Nm.Trie.get(U32, l, t1) == v : Maybe<&2, U32>} =
                (%Equal.sym(Re.Bs(), l, k, elk) : {Nm.Trie.get(U32, _, t1) == v : Maybe<&2, U32>};
                 %Equal.sym(U32, y, x, eyx) : {Nm.Trie.get(U32, k, t1) == Some{_} : Maybe<&2, U32>}; hg1)
              +hg2_l : {Nm.Trie.get(U32, l, t2) == v : Maybe<&2, U32>} =
                maybe.eq_u32.some(Nm.Trie.get(U32, l, t2), y,
                  K.or_no(eq_u32.get(l, t1, y), eq_u32.get(l, t2, y), himp, maybe.eq_u32.of(Nm.Trie.get(U32, l, t1), y, hg1_l)))
              (%elk : {Nm.Trie.get(U32, _, t2) == Some{x} : Maybe<&2, U32>};
               %eyx : {Nm.Trie.get(U32, l, t2) == Some{_} : Maybe<&2, U32>}; hg2_l),
            e => ext.find(lo, t1, t2, U32.shr(b), h, k, x, K.and.l(t3, t4, hsub), hg1, e),
            e => ext.find(hi, t1, t2, U32.shr(b), h, k, x, K.and.r(t3, t4, hsub), hg1, e), g0)

# LAW: Extends preserves every existing key-value entry
def ext.get(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +k: Re.Bs(), +x: U32,
  +hext: Extends(t1, t2), +hg: {Nm.Trie.get(U32, k, t1) == Some{x} : Maybe<&2, U32>}) ->
  {Nm.Trie.get(U32, k, t2) == Some{x} : Maybe<&2, U32>}:
  ext.find(t1, t1, t2, Nm.Name.hash(k), Nm.Name.hash(k), k, x, hext, hg,
    Nmp.to.find(U32, m => {m == Some{x} : Maybe<&2, U32>}, k, t1, hg))

def sub.refl(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>) -> K.Yes(Trie.sub(t, t1, t1)):
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, v, +lo, +hi}:
      match v:
        case None{}:
          K.and.i(Trie.sub(lo, t1, t1), Trie.sub(hi, t1, t1), sub.refl(lo, t1), sub.refl(hi, t1))
        case Some{+x}:
          K.and.i(Bool.not(eq_u32.get(k, t1, x)) || eq_u32.get(k, t1, x),
            Trie.sub(lo, t1, t1) && Trie.sub(hi, t1, t1),
            By.bool(eq_u32.get(k, t1, x), a => K.Yes(Bool.or(Bool.not(a), a)), {==}, {==}),
            K.and.i(Trie.sub(lo, t1, t1), Trie.sub(hi, t1, t1), sub.refl(lo, t1), sub.refl(hi, t1)))

def ext.refl(+t: Nm.Trie<U32>) -> Extends(t, t):
  sub.refl(t, t)

def sub.trans(t: Nm.Trie<U32>, +t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +t3: Nm.Trie<U32>,
  +hs: K.Yes(Trie.sub(t, t1, t2)), +e23: Extends(t2, t3)) -> K.Yes(Trie.sub(t, t1, t3)):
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
          -t7 = eq_u32.get(k, t3, x)
          -t6 = Trie.sub(hi, t1, t2)
          +t5 = Trie.sub(lo, t1, t2)
          +t4 = eq_u32.get(k, t1, x)
          +h1 = K.and.l(Bool.not(t4) || eq_u32.get(k, t2, x),
            t5 && t6, hs1)
          +hsub = K.and.r(Bool.not(t4) || eq_u32.get(k, t2, x),
            t5 && t6, hs1)
          K.and.i(Bool.not(t4) || t7,
            Trie.sub(lo, t1, t3) && Trie.sub(hi, t1, t3),
            {\{False: ef => (%Equal.sym(Bool, t4, False{}, ef) : K.Yes(Bool.or(Bool.not(_), t7)); {==}); \{True: et => (+h2 = maybe.eq_u32.some(Nm.Trie.get(U32, k, t2), x, K.or_no(t4, eq_u32.get(k, t2, x), h1, et)); +h3 = ext.get(t2, t3, k, x, e23, h2); Bo.or.r(Bool.not(t4), t7, maybe.eq_u32.of(Nm.Trie.get(U32, k, t3), x, h3))); \{}}} : @b2: Bool -> @eb2: {t4 == b2 : Bool} -> K.Yes(Bool.or(Bool.not(t4), t7))}(t4, {==}),
            K.and.i(Trie.sub(lo, t1, t3), Trie.sub(hi, t1, t3),
              sub.trans(lo, t1, t2, t3, K.and.l(t5, t6, hsub), e23),
              sub.trans(hi, t1, t2, t3, K.and.r(t5, t6, hsub), e23)))

def ext.trans(+t1: Nm.Trie<U32>, +t2: Nm.Trie<U32>, +t3: Nm.Trie<U32>,
  +e12: Extends(t1, t2), +e23: Extends(t2, t3)) -> Extends(t1, t3):
  sub.trans(t1, t1, t2, t3, e12, e23)

# Preservation of Range, Inj, and Extends under Trie.set(k, Some{n}, t)
# ---------------------------------------------------------------------

def range.mono(t: Nm.Trie<U32>, +n: U32, +m: U32, +hlt: K.Yes(U32.is_lt(n, m)), +hr: Range(t, n)) -> Range(t, m):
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
          -t2 = Trie.in_range(hi, n)
          +t1 = Trie.in_range(lo, n)
          +hvx = K.and.l(U32.is_lt(63, x) && U32.is_lt(x, n), t1 && t2, hr1)
          +hsub = K.and.r(U32.is_lt(63, x) && U32.is_lt(x, n), t1 && t2, hr1)
          +h63 = K.and.l(U32.is_lt(63, x), U32.is_lt(x, n), hvx)
          +hxn = K.and.r(U32.is_lt(63, x), U32.is_lt(x, n), hvx)
          K.and.i(U32.is_lt(63, x) && U32.is_lt(x, m), Trie.in_range(lo, m) && Trie.in_range(hi, m),
            K.and.i(U32.is_lt(63, x), U32.is_lt(x, m), h63, Q.lt.trans(x, n, m, hxn, hlt)),
            K.and.i(Trie.in_range(lo, m), Trie.in_range(hi, m),
              range.mono(lo, n, m, hlt, K.and.l(t1, t2, hsub)),
              range.mono(hi, n, m, hlt, K.and.r(t1, t2, hsub))))

def range.no_val(t: Nm.Trie<U32>, +n: U32, +hr: Range(t, n)) -> K.Yes(Trie.no_val(t, n)):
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
          -t2 = Trie.in_range(hi, n)
          +t1 = Trie.in_range(lo, n)
          +hvy = K.and.l(U32.is_lt(63, y) && U32.is_lt(y, n), t1 && t2, hr1)
          +hsub = K.and.r(U32.is_lt(63, y) && U32.is_lt(y, n), t1 && t2, hr1)
          +hyn = K.and.r(U32.is_lt(63, y), U32.is_lt(y, n), hvy)
          K.and.i(Bool.not(U32.is_eq(n, y)), Trie.no_val(lo, n) && Trie.no_val(hi, n),
            K.not.f(U32.is_eq(n, y), {\{False: _ => {==}; \{True: et => Empty.absurd(K.No(True{}), K.ft(Empty, (%K.eq.refl(U32.to_nat(y)) : {_ == False{} : Bool}; K.lt.ne(U32.to_nat(y), U32.to_nat(y), Q.lt.nat(y, y, (%Q.eq.of(n, y, et) : K.Yes(U32.is_lt(y, _)); hyn)))))); \{}}} : @b2: Bool -> @e2: {U32.is_eq(n, y) == b2 : Bool} -> K.No(b2)}(U32.is_eq(n, y), {==})),
            K.and.i(Trie.no_val(lo, n), Trie.no_val(hi, n),
              range.no_val(lo, n, K.and.l(t1, t2, hsub)),
              range.no_val(hi, n, K.and.r(t1, t2, hsub))))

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
  +hv: K.Yes(Maybe.in_range(Some{n}, m)), +hr: Range(t, m)) ->
  Range(Nm.Trie.put(U32, t, b, h, k, Some{n}), m):
  match t hr:
    case Nm.Trie.empty{} _:
      K.and.i(Maybe.in_range(Some{n}, m), True{}, hv, {==})
    case Nm.Trie.node{+i, +j, +u, +lo, +hi} +hr0:
      +t5 = put.of2(hi, b, h, k, n)
      +t4 = put.of2(lo, b, h, k, n)
      +t3 = Maybe.in_range(u, m)
      -t2 = Trie.in_range(hi, m)
      +t1 = Trie.in_range(lo, m)
      +hu = K.and.l(t3, t1 && t2, hr0)
      +hsub = K.and.r(t3, t1 && t2, hr0)
      +hlo = K.and.l(t1, t2, hsub)
      +hhi = K.and.r(t1, t2, hsub)
      put.if.prop(s => Range(s, m), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
        Nm.Trie.node{i, j, Some{n}, lo, hi},
        Nm.Trie.node{i, j, u, t4, hi},
        Nm.Trie.node{i, j, u, lo, t5},
        K.and.i(Maybe.in_range(Some{n}, m), t1 && t2, hv, hsub),
        K.and.i(t3, Trie.in_range(t4, m) && t2,
          hu, K.and.i(Trie.in_range(t4, m), t2,
            range.put(lo, U32.shr(b), h, k, n, m, hv, hlo), hhi)),
        K.and.i(t3, t1 && Trie.in_range(t5, m),
          hu, K.and.i(t1, Trie.in_range(t5, m),
            hlo, range.put(hi, U32.shr(b), h, k, n, m, hv, hhi))))

def no_val.put(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32, +x: U32,
  +hne: K.No(U32.is_eq(x, n)), +hnv: K.Yes(Trie.no_val(t, x))) ->
  K.Yes(Trie.no_val(Nm.Trie.put(U32, t, b, h, k, Some{n}), x)):
  match t hnv:
    case Nm.Trie.empty{} _:
      K.and.i(Bool.not(U32.is_eq(x, n)), True{}, K.not.f(U32.is_eq(x, n), hne), {==})
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hnv0:
      match u hnv0:
        case None{} +hn1:
          -t2 = Trie.no_val(hi, x)
          +t1 = Trie.no_val(lo, x)
          +hlo = K.and.l(t1, t2, hn1)
          +hhi = K.and.r(t1, t2, hn1)
          put.if.prop(s => K.Yes(Trie.no_val(s, x)), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, put.of2(lo, b, h, k, n), hi},
            Nm.Trie.node{i, j, u, lo, put.of2(hi, b, h, k, n)},
            K.and.i(Bool.not(U32.is_eq(x, n)), t1 && t2, K.not.f(U32.is_eq(x, n), hne), hn1),
            K.and.i(Trie.no_val(put.of2(lo, b, h, k, n), x), t2, no_val.put(lo, U32.shr(b), h, k, n, x, hne, hlo), hhi),
            K.and.i(t1, Trie.no_val(put.of2(hi, b, h, k, n), x), hlo, no_val.put(hi, U32.shr(b), h, k, n, x, hne, hhi)))
        case Some{+y} +hn1:
          -t4 = Trie.no_val(hi, x)
          +t3 = Trie.no_val(lo, x)
          +hxy = K.and.l(Bool.not(U32.is_eq(x, y)), t3 && t4, hn1)
          +hsub = K.and.r(Bool.not(U32.is_eq(x, y)), t3 && t4, hn1)
          +hlo = K.and.l(t3, t4, hsub)
          +hhi = K.and.r(t3, t4, hsub)
          put.if.prop(s => K.Yes(Trie.no_val(s, x)), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, put.of2(lo, b, h, k, n), hi},
            Nm.Trie.node{i, j, u, lo, put.of2(hi, b, h, k, n)},
            K.and.i(Bool.not(U32.is_eq(x, n)), t3 && t4, K.not.f(U32.is_eq(x, n), hne), hsub),
            K.and.i(Bool.not(U32.is_eq(x, y)), Trie.no_val(put.of2(lo, b, h, k, n), x) && t4,
              hxy, K.and.i(Trie.no_val(put.of2(lo, b, h, k, n), x), t4, no_val.put(lo, U32.shr(b), h, k, n, x, hne, hlo), hhi)),
            K.and.i(Bool.not(U32.is_eq(x, y)), t3 && Trie.no_val(put.of2(hi, b, h, k, n), x),
              hxy, K.and.i(t3, Trie.no_val(put.of2(hi, b, h, k, n), x), hlo, no_val.put(hi, U32.shr(b), h, k, n, x, hne, hhi))))

def disjoint.put.l(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hd: K.Yes(Trie.disjoint(a, b2)), +hnv: K.Yes(Trie.no_val(b2, n))) ->
  K.Yes(Trie.disjoint(Nm.Trie.put(U32, a, bb, h, k, Some{n}), b2)):
  match a hd:
    case Nm.Trie.empty{} _:
      K.and.i(Trie.no_val(b2, n), True{}, hnv, {==})
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hd0:
      match u hd0:
        case None{} +hd1:
          -t2 = Trie.disjoint(hi, b2)
          +t1 = Trie.disjoint(lo, b2)
          +hlo = K.and.l(t1, t2, hd1)
          +hhi = K.and.r(t1, t2, hd1)
          put.if.prop(s => K.Yes(Trie.disjoint(s, b2)), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(bb),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, put.of2(lo, bb, h, k, n), hi},
            Nm.Trie.node{i, j, u, lo, put.of2(hi, bb, h, k, n)},
            K.and.i(Trie.no_val(b2, n), t1 && t2, hnv, hd1),
            K.and.i(Trie.disjoint(put.of2(lo, bb, h, k, n), b2), t2, disjoint.put.l(lo, b2, U32.shr(bb), h, k, n, hlo, hnv), hhi),
            K.and.i(t1, Trie.disjoint(put.of2(hi, bb, h, k, n), b2), hlo, disjoint.put.l(hi, b2, U32.shr(bb), h, k, n, hhi, hnv)))
        case Some{+y} +hd1:
          +t5 = Trie.no_val(b2, y)
          -t4 = Trie.disjoint(hi, b2)
          +t3 = Trie.disjoint(lo, b2)
          +hy = K.and.l(t5, t3 && t4, hd1)
          +hsub = K.and.r(t5, t3 && t4, hd1)
          +hlo = K.and.l(t3, t4, hsub)
          +hhi = K.and.r(t3, t4, hsub)
          put.if.prop(s => K.Yes(Trie.disjoint(s, b2)), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(bb),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, put.of2(lo, bb, h, k, n), hi},
            Nm.Trie.node{i, j, u, lo, put.of2(hi, bb, h, k, n)},
            K.and.i(Trie.no_val(b2, n), t3 && t4, hnv, hsub),
            K.and.i(t5, Trie.disjoint(put.of2(lo, bb, h, k, n), b2) && t4,
              hy, K.and.i(Trie.disjoint(put.of2(lo, bb, h, k, n), b2), t4, disjoint.put.l(lo, b2, U32.shr(bb), h, k, n, hlo, hnv), hhi)),
            K.and.i(t5, t3 && Trie.disjoint(put.of2(hi, bb, h, k, n), b2),
              hy, K.and.i(t3, Trie.disjoint(put.of2(hi, bb, h, k, n), b2), hlo, disjoint.put.l(hi, b2, U32.shr(bb), h, k, n, hhi, hnv))))

def disjoint.put.r(a: Nm.Trie<U32>, +b2: Nm.Trie<U32>, +bb: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hd: K.Yes(Trie.disjoint(a, b2)), +hnv: K.Yes(Trie.no_val(a, n))) ->
  K.Yes(Trie.disjoint(a, Nm.Trie.put(U32, b2, bb, h, k, Some{n}))):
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
          -t5 = Trie.no_val(hi, n)
          +t4 = Trie.no_val(lo, n)
          -t3 = Trie.disjoint(hi, b2)
          +t2 = Trie.disjoint(lo, b2)
          -t1 = Nm.Trie.put(U32, b2, bb, h, k, Some{n})
          +hy = K.and.l(Trie.no_val(b2, y), t2 && t3, hd1)
          +hsub = K.and.r(Trie.no_val(b2, y), t2 && t3, hd1)
          +hny = K.not.t(U32.is_eq(n, y), K.and.l(Bool.not(U32.is_eq(n, y)), t4 && t5, hn1))
          +hnsub = K.and.r(Bool.not(U32.is_eq(n, y)), t4 && t5, hn1)
          K.and.i(Trie.no_val(t1, y),
            Trie.disjoint(lo, t1) && Trie.disjoint(hi, t1),
            no_val.put(b2, bb, h, k, n, y, u32.ne.sym(n, y, hny), hy),
            K.and.i(Trie.disjoint(lo, t1), Trie.disjoint(hi, t1),
              disjoint.put.r(lo, b2, bb, h, k, n, K.and.l(t2, t3, hsub), K.and.l(t4, t5, hnsub)),
              disjoint.put.r(hi, b2, bb, h, k, n, K.and.r(t2, t3, hsub), K.and.r(t4, t5, hnsub))))

def unique.put(t: Nm.Trie<U32>, +b: U32, +h: U32, +k: Re.Bs(), +n: U32,
  +hu: Inj(t), +hnv: K.Yes(Trie.no_val(t, n))) ->
  Inj(Nm.Trie.put(U32, t, b, h, k, Some{n})):
  match t hu hnv:
    case Nm.Trie.empty{} _ _:
      {==}
    case Nm.Trie.node{+i, +j, u, +lo, +hi} +hu0 +hnv0:
      match u hu0 hnv0:
        case None{} +hu1 +hn1:
          -t6 = Trie.no_val(hi, n)
          +t5 = Trie.disjoint(lo, hi)
          +t4 = put.of2(hi, b, h, k, n)
          +t3 = put.of2(lo, b, h, k, n)
          -t2 = Trie.unique(hi)
          +t1 = Trie.unique(lo)
          +hd = K.and.l(t5, t1 && t2, hu1)
          +hsub = K.and.r(t5, t1 && t2, hu1)
          +hlo = K.and.l(t1, t2, hsub)
          +hhi = K.and.r(t1, t2, hsub)
          +hnlo = K.and.l(Trie.no_val(lo, n), t6, hn1)
          +hnhi = K.and.r(Trie.no_val(lo, n), t6, hn1)
          put.if.prop(s => Inj(s), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, t3, hi},
            Nm.Trie.node{i, j, u, lo, t4},
            K.and.i(Trie.no_val(lo, n), t6 && (t5 && (t1 && t2)),
              hnlo, K.and.i(t6, t5 && (t1 && t2), hnhi, hu1)),
            K.and.i(Trie.disjoint(t3, hi),
              Trie.unique(t3) && t2,
              disjoint.put.l(lo, hi, U32.shr(b), h, k, n, hd, hnhi),
              K.and.i(Trie.unique(t3), t2, unique.put(lo, U32.shr(b), h, k, n, hlo, hnlo), hhi)),
            K.and.i(Trie.disjoint(lo, t4),
              t1 && Trie.unique(t4),
              disjoint.put.r(lo, hi, U32.shr(b), h, k, n, hd, hnlo),
              K.and.i(t1, Trie.unique(t4), hlo, unique.put(hi, U32.shr(b), h, k, n, hhi, hnhi))))
        case Some{+y} +hu1 +hn1:
          +t14 = Trie.no_val(lo, n)
          -t13 = Trie.no_val(hi, n)
          +t12 = Trie.no_val(hi, y)
          +t11 = Trie.disjoint(lo, hi)
          +t10 = put.of2(lo, b, h, k, n)
          -t16 = Trie.disjoint(t10, hi)
          -t15 = Trie.unique(t10)
          -t9 = Trie.unique(hi)
          +t8 = Trie.unique(lo)
          +t7 = put.of2(hi, b, h, k, n)
          -t18 = Trie.disjoint(lo, t7)
          -t17 = Trie.unique(t7)
          +hnylo = K.and.l(Trie.no_val(lo, y), t12 && (t11 && (t8 && t9)), hu1)
          +hr1 = K.and.r(Trie.no_val(lo, y), t12 && (t11 && (t8 && t9)), hu1)
          +hnyhi = K.and.l(t12, t11 && (t8 && t9), hr1)
          +hr2 = K.and.r(t12, t11 && (t8 && t9), hr1)
          +hd = K.and.l(t11, t8 && t9, hr2)
          +hsub = K.and.r(t11, t8 && t9, hr2)
          +hlo = K.and.l(t8, t9, hsub)
          +hhi = K.and.r(t8, t9, hsub)
          +hny = K.not.t(U32.is_eq(n, y), K.and.l(Bool.not(U32.is_eq(n, y)), t14 && t13, hn1))
          +hnsub = K.and.r(Bool.not(U32.is_eq(n, y)), t14 && t13, hn1)
          +hnlo = K.and.l(t14, t13, hnsub)
          +hnhi = K.and.r(t14, t13, hnsub)
          put.if.prop(s => Inj(s), Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b),
            Nm.Trie.node{i, j, Some{n}, lo, hi},
            Nm.Trie.node{i, j, u, t10, hi},
            Nm.Trie.node{i, j, u, lo, t7},
            K.and.i(t14, t13 && (t11 && (t8 && t9)),
              hnlo, K.and.i(t13, t11 && (t8 && t9), hnhi, hr2)),
            K.and.i(Trie.no_val(t10, y),
              t12 && (t16 && (t15 && t9)),
              no_val.put(lo, U32.shr(b), h, k, n, y, u32.ne.sym(n, y, hny), hnylo),
              K.and.i(t12, t16 && (t15 && t9),
                hnyhi, K.and.i(t16, t15 && t9,
                  disjoint.put.l(lo, hi, U32.shr(b), h, k, n, hd, hnhi),
                  K.and.i(t15, t9, unique.put(lo, U32.shr(b), h, k, n, hlo, hnlo), hhi)))),
            K.and.i(Trie.no_val(lo, y),
              Trie.no_val(t7, y) && (t18 && (t8 && t17)),
              hnylo, K.and.i(Trie.no_val(t7, y),
                t18 && (t8 && t17),
                no_val.put(hi, U32.shr(b), h, k, n, y, u32.ne.sym(n, y, hny), hnyhi),
                K.and.i(t18, t8 && t17,
                  disjoint.put.r(lo, hi, U32.shr(b), h, k, n, hd, hnlo),
                  K.and.i(t8, t17, hlo, unique.put(hi, U32.shr(b), h, k, n, hhi, hnhi))))))

def sub.set.none(s: Nm.Trie<U32>, +k: Re.Bs(), +n: U32, +t: Nm.Trie<U32>,
  +hnone: {Nm.Trie.get(U32, k, t) == None{} : Maybe<&2, U32>}) ->
  K.Yes(Trie.sub(s, t, Te.set.of2(k, n, t))):
  match s:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +l, v, +lo, +hi}:
      match v:
        case None{}:
          K.and.i(Trie.sub(lo, t, Te.set.of2(k, n, t)), Trie.sub(hi, t, Te.set.of2(k, n, t)),
            sub.set.none(lo, k, n, t, hnone), sub.set.none(hi, k, n, t, hnone))
        case Some{+x}:
          +t3 = eq_u32.get(l, t, x)
          +t2 = Te.set.of2(k, n, t)
          -t1 = Maybe.eq_u32(Nm.Trie.get(U32, l, t2), x)
          K.and.i(Bool.not(t3) || t1,
            Trie.sub(lo, t, t2) && Trie.sub(hi, t, t2),
            {\{False: ef => (%Equal.sym(Bool, t3, False{}, ef) : K.Yes(Bool.or(Bool.not(_), t1)); {==}); \{True: et => (+hl = maybe.eq_u32.some(Nm.Trie.get(U32, l, t), x, et); +hl2 = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, l, t2), Nm.Trie.get(U32, l, t), Some{x}, Nmp.get.other(U32, l, k, Some{n}, t, Nmp.name.ne(l, k, elk => K.none.some(U32, Empty, x, (%hnone : {_ == Some{x} : Maybe<&2, U32>}; (%elk : {Nm.Trie.get(U32, _, t) == Some{x} : Maybe<&2, U32>}; hl))))), hl); Bo.or.r(Bool.not(t3), t1, maybe.eq_u32.of(Nm.Trie.get(U32, l, t2), x, hl2))); \{}}} : @b2: Bool -> @eb2: {t3 == b2 : Bool} -> K.Yes(Bool.or(Bool.not(t3), t1))}(t3, {==}),
            K.and.i(Trie.sub(lo, t, t2), Trie.sub(hi, t, t2),
              sub.set.none(lo, k, n, t, hnone), sub.set.none(hi, k, n, t, hnone)))

# Labels.new
# ----------

def labels.new.eq() -> {Lk.Labels.new() == Lk.Labels{Nm.Trie.set(U32, Nt.Name.bool(True{}), Some{65}, Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})), 66} : Lk.Labels}:
  +t2 = Nt.Name.bool(True{})
  +t1 = Nm.Trie.set(U32, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{})
  +eg : {Nm.Trie.get(U32, t2, t1) == None{} : Maybe<&2, U32>} =
    Nmp.get.other(U32, t2, Nt.Name.bool(False{}), Some{64}, Nm.Trie.empty{}, {==})
  Equal.cong(Maybe<&2, U32>, Lk.Labels, m => Lk.Labels.add(m, t2, t1, 65),
    Nm.Trie.get(U32, t2, t1), None{}, eg)

def WithRes(+ls1: Lk.Labels, +ls2: Lk.Labels, +k: Re.Bs()) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(Has(Lk.Labels.trie(ls2), k),
        K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2)))),
             K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls2)), 1n+U32.to_nat(Labels.n(ls1))))))))

def labels.with.of(old: Maybe<&2, U32>, +k: Re.Bs(), +t: Nm.Trie<U32>, +n: U32,
  +eold: {Nm.Trie.get(U32, k, t) == old : Maybe<&2, U32>},
  +hfit: K.Yes(N.fits(32n, 1n+U32.to_nat(n))),
  +hok: LabelsOk(t, n)) -> WithRes(Lk.Labels{t, n}, Lk.Labels.add(old, k, t, n), k):
  match old:
    case Some{+x}:
      (hok,
       (ext.refl(t),
        ((x, eold),
         (K.le.refl(U32.to_nat(n)), K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))))))
    case None{}:
      (+hr, (+hu, (+hf, +ht))) = hok
      +t1 = Te.set.of2(k, n, t)
      +h63 = {\{Tuple: _ => hlt2 => Q.lt.trans(63, 64, n, {==}, hlt2); \{}} : @r2: K.P2(K.Yes(U32.is_lt(63, 64)), K.Yes(U32.is_lt(64, n))) -> K.Yes(U32.is_lt(63, n))}(range.get(t, n, Nt.Name.bool(False{}), 64, hr, hf))
      +hlt = nat.lt.u32(n, U32.inc(n), (%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), u32.inc.nat(n, hfit)) : K.Yes(Nat.is_lt(U32.to_nat(n), _)); K.le.lt(U32.to_nat(n), 1n+U32.to_nat(n), K.le.refl(1n+U32.to_nat(n)))))
      +einc = u32.inc.nat(n, hfit)
      +ext = sub.set.none(t, k, n, t, eold)
      +hr2 : Range(t1, U32.inc(n)) =
        range.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, n, U32.inc(n), K.and.i(U32.is_lt(63, n), U32.is_lt(n, U32.inc(n)), h63, hlt),
          range.mono(t, n, U32.inc(n), hlt, hr))
      +hu2 : Inj(t1) =
        unique.put(t, Nm.Name.hash(k), Nm.Name.hash(k), k, n, hu, range.no_val(t, n, hr))
      +hb2 : Bools(t1) =
        (ext.get(t, t1, Nt.Name.bool(False{}), 64, ext, hf),
         ext.get(t, t1, Nt.Name.bool(True{}), 65, ext, ht))
      ((hr2, (hu2, hb2)),
       (ext,
        ((n, Nmp.get.same(U32, k, Some{n}, t)),
         ((%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) : K.Yes(Nat.is_le(U32.to_nat(n), _));
           K.le.succ(U32.to_nat(n), U32.to_nat(n), K.le.refl(U32.to_nat(n)))),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), einc) : K.Yes(Nat.is_le(_, 1n+U32.to_nat(n)));
           K.le.refl(1n+U32.to_nat(n)))))))

# LAW: Labels.with preserves LabelsOk, extends the trie, and registers k
def labels.with(ls: Lk.Labels, +k: Re.Bs(),
  +hfit: K.Yes(N.fits(32n, 1n+U32.to_nat(Labels.n(ls)))),
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> WithRes(ls, Lk.Labels.with(ls, k), k):
  match ls hok:
    case Lk.Labels{+t, +n} +hok0:
      labels.with.of(Nm.Trie.get(U32, k, t), k, t, n, {==}, hfit, hok0)

def WordsRes(+ws: List<&2, Cd.Word32>, +ls1: Lk.Labels, +ls2: Lk.Labels) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(WordsHas(ws, Lk.Labels.trie(ls2)),
        K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2)))),
             K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls2)), Nat.add(U32.to_nat(Labels.n(ls1)), Te.length.of4(ws))))))))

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

def le.succ.add(+a: Nat, +b: Nat) -> K.Yes(Nat.is_le(Nat.add(a, b), Nat.add(a, 1n+b))):
  %Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : K.Yes(Nat.is_le(Nat.add(a, b), _))
  K.le.succ(Nat.add(a, b), Nat.add(a, b), K.le.refl(Nat.add(a, b)))

def labels.words.with(+k: Re.Bs(), +rest: List<&2, Cd.Word32>, +ls: Lk.Labels,
  +hfit: K.Yes(N.fits(32n, add.of4(ls, rest))),
  s1: WithRes(ls, Lk.Labels.with(ls, k), k),
  go: @+hfit1: K.Yes(N.fits(32n, Nat.add(U32.to_nat(Labels.n(Lk.Labels.with(ls, k))), Te.length.of4(rest)))) ->
    @+hok1: LabelsOk(Lk.Labels.trie(Lk.Labels.with(ls, k)), Labels.n(Lk.Labels.with(ls, k))) ->
    WordsRes(rest, Lk.Labels.with(ls, k), words.with(rest, ls, k))) ->
  K.P2(LabelsOk(Lk.Labels.trie(words.with(rest, ls, k)), Labels.n(words.with(rest, ls, k))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(words.with(rest, ls, k))),
      K.P2(K.P2(Has(Lk.Labels.trie(words.with(rest, ls, k)), k), WordsHas(rest, Lk.Labels.trie(words.with(rest, ls, k)))),
        K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(words.with(rest, ls, k))))),
             K.Yes(Nat.is_le(U32.to_nat(Labels.n(words.with(rest, ls, k))), add.of4(ls, rest))))))):
  (+hok1, (+ext1, ((+x, hx), (le1, up1)))) = s1
  +t2 = Lk.Labels.with(ls, k)
  +t1 = words.with(rest, ls, k)
  +t3 = Lk.Labels.trie(t1)
  +hbound : K.Yes(Nat.is_le(Nat.add(U32.to_nat(Labels.n(t2)), Te.length.of4(rest)), add.of4(ls, rest))) =
    (%Equal.sym(Nat, add.of4(ls, rest), 1n+Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)),
       K.add.succ(U32.to_nat(Labels.n(ls)), Te.length.of4(rest))) :
       K.Yes(Nat.is_le(Nat.add(U32.to_nat(Labels.n(t2)), Te.length.of4(rest)), _));
     K.le.add.r(U32.to_nat(Labels.n(t2)), 1n+U32.to_nat(Labels.n(ls)), Te.length.of4(rest), up1))
  +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(t2)), Te.length.of4(rest)),
    add.of4(ls, rest), hbound, hfit)
  {\{Tuple: hok2 => \{Tuple: +ext2 => \{Tuple: hw2 => \{Tuple: le2 => up2 => (hok2, (ext.trans(Lk.Labels.trie(ls), Lk.Labels.trie(t2), t3, ext1, ext2), (((x, ext.get(Lk.Labels.trie(t2), t3, k, x, ext2, hx)), hw2), (K.le.trans(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(t2)), U32.to_nat(Labels.n(t1)), le1, le2), K.le.trans(U32.to_nat(Labels.n(t1)), Nat.add(U32.to_nat(Labels.n(t2)), Te.length.of4(rest)), add.of4(ls, rest), up2, hbound))))); \{}}; \{}}; \{}}; \{}} : @s22: WordsRes(rest, t2, t1) -> K.P2(LabelsOk(t3, Labels.n(t1)), K.P2(Extends(Lk.Labels.trie(ls), t3), K.P2(K.P2(Has(t3, k), WordsHas(rest, t3)), K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(t1)))), K.Yes(Nat.is_le(U32.to_nat(Labels.n(t1)), add.of4(ls, rest)))))))}(go(hfit1)(hok1))

def labels.words.skip(+rest: List<&2, Cd.Word32>, +ls: Lk.Labels,
  s: WordsRes(rest, ls, Lk.Labels.words(rest, ls))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Lk.Labels.words(rest, ls)), Labels.n(Lk.Labels.words(rest, ls))),
    K.P2(Extends(Lk.Labels.trie(ls), Lk.Labels.trie(Lk.Labels.words(rest, ls))),
      K.P2(WordsHas(rest, Lk.Labels.trie(Lk.Labels.words(rest, ls))),
        K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(Lk.Labels.words(rest, ls))))),
             K.Yes(Nat.is_le(U32.to_nat(Labels.n(Lk.Labels.words(rest, ls))), add.of4(ls, rest))))))):
  (hok, (ext, (hw, (le, up)))) = s
  (hok, (ext, (hw, (le, K.le.trans(U32.to_nat(Labels.n(Lk.Labels.words(rest, ls))),
    Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)),
    add.of4(ls, rest),
    up, le.succ.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)))))))

def fits.one(+a: Nat, +b: Nat, h: K.Yes(N.fits(32n, Nat.add(a, 1n+b)))) -> K.Yes(N.fits(32n, 1n+a)):
  +he : K.Yes(Nat.is_le(1n+a, Nat.add(a, 1n+b))) =
    (%Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : K.Yes(Nat.is_le(1n+a, _));
     K.le.both(a, Nat.add(a, b), K.le.add(a, b)))
  N.fits.le(32n, 1n+a, Nat.add(a, 1n+b), he, h)

# LAW: Labels.words preserves LabelsOk, extends the trie, and registers every label in ws
def labels.words(ws: List<&2, Cd.Word32>, +ls: Lk.Labels,
  +hfit: K.Yes(N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(ws)))),
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> WordsRes(ws, ls, Lk.Labels.words(ws, ls)):
  match ws:
    case Nil{}:
      (hok,
       (ext.refl(Lk.Labels.trie(ls)),
        (Unit{},
         (K.le.refl(U32.to_nat(Labels.n(ls))), K.le.add(U32.to_nat(Labels.n(ls)), 0n)))))
    case Con{Cd.Word32.label{+k}, +rest}:
      +hfit0 = fits.one(U32.to_nat(Labels.n(ls)), Te.length.of4(rest), hfit)
      labels.words.with(k, rest, ls, hfit, labels.with(ls, k, hfit0, hok),
        hfit1 => hok1 => labels.words(rest, Lk.Labels.with(ls, k), hfit1, hok1))
    case Con{Cd.Word32.high{+k, _}, +rest}:
      +hfit0 = fits.one(U32.to_nat(Labels.n(ls)), Te.length.of4(rest), hfit)
      labels.words.with(k, rest, ls, hfit, labels.with(ls, k, hfit0, hok),
        hfit1 => hok1 => labels.words(rest, Lk.Labels.with(ls, k), hfit1, hok1))
    case Con{Cd.Word32.k{_}, +rest}:
      +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)),
        add.of4(ls, rest),
        le.succ.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)), hfit)
      labels.words.skip(rest, ls, labels.words(rest, ls, hfit1, hok))
    case Con{Cd.Word32.fn{_}, +rest}:
      +hfit1 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)),
        add.of4(ls, rest),
        le.succ.add(U32.to_nat(Labels.n(ls)), Te.length.of4(rest)), hfit)
      labels.words.skip(rest, ls, labels.words(rest, ls, hfit1, hok))

def BodiesRes(+bs: List<&2, Cd.Body>, +ls1: Lk.Labels, +ls2: Lk.Labels) -> Data:
  K.P2(LabelsOk(Lk.Labels.trie(ls2), Labels.n(ls2)),
    K.P2(Extends(Lk.Labels.trie(ls1), Lk.Labels.trie(ls2)),
      K.P2(BodiesHas(bs, Lk.Labels.trie(ls2)),
        K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls1)), U32.to_nat(Labels.n(ls2)))),
             K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls2)), Nat.add(U32.to_nat(Labels.n(ls1)), Bodies.words_len(bs))))))))

# LAW: Labels.of preserves LabelsOk, extends the trie, and registers every label in bs
def labels.of(bs: List<&2, Cd.Body>, +ls: Lk.Labels,
  +hfit: K.Yes(N.fits(32n, Nat.add(U32.to_nat(Labels.n(ls)), Bodies.words_len(bs)))),
  +hok: LabelsOk(Lk.Labels.trie(ls), Labels.n(ls))) -> BodiesRes(bs, ls, Lk.Labels.of(bs, ls)):
  match bs:
    case Nil{}:
      (hok,
       (ext.refl(Lk.Labels.trie(ls)),
        (Unit{},
         (K.le.refl(U32.to_nat(Labels.n(ls))), K.le.add(U32.to_nat(Labels.n(ls)), 0n)))))
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      +t3 = Lk.Labels.words(ws, ls)
      +t2 = Lk.Labels.of(rest, Lk.Labels.words(ws, ls))
      +t4 = Lk.Labels.trie(t2)
      -t1 = K.P2(LabelsOk(t4, Labels.n(t2)), K.P2(Extends(Lk.Labels.trie(ls), t4), K.P2(K.P2(WordsHas(ws, t4), BodiesHas(rest, t4)), K.P2(K.Yes(Nat.is_le(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(t2)))), K.Yes(Nat.is_le(U32.to_nat(Labels.n(t2)), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(Te.length.of4(ws), Bodies.words_len(rest)))))))))
      +hfit0 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(ws)),
        Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(Te.length.of4(ws), Bodies.words_len(rest))),
        K.le.mono(U32.to_nat(Labels.n(ls)), Te.length.of4(ws), Nat.add(Te.length.of4(ws), Bodies.words_len(rest)),
          K.le.add(Te.length.of4(ws), Bodies.words_len(rest))), hfit)
      {\{Tuple: hok12 => \{Tuple: ext1 => \{Tuple: hw1 => \{Tuple: le1 => up1 => (+hbound : K.Yes(Nat.is_le(Nat.add(U32.to_nat(Labels.n(t3)), Bodies.words_len(rest)), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(Te.length.of4(ws), Bodies.words_len(rest))))) = (%K.add.assoc(U32.to_nat(Labels.n(ls)), Te.length.of4(ws), Bodies.words_len(rest)) : K.Yes(Nat.is_le(Nat.add(U32.to_nat(Labels.n(t3)), Bodies.words_len(rest)), _)); K.le.add.r(U32.to_nat(Labels.n(t3)), Nat.add(U32.to_nat(Labels.n(ls)), Te.length.of4(ws)), Bodies.words_len(rest), up1)); +hfit12 = N.fits.le(32n, Nat.add(U32.to_nat(Labels.n(t3)), Bodies.words_len(rest)), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(Te.length.of4(ws), Bodies.words_len(rest))), hbound, hfit); {\{Tuple: hok2 => \{Tuple: +ext2 => \{Tuple: hb2 => \{Tuple: le2 => up2 => (hok2, (ext.trans(Lk.Labels.trie(ls), Lk.Labels.trie(t3), t4, ext1, ext2), ((words.has.ext(ws, Lk.Labels.trie(t3), t4, ext2, hw1), hb2), (K.le.trans(U32.to_nat(Labels.n(ls)), U32.to_nat(Labels.n(t3)), U32.to_nat(Labels.n(t2)), le1, le2), K.le.trans(U32.to_nat(Labels.n(t2)), Nat.add(U32.to_nat(Labels.n(t3)), Bodies.words_len(rest)), Nat.add(U32.to_nat(Labels.n(ls)), Nat.add(Te.length.of4(ws), Bodies.words_len(rest))), up2, hbound))))); \{}}; \{}}; \{}}; \{}} : @s22: BodiesRes(rest, t3, t2) -> t1}(labels.of(rest, t3, hfit12, hok12))); \{}}; \{}}; \{}}; \{}} : @s12: WordsRes(ws, ls, t3) -> t1}(labels.words(ws, ls, hfit0, hok))

def label.of(+ps: Nm.Trie<U32>, +ls: Lk.Labels, +k: Re.Bs(),
  hfit: K.Yes(Lk.Labels.fit(ls)), +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), hh: Has(Lk.Labels.trie(ls), k)) ->
  Re.Label(Re.Nums.trie(ps, ls), k):
  (+x, +hx) = hh
  {\{Tuple: h63 => hlt => (x, (hx, (h63, Q.lt.trans(x, Labels.n(ls), 16777216, hlt, {\{Lk.Labels: _ => _ => hf => hf; \{}} : @ls2: Lk.Labels -> @h2: K.Yes(Lk.Labels.fit(ls2)) -> K.Yes(U32.is_lt(Labels.n(ls2), 16777216))}(ls, hfit))))); \{}} : @r2: K.P2(K.Yes(U32.is_lt(63, x)), K.Yes(U32.is_lt(x, Labels.n(ls)))) -> Re.Label(Re.Nums.trie(ps, ls), k)}(range.get(Lk.Labels.trie(ls), Labels.n(ls), k, x, hr, hx))

def words.labels.of(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>, +ls: Lk.Labels,
  +hfit: K.Yes(Lk.Labels.fit(ls)), +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), h: WordsHas(ws, Lk.Labels.trie(ls))) ->
  WordsLabels(ws, Re.Nums.trie(ps, ls)):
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
  +hfit: K.Yes(Lk.Labels.fit(ls)), +hr: Range(Lk.Labels.trie(ls), Labels.n(ls)), h: BodiesHas(bs, Lk.Labels.trie(ls))) ->
  BodiesLabels(bs, Re.Nums.trie(ps, ls)):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{_, _, _, +ws}, +rest} Tuple{hw, more}:
      (words.labels.of(ws, ps, ls, hfit, hr, hw), bodies.labels.of(rest, ps, ls, hfit, hr, more))

# LAW: Labels.of starting from Labels.new()
def labels.program(+bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>,
  +hfit: K.Yes(N.fits(32n, Nat.add(66n, Bodies.words_len(bs)))),
  +hres: K.Yes(Lk.Labels.fit(Te.of.new(bs)))) ->
  K.P2(LabelsOk(Lk.Labels.trie(Te.of.new(bs)), Labels.n(Te.of.new(bs))),
    BodiesLabels(bs, Re.Nums{ps, Lk.Labels.trie(Te.of.new(bs))})):
  -t7 = Lk.Labels.trie(Te.of.new(bs))
  +t6 = Lk.Labels.new()
  -t8 = Lk.Labels.trie(t6)
  +t5 = Nt.Name.bool(True{})
  +t10 = Nm.Name.hash(t5)
  -t4 = K.P2(LabelsOk(t7, Labels.n(Te.of.new(bs))), K.P2(Extends(t8, t7), BodiesLabels(bs, Re.Nums{ps, t7})))
  +t3 = Nt.Name.bool(False{})
  +t9 = Nm.Name.hash(t3)
  +en = Equal.cong(Lk.Labels, U32, ls => Labels.n(ls), t6, Lk.Labels{Nm.Trie.set(U32, t5, Some{65}, Nm.Trie.set(U32, t3, Some{64}, Nm.Trie.empty{})), 66}, labels.new.eq())
  +hfit0 : K.Yes(N.fits(32n, Nat.add(U32.to_nat(Labels.n(t6)), Bodies.words_len(bs)))) =
    (%Equal.sym(U32, Labels.n(t6), 66, en) : K.Yes(N.fits(32n, Nat.add(U32.to_nat(_), Bodies.words_len(bs)))); hfit)
  +hok0 : LabelsOk(t8, Labels.n(t6)) =
    (%Equal.sym(U32, Labels.n(t6), 66, en) : LabelsOk(t8, _); (+t1 = Nm.Trie.set(U32, t3, Some{64}, Nm.Trie.empty{}); +t2 = Nm.Trie.set(U32, t5, Some{65}, t1); +hr1 : Range(t1, 65) = range.put(Nm.Trie.empty{}, t9, t9, t3, 64, 65, {==}, {==}); +hu1 : Inj(t1) = unique.put(Nm.Trie.empty{}, t9, t9, t3, 64, {==}, {==}); +hr2 : Range(t2, 66) = range.put(t1, t10, t10, t5, 65, 66, {==}, range.mono(t1, 65, 66, {==}, hr1)); +hu2 : Inj(t2) = unique.put(t1, t10, t10, t5, 65, hu1, range.no_val(t1, 65, hr1)); +hfalse : {Nm.Trie.get(U32, t3, t2) == Some{64} : Maybe<&2, U32>} = Equal.trans(Maybe<&2, U32>, Nm.Trie.get(U32, t3, t2), Nm.Trie.get(U32, t3, t1), Some{64}, Nmp.get.other(U32, t3, t5, Some{65}, t1, {==}), Nmp.get.same(U32, t3, Some{64}, Nm.Trie.empty{})); +htrue : {Nm.Trie.get(U32, t5, t2) == Some{65} : Maybe<&2, U32>} = Nmp.get.same(U32, t5, Some{65}, t1); +et : {t8 == t2 : Nm.Trie<U32>} = Equal.cong(Lk.Labels, Nm.Trie<U32>, ls2 => Lk.Labels.trie(ls2), t6, Lk.Labels{t2, 66}, labels.new.eq()); %Equal.sym(Nm.Trie<U32>, t8, t2, et) : LabelsOk(_, 66); (hr2, (hu2, (hfalse, htrue)))))
  {\{Tuple: hok => \{Tuple: _ => hbl => (hok, hbl); \{}}; \{}} : @r3: t4 -> K.P2(LabelsOk(t7, Labels.n(Te.of.new(bs))), BodiesLabels(bs, Re.Nums{ps, t7}))}({\{Tuple: \{Tuple: +hr => \{Tuple: hu => hb => \{Tuple: ext => \{Tuple: hbh => _ => ((hr, (hu, hb)), (ext, bodies.labels.of(bs, ps, Te.of.new(bs), hres, hr, hbh))); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: BodiesRes(bs, t6, Te.of.new(bs)) -> t4}(labels.of(bs, t6, hfit0, hok0)))

# Fn.key injectivity
# ------------------

def Fn.valid(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, u}:
      N.fits(24n, u)
    case Nt.Fn.rt{u}:
      N.fits(24n, u)

def bs.con.hd(+x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {x == y : Word(8n)}:
  Equal.cong(Re.Bs(), Word(8n), l => {\{Nil: x; \{Con: x2 => _ => x2; \{}}} : @xs2: Re.Bs() -> Word(8n)}(l), Con{x, xs}, Con{y, ys}, h)

def bs.con.tl(-x: Word(8n), -y: Word(8n), -xs: Re.Bs(), -ys: Re.Bs(), h: {Con{x, xs} == Con{y, ys} : Re.Bs()}) -> {xs == ys : Re.Bs()}:
  Equal.cong(Re.Bs(), Re.Bs(), l => {\{Nil: Nil{}; \{Con: _ => rest => rest; \{}}} : @xs2: Re.Bs() -> Re.Bs()}(l), Con{x, xs}, Con{y, ys}, h)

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

def catb.eta(w: Word(24n)) -> {W.cat.of3(w) == CatB(Sd.Word.low(8n, 16n, w), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w)), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w)), Word.zero(8n)) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def u24.catb(+u: Nat, +h: K.Yes(N.fits(24n, u))) ->
  {U32.from_nat(u) == U32{CatB(Sd.Word.low(8n, 16n, N.from(24n, u)), Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, N.from(24n, u))), Word.zero(8n))} : U32}:
  +w = N.from(24n, u)
  %catb.eta(w) : {U32.from_nat(u) == U32{_} : U32}
  %W.pad.cat(24n, 8n, w) : {U32.from_nat(u) == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, w), N.from(32n, u), N.pad(u, 24n, 8n, h)) : {U32.from_nat(u) == U32{_} : U32}
  N.u32.from(u)

def key.of.inj(+s1: U32, +s2: U32, +u1: Nat, +u2: Nat, +k1: Re.Bs(), +k2: Re.Bs(),
  +h1: K.Yes(N.fits(24n, u1)), +h2: K.Yes(N.fits(24n, u2)),
  +heq: {Lk.Key.of(s1, U32.from_nat(u1), k1) == Lk.Key.of(s2, U32.from_nat(u2), k2) : Re.Bs()}) ->
  K.P2({Sd.Byte.from_u32(s1) == Sd.Byte.from_u32(s2) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()})):
  -t11 = U32.from_nat(u2)
  -t10 = from_u32.of3(u2)
  -t9 = Sd.Byte.from_u32(t11)
  -t8 = from_u32.of2(u2)
  +t7 = from_u32.of3(u1)
  +t6 = from_u32.of2(u1)
  +t5 = Sd.Byte.from_u32(U32.from_nat(u1))
  +es = bs.con.hd(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{t5, Con{t7, Con{t6, k1}}},
    Con{t9, Con{t10, Con{t8, k2}}}, heq)
  +t1 = bs.con.tl(Sd.Byte.from_u32(s1), Sd.Byte.from_u32(s2),
    Con{t5, Con{t7, Con{t6, k1}}},
    Con{t9, Con{t10, Con{t8, k2}}}, heq)
  +eb0 = bs.con.hd(t5, t9,
    Con{t7, Con{t6, k1}},
    Con{t10, Con{t8, k2}}, t1)
  +t2 = bs.con.tl(t5, t9,
    Con{t7, Con{t6, k1}},
    Con{t10, Con{t8, k2}}, t1)
  +eb1 = bs.con.hd(t7, t10,
    Con{t6, k1},
    Con{t8, k2}, t2)
  +t3 = bs.con.tl(t7, t10,
    Con{t6, k1},
    Con{t8, k2}, t2)
  +eb2 = bs.con.hd(t6, t8, k1, k2, t3)
  +ek = bs.con.tl(t6, t8, k1, k2, t3)
  (es, ((+w1 = N.from(24n, u1); +w2 = N.from(24n, u2); +a0 = Sd.Word.low(8n, 16n, w1); +a1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w1)); +a2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w1)); -t4 = CatB(a0, a1, a2, Word.zero(8n)); +c0 = Sd.Word.low(8n, 16n, w2); +c1 = Sd.Word.low(8n, 8n, Sd.Word.high(8n, 16n, w2)); +c2 = Sd.Word.high(8n, 8n, Sd.Word.high(8n, 16n, w2)); +e1 = u24.catb(u1, h1); +e2 = u24.catb(u2, h2); +e0 : {a0 == c0 : Word(8n)} = Equal.trans(Word(8n), a0, t5, c0, (%byte0.cat(a0, a1, a2, Word.zero(8n)) : {_ == t5 : Word(8n)}; %Equal.sym(U32, U32.from_nat(u1), U32{t4}, e1) : {Sd.Byte.from_u32(U32{t4}) == Sd.Byte.from_u32(_) : Word(8n)}; {==}), (%byte0.cat(c0, c1, c2, Word.zero(8n)) : {t5 == _ : Word(8n)}; %e2 : {t5 == Sd.Byte.from_u32(_) : Word(8n)}; eb0)); +em1 : {a1 == c1 : Word(8n)} = Equal.trans(Word(8n), a1, t7, c1, (%byte1.cat(a0, a1, a2, Word.zero(8n)) : {_ == t7 : Word(8n)}; Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 8n)), U32{t4}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{t4}, e1))), (%byte1.cat(c0, c1, c2, Word.zero(8n)) : {t7 == _ : Word(8n)}; %e2 : {t7 == Sd.Byte.from_u32(U32.shrn(_, 8n)) : Word(8n)}; eb1)); +em2 : {a2 == c2 : Word(8n)} = Equal.trans(Word(8n), a2, t6, c2, (%byte2.cat(a0, a1, a2, Word.zero(8n)) : {_ == t6 : Word(8n)}; Equal.cong(U32, Word(8n), x => Sd.Byte.from_u32(U32.shrn(x, 16n)), U32{t4}, U32.from_nat(u1), Equal.sym(U32, U32.from_nat(u1), U32{t4}, e1))), (%byte2.cat(c0, c1, c2, Word.zero(8n)) : {t6 == _ : Word(8n)}; %e2 : {t6 == Sd.Byte.from_u32(U32.shrn(_, 16n)) : Word(8n)}; eb2)); +ecat : {U32{t4} == U32{CatB(c0, c1, c2, Word.zero(8n))} : U32} = (%e0 : {U32{t4} == U32{CatB(_, c1, c2, Word.zero(8n))} : U32}; %em1 : {U32{t4} == U32{CatB(a0, _, c2, Word.zero(8n))} : U32}; %em2 : {U32{t4} == U32{CatB(a0, a1, _, Word.zero(8n))} : U32}; {==}); +eu : {U32.from_nat(u1) == t11 : U32} = Equal.trans(U32, U32.from_nat(u1), U32{t4}, t11, e1, (%Equal.sym(U32, t11, U32{CatB(c0, c1, c2, Word.zero(8n))}, e2) : {U32{t4} == _ : U32}; ecat)); (%U321.to.from(u1, N.fits.more(24n, 8n, u1, h1)) : {_ == u2 : Nat}; %U321.to.from(u2, N.fits.more(24n, 8n, u2, h2)) : {U32.to_nat(U32.from_nat(u1)) == _ : Nat}; %eu : {U32.to_nat(U32.from_nat(u1)) == U32.to_nat(_) : Nat}; {==})), ek))

def side.not.rt(-G: Type, s: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s)) == Sd.Byte.from_u32(3) : Word(8n)}) -> G:
  match s h:
    case Nt.Side.call{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(3), e))
    case Nt.Side.value{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(3), e))
    case Nt.Side.tree{} e:
      K.ft(G, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(3), e))

# LAW: Fn.key is injective on valid functions (whose index fits in 24 bits)
def fn.key.inj(f1: Nt.Fn, f2: Nt.Fn,
  +h1: K.Yes(Fn.valid(f1)), +h2: K.Yes(Fn.valid(f2)),
  heq: {Lk.Fn.key(f1) == Lk.Fn.key(f2) : Re.Bs()}) -> {f1 == f2 : Nt.Fn}:
  match f1 f2 h1 h2 heq:
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      -t4: Nt.Fn = Nt.Fn.def{s1, k1, u1}
      -t3 = Sd.Byte.from_u32(2)
      -t2 = Sd.Byte.from_u32(1)
      -t1 = Sd.Byte.from_u32(0)
      {\{Tuple: es => \{Tuple: eu => ek => (%{\{Nt.Side.call: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: e2 => K.ft({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t1), t1, t2, e2)); \{Nt.Side.tree: e2 => K.ft({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t1), t1, t3, e2)); \{}}}}; \{Nt.Side.value: \{Nt.Side.value: _ => {==}; \{Nt.Side.call: e2 => K.ft({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t2), t2, t1, e2)); \{Nt.Side.tree: e2 => K.ft({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t2), t2, t3, e2)); \{}}}}; \{Nt.Side.tree: \{Nt.Side.tree: _ => {==}; \{Nt.Side.call: e2 => K.ft({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t3), t3, t1, e2)); \{Nt.Side.value: e2 => K.ft({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t3), t3, t2, e2)); \{}}}}; \{}}}} : @s12: Nt.Side -> @s22: Nt.Side -> @h22: {Sd.Byte.from_u32(Lk.Side.byte(s12)) == Sd.Byte.from_u32(Lk.Side.byte(s22)) : Word(8n)} -> {s12 == s22 : Nt.Side}}(s1, s2, es) : {t4 == Nt.Fn.def{_, k2, u2} : Nt.Fn}; %ek : {t4 == Nt.Fn.def{s1, _, u2} : Nt.Fn}; %eu : {t4 == Nt.Fn.def{s1, k1, _} : Nt.Fn}; {==}); \{}}; \{}} : @r2: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == k2 : Re.Bs()})) -> {t4 == Nt.Fn.def{s2, k2, u2} : Nt.Fn}}(key.of.inj(Lk.Side.byte(s1), Lk.Side.byte(s2), u1, u2, k1, k2, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      {\{Tuple: _ => \{Tuple: eu2 => _ => (%eu2 : {Nt.Fn.rt{u1} == Nt.Fn.rt{_} : Nt.Fn}; {==}); \{}}; \{}} : @r3: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == Nil{} : Re.Bs()})) -> {Nt.Fn.rt{u1} == Nt.Fn.rt{u2} : Nt.Fn}}(key.of.inj(3, 3, u1, u2, Nil{}, Nil{}, hf1, hf2, e))
    case Nt.Fn.def{+s1, +k1, +u1} Nt.Fn.rt{+u2} hf1 hf2 e:
      {\{Tuple: es2 => _ => side.not.rt({f1 == f2 : Nt.Fn}, s1, es2); \{}} : @r4: K.P2({Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(3) : Word(8n)}, K.P2({u1 == u2 : Nat}, {k1 == Nil{} : Re.Bs()})) -> {f1 == f2 : Nt.Fn}}(key.of.inj(Lk.Side.byte(s1), 3, u1, u2, k1, Nil{}, hf1, hf2, e))
    case Nt.Fn.rt{+u1} Nt.Fn.def{+s2, +k2, +u2} hf1 hf2 e:
      {\{Tuple: es3 => _ => side.not.rt({f1 == f2 : Nt.Fn}, s2, Equal.sym(Word(8n), Sd.Byte.from_u32(3), Sd.Byte.from_u32(Lk.Side.byte(s2)), es3)); \{}} : @r5: K.P2({Sd.Byte.from_u32(3) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}, K.P2({u1 == u2 : Nat}, {Nil{} == k2 : Re.Bs()})) -> {f1 == f2 : Nt.Fn}}(key.of.inj(3, Lk.Side.byte(s2), u1, u2, Nil{}, k2, hf1, hf2, e))

def fn.key.ne(+f1: Nt.Fn, +f2: Nt.Fn,
  +h1: K.Yes(Fn.valid(f1)), +h2: K.Yes(Fn.valid(f2)),
  hne: {f1 != f2 : Nt.Fn}) -> K.No(Sd.Name.is_eq(Lk.Fn.key(f1), Lk.Fn.key(f2))):
  Nmp.name.ne(Lk.Fn.key(f1), Lk.Fn.key(f2), ek => hne(fn.key.inj(f1, f2, h1, h2, ek)))

# Places.of
# ---------

# key k does not occur as any body's Fn.key in bs
def KeyAbsent(bs: List<&2, Cd.Body>, +k: Re.Bs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{Cd.Body{f, _, _, _}, rest}:
      K.P2(K.No(Sd.Name.is_eq(k, Lk.Fn.key(f))), KeyAbsent(rest, k))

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
      %Nmp.get.other(U32, k, Lk.Fn.key(f), Some{at}, t, hne) : {Nm.Trie.get(U32, k, Lk.Places.of(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))) == _ : Maybe<&2, U32>}
      places.absent(rest, U32.add(at, len), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t), k, hrest)

# LAW: Places.of assigns every distinct-key body its exact running offset
def places.of(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>, +ls: Nm.Trie<U32>, hd: DistinctKeys(bs)) ->
  PlacesAt(bs, at, Re.Nums{Lk.Places.of(bs, at, t), ls}):
  match bs hd:
    case Nil{} _:
      Unit{}
    case Con{Cd.Body{+f, _, +len, _}, +rest} Tuple{habs, hd_r}:
      +t1 = Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t)
      -t2 = Nm.Trie.get(U32, Lk.Fn.key(f), Lk.Places.of(rest, U32.add(at, len), t1))
      +hp : {t2 == Some{at} : Maybe<&2, U32>} =
        %Nmp.get.same(U32, Lk.Fn.key(f), Some{at}, t) : {t2 == _ : Maybe<&2, U32>}
        places.absent(rest, U32.add(at, len), t1, Lk.Fn.key(f), habs)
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

def words.places(ws: List<&2, Cd.Word32>, +n: Re.Nums) -> WordsPlaces(ws, n):
  match ws:
    case Nil{}:
      Unit{}
    case Con{Cd.Word32.fn{_}, rest}:
      (Unit{}, words.places(rest, n))
    case Con{Cd.Word32.k{_}, rest}:
      words.places(rest, n)
    case Con{Cd.Word32.label{_}, rest}:
      words.places(rest, n)
    case Con{Cd.Word32.high{_, _}, rest}:
      words.places(rest, n)

def bodies.places(bs: List<&2, Cd.Body>, +n: Re.Nums) -> BodiesPlaces(bs, n):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      (words.places(ws, n), bodies.places(rest, n))
