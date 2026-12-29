import Base
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/numop.bend as Q
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Names/proof.bend as Np
import ../../Shared/shared.bend as Sd
import ../Text/impl.bend as X
import ../Term/impl.bend as T
import ../Parse/state.bend as Ps
import ./index.bend as I
import ./reach.bend as R
import ./impl.bend as L
import ./spec.bend as S
import ./tab_all.bend as Ta
import ./memo_base.bend as Mb
import ../../Shared/tree.bend as Tr
import ../../Shared/proofs/tree.bend as Tl
import ../../Shared/proofs/order_inc.bend as Oi

# Walk simulation and Memo.Good preservation for Reach.with
# =========================================================
#
# Reifies Edge.Good and text-cache correctness into decidable Bool checks over Ta.Tab.entries,
# then proves that Walk.go with a good memo produces the exact same seen set as a fresh walk
# while preserving Memo.Good.

# Decidable equalities for List<&2, U32> and Maybe<&2, X.Bytes>
# -------------------------------------------------------------

def u32s.is_eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, q}:
      Bool.and(U32.is_eq(x, y), u32s.is_eq(r, q))
    case _ _:
      False{}

def u32s.eq.refl(a: List<&2, U32>) -> {u32s.is_eq(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, r}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, Q.eq.same(x)) : {Bool.and(_, u32s.is_eq(r, r)) == True{} : Bool}
      u32s.eq.refl(r)

def u32s.eq.of(a: List<&2, U32>, b: List<&2, U32>, +h: {u32s.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, U32>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, q}:
      Np.ft({Nil{} == Con{y, q} : List<&2, U32>}, h)
    case Con{x, r} Nil{}:
      Np.ft({Con{x, r} == Nil{} : List<&2, U32>}, h)
    case Con{+x, +r} Con{+y, +q}:
      +hx = Q.eq.of(x, y, K.and.l(U32.is_eq(x, y), u32s.is_eq(r, q), h))
      +hr = u32s.eq.of(r, q, K.and.r(U32.is_eq(x, y), u32s.is_eq(r, q), h))
      %hx : {Con{x, r} == Con{_, q} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, r, q, hr)

def maybe.bytes.is_eq(a: Maybe<&2, X.Bytes>, b: Maybe<&2, X.Bytes>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      Sd.Name.is_eq(x, y)
    case _ _:
      False{}

def maybe.bytes.eq.refl(a: Maybe<&2, X.Bytes>) -> {maybe.bytes.is_eq(a, a) == True{} : Bool}:
  match a:
    case None{}:
      {==}
    case Some{x}:
      Np.name.refl(x)

def maybe.bytes.eq.of(a: Maybe<&2, X.Bytes>, b: Maybe<&2, X.Bytes>, h: {maybe.bytes.is_eq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, X.Bytes>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{y}:
      Np.ft({None{} == Some{y} : Maybe<&2, X.Bytes>}, h)
    case Some{x} None{}:
      Np.ft({Some{x} == None{} : Maybe<&2, X.Bytes>}, h)
    case Some{+x} Some{+y}:
      Equal.cong(X.Bytes, Maybe<&2, X.Bytes>, z => Some{z}, x, y, Np.name.eq(x, y, h))

# Slices table lemmas under Range.ok
# ----------------------------------

def slices.get.lt(xs: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, +t: Tr.Tree<Maybe<&2, X.Bytes>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hlt: {U32.is_lt(k, i) == True{} : Bool})
  -> {Tr.Tree.get(~X.Bytes, R.Slices(xs, i, at, bs, t), k) == Tr.Tree.get(~X.Bytes, t, k) : Maybe<&2, X.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+a, _}, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      +sl = List.take(&2, Word(8n), from, U32.to_nat(n))
      +t1 = Tr.Tree.add(~X.Bytes, t, i, sl)
      Equal.trans(Maybe<&2, X.Bytes>,
        Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), t1), k),
        Tr.Tree.get(~X.Bytes, t1, k),
        Tr.Tree.get(~X.Bytes, t, k),
        slices.get.lt(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), t1, k, hrr, Q.lt.trans(k, i, U32.add(i, 1), hlt, Oi.u32.lt_inc(i, hi))),
        Tl.get.other(~X.Bytes, t, i, k, sl, Oi.u32.ne_gt(i, k, hlt)))

def slices.get.ge(xs: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, +t: Tr.Tree<Maybe<&2, X.Bytes>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hge: {U32.is_le(U32.add(i, U32.from_nat(List.length(&2, I.Item, xs))), k) == True{} : Bool})
  -> {Tr.Tree.get(~X.Bytes, R.Slices(xs, i, at, bs, t), k) == Tr.Tree.get(~X.Bytes, t, k) : Maybe<&2, X.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+a, _}, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      +sl = List.take(&2, Word(8n), from, U32.to_nat(n))
      +t1 = Tr.Tree.add(~X.Bytes, t, i, sl)
      +hge1 : {U32.is_le(U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), k) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(i, List.length(&2, I.Item, r))) : {U32.is_le(_, k) == True{} : Bool}; hge)
      +hik = Q.lt.le.trans(i, U32.add(i, 1), k, Oi.u32.lt_inc(i, hi), Oi.u32.le_trans(U32.add(i, 1), U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), k, Mb.range.le(r, U32.add(i, 1), hrr), hge1))
      Equal.trans(Maybe<&2, X.Bytes>,
        Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), t1), k),
        Tr.Tree.get(~X.Bytes, t1, k),
        Tr.Tree.get(~X.Bytes, t, k),
        slices.get.ge(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), t1, k, hrr, hge1),
        Tl.get.other(~X.Bytes, t, i, k, sl, Q.lt.ne(i, k, hik)))

def slices.get.in.go(+a: U32, +r: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, +t1: Tr.Tree<Maybe<&2, X.Bytes>>, +t2: Tr.Tree<Maybe<&2, X.Bytes>>, +k: U32,
  sp: Either<{i == k : U32}, {U32.is_lt(i, k) == True{} : Bool}>,
  +hi: {U32.is_lt(i, 4294967295) == True{} : Bool},
  +hrr: {Mb.Range.ok(r, U32.add(i, 1)) == True{} : Bool},
  +hlt: {U32.is_lt(k, U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r)))) == True{} : Bool},
  ih: @+tt1: Tr.Tree<Maybe<&2, X.Bytes>> -> @+tt2: Tr.Tree<Maybe<&2, X.Bytes>> -> @+hg: {U32.is_le(U32.add(i, 1), k) == True{} : Bool} -> @+hl: {U32.is_lt(k, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool} ->
    {Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, U32.sub(R.Items.next(r, 4294967295), a)), List.drop(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))), tt1), k) ==
     Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, U32.sub(R.Items.next(r, 4294967295), a)), List.drop(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))), tt2), k) : Maybe<&2, X.Bytes>})
  -> {Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, U32.sub(R.Items.next(r, 4294967295), a)), List.drop(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))), Tr.Tree.add(~X.Bytes, t1, i, List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))))), k) ==
      Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), U32.add(a, U32.sub(R.Items.next(r, 4294967295), a)), List.drop(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))), Tr.Tree.add(~X.Bytes, t2, i, List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(U32.sub(R.Items.next(r, 4294967295), a))))), k) : Maybe<&2, X.Bytes>}:
  match sp:
    case Inl{ei}:
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      +sl = List.take(&2, Word(8n), from, U32.to_nat(n))
      +bs2 = List.drop(&2, Word(8n), from, U32.to_nat(n))
      +at2 = U32.add(a, n)
      +p1 = Tr.Tree.add(~X.Bytes, t1, i, sl)
      +p2 = Tr.Tree.add(~X.Bytes, t2, i, sl)
      %ei : {Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p1), _) == Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p2), _) : Maybe<&2, X.Bytes>}
      Equal.trans(Maybe<&2, X.Bytes>,
        Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p1), i),
        Some{sl},
        Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p2), i),
        Equal.trans(Maybe<&2, X.Bytes>,
          Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p1), i),
          Tr.Tree.get(~X.Bytes, p1, i),
          Some{sl},
          slices.get.lt(r, U32.add(i, 1), at2, bs2, p1, i, hrr, Oi.u32.lt_inc(i, hi)),
          Tl.get.same(~X.Bytes, t1, i, sl)),
        Equal.sym(Maybe<&2, X.Bytes>,
          Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p2), i),
          Some{sl},
          Equal.trans(Maybe<&2, X.Bytes>,
            Tr.Tree.get(~X.Bytes, R.Slices(r, U32.add(i, 1), at2, bs2, p2), i),
            Tr.Tree.get(~X.Bytes, p2, i),
            Some{sl},
            slices.get.lt(r, U32.add(i, 1), at2, bs2, p2, i, hrr, Oi.u32.lt_inc(i, hi)),
            Tl.get.same(~X.Bytes, t2, i, sl))))
    case Inr{hgt}:
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      +sl = List.take(&2, Word(8n), from, U32.to_nat(n))
      +p1 = Tr.Tree.add(~X.Bytes, t1, i, sl)
      +p2 = Tr.Tree.add(~X.Bytes, t2, i, sl)
      +hlt1 : {U32.is_lt(k, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(i, List.length(&2, I.Item, r))) : {U32.is_lt(k, _) == True{} : Bool}; hlt)
      ih(p1, p2, Oi.u32.lt_to_le_inc(i, k, hi, hgt), hlt1)

def slices.get.in(xs: List<&2, I.Item>, +i: U32, +at: U32, +bs: X.Bytes, +t1: Tr.Tree<Maybe<&2, X.Bytes>>, +t2: Tr.Tree<Maybe<&2, X.Bytes>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hge: {U32.is_le(i, k) == True{} : Bool},
  +hlt: {U32.is_lt(k, U32.add(i, U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool})
  -> {Tr.Tree.get(~X.Bytes, R.Slices(xs, i, at, bs, t1), k) == Tr.Tree.get(~X.Bytes, R.Slices(xs, i, at, bs, t2), k) : Maybe<&2, X.Bytes>}:
  match xs:
    case Nil{}:
      +hlt0 : {U32.is_lt(k, i) == True{} : Bool} = (%Oi.u32.add_zero(i) : {U32.is_lt(k, _) == True{} : Bool}; hlt)
      Np.ft({Tr.Tree.get(~X.Bytes, t1, k) == Tr.Tree.get(~X.Bytes, t2, k) : Maybe<&2, X.Bytes>},
        Equal.trans(Bool, False{}, U32.is_lt(k, i), True{}, Equal.sym(Bool, U32.is_lt(k, i), False{}, Q.le.not(i, k, hge)), hlt0))
    case Con{I.Item{+a, _}, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      slices.get.in.go(a, r, i, at, bs, t1, t2, k, Oi.u32.le_to_lt_or_eq(i, k, hge), hi, hrr, hlt,
        +tt1 => +tt2 => +hg => +hl => slices.get.in(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), tt1, tt2, k, hrr, hg, hl))

# Reified Texts.ok and Edges.ok (unrestricted Data)
# -------------------------------------------------

def Text.at.file(m: Maybe<&2, R.Scan>, +first: U32, +all: Nm.Trie<X.Pack>, +k: U32) -> Maybe<&2, X.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{R.Scan{+path, _, _, +xs, _}}:
      Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k)

def Text.at(r: Maybe<&2, R.Ref>, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +k: U32) -> Maybe<&2, X.Bytes>:
  match r:
    case None{}:
      None{}
    case Some{R.Ref{f, _, _, +first}}:
      Text.at.file(Tr.Tree.get(~R.Scan, files, f), first, all, k)

def Texts.list_ok(es: List<&2, Ta.Entry<X.Bytes>>, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{Ta.Entry{+k, bs}, r}:
      Bool.and(maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(b, k), files, all, k)), Texts.list_ok(r, b, files, all))

def Texts.ok(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, t: Tr.Tree<Maybe<&2, X.Bytes>>) -> Bool:
  Texts.list_ok(Ta.Tab.entries(X.Bytes, t, Nil{}), b, files, all)

def texts.list_ok.in(es: List<&2, Ta.Entry<X.Bytes>>, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +k: U32, +bs: X.Bytes,
  +hok: {Texts.list_ok(es, b, files, all) == True{} : Bool},
  hin: Ta.In(Ta.Entry<X.Bytes>, Ta.Entry{k, bs}, es))
  -> {Some{bs} == Text.at(R.Known.ref(b, k), files, all, k) : Maybe<&2, X.Bytes>}:
  match es:
    case Nil{}:
      Empty.absurd({Some{bs} == Text.at(R.Known.ref(b, k), files, all, k) : Maybe<&2, X.Bytes>}, hin)
    case Con{Ta.Entry{+k0, +bs0}, +r}:
      match hin:
        case Inl{+ep}:
          +h0 = K.and.l(maybe.bytes.is_eq(Some{bs0}, Text.at(R.Known.ref(b, k0), files, all, k0)), Texts.list_ok(r, b, files, all), hok)
          +ek = Equal.cong(Ta.Entry<X.Bytes>, U32, z => Ta.entry.k(X.Bytes, z), Ta.Entry{k, bs}, Ta.Entry{k0, bs0}, ep)
          +eb = Equal.cong(Ta.Entry<X.Bytes>, X.Bytes, z => Ta.entry.v(X.Bytes, z), Ta.Entry{k, bs}, Ta.Entry{k0, bs0}, ep)
          %Equal.sym(U32, k, k0, ek) : {Some{bs} == Text.at(R.Known.ref(b, _), files, all, _) : Maybe<&2, X.Bytes>}
          %Equal.sym(X.Bytes, bs, bs0, eb) : {Some{_} == Text.at(R.Known.ref(b, k0), files, all, k0) : Maybe<&2, X.Bytes>}
          maybe.bytes.eq.of(Some{bs0}, Text.at(R.Known.ref(b, k0), files, all, k0), h0)
        case Inr{h2}:
          +hr = K.and.r(maybe.bytes.is_eq(Some{bs0}, Text.at(R.Known.ref(b, k0), files, all, k0)), Texts.list_ok(r, b, files, all), hok)
          texts.list_ok.in(r, b, files, all, k, bs, hr, h2)

def texts.ok.get(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>, +k: U32, +bs: X.Bytes,
  +hok: {Texts.ok(b, files, all, t) == True{} : Bool},
  +hget: {Tr.Tree.get(~X.Bytes, t, k) == Some{bs} : Maybe<&2, X.Bytes>})
  -> {Some{bs} == Text.at(R.Known.ref(b, k), files, all, k) : Maybe<&2, X.Bytes>}:
  texts.list_ok.in(Ta.Tab.entries(X.Bytes, t, Nil{}), b, files, all, k, bs, hok, Ta.tab.entries.in(X.Bytes, t, k, bs, hget))

def texts.list_ok.false.lift(+k0: U32, +bs0: X.Bytes, +r: List<&2, Ta.Entry<X.Bytes>>, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>,
  res: Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, r) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>)
  -> Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, Con{Ta.Entry{k0, bs0}, r}) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>:
  match res:
    case Mb.Ex{+e, (hin, hbad)}:
      Mb.Ex{e, (Inr{hin}, hbad)}

def texts.list_ok.false.if(c: Bool, +k0: U32, +bs0: X.Bytes, +r: List<&2, Ta.Entry<X.Bytes>>, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>,
  ec: {maybe.bytes.is_eq(Some{bs0}, Text.at(R.Known.ref(b, k0), files, all, k0)) == c : Bool},
  hf: {Bool.and(c, Texts.list_ok(r, b, files, all)) == False{} : Bool},
  ih: @hrf: {Texts.list_ok(r, b, files, all) == False{} : Bool} ->
    Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, r) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>)
  -> Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, Con{Ta.Entry{k0, bs0}, r}) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>:
  match c:
    case False{}:
      Mb.Ex{Ta.Entry{k0, bs0}, (Inl{{==}}, ec)}
    case True{}:
      texts.list_ok.false.lift(k0, bs0, r, b, files, all, ih(hf))

def texts.list_ok.false(es: List<&2, Ta.Entry<X.Bytes>>, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>,
  hf: {Texts.list_ok(es, b, files, all) == False{} : Bool})
  -> Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, es) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>:
  match es:
    case Nil{}:
      Np.ft(Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, Nil{}) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>,
        Equal.sym(Bool, True{}, False{}, hf))
    case Con{Ta.Entry{+k0, +bs0}, +r}:
      texts.list_ok.false.if(maybe.bytes.is_eq(Some{bs0}, Text.at(R.Known.ref(b, k0), files, all, k0)), k0, bs0, r, b, files, all, {==}, hf,
        hrf => texts.list_ok.false(r, b, files, all, hrf))

def texts.ok.false.fin(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  r: Mb.Ex<Ta.Entry<X.Bytes>, +e => Ta.In(Ta.Entry<X.Bytes>, e, Ta.Tab.entries(X.Bytes, t, Nil{})) & {maybe.bytes.is_eq(Some{Ta.entry.v(X.Bytes, e)}, Text.at(R.Known.ref(b, Ta.entry.k(X.Bytes, e)), files, all, Ta.entry.k(X.Bytes, e))) == False{} : Bool}>)
  -> Sigma<&2, &2, U32, +k => Sigma<&2, &2, X.Bytes, +bs => Ta.Both<{Tr.Tree.get(~X.Bytes, t, k) == Some{bs} : Maybe<&2, X.Bytes>}, {maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(b, k), files, all, k)) == False{} : Bool}>>>:
  match r:
    case Mb.Ex{Ta.Entry{+k, +bs}, (hin, hbad)}:
      (k, (bs, Ta.Both{Ta.tab.entries.out(X.Bytes, t, k, bs, hin), hbad}))

def texts.ok.false(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  hf: {Texts.ok(b, files, all, t) == False{} : Bool})
  -> Sigma<&2, &2, U32, +k => Sigma<&2, &2, X.Bytes, +bs => Ta.Both<{Tr.Tree.get(~X.Bytes, t, k) == Some{bs} : Maybe<&2, X.Bytes>}, {maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(b, k), files, all, k)) == False{} : Bool}>>>:
  texts.ok.false.fin(b, files, all, t, texts.list_ok.false(Ta.Tab.entries(X.Bytes, t, Nil{}), b, files, all, hf))

def Edges.list_ok(es: List<&2, Ta.Entry<List<&2, U32>>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{Ta.Entry{k, ls}, r}:
      Bool.and(u32s.is_eq(ls, R.Edges.of(m0, all, k)), Edges.list_ok(r, m0, all))

def Edges.ok(+m0: R.Memo, +all: Nm.Trie<X.Pack>, t: Tr.Tree<Maybe<&2, List<&2, U32>>>) -> Bool:
  Edges.list_ok(Ta.Tab.entries(List<&2, U32>, t, Nil{}), m0, all)

def edges.list_ok.in(es: List<&2, Ta.Entry<List<&2, U32>>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +k: U32, +ls: List<&2, U32>,
  +hok: {Edges.list_ok(es, m0, all) == True{} : Bool},
  hin: Ta.In(Ta.Entry<List<&2, U32>>, Ta.Entry{k, ls}, es))
  -> {ls == R.Edges.of(m0, all, k) : List<&2, U32>}:
  match es:
    case Nil{}:
      Empty.absurd({ls == R.Edges.of(m0, all, k) : List<&2, U32>}, hin)
    case Con{Ta.Entry{+k0, +ls0}, +r}:
      match hin:
        case Inl{+ep}:
          +h0 = K.and.l(u32s.is_eq(ls0, R.Edges.of(m0, all, k0)), Edges.list_ok(r, m0, all), hok)
          +ek = Equal.cong(Ta.Entry<List<&2, U32>>, U32, z => Ta.entry.k(List<&2, U32>, z), Ta.Entry{k, ls}, Ta.Entry{k0, ls0}, ep)
          +el = Equal.cong(Ta.Entry<List<&2, U32>>, List<&2, U32>, z => Ta.entry.v(List<&2, U32>, z), Ta.Entry{k, ls}, Ta.Entry{k0, ls0}, ep)
          %Equal.sym(U32, k, k0, ek) : {ls == R.Edges.of(m0, all, _) : List<&2, U32>}
          %Equal.sym(List<&2, U32>, ls, ls0, el) : {_ == R.Edges.of(m0, all, k0) : List<&2, U32>}
          u32s.eq.of(ls0, R.Edges.of(m0, all, k0), h0)
        case Inr{h2}:
          +hr = K.and.r(u32s.is_eq(ls0, R.Edges.of(m0, all, k0)), Edges.list_ok(r, m0, all), hok)
          edges.list_ok.in(r, m0, all, k, ls, hr, h2)

def edges.ok.get(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32, +ls: List<&2, U32>,
  +hok: {Edges.ok(m0, all, t) == True{} : Bool},
  +hget: {Tr.Tree.get(~List<&2, U32>, t, k) == Some{ls} : Maybe<&2, List<&2, U32>>})
  -> {ls == R.Edges.of(m0, all, k) : List<&2, U32>}:
  edges.list_ok.in(Ta.Tab.entries(List<&2, U32>, t, Nil{}), m0, all, k, ls, hok, Ta.tab.entries.in(List<&2, U32>, t, k, ls, hget))

def edges.list_ok.false.lift(+k0: U32, +ls0: List<&2, U32>, +r: List<&2, Ta.Entry<List<&2, U32>>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>,
  res: Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, r) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>)
  -> Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, Con{Ta.Entry{k0, ls0}, r}) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>:
  match res:
    case Mb.Ex{+e, (hin, hbad)}:
      Mb.Ex{e, (Inr{hin}, hbad)}

def edges.list_ok.false.if(c: Bool, +k0: U32, +ls0: List<&2, U32>, +r: List<&2, Ta.Entry<List<&2, U32>>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>,
  ec: {u32s.is_eq(ls0, R.Edges.of(m0, all, k0)) == c : Bool},
  hf: {Bool.and(c, Edges.list_ok(r, m0, all)) == False{} : Bool},
  ih: @hrf: {Edges.list_ok(r, m0, all) == False{} : Bool} ->
    Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, r) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>)
  -> Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, Con{Ta.Entry{k0, ls0}, r}) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>:
  match c:
    case False{}:
      Mb.Ex{Ta.Entry{k0, ls0}, (Inl{{==}}, ec)}
    case True{}:
      edges.list_ok.false.lift(k0, ls0, r, m0, all, ih(hf))

def edges.list_ok.false(es: List<&2, Ta.Entry<List<&2, U32>>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>,
  hf: {Edges.list_ok(es, m0, all) == False{} : Bool})
  -> Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, es) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>:
  match es:
    case Nil{}:
      Np.ft(Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, Nil{}) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>,
        Equal.sym(Bool, True{}, False{}, hf))
    case Con{Ta.Entry{+k0, +ls0}, +r}:
      edges.list_ok.false.if(u32s.is_eq(ls0, R.Edges.of(m0, all, k0)), k0, ls0, r, m0, all, {==}, hf,
        hrf => edges.list_ok.false(r, m0, all, hrf))

def edges.ok.false.fin(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  r: Mb.Ex<Ta.Entry<List<&2, U32>>, +e => Ta.In(Ta.Entry<List<&2, U32>>, e, Ta.Tab.entries(List<&2, U32>, t, Nil{})) & {u32s.is_eq(Ta.entry.v(List<&2, U32>, e), R.Edges.of(m0, all, Ta.entry.k(List<&2, U32>, e))) == False{} : Bool}>)
  -> Sigma<&2, &2, U32, +k => Sigma<&2, &2, List<&2, U32>, +ls => Ta.Both<{Tr.Tree.get(~List<&2, U32>, t, k) == Some{ls} : Maybe<&2, List<&2, U32>>}, {u32s.is_eq(ls, R.Edges.of(m0, all, k)) == False{} : Bool}>>>:
  match r:
    case Mb.Ex{Ta.Entry{+k, +ls}, (hin, hbad)}:
      (k, (ls, Ta.Both{Ta.tab.entries.out(List<&2, U32>, t, k, ls, hin), hbad}))

def edges.ok.false(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  hf: {Edges.ok(m0, all, t) == False{} : Bool})
  -> Sigma<&2, &2, U32, +k => Sigma<&2, &2, List<&2, U32>, +ls => Ta.Both<{Tr.Tree.get(~List<&2, U32>, t, k) == Some{ls} : Maybe<&2, List<&2, U32>>}, {u32s.is_eq(ls, R.Edges.of(m0, all, k)) == False{} : Bool}>>>:
  edges.ok.false.fin(m0, all, t, edges.list_ok.false(Ta.Tab.entries(List<&2, U32>, t, Nil{}), m0, all, hf))

# Bridge between S.Edge.Good (linear Type) and Edges.ok (unrestricted Data)
# -------------------------------------------------------------------------

def unit.then(-G: Type, u: Unit, x: G) -> G:
  match u:
    case Unit{}:
      x

def edge.good.drop(m: Maybe<&2, List<&2, U32>>, +es: List<&2, U32>, g: S.Edge.Good(m, es)) -> Unit:
  match m:
    case None{}:
      g
    case Some{_}:
      Unit{}

def edges.ok.of_good.bad(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  hg: @+i: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, t, i), R.Edges.of(m0, all, i)),
  bad: Sigma<&2, &2, U32, +k => Sigma<&2, &2, List<&2, U32>, +ls => Ta.Both<{Tr.Tree.get(~List<&2, U32>, t, k) == Some{ls} : Maybe<&2, List<&2, U32>>}, {u32s.is_eq(ls, R.Edges.of(m0, all, k)) == False{} : Bool}>>>)
  -> {False{} == True{} : Bool}:
  (+k, (+ls, Ta.Both{+hget, +hbad})) = bad
  +eq : {ls == R.Edges.of(m0, all, k) : List<&2, U32>} = (%hget : S.Edge.Good(_, R.Edges.of(m0, all, k)); hg(k))
  Np.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, u32s.is_eq(ls, R.Edges.of(m0, all, k)), True{},
    Equal.sym(Bool, u32s.is_eq(ls, R.Edges.of(m0, all, k)), False{}, hbad),
    (%Equal.sym(List<&2, U32>, ls, R.Edges.of(m0, all, k), eq) : {u32s.is_eq(_, R.Edges.of(m0, all, k)) == True{} : Bool}; u32s.eq.refl(R.Edges.of(m0, all, k)))))

def edges.ok.of_good.go(b: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  eb: {Edges.ok(m0, all, t) == b : Bool},
  hg: @+i: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, t, i), R.Edges.of(m0, all, i)))
  -> {b == True{} : Bool}:
  match b:
    case True{}:
      unit.then({True{} == True{} : Bool}, edge.good.drop(Tr.Tree.get(~List<&2, U32>, t, 0), R.Edges.of(m0, all, 0), hg(0)), {==})
    case False{}:
      edges.ok.of_good.bad(m0, all, t, hg, edges.ok.false(m0, all, t, eb))

def edges.ok.of_good(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  hg: @+i: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, t, i), R.Edges.of(m0, all, i)))
  -> {Edges.ok(m0, all, t) == True{} : Bool}:
  edges.ok.of_good.go(Edges.ok(m0, all, t), m0, all, t, {==}, hg)

def edges.ok.to_good.at(m: Maybe<&2, List<&2, U32>>, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  em: {Tr.Tree.get(~List<&2, U32>, t, k) == m : Maybe<&2, List<&2, U32>>},
  +hok: {Edges.ok(m0, all, t) == True{} : Bool})
  -> S.Edge.Good(m, R.Edges.of(m0, all, k)):
  match m:
    case None{}:
      Unit{}
    case Some{+ls}:
      edges.ok.get(m0, all, t, k, ls, hok, em)

def edges.ok.to_good(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +hok: {Edges.ok(m0, all, t) == True{} : Bool}, +k: U32)
  -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, t, k), R.Edges.of(m0, all, k)):
  edges.ok.to_good.at(Tr.Tree.get(~List<&2, U32>, t, k), m0, all, t, k, {==}, hok)

def edges.ok.put.k(c: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +i: U32, +es: List<&2, U32>, +k: U32, +ls: List<&2, U32>,
  ec: {U32.is_eq(i, k) == c : Bool},
  +hok: {Edges.ok(m0, all, t) == True{} : Bool},
  +hes: {es == R.Edges.of(m0, all, i) : List<&2, U32>},
  +hget: {Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), k) == Some{ls} : Maybe<&2, List<&2, U32>>})
  -> {ls == R.Edges.of(m0, all, k) : List<&2, U32>}:
  match c:
    case True{}:
      +ek = Q.eq.of(i, k, ec)
      +hg0 : {Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), i) == Some{ls} : Maybe<&2, List<&2, U32>>} =
        (%Equal.sym(U32, i, k, ek) : {Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), _) == Some{ls} : Maybe<&2, List<&2, U32>>}; hget)
      +els = Ta.some_inj(List<&2, U32>, es, ls, Equal.trans(Maybe<&2, List<&2, U32>>, Some{es}, Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), i), Some{ls},
        Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), i), Some{es}, Tl.get.same(~List<&2, U32>, t, i, es)), hg0))
      %ek : {ls == R.Edges.of(m0, all, _) : List<&2, U32>}
      %els : {_ == R.Edges.of(m0, all, i) : List<&2, U32>}
      hes
    case False{}:
      +hg0 = Equal.trans(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, t, k), Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), k), Some{ls},
        Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), k), Tr.Tree.get(~List<&2, U32>, t, k), Tl.get.other(~List<&2, U32>, t, i, k, es, ec)), hget)
      edges.ok.get(m0, all, t, k, ls, hok, hg0)

def edges.ok.put.bad(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +i: U32, +es: List<&2, U32>,
  +hok: {Edges.ok(m0, all, t) == True{} : Bool},
  +hes: {es == R.Edges.of(m0, all, i) : List<&2, U32>},
  bad: Sigma<&2, &2, U32, +k => Sigma<&2, &2, List<&2, U32>, +ls => Ta.Both<{Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, t, i, es), k) == Some{ls} : Maybe<&2, List<&2, U32>>}, {u32s.is_eq(ls, R.Edges.of(m0, all, k)) == False{} : Bool}>>>)
  -> {False{} == True{} : Bool}:
  (+k, (+ls, Ta.Both{+hget, +hbad})) = bad
  +eq = edges.ok.put.k(U32.is_eq(i, k), m0, all, t, i, es, k, ls, {==}, hok, hes, hget)
  Np.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, u32s.is_eq(ls, R.Edges.of(m0, all, k)), True{},
    Equal.sym(Bool, u32s.is_eq(ls, R.Edges.of(m0, all, k)), False{}, hbad),
    (%Equal.sym(List<&2, U32>, ls, R.Edges.of(m0, all, k), eq) : {u32s.is_eq(_, R.Edges.of(m0, all, k)) == True{} : Bool}; u32s.eq.refl(R.Edges.of(m0, all, k)))))

def edges.ok.put.go(b: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +i: U32, +es: List<&2, U32>,
  eb: {Edges.ok(m0, all, Tr.Tree.add(~List<&2, U32>, t, i, es)) == b : Bool},
  +hok: {Edges.ok(m0, all, t) == True{} : Bool},
  +hes: {es == R.Edges.of(m0, all, i) : List<&2, U32>})
  -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      edges.ok.put.bad(m0, all, t, i, es, hok, hes, edges.ok.false(m0, all, Tr.Tree.add(~List<&2, U32>, t, i, es), eb))

def edges.ok.put(+m0: R.Memo, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +i: U32, +es: List<&2, U32>,
  +hok: {Edges.ok(m0, all, t) == True{} : Bool},
  +hes: {es == R.Edges.of(m0, all, i) : List<&2, U32>})
  -> {Edges.ok(m0, all, Tr.Tree.add(~List<&2, U32>, t, i, es)) == True{} : Bool}:
  edges.ok.put.go(Edges.ok(m0, all, Tr.Tree.add(~List<&2, U32>, t, i, es)), m0, all, t, i, es, {==}, hok, hes)

# Slices preserves Texts.ok using Mb.memo.refs_good
# -------------------------------------------------

def ref.owns.text(m: Maybe<&2, R.Ref>, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +k: U32, +f: U32, +first: U32,
  +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  ow: Mb.Ref.owns(m, f, first),
  hfile: {Tr.Tree.get(~R.Scan, files, f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>})
  -> {Text.at(m, files, all, k) == Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k) : Maybe<&2, X.Bytes>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k) : Maybe<&2, X.Bytes>}, ow)
    case Some{R.Ref{+rf, _, _, +rfirst}}:
      (ef, efirst) = ow
      %Equal.sym(U32, rf, f, ef) : {Text.at.file(Tr.Tree.get(~R.Scan, files, _), rfirst, all, k) == Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k) : Maybe<&2, X.Bytes>}
      %Equal.sym(U32, rfirst, first, efirst) : {Text.at.file(Tr.Tree.get(~R.Scan, files, f), _, all, k) == Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k) : Maybe<&2, X.Bytes>}
      %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), Some{R.Scan{path, ns, al, xs, end}}, hfile) : {Text.at.file(_, first, all, k) == Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), k) : Maybe<&2, X.Bytes>}
      {==}

def Memo.b(m: R.Memo) -> R.Known:
  match m:
    case R.Memo{b, _, _, _}:
      b

def Memo.files(m: R.Memo) -> Tr.Tree<Maybe<&2, R.Scan>>:
  match m:
    case R.Memo{_, files, _, _}:
      files

def Memo.fs(m: R.Memo) -> List<&2, R.Scan>:
  match m:
    case R.Memo{_, _, fs, _}:
      fs

def ref.owns.drop(m: Maybe<&2, R.Ref>, +f: U32, +first: U32, ow: Mb.Ref.owns(m, f, first)) -> Unit:
  match m:
    case None{}:
      Empty.absurd(Unit, ow)
    case Some{R.Ref{_, _, _, _}}:
      (_, _) = ow
      Unit{}

def texts.slices.k.info(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32, +k: U32, +bs: X.Bytes,
  +hkge: {U32.is_le(first, k) == True{} : Bool},
  +hklt: {U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool},
  +hfile: {Tr.Tree.get(~R.Scan, files, f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +hrng: {Mb.Range.ok(xs, first) == True{} : Bool},
  +hget: {Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), t), k) == Some{bs} : Maybe<&2, X.Bytes>},
  info: Mb.Ref.Info(Mb.Known.refs(b), files, i, Some{R.Ref{f, at, next, first}}))
  -> {Some{bs} == Text.at(R.Known.ref(b, k), files, all, k) : Maybe<&2, X.Bytes>}:
  Mb.Ex{+s0, (_, (_, (+hsget, (_, hrefs))))} = info
  +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
  +esl = slices.get.in(xs, first, 0, pb, t, Tr.Tree.none{}, k, hrng, hkge, hklt)
  +escan = Ta.some_inj(R.Scan, s0, R.Scan{path, ns, al, xs, end}, Equal.trans(Maybe<&2, R.Scan>, Some{s0}, Tr.Tree.get(~R.Scan, files, f), Some{R.Scan{path, ns, al, xs, end}},
    Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), Some{s0}, hsget), hfile))
  +ec2s : {U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, Mb.Scan.xs(s0))))) == True{} : Bool} =
    (%Equal.sym(R.Scan, s0, R.Scan{path, ns, al, xs, end}, escan) : {U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, Mb.Scan.xs(_))))) == True{} : Bool}; hklt)
  +et = ref.owns.text(R.Known.ref(b, k), files, all, k, f, first, path, ns, al, xs, end,
    (%Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(b), k), Mb.known.ref_eq(b, k)) : Mb.Ref.owns(_, f, first); hrefs(k, hkge, ec2s)),
    hfile)
  Equal.trans(Maybe<&2, X.Bytes>, Some{bs}, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, Tr.Tree.none{}), k), Text.at(R.Known.ref(b, k), files, all, k),
    Equal.trans(Maybe<&2, X.Bytes>, Some{bs}, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, Tr.Tree.none{}), k),
      Equal.sym(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Some{bs}, hget), esl),
    Equal.sym(Maybe<&2, X.Bytes>, Text.at(R.Known.ref(b, k), files, all, k), Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, Tr.Tree.none{}), k), et))

def texts.slices.k.in(c2: Bool, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32, +k: U32, +bs: X.Bytes,
  ec2: {U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, xs)))) == c2 : Bool},
  +hkge: {U32.is_le(first, k) == True{} : Bool},
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hfile: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +hrng: {Mb.Range.ok(xs, first) == True{} : Bool},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, t) == True{} : Bool},
  +hget: {Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), t), k) == Some{bs} : Maybe<&2, X.Bytes>})
  -> {Some{bs} == Text.at(R.Known.ref(Memo.b(R.Memo.of(fs)), k), Memo.files(R.Memo.of(fs)), all, k) : Maybe<&2, X.Bytes>}:
  match c2:
    case True{}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +hrtab = Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b), i), R.Known.ref(b, i), Some{R.Ref{f, at, next, first}},
        Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), Tr.Tree.get(~R.Ref, Mb.Known.refs(b), i), Mb.known.ref_eq(b, i)), hr)
      texts.slices.k.info(b, files, all, t, i, f, at, next, first, path, ns, al, xs, end, k, bs, hkge, ec2, hfile, hrng, hget,
        (%hrtab : Mb.Ref.Info(Mb.Known.refs(b), files, i, _); Mb.memo.refs_good(fs, hok, i)))
    case False{}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
      +hg0 = Equal.trans(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, t, k), Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Some{bs},
        Equal.sym(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Tr.Tree.get(~X.Bytes, t, k), slices.get.ge(xs, first, 0, pb, t, k, hrng, Oi.u32.lt_not_le(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, xs))), ec2))), hget)
      texts.ok.get(b, files, all, t, k, bs, ht, hg0)

def texts.slices.k(c1: Bool, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32, +k: U32, +bs: X.Bytes,
  ec1: {U32.is_lt(k, first) == c1 : Bool},
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hfile: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +hrng: {Mb.Range.ok(xs, first) == True{} : Bool},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, t) == True{} : Bool},
  +hget: {Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), t), k) == Some{bs} : Maybe<&2, X.Bytes>})
  -> {Some{bs} == Text.at(R.Known.ref(Memo.b(R.Memo.of(fs)), k), Memo.files(R.Memo.of(fs)), all, k) : Maybe<&2, X.Bytes>}:
  match c1:
    case True{}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
      +hg0 = Equal.trans(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, t, k), Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Some{bs},
        Equal.sym(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, pb, t), k), Tr.Tree.get(~X.Bytes, t, k), slices.get.lt(xs, first, 0, pb, t, k, hrng, ec1)), hget)
      texts.ok.get(b, files, all, t, k, bs, ht, hg0)
    case False{}:
      texts.slices.k.in(U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, xs)))), fs, hok, all, t, i, f, at, next, first, path, ns, al, xs, end, k, bs, {==}, Oi.u32.lt_not_le(k, first, ec1), hr, hfile, hrng, ht, hget)

def texts.slices.bad(+fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hfile: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +hrng: {Mb.Range.ok(xs, first) == True{} : Bool},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, t) == True{} : Bool},
  bad: Sigma<&2, &2, U32, +k => Sigma<&2, &2, X.Bytes, +bs => Ta.Both<{Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), t), k) == Some{bs} : Maybe<&2, X.Bytes>}, {maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(Memo.b(R.Memo.of(fs)), k), Memo.files(R.Memo.of(fs)), all, k)) == False{} : Bool}>>>)
  -> {False{} == True{} : Bool}:
  (+k, (+bs, Ta.Both{+hget, +hbad})) = bad
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  +eq = texts.slices.k(U32.is_lt(k, first), fs, hok, all, t, i, f, at, next, first, path, ns, al, xs, end, k, bs, {==}, hr, hfile, hrng, ht, hget)
  Np.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(b, k), files, all, k)), True{},
    Equal.sym(Bool, maybe.bytes.is_eq(Some{bs}, Text.at(R.Known.ref(b, k), files, all, k)), False{}, hbad),
    (%Equal.sym(Maybe<&2, X.Bytes>, Some{bs}, Text.at(R.Known.ref(b, k), files, all, k), eq) : {maybe.bytes.is_eq(_, Text.at(R.Known.ref(b, k), files, all, k)) == True{} : Bool}; maybe.bytes.eq.refl(Text.at(R.Known.ref(b, k), files, all, k)))))

def texts.slices.go(c: Bool, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>, +t: Tr.Tree<Maybe<&2, X.Bytes>>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  ec: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), t)) == c : Bool},
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hfile: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +hrng: {Mb.Range.ok(xs, first) == True{} : Bool},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, t) == True{} : Bool})
  -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
      texts.slices.bad(fs, hok, all, t, i, f, at, next, first, path, ns, al, xs, end, hr, hfile, hrng, ht, texts.ok.false(b, files, all, R.Slices(xs, first, 0, pb, t), ec))

# Single-step preservation for Walk.step
# --------------------------------------

def Walk.seen(w: R.Walk) -> Tr.Tree<Maybe<&2, Bool>>:
  match w:
    case R.Walk{seen, _, _, _}:
      seen

def Walk.texts(w: R.Walk) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  match w:
    case R.Walk{_, texts, _, _}:
      texts

def Walk.todo(w: R.Walk) -> List<&2, U32>:
  match w:
    case R.Walk{_, _, todo, _}:
      todo

def Walk.edges_tab(w: R.Walk) -> Tr.Tree<Maybe<&2, List<&2, U32>>>:
  match w:
    case R.Walk{_, _, _, edges}:
      edges

def visit.edges.some(+i: U32, +f: U32, +at: U32, +next: U32, +first: U32,
  +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  +seen: Tr.Tree<Maybe<&2, Bool>>, +todo: List<&2, U32>, +e0: Tr.Tree<Maybe<&2, List<&2, U32>>>, +d: R.Decls(), +all: Nm.Trie<X.Pack>)
  -> {R.Walk.edges(R.Walk.visit(i, Some{R.Ref{f, at, next, first}}, Some{R.Scan{path, ns, al, xs, end}}, R.Walk{seen, Tr.Tree.none{}, todo, e0}, d, all), i) ==
      R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), i), Nil{}), Nil{}), ns, al, d, Nil{}) : List<&2, U32>}:
  +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
  +t0 = R.Slices(xs, first, 0, pb, Tr.Tree.none{})
  +es0 = R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, d, Nil{})
  %Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, Tr.Tree.add(~List<&2, U32>, e0, i, es0), i), Some{es0}, Tl.get.same(~List<&2, U32>, e0, i, es0)) :
    {Maybe.default(&2, List<&2, U32>, _, Nil{}) == es0 : List<&2, U32>}
  {==}

def edges.of.some(+fs: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +i: U32, +f: U32, +at: U32, +next: U32, +first: U32,
  +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hf: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>})
  -> {R.Edges.of(R.Memo.of(fs), all, i) ==
      R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Slices(xs, first, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{}), Tr.Tree.none{}), i), Nil{}), Nil{}), ns, al, R.Known.decls(Memo.b(R.Memo.of(fs))), Nil{}) : List<&2, U32>}:
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
  +t0 = R.Slices(xs, first, 0, pb, Tr.Tree.none{})
  +es0 = R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{})
  %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), Some{R.Ref{f, at, next, first}}, hr) : {R.Walk.edges(R.Walk.visit(i, _, R.Ref.file(_, files), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b), all), i) == es0 : List<&2, U32>}
  %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), Some{R.Scan{path, ns, al, xs, end}}, hf) : {R.Walk.edges(R.Walk.visit(i, Some{R.Ref{f, at, next, first}}, _, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b), all), i) == es0 : List<&2, U32>}
  visit.edges.some(i, f, at, next, first, path, ns, al, xs, end, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}, R.Known.decls(b), all)

def edges.of.none_r(+fs: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +i: U32,
  hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == None{} : Maybe<&2, R.Ref>})
  -> {R.Edges.of(R.Memo.of(fs), all, i) == Nil{} : List<&2, U32>}:
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), None{}, hr) : {R.Walk.edges(R.Walk.visit(i, _, R.Ref.file(_, files), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b), all), i) == Nil{} : List<&2, U32>}
  {==}

def edges.of.none_f(+fs: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +i: U32, +f: U32, +at: U32, +next: U32, +first: U32,
  hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  hf: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == None{} : Maybe<&2, R.Scan>})
  -> {R.Edges.of(R.Memo.of(fs), all, i) == Nil{} : List<&2, U32>}:
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), Some{R.Ref{f, at, next, first}}, hr) : {R.Walk.edges(R.Walk.visit(i, _, R.Ref.file(_, files), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b), all), i) == Nil{} : List<&2, U32>}
  %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), None{}, hf) : {R.Walk.edges(R.Walk.visit(i, Some{R.Ref{f, at, next, first}}, _, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b), all), i) == Nil{} : List<&2, U32>}
  {==}

def Step.Res(+fs: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +i: U32, +seen: Tr.Tree<Maybe<&2, Bool>>, +todo: List<&2, U32>, +w2: R.Walk) -> Data:
  Ta.Both<{Walk.seen(w2) == seen : Tr.Tree<Maybe<&2, Bool>>},
    Ta.Both<{Walk.todo(w2) == List.append(&2, U32, R.Edges.of(R.Memo.of(fs), all, i), todo) : List<&2, U32>},
      Ta.Both<{Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w2)) == True{} : Bool},
        {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w2)) == True{} : Bool}>>>

def visit.some.uncached(+fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32,
  +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  +seen: Tr.Tree<Maybe<&2, Bool>>, +texts: Tr.Tree<Maybe<&2, X.Bytes>>, +todo: List<&2, U32>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hf: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts) == True{} : Bool},
  +he: {Edges.ok(R.Memo.of(fs), all, edges) == True{} : Bool},
  info: Mb.Ref.Info(Mb.Known.refs(Memo.b(R.Memo.of(fs))), Memo.files(R.Memo.of(fs)), i, Some{R.Ref{f, at, next, first}}))
  -> Step.Res(fs, all, i, seen, todo,
       R.Walk{seen, R.Texts.of(None{}, i, first, xs, path, all, texts),
         List.append(&2, U32, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Texts.of(None{}, i, first, xs, path, all, texts), i), Nil{}), Nil{}), ns, al, R.Known.decls(Memo.b(R.Memo.of(fs))), Nil{}), todo),
         Tr.Tree.add(~List<&2, U32>, edges, i, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Texts.of(None{}, i, first, xs, path, all, texts), i), Nil{}), Nil{}), ns, al, R.Known.decls(Memo.b(R.Memo.of(fs))), Nil{}))}):
  Mb.Ex{+s0, (+hi1, (+hi2, (+hsget, (+hsrng, hrefs))))} = info
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
  +t0 = R.Slices(xs, first, 0, pb, Tr.Tree.none{})
  +ees0 = edges.of.some(fs, all, i, f, at, next, first, path, ns, al, xs, end, hr, hf)
  +escan = Ta.some_inj(R.Scan, s0, R.Scan{path, ns, al, xs, end}, Equal.trans(Maybe<&2, R.Scan>, Some{s0}, Tr.Tree.get(~R.Scan, files, f), Some{R.Scan{path, ns, al, xs, end}},
    Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), Some{s0}, hsget), hf))
  +hrng : {Mb.Range.ok(xs, first) == True{} : Bool} = (%escan : {Mb.Range.ok(Mb.Scan.xs(_), first) == True{} : Bool}; hsrng)
  +hlti : {U32.is_lt(i, U32.add(first, U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool} = (%escan : {U32.is_lt(i, U32.add(first, U32.from_nat(List.length(&2, I.Item, Mb.Scan.xs(_))))) == True{} : Bool}; hi2)
  +t1 = R.Slices(xs, first, 0, pb, texts)
  +etxt = slices.get.in(xs, first, 0, pb, texts, Tr.Tree.none{}, i, hrng, hi1, hlti)
  +ees = Equal.trans(List<&2, U32>,
    R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t1, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}),
    R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}),
    R.Edges.of(R.Memo.of(fs), all, i),
    Equal.cong(Maybe<&2, X.Bytes>, List<&2, U32>, m => R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, m, Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}), Tr.Tree.get(~X.Bytes, t1, i), Tr.Tree.get(~X.Bytes, t0, i), etxt),
    Equal.sym(List<&2, U32>, R.Edges.of(R.Memo.of(fs), all, i), R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}), ees0))
  +es = R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t1, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{})
  +ht1 = texts.slices.go(Texts.ok(b, files, all, t1), fs, hok, all, texts, i, f, at, next, first, path, ns, al, xs, end, {==}, hr, hf, hrng, ht)
  unit.then(Step.Res(fs, all, i, seen, todo, R.Walk{seen, t1, List.append(&2, U32, es, todo), Tr.Tree.add(~List<&2, U32>, edges, i, es)}),
    ref.owns.drop(Tr.Tree.get(~R.Ref, Mb.Known.refs(b), i), f, first, hrefs(i, hi1, hi2)),
    Ta.Both{{==}, Ta.Both{Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, todo), es, R.Edges.of(R.Memo.of(fs), all, i), ees),
      Ta.Both{ht1, edges.ok.put(R.Memo.of(fs), all, edges, i, es, he, ees)}}})

def visit.some.cached(mt: Maybe<&2, X.Bytes>, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  +i: U32, +f: U32, +at: U32, +next: U32, +first: U32,
  +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32,
  +seen: Tr.Tree<Maybe<&2, Bool>>, +texts: Tr.Tree<Maybe<&2, X.Bytes>>, +todo: List<&2, U32>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +emt: {Tr.Tree.get(~X.Bytes, texts, i) == mt : Maybe<&2, X.Bytes>},
  +hr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == Some{R.Ref{f, at, next, first}} : Maybe<&2, R.Ref>},
  +hf: {Tr.Tree.get(~R.Scan, Memo.files(R.Memo.of(fs)), f) == Some{R.Scan{path, ns, al, xs, end}} : Maybe<&2, R.Scan>},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts) == True{} : Bool},
  +he: {Edges.ok(R.Memo.of(fs), all, edges) == True{} : Bool})
  -> Step.Res(fs, all, i, seen, todo,
       R.Walk{seen, R.Texts.of(mt, i, first, xs, path, all, texts),
         List.append(&2, U32, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Texts.of(mt, i, first, xs, path, all, texts), i), Nil{}), Nil{}), ns, al, R.Known.decls(Memo.b(R.Memo.of(fs))), Nil{}), todo),
         Tr.Tree.add(~List<&2, U32>, edges, i, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Texts.of(mt, i, first, xs, path, all, texts), i), Nil{}), Nil{}), ns, al, R.Known.decls(Memo.b(R.Memo.of(fs))), Nil{}))}):
  match mt:
    case Some{+bs}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +pb = X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})
      +t0 = R.Slices(xs, first, 0, pb, Tr.Tree.none{})
      +ees0 = edges.of.some(fs, all, i, f, at, next, first, path, ns, al, xs, end, hr, hf)
      +et1 = texts.ok.get(b, files, all, texts, i, bs, ht, emt)
      +et2 : {Text.at(R.Known.ref(b, i), files, all, i) == Tr.Tree.get(~X.Bytes, t0, i) : Maybe<&2, X.Bytes>} =
        (%Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), Some{R.Ref{f, at, next, first}}, hr) : {Text.at(_, files, all, i) == Tr.Tree.get(~X.Bytes, t0, i) : Maybe<&2, X.Bytes>};
         %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files, f), Some{R.Scan{path, ns, al, xs, end}}, hf) : {Text.at.file(_, first, all, i) == Tr.Tree.get(~X.Bytes, t0, i) : Maybe<&2, X.Bytes>}; {==})
      +etxt = Equal.trans(Maybe<&2, X.Bytes>, Tr.Tree.get(~X.Bytes, texts, i), Some{bs}, Tr.Tree.get(~X.Bytes, t0, i), emt, Equal.trans(Maybe<&2, X.Bytes>, Some{bs}, Text.at(R.Known.ref(b, i), files, all, i), Tr.Tree.get(~X.Bytes, t0, i), et1, et2))
      +ees = Equal.trans(List<&2, U32>,
        R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, texts, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}),
        R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}),
        R.Edges.of(R.Memo.of(fs), all, i),
        Equal.cong(Maybe<&2, X.Bytes>, List<&2, U32>, m => R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, m, Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}), Tr.Tree.get(~X.Bytes, texts, i), Tr.Tree.get(~X.Bytes, t0, i), etxt),
        Equal.sym(List<&2, U32>, R.Edges.of(R.Memo.of(fs), all, i), R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t0, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{}), ees0))
      +es = R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, texts, i), Nil{}), Nil{}), ns, al, R.Known.decls(b), Nil{})
      Ta.Both{{==}, Ta.Both{Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, todo), es, R.Edges.of(R.Memo.of(fs), all, i), ees),
        Ta.Both{ht, edges.ok.put(R.Memo.of(fs), all, edges, i, es, he, ees)}}}
    case None{}:
      +b = Memo.b(R.Memo.of(fs))
      +files = Memo.files(R.Memo.of(fs))
      +hrtab = Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b), i), R.Known.ref(b, i), Some{R.Ref{f, at, next, first}},
        Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b, i), Tr.Tree.get(~R.Ref, Mb.Known.refs(b), i), Mb.known.ref_eq(b, i)), hr)
      visit.some.uncached(fs, hok, all, i, f, at, next, first, path, ns, al, xs, end, seen, texts, todo, edges, hr, hf, ht, he,
        (%hrtab : Mb.Ref.Info(Mb.Known.refs(b), files, i, _); Mb.memo.refs_good(fs, hok, i)))

def visit.good.go(mr: Maybe<&2, R.Ref>, mf: Maybe<&2, R.Scan>, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  +i: U32, +seen: Tr.Tree<Maybe<&2, Bool>>, +texts: Tr.Tree<Maybe<&2, X.Bytes>>, +todo: List<&2, U32>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +emr: {R.Known.ref(Memo.b(R.Memo.of(fs)), i) == mr : Maybe<&2, R.Ref>},
  +emf: {R.Ref.file(mr, Memo.files(R.Memo.of(fs))) == mf : Maybe<&2, R.Scan>},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts) == True{} : Bool},
  +he: {Edges.ok(R.Memo.of(fs), all, edges) == True{} : Bool})
  -> Step.Res(fs, all, i, seen, todo, R.Walk.visit(i, mr, mf, R.Walk{seen, texts, todo, edges}, R.Known.decls(Memo.b(R.Memo.of(fs))), all)):
  match mr mf:
    case Some{R.Ref{+f, +at, +next, +first}} Some{R.Scan{+path, +ns, +al, +xs, +end}}:
      visit.some.cached(Tr.Tree.get(~X.Bytes, texts, i), fs, hok, all, i, f, at, next, first, path, ns, al, xs, end, seen, texts, todo, edges, {==}, emr, emf, ht, he)
    case Some{R.Ref{+f, +at, +next, +first}} None{}:
      +enil = edges.of.none_f(fs, all, i, f, at, next, first, emr, emf)
      Ta.Both{{==}, Ta.Both{(%Equal.sym(List<&2, U32>, R.Edges.of(R.Memo.of(fs), all, i), Nil{}, enil) : {todo == List.append(&2, U32, _, todo) : List<&2, U32>}; {==}), Ta.Both{ht, he}}}
    case None{} _:
      +enil = edges.of.none_r(fs, all, i, emr)
      Ta.Both{{==}, Ta.Both{(%Equal.sym(List<&2, U32>, R.Edges.of(R.Memo.of(fs), all, i), Nil{}, enil) : {todo == List.append(&2, U32, _, todo) : List<&2, U32>}; {==}), Ta.Both{ht, he}}}

def step.good.go(me: Maybe<&2, List<&2, U32>>, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  +i: U32, +seen: Tr.Tree<Maybe<&2, Bool>>, +texts: Tr.Tree<Maybe<&2, X.Bytes>>, +todo: List<&2, U32>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +eme: {Tr.Tree.get(~List<&2, U32>, edges, i) == me : Maybe<&2, List<&2, U32>>},
  +ht: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts) == True{} : Bool},
  +he: {Edges.ok(R.Memo.of(fs), all, edges) == True{} : Bool})
  -> Step.Res(fs, all, i, seen, todo, R.Walk.step(me, i, R.Walk{seen, texts, todo, edges}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)):
  match me:
    case Some{+es}:
      +ees = edges.ok.get(R.Memo.of(fs), all, edges, i, es, he, eme)
      Ta.Both{{==}, Ta.Both{Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, todo), es, R.Edges.of(R.Memo.of(fs), all, i), ees), Ta.Both{ht, he}}}
    case None{}:
      +r = R.Known.ref(Memo.b(R.Memo.of(fs)), i)
      visit.good.go(r, R.Ref.file(r, Memo.files(R.Memo.of(fs))), fs, hok, all, i, seen, texts, todo, edges, {==}, {==}, ht, he)

# Lockstep simulation of Walk.go
# ------------------------------

def walk.sim.step.join(+p: Nat, +fs: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>,
  +i: U32, +seen1: Tr.Tree<Maybe<&2, Bool>>, +rest: List<&2, U32>, +w1n: R.Walk, +w2n: R.Walk,
  r1: Step.Res(fs, all, i, seen1, rest, w1n),
  r2: Step.Res(fs, all, i, seen1, rest, w2n),
  ih: @+w1: R.Walk -> @+w2: R.Walk ->
    @+hs: {Walk.seen(w1) == Walk.seen(w2) : Tr.Tree<Maybe<&2, Bool>>} ->
    @+htd: {Walk.todo(w1) == Walk.todo(w2) : List<&2, U32>} ->
    @+h1t: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w1)) == True{} : Bool} ->
    @+h1e: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w1)) == True{} : Bool} ->
    @+h2t: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w2)) == True{} : Bool} ->
    @+h2e: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w2)) == True{} : Bool} ->
    Ta.Both<{Walk.seen(R.Walk.go(p, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(p, w2, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>},
      {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(p, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>)
  -> Ta.Both<{Walk.seen(R.Walk.go(p, w1n, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(p, w2n, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>},
      {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(p, w1n, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>:
  Ta.Both{+hs1, Ta.Both{+htd1, Ta.Both{+ht1n, +he1n}}} = r1
  Ta.Both{+hs2, Ta.Both{+htd2, Ta.Both{+ht2n, +he2n}}} = r2
  ih(w1n, w2n,
    Equal.trans(Tr.Tree<Maybe<&2, Bool>>, Walk.seen(w1n), seen1, Walk.seen(w2n), hs1, Equal.sym(Tr.Tree<Maybe<&2, Bool>>, Walk.seen(w2n), seen1, hs2)),
    Equal.trans(List<&2, U32>, Walk.todo(w1n), List.append(&2, U32, R.Edges.of(R.Memo.of(fs), all, i), rest), Walk.todo(w2n), htd1, Equal.sym(List<&2, U32>, Walk.todo(w2n), List.append(&2, U32, R.Edges.of(R.Memo.of(fs), all, i), rest), htd2)),
    ht1n, he1n, ht2n, he2n)

def walk.sim.step(met: Bool, +p: Nat, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  +i: U32, +seen: Tr.Tree<Maybe<&2, Bool>>, +texts1: Tr.Tree<Maybe<&2, X.Bytes>>, +texts2: Tr.Tree<Maybe<&2, X.Bytes>>, +rest: List<&2, U32>, +edges1: Tr.Tree<Maybe<&2, List<&2, U32>>>, +edges2: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +ht1: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts1) == True{} : Bool},
  +he1: {Edges.ok(R.Memo.of(fs), all, edges1) == True{} : Bool},
  +ht2: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, texts2) == True{} : Bool},
  +he2: {Edges.ok(R.Memo.of(fs), all, edges2) == True{} : Bool},
  ih: @+w1: R.Walk -> @+w2: R.Walk ->
    @+hs: {Walk.seen(w1) == Walk.seen(w2) : Tr.Tree<Maybe<&2, Bool>>} ->
    @+htd: {Walk.todo(w1) == Walk.todo(w2) : List<&2, U32>} ->
    @+h1t: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w1)) == True{} : Bool} ->
    @+h1e: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w1)) == True{} : Bool} ->
    @+h2t: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w2)) == True{} : Bool} ->
    @+h2e: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w2)) == True{} : Bool} ->
    Ta.Both<{Walk.seen(R.Walk.go(p, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(p, w2, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>},
      {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(p, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>)
  -> Ta.Both<{Walk.seen(R.Walk.go(p, R.Walk.at(met, i, R.Walk{seen, texts1, rest, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all), Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) ==
              Walk.seen(R.Walk.go(p, R.Walk.at(met, i, R.Walk{seen, texts2, rest, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all), Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>},
      {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(p, R.Walk.at(met, i, R.Walk{seen, texts1, rest, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all), Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>:
  match met:
    case True{}:
      ih(R.Walk{seen, texts1, rest, edges1}, R.Walk{seen, texts2, rest, edges2}, {==}, {==}, ht1, he1, ht2, he2)
    case False{}:
      +seen1 = Tr.Tree.add(~Bool, seen, i, True{})
      +w1n = R.Walk.step(Tr.Tree.get(~List<&2, U32>, edges1, i), i, R.Walk{seen1, texts1, rest, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)
      +w2n = R.Walk.step(Tr.Tree.get(~List<&2, U32>, edges2, i), i, R.Walk{seen1, texts2, rest, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)
      walk.sim.step.join(p, fs, all, i, seen1, rest, w1n, w2n,
        step.good.go(Tr.Tree.get(~List<&2, U32>, edges1, i), fs, hok, all, i, seen1, texts1, rest, edges1, {==}, ht1, he1),
        step.good.go(Tr.Tree.get(~List<&2, U32>, edges2, i), fs, hok, all, i, seen1, texts2, rest, edges2, {==}, ht2, he2), ih)

def is_nil_u32(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def head_u32(xs: List<&2, U32>, d: U32) -> U32:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def tail_u32(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def walk.sim.go(n: Nat, +fs: List<&2, R.Scan>, +hok: {Mb.Files.ok(fs, 0, 0) == True{} : Bool}, +all: Nm.Trie<X.Pack>,
  w1: R.Walk, w2: R.Walk,
  +hs: {Walk.seen(w1) == Walk.seen(w2) : Tr.Tree<Maybe<&2, Bool>>},
  +htd: {Walk.todo(w1) == Walk.todo(w2) : List<&2, U32>},
  +ht1: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w1)) == True{} : Bool},
  +he1: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w1)) == True{} : Bool},
  +ht2: {Texts.ok(Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all, Walk.texts(w2)) == True{} : Bool},
  +he2: {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(w2)) == True{} : Bool})
  -> Ta.Both<{Walk.seen(R.Walk.go(n, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(n, w2, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>},
      {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(n, w1, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>:
  match n w1 w2:
    case 0n _ _:
      Ta.Both{hs, he1}
    case 1n+p R.Walk{+seen1, +texts1, Nil{}, +edges1} R.Walk{+seen2, +texts2, Nil{}, +edges2}:
      Ta.Both{hs, he1}
    case 1n+p R.Walk{+seen1, +texts1, Nil{}, +edges1} R.Walk{+seen2, +texts2, Con{i2, r2}, +edges2}:
      Np.ft(Ta.Both<{seen1 == Walk.seen(R.Walk.go(1n+p, R.Walk{seen2, texts2, Con{i2, r2}, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>}, {Edges.ok(R.Memo.of(fs), all, edges1) == True{} : Bool}>,
        Equal.cong(List<&2, U32>, Bool, z => is_nil_u32(z), Con{i2, r2}, Nil{}, Equal.sym(List<&2, U32>, Nil{}, Con{i2, r2}, htd)))
    case 1n+p R.Walk{+seen1, +texts1, Con{i1, r1}, +edges1} R.Walk{+seen2, +texts2, Nil{}, +edges2}:
      Np.ft(Ta.Both<{Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == seen2 : Tr.Tree<Maybe<&2, Bool>>}, {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>,
        Equal.cong(List<&2, U32>, Bool, z => is_nil_u32(z), Con{i1, r1}, Nil{}, htd))
    case 1n++p R.Walk{+seen1, +texts1, Con{+i1, +r1}, +edges1} R.Walk{+seen2, +texts2, Con{+i2, +r2}, +edges2}:
      +ei = Equal.cong(List<&2, U32>, U32, z => head_u32(z, i1), Con{i1, r1}, Con{i2, r2}, htd)
      +er = Equal.cong(List<&2, U32>, List<&2, U32>, z => tail_u32(z), Con{i1, r1}, Con{i2, r2}, htd)
      %hs : Ta.Both<{Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(1n+p, R.Walk{_, texts2, Con{i2, r2}, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>}, {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>
      %ei : Ta.Both<{Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts2, Con{_, r2}, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>}, {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>
      %er : Ta.Both<{Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) == Walk.seen(R.Walk.go(1n+p, R.Walk{seen1, texts2, Con{i1, _}, edges2}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all)) : Tr.Tree<Maybe<&2, Bool>>}, {Edges.ok(R.Memo.of(fs), all, Walk.edges_tab(R.Walk.go(1n+p, R.Walk{seen1, texts1, Con{i1, r1}, edges1}, Memo.b(R.Memo.of(fs)), Memo.files(R.Memo.of(fs)), all))) == True{} : Bool}>
      walk.sim.step(Maybe.is_some(&2, Bool, Tr.Tree.get(~Bool, seen1, i1)), p, fs, hok, all, i1, seen1, texts1, texts2, r1, edges1, edges2, ht1, he1, ht2, he2,
        +wa => +wb => +hsa => +htda => +h1ta => +h1ea => +h2ta => +h2ea => walk.sim.go(p, fs, hok, all, wa, wb, hsa, htda, h1ta, h1ea, h2ta, h2ea))

# Main Reach.with theorem for S.kept_asks_as_fresh
# ----------------------------------------------

def reached.keep.eq(w1: R.Walk, w2: R.Walk, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs: List<&2, R.Scan>,
  hseen: {Walk.seen(w1) == Walk.seen(w2) : Tr.Tree<Maybe<&2, Bool>>})
  -> {R.Reached.keep(R.Reached.of(w1, b, files, fs)) == R.Reached.keep(R.Reached.of(w2, b, files, fs)) : Nm.Trie<List<&2, U32>>}:
  match w1 w2:
    case R.Walk{+s1, _, _, _} R.Walk{+s2, _, _, _}:
      Equal.cong(Tr.Tree<Maybe<&2, Bool>>, Nm.Trie<List<&2, U32>>, s => R.Keep.of(fs, 0, s, Nm.Trie.empty{}), s1, s2, hseen)

def reached.memo.good.go(w: R.Walk, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>,
  +hok: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool},
  +he: {Edges.ok(R.Memo.of(L.Steps.scans(ss)), all, Walk.edges_tab(w)) == True{} : Bool})
  -> {R.Memo.ok(R.Reached.m(R.Reached.of(w, Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss)))) == True{} : Bool} &
     S.Memo.Good(Some{R.Reached.m(R.Reached.of(w, Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss)))}, ss, all):
  match w:
    case R.Walk{_, _, _, +edges}:
      (hok, (hok, ({==}, +i => edges.ok.to_good(R.Memo.of(L.Steps.scans(ss)), all, edges, he, i))))

def reach.good.of.fin(+ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +hmok: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool},
  sim: Ta.Both<{Walk.seen(R.Walk.go(1000000000n, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, R.Ids.of(roots, R.Known.decls(Memo.b(R.Memo.of(L.Steps.scans(ss)))), Nil{}), edges}, Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), all)) ==
                Walk.seen(R.Walk.go(1000000000n, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, R.Ids.of(roots, R.Known.decls(Memo.b(R.Memo.of(L.Steps.scans(ss)))), Nil{}), Tr.Tree.none{}}, Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), all)) : Tr.Tree<Maybe<&2, Bool>>},
        {Edges.ok(R.Memo.of(L.Steps.scans(ss)), all, Walk.edges_tab(R.Walk.go(1000000000n, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, R.Ids.of(roots, R.Known.decls(Memo.b(R.Memo.of(L.Steps.scans(ss)))), Nil{}), edges}, Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), all))) == True{} : Bool}>)
  -> {R.Reached.keep(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots)) ==
      R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
     ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots))) == True{} : Bool} &
       S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots))}, ss, all)):
  Ta.Both{+hseen, +hen} = sim
  +fs = L.Steps.scans(ss)
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  +todo0 = R.Ids.of(roots, R.Known.decls(b), Nil{})
  +w1 : R.Walk = R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, todo0, edges}
  +w2 : R.Walk = R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, todo0, Tr.Tree.none{}}
  (reached.keep.eq(R.Walk.go(1000000000n, w1, b, files, all), R.Walk.go(1000000000n, w2, b, files, all), b, files, fs, hseen),
    reached.memo.good.go(R.Walk.go(1000000000n, w1, b, files, all), ss, all, hmok, hen))

def reach.good.of(+ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +hmok: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool},
  +he1: {Edges.ok(R.Memo.of(L.Steps.scans(ss)), all, edges) == True{} : Bool})
  -> {R.Reached.keep(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots)) ==
      R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
     ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots))) == True{} : Bool} &
       S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges}, all, roots))}, ss, all)):
  +fs = L.Steps.scans(ss)
  +b = Memo.b(R.Memo.of(fs))
  +todo0 = R.Ids.of(roots, R.Known.decls(b), Nil{})
  +w1 : R.Walk = R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, todo0, edges}
  +w2 : R.Walk = R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, todo0, Tr.Tree.none{}}
  +hok = Mb.memo.ok.files(fs, hmok)
  reach.good.of.fin(ss, all, roots, edges, hmok, walk.sim.go(1000000000n, fs, hok, all, w1, w2, {==}, {==}, {==}, he1, {==}, {==}))

def reach.good(m: R.Memo, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>,
  g: S.Memo.Good(Some{m}, ss, all))
  -> {R.Reached.keep(R.Reach.with(m, all, roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
     ({R.Memo.ok(R.Reached.m(R.Reach.with(m, all, roots))) == True{} : Bool} &
       S.Memo.Good(Some{R.Reached.m(R.Reach.with(m, all, roots))}, ss, all)):
  match m:
    case R.Memo{+b, +files, +fs0, +edges}:
      (+hmok, (+hmeq, he_good)) = g
      +he1 = edges.ok.of_good(R.Memo.of(L.Steps.scans(ss)), all, edges, he_good)
      +eb = Equal.cong(R.Memo, R.Known, z => Memo.b(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +efiles = Equal.cong(R.Memo, Tr.Tree<Maybe<&2, R.Scan>>, z => Memo.files(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +efs = Equal.cong(R.Memo, List<&2, R.Scan>, z => Memo.fs(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +hmok0 : {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool} = (%hmeq : {R.Memo.ok(_) == True{} : Bool}; hmok)
      %Equal.sym(R.Known, b, Memo.b(R.Memo.of(L.Steps.scans(ss))), eb) :
        {R.Reached.keep(R.Reach.with(R.Memo{_, files, fs0, edges}, all, roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
        ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo{_, files, fs0, edges}, all, roots))) == True{} : Bool} &
          S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo{_, files, fs0, edges}, all, roots))}, ss, all))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, files, Memo.files(R.Memo.of(L.Steps.scans(ss))), efiles) :
        {R.Reached.keep(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), _, fs0, edges}, all, roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
        ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), _, fs0, edges}, all, roots))) == True{} : Bool} &
          S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), _, fs0, edges}, all, roots))}, ss, all))
      %Equal.sym(List<&2, R.Scan>, fs0, L.Steps.scans(ss), efs) :
        {R.Reached.keep(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), _, edges}, all, roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
        ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), _, edges}, all, roots))) == True{} : Bool} &
          S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo{Memo.b(R.Memo.of(L.Steps.scans(ss))), Memo.files(R.Memo.of(L.Steps.scans(ss))), _, edges}, all, roots))}, ss, all))
      reach.good.of(ss, all, roots, edges, hmok0, he1)

def reached.of.ok(w: R.Walk, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs: List<&2, R.Scan>)
  -> {R.Memo.ok(R.Reached.m(R.Reached.of(w, b, files, fs))) == R.Known.ok(b) : Bool}:
  match w:
    case R.Walk{_, _, _, _}:
      {==}

def reach.fresh.good.fin(+ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>,
  r: {R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<List<&2, U32>>} &
     ({R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))) == True{} : Bool} &
       S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))}, ss, all)))
  -> S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))}, ss, all):
  (_, (_, mg)) = r
  mg

def reach.fresh.good(+ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, X.Bytes>,
  +hmok: {R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))) == True{} : Bool})
  -> S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))}, ss, all):
  +fs = L.Steps.scans(ss)
  +b = Memo.b(R.Memo.of(fs))
  +files = Memo.files(R.Memo.of(fs))
  +todo0 = R.Ids.of(roots, R.Known.decls(b), Nil{})
  +w0 = R.Walk.go(1000000000n, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, todo0, Tr.Tree.none{}}, b, files, all)
  +hmok0 = Equal.trans(Bool, R.Known.ok(b), R.Memo.ok(R.Reached.m(R.Reached.of(w0, b, files, fs))), True{},
    Equal.sym(Bool, R.Memo.ok(R.Reached.m(R.Reached.of(w0, b, files, fs))), R.Known.ok(b), reached.of.ok(w0, b, files, fs)), hmok)
  reach.fresh.good.fin(ss, all, roots, reach.good.of(ss, all, roots, Tr.Tree.none{}, hmok0, {==}))
