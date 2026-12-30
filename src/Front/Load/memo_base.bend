import Base
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/numop.bend as Q
import ../../Compiler/Names/impl.bend as Nm
import ../Text/impl.bend as X
import ../Term/impl.bend as T
import ../Parse/state.bend as S
import ./index.bend as I
import ./reach.bend as R
import ../../Shared/tree.bend as Tr
import ../../Shared/proofs/tree.bend as Tl
import ../../Shared/proofs/order_inc.bend as Oi
import ../../Shared/proofs/half.bend as H
import ../../Shared/proofs/order.bend as Ord

# Memo structure under non-overflow
# =================================
#
# Range.ok and Files.ok characterize R.Known.ok without carrying tables, giving clean disjointness
# and key-to-scan correspondence for R.Known.files and R.Files.tab.

type Ex<-A: Data, -B: A -> Type> is Type:
  Ex{+x: A, y: B(x)}

def Range.ok(xs: List<&2, I.Item>, +i: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, r}:
      Bool.and(U32.is_lt(i, 4294967295), Range.ok(r, U32.add(i, 1)))

def Files.ok(fs: List<&2, R.Scan>, +f: U32, +i: U32) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{R.Scan{_, _, _, +xs, _}, r}:
      Bool.and(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, i), Files.ok(r, U32.add(f, 1), U32.add(i, U32.from_nat(List.length(&2, I.Item, xs))))))

def bool.and_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Known.refs(b: R.Known) -> Tr.Tree<Maybe<&2, R.Ref>>:
  match b:
    case R.Known{_, refs, _, _}:
      refs

def add.n(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known)
  -> {R.Known.n(R.Known.add(f, first, ns, al, xs, end, b)) == U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))) : U32}:
  match xs b:
    case Nil{} R.Known{_, _, +n, _}:
      Equal.sym(U32, U32.add(n, 0), n, H.u32.add.zero(n))
    case Con{I.Item{+at, ds}, +r} R.Known{decls, refs, +n, ok}:
      Equal.trans(U32,
        R.Known.n(R.Known.add(f, first, ns, al, r, end, R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))})),
        U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r))),
        U32.add(n, U32.from_nat(1n+List.length(&2, I.Item, r))),
        add.n(f, first, ns, al, r, end, R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}),
        Oi.u32.add_succ(n, List.length(&2, I.Item, r)))

def add.ok.eq(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known)
  -> {R.Known.ok(R.Known.add(f, first, ns, al, xs, end, b)) == Bool.and(R.Known.ok(b), Range.ok(xs, R.Known.n(b))) : Bool}:
  match xs b:
    case Nil{} R.Known{_, _, _, +ok}:
      Equal.sym(Bool, Bool.and(ok, True{}), ok, K.and.t(ok))
    case Con{I.Item{+at, ds}, +r} R.Known{decls, refs, +n, +ok}:
      Equal.trans(Bool,
        R.Known.ok(R.Known.add(f, first, ns, al, r, end, R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))})),
        Bool.and(Bool.and(ok, U32.is_lt(n, 4294967295)), Range.ok(r, U32.add(n, 1))),
        Bool.and(ok, Bool.and(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)))),
        add.ok.eq(f, first, ns, al, r, end, R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}),
        bool.and_assoc(ok, U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1))))

def files.ok.eq(fs: List<&2, R.Scan>, +f: U32, b: R.Known)
  -> {R.Known.ok(R.Known.files(fs, f, b)) == Bool.and(R.Known.ok(b), Files.ok(fs, f, R.Known.n(b))) : Bool}:
  match fs b:
    case Nil{} R.Known{_, _, _, +ok}:
      Equal.sym(Bool, Bool.and(ok, True{}), ok, K.and.t(ok))
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +r} R.Known{+decls, +refs, +n, +ok}:
      +b1 = R.Known.add(f, n, ns, al, xs, end, R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f, 4294967295))})
      +en = add.n(f, n, ns, al, xs, end, R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f, 4294967295))})
      +eok = add.ok.eq(f, n, ns, al, xs, end, R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f, 4294967295))})
      Equal.trans(Bool,
        R.Known.ok(R.Known.files(r, U32.add(f, 1), b1)),
        Bool.and(R.Known.ok(b1), Files.ok(r, U32.add(f, 1), R.Known.n(b1))),
        Bool.and(ok, Bool.and(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))))),
        files.ok.eq(r, U32.add(f, 1), b1),
        (%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {Bool.and(R.Known.ok(b1), Files.ok(r, U32.add(f, 1), _)) == Bool.and(ok, Bool.and(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))))) : Bool};
          %Equal.sym(Bool, R.Known.ok(b1), Bool.and(Bool.and(ok, U32.is_lt(f, 4294967295)), Range.ok(xs, n)), eok) : {Bool.and(_, Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))) == Bool.and(ok, Bool.and(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))))) : Bool};
          Equal.trans(Bool,
            Bool.and(Bool.and(Bool.and(ok, U32.is_lt(f, 4294967295)), Range.ok(xs, n)), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))),
            Bool.and(Bool.and(ok, U32.is_lt(f, 4294967295)), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))))),
            Bool.and(ok, Bool.and(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))))),
            bool.and_assoc(Bool.and(ok, U32.is_lt(f, 4294967295)), Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))),
            bool.and_assoc(ok, U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))))))))

def memo.ok.files(+fs: List<&2, R.Scan>, h: {R.Memo.ok(R.Memo.of(fs)) == True{} : Bool}) -> {Files.ok(fs, 0, 0) == True{} : Bool}:
  %files.ok.eq(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}}) : {_ == True{} : Bool}
  h

# Monotonicity and non-interference of Range.ok and Files.ok
# ----------------------------------------------------------

def range.le(xs: List<&2, I.Item>, +i: U32, +h: {Range.ok(xs, i) == True{} : Bool}) -> {U32.is_le(i, U32.add(i, U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool}:
  match xs:
    case Nil{}:
      %Equal.sym(U32, U32.add(i, 0), i, H.u32.add.zero(i)) : {U32.is_le(i, _) == True{} : Bool}
      Oi.u32.le_refl(i)
    case Con{_, +r}:
      +hl = K.and.l(U32.is_lt(i, 4294967295), Range.ok(r, U32.add(i, 1)), h)
      +hr = K.and.r(U32.is_lt(i, 4294967295), Range.ok(r, U32.add(i, 1)), h)
      %Oi.u32.add_succ(i, List.length(&2, I.Item, r)) : {U32.is_le(i, _) == True{} : Bool}
      Ord.le.trans(i, U32.add(i, 1), U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))),
        Ord.lt.le(i, U32.add(i, 1), Oi.u32.lt_inc(i, hl)), range.le(r, U32.add(i, 1), hr))

def add.ref.lt(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known, +k: U32,
  +hok: {Range.ok(xs, R.Known.n(b)) == True{} : Bool}, +hlt: {U32.is_lt(k, R.Known.n(b)) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, xs, end, b)), k) == Tr.Tree.get(~R.Ref, Known.refs(b), k) : Maybe<&2, R.Ref>}:
  match xs b:
    case Nil{} _:
      {==}
    case Con{I.Item{+at, ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hl = K.and.l(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +hr = K.and.r(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +b1 : R.Known = R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      Equal.trans(Maybe<&2, R.Ref>,
        Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, r, end, b1)), k),
        Tr.Tree.get(~R.Ref, Known.refs(b1), k),
        Tr.Tree.get(~R.Ref, refs, k),
        add.ref.lt(f, first, ns, al, r, end, b1, k, hr, Q.lt.trans(k, n, U32.add(n, 1), hlt, Oi.u32.lt_inc(n, hl))),
        Tl.get.other(~R.Ref, refs, n, k, R.Ref{f, at, R.Items.next(r, end), first}, Oi.u32.ne_gt(n, k, hlt)))

def add.ref.ge(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known, +k: U32,
  +hok: {Range.ok(xs, R.Known.n(b)) == True{} : Bool}, +hge: {U32.is_le(U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))), k) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, xs, end, b)), k) == Tr.Tree.get(~R.Ref, Known.refs(b), k) : Maybe<&2, R.Ref>}:
  match xs b:
    case Nil{} _:
      {==}
    case Con{I.Item{+at, ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hl = K.and.l(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +hr = K.and.r(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +hge1 = {(%Equal.sym(U32, U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(n, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(n, List.length(&2, I.Item, r))) : {U32.is_le(_, k) == True{} : Bool}; hge) : {U32.is_le(U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r))), k) == True{} : Bool}}
      +nlt = Q.lt.le.trans(n, U32.add(n, 1), k, Oi.u32.lt_inc(n, hl), Ord.le.trans(U32.add(n, 1), U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r))), k, range.le(r, U32.add(n, 1), hr), hge1))
      +b1 : R.Known = R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      Equal.trans(Maybe<&2, R.Ref>,
        Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, r, end, b1)), k),
        Tr.Tree.get(~R.Ref, Known.refs(b1), k),
        Tr.Tree.get(~R.Ref, refs, k),
        add.ref.ge(f, first, ns, al, r, end, b1, k, hr, hge1),
        Tl.get.other(~R.Ref, refs, n, k, R.Ref{f, at, R.Items.next(r, end), first}, Q.lt.ne(n, k, nlt)))

def files.le(fs: List<&2, R.Scan>, +f: U32, b: R.Known, +hok: {Files.ok(fs, f, R.Known.n(b)) == True{} : Bool})
  -> {U32.is_le(R.Known.n(b), R.Known.n(R.Known.files(fs, f, b))) == True{} : Bool}:
  match fs b:
    case Nil{} R.Known{_, _, +n, _}:
      Oi.u32.le_refl(n)
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +r} R.Known{+decls, +refs, +n, +ok}:
      +h2 = K.and.r(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrng = K.and.l(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +hrem = K.and.r(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +b0 : R.Known = R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f, 4294967295))}
      +b1 = R.Known.add(f, n, ns, al, xs, end, b0)
      +en = add.n(f, n, ns, al, xs, end, b0)
      +hle1 = {(%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {U32.is_le(n, _) == True{} : Bool}; range.le(xs, n, hrng)) : {U32.is_le(n, R.Known.n(b1)) == True{} : Bool}}
      +hrem1 = {(%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {Files.ok(r, U32.add(f, 1), _) == True{} : Bool}; hrem) : {Files.ok(r, U32.add(f, 1), R.Known.n(b1)) == True{} : Bool}}
      Ord.le.trans(n, R.Known.n(b1), R.Known.n(R.Known.files(r, U32.add(f, 1), b1)), hle1, files.le(r, U32.add(f, 1), b1, hrem1))

def files.ref.lt(fs: List<&2, R.Scan>, +f: U32, b: R.Known, +k: U32,
  +hok: {Files.ok(fs, f, R.Known.n(b)) == True{} : Bool}, +hlt: {U32.is_lt(k, R.Known.n(b)) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, Known.refs(R.Known.files(fs, f, b)), k) == Tr.Tree.get(~R.Ref, Known.refs(b), k) : Maybe<&2, R.Ref>}:
  match fs b:
    case Nil{} _:
      {==}
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +r} R.Known{+decls, +refs, +n, +ok}:
      +h2 = K.and.r(U32.is_lt(f, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrng = K.and.l(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +hrem = K.and.r(Range.ok(xs, n), Files.ok(r, U32.add(f, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +b0 : R.Known = R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f, 4294967295))}
      +b1 = R.Known.add(f, n, ns, al, xs, end, b0)
      +en = add.n(f, n, ns, al, xs, end, b0)
      +hle1 = {(%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {U32.is_le(n, _) == True{} : Bool}; range.le(xs, n, hrng)) : {U32.is_le(n, R.Known.n(b1)) == True{} : Bool}}
      +hrem1 = {(%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {Files.ok(r, U32.add(f, 1), _) == True{} : Bool}; hrem) : {Files.ok(r, U32.add(f, 1), R.Known.n(b1)) == True{} : Bool}}
      Equal.trans(Maybe<&2, R.Ref>,
        Tr.Tree.get(~R.Ref, Known.refs(R.Known.files(r, U32.add(f, 1), b1)), k),
        Tr.Tree.get(~R.Ref, Known.refs(b1), k),
        Tr.Tree.get(~R.Ref, refs, k),
        files.ref.lt(r, U32.add(f, 1), b1, k, hrem1, Q.lt.le.trans(k, n, R.Known.n(b1), hlt, hle1)),
        add.ref.lt(f, n, ns, al, xs, end, b0, k, hrng, hlt))

def files.tab.lt(fs: List<&2, R.Scan>, +f0: U32, +i0: U32, +t: Tr.Tree<Maybe<&2, R.Scan>>, +f: U32,
  +hok: {Files.ok(fs, f0, i0) == True{} : Bool}, +hlt: {U32.is_lt(f, f0) == True{} : Bool})
  -> {Tr.Tree.get(~R.Scan, R.Files.tab(fs, f0, t), f) == Tr.Tree.get(~R.Scan, t, f) : Maybe<&2, R.Scan>}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +r}:
      +hf = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Range.ok(xs, i0), Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Range.ok(xs, i0), Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrem = K.and.r(Range.ok(xs, i0), Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +s : R.Scan = R.Scan{p, ns, al, xs, end}
      Equal.trans(Maybe<&2, R.Scan>,
        Tr.Tree.get(~R.Scan, R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t, f0, s)), f),
        Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s), f),
        Tr.Tree.get(~R.Scan, t, f),
        files.tab.lt(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))), Tr.Tree.add(~R.Scan, t, f0, s), f, hrem, Q.lt.trans(f, f0, U32.add(f0, 1), hlt, Oi.u32.lt_inc(f0, hf))),
        Tl.get.other(~R.Scan, t, f0, f, s, Oi.u32.ne_gt(f0, f, hlt)))

# What Known.add puts inside [n, n + len(xs)): Ref.f == f and Ref.first == first
# -----------------------------------------------------------------------------

def Ref.owns(m: Maybe<&2, R.Ref>, f: U32, first: U32) -> Type:
  match m:
    case None{}:
      Empty
    case Some{R.Ref{rf, _, _, rfirst}}:
      {rf == f : U32} & {rfirst == first : U32}

def add.ref.in.go(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, +at: U32, +ds: List<&2, I.Decl>, +r: List<&2, I.Item>, +end: U32,
  +decls: R.Decls(), +refs: Tr.Tree<Maybe<&2, R.Ref>>, +n: U32, +ok: Bool, +k: U32,
  e: Either<{n == k : U32}, {U32.is_lt(n, k) == True{} : Bool}>,
  +hl: {U32.is_lt(n, 4294967295) == True{} : Bool}, +hr: {Range.ok(r, U32.add(n, 1)) == True{} : Bool},
  +hlt: {U32.is_lt(k, U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool},
  ih: @+b1: R.Known -> @+hr1: {Range.ok(r, R.Known.n(b1)) == True{} : Bool} -> @+hge1: {U32.is_le(R.Known.n(b1), k) == True{} : Bool} -> @+hlt1: {U32.is_lt(k, U32.add(R.Known.n(b1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool} -> Ref.owns(Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, r, end, b1)), k), f, first))
  -> Ref.owns(Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, r, end, R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))})), k), f, first):
  match e:
    case Inl{+eq}:
      +b1 : R.Known = R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      +klt = {(%eq : {U32.is_lt(_, U32.add(n, 1)) == True{} : Bool}; Oi.u32.lt_inc(n, hl)) : {U32.is_lt(k, U32.add(n, 1)) == True{} : Bool}}
      %Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, r, end, b1)), k), Tr.Tree.get(~R.Ref, Known.refs(b1), k), add.ref.lt(f, first, ns, al, r, end, b1, k, hr, klt)) : Ref.owns(_, f, first)
      %eq : Ref.owns(Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), _), f, first)
      %Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), n), Some{R.Ref{f, at, R.Items.next(r, end), first}}, Tl.get.same(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first})) : Ref.owns(_, f, first)
      ({==}, {==})
    case Inr{lt}:
      ih(R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}, hr, Oi.u32.lt_to_le_inc(n, k, hl, lt), hlt)

def add.ref.in(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, S.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known, +k: U32,
  +hok: {Range.ok(xs, R.Known.n(b)) == True{} : Bool}, +hge: {U32.is_le(R.Known.n(b), k) == True{} : Bool}, +hlt: {U32.is_lt(k, U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool})
  -> Ref.owns(Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f, first, ns, al, xs, end, b)), k), f, first):
  match xs b:
    case Nil{} R.Known{_, _, +n, _}:
      +hlt0 = {(%H.u32.add.zero(n) : {U32.is_lt(k, _) == True{} : Bool}; hlt) : {U32.is_lt(k, n) == True{} : Bool}}
      K.ff(Ref.owns(Tr.Tree.get(~R.Ref, Known.refs(b), k), f, first), Equal.trans(Bool, False{}, U32.is_lt(k, n), True{}, Equal.sym(Bool, U32.is_lt(k, n), False{}, Q.le.not(n, k, hge)), hlt0))
    case Con{I.Item{+at, +ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hl = K.and.l(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +hr = K.and.r(U32.is_lt(n, 4294967295), Range.ok(r, U32.add(n, 1)), hok)
      +hlt1 = {(%Equal.sym(U32, U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(n, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(n, List.length(&2, I.Item, r))) : {U32.is_lt(k, _) == True{} : Bool}; hlt) : {U32.is_lt(k, U32.add(U32.add(n, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool}}
      add.ref.in.go(f, first, ns, al, at, ds, r, end, decls, refs, n, ok, k, Oi.u32.le_to_lt_or_eq(n, k, hge), hl, hr, hlt1,
        +b1 => +hr1 => +hge1 => +hlt2 => add.ref.in(f, first, ns, al, r, end, b1, k, hr1, hge1, hlt2))

# Key-to-scan correspondence: for every valid item k, its Ref points to its unique Scan in Files.tab,
# and every item in that Scan's [first, first + len(xs)) points to that same (f, first, Scan).
# ---------------------------------------------------------------------------------------------------

def Scan.xs(s: R.Scan) -> List<&2, I.Item>:
  match s:
    case R.Scan{_, _, _, xs, _}:
      xs

def Owns(-refs: Tr.Tree<Maybe<&2, R.Ref>>, -ftab: Tr.Tree<Maybe<&2, R.Scan>>, +fmax: U32, +nmax: U32, +f: U32, +first: U32, +s: R.Scan) -> Type:
  {U32.is_lt(f, fmax) == True{} : Bool} &
    ({U32.is_le(U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s)))), nmax) == True{} : Bool} &
      ({Tr.Tree.get(~R.Scan, ftab, f) == Some{s} : Maybe<&2, R.Scan>} &
        ({Range.ok(Scan.xs(s), first) == True{} : Bool} &
          (@+j: U32 -> @+hj1: {U32.is_le(first, j) == True{} : Bool} -> @+hj2: {U32.is_lt(j, U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} ->
            Ref.owns(Tr.Tree.get(~R.Ref, refs, j), f, first)))))

def Ref.Good(-refs: Tr.Tree<Maybe<&2, R.Ref>>, -ftab: Tr.Tree<Maybe<&2, R.Scan>>, +fmax: U32, +nmax: U32, +k: U32, m: Maybe<&2, R.Ref>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{R.Ref{f, _, _, first}}:
      Ex<R.Scan, +s =>
        ({U32.is_le(first, k) == True{} : Bool} &
          ({U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} &
            Owns(refs, ftab, fmax, nmax, f, first, s)))>

def Inv(-refs: Tr.Tree<Maybe<&2, R.Ref>>, +nmax: U32, -ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32) -> Type:
  (@+k: U32 -> @hlt: {U32.is_lt(k, nmax) == True{} : Bool} -> Ref.Good(refs, ftab, f0, nmax, k, Tr.Tree.get(~R.Ref, refs, k))) &
    (@+k: U32 -> @hge: {U32.is_le(nmax, k) == True{} : Bool} -> {Tr.Tree.get(~R.Ref, refs, k) == None{} : Maybe<&2, R.Ref>})

def owns.step(+b0: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p0: X.Bytes, +ns0: X.Bytes, +al0: List<&2, S.Alias>, +xs0: List<&2, I.Item>, +end0: U32,
  +f: U32, +first: U32, +s: R.Scan,
  +hf: {U32.is_lt(f0, 4294967295) == True{} : Bool}, +hrng: {Range.ok(xs0, R.Known.n(b0)) == True{} : Bool},
  ow: Owns(Known.refs(b0), ftab, f0, R.Known.n(b0), f, first, s))
  -> Owns(Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p0, ns0, al0, xs0, end0}), U32.add(f0, 1), R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), f, first, s):
  (+hflt, rest1) = ow
  (+hnb, rest2) = rest1
  (hget, rest3) = rest2
  (hr, hrefs) = rest3
  +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
  +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
  (Q.lt.trans(f, f0, U32.add(f0, 1), hflt, Oi.u32.lt_inc(f0, hf)),
    ((%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)) : {U32.is_le(U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s)))), _) == True{} : Bool};
        Ord.le.trans(U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s)))), R.Known.n(b0), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), hnb, range.le(xs0, R.Known.n(b0), hrng))),
      (Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, ftab, f0, s0), f), Tr.Tree.get(~R.Scan, ftab, f), Some{s},
          Tl.get.other(~R.Scan, ftab, f0, f, s0, Oi.u32.ne_gt(f0, f, hflt)), hget),
        (hr, +j => +hj1 => +hj2 =>
          (%Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Known.refs(b1), j), Tr.Tree.get(~R.Ref, Known.refs(b0), j),
              add.ref.lt(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0, j, hrng, Q.lt.le.trans(j, U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s)))), R.Known.n(b0), hj2, hnb))) : Ref.owns(_, f, first);
            hrefs(j, hj1, hj2))))))

def ref.good.step(+b0: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p0: X.Bytes, +ns0: X.Bytes, +al0: List<&2, S.Alias>, +xs0: List<&2, I.Item>, +end0: U32,
  +k: U32, m: Maybe<&2, R.Ref>,
  +hf: {U32.is_lt(f0, 4294967295) == True{} : Bool}, +hrng: {Range.ok(xs0, R.Known.n(b0)) == True{} : Bool},
  rg: Ref.Good(Known.refs(b0), ftab, f0, R.Known.n(b0), k, m))
  -> Ref.Good(Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p0, ns0, al0, xs0, end0}), U32.add(f0, 1), R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), k, m):
  match m:
    case None{}:
      Unit{}
    case Some{R.Ref{+f, _, _, +first}}:
      Ex{+s, (h1, (h2, ow))} = rg
      Ex{s, (h1, (h2, owns.step(b0, ftab, f0, p0, ns0, al0, xs0, end0, f, first, s, hf, hrng, ow)))}

def owns.new(+b0: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p0: X.Bytes, +ns0: X.Bytes, +al0: List<&2, S.Alias>, +xs0: List<&2, I.Item>, +end0: U32,
  +hf: {U32.is_lt(f0, 4294967295) == True{} : Bool}, +hrng: {Range.ok(xs0, R.Known.n(b0)) == True{} : Bool})
  -> Owns(Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p0, ns0, al0, xs0, end0}), U32.add(f0, 1), R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), f0, R.Known.n(b0), R.Scan{p0, ns0, al0, xs0, end0}):
  +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
  +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
  (Oi.u32.lt_inc(f0, hf),
    ((%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)) : {U32.is_le(U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), _) == True{} : Bool};
        Oi.u32.le_refl(U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))))),
      (Tl.get.same(~R.Scan, ftab, f0, s0),
        (hrng, +j => +hj1 => +hj2 => add.ref.in(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0, j, hrng, hj1, hj2)))))

def ref.good.new(-refs1: Tr.Tree<Maybe<&2, R.Ref>>, -ftab1: Tr.Tree<Maybe<&2, R.Scan>>, +fmax: U32, +nmax: U32, +k: U32, +f0: U32, +first0: U32, +s0: R.Scan, m: Maybe<&2, R.Ref>,
  ro: Ref.owns(m, f0, first0), +h1: {U32.is_le(first0, k) == True{} : Bool}, +h2: {U32.is_lt(k, U32.add(first0, U32.from_nat(List.length(&2, I.Item, Scan.xs(s0))))) == True{} : Bool},
  ow: Owns(refs1, ftab1, fmax, nmax, f0, first0, s0))
  -> Ref.Good(refs1, ftab1, fmax, nmax, k, m):
  match m:
    case None{}:
      Empty.absurd(Unit, ro)
    case Some{R.Ref{+rf, _, _, +rfirst}}:
      (ef, efirst) = ro
      %Equal.sym(U32, rf, f0, ef) : Ex<R.Scan, +s => ({U32.is_le(rfirst, k) == True{} : Bool} & ({U32.is_lt(k, U32.add(rfirst, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} & Owns(refs1, ftab1, fmax, nmax, _, rfirst, s)))>
      %Equal.sym(U32, rfirst, first0, efirst) : Ex<R.Scan, +s => ({U32.is_le(_, k) == True{} : Bool} & ({U32.is_lt(k, U32.add(_, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} & Owns(refs1, ftab1, fmax, nmax, f0, _, s)))>
      Ex{s0, (h1, (h2, ow))}

def inv.step.k(c: Bool, +b0: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p0: X.Bytes, +ns0: X.Bytes, +al0: List<&2, S.Alias>, +xs0: List<&2, I.Item>, +end0: U32,
  +k: U32, +hf: {U32.is_lt(f0, 4294967295) == True{} : Bool}, +hrng: {Range.ok(xs0, R.Known.n(b0)) == True{} : Bool},
  +hlt: {U32.is_lt(k, R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0))) == True{} : Bool},
  +ec: {U32.is_lt(k, R.Known.n(b0)) == c : Bool},
  ih: @+j: U32 -> @hl: {U32.is_lt(j, R.Known.n(b0)) == True{} : Bool} -> Ref.Good(Known.refs(b0), ftab, f0, R.Known.n(b0), j, Tr.Tree.get(~R.Ref, Known.refs(b0), j)))
  -> Ref.Good(Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p0, ns0, al0, xs0, end0}), U32.add(f0, 1), R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), k, Tr.Tree.get(~R.Ref, Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), k)):
  match c:
    case True{}:
      +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
      +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
      %Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Known.refs(b1), k), Tr.Tree.get(~R.Ref, Known.refs(b0), k), add.ref.lt(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0, k, hrng, ec)) : Ref.Good(Known.refs(b1), Tr.Tree.add(~R.Scan, ftab, f0, s0), U32.add(f0, 1), R.Known.n(b1), k, _)
      ref.good.step(b0, ftab, f0, p0, ns0, al0, xs0, end0, k, Tr.Tree.get(~R.Ref, Known.refs(b0), k), hf, hrng, ih(k, ec))
    case False{}:
      +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
      +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
      +hge = Oi.u32.lt_not_le(k, R.Known.n(b0), ec)
      +hlt0 = {(%add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0) : {U32.is_lt(k, _) == True{} : Bool}; hlt) : {U32.is_lt(k, U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0)))) == True{} : Bool}}
      ref.good.new(Known.refs(b1), Tr.Tree.add(~R.Scan, ftab, f0, s0), U32.add(f0, 1), R.Known.n(b1), k, f0, R.Known.n(b0), s0, Tr.Tree.get(~R.Ref, Known.refs(b1), k),
        add.ref.in(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0, k, hrng, hge, hlt0), hge, hlt0,
        owns.new(b0, ftab, f0, p0, ns0, al0, xs0, end0, hf, hrng))

def inv.step(+b0: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p0: X.Bytes, +ns0: X.Bytes, +al0: List<&2, S.Alias>, +xs0: List<&2, I.Item>, +end0: U32,
  +hf: {U32.is_lt(f0, 4294967295) == True{} : Bool}, +hrng: {Range.ok(xs0, R.Known.n(b0)) == True{} : Bool},
  iv: Inv(Known.refs(b0), R.Known.n(b0), ftab, f0))
  -> Inv(Known.refs(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), R.Known.n(R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)), Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p0, ns0, al0, xs0, end0}), U32.add(f0, 1)):
  (ih, he) = iv
  +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
  +en = add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0)
  (+k => hlt => inv.step.k(U32.is_lt(k, R.Known.n(b0)), b0, ftab, f0, p0, ns0, al0, xs0, end0, k, hf, hrng, hlt, {==}, ih),
   +k => +hge =>
     (%Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Known.refs(b1), k), Tr.Tree.get(~R.Ref, Known.refs(b0), k),
        add.ref.ge(f0, R.Known.n(b0), ns0, al0, xs0, end0, b0, k, hrng, (%en : {U32.is_le(_, k) == True{} : Bool}; hge))) : {_ == None{} : Maybe<&2, R.Ref>};
      he(k, Ord.le.trans(R.Known.n(b0), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), k, range.le(xs0, R.Known.n(b0), hrng), (%en : {U32.is_le(_, k) == True{} : Bool}; hge)))))

def inv.files(fs: List<&2, R.Scan>, +f0: U32, b: R.Known, +ftab: Tr.Tree<Maybe<&2, R.Scan>>,
  +hok: {Files.ok(fs, f0, R.Known.n(b)) == True{} : Bool}, iv: Inv(Known.refs(b), R.Known.n(b), ftab, f0))
  -> Ex<U32, +fend => Inv(Known.refs(R.Known.files(fs, f0, b)), R.Known.n(R.Known.files(fs, f0, b)), R.Files.tab(fs, f0, ftab), fend)>:
  match fs b:
    case Nil{} _:
      Ex{f0, iv}
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hf = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f0, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Range.ok(xs, n), Files.ok(r, U32.add(f0, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrng = K.and.l(Range.ok(xs, n), Files.ok(r, U32.add(f0, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +hrem = K.and.r(Range.ok(xs, n), Files.ok(r, U32.add(f0, 1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs)))), h2)
      +b0 : R.Known = R.Known{decls, refs, n, Bool.and(ok, U32.is_lt(f0, 4294967295))}
      +b1 = R.Known.add(f0, n, ns, al, xs, end, b0)
      +en = add.n(f0, n, ns, al, xs, end, b0)
      +hrem1 = {(%Equal.sym(U32, R.Known.n(b1), U32.add(n, U32.from_nat(List.length(&2, I.Item, xs))), en) : {Files.ok(r, U32.add(f0, 1), _) == True{} : Bool}; hrem) : {Files.ok(r, U32.add(f0, 1), R.Known.n(b1)) == True{} : Bool}}
      inv.files(r, U32.add(f0, 1), b1, Tr.Tree.add(~R.Scan, ftab, f0, R.Scan{p, ns, al, xs, end}), hrem1,
        inv.step(b0, ftab, f0, p, ns, al, xs, end, hf, hrng, iv))

def u32.lt_zero(-G: Type, k: U32, h: {U32.is_lt(k, 0) == True{} : Bool}) -> G:
  match k:
    case U32{+x}:
      K.lt.zero(G, Word.to_nat(32n, x), (%Equal.sym(Nat, Word.to_nat(32n, Word.zero(32n)), 0n, K.eq.nat(Word.to_nat(32n, Word.zero(32n)), 0n, {==})) : {Nat.is_lt(Word.to_nat(32n, x), _) == True{} : Bool}; Q.lt.nat(U32{x}, 0, h)))

def inv.base() -> Inv(Tr.Tree.none{}, 0, Tr.Tree.none{}, 0):
  (+k => hlt => u32.lt_zero(Ref.Good(Tr.Tree.none{}, Tr.Tree.none{}, 0, 0, k, None{}), k, hlt),
   +k => _ => {==})

def inv.all.go(c: Bool, +refs: Tr.Tree<Maybe<&2, R.Ref>>, +nmax: U32, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +fend: U32, +k: U32, ec: {U32.is_lt(k, nmax) == c : Bool}, iv: Inv(refs, nmax, ftab, fend))
  -> Ref.Good(refs, ftab, fend, nmax, k, Tr.Tree.get(~R.Ref, refs, k)):
  match c:
    case True{}:
      (ih, _) = iv
      ih(k, ec)
    case False{}:
      (_, he) = iv
      %Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, refs, k), None{}, he(k, Oi.u32.lt_not_le(k, nmax, ec))) : Ref.Good(refs, ftab, fend, nmax, k, _)
      Unit{}

def Ref.Info(-refs: Tr.Tree<Maybe<&2, R.Ref>>, -ftab: Tr.Tree<Maybe<&2, R.Scan>>, +k: U32, m: Maybe<&2, R.Ref>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{R.Ref{f, _, _, first}}:
      Ex<R.Scan, +s =>
        ({U32.is_le(first, k) == True{} : Bool} &
          ({U32.is_lt(k, U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} &
            ({Tr.Tree.get(~R.Scan, ftab, f) == Some{s} : Maybe<&2, R.Scan>} &
              ({Range.ok(Scan.xs(s), first) == True{} : Bool} &
                (@+j: U32 -> @+hj1: {U32.is_le(first, j) == True{} : Bool} -> @+hj2: {U32.is_lt(j, U32.add(first, U32.from_nat(List.length(&2, I.Item, Scan.xs(s))))) == True{} : Bool} ->
                  Ref.owns(Tr.Tree.get(~R.Ref, refs, j), f, first))))))>

def ref.good.info(-refs: Tr.Tree<Maybe<&2, R.Ref>>, -ftab: Tr.Tree<Maybe<&2, R.Scan>>, +fmax: U32, +nmax: U32, +k: U32, m: Maybe<&2, R.Ref>,
  rg: Ref.Good(refs, ftab, fmax, nmax, k, m))
  -> Ref.Info(refs, ftab, k, m):
  match m:
    case None{}:
      Unit{}
    case Some{R.Ref{_, _, _, _}}:
      Ex{+s, (h1, (h2, (_, (_, (hget, (hr, hrefs))))))} = rg
      Ex{s, (h1, (h2, (hget, (hr, hrefs))))}

def memo.refs_good.go(+refs: Tr.Tree<Maybe<&2, R.Ref>>, +nmax: U32, +ftab: Tr.Tree<Maybe<&2, R.Scan>>, +k: U32, r: Ex<U32, +fend => Inv(refs, nmax, ftab, fend)>)
  -> Ref.Info(refs, ftab, k, Tr.Tree.get(~R.Ref, refs, k)):
  match r:
    case Ex{+fend, iv}:
      ref.good.info(refs, ftab, fend, nmax, k, Tr.Tree.get(~R.Ref, refs, k),
        inv.all.go(U32.is_lt(k, nmax), refs, nmax, ftab, fend, k, {==}, iv))

def memo.refs_good(+fs: List<&2, R.Scan>, +hok: {Files.ok(fs, 0, 0) == True{} : Bool}, +k: U32)
  -> Ref.Info(Known.refs(R.Known.files(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}})), R.Files.tab(fs, 0, Tr.Tree.none{}), k, Tr.Tree.get(~R.Ref, Known.refs(R.Known.files(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}})), k)):
  memo.refs_good.go(Known.refs(R.Known.files(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}})), R.Known.n(R.Known.files(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}})), R.Files.tab(fs, 0, Tr.Tree.none{}), k,
    inv.files(fs, 0, R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}}, Tr.Tree.none{}, hok, inv.base()))

def known.ref_eq(b: R.Known, +k: U32) -> {R.Known.ref(b, k) == Tr.Tree.get(~R.Ref, Known.refs(b), k) : Maybe<&2, R.Ref>}:
  match b:
    case R.Known{_, _, _, _}:
      {==}
