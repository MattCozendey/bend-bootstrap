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
import ../../Shared/proofs/tree_key.bend as Tb
import ../../Shared/proofs/tree_all.bend as Ta
import ./memo_base.bend as Mb
import ./memo_walk.bend as Mw
import ../../Shared/tree.bend as Tr
import ../../Shared/proofs/tree.bend as Tl
import ../../Shared/proofs/order_inc.bend as Oi

# Memo.Good preservation across R.Memo.edit
# =========================================
#
# Proves that when Scans.hits == 1n, R.Known.ok == True, and Items.same == True,
# R.Memo.edit updates refs, files, fs, and edges to stay Good for the edited steps and texts.

# Items.same and Steps.scans.with
# -------------------------------

def decl.eq(a: I.Decl, b: I.Decl, +h: {R.Decl.is_eq(a, b) == True{} : Bool}) -> {a == b : I.Decl}:
  match a b:
    case I.Decl{+k, True{}} I.Decl{+j, True{}}:
      %Np.name.eq(k, j, h) : {I.Decl{k, True{}} == I.Decl{_, True{}} : I.Decl}
      {==}
    case I.Decl{+k, False{}} I.Decl{+j, False{}}:
      %Np.name.eq(k, j, h) : {I.Decl{k, False{}} == I.Decl{_, False{}} : I.Decl}
      {==}
    case I.Decl{k, True{}} I.Decl{j, False{}}:
      Np.ft({I.Decl{k, True{}} == I.Decl{j, False{}} : I.Decl}, h)
    case I.Decl{k, False{}} I.Decl{j, True{}}:
      Np.ft({I.Decl{k, False{}} == I.Decl{j, True{}} : I.Decl}, h)

def decls.eq.ok(a: List<&2, I.Decl>, b: List<&2, I.Decl>, ok: Bool, h: {R.Decls.is_eq.go(a, b, ok) == True{} : Bool}) -> {ok == True{} : Bool}:
  match a b ok:
    case _ _ True{}:
      {==}
    case Nil{} Nil{} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Nil{} Con{_, _} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Con{_, _} Nil{} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Con{_, _} Con{_, _} False{}:
      Np.ft({False{} == True{} : Bool}, h)

def decls.eq.go(a: List<&2, I.Decl>, b: List<&2, I.Decl>, ok: Bool, +h: {R.Decls.is_eq.go(a, b, ok) == True{} : Bool}) -> {a == b : List<&2, I.Decl>}:
  match a b ok:
    case Nil{} Nil{} False{}:
      Np.ft({Nil{} == Nil{} : List<&2, I.Decl>}, h)
    case Nil{} Con{e, q} False{}:
      Np.ft({Nil{} == Con{e, q} : List<&2, I.Decl>}, h)
    case Con{d, r} Nil{} False{}:
      Np.ft({Con{d, r} == Nil{} : List<&2, I.Decl>}, h)
    case Con{d, r} Con{e, q} False{}:
      Np.ft({Con{d, r} == Con{e, q} : List<&2, I.Decl>}, h)
    case Nil{} Nil{} True{}:
      {==}
    case Nil{} Con{e, q} True{}:
      Np.ft({Nil{} == Con{e, q} : List<&2, I.Decl>}, h)
    case Con{d, r} Nil{} True{}:
      Np.ft({Con{d, r} == Nil{} : List<&2, I.Decl>}, h)
    case Con{+d, +r} Con{+e, +q} True{}:
      +hd = decl.eq(d, e, decls.eq.ok(r, q, R.Decl.is_eq(d, e), h))
      +hr = decls.eq.go(r, q, R.Decl.is_eq(d, e), h)
      %hd : {Con{d, r} == Con{_, q} : List<&2, I.Decl>}
      Equal.cong(List<&2, I.Decl>, List<&2, I.Decl>, z => Con{d, z}, r, q, hr)

def decls.eq(a: List<&2, I.Decl>, b: List<&2, I.Decl>, +h: {R.Decls.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, I.Decl>}:
  decls.eq.go(a, b, True{}, h)

def items.same.ok(ys: List<&2, I.Item>, xs: List<&2, I.Item>, ok: Bool, h: {R.Items.same.go(ys, xs, ok) == True{} : Bool}) -> {ok == True{} : Bool}:
  match ys xs ok:
    case _ _ True{}:
      {==}
    case Nil{} Nil{} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Nil{} Con{_, _} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Con{I.Item{_, _}, _} Nil{} False{}:
      Np.ft({False{} == True{} : Bool}, h)
    case Con{I.Item{_, _}, _} Con{I.Item{_, _}, _} False{}:
      Np.ft({False{} == True{} : Bool}, h)

def items.same.tail(ys: List<&2, I.Item>, xs: List<&2, I.Item>, ok: Bool, h: {R.Items.same.go(ys, xs, ok) == True{} : Bool}) -> {R.Items.same(ys, xs) == True{} : Bool}:
  match ys xs ok:
    case _ _ True{}:
      h
    case Nil{} Nil{} False{}:
      Np.ft({R.Items.same(Nil{}, Nil{}) == True{} : Bool}, h)
    case Nil{} Con{x, q} False{}:
      Np.ft({R.Items.same(Nil{}, Con{x, q}) == True{} : Bool}, h)
    case Con{I.Item{a, ds}, r} Nil{} False{}:
      Np.ft({R.Items.same(Con{I.Item{a, ds}, r}, Nil{}) == True{} : Bool}, h)
    case Con{I.Item{a, ds}, r} Con{I.Item{b, es}, q} False{}:
      Np.ft({R.Items.same(Con{I.Item{a, ds}, r}, Con{I.Item{b, es}, q}) == True{} : Bool}, h)

def items.same.len(ys: List<&2, I.Item>, xs: List<&2, I.Item>, +h: {R.Items.same(ys, xs) == True{} : Bool})
  -> {List.length(&2, I.Item, ys) == List.length(&2, I.Item, xs) : Nat}:
  match ys xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{I.Item{_, _}, _}:
      Np.ft({0n == List.length(&2, I.Item, xs) : Nat}, h)
    case Con{I.Item{_, _}, _} Nil{}:
      Np.ft({List.length(&2, I.Item, ys) == 0n : Nat}, h)
    case Con{I.Item{_, +ds}, +r} Con{I.Item{_, +es}, +q}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, I.Item, r), List.length(&2, I.Item, q),
        items.same.len(r, q, items.same.tail(r, q, R.Decls.is_eq(ds, es), h)))

def range.ok.same_len(ys: List<&2, I.Item>, xs: List<&2, I.Item>, +i: U32,
  +h: {List.length(&2, I.Item, ys) == List.length(&2, I.Item, xs) : Nat})
  -> {Mb.Range.ok(ys, i) == Mb.Range.ok(xs, i) : Bool}:
  match ys xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, q}:
      K.zero.succ({True{} == Mb.Range.ok(Con{I.Item{0, Nil{}}, q}, i) : Bool}, List.length(&2, I.Item, q), h)
    case Con{_, r} Nil{}:
      K.zero.succ({Mb.Range.ok(Con{I.Item{0, Nil{}}, r}, i) == True{} : Bool}, List.length(&2, I.Item, r),
        Equal.sym(Nat, 1n+List.length(&2, I.Item, r), 0n, h))
    case Con{_, +r} Con{_, +q}:
      +hp = K.succ.inj(List.length(&2, I.Item, r), List.length(&2, I.Item, q), h)
      Equal.cong(Bool, Bool, c => Bool.and(U32.is_lt(i, 4294967295), c), Mb.Range.ok(r, U32.add(i, 1)), Mb.Range.ok(q, U32.add(i, 1)),
        range.ok.same_len(r, q, U32.add(i, 1), hp))

def items.pick.eq(c: Bool, +xs: List<&2, I.Item>, +ys: List<&2, I.Item>) -> {L.Items.pick(c, xs, ys) == R.Items.pick(c, xs, ys) : List<&2, I.Item>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def steps.scans.with(ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>)
  -> {L.Steps.scans(L.Steps.with(ss, path, xs)) == R.Scans.with(L.Steps.scans(ss), path, xs) : List<&2, R.Scan>}:
  match ss:
    case Nil{}:
      {==}
    case Con{L.Step.file{R.Scan{+p, +ns, +al, +ys, +end}}, +r}:
      %Equal.sym(List<&2, I.Item>, L.Items.pick(Sd.Name.is_eq(p, path), xs, ys), R.Items.pick(Sd.Name.is_eq(p, path), xs, ys), items.pick.eq(Sd.Name.is_eq(p, path), xs, ys)) :
        {Con{R.Scan{p, ns, al, _, end}, L.Steps.scans(L.Steps.with(r, path, xs))} == Con{R.Scan{p, ns, al, R.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, R.Scans.with(L.Steps.scans(r), path, xs)} : List<&2, R.Scan>}
      Equal.cong(List<&2, R.Scan>, List<&2, R.Scan>, z => Con{R.Scan{p, ns, al, R.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, z},
        L.Steps.scans(L.Steps.with(r, path, xs)), R.Scans.with(L.Steps.scans(r), path, xs), steps.scans.with(r, path, xs))
    case Con{L.Step.host{}, +r}:
      steps.scans.with(r, path, xs)
    case Con{L.Step.hosted{}, +r}:
      steps.scans.with(r, path, xs)

# Scans.hits arithmetic
# ---------------------

def nat.if_add.shift(c: Bool, +n: Nat) -> {R.Nat.if_add(c, 1n+n) == 1n+R.Nat.if_add(c, n) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def hits.shift(fs: List<&2, R.Scan>, +path: X.Bytes, +n: Nat) -> {R.Scans.hits(fs, path, 1n+n) == 1n+R.Scans.hits(fs, path, n) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+s, +r}:
      %Equal.sym(Nat, R.Nat.if_add(Sd.Name.is_eq(R.Scan.path(s), path), 1n+n), 1n+R.Nat.if_add(Sd.Name.is_eq(R.Scan.path(s), path), n), nat.if_add.shift(Sd.Name.is_eq(R.Scan.path(s), path), n)) :
        {R.Scans.hits(r, path, _) == 1n+R.Scans.hits(r, path, R.Nat.if_add(Sd.Name.is_eq(R.Scan.path(s), path), n)) : Nat}
      hits.shift(r, path, R.Nat.if_add(Sd.Name.is_eq(R.Scan.path(s), path), n))

def hits.zero.head(c: Bool, +p: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +end: U32, +r: List<&2, R.Scan>, +path: X.Bytes,
  ec: {Sd.Name.is_eq(p, path) == c : Bool},
  h0: {R.Scans.hits(r, path, R.Nat.if_add(c, 0n)) == 0n : Nat})
  -> Ta.Both<{Sd.Name.is_eq(p, path) == False{} : Bool}, {R.Scans.hits(r, path, 0n) == 0n : Nat}>:
  match c:
    case False{}:
      Ta.Both{ec, h0}
    case True{}:
      +hs : {1n+R.Scans.hits(r, path, 0n) == 0n : Nat} =
        Equal.trans(Nat, 1n+R.Scans.hits(r, path, 0n), R.Scans.hits(r, path, 1n), 0n,
          Equal.sym(Nat, R.Scans.hits(r, path, 1n), 1n+R.Scans.hits(r, path, 0n), hits.shift(r, path, 0n)), h0)
      K.zero.succ(Ta.Both<{Sd.Name.is_eq(p, path) == False{} : Bool}, {R.Scans.hits(r, path, 0n) == 0n : Nat}>, R.Scans.hits(r, path, 0n),
        Equal.sym(Nat, 1n+R.Scans.hits(r, path, 0n), 0n, hs))

def hits.zero.with.step(+p: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +end: U32, +r: List<&2, R.Scan>, +path: X.Bytes, +xs: List<&2, I.Item>,
  sp: Ta.Both<{Sd.Name.is_eq(p, path) == False{} : Bool}, {R.Scans.hits(r, path, 0n) == 0n : Nat}>,
  ih: @h0: {R.Scans.hits(r, path, 0n) == 0n : Nat} -> {R.Scans.with(r, path, xs) == r : List<&2, R.Scan>})
  -> {Con{R.Scan{p, ns, al, R.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, R.Scans.with(r, path, xs)} == Con{R.Scan{p, ns, al, ys, end}, r} : List<&2, R.Scan>}:
  Ta.Both{+hf, +hr0} = sp
  %Equal.sym(Bool, Sd.Name.is_eq(p, path), False{}, hf) : {Con{R.Scan{p, ns, al, R.Items.pick(_, xs, ys), end}, R.Scans.with(r, path, xs)} == Con{R.Scan{p, ns, al, ys, end}, r} : List<&2, R.Scan>}
  Equal.cong(List<&2, R.Scan>, List<&2, R.Scan>, z => Con{R.Scan{p, ns, al, ys, end}, z}, R.Scans.with(r, path, xs), r, ih(hr0))

def hits.zero.with(fs: List<&2, R.Scan>, +path: X.Bytes, +xs: List<&2, I.Item>, h0: {R.Scans.hits(fs, path, 0n) == 0n : Nat})
  -> {R.Scans.with(fs, path, xs) == fs : List<&2, R.Scan>}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +ys, +end}, +r}:
      hits.zero.with.step(p, ns, al, ys, end, r, path, xs, hits.zero.head(Sd.Name.is_eq(p, path), p, ns, al, ys, end, r, path, {==}, h0),
        hr0 => hits.zero.with(r, path, xs, hr0))

def hits.zero.tab.k(c: Bool, +t: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +s0: R.Scan, +f: U32, +s: R.Scan, +path: X.Bytes,
  ec: {U32.is_eq(f0, f) == c : Bool},
  +hf0: {Sd.Name.is_eq(R.Scan.path(s0), path) == False{} : Bool},
  +hget: {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f) == Some{s} : Maybe<&2, R.Scan>})
  -> Either<{Tr.Tree.get(~R.Scan, t, f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>:
  match c:
    case True{}:
      +ef = Q.eq.of(f0, f, ec)
      +hg0 : {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f0) == Some{s} : Maybe<&2, R.Scan>} =
        (%Equal.sym(U32, f0, f, ef) : {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), _) == Some{s} : Maybe<&2, R.Scan>}; hget)
      +es = Ta.some_inj(R.Scan, s0, s, Equal.trans(Maybe<&2, R.Scan>, Some{s0}, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f0), Some{s},
        Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f0), Some{s0}, Tl.get.same(~R.Scan, t, f0, s0)), hg0))
      Inr{(%es : {Sd.Name.is_eq(R.Scan.path(_), path) == False{} : Bool}; hf0)}
    case False{}:
      Inl{Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, t, f), Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f), Some{s},
        Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f), Tr.Tree.get(~R.Scan, t, f), Tl.get.other(~R.Scan, t, f0, f, s0, ec)), hget)}

def hits.zero.tab.join(+t: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +s0: R.Scan, +f: U32, +s: R.Scan, +path: X.Bytes,
  +hf0: {Sd.Name.is_eq(R.Scan.path(s0), path) == False{} : Bool},
  res: Either<{Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>)
  -> Either<{Tr.Tree.get(~R.Scan, t, f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>:
  match res:
    case Inr{h}:
      Inr{h}
    case Inl{hget}:
      hits.zero.tab.k(U32.is_eq(f0, f), t, f0, s0, f, s, path, {==}, hf0, hget)

def hits.zero.tab.step(+t: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +p: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +end: U32, +r: List<&2, R.Scan>, +f: U32, +s: R.Scan, +path: X.Bytes,
  sp: Ta.Both<{Sd.Name.is_eq(p, path) == False{} : Bool}, {R.Scans.hits(r, path, 0n) == 0n : Nat}>,
  ih: @h0: {R.Scans.hits(r, path, 0n) == 0n : Nat} -> Either<{Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, R.Scan{p, ns, al, ys, end}), f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>)
  -> Either<{Tr.Tree.get(~R.Scan, t, f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>:
  Ta.Both{+hf0, +hr0} = sp
  hits.zero.tab.join(t, f0, R.Scan{p, ns, al, ys, end}, f, s, path, hf0, ih(hr0))

def hits.zero.tab(fs: List<&2, R.Scan>, +path: X.Bytes, +f0: U32, +t: Tr.Tree<Maybe<&2, R.Scan>>, +f: U32, +s: R.Scan,
  h0: {R.Scans.hits(fs, path, 0n) == 0n : Nat},
  +hget: {Tr.Tree.get(~R.Scan, R.Files.tab(fs, f0, t), f) == Some{s} : Maybe<&2, R.Scan>})
  -> Either<{Tr.Tree.get(~R.Scan, t, f) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>:
  match fs:
    case Nil{}:
      Inl{hget}
    case Con{R.Scan{+p, +ns, +al, +ys, +end}, +r}:
      hits.zero.tab.step(t, f0, p, ns, al, ys, end, r, f, s, path, hits.zero.head(Sd.Name.is_eq(p, path), p, ns, al, ys, end, r, path, {==}, h0),
        hr0 => hits.zero.tab(r, path, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t, f0, R.Scan{p, ns, al, ys, end}), f, s, hr0, hget))

# Commutation and overwrite lemmas for Files.tab, Refs.set, Known.add, Known.files
# --------------------------------------------------------------------------------

def Known.set_refs(b: R.Known, +refs: Tr.Tree<Maybe<&2, R.Ref>>) -> R.Known:
  match b:
    case R.Known{decls, _, n, ok}:
      R.Known{decls, refs, n, ok}

def known.set_refs.twice(b: R.Known, +r1: Tr.Tree<Maybe<&2, R.Ref>>, +r2: Tr.Tree<Maybe<&2, R.Ref>>) -> {Known.set_refs(Known.set_refs(b, r1), r2) == Known.set_refs(b, r2) : R.Known}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.set_refs.refs(b: R.Known, +r: Tr.Tree<Maybe<&2, R.Ref>>) -> {Mb.Known.refs(Known.set_refs(b, r)) == r : Tr.Tree<Maybe<&2, R.Ref>>}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.set_refs.n(b: R.Known, +r: Tr.Tree<Maybe<&2, R.Ref>>) -> {R.Known.n(Known.set_refs(b, r)) == R.Known.n(b) : U32}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.set_refs.decls(b: R.Known, +r: Tr.Tree<Maybe<&2, R.Ref>>) -> {R.Known.decls(Known.set_refs(b, r)) == R.Known.decls(b) : R.Decls()}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.and.set_refs(b: R.Known, +c: Bool, +refs: Tr.Tree<Maybe<&2, R.Ref>>) -> {R.Known.and(Known.set_refs(b, refs), c) == Known.set_refs(R.Known.and(b, c), refs) : R.Known}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.and.n(b: R.Known, +c: Bool) -> {R.Known.n(R.Known.and(b, c)) == R.Known.n(b) : U32}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.and.refs(b: R.Known, +c: Bool) -> {Mb.Known.refs(R.Known.and(b, c)) == Mb.Known.refs(b) : Tr.Tree<Maybe<&2, R.Ref>>}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def known.and.ok(b: R.Known, +c: Bool) -> {R.Known.ok(R.Known.and(b, c)) == Bool.and(R.Known.ok(b), c) : Bool}:
  match b:
    case R.Known{_, _, _, _}:
      {==}

def ref.f(r: R.Ref) -> U32:
  match r:
    case R.Ref{f, _, _, _}:
      f

def files.tab.put.comm(fs: List<&2, R.Scan>, +f0: U32, +i0: U32, +t: Tr.Tree<Maybe<&2, R.Scan>>, +fh: U32, +sn: R.Scan,
  +hok: {Mb.Files.ok(fs, f0, i0) == True{} : Bool},
  +hlt: {U32.is_lt(fh, f0) == True{} : Bool})
  -> {R.Files.tab(fs, f0, Tr.Tree.add(~R.Scan, t, fh, sn)) == Tr.Tree.add(~R.Scan, R.Files.tab(fs, f0, t), fh, sn) : Tr.Tree<Maybe<&2, R.Scan>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +r}:
      +hf = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrest = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hfr = K.and.r(Mb.Range.ok(xs, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs)))), hrest)
      +s0 : R.Scan = R.Scan{p, ns, al, xs, end}
      +ecomm = Tl.add.swap(~R.Scan, t, fh, f0, sn, s0, Q.lt.ne(fh, f0, hlt))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, Tr.Tree.add(~R.Scan, Tr.Tree.add(~R.Scan, t, fh, sn), f0, s0), Tr.Tree.add(~R.Scan, Tr.Tree.add(~R.Scan, t, f0, s0), fh, sn), ecomm) :
        {R.Files.tab(r, U32.add(f0, 1), _) == Tr.Tree.add(~R.Scan, R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t, f0, s0)), fh, sn) : Tr.Tree<Maybe<&2, R.Scan>>}
      files.tab.put.comm(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, xs))), Tr.Tree.add(~R.Scan, t, f0, s0), fh, sn, hfr, Q.lt.trans(fh, f0, U32.add(f0, 1), hlt, Oi.u32.lt_inc(f0, hf)))

def refs.set.put.comm(xs: List<&2, I.Item>, +fh: U32, +ih: U32, +firsth: U32, +endh: U32, +t: Tr.Tree<Maybe<&2, R.Ref>>, +k: U32, +v: R.Ref,
  +hrng: {Mb.Range.ok(xs, ih) == True{} : Bool},
  +hle: {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), k) == True{} : Bool})
  -> {R.Refs.set(xs, fh, ih, firsth, endh, Tr.Tree.add(~R.Ref, t, k, v)) == Tr.Tree.add(~R.Ref, R.Refs.set(xs, fh, ih, firsth, endh, t), k, v) : Tr.Tree<Maybe<&2, R.Ref>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+at, _}, +r}:
      +hi = K.and.l(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +hle1 : {U32.is_le(U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), k) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(ih, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(ih, List.length(&2, I.Item, r))) : {U32.is_le(_, k) == True{} : Bool}; hle)
      +hik = Q.lt.le.trans(ih, U32.add(ih, 1), k, Oi.u32.lt_inc(ih, hi), Oi.u32.le_trans(U32.add(ih, 1), U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), k, Mb.range.le(r, U32.add(ih, 1), hrr), hle1))
      +rv : R.Ref = R.Ref{fh, at, R.Items.next(r, endh), firsth}
      +ecomm = Tl.add.swap(~R.Ref, t, k, ih, v, rv, Oi.u32.ne_gt(k, ih, hik))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Tr.Tree.add(~R.Ref, Tr.Tree.add(~R.Ref, t, k, v), ih, rv), Tr.Tree.add(~R.Ref, Tr.Tree.add(~R.Ref, t, ih, rv), k, v), ecomm) :
        {R.Refs.set(r, fh, U32.add(ih, 1), firsth, endh, _) == Tr.Tree.add(~R.Ref, R.Refs.set(r, fh, U32.add(ih, 1), firsth, endh, Tr.Tree.add(~R.Ref, t, ih, rv)), k, v) : Tr.Tree<Maybe<&2, R.Ref>>}
      refs.set.put.comm(r, fh, U32.add(ih, 1), firsth, endh, Tr.Tree.add(~R.Ref, t, ih, rv), k, v, hrr, hle1)

def refs.set.lt(xs: List<&2, I.Item>, +fh: U32, +ih: U32, +firsth: U32, +endh: U32, +t: Tr.Tree<Maybe<&2, R.Ref>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, ih) == True{} : Bool},
  +hlt: {U32.is_lt(k, ih) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, R.Refs.set(xs, fh, ih, firsth, endh, t), k) == Tr.Tree.get(~R.Ref, t, k) : Maybe<&2, R.Ref>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+at, _}, +r}:
      +hi = K.and.l(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +rv : R.Ref = R.Ref{fh, at, R.Items.next(r, endh), firsth}
      +t1 = Tr.Tree.add(~R.Ref, t, ih, rv)
      Equal.trans(Maybe<&2, R.Ref>,
        Tr.Tree.get(~R.Ref, R.Refs.set(r, fh, U32.add(ih, 1), firsth, endh, t1), k),
        Tr.Tree.get(~R.Ref, t1, k),
        Tr.Tree.get(~R.Ref, t, k),
        refs.set.lt(r, fh, U32.add(ih, 1), firsth, endh, t1, k, hrr, Q.lt.trans(k, ih, U32.add(ih, 1), hlt, Oi.u32.lt_inc(ih, hi))),
        Tl.get.other(~R.Ref, t, ih, k, rv, Oi.u32.ne_gt(ih, k, hlt)))

def refs.set.ge(xs: List<&2, I.Item>, +fh: U32, +ih: U32, +firsth: U32, +endh: U32, +t: Tr.Tree<Maybe<&2, R.Ref>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, ih) == True{} : Bool},
  +hge: {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), k) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, R.Refs.set(xs, fh, ih, firsth, endh, t), k) == Tr.Tree.get(~R.Ref, t, k) : Maybe<&2, R.Ref>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+at, _}, +r}:
      +hi = K.and.l(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(ih, 4294967295), Mb.Range.ok(r, U32.add(ih, 1)), hrng)
      +rv : R.Ref = R.Ref{fh, at, R.Items.next(r, endh), firsth}
      +t1 = Tr.Tree.add(~R.Ref, t, ih, rv)
      +hge1 : {U32.is_le(U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), k) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(ih, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(ih, List.length(&2, I.Item, r))) : {U32.is_le(_, k) == True{} : Bool}; hge)
      +hik = Q.lt.le.trans(ih, U32.add(ih, 1), k, Oi.u32.lt_inc(ih, hi), Oi.u32.le_trans(U32.add(ih, 1), U32.add(U32.add(ih, 1), U32.from_nat(List.length(&2, I.Item, r))), k, Mb.range.le(r, U32.add(ih, 1), hrr), hge1))
      Equal.trans(Maybe<&2, R.Ref>,
        Tr.Tree.get(~R.Ref, R.Refs.set(r, fh, U32.add(ih, 1), firsth, endh, t1), k),
        Tr.Tree.get(~R.Ref, t1, k),
        Tr.Tree.get(~R.Ref, t, k),
        refs.set.ge(r, fh, U32.add(ih, 1), firsth, endh, t1, k, hrr, hge1),
        Tl.get.other(~R.Ref, t, ih, k, rv, Q.lt.ne(ih, k, hik)))

def known.add.put.comm(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, Ps.Alias>, ys: List<&2, I.Item>, +end: U32, b: R.Known, +k: U32, +v: R.Ref,
  +hrng: {Mb.Range.ok(ys, R.Known.n(b)) == True{} : Bool},
  +hlt: {U32.is_lt(k, R.Known.n(b)) == True{} : Bool})
  -> {R.Known.add(f, first, ns, al, ys, end, Known.set_refs(b, Tr.Tree.add(~R.Ref, Mb.Known.refs(b), k, v))) ==
      Known.set_refs(R.Known.add(f, first, ns, al, ys, end, b), Tr.Tree.add(~R.Ref, Mb.Known.refs(R.Known.add(f, first, ns, al, ys, end, b)), k, v)) : R.Known}:
  match ys b:
    case Nil{} R.Known{_, _, _, _}:
      {==}
    case Con{I.Item{+at, +ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hn = K.and.l(U32.is_lt(n, 4294967295), Mb.Range.ok(r, U32.add(n, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(n, 4294967295), Mb.Range.ok(r, U32.add(n, 1)), hrng)
      +rv : R.Ref = R.Ref{f, at, R.Items.next(r, end), first}
      +d1 = R.Decls.all(R.Decl.list(ds, ns, al), n, decls)
      +b1 : R.Known = R.Known{d1, Tr.Tree.add(~R.Ref, refs, n, rv), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      +ecomm = Tl.add.swap(~R.Ref, refs, k, n, v, rv, Q.lt.ne(k, n, hlt))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Tr.Tree.add(~R.Ref, Tr.Tree.add(~R.Ref, refs, k, v), n, rv), Tr.Tree.add(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), k, v), ecomm) :
        {R.Known.add(f, first, ns, al, r, end, R.Known{d1, _, U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}) ==
         Known.set_refs(R.Known.add(f, first, ns, al, r, end, b1), Tr.Tree.add(~R.Ref, Mb.Known.refs(R.Known.add(f, first, ns, al, r, end, b1)), k, v)) : R.Known}
      known.add.put.comm(f, first, ns, al, r, end, b1, k, v, hrr, Q.lt.trans(k, n, U32.add(n, 1), hlt, Oi.u32.lt_inc(n, hn)))

def known.add.refs_set.comm(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, Ps.Alias>, ys: List<&2, I.Item>, +end: U32, b: R.Known,
  +xsn: List<&2, I.Item>, +fh: U32, +ih: U32, +firsth: U32, +endh: U32,
  +hrx: {Mb.Range.ok(xsn, ih) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, R.Known.n(b)) == True{} : Bool},
  +hle: {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), R.Known.n(b)) == True{} : Bool})
  -> {R.Known.add(f, first, ns, al, ys, end, Known.set_refs(b, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b)))) ==
      Known.set_refs(R.Known.add(f, first, ns, al, ys, end, b), R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(R.Known.add(f, first, ns, al, ys, end, b)))) : R.Known}:
  match ys b:
    case Nil{} R.Known{_, _, _, _}:
      {==}
    case Con{I.Item{+at, +ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +hn = K.and.l(U32.is_lt(n, 4294967295), Mb.Range.ok(r, U32.add(n, 1)), hry)
      +hrr = K.and.r(U32.is_lt(n, 4294967295), Mb.Range.ok(r, U32.add(n, 1)), hry)
      +rv : R.Ref = R.Ref{f, at, R.Items.next(r, end), first}
      +d1 = R.Decls.all(R.Decl.list(ds, ns, al), n, decls)
      +b1 : R.Known = R.Known{d1, Tr.Tree.add(~R.Ref, refs, n, rv), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      +ecomm = Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, R.Refs.set(xsn, fh, ih, firsth, endh, Tr.Tree.add(~R.Ref, refs, n, rv)), Tr.Tree.add(~R.Ref, R.Refs.set(xsn, fh, ih, firsth, endh, refs), n, rv),
        refs.set.put.comm(xsn, fh, ih, firsth, endh, refs, n, rv, hrx, hle))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Tr.Tree.add(~R.Ref, R.Refs.set(xsn, fh, ih, firsth, endh, refs), n, rv), R.Refs.set(xsn, fh, ih, firsth, endh, Tr.Tree.add(~R.Ref, refs, n, rv)), ecomm) :
        {R.Known.add(f, first, ns, al, r, end, R.Known{d1, _, U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}) ==
         Known.set_refs(R.Known.add(f, first, ns, al, r, end, b1), R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(R.Known.add(f, first, ns, al, r, end, b1)))) : R.Known}
      known.add.refs_set.comm(f, first, ns, al, r, end, b1, xsn, fh, ih, firsth, endh, hrx, hrr,
        Oi.u32.le_trans(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), n, U32.add(n, 1), hle, Oi.u32.lt_weak(n, U32.add(n, 1), Oi.u32.lt_inc(n, hn))))

def known.files.refs_set.comm(fs: List<&2, R.Scan>, +f0: U32, +b: R.Known,
  +xsn: List<&2, I.Item>, +fh: U32, +ih: U32, +firsth: U32, +endh: U32,
  +hrx: {Mb.Range.ok(xsn, ih) == True{} : Bool},
  +hok: {Mb.Files.ok(fs, f0, R.Known.n(b)) == True{} : Bool},
  +hle: {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), R.Known.n(b)) == True{} : Bool})
  -> {R.Known.files(fs, f0, Known.set_refs(b, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b)))) ==
      Known.set_refs(R.Known.files(fs, f0, b), R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(R.Known.files(fs, f0, b)))) : R.Known}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +r}:
      +hrest = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrng = K.and.l(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs)))), hrest)
      +hfr = K.and.r(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs)))), hrest)
      +ba = R.Known.and(b, U32.is_lt(f0, 4294967295))
      +b1 = R.Known.add(f0, R.Known.n(b), ns, al, xs, end, ba)
      +rs = R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b))
      +e1 : {R.Known.add(f0, R.Known.n(Known.set_refs(b, rs)), ns, al, xs, end, R.Known.and(Known.set_refs(b, rs), U32.is_lt(f0, 4294967295))) ==
             Known.set_refs(b1, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b1))) : R.Known} =
        (%Equal.sym(U32, R.Known.n(Known.set_refs(b, rs)), R.Known.n(b), known.set_refs.n(b, rs)) :
          {R.Known.add(f0, _, ns, al, xs, end, R.Known.and(Known.set_refs(b, rs), U32.is_lt(f0, 4294967295))) == Known.set_refs(b1, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b1))) : R.Known};
         %Equal.sym(R.Known, R.Known.and(Known.set_refs(b, rs), U32.is_lt(f0, 4294967295)), Known.set_refs(ba, rs), known.and.set_refs(b, U32.is_lt(f0, 4294967295), rs)) :
          {R.Known.add(f0, R.Known.n(b), ns, al, xs, end, _) == Known.set_refs(b1, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b1))) : R.Known};
         %known.and.refs(b, U32.is_lt(f0, 4294967295)) :
          {R.Known.add(f0, R.Known.n(b), ns, al, xs, end, Known.set_refs(ba, R.Refs.set(xsn, fh, ih, firsth, endh, _))) == Known.set_refs(b1, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b1))) : R.Known};
         known.add.refs_set.comm(f0, R.Known.n(b), ns, al, xs, end, ba, xsn, fh, ih, firsth, endh, hrx,
          (%Equal.sym(U32, R.Known.n(ba), R.Known.n(b), known.and.n(b, U32.is_lt(f0, 4294967295))) : {Mb.Range.ok(xs, _) == True{} : Bool}; hrng),
          (%Equal.sym(U32, R.Known.n(ba), R.Known.n(b), known.and.n(b, U32.is_lt(f0, 4294967295))) : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), _) == True{} : Bool}; hle)))
      +en1 : {R.Known.n(b1) == U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))) : U32} =
        Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, xs))), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))),
          Mb.add.n(f0, R.Known.n(b), ns, al, xs, end, ba),
          Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, xs))), R.Known.n(ba), R.Known.n(b), known.and.n(b, U32.is_lt(f0, 4294967295))))
      %Equal.sym(R.Known, R.Known.add(f0, R.Known.n(Known.set_refs(b, rs)), ns, al, xs, end, R.Known.and(Known.set_refs(b, rs), U32.is_lt(f0, 4294967295))), Known.set_refs(b1, R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(b1))), e1) :
        {R.Known.files(r, U32.add(f0, 1), _) == Known.set_refs(R.Known.files(r, U32.add(f0, 1), b1), R.Refs.set(xsn, fh, ih, firsth, endh, Mb.Known.refs(R.Known.files(r, U32.add(f0, 1), b1)))) : R.Known}
      known.files.refs_set.comm(r, U32.add(f0, 1), b1, xsn, fh, ih, firsth, endh, hrx,
        (%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))), en1) : {Mb.Files.ok(r, U32.add(f0, 1), _) == True{} : Bool}; hfr),
        (%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))), en1) : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), _) == True{} : Bool};
          Oi.u32.le_trans(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xsn))), R.Known.n(b), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))), hle, Mb.range.le(xs, R.Known.n(b), hrng))))

def known.add.same_overwrite(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, Ps.Alias>, ys: List<&2, I.Item>, xs: List<&2, I.Item>, +end: U32, b: R.Known,
  +hsame: {R.Items.same(ys, xs) == True{} : Bool},
  +hrng: {Mb.Range.ok(ys, R.Known.n(b)) == True{} : Bool})
  -> {Known.set_refs(R.Known.add(f, first, ns, al, ys, end, b), R.Refs.set(xs, f, R.Known.n(b), first, end, Mb.Known.refs(R.Known.add(f, first, ns, al, ys, end, b)))) ==
      R.Known.add(f, first, ns, al, xs, end, b) : R.Known}:
  match ys xs b:
    case Nil{} Nil{} R.Known{_, _, _, _}:
      {==}
    case Nil{} Con{I.Item{_, _}, _} _:
      Np.ft({Known.set_refs(b, R.Refs.set(xs, f, R.Known.n(b), first, end, Mb.Known.refs(b))) == R.Known.add(f, first, ns, al, xs, end, b) : R.Known}, hsame)
    case Con{I.Item{_, _}, _} Nil{} _:
      Np.ft({Known.set_refs(R.Known.add(f, first, ns, al, ys, end, b), Mb.Known.refs(R.Known.add(f, first, ns, al, ys, end, b))) == b : R.Known}, hsame)
    case Con{I.Item{+aty, +dsy}, +ry} Con{I.Item{+atx, +dsx}, +rx} R.Known{+decls, +refs, +n, +ok}:
      +hds = decls.eq(dsy, dsx, items.same.ok(ry, rx, R.Decls.is_eq(dsy, dsx), hsame))
      +hsr = items.same.tail(ry, rx, R.Decls.is_eq(dsy, dsx), hsame)
      +hn = K.and.l(U32.is_lt(n, 4294967295), Mb.Range.ok(ry, U32.add(n, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(n, 4294967295), Mb.Range.ok(ry, U32.add(n, 1)), hrng)
      +rvy : R.Ref = R.Ref{f, aty, R.Items.next(ry, end), first}
      +rvx : R.Ref = R.Ref{f, atx, R.Items.next(rx, end), first}
      +d1y = R.Decls.all(R.Decl.list(dsy, ns, al), n, decls)
      +b1y : R.Known = R.Known{d1y, Tr.Tree.add(~R.Ref, refs, n, rvy), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      +b1x : R.Known = R.Known{d1y, Tr.Tree.add(~R.Ref, refs, n, rvx), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      +b2y = R.Known.add(f, first, ns, al, ry, end, b1y)
      +b2x = R.Known.add(f, first, ns, al, ry, end, b1x)
      +epush : {Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)) == b2x : R.Known} =
        Equal.trans(R.Known,
          Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)),
          R.Known.add(f, first, ns, al, ry, end, Known.set_refs(b1y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b1y), n, rvx))),
          b2x,
          Equal.sym(R.Known, R.Known.add(f, first, ns, al, ry, end, Known.set_refs(b1y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b1y), n, rvx))), Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)),
            known.add.put.comm(f, first, ns, al, ry, end, b1y, n, rvx, hrr, Oi.u32.lt_inc(n, hn))),
          Equal.cong(Tr.Tree<Maybe<&2, R.Ref>>, R.Known, t => R.Known.add(f, first, ns, al, ry, end, R.Known{d1y, t, U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}),
            Tr.Tree.add(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rvy), n, rvx), Tr.Tree.add(~R.Ref, refs, n, rvx),
            Tl.add.again(~R.Ref, refs, n, rvy, rvx)))
      %hds : {Known.set_refs(b2y, R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))) ==
              R.Known.add(f, first, ns, al, rx, end, R.Known{R.Decls.all(R.Decl.list(_, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, rvx), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}) : R.Known}
      Equal.trans(R.Known,
        Known.set_refs(b2y, R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))),
        Known.set_refs(b2x, R.Refs.set(rx, f, U32.add(n, 1), first, end, Mb.Known.refs(b2x))),
        R.Known.add(f, first, ns, al, rx, end, b1x),
        Equal.trans(R.Known,
          Known.set_refs(b2y, R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))),
          Known.set_refs(Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)), R.Refs.set(rx, f, U32.add(n, 1), first, end, Mb.Known.refs(Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))))),
          Known.set_refs(b2x, R.Refs.set(rx, f, U32.add(n, 1), first, end, Mb.Known.refs(b2x))),
          (%Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Mb.Known.refs(Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))), Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx), known.set_refs.refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))) :
            {Known.set_refs(b2y, R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))) == Known.set_refs(Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)), R.Refs.set(rx, f, U32.add(n, 1), first, end, _)) : R.Known};
           Equal.sym(R.Known, Known.set_refs(Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)), R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))), Known.set_refs(b2y, R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))),
            known.set_refs.twice(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx), R.Refs.set(rx, f, U32.add(n, 1), first, end, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx))))),
          Equal.cong(R.Known, R.Known, z => Known.set_refs(z, R.Refs.set(rx, f, U32.add(n, 1), first, end, Mb.Known.refs(z))), Known.set_refs(b2y, Tr.Tree.add(~R.Ref, Mb.Known.refs(b2y), n, rvx)), b2x, epush)),
        known.add.same_overwrite(f, first, ns, al, ry, rx, end, b1x, hsr, hrr))

# Edges.drop lemmas under Range.ok
# --------------------------------

def edges.drop.lt(xs: List<&2, I.Item>, +i: U32, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hlt: {U32.is_lt(k, i) == True{} : Bool})
  -> {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), i, t), k) == Tr.Tree.get(~List<&2, U32>, t, k) : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +t1 = Tr.Tree.drop(~List<&2, U32>, t, i)
      Equal.trans(Maybe<&2, List<&2, U32>>,
        Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), t1), k),
        Tr.Tree.get(~List<&2, U32>, t1, k),
        Tr.Tree.get(~List<&2, U32>, t, k),
        edges.drop.lt(r, U32.add(i, 1), t1, k, hrr, Q.lt.trans(k, i, U32.add(i, 1), hlt, Oi.u32.lt_inc(i, hi))),
        Tl.drop.other(~List<&2, U32>, t, i, k, Oi.u32.ne_gt(i, k, hlt)))

def edges.drop.ge(xs: List<&2, I.Item>, +i: U32, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hge: {U32.is_le(U32.add(i, U32.from_nat(List.length(&2, I.Item, xs))), k) == True{} : Bool})
  -> {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), i, t), k) == Tr.Tree.get(~List<&2, U32>, t, k) : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +t1 = Tr.Tree.drop(~List<&2, U32>, t, i)
      +hge1 : {U32.is_le(U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), k) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(i, List.length(&2, I.Item, r))) : {U32.is_le(_, k) == True{} : Bool}; hge)
      +hik = Q.lt.le.trans(i, U32.add(i, 1), k, Oi.u32.lt_inc(i, hi), Oi.u32.le_trans(U32.add(i, 1), U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), k, Mb.range.le(r, U32.add(i, 1), hrr), hge1))
      Equal.trans(Maybe<&2, List<&2, U32>>,
        Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), t1), k),
        Tr.Tree.get(~List<&2, U32>, t1, k),
        Tr.Tree.get(~List<&2, U32>, t, k),
        edges.drop.ge(r, U32.add(i, 1), t1, k, hrr, hge1),
        Tl.drop.other(~List<&2, U32>, t, i, k, Q.lt.ne(i, k, hik)))

def edges.drop.in.go(+r: List<&2, I.Item>, +i: U32, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  sp: Either<{i == k : U32}, {U32.is_lt(i, k) == True{} : Bool}>,
  +hi: {U32.is_lt(i, 4294967295) == True{} : Bool},
  +hrr: {Mb.Range.ok(r, U32.add(i, 1)) == True{} : Bool},
  +hlt: {U32.is_lt(k, U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r)))) == True{} : Bool},
  ih: @+tt: Tr.Tree<Maybe<&2, List<&2, U32>>> -> @+hg: {U32.is_le(U32.add(i, 1), k) == True{} : Bool} -> @+hl: {U32.is_lt(k, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool} ->
    {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), tt), k) == None{} : Maybe<&2, List<&2, U32>>})
  -> {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), Tr.Tree.drop(~List<&2, U32>, t, i)), k) == None{} : Maybe<&2, List<&2, U32>>}:
  match sp:
    case Inl{ei}:
      +t1 = Tr.Tree.drop(~List<&2, U32>, t, i)
      %ei : {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), t1), _) == None{} : Maybe<&2, List<&2, U32>>}
      Equal.trans(Maybe<&2, List<&2, U32>>,
        Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, r), U32.add(i, 1), t1), i),
        Tr.Tree.get(~List<&2, U32>, t1, i),
        None{},
        edges.drop.lt(r, U32.add(i, 1), t1, i, hrr, Oi.u32.lt_inc(i, hi)),
        Tl.drop.same(~List<&2, U32>, t, i))
    case Inr{hgt}:
      +t1 = Tr.Tree.drop(~List<&2, U32>, t, i)
      +hlt1 : {U32.is_lt(k, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.add(U32.add(i, 1), U32.from_nat(List.length(&2, I.Item, r))), U32.add(i, U32.from_nat(1n+List.length(&2, I.Item, r))), Oi.u32.add_succ(i, List.length(&2, I.Item, r))) : {U32.is_lt(k, _) == True{} : Bool}; hlt)
      ih(t1, Oi.u32.lt_to_le_inc(i, k, hi, hgt), hlt1)

def edges.drop.in(xs: List<&2, I.Item>, +i: U32, +t: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  +hrng: {Mb.Range.ok(xs, i) == True{} : Bool},
  +hge: {U32.is_le(i, k) == True{} : Bool},
  +hlt: {U32.is_lt(k, U32.add(i, U32.from_nat(List.length(&2, I.Item, xs)))) == True{} : Bool})
  -> {Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), i, t), k) == None{} : Maybe<&2, List<&2, U32>>}:
  match xs:
    case Nil{}:
      +hlt0 : {U32.is_lt(k, i) == True{} : Bool} = (%Oi.u32.add_zero(i) : {U32.is_lt(k, _) == True{} : Bool}; hlt)
      Np.ft({Tr.Tree.get(~List<&2, U32>, t, k) == None{} : Maybe<&2, List<&2, U32>>},
        Equal.trans(Bool, False{}, U32.is_lt(k, i), True{}, Equal.sym(Bool, U32.is_lt(k, i), False{}, Q.le.not(i, k, hge)), hlt0))
    case Con{_, +r}:
      +hi = K.and.l(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      +hrr = K.and.r(U32.is_lt(i, 4294967295), Mb.Range.ok(r, U32.add(i, 1)), hrng)
      edges.drop.in.go(r, i, t, k, Oi.u32.le_to_lt_or_eq(i, k, hge), hi, hrr, hlt,
        +tt => +hg => +hl => edges.drop.in(r, U32.add(i, 1), tt, k, hrr, hg, hl))

# Ref-to-file bounds for prefix and suffix around the unique hit
# --------------------------------------------------------------

def add.ref.f_ge.k(c: Bool, +f: U32, +first: U32, +at: U32, +r: List<&2, I.Item>, +end: U32,
  +refs: Tr.Tree<Maybe<&2, R.Ref>>, +n: U32, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  ec: {U32.is_eq(n, k) == c : Bool},
  +hget: {Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> Either<{Tr.Tree.get(~R.Ref, refs, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f : U32}>:
  match c:
    case True{}:
      +rv : R.Ref = R.Ref{f, at, R.Items.next(r, end), first}
      +ek = Q.eq.of(n, k, ec)
      +hg0 : {Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), n) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>} =
        (%Equal.sym(U32, n, k, ek) : {Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), _) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}; hget)
      +er = Ta.some_inj(R.Ref, rv, R.Ref{rf, rat, rnext, rfirst}, Equal.trans(Maybe<&2, R.Ref>, Some{rv}, Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), n), Some{R.Ref{rf, rat, rnext, rfirst}},
        Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), n), Some{rv}, Tl.get.same(~R.Ref, refs, n, rv)), hg0))
      Inr{Equal.sym(U32, f, rf, Equal.cong(R.Ref, U32, z => ref.f(z), rv, R.Ref{rf, rat, rnext, rfirst}, er))}
    case False{}:
      +rv : R.Ref = R.Ref{f, at, R.Items.next(r, end), first}
      Inl{Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, refs, k), Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), k), Some{R.Ref{rf, rat, rnext, rfirst}},
        Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, rv), k), Tr.Tree.get(~R.Ref, refs, k), Tl.get.other(~R.Ref, refs, n, k, rv, ec)), hget)}

def add.ref.either.join(+f: U32, +first: U32, +at: U32, +r: List<&2, I.Item>, +end: U32,
  +refs: Tr.Tree<Maybe<&2, R.Ref>>, +n: U32, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  res: Either<{Tr.Tree.get(~R.Ref, Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f : U32}>)
  -> Either<{Tr.Tree.get(~R.Ref, refs, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f : U32}>:
  match res:
    case Inr{e}:
      Inr{e}
    case Inl{hget}:
      add.ref.f_ge.k(U32.is_eq(n, k), f, first, at, r, end, refs, n, k, rf, rat, rnext, rfirst, {==}, hget)

def add.ref.either(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, Ps.Alias>, xs: List<&2, I.Item>, +end: U32, b: R.Known,
  +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hget: {Tr.Tree.get(~R.Ref, Mb.Known.refs(R.Known.add(f, first, ns, al, xs, end, b)), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(b), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f : U32}>:
  match xs b:
    case Nil{} R.Known{_, _, _, _}:
      Inl{hget}
    case Con{I.Item{+at, +ds}, +r} R.Known{+decls, +refs, +n, +ok}:
      +b1 : R.Known = R.Known{R.Decls.all(R.Decl.list(ds, ns, al), n, decls), Tr.Tree.add(~R.Ref, refs, n, R.Ref{f, at, R.Items.next(r, end), first}), U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}
      add.ref.either.join(f, first, at, r, end, refs, n, k, rf, rat, rnext, rfirst,
        add.ref.either(f, first, ns, al, r, end, b1, k, rf, rat, rnext, rfirst, hget))

def files.ref.ge.add(+f0: U32, +b: R.Known, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  sp: Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(R.Known.and(b, U32.is_lt(f0, 4294967295))), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f0 : U32}>)
  -> Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(b), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {U32.is_le(f0, rf) == True{} : Bool}>:
  match sp:
    case Inl{hg0}:
      Inl{(%known.and.refs(b, U32.is_lt(f0, 4294967295)) : {Tr.Tree.get(~R.Ref, _, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}; hg0)}
    case Inr{ef}:
      Inr{(%Equal.sym(U32, rf, f0, ef) : {U32.is_le(f0, _) == True{} : Bool}; Oi.u32.le_refl(f0))}

def files.ref.ge.join(+f0: U32, +b: R.Known, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +xs: List<&2, I.Item>, +end: U32, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hf0: {U32.is_lt(f0, 4294967295) == True{} : Bool},
  res: Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(R.Known.add(f0, R.Known.n(b), ns, al, xs, end, R.Known.and(b, U32.is_lt(f0, 4294967295)))), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {U32.is_le(U32.add(f0, 1), rf) == True{} : Bool}>)
  -> Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(b), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {U32.is_le(f0, rf) == True{} : Bool}>:
  match res:
    case Inr{hle}:
      Inr{Oi.u32.le_trans(f0, U32.add(f0, 1), rf, Oi.u32.lt_weak(f0, U32.add(f0, 1), Oi.u32.lt_inc(f0, hf0)), hle)}
    case Inl{hg1}:
      files.ref.ge.add(f0, b, k, rf, rat, rnext, rfirst, add.ref.either(f0, R.Known.n(b), ns, al, xs, end, R.Known.and(b, U32.is_lt(f0, 4294967295)), k, rf, rat, rnext, rfirst, hg1))

def files.ref.ge(fs: List<&2, R.Scan>, +f0: U32, +b: R.Known, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hok: {Mb.Files.ok(fs, f0, R.Known.n(b)) == True{} : Bool},
  +hget: {Tr.Tree.get(~R.Ref, Mb.Known.refs(R.Known.files(fs, f0, b)), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(b), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {U32.is_le(f0, rf) == True{} : Bool}>:
  match fs:
    case Nil{}:
      Inl{hget}
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +r}:
      +hf0 = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hrest = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))))), hok)
      +hfr = K.and.r(Mb.Range.ok(xs, R.Known.n(b)), Mb.Files.ok(r, U32.add(f0, 1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs)))), hrest)
      +ba = R.Known.and(b, U32.is_lt(f0, 4294967295))
      +b1 = R.Known.add(f0, R.Known.n(b), ns, al, xs, end, ba)
      +en1 : {R.Known.n(b1) == U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))) : U32} =
        Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, xs))), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))),
          Mb.add.n(f0, R.Known.n(b), ns, al, xs, end, ba),
          Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, xs))), R.Known.n(ba), R.Known.n(b), known.and.n(b, U32.is_lt(f0, 4294967295))))
      files.ref.ge.join(f0, b, ns, al, xs, end, k, rf, rat, rnext, rfirst, hf0,
        files.ref.ge(r, U32.add(f0, 1), b1, k, rf, rat, rnext, rfirst,
          (%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b), U32.from_nat(List.length(&2, I.Item, xs))), en1) : {Mb.Files.ok(r, U32.add(f0, 1), _) == True{} : Bool}; hfr),
          hget))

# Data-tracked prefix history for on-demand Pre.Inv
# -------------------------------------------------

type PreStep is Data:
  PreStep{f: U32, p: X.Bytes, ns: X.Bytes, al: List<&2, Ps.Alias>, xs: List<&2, I.Item>, end: U32}

def Pre.b(ps: List<&2, PreStep>) -> R.Known:
  match ps:
    case Nil{}:
      R.Known{Nm.Trie.empty{}, Tr.Tree.none{}, 0, True{}}
    case Con{PreStep{+f, _, ns, al, xs, end}, r}:
      +b = Pre.b(r)
      R.Known.add(f, R.Known.n(b), ns, al, xs, end, R.Known.and(b, U32.is_lt(f, 4294967295)))

def Pre.t(ps: List<&2, PreStep>) -> Tr.Tree<Maybe<&2, R.Scan>>:
  match ps:
    case Nil{}:
      Tr.Tree.none{}
    case Con{PreStep{f, p, ns, al, xs, end}, r}:
      Tr.Tree.add(~R.Scan, Pre.t(r), f, R.Scan{p, ns, al, xs, end})

def Pre.f(ps: List<&2, PreStep>) -> U32:
  match ps:
    case Nil{}:
      0
    case Con{PreStep{f, _, _, _, _, _}, _}:
      U32.add(f, 1)

def Pre.valid(ps: List<&2, PreStep>, +path: X.Bytes) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{PreStep{+f, p, _, _, xs, _}, +r}:
      Bool.and(U32.is_eq(f, Pre.f(r)),
        Bool.and(U32.is_lt(f, 4294967295),
          Bool.and(Mb.Range.ok(xs, R.Known.n(Pre.b(r))),
            Bool.and(Bool.not(Sd.Name.is_eq(p, path)), Pre.valid(r, path)))))

def pre.ref.ge(ps: List<&2, PreStep>, +path: X.Bytes, +k: U32,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +hge: {U32.is_le(R.Known.n(Pre.b(ps)), k) == True{} : Bool})
  -> {Tr.Tree.get(~R.Ref, Mb.Known.refs(Pre.b(ps)), k) == None{} : Maybe<&2, R.Ref>}:
  match ps:
    case Nil{}:
      {==}
    case Con{PreStep{+f0, +p0, +ns0, +al0, +xs0, +end0}, +r}:
      +h1 = K.and.r(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +hrng = K.and.l(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)), h2)
      +h3 = K.and.r(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)), h2)
      +hvr = K.and.r(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path), h3)
      +b0 = Pre.b(r)
      +ba = R.Known.and(b0, U32.is_lt(f0, 4294967295))
      +b1 = R.Known.add(f0, R.Known.n(b0), ns0, al0, xs0, end0, ba)
      +en1 : {R.Known.n(b1) == U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))) : U32} =
        Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, xs0))), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))),
          Mb.add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, ba),
          Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, xs0))), R.Known.n(ba), R.Known.n(b0), known.and.n(b0, U32.is_lt(f0, 4294967295))))
      +hrba : {Mb.Range.ok(xs0, R.Known.n(ba)) == True{} : Bool} = (%Equal.sym(U32, R.Known.n(ba), R.Known.n(b0), known.and.n(b0, U32.is_lt(f0, 4294967295))) : {Mb.Range.ok(xs0, _) == True{} : Bool}; hrng)
      +hge0 : {U32.is_le(U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, xs0))), k) == True{} : Bool} =
        (%Mb.add.n(f0, R.Known.n(b0), ns0, al0, xs0, end0, ba) : {U32.is_le(_, k) == True{} : Bool}; hge)
      Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(ba), k), None{},
        Mb.add.ref.ge(f0, R.Known.n(b0), ns0, al0, xs0, end0, ba, k, hrba, hge0),
        (%Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Mb.Known.refs(ba), Mb.Known.refs(b0), known.and.refs(b0, U32.is_lt(f0, 4294967295))) : {Tr.Tree.get(~R.Ref, _, k) == None{} : Maybe<&2, R.Ref>};
          pre.ref.ge(r, path, k, hvr, Oi.u32.le_trans(R.Known.n(b0), R.Known.n(b1), k,
            (%Equal.sym(U32, R.Known.n(b1), U32.add(R.Known.n(b0), U32.from_nat(List.length(&2, I.Item, xs0))), en1) : {U32.is_le(R.Known.n(b0), _) == True{} : Bool}; Mb.range.le(xs0, R.Known.n(b0), hrng)), hge))))

def pre.ref.f_lt.go(+f0: U32, +r: List<&2, PreStep>, +path: X.Bytes, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +ef0: {f0 == Pre.f(r) : U32},
  +hf0: {U32.is_lt(f0, 4294967295) == True{} : Bool},
  +hvr: {Pre.valid(r, path) == True{} : Bool},
  sp: Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(R.Known.and(Pre.b(r), U32.is_lt(f0, 4294967295))), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {rf == f0 : U32}>,
  ih: @+hg: {Tr.Tree.get(~R.Ref, Mb.Known.refs(Pre.b(r)), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>} -> {U32.is_lt(rf, Pre.f(r)) == True{} : Bool})
  -> {U32.is_lt(rf, U32.add(f0, 1)) == True{} : Bool}:
  match sp:
    case Inl{hg0}:
      +hrf = ih((%known.and.refs(Pre.b(r), U32.is_lt(f0, 4294967295)) : {Tr.Tree.get(~R.Ref, _, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}; hg0))
      Q.lt.trans(rf, f0, U32.add(f0, 1), (%Equal.sym(U32, f0, Pre.f(r), ef0) : {U32.is_lt(rf, _) == True{} : Bool}; hrf), Oi.u32.lt_inc(f0, hf0))
    case Inr{ef}:
      %Equal.sym(U32, rf, f0, ef) : {U32.is_lt(_, U32.add(f0, 1)) == True{} : Bool}
      Oi.u32.lt_inc(f0, hf0)

def pre.ref.f_lt(ps: List<&2, PreStep>, +path: X.Bytes, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +hget: {Tr.Tree.get(~R.Ref, Mb.Known.refs(Pre.b(ps)), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> {U32.is_lt(rf, Pre.f(ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      Ta.none_ne_some(R.Ref, {U32.is_lt(rf, 0) == True{} : Bool}, R.Ref{rf, rat, rnext, rfirst}, hget)
    case Con{PreStep{+f0, +p0, +ns0, +al0, +xs0, +end0}, +r}:
      +ef0 = Q.eq.of(f0, Pre.f(r), K.and.l(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv))
      +h1 = K.and.r(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv)
      +hf0 = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +h3 = K.and.r(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)), h2)
      +hvr = K.and.r(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path), h3)
      +b0 = Pre.b(r)
      pre.ref.f_lt.go(f0, r, path, k, rf, rat, rnext, rfirst, ef0, hf0, hvr,
        add.ref.either(f0, R.Known.n(b0), ns0, al0, xs0, end0, R.Known.and(b0, U32.is_lt(f0, 4294967295)), k, rf, rat, rnext, rfirst, hget),
        +hg => pre.ref.f_lt(r, path, k, rf, rat, rnext, rfirst, hvr, hg))

def pre.tab.ge(ps: List<&2, PreStep>, +path: X.Bytes, +f: U32,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +hge: {U32.is_le(Pre.f(ps), f) == True{} : Bool})
  -> {Tr.Tree.get(~R.Scan, Pre.t(ps), f) == None{} : Maybe<&2, R.Scan>}:
  match ps:
    case Nil{}:
      {==}
    case Con{PreStep{+f0, +p0, +ns0, +al0, +xs0, +end0}, +r}:
      +ef0 = Q.eq.of(f0, Pre.f(r), K.and.l(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv))
      +h1 = K.and.r(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv)
      +hf0 = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +h3 = K.and.r(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)), h2)
      +hvr = K.and.r(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path), h3)
      +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
      Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, Pre.t(r), f0, s0), f), Tr.Tree.get(~R.Scan, Pre.t(r), f), None{},
        Tl.get.other(~R.Scan, Pre.t(r), f0, f, s0, Q.lt.ne(f0, f, Q.lt.le.trans(f0, U32.add(f0, 1), f, Oi.u32.lt_inc(f0, hf0), hge))),
        pre.tab.ge(r, path, f, hvr, (%ef0 : {U32.is_le(_, f) == True{} : Bool}; Oi.u32.le_trans(f0, U32.add(f0, 1), f, Oi.u32.lt_weak(f0, U32.add(f0, 1), Oi.u32.lt_inc(f0, hf0)), hge))))

def pre.tab.path.k(c: Bool, +t0: Tr.Tree<Maybe<&2, R.Scan>>, +f0: U32, +s0: R.Scan, +f: U32, +s: R.Scan, +path: X.Bytes,
  ec: {U32.is_eq(f0, f) == c : Bool},
  +hp0: {Sd.Name.is_eq(R.Scan.path(s0), path) == False{} : Bool},
  +hget: {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f) == Some{s} : Maybe<&2, R.Scan>},
  ih: @+hg: {Tr.Tree.get(~R.Scan, t0, f) == Some{s} : Maybe<&2, R.Scan>} -> {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool})
  -> {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}:
  match c:
    case True{}:
      +ef = Q.eq.of(f0, f, ec)
      +hg0 : {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f0) == Some{s} : Maybe<&2, R.Scan>} =
        (%Equal.sym(U32, f0, f, ef) : {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), _) == Some{s} : Maybe<&2, R.Scan>}; hget)
      +es = Ta.some_inj(R.Scan, s0, s, Equal.trans(Maybe<&2, R.Scan>, Some{s0}, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f0), Some{s},
        Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f0), Some{s0}, Tl.get.same(~R.Scan, t0, f0, s0)), hg0))
      %es : {Sd.Name.is_eq(R.Scan.path(_), path) == False{} : Bool}
      hp0
    case False{}:
      ih(Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, t0, f), Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f), Some{s},
        Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, f0, s0), f), Tr.Tree.get(~R.Scan, t0, f), Tl.get.other(~R.Scan, t0, f0, f, s0, ec)), hget))

def pre.tab.path(ps: List<&2, PreStep>, +path: X.Bytes, +f: U32, +s: R.Scan,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +hget: {Tr.Tree.get(~R.Scan, Pre.t(ps), f) == Some{s} : Maybe<&2, R.Scan>})
  -> {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}:
  match ps:
    case Nil{}:
      Ta.none_ne_some(R.Scan, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}, s, hget)
    case Con{PreStep{+f0, +p0, +ns0, +al0, +xs0, +end0}, +r}:
      +h1 = K.and.r(U32.is_eq(f0, Pre.f(r)), Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)))), hv)
      +h2 = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path))), h1)
      +h3 = K.and.r(Mb.Range.ok(xs0, R.Known.n(Pre.b(r))), Bool.and(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path)), h2)
      +hp0 = Ta.bool.not_t(Sd.Name.is_eq(p0, path), K.and.l(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path), h3))
      +hvr = K.and.r(Bool.not(Sd.Name.is_eq(p0, path)), Pre.valid(r, path), h3)
      +s0 : R.Scan = R.Scan{p0, ns0, al0, xs0, end0}
      pre.tab.path.k(U32.is_eq(f0, f), Pre.t(r), f0, s0, f, s, path, {==}, hp0, hget,
        +hg => pre.tab.path(r, path, f, s, hvr, hg))

# Edges.of preservation outside [ih, ih + len(xs))
# ------------------------------------------------

def edges.of.same_outside.pack(+k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +sp: X.Bytes, +sns: X.Bytes, +sal: List<&2, Ps.Alias>, +sxs: List<&2, I.Item>, +send: U32,
  +e0: Tr.Tree<Maybe<&2, List<&2, U32>>>, +d: R.Decls(), +all1: Nm.Trie<X.Pack>, +all2: Nm.Trie<X.Pack>,
  ep: {Nm.Trie.get(X.Pack, sp, all1) == Nm.Trie.get(X.Pack, sp, all2) : Maybe<&2, X.Pack>})
  -> {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, e0}, d, all1), k) ==
      R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, e0}, d, all2), k) : List<&2, U32>}:
  %ep : {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, e0}, d, all1), k) ==
         R.Walk.edges(R.Walk{Tr.Tree.none{}, R.Slices(sxs, rfirst, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, _, X.Pack.end{}), Nil{}), Tr.Tree.none{}),
           List.append(&2, U32, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Slices(sxs, rfirst, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, _, X.Pack.end{}), Nil{}), Tr.Tree.none{}), k), Nil{}), Nil{}), sns, sal, d, Nil{}), Nil{}),
           Tr.Tree.add(~List<&2, U32>, e0, k, R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, R.Slices(sxs, rfirst, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, _, X.Pack.end{}), Nil{}), Tr.Tree.none{}), k), Nil{}), Nil{}), sns, sal, d, Nil{}))}, k) : List<&2, U32>}
  {==}

def edges.of.same_outside.s(ms: Maybe<&2, R.Scan>, +b1: R.Known, +files1: Tr.Tree<Maybe<&2, R.Scan>>, +b2: R.Known, +files2: Tr.Tree<Maybe<&2, R.Scan>>,
  +all1: Nm.Trie<X.Pack>, +all2: Nm.Trie<X.Pack>, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +ems: {Tr.Tree.get(~R.Scan, files1, rf) == ms : Maybe<&2, R.Scan>},
  +ed: {R.Known.decls(b1) == R.Known.decls(b2) : R.Decls()},
  +ef: {Tr.Tree.get(~R.Scan, files1, rf) == Tr.Tree.get(~R.Scan, files2, rf) : Maybe<&2, R.Scan>},
  hp: @+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, files1, rf) == Some{s} : Maybe<&2, R.Scan>} ->
    {Nm.Trie.get(X.Pack, R.Scan.path(s), all1) == Nm.Trie.get(X.Pack, R.Scan.path(s), all2) : Maybe<&2, X.Pack>})
  -> {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, ms, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
      R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Tr.Tree.get(~R.Scan, files2, rf), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b2), all2), k) : List<&2, U32>}:
  match ms:
    case None{}:
      %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files2, rf), None{}, Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files2, rf), Tr.Tree.get(~R.Scan, files1, rf), None{}, Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files1, rf), Tr.Tree.get(~R.Scan, files2, rf), ef), ems)) :
        {Nil{} == R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, _, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b2), all2), k) : List<&2, U32>}
      {==}
    case Some{R.Scan{+sp, +sns, +sal, +sxs, +send}}:
      +ef2 = Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files2, rf), Tr.Tree.get(~R.Scan, files1, rf), Some{R.Scan{sp, sns, sal, sxs, send}},
        Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files1, rf), Tr.Tree.get(~R.Scan, files2, rf), ef), ems)
      +ep = hp(R.Scan{sp, sns, sal, sxs, send}, ems)
      %Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, files2, rf), Some{R.Scan{sp, sns, sal, sxs, send}}, ef2) :
        {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
         R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, _, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b2), all2), k) : List<&2, U32>}
      %ed : {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
             R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Some{R.Scan{sp, sns, sal, sxs, send}}, R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, _, all2), k) : List<&2, U32>}
      edges.of.same_outside.pack(k, rf, rat, rnext, rfirst, sp, sns, sal, sxs, send, Tr.Tree.none{}, R.Known.decls(b1), all1, all2, ep)

def edges.of.same_outside.some(+b1: R.Known, +files1: Tr.Tree<Maybe<&2, R.Scan>>, +b2: R.Known, +files2: Tr.Tree<Maybe<&2, R.Scan>>,
  +all1: Nm.Trie<X.Pack>, +all2: Nm.Trie<X.Pack>, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +emr: {R.Known.ref(b1, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>},
  +ed: {R.Known.decls(b1) == R.Known.decls(b2) : R.Decls()},
  +er: {R.Known.ref(b1, k) == R.Known.ref(b2, k) : Maybe<&2, R.Ref>},
  pair: {Tr.Tree.get(~R.Scan, files1, rf) == Tr.Tree.get(~R.Scan, files2, rf) : Maybe<&2, R.Scan>} &
        (@+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, files1, rf) == Some{s} : Maybe<&2, R.Scan>} ->
          {Nm.Trie.get(X.Pack, R.Scan.path(s), all1) == Nm.Trie.get(X.Pack, R.Scan.path(s), all2) : Maybe<&2, X.Pack>}))
  -> {R.Edges.of(R.Memo{b1, files1, Nil{}, Tr.Tree.none{}}, all1, k) == R.Edges.of(R.Memo{b2, files2, Nil{}, Tr.Tree.none{}}, all2, k) : List<&2, U32>}:
  (+ef, hp) = pair
  +er2 = Equal.trans(Maybe<&2, R.Ref>, R.Known.ref(b2, k), R.Known.ref(b1, k), Some{R.Ref{rf, rat, rnext, rfirst}}, Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b1, k), R.Known.ref(b2, k), er), emr)
  %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b1, k), Some{R.Ref{rf, rat, rnext, rfirst}}, emr) :
    {R.Walk.edges(R.Walk.visit(k, _, R.Ref.file(_, files1), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
     R.Edges.of(R.Memo{b2, files2, Nil{}, Tr.Tree.none{}}, all2, k) : List<&2, U32>}
  %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b2, k), Some{R.Ref{rf, rat, rnext, rfirst}}, er2) :
    {R.Walk.edges(R.Walk.visit(k, Some{R.Ref{rf, rat, rnext, rfirst}}, Tr.Tree.get(~R.Scan, files1, rf), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
     R.Walk.edges(R.Walk.visit(k, _, R.Ref.file(_, files2), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b2), all2), k) : List<&2, U32>}
  edges.of.same_outside.s(Tr.Tree.get(~R.Scan, files1, rf), b1, files1, b2, files2, all1, all2, k, rf, rat, rnext, rfirst, {==}, ed, ef, hp)

def edges.of.same_outside.r(mr: Maybe<&2, R.Ref>, +b1: R.Known, +files1: Tr.Tree<Maybe<&2, R.Scan>>, +b2: R.Known, +files2: Tr.Tree<Maybe<&2, R.Scan>>,
  +all1: Nm.Trie<X.Pack>, +all2: Nm.Trie<X.Pack>, +k: U32,
  +emr: {R.Known.ref(b1, k) == mr : Maybe<&2, R.Ref>},
  +ed: {R.Known.decls(b1) == R.Known.decls(b2) : R.Decls()},
  +er: {R.Known.ref(b1, k) == R.Known.ref(b2, k) : Maybe<&2, R.Ref>},
  hfile: @+rf: U32 -> @+rat: U32 -> @+rnext: U32 -> @+rfirst: U32 ->
    @+hr: {R.Known.ref(b1, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>} ->
    {Tr.Tree.get(~R.Scan, files1, rf) == Tr.Tree.get(~R.Scan, files2, rf) : Maybe<&2, R.Scan>} &
      (@+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, files1, rf) == Some{s} : Maybe<&2, R.Scan>} ->
        {Nm.Trie.get(X.Pack, R.Scan.path(s), all1) == Nm.Trie.get(X.Pack, R.Scan.path(s), all2) : Maybe<&2, X.Pack>}))
  -> {R.Edges.of(R.Memo{b1, files1, Nil{}, Tr.Tree.none{}}, all1, k) == R.Edges.of(R.Memo{b2, files2, Nil{}, Tr.Tree.none{}}, all2, k) : List<&2, U32>}:
  match mr:
    case None{}:
      +er2 = Equal.trans(Maybe<&2, R.Ref>, R.Known.ref(b2, k), R.Known.ref(b1, k), None{}, Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b1, k), R.Known.ref(b2, k), er), emr)
      %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b1, k), None{}, emr) :
        {R.Walk.edges(R.Walk.visit(k, _, R.Ref.file(_, files1), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b1), all1), k) ==
         R.Edges.of(R.Memo{b2, files2, Nil{}, Tr.Tree.none{}}, all2, k) : List<&2, U32>}
      %Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(b2, k), None{}, er2) :
        {Nil{} == R.Walk.edges(R.Walk.visit(k, _, R.Ref.file(_, files2), R.Walk{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, Tr.Tree.none{}}, R.Known.decls(b2), all2), k) : List<&2, U32>}
      {==}
    case Some{R.Ref{+rf, +rat, +rnext, +rfirst}}:
      edges.of.same_outside.some(b1, files1, b2, files2, all1, all2, k, rf, rat, rnext, rfirst, emr, ed, er, hfile(rf, rat, rnext, rfirst, emr))

def edges.of.same_outside(+b1: R.Known, +files1: Tr.Tree<Maybe<&2, R.Scan>>, +b2: R.Known, +files2: Tr.Tree<Maybe<&2, R.Scan>>,
  +all1: Nm.Trie<X.Pack>, +all2: Nm.Trie<X.Pack>, +k: U32,
  +ed: {R.Known.decls(b1) == R.Known.decls(b2) : R.Decls()},
  +er: {R.Known.ref(b1, k) == R.Known.ref(b2, k) : Maybe<&2, R.Ref>},
  hfile: @+rf: U32 -> @+rat: U32 -> @+rnext: U32 -> @+rfirst: U32 ->
    @+hr: {R.Known.ref(b1, k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>} ->
    {Tr.Tree.get(~R.Scan, files1, rf) == Tr.Tree.get(~R.Scan, files2, rf) : Maybe<&2, R.Scan>} &
      (@+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, files1, rf) == Some{s} : Maybe<&2, R.Scan>} ->
        {Nm.Trie.get(X.Pack, R.Scan.path(s), all1) == Nm.Trie.get(X.Pack, R.Scan.path(s), all2) : Maybe<&2, X.Pack>}))
  -> {R.Edges.of(R.Memo{b1, files1, Nil{}, Tr.Tree.none{}}, all1, k) == R.Edges.of(R.Memo{b2, files2, Nil{}, Tr.Tree.none{}}, all2, k) : List<&2, U32>}:
  edges.of.same_outside.r(R.Known.ref(b1, k), b1, files1, b2, files2, all1, all2, k, {==}, ed, er, hfile)

# Outside-hit file/path disjointness using Data prefix ps
# -------------------------------------------------------

def memo.edges.of_any(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs1: List<&2, R.Scan>, +fs2: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +k: U32)
  -> {R.Edges.of(R.Memo{b, files, fs1, Tr.Tree.none{}}, all, k) == R.Edges.of(R.Memo{b, files, fs2, Tr.Tree.none{}}, all, k) : List<&2, U32>}:
  {==}

def hit.outside.lt(+ps: List<&2, PreStep>, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +suf: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == ih : U32},
  +hfh: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, ih) == True{} : Bool},
  +hsuf_ok: {Mb.Files.ok(suf, U32.add(Pre.f(ps), 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hlt: {U32.is_lt(k, ih) == True{} : Bool},
  +hr: {R.Known.ref(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> {Tr.Tree.get(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), rf) ==
      Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), Pre.f(ps), R.Scan{path, ns, al, xs, end}), rf) : Maybe<&2, R.Scan>} &
     (@+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), rf) == Some{s} : Maybe<&2, R.Scan>} ->
       {Nm.Trie.get(X.Pack, R.Scan.path(s), all) == Nm.Trie.get(X.Pack, R.Scan.path(s), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)) : Maybe<&2, X.Pack>}):
  +b0 = Pre.b(ps)
  +t0 = Pre.t(ps)
  +fh = Pre.f(ps)
  +ba = R.Known.and(b0, U32.is_lt(fh, 4294967295))
  +b1 = R.Known.add(fh, ih, ns, al, ys, end, ba)
  +bf = R.Known.files(suf, U32.add(fh, 1), b1)
  +ff = R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}))
  +en1 : {R.Known.n(b1) == U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))) : U32} =
    Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, ys))), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))),
      Mb.add.n(fh, ih, ns, al, ys, end, ba),
      Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, ys))), R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)))
  +hrba : {Mb.Range.ok(ys, R.Known.n(ba)) == True{} : Bool} = (%Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {Mb.Range.ok(ys, _) == True{} : Bool}; hry)
  +hlt_b1 : {U32.is_lt(k, R.Known.n(b1)) == True{} : Bool} =
    (%Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {U32.is_lt(k, _) == True{} : Bool};
      Q.lt.le.trans(k, ih, U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), hlt, Mb.range.le(ys, ih, hry)))
  +hsuf_ok1 : {Mb.Files.ok(suf, U32.add(fh, 1), R.Known.n(b1)) == True{} : Bool} =
    (%Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {Mb.Files.ok(suf, U32.add(fh, 1), _) == True{} : Bool}; hsuf_ok)
  +hr_b0 : {Tr.Tree.get(~R.Ref, Mb.Known.refs(b0), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>} =
    Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b0), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Some{R.Ref{rf, rat, rnext, rfirst}},
      Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(b0), k),
        Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(b0), k),
          Mb.files.ref.lt(suf, U32.add(fh, 1), b1, k, hsuf_ok1, hlt_b1),
          Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(ba), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(b0), k),
            Mb.add.ref.lt(fh, ih, ns, al, ys, end, ba, k, hrba, (%Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {U32.is_lt(k, _) == True{} : Bool}; hlt)),
            Equal.cong(Tr.Tree<Maybe<&2, R.Ref>>, Maybe<&2, R.Ref>, z => Tr.Tree.get(~R.Ref, z, k), Mb.Known.refs(ba), Mb.Known.refs(b0), known.and.refs(b0, U32.is_lt(fh, 4294967295)))))),
      Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), R.Known.ref(bf, k), Some{R.Ref{rf, rat, rnext, rfirst}},
        Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(bf, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Mb.known.ref_eq(bf, k)), hr))
  +hrflt = pre.ref.f_lt(ps, path, k, rf, rat, rnext, rfirst, hv, hr_b0)
  +hne = Oi.u32.ne_gt(fh, rf, hrflt)
  (Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), rf), Tr.Tree.get(~R.Scan, ff, rf),
     Tl.get.other(~R.Scan, ff, fh, rf, R.Scan{path, ns, al, xs, end}, hne)),
   +s => +hs =>
     Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, R.Scan.path(s), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)), Nm.Trie.get(X.Pack, R.Scan.path(s), all),
       Np.get.other(X.Pack, R.Scan.path(s), path, Some{X.Pack.of(bs)}, all,
         pre.tab.path(ps, path, rf, s, hv,
           Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, t0, rf), Tr.Tree.get(~R.Scan, ff, rf), Some{s},
             Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, ff, rf), Tr.Tree.get(~R.Scan, t0, rf),
               Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, ff, rf),
                 Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), rf), Tr.Tree.get(~R.Scan, t0, rf),
                 Mb.files.tab.lt(suf, U32.add(fh, 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), rf, hsuf_ok, Q.lt.trans(rf, fh, U32.add(fh, 1), hrflt, Oi.u32.lt_inc(fh, hfh))),
                 Tl.get.other(~R.Scan, t0, fh, rf, R.Scan{path, ns, al, ys, end}, hne))),
             hs)))))

def hit.outside.ge.f(+fh: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32, +k: U32, +b1: R.Known,
  +hnone: {Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k) == None{} : Maybe<&2, R.Ref>},
  sp: Either<{Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>}, {U32.is_le(U32.add(fh, 1), rf) == True{} : Bool}>)
  -> {U32.is_le(U32.add(fh, 1), rf) == True{} : Bool}:
  match sp:
    case Inr{h}:
      h
    case Inl{hsome}:
      Ta.none_ne_some(R.Ref, {U32.is_le(U32.add(fh, 1), rf) == True{} : Bool}, R.Ref{rf, rat, rnext, rfirst},
        Equal.trans(Maybe<&2, R.Ref>, None{}, Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), Some{R.Ref{rf, rat, rnext, rfirst}},
          Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), None{}, hnone), hsome))

def hit.outside.ge.path(+t0: Tr.Tree<Maybe<&2, R.Scan>>, +fh: U32, +s0: R.Scan, +rf: U32, +s: R.Scan, +path: X.Bytes,
  +hnone: {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf) == None{} : Maybe<&2, R.Scan>},
  sp: Either<{Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf) == Some{s} : Maybe<&2, R.Scan>}, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}>)
  -> {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}:
  match sp:
    case Inr{h}:
      h
    case Inl{hsome}:
      Ta.none_ne_some(R.Scan, {Sd.Name.is_eq(R.Scan.path(s), path) == False{} : Bool}, s,
        Equal.trans(Maybe<&2, R.Scan>, None{}, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf), Some{s},
          Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf), None{}, hnone), hsome))

def hit.outside.ge(+ps: List<&2, PreStep>, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +suf: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +k: U32, +rf: U32, +rat: U32, +rnext: U32, +rfirst: U32,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == ih : U32},
  +hfh: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, ih) == True{} : Bool},
  +hsuf_ok: {Mb.Files.ok(suf, U32.add(Pre.f(ps), 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hsuf0: {R.Scans.hits(suf, path, 0n) == 0n : Nat},
  +hge: {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), k) == True{} : Bool},
  +hr: {R.Known.ref(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), k) == Some{R.Ref{rf, rat, rnext, rfirst}} : Maybe<&2, R.Ref>})
  -> {Tr.Tree.get(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), rf) ==
      Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), Pre.f(ps), R.Scan{path, ns, al, xs, end}), rf) : Maybe<&2, R.Scan>} &
     (@+s: R.Scan -> @+hs: {Tr.Tree.get(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), rf) == Some{s} : Maybe<&2, R.Scan>} ->
       {Nm.Trie.get(X.Pack, R.Scan.path(s), all) == Nm.Trie.get(X.Pack, R.Scan.path(s), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)) : Maybe<&2, X.Pack>}):
  +b0 = Pre.b(ps)
  +t0 = Pre.t(ps)
  +fh = Pre.f(ps)
  +ba = R.Known.and(b0, U32.is_lt(fh, 4294967295))
  +b1 = R.Known.add(fh, ih, ns, al, ys, end, ba)
  +bf = R.Known.files(suf, U32.add(fh, 1), b1)
  +s0 : R.Scan = R.Scan{path, ns, al, ys, end}
  +ff = R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, s0))
  +en1 : {R.Known.n(b1) == U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))) : U32} =
    Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, ys))), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))),
      Mb.add.n(fh, ih, ns, al, ys, end, ba),
      Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, ys))), R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)))
  +hrba : {Mb.Range.ok(ys, R.Known.n(ba)) == True{} : Bool} = (%Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {Mb.Range.ok(ys, _) == True{} : Bool}; hry)
  +hsuf_ok1 : {Mb.Files.ok(suf, U32.add(fh, 1), R.Known.n(b1)) == True{} : Bool} =
    (%Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {Mb.Files.ok(suf, U32.add(fh, 1), _) == True{} : Bool}; hsuf_ok)
  +hnone_b1 : {Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k) == None{} : Maybe<&2, R.Ref>} =
    Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(b1), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(ba), k), None{},
      Mb.add.ref.ge(fh, ih, ns, al, ys, end, ba, k, hrba, (%Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {U32.is_le(U32.add(_, U32.from_nat(List.length(&2, I.Item, ys))), k) == True{} : Bool}; hge)),
      (%Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Mb.Known.refs(ba), Mb.Known.refs(b0), known.and.refs(b0, U32.is_lt(fh, 4294967295))) : {Tr.Tree.get(~R.Ref, _, k) == None{} : Maybe<&2, R.Ref>};
        pre.ref.ge(ps, path, k, hv, (%Equal.sym(U32, R.Known.n(b0), ih, eih) : {U32.is_le(_, k) == True{} : Bool}; Oi.u32.le_trans(ih, U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), k, Mb.range.le(ys, ih, hry), hge)))))
  +hrtab = Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), R.Known.ref(bf, k), Some{R.Ref{rf, rat, rnext, rfirst}},
    Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(bf, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Mb.known.ref_eq(bf, k)), hr)
  +hrfge = hit.outside.ge.f(fh, rf, rat, rnext, rfirst, k, b1, hnone_b1, files.ref.ge(suf, U32.add(fh, 1), b1, k, rf, rat, rnext, rfirst, hsuf_ok1, hrtab))
  +hrfgt = Q.lt.le.trans(fh, U32.add(fh, 1), rf, Oi.u32.lt_inc(fh, hfh), hrfge)
  +hne = Q.lt.ne(fh, rf, hrfgt)
  +hnone_t1 : {Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf) == None{} : Maybe<&2, R.Scan>} =
    Equal.trans(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, s0), rf), Tr.Tree.get(~R.Scan, t0, rf), None{},
      Tl.get.other(~R.Scan, t0, fh, rf, s0, hne),
      pre.tab.ge(ps, path, rf, hv, Oi.u32.lt_weak(fh, rf, hrfgt)))
  (Equal.sym(Maybe<&2, R.Scan>, Tr.Tree.get(~R.Scan, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), rf), Tr.Tree.get(~R.Scan, ff, rf),
     Tl.get.other(~R.Scan, ff, fh, rf, R.Scan{path, ns, al, xs, end}, hne)),
   +s => +hs =>
     Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, R.Scan.path(s), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)), Nm.Trie.get(X.Pack, R.Scan.path(s), all),
       Np.get.other(X.Pack, R.Scan.path(s), path, Some{X.Pack.of(bs)}, all,
         hit.outside.ge.path(t0, fh, s0, rf, s, path, hnone_t1, hits.zero.tab(suf, path, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, s0), rf, s, hsuf0, hs)))))

# Package the hit result from walking fs
# --------------------------------------

def Edit.Good(+b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs_all: List<&2, R.Scan>, +path: X.Bytes, +xs: List<&2, I.Item>,
  +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>, +mres: Maybe<&2, R.Memo>) -> Type:
  match mres:
    case None{}:
      Unit
    case Some{R.Memo{bn, filesn, fsn, edgesn}}:
      {R.Memo.ok(R.Memo{bn, filesn, fsn, Tr.Tree.none{}}) == True{} : Bool} &
        ({R.Memo{bn, filesn, fsn, Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo} &
          (@+i: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edgesn, i), R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), i))))

def edit.edge.out.in(c2: Bool, +ps: List<&2, PreStep>, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +suf: List<&2, R.Scan>, +fs_all: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  ec2: {U32.is_lt(k, U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs)))) == c2 : Bool},
  +hkge: {U32.is_le(ih, k) == True{} : Bool},
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == ih : U32},
  +hfh: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, ih) == True{} : Bool},
  +hrx: {Mb.Range.ok(xs, ih) == True{} : Bool},
  +hlen: {List.length(&2, I.Item, ys) == List.length(&2, I.Item, xs) : Nat},
  +hsuf_ok: {Mb.Files.ok(suf, U32.add(Pre.f(ps), 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hsuf0: {R.Scans.hits(suf, path, 0n) == 0n : Nat},
  +he_old: {Mw.Edges.ok(R.Memo{R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool},
  +em_eq: {R.Memo{Known.set_refs(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), R.Refs.set(xs, Pre.f(ps), ih, ih, end, Mb.Known.refs(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295))))))), Tr.Tree.add(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), Pre.f(ps), R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo})
  -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k)):
  match c2:
    case True{}:
      %Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), None{}, edges.drop.in(xs, ih, edges, k, hrx, hkge, ec2)) :
        S.Edge.Good(_, R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      Unit{}
    case False{}:
      +b0 = Pre.b(ps)
      +t0 = Pre.t(ps)
      +fh = Pre.f(ps)
      +bf = R.Known.files(suf, U32.add(fh, 1), R.Known.add(fh, ih, ns, al, ys, end, R.Known.and(b0, U32.is_lt(fh, 4294967295))))
      +ff = R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}))
      +bn = Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))
      +fn = Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end})
      +hkge_x = Oi.u32.lt_not_le(k, U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), ec2)
      +hkge_y : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), k) == True{} : Bool} = (%Equal.sym(Nat, List.length(&2, I.Item, ys), List.length(&2, I.Item, xs), hlen) : {U32.is_le(U32.add(ih, U32.from_nat(_)), k) == True{} : Bool}; hkge_x)
      +edrop = edges.drop.ge(xs, ih, edges, k, hrx, hkge_x)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), Tr.Tree.get(~List<&2, U32>, edges, k), edrop) :
        S.Edge.Good(_, R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      %em_eq : S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edges, k), R.Edges.of(_, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      +eedges : {R.Edges.of(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, k) == R.Edges.of(R.Memo{bn, fn, R.Scans.with(fs_all, path, xs), Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k) : List<&2, U32>} =
        Equal.trans(List<&2, U32>,
          R.Edges.of(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, k),
          R.Edges.of(R.Memo{bn, fn, Nil{}, Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k),
          R.Edges.of(R.Memo{bn, fn, R.Scans.with(fs_all, path, xs), Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k),
          edges.of.same_outside(bf, ff, bn, fn, all, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k,
            Equal.sym(R.Decls(), R.Known.decls(bn), R.Known.decls(bf), known.set_refs.decls(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))),
            Equal.trans(Maybe<&2, R.Ref>, R.Known.ref(bf, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), R.Known.ref(bn, k), Mb.known.ref_eq(bf, k),
              Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bn), k), R.Known.ref(bn, k),
                (%Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Mb.Known.refs(bn), R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)), known.set_refs.refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))) : {Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k) == Tr.Tree.get(~R.Ref, _, k) : Maybe<&2, R.Ref>};
                  Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), refs.set.ge(xs, fh, ih, ih, end, Mb.Known.refs(bf), k, hrx, hkge_x))),
                Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(bn, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bn), k), Mb.known.ref_eq(bn, k)))),
            +rf => +rat => +rnext => +rfirst => +hr =>
              hit.outside.ge(ps, ih, path, ns, al, ys, xs, end, suf, all, bs, k, rf, rat, rnext, rfirst, hv, eih, hfh, hry, hsuf_ok, hsuf0, hkge_y, hr)),
          memo.edges.of_any(bn, fn, Nil{}, R.Scans.with(fs_all, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      %eedges : S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edges, k), _)
      Mw.edges.ok.to_good(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, edges, he_old, k)

def edit.edge.out(c1: Bool, +ps: List<&2, PreStep>, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +suf: List<&2, R.Scan>, +fs_all: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>, +k: U32,
  +ec1: {U32.is_lt(k, ih) == c1 : Bool},
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == ih : U32},
  +hfh: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, ih) == True{} : Bool},
  +hrx: {Mb.Range.ok(xs, ih) == True{} : Bool},
  +hlen: {List.length(&2, I.Item, ys) == List.length(&2, I.Item, xs) : Nat},
  +hsuf_ok: {Mb.Files.ok(suf, U32.add(Pre.f(ps), 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hsuf0: {R.Scans.hits(suf, path, 0n) == 0n : Nat},
  +he_old: {Mw.Edges.ok(R.Memo{R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool},
  +em_eq: {R.Memo{Known.set_refs(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), R.Refs.set(xs, Pre.f(ps), ih, ih, end, Mb.Known.refs(R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295))))))), Tr.Tree.add(~R.Scan, R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), Pre.f(ps), R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo})
  -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k)):
  match c1:
    case True{}:
      +b0 = Pre.b(ps)
      +t0 = Pre.t(ps)
      +fh = Pre.f(ps)
      +bf = R.Known.files(suf, U32.add(fh, 1), R.Known.add(fh, ih, ns, al, ys, end, R.Known.and(b0, U32.is_lt(fh, 4294967295))))
      +ff = R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}))
      +bn = Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))
      +fn = Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end})
      +edrop = edges.drop.lt(xs, ih, edges, k, hrx, ec1)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), Tr.Tree.get(~List<&2, U32>, edges, k), edrop) :
        S.Edge.Good(_, R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      %em_eq : S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edges, k), R.Edges.of(_, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      +eedges : {R.Edges.of(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, k) == R.Edges.of(R.Memo{bn, fn, R.Scans.with(fs_all, path, xs), Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k) : List<&2, U32>} =
        Equal.trans(List<&2, U32>,
          R.Edges.of(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, k),
          R.Edges.of(R.Memo{bn, fn, Nil{}, Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k),
          R.Edges.of(R.Memo{bn, fn, R.Scans.with(fs_all, path, xs), Tr.Tree.none{}}, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k),
          edges.of.same_outside(bf, ff, bn, fn, all, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k,
            Equal.sym(R.Decls(), R.Known.decls(bn), R.Known.decls(bf), known.set_refs.decls(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))),
            Equal.trans(Maybe<&2, R.Ref>, R.Known.ref(bf, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), R.Known.ref(bn, k), Mb.known.ref_eq(bf, k),
              Equal.trans(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bn), k), R.Known.ref(bn, k),
                (%Equal.sym(Tr.Tree<Maybe<&2, R.Ref>>, Mb.Known.refs(bn), R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)), known.set_refs.refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)))) : {Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k) == Tr.Tree.get(~R.Ref, _, k) : Maybe<&2, R.Ref>};
                  Equal.sym(Maybe<&2, R.Ref>, Tr.Tree.get(~R.Ref, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf)), k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bf), k), refs.set.lt(xs, fh, ih, ih, end, Mb.Known.refs(bf), k, hrx, ec1))),
                Equal.sym(Maybe<&2, R.Ref>, R.Known.ref(bn, k), Tr.Tree.get(~R.Ref, Mb.Known.refs(bn), k), Mb.known.ref_eq(bn, k)))),
            +rf => +rat => +rnext => +rfirst => +hr =>
              hit.outside.lt(ps, ih, path, ns, al, ys, xs, end, suf, all, bs, k, rf, rat, rnext, rfirst, hv, eih, hfh, hry, hsuf_ok, ec1, hr)),
          memo.edges.of_any(bn, fn, Nil{}, R.Scans.with(fs_all, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k))
      %eedges : S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edges, k), _)
      Mw.edges.ok.to_good(R.Memo{bf, ff, fs_all, Tr.Tree.none{}}, all, edges, he_old, k)
    case False{}:
      edit.edge.out.in(U32.is_lt(k, U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs)))), ps, ih, path, ns, al, ys, xs, end, suf, fs_all, all, bs, edges, k, {==}, Oi.u32.lt_not_le(k, ih, ec1), hv, eih, hfh, hry, hrx, hlen, hsuf_ok, hsuf0, he_old, em_eq)

def memo.at.false(b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs_all: List<&2, R.Scan>, +fh: U32, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  hf: {R.Items.same(ys, xs) == False{} : Bool})
  -> Edit.Good(b, files, fs_all, path, xs, all, bs, edges, R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, b, files, fs_all, edges)):
  match b:
    case R.Known{_, _, _, False{}}:
      Unit{}
    case R.Known{decls, refs, n, True{}}:
      %Equal.sym(Bool, R.Items.same(ys, xs), False{}, hf) :
        Edit.Good(R.Known{decls, refs, n, True{}}, files, fs_all, path, xs, all, bs, edges,
          R.Memo.if(_, u => R.Memo{R.Known{decls, R.Refs.set(xs, fh, ih, ih, end, refs), n, True{}}, Tr.Tree.add(~R.Scan, files, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), R.Edges.drop(List.length(&2, I.Item, xs), ih, edges)}))
      Unit{}

def memo.at.true.k(bf: R.Known, +ff: Tr.Tree<Maybe<&2, R.Scan>>, +fs_all: List<&2, R.Scan>, +fh: U32, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +eb_ok: {R.Known.ok(bf) == True{} : Bool},
  hsame: {R.Items.same(ys, xs) == True{} : Bool},
  em_eq: {R.Memo{Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))), Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo},
  hedges: @+k: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k)))
  -> Edit.Good(bf, ff, fs_all, path, xs, all, bs, edges, R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, bf, ff, fs_all, edges)):
  match bf:
    case R.Known{decls, refs, n, ok}:
      %Equal.sym(Bool, ok, True{}, eb_ok) :
        Edit.Good(R.Known{decls, refs, n, _}, ff, fs_all, path, xs, all, bs, edges,
          R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, R.Known{decls, refs, n, _}, ff, fs_all, edges))
      %Equal.sym(Bool, R.Items.same(ys, xs), True{}, hsame) :
        Edit.Good(R.Known{decls, refs, n, True{}}, ff, fs_all, path, xs, all, bs, edges,
          R.Memo.if(_, u => R.Memo{R.Known{decls, R.Refs.set(xs, fh, ih, ih, end, refs), n, True{}}, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), R.Edges.drop(List.length(&2, I.Item, xs), ih, edges)}))
      ({==},
        ((%eb_ok : {R.Memo{R.Known{decls, R.Refs.set(xs, fh, ih, ih, end, refs), n, _}, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo}; em_eq),
         hedges))

def memo.at.true(+bf: R.Known, +ff: Tr.Tree<Maybe<&2, R.Scan>>, +b_all: R.Known, +f_all: Tr.Tree<Maybe<&2, R.Scan>>, +fs_all: List<&2, R.Scan>, +fh: U32, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  eb_all: {bf == b_all : R.Known},
  ef_all: {ff == f_all : Tr.Tree<Maybe<&2, R.Scan>>},
  +eb_ok: {R.Known.ok(bf) == True{} : Bool},
  hsame: {R.Items.same(ys, xs) == True{} : Bool},
  em_eq: {R.Memo{Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))), Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo},
  hedges: @+k: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, R.Edges.drop(List.length(&2, I.Item, xs), ih, edges), k), R.Edges.of(R.Memo.of(R.Scans.with(fs_all, path, xs)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), k)))
  -> Edit.Good(b_all, f_all, fs_all, path, xs, all, bs, edges, R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, b_all, f_all, fs_all, edges)):
  %eb_all : Edit.Good(_, f_all, fs_all, path, xs, all, bs, edges, R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, _, f_all, fs_all, edges))
  %ef_all : Edit.Good(bf, _, fs_all, path, xs, all, bs, edges, R.Memo.at(Some{R.Found{fh, ih, R.Scan{path, ns, al, ys, end}}}, path, xs, bf, _, fs_all, edges))
  memo.at.true.k(bf, ff, fs_all, fh, ih, path, ns, al, ys, xs, end, all, bs, edges, eb_ok, hsame, em_eq, hedges)

def memo.at.hit.same(cs: Bool, +ps: List<&2, PreStep>, +ih: U32, +path: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +xs: List<&2, I.Item>, +end: U32,
  +suf: List<&2, R.Scan>, +fs_all: List<&2, R.Scan>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +ecs: {R.Items.same(ys, xs) == cs : Bool},
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == ih : U32},
  +hb0ok: {R.Known.ok(Pre.b(ps)) == True{} : Bool},
  +hfh: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, ih) == True{} : Bool},
  +hsuf_ok: {Mb.Files.ok(suf, U32.add(Pre.f(ps), 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hsuf0: {R.Scans.hits(suf, path, 0n) == 0n : Nat},
  +eb_all: {R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known},
  +ef_all: {R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>},
  +ew_b: {R.Known.files(R.Scans.with(suf, path, xs), U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, xs, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known},
  +ew_f: {R.Files.tab(R.Scans.with(suf, path, xs), U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, xs, end})) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>},
  +he_old: {Mw.Edges.ok(R.Memo{R.Known.files(suf, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), ih, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))), R.Files.tab(suf, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{path, ns, al, ys, end})), fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool})
  -> Edit.Good(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, path, xs, all, bs, edges,
       R.Memo.at(Some{R.Found{Pre.f(ps), ih, R.Scan{path, ns, al, ys, end}}}, path, xs, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, edges)):
  match cs:
    case False{}:
      memo.at.false(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, Pre.f(ps), ih, path, ns, al, ys, xs, end, all, bs, edges, ecs)
    case True{}:
      +b0 = Pre.b(ps)
      +t0 = Pre.t(ps)
      +fh = Pre.f(ps)
      +ba = R.Known.and(b0, U32.is_lt(fh, 4294967295))
      +b1 = R.Known.add(fh, ih, ns, al, ys, end, ba)
      +bf = R.Known.files(suf, U32.add(fh, 1), b1)
      +ff = R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}))
      +hlen = items.same.len(ys, xs, ecs)
      +hrx : {Mb.Range.ok(xs, ih) == True{} : Bool} =
        Equal.trans(Bool, Mb.Range.ok(xs, ih), Mb.Range.ok(ys, ih), True{},
          Equal.sym(Bool, Mb.Range.ok(ys, ih), Mb.Range.ok(xs, ih), range.ok.same_len(ys, xs, ih, hlen)), hry)
      +en1 : {R.Known.n(b1) == U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))) : U32} =
        Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, ys))), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))),
          Mb.add.n(fh, ih, ns, al, ys, end, ba),
          Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, ys))), R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)))
      +ebaok : {R.Known.ok(ba) == True{} : Bool} =
        Equal.trans(Bool, R.Known.ok(ba), Bool.and(R.Known.ok(b0), U32.is_lt(fh, 4294967295)), True{}, known.and.ok(b0, U32.is_lt(fh, 4294967295)),
          (%Equal.sym(Bool, R.Known.ok(b0), True{}, hb0ok) : {Bool.and(_, U32.is_lt(fh, 4294967295)) == True{} : Bool}; hfh))
      +eb1ok : {R.Known.ok(b1) == True{} : Bool} =
        Equal.trans(Bool, R.Known.ok(b1), Bool.and(R.Known.ok(ba), Mb.Range.ok(ys, R.Known.n(ba))), True{},
          Mb.add.ok.eq(fh, ih, ns, al, ys, end, ba),
          (%Equal.sym(Bool, R.Known.ok(ba), True{}, ebaok) : {Bool.and(_, Mb.Range.ok(ys, R.Known.n(ba))) == True{} : Bool};
           %Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {Mb.Range.ok(ys, _) == True{} : Bool}; hry))
      +eb_ok : {R.Known.ok(bf) == True{} : Bool} =
        Equal.trans(Bool, R.Known.ok(bf), Bool.and(R.Known.ok(b1), Mb.Files.ok(suf, U32.add(fh, 1), R.Known.n(b1))), True{},
          Mb.files.ok.eq(suf, U32.add(fh, 1), b1),
          (%Equal.sym(Bool, R.Known.ok(b1), True{}, eb1ok) : {Bool.and(_, Mb.Files.ok(suf, U32.add(fh, 1), R.Known.n(b1))) == True{} : Bool};
           %Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {Mb.Files.ok(suf, U32.add(fh, 1), _) == True{} : Bool}; hsuf_ok))
      +hsuf_ok1 : {Mb.Files.ok(suf, U32.add(fh, 1), R.Known.n(b1)) == True{} : Bool} =
        (%Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {Mb.Files.ok(suf, U32.add(fh, 1), _) == True{} : Bool}; hsuf_ok)
      +hle1 : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), R.Known.n(b1)) == True{} : Bool} =
        (%Equal.sym(U32, R.Known.n(b1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), en1) : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), _) == True{} : Bool};
         %Equal.sym(Nat, List.length(&2, I.Item, ys), List.length(&2, I.Item, xs), hlen) : {U32.is_le(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs))), U32.add(ih, U32.from_nat(_))) == True{} : Bool};
         Oi.u32.le_refl(U32.add(ih, U32.from_nat(List.length(&2, I.Item, xs)))))
      +bn1 = R.Known.add(fh, ih, ns, al, xs, end, ba)
      +eb_new : {Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known} =
        Equal.trans(R.Known,
          Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))),
          R.Known.files(suf, U32.add(fh, 1), bn1),
          Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))),
          Equal.trans(R.Known,
            Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))),
            R.Known.files(suf, U32.add(fh, 1), Known.set_refs(b1, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(b1)))),
            R.Known.files(suf, U32.add(fh, 1), bn1),
            Equal.sym(R.Known, R.Known.files(suf, U32.add(fh, 1), Known.set_refs(b1, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(b1)))), Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))),
              known.files.refs_set.comm(suf, U32.add(fh, 1), b1, xs, fh, ih, ih, end, hrx, hsuf_ok1, hle1)),
            Equal.cong(R.Known, R.Known, z => R.Known.files(suf, U32.add(fh, 1), z), Known.set_refs(b1, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(b1))), bn1,
              (%Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih) :
                {Known.set_refs(b1, R.Refs.set(xs, fh, _, ih, end, Mb.Known.refs(b1))) == bn1 : R.Known};
               known.add.same_overwrite(fh, ih, ns, al, ys, xs, end, ba, ecs,
                 (%Equal.sym(U32, R.Known.n(ba), ih, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), ih, known.and.n(b0, U32.is_lt(fh, 4294967295)), eih)) : {Mb.Range.ok(ys, _) == True{} : Bool}; hry))))),
          Equal.trans(R.Known,
            R.Known.files(suf, U32.add(fh, 1), bn1),
            R.Known.files(R.Scans.with(suf, path, xs), U32.add(fh, 1), bn1),
            Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))),
            Equal.cong(List<&2, R.Scan>, R.Known, z => R.Known.files(z, U32.add(fh, 1), bn1), suf, R.Scans.with(suf, path, xs), Equal.sym(List<&2, R.Scan>, R.Scans.with(suf, path, xs), suf, hits.zero.with(suf, path, xs, hsuf0))),
            ew_b))
      +ef_new : {Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>} =
        Equal.trans(Tr.Tree<Maybe<&2, R.Scan>>,
          Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}),
          R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end})),
          Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))),
          Equal.trans(Tr.Tree<Maybe<&2, R.Scan>>,
            Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}),
            R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), fh, R.Scan{path, ns, al, xs, end})),
            R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end})),
            Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), fh, R.Scan{path, ns, al, xs, end})), Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}),
              files.tab.put.comm(suf, U32.add(fh, 1), U32.add(ih, U32.from_nat(List.length(&2, I.Item, ys))), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), fh, R.Scan{path, ns, al, xs, end}, hsuf_ok, Oi.u32.lt_inc(fh, hfh))),
            Equal.cong(Tr.Tree<Maybe<&2, R.Scan>>, Tr.Tree<Maybe<&2, R.Scan>>, z => R.Files.tab(suf, U32.add(fh, 1), z),
              Tr.Tree.add(~R.Scan, Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}), fh, R.Scan{path, ns, al, xs, end}),
              Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end}),
              Tl.add.again(~R.Scan, t0, fh, R.Scan{path, ns, al, ys, end}, R.Scan{path, ns, al, xs, end}))),
          Equal.trans(Tr.Tree<Maybe<&2, R.Scan>>,
            R.Files.tab(suf, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end})),
            R.Files.tab(R.Scans.with(suf, path, xs), U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end})),
            Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))),
            Equal.cong(List<&2, R.Scan>, Tr.Tree<Maybe<&2, R.Scan>>, z => R.Files.tab(z, U32.add(fh, 1), Tr.Tree.add(~R.Scan, t0, fh, R.Scan{path, ns, al, xs, end})), suf, R.Scans.with(suf, path, xs), Equal.sym(List<&2, R.Scan>, R.Scans.with(suf, path, xs), suf, hits.zero.with(suf, path, xs, hsuf0))),
            ew_f))
      +em_eq : {R.Memo{Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))), Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo} =
        (%Equal.sym(R.Known, Known.set_refs(bf, R.Refs.set(xs, fh, ih, ih, end, Mb.Known.refs(bf))), Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))), eb_new) :
          {R.Memo{_, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo};
         %Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, Tr.Tree.add(~R.Scan, ff, fh, R.Scan{path, ns, al, xs, end}), Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))), ef_new) :
          {R.Memo{Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))), _, R.Scans.with(fs_all, path, xs), Tr.Tree.none{}} == R.Memo.of(R.Scans.with(fs_all, path, xs)) : R.Memo};
         {==})
      memo.at.true(bf, ff, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, fh, ih, path, ns, al, ys, xs, end, all, bs, edges,
        eb_all, ef_all, eb_ok, ecs, em_eq,
        +k => edit.edge.out(U32.is_lt(k, ih), ps, ih, path, ns, al, ys, xs, end, suf, fs_all, all, bs, edges, k, {==}, hv, eih, hfh, hry, hrx, hlen, hsuf_ok, hsuf0, he_old, em_eq))

def memo.edit.find.if(c: Bool, +p: X.Bytes, +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: List<&2, I.Item>, +end: U32, +r: List<&2, R.Scan>,
  +ps: List<&2, PreStep>, +i0: U32, +fs_all: List<&2, R.Scan>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +ec: {Sd.Name.is_eq(p, path) == c : Bool},
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == i0 : U32},
  +hb0ok: {R.Known.ok(Pre.b(ps)) == True{} : Bool},
  +hf0: {U32.is_lt(Pre.f(ps), 4294967295) == True{} : Bool},
  +hry: {Mb.Range.ok(ys, i0) == True{} : Bool},
  +hr_ok: {Mb.Files.ok(r, U32.add(Pre.f(ps), 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool},
  +hhits: {R.Scans.hits(r, path, R.Nat.if_add(c, 0n)) == 1n : Nat},
  +eb_all: {R.Known.files(r, U32.add(Pre.f(ps), 1), R.Known.add(Pre.f(ps), i0, ns, al, ys, end, R.Known.and(Pre.b(ps), U32.is_lt(Pre.f(ps), 4294967295)))) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known},
  +ef_all: {R.Files.tab(r, U32.add(Pre.f(ps), 1), Tr.Tree.add(~R.Scan, Pre.t(ps), Pre.f(ps), R.Scan{p, ns, al, ys, end})) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>},
  +ew_b: {R.Known.files(R.Scans.with(Con{R.Scan{p, ns, al, ys, end}, r}, path, xs), Pre.f(ps), Pre.b(ps)) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known},
  +ew_f: {R.Files.tab(R.Scans.with(Con{R.Scan{p, ns, al, ys, end}, r}, path, xs), Pre.f(ps), Pre.t(ps)) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>},
  +he_old: {Mw.Edges.ok(R.Memo.of(fs_all), all, edges) == True{} : Bool},
  ih: @+ps1: List<&2, PreStep> ->
    @+eps1f: {Pre.f(ps1) == U32.add(Pre.f(ps), 1) : U32} ->
    @+hv1: {Pre.valid(ps1, path) == True{} : Bool} ->
    @+eb1n: {R.Known.n(Pre.b(ps1)) == U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))) : U32} ->
    @+hb1ok: {R.Known.ok(Pre.b(ps1)) == True{} : Bool} ->
    @+hr1: {R.Scans.hits(r, path, 0n) == 1n : Nat} ->
    @+eb1: {R.Known.files(r, Pre.f(ps1), Pre.b(ps1)) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known} ->
    @+ef1: {R.Files.tab(r, Pre.f(ps1), Pre.t(ps1)) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>} ->
    @+ewb1: {R.Known.files(R.Scans.with(r, path, xs), Pre.f(ps1), Pre.b(ps1)) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known} ->
    @+ewf1: {R.Files.tab(R.Scans.with(r, path, xs), Pre.f(ps1), Pre.t(ps1)) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>} ->
    Edit.Good(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, path, xs, all, bs, edges,
      R.Memo.at(R.Scans.find(r, path, Pre.f(ps1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys)))), path, xs, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, edges)))
  -> Edit.Good(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, path, xs, all, bs, edges,
       R.Memo.at(R.Found.if(c, Pre.f(ps), i0, R.Scan{p, ns, al, ys, end}, u => R.Scans.find(r, path, U32.add(Pre.f(ps), 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))))), path, xs, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, edges)):
  match c:
    case True{}:
      +b0 = Pre.b(ps)
      +t0 = Pre.t(ps)
      +f0 = Pre.f(ps)
      +ep = Np.name.eq(p, path, ec)
      +hr0 : {R.Scans.hits(r, path, 0n) == 0n : Nat} =
        K.succ.inj(R.Scans.hits(r, path, 0n), 0n,
          Equal.trans(Nat, 1n+R.Scans.hits(r, path, 0n), R.Scans.hits(r, path, 1n), 1n,
            Equal.sym(Nat, R.Scans.hits(r, path, 1n), 1n+R.Scans.hits(r, path, 0n), hits.shift(r, path, 0n)), hhits))
      +ew_b1 : {R.Known.files(R.Scans.with(r, path, xs), U32.add(f0, 1), R.Known.add(f0, i0, ns, al, xs, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known} =
        (%eih : {R.Known.files(R.Scans.with(r, path, xs), U32.add(f0, 1), R.Known.add(f0, _, ns, al, xs, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known};
         %ec : {R.Known.files(R.Scans.with(r, path, xs), U32.add(f0, 1), R.Known.add(f0, R.Known.n(b0), ns, al, R.Items.pick(_, xs, ys), end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known};
         ew_b)
      +ew_f1 : {R.Files.tab(R.Scans.with(r, path, xs), U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{path, ns, al, xs, end})) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>} =
        (%ep : {R.Files.tab(R.Scans.with(r, path, xs), U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{_, ns, al, xs, end})) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>};
         %ec : {R.Files.tab(R.Scans.with(r, path, xs), U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{p, ns, al, R.Items.pick(_, xs, ys), end})) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>};
         ew_f)
      +ef_allp : {R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{path, ns, al, ys, end})) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>} =
        (%ep : {R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{_, ns, al, ys, end})) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>}; ef_all)
      +he_oldp : {Mw.Edges.ok(R.Memo{R.Known.files(r, U32.add(f0, 1), R.Known.add(f0, i0, ns, al, ys, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))), R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{path, ns, al, ys, end})), fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool} =
        (%Equal.sym(R.Known, R.Known.files(r, U32.add(f0, 1), R.Known.add(f0, i0, ns, al, ys, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))), Mw.Memo.b(R.Memo.of(fs_all)), eb_all) :
          {Mw.Edges.ok(R.Memo{_, R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{path, ns, al, ys, end})), fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool};
         %Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, R.Files.tab(r, U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{path, ns, al, ys, end})), Mw.Memo.files(R.Memo.of(fs_all)), ef_allp) :
          {Mw.Edges.ok(R.Memo{Mw.Memo.b(R.Memo.of(fs_all)), _, fs_all, Tr.Tree.none{}}, all, edges) == True{} : Bool};
         he_old)
      %Equal.sym(X.Bytes, p, path, ep) :
        Edit.Good(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, path, xs, all, bs, edges,
          R.Memo.at(Some{R.Found{f0, i0, R.Scan{_, ns, al, ys, end}}}, path, xs, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, edges))
      memo.at.hit.same(R.Items.same(ys, xs), ps, i0, path, ns, al, ys, xs, end, r, fs_all, all, bs, edges, {==}, hv, eih, hb0ok, hf0, hry, hr_ok, hr0, eb_all, ef_allp, ew_b1, ew_f1, he_oldp)
    case False{}:
      +b0 = Pre.b(ps)
      +t0 = Pre.t(ps)
      +f0 = Pre.f(ps)
      +ps1 : List<&2, PreStep> = Con{PreStep{f0, p, ns, al, ys, end}, ps}
      +ba = R.Known.and(b0, U32.is_lt(f0, 4294967295))
      +b1 = R.Known.add(f0, R.Known.n(b0), ns, al, ys, end, ba)
      +t1 = Tr.Tree.add(~R.Scan, t0, f0, R.Scan{p, ns, al, ys, end})
      +hv1 : {Pre.valid(ps1, path) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_eq(f0, f0), True{}, Q.eq.same(f0)) : {Bool.and(_, Bool.and(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(ys, R.Known.n(b0)), Bool.and(Bool.not(Sd.Name.is_eq(p, path)), Pre.valid(ps, path))))) == True{} : Bool};
         %Equal.sym(Bool, U32.is_lt(f0, 4294967295), True{}, hf0) : {Bool.and(_, Bool.and(Mb.Range.ok(ys, R.Known.n(b0)), Bool.and(Bool.not(Sd.Name.is_eq(p, path)), Pre.valid(ps, path)))) == True{} : Bool};
         %Equal.sym(U32, R.Known.n(b0), i0, eih) : {Bool.and(Mb.Range.ok(ys, _), Bool.and(Bool.not(Sd.Name.is_eq(p, path)), Pre.valid(ps, path))) == True{} : Bool};
         %Equal.sym(Bool, Mb.Range.ok(ys, i0), True{}, hry) : {Bool.and(_, Bool.and(Bool.not(Sd.Name.is_eq(p, path)), Pre.valid(ps, path))) == True{} : Bool};
         %Equal.sym(Bool, Sd.Name.is_eq(p, path), False{}, ec) : {Bool.and(Bool.not(_), Pre.valid(ps, path)) == True{} : Bool}; hv)
      +eb1n : {R.Known.n(b1) == U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))) : U32} =
        Equal.trans(U32, R.Known.n(b1), U32.add(R.Known.n(ba), U32.from_nat(List.length(&2, I.Item, ys))), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))),
          Mb.add.n(f0, R.Known.n(b0), ns, al, ys, end, ba),
          Equal.cong(U32, U32, z => U32.add(z, U32.from_nat(List.length(&2, I.Item, ys))), R.Known.n(ba), i0, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), i0, known.and.n(b0, U32.is_lt(f0, 4294967295)), eih)))
      +ebaok : {R.Known.ok(ba) == True{} : Bool} =
        Equal.trans(Bool, R.Known.ok(ba), Bool.and(R.Known.ok(b0), U32.is_lt(f0, 4294967295)), True{}, known.and.ok(b0, U32.is_lt(f0, 4294967295)),
          (%Equal.sym(Bool, R.Known.ok(b0), True{}, hb0ok) : {Bool.and(_, U32.is_lt(f0, 4294967295)) == True{} : Bool}; hf0))
      +hb1ok : {R.Known.ok(b1) == True{} : Bool} =
        Equal.trans(Bool, R.Known.ok(b1), Bool.and(R.Known.ok(ba), Mb.Range.ok(ys, R.Known.n(ba))), True{},
          Mb.add.ok.eq(f0, R.Known.n(b0), ns, al, ys, end, ba),
          (%Equal.sym(Bool, R.Known.ok(ba), True{}, ebaok) : {Bool.and(_, Mb.Range.ok(ys, R.Known.n(ba))) == True{} : Bool};
           %Equal.sym(U32, R.Known.n(ba), i0, Equal.trans(U32, R.Known.n(ba), R.Known.n(b0), i0, known.and.n(b0, U32.is_lt(f0, 4294967295)), eih)) : {Mb.Range.ok(ys, _) == True{} : Bool}; hry))
      +eb1 : {R.Known.files(r, U32.add(f0, 1), b1) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known} =
        (%Equal.sym(U32, R.Known.n(b0), i0, eih) : {R.Known.files(r, U32.add(f0, 1), R.Known.add(f0, _, ns, al, ys, end, ba)) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known}; eb_all)
      +ewb1 : {R.Known.files(R.Scans.with(r, path, xs), U32.add(f0, 1), b1) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known} =
        (%ec : {R.Known.files(R.Scans.with(r, path, xs), U32.add(f0, 1), R.Known.add(f0, R.Known.n(b0), ns, al, R.Items.pick(_, xs, ys), end, ba)) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known}; ew_b)
      +ewf1 : {R.Files.tab(R.Scans.with(r, path, xs), U32.add(f0, 1), t1) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>} =
        (%ec : {R.Files.tab(R.Scans.with(r, path, xs), U32.add(f0, 1), Tr.Tree.add(~R.Scan, t0, f0, R.Scan{p, ns, al, R.Items.pick(_, xs, ys), end})) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>}; ew_f)
      ih(ps1, {==}, hv1, eb1n, hb1ok, hhits, eb1, ef_all, ewb1, ewf1)

def memo.edit.find(fs: List<&2, R.Scan>, +ps: List<&2, PreStep>, +i0: U32, +fs_all: List<&2, R.Scan>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  +hv: {Pre.valid(ps, path) == True{} : Bool},
  +eih: {R.Known.n(Pre.b(ps)) == i0 : U32},
  +hb0ok: {R.Known.ok(Pre.b(ps)) == True{} : Bool},
  +hok: {Mb.Files.ok(fs, Pre.f(ps), i0) == True{} : Bool},
  +hhits: {R.Scans.hits(fs, path, 0n) == 1n : Nat},
  +eb_all: {R.Known.files(fs, Pre.f(ps), Pre.b(ps)) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known},
  +ef_all: {R.Files.tab(fs, Pre.f(ps), Pre.t(ps)) == Mw.Memo.files(R.Memo.of(fs_all)) : Tr.Tree<Maybe<&2, R.Scan>>},
  +ew_b: {R.Known.files(R.Scans.with(fs, path, xs), Pre.f(ps), Pre.b(ps)) == Mw.Memo.b(R.Memo.of(R.Scans.with(fs_all, path, xs))) : R.Known},
  +ew_f: {R.Files.tab(R.Scans.with(fs, path, xs), Pre.f(ps), Pre.t(ps)) == Mw.Memo.files(R.Memo.of(R.Scans.with(fs_all, path, xs))) : Tr.Tree<Maybe<&2, R.Scan>>},
  +he_old: {Mw.Edges.ok(R.Memo.of(fs_all), all, edges) == True{} : Bool})
  -> Edit.Good(Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, path, xs, all, bs, edges,
       R.Memo.at(R.Scans.find(fs, path, Pre.f(ps), i0), path, xs, Mw.Memo.b(R.Memo.of(fs_all)), Mw.Memo.files(R.Memo.of(fs_all)), fs_all, edges)):
  match fs:
    case Nil{}:
      K.zero.succ(Unit, 0n, hhits)
    case Con{R.Scan{+p, +ns, +al, +ys, +end}, +r}:
      +f0 = Pre.f(ps)
      +b0 = Pre.b(ps)
      +hf0 = K.and.l(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(ys, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))))), hok)
      +hrest = K.and.r(U32.is_lt(f0, 4294967295), Bool.and(Mb.Range.ok(ys, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))))), hok)
      +hry = K.and.l(Mb.Range.ok(ys, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys)))), hrest)
      +hr_ok = K.and.r(Mb.Range.ok(ys, i0), Mb.Files.ok(r, U32.add(f0, 1), U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys)))), hrest)
      +eb_all0 : {R.Known.files(r, U32.add(f0, 1), R.Known.add(f0, i0, ns, al, ys, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known} =
        (%eih : {R.Known.files(r, U32.add(f0, 1), R.Known.add(f0, _, ns, al, ys, end, R.Known.and(b0, U32.is_lt(f0, 4294967295)))) == Mw.Memo.b(R.Memo.of(fs_all)) : R.Known}; eb_all)
      memo.edit.find.if(Sd.Name.is_eq(p, path), p, ns, al, ys, end, r, ps, i0, fs_all, path, xs, all, bs, edges, {==}, hv, eih, hb0ok, hf0, hry, hr_ok, hhits, eb_all0, ef_all, ew_b, ew_f, he_old,
        +ps1 => +eps1f => +hv1 => +eb1n => +hb1ok => +hr1 => +eb1 => +ef1 => +ewb1 => +ewf1 =>
          memo.edit.find(r, ps1, U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys))), fs_all, path, xs, all, bs, edges, hv1, eb1n, hb1ok,
            (%Equal.sym(U32, Pre.f(ps1), U32.add(f0, 1), eps1f) : {Mb.Files.ok(r, _, U32.add(i0, U32.from_nat(List.length(&2, I.Item, ys)))) == True{} : Bool}; hr_ok),
            hr1, eb1, ef1, ewb1, ewf1, he_old))

# Top-level Memo.edit preservation theorem
# ----------------------------------------

def edit.good.to_memo(+ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes,
  +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>, mres: Maybe<&2, R.Memo>,
  g: Edit.Good(b, files, L.Steps.scans(ss), path, xs, all, bs, edges, mres))
  -> S.Memo.Good(mres, L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)):
  match mres:
    case None{}:
      Unit{}
    case Some{R.Memo{bn, filesn, fsn, edgesn}}:
      (hok, (heq, hedges)) = g
      %Equal.sym(List<&2, R.Scan>, L.Steps.scans(L.Steps.with(ss, path, xs)), R.Scans.with(L.Steps.scans(ss), path, xs), steps.scans.with(ss, path, xs)) :
        {R.Memo.ok(R.Memo{bn, filesn, fsn, Tr.Tree.none{}}) == True{} : Bool} &
          ({R.Memo{bn, filesn, fsn, Tr.Tree.none{}} == R.Memo.of(_) : R.Memo} &
            (@+i: U32 -> S.Edge.Good(Tr.Tree.get(~List<&2, U32>, edgesn, i), R.Edges.of(R.Memo.of(_), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all), i))))
      (hok, (heq, hedges))

def memo.edit.once(c: Bool, +ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes, +edges: Tr.Tree<Maybe<&2, List<&2, U32>>>,
  ec: {Nat.is_eq(R.Scans.hits(L.Steps.scans(ss), path, 0n), 1n) == c : Bool},
  +hmok: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool},
  +he_old: {Mw.Edges.ok(R.Memo.of(L.Steps.scans(ss)), all, edges) == True{} : Bool})
  -> S.Memo.Good(R.Memo.once(c, u => R.Memo.at(R.Scans.find(L.Steps.scans(ss), path, 0, 0), path, xs, Mw.Memo.b(R.Memo.of(L.Steps.scans(ss))), Mw.Memo.files(R.Memo.of(L.Steps.scans(ss))), L.Steps.scans(ss), edges)),
       L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)):
  match c:
    case False{}:
      Unit{}
    case True{}:
      +fs = L.Steps.scans(ss)
      +hhits = K.eq.nat(R.Scans.hits(fs, path, 0n), 1n, ec)
      +hok = Mb.memo.ok.files(fs, hmok)
      edit.good.to_memo(ss, path, xs, all, bs, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), edges,
        R.Memo.at(R.Scans.find(fs, path, 0, 0), path, xs, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), fs, edges),
        memo.edit.find(fs, Nil{}, 0, fs, path, xs, all, bs, edges, {==}, {==}, {==}, hok, hhits, {==}, {==}, {==}, {==}, he_old))

def memo.edit.good(m: R.Memo, +ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: Nm.Trie<X.Pack>, +bs: X.Bytes,
  g: S.Memo.Good(Some{m}, ss, all))
  -> S.Memo.Good(R.Memo.edit(m, path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all)):
  match m:
    case R.Memo{+b, +files, +fs0, +edges}:
      (+hmok, (+hmeq, he_good)) = g
      +he1 = Mw.edges.ok.of_good(R.Memo.of(L.Steps.scans(ss)), all, edges, he_good)
      +eb = Equal.cong(R.Memo, R.Known, z => Mw.Memo.b(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +efiles = Equal.cong(R.Memo, Tr.Tree<Maybe<&2, R.Scan>>, z => Mw.Memo.files(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +efs = Equal.cong(R.Memo, List<&2, R.Scan>, z => Mw.Memo.fs(z), R.Memo{b, files, fs0, Tr.Tree.none{}}, R.Memo.of(L.Steps.scans(ss)), hmeq)
      +hmok0 : {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool} = (%hmeq : {R.Memo.ok(_) == True{} : Bool}; hmok)
      %Equal.sym(R.Known, b, Mw.Memo.b(R.Memo.of(L.Steps.scans(ss))), eb) :
        S.Memo.Good(R.Memo.edit(R.Memo{_, files, fs0, edges}, path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all))
      %Equal.sym(Tr.Tree<Maybe<&2, R.Scan>>, files, Mw.Memo.files(R.Memo.of(L.Steps.scans(ss))), efiles) :
        S.Memo.Good(R.Memo.edit(R.Memo{Mw.Memo.b(R.Memo.of(L.Steps.scans(ss))), _, fs0, edges}, path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all))
      %Equal.sym(List<&2, R.Scan>, fs0, L.Steps.scans(ss), efs) :
        S.Memo.Good(R.Memo.edit(R.Memo{Mw.Memo.b(R.Memo.of(L.Steps.scans(ss))), Mw.Memo.files(R.Memo.of(L.Steps.scans(ss))), _, edges}, path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, all))
      memo.edit.once(Nat.is_eq(R.Scans.hits(L.Steps.scans(ss), path, 0n), 1n), ss, path, xs, all, bs, edges, {==}, hmok0, he1)
