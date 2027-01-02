import Base
import ../../Shared/proofs/kit.bend as K
import ../Text/impl.bend as X
import ../Term/impl.bend as T
import ../Parse/state.bend as Ps
import ./impl.bend as L
import ./spec.bend as S
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ./index.bend as I
import ./reach.bend as R
import ./proofs/walk.bend as W
import ../../Shared/proofs/split.bend as By
import ./proofs/fill.bend as F
import ./proofs/files.bend as Fi
import ./proofs/memo.bend as M
import ./proofs/edit.bend as E
import ../../Shared/proofs/bools.bend as Bo
import ./proofs/tab.bend as Tab

# What a session keeps: the proofs of its laws
# ============================================

def Scans() -> Data:
  Maybe<&2, List<&2, L.Step>>

def Is.none(m: Scans()) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

# The walk of the index
# ---------------------

# a parse for the steps of a walk x of the files f is what Load.reach.of gives for it
def keep.same(+f: L.Files, +roots: List<&2, X.Bytes>, -ss: List<&2, L.Step>, x: L.Res, e: {L.Scans.of(x) == Some{ss} : Scans()})
  -> {L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}:
  match x:
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.collect{fs, _}}}:
      %e : {L.Load.keep(f, Maybe.default(&2, List<&2, L.Step>, _, Nil{}), roots) == L.Load.keep(f, List.reverse(&2, L.Step, fs), roots) : L.Res}
      {==}
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.none{}}}:
      Empty.absurd({L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))
    case L.Res.bad{_, _, _}:
      Empty.absurd({L.Load.keep(f, ss, roots) == L.Load.reach.of(x, f, roots) : L.Res}, (%e : Is.none(_); Unit{} : Empty))

def ms.rev.go(+m: W.Mp, xs: List<&2, L.Step>, +acc: List<&2, L.Step>)
  -> {W.Ms(m, List.reverse.go(&2, L.Step, xs, acc)) == List.reverse.go(&2, L.Step, W.Ms(m, xs), W.Ms(m, acc)) : List<&2, L.Step>}:
  match xs:
    case Nil{}:
      {==}
    case Con{L.Step.file{+s}, +r}:
      ms.rev.go(m, r, Con{L.Step.file{s}, acc})
    case Con{L.Step.host{}, +r}:
      ms.rev.go(m, r, Con{L.Step.host{}, acc})
    case Con{L.Step.hosted{}, +r}:
      ms.rev.go(m, r, Con{L.Step.hosted{}, acc})

def sw.ms(ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>) -> {L.Steps.with(ss, path, xs) == W.Ms(W.Mp.with{path, xs}, ss) : List<&2, L.Step>}:
  match ss:
    case Nil{}:
      {==}
    case Con{L.Step.file{R.Scan{+p, +ns, +al, +ys, +end}}, +r}:
      Equal.cong(List<&2, L.Step>, List<&2, L.Step>, t => Con{L.Step.file{R.Scan{p, ns, al, L.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}}, t}, L.Steps.with(r, path, xs), W.Ms(W.Mp.with{path, xs}, r), sw.ms(r, path, xs))
    case Con{L.Step.host{}, +r}:
      Equal.cong(List<&2, L.Step>, List<&2, L.Step>, t => Con{L.Step.host{}, t}, L.Steps.with(r, path, xs), W.Ms(W.Mp.with{path, xs}, r), sw.ms(r, path, xs))
    case Con{L.Step.hosted{}, +r}:
      Equal.cong(List<&2, L.Step>, List<&2, L.Step>, t => Con{L.Step.hosted{}, t}, L.Steps.with(r, path, xs), W.Ms(W.Mp.with{path, xs}, r), sw.ms(r, path, xs))

# The walk after an edit
# ----------------------

def scans.go(+c: W.Cf, r1: L.Res, +ss: List<&2, L.Step>, g: {L.Scans.of(r1) == Some{ss} : Scans()}) -> {L.Scans.of(W.Rs.T(c, r1)) == Some{W.Ms(W.Cf.m(c), ss)} : Scans()}:
  match r1:
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.collect{+fs, _}}}:
      %Equal.cong(Scans(), List<&2, L.Step>, mm => Maybe.default(&2, List<&2, L.Step>, mm, Nil{}), Some{List.reverse(&2, L.Step, fs)}, Some{ss}, g) :
        {Some{List.reverse(&2, L.Step, W.Ms(W.Cf.m(c), fs))} == Some{W.Ms(W.Cf.m(c), _)} : Scans()}
      %ms.rev.go(W.Cf.m(c), fs, Nil{}) : {Some{_} == Some{W.Ms(W.Cf.m(c), List.reverse(&2, L.Step, fs))} : Scans()}
      {==}
    case L.Res.ok{L.Load{_, _, _, _, _, L.Ix.none{}}}:
      Empty.absurd({L.Scans.of(W.Rs.T(c, r1)) == Some{W.Ms(W.Cf.m(c), ss)} : Scans()}, (%g : Is.none(_); Unit{} : Empty))
    case L.Res.bad{_, _, _}:
      Empty.absurd({L.Scans.of(W.Rs.T(c, r1)) == Some{W.Ms(W.Cf.m(c), ss)} : Scans()}, (%g : Is.none(_); Unit{} : Empty))

def scans.fin(+c: W.Cf, +r1: L.Res, -r2: L.Res, s: W.Sim(c, r1, r2), +ss: List<&2, L.Step>, g: {L.Scans.of(r1) == Some{ss} : Scans()}) -> {L.Scans.of(r2) == Some{W.Ms(W.Cf.m(c), ss)} : Scans()}:
  (_, e2) = s
  %e2 : {L.Scans.of(_) == Some{W.Ms(W.Cf.m(c), ss)} : Scans()}
  scans.go(c, r1, ss, g)

def edit.fin(+fi: X.Bytes, +al: W.Txs(), +fx: W.Fxs(), +path: X.Bytes, +bs: X.Bytes, +x: L.Fix, +ss: List<&2, L.Step>, g: {L.Files.scans(L.Files{fi, al, fx}) == Some{ss} : Scans()},
  +had: {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)) == True{} : Bool}, +same: {L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x) == True{} : Bool})
  -> {L.Files.scans(L.Files{fi, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al), Nm.Trie.set(L.Fix, path, Some{x}, fx)}) == Some{L.Steps.with(ss, path, L.Fix.xs(x))} : Scans()}:
  %Equal.sym(List<&2, L.Step>, L.Steps.with(ss, path, L.Fix.xs(x)), W.Ms(W.Mp.with{path, L.Fix.xs(x)}, ss), sw.ms(ss, path, L.Fix.xs(x))) :
    {L.Files.scans(L.Files{fi, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al), Nm.Trie.set(L.Fix, path, Some{x}, fx)}) == Some{_} : Scans()}
  scans.fin(W.Cf.edit{al, fx, path, bs, x}, L.Load.first(L.Files{fi, al, fx}, L.Ix.of(L.Files{fi, al, fx})),
    L.Load.first(L.Files{fi, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al), Nm.Trie.set(L.Fix, path, Some{x}, fx)}, L.Ix.of(L.Files{fi, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al), Nm.Trie.set(L.Fix, path, Some{x}, fx)})),
    W.go.at(W.Cf.edit{al, fx, path, bs, x}, had, same, 1000000000n, L.Job.file{fi, Nil{}}, L.Body.ix{Nil{}}, Unit{}, L.World.first, Nm.Trie.empty{}, List.reverse(&2, X.Bytes, L.Path.dir(fi)), None{}, Nil{}),
    ss, g)

# The kept memo
# -------------

# what the spec says of a kept edge list is a fact that the proofs decide
def is.of(m: Maybe<&2, M.Us()>, +es: M.Us(), g: S.Edge.Good(m, es)) -> {M.Is(m, es) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+e}:
      %Equal.sym(M.Us(), e, es, g) : {M.Us.is(_, es) == True{} : Bool}
      M.us.same(es)

def is.to(m: Maybe<&2, M.Us()>, es: M.Us(), h: {M.Is(m, es) == True{} : Bool}) -> S.Edge.Good(m, es):
  match m:
    case None{}:
      Unit{}
    case Some{e}:
      M.us.eq(e, es, h)

def Goods(+fs: Fi.Scans(), +all: M.Txt(), +es: T.Tab<M.Us()>) -> Type:
  @+i: U32 -> S.Edge.Good(T.Tab.get(M.Us(), es, i), R.Edges.of(R.Memo.of(fs), all, i))

def goods.at(+fs: Fi.Scans(), +all: M.Txt(), +es: T.Tab<M.Us()>, +ok: {M.Ok(fs) == True{} : Bool}, g: Goods(fs, all, es), +i: U32) -> {M.Is(T.Tab.get(M.Us(), es, i), M.Ed(fs, all, i)) == True{} : Bool}:
  %M.ed.is(fs, all, i, ok) : {M.Is(T.Tab.get(M.Us(), es, i), _) == True{} : Bool}
  is.of(T.Tab.get(M.Us(), es, i), R.Edges.of(R.Memo.of(fs), all, i), g(i))

def goods.to(+fs: Fi.Scans(), +all: M.Txt(), +es: T.Tab<M.Us()>, +ok: {M.Ok(fs) == True{} : Bool}, +i: U32, h: {M.Is(T.Tab.get(M.Us(), es, i), M.Ed(fs, all, i)) == True{} : Bool})
  -> S.Edge.Good(T.Tab.get(M.Us(), es, i), R.Edges.of(R.Memo.of(fs), all, i)):
  is.to(T.Tab.get(M.Us(), es, i), R.Edges.of(R.Memo.of(fs), all, i), (%Equal.sym(M.Us(), R.Edges.of(R.Memo.of(fs), all, i), M.Ed(fs, all, i), M.ed.is(fs, all, i, ok)) : {M.Is(T.Tab.get(M.Us(), es, i), _) == True{} : Bool}; h))

# a good memo is that of the files, with good edges: so what holds for those holds for it
def Over(m: R.Memo, es: T.Tab<M.Us()>) -> R.Memo:
  match m:
    case R.Memo{b, files, fs, _}:
      R.Memo{b, files, fs, es}

def good.ind(m: R.Memo, +ss: List<&2, L.Step>, +all: M.Txt(), -P: R.Memo -> Type, g: S.Memo.Good(Some{m}, ss, all),
  f: @+es: T.Tab<M.Us()> -> @+h: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool} -> @u: Goods(L.Steps.scans(ss), all, es) -> P(E.Mem(L.Steps.scans(ss), es))) -> P(m):
  match m:
    case R.Memo{+b, +files, +fs, +es}:
      (ok, (+e, u)) = g
      %Equal.sym(R.Memo, R.Memo{b, files, fs, T.Tip{}}, R.Memo.of(L.Steps.scans(ss)), e) : P(Over(_, es))
      f(es, (%e : {R.Memo.ok(_) == True{} : Bool}; ok), u)

# after an edit
def edit.good(+ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>, +all: M.Txt(), +v: Maybe<&2, X.Pack>, +es: T.Tab<M.Us()>, +ok: {M.Ok(L.Steps.scans(ss)) == True{} : Bool}, u: Goods(L.Steps.scans(ss), all, es),
  r: E.Edited(L.Steps.scans(ss), L.Steps.scans(L.Steps.with(ss, path, xs)), path, xs, all, v, es))
  -> S.Memo.Good(R.Memo.edit(E.Mem(L.Steps.scans(ss), es), path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, v, all)):
  match r:
    case Inl{e}:
      %Equal.sym(Maybe<&2, R.Memo>, R.Memo.edit(E.Mem(L.Steps.scans(ss), es), path, xs), None{}, e) : S.Memo.Good(_, L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, v, all))
      Unit{}
    case Inr{(+i, (+e, (+o, f)))}:
      +fs = L.Steps.scans(ss)
      +ts = L.Steps.with(ss, path, xs)
      +gs = L.Steps.scans(ts)
      +w = Nm.Trie.set(X.Pack, path, v, all)
      +ds = R.Edges.drop(Fi.len(xs), i, es)
      %Equal.sym(Maybe<&2, R.Memo>, R.Memo.edit(E.Mem(fs, es), path, xs), Some{E.Mem(gs, ds)}, e) : S.Memo.Good(_, ts, w)
      ((%Equal.sym(Bool, R.Known.ok(M.Know(gs)), M.Ok(gs), (%M.know.is(gs) : {R.Known.ok(M.Know(gs)) == R.Known.ok(_) : Bool}; {==})) : K.Yes(_); o), ({==}, +k => goods.to(gs, w, ds, o, k,
        By.bool.of(F.At(Fi.len(xs), i, k), _ => {M.Is(T.Tab.get(M.Us(), ds, k), M.Ed(gs, w, k)) == True{} : Bool},
          h => (%Equal.sym(Maybe<&2, M.Us()>, T.Tab.get(M.Us(), ds, k), None{}, (%Equal.sym(T.Tab<M.Us()>, R.Edges.drop(Fi.len(xs), i, es), F.Fill(M.Us(), E.Nones(Fi.len(xs)), i, es), E.drop.is(Fi.len(xs), i, es)) : {T.Tab.get(M.Us(), _, k) == None{} : Tab.M(M.Us())}; %E.nones.stay(Fi.len(xs), i, k) : {T.Tab.get(M.Us(), F.Fill(M.Us(), E.Nones(Fi.len(xs)), i, es), k) == _ : Tab.M(M.Us())}; %F.see.in(M.Us(), E.Nones(Fi.len(xs)), i, k, T.Tab.get(M.Us(), es, k), None{}, (%Equal.sym(Nat, F.Len(M.Us(), E.Nones(Fi.len(xs))), Fi.len(xs), E.nones.len(Fi.len(xs))) : K.Yes(F.At(_, i, k)); h)) : {T.Tab.get(M.Us(), F.Fill(M.Us(), E.Nones(Fi.len(xs)), i, es), k) == _ : Tab.M(M.Us())}; F.get.fill(M.Us(), E.Nones(Fi.len(xs)), i, es, k))) : {M.Is(_, M.Ed(gs, w, k)) == True{} : Bool}; {==}),
          +h => (%Equal.sym(Maybe<&2, M.Us()>, T.Tab.get(M.Us(), ds, k), T.Tab.get(M.Us(), es, k), (%Equal.sym(T.Tab<M.Us()>, R.Edges.drop(Fi.len(xs), i, es), F.Fill(M.Us(), E.Nones(Fi.len(xs)), i, es), E.drop.is(Fi.len(xs), i, es)) : {T.Tab.get(M.Us(), _, k) == T.Tab.get(M.Us(), es, k) : Tab.M(M.Us())}; F.get.out(M.Us(), E.Nones(Fi.len(xs)), i, es, k, (%Equal.sym(Nat, F.Len(M.Us(), E.Nones(Fi.len(xs))), Fi.len(xs), E.nones.len(Fi.len(xs))) : K.No(F.At(_, i, k)); h)))) : {M.Is(_, M.Ed(gs, w, k)) == True{} : Bool};
            %f(k, h) : {M.Is(T.Tab.get(M.Us(), es, k), _) == True{} : Bool};
            goods.at(fs, all, es, ok, u, k))))))

def scans.with(ss: List<&2, L.Step>, +path: X.Bytes, +xs: List<&2, I.Item>) -> {R.Scans.with(L.Steps.scans(ss), path, xs) == L.Steps.scans(L.Steps.with(ss, path, xs)) : Fi.Scans()}:
  match ss:
    case Nil{}:
      {==}
    case Con{L.Step.file{R.Scan{+p, +ns, +al, +ys, +end}}, +r}:
      %scans.with(r, path, xs) : {Con{R.Scan{p, ns, al, R.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, R.Scans.with(L.Steps.scans(r), path, xs)} == Con{R.Scan{p, ns, al, L.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}, _} : Fi.Scans()}
      By.bool(Sd.Name.is_eq(p, path), c => {Con{R.Scan{p, ns, al, R.Items.pick(c, xs, ys), end}, R.Scans.with(L.Steps.scans(r), path, xs)} == Con{R.Scan{p, ns, al, L.Items.pick(c, xs, ys), end}, R.Scans.with(L.Steps.scans(r), path, xs)} : Fi.Scans()}, {==}, {==})
    case Con{L.Step.host{}, +r}:
      scans.with(r, path, xs)
    case Con{L.Step.hosted{}, +r}:
      scans.with(r, path, xs)

def edit.memo(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +path: X.Bytes, +x: L.Fix, +al: W.Txs(), +bs: X.Bytes,
  hm: S.Memo.Good(me, ss, al))
  -> S.Memo.Good(L.Memo.edit(me, True{}, path, x), L.Steps.with(ss, path, L.Fix.xs(x)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)):
  match me:
    case None{}:
      hm
    case Some{+m}:
      +xs = L.Fix.xs(x)
      +v : Maybe<&2, X.Pack> = Some{X.Pack.of(bs)}
      good.ind(m, ss, al, z => S.Memo.Good(R.Memo.edit(z, path, xs), L.Steps.with(ss, path, xs), Nm.Trie.set(X.Pack, path, v, al)), hm,
        +es => +h => u =>
          +ok = M.ok.is(L.Steps.scans(ss), h)
          edit.good(ss, path, xs, al, v, es, ok, u, (%scans.with(ss, path, xs) : E.Edited(L.Steps.scans(ss), _, path, xs, al, v, es); By.bool.of(Nat.is_eq(R.Scans.hits(L.Steps.scans(ss), path, 0n), 1n), c => @q: {R.Memo.edit(E.Mem(L.Steps.scans(ss), es), path, xs) == R.Memo.once(c, _ => R.Memo.at(R.Scans.find(L.Steps.scans(ss), path, 0, 0), path, xs, M.Know(L.Steps.scans(ss)), M.Tab(L.Steps.scans(ss)), L.Steps.scans(ss), es)) : Maybe<&2, R.Memo>} -> E.Edited(L.Steps.scans(ss), R.Scans.with(L.Steps.scans(ss), path, xs), path, xs, al, v, es), h => _ => E.edit.cut(L.Steps.scans(ss), path, xs, al, v, es, ok, E.cut(L.Steps.scans(ss), path, (%K.add.zero(E.Count(L.Steps.scans(ss), path)) : {_ == 1n : Nat}; (%E.hits.is(L.Steps.scans(ss), path, 0n) : {_ == 1n : Nat}; K.eq.nat(R.Scans.hits(L.Steps.scans(ss), path, 0n), 1n, h))))), _ => q => Inl{q})({==}))))

# after a reach
def Reach.Good(+ss: List<&2, L.Step>, +all: M.Txt(), +roots: List<&2, X.Bytes>, r: R.Reached) -> Type:
  {R.Reached.keep(r) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots)) : Nm.Trie<M.Us()>} & S.Memo.Good(Some{R.Reached.m(r)}, ss, all)

def reach.good(+ss: List<&2, L.Step>, +all: M.Txt(), +roots: List<&2, X.Bytes>, +es: T.Tab<M.Us()>, +h: {R.Memo.ok(R.Memo.of(L.Steps.scans(ss))) == True{} : Bool}, u: Goods(L.Steps.scans(ss), all, es), r: M.Same(L.Steps.scans(ss), all, roots, es))
  -> Reach.Good(ss, all, roots, M.Reach(L.Steps.scans(ss), all, roots, es)):
  match r:
    case Inl{(+i, +b)}:
      +fs = L.Steps.scans(ss)
      +ok = M.ok.is(fs, h)
      K.ff(Reach.Good(ss, all, roots, M.Reach(fs, all, roots, es)), (%b : {_ == True{} : Bool}; goods.at(fs, all, es, ok, u, i)))
    case Inr{(+g, +e)}:
      +fs = L.Steps.scans(ss)
      +ok = M.ok.is(fs, h)
      %Equal.sym(R.Reached, M.Reach(fs, all, roots, es), R.Reached{M.Keep(fs, all, roots), E.Mem(fs, M.Edges(g, fs, all, es))}, e) : Reach.Good(ss, all, roots, _)
      (Equal.sym(Nm.Trie<M.Us()>, R.Reached.keep(R.Reach.with(R.Memo.of(fs), all, roots)), M.Keep(fs, all, roots), M.keep.first(fs, all, roots, M.reach.is(fs, all, roots, T.Tip{}, ok))), (h, ({==}, +i => goods.to(fs, all, M.Edges(g, fs, all, es), ok, i, M.edges.is(g, fs, all, es, i, goods.at(fs, all, es, ok, u, i))))))

def reach.memo(+ss: List<&2, L.Step>, +all: M.Txt(), +roots: List<&2, X.Bytes>, m: R.Memo, g: S.Memo.Good(Some{m}, ss, all)) -> Reach.Good(ss, all, roots, R.Reach.with(m, all, roots)):
  good.ind(m, ss, all, z => Reach.Good(ss, all, roots, R.Reach.with(z, all, roots)), g,
    +es => +h => u => reach.good(ss, all, roots, es, h, u, M.reach.is(L.Steps.scans(ss), all, roots, es, M.ok.is(L.Steps.scans(ss), h))))

def reach.ok(w: R.Walk, +b: R.Known, +files: T.Tab<R.Scan>, +fs: Fi.Scans()) -> {R.Memo.ok(R.Reached.m(R.Reached.of(w, b, files, fs))) == R.Known.ok(b) : Bool}:
  match w:
    case R.Walk{_, _, _, _}:
      {==}

def reach.first(+ss: List<&2, L.Step>, +all: M.Txt(), +roots: List<&2, X.Bytes>, +h: {R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))) == True{} : Bool})
  -> S.Memo.Good(Some{R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), all, roots))}, ss, all):
  +fs = L.Steps.scans(ss)
  +b = M.Know(fs)
  +r = R.Reach.with(R.Memo.of(fs), all, roots)
  Pair.snd({R.Reached.keep(r) == R.Reached.keep(r) : Nm.Trie<M.Us()>}, S.Memo.Good(Some{R.Reached.m(r)}, ss, all), reach.memo(ss, all, roots, R.Memo.of(fs),
    ((%reach.ok(R.Walk.go(1000000000n, R.Walk{T.Tip{}, T.Tip{}, R.Ids.of(roots, R.Known.decls(b), Nil{}), T.Tip{}}, b, M.Tab(fs), all), b, M.Tab(fs), fs) : {_ == True{} : Bool}; h), ({==}, +i => Unit{}))))

def edit.same(same: Bool, +fi: X.Bytes, +al: W.Txs(), +fx: W.Fxs(), +ss: List<&2, L.Step>, me: Maybe<&2, R.Memo>, +path: X.Bytes, +bs: X.Bytes, +x: L.Fix,
  +esame: {Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)) == same : Bool},
  +hscans: {L.Files.scans(L.Files{fi, al, fx}) == Some{ss} : Scans()},
  hm: S.Memo.Good(me, ss, al))
  -> S.Kept.Good(L.Kept{L.Files.set(L.Files{fi, al, fx}, path, bs, x), L.Steps.edit(Some{ss}, same, path, x), L.Memo.edit(me, same, path, x)}):
  match same:
    case False{}:
      Unit{}
    case True{}:
      +had = K.and.l(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x), esame)
      +hfix = K.and.r(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x), esame)
      (edit.fin(fi, al, fx, path, bs, x, ss, hscans, had, hfix), edit.memo(me, ss, path, x, al, bs, hm))

# Requests
# --------

def at.keep(+f: L.Files, +ss: List<&2, L.Step>, x: R.Reached) -> {L.Asked.r(L.Ask.at(f, ss, x)) == L.Load.kept(f, ss, R.Reached.keep(x)) : L.Res}:
  match x:
    case R.Reached{_, _}:
      {==}

def at.kept(+f: L.Files, +ss: List<&2, L.Step>, x: R.Reached)
  -> {L.Asked.k(L.Ask.at(f, ss, x)) == L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(R.Reached.m(x)), Some{R.Reached.m(x)}, None{})} : L.Kept}:
  match x:
    case R.Reached{_, _}:
      {==}

# a reach r of the steps of the files f, when it keeps what the first one keeps and its memo is good if it is kept
def ask.at(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>, +r: R.Reached, +hscans: {L.Files.scans(f) == Some{ss} : Scans()},
  hk: {R.Reached.keep(r) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)) : Nm.Trie<M.Us()>},
  hm: @+h: {R.Memo.ok(R.Reached.m(r)) == True{} : Bool} -> S.Memo.Good(Some{R.Reached.m(r)}, ss, L.Files.all(f)))
  -> {L.Asked.r(L.Ask.at(f, ss, r)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.at(f, ss, r))):
  +rf = R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)
  (Equal.trans(L.Res, L.Asked.r(L.Ask.at(f, ss, r)), L.Load.kept(f, ss, R.Reached.keep(r)), L.Fresh(f, roots), at.keep(f, ss, r),
     Equal.trans(L.Res, L.Load.kept(f, ss, R.Reached.keep(r)), L.Load.kept(f, ss, R.Reached.keep(rf)), L.Fresh(f, roots),
       Equal.cong(Nm.Trie<M.Us()>, L.Res, z => L.Load.kept(f, ss, z), R.Reached.keep(r), R.Reached.keep(rf), hk),
       keep.same(f, roots, ss, L.Load.first(f, L.Ix.of(f)), hscans))),
   (%Equal.sym(L.Kept, L.Asked.k(L.Ask.at(f, ss, r)), L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(R.Reached.m(r)), Some{R.Reached.m(r)}, None{})}, at.kept(f, ss, r)) : S.Kept.Good(_);
    By.bool.of(R.Memo.ok(R.Reached.m(r)), c => S.Kept.Good(L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, c, Some{R.Reached.m(r)}, None{})}), +h => (hscans, hm(h)), _ => (hscans, Unit{}))))

def ask.good(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>, +r: R.Reached, +hscans: {L.Files.scans(f) == Some{ss} : Scans()}, g: Reach.Good(ss, L.Files.all(f), roots, r))
  -> {L.Asked.r(L.Ask.at(f, ss, r)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.at(f, ss, r))):
  (e, hm) = g
  ask.at(f, ss, roots, r, hscans, e, _ => hm)

def ask.some(me: Maybe<&2, R.Memo>, +f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>, +hscans: {L.Files.scans(f) == Some{ss} : Scans()}, hm: S.Memo.Good(me, ss, L.Files.all(f)))
  -> {L.Asked.r(L.Ask.with(Some{ss}, me, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, me, f, roots))):
  match me:
    case None{}:
      ask.at(f, ss, roots, R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots), hscans, {==}, +h => reach.first(ss, L.Files.all(f), roots, h))
    case Some{+m}:
      ask.good(f, ss, roots, R.Reach.with(m, L.Files.all(f), roots), hscans, reach.memo(ss, L.Files.all(f), roots, m, hm))

def ask.none(m: Scans(), +f: L.Files, +roots: List<&2, X.Bytes>, +e: {L.Files.scans(f) == m : Scans()})
  -> {L.Asked.r(L.Ask.with(m, None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(m, None{}, f, roots))):
  match m:
    case None{}:
      ({==}, Unit{})
    case Some{+ss}:
      ask.some(None{}, f, ss, roots, e, Unit{})

# Equivalence from equality
# -------------------------

def u32s_map_id(xs: List<&2, U32>) -> {S.U32s.map(T.Tip{}, xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{x, t}, S.U32s.map(T.Tip{}, r), r, u32s_map_id(r))

# a term of two or three parts that the map keeps
def same2(-f: T.Term -> T.Term -> T.Term, +a: T.Term, +b: T.Term, ea: {S.Term.map_names(T.Tip{}, a) == a : T.Term}, eb: {S.Term.map_names(T.Tip{}, b) == b : T.Term})
  -> {f(S.Term.map_names(T.Tip{}, a), S.Term.map_names(T.Tip{}, b)) == f(a, b) : T.Term}:
  %ea : {f(S.Term.map_names(T.Tip{}, a), S.Term.map_names(T.Tip{}, b)) == f(_, b) : T.Term}
  %eb : {f(S.Term.map_names(T.Tip{}, a), S.Term.map_names(T.Tip{}, b)) == f(S.Term.map_names(T.Tip{}, a), _) : T.Term}
  {==}

def same3(-f: T.Term -> T.Term -> T.Term -> T.Term, +a: T.Term, +b: T.Term, +c: T.Term, ea: {S.Term.map_names(T.Tip{}, a) == a : T.Term}, eb: {S.Term.map_names(T.Tip{}, b) == b : T.Term}, ec: {S.Term.map_names(T.Tip{}, c) == c : T.Term})
  -> {f(S.Term.map_names(T.Tip{}, a), S.Term.map_names(T.Tip{}, b), S.Term.map_names(T.Tip{}, c)) == f(a, b, c) : T.Term}:
  %ec : {f(S.Term.map_names(T.Tip{}, a), S.Term.map_names(T.Tip{}, b), S.Term.map_names(T.Tip{}, c)) == f(a, b, _) : T.Term}
  same2(x => y => f(x, y, S.Term.map_names(T.Tip{}, c)), a, b, ea, eb)

def term_map_id(t: T.Term) -> {S.Term.map_names(T.Tip{}, t) == t : T.Term}:
  match t:
    case T.Var{_}: {==}
    case T.Ref{_}: {==}
    case T.Let{+bs, +e, +b}:
      same3(x1 => x2 => x3 => T.Let{x1, x2, x3}, bs, e, b, term_map_id(bs), term_map_id(e), term_map_id(b))
    case T.Typ{+g}:
      Equal.cong(T.Term, T.Term, z => T.Typ{z}, S.Term.map_names(T.Tip{}, g), g, term_map_id(g))
    case T.Qnt{}: {==}
    case T.Qan{_}: {==}
    case T.Min{+a, +b}:
      same2(x1 => x2 => T.Min{x1, x2}, a, b, term_map_id(a), term_map_id(b))
    case T.All{+q, +i, +A, +e, +B}:
      same3(x1 => x2 => x3 => T.All{q, i, x1, x2, x3}, A, e, B, term_map_id(A), term_map_id(e), term_map_id(B))
    case T.Lam{+q, +i, +e, +b}:
      same2(x1 => x2 => T.Lam{q, i, x1, x2}, e, b, term_map_id(e), term_map_id(b))
    case T.Ap{+fn, +x}:
      same2(x1 => x2 => T.Ap{x1, x2}, fn, x, term_map_id(fn), term_map_id(x))
    case T.Adt{+k, +xs, +r}:
      %Equal.sym(T.Term, S.Term.map_names(T.Tip{}, xs), xs, term_map_id(xs)) : {T.Adt{k, _, S.U32s.map(T.Tip{}, r)} == t : T.Term}
      %Equal.sym(List<&2, U32>, S.U32s.map(T.Tip{}, r), r, u32s_map_id(r)) : {T.Adt{k, xs, _} == t : T.Term}
      {==}
    case T.Ctr{+k, +xs}:
      Equal.cong(T.Term, T.Term, z => T.Ctr{k, z}, S.Term.map_names(T.Tip{}, xs), xs, term_map_id(xs))
    case T.Num{_}: {==}
    case T.Wrd{_, _}: {==}
    case T.Str{_}: {==}
    case T.Mat{+k, +h, +m}:
      same2(x1 => x2 => T.Mat{k, x1, x2}, h, m, term_map_id(h), term_map_id(m))
    case T.Efq{}: {==}
    case T.Eql{+a, +b, +Ty}:
      same3(x1 => x2 => x3 => T.Eql{x1, x2, x3}, a, b, Ty, term_map_id(a), term_map_id(b), term_map_id(Ty))
    case T.Rfl{}: {==}
    case T.Rwt{+e, +p, +b}:
      same3(x1 => x2 => x3 => T.Rwt{x1, x2, x3}, e, p, b, term_map_id(e), term_map_id(p), term_map_id(b))
    case T.Hol{}: {==}
    case T.Ann{+x, +Ty}:
      same2(x1 => x2 => T.Ann{x1, x2}, x, Ty, term_map_id(x), term_map_id(Ty))
    case T.At{+x, +Ty}:
      same2(x1 => x2 => T.At{x1, x2}, x, Ty, term_map_id(x), term_map_id(Ty))
    case T.Sus{+e, +u}:
      same2(x1 => x2 => T.Sus{x1, x2}, e, u, term_map_id(e), term_map_id(u))
    case T.Adr{_}: {==}
    case T.Lvr{+i, +v}:
      Equal.cong(T.Term, T.Term, z => T.Lvr{i, z}, S.Term.map_names(T.Tip{}, v), v, term_map_id(v))
    case T.End{}: {==}
    case T.Arg{+x, +xs}:
      same2(x1 => x2 => T.Arg{x1, x2}, x, xs, term_map_id(x), term_map_id(xs))
    case T.Nul{}: {==}
    case T.Bnd{+i, +v, +e}:
      same2(x1 => x2 => T.Bnd{i, x1, x2}, v, e, term_map_id(v), term_map_id(e))
    case T.Cmp{+e, +d}:
      same2(x1 => x2 => T.Cmp{x1, x2}, e, d, term_map_id(e), term_map_id(d))
    case T.Bind{+q, +i, +v, +bs}:
      same2(x1 => x2 => T.Bind{q, i, x1, x2}, v, bs, term_map_id(v), term_map_id(bs))
    case T.Nam{+k, +i, +r, +p, +at}:
      Equal.cong(U32, T.Term, z => T.Nam{k, z, r, p, at}, Bool.pick(U32, r, i, i), i, Bo.pick.same(U32, r, i))
    case T.Pva{_, _}: {==}
    case T.Mtc{+es, +rs}:
      same2(x1 => x2 => T.Mtc{x1, x2}, es, rs, term_map_id(es), term_map_id(rs))
    case T.Row{+ps, +b, +rs}:
      same3(x1 => x2 => x3 => T.Row{x1, x2, x3}, ps, b, rs, term_map_id(ps), term_map_id(b), term_map_id(rs))
    case T.Loc{+ks, +q, +vs, +b}:
      same3(x1 => x2 => x3 => T.Loc{x1, q, x2, x3}, ks, vs, b, term_map_id(ks), term_map_id(vs), term_map_id(b))
    case T.Sub{+i, +v, +b}:
      same2(x1 => x2 => T.Sub{i, x1, x2}, v, b, term_map_id(v), term_map_id(b))
    case T.Tel{+q, +i, +k, +Ty, +b, +ti, +r}:
      same2(x1 => x2 => T.Tel{q, i, k, x1, b, ti, x2}, Ty, r, term_map_id(Ty), term_map_id(r))

def maybe_term_map_id(m: Maybe<&2, T.Term>) -> {Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), m) == m : Maybe<&2, T.Term>}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      Equal.cong(T.Term, Maybe<&2, T.Term>, z => Some{z}, S.Term.map_names(T.Tip{}, t), t, term_map_id(t))

def con_map_id(c: T.Con) -> {S.Con.map_names(T.Tip{}, c) == c : T.Con}:
  match c:
    case T.Cst{+k, +n, +Ty}:
      Equal.cong(T.Term, T.Con, z => T.Cst{k, n, z}, S.Term.map_names(T.Tip{}, Ty), Ty, term_map_id(Ty))

def cons_map_id(cs: List<&2, T.Con>) -> {S.Cons.map_names(T.Tip{}, cs) == cs : List<&2, T.Con>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      %Equal.sym(T.Con, S.Con.map_names(T.Tip{}, c), c, con_map_id(c)) : {Con{_, S.Cons.map_names(T.Tip{}, r)} == cs : List<&2, T.Con>}
      %Equal.sym(List<&2, T.Con>, S.Cons.map_names(T.Tip{}, r), r, cons_map_id(r)) : {Con{c, _} == cs : List<&2, T.Con>}
      {==}

def tld_map_id(t: T.Tld) -> {S.Tld.map_names(T.Tip{}, t) == t : T.Tld}:
  match t:
    case T.Dat{+n, +g, +Ty, +cs, +b, +at}:
      %Equal.sym(T.Term, S.Term.map_names(T.Tip{}, Ty), Ty, term_map_id(Ty)) : {T.Dat{n, g, _, S.Cons.map_names(T.Tip{}, cs), b, at} == t : T.Tld}
      %Equal.sym(List<&2, T.Con>, S.Cons.map_names(T.Tip{}, cs), cs, cons_map_id(cs)) : {T.Dat{n, g, Ty, _, b, at} == t : T.Tld}
      {==}
    case T.Def{+n, +x, +ks, +Ty, +v, +u, +fr, +b, +at, +m}:
      %Equal.sym(List<&2, U32>, S.U32s.map(T.Tip{}, ks), ks, u32s_map_id(ks)) : {T.Def{n, x, _, S.Term.map_names(T.Tip{}, Ty), Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), m)} == t : T.Tld}
      %Equal.sym(T.Term, S.Term.map_names(T.Tip{}, Ty), Ty, term_map_id(Ty)) : {T.Def{n, x, ks, _, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), m)} == t : T.Tld}
      %Equal.sym(Maybe<&2, T.Term>, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), v), v, maybe_term_map_id(v)) : {T.Def{n, x, ks, Ty, _, u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), m)} == t : T.Tld}
      %Equal.sym(Maybe<&2, T.Term>, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(T.Tip{}, z), m), m, maybe_term_map_id(m)) : {T.Def{n, x, ks, Ty, v, u, fr, b, at, _} == t : T.Tld}
      {==}

def maybe_tld_map_id_clear(m: Maybe<&2, T.Tld>) -> {Maybe.map(&2, T.Tld, T.Tld, t => S.Tld.clear_place(S.Tld.map_names(T.Tip{}, t)), m) == Maybe.map(&2, T.Tld, T.Tld, t => S.Tld.clear_place(t), m) : Maybe<&2, T.Tld>}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      Equal.cong(T.Tld, Maybe<&2, T.Tld>, z => Some{S.Tld.clear_place(z)}, S.Tld.map_names(T.Tip{}, t), t, tld_map_id(t))

def own_map_id(c: T.Own) -> {S.Own.map_names(T.Tip{}, c) == c : T.Own}:
  match c:
    case T.Own{_, _}:
      {==}

def maybe_own_map_id(m: Maybe<&2, T.Own>) -> {Maybe.map(&2, T.Own, T.Own, c => S.Own.map_names(T.Tip{}, c), m) == m : Maybe<&2, T.Own>}:
  match m:
    case None{}:
      {==}
    case Some{+c}:
      Equal.cong(T.Own, Maybe<&2, T.Own>, z => Some{z}, S.Own.map_names(T.Tip{}, c), c, own_map_id(c))

def maybe_u32_map_id(m: Maybe<&2, U32>) -> {Maybe.map(&2, U32, U32, i => S.Rename.at(T.Tip{}, i), m) == m : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def maybe_hooks_map_id(m: Maybe<&2, L.Hooks>) -> {Maybe.map(&2, L.Hooks, L.Hooks, h => S.Hooks.map_names(T.Tip{}, h), m) == m : Maybe<&2, L.Hooks>}:
  match m:
    case None{}:
      {==}
    case Some{L.Hooks{_, _, _}}:
      {==}

def res_same_names_refl(r: L.Res) -> S.Res.SameNames(r, r):
  match r:
    case L.Res.bad{_, _, _}:
      Unit{}
    case L.Res.ok{L.Load{Ps.World{_, _, _, _, _, _}, _, _, _, _, _}}:
      {==}

def res_equiv_refl(r: L.Res) -> S.Res.Equiv(r, r):
  match r:
    case L.Res.bad{_, _, _}:
      ({==}, ({==}, {==}))
    case L.Res.ok{L.Load{Ps.World{+ns, +bk, _, _, _, _}, _, _, _, +h, _}}:
      S.Res.OkEquiv{T.Tip{}, T.Tip{}, +x => {==}, +y => {==}, +x => {==},
        +x => _ => {==},
        +k => maybe_u32_map_id(X.Names.find(ns, k)),
        +x => h => h,
        maybe_hooks_map_id(h),
        +x => maybe_tld_map_id_clear(T.Book.tld(bk, x)),
        +x => maybe_own_map_id(T.Book.own(bk, x)),
        +x => {==},
        {==},
        +x => {==},
        +x => +y => _ => {==}}

def res_reordered_refl(+r: L.Res) -> S.Res.Reordered(r, r):
  (res_same_names_refl(r), res_equiv_refl(r))

def res_equiv_of_eq(+a: L.Res, -b: L.Res, e: {a == b : L.Res}) -> S.Res.Equiv(a, b):
  %e : S.Res.Equiv(a, _)
  res_equiv_refl(a)

def wrap_asked(+a: L.Res, -b: L.Res, -K: Type, p: {a == b : L.Res} & K) -> S.Res.Equiv(a, b) & K:
  (e, k) = p
  (res_equiv_of_eq(a, b, e), k)

# The laws
# --------

def S.a_first_ask_is_fresh(bs, roots):
  res_equiv_of_eq(L.Asked.r(L.Front.ask(L.Kept.first(bs), roots)), L.Load.bundle.reach(bs, roots),
    Pair.fst({L.Asked.r(L.Front.ask(L.Kept.first(bs), roots)) == L.Load.bundle.reach(bs, roots) : L.Res}, S.Kept.Good(L.Asked.k(L.Front.ask(L.Kept.first(bs), roots))),
      ask.none(L.Files.scans(L.Files.indexed(bs)), L.Files.indexed(bs), roots, {==})))

def S.an_edit_is_good(k, g, path, bs):
  match k:
    case L.Kept{L.Files{_, _, _}, None{}, _}:
      g
    case L.Kept{L.Files{+fi, +al, +fx}, Some{+ss}, me}:
      (+hscans, hm) = g
      +x = L.Fix.of(bs)
      edit.same(Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)),
        fi, al, fx, ss, me, path, bs, x, {==}, hscans, hm)

# this front gives even the same result, with the same numbers and the same order
def kept_asks_exactly(k: L.Kept, +roots: List<&2, X.Bytes>, g: S.Kept.Good(k)) ->
  {L.Asked.r(L.Front.ask(k, roots)) == L.Fresh(L.Kept.f(k), roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Front.ask(k, roots))):
  match k:
    case L.Kept{+f, None{}, _}:
      ask.none(L.Files.scans(f), f, roots, {==})
    case L.Kept{+f, Some{+ss}, me}:
      (+hscans, hm) = g
      ask.some(me, f, ss, roots, hscans, hm)

def S.kept_asks_as_fresh(k, roots, g):
  +k = k
  wrap_asked(L.Asked.r(L.Front.ask(k, roots)), L.Fresh(L.Kept.f(k), roots), S.Kept.Good(L.Asked.k(L.Front.ask(k, roots))),
    kept_asks_exactly(k, roots, g))
