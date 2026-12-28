import Base
import ../../Compiler/shared/wasm/kit.bend as K
import ../Text/impl.bend as X
import ../Term/impl.bend as T
import ./impl.bend as L
import ./spec.bend as S
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ./index.bend as I
import ./reach.bend as R
import ./walk.bend as W
import ./memo_walk.bend as Mw
import ./memo_edit.bend as Me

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

def memo.good.drop(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, hm: S.Memo.Good(me, ss, all)) -> Unit:
  match me:
    case None{}:
      hm
    case Some{R.Memo{_, _, _, +edges}}:
      (_, (_, he)) = hm
      Mw.edge.good.drop(T.Tab.get(List<&2, U32>, edges, 0), R.Edges.of(R.Memo.of(L.Steps.scans(ss)), all, 0), he(0))

def edit.memo(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +path: X.Bytes, +x: L.Fix, +al: W.Txs(), +bs: X.Bytes,
  hm: S.Memo.Good(me, ss, al))
  -> S.Memo.Good(L.Memo.edit(me, True{}, path, x), L.Steps.with(ss, path, L.Fix.xs(x)), Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)):
  match me:
    case None{}:
      hm
    case Some{+m}:
      Me.memo.edit.good(m, ss, path, L.Fix.xs(x), al, bs, hm)

def edit.same(same: Bool, +fi: X.Bytes, +al: W.Txs(), +fx: W.Fxs(), +ss: List<&2, L.Step>, me: Maybe<&2, R.Memo>, +path: X.Bytes, +bs: X.Bytes, +x: L.Fix,
  +esame: {Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)) == same : Bool},
  +hscans: {L.Files.scans(L.Files{fi, al, fx}) == Some{ss} : Scans()},
  hm: S.Memo.Good(me, ss, al))
  -> S.Kept.Good(L.Kept{L.Files.set(L.Files{fi, al, fx}, path, bs, x), L.Steps.edit(Some{ss}, same, path, x), L.Memo.edit(me, same, path, x)}):
  match same:
    case False{}:
      memo.good.drop(me, ss, al, hm)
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

def ask.first(+f: L.Files, +roots: List<&2, X.Bytes>, m: Scans(), +e: {L.Files.scans(f) == m : Scans()})
  -> {L.Asked.r(L.Ask.with(m, None{}, f, roots)) == L.Fresh(f, roots) : L.Res}:
  match m:
    case Some{+ss}:
      Equal.trans(L.Res, L.Asked.r(L.Ask.with(Some{ss}, None{}, f, roots)), L.Load.keep(f, ss, roots), L.Fresh(f, roots),
        at.keep(f, ss, R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)), keep.same(f, roots, ss, L.Load.first(f, L.Ix.of(f)), e))
    case None{}:
      {==}

def ask.fresh.ok(c: Bool, +f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()},
  +ec: {R.Memo.ok(R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots))) == c : Bool})
  -> S.Kept.Good(L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, c, Some{R.Reached.m(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots))}, None{})}):
  match c:
    case False{}:
      (hscans, Unit{})
    case True{}:
      (hscans, Mw.reach.fresh.good(ss, L.Files.all(f), roots, ec))

def ask.fresh.good(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()})
  -> S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, None{}, f, roots))):
  +r = R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)
  %Equal.sym(L.Kept, L.Asked.k(L.Ask.at(f, ss, r)), L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(R.Reached.m(r)), Some{R.Reached.m(r)}, None{})}, at.kept(f, ss, r)) :
    S.Kept.Good(_)
  ask.fresh.ok(R.Memo.ok(R.Reached.m(r)), f, ss, roots, hscans, {==})

def ask.fresh.ss(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()})
  -> {L.Asked.r(L.Ask.with(Some{ss}, None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, None{}, f, roots))):
  (Equal.trans(L.Res, L.Asked.r(L.Ask.with(Some{ss}, None{}, f, roots)), L.Load.keep(f, ss, roots), L.Fresh(f, roots),
     at.keep(f, ss, R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)), keep.same(f, roots, ss, L.Load.first(f, L.Ix.of(f)), hscans)),
   ask.fresh.good(f, ss, roots, hscans))

def ask.none(m: Scans(), +f: L.Files, +roots: List<&2, X.Bytes>, +e: {L.Files.scans(f) == m : Scans()})
  -> {L.Asked.r(L.Ask.with(m, None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(m, None{}, f, roots))):
  match m:
    case None{}:
      ({==}, Unit{})
    case Some{+ss}:
      ask.fresh.ss(f, ss, roots, e)

def ask.memo.good(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>, +m: R.Memo,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()},
  +hmok: {R.Memo.ok(R.Reached.m(R.Reach.with(m, L.Files.all(f), roots))) == True{} : Bool},
  hmgood: S.Memo.Good(Some{R.Reached.m(R.Reach.with(m, L.Files.all(f), roots))}, ss, L.Files.all(f)))
  -> S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, Some{m}, f, roots))):
  +r = R.Reach.with(m, L.Files.all(f), roots)
  %Equal.sym(L.Kept, L.Asked.k(L.Ask.at(f, ss, r)), L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(R.Reached.m(r)), Some{R.Reached.m(r)}, None{})}, at.kept(f, ss, r)) :
    S.Kept.Good(_)
  %Equal.sym(Bool, R.Memo.ok(R.Reached.m(r)), True{}, hmok) :
    S.Kept.Good(L.Kept{f, Some{ss}, Bool.pick(Maybe<&2, R.Memo>, _, Some{R.Reached.m(r)}, None{})})
  (hscans, hmgood)

def ask.memo.some(+f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>, +m: R.Memo,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()},
  res: {R.Reached.keep(R.Reach.with(m, L.Files.all(f), roots)) == R.Reached.keep(R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)) : Nm.Trie<List<&2, U32>>} &
       ({R.Memo.ok(R.Reached.m(R.Reach.with(m, L.Files.all(f), roots))) == True{} : Bool} &
         S.Memo.Good(Some{R.Reached.m(R.Reach.with(m, L.Files.all(f), roots))}, ss, L.Files.all(f))))
  -> {L.Asked.r(L.Ask.with(Some{ss}, Some{m}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, Some{m}, f, roots))):
  (+hkeep, (+hmok, hmgood)) = res
  +r = R.Reach.with(m, L.Files.all(f), roots)
  +rf = R.Reach.with(R.Memo.of(L.Steps.scans(ss)), L.Files.all(f), roots)
  (Equal.trans(L.Res, L.Asked.r(L.Ask.at(f, ss, r)), L.Load.kept(f, ss, R.Reached.keep(r)), L.Fresh(f, roots),
     at.keep(f, ss, r),
     Equal.trans(L.Res, L.Load.kept(f, ss, R.Reached.keep(r)), L.Load.kept(f, ss, R.Reached.keep(rf)), L.Fresh(f, roots),
       Equal.cong(Nm.Trie<List<&2, U32>>, L.Res, z => L.Load.kept(f, ss, z), R.Reached.keep(r), R.Reached.keep(rf), hkeep),
       keep.same(f, roots, ss, L.Load.first(f, L.Ix.of(f)), hscans))),
   ask.memo.good(f, ss, roots, m, hscans, hmok, hmgood))

def ask.some(me: Maybe<&2, R.Memo>, +f: L.Files, +ss: List<&2, L.Step>, +roots: List<&2, X.Bytes>,
  +hscans: {L.Files.scans(f) == Some{ss} : Scans()},
  hm: S.Memo.Good(me, ss, L.Files.all(f)))
  -> {L.Asked.r(L.Ask.with(Some{ss}, me, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, me, f, roots))):
  match me:
    case None{}:
      Mw.unit.then({L.Asked.r(L.Ask.with(Some{ss}, None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(Some{ss}, None{}, f, roots))),
        hm, ask.fresh.ss(f, ss, roots, hscans))
    case Some{+m}:
      ask.memo.some(f, ss, roots, m, hscans, Mw.reach.good(m, ss, L.Files.all(f), roots, hm))

# The laws
# --------

def S.a_first_ask_is_fresh(bs, roots):
  ask.first(L.Files.indexed(bs), roots, L.Files.scans(L.Files.indexed(bs)), {==})

def S.an_edit_is_good(k, g, path, bs):
  match k:
    case L.Kept{L.Files{+fi, +al, +fx}, None{}, _}:
      g
    case L.Kept{L.Files{+fi, +al, +fx}, Some{+ss}, me}:
      (+hscans, hm) = g
      +x = L.Fix.of(bs)
      edit.same(Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)),
        fi, al, fx, ss, me, path, bs, x, {==}, hscans, hm)

def S.kept_asks_as_fresh(k, roots, g):
  match k:
    case L.Kept{+f, None{}, _}:
      Mw.unit.then({L.Asked.r(L.Ask.with(L.Files.scans(f), None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(L.Files.scans(f), None{}, f, roots))),
        g, ask.none(L.Files.scans(f), f, roots, {==}))
    case L.Kept{+f, Some{+ss}, me}:
      (+hscans, hm) = g
      ask.some(me, f, ss, roots, hscans, hm)
