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
import ./walk.bend as W
import ./memo_walk.bend as Mw
import ./memo_edit.bend as Me
import ../../Shared/tree.bend as Tr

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
      Mw.edge.good.drop(Tr.Tree.get(~List<&2, U32>, edges, 0), R.Edges.of(R.Memo.of(L.Steps.scans(ss)), all, 0), he(0))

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

# Equivalence from equality
# -------------------------

def u32s_map_id(xs: List<&2, U32>) -> {S.U32s.map(Tr.Tree.none{}, xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => Con{x, t}, S.U32s.map(Tr.Tree.none{}, r), r, u32s_map_id(r))

def pick_id(r: Bool, +i: U32) -> {Bool.pick(U32, r, i, i) == i : U32}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def term_map_id(t: T.Term) -> {S.Term.map_names(Tr.Tree.none{}, t) == t : T.Term}:
  match t:
    case T.Var{_}: {==}
    case T.Ref{_}: {==}
    case T.Let{+bs, +e, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, bs), bs, term_map_id(bs)) : {T.Let{_, S.Term.map_names(Tr.Tree.none{}, e), S.Term.map_names(Tr.Tree.none{}, b)} == T.Let{bs, e, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Let{bs, _, S.Term.map_names(Tr.Tree.none{}, b)} == T.Let{bs, e, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Let{bs, e, _} == T.Let{bs, e, b} : T.Term}
      {==}
    case T.Typ{+g}:
      Equal.cong(T.Term, T.Term, z => T.Typ{z}, S.Term.map_names(Tr.Tree.none{}, g), g, term_map_id(g))
    case T.Qnt{}: {==}
    case T.Qan{_}: {==}
    case T.Min{+a, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, a), a, term_map_id(a)) : {T.Min{_, S.Term.map_names(Tr.Tree.none{}, b)} == T.Min{a, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Min{a, _} == T.Min{a, b} : T.Term}
      {==}
    case T.All{+q, +i, +A, +e, +B}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, A), A, term_map_id(A)) : {T.All{q, i, _, S.Term.map_names(Tr.Tree.none{}, e), S.Term.map_names(Tr.Tree.none{}, B)} == T.All{q, i, A, e, B} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.All{q, i, A, _, S.Term.map_names(Tr.Tree.none{}, B)} == T.All{q, i, A, e, B} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, B), B, term_map_id(B)) : {T.All{q, i, A, e, _} == T.All{q, i, A, e, B} : T.Term}
      {==}
    case T.Lam{+q, +i, +e, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Lam{q, i, _, S.Term.map_names(Tr.Tree.none{}, b)} == T.Lam{q, i, e, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Lam{q, i, e, _} == T.Lam{q, i, e, b} : T.Term}
      {==}
    case T.Ap{+fn, +x}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, fn), fn, term_map_id(fn)) : {T.Ap{_, S.Term.map_names(Tr.Tree.none{}, x)} == T.Ap{fn, x} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, x), x, term_map_id(x)) : {T.Ap{fn, _} == T.Ap{fn, x} : T.Term}
      {==}
    case T.Adt{+k, +xs, +r}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, xs), xs, term_map_id(xs)) : {T.Adt{k, _, S.U32s.map(Tr.Tree.none{}, r)} == T.Adt{k, xs, r} : T.Term}
      %Equal.sym(List<&2, U32>, S.U32s.map(Tr.Tree.none{}, r), r, u32s_map_id(r)) : {T.Adt{k, xs, _} == T.Adt{k, xs, r} : T.Term}
      {==}
    case T.Ctr{+k, +xs}:
      Equal.cong(T.Term, T.Term, z => T.Ctr{k, z}, S.Term.map_names(Tr.Tree.none{}, xs), xs, term_map_id(xs))
    case T.Num{_}: {==}
    case T.Wrd{_, _}: {==}
    case T.Str{_}: {==}
    case T.Mat{+k, +h, +m}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, h), h, term_map_id(h)) : {T.Mat{k, _, S.Term.map_names(Tr.Tree.none{}, m)} == T.Mat{k, h, m} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, m), m, term_map_id(m)) : {T.Mat{k, h, _} == T.Mat{k, h, m} : T.Term}
      {==}
    case T.Efq{}: {==}
    case T.Eql{+a, +b, +Ty}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, a), a, term_map_id(a)) : {T.Eql{_, S.Term.map_names(Tr.Tree.none{}, b), S.Term.map_names(Tr.Tree.none{}, Ty)} == T.Eql{a, b, Ty} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Eql{a, _, S.Term.map_names(Tr.Tree.none{}, Ty)} == T.Eql{a, b, Ty} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.Eql{a, b, _} == T.Eql{a, b, Ty} : T.Term}
      {==}
    case T.Rfl{}: {==}
    case T.Rwt{+e, +p, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Rwt{_, S.Term.map_names(Tr.Tree.none{}, p), S.Term.map_names(Tr.Tree.none{}, b)} == T.Rwt{e, p, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, p), p, term_map_id(p)) : {T.Rwt{e, _, S.Term.map_names(Tr.Tree.none{}, b)} == T.Rwt{e, p, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Rwt{e, p, _} == T.Rwt{e, p, b} : T.Term}
      {==}
    case T.Hol{}: {==}
    case T.Ann{+x, +Ty}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, x), x, term_map_id(x)) : {T.Ann{_, S.Term.map_names(Tr.Tree.none{}, Ty)} == T.Ann{x, Ty} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.Ann{x, _} == T.Ann{x, Ty} : T.Term}
      {==}
    case T.At{+x, +Ty}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, x), x, term_map_id(x)) : {T.At{_, S.Term.map_names(Tr.Tree.none{}, Ty)} == T.At{x, Ty} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.At{x, _} == T.At{x, Ty} : T.Term}
      {==}
    case T.Sus{+e, +u}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Sus{_, S.Term.map_names(Tr.Tree.none{}, u)} == T.Sus{e, u} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, u), u, term_map_id(u)) : {T.Sus{e, _} == T.Sus{e, u} : T.Term}
      {==}
    case T.Adr{_}: {==}
    case T.Lvr{+i, +v}:
      Equal.cong(T.Term, T.Term, z => T.Lvr{i, z}, S.Term.map_names(Tr.Tree.none{}, v), v, term_map_id(v))
    case T.End{}: {==}
    case T.Arg{+x, +xs}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, x), x, term_map_id(x)) : {T.Arg{_, S.Term.map_names(Tr.Tree.none{}, xs)} == T.Arg{x, xs} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, xs), xs, term_map_id(xs)) : {T.Arg{x, _} == T.Arg{x, xs} : T.Term}
      {==}
    case T.Nul{}: {==}
    case T.Bnd{+i, +v, +e}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, v), v, term_map_id(v)) : {T.Bnd{i, _, S.Term.map_names(Tr.Tree.none{}, e)} == T.Bnd{i, v, e} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Bnd{i, v, _} == T.Bnd{i, v, e} : T.Term}
      {==}
    case T.Cmp{+e, +d}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, e), e, term_map_id(e)) : {T.Cmp{_, S.Term.map_names(Tr.Tree.none{}, d)} == T.Cmp{e, d} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, d), d, term_map_id(d)) : {T.Cmp{e, _} == T.Cmp{e, d} : T.Term}
      {==}
    case T.Bind{+q, +i, +v, +bs}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, v), v, term_map_id(v)) : {T.Bind{q, i, _, S.Term.map_names(Tr.Tree.none{}, bs)} == T.Bind{q, i, v, bs} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, bs), bs, term_map_id(bs)) : {T.Bind{q, i, v, _} == T.Bind{q, i, v, bs} : T.Term}
      {==}
    case T.Nam{+k, +i, +r, +p, +at}:
      Equal.cong(U32, T.Term, z => T.Nam{k, z, r, p, at}, Bool.pick(U32, r, i, i), i, pick_id(r, i))
    case T.Pva{_, _}: {==}
    case T.Mtc{+es, +rs}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, es), es, term_map_id(es)) : {T.Mtc{_, S.Term.map_names(Tr.Tree.none{}, rs)} == T.Mtc{es, rs} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, rs), rs, term_map_id(rs)) : {T.Mtc{es, _} == T.Mtc{es, rs} : T.Term}
      {==}
    case T.Row{+ps, +b, +rs}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, ps), ps, term_map_id(ps)) : {T.Row{_, S.Term.map_names(Tr.Tree.none{}, b), S.Term.map_names(Tr.Tree.none{}, rs)} == T.Row{ps, b, rs} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Row{ps, _, S.Term.map_names(Tr.Tree.none{}, rs)} == T.Row{ps, b, rs} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, rs), rs, term_map_id(rs)) : {T.Row{ps, b, _} == T.Row{ps, b, rs} : T.Term}
      {==}
    case T.Loc{+ks, +q, +vs, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, ks), ks, term_map_id(ks)) : {T.Loc{_, q, S.Term.map_names(Tr.Tree.none{}, vs), S.Term.map_names(Tr.Tree.none{}, b)} == T.Loc{ks, q, vs, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, vs), vs, term_map_id(vs)) : {T.Loc{ks, q, _, S.Term.map_names(Tr.Tree.none{}, b)} == T.Loc{ks, q, vs, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Loc{ks, q, vs, _} == T.Loc{ks, q, vs, b} : T.Term}
      {==}
    case T.Sub{+i, +v, +b}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, v), v, term_map_id(v)) : {T.Sub{i, _, S.Term.map_names(Tr.Tree.none{}, b)} == T.Sub{i, v, b} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, b), b, term_map_id(b)) : {T.Sub{i, v, _} == T.Sub{i, v, b} : T.Term}
      {==}
    case T.Tel{+q, +i, +k, +Ty, +b, +ti, +r}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.Tel{q, i, k, _, b, ti, S.Term.map_names(Tr.Tree.none{}, r)} == T.Tel{q, i, k, Ty, b, ti, r} : T.Term}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, r), r, term_map_id(r)) : {T.Tel{q, i, k, Ty, b, ti, _} == T.Tel{q, i, k, Ty, b, ti, r} : T.Term}
      {==}

def maybe_term_map_id(m: Maybe<&2, T.Term>) -> {Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), m) == m : Maybe<&2, T.Term>}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      Equal.cong(T.Term, Maybe<&2, T.Term>, z => Some{z}, S.Term.map_names(Tr.Tree.none{}, t), t, term_map_id(t))

def con_map_id(c: T.Con) -> {S.Con.map_names(Tr.Tree.none{}, c) == c : T.Con}:
  match c:
    case T.Cst{+k, +n, +Ty}:
      Equal.cong(T.Term, T.Con, z => T.Cst{k, n, z}, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty))

def cons_map_id(cs: List<&2, T.Con>) -> {S.Cons.map_names(Tr.Tree.none{}, cs) == cs : List<&2, T.Con>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      %Equal.sym(T.Con, S.Con.map_names(Tr.Tree.none{}, c), c, con_map_id(c)) : {Con{_, S.Cons.map_names(Tr.Tree.none{}, r)} == Con{c, r} : List<&2, T.Con>}
      %Equal.sym(List<&2, T.Con>, S.Cons.map_names(Tr.Tree.none{}, r), r, cons_map_id(r)) : {Con{c, _} == Con{c, r} : List<&2, T.Con>}
      {==}

def tld_map_id(t: T.Tld) -> {S.Tld.map_names(Tr.Tree.none{}, t) == t : T.Tld}:
  match t:
    case T.Dat{+n, +g, +Ty, +cs, +b, +at}:
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.Dat{n, g, _, S.Cons.map_names(Tr.Tree.none{}, cs), b, at} == T.Dat{n, g, Ty, cs, b, at} : T.Tld}
      %Equal.sym(List<&2, T.Con>, S.Cons.map_names(Tr.Tree.none{}, cs), cs, cons_map_id(cs)) : {T.Dat{n, g, Ty, _, b, at} == T.Dat{n, g, Ty, cs, b, at} : T.Tld}
      {==}
    case T.Def{+n, +x, +ks, +Ty, +v, +u, +fr, +b, +at, +m}:
      %Equal.sym(List<&2, U32>, S.U32s.map(Tr.Tree.none{}, ks), ks, u32s_map_id(ks)) : {T.Def{n, x, _, S.Term.map_names(Tr.Tree.none{}, Ty), Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), m)} == T.Def{n, x, ks, Ty, v, u, fr, b, at, m} : T.Tld}
      %Equal.sym(T.Term, S.Term.map_names(Tr.Tree.none{}, Ty), Ty, term_map_id(Ty)) : {T.Def{n, x, ks, _, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), v), u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), m)} == T.Def{n, x, ks, Ty, v, u, fr, b, at, m} : T.Tld}
      %Equal.sym(Maybe<&2, T.Term>, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), v), v, maybe_term_map_id(v)) : {T.Def{n, x, ks, Ty, _, u, fr, b, at, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), m)} == T.Def{n, x, ks, Ty, v, u, fr, b, at, m} : T.Tld}
      %Equal.sym(Maybe<&2, T.Term>, Maybe.map(&2, T.Term, T.Term, z => S.Term.map_names(Tr.Tree.none{}, z), m), m, maybe_term_map_id(m)) : {T.Def{n, x, ks, Ty, v, u, fr, b, at, _} == T.Def{n, x, ks, Ty, v, u, fr, b, at, m} : T.Tld}
      {==}

def maybe_tld_map_id_clear(m: Maybe<&2, T.Tld>) -> {Maybe.map(&2, T.Tld, T.Tld, t => S.Tld.clear_place(S.Tld.map_names(Tr.Tree.none{}, t)), m) == Maybe.map(&2, T.Tld, T.Tld, t => S.Tld.clear_place(t), m) : Maybe<&2, T.Tld>}:
  match m:
    case None{}:
      {==}
    case Some{+t}:
      Equal.cong(T.Tld, Maybe<&2, T.Tld>, z => Some{S.Tld.clear_place(z)}, S.Tld.map_names(Tr.Tree.none{}, t), t, tld_map_id(t))

def own_map_id(c: T.Own) -> {S.Own.map_names(Tr.Tree.none{}, c) == c : T.Own}:
  match c:
    case T.Own{_, _}:
      {==}

def maybe_own_map_id(m: Maybe<&2, T.Own>) -> {Maybe.map(&2, T.Own, T.Own, c => S.Own.map_names(Tr.Tree.none{}, c), m) == m : Maybe<&2, T.Own>}:
  match m:
    case None{}:
      {==}
    case Some{+c}:
      Equal.cong(T.Own, Maybe<&2, T.Own>, z => Some{z}, S.Own.map_names(Tr.Tree.none{}, c), c, own_map_id(c))

def maybe_u32_map_id(m: Maybe<&2, U32>) -> {Maybe.map(&2, U32, U32, i => S.Rename.at(Tr.Tree.none{}, i), m) == m : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def maybe_hooks_map_id(m: Maybe<&2, L.Hooks>) -> {Maybe.map(&2, L.Hooks, L.Hooks, h => S.Hooks.map_names(Tr.Tree.none{}, h), m) == m : Maybe<&2, L.Hooks>}:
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
      S.Res.OkEquiv{Tr.Tree.none{}, Tr.Tree.none{}, +x => {==}, +y => {==}, +x => {==},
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
    ask.first(L.Files.indexed(bs), roots, L.Files.scans(L.Files.indexed(bs)), {==}))

def S.an_edit_is_good(k, g, path, bs):
  match k:
    case L.Kept{L.Files{+fi, +al, +fx}, None{}, _}:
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
      Mw.unit.then({L.Asked.r(L.Ask.with(L.Files.scans(f), None{}, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(L.Files.scans(f), None{}, f, roots))),
        g, ask.none(L.Files.scans(f), f, roots, {==}))
    case L.Kept{+f, Some{+ss}, me}:
      (+hscans, hm) = g
      ask.some(me, f, ss, roots, hscans, hm)

def S.kept_asks_as_fresh(k, roots, g):
  +k = k
  wrap_asked(L.Asked.r(L.Front.ask(k, roots)), L.Fresh(L.Kept.f(k), roots), S.Kept.Good(L.Asked.k(L.Front.ask(k, roots))),
    kept_asks_exactly(k, roots, g))
