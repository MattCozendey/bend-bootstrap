import Base
import ../Text/impl.bend as X
import ./impl.bend as L
import ./spec.bend as S
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Names/proof.bend as Np
import ./index.bend as I
import ./reach.bend as R
import ./walk.bend as W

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

def edit.same(+fi: X.Bytes, +al: W.Txs(), +fx: W.Fxs(), +path: X.Bytes, +bs: X.Bytes, +x: L.Fix, +ss: List<&2, L.Step>, g: {L.Files.scans(L.Files{fi, al, fx}) == Some{ss} : Scans()},
  b: Bool, +h: {Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)) == b : Bool}) ->
  S.Kept.Good(L.Kept{L.Files.set(L.Files{fi, al, fx}, path, bs, x), L.Steps.edit(Some{ss}, b, path, x)}):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +had = Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al))
      edit.fin(fi, al, fx, path, bs, x, ss, g, Np.and.l(had, L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x), h), Np.and.r(had, L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x), h))

def edit.go(+f: L.Files, +ss: List<&2, L.Step>, +path: X.Bytes, +bs: X.Bytes, g: {L.Files.scans(f) == Some{ss} : Scans()}) ->
  S.Kept.Good(L.Kept.change(f, Some{ss}, path, bs)):
  match f:
    case L.Files{+fi, +al, +fx}:
      +x = L.Fix.of(bs)
      edit.same(fi, al, fx, path, bs, x, ss, g, Bool.and(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)), L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x)), {==})

def roots.eq(+a: List<&2, X.Bytes>, +b: List<&2, X.Bytes>, +e: {L.Roots.same(a, b) == True{} : Bool}) -> {a == b : List<&2, X.Bytes>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      Np.ft({a == b : List<&2, X.Bytes>}, e)
    case Con{_, _} Nil{}:
      Np.ft({a == b : List<&2, X.Bytes>}, e)
    case Con{+x, +xs} Con{+y, +ys}:
      %Np.name.eq(x, y, W.at.l(Sd.Name.is_eq(x, y), u => L.Roots.same(xs, ys), e)) : {Con{x, xs} == Con{_, ys} : List<&2, X.Bytes>}
      %roots.eq(xs, ys, W.at.r(Sd.Name.is_eq(x, y), u => L.Roots.same(xs, ys), e)) : {Con{x, xs} == Con{x, _} : List<&2, X.Bytes>}
      {==}

def ask.with(+f: L.Files, +roots: List<&2, X.Bytes>, m: Scans(), +e: {L.Files.scans(f) == m : Scans()})
  -> {L.Asked.r(L.Ask.with(m, f, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.with(m, f, roots))):
  match m:
    case Some{+ss}:
      +a = keep.same(f, roots, ss, L.Load.first(f, L.Ix.of(f)), e)
      (a, (e, a))
    case None{}:
      ({==}, Unit{})

def ask.again(+f: L.Files, +ss: List<&2, L.Step>, +prior: List<&2, X.Bytes>, +r: L.Res, +roots: List<&2, X.Bytes>, b: Bool,
  +g: {L.Files.scans(f) == Some{ss} : Scans()}, +h: {r == L.Fresh(f, prior) : L.Res}, +e: {L.Roots.same(prior, roots) == b : Bool}) ->
  {L.Asked.r(L.Ask.again(b, f, ss, prior, r, roots)) == L.Fresh(f, roots) : L.Res} & S.Kept.Good(L.Asked.k(L.Ask.again(b, f, ss, prior, r, roots))):
  match b:
    case True{}:
      ((%roots.eq(prior, roots, e) : {r == L.Fresh(f, _) : L.Res}; h), (g, h))
    case False{}:
      ask.with(f, roots, Some{ss}, g)

# Laws
# ----

def S.an_edit_is_good(k, g, path, bs):
  match k:
    case L.Kept{_, None{}}:
      Unit{}
    case L.Kept{+f, Some{+ss}}:
      edit.go(f, ss, path, bs, g)
    case L.Kept.last{+f, +ss, _, _}:
      (e, _) = g
      edit.go(f, ss, path, bs, e)

def S.kept_asks_as_fresh(k, roots, g):
  match k:
    case L.Kept{+f, Some{+ss}}:
      ask.with(f, roots, Some{ss}, g)
    case L.Kept{+f, None{}}:
      ask.with(f, roots, L.Files.scans(f), {==})
    case L.Kept.last{+f, +ss, +prior, +r}:
      (+e, +h) = g
      ask.again(f, ss, prior, r, roots, L.Roots.same(prior, roots), e, h, {==})

def S.a_first_ask_is_fresh(bs, roots):
  +f = L.Files.indexed(bs)
  Pair.fst({L.Asked.r(L.Front.ask(L.Kept.first(bs), roots)) == L.Fresh(f, roots) : L.Res}, S.Kept.Good(L.Asked.k(L.Front.ask(L.Kept.first(bs), roots))), S.kept_asks_as_fresh(L.Kept.first(bs), roots, Unit{}))
