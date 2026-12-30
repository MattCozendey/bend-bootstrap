import Base
import ../../Shared/proofs/kit.bend as K
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Names/proof.bend as Np
import ../Text/impl.bend as X
import ../Parse/state.bend as S
import ../Parse/impl.bend as P
import ./index.bend as I
import ./reach.bend as R
import ./impl.bend as L

# Two walks of an index
# =====================
#
# Two walks of the index of the files go the same way when the same files have a text and each file has the same
# imports in both: after an edit, the second keeps the steps of the first, with Mp.at on each scan. The first walk has
# the texts A and the indexes X, and the second the texts B and the indexes Y.

def Txs() -> Data:
  Nm.Trie<X.Pack>

def Fxs() -> Data:
  Nm.Trie<L.Fix>

# what the second walk does to a scan of the first: the file path has the items xs
type Mp is Data:
  Mp.with{path: X.Bytes, xs: List<&2, I.Item>}

# the texts al with the indexes fx, before and after the file path gets the bytes bs, with the index x
type Cf is Data:
  Cf.edit{al: Nm.Trie<X.Pack>, fx: Nm.Trie<L.Fix>, path: X.Bytes, bs: X.Bytes, x: L.Fix}

def Cf.A(c: Cf) -> Txs():
  match c:
    case Cf.edit{al, _, _, _, _}:
      al

def Cf.X(c: Cf) -> Fxs():
  match c:
    case Cf.edit{_, fx, _, _, _}:
      fx

def Cf.B(c: Cf) -> Txs():
  match c:
    case Cf.edit{al, _, +path, +bs, _}:
      Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)

def Cf.Y(c: Cf) -> Fxs():
  match c:
    case Cf.edit{_, fx, +path, _, x}:
      Nm.Trie.set(L.Fix, path, Some{x}, fx)

def Cf.m(c: Cf) -> Mp:
  match c:
    case Cf.edit{_, _, path, _, x}:
      Mp.with{path, L.Fix.xs(x)}

# what a pair of walks needs: an edit keeps the steps only of a file that has a text and keeps its imports
def Cf.had(c: Cf) -> Data:
  match c:
    case Cf.edit{al, _, path, _, _}:
      {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)) == True{} : Bool}

def Cf.same(c: Cf) -> Data:
  match c:
    case Cf.edit{_, fx, path, _, x}:
      {L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x) == True{} : Bool}

def Mp.at(m: Mp, s: R.Scan) -> R.Scan:
  match m s:
    case Mp.with{path, xs} R.Scan{+p, ns, al, ys, end}:
      R.Scan{p, ns, al, L.Items.pick(Sd.Name.is_eq(p, path), xs, ys), end}

def Ms(+m: Mp, ss: List<&2, L.Step>) -> List<&2, L.Step>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{L.Step.file{s}, r}:
      Con{L.Step.file{Mp.at(m, s)}, Ms(m, r)}
    case Con{L.Step.host{}, r}:
      Con{L.Step.host{}, Ms(m, r)}
    case Con{L.Step.hosted{}, r}:
      Con{L.Step.hosted{}, Ms(m, r)}

# a state of the first walk
def Ld.U(+c: Cf, l: L.Load) -> L.Load:
  match l:
    case L.Load{w, seen, _, top, hooks, L.Ix.collect{ss, _}}:
      L.Load{w, seen, Cf.A(c), top, hooks, L.Ix.collect{ss, Cf.X(c)}}
    case L.Load{w, seen, _, top, hooks, L.Ix.none{}}:
      L.Load{w, seen, Cf.A(c), top, hooks, L.Ix.collect{Nil{}, Cf.X(c)}}

# the state of the second walk for it
def Ld.T(+c: Cf, l: L.Load) -> L.Load:
  match l:
    case L.Load{w, seen, _, top, hooks, L.Ix.collect{ss, _}}:
      L.Load{w, seen, Cf.B(c), top, hooks, L.Ix.collect{Ms(Cf.m(c), ss), Cf.Y(c)}}
    case L.Load{w, seen, _, top, hooks, L.Ix.none{}}:
      L.Load{w, seen, Cf.B(c), top, hooks, L.Ix.collect{Nil{}, Cf.Y(c)}}

def Rs.U(+c: Cf, r: L.Res) -> L.Res:
  match r:
    case L.Res.ok{l}:
      L.Res.ok{Ld.U(c, l)}
    case L.Res.bad{p, at, why}:
      L.Res.bad{p, at, why}

def Rs.T(+c: Cf, r: L.Res) -> L.Res:
  match r:
    case L.Res.ok{l}:
      L.Res.ok{Ld.T(c, l)}
    case L.Res.bad{p, at, why}:
      L.Res.bad{p, at, why}

def Ld.one(+c: Cf, w: S.World, seen: Nm.Trie<Bool>, top: L.Segs(), hooks: Maybe<&2, L.Hooks>, ss: List<&2, L.Step>) -> L.Load:
  L.Load{w, seen, Cf.A(c), top, hooks, L.Ix.collect{ss, Cf.X(c)}}

def Ld.two(+c: Cf, w: S.World, seen: Nm.Trie<Bool>, top: L.Segs(), hooks: Maybe<&2, L.Hooks>, ss: List<&2, L.Step>) -> L.Load:
  L.Load{w, seen, Cf.B(c), top, hooks, L.Ix.collect{Ms(Cf.m(c), ss), Cf.Y(c)}}

# r1 is a result of the first walk, and r2 the result of the second walk for it
def Sim(-c: Cf, -r1: L.Res, -r2: L.Res) -> Type:
  {Rs.U(c, r1) == r1 : L.Res} & {Rs.T(c, r1) == r2 : L.Res}

# the scans of a file, from the bodies b1 (first walk) and b2 (second walk)
def Brel(-m: Mp, -path: X.Bytes, -ns: X.Bytes, -b1: L.Body, -b2: L.Body) -> Type:
  @+al: List<&2, S.Alias> -> {Mp.at(m, R.Scan{path, ns, al, L.Body.items(b1), 4294967295}) == R.Scan{path, ns, al, L.Body.items(b2), 4294967295} : R.Scan}

# the job j of the first walk, whose body is b in the second
def Jrel(-c: Cf, j: L.Job, -b: L.Body) -> Type:
  match j:
    case L.Job.head{path, ns, _, _, cb}:
      Brel(Cf.m(c), path, ns, cb, b)
    case L.Job.import{path, ns, _, _, cb, _, _, _, _}:
      Brel(Cf.m(c), path, ns, cb, b)
    case L.Job.open{path, _, _, t}:
      {t == Nm.Trie.get(X.Pack, path, Cf.A(c)) : Maybe<&2, X.Pack>}
    case L.Job.file{_, _}:
      Unit
    case L.Job.host{_, _}:
      Unit
    case L.Job.hosts{_}:
      Unit

def Jmap(+c: Cf, j: L.Job, b: L.Body) -> L.Job:
  match j:
    case L.Job.open{+path, ns, sv, _}:
      L.Job.open{path, ns, sv, Nm.Trie.get(X.Pack, path, Cf.B(c))}
    case L.Job.head{path, ns, ims, al, _}:
      L.Job.head{path, ns, ims, al, b}
    case L.Job.import{path, ns, ims, al, _, at, a, ks, ok}:
      L.Job.import{path, ns, ims, al, b, at, a, ks, ok}
    case j:
      j

def Jbody(j: L.Job) -> L.Body:
  match j:
    case L.Job.head{_, _, _, _, c}:
      c
    case L.Job.import{_, _, _, _, c, _, _, _, _}:
      c
    case _:
      L.Body.ix{Nil{}}

def Jr(-c: Cf, -j1: L.Job, -j2: L.Job) -> Type:
  {Jmap(c, j1, Jbody(j2)) == j2 : L.Job} & Jrel(c, j1, Jbody(j2))

# the file path has the index f1 and the text t1 in the first walk, and f2 and t2 in the second
def Trel(-c: Cf, -path: X.Bytes, -ns: X.Bytes, -f1: Maybe<&2, L.Fix>, -f2: Maybe<&2, L.Fix>, t1: Maybe<&2, X.Pack>, t2: Maybe<&2, X.Pack>) -> Type:
  match t1 t2:
    case None{} None{}:
      Unit
    case Some{a} Some{a2}:
      Jr(c, L.Job.of.fix(f1, path, ns, a), L.Job.of.fix(f2, path, ns, a2))
    case _ _:
      Empty

# both walks with the fuel n, from a state of its parts
def Ihc(-c: Cf, -n: Nat) -> Type:
  @+w: S.World -> @+seen: Nm.Trie<Bool> -> @+top: L.Segs() -> @+hooks: Maybe<&2, L.Hooks> -> @+ss: List<&2, L.Step> ->
    @+j: L.Job -> @+b: L.Body -> @h: Jrel(c, j, b) ->
    Sim(c, L.Load.go(n, j, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(n, Jmap(c, j, b), Ld.two(c, w, seen, top, hooks, ss)))

# both walks with the fuel n, from any state
def ih.any(+c: Cf, -n: Nat, ih: Ihc(c, n), +j: L.Job, +b: L.Body, h: Jrel(c, j, b), l: L.Load)
  -> Sim(c, L.Load.go(n, j, Ld.U(c, l)), L.Load.go(n, Jmap(c, j, b), Ld.T(c, l))):
  match l:
    case L.Load{+w, +seen, _, +top, +hooks, L.Ix.collect{+ss, _}}:
      ih(w, seen, top, hooks, ss, j, b, h)
    case L.Load{+w, +seen, _, +top, +hooks, L.Ix.none{}}:
      ih(w, seen, top, hooks, Nil{}, j, b, h)

# the step of the results
def then.go(+c: Cf, r: L.Res, -k1: L.Load -> L.Res, -k2: L.Load -> L.Res, kk: @+l: L.Load -> Sim(c, k1(Ld.U(c, l)), k2(Ld.T(c, l))))
  -> Sim(c, L.Res.then(Rs.U(c, r), k1), L.Res.then(Rs.T(c, r), k2)):
  match r:
    case L.Res.ok{+l}:
      kk(l)
    case L.Res.bad{_, _, _}:
      ({==}, {==})

def then.sim(+c: Cf, +r1: L.Res, -r2: L.Res, -k1: L.Load -> L.Res, -k2: L.Load -> L.Res, s: Sim(c, r1, r2), kk: @+l: L.Load -> Sim(c, k1(Ld.U(c, l)), k2(Ld.T(c, l))))
  -> Sim(c, L.Res.then(r1, k1), L.Res.then(r2, k2)):
  (e1, e2) = s
  %e2 : Sim(c, L.Res.then(r1, k1), L.Res.then(_, k2))
  %e1 : Sim(c, L.Res.then(_, k1), L.Res.then(Rs.T(c, r1), k2))
  then.go(c, r1, k1, k2, kk)

def if.sim(-c: Cf, b: Bool, -n1: Unit -> L.Res, -n2: Unit -> L.Res, -y1: Unit -> L.Res, -y2: Unit -> L.Res, sn: Sim(c, n1(Unit{}), n2(Unit{})), sy: Sim(c, y1(Unit{}), y2(Unit{})))
  -> Sim(c, L.Res.if(b, n1, y1), L.Res.if(b, n2, y2)):
  match b:
    case True{}:
      sy
    case False{}:
      sn

# the job of the host files needs only whether the host file has a text
def host.irr(n: Nat, s: Maybe<&2, Bool>, t: Maybe<&2, X.Pack>, u: Maybe<&2, X.Pack>, e: {Maybe.is_some(&2, X.Pack, t) == Maybe.is_some(&2, X.Pack, u) : Bool}, -l: L.Load)
  -> {L.Load.go(n, L.Job.host{s, t}, l) == L.Load.go(n, L.Job.host{s, u}, l) : L.Res}:
  match n s t u:
    case 0n _ _ _:
      {==}
    case 1n+_ None{} None{} None{}:
      {==}
    case 1n+_ None{} Some{_} Some{_}:
      {==}
    case 1n+_ None{} None{} Some{_}:
      K.ff({L.Load.go(n, L.Job.host{s, t}, l) == L.Load.go(n, L.Job.host{s, u}, l) : L.Res}, e)
    case 1n+_ None{} Some{_} None{}:
      K.ff({L.Load.go(n, L.Job.host{s, t}, l) == L.Load.go(n, L.Job.host{s, u}, l) : L.Res}, Equal.sym(Bool, True{}, False{}, e))
    case 1n+_ Some{_} _ _:
      {==}

# What a pair of walks has
# ------------------------

def Has(-c: Cf) -> Type:
  @+k: X.Bytes -> {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))) == Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.B(c))) : Bool}

def Fits(+c: Cf, +k: X.Bytes, -ns: X.Bytes) -> Type:
  Trel(c, k, ns, Nm.Trie.get(L.Fix, k, Cf.X(c)), Nm.Trie.get(L.Fix, k, Cf.Y(c)), Nm.Trie.get(X.Pack, k, Cf.A(c)), Nm.Trie.get(X.Pack, k, Cf.B(c)))

# The jobs of a file
# ------------------

def jr.ne(-al: Txs(), -fx: Fxs(), -bs: X.Bytes, +x: L.Fix, +k: X.Bytes, +ns: X.Bytes, +path: X.Bytes, +e: {Sd.Name.is_eq(k, path) == False{} : Bool}, h: L.Head)
  -> Jr(Cf.edit{al, fx, path, bs, x}, L.Job.of.head(k, ns, h), L.Job.of.head(k, ns, h)):
  match h:
    case L.Head{_, +cc, _}:
      ({==}, +al => (%Equal.sym(Bool, Sd.Name.is_eq(k, path), False{}, e) : {R.Scan{k, ns, al, L.Items.pick(_, L.Fix.xs(x), L.Cur.items(cc)), 4294967295} == R.Scan{k, ns, al, L.Cur.items(cc), 4294967295} : R.Scan}; {==}))

def jr.ne.fix(-al: Txs(), -fx: Fxs(), -bs: X.Bytes, +x: L.Fix, +k: X.Bytes, +ns: X.Bytes, +path: X.Bytes, +e: {Sd.Name.is_eq(k, path) == False{} : Bool}, y: L.Fix, -a: X.Pack, -a2: X.Pack)
  -> Jr(Cf.edit{al, fx, path, bs, x}, L.Job.of.fix(Some{y}, k, ns, a), L.Job.of.fix(Some{y}, k, ns, a2)):
  match y:
    case L.Fix{_, +ys}:
      ({==}, +al => (%Equal.sym(Bool, Sd.Name.is_eq(k, path), False{}, e) : {R.Scan{k, ns, al, L.Items.pick(_, L.Fix.xs(x), ys), 4294967295} == R.Scan{k, ns, al, ys, 4294967295} : R.Scan}; {==}))

# The edit
# --------

def u32.eq(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      %Np.word.eq(32n, x, y, h) : {U32{x} == U32{_} : U32}
      {==}

def imp.eq(+i: L.Import, +j: L.Import, +h: {L.Import.is_eq(i, j) == True{} : Bool}) -> {i == j : L.Import}:
  match i j:
    case L.Import.base{} L.Import.base{}:
      {==}
    case L.Import.bad{} L.Import.bad{}:
      {==}
    case L.Import.file{+k, +a} L.Import.file{+k2, +a2}:
      %Np.name.eq(k, k2, K.and.l(Sd.Name.is_eq(k, k2), Sd.Name.is_eq(a, a2), h)) : {L.Import.file{k, a} == L.Import.file{_, a2} : L.Import}
      %Np.name.eq(a, a2, K.and.r(Sd.Name.is_eq(k, k2), Sd.Name.is_eq(a, a2), h)) : {L.Import.file{k, a} == L.Import.file{k, _} : L.Import}
      {==}
    case L.Import.base{} L.Import.bad{}:
      K.ff({i == j : L.Import}, h)
    case L.Import.base{} L.Import.file{_, _}:
      K.ff({i == j : L.Import}, h)
    case L.Import.bad{} L.Import.base{}:
      K.ff({i == j : L.Import}, h)
    case L.Import.bad{} L.Import.file{_, _}:
      K.ff({i == j : L.Import}, h)
    case L.Import.file{_, _} L.Import.base{}:
      K.ff({i == j : L.Import}, h)
    case L.Import.file{_, _} L.Import.bad{}:
      K.ff({i == j : L.Import}, h)

def at.l(x: Bool, -f: Unit -> Bool, +e: {X.Bool.and_then(x, f) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      e

def at.r(x: Bool, -f: Unit -> Bool, +e: {X.Bool.and_then(x, f) == True{} : Bool}) -> {f(Unit{}) == True{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      K.ff({f(Unit{}) == True{} : Bool}, e)

def ims.eq(+a: List<&2, L.Item>, +b: List<&2, L.Item>, +e: {L.Ims.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, L.Item>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : List<&2, L.Item>}, e)
    case Con{_, _} Nil{}:
      K.ff({a == b : List<&2, L.Item>}, e)
    case Con{L.Item{+i, +at}, +r} Con{L.Item{+j, +bt}, +q}:
      +ab = at.l(Bool.and(U32.is_eq(at, bt), L.Import.is_eq(i, j)), u => L.Ims.is_eq(r, q), e)
      %u32.eq(at, bt, K.and.l(U32.is_eq(at, bt), L.Import.is_eq(i, j), ab)) : {Con{L.Item{i, at}, r} == Con{L.Item{j, _}, q} : List<&2, L.Item>}
      %imp.eq(i, j, K.and.r(U32.is_eq(at, bt), L.Import.is_eq(i, j), ab)) : {Con{L.Item{i, at}, r} == Con{L.Item{_, at}, q} : List<&2, L.Item>}
      %ims.eq(r, q, at.r(Bool.and(U32.is_eq(at, bt), L.Import.is_eq(i, j)), u => L.Ims.is_eq(r, q), e)) : {Con{L.Item{i, at}, r} == Con{L.Item{i, at}, _} : List<&2, L.Item>}
      {==}

def has.edit(b: Bool, +k: X.Bytes, +path: X.Bytes, +al: Txs(), +bs: X.Bytes, +had: {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)) == True{} : Bool}, +e: {Sd.Name.is_eq(k, path) == b : Bool})
  -> {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, al)) == Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al))) : Bool}:
  match b:
    case True{}:
      %Equal.sym(X.Bytes, k, path, Np.name.eq(k, path, e)) : {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, _, al)) == Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, _, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al))) : Bool}
      %Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, path, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)), Some{X.Pack.of(bs)}, Np.get.same(X.Pack, path, Some{X.Pack.of(bs)}, al)) : {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)) == Maybe.is_some(&2, X.Pack, _) : Bool}
      had
    case False{}:
      %Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, k, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)), Nm.Trie.get(X.Pack, k, al), Np.get.other(X.Pack, k, path, Some{X.Pack.of(bs)}, al, e)) : {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, al)) == Maybe.is_some(&2, X.Pack, _) : Bool}
      {==}

def fits.ne(-al: Txs(), -fx: Fxs(), -bs: X.Bytes, +x: L.Fix, f: Maybe<&2, L.Fix>, t: Maybe<&2, X.Pack>, +k: X.Bytes, +ns: X.Bytes, +path: X.Bytes, +e: {Sd.Name.is_eq(k, path) == False{} : Bool})
  -> Trel(Cf.edit{al, fx, path, bs, x}, k, ns, f, f, t, t):
  match f t:
    case _ None{}:
      Unit{}
    case None{} Some{+a}:
      jr.ne(al, fx, bs, x, k, ns, path, e, L.Head.read(1000000000n, L.HeadJob.line{}, X.Cur.first(X.Pack.bytes(a, Nil{})), X.Cur.first(X.Pack.bytes(a, Nil{})), 4294967295))
    case Some{+y} Some{+a}:
      jr.ne.fix(al, fx, bs, x, k, ns, path, e, y, a, a)

def fits.here(-al: Txs(), -fx: Fxs(), -bs: X.Bytes, f: Maybe<&2, L.Fix>, t: Maybe<&2, X.Pack>, x: L.Fix, +had: {Maybe.is_some(&2, X.Pack, t) == True{} : Bool}, +same: {L.Fix.same(f, x) == True{} : Bool}, +path: X.Bytes, +ns: X.Bytes)
  -> Trel(Cf.edit{al, fx, path, bs, x}, path, ns, f, Some{x}, t, Some{X.Pack.of(bs)}):
  match f t x:
    case None{} _ _:
      K.ff(Trel(Cf.edit{al, fx, path, bs, x}, path, ns, f, Some{x}, t, Some{X.Pack.of(bs)}), same)
    case Some{_} None{} _:
      K.ff(Trel(Cf.edit{al, fx, path, bs, x}, path, ns, f, Some{x}, t, Some{X.Pack.of(bs)}), had)
    case Some{L.Fix{+ims0, +xs0}} Some{_} L.Fix{+ims1, +xs1}:
      ((%ims.eq(ims0, ims1, same) : {L.Job.head{path, ns, ims0, Nil{}, L.Body.ix{xs1}} == L.Job.head{path, ns, _, Nil{}, L.Body.ix{xs1}} : L.Job}; {==}),
        +al => (%Equal.sym(Bool, Sd.Name.is_eq(path, path), True{}, Np.name.refl(path)) : {R.Scan{path, ns, al, L.Items.pick(_, xs1, xs0), 4294967295} == R.Scan{path, ns, al, xs1, 4294967295} : R.Scan}; {==}))

def fits.edit(b: Bool, +k: X.Bytes, +ns: X.Bytes, +path: X.Bytes, +al: Txs(), +fx: Fxs(), +bs: X.Bytes, +x: L.Fix,
  +had: {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, al)) == True{} : Bool}, +same: {L.Fix.same(Nm.Trie.get(L.Fix, path, fx), x) == True{} : Bool}, +e: {Sd.Name.is_eq(k, path) == b : Bool})
  -> Trel(Cf.edit{al, fx, path, bs, x}, k, ns, Nm.Trie.get(L.Fix, k, fx), Nm.Trie.get(L.Fix, k, Nm.Trie.set(L.Fix, path, Some{x}, fx)), Nm.Trie.get(X.Pack, k, al), Nm.Trie.get(X.Pack, k, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al))):
  match b:
    case True{}:
      %Equal.sym(X.Bytes, k, path, Np.name.eq(k, path, e)) :
        Trel(Cf.edit{al, fx, path, bs, x}, _, ns, Nm.Trie.get(L.Fix, _, fx), Nm.Trie.get(L.Fix, _, Nm.Trie.set(L.Fix, path, Some{x}, fx)), Nm.Trie.get(X.Pack, _, al), Nm.Trie.get(X.Pack, _, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)))
      %Equal.sym(Maybe<&2, L.Fix>, Nm.Trie.get(L.Fix, path, Nm.Trie.set(L.Fix, path, Some{x}, fx)), Some{x}, Np.get.same(L.Fix, path, Some{x}, fx)) :
        Trel(Cf.edit{al, fx, path, bs, x}, path, ns, Nm.Trie.get(L.Fix, path, fx), _, Nm.Trie.get(X.Pack, path, al), Nm.Trie.get(X.Pack, path, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)))
      %Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, path, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)), Some{X.Pack.of(bs)}, Np.get.same(X.Pack, path, Some{X.Pack.of(bs)}, al)) :
        Trel(Cf.edit{al, fx, path, bs, x}, path, ns, Nm.Trie.get(L.Fix, path, fx), Some{x}, Nm.Trie.get(X.Pack, path, al), _)
      fits.here(al, fx, bs, Nm.Trie.get(L.Fix, path, fx), Nm.Trie.get(X.Pack, path, al), x, had, same, path, ns)
    case False{}:
      %Equal.sym(Maybe<&2, L.Fix>, Nm.Trie.get(L.Fix, k, Nm.Trie.set(L.Fix, path, Some{x}, fx)), Nm.Trie.get(L.Fix, k, fx), Np.get.other(L.Fix, k, path, Some{x}, fx, e)) :
        Trel(Cf.edit{al, fx, path, bs, x}, k, ns, Nm.Trie.get(L.Fix, k, fx), _, Nm.Trie.get(X.Pack, k, al), Nm.Trie.get(X.Pack, k, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)))
      %Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, k, Nm.Trie.set(X.Pack, path, Some{X.Pack.of(bs)}, al)), Nm.Trie.get(X.Pack, k, al), Np.get.other(X.Pack, k, path, Some{X.Pack.of(bs)}, al, e)) :
        Trel(Cf.edit{al, fx, path, bs, x}, k, ns, Nm.Trie.get(L.Fix, k, fx), Nm.Trie.get(L.Fix, k, fx), Nm.Trie.get(X.Pack, k, al), _)
      fits.ne(al, fx, bs, x, Nm.Trie.get(L.Fix, k, fx), Nm.Trie.get(X.Pack, k, al), k, ns, path, e)

# what each pair of walks has
def has(+c: Cf, +had: Cf.had(c), +k: X.Bytes) -> {Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))) == Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.B(c))) : Bool}:
  match c:
    case Cf.edit{+al, _, +path, +bs, _}:
      has.edit(Sd.Name.is_eq(k, path), k, path, al, bs, had, {==})

def fits(+c: Cf, +had: Cf.had(c), +same: Cf.same(c), +k: X.Bytes, +ns: X.Bytes) -> Fits(c, k, ns):
  match c:
    case Cf.edit{+al, +fx, +path, +bs, +x}:
      fits.edit(Sd.Name.is_eq(k, path), k, ns, path, al, fx, bs, x, had, same, {==})

# The walks
# ---------

def open.at(+c: Cf, -q: Nat, +path: X.Bytes, +ns: X.Bytes, sv: Maybe<&2, Bool>, t1: Maybe<&2, X.Pack>, t2: Maybe<&2, X.Pack>,
  tr: Trel(c, path, ns, Nm.Trie.get(L.Fix, path, Cf.X(c)), Nm.Trie.get(L.Fix, path, Cf.Y(c)), t1, t2),
  +w: S.World, +seen: Nm.Trie<Bool>, +top: L.Segs(), +hooks: Maybe<&2, L.Hooks>, +ss: List<&2, L.Step>, ih: Ihc(c, q))
  -> Sim(c, L.Load.go(1n+q, L.Job.open{path, ns, sv, t1}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(1n+q, L.Job.open{path, ns, sv, t2}, Ld.two(c, w, seen, top, hooks, ss))):
  match sv t1 t2:
    case Some{True{}} _ _:
      ({==}, {==})
    case Some{False{}} _ _:
      ({==}, {==})
    case None{} None{} None{}:
      ({==}, {==})
    case None{} None{} Some{_}:
      Empty.absurd(Sim(c, L.Load.go(1n+q, L.Job.open{path, ns, sv, t1}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(1n+q, L.Job.open{path, ns, sv, t2}, Ld.two(c, w, seen, top, hooks, ss))), tr)
    case None{} Some{_} None{}:
      Empty.absurd(Sim(c, L.Load.go(1n+q, L.Job.open{path, ns, sv, t1}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(1n+q, L.Job.open{path, ns, sv, t2}, Ld.two(c, w, seen, top, hooks, ss))), tr)
    case None{} Some{+a} Some{+a2}:
      (e, hh) = tr
      %e : Sim(c, L.Load.go(q, L.Job.of.fix(Nm.Trie.get(L.Fix, path, Cf.X(c)), path, ns, a), Ld.one(c, w, Nm.Trie.set(Bool, path, Some{False{}}, seen), top, hooks, ss)),
        L.Load.go(q, _, Ld.two(c, w, Nm.Trie.set(Bool, path, Some{False{}}, seen), top, hooks, ss)))
      ih(w, Nm.Trie.set(Bool, path, Some{False{}}, seen), top, hooks, ss, L.Job.of.fix(Nm.Trie.get(L.Fix, path, Cf.X(c)), path, ns, a),
        Jbody(L.Job.of.fix(Nm.Trie.get(L.Fix, path, Cf.Y(c)), path, ns, a2)), hh)

def hosted.k(+c: Cf, +w: S.World, +seen: Nm.Trie<Bool>, +top: L.Segs(), +hooks: Maybe<&2, L.Hooks>, +ss: List<&2, L.Step>, l: L.Load)
  -> Sim(c, L.Res.ok{L.Load.hosted(Ld.one(c, w, seen, top, hooks, ss), Ld.U(c, l))}, L.Res.ok{L.Load.hosted(Ld.two(c, w, seen, top, hooks, ss), Ld.T(c, l))}):
  match l:
    case L.Load{_, _, _, _, _, L.Ix.collect{_, _}}:
      ({==}, {==})
    case L.Load{_, _, _, _, _, L.Ix.none{}}:
      ({==}, {==})

def host.at(+c: Cf, +p: Nat, s: Maybe<&2, Bool>, t: Maybe<&2, X.Pack>, +w: S.World, +seen: Nm.Trie<Bool>, +top: L.Segs(), +hooks: Maybe<&2, L.Hooks>, +ss: List<&2, L.Step>, ih: Ihc(c, p))
  -> Sim(c, L.Load.go(1n+p, L.Job.host{s, t}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(1n+p, L.Job.host{s, t}, Ld.two(c, w, seen, top, hooks, ss))):
  match s t:
    case None{} Some{_}:
      then.sim(c, L.Load.go(p, L.Job.hosts{L.Path.hosts}, L.Load.hosting(Ld.one(c, w, seen, top, hooks, ss))), L.Load.go(p, L.Job.hosts{L.Path.hosts}, L.Load.hosting(Ld.two(c, w, seen, top, hooks, ss))),
        mm => L.Res.ok{L.Load.hosted(Ld.one(c, w, seen, top, hooks, ss), mm)}, mm => L.Res.ok{L.Load.hosted(Ld.two(c, w, seen, top, hooks, ss), mm)},
        ih(L.World.over(w, True{}), seen, Nil{}, hooks, Con{L.Step.host{}, ss}, L.Job.hosts{L.Path.hosts}, L.Body.ix{Nil{}}, Unit{}),
        +l => hosted.k(c, w, seen, top, hooks, ss, l))
    case None{} None{}:
      ({==}, {==})
    case Some{_} _:
      ({==}, {==})

def base.at(+c: Cf, +had: Cf.had(c), +p: Nat, +path: X.Bytes, +ns: X.Bytes, +ims: List<&2, L.Item>, +al: List<&2, S.Alias>, +cb: L.Body, +b: L.Body, h: Brel(Cf.m(c), path, ns, cb, b),
  ih1: Ihc(c, p), ih2: Ihc(c, p), +w: S.World, +seen: Nm.Trie<Bool>, +top: L.Segs(), +hooks: Maybe<&2, L.Hooks>, +ss: List<&2, L.Step>)
  -> Sim(c, L.Res.then(L.Load.go(p, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c))}, Ld.one(c, w, seen, top, hooks, ss)), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, cb}, m2)),
    L.Res.then(L.Load.go(p, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.B(c))}, Ld.two(c, w, seen, top, hooks, ss)), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, b}, m2))):
  %host.irr(p, Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c)), Nm.Trie.get(X.Pack, L.Path.host, Cf.B(c)), has(c, had, L.Path.host), Ld.two(c, w, seen, top, hooks, ss)) :
    Sim(c, L.Res.then(L.Load.go(p, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c))}, Ld.one(c, w, seen, top, hooks, ss)), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, cb}, m2)),
      L.Res.then(_, m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, b}, m2)))
  then.sim(c, L.Load.go(p, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c))}, Ld.one(c, w, seen, top, hooks, ss)),
    L.Load.go(p, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c))}, Ld.two(c, w, seen, top, hooks, ss)),
    m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, cb}, m2), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, b}, m2),
    ih1(w, seen, top, hooks, ss, L.Job.host{Nm.Trie.get(Bool, L.Path.host, seen), Nm.Trie.get(X.Pack, L.Path.host, Cf.A(c))}, L.Body.ix{Nil{}}, Unit{}),
    +l => ih.any(c, p, ih2, L.Job.head{path, ns, ims, al, cb}, b, h, l))

def base.k(+c: Cf, +had: Cf.had(c), +p: Nat, +path: X.Bytes, +ns: X.Bytes, +ims: List<&2, L.Item>, +al: List<&2, S.Alias>, +cb: L.Body, +b: L.Body, h: Brel(Cf.m(c), path, ns, cb, b),
  ih1: Ihc(c, p), ih2: Ihc(c, p), l: L.Load)
  -> Sim(c, L.Res.then(L.Load.go(p, L.Job.host{L.Load.seen(Ld.U(c, l), L.Path.host), L.Load.text(Ld.U(c, l), L.Path.host)}, Ld.U(c, l)), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, cb}, m2)),
    L.Res.then(L.Load.go(p, L.Job.host{L.Load.seen(Ld.T(c, l), L.Path.host), L.Load.text(Ld.T(c, l), L.Path.host)}, Ld.T(c, l)), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, b}, m2))):
  match l:
    case L.Load{+w, +seen, _, +top, +hooks, L.Ix.collect{+ss, _}}:
      base.at(c, had, p, path, ns, ims, al, cb, b, h, ih1, ih2, w, seen, top, hooks, ss)
    case L.Load{+w, +seen, _, +top, +hooks, L.Ix.none{}}:
      base.at(c, had, p, path, ns, ims, al, cb, b, h, ih1, ih2, w, seen, top, hooks, Nil{})

def go.at(+c: Cf, +had: Cf.had(c), +same: Cf.same(c), +n: Nat, +j: L.Job, +b: L.Body, h: Jrel(c, j, b),
  +w: S.World, +seen: Nm.Trie<Bool>, +top: L.Segs(), +hooks: Maybe<&2, L.Hooks>, +ss: List<&2, L.Step>)
  -> Sim(c, L.Load.go(n, j, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(n, Jmap(c, j, b), Ld.two(c, w, seen, top, hooks, ss))):
  match n j:
    case 0n _:
      ({==}, {==})
    case 1n+p L.Job.open{+path, +ns, +sv, +t}:
      %Equal.sym(Maybe<&2, X.Pack>, t, Nm.Trie.get(X.Pack, path, Cf.A(c)), h) :
        Sim(c, L.Load.go(1n+p, L.Job.open{path, ns, sv, _}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(1n+p, L.Job.open{path, ns, sv, Nm.Trie.get(X.Pack, path, Cf.B(c))}, Ld.two(c, w, seen, top, hooks, ss)))
      open.at(c, p, path, ns, sv, Nm.Trie.get(X.Pack, path, Cf.A(c)), Nm.Trie.get(X.Pack, path, Cf.B(c)), fits(c, had, same, path, ns),
        w, seen, top, hooks, ss, (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)))
    case 1n+p L.Job.file{+path, +ns}:
      go.at(c, had, same, p, L.Job.open{path, ns, Nm.Trie.get(Bool, path, seen), Nm.Trie.get(X.Pack, path, Cf.A(c))}, L.Body.ix{Nil{}}, {==}, w, seen, top, hooks, ss)
    case 1n+p L.Job.host{s, t}:
      host.at(c, p, s, t, w, seen, top, hooks, ss, (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)))
    case 1n+_ L.Job.hosts{Nil{}}:
      ({==}, {==})
    case 1n+p L.Job.hosts{Con{+k, +ks}}:
      %has(c, had, k) : Sim(c, L.Res.then(L.Res.if(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))), u => L.Res.ok{Ld.one(c, w, seen, top, hooks, ss)}, u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.one(c, w, seen, top, hooks, ss))), mm => L.Load.go(p, L.Job.hosts{ks}, mm)),
        L.Res.then(L.Res.if(_, u => L.Res.ok{Ld.two(c, w, seen, top, hooks, ss)}, u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.two(c, w, seen, top, hooks, ss))), mm => L.Load.go(p, L.Job.hosts{ks}, mm)))
      then.sim(c, L.Res.if(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))), u => L.Res.ok{Ld.one(c, w, seen, top, hooks, ss)}, u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.one(c, w, seen, top, hooks, ss))),
        L.Res.if(Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))), u => L.Res.ok{Ld.two(c, w, seen, top, hooks, ss)}, u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.two(c, w, seen, top, hooks, ss))),
        mm => L.Load.go(p, L.Job.hosts{ks}, mm), mm => L.Load.go(p, L.Job.hosts{ks}, mm),
        if.sim(c, Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, k, Cf.A(c))), u => L.Res.ok{Ld.one(c, w, seen, top, hooks, ss)}, u => L.Res.ok{Ld.two(c, w, seen, top, hooks, ss)}, u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.one(c, w, seen, top, hooks, ss)), u => L.Load.go(p, L.Job.file{k, Nil{}}, Ld.two(c, w, seen, top, hooks, ss)),
          ({==}, {==}), go.at(c, had, same, p, L.Job.file{k, Nil{}}, L.Body.ix{Nil{}}, Unit{}, w, seen, top, hooks, ss)),
        +l => ih.any(c, p, (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)), L.Job.hosts{ks}, L.Body.ix{Nil{}}, Unit{}, l))
    case 1n+_ L.Job.head{+path, +ns, Nil{}, +al, +cb}:
      ({==}, (%h(al) : {L.Res.ok{L.Load{w, Nm.Trie.set(Bool, path, Some{True{}}, seen), Cf.B(c), top, hooks, L.Ix.collect{Con{L.Step.file{Mp.at(Cf.m(c), R.Scan{path, ns, al, L.Body.items(cb), 4294967295})}, Ms(Cf.m(c), ss)}, Cf.Y(c)}}} ==
        L.Res.ok{L.Load{w, Nm.Trie.set(Bool, path, Some{True{}}, seen), Cf.B(c), top, hooks, L.Ix.collect{Con{L.Step.file{_}, Ms(Cf.m(c), ss)}, Cf.Y(c)}}} : L.Res}; {==}))
    case 1n+_ L.Job.head{_, _, Con{L.Item{L.Import.bad{}, _}, _}, _, _}:
      ({==}, {==})
    case 1n+p L.Job.head{+path, +ns, Con{L.Item{L.Import.base{}, _}, +ims}, +al, +cb}:
      then.sim(c, L.Load.go(p, L.Job.file{X.Bytes.of("Base"), Nil{}}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(p, L.Job.file{X.Bytes.of("Base"), Nil{}}, Ld.two(c, w, seen, top, hooks, ss)),
        +mm => L.Res.then(L.Load.go(p, L.Job.host{L.Load.seen(mm, L.Path.host), L.Load.text(mm, L.Path.host)}, mm), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, cb}, m2)), +mm => L.Res.then(L.Load.go(p, L.Job.host{L.Load.seen(mm, L.Path.host), L.Load.text(mm, L.Path.host)}, mm), m2 => L.Load.go(p, L.Job.head{path, ns, ims, al, b}, m2)),
        go.at(c, had, same, p, L.Job.file{X.Bytes.of("Base"), Nil{}}, L.Body.ix{Nil{}}, Unit{}, w, seen, top, hooks, ss),
        +l => base.k(c, had, p, path, ns, ims, al, cb, b, h, (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)), (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)), l))
    case 1n+p L.Job.head{+path, +ns, Con{L.Item{L.Import.file{+k, +a}, +at}, +ims}, +al, +cb}:
      go.at(c, had, same, p, L.Job.import{path, ns, ims, al, cb, at, a, L.Segs.resolve(L.Segs.start(L.Path.parts(L.Bytes.stem(k))), L.Path.dir(path)), Bool.and(P.Bytes.ends(k, ".bend"), Bool.and(L.Alias.fresh(al, a), L.Segs.is_path(L.Segs.start(L.Path.parts(L.Bytes.stem(k))))))}, b, h, w, seen, top, hooks, ss)
    case 1n+_ L.Job.import{_, _, _, _, _, _, _, _, False{}}:
      ({==}, {==})
    case 1n+p L.Job.import{+path, +ns, +ims, +al, +cb, +at, +a, +to, True{}}:
      if.sim(c, L.Segs.is_ok(L.Segs.relative(top, to), True{}), u => L.Res.bad{path, at, X.Bytes.of("a path of plain names from the folder of the program")}, u => L.Res.bad{path, at, X.Bytes.of("a path of plain names from the folder of the program")},
        u => L.Res.then(L.Load.go(p, L.Job.file{X.Bytes.cat(L.Path.join(to), X.Bytes.of(".bend")), L.Path.join(L.Segs.relative(top, to))}, Ld.one(c, w, seen, top, hooks, ss)), mm => L.Load.go(p, L.Job.head{path, ns, ims, Con{S.Alias{a, L.Path.join(L.Segs.relative(top, to))}, al}, cb}, mm)),
        u => L.Res.then(L.Load.go(p, L.Job.file{X.Bytes.cat(L.Path.join(to), X.Bytes.of(".bend")), L.Path.join(L.Segs.relative(top, to))}, Ld.two(c, w, seen, top, hooks, ss)), mm => L.Load.go(p, L.Job.head{path, ns, ims, Con{S.Alias{a, L.Path.join(L.Segs.relative(top, to))}, al}, b}, mm)),
        ({==}, {==}),
        then.sim(c, L.Load.go(p, L.Job.file{X.Bytes.cat(L.Path.join(to), X.Bytes.of(".bend")), L.Path.join(L.Segs.relative(top, to))}, Ld.one(c, w, seen, top, hooks, ss)), L.Load.go(p, L.Job.file{X.Bytes.cat(L.Path.join(to), X.Bytes.of(".bend")), L.Path.join(L.Segs.relative(top, to))}, Ld.two(c, w, seen, top, hooks, ss)), mm => L.Load.go(p, L.Job.head{path, ns, ims, Con{S.Alias{a, L.Path.join(L.Segs.relative(top, to))}, al}, cb}, mm), mm => L.Load.go(p, L.Job.head{path, ns, ims, Con{S.Alias{a, L.Path.join(L.Segs.relative(top, to))}, al}, b}, mm),
          go.at(c, had, same, p, L.Job.file{X.Bytes.cat(L.Path.join(to), X.Bytes.of(".bend")), L.Path.join(L.Segs.relative(top, to))}, L.Body.ix{Nil{}}, Unit{}, w, seen, top, hooks, ss),
          +l => ih.any(c, p, (+w2 => +s2 => +t2 => +k2 => +ss2 => +j2 => +b2 => h2 => go.at(c, had, same, p, j2, b2, h2, w2, s2, t2, k2, ss2)), L.Job.head{path, ns, ims, Con{S.Alias{a, L.Path.join(L.Segs.relative(top, to))}, al}, cb}, b, h, l)))
