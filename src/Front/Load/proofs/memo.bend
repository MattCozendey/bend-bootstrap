import Base
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Compiler/Names/impl.bend as Nm
import ../../Text/impl.bend as X
import ../../Term/impl.bend as T
import ../index.bend as I
import ../reach.bend as R
import ./tab.bend as Tb
import ./fill.bend as F
import ./files.bend as Fi

# A reach with a memo is the reach without one
# ============================================
#
# What a walk does at an item is given by the file that has the item (Fi.Found): the texts that it has met are those of the
# files of a list of items (Texts), and the edges that it keeps are the ones that the memo had and those of a list of items
# (Edges). So when each edge list of the memo is the one that a walk finds, the walk reaches what the plain walk (Seen)
# reaches, which knows no tables; and when one is not, the walk says which (Bad).

def Us() -> Data:
  List<&2, U32>

def Txt() -> Data:
  Nm.Trie<X.Pack>

# The memo of files
# -----------------

def Know(fs: Fi.Scans()) -> R.Known:
  R.Known.files(fs, 0, R.Known{Nm.Trie.empty{}, T.Tip{}, 0, True{}})

def Tab(fs: Fi.Scans()) -> T.Tab<R.Scan>:
  R.Files.tab(fs, 0, T.Tip{})

def Dec(fs: Fi.Scans()) -> R.Decls():
  Fi.Decls.files(fs, 0, Nm.Trie.empty{})

def Ok(fs: Fi.Scans()) -> Bool:
  Fi.Ok(fs, 0, 0)

def At(fs: Fi.Scans(), +i: U32) -> Fi.May():
  Fi.Found(fs, 0, i)

def Visit(m: Fi.May(), +i: U32, w: R.Walk, +d: R.Decls(), +all: Txt()) -> R.Walk:
  match m w:
    case None{} w:
      w
    case Some{Fi.Spot{+n, R.Scan{+path, +ns, +al, +xs, +end}}} w:
      R.Walk.visit(i, Some{R.Ref{0, 0, 0, n}}, Some{R.Scan{path, ns, al, xs, end}}, w, d, all)

def visit.some(m: Tb.M(R.Scan), +i: U32, +f: U32, +at: U32, +next: U32, +n: U32, w: R.Walk, +d: R.Decls(), +all: Txt())
  -> {R.Walk.visit(i, Some{R.Ref{f, at, next, n}}, m, w, d, all) == Visit(Fi.Spot.of(n, m), i, w, d, all) : R.Walk}:
  match m w:
    case None{} R.Walk{_, _, _, _}:
      {==}
    case Some{R.Scan{_, _, _, _, _}} R.Walk{_, _, _, _}:
      {==}

def visit.ref(r: Tb.M(R.Ref), +i: U32, +t: T.Tab<R.Scan>, w: R.Walk, +d: R.Decls(), +all: Txt())
  -> {R.Walk.visit(i, r, R.Ref.file(r, t), w, d, all) == Visit(Fi.Look(Fi.Near(r), t), i, w, d, all) : R.Walk}:
  match r w:
    case None{} R.Walk{_, _, _, _}:
      {==}
    case Some{R.Ref{+f, +at, +next, +n}} w:
      visit.some(T.Tab.get(R.Scan, t, f), i, f, at, next, n, w, d, all)

def else.none(m: Fi.May()) -> {Fi.Else(m, None{}) == m : Fi.May()}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def know.is(+fs: Fi.Scans()) -> {Know(fs) == R.Known{Dec(fs), Fi.Fill.Rows(fs), F.Up(Fi.Total(fs), 0), Ok(fs)} : R.Known}:
  Fi.files.is(fs, 0, Nm.Trie.empty{}, T.Tip{}, 0, True{})

def visit.is(+fs: Fi.Scans(), +all: Txt(), +i: U32, +w: R.Walk, +h: K.Yes(Ok(fs)))
  -> {R.Walk.visit(i, R.Known.ref(Know(fs), i), R.Ref.file(R.Known.ref(Know(fs), i), Tab(fs)), w, R.Known.decls(Know(fs)), all) == Visit(At(fs, i), i, w, Dec(fs), all) : R.Walk}:
  -t5 = F.Fill(R.Scan, Fi.Somes(fs), 0, T.Tip{})
  -t4 = Fi.Near(T.Tab.get(R.Ref, Fi.Fill.Rows(fs), i))
  +t2 = R.Known.decls(Know(fs))
  +t1 = R.Known.ref(Know(fs), i)
  -t3 = R.Walk.visit(i, t1, R.Ref.file(t1, Tab(fs)), w, t2, all)
  %{(%Equal.sym(R.Known, Know(fs), R.Known{Dec(fs), Fi.Fill.Rows(fs), F.Up(Fi.Total(fs), 0), Ok(fs)}, know.is(fs)) : {Fi.Look(Fi.Near(R.Known.ref(_, i)), Tab(fs)) == At(fs, i) : Fi.May()}; %Equal.sym(T.Tab<R.Scan>, Tab(fs), t5, Fi.tab.is(fs, 0, T.Tip{})) : {Fi.Look(t4, _) == At(fs, i) : Fi.May()}; %else.none(At(fs, i)) : {Fi.Look(t4, t5) == _ : Fi.May()}; Fi.look.is(fs, 0, 0, T.Tip{}, T.Tip{}, i, h, {==})) : {Fi.Look(Fi.Near(t1), Tab(fs)) == At(fs, i) : Fi.May()}} : {t3 == Visit(_, i, w, Dec(fs), all) : R.Walk}
  %{(%know.is(fs) : {t2 == R.Known.decls(_) : R.Decls()}; {==}) : {t2 == Dec(fs) : R.Decls()}} : {t3 == Visit(Fi.Look(Fi.Near(t1), Tab(fs)), i, w, _, all) : R.Walk}
  visit.ref(t1, i, Tab(fs), w, t2, all)

# The texts
# ---------

def Bytes(path: X.Bytes, all: Txt()) -> X.Bytes:
  X.Pack.bytes(Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, all), X.Pack.end{}), Nil{})

def Cuts(xs: Fi.Items(), +at: U32, +bs: X.Bytes) -> List<&2, Tb.M(X.Bytes)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{+a, _}, +r}:
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      Con{Some{List.take(&2, Word(8n), from, U32.to_nat(n))}, Cuts(r, U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)))}

def cuts.is(xs: Fi.Items(), +i: U32, +at: U32, +bs: X.Bytes, +t: T.Tab<X.Bytes>) -> {R.Slices(xs, i, at, bs, t) == F.Fill(X.Bytes, Cuts(xs, at, bs), i, t) : T.Tab<X.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+a, _}, +r}:
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +from = List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at)))
      cuts.is(r, U32.add(i, 1), U32.add(a, n), List.drop(&2, Word(8n), from, U32.to_nat(n)), T.Tab.put(X.Bytes, t, i, List.take(&2, Word(8n), from, U32.to_nat(n))))

def cuts.len(xs: Fi.Items(), +at: U32, +bs: X.Bytes) -> {F.Len(X.Bytes, Cuts(xs, at, bs)) == Fi.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+a, _}, +r}:
      +n = U32.sub(R.Items.next(r, 4294967295), a)
      +q = List.drop(&2, Word(8n), List.drop(&2, Word(8n), bs, U32.to_nat(U32.sub(a, at))), U32.to_nat(n))
      %cuts.len(r, U32.add(a, n), q) : {1n+F.Len(X.Bytes, Cuts(r, U32.add(a, n), q)) == 1n+_ : Nat}
      {==}

def Lay(m: Fi.May(), all: Txt(), t: T.Tab<X.Bytes>) -> T.Tab<X.Bytes>:
  match m:
    case None{}:
      t
    case Some{Fi.Spot{n, R.Scan{path, _, _, xs, _}}}:
      F.Fill(X.Bytes, Cuts(xs, 0, Bytes(path, all)), n, t)

# the text of the item i
def Text(m: Fi.May(), all: Txt(), +i: U32) -> Tb.M(X.Bytes):
  match m:
    case None{}:
      None{}
    case Some{Fi.Spot{n, R.Scan{path, _, _, xs, _}}}:
      F.See(X.Bytes, Cuts(xs, 0, Bytes(path, all)), n, i, None{})

# the texts after the visits of the items h
def Texts(h: Us(), +fs: Fi.Scans(), +all: Txt()) -> T.Tab<X.Bytes>:
  match h:
    case Nil{}:
      T.Tip{}
    case Con{+i, r}:
      Lay(At(fs, i), all, Texts(r, fs, all))

def First(a: Tb.M(X.Bytes), b: Tb.M(X.Bytes)) -> Tb.M(X.Bytes):
  match a:
    case None{}:
      b
    case Some{x}:
      Some{x}

def first.same(m: Tb.M(X.Bytes)) -> {First(m, m) == m : Tb.M(X.Bytes)}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

# the items of a file have its texts, over any that were there
def lay.in(+n: U32, +path: X.Bytes, +xs: Fi.Items(), +all: Txt(), +t: T.Tab<X.Bytes>, +k: U32, +h: K.Yes(F.At(Fi.len(xs), n, k)))
  -> {T.Tab.get(X.Bytes, F.Fill(X.Bytes, Cuts(xs, 0, Bytes(path, all)), n, t), k) == F.See(X.Bytes, Cuts(xs, 0, Bytes(path, all)), n, k, None{}) : Tb.M(X.Bytes)}:
  +c = Cuts(xs, 0, Bytes(path, all))
  %F.see.in(X.Bytes, c, n, k, T.Tab.get(X.Bytes, t, k), None{}, (%Equal.sym(Nat, F.Len(X.Bytes, c), Fi.len(xs), cuts.len(xs, 0, Bytes(path, all))) : K.Yes(F.At(_, n, k)); h)) : {T.Tab.get(X.Bytes, F.Fill(X.Bytes, c, n, t), k) == _ : Tb.M(X.Bytes)}
  F.get.fill(X.Bytes, c, n, t, k)

def texts.lay(m: Fi.May(), +fs: Fi.Scans(), +all: Txt(), +ok: K.Yes(Ok(fs)), +i: U32, +t: T.Tab<X.Bytes>, +k: U32, +e: {At(fs, i) == m : Fi.May()},
  ih: {First(T.Tab.get(X.Bytes, t, k), Text(At(fs, k), all, k)) == Text(At(fs, k), all, k) : Tb.M(X.Bytes)})
  -> {First(T.Tab.get(X.Bytes, Lay(m, all, t), k), Text(At(fs, k), all, k)) == Text(At(fs, k), all, k) : Tb.M(X.Bytes)}:
  match m:
    case None{}:
      ih
    case Some{Fi.Spot{+n, R.Scan{+path, +ns, +al, +xs, +end}}}:
      +t2 = Cuts(xs, 0, Bytes(path, all))
      -t1 = Text(At(fs, k), all, k)
      +s : R.Scan = R.Scan{path, ns, al, xs, end}
      +a = T.Tab.get(X.Bytes, F.Fill(X.Bytes, t2, n, t), k)
      By.bool.of(F.At(Fi.len(xs), n, k), _ => @z: {First(T.Tab.get(X.Bytes, t, k), t1) == t1 : Tb.M(X.Bytes)} -> {First(a, t1) == t1 : Tb.M(X.Bytes)},
        +h => _ =>
          (%Equal.sym(Fi.May(), At(fs, k), Some{Fi.Spot{n, s}}, Fi.found.same(fs, 0, i, k, n, s, Fi.ok.room(fs, 0, 0, ok), e, h)) : {First(a, Text(_, all, k)) == Text(_, all, k) : Tb.M(X.Bytes)};
            %lay.in(n, path, xs, all, t, k, h) : {First(a, _) == _ : Tb.M(X.Bytes)}; first.same(a)),
        h => z =>
          (%Equal.sym(Tb.M(X.Bytes), a, T.Tab.get(X.Bytes, t, k), F.get.out(X.Bytes, t2, n, t, k, (%Equal.sym(Nat, F.Len(X.Bytes, t2), Fi.len(xs), cuts.len(xs, 0, Bytes(path, all))) : K.No(F.At(_, n, k)); h))) : {First(_, t1) == t1 : Tb.M(X.Bytes)}; z))(ih)

# a text that is there is that of the item
def texts.get(h: Us(), +fs: Fi.Scans(), +all: Txt(), +ok: K.Yes(Ok(fs)), +k: U32)
  -> {First(T.Tab.get(X.Bytes, Texts(h, fs, all), k), Text(At(fs, k), all, k)) == Text(At(fs, k), all, k) : Tb.M(X.Bytes)}:
  match h:
    case Nil{}:
      {==}
    case Con{+i, +r}:
      texts.lay(At(fs, i), fs, all, ok, i, Texts(r, fs, all), k, {==}, texts.get(r, fs, all, ok, k))

# The edges
# ---------

def Out(s: R.Scan, +d: R.Decls(), tx: Tb.M(X.Bytes)) -> Us():
  match s:
    case R.Scan{_, +ns, +al, _, _}:
      R.Ids.all(R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, tx, Nil{}), Nil{}), ns, al, d, Nil{})

def Ed.of(m: Fi.May(), +d: R.Decls(), +all: Txt(), +i: U32) -> Us():
  match m:
    case None{}:
      Nil{}
    case Some{Fi.Spot{+n, +s}}:
      Out(s, d, Text(Some{Fi.Spot{n, s}}, all, i))

# the edges that a walk finds for the item i
def Ed(+fs: Fi.Scans(), +all: Txt(), +i: U32) -> Us():
  Ed.of(At(fs, i), Dec(fs), all, i)

def Put(t: T.Tab<Us()>, +i: U32, +es: Us()) -> T.Tab<Us()>:
  T.Tab.put(Us(), t, i, es)

def ed.at(m: Fi.May(), +d: R.Decls(), +all: Txt(), +i: U32) -> {R.Walk.edges(Visit(m, i, R.Walk{T.Tip{}, T.Tip{}, Nil{}, T.Tip{}}, d, all), i) == Ed.of(m, d, all, i) : Us()}:
  match m:
    case None{}:
      {==}
    case Some{Fi.Spot{+n, R.Scan{+path, +ns, +al, +xs, +end}}}:
      +s : R.Scan = R.Scan{path, ns, al, xs, end}
      +c = Cuts(xs, 0, Bytes(path, all))
      -t2 = Out(s, d, F.See(X.Bytes, c, n, i, None{}))
      +t = R.Slices(xs, n, 0, Bytes(path, all), T.Tip{})
      +t1 = Out(s, d, T.Tab.get(X.Bytes, t, i))
      %Equal.sym(Tb.M(Us()), T.Tab.get(Us(), Put(T.Tip{}, i, t1), i), Bool.pick(Tb.M(Us()), U32.is_eq(i, i), Some{t1}, None{}), Tb.get.set(Us(), T.Tip{}, i, i, Some{t1})) :
        {Maybe.default(&2, Us(), _, Nil{}) == t2 : Us()}
      %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Maybe.default(&2, Us(), Bool.pick(Tb.M(Us()), _, Some{t1}, None{}), Nil{}) == t2 : Us()}
      %Equal.sym(T.Tab<X.Bytes>, t, F.Fill(X.Bytes, c, n, T.Tip{}), cuts.is(xs, n, 0, Bytes(path, all), T.Tip{})) : {Out(s, d, T.Tab.get(X.Bytes, _, i)) == t2 : Us()}
      %F.get.fill(X.Bytes, c, n, T.Tip{}, i) : {Out(s, d, T.Tab.get(X.Bytes, F.Fill(X.Bytes, c, n, T.Tip{}), i)) == Out(s, d, _) : Us()}
      {==}

def ed.is(+fs: Fi.Scans(), +all: Txt(), +i: U32, +ok: K.Yes(Ok(fs))) -> {R.Edges.of(R.Memo.of(fs), all, i) == Ed(fs, all, i) : Us()}:
  +w : R.Walk = R.Walk{T.Tip{}, T.Tip{}, Nil{}, T.Tip{}}
  %ed.at(At(fs, i), Dec(fs), all, i) : {R.Edges.of(R.Memo.of(fs), all, i) == _ : Us()}
  %visit.is(fs, all, i, w, ok) : {R.Walk.edges(R.Walk.visit(i, R.Known.ref(Know(fs), i), R.Ref.file(R.Known.ref(Know(fs), i), Tab(fs)), w, R.Known.decls(Know(fs)), all), i) == R.Walk.edges(_, i) : Us()}
  {==}

def Us.is(a: Us(), b: Us()) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, q}:
      Bool.and(U32.is_eq(x, y), Us.is(r, q))
    case _ _:
      False{}

def us.same(a: Us()) -> K.Yes(Us.is(a, a)):
  match a:
    case Nil{}:
      {==}
    case Con{+x, r}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, Q.eq.same(x)) : K.Yes(Bool.and(_, Us.is(r, r)))
      us.same(r)

def us.eq(a: Us(), b: Us(), +h: K.Yes(Us.is(a, b))) -> {a == b : Us()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : Us()}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : Us()}, h)
    case Con{+x, +r} Con{+y, +q}:
      %Q.eq.of(x, y, K.and.l(U32.is_eq(x, y), Us.is(r, q), h)) : {Con{x, r} == Con{_, q} : Us()}
      Equal.cong(Us(), Us(), z => Con{x, z}, r, q, us.eq(r, q, K.and.r(U32.is_eq(x, y), Us.is(r, q), h)))

# whether kept edges are es
def Is(m: Tb.M(Us()), es: Us()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{e}:
      Us.is(e, es)

# the edges after the walk of the items g, over those of the memo
def Edges(g: Us(), +fs: Fi.Scans(), +all: Txt(), e0: T.Tab<Us()>) -> T.Tab<Us()>:
  match g:
    case Nil{}:
      e0
    case Con{+i, r}:
      Put(Edges(r, fs, all, e0), i, Ed(fs, all, i))

def edges.is(g: Us(), +fs: Fi.Scans(), +all: Txt(), +e0: T.Tab<Us()>, +k: U32, h: K.Yes(Is(T.Tab.get(Us(), e0, k), Ed(fs, all, k))))
  -> K.Yes(Is(T.Tab.get(Us(), Edges(g, fs, all, e0), k), Ed(fs, all, k))):
  match g:
    case Nil{}:
      h
    case Con{+i, +r}:
      +t2 = Edges(r, fs, all, e0)
      +t1 = Ed(fs, all, i)
      %Equal.sym(Tb.M(Us()), T.Tab.get(Us(), Put(t2, i, t1), k), Bool.pick(Tb.M(Us()), U32.is_eq(i, k), Some{t1}, T.Tab.get(Us(), t2, k)), Tb.get.set(Us(), t2, i, k, Some{t1})) :
        K.Yes(Is(_, Ed(fs, all, k)))
      By.bool.of(U32.is_eq(i, k), c => K.Yes(Is(Bool.pick(Tb.M(Us()), c, Some{t1}, T.Tab.get(Us(), t2, k)), Ed(fs, all, k))),
        q => (%Q.eq.of(i, k, q) : K.Yes(Us.is(t1, Ed(fs, all, _))); us.same(t1)),
        _ => edges.is(r, fs, all, e0, k, h))

# The walk
# --------

type Past is Data:
  Past{h: Us(), todo: Us(), g: Us()}

def Now(p: Past, seen: T.Tab<Bool>, +fs: Fi.Scans(), +all: Txt(), e0: T.Tab<Us()>) -> R.Walk:
  match p:
    case Past{h, todo, g}:
      R.Walk{seen, Texts(h, fs, all), todo, Edges(g, fs, all, e0)}

def Cat(a: Us(), b: Us()) -> Us():
  List.append(&2, U32, a, b)

def visit.end(+fs: Fi.Scans(), +all: Txt(), +i: U32, +seen: T.Tab<Bool>, +h: Us(), +todo: Us(), +g: Us(), +e0: T.Tab<Us()>, +n: U32, +s: R.Scan, +t: T.Tab<X.Bytes>, +e: {At(fs, i) == Some{Fi.Spot{n, s}} : Fi.May()},
  +et: {t == Texts(h, fs, all) : T.Tab<X.Bytes>}, +eg: {T.Tab.get(X.Bytes, t, i) == Text(Some{Fi.Spot{n, s}}, all, i) : Tb.M(X.Bytes)})
  -> {R.Walk{seen, t, Cat(Out(s, Dec(fs), T.Tab.get(X.Bytes, t, i)), todo), Put(Edges(g, fs, all, e0), i, Out(s, Dec(fs), T.Tab.get(X.Bytes, t, i)))} == Now(Past{h, Cat(Ed(fs, all, i), todo), Con{i, g}}, seen, fs, all, e0) : R.Walk}:
  -t3 = T.Tab.get(X.Bytes, t, i)
  -t2 = Edges(g, fs, all, e0)
  -t1: R.Walk = R.Walk{seen, t, Cat(Out(s, Dec(fs), t3), todo), Put(t2, i, Out(s, Dec(fs), t3))}
  %et : {t1 == R.Walk{seen, _, Cat(Ed(fs, all, i), todo), Put(t2, i, Ed(fs, all, i))} : R.Walk}
  %Equal.sym(Fi.May(), At(fs, i), Some{Fi.Spot{n, s}}, e) :
    {t1 == R.Walk{seen, t, Cat(Ed.of(_, Dec(fs), all, i), todo), Put(t2, i, Ed.of(_, Dec(fs), all, i))} : R.Walk}
  Equal.cong(Tb.M(X.Bytes), R.Walk, z => R.Walk{seen, t, Cat(Out(s, Dec(fs), z), todo), Put(t2, i, Out(s, Dec(fs), z))}, t3, Text(Some{Fi.Spot{n, s}}, all, i), eg)

def Went(w: R.Walk, +fs: Fi.Scans(), +all: Txt(), +seen: T.Tab<Bool>, +todo: Us(), +e0: T.Tab<Us()>) -> Data:
  Sigma<&2, &2, K.P2(Us(), Us()), +p => {w == Now(Past{K.p2.fst(Us(), Us(), p), todo, K.p2.snd(Us(), Us(), p)}, seen, fs, all, e0) : R.Walk}>

def visit.walk(m: Fi.May(), +fs: Fi.Scans(), +all: Txt(), +ok: K.Yes(Ok(fs)), +i: U32, +seen: T.Tab<Bool>, +h: Us(), +todo: Us(), +g: Us(), +e0: T.Tab<Us()>, +e: {At(fs, i) == m : Fi.May()})
  -> Went(Visit(m, i, Now(Past{h, todo, g}, seen, fs, all, e0), Dec(fs), all), fs, all, seen, Cat(Ed(fs, all, i), todo), e0):
  match m:
    case None{}:
      ((h, g), (%Equal.sym(Fi.May(), At(fs, i), None{}, e) : {Now(Past{h, todo, g}, seen, fs, all, e0) == Now(Past{h, Cat(Ed.of(_, Dec(fs), all, i), todo), g}, seen, fs, all, e0) : R.Walk}; {==}))
    case Some{Fi.Spot{+n, R.Scan{+path, +ns, +al, +xs, +end}}}:
      +s : R.Scan = R.Scan{path, ns, al, xs, end}
      +t0 = Texts(h, fs, all)
      +t3 = T.Tab.get(X.Bytes, t0, i)
      +t1 = F.Fill(X.Bytes, Cuts(xs, 0, Bytes(path, all)), n, t0)
      By.maybe.of(X.Bytes, t3, z => (-t2 = Out(s, Dec(fs), T.Tab.get(X.Bytes, R.Texts.of(z, i, n, xs, path, all, t0), i)); Went(R.Walk{seen, R.Texts.of(z, i, n, xs, path, all, t0), Cat(t2, todo),
          Put(Edges(g, fs, all, e0), i, t2)}, fs, all, seen, Cat(Ed(fs, all, i), todo), e0)),
        _ => ((Con{i, h}, Con{i, g}),
          (%Equal.sym(T.Tab<X.Bytes>, R.Slices(xs, n, 0, Bytes(path, all), t0), t1, cuts.is(xs, n, 0, Bytes(path, all), t0)) :
            {R.Walk{seen, _, Cat(Out(s, Dec(fs), T.Tab.get(X.Bytes, _, i)), todo), Put(Edges(g, fs, all, e0), i, Out(s, Dec(fs), T.Tab.get(X.Bytes, _, i)))} == Now(Past{Con{i, h}, Cat(Ed(fs, all, i), todo), Con{i, g}}, seen, fs, all, e0) : R.Walk};
            visit.end(fs, all, i, seen, Con{i, h}, todo, g, e0, n, s, t1, e,
              (%Equal.sym(Fi.May(), At(fs, i), Some{Fi.Spot{n, s}}, e) : {t1 == Lay(_, all, t0) : T.Tab<X.Bytes>}; {==}),
              lay.in(n, path, xs, all, t0, i, Fi.found.in(fs, 0, i, n, s, e))))),
        x => ex => ((h, Con{i, g}), visit.end(fs, all, i, seen, h, todo, g, e0, n, s, t0, e, {==},
          (%e : {t3 == Text(_, all, i) : Tb.M(X.Bytes)};
            (%texts.get(h, fs, all, ok, i) : {t3 == _ : Tb.M(X.Bytes)}; (%Equal.sym(Tb.M(X.Bytes), t3, Some{x}, ex) : {_ == First(_, Text(At(fs, i), all, i)) : Tb.M(X.Bytes)}; {==}))))))

# the items that the walk reaches
def Seen(n: Nat, +fs: Fi.Scans(), +all: Txt(), +seen: T.Tab<Bool>, todo: Us()) -> T.Tab<Bool>:
  match n todo:
    case 1n+p Con{+i, +r}:
      +met = Maybe.is_some(&2, Bool, T.Tab.get(Bool, seen, i))
      Seen(p, fs, all, Bool.pick(T.Tab<Bool>, met, seen, T.Tab.put(Bool, seen, i, True{})), Bool.pick(Us(), met, r, Cat(Ed(fs, all, i), r)))
    case _ _:
      seen

# an edge list of the memo is not the one that a walk finds
def Bad(+fs: Fi.Scans(), +all: Txt(), +e0: T.Tab<Us()>) -> Data:
  Sigma<&2, &2, U32, +i => K.No(Is(T.Tab.get(Us(), e0, i), Ed(fs, all, i)))>

def Go(+n: Nat, +w: R.Walk, +fs: Fi.Scans(), +all: Txt()) -> R.Walk:
  R.Walk.go(n, w, Know(fs), Tab(fs), all)

def End(+n: Nat, +w: R.Walk, +seen: T.Tab<Bool>, +todo: Us(), +fs: Fi.Scans(), +all: Txt(), +e0: T.Tab<Us()>) -> Type:
  Either<Bad(fs, all, e0), Sigma<&2, &2, Past, q => {Go(n, w, fs, all) == Now(q, Seen(n, fs, all, seen, todo), fs, all, e0) : R.Walk}>>

def went.then(+w: R.Walk, +n: Nat, +fs: Fi.Scans(), +all: Txt(), +seen: T.Tab<Bool>, +todo: Us(), +e0: T.Tab<Us()>, r: Went(w, fs, all, seen, todo, e0),
  next: @+h: Us() -> @+g: Us() -> End(n, Now(Past{h, todo, g}, seen, fs, all, e0), seen, todo, fs, all, e0)) -> End(n, w, seen, todo, fs, all, e0):
  ((+h, +g), e) = r
  %Equal.sym(R.Walk, w, Now(Past{h, todo, g}, seen, fs, all, e0), e) : End(n, _, seen, todo, fs, all, e0)
  next(h, g)

def sim(n: Nat, +fs: Fi.Scans(), +all: Txt(), +e0: T.Tab<Us()>, +ok: K.Yes(Ok(fs)), +seen: T.Tab<Bool>, +h: Us(), +todo: Us(), +g: Us())
  -> End(n, Now(Past{h, todo, g}, seen, fs, all, e0), seen, todo, fs, all, e0):
  match n todo:
    case 0n _:
      Inr{(Past{h, todo, g}, {==})}
    case 1n+_ Nil{}:
      Inr{(Past{h, todo, g}, {==})}
    case 1n++p Con{+i, +r}:
      +t3 = Ed(fs, all, i)
      +t2 = Cat(t3, r)
      +s1 = T.Tab.put(Bool, seen, i, True{})
      +t1 = Now(Past{h, r, g}, s1, fs, all, e0)
      By.bool(Maybe.is_some(&2, Bool, T.Tab.get(Bool, seen, i)),
        c => End(p, R.Walk.at(c, i, Now(Past{h, r, g}, seen, fs, all, e0), Know(fs), Tab(fs), all), Bool.pick(T.Tab<Bool>, c, seen, s1), Bool.pick(Us(), c, r, t2), fs, all, e0),
        sim(p, fs, all, e0, ok, seen, h, r, g),
        By.bool.of(Is(T.Tab.get(Us(), e0, i), t3), _ => End(p, R.Walk.step(T.Tab.get(Us(), Edges(g, fs, all, e0), i), i, t1, Know(fs), Tab(fs), all), s1, t2, fs, all, e0),
          t => By.maybe.of(Us(), T.Tab.get(Us(), Edges(g, fs, all, e0), i), z => End(p, R.Walk.step(z, i, t1, Know(fs), Tab(fs), all), s1, t2, fs, all, e0),
            _ =>
              (%Equal.sym(R.Walk, R.Walk.visit(i, R.Known.ref(Know(fs), i), R.Ref.file(R.Known.ref(Know(fs), i), Tab(fs)), t1, R.Known.decls(Know(fs)), all), Visit(At(fs, i), i, t1, Dec(fs), all),
                  visit.is(fs, all, i, t1, ok)) : End(p, _, s1, t2, fs, all, e0);
                went.then(Visit(At(fs, i), i, t1, Dec(fs), all), p, fs, all, s1, t2, e0, visit.walk(At(fs, i), fs, all, ok, i, s1, h, r, g, e0, {==}),
                  h1 => g1 => sim(p, fs, all, e0, ok, s1, h1, t2, g1))),
            +es => +e =>
              (%Equal.sym(Us(), es, t3, us.eq(es, t3, (%e : K.Yes(Is(_, t3)); edges.is(g, fs, all, e0, i, t)))) :
                  End(p, R.Walk{s1, Texts(h, fs, all), Cat(_, r), Edges(g, fs, all, e0)}, s1, t2, fs, all, e0);
                sim(p, fs, all, e0, ok, s1, h, t2, g))),
          f => Inl{(i, f)}))

# The reach
# ---------

# what the reach of the files fs keeps, by the plain walk
def Keep(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>) -> Nm.Trie<Us()>:
  R.Keep.of(fs, 0, Seen(1000000000n, fs, all, T.Tip{}, R.Ids.of(roots, R.Known.decls(Know(fs)), Nil{})), Nm.Trie.empty{})

def Reach(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>, +e0: T.Tab<Us()>) -> R.Reached:
  R.Reach.with(R.Memo{Know(fs), Tab(fs), fs, e0}, all, roots)

def Same(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>, +e0: T.Tab<Us()>) -> Type:
  Either<Bad(fs, all, e0), Sigma<&2, &2, Us(), g => {Reach(fs, all, roots, e0) == R.Reached{Keep(fs, all, roots), R.Memo{Know(fs), Tab(fs), fs, Edges(g, fs, all, e0)}} : R.Reached}>>

def reach.end(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>, +e0: T.Tab<Us()>,
  r: End(1000000000n, R.Walk{T.Tip{}, T.Tip{}, R.Ids.of(roots, R.Known.decls(Know(fs)), Nil{}), e0}, T.Tip{}, R.Ids.of(roots, R.Known.decls(Know(fs)), Nil{}), fs, all, e0)) -> Same(fs, all, roots, e0):
  match r:
    case Inl{b}:
      Inl{b}
    case Inr{(Past{+h, +todo, +g}, +e)}:
      +ids = R.Ids.of(roots, R.Known.decls(Know(fs)), Nil{})
      Inr{(g, (%e : {R.Reached.of(Go(1000000000n, R.Walk{T.Tip{}, T.Tip{}, ids, e0}, fs, all), Know(fs), Tab(fs), fs) == R.Reached.of(_, Know(fs), Tab(fs), fs) : R.Reached}; {==}))}

def reach.is(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>, +e0: T.Tab<Us()>, +ok: K.Yes(Ok(fs))) -> Same(fs, all, roots, e0):
  reach.end(fs, all, roots, e0, sim(1000000000n, fs, all, e0, ok, T.Tip{}, Nil{}, R.Ids.of(roots, R.Known.decls(Know(fs)), Nil{}), Nil{}))

# the reach with no memo
def keep.first(+fs: Fi.Scans(), +all: Txt(), +roots: List<&2, X.Bytes>, r: Same(fs, all, roots, T.Tip{})) -> {R.Reached.keep(R.Reach.with(R.Memo.of(fs), all, roots)) == Keep(fs, all, roots) : Nm.Trie<Us()>}:
  match r:
    case Inl{(_, b)}:
      K.ft({R.Reached.keep(R.Reach.with(R.Memo.of(fs), all, roots)) == Keep(fs, all, roots) : Nm.Trie<Us()>}, b)
    case Inr{(+g, +e)}:
      %e : {R.Reached.keep(Reach(fs, all, roots, T.Tip{})) == R.Reached.keep(_) : Nm.Trie<Us()>}
      {==}

def ok.is(+fs: Fi.Scans(), h: K.Yes(R.Memo.ok(R.Memo.of(fs)))) -> K.Yes(Ok(fs)):
  %know.is(fs) : K.Yes(R.Known.ok(_))
  h
