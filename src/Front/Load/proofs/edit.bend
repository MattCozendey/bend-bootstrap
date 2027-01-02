import Base
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../Text/impl.bend as X
import ../../Term/impl.bend as T
import ../../Parse/state.bend as Ps
import ../index.bend as I
import ../reach.bend as R
import ./tab.bend as Tb
import ./fill.bend as F
import ./files.bend as Fi
import ./memo.bend as M
import ../../../Shared/proofs/u32.bend as U322
import ../../../Shared/proofs/sums.bend as Sum

# An edit of the memo
# ===================
#
# The files of an edit are pre, the file, post, where no file of pre or post has the path (Cut). So each walk of the files
# is that of pre, of the file, and of post, and it is enough to know that the new items of the file are as many as the old
# ones and declare the same.

# The cut
# -------

def Count(fs: Fi.Scans(), +path: X.Bytes) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{s, r}:
      Sd.Nat.inc_if(Sd.Name.is_eq(R.Scan.path(s), path), Count(r, path))

def hits.is(fs: Fi.Scans(), +path: X.Bytes, +n: Nat) -> {R.Scans.hits(fs, path, n) == Nat.add(Count(fs, path), n) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+s, +r}:
      +t1 = Sd.Name.is_eq(R.Scan.path(s), path)
      %By.bool(t1, b => {Nat.add(Count(r, path), Sd.Nat.inc_if(b, n)) == Nat.add(Sd.Nat.inc_if(b, Count(r, path)), n) : Nat}, K.add.succ(Count(r, path), n), {==}) : {R.Scans.hits(r, path, Sd.Nat.inc_if(t1, n)) == _ : Nat}
      hits.is(r, path, Sd.Nat.inc_if(t1, n))

def Clean(fs: Fi.Scans(), +path: X.Bytes) -> Data:
  {Count(fs, path) == 0n : Nat}

def clean.head(+s: R.Scan, +r: Fi.Scans(), +path: X.Bytes, h: Clean(Con{s, r}, path)) -> K.No(Sd.Name.is_eq(R.Scan.path(s), path)):
  By.bool(Sd.Name.is_eq(R.Scan.path(s), path), b => @g: {Sd.Nat.inc_if(b, Count(r, path)) == 0n : Nat} -> K.No(b),
    g => K.zero.succ(K.No(True{}), Count(r, path), Equal.sym(Nat, 1n+Count(r, path), 0n, g)), _ => {==})(h)

def clean.tail(+s: R.Scan, +r: Fi.Scans(), +path: X.Bytes, h: Clean(Con{s, r}, path)) -> Clean(r, path):
  By.bool(Sd.Name.is_eq(R.Scan.path(s), path), b => @g: {Sd.Nat.inc_if(b, Count(r, path)) == 0n : Nat} -> Clean(r, path),
    g => K.zero.succ(Clean(r, path), Count(r, path), Equal.sym(Nat, 1n+Count(r, path), 0n, g)), g => g)(h)

def Join(pre: Fi.Scans(), +s: R.Scan, +post: Fi.Scans()) -> Fi.Scans():
  K.app(R.Scan, pre, Con{s, post})

type Cut<-fs: Fi.Scans(), -path: X.Bytes> is Data:
  Cut{pre: Fi.Scans(), s: R.Scan, post: Fi.Scans(), e: {Join(pre, s, post) == fs : Fi.Scans()}, p: {R.Scan.path(s) == path : X.Bytes}, a: Clean(pre, path), b: Clean(post, path)}

def cut.more(+s: R.Scan, +r: Fi.Scans(), +path: X.Bytes, +h: K.No(Sd.Name.is_eq(R.Scan.path(s), path)), c: Cut<r, path>) -> Cut<Con{s, r}, path>:
  match c:
    case Cut{+pre, +t, +post, +e, +p, +a, +b}:
      Cut{Con{s, pre}, t, post, (%e : {Con{s, Join(pre, t, post)} == Con{s, _} : Fi.Scans()}; {==}), p, (%Equal.sym(Bool, Sd.Name.is_eq(R.Scan.path(s), path), False{}, h) : {Sd.Nat.inc_if(_, Count(pre, path)) == 0n : Nat}; a), b}

def cut(fs: Fi.Scans(), +path: X.Bytes, h: {Count(fs, path) == 1n : Nat}) -> Cut<fs, path>:
  match fs:
    case Nil{}:
      K.zero.succ(Cut<Nil{}, path>, 0n, h)
    case Con{+s, +r}:
      By.bool.of(Sd.Name.is_eq(R.Scan.path(s), path), c => @g: {Sd.Nat.inc_if(c, Count(r, path)) == 1n : Nat} -> Cut<Con{s, r}, path>,
        e => g => Cut{Nil{}, s, r, {==}, Np.name.eq(R.Scan.path(s), path, e), {==}, K.succ.inj(Count(r, path), 0n, g)},
        e => g => cut.more(s, r, path, e, cut(r, path, g)))(h)

# The edit of a cut list
# ----------------------

def find.is(pre: Fi.Scans(), +path: X.Bytes, +s: R.Scan, +post: Fi.Scans(), +f: U32, +n: U32, +p: {R.Scan.path(s) == path : X.Bytes}, +a: Clean(pre, path))
  -> {R.Scans.find(Join(pre, s, post), path, f, n) == Some{R.Found{F.Up(List.length(&2, R.Scan, pre), f), F.Up(Fi.Total(pre), n), s}} : Maybe<&2, R.Found>}:
  match pre:
    case Nil{}:
      %p : {R.Scans.find(Con{s, post}, _, f, n) == Some{R.Found{f, n, s}} : Maybe<&2, R.Found>}
      %Equal.sym(Bool, Sd.Name.is_eq(R.Scan.path(s), R.Scan.path(s)), True{}, Np.name.refl(R.Scan.path(s))) : {R.Found.if(_, f, n, s, u => R.Scans.find(post, R.Scan.path(s), U32.add(f, 1), U32.add(n, R.Scan.count(s)))) == Some{R.Found{f, n, s}} : Maybe<&2, R.Found>}
      {==}
    case Con{R.Scan{+q, +ns, +al, +xs, +end}, +r}:
      -t3 = U32.from_nat(Fi.len(xs))
      -t1 = F.Up(List.length(&2, R.Scan, r), U32.add(f, 1))
      -t2: R.Found = R.Found{t1, F.Up(Nat.add(Fi.len(xs), Fi.Total(r)), n), s}
      +t : R.Scan = R.Scan{q, ns, al, xs, end}
      %Equal.sym(Bool, Sd.Name.is_eq(q, path), False{}, clean.head(t, r, path, a)) :
        {R.Found.if(_, f, n, t, u => R.Scans.find(Join(r, s, post), path, U32.add(f, 1), U32.add(n, R.Scan.count(t)))) == Some{t2} : Maybe<&2, R.Found>}
      %Equal.sym(U32, U32.add(n, t3), F.Up(Fi.len(xs), n), (%U322.back(n) : {U32.add(_, t3) == F.Up(Fi.len(xs), _) : U32}; %F.up.from(Fi.len(xs), U32.to_nat(n)) : {U32.add(U32.from_nat(U32.to_nat(n)), t3) == _ : U32}; Sum.add(U32.to_nat(n), Fi.len(xs)))) :
        {R.Scans.find(Join(r, s, post), path, U32.add(f, 1), _) == Some{t2} : Maybe<&2, R.Found>}
      %F.up.up(Fi.len(xs), Fi.Total(r), n) : {R.Scans.find(Join(r, s, post), path, U32.add(f, 1), F.Up(Fi.len(xs), n)) == Some{R.Found{t1, _, s}} : Maybe<&2, R.Found>}
      find.is(r, path, s, post, U32.add(f, 1), F.Up(Fi.len(xs), n), p, clean.tail(t, r, path, a))

def with.clean(fs: Fi.Scans(), +path: X.Bytes, +xs: Fi.Items(), +a: Clean(fs, path)) -> {R.Scans.with(fs, path, xs) == fs : Fi.Scans()}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+q, +ns, +al, +ys, +end}, +r}:
      +t : R.Scan = R.Scan{q, ns, al, ys, end}
      %Equal.sym(Bool, Sd.Name.is_eq(q, path), False{}, clean.head(t, r, path, a)) : {Con{R.Scan{q, ns, al, R.Items.pick(_, xs, ys), end}, R.Scans.with(r, path, xs)} == Con{t, r} : Fi.Scans()}
      %with.clean(r, path, xs, clean.tail(t, r, path, a)) : {Con{t, R.Scans.with(r, path, xs)} == Con{t, _} : Fi.Scans()}
      {==}

def with.is(pre: Fi.Scans(), +path: X.Bytes, +xs: Fi.Items(), +ns: X.Bytes, +al: List<&2, Ps.Alias>, +ys: Fi.Items(), +end: U32, +post: Fi.Scans(), +a: Clean(pre, path), +b: Clean(post, path))
  -> {R.Scans.with(Join(pre, R.Scan{path, ns, al, ys, end}, post), path, xs) == Join(pre, R.Scan{path, ns, al, xs, end}, post) : Fi.Scans()}:
  match pre:
    case Nil{}:
      %Equal.sym(Bool, Sd.Name.is_eq(path, path), True{}, Np.name.refl(path)) : {Con{R.Scan{path, ns, al, R.Items.pick(_, xs, ys), end}, R.Scans.with(post, path, xs)} == Con{R.Scan{path, ns, al, xs, end}, post} : Fi.Scans()}
      Equal.cong(Fi.Scans(), Fi.Scans(), z => Con{R.Scan{path, ns, al, xs, end}, z}, R.Scans.with(post, path, xs), post, with.clean(post, path, xs, b))
    case Con{R.Scan{+q, +ms, +bl, +zs, +fin}, +r}:
      -t1 = R.Scans.with(Join(r, R.Scan{path, ns, al, ys, end}, post), path, xs)
      +t : R.Scan = R.Scan{q, ms, bl, zs, fin}
      %Equal.sym(Bool, Sd.Name.is_eq(q, path), False{}, clean.head(t, r, path, a)) :
        {Con{R.Scan{q, ms, bl, R.Items.pick(_, xs, zs), fin}, t1} == Con{t, Join(r, R.Scan{path, ns, al, xs, end}, post)} : Fi.Scans()}
      %with.is(r, path, xs, ns, al, ys, end, post, clean.tail(t, r, path, a), b) : {Con{t, t1} == Con{t, _} : Fi.Scans()}
      {==}

# Items that declare the same
# ---------------------------

def decls.eq(a: List<&2, I.Decl>, b: List<&2, I.Decl>, +h: K.Yes(R.Decls.is_eq(a, b))) -> {a == b : List<&2, I.Decl>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : List<&2, I.Decl>}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : List<&2, I.Decl>}, h)
    case Con{I.Decl{+k, +c}, +r} Con{I.Decl{+j, +d}, +q}:
      +t1 = Sd.Name.is_eq(k, j)
      +g = K.and.l(Bool.and(t1, Bool.not(Bool.xor(c, d))), R.Decls.is_eq(r, q), h)
      %Np.name.eq(k, j, K.and.l(t1, Bool.not(Bool.xor(c, d)), g)) : {Con{I.Decl{k, c}, r} == Con{I.Decl{_, d}, q} : List<&2, I.Decl>}
      %K.same(c, d, K.and.r(t1, Bool.not(Bool.xor(c, d)), g)) : {Con{I.Decl{k, c}, r} == Con{I.Decl{k, _}, q} : List<&2, I.Decl>}
      %decls.eq(r, q, K.and.r(Bool.and(t1, Bool.not(Bool.xor(c, d))), R.Decls.is_eq(r, q), h)) : {Con{I.Decl{k, c}, r} == Con{I.Decl{k, c}, _} : List<&2, I.Decl>}
      {==}

def same.len(ys: Fi.Items(), xs: Fi.Items(), +h: K.Yes(R.Items.same(ys, xs))) -> {Fi.len(ys) == Fi.len(xs) : Nat}:
  match ys xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{I.Item{_, _}, _}:
      K.ff({0n == Fi.len(xs) : Nat}, h)
    case Con{I.Item{_, _}, _} Nil{}:
      K.ff({Fi.len(ys) == 0n : Nat}, h)
    case Con{I.Item{_, +ds}, +r} Con{I.Item{_, +es}, +q}:
      %same.len(r, q, K.and.r(R.Decls.is_eq(ds, es), R.Items.same(r, q), h)) : {1n+Fi.len(r) == 1n+_ : Nat}
      {==}

def same.decls(ys: Fi.Items(), xs: Fi.Items(), +h: K.Yes(R.Items.same(ys, xs)), +ns: X.Bytes, +al: List<&2, Ps.Alias>, +n: U32, +d: R.Decls())
  -> {Fi.Decls.of(ns, al, ys, n, d) == Fi.Decls.of(ns, al, xs, n, d) : R.Decls()}:
  match ys xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{I.Item{_, _}, _}:
      K.ff({d == Fi.Decls.of(ns, al, xs, n, d) : R.Decls()}, h)
    case Con{I.Item{_, _}, _} Nil{}:
      K.ff({Fi.Decls.of(ns, al, ys, n, d) == d : R.Decls()}, h)
    case Con{I.Item{_, +ds}, +r} Con{I.Item{_, +es}, +q}:
      %decls.eq(ds, es, K.and.l(R.Decls.is_eq(ds, es), R.Items.same(r, q), h)) : {Fi.Decls.of(ns, al, ys, n, d) == Fi.Decls.of(ns, al, q, U32.add(n, 1), R.Decls.all(R.Decl.list(_, ns, al), n, d)) : R.Decls()}
      same.decls(r, q, K.and.r(R.Decls.is_eq(ds, es), R.Items.same(r, q), h), ns, al, U32.add(n, 1), R.Decls.all(R.Decl.list(ds, ns, al), n, d))

# The tables of a cut list
# ------------------------

# the file path that an edit changes: its items were ys and are xs
type Fix is Data:
  Fix{path: X.Bytes, ns: X.Bytes, al: List<&2, Ps.Alias>, end: U32, ys: Fi.Items(), xs: Fi.Items()}

def Old(x: Fix) -> R.Scan:
  match x:
    case Fix{path, ns, al, end, ys, _}:
      R.Scan{path, ns, al, ys, end}

def New(x: Fix) -> R.Scan:
  match x:
    case Fix{path, ns, al, end, _, xs}:
      R.Scan{path, ns, al, xs, end}

def Like(x: Fix) -> Bool:
  match x:
    case Fix{_, _, _, _, ys, xs}:
      R.Items.same(ys, xs)

def Path(x: Fix) -> X.Bytes:
  match x:
    case Fix{path, _, _, _, _, _}:
      path

def decls.join(pre: Fi.Scans(), +x: Fix, +post: Fi.Scans(), +n: U32, +d: R.Decls(), +h: K.Yes(Like(x)))
  -> {Fi.Decls.files(Join(pre, Old(x), post), n, d) == Fi.Decls.files(Join(pre, New(x), post), n, d) : R.Decls()}:
  match pre x:
    case Nil{} Fix{_, +ns, +al, +end, +ys, +xs}:
      %same.len(ys, xs, h) : {Fi.Decls.files(post, F.Up(Fi.len(ys), n), Fi.Decls.of(ns, al, ys, n, d)) == Fi.Decls.files(post, F.Up(_, n), Fi.Decls.of(ns, al, xs, n, d)) : R.Decls()}
      Equal.cong(R.Decls(), R.Decls(), z => Fi.Decls.files(post, F.Up(Fi.len(ys), n), z), Fi.Decls.of(ns, al, ys, n, d), Fi.Decls.of(ns, al, xs, n, d), same.decls(ys, xs, h, ns, al, n, d))
    case Con{R.Scan{_, +ns, +al, +zs, _}, +r} x:
      decls.join(r, x, post, F.Up(Fi.len(zs), n), Fi.Decls.of(ns, al, zs, n, d), h)

def total.join(pre: Fi.Scans(), +x: Fix, +post: Fi.Scans(), +h: K.Yes(Like(x))) -> {Fi.Total(Join(pre, Old(x), post)) == Fi.Total(Join(pre, New(x), post)) : Nat}:
  match pre x:
    case Nil{} Fix{_, _, _, _, +ys, +xs}:
      Equal.cong(Nat, Nat, z => Nat.add(z, Fi.Total(post)), Fi.len(ys), Fi.len(xs), same.len(ys, xs, h))
    case Con{R.Scan{_, _, _, +zs, _}, +r} x:
      %total.join(r, x, post, h) : {Nat.add(Fi.len(zs), Fi.Total(Join(r, Old(x), post))) == Nat.add(Fi.len(zs), _) : Nat}
      {==}

def ok.join(pre: Fi.Scans(), +x: Fix, +post: Fi.Scans(), +f: U32, +n: U32, +h: K.Yes(Like(x))) -> {Fi.Ok(Join(pre, Old(x), post), f, n) == Fi.Ok(Join(pre, New(x), post), f, n) : Bool}:
  match pre x:
    case Nil{} Fix{_, _, _, _, +ys, +xs}:
      Equal.cong(Nat, Bool, z => Bool.and(U32.is_lt(f, 4294967295), Bool.and(F.Room(z, n), Fi.Ok(post, U32.add(f, 1), F.Up(z, n)))), Fi.len(ys), Fi.len(xs), same.len(ys, xs, h))
    case Con{R.Scan{_, _, _, +zs, _}, +r} x:
      %ok.join(r, x, post, U32.add(f, 1), F.Up(Fi.len(zs), n), h) : {Bool.and(U32.is_lt(f, 4294967295), Bool.and(F.Room(Fi.len(zs), n), Fi.Ok(Join(r, Old(x), post), U32.add(f, 1), F.Up(Fi.len(zs), n)))) == Bool.and(U32.is_lt(f, 4294967295), Bool.and(F.Room(Fi.len(zs), n), _)) : Bool}
      {==}

def ok.tail(+f: U32, +zs: Fi.Items(), +n: U32, +r: Fi.Scans(), +h: K.Yes(Bool.and(U32.is_lt(f, 4294967295), Bool.and(F.Room(Fi.len(zs), n), Fi.Ok(r, U32.add(f, 1), F.Up(Fi.len(zs), n))))))
  -> K.Yes(Fi.Ok(r, U32.add(f, 1), F.Up(Fi.len(zs), n))):
  +o = Fi.Ok(r, U32.add(f, 1), F.Up(Fi.len(zs), n))
  K.and.r(F.Room(Fi.len(zs), n), o, K.and.r(U32.is_lt(f, 4294967295), Bool.and(F.Room(Fi.len(zs), n), o), h))

def ok.files(fs: Fi.Scans(), +f: U32, +n: U32, +h: K.Yes(Fi.Ok(fs, f, n))) -> K.Yes(F.Room(F.Len(R.Scan, Fi.Somes(fs)), f)):
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{_, _, _, +zs, _}, +r}:
      K.and.i(U32.is_lt(f, 4294967295), F.Room(F.Len(R.Scan, Fi.Somes(r)), U32.add(f, 1)), K.and.l(U32.is_lt(f, 4294967295), Bool.and(F.Room(Fi.len(zs), n), Fi.Ok(r, U32.add(f, 1), F.Up(Fi.len(zs), n))), h),
        ok.files(r, U32.add(f, 1), F.Up(Fi.len(zs), n), ok.tail(f, zs, n, r, h)))

def tab.join(pre: Fi.Scans(), +x: Fix, +post: Fi.Scans(), +f: U32, +n: U32, +t: T.Tab<R.Scan>, +o: K.Yes(Fi.Ok(Join(pre, New(x), post), f, n)))
  -> {Tb.Put(R.Scan, F.Fill(R.Scan, Fi.Somes(Join(pre, Old(x), post)), f, t), F.Up(List.length(&2, R.Scan, pre), f), Some{New(x)}) == F.Fill(R.Scan, Fi.Somes(Join(pre, New(x), post)), f, t) : T.Tab<R.Scan>}:
  match pre:
    case Nil{}:
      +t1 = Fi.Somes(post)
      +w = ok.files(Con{New(x), post}, f, n, o)
      +m = F.Len(R.Scan, t1)
      %F.put.fill(R.Scan, t1, U32.add(f, 1), Tb.Put(R.Scan, t, f, Some{Old(x)}), f, Some{New(x)},
          F.at.before(m, U32.add(f, 1), f, K.and.r(U32.is_lt(f, 4294967295), F.Room(m, U32.add(f, 1)), w), F.next(f, K.and.l(U32.is_lt(f, 4294967295), F.Room(m, U32.add(f, 1)), w)))) :
        {_ == F.Fill(R.Scan, t1, U32.add(f, 1), Tb.Put(R.Scan, t, f, Some{New(x)})) : T.Tab<R.Scan>}
      %Tb.set.set(R.Scan, t, f, Some{Old(x)}, Some{New(x)}) : {F.Fill(R.Scan, t1, U32.add(f, 1), Tb.Put(R.Scan, Tb.Put(R.Scan, t, f, Some{Old(x)}), f, Some{New(x)})) == F.Fill(R.Scan, t1, U32.add(f, 1), _) : T.Tab<R.Scan>}
      {==}
    case Con{R.Scan{+q, +ns, +al, +zs, +end}, +r}:
      tab.join(r, x, post, U32.add(f, 1), F.Up(Fi.len(zs), n), Tb.Put(R.Scan, t, f, Some{R.Scan{q, ns, al, zs, end}}), ok.tail(f, zs, n, Join(r, New(x), post), o))

# the refs of the new items of the file, whose first item is i
def News(x: Fix, +f: U32, +i: U32) -> List<&2, Tb.M(R.Ref)>:
  match x:
    case Fix{_, _, _, +end, _, xs}:
      Fi.Refs(xs, f, i, end)

def refs.join(pre: Fi.Scans(), +x: Fix, +post: Fi.Scans(), +f: U32, +n: U32, +t: T.Tab<R.Ref>, +h: K.Yes(Like(x)), +o: K.Yes(Fi.Ok(Join(pre, New(x), post), f, n)))
  -> {F.Fill(R.Ref, News(x, F.Up(List.length(&2, R.Scan, pre), f), F.Up(Fi.Total(pre), n)), F.Up(Fi.Total(pre), n), F.Fill(R.Ref, Fi.Rows(Join(pre, Old(x), post), f, n), n, t)) ==
      F.Fill(R.Ref, Fi.Rows(Join(pre, New(x), post), f, n), n, t) : T.Tab<R.Ref>}:
  match pre x:
    case Nil{} Fix{+path, +ns, +al, +end, +ys, +xs}:
      +t4 = F.Up(Fi.len(xs), n)
      +ws = Fi.Refs(xs, f, n, end)
      +vs = Fi.Refs(ys, f, n, end)
      +t3 = F.Fill(R.Ref, vs, n, t)
      +e = same.len(ys, xs, h)
      +q = Fi.Rows(post, U32.add(f, 1), t4)
      -t6 = F.Fill(R.Ref, K.app(Tb.M(R.Ref), vs, q), n, t)
      -t5 = F.Fill(R.Ref, K.app(Tb.M(R.Ref), ws, q), n, t)
      -t2 = F.Fill(R.Ref, q, t4, F.Fill(R.Ref, ws, n, t))
      +el = Fi.refs.len(xs, f, n, end)
      +rm = Fi.ok.room(Con{R.Scan{path, ns, al, xs, end}, post}, f, n, o)
      %Equal.sym(Nat, Fi.len(ys), Fi.len(xs), e) : {F.Fill(R.Ref, ws, n, F.Fill(R.Ref, K.app(Tb.M(R.Ref), vs, Fi.Rows(post, U32.add(f, 1), F.Up(_, n))), n, t)) == t5 : T.Tab<R.Ref>}
      %Equal.sym(T.Tab<R.Ref>, t5, t2, Fi.rows.cut(xs, f, end, q, n, t)) :
        {F.Fill(R.Ref, ws, n, t6) == _ : T.Tab<R.Ref>}
      %Equal.sym(T.Tab<R.Ref>, t6, F.Fill(R.Ref, q, F.Up(Fi.len(ys), n), t3), Fi.rows.cut(ys, f, end, q, n, t)) :
        {F.Fill(R.Ref, ws, n, _) == t2 : T.Tab<R.Ref>}
      %Equal.sym(Nat, Fi.len(ys), Fi.len(xs), e) : {F.Fill(R.Ref, ws, n, F.Fill(R.Ref, q, F.Up(_, n), t3)) == t2 : T.Tab<R.Ref>}
      %F.fill.over(R.Ref, ws, vs, n, t, (%Equal.sym(Nat, F.Len(R.Ref, vs), Fi.len(xs), (%e : {F.Len(R.Ref, vs) == _ : Nat}; Fi.refs.len(ys, f, n, end))) : {F.Len(R.Ref, ws) == _ : Nat}; el),
          (%Equal.sym(Nat, F.Len(R.Ref, ws), Fi.len(xs), el) : K.Yes(F.Room(_, n)); K.and.l(F.Room(Fi.len(xs), n), F.Room(Fi.Total(post), t4), (%F.room.app(Fi.len(xs), Fi.Total(post), n) : K.Yes(_); rm)))) :
        {F.Fill(R.Ref, ws, n, F.Fill(R.Ref, q, t4, t3)) == F.Fill(R.Ref, q, t4, _) : T.Tab<R.Ref>}
      %el : {F.Fill(R.Ref, ws, n, F.Fill(R.Ref, q, F.Up(_, n), t3)) == F.Fill(R.Ref, q, F.Up(_, n), F.Fill(R.Ref, ws, n, t3)) : T.Tab<R.Ref>}
      F.fill.comm(R.Ref, ws, q, n, t3,
        (%Equal.sym(Nat, F.Len(R.Ref, ws), Fi.len(xs), el) : K.Yes(F.Room(Nat.add(_, F.Len(R.Ref, q)), n));
          %Equal.sym(Nat, F.Len(R.Ref, q), Fi.Total(post), Fi.rows.len(post, U32.add(f, 1), t4)) : K.Yes(F.Room(Nat.add(Fi.len(xs), _), n)); rm))
    case Con{R.Scan{_, +ns, +al, +zs, +end}, +r} x:
      -t7 = F.Up(Nat.add(Fi.len(zs), Fi.Total(r)), n)
      +f1 = U32.add(f, 1)
      +n1 = F.Up(Fi.len(zs), n)
      +t1 = F.Fill(R.Ref, Fi.Refs(zs, f, n, end), n, t)
      +a = Fi.Rows(Join(r, Old(x), post), f1, n1)
      -t8 = F.Fill(R.Ref, K.app(Tb.M(R.Ref), Fi.Refs(zs, f, n, end), a), n, t)
      +b = Fi.Rows(Join(r, New(x), post), f1, n1)
      -t9 = F.Fill(R.Ref, b, n1, t1)
      +g = F.Up(List.length(&2, R.Scan, r), f1)
      %Equal.sym(T.Tab<R.Ref>, F.Fill(R.Ref, K.app(Tb.M(R.Ref), Fi.Refs(zs, f, n, end), b), n, t), t9, Fi.rows.cut(zs, f, end, b, n, t)) :
        {F.Fill(R.Ref, News(x, g, t7), t7, t8) == _ : T.Tab<R.Ref>}
      %Equal.sym(T.Tab<R.Ref>, t8, F.Fill(R.Ref, a, n1, t1), Fi.rows.cut(zs, f, end, a, n, t)) :
        {F.Fill(R.Ref, News(x, g, t7), t7, _) == t9 : T.Tab<R.Ref>}
      %F.up.up(Fi.len(zs), Fi.Total(r), n) : {F.Fill(R.Ref, News(x, g, _), _, F.Fill(R.Ref, a, n1, t1)) == t9 : T.Tab<R.Ref>}
      refs.join(r, x, post, f1, n1, t1, h, ok.tail(f, zs, n, Join(r, New(x), post), o))

# The edges
# ---------

def Nones(n: Nat) -> List<&2, Tb.M(M.Us())>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{None{}, Nones(p)}

def drop.is(n: Nat, +i: U32, +t: T.Tab<M.Us()>) -> {R.Edges.drop(n, i, t) == F.Fill(M.Us(), Nones(n), i, t) : T.Tab<M.Us()>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      drop.is(p, U32.add(i, 1), Tb.Put(M.Us(), t, i, None{}))

def nones.len(n: Nat) -> {F.Len(M.Us(), Nones(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %nones.len(p) : {1n+F.Len(M.Us(), Nones(p)) == 1n+_ : Nat}
      {==}

def nones.stay(n: Nat, +i: U32, +k: U32) -> {F.See(M.Us(), Nones(n), i, k, None{}) == None{} : Tb.M(M.Us())}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      By.bool(U32.is_eq(i, k), c => {F.See(M.Us(), Nones(p), U32.add(i, 1), k, Bool.pick(Tb.M(M.Us()), c, None{}, None{})) == None{} : Tb.M(M.Us())}, nones.stay(p, U32.add(i, 1), k), nones.stay(p, U32.add(i, 1), k))

# the edges of an item of another file do not ask for the text of this one
def ed.clean(fs: Fi.Scans(), +path: X.Bytes, +all: M.Txt(), +v: Maybe<&2, X.Pack>, +d: R.Decls(), +n: U32, +k: U32, +a: Clean(fs, path), rest: Fi.Scans(), more: Fi.Scans(),
  ih: {M.Ed.of(Fi.Found(rest, F.Up(Fi.Total(fs), n), k), d, all, k) == M.Ed.of(Fi.Found(more, F.Up(Fi.Total(fs), n), k), d, Nm.Trie.set(X.Pack, path, v, all), k) : M.Us()})
  -> {M.Ed.of(Fi.Found(K.app(R.Scan, fs, rest), n, k), d, all, k) == M.Ed.of(Fi.Found(K.app(R.Scan, fs, more), n, k), d, Nm.Trie.set(X.Pack, path, v, all), k) : M.Us()}:
  match fs:
    case Nil{}:
      ih
    case Con{R.Scan{+q, +ns, +al, +zs, +end}, +r}:
      +s : R.Scan = R.Scan{q, ns, al, zs, end}
      +n1 = F.Up(Fi.len(zs), n)
      +w = Nm.Trie.set(X.Pack, path, v, all)
      By.bool(F.At(Fi.len(zs), n, k), c => @z: {M.Ed.of(Fi.Found(rest, F.Up(Fi.Total(Con{s, r}), n), k), d, all, k) == M.Ed.of(Fi.Found(more, F.Up(Fi.Total(Con{s, r}), n), k), d, w, k) : M.Us()} ->
          {M.Ed.of(Bool.pick(Fi.May(), c, Some{Fi.Spot{n, s}}, Fi.Found(K.app(R.Scan, r, rest), n1, k)), d, all, k) == M.Ed.of(Bool.pick(Fi.May(), c, Some{Fi.Spot{n, s}}, Fi.Found(K.app(R.Scan, r, more), n1, k)), d, w, k) : M.Us()},
        _ => Equal.cong(Maybe<&2, X.Pack>, M.Us(), z => M.Out(s, d, F.See(X.Bytes, M.Cuts(zs, 0, X.Pack.bytes(Maybe.default(&2, X.Pack, z, X.Pack.end{}), Nil{})), n, k, None{})), Nm.Trie.get(X.Pack, q, all), Nm.Trie.get(X.Pack, q, w),
          Equal.sym(Maybe<&2, X.Pack>, Nm.Trie.get(X.Pack, q, w), Nm.Trie.get(X.Pack, q, all), Np.get.other(X.Pack, q, path, v, all, clean.head(s, r, path, a)))),
        z => ed.clean(r, path, all, v, d, n1, k, clean.tail(s, r, path, a), rest, more,
          (%Equal.sym(U32, F.Up(Fi.Total(r), n1), F.Up(Nat.add(Fi.len(zs), Fi.Total(r)), n), F.up.up(Fi.len(zs), Fi.Total(r), n)) : {M.Ed.of(Fi.Found(rest, _, k), d, all, k) == M.Ed.of(Fi.Found(more, _, k), d, w, k) : M.Us()}; z)))(ih)

def ed.join(+pre: Fi.Scans(), x: Fix, +post: Fi.Scans(), +all: M.Txt(), +v: Maybe<&2, X.Pack>, +d: R.Decls(), +n: U32, +k: U32, +h: K.Yes(Like(x)), +a: Clean(pre, Path(x)), +b: Clean(post, Path(x)),
  +o: K.No(F.At(Fi.len(Fi.Xs(New(x))), F.Up(Fi.Total(pre), n), k)))
  -> {M.Ed.of(Fi.Found(Join(pre, Old(x), post), n, k), d, all, k) == M.Ed.of(Fi.Found(Join(pre, New(x), post), n, k), d, Nm.Trie.set(X.Pack, Path(x), v, all), k) : M.Us()}:
  match x:
    case Fix{+path, +ns, +al, +end, +ys, +xs}:
      +w = Nm.Trie.set(X.Pack, path, v, all)
      +i = F.Up(Fi.Total(pre), n)
      +i1 = F.Up(Fi.len(xs), i)
      -t1 = Fi.Found(post, i1, k)
      +s : R.Scan = R.Scan{path, ns, al, ys, end}
      +t : R.Scan = R.Scan{path, ns, al, xs, end}
      ed.clean(pre, path, all, v, d, n, k, a, Con{s, post}, Con{t, post},
        (%Equal.sym(Nat, Fi.len(ys), Fi.len(xs), same.len(ys, xs, h)) :
            {M.Ed.of(Bool.pick(Fi.May(), F.At(_, i, k), Some{Fi.Spot{i, s}}, Fi.Found(post, F.Up(_, i), k)), d, all, k) == M.Ed.of(Bool.pick(Fi.May(), F.At(Fi.len(xs), i, k), Some{Fi.Spot{i, t}}, t1), d, w, k) : M.Us()};
          %Equal.sym(Bool, F.At(Fi.len(xs), i, k), False{}, o) :
            {M.Ed.of(Bool.pick(Fi.May(), _, Some{Fi.Spot{i, s}}, t1), d, all, k) == M.Ed.of(Bool.pick(Fi.May(), _, Some{Fi.Spot{i, t}}, t1), d, w, k) : M.Us()};
          %K.app.nil(R.Scan, post) : {M.Ed.of(Fi.Found(_, i1, k), d, all, k) == M.Ed.of(Fi.Found(_, i1, k), d, w, k) : M.Us()};
          ed.clean(post, path, all, v, d, i1, k, b, Nil{}, Nil{}, {==})))

# The edit
# --------

def Mem(+fs: Fi.Scans(), +es: T.Tab<M.Us()>) -> R.Memo:
  R.Memo{M.Know(fs), M.Tab(fs), fs, es}

# the memo after the edit: none, or that of the new files gs, without the edges of the items from i on
def Edited(+fs: Fi.Scans(), +gs: Fi.Scans(), +path: X.Bytes, +xs: Fi.Items(), +all: M.Txt(), +v: Maybe<&2, X.Pack>, +es: T.Tab<M.Us()>) -> Type:
  Either<{R.Memo.edit(Mem(fs, es), path, xs) == None{} : Maybe<&2, R.Memo>},
    Sigma<U32, +i =>
      {R.Memo.edit(Mem(fs, es), path, xs) == Some{Mem(gs, R.Edges.drop(Fi.len(xs), i, es))} : Maybe<&2, R.Memo>} &
      (K.Yes(M.Ok(gs)) &
       (@+k: U32 -> @+o: K.No(F.At(Fi.len(xs), i, k)) -> {M.Ed(fs, all, k) == M.Ed(gs, Nm.Trie.set(X.Pack, path, v, all), k) : M.Us()}))>>

def count.one(pre: Fi.Scans(), +s: R.Scan, +post: Fi.Scans(), +path: X.Bytes, +p: {R.Scan.path(s) == path : X.Bytes}, +a: Clean(pre, path), +b: Clean(post, path)) -> {Count(Join(pre, s, post), path) == 1n : Nat}:
  match pre:
    case Nil{}:
      +t1 = R.Scan.path(s)
      %Equal.sym(Nat, Count(post, path), 0n, b) : {Sd.Nat.inc_if(Sd.Name.is_eq(t1, path), _) == 1n : Nat}
      %p : {Sd.Nat.inc_if(Sd.Name.is_eq(t1, _), 0n) == 1n : Nat}
      %Equal.sym(Bool, Sd.Name.is_eq(t1, t1), True{}, Np.name.refl(t1)) : {Sd.Nat.inc_if(_, 0n) == 1n : Nat}
      {==}
    case Con{+t, +r}:
      %Equal.sym(Bool, Sd.Name.is_eq(R.Scan.path(t), path), False{}, clean.head(t, r, path, a)) : {Sd.Nat.inc_if(_, Count(Join(r, s, post), path)) == 1n : Nat}
      count.one(r, s, post, path, p, clean.tail(t, r, path, a), b)

def edit.cut(+fs: Fi.Scans(), +path: X.Bytes, +xs: Fi.Items(), +all: M.Txt(), +v: Maybe<&2, X.Pack>, +es: T.Tab<M.Us()>, +ok: K.Yes(M.Ok(fs)), c: Cut<fs, path>) -> Edited(fs, R.Scans.with(fs, path, xs), path, xs, all, v, es):
  match c:
    case Cut{+pre, R.Scan{+q, +ns, +al, +ys, +end}, +post, +e, +p, +a, +b}:
      %e : Edited(_, R.Scans.with(_, path, xs), path, xs, all, v, es)
      %p : Edited(Join(pre, R.Scan{q, ns, al, ys, end}, post), R.Scans.with(Join(pre, R.Scan{q, ns, al, ys, end}, post), _, xs), _, xs, all, v, es)
      +x : Fix = Fix{q, ns, al, end, ys, xs}
      +fs2 = Join(pre, Old(x), post)
      +gs = Join(pre, New(x), post)
      +f = F.Up(List.length(&2, R.Scan, pre), 0)
      +i = F.Up(Fi.Total(pre), 0)
      +rs = F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{})
      +e2 = {(+r = R.Memo.if(R.Items.same(ys, xs), _ => R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{})), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, R.Scan{q, ns, al, xs, end}), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}); %Equal.sym(Nat, R.Scans.hits(fs2, q, 0n), 1n, (%count.one(pre, Old(x), post, q, {==}, (%Equal.sym(X.Bytes, q, path, p) : Clean(pre, _); a), (%Equal.sym(X.Bytes, q, path, p) : Clean(post, _); b)) : {R.Scans.hits(fs2, q, 0n) == _ : Nat}; %K.add.zero(Count(fs2, q)) : {R.Scans.hits(fs2, q, 0n) == _ : Nat}; hits.is(fs2, q, 0n))) : {R.Memo.once(Nat.is_eq(_, 1n), _ => R.Memo.at(R.Scans.find(fs2, q, 0, 0), q, xs, M.Know(fs2), M.Tab(fs2), fs2, es)) == r : Maybe<&2, R.Memo>}; %Equal.sym(Maybe<&2, R.Found>, R.Scans.find(fs2, q, 0, 0), Some{R.Found{f, i, R.Scan{q, ns, al, ys, end}}}, find.is(pre, q, Old(x), post, 0, 0, {==}, (%Equal.sym(X.Bytes, q, path, p) : Clean(pre, _); a))) : {R.Memo.at(_, q, xs, M.Know(fs2), M.Tab(fs2), fs2, es) == r : Maybe<&2, R.Memo>}; %Equal.sym(R.Known, M.Know(fs2), R.Known{M.Dec(fs2), F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{}), F.Up(Fi.Total(fs2), 0), M.Ok(fs2)}, M.know.is(fs2)) : {R.Memo.at(Some{R.Found{f, i, R.Scan{q, ns, al, ys, end}}}, q, xs, _, M.Tab(fs2), fs2, es) == r : Maybe<&2, R.Memo>}; %Equal.sym(Bool, M.Ok(fs2), True{}, (%Equal.sym(Fi.Scans(), Join(pre, R.Scan{q, ns, al, ys, end}, post), fs, e) : K.Yes(M.Ok(_)); ok)) : {R.Memo.at(Some{R.Found{f, i, R.Scan{q, ns, al, ys, end}}}, q, xs, R.Known{M.Dec(fs2), F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{}), F.Up(Fi.Total(fs2), 0), _}, M.Tab(fs2), fs2, es) == r : Maybe<&2, R.Memo>}; {==}) : {R.Memo.edit(Mem(fs2, es), q, xs) == R.Memo.if(R.Items.same(ys, xs), _ => R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{})), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, R.Scan{q, ns, al, xs, end}), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}) : Maybe<&2, R.Memo>}}
      +w = with.is(pre, q, xs, ns, al, ys, end, post, (%Equal.sym(X.Bytes, q, path, p) : Clean(pre, _); a), (%Equal.sym(X.Bytes, q, path, p) : Clean(post, _); b))
      By.bool.of(R.Items.same(ys, xs), c => @q2: {R.Memo.edit(Mem(fs2, es), q, xs) == R.Memo.if(c, _ => R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, R.Scan{q, ns, al, xs, end}), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}) : Maybe<&2, R.Memo>} -> Edited(fs2, R.Scans.with(fs2, q, xs), q, xs, all, v, es), +h => +q2 => +o = Equal.trans(Bool, M.Ok(gs), M.Ok(fs2), True{}, Equal.sym(Bool, M.Ok(fs2), M.Ok(gs), ok.join(pre, x, post, 0, 0, h)), (%Equal.sym(Fi.Scans(), Join(pre, R.Scan{q, ns, al, ys, end}, post), fs, e) : K.Yes(M.Ok(_)); ok)); (%Equal.sym(Fi.Scans(), R.Scans.with(fs2, q, xs), gs, w) : Edited(fs2, _, q, xs, all, v, es); Inr{(i, ( Equal.trans(Maybe<&2, R.Memo>, R.Memo.edit(Mem(fs2, es), q, xs), Some{R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}}, Some{Mem(gs, R.Edges.drop(Fi.len(xs), i, es))}, q2, (%{(+fs2 = Join(pre, Old(x), post); +gs = Join(pre, New(x), post); +rs = F.Fill(R.Ref, News(x, F.Up(List.length(&2, R.Scan, pre), 0), F.Up(Fi.Total(pre), 0)), F.Up(Fi.Total(pre), 0), F.Fill(R.Ref, Fi.Rows(fs2, 0, 0), 0, T.Tip{})); %Equal.sym(R.Known, M.Know(gs), R.Known{M.Dec(gs), F.Fill(R.Ref, Fi.Rows(gs, 0, 0), 0, T.Tip{}), F.Up(Fi.Total(gs), 0), M.Ok(gs)}, M.know.is(gs)) : {R.Known{M.Dec(fs2), rs, F.Up(Fi.Total(fs2), 0), True{}} == _ : R.Known}; %Equal.sym(Bool, M.Ok(gs), True{}, o) : {R.Known{M.Dec(fs2), rs, F.Up(Fi.Total(fs2), 0), True{}} == R.Known{M.Dec(gs), F.Fill(R.Ref, Fi.Rows(gs, 0, 0), 0, T.Tip{}), F.Up(Fi.Total(gs), 0), _} : R.Known}; %decls.join(pre, x, post, 0, Nm.Trie.empty{}, h) : {R.Known{M.Dec(fs2), rs, F.Up(Fi.Total(fs2), 0), True{}} == R.Known{_, F.Fill(R.Ref, Fi.Rows(gs, 0, 0), 0, T.Tip{}), F.Up(Fi.Total(gs), 0), True{}} : R.Known}; %total.join(pre, x, post, h) : {R.Known{M.Dec(fs2), rs, F.Up(Fi.Total(fs2), 0), True{}} == R.Known{M.Dec(fs2), F.Fill(R.Ref, Fi.Rows(gs, 0, 0), 0, T.Tip{}), F.Up(_, 0), True{}} : R.Known}; %refs.join(pre, x, post, 0, 0, T.Tip{}, h, o) : {R.Known{M.Dec(fs2), rs, F.Up(Fi.Total(fs2), 0), True{}} == R.Known{M.Dec(fs2), _, F.Up(Fi.Total(fs2), 0), True{}} : R.Known}; {==}) : {R.Known{M.Dec(Join(pre, Old(x), post)), F.Fill(R.Ref, News(x, F.Up(List.length(&2, R.Scan, pre), 0), F.Up(Fi.Total(pre), 0)), F.Up(Fi.Total(pre), 0), F.Fill(R.Ref, Fi.Rows(Join(pre, Old(x), post), 0, 0), 0, T.Tip{})), F.Up(Fi.Total(Join(pre, Old(x), post)), 0), True{}} == M.Know(Join(pre, New(x), post)) : R.Known}} : {Some{R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}} == Some{R.Memo{_, M.Tab(gs), gs, R.Edges.drop(Fi.len(xs), i, es)}} : Maybe<&2, R.Memo>}; %{(%Equal.sym(T.Tab<R.Scan>, M.Tab(Join(pre, Old(x), post)), F.Fill(R.Scan, Fi.Somes(Join(pre, Old(x), post)), 0, T.Tip{}), Fi.tab.is(Join(pre, Old(x), post), 0, T.Tip{})) : {T.Tab.put(R.Scan, _, F.Up(List.length(&2, R.Scan, pre), 0), New(x)) == M.Tab(Join(pre, New(x), post)) : T.Tab<R.Scan>}; %Equal.sym(T.Tab<R.Scan>, M.Tab(Join(pre, New(x), post)), F.Fill(R.Scan, Fi.Somes(Join(pre, New(x), post)), 0, T.Tip{}), Fi.tab.is(Join(pre, New(x), post), 0, T.Tip{})) : {T.Tab.put(R.Scan, F.Fill(R.Scan, Fi.Somes(Join(pre, Old(x), post)), 0, T.Tip{}), F.Up(List.length(&2, R.Scan, pre), 0), New(x)) == _ : T.Tab<R.Scan>}; tab.join(pre, x, post, 0, 0, T.Tip{}, o)) : {T.Tab.put(R.Scan, M.Tab(Join(pre, Old(x), post)), F.Up(List.length(&2, R.Scan, pre), 0), New(x)) == M.Tab(Join(pre, New(x), post)) : T.Tab<R.Scan>}} : {Some{R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}} == Some{R.Memo{R.Known{M.Dec(fs2), F.Fill(R.Ref, News(x, f, i), i, rs), F.Up(Fi.Total(fs2), 0), True{}}, _, gs, R.Edges.drop(Fi.len(xs), i, es)}} : Maybe<&2, R.Memo>}; %w : {Some{R.Memo{R.Known{M.Dec(fs2), R.Refs.set(xs, f, i, i, end, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}} == Some{R.Memo{R.Known{M.Dec(fs2), F.Fill(R.Ref, News(x, f, i), i, rs), F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), _, R.Edges.drop(Fi.len(xs), i, es)}} : Maybe<&2, R.Memo>}; Equal.cong(T.Tab<R.Ref>, Maybe<&2, R.Memo>, z => Some{R.Memo{R.Known{M.Dec(fs2), z, F.Up(Fi.Total(fs2), 0), True{}}, T.Tab.put(R.Scan, M.Tab(fs2), f, New(x)), R.Scans.with(fs2, q, xs), R.Edges.drop(Fi.len(xs), i, es)}}, R.Refs.set(xs, f, i, i, end, rs), F.Fill(R.Ref, News(x, f, i), i, rs), Fi.refs.is(xs, f, i, i, end, rs)))), (o, +k => u => (%decls.join(pre, x, post, 0, Nm.Trie.empty{}, h) : {M.Ed(fs2, all, k) == M.Ed.of(M.At(gs, k), _, Nm.Trie.set(X.Pack, q, v, all), k) : M.Us()}; ed.join(pre, x, post, all, v, M.Dec(fs2), 0, k, h, (%Equal.sym(X.Bytes, q, path, p) : Clean(pre, _); a), (%Equal.sym(X.Bytes, q, path, p) : Clean(post, _); b), u)))))}), _ => q2 => Inl{q2})(e2)
