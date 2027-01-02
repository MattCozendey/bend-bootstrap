import Base
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Compiler/Names/impl.bend as Nm
import ../../Text/impl.bend as X
import ../../Term/impl.bend as T
import ../../Parse/state.bend as Ps
import ../index.bend as I
import ../reach.bend as R
import ./tab.bend as Tb
import ./fill.bend as F

# What the reach knows of the files
# =================================
#
# R.Memo.of walks the files with two counters, of the files and of the items, and sets tables at them. Its tables are
# fills (./fill.bend) of lists that the files give, and the two lookups that a walk does for an item (its ref, and then the
# scan of the file of the ref) give Found: the file that has the item, and the number of its first item.

def Scans() -> Data:
  List<&2, R.Scan>

def Items() -> Data:
  List<&2, I.Item>

def len(xs: Items()) -> Nat:
  List.length(&2, I.Item, xs)

# The lists
# ---------

def Refs(xs: Items(), +f: U32, +first: U32, +end: U32) -> List<&2, Tb.M(R.Ref)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{at, _}, +r}:
      Con{Some{R.Ref{f, at, R.Items.next(r, end), first}}, Refs(r, f, first, end)}

def Rows(fs: Scans(), +f: U32, +n: U32) -> List<&2, Tb.M(R.Ref)>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{_, _, _, +xs, end}, r}:
      K.app(Tb.M(R.Ref), Refs(xs, f, n, end), Rows(r, U32.add(f, 1), F.Up(len(xs), n)))

def Fill.Rows(fs: Scans()) -> T.Tab<(R.Ref)>:
  F.Fill(R.Ref, Rows(fs, 0, 0), 0, T.Tip{})


def Somes(fs: Scans()) -> List<&2, Tb.M(R.Scan)>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{s, r}:
      Con{Some{s}, Somes(r)}

def Total(fs: Scans()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{R.Scan{_, _, _, xs, _}, r}:
      Nat.add(len(xs), Total(r))

def Decls.of(+ns: X.Bytes, +al: List<&2, Ps.Alias>, xs: Items(), +n: U32, d: R.Decls()) -> R.Decls():
  match xs:
    case Nil{}:
      d
    case Con{I.Item{_, ds}, r}:
      Decls.of(ns, al, r, U32.add(n, 1), R.Decls.all(R.Decl.list(ds, ns, al), n, d))

def Decls.files(fs: Scans(), +n: U32, d: R.Decls()) -> R.Decls():
  match fs:
    case Nil{}:
      d
    case Con{R.Scan{_, ns, al, +xs, _}, r}:
      Decls.files(r, F.Up(len(xs), n), Decls.of(ns, al, xs, n, d))

# whether the numbers of the files and of the items fit
def Ok(fs: Scans(), +f: U32, +n: U32) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{R.Scan{_, _, _, +xs, _}, r}:
      Bool.and(U32.is_lt(f, 4294967295), Bool.and(F.Room(len(xs), n), Ok(r, U32.add(f, 1), F.Up(len(xs), n))))

def refs.len(xs: Items(), +f: U32, +first: U32, +end: U32) -> {F.Len(R.Ref, Refs(xs, f, first, end)) == len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{_, _}, +r}:
      %refs.len(r, f, first, end) : {1n+F.Len(R.Ref, Refs(r, f, first, end)) == 1n+_ : Nat}
      {==}

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> {List.length(&2, A, K.app(A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      %len.app(A, r, ys) : {1n+List.length(&2, A, K.app(A, r, ys)) == 1n+_ : Nat}
      {==}

def rows.len(fs: Scans(), +f: U32, +n: U32) -> {F.Len(R.Ref, Rows(fs, f, n)) == Total(fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{_, _, _, +xs, +end}, +r}:
      +t1 = Refs(xs, f, n, end)
      +q = Rows(r, U32.add(f, 1), F.Up(len(xs), n))
      %Equal.sym(Nat, F.Len(R.Ref, K.app(Tb.M(R.Ref), t1, q)), Nat.add(F.Len(R.Ref, t1), F.Len(R.Ref, q)), len.app(Tb.M(R.Ref), t1, q)) : {_ == Nat.add(len(xs), Total(r)) : Nat}
      %Equal.sym(Nat, F.Len(R.Ref, t1), len(xs), refs.len(xs, f, n, end)) : {Nat.add(_, F.Len(R.Ref, q)) == Nat.add(len(xs), Total(r)) : Nat}
      Equal.cong(Nat, Nat, k => Nat.add(len(xs), k), F.Len(R.Ref, q), Total(r), rows.len(r, U32.add(f, 1), F.Up(len(xs), n)))

# The walk of the files is four walks
# -----------------------------------

def add.is(+f: U32, +first: U32, +ns: X.Bytes, +al: List<&2, Ps.Alias>, xs: Items(), +end: U32, +d: R.Decls(), +r: T.Tab<R.Ref>, +n: U32, +ok: Bool)
  -> {R.Known.add(f, first, ns, al, xs, end, R.Known{d, r, n, ok}) ==
      R.Known{Decls.of(ns, al, xs, n, d), F.Fill(R.Ref, Refs(xs, f, first, end), n, r), F.Up(len(xs), n), Bool.and(ok, F.Room(len(xs), n))} : R.Known}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Bool.and(ok, True{}), ok, K.and.t(ok)) : {R.Known{d, r, n, ok} == R.Known{d, r, n, _} : R.Known}
      {==}
    case Con{I.Item{+at, +ds}, +q}:
      +d1 = R.Decls.all(R.Decl.list(ds, ns, al), n, d)
      +r1 = T.Tab.put(R.Ref, r, n, R.Ref{f, at, R.Items.next(q, end), first})
      %K.assoc(ok, U32.is_lt(n, 4294967295), F.Room(len(q), U32.add(n, 1))) :
        {R.Known.add(f, first, ns, al, q, end, R.Known{d1, r1, U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295))}) ==
         R.Known{Decls.of(ns, al, q, U32.add(n, 1), d1), F.Fill(R.Ref, Refs(q, f, first, end), U32.add(n, 1), r1), F.Up(len(q), U32.add(n, 1)), _} : R.Known}
      add.is(f, first, ns, al, q, end, d1, r1, U32.add(n, 1), Bool.and(ok, U32.is_lt(n, 4294967295)))

def ands(a: Bool, b: Bool, -c: Bool, -d: Bool) -> {Bool.and(Bool.and(Bool.and(a, b), c), d) == Bool.and(a, Bool.and(b, Bool.and(c, d))) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def rows.cut(+xs: Items(), +f: U32, +end: U32, +q: List<&2, Tb.M(R.Ref)>, +n: U32, +r: T.Tab<R.Ref>)
  -> {F.Fill(R.Ref, K.app(Tb.M(R.Ref), Refs(xs, f, n, end), q), n, r) == F.Fill(R.Ref, q, F.Up(len(xs), n), F.Fill(R.Ref, Refs(xs, f, n, end), n, r)) : T.Tab<R.Ref>}:
  %refs.len(xs, f, n, end) : {F.Fill(R.Ref, K.app(Tb.M(R.Ref), Refs(xs, f, n, end), q), n, r) == F.Fill(R.Ref, q, F.Up(_, n), F.Fill(R.Ref, Refs(xs, f, n, end), n, r)) : T.Tab<R.Ref>}
  F.fill.app(R.Ref, Refs(xs, f, n, end), q, n, r)

def files.is(fs: Scans(), +f: U32, +d: R.Decls(), +r: T.Tab<R.Ref>, +n: U32, +ok: Bool)
  -> {R.Known.files(fs, f, R.Known{d, r, n, ok}) == R.Known{Decls.files(fs, n, d), F.Fill(R.Ref, Rows(fs, f, n), n, r), F.Up(Total(fs), n), Bool.and(ok, Ok(fs, f, n))} : R.Known}:
  match fs:
    case Nil{}:
      %Equal.sym(Bool, Bool.and(ok, True{}), ok, K.and.t(ok)) : {R.Known{d, r, n, ok} == R.Known{d, r, n, _} : R.Known}
      {==}
    case Con{R.Scan{_, +ns, +al, +xs, +end}, +q}:
      +t5 = F.Room(len(xs), n)
      +t3 = Decls.of(ns, al, xs, n, d)
      +k1 = Bool.and(ok, U32.is_lt(f, 4294967295))
      +n1 = F.Up(len(xs), n)
      -t6 = Decls.files(q, n1, t3)
      -t2 = Bool.and(ok, Bool.and(U32.is_lt(f, 4294967295), Bool.and(t5, Ok(q, U32.add(f, 1), n1))))
      +r1 = F.Fill(R.Ref, Refs(xs, f, n, end), n, r)
      -t1 = R.Known.files(q, U32.add(f, 1), R.Known{t3, r1, n1, Bool.and(k1, t5)})
      +q1 = Rows(q, U32.add(f, 1), n1)
      -t7 = F.Fill(R.Ref, q1, n1, r1)
      -t4 = F.Fill(R.Ref, K.app(Tb.M(R.Ref), Refs(xs, f, n, end), q1), n, r)
      %Equal.sym(R.Known, R.Known.add(f, n, ns, al, xs, end, R.Known{d, r, n, k1}), R.Known{t3, r1, n1, Bool.and(k1, t5)}, add.is(f, n, ns, al, xs, end, d, r, n, k1)) :
        {R.Known.files(q, U32.add(f, 1), _) == R.Known{t6, t4, F.Up(Nat.add(len(xs), Total(q)), n),
          t2} : R.Known}
      %Equal.sym(T.Tab<R.Ref>, t4, t7, rows.cut(xs, f, end, q1, n, r)) :
        {t1 == R.Known{t6, _, F.Up(Nat.add(len(xs), Total(q)), n),
          t2} : R.Known}
      %F.up.up(len(xs), Total(q), n) :
        {t1 == R.Known{t6, t7, _,
          t2} : R.Known}
      %ands(ok, U32.is_lt(f, 4294967295), t5, Ok(q, U32.add(f, 1), n1)) :
        {t1 == R.Known{t6, t7, F.Up(Total(q), n1), _} : R.Known}
      files.is(q, U32.add(f, 1), t3, r1, n1, Bool.and(k1, t5))

def tab.is(fs: Scans(), +f: U32, +t: T.Tab<R.Scan>) -> {R.Files.tab(fs, f, t) == F.Fill(R.Scan, Somes(fs), f, t) : T.Tab<R.Scan>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+s, r}:
      tab.is(r, U32.add(f, 1), T.Tab.put(R.Scan, t, f, s))

def refs.is(xs: Items(), +f: U32, +i: U32, +first: U32, +end: U32, +t: T.Tab<R.Ref>) -> {R.Refs.set(xs, f, i, first, end, t) == F.Fill(R.Ref, Refs(xs, f, first, end), i, t) : T.Tab<R.Ref>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{+at, _}, +r}:
      refs.is(r, f, U32.add(i, 1), first, end, T.Tab.put(R.Ref, t, i, R.Ref{f, at, R.Items.next(r, end), first}))

# The file of an item
# -------------------

def Xs(s: R.Scan) -> Items():
  match s:
    case R.Scan{_, _, _, xs, _}:
      xs

# a file, and the number of its first item
type Spot is Data:
  Spot{n: U32, s: R.Scan}

def May() -> Data:
  Maybe<&2, Spot>

# the file of the item k, when the files have the items from the number n on
def Found(fs: Scans(), +n: U32, +k: U32) -> May():
  match fs:
    case Nil{}:
      None{}
    case Con{+s, r}:
      Bool.pick(May(), F.At(len(Xs(s)), n, k), Some{Spot{n, s}}, Found(r, F.Up(len(Xs(s)), n), k))

def found.none(fs: Scans(), +n: U32, +k: U32, +h: K.No(F.At(Total(fs), n, k))) -> {Found(fs, n, k) == None{} : May()}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +r}:
      %Equal.sym(Bool, F.At(len(xs), n, k), False{}, F.at.low(len(xs), Total(r), n, k, h)) : {Bool.pick(May(), _, Some{Spot{n, R.Scan{p, ns, al, xs, end}}}, Found(r, F.Up(len(xs), n), k)) == None{} : May()}
      found.none(r, F.Up(len(xs), n), k, F.at.up(len(xs), Total(r), n, k, h))

def Spot.n(p: Spot) -> U32:
  match p:
    case Spot{n, _}:
      n

def Spot.s(p: Spot) -> R.Scan:
  match p:
    case Spot{_, s}:
      s

# an item of the files after s is not one of s
def found.next(+r: Scans(), +m: U32, +k: U32, s0: R.Scan, +n: U32, +s: R.Scan, +room: K.Yes(F.Room(Total(Con{s0, r}), m)), +e: {Found(r, F.Up(len(Xs(s0)), m), k) == Some{Spot{n, s}} : May()})
  -> {Found(Con{s0, r}, m, k) == Some{Spot{n, s}} : May()}:
  match s0:
    case R.Scan{+p, +ns, +al, +xs, +end}:
      By.bool.of(F.At(len(xs), m, k), c => {Bool.pick(May(), c, Some{Spot{m, R.Scan{p, ns, al, xs, end}}}, Found(r, F.Up(len(xs), m), k)) == Some{Spot{n, s}} : May()},
        h => K.none.some(Spot, {Some{Spot{m, R.Scan{p, ns, al, xs, end}}} == Some{Spot{n, s}} : May()}, Spot{n, s},
          (%found.none(r, F.Up(len(xs), m), k, F.at.apart(len(xs), Total(r), m, k, room, h)) : {_ == Some{Spot{n, s}} : May()}; e)),
        _ => e)

# an item is one of its file
def found.in(fs: Scans(), +m: U32, +i: U32, +n: U32, +s: R.Scan, +e: {Found(fs, m, i) == Some{Spot{n, s}} : May()}) -> K.Yes(F.At(len(Xs(s)), n, i)):
  match fs:
    case Nil{}:
      K.none.some(Spot, K.Yes(F.At(len(Xs(s)), n, i)), Spot{n, s}, e)
    case Con{+s0, +r}:
      By.bool.of(F.At(len(Xs(s0)), m, i), c => @g: {Bool.pick(May(), c, Some{Spot{m, s0}}, Found(r, F.Up(len(Xs(s0)), m), i)) == Some{Spot{n, s}} : May()} -> K.Yes(F.At(len(Xs(s)), n, i)),
        h => g => (%K.some.inj(Spot, Spot{m, s0}, Spot{n, s}, g) : K.Yes(F.At(len(Xs(Spot.s(_))), Spot.n(_), i)); h),
        _ => g => found.in(r, F.Up(len(Xs(s0)), m), i, n, s, g))(e)

# all items of the file of an item have that file
def found.same(fs: Scans(), +m: U32, +i: U32, +k: U32, +n: U32, +s: R.Scan, +room: K.Yes(F.Room(Total(fs), m)),
  +e: {Found(fs, m, i) == Some{Spot{n, s}} : May()}, +h: K.Yes(F.At(len(Xs(s)), n, k))) -> {Found(fs, m, k) == Some{Spot{n, s}} : May()}:
  match fs:
    case Nil{}:
      K.none.some(Spot, {None{} == Some{Spot{n, s}} : May()}, Spot{n, s}, e)
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +r}:
      +s0 : R.Scan = R.Scan{p, ns, al, xs, end}
      +m1 = F.Up(len(xs), m)
      By.bool(F.At(len(xs), m, i), c => @g: {Bool.pick(May(), c, Some{Spot{m, s0}}, Found(r, m1, i)) == Some{Spot{n, s}} : May()} -> {Found(Con{s0, r}, m, k) == Some{Spot{n, s}} : May()},
        +g =>
          +q = K.some.inj(Spot, Spot{m, s0}, Spot{n, s}, g)
          (%q : {Found(Con{s0, r}, m, k) == Some{_} : May()};
            %Equal.sym(Bool, F.At(len(xs), m, k), True{}, (%Equal.sym(Spot, Spot{m, s0}, Spot{n, s}, q) : K.Yes(F.At(len(Xs(Spot.s(_))), Spot.n(_), k)); h)) : {Bool.pick(May(), _, Some{Spot{m, s0}}, Found(r, m1, k)) == Some{Spot{m, s0}} : May()}; {==}),
        g => found.next(r, m, k, s0, n, s, room, found.same(r, m1, i, k, n, s, K.and.r(F.Room(len(xs), m), F.Room(Total(r), F.Up(len(xs), m)), (%F.room.app(len(xs), Total(r), m) : K.Yes(_); room)), g, h)))(e)

# The two lookups
# ---------------

# what a walk asks of a ref: the file, and the number of its first item
def Near(m: Tb.M(R.Ref)) -> Maybe<&2, K.P2(U32, U32)>:
  match m:
    case None{}:
      None{}
    case Some{R.Ref{f, _, _, first}}:
      Some{(f, first)}

def Spot.of(n: U32, m: Tb.M(R.Scan)) -> May():
  match m:
    case None{}:
      None{}
    case Some{s}:
      Some{Spot{n, s}}

def Look(p: Maybe<&2, K.P2(U32, U32)>, t: T.Tab<R.Scan>) -> May():
  match p:
    case None{}:
      None{}
    case Some{(f, n)}:
      Spot.of(n, T.Tab.get(R.Scan, t, f))

def Else(a: May(), b: May()) -> May():
  match a:
    case None{}:
      b
    case Some{s}:
      Some{s}

# whether the file of a ref is before the file f
def Old(p: Maybe<&2, K.P2(U32, U32)>, f: U32) -> Bool:
  match p:
    case None{}:
      True{}
    case Some{(g, _)}:
      U32.is_lt(g, f)

def near.stays(xs: Items(), +f: U32, +n: U32, +end: U32, +i: U32, +k: U32, +d: Tb.M(R.Ref), h: {Near(d) == Some{(f, n)} : Maybe<&2, K.P2(U32, U32)>})
  -> {Near(F.See(R.Ref, Refs(xs, f, n, end), i, k, d)) == Some{(f, n)} : Maybe<&2, K.P2(U32, U32)>}:
  match xs:
    case Nil{}:
      h
    case Con{I.Item{+at, _}, +r}:
      near.stays(r, f, n, end, U32.add(i, 1), k, Bool.pick(Tb.M(R.Ref), U32.is_eq(i, k), Some{R.Ref{f, at, R.Items.next(r, end), n}}, d),
        By.bool(U32.is_eq(i, k), c => {Near(Bool.pick(Tb.M(R.Ref), c, Some{R.Ref{f, at, R.Items.next(r, end), n}}, d)) == Some{(f, n)} : Maybe<&2, K.P2(U32, U32)>}, {==}, h))

# a new file does not change the lookup of an old ref
def look.old(p: Maybe<&2, K.P2(U32, U32)>, +t: T.Tab<R.Scan>, +f: U32, +s: R.Scan, h: K.Yes(Old(p, f))) -> {Look(p, Tb.Put(R.Scan, t, f, Some{s})) == Look(p, t) : May()}:
  match p:
    case None{}:
      {==}
    case Some{(+g, +n)}:
      -t1 = T.Tab.get(R.Scan, t, g)
      %Equal.sym(Tb.M(R.Scan), T.Tab.get(R.Scan, Tb.Put(R.Scan, t, f, Some{s}), g), Bool.pick(Tb.M(R.Scan), U32.is_eq(f, g), Some{s}, t1), Tb.get.set(R.Scan, t, f, g, Some{s})) : {Spot.of(n, _) == Spot.of(n, t1) : May()}
      %Equal.sym(Bool, U32.is_eq(f, g), False{}, Q.eq.sym(g, f, False{}, Q.lt.ne(g, f, h))) : {Spot.of(n, Bool.pick(Tb.M(R.Scan), _, Some{s}, t1)) == Spot.of(n, t1) : May()}
      {==}

def old.next(p: Maybe<&2, K.P2(U32, U32)>, +f: U32, l: K.Yes(U32.is_lt(f, 4294967295)), h: K.Yes(Old(p, f))) -> K.Yes(Old(p, U32.add(f, 1))):
  match p:
    case None{}:
      {==}
    case Some{(+g, _)}:
      Q.lt.trans(g, f, U32.add(f, 1), h, F.next(f, l))

def ok.room(fs: Scans(), +f: U32, +n: U32, +h: K.Yes(Ok(fs, f, n))) -> K.Yes(F.Room(Total(fs), n)):
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{_, _, _, +xs, _}, +r}:
      +t2 = F.Up(len(xs), n)
      +t1 = F.Room(len(xs), n)
      +q = Ok(r, U32.add(f, 1), t2)
      +g = K.and.r(U32.is_lt(f, 4294967295), Bool.and(t1, q), h)
      %Equal.sym(Bool, F.Room(Nat.add(len(xs), Total(r)), n), Bool.and(t1, F.Room(Total(r), t2)), F.room.app(len(xs), Total(r), n)) : K.Yes(_)
      K.and.i(t1, F.Room(Total(r), t2), K.and.l(t1, q, g), ok.room(r, U32.add(f, 1), t2, K.and.r(t1, q, g)))

def look.is(fs: Scans(), +f: U32, +n: U32, +r: T.Tab<R.Ref>, +t: T.Tab<R.Scan>, +k: U32, +h: K.Yes(Ok(fs, f, n)), +old: K.Yes(Old(Near(T.Tab.get(R.Ref, r, k)), f)))
  -> {Look(Near(T.Tab.get(R.Ref, F.Fill(R.Ref, Rows(fs, f, n), n, r), k)), F.Fill(R.Scan, Somes(fs), f, t)) == Else(Found(fs, n, k), Look(Near(T.Tab.get(R.Ref, r, k)), t)) : May()}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +xs, +end}, +q}:
      -t8 = K.P2(U32, U32)
      +t4 = Refs(xs, f, n, end)
      +t9 = F.Fill(R.Ref, t4, n, r)
      +t3 = T.Tab.get(R.Ref, r, k)
      -t7 = Look(Near(t3), t)
      +s : R.Scan = R.Scan{p, ns, al, xs, end}
      +f1 = U32.add(f, 1)
      +n1 = F.Up(len(xs), n)
      +t11 = Rows(q, f1, n1)
      -t10 = Bool.and(F.Room(len(xs), n), Ok(q, f1, n1))
      -t5 = Found(q, n1, k)
      +r1 = t9
      -t6 = T.Tab.get(R.Ref, r1, k)
      +t1 = Tb.Put(R.Scan, t, f, Some{s})
      -t2 = Look(Near(T.Tab.get(R.Ref, F.Fill(R.Ref, t11, n1, r1), k)), F.Fill(R.Scan, Somes(q), f1, t1))
      +l = K.and.l(U32.is_lt(f, 4294967295), t10, h)
      +g = K.and.r(F.Room(len(xs), n), Ok(q, f1, n1), K.and.r(U32.is_lt(f, 4294967295), t10, h))
      %Equal.sym(T.Tab<R.Ref>, F.Fill(R.Ref, K.app(Tb.M(R.Ref), t4, t11), n, r), F.Fill(R.Ref, t11, n1, r1), rows.cut(xs, f, end, t11, n, r)) :
        {Look(Near(T.Tab.get(R.Ref, _, k)), F.Fill(R.Scan, Somes(q), f1, t1)) == Else(Bool.pick(May(), F.At(len(xs), n, k), Some{Spot{n, s}}, t5), t7) : May()}
      By.bool.of(F.At(len(xs), n, k), c => {t2 == Else(Bool.pick(May(), c, Some{Spot{n, s}}, t5), t7) : May()},
        +e =>
          +w = {(+d : Tb.M(R.Ref) = Some{R.Ref{f, 0, 0, n}}; %Equal.sym(Tb.M(R.Ref), T.Tab.get(R.Ref, t9, k), F.See(R.Ref, t4, n, k, t3), F.get.fill(R.Ref, t4, n, r, k)) : {Near(_) == Some{(f, n)} : Maybe<&2, t8>}; %F.see.in(R.Ref, t4, n, k, d, t3, (%Equal.sym(Nat, F.Len(R.Ref, t4), len(xs), refs.len(xs, f, n, end)) : K.Yes(F.At(_, n, k)); e)) : {Near(_) == Some{(f, n)} : Maybe<&2, t8>}; near.stays(xs, f, n, end, n, k, d, {==})) : {Near(T.Tab.get(R.Ref, t9, k)) == Some{(f, n)} : Maybe<&2, t8>}}
          Equal.trans(May(), t2, Else(t5, Look(Near(t6), t1)), Some{Spot{n, s}},
            look.is(q, f1, n1, r1, t1, k, g, (%Equal.sym(Maybe<&2, t8>, Near(t6), Some{(f, n)}, w) : K.Yes(Old(_, f1)); F.next(f, l))),
            (%Equal.sym(Maybe<&2, t8>, Near(t6), Some{(f, n)}, w) : {Else(t5, Look(_, t1)) == Some{Spot{n, s}} : May()};
              %Equal.sym(May(), t5, None{}, found.none(q, n1, k, F.at.apart(len(xs), Total(q), n, k, ok.room(Con{s, q}, f, n, h), e))) : {Else(_, Look(Some{(f, n)}, t1)) == Some{Spot{n, s}} : May()};
              (%Equal.sym(Tb.M(R.Scan), T.Tab.get(R.Scan, Tb.Put(R.Scan, t, f, Some{s}), f), Bool.pick(Tb.M(R.Scan), U32.is_eq(f, f), Some{s}, T.Tab.get(R.Scan, t, f)), Tb.get.set(R.Scan, t, f, f, Some{s})) : {Spot.of(n, _) == Some{Spot{n, s}} : May()}; %Equal.sym(Bool, U32.is_eq(f, f), True{}, Q.eq.same(f)) : {Spot.of(n, Bool.pick(Tb.M(R.Scan), _, Some{s}, T.Tab.get(R.Scan, t, f))) == Some{Spot{n, s}} : May()}; {==}))),
        +e =>
          +w = F.get.out(R.Ref, t4, n, r, k, (%Equal.sym(Nat, F.Len(R.Ref, t4), len(xs), refs.len(xs, f, n, end)) : K.No(F.At(_, n, k)); e))
          Equal.trans(May(), t2, Else(t5, Look(Near(t6), t1)), Else(t5, t7),
            look.is(q, f1, n1, r1, t1, k, g, (%Equal.sym(Tb.M(R.Ref), t6, t3, w) : K.Yes(Old(Near(_), f1)); old.next(Near(t3), f, l, old))),
            (%Equal.sym(Tb.M(R.Ref), t6, t3, w) : {Else(t5, Look(Near(_), t1)) == Else(t5, t7) : May()};
              %look.old(Near(t3), t, f, s, old) : {Else(t5, Look(Near(t3), t1)) == Else(t5, _) : May()}; {==})))
