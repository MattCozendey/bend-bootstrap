import Base
import ./store.bend as S
import ./read.bend as R
import ./search_kit.bend as K
import ./search_class.bend as Cl
import ./search_goal.bend as G

# Laws
# ====
#
# The laws of the book by the heads of their sides, the ways in which a side is a node of the classes, and a law
# with its premises filled. Nothing here is trusted (search_kit.bend).
#
# A law stays a term of the book: under its binders, a parameter is an index. So a match makes no term.

# a law, or a hypothesis: the term e has the type t, with n binders before the equation c. self: 1 for the hole
type Rule is Data:
  Rule{e: U32, t: U32, c: U32, n: U32, self: U32}

# the nodes of the parameters, the last one first; 0 for one that is not known. Each way is one of these
type Ways is Type:
  Ways{q: K.Q, ws: List<&2, List<&2, U32>>}

# what to match: the pattern p with the class of the node x; or its parts u, a and b with those of the nodes of a
# ring from x on, until end
type Work is Data:
  Work.at{p: U32, x: U32}
  Work.node{p: U32, x: U32}
  Work.ring{p: U32, x: U32, end: U32, out: List<&2, List<&2, U32>>, m: Nat}

# a law on its arguments. t: 0 when it has none. es: the arguments, the last one first
type Filled is Type:
  Filled{q: K.Q, t: U32, es: List<&2, U32>}

def Ways.on(-R: Type, r: Ways, k: K.Q -> List<&2, List<&2, U32>> -> R) -> R:
  match r:
    case Ways{q, ws}:
      k(q, ws)

def Filled.on(-R: Type, r: Filled, k: K.Q -> U32 -> List<&2, U32> -> R) -> R:
  match r:
    case Filled{q, t, es}:
      k(q, t, es)

# The book
# --------

# the name of the def that t is a call of, or 0
def Head(n: Nat, q: K.Q, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, K.is_call(t), q,
        q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
        Head(p, q, f)),
        q => (q, Bool.pick(U32, S.Ref.is(t, S.K.REF()), S.Ref.at(t), 0)))

# under the binders of the type t. n: how many there were
type Under is Type:
  Under{q: K.Q, t: U32, n: U32}

def Under.on(-R: Type, r: Under, k: K.Q -> U32 -> U32 -> R) -> R:
  match r:
    case Under{q, t, n}:
      k(q, t, n)

def Under.of(n: Nat, q: K.Q, +t: U32, +c: U32) -> Under:
  match n:
    case 0n:
      Under{q, t, c}
    case 1n++p:
      K.If(Under, S.Ref.is(t, S.K.ALL()), q,
        q => K.Row(Under, q, t, q => _ => _ => +b => _ =>
        Under.of(p, q, b, U32.inc(c))),
        q => Under{q, t, c})

# the free variables that Under.eql puts for n binders, the last one first
def Under.vars(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n++p:
      Con{S.Ref.free(U32.add(8000000, U32.from_nat(p))), Under.vars(p)}

def Under.close(vs: List<&2, U32>, q: K.Q, +t: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, t)
    case Con{+v, rest}:
      K.On(K.Q & U32, K.Q.pick(q, t, v), q => +b =>
      K.On(K.Q & U32, K.Q.two(q, S.K.ALL(), R.Bound.mask(1, b), S.EMPTY(), b, 1), q => +r =>
      Under.close(rest, q, r)))

# the same, and when a call is there that is an equation, the equation
def Under.eql(q: K.Q, +t: U32) -> Under:
  Under.on(Under, Under.of(1024n, q, t, 0), q => +c => +n =>
  K.If(Under, Bool.not(Bool.or(K.is_call(c), S.Ref.is(c, S.K.REF()))), q,
    q => Under{q, c, n},
    q => +vs: List<&2, U32> = Under.vars(U32.to_nat(n))
    K.On(Under, K.Q.inst(q, c, vs), q => +o =>
    K.On(Under, K.Q.weak(q, o), q => +w =>
    K.If(Under, Bool.not(S.Ref.is(w, S.K.EQL())), q,
      q => Under{q, c, n},
      q => K.On(Under, Under.close(vs, q, w), q => +r =>
      Under.of(U32.to_nat(n), q, r, 0)))))))

# the type t with c under its binders
def Under.with(n: Nat, q: K.Q, +t: U32, +c: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, c)
    case 1n+p:
      K.If(K.Q & U32, Bool.not(S.Ref.is(t, S.K.ALL())), q,
        q => (q, c),
        q => K.Row(K.Q & U32, q, t, q => +u => +a => +b => _ =>
        K.On(K.Q & U32, Under.with(p, q, b, c), q => +r =>
        K.Q.two(q, S.K.ALL(), R.Bound.mask(S.Quan.of(u), r), a, r, 1))))

# the type t of a hypothesis, with the equation that it gives
def Type.eql(q: K.Q, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(S.Ref.is(t, S.K.ALL())), q,
    q => (q, t),
    q => Under.on(K.Q & U32, Under.eql(q, t), q => +c => +n =>
    Under.with(U32.to_nat(n), q, t, c)))

def Entry(+i: U32, f: U32) -> U32:
  U32.add(U32.add(524288, U32.shln(i, 4n)), f)

# The far chain of a head: its laws in the order in which they were put, so the earliest ones (the library) first, by
# field 7 of each entry. The near chain (field 2) has the latest ones first. Each entry keeps the first entry of the far
# chain of its head (field 8) and how many entries the head has (field 9), so the head's latest entry knows both
def Far.put(q: K.Q, +next: U32, +j: U32) -> K.Q:
  K.If(K.Q, U32.is_zero(next), q,
    q => K.Q.set(K.Q.set(q, Entry(j, 8), j), Entry(j, 9), 1),
    q => K.On(K.Q, K.Q.get(q, Entry(next, 8)), q => +first =>
    K.On(K.Q, K.Q.get(q, Entry(next, 9)), q => +n =>
    K.Q.set(K.Q.set(K.Q.set(q, Entry(next, 7), j), Entry(j, 8), first), Entry(j, 9), U32.inc(n)))))

# the mask of the signature of a class (Sig.own of search_class.bend) that a node needs to be the pattern t. A closed
# pattern is compared by its value (Ways.closed), so it needs none
def Pattern.sig(q: K.Q, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.and(K.is_call(t), Bool.not(S.Ref.is_closed(t))), q,
    q => K.On(K.Q & U32, Head(1024n, q, t), q => +h =>
    (q, Bool.pick(U32, U32.is_zero(h), Cl.Sig.any(), Cl.Sig.bit(h)))),
    q => K.If(K.Q & U32, Bool.or(S.Ref.is_closed(t), Bool.not(S.Ref.is(t, S.K.TUP()))), q,
      q => (q, Cl.Sig.any()),
      q => K.Row(K.Q & U32, q, t, q => _ => +a => _ => _ =>
      (q, Bool.pick(U32, S.Ref.is(a, S.K.LAB()), Cl.Sig.bit(S.Ref.at(a)), Cl.Sig.any())))))

# the masks of the last three arguments of the call t, the last one first, from the field f on; a closed call is compared
# by its value, so it needs none
def Index.args(n: Nat, q: K.Q, +j: U32, +f: U32, +t: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, Bool.or(S.Ref.is_closed(t), Bool.not(K.is_call(t))), q,
        q => q,
        q => K.Row(K.Q, q, t, q => _ => +g => +y => _ =>
        K.On(K.Q, Pattern.sig(q, y), q => +m =>
        Index.args(p, K.Q.set(q, Entry(j, f), m), j, U32.inc(f), g))))

# the masks that a goal needs for the law of the end c (Chain of search_way.bend): its left side (field 10), its right
# side (11), the end itself (12), and the last three arguments of the left side, or of the end (13 to 15)
def Index.sigs(q: K.Q, +j: U32, +c: U32) -> K.Q:
  K.On(K.Q, Pattern.sig(q, c), q => +m =>
  +any = Cl.Sig.any()
  q = K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, Entry(j, 12), m), Entry(j, 13), any), Entry(j, 14), any), Entry(j, 15), any)
  K.If(K.Q, Bool.not(S.Ref.is(c, S.K.EQL())), q,
    q => Index.args(3n, K.Q.set(K.Q.set(q, Entry(j, 10), m), Entry(j, 11), any), j, 13, c),
    q => K.Row(K.Q, q, c, q => _ => +a => +b => _ =>
    K.On(K.Q, Pattern.sig(q, a), q => +ma =>
    K.On(K.Q, Pattern.sig(q, b), q => +mb =>
    Index.args(3n, K.Q.set(K.Q.set(q, Entry(j, 10), ma), Entry(j, 11), mb), j, 13, a))))))

# 1 when a mask of the entry asks for nothing or meets the signature s
def Entry.meets(q: K.Q, +i: U32, +f: U32, +s: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.get(q, Entry(i, f)), q => +m =>
  (q, Bool.pick(U32, Bool.and(Bool.not(U32.is_eq(m, Cl.Sig.any())), U32.is_zero(U32.and(m, s))), 0, 1)))

# whether the goal of the sides x and y may be the end of the law of the entry i, by the signatures (Sig.of of
# search_class.bend) of x and y (y: 0 for a goal that is no equation), and those of the arguments of x (Args.of)
def Entry.fits(q: K.Q, +i: U32, +y: U32, +sx: U32, +sy: U32, +sa: U32, +sb: U32, +sc: U32) -> K.Q & U32:
  K.On(K.Q & U32, Entry.meets(q, i, Bool.pick(U32, U32.is_zero(y), 12, 10), sx), q => +fx =>
  K.On(K.Q & U32, Entry.meets(q, i, 11, Bool.pick(U32, U32.is_zero(y), Cl.Sig.any(), sy)), q => +fy =>
  K.On(K.Q & U32, Entry.meets(q, i, 13, sa), q => +fa =>
  K.On(K.Q & U32, Entry.meets(q, i, 14, sb), q => +fb =>
  K.On(K.Q & U32, Entry.meets(q, i, 15, sc), q => +fc =>
  (q, U32.and(U32.and(fx, fy), U32.and(fa, U32.and(fb, fc)))))))))

# the law k of the place place, under the head h
# side: the pattern, which is under more binders less than the equation
def Index.put(q: K.Q, +h: U32, +k: U32, +place: U32, +c: U32, +n: U32, +side: U32, +more: U32) -> K.Q:
  K.On(K.Q, K.Q.get(q, K.Reg.laws()), q => +i =>
  K.If(K.Q, Bool.or(U32.is_zero(h), U32.is_lt(65000, i)), q,
    q => q,
    q => +j = U32.inc(i)
    K.On(K.Q, K.Q.get(q, U32.add(262144, h)), q => +next =>
    q = K.Q.set(K.Q.set(K.Q.set(q, Entry(j, 0), k), Entry(j, 1), c), Entry(j, 2), next)
    q = K.Q.set(K.Q.set(K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, Entry(j, 3), n), Entry(j, 4), place), Entry(j, 5), side), Entry(j, 6), more), U32.add(262144, h), j), K.Reg.laws(), j)
    Far.put(Index.sigs(q, j, c), next, j))))

# the law k by the sides of its premises, for a law that says of a variable what it is. left: the binders of t
def Index.when(m: Nat, q: K.Q, +t: U32, +k: U32, +place: U32, +c: U32, +n: U32, +left: U32) -> K.Q:
  match m:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, Bool.not(S.Ref.is(t, S.K.ALL())), q,
        q => q,
        q => K.Row(K.Q, q, t, q => _ => +x => +rest => _ =>
        K.If(K.Q, Bool.not(S.Ref.is(x, S.K.EQL())), q,
          q => Index.when(p, q, rest, k, place, c, n, U32.sub(left, 1)),
          q => K.Row(K.Q, q, x, q => _ => +a => +b => _ =>
          K.On(K.Q, Head(1024n, q, a), q => +h =>
          K.On(K.Q, Head(1024n, q, b), q => +g =>
          Index.when(p, Index.put(Index.put(q, h, k, place, c, n, a, left), g, k, place, c, n, b, left), rest, k, place, c, n, U32.sub(left, 1))))))))

# the side a of an equation under n binders, evaluated; 0 when this has the same head
def Side.norm(q: K.Q, +a: U32, +n: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(K.is_call(a)), q,
    q => (q, 0),
    q => +vs: List<&2, U32> = Under.vars(U32.to_nat(n))
    K.On(K.Q & U32, K.Q.inst(q, a, vs), q => +o =>
    K.On(K.Q & U32, K.Q.norm(q, o), q => +w =>
    K.On(K.Q & U32, Head(1024n, q, a), q => +h =>
    K.On(K.Q & U32, Head(1024n, q, w), q => +g =>
    K.If(K.Q & U32, Bool.or(U32.is_zero(g), U32.is_eq(g, h)), q,
      q => (q, 0),
      q => # the equation of w with itself, back under the binders
      K.On(K.Q & U32, K.Q.eql(q, w, w, S.EMPTY()), q => +e =>
      K.On(K.Q & U32, Under.close(vs, q, e), q => +r =>
      Under.on(K.Q & U32, Under.of(U32.to_nat(n), q, r, 0), q => +c => _ =>
      K.Row(K.Q & U32, q, c, q => _ => +x => _ => _ =>
      (q, x)))))))))))

# the law also by its evaluated side a
def Index.norm(q: K.Q, +k: U32, +place: U32, +c: U32, +n: U32, +a: U32) -> K.Q:
  K.On(K.Q, K.Q.used(q), q => +had =>
  K.On(K.Q, Side.norm(q, a, n), q => +y =>
  K.On(K.Q, K.Q.keep(q, y, had), q => +x =>
  K.If(K.Q, U32.is_zero(x), q,
    q => q,
    q => K.On(K.Q, Head(1024n, q, x), q => +h =>
    Index.put(q, h, k, place, c, n, x, 0))))))

# what the index has the end c of a law by: all of it, or the left side of an equation
def End.first(q: K.Q, +c: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(S.Ref.is(c, S.K.EQL())), q,
    q => (q, c),
    q => K.Row(K.Q & U32, q, c, q => _ => +a => _ => _ =>
    (q, a)))

# the steps for the index of one law
def STEPS() -> U32:
  10000

# the def k, whose place is place, by the sides of the equation that its type ends in, or by the end itself. The defs come in the order of the book. What the
# index has of it stays when a new check begins, and the other terms go
def Index.def(q: K.Q, +k: U32, +place: U32) -> K.Q:
  K.On(K.Q, K.Q.used(K.Q.fuel(q, STEPS())), q => +had =>
  K.Type.of(K.Q, q, k, q => +t =>
  Under.on(K.Q, Under.eql(q, t), q => +d => +n =>
  K.On(K.Q, K.Q.keep(q, d, had), q => +c =>
  K.If(K.Q, Bool.or(U32.is_zero(c), S.Ref.is(c, S.K.TYP())), q,
    q => K.Q.stay(q),
    q => K.If(K.Q, Bool.not(S.Ref.is(c, S.K.EQL())), q,
      q => K.On(K.Q, Head(1024n, q, c), q => +h =>
      K.Q.stay(Index.put(q, h, k, place, c, n, c, 0))),
      q => K.Row(K.Q, q, c, q => _ => +a => +b => _ =>
      K.On(K.Q, Head(1024n, q, a), q => +h =>
      K.On(K.Q, Head(1024n, q, b), q => +g =>
      q = Index.norm(Index.norm(q, k, place, c, n, b), k, place, c, n, a)
      q = Index.put(Index.put(q, h, k, place, c, n, a, 0), g, k, place, c, n, b, 0)
      K.If(K.Q, Bool.or(S.Ref.is(a, S.K.VAR()), S.Ref.is(b, S.K.VAR())), q,
        q => K.Q.stay(Index.when(1024n, q, t, k, place, c, n, n)),
        q => K.Q.stay(q)))))))))))

# Matching
# --------

# Bool 0: the way has another value for the index; 1: it has x now
type Bound is Type:
  Bound{q: K.Q, ok: U32, w: List<&2, U32>}

def Bound.on(-R: Type, r: Bound, k: K.Q -> U32 -> List<&2, U32> -> R) -> R:
  match r:
    case Bound{q, ok, w}:
      k(q, ok, w)

def Way.bind(w: List<&2, U32>, q: K.Q, +i: U32, +x: U32) -> Bound:
  match w:
    case Nil{}:
      Bound{q, 0, Nil{}}
    case Con{+y, +rest}:
      K.If(Bound, U32.is_zero(i), q,
        q => K.On(Bound, Cl.Same(q, x, y), q => +same =>
        Bound{q, Bool.pick(U32, U32.is_zero(y), 1, same), Con{Bool.pick(U32, U32.is_zero(y), x, y), rest}}),
        q => Bound.on(Bound, Way.bind(rest, q, U32.sub(i, 1), x), q => +ok => +more =>
        Bound{q, ok, Con{y, more}}))

def Ways.bind(ws: List<&2, List<&2, U32>>, q: K.Q, +i: U32, +x: U32) -> Ways:
  match ws:
    case Nil{}:
      Ways{q, Nil{}}
    case Con{+w, rest}:
      Ways.on(Ways, Ways.bind(rest, q, i, x), q => +more =>
      Bound.on(Ways, Way.bind(w, q, i, x), q => +ok => +w2 =>
      K.If(Ways, U32.is_eq(ok, 1), q,
        q => Ways{q, Con{w2, more}},
        q => Ways{q, more})))

def Ways.keep(q: K.Q, +ok: U32, +ws: List<&2, List<&2, U32>>) -> Ways:
  Ways{q, Bool.pick(List<&2, List<&2, U32>>, U32.is_eq(ok, 1), ws, Nil{})}

# a closed pattern is of the class of x
def Ways.closed(q: K.Q, +p: U32, +x: U32, +ws: List<&2, List<&2, U32>>) -> Ways:
  K.On(Ways, Cl.Find(q, p), q => +y =>
  K.If(Ways, K.is_some(y), q,
    q => K.On(Ways, Cl.Same(q, x, y), q => +ok =>
    Ways.keep(q, ok, ws)),
    q => K.On(Ways, K.Q.norm(q, p), q => +v =>
    K.On(Ways, Cl.Find(q, v), q => +z =>
    K.On(Ways, Cl.Same(q, x, z), q => +ok =>
    Ways.keep(q, ok, ws))))))

# the quantity of the node x, of the key key, and the nodes of its two parts, when it is of the kind k: a call (1) or a
# tuple (13); else no nodes. The parts of a constant of the book (Is.constant of search_class.bend) become nodes here,
# when a pattern asks for them
type Parts is Type:
  Parts{q: K.Q, u: U32, a: U32, b: U32}

def Parts.on(-R: Type, r: Parts, k: K.Q -> U32 -> U32 -> U32 -> R) -> R:
  match r:
    case Parts{q, u, a, b}:
      k(q, u, a, b)

def Parts.of(q: K.Q, +x: U32, +key: U32, +k: U32) -> Parts:
  K.If(Parts, U32.is_eq(U32.shrn(key, 2n), k), q,
    q => K.On(Parts, Cl.Node.get(q, x, 10), q => +a =>
    K.On(Parts, Cl.Node.get(q, x, 11), q => +b =>
    Parts{q, U32.and(key, 3), a, b})),
    q => K.On(Parts, Cl.Node.term(q, x), q => +c =>
    K.If(Parts, Bool.not(Bool.and(Bool.and(U32.is_eq(k, 13), U32.is_zero(key)), S.Ref.is(c, S.K.TUP()))), q,
      q => Parts{q, 0, 0, 0},
      q => K.Row(Parts, q, c, q => +u => +a => +b => _ =>
      K.On(Parts, Cl.Add(64n, q, a), q => +na =>
      K.On(Parts, Cl.Add(64n, q, b), q => +nb =>
      Parts{q, u, na, nb}))))))

# at most 6 ways
def WAYS() -> Nat:
  6n

# the ways ws that go on so that the pattern is the node, up to the classes. The work grows fast with the depth of the
# pattern and the size of the classes, so it ends when no step is left
def Match(n: Nat, q: K.Q, work: Work, +ws: List<&2, List<&2, U32>>) -> Ways:
  match n work:
    case 0n _:
      Ways{q, Nil{}}
    case 1n++p Work.at{+t, +x}:
      K.If(Ways, Bool.or(List.is_empty(&2, List<&2, U32>, ws), U32.is_zero(x)), q,
        q => Ways{q, Nil{}},
        q => K.If(Ways, S.Ref.is_closed(t), q,
          q => Ways.closed(q, t, x, ws),
          q => K.If(Ways, S.Ref.is(t, S.K.VAR()), q,
            q => Ways.bind(ws, q, S.Ref.at(t), x),
            q => Match(p, q, Work.ring{t, x, x, Nil{}, 48n}, ws))))
    case 1n++p Work.ring{+t, +x, +end, +out, 0n}:
      Ways{q, out}
    case 1n++p Work.ring{+t, +x, +end, +out, 1n++m}:
      K.On(Ways, K.Q.left(q), q => +left =>
      K.If(Ways, U32.is_zero(left), q,
        q => Ways{q, out},
        q => Ways.on(Ways, Match(p, q, Work.node{t, x}, ws), q => +more =>
        K.On(Ways, Cl.Node.get(K.Q.tick(q), x, 2), q => +next =>
        +all = List.take(&2, List<&2, U32>, List.append(&2, List<&2, U32>, more, out), WAYS())
        K.If(Ways, U32.is_eq(next, end), q,
          q => Ways{q, all},
          q => Match(p, q, Work.ring{t, next, end, all, m}, ws))))))
    case 1n++p Work.node{+t, +x}:
      K.On(Ways, Cl.Node.get(q, x, 9), q => +key =>
      +kind = U32.shrn(key, 2n)
      K.If(Ways, Bool.or(K.is_call(t), S.Ref.is(t, S.K.TUP())), q,
        q => K.Row(Ways, q, t, q => +u => +f => +y => _ =>
        Parts.on(Ways, Parts.of(q, x, key, Bool.pick(U32, K.is_call(t), 1, 13)), q => +v => +a => +b =>
        K.If(Ways, Bool.or(Bool.not(U32.is_eq(u, v)), Bool.or(K.is_none(a), K.is_none(b))), q,
          q => Ways{q, Nil{}},
          q => Ways.on(Ways, Match(p, q, Work.at{f, a}, ws), q => +ws2 =>
          Match(p, q, Work.at{y, b}, ws2))))),
        q => K.If(Ways, Bool.and(S.Ref.is(t, S.K.SUC()), U32.is_eq(kind, 14)), q,
          q => K.Row(Ways, q, t, q => _ => +k => +y => _ =>
          K.On(Ways, Cl.Node.get(q, x, 10), q => +j =>
          K.On(Ways, Cl.Node.get(q, x, 11), q => +b =>
          K.If(Ways, U32.is_lt(j, k), q,
            q => Ways{q, Nil{}},
            q => K.If(Ways, U32.is_eq(j, k), q,
              q => Match(p, q, Work.at{y, b}, ws),
              q => K.On(Ways, Cl.Node.term(q, b), q => +z =>
              K.On(Ways, K.Q.suc(q, U32.sub(j, k), z), q => +r =>
              K.On(Ways, Cl.Add(64n, q, r), q => +c =>
              Match(p, q, Work.at{y, c}, ws))))))))),
          q => Ways{q, Nil{}})))

# Premises
# --------

# a variable of the context whose type converts with t, in at most most steps for each one, or 0
def Fact.of(vs: List<&2, G.V>, q: K.Q, +l: U32, +t: U32, +most: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, 0)
    case Con{G.V{+v, +a, +u, _, _}, +rest}:
      K.If(K.Q & U32, U32.is_zero(u), q,
        q => Fact.of(rest, q, l, t, most),
        q => K.On(K.Q & U32, K.Within(q, most, q => K.Q.conv(q, l, a, t)), q => +ok =>
        K.If(K.Q & U32, U32.is_eq(ok, 1), q,
          q => (q, v),
          q => Fact.of(rest, q, l, t, most))))

def Fact(q: K.Q, +vs: List<&2, G.V>, +l: U32, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.get(q, K.Reg.first()), q => +first =>
  K.On(K.Q & U32, K.Q.get(q, Bool.pick(U32, U32.is_eq(first, 1), K.Reg.near(), K.Reg.conv())), q => +most =>
  Fact.of(vs, q, l, t, most)))

# a term of the type t from the classes and the context, or 0
def Premise(q: K.Q, +vs: List<&2, G.V>, +l: U32, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
  K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.EQL())), q,
    q => Fact(q, vs, l, t),
    q => K.Row(K.Q & U32, q, w, q => _ => +a => +b => +d =>
    K.On(K.Q & U32, Cl.Put(q, a), q => +x =>
    K.On(K.Q & U32, Cl.Put(q, b), q => +y =>
    q = Cl.Close(q)
    K.On(K.Q & U32, Cl.Same(q, x, y), q => +same =>
    K.If(K.Q & U32, U32.is_eq(same, 1), q,
      q => K.On(K.Q & U32, Cl.Equal(q, x, y, d), q => +r =>
      K.Q.ann(q, r, t)),
      q => Fact(q, vs, l, t))))))))

# whether the variable x is a part of the argument i
def Is.part(v: G.V, +i: U32) -> Bool:
  match v:
    case G.V{_, _, _, org, sub}:
      Bool.and(U32.is_eq(org, i), U32.is_eq(sub, 1))

def First(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, _}:
      x

# the type of a parameter, when its node x is not known
def Need.type(q: K.Q, +x: U32, +a: U32, es: List<&2, U32>) -> K.Q & U32:
  K.If(K.Q & U32, K.is_some(x), q,
    q => (q, 0),
    q => K.Q.inst(q, a, es))

# the term of the node x, or one of the type t
def Need(q: K.Q, vs: List<&2, G.V>, +l: U32, +x: U32, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, K.is_some(x), q,
    q => Cl.Node.term(q, x),
    q => Premise(q, vs, l, t))

# down after the argument e of the number i and the quantity u, or 2 when e may not be there. as: the arguments of the hole
# as they are known, the last one first
def Arg.down(q: K.Q, +vs: List<&2, G.V>, +as: List<&2, U32>, +u: U32, +e: U32, +i: U32, +down: U32) -> K.Q & U32:
  K.If(K.Q & U32, U32.is_eq(down, 1), q,
    q => (q, 1),
    q => +own = First(List.drop(&2, U32, List.reverse(&2, U32, as), U32.to_nat(U32.sub(i, 1))))
    K.If(K.Q & U32, Bool.or(U32.is_zero(u), U32.is_eq(own, e)), q,
      q => (q, 0),
      q => (q, Bool.pick(U32, Is.part(G.Vars.get(vs, e), i), 1, 2))))

# the arguments xs (nodes, the first one first) for the function f of the type t. es: the ones before them, the last
# one first. A call of the hole itself goes down on the arguments as of the hole: down is 1 when an argument did, and
# also when it is not the hole. i: the number of the argument
def Fill(xs: List<&2, U32>, q: K.Q, +vs: List<&2, G.V>, +l: U32, +t: U32, +f: U32, +es: List<&2, U32>, as: List<&2, U32>, +i: U32, +down: U32) -> Filled:
  match xs as:
    case Nil{} _:
      Filled{q, Bool.pick(U32, U32.is_eq(down, 1), f, 0), es}
    case Con{+x, +rest} as:
      +as2 = as
      K.Row(Filled, q, t, q => +u => +a => +b => _ =>
      K.On(Filled, Need.type(q, x, a, es), q => +ty =>
      K.On(Filled, Need(q, vs, l, x, ty), q => +e =>
      K.If(Filled, U32.is_zero(e), q,
        q => Filled{q, 0, es},
        q => +same = Bool.or(U32.is_zero(u), U32.is_eq(First(as2), e))
        +ok = Bool.or(U32.is_eq(down, 1), Bool.or(same, Is.part(G.Vars.get(vs, e), i)))
        K.If(Filled, Bool.not(ok), q,
          q => Filled{q, 0, es},
          q => K.On(Filled, K.Q.app(q, u, f, e), q => +g =>
          Fill(rest, q, vs, l, b, g, Con{e, es}, List.drop(&2, U32, as2, 1n), U32.inc(i), Bool.pick(U32, Bool.and(U32.is_zero(down), same), 0, 1))))))))
