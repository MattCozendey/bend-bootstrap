import Base
import ./store.bend as S
import ./read.bend as R
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_out.bend as O
import ./search_run.bend as Sr

# Search: a shorter proof
# =======================
#
# A proof that exists says at each of its places what is proven there. So the search need not find the whole proof again:
# it walks down the old one, and looks at each statement for a proof that is shorter than the part that stands there. What
# it does not find stays as it is, so the result is never longer. Nothing here is trusted (search_kit.bend).

# How long a term is
# ------------------

# what the name of a def or of a label counts: in a source it is about as long as so many other nodes
def NAME() -> U32:
  4

# what the node t counts, with n its first part: a row of successors stands for a pair and a name for each of them
def Cost(+t: U32, +n: U32) -> U32:
  Bool.pick(U32, S.Ref.is(t, S.K.SUC()), U32.mul(U32.min(n, 4096), U32.inc(NAME())),
    Bool.pick(U32, Bool.or(S.Ref.is(t, S.K.REF()), S.Ref.is(t, S.K.LAB())), NAME(), 1))

# what is left of room after the term t, or 0 when it is longer
def Room(n: Nat, q: K.Q, +t: U32, +room: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      +kind = S.Ref.kind(t)
      +has = O.Parts.of(U32.to_nat(kind))
      K.If(K.Q & U32, U32.is_zero(has), q,
        q => (q, U32.sub(U32.max(room, Cost(t, 0)), Cost(t, 0))),
        q => K.Row(K.Q & U32, q, t, q => _ => +a => +b => +c =>
        +cost = Cost(t, a)
        K.If(K.Q & U32, U32.is_le(room, cost), q,
          q => (q, 0),
          q => +left = U32.sub(room, cost)
          K.On(K.Q & U32, K.If(K.Q & U32, U32.is_zero(U32.and(has, 1)), q, q => (q, left), q => Room(p, q, a, left)), q => +left =>
          K.On(K.Q & U32, K.If(K.Q & U32, U32.is_zero(U32.and(has, 2)), q, q => (q, left), q => Room(p, q, b, left)), q => +left =>
          K.If(K.Q & U32, U32.is_zero(U32.and(has, 4)), q, q => (q, left), q => Room(p, q, c, left)))))))

# the longest term that is counted
def MOST() -> U32:
  1000000

def Length(q: K.Q, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, Room(4096n, q, t, MOST()), q => +left =>
  (q, U32.sub(MOST(), left)))

# A proof of one goal
# -------------------

# the moves of the search for one goal, which ends where a search for a hole would go one level deeper
def Seek.go(n: Nat, x: Sr.Told) -> K.Q & U32:
  match n x:
    case _ Sr.Told{Sr.Search{q, _, _, _, _}, 1, b}:
      (q, b)
    case 1n++p Sr.Told{Sr.Search{q, Sr.Go.fail{}, Nil{}, _, _}, _, _}:
      (q, 0)
    case 1n++p Sr.Told{Sr.Search{q, +go, +fs, +d, +t}, _, _}:
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, U32.is_zero(left), q,
        q => (q, 0),
        q => Seek.go(p, Sr.Tick(Sr.Search{q, go, fs, d, t}))))
    case _ Sr.Told{Sr.Search{q, _, _, _, _}, _, _}:
      (q, 0)

# the depths from d on, n of them
def Seek.deep(n: Nat, q: K.Q, +g: G.Goal, +d: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n+p:
      K.On(K.Q & U32, Seek.go(100000n, Sr.Search.at(q, Sr.Go.enter{g, d}, Nil{}, d, Sr.Goal.type(g))), q => +r =>
      K.If(K.Q & U32, K.is_some(r), q,
        q => (q, r),
        q => Seek.deep(p, q, g, U32.inc(d))))

# the steps for one goal
def SEEK() -> U32:
  5000

# r, when it is a proof of g that is shorter than len
def Seek.short(q: K.Q, +g: G.Goal, +r: U32, +len: U32) -> K.Q & U32:
  match g:
    case G.Goal{+vs, +t, _, +new}:
      K.On(K.Q & U32, Room(4096n, q, r, len), q => +room =>
      K.If(K.Q & U32, U32.is_zero(room), q,
        q => (q, 0),
        q => K.On(K.Q & U32, G.Vars.check(q, vs, new, r, t), q => +ok =>
        (q, Bool.pick(U32, U32.is_eq(ok, 1), r, 0)))))

# a proof of the goal g that is shorter than len, or 0. What a search made that gave nothing is forgotten
def Seek(q: K.Q, +g: G.Goal, +len: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.used(q), q => +mark =>
  K.On(K.Q & U32, K.Q.left(q), q => +all =>
  +part = U32.min(all, SEEK())
  K.On(K.Q & U32, Seek.deep(3n, K.Q.fuel(q, part), g, 0), q => +r =>
  K.On(K.Q & U32, K.If(K.Q & U32, U32.is_zero(r), q, q => (q, 0), q => Seek.short(q, g, r, len)), q => +r =>
  K.On(K.Q & U32, K.Q.left(q), q => +left =>
  q = K.Q.fuel(q, U32.sub(all, U32.sub(part, left)))
  K.If(K.Q & U32, Bool.or(U32.is_zero(r), U32.is_zero(left)), q,
    q => (K.Q.back(q, mark), 0),
    q => (q, r)))))))

# Goals
# -----

def Goal.with(+g: G.Goal, t: U32) -> G.Goal:
  match g:
    case G.Goal{vs, _, as, new}:
      G.Goal{vs, t, as, new}

# g for the type t, with one variable more
def Goal.bind(g: G.Goal, +t: U32, +a: U32, +u: U32) -> G.Goal:
  match g:
    case G.Goal{vs, _, as, +new}:
      G.Goal{Con{G.V{S.Ref.free(new), a, u, 0, 0}, vs}, t, as, U32.inc(new)}

def Goal.vars(g: G.Goal) -> List<&2, G.V>:
  match g:
    case G.Goal{vs, _, _, _}:
      vs

# the variable of a binder at g
def Goal.fresh(g: G.Goal) -> U32:
  S.Ref.free(Sr.Goal.level(g))

# Types
# -----

# the type of a call of a def or of a variable, or 0
def Ty(n: Nat, q: K.Q, +vs: List<&2, G.V>, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, S.Ref.is(t, S.K.REF()), q,
        q => K.Type.of(K.Q & U32, q, S.Ref.at(t), q => +y => (q, y)),
        q => K.If(K.Q & U32, S.Ref.is(t, S.K.FVR()), q,
          q => (q, G.V.type(G.Vars.get(vs, t))),
          q => K.If(K.Q & U32, Bool.not(K.is_call(t)), q,
            q => (q, 0),
            q => K.Row(K.Q & U32, q, t, q => _ => +f => +x => _ =>
            K.On(K.Q & U32, Ty(p, q, vs, f), q => +y =>
            K.If(K.Q & U32, U32.is_zero(y), q,
              q => (q, 0),
              q => K.On(K.Q & U32, K.Q.weak(q, y), q => +w =>
              K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.ALL())), q,
                q => (q, 0),
                q => K.Row(K.Q & U32, q, w, q => _ => _ => +b => _ =>
                K.Q.inst(q, b, Con{x, Nil{}}))))))))))

# 1 when the type y is a statement: an equation, for all that comes before it, or a pair of statements. Any proof of one will
# do, but a program or a type has no other in its place. l: the next level
def Proves(n: Nat, q: K.Q, +y: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.On(K.Q & U32, K.Q.weak(q, y), q => +w =>
      K.If(K.Q & U32, S.Ref.is(w, S.K.EQL()), q,
        q => (q, 1),
        q => +all = S.Ref.is(w, S.K.ALL())
        K.If(K.Q & U32, Bool.not(Bool.or(all, S.Ref.is(w, S.K.SIG()))), q,
          q => (q, 0),
          q => K.Row(K.Q & U32, q, w, q => _ => +a => +b => _ =>
          K.On(K.Q & U32, K.If(K.Q & U32, all, q, q => (q, 1), q => Proves(p, q, a, l)), q => +one =>
          K.If(K.Q & U32, U32.is_zero(one), q,
            q => (q, 0),
            q => K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +z =>
            Proves(p, q, z, U32.inc(l)))))))))

def Q.all(q: K.Q, +u: U32, +a: U32, +b: U32) -> K.Q & U32:
  K.Q.two(q, S.K.ALL(), R.Bound.mask(u, b), a, b, 1)

# the type of the function on the two parts of a pair, for one of the type ∀u:(Σr:a.c).b on the pair. l: the next level
def Q.fields(q: K.Q, +u: U32, +r: U32, +a: U32, +c: U32, +b: U32, +l: U32) -> K.Q & U32:
  +x = S.Ref.free(l)
  +y = S.Ref.free(U32.inc(l))
  K.On(K.Q & U32, K.Q.tup(q, r, x, y), q => +z =>
  K.On(K.Q & U32, K.Q.inst(q, b, Con{z, Nil{}}), q => +t =>
  K.On(K.Q & U32, K.Q.pick(q, t, y), q => +t =>
  K.On(K.Q & U32, K.Q.inst(q, c, Con{x, Nil{}}), q => +d =>
  K.On(K.Q & U32, Q.all(q, u, d, t), q => +t =>
  K.On(K.Q & U32, K.Q.pick(q, t, x), q => +t =>
  Q.all(q, S.Quan.fld(r, u), a, t)))))))

def Q.erase(q: K.Q, +ks: U32, +k: U32) -> K.Q & U32:
  match q:
    case K.Q{s, m}:
      K.Q.of(S.Labels.erase(s, ks, k), m)

# x, a shorter e of the type y, where the core reads the type from the term: with its type when it does not say it, and e
# when that is not shorter
def Said(q: K.Q, +e: U32, +x: U32, +y: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.or(U32.is_eq(x, e), Bool.or(K.is_call(x), S.Ref.is(x, S.K.REF()))), q,
    q => (q, x),
    q => K.On(K.Q & U32, K.Q.ann(q, x, y), q => +z =>
    K.On(K.Q & U32, Length(q, e), q => +len =>
    K.On(K.Q & U32, Room(4096n, q, z, len), q => +room =>
    (q, Bool.pick(U32, U32.is_zero(room), e, z))))))

# The parts of a proof
# --------------------

# a proof t of g, or none when t is 0
type Part is Data:
  Part{g: G.Goal, t: U32}

def Part.none() -> Part:
  Part{G.Goal{Nil{}, 0, Nil{}, 0}, 0}

def Part.term(x: Part) -> U32:
  match x:
    case Part{_, t}:
      t

def Part.goal(x: Part) -> G.Goal:
  match x:
    case Part{g, _}:
      g

# the parts of a proof that are proofs, at most two
type Parts is Type:
  Parts{q: K.Q, one: Part, two: Part}

def Parts.on(-R: Type, x: Parts, f: K.Q -> Part -> Part -> R) -> R:
  match x:
    case Parts{q, one, two}:
      f(q, one, two)

def Parts.none(q: K.Q) -> Parts:
  Parts{q, Part.none(), Part.none()}

# what the type of the function or of the equation x is, when it has this kind, or 0
def Ty.kind(q: K.Q, +g: G.Goal, +x: U32, +kind: U32) -> K.Q & U32:
  K.On(K.Q & U32, Ty(256n, q, Goal.vars(g), x), q => +y =>
  K.If(K.Q & U32, U32.is_zero(y), q,
    q => (q, 0),
    q => K.On(K.Q & U32, K.Q.weak(q, y), q => +y =>
    (q, Bool.pick(U32, S.Ref.is(y, kind), y, 0)))))

# the argument x of the type a, when it is a proof
def Part.argument(q: K.Q, +g: G.Goal, +a: U32, +x: U32, +one: Part) -> Parts:
  K.On(Parts, Proves(64n, q, a, Sr.Goal.level(g)), q => +ok =>
  Parts{q, one, Bool.pick(Part, U32.is_eq(ok, 1), Part{Goal.with(g, a), x}, Part.none())})

def Parts.call(q: K.Q, +g: G.Goal, +f: U32, +x: U32) -> Parts:
  K.On(Parts, Ty.kind(q, g, f, S.K.ALL()), q => +y =>
  K.If(Parts, U32.is_zero(y), q, Parts.none,
    q => K.Row(Parts, q, y, q => _ => +a => _ => _ =>
    Part.argument(q, g, a, x, Part{Goal.with(g, y), f}))))

# the equation, and what is left to prove where its sides are one
def Parts.rewrite(q: K.Q, +g: G.Goal, +e: U32, +m: U32, +f: U32) -> Parts:
  K.On(Parts, Ty.kind(q, g, e, S.K.EQL()), q => +y =>
  K.If(Parts, U32.is_zero(y), q, Parts.none,
    q => K.Row(Parts, q, y, q => _ => +a => _ => _ =>
    K.On(Parts, K.Q.inst(q, m, Con{S.RFL(), Con{a, Nil{}}}), q => +z =>
    Parts{q, Part{Goal.with(g, y), e}, Part{Goal.with(g, z), f}}))))

# the value v, and what has a name for it, where its value does not show
def Parts.name(q: K.Q, +g: G.Goal, +w: U32, +u: U32, +v: U32, +f: U32) -> Parts:
  K.On(Parts, Ty(256n, q, Goal.vars(g), v), q => +y =>
  K.If(Parts, U32.is_zero(y), q, Parts.none,
    q => K.On(Parts, K.Q.inst(q, f, Con{Goal.fresh(g), Nil{}}), q => +f =>
    Parts{q, Part{Goal.with(g, y), v}, Part{Goal.bind(g, w, y, u), f}})))

def Parts.pair(q: K.Q, +g: G.Goal, +w: U32, +x: U32, +y: U32) -> Parts:
  K.Row(Parts, q, w, q => _ => +a => +b => _ =>
  K.On(Parts, K.Q.inst(q, b, Con{x, Nil{}}), q => +z =>
  Part.argument(q, g, a, x, Part{Goal.with(g, z), y})))

def Parts.lam(q: K.Q, +g: G.Goal, +w: U32, +u: U32, +f: U32) -> Parts:
  K.Row(Parts, q, w, q => _ => +a => +b => _ =>
  K.On(Parts, K.Q.inst(q, f, Con{Goal.fresh(g), Nil{}}), q => +f =>
  K.On(Parts, K.Q.inst(q, b, Con{Goal.fresh(g), Nil{}}), q => +y =>
  Parts{q, Part{Goal.bind(g, y, a, u), f}, Part.none()})))

# a λ-match on a pair
def Parts.split(q: K.Q, +g: G.Goal, +w: U32, +f: U32) -> Parts:
  K.Row(Parts, q, w, q => +u => +a => +b => _ =>
  K.On(Parts, K.Q.weak(q, a), q => +d =>
  K.If(Parts, Bool.not(S.Ref.is(d, S.K.SIG())), q, Parts.none,
    q => K.Row(Parts, q, d, q => +r => +d1 => +d2 => _ =>
    K.On(Parts, Q.fields(q, u, r, d1, d2, b, Sr.Goal.level(g)), q => +y =>
    Parts{q, Part{Goal.with(g, y), f}, Part.none()})))))

# a λ-match on the label k: its arm h, and the one of the other labels
def Parts.match(q: K.Q, +g: G.Goal, +w: U32, +k: U32, +h: U32, +m: U32) -> Parts:
  K.Row(Parts, q, w, q => +u => +a => +b => _ =>
  K.On(Parts, K.Q.weak(q, a), q => +d =>
  K.If(Parts, Bool.not(S.Ref.is(d, S.K.ENU())), q, Parts.none,
    q => K.On(Parts, K.Q.inst(q, b, Con{S.Ref.lab(k), Nil{}}), q => +y =>
    K.On(Parts, Q.erase(q, d, k), q => +e =>
    K.On(Parts, Q.all(q, u, e, b), q => +z =>
    Parts{q, Part{Goal.with(g, y), h}, Part{Goal.with(g, z), m}}))))))

# the kinds that the walk goes through: 0 a call, 1 a rewrite, 2 a name for a value, 3 a pair, 4 a λ, 5 a λ-match on a pair,
# 6 one on a label, 7 none. w: the weak head of the type of t
def Parts.way(+t: U32, +w: U32) -> Nat:
  +all = S.Ref.is(w, S.K.ALL())
  Bool.pick(Nat, K.is_call(t), 0n,
  Bool.pick(Nat, S.Ref.is(t, S.K.RWT()), 1n,
  Bool.pick(Nat, U32.is_eq(S.Ref.kind(t), 6), 2n,
  Bool.pick(Nat, Bool.and(S.Ref.is(t, S.K.TUP()), S.Ref.is(w, S.K.SIG())), 3n,
  Bool.pick(Nat, Bool.and(S.Ref.is(t, S.K.LAM()), all), 4n,
  Bool.pick(Nat, Bool.and(S.Ref.is(t, S.K.PRJ()), all), 5n,
  Bool.pick(Nat, Bool.and(S.Ref.is(t, S.K.MAT()), all), 6n, 7n)))))))

def Parts.of(way: Nat, q: K.Q, +g: G.Goal, +w: U32, +u: U32, +a: U32, +b: U32, +c: U32) -> Parts:
  match way:
    case 0n:
      Parts.call(q, g, a, b)
    case 1n:
      Parts.rewrite(q, g, a, b, c)
    case 2n:
      Parts.name(q, g, w, u, a, b)
    case 3n:
      Parts.pair(q, g, w, a, b)
    case 4n:
      Parts.lam(q, g, w, u, a)
    case 5n:
      Parts.split(q, g, w, a)
    case 6n:
      Parts.match(q, g, w, a, b, c)
    case _:
      Parts.none(q)

# a rewrite by e2, for e of the type y. By {==} there is nothing to rewrite, when f2 proves the goal as it is
def Made.rewrite(q: K.Q, +g: G.Goal, +y: U32, +e: U32, +m: U32, +e2: U32, +f2: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.If(K.Q & U32, U32.is_eq(e2, S.RFL()), q, q => G.Vars.check(q, Goal.vars(g), Sr.Goal.level(g), f2, Sr.Goal.type(g)), q => (q, 0)), q => +ok =>
  K.If(K.Q & U32, U32.is_eq(ok, 1), q,
    q => (q, f2),
    q => K.On(K.Q & U32, Said(q, e, e2, y), q => +e3 =>
    K.Q.rwt(q, e3, m, f2))))

# the term with the parts a, b and c whose proofs are now x and y (Parts.of). ty: the type of x
def Made.of(way: Nat, q: K.Q, +g: G.Goal, +ty: U32, +u: U32, +a: U32, +b: U32, +c: U32, +x: U32, +y: U32) -> K.Q & U32:
  match way:
    case 0n:
      K.Q.app(q, u, x, Bool.pick(U32, U32.is_zero(y), b, y))
    case 1n:
      Made.rewrite(q, g, ty, a, b, x, y)
    case 2n:
      K.On(K.Q & U32, K.Q.pick(q, y, Goal.fresh(g)), q => +f =>
      K.On(K.Q & U32, Said(q, a, x, ty), q => +v =>
      K.Q.two(q, 6, u, v, f, 1)))
    case 3n:
      K.Q.tup(q, u, Bool.pick(U32, U32.is_zero(y), a, y), x)
    case 4n:
      K.Q.abst(q, u, x, Goal.fresh(g))
    case 5n:
      K.Q.prj(q, x)
    case _:
      K.Q.mat(q, a, x, y)

# The walk
# --------

# no goal is asked for a part of this length: a name and one argument are not longer
def SMALL() -> U32:
  6

# so many terms that nothing needs are forgotten. What is known of the others goes with them, so fewer are not worth it
def WASTE() -> U32:
  65536

# a shorter proof than t of the statement g, whose weak head is w, or 0. Of a call that still is a function, only the whole
# of it is asked for
def Seek.whole(q: K.Q, +g: G.Goal, +t: U32, +w: U32, +len: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.If(K.Q & U32, Bool.and(S.Ref.is(w, S.K.ALL()), K.is_call(t)), q, q => (q, 0), q => Proves(64n, q, w, Sr.Goal.level(g))), q => +ok =>
  K.If(K.Q & U32, U32.is_eq(ok, 1), q, q => Seek(q, g, len), q => (q, 0)))

# t, a proof of g, with each part that has a shorter proof in its place. A part whose type is not known stays. When no part
# has one, what was made to see that is forgotten, or the types on the way to each part would fill the store
def Cut(n: Nat, q: K.Q, +g: G.Goal, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, t)
    case 1n++p:
      K.On(K.Q & U32, K.Q.used(q), q => +mark =>
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.On(K.Q & U32, Length(q, t), q => +len =>
      K.If(K.Q & U32, Bool.or(U32.is_zero(left), U32.is_le(len, SMALL())), q,
        q => (q, t),
        q => K.On(K.Q & U32, K.Q.weak(q, Sr.Goal.type(g)), q => +w =>
        K.On(K.Q & U32, Seek.whole(q, g, t, w, len), q => +r =>
        +way = Bool.pick(Nat, K.is_some(r), 7n, Parts.way(t, w))
        K.Row(K.Q & U32, q, t, q => +u => +a => +b => +c =>
        Parts.on(K.Q & U32, Parts.of(way, q, g, w, u, a, b, c), q => +one => +two =>
        K.If(K.Q & U32, U32.is_zero(Part.term(one)), q,
          q => (q, Bool.pick(U32, U32.is_zero(r), t, r)),
          q => K.On(K.Q & U32, Cut(p, q, Part.goal(one), Part.term(one)), q => +x =>
          K.On(K.Q & U32, K.If(K.Q & U32, U32.is_zero(Part.term(two)), q, q => (q, 0), q => Cut(p, q, Part.goal(two), Part.term(two))), q => +y =>
          +same = Bool.and(Bool.and(U32.is_eq(x, Part.term(one)), U32.is_eq(y, Part.term(two))), Bool.not(U32.is_eq(x, S.RFL())))
          K.If(K.Q & U32, same, q,
            q => K.On(K.Q & U32, K.Q.used(q), q => +used =>
            K.If(K.Q & U32, U32.is_lt(U32.add(mark, WASTE()), used), q,
              q => (K.Q.back(q, mark), t),
              q => (q, t))),
            q => Made.of(way, q, g, Sr.Goal.type(Part.goal(one)), u, a, b, c, x, y)))))))))))))

# The hole
# --------

# A shorter body of the type t than old, or 0. place: that of the last law that it may use. The hole itself is no law here
def Shorter(q: K.Q, +place: U32, +t: U32, +old: U32) -> K.Q & U32:
  q = K.Q.set(K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, K.Reg.root(), 0), K.Reg.place(), place), K.Reg.self(), 0), K.Reg.first(), 0), K.Reg.deep(), 0)
  K.On(K.Q & U32, Length(q, old), q => +len =>
  K.On(K.Q & U32, Cut(4096n, q, G.Goal{Nil{}, t, Nil{}, 0}, old), q => +v =>
  K.On(K.Q & U32, Room(4096n, q, v, len), q => +room =>
  (q, Bool.pick(U32, U32.is_zero(room), 0, v)))))
