import Base
import ./store.bend as S
import ./search_kit.bend as K
import ./search_class.bend as Cl
import ./search_goal.bend as G
import ./search_law.bend as Lw
import ./rest.bend as Y

# Closure
# =======
#
# A goal from all equations in reach at once: the hypotheses, the values that calls have by evaluation, what two
# equal constructors say, and some rounds of the laws, of the hole itself and of the hypotheses that are functions.
# Nothing here is trusted (search_kit.bend).

# whether a round gave something new
def Reg.more() -> U32:
  10

# e is of {a == b : t}
def Say(q: K.Q, +e: U32, +a: U32, +b: U32, +t: U32) -> K.Q:
  K.On(K.Q, Cl.Put(q, a), q => +x =>
  K.On(K.Q, Cl.Put(q, b), q => +y =>
  K.On(K.Q, Cl.Join(q, x, y, 2, e, t), q => +new =>
  K.If(K.Q, U32.is_eq(new, 1), q,
    q => K.Q.set(q, Reg.more(), 1),
    q => q))))

# Constructors
# ------------

def Q.enum(q: K.Q, t: U32) -> K.Q & U32:
  match q:
    case K.Q{s, m}:
      K.Q.of(S.Labels.erase.enum(S.Labels.put(4, (s, t))), m)

def Q.has(q: K.Q, +ks: U32, k: U32) -> K.Q & U32:
  match q:
    case K.Q{s, m}:
      K.Q.is(S.Labels.has(s, ks, k), m)

# the type of a path between two constructors of the label k, or 0
def Con.type(ls: List<&2, Cl.Link>, q: K.Q, +k: U32) -> K.Q & U32:
  match ls:
    case Nil{}:
      (q, 0)
    case Con{Cl.Link{_, _, +why, _, +t, _}, +rest}:
      K.If(K.Q & U32, Bool.not(U32.is_eq(why, 2)), q,
        q => Con.type(rest, q, k),
        q => K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
        K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.SIG())), q,
          q => Con.type(rest, q, k),
          q => K.Row(K.Q & U32, q, w, q => _ => +a => _ => _ =>
          K.On(K.Q & U32, K.Q.weak(q, a), q => +e =>
          K.If(K.Q & U32, Bool.not(S.Ref.is(e, S.K.ENU())), q,
            q => Con.type(rest, q, k),
            q => K.On(K.Q & U32, Q.has(q, e, k), q => +ok =>
            K.If(K.Q & U32, U32.is_eq(ok, 1), q,
              q => (q, t),
              q => Con.type(rest, q, k)))))))))

# a proof of w from pf: {x == y : d}, two constructors: y has the label k and x another one
def Clash(q: K.Q, +pf: U32, +k: U32, +w: U32) -> K.Q & U32:
  K.On(K.Q & U32, Q.enum(q, 0), q => +unit =>
  K.On(K.Q & U32, K.Q.lam(q, 1, w), q => +h =>
  K.On(K.Q & U32, K.Q.lam(q, 1, unit), q => +m1 =>
  K.On(K.Q & U32, K.Q.lam(q, 1, m1), q => +m2 =>
  K.On(K.Q & U32, K.Q.mat(q, k, h, m2), q => +f =>
  K.On(K.Q & U32, K.Q.prj(q, f), q => +j =>
  K.On(K.Q & U32, K.Q.two(q, S.K.APL(), 1, j, S.Ref.var(1), 0), q => +p =>
  K.Q.rwt(q, pf, p, S.Lab.unit()))))))))

# the function that gives the field of the number n: f, under a match for each field before it
def Field.at(n: Nat, q: K.Q, +f: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, f)
    case 1n++p:
      K.On(K.Q & U32, K.Q.lam(q, 1, f), q => +g =>
      K.On(K.Q & U32, K.Q.prj(q, g), q => +h =>
      Field.at(p, q, h)))

# {a == b : t} for the fields n, from pf: {x == y : d}; both have the label k
def Field.say(q: K.Q, +pf: U32, +d: U32, +k: U32, +n: Nat, +a: U32, +b: U32, +t: U32) -> K.Q:
  K.On(K.Q, K.Q.lam(q, 1, S.Ref.var(1)), q => +f0 =>
  K.On(K.Q, K.Q.lam(q, 1, f0), q => +f1 =>
  K.On(K.Q, K.Q.prj(q, f1), q => +f2 =>
  K.On(K.Q, Field.at(n, q, f2), q => +f =>
  K.On(K.Q, K.Q.lam(q, 1, a), q => +o1 =>
  K.On(K.Q, K.Q.lam(q, 1, o1), q => +o2 =>
  K.On(K.Q, K.Q.mat(q, k, f, o2), q => +m =>
  K.On(K.Q, K.Q.prj(q, m), q => +j =>
  K.On(K.Q, K.Q.two(q, S.K.ALL(), 1, d, t, 1), q => +ty =>
  K.On(K.Q, K.Q.ann(q, j, ty), q => +j2 =>
  K.On(K.Q, K.Q.app(q, 1, j2, S.Ref.var(1)), q => +v =>
  K.On(K.Q, K.Q.three(q, S.K.EQL(), a, v, t, 0), q => +p =>
  K.On(K.Q, K.Q.rwt(q, pf, p, S.RFL()), q => +r =>
  K.On(K.Q, K.Q.eql(q, a, b, t), q => +e =>
  K.On(K.Q, K.Q.ann(q, r, e), q => +z =>
  Say(q, z, a, b, t))))))))))))))))

# the fields u and v of two equal constructors, from the one of the number i on. f: the type of the rest
def Fields.say(n: Nat, q: K.Q, +pf: U32, +d: U32, +k: U32, +i: Nat, +f: U32, +u: U32, +v: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.On(K.Q, K.Q.weak(q, f), q => +w =>
      K.If(K.Q, Bool.or(Bool.not(S.Ref.is(w, S.K.SIG())), Bool.not(Bool.and(S.Ref.is_pair(u), S.Ref.is_pair(v)))), q,
        q => q,
        q => K.Row(K.Q, q, w, q => +r => +t => +g => _ =>
        K.Parts(K.Q, q, u, q => _ => +a => +u2 =>
        K.Parts(K.Q, q, v, q => _ => +b => +v2 =>
        K.On(K.Q, Cl.Find(q, a), q => +x =>
        K.On(K.Q, Cl.Find(q, b), q => +y =>
        K.On(K.Q, Cl.Same(q, x, y), q => +same =>
        K.If(K.Q, Bool.or(U32.is_eq(a, b), U32.is_eq(same, 1)), q,
          q => K.On(K.Q, K.Q.inst(q, g, Con{a, Nil{}}), q => +g2 =>
          Fields.say(p, q, pf, d, k, 1n+i, g2, u2, v2)),
          q => q = Bool.pick(K.Q -> K.Q, U32.is_zero(r), q => q, q => Field.say(q, pf, d, k, i, a, b, t))(q)
          K.If(K.Q, Bool.not(S.Ref.is_closed(g)), q,
            q => q,
            q => Fields.say(p, q, pf, d, k, 1n+i, g, u2, v2)))))))))))

# the nodes x and y are constructors of one class. A proof of w when their labels are not the same
def Meet(q: K.Q, +x: U32, +y: U32, +w: U32) -> K.Q & U32:
  K.On(K.Q & U32, Cl.Node.term(q, x), q => +s =>
  K.On(K.Q & U32, Cl.Node.term(q, y), q => +t =>
  K.If(K.Q & U32, Bool.not(Bool.and(S.Ref.is_pair(s), S.Ref.is_pair(t))), q,
    q => (q, 0),
    q => K.Parts(K.Q & U32, q, s, q => _ => +k => +u =>
    K.Parts(K.Q & U32, q, t, q => _ => +j => +v =>
    K.If(K.Q & U32, Bool.not(Bool.and(S.Ref.is(k, S.K.LAB()), S.Ref.is(j, S.K.LAB()))), q,
      q => (q, 0),
      q => +n = S.Ref.at(k)
      Cl.Links.on(K.Q & U32, Cl.Path(q, x, y), q => +ls =>
      K.On(K.Q & U32, Con.type(ls, q, n), q => +d =>
      K.If(K.Q & U32, U32.is_zero(d), q,
        q => (q, 0),
        q => K.On(K.Q & U32, Cl.Equal(q, x, y, d), q => +e =>
        K.On(K.Q & U32, K.Q.eql(q, s, t, d), q => +ty =>
        K.On(K.Q & U32, K.Q.ann(q, e, ty), q => +pf =>
        K.If(K.Q & U32, Bool.not(U32.is_eq(k, j)), q,
          q => Clash(q, pf, S.Ref.at(j), w),
          q => K.On(K.Q & U32, K.Q.weak(q, d), q => +c =>
          K.Row(K.Q & U32, q, c, q => _ => _ => +b => _ =>
          K.On(K.Q & U32, K.Q.inst(q, b, Con{k, Nil{}}), q => +f =>
          (Fields.say(64n, q, pf, d, n, 0n, f, u, v), 0)))))))))))))))))

# the constructors among the nodes from x on
def Meets(n: Nat, q: K.Q, +x: U32, +most: U32, +w: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, U32.is_lt(most, x), q,
        q => (q, 0),
        q => K.On(K.Q & U32, Cl.Node.root(q, x), q => +r =>
        K.On(K.Q & U32, Cl.Node.get(q, r, 12), q => +c =>
        K.On(K.Q & U32, Cl.Node.term(q, x), q => +t =>
        K.If(K.Q & U32, Bool.or(Bool.or(U32.is_zero(c), U32.is_eq(c, x)), Bool.not(K.is_con(t))), q,
          q => Meets(p, q, U32.inc(x), most, w),
          q => K.On(K.Q & U32, Meet(q, c, x, w), q => +pf =>
          K.If(K.Q & U32, K.is_some(pf), q,
            q => (q, pf),
            q => Meets(p, q, U32.inc(x), most, w))))))))

# Known values
# ------------

# the call of the node x, with a constructor for each argument that is of the class of one
def Known(n: Nat, q: K.Q, +x: U32) -> K.Q & U32:
  match n:
    case 0n:
      Cl.Node.term(q, x)
    case 1n++p:
      K.On(K.Q & U32, Cl.Node.get(q, x, 9), q => +key =>
      K.If(K.Q & U32, Bool.not(U32.is_eq(U32.shrn(key, 2n), 1)), q,
        q => Cl.Node.term(q, x),
        q => K.On(K.Q & U32, Cl.Node.get(q, x, 10), q => +a =>
        K.On(K.Q & U32, Cl.Node.get(q, x, 11), q => +b =>
        K.On(K.Q & U32, Known(p, q, a), q => +f =>
        K.On(K.Q & U32, Cl.Node.root(q, b), q => +r =>
        K.On(K.Q & U32, Cl.Node.get(q, r, 12), q => +c =>
        K.On(K.Q & U32, Cl.Node.term(q, b), q => +t =>
        K.On(K.Q & U32, Cl.Node.term(q, c), q => +v =>
        K.Q.app(q, U32.and(key, 3), f, Bool.pick(U32, Bool.or(K.is_con(t), U32.is_zero(c)), t, v)))))))))))

# the same, and below its other arguments, calls and tuples, each variable of the class of a constructor in its place
# (Reg.subst of search_kit.bend). arg: 0 at the call, 1 at its arguments, 2 below them
def Known.deep(n: Nat, q: K.Q, +x: U32, +arg: U32) -> K.Q & U32:
  match n:
    case 0n:
      Cl.Node.term(q, x)
    case 1n++p:
      K.On(K.Q & U32, Cl.Node.get(q, x, 9), q => +key =>
      +kind = U32.shrn(key, 2n)
      K.On(K.Q & U32, Cl.Node.root(q, x), q => +r =>
      K.On(K.Q & U32, Cl.Node.get(q, r, 12), q => +c =>
      K.On(K.Q & U32, Cl.Node.term(q, x), q => +t =>
      +swap = Bool.and(K.is_some(c), Bool.not(K.is_con(t)))
      K.If(K.Q & U32, Bool.or(Bool.and(U32.is_eq(arg, 1), swap), Bool.and(Bool.and(U32.is_eq(arg, 2), swap), U32.is_zero(key))), q,
        q => Cl.Node.term(q, c),
        q => K.If(K.Q & U32, Bool.not(Bool.or(U32.is_eq(kind, 1), Bool.and(U32.is_eq(kind, 13), U32.is_le(1, arg)))), q,
          q => (q, t),
          q => K.On(K.Q & U32, Cl.Node.get(q, x, 10), q => +a =>
          K.On(K.Q & U32, Cl.Node.get(q, x, 11), q => +b =>
          +inner = Bool.pick(U32, U32.is_zero(arg), 1, 2)
          K.On(K.Q & U32, Known.deep(p, q, a, Bool.pick(U32, U32.is_eq(kind, 1), arg, inner)), q => +f =>
          K.On(K.Q & U32, Known.deep(p, q, b, inner), q => +y =>
          K.On(K.Q & U32, Cl.Node.term(q, a), q => +f0 =>
          K.On(K.Q & U32, Cl.Node.term(q, b), q => +y0 =>
          K.If(K.Q & U32, Bool.and(U32.is_eq(f, f0), U32.is_eq(y, y0)), q,
            q => (q, t),
            q => K.If(K.Q & U32, U32.is_eq(kind, 1), q,
              q => K.Q.app(q, U32.and(key, 3), f, y),
              q => K.Q.tup(q, U32.and(key, 3), f, y)))))))))))))))

def Values(n: Nat, q: K.Q, +x: U32, +most: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, U32.is_lt(most, x), q,
        q => q,
        q => K.On(K.Q, Cl.Node.get(q, x, 13), q => +h =>
        K.On(K.Q, Cl.Node.get(q, x, 9), q => +key =>
        K.If(K.Q, Bool.or(U32.is_zero(h), U32.is_zero(key)), q,
          q => Values(p, q, U32.inc(x), most),
          q => K.On(K.Q, K.Q.get(q, K.Reg.subst()), q => +deep =>
          K.On(K.Q, K.If(K.Q & U32, U32.is_zero(deep), q, q => Known(64n, q, x), q => Known.deep(64n, q, x, 0)), q => +t =>
          K.On(K.Q, Cl.Find(q, t), q => +old =>
          K.If(K.Q, K.is_some(old), q,
            q => Values(p, q, U32.inc(x), most),
            q => K.On(K.Q, Cl.Put(q, t), q => _ =>
            Values(p, K.Q.set(q, Reg.more(), 1), U32.inc(x), most))))))))))

# all that the equations say. x and y: the sides of the goal w, of the type d, or 0. A proof of w, or 0
def Run(n: Nat, q: K.Q, +x: U32, +y: U32, +d: U32, +w: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      q = Cl.Close(K.Q.set(q, Reg.more(), 0))
      K.On(K.Q & U32, Cl.Same(q, x, y), q => +same =>
      K.If(K.Q & U32, U32.is_eq(same, 1), q,
        q => Cl.Equal(q, x, y, d),
        q => K.On(K.Q & U32, K.Q.get(q, K.Reg.nodes()), q => +most =>
        K.On(K.Q & U32, Meets(1024n, q, 1, most, w), q => +pf =>
        K.If(K.Q & U32, K.is_some(pf), q,
          q => (q, pf),
          q => q = Values(1024n, q, 1, most)
          K.On(K.Q & U32, K.Q.get(q, Reg.more()), q => +more =>
          K.If(K.Q & U32, U32.is_zero(more), q,
            q => (q, 0),
            q => Run(p, q, x, y, d, w))))))))

# Rounds of laws
# --------------

# the terms of the nodes; 0 in front when one is not known
def Way.terms(w: List<&2, U32>, q: K.Q) -> G.Terms:
  match w:
    case Nil{}:
      G.Terms{q, Nil{}}
    case Con{+x, rest}:
      G.Terms.on(G.Terms, Way.terms(rest, q), q => +ts =>
      K.On(G.Terms, Cl.Node.term(q, x), q => +t =>
      G.Terms{q, Con{Bool.pick(U32, U32.is_zero(x), 0, t), ts}}))

def Way.is_full.go(w: List<&2, U32>, ok: Bool) -> Bool:
  match w ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{x, rest} True{}: Way.is_full.go(rest, K.is_some(x))

def Way.is_full(w: List<&2, U32>) -> Bool:
  Way.is_full.go(w, True{})

# whether the sides a and b with the values es are of one class already
def Is.old(q: K.Q, full: Bool, +a: U32, +b: U32, +es: List<&2, U32>) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(full), q,
    q => (q, 0),
    q => K.On(K.Q & U32, K.Q.inst(q, a, es), q => +s =>
    K.On(K.Q & U32, K.Q.inst(q, b, es), q => +t =>
    K.On(K.Q & U32, Cl.Find(q, s), q => +x =>
    K.On(K.Q & U32, Cl.Find(q, t), q => +y =>
    Cl.Same(q, x, y))))))

# the law on each way
def Use(ws: List<&2, List<&2, U32>>, q: K.Q, +r: Lw.Rule, +g: G.Goal) -> K.Q:
  match ws r g:
    case Nil{} _ _:
      q
    case Con{+w, +rest} Lw.Rule{+e, +t, +c, +n, +self} G.Goal{+vs, +gt, +args, +new}:
      K.Row(K.Q, q, c, q => _ => +a => +b => +d =>
      G.Terms.on(K.Q, Way.terms(w, q), q => +ts =>
      K.On(K.Q, Is.old(q, Way.is_full(w), a, b, ts), q => +old =>
      K.If(K.Q, U32.is_eq(old, 1), q,
        q => Use(rest, q, Lw.Rule{e, t, c, n, self}, G.Goal{vs, gt, args, new}),
        q => K.On(K.Q, K.Q.get(K.Q.tick(q), K.Reg.room()), q => +room =>
        K.If(K.Q, U32.is_zero(room), q,
          q => q,
          q => q = K.Q.set(q, K.Reg.room(), U32.sub(room, 1))
          Lw.Filled.on(K.Q, Lw.Fill(List.reverse(&2, U32, w), q, vs, new, t, e, Nil{}, List.reverse(&2, U32, args), 1, U32.sub(1, self)), q => +f => +es =>
          K.If(K.Q, U32.is_zero(f), q,
            q => Use(rest, q, Lw.Rule{e, t, c, n, self}, G.Goal{vs, gt, args, new}),
            q => K.On(K.Q, K.Q.inst(q, a, es), q => +x =>
            K.On(K.Q, K.Q.inst(q, b, es), q => +y =>
            K.On(K.Q, K.Q.inst(q, d, es), q => +z =>
            Use(rest, Say(q, f, x, y, z), Lw.Rule{e, t, c, n, self}, G.Goal{vs, gt, args, new}))))))))))))

# the law, whose side p the node x may be
def Ways.pad(ws: List<&2, List<&2, U32>>, +zs: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{List.append(&2, U32, zs, w), Ways.pad(rest, zs)}

# more: how many binders less than the equation p is under
def Try.side(q: K.Q, +r: Lw.Rule, +g: G.Goal, +x: U32, +p: U32, +n: U32, +more: U32) -> K.Q:
  Lw.Ways.on(K.Q, Lw.Match(4096n, q, Lw.Work.node{p, x}, Con{List.replicate(U32, U32.to_nat(U32.sub(n, more)), 0), Nil{}}), q => +ws =>
  Use(Ways.pad(ws, List.replicate(U32, U32.to_nat(more), 0)), q, r, g))

# the same with a side that has the head h
def Try.head(q: K.Q, +r: Lw.Rule, +g: G.Goal, +x: U32, +p: U32, +n: U32, +h: U32) -> K.Q:
  K.On(K.Q, Lw.Head(1024n, q, p), q => +k =>
  K.If(K.Q, Bool.or(Bool.not(U32.is_eq(k, h)), S.Ref.is(p, S.K.VAR())), q,
    q => q,
    q => Try.side(q, r, g, x, p, n, 0)))

def Try(q: K.Q, +r: Lw.Rule, +g: G.Goal, +x: U32, +h: U32) -> K.Q:
  match r:
    case Lw.Rule{+e, +t, +c, +n, +self}:
      K.Row(K.Q, q, c, q => _ => +a => +b => _ =>
      q = Try.head(q, Lw.Rule{e, t, c, n, self}, g, x, a, n, h)
      Try.head(q, Lw.Rule{e, t, c, n, self}, g, x, b, n, h))

# the laws of the entry i and those after it, for the node x
def Laws(n: Nat, q: K.Q, +g: G.Goal, +x: U32, +h: U32, +i: U32, +root: U32, +place: U32, m: Nat, +f: U32) -> K.Q:
  match n m:
    case 0n _:
      q
    case 1n++p 0n:
      q
    case 1n++p 1n++m:
      K.On(K.Q, K.Q.left(q), q => +left =>
      K.If(K.Q, Bool.or(U32.is_zero(i), U32.is_zero(left)), q,
        q => q,
        q => K.On(K.Q, K.Q.get(q, Lw.Entry(i, f)), q => +next =>
        K.On(K.Q, K.Q.get(q, Lw.Entry(i, 4)), q => +at =>
        K.On(K.Q, K.Q.get(q, Lw.Entry(i, 1)), q => +c =>
        K.If(K.Q, Bool.or(U32.is_lt(place, at), Bool.not(S.Ref.is(c, S.K.EQL()))), q,
          q => Laws(p, q, g, x, h, next, root, place, 1n+m, f),
          q => K.On(K.Q, K.Q.get(q, Lw.Entry(i, 0)), q => +k =>
          K.On(K.Q, K.Q.get(q, Lw.Entry(i, 3)), q => +c2 =>
          K.Type.of(K.Q, q, k, q => +t =>
          K.On(K.Q, K.Q.get(K.Q.tick(q), Lw.Entry(i, 5)), q => +side =>
          K.On(K.Q, K.Q.get(q, Lw.Entry(i, 6)), q => +more =>
          q = Try.side(q, Lw.Rule{S.Ref.ref(k), t, c, c2, Bool.pick(U32, U32.is_eq(k, root), 1, 0)}, g, x, side, c2, more)
          Laws(p, q, g, x, h, next, root, place, m, f))))))))))))

# the hypotheses that are functions, for the node x
def Hyps(vs: List<&2, G.V>, q: K.Q, +g: G.Goal, +x: U32, +h: U32) -> K.Q:
  match vs:
    case Nil{}:
      q
    case Con{G.V{+v, +a, +u, _, _}, +rest}:
      K.If(K.Q, Bool.or(U32.is_zero(u), Bool.not(S.Ref.is(a, S.K.ALL()))), q,
        q => Hyps(rest, q, g, x, h),
        q => Lw.Under.on(K.Q, Lw.Under.of(64n, q, a, 0), q => +c => +n =>
        K.If(K.Q, Bool.not(S.Ref.is(c, S.K.EQL())), q,
          q => Hyps(rest, q, g, x, h),
          q => Hyps(rest, Try(q, Lw.Rule{v, a, c, n, 0}, g, x, h), g, x, h))))

def Goal.vars(g: G.Goal) -> List<&2, G.V>:
  match g:
    case G.Goal{vs, _, _, _}:
      vs

# the hypotheses that are functions, for the goal: both sides of one are those of the goal, or have no parameter
def Hyps.goal(vs: List<&2, G.V>, q: K.Q, +g: G.Goal, +x: U32, +y: U32) -> K.Q:
  match vs:
    case Nil{}:
      q
    case Con{G.V{+v, +t, +u, _, _}, +rest}:
      K.If(K.Q, Bool.or(U32.is_zero(u), Bool.not(S.Ref.is(t, S.K.ALL()))), q,
        q => Hyps.goal(rest, q, g, x, y),
        q => Lw.Under.on(K.Q, Lw.Under.of(64n, q, t, 0), q => +c => +n =>
        K.If(K.Q, Bool.not(S.Ref.is(c, S.K.EQL())), q,
          q => Hyps.goal(rest, q, g, x, y),
          q => K.Row(K.Q, q, c, q => _ => +a => +b => _ =>
          +r: Lw.Rule = Lw.Rule{v, t, c, n, 0}
          +none: List<&2, List<&2, U32>> = Con{List.replicate(U32, U32.to_nat(n), 0), Nil{}}
          K.If(K.Q, Bool.and(S.Ref.is_closed(a), S.Ref.is_closed(b)), q,
            q => Hyps.goal(rest, Use(none, q, r, g), g, x, y),
            q => Lw.Ways.on(K.Q, Lw.Match(4096n, q, Lw.Work.at{a, x}, none), q => +w1 =>
            Lw.Ways.on(K.Q, Lw.Match(4096n, q, Lw.Work.at{b, y}, w1), q => +w2 =>
            q = Use(w2, q, r, g)
            Lw.Ways.on(K.Q, Lw.Match(4096n, q, Lw.Work.at{a, y}, none), q => +w3 =>
            Lw.Ways.on(K.Q, Lw.Match(4096n, q, Lw.Work.at{b, x}, w3), q => +w4 =>
            Hyps.goal(rest, Use(w4, q, r, g), g, x, y))))))))))

# the laws for the node x: in the first pass the hole alone
def Laws.at(q: K.Q, +g: G.Goal, +x: U32, +h: U32, +root: U32, +place: U32) -> K.Q:
  K.On(K.Q, K.Q.get(q, K.Reg.first()), q => +first =>
  K.If(K.Q, U32.is_eq(first, 1), q,
    q => K.On(K.Q, K.Q.get(q, K.Reg.self()), q => +c =>
    K.If(K.Q, U32.is_zero(c), q,
      q => q,
      q => K.Type.of(K.Q, q, root, q => +t =>
      K.On(K.Q, K.Q.get(q, U32.add(K.Reg.self(), 1)), q => +n =>
      K.On(K.Q, K.Q.get(q, U32.add(K.Reg.self(), 2)), q => +a =>
      K.On(K.Q, K.Q.get(q, U32.add(K.Reg.self(), 3)), q => +b =>
      +r: Lw.Rule = Lw.Rule{S.Ref.ref(root), t, c, n, 1}
      q = Try.head(Try(q, r, g, x, h), r, g, x, a, n, h)
      Try.head(q, r, g, x, b, n, h))))))),
    q => K.On(K.Q, K.Q.get(q, U32.add(262144, h)), q => +i =>
    K.On(K.Q, K.Q.get(q, Lw.Entry(i, 8)), q => +j =>
    K.On(K.Q, K.Q.get(q, Lw.Entry(i, 9)), q => +n =>
    K.On(K.Q, K.Q.get(q, K.Reg.tries()), q => +tries =>
    # the tries for the latest laws, and, when they do not reach all laws of the head, a quarter more for the earliest
    # ones: the library
    +far = Bool.pick(U32, Bool.and(K.is_some(i), U32.is_lt(tries, n)), U32.min(U32.shrn(tries, 2n), U32.sub(n, tries)), 0)
    Laws(65536n, Laws(65536n, q, g, x, h, i, root, place, U32.to_nat(tries), 2), g, x, h, j, root, place, U32.to_nat(far), 7)))))))

# the laws for each node from x on
def Round(n: Nat, q: K.Q, +g: G.Goal, +x: U32, +most: U32, +root: U32, +place: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, U32.is_lt(most, x), q,
        q => q,
        q => K.On(K.Q, Cl.Node.get(q, x, 13), q => +h =>
        K.On(K.Q, Cl.Node.get(q, x, 9), q => +key =>
        K.If(K.Q, Bool.not(U32.is_eq(U32.shrn(key, 2n), 1)), q,
          q => Round(p, q, g, U32.inc(x), most, root, place),
          q => q = Bool.pick(K.Q -> K.Q, U32.is_zero(h), q => q, q => Laws.at(q, g, x, h, root, place))(q)
          Round(p, Hyps(Goal.vars(g), q, g, x, h), g, U32.inc(x), most, root, place)))))

# n rounds. A proof of the goal, or 0. A round tries the laws on the nodes from from on: the ones that the round before
# made (semi-naive)
def Rounds(n: Nat, q: K.Q, +g: G.Goal, +x: U32, +y: U32, +d: U32, +w: U32, +from: U32) -> K.Q & U32:
  match n:
    case 0n:
      Run(4n, q, x, y, d, w)
    case 1n++p:
      K.On(K.Q & U32, Run(4n, q, x, y, d, w), q => +pf =>
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, Bool.or(K.is_some(pf), U32.is_zero(left)), q,
        q => (q, pf),
        q => K.On(K.Q & U32, K.Q.get(q, K.Reg.nodes()), q => +most =>
        K.On(K.Q & U32, K.Q.get(q, K.Reg.root()), q => +root =>
        K.On(K.Q & U32, K.Q.get(q, K.Reg.place()), q => +place =>
        K.On(K.Q & U32, K.Q.get(q, K.Reg.uses()), q => +uses =>
        q = Hyps.goal(Goal.vars(g), K.Q.set(K.Q.set(q, Reg.more(), 0), K.Reg.room(), uses), g, x, y)
        q = Round(1024n, q, g, from, most, root, place)
        K.On(K.Q & U32, K.Q.get(q, Reg.more()), q => +more =>
        K.If(K.Q & U32, U32.is_zero(more), q,
          q => (q, 0),
          q => Rounds(p, q, g, x, y, d, w, U32.inc(most)))))))))))

# Goals
# -----

# 1 when the variable v is in an argument of the call t that is a call or a tuple
def Below(n: Nat, q: K.Q, +t: U32, +v: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, Bool.not(K.is_call(t)), q,
        q => (q, 0),
        q => K.Row(K.Q & U32, q, t, q => _ => +f => +y => _ =>
        K.On(K.Q & U32, G.Has(q, y, v), q => +has =>
        K.If(K.Q & U32, Bool.and(U32.is_eq(has, 1), Bool.or(K.is_call(y), S.Ref.is_pair(y))), q,
          q => (q, 1),
          q => Below(p, q, f, v)))))

# whether {a == b} says that a variable that is below an argument of the goal w, an equation, is a constructor
def Subst.is(q: K.Q, +a: U32, +b: U32, +w: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(Bool.and(Bool.and(S.Ref.is(a, S.K.FVR()), K.is_con(b)), S.Ref.is(w, S.K.EQL()))), q,
    q => (q, 0),
    q => K.Row(K.Q & U32, q, w, q => _ => +l => +r => _ =>
    K.On(K.Q & U32, Below(64n, q, l, a), q => +x =>
    K.On(K.Q & U32, Below(64n, q, r, a), q => +y =>
    (q, U32.or(x, y))))))

# Reg.subst of search_kit.bend after a hypothesis {a == b}, for the goal w
def Subst.note(q: K.Q, +a: U32, +b: U32, +w: U32) -> K.Q:
  K.On(K.Q, Subst.is(q, a, b, w), q => +x =>
  K.On(K.Q, Subst.is(q, b, a, w), q => +y =>
  K.If(K.Q, U32.is_zero(U32.or(x, y)), q,
    q => q,
    q => K.Q.set(q, K.Reg.subst(), 1))))

# the equations of the context go into the classes. A proof of w, when a variable is of a type with no value, or 0
def Facts(vs: List<&2, G.V>, q: K.Q, +w: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, 0)
    case Con{G.V{+v, +t, +u, _, _}, +rest}:
      K.If(K.Q & U32, U32.is_zero(u), q,
        q => Facts(rest, q, w),
        q => K.On(K.Q & U32, K.Q.weak(q, t), q => +h =>
        K.If(K.Q & U32, S.Ref.is(h, S.K.EQL()), q,
          q => K.Row(K.Q & U32, q, h, q => _ => +a => +b => +d =>
          Facts(rest, Subst.note(Say(q, v, a, b, d), a, b, w), w)),
          q => K.If(K.Q & U32, Bool.and(S.Ref.is(h, S.K.ENU()), U32.is_zero(S.Ref.at(h))), q,
            q => K.Q.app(q, u, S.EFQ(), v),
            q => Facts(rest, q, w)))))

# a proof of the goal with n rounds of laws, or 0. w: the weak head of its type
def Goal.close(q: K.Q, g: G.Goal, +w: U32, +n: Nat) -> K.Q & U32:
  match g:
    case G.Goal{+vs, +t, +args, +new}:
      q = K.Q.set(Cl.Clear(q), K.Reg.subst(), 0)
      K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.EQL())), q,
        q => K.On(K.Q & U32, Lw.Fact(q, vs, new, t), q => +v =>
        K.If(K.Q & U32, K.is_some(v), q,
          q => (q, v),
          q => K.On(K.Q & U32, Facts(vs, q, w), q => +pf =>
          K.If(K.Q & U32, K.is_some(pf), q,
            q => (q, pf),
            q => Rounds(Nat.min(n, 0n), q, G.Goal{vs, t, args, new}, 0, 0, 0, w, 1))))),
        q => K.Row(K.Q & U32, q, w, q => _ => +a => +b => +d =>
        K.On(K.Q & U32, K.Q.get(q, K.Reg.conv()), q => +most =>
        K.On(K.Q & U32, K.Within(q, most, q => K.Q.conv(q, new, a, b)), q => +same =>
        K.If(K.Q & U32, U32.is_eq(same, 1), q,
          q => (q, S.RFL()),
          q => K.On(K.Q & U32, Lw.Fact(q, vs, new, w), q => +v =>
          K.If(K.Q & U32, K.is_some(v), q,
            q => (q, v),
            q => K.On(K.Q & U32, Cl.Put(q, a), q => +x =>
            K.On(K.Q & U32, Cl.Put(q, b), q => +y =>
            K.On(K.Q & U32, Facts(vs, q, w), q => +pf =>
            K.If(K.Q & U32, K.is_some(pf), q,
              q => (q, pf),
              q => Rounds(n, q, G.Goal{vs, t, args, new}, x, y, d, w, 1))))))))))))
