import Base
import ../../Book/impl.bend as Bk
import ../../Book/proofs/view_term.bend as Vt
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../live.bend as Lv

# Terms that a run may go into
# ============================
#
# The live check of src/Theory/live.bend reads a guard, which only matters to a call of a def
# from its own body. Here alive is the rest of the check, with no guard: each live call names a
# def of the book, each binder allows the uses of its variable, and each live variable is one
# that the flags allow. A term that passes the live check is alive, an alive term passes it
# outside of the book, and an alive term stays alive when closed terms are put in.

# Alive
# -----

# b, when a part of the quantity q is live
def Quan.when(q: Bk.Quan, b: Bool) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      True{}
    case _:
      b

# the flag of the variable i: True past the end
def Flags.at(G: List<&2, Bool>, i: Nat) -> Bool:
  match G i:
    case Nil{} _:
      True{}
    case Con{b, _} 0n:
      b
    case Con{_, rest} 1n+j:
      Flags.at(rest, j)

# the book has a def of the name k
def Book.has(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bool:
  K.Maybe.is(Nat, Lv.Book.index(ds, k))

def Term.alive(t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>) -> Bool:
  match t:
    case Bk.Term.Var{i}:
      Flags.at(G, i)
    case Bk.Term.Ref{k}:
      Book.has(ds, k)
    case Bk.Term.Ann{+z0, _}:
      Term.alive(z0, ds, G)
    case Bk.Term.Let{+z0, +z1, +z2}:
      Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})))
    case Bk.Term.Min{+z0, +z1}:
      Bool.and(Term.alive(z0, ds, G), Term.alive(z1, ds, G))
    case Bk.Term.Lam{+z0, +z1}:
      Bool.and(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, G}))
    case Bk.Term.App{+z0, +z1, +z2}:
      Bool.and(Term.alive(z1, ds, G), Quan.when(z0, Term.alive(z2, ds, G)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, G))
    case Bk.Term.Prj{+z0}:
      Term.alive(z0, ds, G)
    case Bk.Term.Mat{_, +z1, +z2}:
      Bool.and(Term.alive(z1, ds, G), Term.alive(z2, ds, G))
    case Bk.Term.Rwt{+z0, _, +z2}:
      Bool.and(Term.alive(z0, ds, G), Term.alive(z2, ds, G))
    case _:
      True{}

# Flags
# -----

# G with the variable i off
def Flags.off(G: List<&2, Bool>, i: Nat) -> List<&2, Bool>:
  match G i:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{False{}, rest}
    case Con{b, rest} 1n+j:
      Con{b, Flags.off(rest, j)}

def Flags.all(G: List<&2, Bool>) -> Bool:
  match G:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(b, Flags.all(rest))

def all.at(G: List<&2, Bool>, i: Nat, h: {Flags.all(G) == True{} : Bool}) -> {Flags.at(G, i) == True{} : Bool}:
  match G i:
    case Nil{} _:
      {==}
    case Con{+b, +rest} 0n:
      K.and.l(b, Flags.all(rest), h)
    case Con{+b, +rest} 1n+j:
      all.at(rest, j, K.and.r(b, Flags.all(rest), h))

def off.at(G: List<&2, Bool>, i: Nat, j: Nat, n: {Lv.Term.uses.var(Nat.is_eq(i, j)) == 0n : Nat}, h: {Flags.at(G, j) == True{} : Bool}) -> {Flags.at(Flags.off(G, i), j) == True{} : Bool}:
  match G i j:
    case Nil{} _ _:
      {==}
    case Con{_, _} 0n 0n:
      K.zero.succ({False{} == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, n))
    case Con{_, _} 0n 1n+k:
      h
    case Con{_, _} 1n+l 0n:
      h
    case Con{_, rest} 1n+l 1n+k:
      off.at(rest, l, k, n, h)

# Parts
# -----

def when.map(q: Bk.Quan, -a: Bool, -b: Bool, h: {Quan.when(q, a) == True{} : Bool}, f: @y: {a == True{} : Bool} -> {b == True{} : Bool}) -> {Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f(h)
    case Bk.Quan.Q2{}:
      f(h)

def when.off(q: Bk.Quan, -a: Bool, -b: Bool, -n: Nat, m: {Lv.Nat.when(Ev.Quan.live(q), u => n) == 0n : Nat}, h: {Quan.when(q, a) == True{} : Bool}, f: @x: {n == 0n : Nat} -> @y: {a == True{} : Bool} -> {b == True{} : Bool}) -> {Quan.when(q, b) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f(m, h)
    case Bk.Quan.Q2{}:
      f(m, h)

def add.zero.l(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      K.zero.succ({1n+p == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def add.zero.r(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      h
    case 1n+p:
      K.zero.succ({b == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def and.map(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {Bool.and(a, b) == True{} : Bool}, f: @+x: {a == True{} : Bool} -> {c == True{} : Bool}, g: @+y: {b == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.and(c, d) == True{} : Bool}:
  K.and.i(c, d, f(K.and.l(a, b, h)), g(K.and.r(a, b, h)))

# More flags on, or an unused variable off
# ----------------------------------------

def alive_all.Goal(ds0: List<&2, Bk.Def>, p: K.P2(List<&2, Bool>, List<&2, Bool>), s: Bk.Term) -> Type:
  @+a0: {Flags.all(K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)) == True{} : Bool} -> @+h0: {Term.alive(s, ds0, K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)) == True{} : Bool} -> {Term.alive(s, ds0, K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)) == True{} : Bool}

def alive_all.Both(ds0: List<&2, Bk.Def>, p: K.P2(List<&2, Bool>, List<&2, Bool>), x: Bk.Term, y: Bk.Term) -> Type:
  @+a0: {Flags.all(K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)) == True{} : Bool} -> @+h0: {Bool.and(Term.alive(x, ds0, K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)), Term.alive(y, ds0, K.p2.fst(List<&2, Bool>, List<&2, Bool>, p))) == True{} : Bool} -> {Bool.and(Term.alive(x, ds0, K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)), Term.alive(y, ds0, K.p2.snd(List<&2, Bool>, List<&2, Bool>, p))) == True{} : Bool}

def alive_all.one(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +x: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, x)) -> alive_all.Goal(ds0, p, x):
  iha(p)

def alive_all.both(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +x: Bk.Term, +y: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, x),
  ihb: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, y)) -> alive_all.Both(ds0, p, x, y):
  +a0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)
    +H0 = K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)
    and.map(Term.alive(x, ds0, G0), Term.alive(y, ds0, G0), Term.alive(x, ds0, H0), Term.alive(y, ds0, H0), h0, l => iha(p, a0, l), r => ihb(p, a0, r))

def alive_all.let(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z2)) -> alive_all.Goal(ds0, p, Bk.Term.Let{z0, z1, z2}):
  +a0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)
    +H0 = K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)
    and.map(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, Con{True{}, G0})), Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds0, H0)), Term.alive(z2, ds0, Con{True{}, H0})), h0, l => l, hr => and.map(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, Con{True{}, G0}), Quan.when(z0, Term.alive(z1, ds0, H0)), Term.alive(z2, ds0, Con{True{}, H0}), hr, l => when.map(z0, Term.alive(z1, ds0, G0), Term.alive(z1, ds0, H0), l, y => iha(p, a0, y)), r => ihb((Con{True{}, G0}, Con{True{}, H0}), a0, r)))

def alive_all.lam(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +z0: Bk.Quan, +z1: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z1)) -> alive_all.Goal(ds0, p, Bk.Term.Lam{z0, z1}):
  +a0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)
    +H0 = K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)
    and.map(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds0, Con{True{}, G0}), Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds0, Con{True{}, H0}), h0, l => l, r => iha((Con{True{}, G0}, Con{True{}, H0}), a0, r))

def alive_all.app(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z2)) -> alive_all.Goal(ds0, p, Bk.Term.App{z0, z1, z2}):
  +a0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)
    +H0 = K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)
    and.map(Term.alive(z1, ds0, G0), Quan.when(z0, Term.alive(z2, ds0, G0)), Term.alive(z1, ds0, H0), Quan.when(z0, Term.alive(z2, ds0, H0)), h0, l => iha(p, a0, l), r => when.map(z0, Term.alive(z2, ds0, G0), Term.alive(z2, ds0, H0), r, y => ihb(p, a0, y)))

def alive_all.tup(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, List<&2, Bool>), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, List<&2, Bool>) -> alive_all.Goal(ds0, env, z2)) -> alive_all.Goal(ds0, p, Bk.Term.Tup{z0, z1, z2}):
  +a0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, List<&2, Bool>, p)
    +H0 = K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)
    and.map(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, G0), Quan.when(z0, Term.alive(z1, ds0, H0)), Term.alive(z2, ds0, H0), h0, l => when.map(z0, Term.alive(z1, ds0, G0), Term.alive(z1, ds0, H0), l, y => iha(p, a0, y)), r => ihb(p, a0, r))

# with all flags on, the flags do not matter
def alive_all(+t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +H: List<&2, Bool>, +a: {Flags.all(H) == True{} : Bool}, +h: {Term.alive(t, ds, G) == True{} : Bool}) -> {Term.alive(t, ds, H) == True{} : Bool}:
  Vt.term.live_ind(~List<&2, Bk.Def>, ~K.P2(List<&2, Bool>, List<&2, Bool>),
    ~alive_all.Goal, ~(_ => p => @+a0: {Flags.all(K.p2.snd(List<&2, Bool>, List<&2, Bool>, p)) == True{} : Bool} -> @+h0: {True{} == True{} : Bool} -> {True{} == True{} : Bool}), ~alive_all.Goal, ~alive_all.Both,
    ~(_ => _ => _ => _ => {==}),
    ~(_ => p => i => a0 => _ => all.at(K.p2.snd(List<&2, Bool>, List<&2, Bool>, p), i, a0)),
    ~(_ => _ => _ => _ => h0 => h0),
    ~alive_all.one, ~alive_all.both, ~alive_all.let, ~alive_all.lam, ~alive_all.app, ~alive_all.tup,
    t, ds, (G, H), {==}, a, h)

def alive_off.Goal(ds0: List<&2, Bk.Def>, p: K.P2(List<&2, Bool>, Nat), s: Bk.Term) -> Type:
  @+n0: {Lv.Term.uses(s, K.p2.snd(List<&2, Bool>, Nat, p)) == 0n : Nat} -> @+h0: {Term.alive(s, ds0, K.p2.fst(List<&2, Bool>, Nat, p)) == True{} : Bool} -> {Term.alive(s, ds0, Flags.off(K.p2.fst(List<&2, Bool>, Nat, p), K.p2.snd(List<&2, Bool>, Nat, p))) == True{} : Bool}

def alive_off.Both(ds0: List<&2, Bk.Def>, p: K.P2(List<&2, Bool>, Nat), x: Bk.Term, y: Bk.Term) -> Type:
  @+n0: {Nat.add(Lv.Term.uses(x, K.p2.snd(List<&2, Bool>, Nat, p)), Lv.Term.uses(y, K.p2.snd(List<&2, Bool>, Nat, p))) == 0n : Nat} -> @+h0: {Bool.and(Term.alive(x, ds0, K.p2.fst(List<&2, Bool>, Nat, p)), Term.alive(y, ds0, K.p2.fst(List<&2, Bool>, Nat, p))) == True{} : Bool} -> {Bool.and(Term.alive(x, ds0, Flags.off(K.p2.fst(List<&2, Bool>, Nat, p), K.p2.snd(List<&2, Bool>, Nat, p))), Term.alive(y, ds0, Flags.off(K.p2.fst(List<&2, Bool>, Nat, p), K.p2.snd(List<&2, Bool>, Nat, p)))) == True{} : Bool}

def alive_off.one(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +x: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, x)) -> alive_off.Goal(ds0, p, x):
  iha(p)

def alive_off.both(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +x: Bk.Term, +y: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, x), ihb: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, y)) -> alive_off.Both(ds0, p, x, y):
  +n0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, Nat, p)
    +i0 = K.p2.snd(List<&2, Bool>, Nat, p)
    and.map(Term.alive(x, ds0, G0), Term.alive(y, ds0, G0), Term.alive(x, ds0, Flags.off(G0, i0)), Term.alive(y, ds0, Flags.off(G0, i0)), h0, l => iha(p, add.zero.l(Lv.Term.uses(x, i0), Lv.Term.uses(y, i0), n0), l), r => ihb(p, add.zero.r(Lv.Term.uses(x, i0), Lv.Term.uses(y, i0), n0), r))

def alive_off.let(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z2)) -> alive_off.Goal(ds0, p, Bk.Term.Let{z0, z1, z2}):
  +n0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, Nat, p)
    +i0 = K.p2.snd(List<&2, Bool>, Nat, p)
    and.map(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, Con{True{}, G0})), Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds0, Flags.off(G0, i0))), Term.alive(z2, ds0, Con{True{}, Flags.off(G0, i0)})), h0, l => l, hr => and.map(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, Con{True{}, G0}), Quan.when(z0, Term.alive(z1, ds0, Flags.off(G0, i0))), Term.alive(z2, ds0, Con{True{}, Flags.off(G0, i0)}), hr, l => when.off(z0, Term.alive(z1, ds0, G0), Term.alive(z1, ds0, Flags.off(G0, i0)), Lv.Term.uses(z1, i0), add.zero.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i0)), Lv.Term.uses(z2, 1n+i0), n0), l, x => y => iha(p, x, y)), r => ihb((Con{True{}, G0}, 1n+i0), add.zero.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i0)), Lv.Term.uses(z2, 1n+i0), n0), r)))

def alive_off.lam(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +z0: Bk.Quan, +z1: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z1)) -> alive_off.Goal(ds0, p, Bk.Term.Lam{z0, z1}):
  +n0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, Nat, p)
    +i0 = K.p2.snd(List<&2, Bool>, Nat, p)
    and.map(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds0, Con{True{}, G0}), Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds0, Con{True{}, Flags.off(G0, i0)}), h0, l => l, r => iha((Con{True{}, G0}, 1n+i0), n0, r))

def alive_off.app(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z2)) -> alive_off.Goal(ds0, p, Bk.Term.App{z0, z1, z2}):
  +n0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, Nat, p)
    +i0 = K.p2.snd(List<&2, Bool>, Nat, p)
    and.map(Term.alive(z1, ds0, G0), Quan.when(z0, Term.alive(z2, ds0, G0)), Term.alive(z1, ds0, Flags.off(G0, i0)), Quan.when(z0, Term.alive(z2, ds0, Flags.off(G0, i0))), h0, l => iha(p, add.zero.l(Lv.Term.uses(z1, i0), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, i0)), n0), l), r => when.off(z0, Term.alive(z2, ds0, G0), Term.alive(z2, ds0, Flags.off(G0, i0)), Lv.Term.uses(z2, i0), add.zero.r(Lv.Term.uses(z1, i0), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, i0)), n0), r, x => y => ihb(p, x, y)))

def alive_off.tup(+ds0: List<&2, Bk.Def>, +p: K.P2(List<&2, Bool>, Nat), +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z1),
  ihb: @+env: K.P2(List<&2, Bool>, Nat) -> alive_off.Goal(ds0, env, z2)) -> alive_off.Goal(ds0, p, Bk.Term.Tup{z0, z1, z2}):
  +n0 => +h0 =>
    +G0 = K.p2.fst(List<&2, Bool>, Nat, p)
    +i0 = K.p2.snd(List<&2, Bool>, Nat, p)
    and.map(Quan.when(z0, Term.alive(z1, ds0, G0)), Term.alive(z2, ds0, G0), Quan.when(z0, Term.alive(z1, ds0, Flags.off(G0, i0))), Term.alive(z2, ds0, Flags.off(G0, i0)), h0, l => when.off(z0, Term.alive(z1, ds0, G0), Term.alive(z1, ds0, Flags.off(G0, i0)), Lv.Term.uses(z1, i0), add.zero.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i0)), Lv.Term.uses(z2, i0), n0), l, x => y => iha(p, x, y)), r => ihb(p, add.zero.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i0)), Lv.Term.uses(z2, i0), n0), r))

def alive_off(+t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +i: Nat, +n: {Lv.Term.uses(t, i) == 0n : Nat}, +h: {Term.alive(t, ds, G) == True{} : Bool}) -> {Term.alive(t, ds, Flags.off(G, i)) == True{} : Bool}:
  Vt.term.live_ind(~List<&2, Bk.Def>, ~K.P2(List<&2, Bool>, Nat),
    ~alive_off.Goal, ~(_ => _ => @+n0: {0n == 0n : Nat} -> @+h0: {True{} == True{} : Bool} -> {True{} == True{} : Bool}), ~alive_off.Goal, ~alive_off.Both,
    ~(_ => _ => _ => _ => {==}),
    ~(_ => p => j => n0 => h0 => off.at(K.p2.fst(List<&2, Bool>, Nat, p), K.p2.snd(List<&2, Bool>, Nat, p), j, n0, h0)),
    ~(_ => _ => _ => _ => h0 => h0),
    ~alive_off.one, ~alive_off.both, ~alive_off.let, ~alive_off.lam, ~alive_off.app, ~alive_off.tup,
    t, ds, (G, i), {==}, n, h)
