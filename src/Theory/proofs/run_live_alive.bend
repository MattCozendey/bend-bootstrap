import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./subst.bend as S
import ./meta_subst.bend as MS
import ./free.bend as Fr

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

# d flags that are on
def Flags.on(d: Nat) -> List<&2, Bool>:
  match d:
    case 0n:
      Nil{}
    case 1n+p:
      Con{True{}, Flags.on(p)}

def all.at(G: List<&2, Bool>, i: Nat, h: {Flags.all(G) == True{} : Bool}) -> {Flags.at(G, i) == True{} : Bool}:
  match G i:
    case Nil{} _:
      {==}
    case Con{+b, +rest} 0n:
      K.and.l(b, Flags.all(rest), h)
    case Con{+b, +rest} 1n+j:
      all.at(rest, j, K.and.r(b, Flags.all(rest), h))

def on.all(d: Nat) -> {Flags.all(Flags.on(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      on.all(p)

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

# More flags on, or an unused variable off
# ----------------------------------------

# with all flags on, the flags do not matter
def alive_all(+t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +H: List<&2, Bool>, +a: {Flags.all(H) == True{} : Bool}, +h: {Term.alive(t, ds, G) == True{} : Bool}) -> {Term.alive(t, ds, H) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      all.at(H, z0, a)
    case Bk.Term.Ref{+z0}:
      h
    case Bk.Term.Ann{+z0, +z1}:
      alive_all(z0, ds, G, H, a, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, H)), Term.alive(z2, ds, Con{True{}, H})), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h), K.and.i(Quan.when(z0, Term.alive(z1, ds, H)), Term.alive(z2, ds, Con{True{}, H}), when.map(z0, Term.alive(z1, ds, G), Term.alive(z1, ds, H), K.and.l(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h)), y => alive_all(z1, ds, G, H, a, y)), alive_all(z2, ds, Con{True{}, G}, Con{True{}, H}, a, K.and.r(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h)))))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(Term.alive(z0, ds, H), Term.alive(z1, ds, H), alive_all(z0, ds, G, H, a, K.and.l(Term.alive(z0, ds, G), Term.alive(z1, ds, G), h)), alive_all(z1, ds, G, H, a, K.and.r(Term.alive(z0, ds, G), Term.alive(z1, ds, G), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, H}), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, G}), h), alive_all(z1, ds, Con{True{}, G}, Con{True{}, H}, a, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, G}), h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.and.i(Term.alive(z1, ds, H), Quan.when(z0, Term.alive(z2, ds, H)), alive_all(z1, ds, G, H, a, K.and.l(Term.alive(z1, ds, G), Quan.when(z0, Term.alive(z2, ds, G)), h)), when.map(z0, Term.alive(z2, ds, G), Term.alive(z2, ds, H), K.and.r(Term.alive(z1, ds, G), Quan.when(z0, Term.alive(z2, ds, G)), h), y => alive_all(z2, ds, G, H, a, y)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.and.i(Quan.when(z0, Term.alive(z1, ds, H)), Term.alive(z2, ds, H), when.map(z0, Term.alive(z1, ds, G), Term.alive(z1, ds, H), K.and.l(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, G), h), y => alive_all(z1, ds, G, H, a, y)), alive_all(z2, ds, G, H, a, K.and.r(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, G), h)))
    case Bk.Term.Prj{+z0}:
      alive_all(z0, ds, G, H, a, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.and.i(Term.alive(z1, ds, H), Term.alive(z2, ds, H), alive_all(z1, ds, G, H, a, K.and.l(Term.alive(z1, ds, G), Term.alive(z2, ds, G), h)), alive_all(z2, ds, G, H, a, K.and.r(Term.alive(z1, ds, G), Term.alive(z2, ds, G), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.and.i(Term.alive(z0, ds, H), Term.alive(z2, ds, H), alive_all(z0, ds, G, H, a, K.and.l(Term.alive(z0, ds, G), Term.alive(z2, ds, G), h)), alive_all(z2, ds, G, H, a, K.and.r(Term.alive(z0, ds, G), Term.alive(z2, ds, G), h)))

def alive_off(+t: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +i: Nat, +n: {Lv.Term.uses(t, i) == 0n : Nat}, +h: {Term.alive(t, ds, G) == True{} : Bool}) -> {Term.alive(t, ds, Flags.off(G, i)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      off.at(G, i, z0, n, h)
    case Bk.Term.Ref{+z0}:
      h
    case Bk.Term.Ann{+z0, +z1}:
      alive_off(z0, ds, G, i, n, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, Flags.off(G, i))), Term.alive(z2, ds, Con{True{}, Flags.off(G, i)})), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h), K.and.i(Quan.when(z0, Term.alive(z1, ds, Flags.off(G, i))), Term.alive(z2, ds, Con{True{}, Flags.off(G, i)}), when.off(z0, Term.alive(z1, ds, G), Term.alive(z1, ds, Flags.off(G, i)), Lv.Term.uses(z1, i), add.zero.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i)), Lv.Term.uses(z2, 1n+i), n), K.and.l(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h)), x => y => alive_off(z1, ds, G, i, x, y)), alive_off(z2, ds, Con{True{}, G}, 1n+i, add.zero.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i)), Lv.Term.uses(z2, 1n+i), n), K.and.r(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G}), K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z2, 0n)), Bool.and(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, Con{True{}, G})), h)))))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      K.and.i(Term.alive(z0, ds, Flags.off(G, i)), Term.alive(z1, ds, Flags.off(G, i)), alive_off(z0, ds, G, i, add.zero.l(Lv.Term.uses(z0, i), Lv.Term.uses(z1, i), n), K.and.l(Term.alive(z0, ds, G), Term.alive(z1, ds, G), h)), alive_off(z1, ds, G, i, add.zero.r(Lv.Term.uses(z0, i), Lv.Term.uses(z1, i), n), K.and.r(Term.alive(z0, ds, G), Term.alive(z1, ds, G), h)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      K.and.i(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, Flags.off(G, i)}), K.and.l(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, G}), h), alive_off(z1, ds, Con{True{}, G}, 1n+i, n, K.and.r(Lv.Quan.allows(z0, Lv.Term.uses(z1, 0n)), Term.alive(z1, ds, Con{True{}, G}), h)))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.and.i(Term.alive(z1, ds, Flags.off(G, i)), Quan.when(z0, Term.alive(z2, ds, Flags.off(G, i))), alive_off(z1, ds, G, i, add.zero.l(Lv.Term.uses(z1, i), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, i)), n), K.and.l(Term.alive(z1, ds, G), Quan.when(z0, Term.alive(z2, ds, G)), h)), when.off(z0, Term.alive(z2, ds, G), Term.alive(z2, ds, Flags.off(G, i)), Lv.Term.uses(z2, i), add.zero.r(Lv.Term.uses(z1, i), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, i)), n), K.and.r(Term.alive(z1, ds, G), Quan.when(z0, Term.alive(z2, ds, G)), h), x => y => alive_off(z2, ds, G, i, x, y)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.and.i(Quan.when(z0, Term.alive(z1, ds, Flags.off(G, i))), Term.alive(z2, ds, Flags.off(G, i)), when.off(z0, Term.alive(z1, ds, G), Term.alive(z1, ds, Flags.off(G, i)), Lv.Term.uses(z1, i), add.zero.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i)), Lv.Term.uses(z2, i), n), K.and.l(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, G), h), x => y => alive_off(z1, ds, G, i, x, y)), alive_off(z2, ds, G, i, add.zero.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, i)), Lv.Term.uses(z2, i), n), K.and.r(Quan.when(z0, Term.alive(z1, ds, G)), Term.alive(z2, ds, G), h)))
    case Bk.Term.Prj{+z0}:
      alive_off(z0, ds, G, i, n, h)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.and.i(Term.alive(z1, ds, Flags.off(G, i)), Term.alive(z2, ds, Flags.off(G, i)), alive_off(z1, ds, G, i, add.zero.l(Lv.Term.uses(z1, i), Lv.Term.uses(z2, i), n), K.and.l(Term.alive(z1, ds, G), Term.alive(z2, ds, G), h)), alive_off(z2, ds, G, i, add.zero.r(Lv.Term.uses(z1, i), Lv.Term.uses(z2, i), n), K.and.r(Term.alive(z1, ds, G), Term.alive(z2, ds, G), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.and.i(Term.alive(z0, ds, Flags.off(G, i)), Term.alive(z2, ds, Flags.off(G, i)), alive_off(z0, ds, G, i, add.zero.l(Lv.Term.uses(z0, i), Lv.Term.uses(z2, i), n), K.and.l(Term.alive(z0, ds, G), Term.alive(z2, ds, G), h)), alive_off(z2, ds, G, i, add.zero.r(Lv.Term.uses(z0, i), Lv.Term.uses(z2, i), n), K.and.r(Term.alive(z0, ds, G), Term.alive(z2, ds, G), h)))

