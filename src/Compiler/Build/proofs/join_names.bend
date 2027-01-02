# Build: a joined block names each home that the block names
# ===========================================================
#
# Select joins the blocks of a home, and gives them better codes (Sl.Home.blocks). The walk of a book finds the homes of a
# program by the names in its functions, and a program is closed when it has each home that its
# blocks name. So a home that a block names has to be in the code of the joined block too.
#
# In the code of the block itself (Sl.Join.limit walks and frames can still come) each level is
# an atom: so no case falls out, and the long way of a walk has the rest. The code of a frame
# that comes in place may lose names: it is a block of its own too.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Select/impl.bend as Sl
import ../program.bend as Bp
import ./walk_bare.bend as B
import ./walk_sel.bend as S
import ./recode_names.bend as Rn
import ../../Recode/impl.bend as Rc
import ../../Select/proofs/better.bend as Be
import ../../Flow/spec.bend as Fs
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te
import ../../Drive/proofs/terms.bend as Te2

def join.limit2(c: Fl.Code, n: Nat, env: List<&2, Sl.Sym>, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>) -> Fl.Code:
  Sl.Code.join(Sl.Join.limit(), c, n, env, ks, ws, h, all)

def join.more(x: Fl.Code, +r: Nat, +m: Nat, env: List<&2, Sl.Sym>, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>) -> Fl.Code:
  Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all)

def join.limit(d: Fl.Code, +m: Nat, env: List<&2, Sl.Sym>, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>) -> Fl.Code:
  Sl.Code.join(Sl.Join.limit(), d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)

def Atom.has(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Atom.has(a, s, k)

def Atoms.has(as: List<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Atoms.has(as, s, k)

def Op.has(o: Fl.Op, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Op.has(o, s, k)

def Code.has(c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Code.has(c, s, k)

def or.has(o: Fl.Code, +s: Nt.Side, +k: Fun.Name(), y: Fl.Code) -> Bool:
  Bool.or(Code.has(o, s, k), Code.has(y, s, k))


def has.limit(d: Fl.Code, +n: Nat, env: List<&2, Sl.Sym>, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>, s: Nt.Side, k: Fun.Name()) -> Bool:
  Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k)


def has.join(c: Fl.Code, n: Nat, env: List<&2, Sl.Sym>, ks: List<&2, Sl.Known>, ws: List<&2, Sl.Held>, h: Nt.Home, all: List<&2, Fl.Block>, s: Nt.Side, k: Fun.Name()) -> Bool:
  Code.has(join.limit2(c, n, env, ks, ws, h, all), s, k)

def or.join2(x: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), y: Fl.Code) -> Bool:
  Bool.or(has.limit(x, n, env, ks, ws, h, all, s, k), has.join(y, n, env, ks, ws, h, all, s, k))

def or.join(o: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), y: Fl.Code) -> Bool:
  Bool.or(has.join(o, n, env, ks, ws, h, all, s, k), has.join(y, n, env, ks, ws, h, all, s, k))


def Helds.has(ws: List<&2, Sl.Held>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Sl.Held{f, as}, rest}:
      Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Helds.has(rest, s, k)))

def r.has(d: Fl.Code, s: Nt.Side, k: Fun.Name(), -ws: List<&2, Sl.Held>, q1: K1.Yes(Helds.has(ws, s, k))) -> K1.Yes(Bool.or(Code.has(d, s, k), ( Helds.has(ws, s, k)))):
  Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q1)


def l.has(-d: Fl.Code, -s: Nt.Side, -k: Fun.Name(), -ws: List<&2, Sl.Held>, q2: K1.Yes(Code.has(d, s, k))) -> K1.Yes(Bool.or(Code.has(d, s, k), ( Helds.has(ws, s, k)))):
  Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q2)


# Levels that are atoms
# ---------------------

def Sym.is_atom(y: Sl.Sym) -> Bool:
  match y:
    case Sl.Sym.atom{_}:
      True{}
    case Sl.Sym.ctor{_, _}:
      False{}

def Syms.are_atoms(env: List<&2, Sl.Sym>) -> Bool:
  match env:
    case Nil{}:
      True{}
    case Con{y, rest}:
      Bool.and(Sym.is_atom(y), Syms.are_atoms(rest))

def Sym.atom(y: Sl.Sym) -> Fl.Atom:
  match y:
    case Sl.Sym.atom{a}:
      a
    case Sl.Sym.ctor{_, _}:
      Fl.Atom.imm{Fl.Val.opq{}}

# the atom a in the new code
def At(env: List<&2, Sl.Sym>, a: Fl.Atom) -> Fl.Atom:
  match a:
    case Fl.Atom.imm{_}:
      a
    case Fl.Atom.loc{i}:
      Sym.atom(Te.default.imm(env, i))


def Ats(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{At(env, a), Ats(rest, env)}

def atoms.plain(as: List<&2, Fl.Atom>) -> K1.Yes(Syms.are_atoms(Sl.Syms.atoms(as))):
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      atoms.plain(rest)

def append.plain(env: List<&2, Sl.Sym>, +r: List<&2, Sl.Sym>, +h: K1.Yes(Syms.are_atoms(env)), g: K1.Yes(Syms.are_atoms(r))) -> K1.Yes(Syms.are_atoms(Te.append.of3(env, r))):
  match env:
    case Nil{}:
      g
    case Con{+y, +rest}:
      K1.and.i(Sym.is_atom(y), Syms.are_atoms(Te.append.of3(rest, r)), K1.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h), append.plain(rest, r, K1.and.r(Sym.is_atom(y), Syms.are_atoms(rest), h), g))

def more.plain(+env: List<&2, Sl.Sym>, +r: Nat, +n: Nat, +h: K1.Yes(Syms.are_atoms(env))) -> K1.Yes(Syms.are_atoms(Sl.Syms.more(env, r, n))):
  append.plain(env, Sl.Syms.atoms(Sl.Locs.from(r, n)), h, atoms.plain(Sl.Locs.from(r, n)))

def sym.is(y: Sl.Sym, h: K1.Yes(Sym.is_atom(y))) -> {y == Sl.Sym.atom{Sym.atom(y)} : Sl.Sym}:
  match y:
    case Sl.Sym.atom{_}:
      {==}
    case Sl.Sym.ctor{_, _}:
      K1.ff({y == Te.atom.imm() : Sl.Sym}, h)

def get.plain(env: List<&2, Sl.Sym>, i: Nat, +h: K1.Yes(Syms.are_atoms(env))) -> K1.Yes(Sym.is_atom(Te.default.imm(env, i))):
  match env i:
    case Nil{} _:
      {==}
    case Con{+y, +rest} 0n:
      K1.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h)
    case Con{+y, +rest} 1n+p:
      get.plain(rest, p, K1.and.r(Sym.is_atom(y), Syms.are_atoms(rest), h))

def sym.at(+env: List<&2, Sl.Sym>, a: Fl.Atom, +h: K1.Yes(Syms.are_atoms(env))) -> {Sl.Env.sym(env, a) == Sl.Sym.atom{At(env, a)} : Sl.Sym}:
  match a:
    case Fl.Atom.imm{_}:
      {==}
    case Fl.Atom.loc{+i}:
      sym.is(Te.default.imm(env, i), get.plain(env, i, h))

# so no op comes first
def gots.at(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +n: Nat, +h: K1.Yes(Syms.are_atoms(env))) -> {Sl.Gots.of(as, env, n) == Sl.Got{Ats(as, env), Nil{}, n} : Sl.Got}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Sl.Sym, Sl.Env.sym(env, a), Sl.Sym.atom{At(env, a)}, sym.at(env, a, h)) : {Sl.Got.then(Sl.Sym.got(_, n), m => Sl.Gots.of(rest, env, m)) == Sl.Got{Ats(as, env), Nil{}, n} : Sl.Got}
      %gots.at(rest, env, n, h) : {Sl.Got.before([At(env, a)], Nil{}, Sl.Gots.of(rest, env, n)) == Sl.Got.before([At(env, a)], Nil{}, _) : Sl.Got}
      {==}

# Names
# -----

def atom.keep(a: Fl.Atom, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Atom.has(a, s, k))) -> K1.Yes(Atom.has(At(env, a), s, k)):
  match a:
    case Fl.Atom.imm{_}:
      h
    case Fl.Atom.loc{_}:
      K1.ff(K1.Yes(Atom.has(At(env, a), s, k)), h)

def atoms.keep(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Atoms.has(as, s, k))) -> K1.Yes(Atoms.has(Ats(as, env), s, k)):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      Boo.or.map(Atom.has(a, s, k), Atoms.has(rest, s, k), Atom.has(At(env, a), s, k), Atoms.has(Ats(rest, env), s, k), h, q => atom.keep(a, env, s, k, q), q => atoms.keep(rest, env, s, k, q))

def op.keep(o: Fl.Op, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Op.has(o, s, k))) -> K1.Yes(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k)):
  match o:
    case Fl.Op.tup{_, +a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))
    case Fl.Op.con{+a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))
    case Fl.Op.ctor{_, +as}:
      atoms.keep(as, env, s, k, g)
    case Fl.Op.fun{+f, +as}:
      Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), g, q => q, q => atoms.keep(as, env, s, k, q))
    case Fl.Op.exp{+f, +as}:
      Boo.or.map(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), g, q => q, q => atoms.keep(as, env, s, k, q))
    case Fl.Op.prim{_, +a, +b}:
      K1.ff(K1.Yes(Op.has(Sl.Op.on(o, Ats([a, b], env)), s, k)), g)
    case Fl.Op.pick{_, _, _, +a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))
    case Fl.Op.whole{+x}:
      atom.keep(x, env, s, k, g)

# Parts of the code
# -----------------

def helds.has(ws: List<&2, Sl.Held>, +c: Fl.Code, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))) -> K1.Yes(Code.has(Sl.Helds.code(ws, c), s, k)):
  match ws:
    case Nil{}:
      K1.or_f(Code.has(c, s, k), g)
    case Con{Sl.Held{+f, +as}, +rest}:
      -t5 = Helds.has(rest, s, k)
      +t4 = Fun.Fn.is(f, s, k)
      +t3 = Code.has(c, s, k)
      +t1 = Atoms.has(as, s, k)
      -t2 = K1.Yes(Bool.or(Bool.or(t4, Bool.or(t1, t3)), t5))
      helds.has(rest, Fl.Code.push{f, as, c}, s, k, Boo.or.case(t3, Bool.or(t4, Bool.or(t1, t5)), t2, g, q58 => Boo.or.l(Bool.or(t4, Bool.or(t1, t3)), t5, Boo.or.r(t4, Bool.or(t1, t3), Boo.or.r(t1, t3, q58))), q58 => Boo.or.case(t4, Bool.or(t1, t5), t2, q58, q59 => Boo.or.l(Bool.or(t4, Bool.or(t1, t3)), t5, Boo.or.l(t4, Bool.or(t1, t3), q59)), q59 => Boo.or.case(t1, t5, t2, q59, q60 => Boo.or.l(Bool.or(t4, Bool.or(t1, t3)), t5, Boo.or.r(t4, Bool.or(t1, t3), Boo.or.l(t1, t3, q60))), q60 => Boo.or.r(Bool.or(t4, Bool.or(t1, t3)), t5, q60)))))

def got.has(+as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +n: Nat, -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, -s: Nt.Side, -k: Fun.Name(), +h: K1.Yes(Syms.are_atoms(env)), g: K1.Yes(Code.has(go(Ats(as, env), n), s, k))) -> K1.Yes(Code.has(Sl.Got.code(Sl.Gots.of(as, env, n), go), s, k)):
  %Equal.sym(Sl.Got, Sl.Gots.of(as, env, n), Sl.Got{Ats(as, env), Nil{}, n}, gots.at(as, env, n, h)) : K1.Yes(Code.has(Sl.Got.code(_, go), s, k))
  g

def sym.has(+a: Fl.Atom, +env: List<&2, Sl.Sym>, -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -m: Unit -> Fl.Code, -s: Nt.Side, -k: Fun.Name(), +h: K1.Yes(Syms.are_atoms(env)), g: K1.Yes(Code.has(m(Unit{}), s, k))) -> K1.Yes(Code.has(Sl.Sym.code(Sl.Env.sym(env, a), f, m), s, k)):
  %Equal.sym(Sl.Sym, Sl.Env.sym(env, a), Sl.Sym.atom{At(env, a)}, sym.at(env, a, h)) : K1.Yes(Code.has(Sl.Sym.code(_, f, m), s, k))
  g

def last(a: Bool, +b: Bool, +c: Bool, h: K1.Yes(c)) -> K1.Yes(Bool.or(a, Bool.or(b, c))):
  Boo.or.r(a, Bool.or(b, c), Boo.or.r(b, c, h))

# the long way of a walk stays
def next.has(x: Sl.Next, +n: Nat, +m: Fl.Code, go: List<&2, Sl.Known> -> Sl.Sym -> Nat -> Fl.Code, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(Code.has(m, s, k))) -> K1.Yes(Code.has(Sl.Next.code(x, n, m, go), s, k)):
  match x:
    case Sl.Next.jump{}:
      g
    case Sl.Next.size{+a}:
      last(Atom.has(a, s, k), Code.has(go([Sl.Known.u32{n}], Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), s, k), Code.has(m, s, k), g)
    case Sl.Next.get{+a, _, _}:
      last(Atom.has(a, s, k), Code.has(go(Nil{}, Sl.Sym.pair(a, Sl.Loc(n)), 1n+n), s, k), Code.has(m, s, k), g)
    case Sl.Next.set{+a, +u, +i, +v}:
      last(Atom.has(a, s, k), Code.has(Fl.Code.put{a, u, i, v, go(Nil{}, Sl.Sym.pair(Sl.Loc(1n+n), Sl.Loc(n)), 2n+n), m}, s, k), Code.has(m, s, k), g)

# Codes
# -----

# THE HEART: what c or a frame that waits names, the new code names
def join.has(c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +pl: K1.Yes(Syms.are_atoms(env)), +g: K1.Yes(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))) -> K1.Yes(has.join(c, n, env, ks, ws, h, all, s, k)):
  match c:
    case Fl.Code.op{+o, +d}:
      +t4 = Sl.Syms.more(env, 1n, n)
      +t2 = Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))
      +t3 = Op.has(t2, s, k)
      -t1 = Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, t4, Con{Sl.Known.op{n, t2}, ks}, ws, h, all), s, k)
      got.has(Sl.Op.atoms(o), env, n, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Op.has(o, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t3, t1)), g, q1 => Boo.or.case(Op.has(o, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t3, t1)), q1, q2 => Boo.or.l(t3, t1, op.keep(o, env, s, k, q2)), q2 => Boo.or.r(t3, t1, join.has(d, 1n+n, t4, Con{Sl.Known.op{n, t2}, ks}, ws, h, all, s, k, more.plain(env, 1n, n, pl), l.has(d, s, k, ws, q2)))), q1 => Boo.or.r(t3, t1, join.has(d, 1n+n, t4, Con{Sl.Known.op{n, t2}, ks}, ws, h, all, s, k, more.plain(env, 1n, n, pl), r.has(d, s, k, ws, q1)))))
    case Fl.Code.push{+f, +as, +d}:
      -t11 = Helds.has(ws, s, k)
      +t10 = Atoms.has(Ats(as, env), s, k)
      +t9: Sl.Held = Sl.Held{f, Ats(as, env)}
      +t8 = Code.has(d, s, k)
      +t7 = Fun.Fn.is(f, s, k)
      -t6 = K1.Yes(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, Con{t9, ws}, h, all), s, k))
      -t5 = Bool.or(t10, t11)
      -t12 = Bool.or(t7, t5)
      got.has(as, env, n, bs => m => Sl.Code.join(Sl.Join.limit(), d, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), s, k, pl, Boo.or.case(Bool.or(t7, Bool.or(Atoms.has(as, s, k), t8)), t11, t6, g, q3 => Boo.or.case(t7, Bool.or(Atoms.has(as, s, k), t8), t6, q3, q4 => join.has(d, n, env, ks, Con{t9, ws}, h, all, s, k, pl, Boo.or.r(t8, t12, Boo.or.l(t7, t5, q4))), q4 => Boo.or.case(Atoms.has(as, s, k), t8, t6, q4, q5 => join.has(d, n, env, ks, Con{t9, ws}, h, all, s, k, pl, Boo.or.r(t8, t12, Boo.or.r(t7, t5, Boo.or.l(t10, t11, atoms.keep(as, env, s, k, q5))))), q5 => join.has(d, n, env, ks, Con{t9, ws}, h, all, s, k, pl, Boo.or.l(t8, t12, q5)))), q3 => join.has(d, n, env, ks, Con{t9, ws}, h, all, s, k, pl, Boo.or.r(t8, t12, Boo.or.r(t7, t5, Boo.or.r(t10, t11, q3))))))
    case Fl.Code.norm{+a, +d}:
      +t14 = Atom.has(At(env, a), s, k)
      -t13 = has.limit(d, n, env, ks, ws, h, all, s, k)
      sym.has(a, env, j => as => Sl.Code.join(Sl.Join.limit(), d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{j, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), s, k, pl, got.has([a], env, n, as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t14, t13)), g, q6 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t14, t13)), q6, q7 => Boo.or.l(t14, t13, atom.keep(a, env, s, k, q7)), q7 => Boo.or.r(t14, t13, join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), l.has(d, s, k, ws, q7)))), q6 => Boo.or.r(t14, t13, join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), r.has(d, s, k, ws, q6))))))
    case Fl.Code.arm{+a, +j, +r, +x, +o, +y}:
      -t20 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t19 = has.join(o, n, env, ks, ws, h, all, s, k)
      -t18 = or.join(o, n, env, ks, ws, h, all, s, k, y)
      +t17 = Atom.has(At(env, a), s, k)
      +t16 = Code.has(join.more(x, r, n, env, ks, ws, h, all), s, k)
      -t15 = Bool.or(t16, t18)
      -t21 = K1.Yes(Bool.or(t17, t15))
      sym.has(a, env, i => as => Sl.Arm.code(i, as, j, r, bs => Sl.Code.join(Sl.Join.limit(), x, n, Te.append.of3(env, bs), ks, ws, h, all), u => join.limit2(o, n, env, ks, ws, h, all), u => join.limit2(y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, join.more(x, r, m, env, ks, ws, h, all), join.limit2(o, m, env, ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}), s, k, pl, got.has([a], env, n, as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, join.more(x, r, m, env, ks, ws, h, all), join.limit2(o, m, env, ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), or.has(o, s, k, y))), Helds.has(ws, s, k), t21, g, q8 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), or.has(o, s, k, y)), t21, q8, q9 => Boo.or.l(t17, t15, atom.keep(a, env, s, k, q9)), q9 => Boo.or.case(Code.has(x, s, k), or.has(o, s, k, y), t21, q9, q10 => Boo.or.r(t17, t15, Boo.or.l(t16, t18, join.has(x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all, s, k, more.plain(env, r, n, pl), l.has(x, s, k, ws, q10)))), q10 => Boo.or.case(Code.has(o, s, k), Code.has(y, s, k), t21, q10, q11 => Boo.or.r(t17, t15, Boo.or.r(t16, t18, Boo.or.l(t19, t20, join.has(o, n, env, ks, ws, h, all, s, k, pl, l.has(o, s, k, ws, q11))))), q11 => Boo.or.r(t17, t15, Boo.or.r(t16, t18, Boo.or.r(t19, t20, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q11)))))))), q8 => Boo.or.r(t17, t15, Boo.or.r(t16, t18, Boo.or.r(t19, t20, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q8))))))))
    case Fl.Code.open{+a, +d}:
      +t23 = Atom.has(At(env, a), s, k)
      -t22 = Code.has(join.limit(d, n, env, ks, ws, h, all), s, k)
      got.has([a], env, n, as => m => Fl.Code.open{Sl.Atoms.nth(as, 0n), join.limit(d, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t23, t22)), g, q12 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t23, t22)), q12, q13 => Boo.or.l(t23, t22, atom.keep(a, env, s, k, q13)), q13 => Boo.or.r(t23, t22, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), l.has(d, s, k, ws, q13)))), q12 => Boo.or.r(t23, t22, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), r.has(d, s, k, ws, q12)))))
    case Fl.Code.split{+b, +a, +d}:
      +t25 = Atom.has(At(env, a), s, k)
      -t24 = Code.has(join.limit(d, n, env, ks, ws, h, all), s, k)
      got.has([a], env, n, as => m => Fl.Code.split{b, Sl.Atoms.nth(as, 0n), join.limit(d, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t25, t24)), g, q14 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t25, t24)), q14, q15 => Boo.or.l(t25, t24, atom.keep(a, env, s, k, q15)), q15 => Boo.or.r(t25, t24, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), l.has(d, s, k, ws, q15)))), q14 => Boo.or.r(t25, t24, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), r.has(d, s, k, ws, q14)))))
    case Fl.Code.unpair{+a, +d}:
      +t28 = Sl.Syms.more(env, 3n, n)
      +t27 = Atom.has(At(env, a), s, k)
      -t26 = Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, t28, ks, ws, h, all), s, k)
      got.has([a], env, n, as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t27, t26)), g, q16 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t27, t26)), q16, q17 => Boo.or.l(t27, t26, atom.keep(a, env, s, k, q17)), q17 => Boo.or.r(t27, t26, join.has(d, 3n+n, t28, ks, ws, h, all, s, k, more.plain(env, 3n, n, pl), l.has(d, s, k, ws, q17)))), q16 => Boo.or.r(t27, t26, join.has(d, 3n+n, t28, ks, ws, h, all, s, k, more.plain(env, 3n, n, pl), r.has(d, s, k, ws, q16)))))
    case Fl.Code.pair{+b, +a, +d}:
      +t30 = Atom.has(At(env, a), s, k)
      -t29 = Code.has(join.limit(d, n, env, ks, ws, h, all), s, k)
      got.has([a], env, n, as => m => Fl.Code.pair{b, Sl.Atoms.nth(as, 0n), join.limit(d, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t30, t29)), g, q18 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t30, t29)), q18, q19 => Boo.or.l(t30, t29, atom.keep(a, env, s, k, q19)), q19 => Boo.or.r(t30, t29, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), l.has(d, s, k, ws, q19)))), q18 => Boo.or.r(t30, t29, join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), r.has(d, s, k, ws, q18)))))
    case Fl.Code.data{+a, +d}:
      +t34 = Code.has(d, s, k)
      +t33 = Atom.has(a, s, k)
      +t32 = Atom.has(At(env, a), s, k)
      -t31 = has.join(d, n, env, ks, ws, h, all, s, k)
      got.has([a], env, n, +as => +m => Sl.Bool.code(Te.is_u32.nth(ks, as), u => join.limit2(d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), join.limit2(d, m, env, ks, ws, h, all)}), s, k, pl, By.bool(Sl.Atom.is_u32(ks, At(env, a)), b2 => @x2: (@e: K1.Yes(b2) -> K1.Yes(t31)) -> K1.Yes(Code.has(Sl.Bool.code(b2, u => join.limit2(d, n, env, ks, ws, h, all), u => Fl.Code.data{At(env, a), join.limit2(d, n, env, ks, ws, h, all)}), s, k)), x2 => x2({==}), x2 => Boo.or.case(Bool.or(t33, t34), Helds.has(ws, s, k), K1.Yes(Bool.or(t32, t31)), g, q20 => Boo.or.case(t33, t34, K1.Yes(Bool.or(t32, t31)), q20, q21 => Boo.or.l(t32, t31, atom.keep(a, env, s, k, q21)), q21 => Boo.or.r(t32, t31, join.has(d, n, env, ks, ws, h, all, s, k, pl, l.has(d, s, k, ws, q21)))), q20 => Boo.or.r(t32, t31, join.has(d, n, env, ks, ws, h, all, s, k, pl, r.has(d, s, k, ws, q20)))))(e => Boo.or.case(Bool.or(t33, t34), Helds.has(ws, s, k), K1.Yes(t31), g, q22 => Boo.or.case(t33, t34, K1.Yes(t31), q22, q23 => {\{Fl.Atom.imm: _ => e2 => h2 => K1.ff(K1.Yes(t31), e2); \{Fl.Atom.loc: _ => e2 => h2 => K1.ff(K1.Yes(t31), h2); \{}}} : @a2: Fl.Atom -> @e2: K1.Yes(Sl.Atom.is_u32(ks, At(env, a2))) -> @h2: K1.Yes(Atom.has(a2, s, k)) -> K1.Yes(t31)}(a, e, q23), q23 => join.has(d, n, env, ks, ws, h, all, s, k, pl, l.has(d, s, k, ws, q23))), q22 => join.has(d, n, env, ks, ws, h, all, s, k, pl, r.has(d, s, k, ws, q22)))))
    case Fl.Code.rfl{+a, +d}:
      +t36 = Atom.has(At(env, a), s, k)
      -t35 = has.join(d, n, env, ks, ws, h, all, s, k)
      got.has([a], env, n, as => m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), join.limit2(d, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), K1.Yes(Bool.or(t36, t35)), g, q24 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), K1.Yes(Bool.or(t36, t35)), q24, q25 => Boo.or.l(t36, t35, atom.keep(a, env, s, k, q25)), q25 => Boo.or.r(t36, t35, join.has(d, n, env, ks, ws, h, all, s, k, pl, l.has(d, s, k, ws, q25)))), q24 => Boo.or.r(t36, t35, join.has(d, n, env, ks, ws, h, all, s, k, pl, r.has(d, s, k, ws, q24)))))
    case Fl.Code.mat{+a, +j, +x, +y}:
      -t40 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t39 = has.join(x, n, env, ks, ws, h, all, s, k)
      +t38 = Atom.has(At(env, a), s, k)
      -t37 = or.join(x, n, env, ks, ws, h, all, s, k, y)
      -t41 = K1.Yes(Bool.or(t38, t37))
      got.has([a], env, n, as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), j, join.limit2(x, m, env, ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), or.has(x, s, k, y)), Helds.has(ws, s, k), t41, g, q26 => Boo.or.case(Atom.has(a, s, k), or.has(x, s, k, y), t41, q26, q27 => Boo.or.l(t38, t37, atom.keep(a, env, s, k, q27)), q27 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t41, q27, q28 => Boo.or.r(t38, t37, Boo.or.l(t39, t40, join.has(x, n, env, ks, ws, h, all, s, k, pl, l.has(x, s, k, ws, q28)))), q28 => Boo.or.r(t38, t37, Boo.or.r(t39, t40, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q28)))))), q26 => Boo.or.r(t38, t37, Boo.or.r(t39, t40, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q26))))))
    case Fl.Code.more{+a, +x, +y}:
      -t45 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t44 = has.join(x, n, env, ks, ws, h, all, s, k)
      +t43 = Atom.has(At(env, a), s, k)
      -t42 = or.join(x, n, env, ks, ws, h, all, s, k, y)
      -t46 = K1.Yes(Bool.or(t43, t42))
      got.has([a], env, n, as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), join.limit2(x, m, env, ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), or.has(x, s, k, y)), Helds.has(ws, s, k), t46, g, q29 => Boo.or.case(Atom.has(a, s, k), or.has(x, s, k, y), t46, q29, q30 => Boo.or.l(t43, t42, atom.keep(a, env, s, k, q30)), q30 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t46, q30, q31 => Boo.or.r(t43, t42, Boo.or.l(t44, t45, join.has(x, n, env, ks, ws, h, all, s, k, pl, l.has(x, s, k, ws, q31)))), q31 => Boo.or.r(t43, t42, Boo.or.r(t44, t45, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q31)))))), q29 => Boo.or.r(t43, t42, Boo.or.r(t44, t45, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q29))))))
    case Fl.Code.num{+t, +a, +x, +y}:
      -t50 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t49 = Atom.has(At(env, a), s, k)
      +t48 = Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k)
      -t47 = Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), has.join(y, n, env, ks, ws, h, all, s, k))
      -t51 = K1.Yes(Bool.or(t49, t47))
      got.has([a], env, n, +as => +m => Sl.Bool.code(Nat.is_lt(Sl.Join.limit(), Sl.Join.limit()) && (Sl.Num.is_u32(t) && Te.is_u32.nth(ks, as)), u => join.limit2(x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}), s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), or.has(x, s, k, y)), Helds.has(ws, s, k), t51, g, q32 => Boo.or.case(Atom.has(a, s, k), or.has(x, s, k, y), t51, q32, q33 => Boo.or.l(t49, t47, atom.keep(a, env, s, k, q33)), q33 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t51, q33, q34 => Boo.or.r(t49, t47, Boo.or.l(t48, t50, join.has(x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all, s, k, pl, l.has(x, s, k, ws, q34)))), q34 => Boo.or.r(t49, t47, Boo.or.r(t48, t50, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q34)))))), q32 => Boo.or.r(t49, t47, Boo.or.r(t48, t50, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q32))))))
    case Fl.Code.test{+l, +a, +b, +x, +y}:
      -t54 = K1.Yes(or.join(x, n, env, ks, ws, h, all, s, k, y))
      -t53 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t52 = has.join(x, n, env, ks, ws, h, all, s, k)
      got.has([a, b], env, n, +as => +m => Fl.Code.test{l, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), join.limit2(x, m, env, ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(or.has(x, s, k, y), Helds.has(ws, s, k), t54, g, q35 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t54, q35, q36 => Boo.or.l(t52, t53, join.has(x, n, env, ks, ws, h, all, s, k, pl, l.has(x, s, k, ws, q36))), q36 => Boo.or.r(t52, t53, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q36)))), q35 => Boo.or.r(t52, t53, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q35)))))
    case Fl.Code.len{+a, +x, +y}:
      -t58 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t57 = has.limit(x, n, env, ks, ws, h, all, s, k)
      +t56 = Atom.has(At(env, a), s, k)
      -t55 = or.join2(x, n, env, ks, ws, h, all, s, k, y)
      -t59 = K1.Yes(Bool.or(t56, t55))
      got.has([a], env, n, as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), or.has(x, s, k, y)), Helds.has(ws, s, k), t59, g, q37 => Boo.or.case(Atom.has(a, s, k), or.has(x, s, k, y), t59, q37, q38 => Boo.or.l(t56, t55, atom.keep(a, env, s, k, q38)), q38 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t59, q38, q39 => Boo.or.r(t56, t55, Boo.or.l(t57, t58, join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), l.has(x, s, k, ws, q39)))), q39 => Boo.or.r(t56, t55, Boo.or.r(t57, t58, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q39)))))), q37 => Boo.or.r(t56, t55, Boo.or.r(t57, t58, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q37))))))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      -t63 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t62 = has.limit(x, n, env, ks, ws, h, all, s, k)
      +t61 = Atom.has(At(env, a), s, k)
      -t60 = or.join2(x, n, env, ks, ws, h, all, s, k, y)
      -t64 = K1.Yes(Bool.or(t61, t60))
      got.has([a, u, i], env, n, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), or.has(x, s, k, y)), Helds.has(ws, s, k), t64, g, q40 => Boo.or.case(Atom.has(a, s, k), or.has(x, s, k, y), t64, q40, q41 => Boo.or.l(t61, t60, atom.keep(a, env, s, k, q41)), q41 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t64, q41, q42 => Boo.or.r(t61, t60, Boo.or.l(t62, t63, join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), l.has(x, s, k, ws, q42)))), q42 => Boo.or.r(t61, t60, Boo.or.r(t62, t63, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q42)))))), q40 => Boo.or.r(t61, t60, Boo.or.r(t62, t63, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q40))))))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      -t70 = has.join(y, n, env, ks, ws, h, all, s, k)
      +t69 = has.limit(x, n, env, ks, ws, h, all, s, k)
      +t68 = Atom.has(At(env, v), s, k)
      -t67 = or.join2(x, n, env, ks, ws, h, all, s, k, y)
      +t66 = Atom.has(At(env, a), s, k)
      -t65 = Bool.or(t68, t67)
      -t71 = K1.Yes(Bool.or(t66, t65))
      got.has([a, u, i, v], env, n, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), join.limit2(y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Atom.has(v, s, k), or.has(x, s, k, y))), Helds.has(ws, s, k), t71, g, q43 => Boo.or.case(Atom.has(a, s, k), Bool.or(Atom.has(v, s, k), or.has(x, s, k, y)), t71, q43, q44 => Boo.or.l(t66, t65, atom.keep(a, env, s, k, q44)), q44 => Boo.or.case(Atom.has(v, s, k), or.has(x, s, k, y), t71, q44, q45 => Boo.or.r(t66, t65, Boo.or.l(t68, t67, atom.keep(v, env, s, k, q45))), q45 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), t71, q45, q46 => Boo.or.r(t66, t65, Boo.or.r(t68, t67, Boo.or.l(t69, t70, join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), l.has(x, s, k, ws, q46))))), q46 => Boo.or.r(t66, t65, Boo.or.r(t68, t67, Boo.or.r(t69, t70, join.has(y, n, env, ks, ws, h, all, s, k, pl, l.has(y, s, k, ws, q46)))))))), q43 => Boo.or.r(t66, t65, Boo.or.r(t68, t67, Boo.or.r(t69, t70, join.has(y, n, env, ks, ws, h, all, s, k, pl, r.has(y, s, k, ws, q43)))))))
    case Fl.Code.ret{+a}:
      -t73 = Helds.has(ws, s, k)
      +t72 = Code.has(Fl.Code.ret{At(env, a)}, s, k)
      sym.has(a, env, j => as => Sl.Held.code(ws, Te.code.of(a, env, n, ws), h, all, f => bs => rest => Sl.Code.join(23n, f, n, Con{Sl.Sym.ctor{j, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Te.code.of(a, env, n, ws), s, k, pl, got.has([a], env, n, as => m => Sl.Helds.code(ws, Te.ret.nth(as)), s, k, pl, helds.has(ws, Fl.Code.ret{At(env, a)}, s, k, Boo.or.case(Atom.has(a, s, k), t73, K1.Yes(Bool.or(t72, t73)), g, q47 => Boo.or.l(t72, t73, atom.keep(a, env, s, k, q47)), q47 => Boo.or.r(t72, t73, q47)))))
    case Fl.Code.eval{+a}:
      -t75 = Helds.has(ws, s, k)
      +t74 = Code.has(Fl.Code.eval{At(env, a)}, s, k)
      got.has([a], env, n, as => m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), s, k, pl, helds.has(ws, Fl.Code.eval{At(env, a)}, s, k, Boo.or.case(Atom.has(a, s, k), t75, K1.Yes(Bool.or(t74, t75)), g, q48 => Boo.or.l(t74, t75, atom.keep(a, env, s, k, q48)), q48 => Boo.or.r(t74, t75, q48))))
    case Fl.Code.app{+d, +a, +b}:
      -t77 = Helds.has(ws, s, k)
      +t76 = Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k)
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.app{d, At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), t77, K1.Yes(Bool.or(t76, t77)), g, q49 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), K1.Yes(Bool.or(t76, t77)), q49, q50 => Boo.or.l(t76, t77, Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q50))), q50 => Boo.or.l(t76, t77, Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q50)))), q49 => Boo.or.r(t76, t77, q49))))
    case Fl.Code.apply{+t, +a, +b}:
      -t79 = Helds.has(ws, s, k)
      +t78 = Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k)
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.apply{t, At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), t79, K1.Yes(Bool.or(t78, t79)), g, q51 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), K1.Yes(Bool.or(t78, t79)), q51, q52 => Boo.or.l(t78, t79, Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q52))), q52 => Boo.or.l(t78, t79, Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q52)))), q51 => Boo.or.r(t78, t79, q51))))
    case Fl.Code.min{+a, +b}:
      -t81 = Helds.has(ws, s, k)
      +t80 = Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k)
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.min{At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), t81, K1.Yes(Bool.or(t80, t81)), g, q53 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), K1.Yes(Bool.or(t80, t81)), q53, q54 => Boo.or.l(t80, t81, Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q54))), q54 => Boo.or.l(t80, t81, Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q54)))), q53 => Boo.or.r(t80, t81, q53))))
    case Fl.Code.jump{+f, +as}:
      +t85: Fl.Code = Fl.Code.jump{f, Ats(as, env)}
      +t84 = Fun.Fn.is(f, s, k)
      -t83 = Helds.has(ws, s, k)
      +t82 = Code.has(t85, s, k)
      got.has(as, env, n, +bs => m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), bs, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), j => z => i => Sl.Code.join(23n, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all)), s, k, pl, next.has(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), Ats(as, env), ks), n, Sl.Helds.code(ws, t85), j => z => i => Sl.Code.join(23n, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all), s, k, helds.has(ws, t85, s, k, Boo.or.case(Bool.or(t84, Atoms.has(as, s, k)), t83, K1.Yes(Bool.or(t82, t83)), g, q55 => Boo.or.case(t84, Atoms.has(as, s, k), K1.Yes(Bool.or(t82, t83)), q55, q56 => Boo.or.l(t82, t83, Boo.or.l(t84, Atoms.has(Ats(as, env), s, k), q56)), q56 => Boo.or.l(t82, t83, Boo.or.r(t84, Atoms.has(Ats(as, env), s, k), atoms.keep(as, env, s, k, q56)))), q55 => Boo.or.r(t82, t83, q55)))))
    case Fl.Code.stuck{}:
      -t86 = K1.Yes(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))
      helds.has(ws, c, s, k, Boo.or.case(False{}, Helds.has(ws, s, k), t86, g, q57 => K1.ff(t86, q57), q57 => r.has(c, s, k, ws, q57)))

# Blocks
# ------

def walk.has(t: Sl.Walk, +c: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: K1.Yes(Code.has(c, s, k))) -> K1.Yes(Code.has(Sl.Walk.code(t, c), s, k)):
  match t:
    case Sl.Walk.size{_, _}:
      last(Atom.has(Sl.Loc(1n), s, k), Code.has(Sl.Code.both(1n, Sl.Loc(2n), 3n), s, k), Code.has(c, s, k), h)
    case Sl.Walk.get{_, _}:
      h
    case Sl.Walk.set{_, _}:
      h
    case Sl.Walk.new{_, _}:
      h
    case Sl.Walk.none{}:
      h

def go.has(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: K1.Yes(S.Blocks.has(bs, s, k))) -> K1.Yes(S.Blocks.has(Sl.Blocks.join.go(bs, h, all), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +env = Sl.Syms.atoms(Sl.Locs.from(n, 0n))
      +t = Sl.Walk.of(h, all, Fl.Block{f, w, n, c})
      +j = Sl.Code.join(Sl.Join.limit(), c, n, env, Nil{}, Nil{}, h, all)
      Boo.or.map(Code.has(c, s, k), S.Blocks.has(rest, s, k), Code.has(Sl.Walk.code(t, j), s, k), S.Blocks.has(Sl.Blocks.join.go(rest, h, all), s, k), g,
        q => walk.has(t, j, s, k, join.has(c, n, env, Nil{}, Nil{}, h, all, s, k, atoms.plain(Sl.Locs.from(n, 0n)), Boo.or.l(Code.has(c, s, k), False{}, q))), q => go.has(rest, h, all, s, k, q))

def all.has(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, +m: U32, +s: Nt.Side, +k: Fun.Name(), h: Be.All(as, bs, m), +g: K1.Yes(S.Blocks.has(as, s, k))) -> K1.Yes(S.Blocks.has(bs, s, k)):
  match as bs:
    case Nil{} Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +r} Con{+b, +q}:
      (x, y) = h
      Boo.or.case(S.Code.has(c, s, k), S.Blocks.has(r, s, k), K1.Yes(S.Blocks.has(bs, s, k)), g,
        +z => {\{Fl.Block: _ => _ => _ => +c3 => h3 => Boo.or.l(S.Code.has(c3, s, k), S.Blocks.has(q, s, k), K1.or_f(S.Code.has(c3, s, k), h3)); \{}} : @a3: Fl.Block -> @h3: K1.Yes(S.Blocks.has([a3], s, k)) -> K1.Yes(S.Blocks.has(Con{a3, q}, s, k))}(b, {\{Fl.Block: _ => _ => +n2 => +c2 => \{Inl: e => g2 => (%e : K1.Yes(S.Blocks.has([_], s, k)); g2); \{Inr: \{Tuple: +d => \{Tuple: t => \{Tuple: _ => e => g2 => (%e : K1.Yes(S.Blocks.has([_], s, k)); Boo.or.l(S.Code.has(d, s, k), False{}, Rn.walk(c2, Rc.Mode.same{}, d, Rc.Levels.from(n2, 0n), n2, Nil{}, s, k, t, K1.or_f(S.Code.has(c2, s, k), g2)))); \{}}; \{}}; \{}}; \{}}}; \{}} : @a2: Fl.Block -> @h2: Be.Better(a2, b, m) -> @+g2: K1.Yes(S.Blocks.has([a2], s, k)) -> K1.Yes(S.Blocks.has([b], s, k))}(Fl.Block{f, w, n, c}, x, Boo.or.l(S.Code.has(c, s, k), False{}, z))),
        z => {\{Fl.Block: _ => _ => _ => c4 => Boo.or.r(S.Code.has(c4, s, k), S.Blocks.has(q, s, k), all.has(r, q, m, s, k, y, z)); \{}} : @a4: Fl.Block -> K1.Yes(S.Blocks.has(Con{a4, q}, s, k))}(b))
    case Nil{} Con{_, _}:
      K1.ff(K1.Yes(S.Blocks.has(bs, s, k)), g)
    case Con{_, _} Nil{}:
      Empty.absurd(K1.Yes(S.Blocks.has(bs, s, k)), h)

def all.bare(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, +m: U32, h: Be.All(as, bs, m), +g: K1.Yes(B.Blocks.are_bare(as))) -> K1.Yes(B.Blocks.are_bare(bs)):
  match as bs:
    case _ Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q}:
      (x, y) = h
      K1.and.i(B.Block.is_bare(b), B.Blocks.are_bare(q), {\{Fl.Block: +f => +w => +n => c => \{Inl: e => g2 => (%e : K1.Yes(B.Block.is_bare(_)); g2); \{Inr: \{Tuple: +d => \{Tuple: _ => \{Tuple: t => e => g2 => (%e : K1.Yes(B.Block.is_bare(_)); B.block.fits(Fl.Block{f, w, n, d}, m, Be.small.fits(f, w, n, d, m, K1.and.l(Fl.Way.fits(w, n), B.Code.is_bare(c), g2), t))); \{}}; \{}}; \{}}; \{}}}; \{}} : @a2: Fl.Block -> @h2: Be.Better(a2, b, m) -> @+g2: K1.Yes(B.Block.is_bare(a2)) -> K1.Yes(B.Block.is_bare(b))}(a, x, K1.and.l(B.Block.is_bare(a), B.Blocks.are_bare(r), g)), all.bare(r, q, m, y, K1.and.r(B.Block.is_bare(a), B.Blocks.are_bare(r), g)))
    case Nil{} Con{_, _}:
      Empty.absurd(K1.Yes(B.Blocks.are_bare(bs)), h)
# FACT: a home that blocks name is one that their object names
def obj.has(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +b: K1.Yes(B.Blocks.are_bare(bs)), +h: K1.Yes(Bp.Homes.has(Bp.Blocks.homes(bs), Nt.Home.def{s, k}))) -> K1.Yes(Fun.Funs.has(Sl.Home.funs(bs), s, k)):
  +t1 = S.blocks.homes(bs, s, k, b)
  S.sel.has(Sl.Home.blocks(bs), s, k, all.has(Sl.Home.joined(bs), Sl.Home.blocks(bs), Sl.Join.room(), s, k, Be.all.home(Sl.Home.joined(bs)), By.bool(Sl.Blocks.are_open(bs), b2 => K1.Yes(S.Blocks.has(Sl.Open.blocks(b2, bs), s, k)), (+js = Sl.Blocks.join(bs); By.bool(Sl.Blocks.fit(js), fit => K1.Yes(S.Blocks.has(Sl.Joined.if(fit, js, bs), s, k)), go.has(bs, Sl.Blocks.home(bs), bs, s, k, (%t1 : K1.Yes(_); h)), (%t1 : K1.Yes(_); h))), (%t1 : K1.Yes(_); h))))

# Constants with no cell
# ----------------------

# a joined block fits, so no constant of it has a cell
def fit.bare(bs: List<&2, Fl.Block>, +h: K1.Yes(Sl.Blocks.fit(bs))) -> K1.Yes(B.Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K1.and.i(B.Block.is_bare(b), B.Blocks.are_bare(rest), B.block.fits(b, Sl.Join.room(), K1.and.l(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)), fit.bare(rest, K1.and.r(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)))

# FACT
def home.bare(+bs: List<&2, Fl.Block>, +h: K1.Yes(B.Blocks.are_bare(bs))) -> K1.Yes(B.Blocks.are_bare(Sl.Home.blocks(bs))):
  all.bare(Sl.Home.joined(bs), Sl.Home.blocks(bs), Sl.Join.room(), Be.all.home(Sl.Home.joined(bs)), By.bool(Sl.Blocks.are_open(bs), b => K1.Yes(B.Blocks.are_bare(Sl.Open.blocks(b, bs))), (+js = Sl.Blocks.join(bs); By.bool.of(Sl.Blocks.fit(js), fit => K1.Yes(B.Blocks.are_bare(Sl.Joined.if(fit, js, bs))), e => fit.bare(js, e), e => h)), h))

# The homes of joined blocks
# --------------------------

def go.of(bs: List<&2, Fl.Block>, +g: Nt.Home, +all: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +e: K1.Yes(Fs.Blocks.are_of(bs, h, u))) -> K1.Yes(Fs.Blocks.are_of(Sl.Blocks.join.go(bs, g, all), h, u)):
  match bs:
    case Nil{}:
      e
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +b = {Fl.Block{f, w, n, c} : Fl.Block}
      +t1 = Te2.is_at.fn(b, h, u)
      K1.and.i(t1, Fs.Blocks.are_of(Sl.Blocks.join.go(rest, g, all), h, 1n+u), K1.and.l(t1, Fs.Blocks.are_of(rest, h, 1n+u), e), go.of(rest, g, all, h, 1n+u, K1.and.r(t1, Fs.Blocks.are_of(rest, h, 1n+u), e)))

# FACT: no function of the home h is one of another home
def home.apart(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: K1.Yes(Fs.Blocks.are_of(bs, h, u)), +ne: K1.No(Nt.Home.is_eq(h, Nt.Home.def{s, k}))) -> Fun.Funs.apart(Sl.Home.funs(bs), s, k):
  S.sel.apart(Sl.Home.blocks(bs), h, u, s, k, Be.home.of(Sl.Home.joined(bs), h, u, By.bool(Sl.Blocks.are_open(bs), b => K1.Yes(Fs.Blocks.are_of(Sl.Open.blocks(b, bs), h, u)), (+js = Sl.Blocks.join(bs); By.bool(Sl.Blocks.fit(js), fit => K1.Yes(Fs.Blocks.are_of(Sl.Joined.if(fit, js, bs), h, u)), go.of(bs, Sl.Blocks.home(bs), bs, h, u, e), e)), e)), ne)
