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
import ./kit.bend as K
import ./walk_bare.bend as B
import ./walk_sel.bend as S
import ./recode_names.bend as Rn
import ../../Recode/impl.bend as Rc
import ../../Select/proofs/better.bend as Be
import ../../Flow/spec.bend as Fs
import ./fun_names.bend as Fun
import ../../../Shared/proofs/bools.bend as Boo

def Atom.has(a: Fl.Atom, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Atom.has(a, s, k)

def Atoms.has(as: List<&2, Fl.Atom>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Atoms.has(as, s, k)

def Op.has(o: Fl.Op, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Op.has(o, s, k)

def Code.has(c: Fl.Code, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  S.Code.has(c, s, k)

def Helds.has(ws: List<&2, Sl.Held>, +s: Nt.Side, +k: Fun.Name()) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Sl.Held{f, as}, rest}:
      Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Helds.has(rest, s, k)))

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
    case Fl.Atom.imm{v}:
      Fl.Atom.imm{v}
    case Fl.Atom.loc{i}:
      Sym.atom(Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, env, i), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}))

def Ats(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{At(env, a), Ats(rest, env)}

def atoms.plain(as: List<&2, Fl.Atom>) -> Boo.True(Syms.are_atoms(Sl.Syms.atoms(as))):
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      atoms.plain(rest)

def append.plain(env: List<&2, Sl.Sym>, +r: List<&2, Sl.Sym>, +h: Boo.True(Syms.are_atoms(env)), g: Boo.True(Syms.are_atoms(r))) -> Boo.True(Syms.are_atoms(List.append(&2, Sl.Sym, env, r))):
  match env:
    case Nil{}:
      g
    case Con{+y, +rest}:
      Boo.and.i(Sym.is_atom(y), Syms.are_atoms(List.append(&2, Sl.Sym, rest, r)), K.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h), append.plain(rest, r, K.and.r(Sym.is_atom(y), Syms.are_atoms(rest), h), g))

def more.plain(+env: List<&2, Sl.Sym>, +r: Nat, +n: Nat, +h: Boo.True(Syms.are_atoms(env))) -> Boo.True(Syms.are_atoms(Sl.Syms.more(env, r, n))):
  append.plain(env, Sl.Syms.atoms(Sl.Locs.from(r, n)), h, atoms.plain(Sl.Locs.from(r, n)))

def sym.is(y: Sl.Sym, h: Boo.True(Sym.is_atom(y))) -> {y == Sl.Sym.atom{Sym.atom(y)} : Sl.Sym}:
  match y:
    case Sl.Sym.atom{_}:
      {==}
    case Sl.Sym.ctor{+j, +as}:
      K.ff({Sl.Sym.ctor{j, as} == Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} : Sl.Sym}, h)

def get.plain(env: List<&2, Sl.Sym>, i: Nat, +h: Boo.True(Syms.are_atoms(env))) -> Boo.True(Sym.is_atom(Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, env, i), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}))):
  match env i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{+y, +rest} 0n:
      K.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h)
    case Con{+y, +rest} 1n+p:
      get.plain(rest, p, K.and.r(Sym.is_atom(y), Syms.are_atoms(rest), h))

def sym.at(+env: List<&2, Sl.Sym>, a: Fl.Atom, +h: Boo.True(Syms.are_atoms(env))) -> {Sl.Env.sym(env, a) == Sl.Sym.atom{At(env, a)} : Sl.Sym}:
  match a:
    case Fl.Atom.imm{_}:
      {==}
    case Fl.Atom.loc{+i}:
      sym.is(Maybe.default(&2, Sl.Sym, List.get(&2, Sl.Sym, env, i), Sl.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}}), get.plain(env, i, h))

# so no op comes first
def gots.at(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +n: Nat, +h: Boo.True(Syms.are_atoms(env))) -> {Sl.Gots.of(as, env, n) == Sl.Got{Ats(as, env), Nil{}, n} : Sl.Got}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(Sl.Sym, Sl.Env.sym(env, a), Sl.Sym.atom{At(env, a)}, sym.at(env, a, h)) : {Sl.Got.then(Sl.Sym.got(_, n), m => Sl.Gots.of(rest, env, m)) == Sl.Got{Ats(Con{a, rest}, env), Nil{}, n} : Sl.Got}
      Equal.cong(Sl.Got, Sl.Got, g => Sl.Got.before([At(env, a)], Nil{}, g), Sl.Gots.of(rest, env, n), Sl.Got{Ats(rest, env), Nil{}, n}, gots.at(rest, env, n, h))

# Names
# -----

def atom.keep(a: Fl.Atom, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Atom.has(a, s, k))) -> Boo.True(Atom.has(At(env, a), s, k)):
  match a:
    case Fl.Atom.imm{_}:
      h
    case Fl.Atom.loc{+i}:
      K.ff(Boo.True(Atom.has(At(env, Fl.Atom.loc{i}), s, k)), h)

def atoms.keep(as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Atoms.has(as, s, k))) -> Boo.True(Atoms.has(Ats(as, env), s, k)):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      Boo.or.map(Atom.has(a, s, k), Atoms.has(rest, s, k), Atom.has(At(env, a), s, k), Atoms.has(Ats(rest, env), s, k), h, q => atom.keep(a, env, s, k, q), q => atoms.keep(rest, env, s, k, q))

def op.keep(o: Fl.Op, +env: List<&2, Sl.Sym>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Op.has(o, s, k))) -> Boo.True(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k)):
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
    case Fl.Op.prim{+p, +a, +b}:
      K.ff(Boo.True(Op.has(Sl.Op.on(Fl.Op.prim{p, a, b}, Ats([a, b], env)), s, k)), g)
    case Fl.Op.pick{_, _, _, +a, +b}:
      Boo.or.map(Atom.has(a, s, k), Atom.has(b, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))
    case Fl.Op.whole{+x}:
      atom.keep(x, env, s, k, g)

# a level that is a U32 is no constant, so it names nothing
def u32.no(a: Fl.Atom, -env: List<&2, Sl.Sym>, -ks: List<&2, Sl.Known>, -s: Nt.Side, -k: Fun.Name(), -G: Type, e: Boo.True(Sl.Atom.is_u32(ks, At(env, a))), h: Boo.True(Atom.has(a, s, k))) -> G:
  match a:
    case Fl.Atom.imm{_}:
      K.ff(G, e)
    case Fl.Atom.loc{_}:
      K.ff(G, h)

# Parts of the code
# -----------------

def helds.has(ws: List<&2, Sl.Held>, +c: Fl.Code, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))) -> Boo.True(Code.has(Sl.Helds.code(ws, c), s, k)):
  match ws:
    case Nil{}:
      S.or.none(Code.has(c, s, k), g)
    case Con{Sl.Held{+f, +as}, +rest}:
      helds.has(rest, Fl.Code.push{f, as, c}, s, k, Boo.or.case(Code.has(c, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Helds.has(rest, s, k))), Boo.True(Bool.or(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k))), g, q58 => Boo.or.l(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k), Boo.or.r(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k)), Boo.or.r(Atoms.has(as, s, k), Code.has(c, s, k), q58))), q58 => Boo.or.case(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Helds.has(rest, s, k)), Boo.True(Bool.or(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k))), q58, q59 => Boo.or.l(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k), Boo.or.l(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k)), q59)), q59 => Boo.or.case(Atoms.has(as, s, k), Helds.has(rest, s, k), Boo.True(Bool.or(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k))), q59, q60 => Boo.or.l(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k), Boo.or.r(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k)), Boo.or.l(Atoms.has(as, s, k), Code.has(c, s, k), q60))), q60 => Boo.or.r(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(c, s, k))), Helds.has(rest, s, k), q60)))))

def got.has(+as: List<&2, Fl.Atom>, +env: List<&2, Sl.Sym>, +n: Nat, -go: List<&2, Fl.Atom> -> Nat -> Fl.Code, -s: Nt.Side, -k: Fun.Name(), +h: Boo.True(Syms.are_atoms(env)), g: Boo.True(Code.has(go(Ats(as, env), n), s, k))) -> Boo.True(Code.has(Sl.Got.code(Sl.Gots.of(as, env, n), go), s, k)):
  %Equal.sym(Sl.Got, Sl.Gots.of(as, env, n), Sl.Got{Ats(as, env), Nil{}, n}, gots.at(as, env, n, h)) : Boo.True(Code.has(Sl.Got.code(_, go), s, k))
  g

def sym.has(+a: Fl.Atom, +env: List<&2, Sl.Sym>, -f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, -m: Unit -> Fl.Code, -s: Nt.Side, -k: Fun.Name(), +h: Boo.True(Syms.are_atoms(env)), g: Boo.True(Code.has(m(Unit{}), s, k))) -> Boo.True(Code.has(Sl.Sym.code(Sl.Env.sym(env, a), f, m), s, k)):
  %Equal.sym(Sl.Sym, Sl.Env.sym(env, a), Sl.Sym.atom{At(env, a)}, sym.at(env, a, h)) : Boo.True(Code.has(Sl.Sym.code(_, f, m), s, k))
  g

def bool.has(b: Bool, -h: Unit -> Fl.Code, -m: Unit -> Fl.Code, -s: Nt.Side, -k: Fun.Name(), x: @e: Boo.True(b) -> Boo.True(Code.has(h(Unit{}), s, k)), y: Boo.True(Code.has(m(Unit{}), s, k))) -> Boo.True(Code.has(Sl.Bool.code(b, h, m), s, k)):
  match b:
    case True{}:
      x({==})
    case False{}:
      y

def last(a: Bool, +b: Bool, +c: Bool, h: Boo.True(c)) -> Boo.True(Bool.or(a, Bool.or(b, c))):
  Boo.or.r(a, Bool.or(b, c), Boo.or.r(b, c, h))

# the long way of a walk stays
def next.has(x: Sl.Next, +n: Nat, +m: Fl.Code, go: List<&2, Sl.Known> -> Sl.Sym -> Nat -> Fl.Code, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(Code.has(m, s, k))) -> Boo.True(Code.has(Sl.Next.code(x, n, m, go), s, k)):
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
def join.has(c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +pl: Boo.True(Syms.are_atoms(env)), +g: Boo.True(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))) -> Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), c, n, env, ks, ws, h, all), s, k)):
  match c:
    case Fl.Code.op{+o, +d}:
      got.has(Sl.Op.atoms(o), env, n, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Op.has(o, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all), s, k))), g, q1 => Boo.or.case(Op.has(o, s, k), Code.has(d, s, k), Boo.True(Bool.or(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all), s, k))), q1, q2 => Boo.or.l(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all), s, k), op.keep(o, env, s, k, q2)), q2 => Boo.or.r(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all), s, k), join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q2)))), q1 => Boo.or.r(Op.has(Sl.Op.on(o, Ats(Sl.Op.atoms(o), env)), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all), s, k), join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))}, ks}, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q1)))))
    case Fl.Code.push{+f, +as, +d}:
      got.has(as, env, n, bs => m => Sl.Code.join(Sl.Join.limit(), d, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), s, k, pl, Boo.or.case(Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(d, s, k))), Helds.has(ws, s, k), Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all), s, k)), g, q3 => Boo.or.case(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(as, s, k), Code.has(d, s, k)), Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all), s, k)), q3, q4 => join.has(d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k))), Boo.or.l(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k)), q4))), q4 => Boo.or.case(Atoms.has(as, s, k), Code.has(d, s, k), Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all), s, k)), q4, q5 => join.has(d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k))), Boo.or.r(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k)), Boo.or.l(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k), atoms.keep(as, env, s, k, q5))))), q5 => join.has(d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all, s, k, pl, Boo.or.l(Code.has(d, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k))), q5)))), q3 => join.has(d, n, env, ks, Con{Sl.Held{f, Ats(as, env)}, ws}, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Bool.or(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k))), Boo.or.r(Fun.Fn.is(f, s, k), Bool.or(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k)), Boo.or.r(Atoms.has(Ats(as, env), s, k), Helds.has(ws, s, k), q3))))))
    case Fl.Code.norm{+a, +d}:
      sym.has(a, env, j => as => Sl.Code.join(Sl.Join.limit(), d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{j, as}]), ks, ws, h, all), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), s, k, pl, got.has([a], env, n, +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k))), g, q6 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k))), q6, q7 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), atom.keep(a, env, s, k, q7)), q7 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q7)))), q6 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), join.has(d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q6))))))
    case Fl.Code.arm{+a, +j, +r, +x, +o, +y}:
      sym.has(a, env, i => as => Sl.Arm.code(i, as, j, r, bs => Sl.Code.join(Sl.Join.limit(), x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), u => Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), o, m, env, ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}), s, k, pl, got.has([a], env, n, +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), o, m, env, ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Bool.or(Code.has(o, s, k), Code.has(y, s, k)))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), g, q8 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Bool.or(Code.has(o, s, k), Code.has(y, s, k))), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q8, q9 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), atom.keep(a, env, s, k, q9)), q9 => Boo.or.case(Code.has(x, s, k), Bool.or(Code.has(o, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q9, q10 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), join.has(x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all, s, k, more.plain(env, r, n, pl), Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q10)))), q10 => Boo.or.case(Code.has(o, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q10, q11 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(o, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(o, s, k), Helds.has(ws, s, k), q11))))), q11 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q11)))))))), q8 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), o, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q8))))))))
    case Fl.Code.open{+a, +d}:
      got.has([a], env, n, +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), g, q12 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), q12, q13 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), atom.keep(a, env, s, k, q13)), q13 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q13)))), q12 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q12)))))
    case Fl.Code.split{+b, +a, +d}:
      got.has([a], env, n, +as => +m => Fl.Code.split{b, Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), g, q14 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), q14, q15 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), atom.keep(a, env, s, k, q15)), q15 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q15)))), q14 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q14)))))
    case Fl.Code.unpair{+a, +d}:
      got.has([a], env, n, +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), s, k))), g, q16 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), s, k))), q16, q17 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), s, k), atom.keep(a, env, s, k, q17)), q17 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), s, k), join.has(d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all, s, k, more.plain(env, 3n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q17)))), q16 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all), s, k), join.has(d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all, s, k, more.plain(env, 3n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q16)))))
    case Fl.Code.pair{+b, +a, +d}:
      got.has([a], env, n, +as => +m => Fl.Code.pair{b, Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), g, q18 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k))), q18, q19 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), atom.keep(a, env, s, k, q19)), q19 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q19)))), q18 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all), s, k), join.has(d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q18)))))
    case Fl.Code.data{+a, +d}:
      got.has([a], env, n, +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(Sl.Join.limit(), d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, m, env, ks, ws, h, all)}), s, k, pl, bool.has(Sl.Atom.is_u32(ks, At(env, a)), u => Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), u => Fl.Code.data{At(env, a), Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all)}, s, k, e => Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k)), g, q22 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k)), q22, q23 => u32.no(a, env, ks, s, k, Boo.True(Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k)), e, q23), q23 => join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q23))), q22 => join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q22))), Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k))), g, q20 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k))), q20, q21 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), atom.keep(a, env, s, k, q21)), q21 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q21)))), q20 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q20))))))
    case Fl.Code.rfl{+a, +d}:
      got.has([a], env, n, +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), d, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k))), g, q24 => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k))), q24, q25 => Boo.or.l(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), atom.keep(a, env, s, k, q25)), q25 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(d, s, k), Helds.has(ws, s, k), q25)))), q24 => Boo.or.r(Atom.has(At(env, a), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), d, n, env, ks, ws, h, all), s, k), join.has(d, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), Helds.has(ws, s, k), q24)))))
    case Fl.Code.mat{+a, +j, +x, +y}:
      got.has([a], env, n, +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), j, Sl.Code.join(Sl.Join.limit(), x, m, env, ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), g, q26 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q26, q27 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(a, env, s, k, q27)), q27 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q27, q28 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q28)))), q28 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q28)))))), q26 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q26))))))
    case Fl.Code.more{+a, +x, +y}:
      got.has([a], env, n, +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), x, m, env, ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), g, q29 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q29, q30 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(a, env, s, k, q30)), q30 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q30, q31 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q31)))), q31 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q31)))))), q29 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q29))))))
    case Fl.Code.num{+t, +a, +x, +y}:
      got.has([a], env, n, +as => +m => Sl.Bool.code(Nat.is_lt(Sl.Join.limit(), Sl.Join.limit()) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(Sl.Join.limit(), x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}), s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), g, q32 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q32, q33 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(a, env, s, k, q33)), q33 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q33, q34 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all, s, k, pl, Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q34)))), q34 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q34)))))), q32 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q32))))))
    case Fl.Code.test{+l, +a, +b, +x, +y}:
      got.has([a, b], env, n, +as => +m => Fl.Code.test{l, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(Sl.Join.limit(), x, m, env, ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), g, q35 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), q35, q36 => Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q36))), q36 => Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q36)))), q35 => Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, n, env, ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q35)))))
    case Fl.Code.len{+a, +x, +y}:
      got.has([a], env, n, +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), g, q37 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q37, q38 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(a, env, s, k, q38)), q38 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q38, q39 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q39)))), q39 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q39)))))), q37 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q37))))))
    case Fl.Code.at{+a, +u, +i, +x, +y}:
      got.has([a, u, i], env, n, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), g, q40 => Boo.or.case(Atom.has(a, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q40, q41 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(a, env, s, k, q41)), q41 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)))), q41, q42 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q42)))), q42 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q42)))))), q40 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q40))))))
    case Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      got.has([a, u, i, v], env, n, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(Sl.Join.limit(), x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(Sl.Join.limit(), y, m, env, ks, ws, h, all)}, s, k, pl, Boo.or.case(Bool.or(Atom.has(a, s, k), Bool.or(Atom.has(v, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)))), Helds.has(ws, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), g, q43 => Boo.or.case(Atom.has(a, s, k), Bool.or(Atom.has(v, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k))), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q43, q44 => Boo.or.l(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), atom.keep(a, env, s, k, q44)), q44 => Boo.or.case(Atom.has(v, s, k), Bool.or(Code.has(x, s, k), Code.has(y, s, k)), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q44, q45 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.l(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), atom.keep(v, env, s, k, q45))), q45 => Boo.or.case(Code.has(x, s, k), Code.has(y, s, k), Boo.True(Bool.or(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))))), q45, q46 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.l(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q46))))), q46 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(y, s, k), Helds.has(ws, s, k), q46)))))))), q43 => Boo.or.r(Atom.has(At(env, a), s, k), Bool.or(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k))), Boo.or.r(Atom.has(At(env, v), s, k), Bool.or(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k)), Boo.or.r(Code.has(Sl.Code.join(Sl.Join.limit(), x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all), s, k), Code.has(Sl.Code.join(Sl.Join.limit(), y, n, env, ks, ws, h, all), s, k), join.has(y, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(y, s, k), Helds.has(ws, s, k), q43)))))))
    case Fl.Code.ret{+a}:
      sym.has(a, env, j => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(23n, f, n, Con{Sl.Sym.ctor{j, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)), u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), s, k, pl, got.has([a], env, n, as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), s, k, pl, helds.has(ws, Fl.Code.ret{At(env, a)}, s, k, Boo.or.case(Atom.has(a, s, k), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.ret{At(env, a)}, s, k), Helds.has(ws, s, k))), g, q47 => Boo.or.l(Code.has(Fl.Code.ret{At(env, a)}, s, k), Helds.has(ws, s, k), atom.keep(a, env, s, k, q47)), q47 => Boo.or.r(Code.has(Fl.Code.ret{At(env, a)}, s, k), Helds.has(ws, s, k), q47)))))
    case Fl.Code.eval{+a}:
      got.has([a], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), s, k, pl, helds.has(ws, Fl.Code.eval{At(env, a)}, s, k, Boo.or.case(Atom.has(a, s, k), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.eval{At(env, a)}, s, k), Helds.has(ws, s, k))), g, q48 => Boo.or.l(Code.has(Fl.Code.eval{At(env, a)}, s, k), Helds.has(ws, s, k), atom.keep(a, env, s, k, q48)), q48 => Boo.or.r(Code.has(Fl.Code.eval{At(env, a)}, s, k), Helds.has(ws, s, k), q48))))
    case Fl.Code.app{+d, +a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.app{d, At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), g, q49 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), Boo.True(Bool.or(Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), q49, q50 => Boo.or.l(Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q50))), q50 => Boo.or.l(Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q50)))), q49 => Boo.or.r(Code.has(Fl.Code.app{d, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), q49))))
    case Fl.Code.apply{+t, +a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.apply{t, At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), g, q51 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), Boo.True(Bool.or(Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), q51, q52 => Boo.or.l(Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q52))), q52 => Boo.or.l(Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q52)))), q51 => Boo.or.r(Code.has(Fl.Code.apply{t, At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), q51))))
    case Fl.Code.min{+a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl, helds.has(ws, Fl.Code.min{At(env, a), At(env, b)}, s, k, Boo.or.case(Bool.or(Atom.has(a, s, k), Atom.has(b, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), g, q53 => Boo.or.case(Atom.has(a, s, k), Atom.has(b, s, k), Boo.True(Bool.or(Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k))), q53, q54 => Boo.or.l(Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.l(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(a, env, s, k, q54))), q54 => Boo.or.l(Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), Boo.or.r(Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), atom.keep(b, env, s, k, q54)))), q53 => Boo.or.r(Code.has(Fl.Code.min{At(env, a), At(env, b)}, s, k), Helds.has(ws, s, k), q53))))
    case Fl.Code.jump{+f, +as}:
      got.has(as, env, n, +bs => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), bs, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), j => z => +i => Sl.Code.join(23n, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all)), s, k, pl, next.has(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), Ats(as, env), ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, Ats(as, env)}), j => z => +i => Sl.Code.join(23n, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all), s, k, helds.has(ws, Fl.Code.jump{f, Ats(as, env)}, s, k, Boo.or.case(Bool.or(Fun.Fn.is(f, s, k), Atoms.has(as, s, k)), Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.jump{f, Ats(as, env)}, s, k), Helds.has(ws, s, k))), g, q55 => Boo.or.case(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Boo.True(Bool.or(Code.has(Fl.Code.jump{f, Ats(as, env)}, s, k), Helds.has(ws, s, k))), q55, q56 => Boo.or.l(Code.has(Fl.Code.jump{f, Ats(as, env)}, s, k), Helds.has(ws, s, k), Boo.or.l(Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), q56)), q56 => Boo.or.l(Code.has(Fl.Code.jump{f, Ats(as, env)}, s, k), Helds.has(ws, s, k), Boo.or.r(Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), atoms.keep(as, env, s, k, q56)))), q55 => Boo.or.r(Code.has(Fl.Code.jump{f, Ats(as, env)}, s, k), Helds.has(ws, s, k), q55)))))
    case Fl.Code.stuck{}:
      helds.has(ws, Fl.Code.stuck{}, s, k, Boo.or.case(False{}, Helds.has(ws, s, k), Boo.True(Bool.or(Code.has(Fl.Code.stuck{}, s, k), Helds.has(ws, s, k))), g, q57 => K.ff(Boo.True(Bool.or(Code.has(Fl.Code.stuck{}, s, k), Helds.has(ws, s, k))), q57), q57 => Boo.or.r(Code.has(Fl.Code.stuck{}, s, k), Helds.has(ws, s, k), q57)))

# Blocks
# ------

def walk.has(t: Sl.Walk, +c: Fl.Code, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(Code.has(c, s, k))) -> Boo.True(Code.has(Sl.Walk.code(t, c), s, k)):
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

def go.has(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Blocks.join.go(bs, h, all), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +env = Sl.Syms.atoms(Sl.Locs.from(n, 0n))
      +t = Sl.Walk.of(h, all, Fl.Block{f, w, n, c})
      +j = Sl.Code.join(Sl.Join.limit(), c, n, env, Nil{}, Nil{}, h, all)
      Boo.or.map(Code.has(c, s, k), S.Blocks.has(rest, s, k), Code.has(Sl.Walk.code(t, j), s, k), S.Blocks.has(Sl.Blocks.join.go(rest, h, all), s, k), g,
        q => walk.has(t, j, s, k, join.has(c, n, env, Nil{}, Nil{}, h, all, s, k, atoms.plain(Sl.Locs.from(n, 0n)), Boo.or.l(Code.has(c, s, k), False{}, q))), q => go.has(rest, h, all, s, k, q))

def fit.has(fit: Bool, -js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, -s: Nt.Side, -k: Fun.Name(), g: Boo.True(S.Blocks.has(js, s, k)), h: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Joined.if(fit, js, bs), s, k)):
  match fit:
    case True{}:
      g
    case False{}:
      h

def open.has(b: Bool, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +g: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Open.blocks(b, bs), s, k)):
  match b:
    case True{}:
      +js = Sl.Blocks.join(bs)
      fit.has(Sl.Blocks.fit(js), js, bs, s, k, go.has(bs, Sl.Blocks.home(bs), bs, s, k, g), g)
    case False{}:
      g

# Better codes
# ------------

def better.has(a: Fl.Block, +b: Fl.Block, +m: U32, +s: Nt.Side, +k: Fun.Name(), h: Be.Better(a, b, m), +g: Boo.True(S.Blocks.has([a], s, k))) -> Boo.True(S.Blocks.has([b], s, k)):
  match a:
    case Fl.Block{+f, +w, +n, +c}:
      match h:
        case Inl{e}:
          %e : Boo.True(S.Blocks.has([_], s, k))
          g
        case Inr{Tuple{+d, Tuple{+t, Tuple{_, e}}}}:
          %e : Boo.True(S.Blocks.has([_], s, k))
          Boo.or.l(S.Code.has(d, s, k), False{}, Rn.walk(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}, s, k, t, S.or.none(S.Code.has(c, s, k), g)))

def cons.l(a: Fl.Block, +r: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Blocks.has([a], s, k))) -> Boo.True(S.Blocks.has(Con{a, r}, s, k)):
  match a:
    case Fl.Block{_, _, _, +c}:
      Boo.or.l(S.Code.has(c, s, k), S.Blocks.has(r, s, k), S.or.none(S.Code.has(c, s, k), h))

def cons.r(a: Fl.Block, +r: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), h: Boo.True(S.Blocks.has(r, s, k))) -> Boo.True(S.Blocks.has(Con{a, r}, s, k)):
  match a:
    case Fl.Block{_, _, _, +c}:
      Boo.or.r(S.Code.has(c, s, k), S.Blocks.has(r, s, k), h)

def all.has(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, +m: U32, +s: Nt.Side, +k: Fun.Name(), h: Be.All(as, bs, m), +g: Boo.True(S.Blocks.has(as, s, k))) -> Boo.True(S.Blocks.has(bs, s, k)):
  match as bs:
    case Nil{} Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +r} Con{+b, +q}:
      (x, y) = h
      Boo.or.case(S.Code.has(c, s, k), S.Blocks.has(r, s, k), Boo.True(S.Blocks.has(Con{b, q}, s, k)), g,
        z => cons.l(b, q, s, k, better.has(Fl.Block{f, w, n, c}, b, m, s, k, x, Boo.or.l(S.Code.has(c, s, k), False{}, z))),
        z => cons.r(b, q, s, k, all.has(r, q, m, s, k, y, z)))
    case Nil{} Con{+b, +q}:
      K.ff(Boo.True(S.Blocks.has(Con{b, q}, s, k)), g)
    case Con{+a, +r} Nil{}:
      Empty.absurd(Boo.True(S.Blocks.has(Nil{}, s, k)), h)

def better.bare(a: Fl.Block, +b: Fl.Block, +m: U32, h: Be.Better(a, b, m), +g: Boo.True(B.Block.is_bare(a))) -> Boo.True(B.Block.is_bare(b)):
  match a:
    case Fl.Block{+f, +w, +n, +c}:
      match h:
        case Inl{e}:
          %e : Boo.True(B.Block.is_bare(_))
          g
        case Inr{Tuple{+d, Tuple{_, Tuple{+t, e}}}}:
          %e : Boo.True(B.Block.is_bare(_))
          B.block.fits(Fl.Block{f, w, n, d}, m, Be.small.fits(f, w, n, d, m, K.and.l(Fl.Way.fits(w, n), B.Code.is_bare(c), g), t))

def all.bare(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, +m: U32, h: Be.All(as, bs, m), +g: Boo.True(B.Blocks.are_bare(as))) -> Boo.True(B.Blocks.are_bare(bs)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q}:
      (x, y) = h
      Boo.and.i(B.Block.is_bare(b), B.Blocks.are_bare(q), better.bare(a, b, m, x, K.and.l(B.Block.is_bare(a), B.Blocks.are_bare(r), g)), all.bare(r, q, m, y, K.and.r(B.Block.is_bare(a), B.Blocks.are_bare(r), g)))
    case Nil{} Con{+b, +q}:
      Empty.absurd(Boo.True(B.Blocks.are_bare(Con{b, q})), h)
    case Con{+a, +r} Nil{}:
      {==}

# FACT: a home that blocks name is one that their object names
def obj.has(+bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +b: Boo.True(B.Blocks.are_bare(bs)), h: Boo.True(Bp.Homes.has(Bp.Blocks.homes(bs), Nt.Home.def{s, k}))) -> Boo.True(Fun.Funs.has(Sl.Home.funs(bs), s, k)):
  S.sel.has(Sl.Home.blocks(bs), s, k, all.has(Sl.Home.joined(bs), Sl.Home.blocks(bs), Sl.Join.room(), s, k, Be.all.home(Sl.Home.joined(bs)), open.has(Sl.Blocks.are_open(bs), bs, s, k, (%S.blocks.homes(bs, s, k, b) : Boo.True(_); h))))

# Constants with no cell
# ----------------------

# a joined block fits, so no constant of it has a cell
def fit.bare(bs: List<&2, Fl.Block>, +h: Boo.True(Sl.Blocks.fit(bs))) -> Boo.True(B.Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Boo.and.i(B.Block.is_bare(b), B.Blocks.are_bare(rest), B.block.fits(b, Sl.Join.room(), K.and.l(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)), fit.bare(rest, K.and.r(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)))

def if.bare(fit: Bool, +js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, e: {Sl.Blocks.fit(js) == fit : Bool}, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Joined.if(fit, js, bs))):
  match fit:
    case True{}:
      fit.bare(js, e)
    case False{}:
      h

def open.bare(b: Bool, +bs: List<&2, Fl.Block>, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Open.blocks(b, bs))):
  match b:
    case True{}:
      +js = Sl.Blocks.join(bs)
      if.bare(Sl.Blocks.fit(js), js, bs, {==}, h)
    case False{}:
      h

# FACT
def home.bare(+bs: List<&2, Fl.Block>, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Home.blocks(bs))):
  all.bare(Sl.Home.joined(bs), Sl.Home.blocks(bs), Sl.Join.room(), Be.all.home(Sl.Home.joined(bs)), open.bare(Sl.Blocks.are_open(bs), bs, h))

# The homes of joined blocks
# --------------------------

def go.of(bs: List<&2, Fl.Block>, +g: Nt.Home, +all: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Blocks.join.go(bs, g, all), h, u)):
  match bs:
    case Nil{}:
      e
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +b = {Fl.Block{f, w, n, c} : Fl.Block}
      Boo.and.i(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(Sl.Blocks.join.go(rest, g, all), h, 1n+u), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), e),
        go.of(rest, g, all, h, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), e)))

def fit.of(fit: Bool, -js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, -h: Nt.Home, -u: Nat, g: Boo.True(Fs.Blocks.are_of(js, h, u)), e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Joined.if(fit, js, bs), h, u)):
  match fit:
    case True{}:
      g
    case False{}:
      e

def open.of(b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Open.blocks(b, bs), h, u)):
  match b:
    case True{}:
      +js = Sl.Blocks.join(bs)
      fit.of(Sl.Blocks.fit(js), js, bs, h, u, go.of(bs, Sl.Blocks.home(bs), bs, h, u, e), e)
    case False{}:
      e

# FACT: no function of the home h is one of another home
def home.apart(+bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Home.funs(bs), s, k):
  S.sel.apart(Sl.Home.blocks(bs), h, u, s, k, Be.home.of(Sl.Home.joined(bs), h, u, open.of(Sl.Blocks.are_open(bs), bs, h, u, e)), ne)
