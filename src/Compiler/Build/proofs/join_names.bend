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
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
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
      Boo.and.i(Sym.is_atom(y), Syms.are_atoms(List.append(&2, Sl.Sym, rest, r)), Kt.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h), append.plain(rest, r, K.and.r(Sym.is_atom(y), Syms.are_atoms(rest), h), g))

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
      Kt.and.l(Sym.is_atom(y), Syms.are_atoms(rest), h)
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

def or1(+a: Bool, +b: Bool, +w: Bool, +a1: Bool, +b1: Bool, g: Boo.True(Bool.or(Bool.or(a, b), w)),
  fa: Boo.True(a) -> Boo.True(a1), fb: Boo.True(Bool.or(b, w)) -> Boo.True(b1)) -> Boo.True(Bool.or(a1, b1)):
  Boo.or.map(a, Bool.or(b, w), a1, b1, (%Boo.or.assoc(a, b, w) : Boo.True(_); g), fa, fb)

def or2(+a: Bool, +b: Bool, +c: Bool, +w: Bool, +a1: Bool, +b1: Bool, +c1: Bool, g: Boo.True(Bool.or(Bool.or(a, Bool.or(b, c)), w)),
  fa: Boo.True(a) -> Boo.True(a1), fb: Boo.True(Bool.or(b, w)) -> Boo.True(b1), fc: Boo.True(Bool.or(c, w)) -> Boo.True(c1)) -> Boo.True(Bool.or(a1, Bool.or(b1, c1))):
  or1(a, Bool.or(b, c), w, a1, Bool.or(b1, c1), g, fa, q => or1(b, c, w, b1, c1, q, r => fb(Boo.or.l(b, w, r)), fc))

def or3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +w: Bool, +a1: Bool, +b1: Bool, +c1: Bool, +d1: Bool, g: Boo.True(Bool.or(Bool.or(a, Bool.or(b, Bool.or(c, d))), w)),
  fa: Boo.True(a) -> Boo.True(a1), fb: Boo.True(b) -> Boo.True(b1), fc: Boo.True(Bool.or(c, w)) -> Boo.True(c1), fd: Boo.True(Bool.or(d, w)) -> Boo.True(d1)) -> Boo.True(Bool.or(a1, Bool.or(b1, Bool.or(c1, d1)))):
  or1(a, Bool.or(b, Bool.or(c, d)), w, a1, Bool.or(b1, Bool.or(c1, d1)), g, fa, q => or2(b, c, d, w, b1, c1, d1, q, fb, fc, fd))

def or.end(+a: Bool, +w: Bool, +a1: Bool, g: Boo.True(Bool.or(a, w)), fa: Boo.True(a) -> Boo.True(a1)) -> Boo.True(Bool.or(a1, w)):
  Boo.or.map(a, w, a1, w, g, fa, q => q)

def or.end2(+a: Bool, +b: Bool, +w: Bool, +a1: Bool, +b1: Bool, g: Boo.True(Bool.or(Bool.or(a, b), w)), fa: Boo.True(a) -> Boo.True(a1), fb: Boo.True(b) -> Boo.True(b1)) -> Boo.True(Bool.or(Bool.or(a1, b1), w)):
  or.end(Bool.or(a, b), w, Bool.or(a1, b1), g, q => Boo.or.map(a, b, a1, b1, q, fa, fb))

# THE HEART: what c or a frame that waits names, the new code names
def join.has(~limits: Cfg.Limits, z: Nat, +eq: Boo.True(Nat.is_eq(z, Cfg.limit(~Sl.Join.limit(limits)))), c: Fl.Code, +n: Nat, +env: List<&2, Sl.Sym>, +ks: List<&2, Sl.Known>, +ws: List<&2, Sl.Held>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +pl: Boo.True(Syms.are_atoms(env)), +g: Boo.True(Bool.or(Code.has(c, s, k), Helds.has(ws, s, k)))) -> Boo.True(Code.has(Sl.Code.join(~limits, z, c, n, env, ks, ws, h, all), s, k)):
  match z c:
    case +z0 Fl.Code.op{+o, +d}:
      +o1 = Sl.Op.on(o, Ats(Sl.Op.atoms(o), env))
      +jd = Sl.Code.join(~limits, z0, d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, o1}, ks}, ws, h, all)
      got.has(Sl.Op.atoms(o), env, n, +as => +m => Fl.Code.op{Sl.Op.on(o, as), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), Con{Sl.Known.op{m, Sl.Op.on(o, as)}, ks}, ws, h, all)}, s, k, pl,
        or1(Op.has(o, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Op.has(o1, s, k), Code.has(jd, s, k), g,
          q => op.keep(o, env, s, k, q),
          q => join.has(~limits, z0, eq, d, 1n+n, Sl.Syms.more(env, 1n, n), Con{Sl.Known.op{n, o1}, ks}, ws, h, all, s, k, more.plain(env, 1n, n, pl), q)))
    case +z0 Fl.Code.push{+f, +as, +d}:
      +hw = Helds.has(ws, s, k)
      +ws1 = {Con{Sl.Held{f, Ats(as, env)}, ws} : List<&2, Sl.Held>}
      +hw1 = Helds.has(ws1, s, k)
      +hd = Code.has(d, s, k)
      +hf = Fun.Fn.is(f, s, k)
      +has1 = Atoms.has(Ats(as, env), s, k)
      +g1 = Boo.or.case(Bool.or(hf, Bool.or(Atoms.has(as, s, k), hd)), hw, Boo.True(Bool.or(hd, hw1)), g,
        q => Boo.or.case(hf, Bool.or(Atoms.has(as, s, k), hd), Boo.True(Bool.or(hd, hw1)), q,
          r => Boo.or.r(hd, hw1, Boo.or.l(hf, Bool.or(has1, hw), r)),
          r => Boo.or.case(Atoms.has(as, s, k), hd, Boo.True(Bool.or(hd, hw1)), r,
            u => Boo.or.r(hd, hw1, Boo.or.r(hf, Bool.or(has1, hw), Boo.or.l(has1, hw, atoms.keep(as, env, s, k, u)))),
            u => Boo.or.l(hd, hw1, u))),
        q => Boo.or.r(hd, hw1, Boo.or.r(hf, Bool.or(has1, hw), Boo.or.r(has1, hw, q))))
      got.has(as, env, n, bs => m => Sl.Code.join(~limits, z0, d, m, env, ks, Con{Sl.Held{f, bs}, ws}, h, all), s, k, pl,
        join.has(~limits, z0, eq, d, n, env, ks, ws1, h, all, s, k, pl, g1))
    case +z0 Fl.Code.norm{+a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all)
      sym.has(a, env, j => as => Sl.Code.join(~limits, z0, d, n, List.append(&2, Sl.Sym, env, [Sl.Sym.ctor{j, as}]), ks, ws, h, all),
        u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}), s, k, pl,
        got.has([a], env, n, +as => +m => Fl.Code.norm{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all)}, s, k, pl,
          or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
            q => atom.keep(a, env, s, k, q),
            q => join.has(~limits, z0, eq, d, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), q))))
    case +z0 Fl.Code.arm{+a, +j, +r, +x, +o, +y}:
      +jx = Sl.Code.join(~limits, z0, x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all)
      +jo = Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      sym.has(a, env, i => as => Sl.Arm.code(i, as, j, r, bs => Sl.Code.join(~limits, z0, x, n, List.append(&2, Sl.Sym, env, bs), ks, ws, h, all), u => Sl.Code.join(~limits, z0, o, n, env, ks, ws, h, all), u => Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)),
        u => Sl.Got.code(Sl.Gots.of([a], env, n), +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), s, k, pl,
        got.has([a], env, n, +as => +m => Fl.Code.arm{Sl.Atoms.nth(as, 0n), j, r, Sl.Code.join(~limits, z0, x, Nat.add(r, m), Sl.Syms.more(env, r, m), ks, ws, h, all), Sl.Code.join(~limits, z0, o, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
          or3(Atom.has(a, s, k), Code.has(x, s, k), Code.has(o, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jo, s, k), Code.has(jy, s, k), g,
            q => atom.keep(a, env, s, k, q),
            q => join.has(~limits, z0, eq, x, Nat.add(r, n), Sl.Syms.more(env, r, n), ks, ws, h, all, s, k, more.plain(env, r, n, pl), Boo.or.l(Code.has(x, s, k), Helds.has(ws, s, k), q)),
            q => join.has(~limits, z0, eq, o, n, env, ks, ws, h, all, s, k, pl, q),
            q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q))))
    case +z0 Fl.Code.open{+a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.open{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl,
        or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), q)))
    case +z0 Fl.Code.split{+b, +a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.split{b, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl,
        or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), q)))
    case +z0 Fl.Code.unpair{+a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.unpair{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 3n+m, Sl.Syms.more(env, 3n, m), ks, ws, h, all)}, s, k, pl,
        or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, d, 3n+n, Sl.Syms.more(env, 3n, n), ks, ws, h, all, s, k, more.plain(env, 3n, n, pl), q)))
    case +z0 Fl.Code.pair{+b, +a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.pair{b, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, 2n+m, Sl.Syms.more(env, 2n, m), ks, ws, h, all)}, s, k, pl,
        or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, d, 2n+n, Sl.Syms.more(env, 2n, n), ks, ws, h, all, s, k, more.plain(env, 2n, n, pl), q)))
    case +z0 Fl.Code.data{+a, +d}:
      +hw = Helds.has(ws, s, k)
      +jd = Sl.Code.join(~limits, z0, d, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Sl.Bool.code(Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n)), u => Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}), s, k, pl,
        bool.has(Sl.Atom.is_u32(ks, At(env, a)), u => jd, u => Fl.Code.data{At(env, a), jd}, s, k,
          e => Boo.or.case(Bool.or(Atom.has(a, s, k), Code.has(d, s, k)), hw, Boo.True(Code.has(jd, s, k)), g,
            q => Boo.or.case(Atom.has(a, s, k), Code.has(d, s, k), Boo.True(Code.has(jd, s, k)), q,
              r => u32.no(a, env, ks, s, k, Boo.True(Code.has(jd, s, k)), e, r),
              r => join.has(~limits, z0, eq, d, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(d, s, k), hw, r))),
            q => join.has(~limits, z0, eq, d, n, env, ks, ws, h, all, s, k, pl, Boo.or.r(Code.has(d, s, k), hw, q))),
          or1(Atom.has(a, s, k), Code.has(d, s, k), hw, Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
            q => atom.keep(a, env, s, k, q),
            q => join.has(~limits, z0, eq, d, n, env, ks, ws, h, all, s, k, pl, q))))
    case +z0 Fl.Code.rfl{+a, +d}:
      +jd = Sl.Code.join(~limits, z0, d, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.rfl{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, d, m, env, ks, ws, h, all)}, s, k, pl,
        or1(Atom.has(a, s, k), Code.has(d, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jd, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, d, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.mat{+a, +j, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, n, env, ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.mat{Sl.Atoms.nth(as, 0n), j, Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or2(Atom.has(a, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, x, n, env, ks, ws, h, all, s, k, pl, q),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.more{+a, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, n, env, ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.more{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or2(Atom.has(a, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, x, n, env, ks, ws, h, all, s, k, pl, q),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.num{+t, +a, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Sl.Bool.code(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, Sl.Atoms.nth(as, 0n))), u => Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, m, env, Sl.Known.num(ks, t, Sl.Atoms.nth(as, 0n)), ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}), s, k, pl,
        bool.has(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))) && (Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, At(env, a))), u => Sl.Code.join(~limits, z0, x, n, env, ks, ws, h, all), u => Fl.Code.num{t, At(env, a), jx, jy}, s, k,
          e => Kt.ft(Boo.True(Code.has(Sl.Code.join(~limits, z0, x, n, env, ks, ws, h, all), s, k)),
            Equal.trans(Bool, True{}, Nat.is_eq(z0, Cfg.limit(~Sl.Join.limit(limits))), False{},
              Equal.sym(Bool, Nat.is_eq(z0, Cfg.limit(~Sl.Join.limit(limits))), True{}, eq),
              Kt.lt.ne(z0, Cfg.limit(~Sl.Join.limit(limits)), Kt.and.l(Nat.is_lt(z0, Cfg.limit(~Sl.Join.limit(limits))), Sl.Num.is_u32(t) && Sl.Atom.is_u32(ks, At(env, a)), e)))),
          or2(Atom.has(a, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
            q => atom.keep(a, env, s, k, q),
            q => join.has(~limits, z0, eq, x, n, env, Sl.Known.num(ks, t, At(env, a)), ws, h, all, s, k, pl, q),
            q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q))))
    case +z0 Fl.Code.test{+l, +a, +b, +x, +y}:
      +hw = Helds.has(ws, s, k)
      +jx = Sl.Code.join(~limits, z0, x, n, env, ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a, b], env, n, +as => +m => Fl.Code.test{l, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Code.join(~limits, z0, x, m, env, ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or1(Code.has(x, s, k), Code.has(y, s, k), hw, Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => join.has(~limits, z0, eq, x, n, env, ks, ws, h, all, s, k, pl, Boo.or.l(Code.has(x, s, k), hw, q)),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.len{+a, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a], env, n, +as => +m => Fl.Code.len{Sl.Atoms.nth(as, 0n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or2(Atom.has(a, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), q),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.at{+a, +u, +i, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a, u, i], env, n, +as => +m => Fl.Code.at{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or2(Atom.has(a, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => join.has(~limits, z0, eq, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), q),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case +z0 Fl.Code.put{+a, +u, +i, +v, +x, +y}:
      +jx = Sl.Code.join(~limits, z0, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all)
      +jy = Sl.Code.join(~limits, z0, y, n, env, ks, ws, h, all)
      got.has([a, u, i, v], env, n, +as => +m => Fl.Code.put{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n), Sl.Atoms.nth(as, 2n), Sl.Atoms.nth(as, 3n), Sl.Code.join(~limits, z0, x, 1n+m, Sl.Syms.more(env, 1n, m), ks, ws, h, all), Sl.Code.join(~limits, z0, y, m, env, ks, ws, h, all)}, s, k, pl,
        or3(Atom.has(a, s, k), Atom.has(v, s, k), Code.has(x, s, k), Code.has(y, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, v), s, k), Code.has(jx, s, k), Code.has(jy, s, k), g,
          q => atom.keep(a, env, s, k, q),
          q => atom.keep(v, env, s, k, q),
          q => join.has(~limits, z0, eq, x, 1n+n, Sl.Syms.more(env, 1n, n), ks, ws, h, all, s, k, more.plain(env, 1n, n, pl), q),
          q => join.has(~limits, z0, eq, y, n, env, ks, ws, h, all, s, k, pl, q)))
    case 0n Fl.Code.ret{+a}:
      got.has([a], env, n, as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), s, k, pl,
        helds.has(ws, Fl.Code.ret{At(env, a)}, s, k, or.end(Atom.has(a, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), g, q => atom.keep(a, env, s, k, q))))
    case 1n++p Fl.Code.ret{+a}:
      sym.has(a, env, j => as => Sl.Held.code(ws, Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), h, all, f => bs => rest => Sl.Code.join(~limits, p, f, n, Con{Sl.Sym.ctor{j, as}, Sl.Syms.atoms(bs)}, ks, rest, h, all)),
        u => Sl.Got.code(Sl.Gots.of([a], env, n), as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)})), s, k, pl,
        got.has([a], env, n, as => m => Sl.Helds.code(ws, Fl.Code.ret{Sl.Atoms.nth(as, 0n)}), s, k, pl,
          helds.has(ws, Fl.Code.ret{At(env, a)}, s, k, or.end(Atom.has(a, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), g, q => atom.keep(a, env, s, k, q)))))
    case _ Fl.Code.eval{+a}:
      got.has([a], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.eval{Sl.Atoms.nth(as, 0n)}), s, k, pl,
        helds.has(ws, Fl.Code.eval{At(env, a)}, s, k, or.end(Atom.has(a, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), g, q => atom.keep(a, env, s, k, q))))
    case _ Fl.Code.app{+d, +a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.app{d, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl,
        helds.has(ws, Fl.Code.app{d, At(env, a), At(env, b)}, s, k, or.end2(Atom.has(a, s, k), Atom.has(b, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))))
    case _ Fl.Code.apply{+t, +a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.apply{t, Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl,
        helds.has(ws, Fl.Code.apply{t, At(env, a), At(env, b)}, s, k, or.end2(Atom.has(a, s, k), Atom.has(b, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))))
    case _ Fl.Code.min{+a, +b}:
      got.has([a, b], env, n, +as => m => Sl.Helds.code(ws, Fl.Code.min{Sl.Atoms.nth(as, 0n), Sl.Atoms.nth(as, 1n)}), s, k, pl,
        helds.has(ws, Fl.Code.min{At(env, a), At(env, b)}, s, k, or.end2(Atom.has(a, s, k), Atom.has(b, s, k), Helds.has(ws, s, k), Atom.has(At(env, a), s, k), Atom.has(At(env, b), s, k), g, q => atom.keep(a, env, s, k, q), q => atom.keep(b, env, s, k, q))))
    case 0n Fl.Code.jump{+f, +as}:
      got.has(as, env, n, bs => m => Sl.Helds.code(ws, Fl.Code.jump{f, bs}), s, k, pl,
        helds.has(ws, Fl.Code.jump{f, Ats(as, env)}, s, k, or.end2(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Helds.has(ws, s, k), Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), g, q => q, q => atoms.keep(as, env, s, k, q))))
    case 1n++p Fl.Code.jump{+f, +as}:
      got.has(as, env, n, +bs => +m => Sl.Next.code(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), bs, ks), m, Sl.Helds.code(ws, Fl.Code.jump{f, bs}), j => z => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all)), s, k, pl,
        next.has(Sl.Next.of(Sl.Walk.at(Sl.Block.at(all, f, h), h, all), Ats(as, env), ks), n, Sl.Helds.code(ws, Fl.Code.jump{f, Ats(as, env)}), j => z => +i => Sl.Code.join(~limits, p, Fl.Code.ret{Sl.Loc(0n)}, i, [z], List.append(&2, Sl.Known, j, ks), ws, h, all), s, k,
          helds.has(ws, Fl.Code.jump{f, Ats(as, env)}, s, k, or.end2(Fun.Fn.is(f, s, k), Atoms.has(as, s, k), Helds.has(ws, s, k), Fun.Fn.is(f, s, k), Atoms.has(Ats(as, env), s, k), g, q => q, q => atoms.keep(as, env, s, k, q)))))
    case _ Fl.Code.stuck{}:
      helds.has(ws, Fl.Code.stuck{}, s, k, g)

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

def go.has(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), g: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Blocks.join.go(~limits, bs, h, all), s, k)):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +env = Sl.Syms.atoms(Sl.Locs.from(n, 0n))
      +t = Sl.Walk.of(h, all, Fl.Block{f, w, n, c})
      +j = Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, env, Nil{}, Nil{}, h, all)
      Boo.or.map(Code.has(c, s, k), S.Blocks.has(rest, s, k), Code.has(Sl.Walk.code(t, j), s, k), S.Blocks.has(Sl.Blocks.join.go(~limits, rest, h, all), s, k), g,
        q => walk.has(t, j, s, k, join.has(~limits, Cfg.limit(~Sl.Join.limit(limits)), Kt.eq.refl(Cfg.limit(~Sl.Join.limit(limits))), c, n, env, Nil{}, Nil{}, h, all, s, k, atoms.plain(Sl.Locs.from(n, 0n)), Boo.or.l(Code.has(c, s, k), False{}, q))), q => go.has(~limits, rest, h, all, s, k, q))

def fit.has(fit: Bool, -js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, -s: Nt.Side, -k: Fun.Name(), g: Boo.True(S.Blocks.has(js, s, k)), h: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Joined.if(fit, js, bs), s, k)):
  match fit:
    case True{}:
      g
    case False{}:
      h

def open.has(~limits: Cfg.Limits, b: Bool, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +g: Boo.True(S.Blocks.has(bs, s, k))) -> Boo.True(S.Blocks.has(Sl.Open.blocks(~limits, b, bs), s, k)):
  match b:
    case True{}:
      +js = Sl.Blocks.join(~limits, bs)
      fit.has(Sl.Blocks.fit(js), js, bs, s, k, go.has(~limits, bs, Sl.Blocks.home(bs), bs, s, k, g), g)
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
          B.block.fits(Fl.Block{f, w, n, d}, m, Be.small.fits(f, w, n, d, m, Kt.and.l(Fl.Way.fits(w, n), B.Code.is_bare(c), g), t))

def all.bare(as: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, +m: U32, h: Be.All(as, bs, m), +g: Boo.True(B.Blocks.are_bare(as))) -> Boo.True(B.Blocks.are_bare(bs)):
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +q}:
      (x, y) = h
      Boo.and.i(B.Block.is_bare(b), B.Blocks.are_bare(q), better.bare(a, b, m, x, Kt.and.l(B.Block.is_bare(a), B.Blocks.are_bare(r), g)), all.bare(r, q, m, y, K.and.r(B.Block.is_bare(a), B.Blocks.are_bare(r), g)))
    case Nil{} Con{+b, +q}:
      Empty.absurd(Boo.True(B.Blocks.are_bare(Con{b, q})), h)
    case Con{+a, +r} Nil{}:
      {==}

# FACT: a home that blocks name is one that their object names
def obj.has(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +s: Nt.Side, +k: Fun.Name(), +b: Boo.True(B.Blocks.are_bare(bs)), h: Boo.True(Bp.Homes.has(Bp.Blocks.homes(bs), Nt.Home.def{s, k}))) -> Boo.True(Fun.Funs.has(Sl.Home.funs(~limits, bs), s, k)):
  S.sel.has(Sl.Home.blocks(~limits, bs), s, k, all.has(Sl.Home.joined(~limits, bs), Sl.Home.blocks(~limits, bs), Sl.Join.room(), s, k, Be.all.home(Sl.Home.joined(~limits, bs)), open.has(~limits, Sl.Blocks.are_open(bs), bs, s, k, (%S.blocks.homes(bs, s, k, b) : Boo.True(_); h))))

# Constants with no cell
# ----------------------

# a joined block fits, so no constant of it has a cell
def fit.bare(bs: List<&2, Fl.Block>, +h: Boo.True(Sl.Blocks.fit(bs))) -> Boo.True(B.Blocks.are_bare(bs)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Boo.and.i(B.Block.is_bare(b), B.Blocks.are_bare(rest), B.block.fits(b, Sl.Join.room(), Kt.and.l(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)), fit.bare(rest, K.and.r(Fl.Block.fits(b, Sl.Join.room()), Sl.Blocks.fit(rest), h)))

def if.bare(fit: Bool, +js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, e: {Sl.Blocks.fit(js) == fit : Bool}, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Joined.if(fit, js, bs))):
  match fit:
    case True{}:
      fit.bare(js, e)
    case False{}:
      h

def open.bare(~limits: Cfg.Limits, b: Bool, +bs: List<&2, Fl.Block>, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Open.blocks(~limits, b, bs))):
  match b:
    case True{}:
      +js = Sl.Blocks.join(~limits, bs)
      if.bare(Sl.Blocks.fit(js), js, bs, {==}, h)
    case False{}:
      h

# FACT
def home.bare(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, h: Boo.True(B.Blocks.are_bare(bs))) -> Boo.True(B.Blocks.are_bare(Sl.Home.blocks(~limits, bs))):
  all.bare(Sl.Home.joined(~limits, bs), Sl.Home.blocks(~limits, bs), Sl.Join.room(), Be.all.home(Sl.Home.joined(~limits, bs)), open.bare(~limits, Sl.Blocks.are_open(bs), bs, h))

# The homes of joined blocks
# --------------------------

def go.of(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, +g: Nt.Home, +all: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Blocks.join.go(~limits, bs, g, all), h, u)):
  match bs:
    case Nil{}:
      e
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      +b = {Fl.Block{f, w, n, c} : Fl.Block}
      Boo.and.i(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(Sl.Blocks.join.go(~limits, rest, g, all), h, 1n+u), Kt.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), e),
        go.of(~limits, rest, g, all, h, 1n+u, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, u)), Fs.Blocks.are_of(rest, h, 1n+u), e)))

def fit.of(fit: Bool, -js: List<&2, Fl.Block>, -bs: List<&2, Fl.Block>, -h: Nt.Home, -u: Nat, g: Boo.True(Fs.Blocks.are_of(js, h, u)), e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Joined.if(fit, js, bs), h, u)):
  match fit:
    case True{}:
      g
    case False{}:
      e

def open.of(~limits: Cfg.Limits, b: Bool, +bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +e: Boo.True(Fs.Blocks.are_of(bs, h, u))) -> Boo.True(Fs.Blocks.are_of(Sl.Open.blocks(~limits, b, bs), h, u)):
  match b:
    case True{}:
      +js = Sl.Blocks.join(~limits, bs)
      fit.of(Sl.Blocks.fit(js), js, bs, h, u, go.of(~limits, bs, Sl.Blocks.home(bs), bs, h, u, e), e)
    case False{}:
      e

# FACT: no function of the home h is one of another home
def home.apart(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat, +s: Nt.Side, +k: Fun.Name(), +e: Boo.True(Fs.Blocks.are_of(bs, h, u)), +ne: {Nt.Home.is_eq(h, Nt.Home.def{s, k}) == False{} : Bool}) -> Fun.Funs.apart(Sl.Home.funs(~limits, bs), s, k):
  S.sel.apart(Sl.Home.blocks(~limits, bs), h, u, s, k, Be.home.of(Sl.Home.joined(~limits, bs), h, u, open.of(~limits, Sl.Blocks.are_open(bs), bs, h, u, e)), ne)
