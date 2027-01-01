# Programs: the homes that a value, a code and a block name
# =========================================================
#
# Build/program.bend says which homes a program needs with lists of names. Here is the same
# as a test of each part, for the parts ps of a program.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./code_data.bend as Da
import ./run_spec.bend as Rs

# The tests
# ---------

# the parts ps have the home of f, when it has a def in bk
def Fn.in(f: Nt.Fn, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  +h = Bp.Fn.home(f)
  Bool.or(Bool.not(Bp.Home.is_known(h, bk)), Fs.Parts.has(ps, h))

def Val.in(v: Fl.Val, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match v:
    case Fl.Val.tup{_, a, b}:
      Bool.and(Val.in(a, bk, ps), Val.in(b, bk, ps))
    case Fl.Val.ctor{_, vs}:
      Val.in(vs, bk, ps)
    case Fl.Val.fun{f, vs}:
      Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps))
    case Fl.Val.exp{f, vs}:
      Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps))
    case Fl.Val.con{a, b}:
      Bool.and(Val.in(a, bk, ps), Val.in(b, bk, ps))
    case _:
      True{}

def Atom.in(a: Fl.Atom, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.in(v, bk, ps)

def Atoms.in(as: List<&2, Fl.Atom>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.in(a, bk, ps), Atoms.in(rest, bk, ps))

def Op.in(o: Fl.Op, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Op.ctor{_, as}:
      Atoms.in(as, bk, ps)
    case Fl.Op.fun{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Op.exp{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Op.prim{_, _, _}:
      True{}
    case Fl.Op.pick{_, _, _, x, y}:
      Bool.and(Atom.in(x, bk, ps), Atom.in(y, bk, ps))
    case Fl.Op.whole{x}:
      Atom.in(x, bk, ps)

def Code.in(c: Fl.Code, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.in(o, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.push{f, as, d}:
      Bool.and(Fn.in(f, bk, ps), Bool.and(Atoms.in(as, bk, ps), Code.in(d, bk, ps)))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.pair{_, a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.in(a, bk, ps), Code.in(d, bk, ps))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Bool.and(Code.in(o, bk, ps), Code.in(m, bk, ps))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.test{_, _, _, h, m}:
      Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps))
    case Fl.Code.len{a, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.at{a, _, _, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)))
    case Fl.Code.put{a, _, _, x, h, m}:
      Bool.and(Atom.in(a, bk, ps), Bool.and(Atom.in(x, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps))))
    case Fl.Code.ret{a}:
      Atom.in(a, bk, ps)
    case Fl.Code.eval{a}:
      Atom.in(a, bk, ps)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.in(f, bk, ps), Atom.in(x, bk, ps))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.in(f, bk, ps), Atom.in(p, bk, ps))
    case Fl.Code.jump{f, as}:
      Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps))
    case Fl.Code.min{a, b}:
      Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps))
    case Fl.Code.stuck{}:
      True{}

def Frames.in(fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fl.Frame{f, vs}, rest}:
      Bool.and(Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps)), Frames.in(rest, bk, ps))

def Blocks.in(bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.and(Code.in(c, bk, ps), Blocks.in(rest, bk, ps))

# They say the same
# -----------------

def In(-hs: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, -b: Bool, -r: List<&2, Nt.Home>) -> Data:
  {Bp.Homes.within(hs, bk, ps) == Bool.and(b, Bp.Homes.within(r, bk, ps)) : Bool}

# the names of two parts, one after the other
def two(+a: Bool, -b: Bool, -hs: List<&2, Nt.Home>, -gs: List<&2, Nt.Home>, -r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, h: In(hs, bk, ps, a, gs), g: In(gs, bk, ps, b, r)) -> In(hs, bk, ps, Bool.and(a, b), r):
  %Equal.sym(Bool, Bp.Homes.within(hs, bk, ps), Bool.and(a, Bp.Homes.within(gs, bk, ps)), h) : {_ == Bool.and(Bool.and(a, b), Bp.Homes.within(r, bk, ps)) : Bool}
  %Equal.sym(Bool, Bp.Homes.within(gs, bk, ps), Bool.and(b, Bp.Homes.within(r, bk, ps)), g) : {Bool.and(a, _) == Bool.and(Bool.and(a, b), Bp.Homes.within(r, bk, ps)) : Bool}
  Equal.sym(Bool, Bool.and(Bool.and(a, b), Bp.Homes.within(r, bk, ps)), Bool.and(a, Bool.and(b, Bp.Homes.within(r, bk, ps))), Bo.and.assoc(a, b, Bp.Homes.within(r, bk, ps)))

def fn.in(f: Nt.Fn, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Con{Bp.Fn.home(f), r}, bk, ps, Fn.in(f, bk, ps), r):
  {==}

def val.in(v: Fl.Val, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Val.homes(v, r), bk, ps, Val.in(v, bk, ps), r):
  match v:
    case Fl.Val.tup{_, +a, +b}:
      two(Val.in(a, bk, ps), Val.in(b, bk, ps), Bp.Val.homes(a, Bp.Val.homes(b, r)), Bp.Val.homes(b, r), r, bk, ps, val.in(a, Bp.Val.homes(b, r), bk, ps), val.in(b, r, bk, ps))
    case Fl.Val.ctor{_, vs}:
      val.in(vs, r, bk, ps)
    case Fl.Val.fun{+f, +vs}:
      two(Fn.in(f, bk, ps), Val.in(vs, bk, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, r)}, Bp.Val.homes(vs, r), r, bk, ps, fn.in(f, Bp.Val.homes(vs, r), bk, ps), val.in(vs, r, bk, ps))
    case Fl.Val.exp{+f, +vs}:
      two(Fn.in(f, bk, ps), Val.in(vs, bk, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, r)}, Bp.Val.homes(vs, r), r, bk, ps, fn.in(f, Bp.Val.homes(vs, r), bk, ps), val.in(vs, r, bk, ps))
    case Fl.Val.con{+a, +b}:
      two(Val.in(a, bk, ps), Val.in(b, bk, ps), Bp.Val.homes(a, Bp.Val.homes(b, r)), Bp.Val.homes(b, r), r, bk, ps, val.in(a, Bp.Val.homes(b, r), bk, ps), val.in(b, r, bk, ps))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def atom.in(a: Fl.Atom, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Atom.homes(a, r), bk, ps, Atom.in(a, bk, ps), r):
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      val.in(v, r, bk, ps)

def atoms.in(as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Atoms.homes(as, r), bk, ps, Atoms.in(as, bk, ps), r):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      two(Atom.in(a, bk, ps), Atoms.in(rest, bk, ps), Bp.Atom.homes(a, Bp.Atoms.homes(rest, r)), Bp.Atoms.homes(rest, r), r, bk, ps, atom.in(a, Bp.Atoms.homes(rest, r), bk, ps), atoms.in(rest, r, bk, ps))

# two atoms
def both.in(+a: Fl.Atom, +b: Fl.Atom, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), bk, ps, Bool.and(Atom.in(a, bk, ps), Atom.in(b, bk, ps)), r):
  two(Atom.in(a, bk, ps), Atom.in(b, bk, ps), Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Bp.Atom.homes(b, r), r, bk, ps, atom.in(a, Bp.Atom.homes(b, r), bk, ps), atom.in(b, r, bk, ps))

# a function and some atoms
def held.in(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, bk, ps, Bool.and(Fn.in(f, bk, ps), Atoms.in(as, bk, ps)), r):
  two(Fn.in(f, bk, ps), Atoms.in(as, bk, ps), Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Bp.Atoms.homes(as, r), r, bk, ps, fn.in(f, Bp.Atoms.homes(as, r), bk, ps), atoms.in(as, r, bk, ps))

def op.in(o: Fl.Op, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Op.homes(o, r), bk, ps, Op.in(o, bk, ps), r):
  match o:
    case Fl.Op.tup{_, a, b}:
      both.in(a, b, r, bk, ps)
    case Fl.Op.con{a, b}:
      both.in(a, b, r, bk, ps)
    case Fl.Op.ctor{_, as}:
      atoms.in(as, r, bk, ps)
    case Fl.Op.fun{f, as}:
      held.in(f, as, r, bk, ps)
    case Fl.Op.exp{f, as}:
      held.in(f, as, r, bk, ps)
    case Fl.Op.prim{_, _, _}:
      {==}
    case Fl.Op.pick{_, _, _, x, y}:
      both.in(x, y, r, bk, ps)
    case Fl.Op.whole{x}:
      atom.in(x, r, bk, ps)

# Codes
# -----

def code.in(c: Fl.Code, +r: List<&2, Nt.Home>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> In(Bp.Code.homes(c, r), bk, ps, Code.in(c, bk, ps), r):
  match c:
    case Fl.Code.op{+o, +d}:
      two(Op.in(o, bk, ps), Code.in(d, bk, ps), Bp.Op.homes(o, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, op.in(o, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.push{+f, +as, +d}:
      two(Fn.in(f, bk, ps), Bool.and(Atoms.in(as, bk, ps), Code.in(d, bk, ps)), Con{Bp.Fn.home(f), Bp.Atoms.homes(as, Bp.Code.homes(d, r))}, Bp.Atoms.homes(as, Bp.Code.homes(d, r)), r, bk, ps, fn.in(f, Bp.Atoms.homes(as, Bp.Code.homes(d, r)), bk, ps),
        two(Atoms.in(as, bk, ps), Code.in(d, bk, ps), Bp.Atoms.homes(as, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atoms.in(as, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps)))
    case Fl.Code.open{+a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.split{_, +a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.unpair{+a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.pair{_, +a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.data{+a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.rfl{+a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.norm{+a, +d}:
      two(Atom.in(a, bk, ps), Code.in(d, bk, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, bk, ps, atom.in(a, Bp.Code.homes(d, r), bk, ps), code.in(d, r, bk, ps))
    case Fl.Code.mat{+a, _, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
        two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps)))
    case Fl.Code.more{+a, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
        two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps)))
    case Fl.Code.num{_, +a, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
        two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps)))
    case Fl.Code.arm{+a, _, _, +h, +o, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Bool.and(Code.in(o, bk, ps), Code.in(m, bk, ps))), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r)))), Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), r, bk, ps,
        atom.in(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), bk, ps),
        two(Code.in(h, bk, ps), Bool.and(Code.in(o, bk, ps), Code.in(m, bk, ps)), Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), Bp.Code.homes(o, Bp.Code.homes(m, r)), r, bk, ps, code.in(h, Bp.Code.homes(o, Bp.Code.homes(m, r)), bk, ps),
          two(Code.in(o, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(o, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(o, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps))))
    case Fl.Code.test{_, _, _, +h, +m}:
      two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps))
    case Fl.Code.len{+a, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
        two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps)))
    case Fl.Code.at{+a, _, _, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
        two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps)))
    case Fl.Code.put{+a, _, _, +x, +h, +m}:
      two(Atom.in(a, bk, ps), Bool.and(Atom.in(x, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps))), Bp.Atom.homes(a, Bp.Atom.homes(x, Bp.Code.homes(h, Bp.Code.homes(m, r)))), Bp.Atom.homes(x, Bp.Code.homes(h, Bp.Code.homes(m, r))), r, bk, ps, atom.in(a, Bp.Atom.homes(x, Bp.Code.homes(h, Bp.Code.homes(m, r))), bk, ps),
        two(Atom.in(x, bk, ps), Bool.and(Code.in(h, bk, ps), Code.in(m, bk, ps)), Bp.Atom.homes(x, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, bk, ps, atom.in(x, Bp.Code.homes(h, Bp.Code.homes(m, r)), bk, ps),
          two(Code.in(h, bk, ps), Code.in(m, bk, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, bk, ps, code.in(h, Bp.Code.homes(m, r), bk, ps), code.in(m, r, bk, ps))))
    case Fl.Code.ret{a}:
      atom.in(a, r, bk, ps)
    case Fl.Code.eval{a}:
      atom.in(a, r, bk, ps)
    case Fl.Code.app{_, f, x}:
      both.in(f, x, r, bk, ps)
    case Fl.Code.apply{_, f, p}:
      both.in(f, p, r, bk, ps)
    case Fl.Code.jump{f, as}:
      held.in(f, as, r, bk, ps)
    case Fl.Code.min{a, b}:
      both.in(a, b, r, bk, ps)
    case Fl.Code.stuck{}:
      {==}

def frames.in(fs: List<&2, Fl.Frame>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Rs.Frames.homes(fs), bk, ps) == Frames.in(fs, bk, ps) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      %frames.in(rest, bk, ps) : {Bp.Homes.within(Con{Bp.Fn.home(f), Bp.Val.homes(vs, Rs.Frames.homes(rest))}, bk, ps) == Bool.and(Bool.and(Fn.in(f, bk, ps), Val.in(vs, bk, ps)), _) : Bool}
      two(Fn.in(f, bk, ps), Val.in(vs, bk, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, Rs.Frames.homes(rest))}, Bp.Val.homes(vs, Rs.Frames.homes(rest)), Rs.Frames.homes(rest), bk, ps, fn.in(f, Bp.Val.homes(vs, Rs.Frames.homes(rest)), bk, ps), val.in(vs, Rs.Frames.homes(rest), bk, ps))

def blocks.in(bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Bp.Blocks.homes(bs), bk, ps) == Blocks.in(bs, bk, ps) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      %blocks.in(rest, bk, ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Blocks.homes(rest)), bk, ps) == Bool.and(Code.in(c, bk, ps), _) : Bool}
      code.in(c, Bp.Blocks.homes(rest), bk, ps)

def State.in(s: Fl.State, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> Bool:
  match s:
    case Fl.State{c, e, fs}:
      Bool.and(Code.in(c, bk, ps), Bool.and(Val.in(e, bk, ps), Frames.in(fs, bk, ps)))

def state.in(s: Fl.State, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Rs.State.homes(s), bk, ps) == State.in(s, bk, ps) : Bool}:
  match s:
    case Fl.State{+c, +e, +fs}:
      %frames.in(fs, bk, ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Val.homes(e, Rs.Frames.homes(fs))), bk, ps) == Bool.and(Code.in(c, bk, ps), Bool.and(Val.in(e, bk, ps), _)) : Bool}
      %val.in(e, Rs.Frames.homes(fs), bk, ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Val.homes(e, Rs.Frames.homes(fs))), bk, ps) == Bool.and(Code.in(c, bk, ps), _) : Bool}
      code.in(c, Bp.Val.homes(e, Rs.Frames.homes(fs)), bk, ps)
