# Programs: the homes that a value, a code and a block name
# =========================================================
#
# Build/program.bend says which homes a program needs with lists of names. Here is the same
# as a test of each part, for the parts ps of a program.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./code_data.bend as Da
import ./run_spec.bend as Rs

# The tests
# ---------

# the parts ps have the home of f, or it is the runtime
def Fn.in(f: Nt.Fn, +ps: List<&2, Fs.Part>) -> Bool:
  +h = Bp.Fn.home(f)
  Bool.or(Nt.Home.is_eq(h, Nt.Home.rt{}), Fs.Parts.has(ps, h))

def Val.in(v: Fl.Val, +ps: List<&2, Fs.Part>) -> Bool:
  match v:
    case Fl.Val.tup{_, a, b}:
      Bool.and(Val.in(a, ps), Val.in(b, ps))
    case Fl.Val.ctor{_, vs}:
      Val.in(vs, ps)
    case Fl.Val.fun{f, vs}:
      Bool.and(Fn.in(f, ps), Val.in(vs, ps))
    case Fl.Val.exp{f, vs}:
      Bool.and(Fn.in(f, ps), Val.in(vs, ps))
    case Fl.Val.con{a, b}:
      Bool.and(Val.in(a, ps), Val.in(b, ps))
    case _:
      True{}

def Atom.in(a: Fl.Atom, +ps: List<&2, Fs.Part>) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{v}:
      Val.in(v, ps)

def Atoms.in(as: List<&2, Fl.Atom>, +ps: List<&2, Fs.Part>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Bool.and(Atom.in(a, ps), Atoms.in(rest, ps))

def Op.in(o: Fl.Op, +ps: List<&2, Fs.Part>) -> Bool:
  match o:
    case Fl.Op.tup{_, a, b}:
      Bool.and(Atom.in(a, ps), Atom.in(b, ps))
    case Fl.Op.con{a, b}:
      Bool.and(Atom.in(a, ps), Atom.in(b, ps))
    case Fl.Op.ctor{_, as}:
      Atoms.in(as, ps)
    case Fl.Op.fun{f, as}:
      Bool.and(Fn.in(f, ps), Atoms.in(as, ps))
    case Fl.Op.exp{f, as}:
      Bool.and(Fn.in(f, ps), Atoms.in(as, ps))
    case Fl.Op.prim{_, a, b}:
      Bool.and(Atom.in(a, ps), Atom.in(b, ps))
    case Fl.Op.pick{_, a, b, x, y}:
      Bool.and(Atom.in(a, ps), Bool.and(Atom.in(b, ps), Bool.and(Atom.in(x, ps), Atom.in(y, ps))))

def Code.in(c: Fl.Code, +ps: List<&2, Fs.Part>) -> Bool:
  match c:
    case Fl.Code.op{o, d}:
      Bool.and(Op.in(o, ps), Code.in(d, ps))
    case Fl.Code.push{f, as, d}:
      Bool.and(Fn.in(f, ps), Bool.and(Atoms.in(as, ps), Code.in(d, ps)))
    case Fl.Code.open{a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.split{_, a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.unpair{a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.data{a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.rfl{a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.mat{a, _, h, m}:
      Bool.and(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)))
    case Fl.Code.norm{a, d}:
      Bool.and(Atom.in(a, ps), Code.in(d, ps))
    case Fl.Code.arm{a, _, _, h, o, m}:
      Bool.and(Atom.in(a, ps), Bool.and(Code.in(h, ps), Bool.and(Code.in(o, ps), Code.in(m, ps))))
    case Fl.Code.more{a, h, m}:
      Bool.and(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)))
    case Fl.Code.num{_, a, h, m}:
      Bool.and(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)))
    case Fl.Code.test{_, a, b, h, m}:
      Bool.and(Atom.in(a, ps), Bool.and(Atom.in(b, ps), Bool.and(Code.in(h, ps), Code.in(m, ps))))
    case Fl.Code.ret{a}:
      Atom.in(a, ps)
    case Fl.Code.eval{a}:
      Atom.in(a, ps)
    case Fl.Code.app{_, f, x}:
      Bool.and(Atom.in(f, ps), Atom.in(x, ps))
    case Fl.Code.apply{_, f, p}:
      Bool.and(Atom.in(f, ps), Atom.in(p, ps))
    case Fl.Code.jump{f, as}:
      Bool.and(Fn.in(f, ps), Atoms.in(as, ps))
    case Fl.Code.min{a, b}:
      Bool.and(Atom.in(a, ps), Atom.in(b, ps))
    case Fl.Code.stuck{}:
      True{}

def Frames.in(fs: List<&2, Fl.Frame>, +ps: List<&2, Fs.Part>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fl.Frame{f, vs}, rest}:
      Bool.and(Bool.and(Fn.in(f, ps), Val.in(vs, ps)), Frames.in(rest, ps))

def Blocks.in(bs: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      Bool.and(Code.in(c, ps), Blocks.in(rest, ps))

# They say the same
# -----------------

def In(-hs: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>, -b: Bool, -r: List<&2, Nt.Home>) -> Data:
  {Bp.Homes.within(hs, ps) == Bool.and(b, Bp.Homes.within(r, ps)) : Bool}

# the names of two parts, one after the other
def two(+a: Bool, -b: Bool, -hs: List<&2, Nt.Home>, -gs: List<&2, Nt.Home>, -r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>, h: In(hs, ps, a, gs), g: In(gs, ps, b, r)) -> In(hs, ps, Bool.and(a, b), r):
  %Equal.sym(Bool, Bp.Homes.within(hs, ps), Bool.and(a, Bp.Homes.within(gs, ps)), h) : {_ == Bool.and(Bool.and(a, b), Bp.Homes.within(r, ps)) : Bool}
  %Equal.sym(Bool, Bp.Homes.within(gs, ps), Bool.and(b, Bp.Homes.within(r, ps)), g) : {Bool.and(a, _) == Bool.and(Bool.and(a, b), Bp.Homes.within(r, ps)) : Bool}
  Equal.sym(Bool, Bool.and(Bool.and(a, b), Bp.Homes.within(r, ps)), Bool.and(a, Bool.and(b, Bp.Homes.within(r, ps))), Da.and.assoc(a, b, Bp.Homes.within(r, ps)))

def fn.in(f: Nt.Fn, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Con{Bp.Fn.home(f), r}, ps, Fn.in(f, ps), r):
  {==}

def val.in(v: Fl.Val, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Val.homes(v, r), ps, Val.in(v, ps), r):
  match v:
    case Fl.Val.tup{_, +a, +b}:
      two(Val.in(a, ps), Val.in(b, ps), Bp.Val.homes(a, Bp.Val.homes(b, r)), Bp.Val.homes(b, r), r, ps, val.in(a, Bp.Val.homes(b, r), ps), val.in(b, r, ps))
    case Fl.Val.ctor{_, vs}:
      val.in(vs, r, ps)
    case Fl.Val.fun{+f, +vs}:
      two(Fn.in(f, ps), Val.in(vs, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, r)}, Bp.Val.homes(vs, r), r, ps, fn.in(f, Bp.Val.homes(vs, r), ps), val.in(vs, r, ps))
    case Fl.Val.exp{+f, +vs}:
      two(Fn.in(f, ps), Val.in(vs, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, r)}, Bp.Val.homes(vs, r), r, ps, fn.in(f, Bp.Val.homes(vs, r), ps), val.in(vs, r, ps))
    case Fl.Val.con{+a, +b}:
      two(Val.in(a, ps), Val.in(b, ps), Bp.Val.homes(a, Bp.Val.homes(b, r)), Bp.Val.homes(b, r), r, ps, val.in(a, Bp.Val.homes(b, r), ps), val.in(b, r, ps))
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

def atom.in(a: Fl.Atom, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Atom.homes(a, r), ps, Atom.in(a, ps), r):
  match a:
    case Fl.Atom.loc{_}:
      {==}
    case Fl.Atom.imm{v}:
      val.in(v, r, ps)

def atoms.in(as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Atoms.homes(as, r), ps, Atoms.in(as, ps), r):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      two(Atom.in(a, ps), Atoms.in(rest, ps), Bp.Atom.homes(a, Bp.Atoms.homes(rest, r)), Bp.Atoms.homes(rest, r), r, ps, atom.in(a, Bp.Atoms.homes(rest, r), ps), atoms.in(rest, r, ps))

# two atoms
def both.in(+a: Fl.Atom, +b: Fl.Atom, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Atom.homes(a, Bp.Atom.homes(b, r)), ps, Bool.and(Atom.in(a, ps), Atom.in(b, ps)), r):
  two(Atom.in(a, ps), Atom.in(b, ps), Bp.Atom.homes(a, Bp.Atom.homes(b, r)), Bp.Atom.homes(b, r), r, ps, atom.in(a, Bp.Atom.homes(b, r), ps), atom.in(b, r, ps))

# a function and some atoms
def held.in(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, ps, Bool.and(Fn.in(f, ps), Atoms.in(as, ps)), r):
  two(Fn.in(f, ps), Atoms.in(as, ps), Con{Bp.Fn.home(f), Bp.Atoms.homes(as, r)}, Bp.Atoms.homes(as, r), r, ps, fn.in(f, Bp.Atoms.homes(as, r), ps), atoms.in(as, r, ps))

def op.in(o: Fl.Op, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Op.homes(o, r), ps, Op.in(o, ps), r):
  match o:
    case Fl.Op.tup{_, a, b}:
      both.in(a, b, r, ps)
    case Fl.Op.con{a, b}:
      both.in(a, b, r, ps)
    case Fl.Op.ctor{_, as}:
      atoms.in(as, r, ps)
    case Fl.Op.fun{f, as}:
      held.in(f, as, r, ps)
    case Fl.Op.exp{f, as}:
      held.in(f, as, r, ps)
    case Fl.Op.prim{_, a, b}:
      both.in(a, b, r, ps)
    case Fl.Op.pick{_, +a, +b, +x, +y}:
      two(Atom.in(a, ps), Bool.and(Atom.in(b, ps), Bool.and(Atom.in(x, ps), Atom.in(y, ps))), Bp.Atom.homes(a, Bp.Atom.homes(b, Bp.Atom.homes(x, Bp.Atom.homes(y, r)))), Bp.Atom.homes(b, Bp.Atom.homes(x, Bp.Atom.homes(y, r))), r, ps,
        atom.in(a, Bp.Atom.homes(b, Bp.Atom.homes(x, Bp.Atom.homes(y, r))), ps),
        two(Atom.in(b, ps), Bool.and(Atom.in(x, ps), Atom.in(y, ps)), Bp.Atom.homes(b, Bp.Atom.homes(x, Bp.Atom.homes(y, r))), Bp.Atom.homes(x, Bp.Atom.homes(y, r)), r, ps, atom.in(b, Bp.Atom.homes(x, Bp.Atom.homes(y, r)), ps), both.in(x, y, r, ps)))

# Codes
# -----

def code.in(c: Fl.Code, +r: List<&2, Nt.Home>, +ps: List<&2, Fs.Part>) -> In(Bp.Code.homes(c, r), ps, Code.in(c, ps), r):
  match c:
    case Fl.Code.op{+o, +d}:
      two(Op.in(o, ps), Code.in(d, ps), Bp.Op.homes(o, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, op.in(o, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.push{+f, +as, +d}:
      two(Fn.in(f, ps), Bool.and(Atoms.in(as, ps), Code.in(d, ps)), Con{Bp.Fn.home(f), Bp.Atoms.homes(as, Bp.Code.homes(d, r))}, Bp.Atoms.homes(as, Bp.Code.homes(d, r)), r, ps, fn.in(f, Bp.Atoms.homes(as, Bp.Code.homes(d, r)), ps),
        two(Atoms.in(as, ps), Code.in(d, ps), Bp.Atoms.homes(as, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atoms.in(as, Bp.Code.homes(d, r), ps), code.in(d, r, ps)))
    case Fl.Code.open{+a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.split{_, +a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.unpair{+a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.data{+a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.rfl{+a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.norm{+a, +d}:
      two(Atom.in(a, ps), Code.in(d, ps), Bp.Atom.homes(a, Bp.Code.homes(d, r)), Bp.Code.homes(d, r), r, ps, atom.in(a, Bp.Code.homes(d, r), ps), code.in(d, r, ps))
    case Fl.Code.mat{+a, _, +h, +m}:
      two(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), ps),
        two(Code.in(h, ps), Code.in(m, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, ps, code.in(h, Bp.Code.homes(m, r), ps), code.in(m, r, ps)))
    case Fl.Code.more{+a, +h, +m}:
      two(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), ps),
        two(Code.in(h, ps), Code.in(m, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, ps, code.in(h, Bp.Code.homes(m, r), ps), code.in(m, r, ps)))
    case Fl.Code.num{_, +a, +h, +m}:
      two(Atom.in(a, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, ps, atom.in(a, Bp.Code.homes(h, Bp.Code.homes(m, r)), ps),
        two(Code.in(h, ps), Code.in(m, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, ps, code.in(h, Bp.Code.homes(m, r), ps), code.in(m, r, ps)))
    case Fl.Code.arm{+a, _, _, +h, +o, +m}:
      two(Atom.in(a, ps), Bool.and(Code.in(h, ps), Bool.and(Code.in(o, ps), Code.in(m, ps))), Bp.Atom.homes(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r)))), Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), r, ps,
        atom.in(a, Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), ps),
        two(Code.in(h, ps), Bool.and(Code.in(o, ps), Code.in(m, ps)), Bp.Code.homes(h, Bp.Code.homes(o, Bp.Code.homes(m, r))), Bp.Code.homes(o, Bp.Code.homes(m, r)), r, ps, code.in(h, Bp.Code.homes(o, Bp.Code.homes(m, r)), ps),
          two(Code.in(o, ps), Code.in(m, ps), Bp.Code.homes(o, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, ps, code.in(o, Bp.Code.homes(m, r), ps), code.in(m, r, ps))))
    case Fl.Code.test{_, +a, +b, +h, +m}:
      two(Atom.in(a, ps), Bool.and(Atom.in(b, ps), Bool.and(Code.in(h, ps), Code.in(m, ps))), Bp.Atom.homes(a, Bp.Atom.homes(b, Bp.Code.homes(h, Bp.Code.homes(m, r)))), Bp.Atom.homes(b, Bp.Code.homes(h, Bp.Code.homes(m, r))), r, ps,
        atom.in(a, Bp.Atom.homes(b, Bp.Code.homes(h, Bp.Code.homes(m, r))), ps),
        two(Atom.in(b, ps), Bool.and(Code.in(h, ps), Code.in(m, ps)), Bp.Atom.homes(b, Bp.Code.homes(h, Bp.Code.homes(m, r))), Bp.Code.homes(h, Bp.Code.homes(m, r)), r, ps, atom.in(b, Bp.Code.homes(h, Bp.Code.homes(m, r)), ps),
          two(Code.in(h, ps), Code.in(m, ps), Bp.Code.homes(h, Bp.Code.homes(m, r)), Bp.Code.homes(m, r), r, ps, code.in(h, Bp.Code.homes(m, r), ps), code.in(m, r, ps))))
    case Fl.Code.ret{a}:
      atom.in(a, r, ps)
    case Fl.Code.eval{a}:
      atom.in(a, r, ps)
    case Fl.Code.app{_, f, x}:
      both.in(f, x, r, ps)
    case Fl.Code.apply{_, f, p}:
      both.in(f, p, r, ps)
    case Fl.Code.jump{f, as}:
      held.in(f, as, r, ps)
    case Fl.Code.min{a, b}:
      both.in(a, b, r, ps)
    case Fl.Code.stuck{}:
      {==}

def and.true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def frames.in(fs: List<&2, Fl.Frame>, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Rs.Frames.homes(fs), ps) == Frames.in(fs, ps) : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      %frames.in(rest, ps) : {Bp.Homes.within(Con{Bp.Fn.home(f), Bp.Val.homes(vs, Rs.Frames.homes(rest))}, ps) == Bool.and(Bool.and(Fn.in(f, ps), Val.in(vs, ps)), _) : Bool}
      two(Fn.in(f, ps), Val.in(vs, ps), Con{Bp.Fn.home(f), Bp.Val.homes(vs, Rs.Frames.homes(rest))}, Bp.Val.homes(vs, Rs.Frames.homes(rest)), Rs.Frames.homes(rest), ps, fn.in(f, Bp.Val.homes(vs, Rs.Frames.homes(rest)), ps), val.in(vs, Rs.Frames.homes(rest), ps))

def blocks.in(bs: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Bp.Blocks.homes(bs), ps) == Blocks.in(bs, ps) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      %blocks.in(rest, ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Blocks.homes(rest)), ps) == Bool.and(Code.in(c, ps), _) : Bool}
      code.in(c, Bp.Blocks.homes(rest), ps)

def State.in(s: Fl.State, +ps: List<&2, Fs.Part>) -> Bool:
  match s:
    case Fl.State{c, e, fs}:
      Bool.and(Code.in(c, ps), Bool.and(Val.in(e, ps), Frames.in(fs, ps)))

def state.in(s: Fl.State, +ps: List<&2, Fs.Part>) -> {Bp.Homes.within(Rs.State.homes(s), ps) == State.in(s, ps) : Bool}:
  match s:
    case Fl.State{+c, +e, +fs}:
      %frames.in(fs, ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Val.homes(e, Rs.Frames.homes(fs))), ps) == Bool.and(Code.in(c, ps), Bool.and(Val.in(e, ps), _)) : Bool}
      %val.in(e, Rs.Frames.homes(fs), ps) : {Bp.Homes.within(Bp.Code.homes(c, Bp.Val.homes(e, Rs.Frames.homes(fs))), ps) == Bool.and(Code.in(c, ps), _) : Bool}
      code.in(c, Bp.Val.homes(e, Rs.Frames.homes(fs)), ps)
