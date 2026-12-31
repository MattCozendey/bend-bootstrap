# collector of a lane: a function with its places in registers is the old one
# ===========================================================================
#
# The state of a lane has more registers than Sp.Regs.words: xs are the ones from 8 on, and
# they can be any words, but for the places start, lim and old (../lanes.bend). Ins.at puts a register where the
# old code has a number of the layout. So such code runs as the old code with the places of the lane in it (Ins.put): with the
# same steps and the same result, and with xs behind the registers. With the places of the layout, Ins.put changes nothing.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp

# States
# ------

def State.wide(s: Nt.State, xs: List<&2, Nt.Wd>) -> Nt.State:
  match s:
    case Nt.State{m, gs, pages, max, oks}:
      Nt.State{m, List.append(&2, Nt.Wd, gs, xs), pages, max, oks}

def Res.wide(r: Nt.Res, xs: List<&2, Nt.Wd>) -> Nt.Res:
  match r:
    case Nt.Res.ret{w, s}:
      Nt.Res.ret{w, State.wide(s, xs)}
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.wrong{}:
      Nt.Res.wrong{}
    case Nt.Res.more{}:
      Nt.Res.more{}

def State.regs(s: Nt.State) -> List<&2, Nt.Wd>:
  match s:
    case Nt.State{_, gs, _, _, _}:
      gs

# s has the registers that Sp.Regs.words gives, and no more
def Eight(s: Nt.State) -> Data:
  {Nv.Wds.length(State.regs(s)) == 8n : Nat}

# Places
# ------

type Places is Data:
  Places{start: Nat, lim: Nat, old: Nat}

def Places.of(+y: Rt.Layout) -> Places:
  Places{Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.old(y)}

# the registers xs, of which the first one is the register 8, have the places q
def Placed(+xs: List<&2, Nt.Wd>, q: Places) -> Data:
  match q:
    case Places{start, lim, old}:
      Sp.And({Nt.Wds.get(xs, 4n) == Some{Nt.Wd.adr{start}} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.Wds.get(xs, 9n) == Some{Nt.Wd.adr{lim}} : Maybe<&2, Nt.Wd>},
        {Nt.Wds.get(xs, 5n) == Some{Nt.Wd.adr{old}} : Maybe<&2, Nt.Wd>}))

# as Rl.Place.if
def Adr.if(is_start: Bool, is_lim: Bool, is_old: Bool, a: Nat, q: Places) -> Nat:
  match is_start is_lim is_old q:
    case True{} _ _ Places{start, _, _}:
      start
    case False{} True{} _ Places{_, lim, _}:
      lim
    case False{} False{} True{} Places{_, _, old}:
      old
    case False{} False{} False{} _:
      a

# the address a of the layout y, where the places are q
def Adr.put(+a: Nat, +y: Rt.Layout, q: Places) -> Nat:
  Adr.if(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, q)

def Exp.put(e: Nt.Exp, +y: Rt.Layout, +q: Places) -> Nt.Exp:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{a}}:
      Rt.A(Adr.put(a, y, q))
    case Nt.Exp.load{x, i}:
      Nt.Exp.load{Exp.put(x, y, q), i}
    case Nt.Exp.field{k, x, i}:
      Nt.Exp.field{k, Exp.put(x, y, q), i}
    case Nt.Exp.byte{x, z}:
      Nt.Exp.byte{Exp.put(x, y, q), Exp.put(z, y, q)}
    case Nt.Exp.op{o, x, z}:
      Nt.Exp.op{o, Exp.put(x, y, q), Exp.put(z, y, q)}
    case Nt.Exp.if{o, x, z, a, b}:
      Nt.Exp.if{o, Exp.put(x, y, q), Exp.put(z, y, q), Exp.put(a, y, q), Exp.put(b, y, q)}
    case Nt.Exp.loc{i}:
      Nt.Exp.loc{i}
    case Nt.Exp.imm{w}:
      Nt.Exp.imm{w}
    case Nt.Exp.reg{i}:
      Nt.Exp.reg{i}

def Exps.put(es: List<&2, Nt.Exp>, +y: Rt.Layout, +q: Places) -> List<&2, Nt.Exp>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{Exp.put(e, y, q), Exps.put(rest, y, q)}

# the code c of the layout y, where the places are q
def Ins.put(c: Nt.Ins, +y: Rt.Layout, +q: Places) -> Nt.Ins:
  match c:
    case Nt.Ins.let{e, d}:
      Nt.Ins.let{Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.if{o, x, z, h, m}:
      Nt.Ins.if{o, Exp.put(x, y, q), Exp.put(z, y, q), Ins.put(h, y, q), Ins.put(m, y, q)}
    case Nt.Ins.call{u, es, d}:
      Nt.Ins.call{u, Exps.put(es, y, q), Ins.put(d, y, q)}
    case Nt.Ins.store{a, i, e, d}:
      Nt.Ins.store{Exp.put(a, y, q), i, Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.set{i, e, d}:
      Nt.Ins.set{i, Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.flat_get{e, d}:
      Nt.Ins.flat_get{Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.flat_set{a, e, d}:
      Nt.Ins.flat_set{Exp.put(a, y, q), Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.jump{f, es}:
      Nt.Ins.jump{f, Exps.put(es, y, q)}
    case Nt.Ins.goto{e, es}:
      Nt.Ins.goto{Exp.put(e, y, q), Exps.put(es, y, q)}
    case Nt.Ins.ret{e}:
      Nt.Ins.ret{Exp.put(e, y, q)}
    case Nt.Ins.cell{t, es, d}:
      Nt.Ins.cell{t, Exps.put(es, y, q), Ins.put(d, y, q)}
    case Nt.Ins.fix{o, x, z, a, u, es, d}:
      Nt.Ins.fix{o, Exp.put(x, y, q), Exp.put(z, y, q), Exp.put(a, y, q), u, Exps.put(es, y, q), Ins.put(d, y, q)}
    case Nt.Ins.put{a, x, e, d}:
      Nt.Ins.put{Exp.put(a, y, q), Exp.put(x, y, q), Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.grow{e, d}:
      Nt.Ins.grow{Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.flat_grow{e, d}:
      Nt.Ins.flat_grow{Exp.put(e, y, q), Ins.put(d, y, q)}
    case Nt.Ins.trap{}:
      Nt.Ins.trap{}

# Code
# ----

# e names no register but the first eight
def Exp.is_old(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.loc{_}:
      True{}
    case Nt.Exp.imm{_}:
      True{}
    case Nt.Exp.reg{i}:
      Nat.is_lt(i, 8n)
    case Nt.Exp.load{x, _}:
      Exp.is_old(x)
    case Nt.Exp.field{_, x, _}:
      Exp.is_old(x)
    case Nt.Exp.byte{x, z}:
      Bool.and(Exp.is_old(x), Exp.is_old(z))
    case Nt.Exp.op{_, x, z}:
      Bool.and(Exp.is_old(x), Exp.is_old(z))
    case Nt.Exp.if{_, x, z, a, b}:
      Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b))))

def Exps.are_old(es: List<&2, Nt.Exp>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.and(Exp.is_old(e), Exps.are_old(rest))

def Nats.has(us: List<&2, Nat>, +u: Nat) -> Bool:
  match us:
    case Nil{}:
      False{}
    case Con{v, rest}:
      Bool.or(Nat.is_eq(v, u), Nats.has(rest, u))

def Fn.is_of(f: Nt.Fn, us: List<&2, Nat>) -> Bool:
  match f:
    case Nt.Fn.rt{u}:
      Nats.has(us, u)
    case Nt.Fn.def{_, _, _}:
      False{}

# c names no register but the first eight, and goes on only with functions of the runtime whose numbers are in us
def Ins.is_old(c: Nt.Ins, +us: List<&2, Nat>) -> Bool:
  match c:
    case Nt.Ins.let{e, d}:
      Bool.and(Exp.is_old(e), Ins.is_old(d, us))
    case Nt.Ins.if{_, x, z, h, m}:
      Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))))
    case Nt.Ins.cell{_, es, d}:
      Bool.and(Exps.are_old(es), Ins.is_old(d, us))
    case Nt.Ins.call{u, es, d}:
      Bool.and(Nats.has(us, u), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))
    case Nt.Ins.fix{_, x, z, a, u, es, d}:
      Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, u), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))))
    case Nt.Ins.store{a, _, e, d}:
      Bool.and(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)))
    case Nt.Ins.set{i, e, d}:
      Bool.and(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)))
    case Nt.Ins.put{a, x, e, d}:
      Bool.and(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))))
    case Nt.Ins.grow{e, d}:
      Bool.and(Exp.is_old(e), Ins.is_old(d, us))
    case Nt.Ins.flat_get{e, d}:
      Bool.and(Exp.is_old(e), Ins.is_old(d, us))
    case Nt.Ins.flat_set{a, e, d}:
      Bool.and(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)))
    case Nt.Ins.flat_grow{e, d}:
      Bool.and(Exp.is_old(e), Ins.is_old(d, us))
    case Nt.Ins.jump{f, es}:
      Bool.and(Fn.is_of(f, us), Exps.are_old(es))
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{e}:
      Exp.is_old(e)
    case Nt.Ins.trap{}:
      True{}

# Programs
# --------

# the function u has the code c of the layout y with registers in the program gs, and with the places q in the program fs
def Entry(+u: Nat, +y: Rt.Layout, +q: Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Sp.And({Nt.Fun.find(gs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}} : Maybe<&2, Nt.Fun>},
    Sp.And({Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Ins.put(c, y, q)}} : Maybe<&2, Nt.Fun>}, {Ins.is_old(c, us) == True{} : Bool}))))

def Entries(vs: List<&2, Nat>, +y: Rt.Layout, +q: Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Sp.And(Entry(u, y, q, us, fs, gs), Entries(rest, y, q, us, fs, gs))

# LAW: a function of a closed set us of functions of the runtime does with its places in registers what it does with these places in its code
law same:
  for +y: Rt.Layout
  for +q: Places
  for +xs: List<&2, Nt.Wd>
  for +placed: Placed(xs, q)
  for +us: List<&2, Nat>
  for +fs: List<&2, Nt.Fun>
  for +gs: List<&2, Nt.Fun>
  for +linked: Entries(us, y, q, us, fs, gs)
  for +u: Nat
  for in: {Nats.has(us, u) == True{} : Bool}
  for +p: Nat
  for +ws: List<&2, Nt.Wd>
  for +s: Nt.State
  for +eight: Eight(s)
  {Sp.Fn.run(p, Nt.Fn.rt{u}, ws, State.wide(s, xs), gs) == Res.wide(Sp.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), xs) : Nt.Res}

# LAW: with the places of the layout, this code is the old code
law put.same:
  for +c: Nt.Ins
  for +y: Rt.Layout
  {Ins.put(c, y, Places.of(y)) == c : Nt.Ins}
