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

# as Rl.Place.if: a number that is two of the places of the layout counts as the first of start, lim, old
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

# Lists of registers
# ------------------

def app(gs: List<&2, Nt.Wd>, xs: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  List.append(&2, Nt.Wd, gs, xs)

def get.app(gs: List<&2, Nt.Wd>, i: Nat, +xs: List<&2, Nt.Wd>, lt: {Nat.is_lt(i, Nv.Wds.length(gs)) == True{} : Bool}) -> {Nt.Wds.get(app(gs, xs), i) == Nt.Wds.get(gs, i) : Maybe<&2, Nt.Wd>}:
  match gs i:
    case Nil{} 0n:
      K.ff({Nt.Wds.get(app(Nil{}, xs), 0n) == None{} : Maybe<&2, Nt.Wd>}, lt)
    case Nil{} 1n+(+k):
      K.ff({Nt.Wds.get(app(Nil{}, xs), 1n+k) == None{} : Maybe<&2, Nt.Wd>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+k:
      get.app(rest, k, xs, lt)

def get.past(gs: List<&2, Nt.Wd>, +j: Nat, +xs: List<&2, Nt.Wd>) -> {Nt.Wds.get(app(gs, xs), Nat.add(Nv.Wds.length(gs), j)) == Nt.Wds.get(xs, j) : Maybe<&2, Nt.Wd>}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      get.past(rest, j, xs)

def set.app(gs: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, +xs: List<&2, Nt.Wd>, lt: {Nat.is_lt(i, Nv.Wds.length(gs)) == True{} : Bool}) -> {Nt.Wds.set(app(gs, xs), i, w) == app(Nt.Wds.set(gs, i, w), xs) : List<&2, Nt.Wd>}:
  match gs i:
    case Nil{} 0n:
      K.ff({Nt.Wds.set(app(Nil{}, xs), 0n, w) == app(Nt.Wds.set(Nil{}, 0n, w), xs) : List<&2, Nt.Wd>}, lt)
    case Nil{} 1n+(+k):
      K.ff({Nt.Wds.set(app(Nil{}, xs), 1n+k, w) == app(Nt.Wds.set(Nil{}, 1n+k, w), xs) : List<&2, Nt.Wd>}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n+(+k):
      %Equal.sym(List<&2, Nt.Wd>, Nt.Wds.set(app(rest, xs), k, w), app(Nt.Wds.set(rest, k, w), xs), set.app(rest, k, w, xs, lt)) : {Con{x, _} == Con{x, app(Nt.Wds.set(rest, k, w), xs)} : List<&2, Nt.Wd>}
      {==}

def set.len(gs: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, lt: {Nat.is_lt(i, Nv.Wds.length(gs)) == True{} : Bool}) -> {Nv.Wds.length(Nt.Wds.set(gs, i, w)) == Nv.Wds.length(gs) : Nat}:
  match gs i:
    case Nil{} 0n:
      K.ff({Nv.Wds.length(Nt.Wds.set(Nil{}, 0n, w)) == 0n : Nat}, lt)
    case Nil{} 1n+(+k):
      K.ff({Nv.Wds.length(Nt.Wds.set(Nil{}, 1n+k, w)) == 0n : Nat}, lt)
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+k):
      %Equal.sym(Nat, Nv.Wds.length(Nt.Wds.set(rest, k, w)), Nv.Wds.length(rest), set.len(rest, k, w, lt)) : {1n+_ == 1n+Nv.Wds.length(rest) : Nat}
      {==}

def lt.eight(+i: Nat, +n: Nat, len: {n == 8n : Nat}, lt: {Nat.is_lt(i, 8n) == True{} : Bool}) -> {Nat.is_lt(i, n) == True{} : Bool}:
  %Equal.sym(Nat, n, 8n, len) : {Nat.is_lt(i, _) == True{} : Bool}
  lt

# the register 8 + j
def past(+gs: List<&2, Nt.Wd>, +j: Nat, +xs: List<&2, Nt.Wd>, +w: Nt.Wd, len: {Nv.Wds.length(gs) == 8n : Nat}, at: {Nt.Wds.get(xs, j) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(app(gs, xs), 8n+j) == Some{w} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.Wds.get(app(gs, xs), 8n+j), Nt.Wds.get(xs, j), Some{w}, (%len : {Nt.Wds.get(app(gs, xs), Nat.add(_, j)) == Nt.Wds.get(xs, j) : Maybe<&2, Nt.Wd>}; get.past(gs, j, xs)), at)

# Expressions
# -----------

def place.if(b: Bool, c: Bool, d: Bool, +a: Nat, q: Places, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +xs: List<&2, Nt.Wd>, len: {Nv.Wds.length(gs) == 8n : Nat}, placed: Placed(xs, q)) ->
  {Nt.Exp.run(Rl.Place.if(b, c, d, a), ls, m, app(gs, xs), pages) == Some{Nt.Wd.adr{Adr.if(b, c, d, a, q)}} : Maybe<&2, Nt.Wd>}:
  match b c d q placed:
    case True{} True{} True{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 4n, xs, Nt.Wd.adr{start}, len, p1)
    case True{} True{} False{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 4n, xs, Nt.Wd.adr{start}, len, p1)
    case True{} False{} True{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 4n, xs, Nt.Wd.adr{start}, len, p1)
    case True{} False{} False{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 4n, xs, Nt.Wd.adr{start}, len, p1)
    case False{} True{} True{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 9n, xs, Nt.Wd.adr{lim}, len, p2)
    case False{} True{} False{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 9n, xs, Nt.Wd.adr{lim}, len, p2)
    case False{} False{} True{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      past(gs, 5n, xs, Nt.Wd.adr{old}, len, p3)
    case False{} False{} False{} Places{+start, +lim, +old} Tuple{p1, Tuple{p2, p3}}:
      {==}

# an expression has the same word
def exp.same(e: Nt.Exp, +y: Rt.Layout, +q: Places, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +xs: List<&2, Nt.Wd>, +len: {Nv.Wds.length(gs) == 8n : Nat}, +placed: Placed(xs, q), +ok: {Exp.is_old(e) == True{} : Bool}) ->
  {Nt.Exp.run(Rl.Exp.at(e, y), ls, m, app(gs, xs), pages) == Nt.Exp.run(Exp.put(e, y, q), ls, m, gs, pages) : Maybe<&2, Nt.Wd>}:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      place.if(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, q, ls, m, gs, pages, xs, len, placed)
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.reg{+i}:
      get.app(gs, i, xs, lt.eight(i, Nv.Wds.length(gs), len, ok))
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(x, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), exp.same(x, y, q, ls, m, gs, pages, xs, len, placed, ok)) : {Nt.Exp.load.run(m, pages, _, i) == Nt.Exp.load.run(m, pages, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), i) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.field{+k, +x, +i}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(x, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), exp.same(x, y, q, ls, m, gs, pages, xs, len, placed, ok)) : {Nt.Exp.field.run(m, pages, k, _, i) == Nt.Exp.field.run(m, pages, k, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), i) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.byte{+x, +z}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(x, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), exp.same(x, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(x), Exp.is_old(z), ok))) : {Nt.Exp.byte.run(m, pages, _, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages)) == Nt.Exp.byte.run(m, pages, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages), exp.same(z, y, q, ls, m, gs, pages, xs, len, placed, K.and.r(Exp.is_old(x), Exp.is_old(z), ok))) : {Nt.Exp.byte.run(m, pages, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), _) == Nt.Exp.byte.run(m, pages, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.op{+o, +x, +z}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(x, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), exp.same(x, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(x), Exp.is_old(z), ok))) : {Nt.Exp.op.run(o, _, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages)) == Nt.Exp.op.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages), exp.same(z, y, q, ls, m, gs, pages, xs, len, placed, K.and.r(Exp.is_old(x), Exp.is_old(z), ok))) : {Nt.Exp.op.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), _) == Nt.Exp.op.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(x, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), exp.same(x, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b))), ok))) : {Nt.Exp.if.run(Nt.Exp.test.run(o, _, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages)), Nt.Exp.run(Rl.Exp.at(a, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Rl.Exp.at(b, y), ls, m, app(gs, xs), pages)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(b, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(z, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages), exp.same(z, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b))), ok)))) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), _), Nt.Exp.run(Rl.Exp.at(a, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Rl.Exp.at(b, y), ls, m, app(gs, xs), pages)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(b, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(a, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), exp.same(a, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(a), Exp.is_old(b), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b))), ok))))) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), _, Nt.Exp.run(Rl.Exp.at(b, y), ls, m, app(gs, xs), pages)) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(b, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(b, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(b, y, q), ls, m, gs, pages), exp.same(b, y, q, ls, m, gs, pages, xs, len, placed, K.and.r(Exp.is_old(a), Exp.is_old(b), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Exp.is_old(b))), ok))))) : {Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), _) == Nt.Exp.if.run(Nt.Exp.test.run(o, Nt.Exp.run(Exp.put(x, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(z, y, q), ls, m, gs, pages)), Nt.Exp.run(Exp.put(a, y, q), ls, m, gs, pages), Nt.Exp.run(Exp.put(b, y, q), ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      {==}

def exps.go(es: List<&2, Nt.Exp>, +y: Rt.Layout, +q: Places, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +xs: List<&2, Nt.Wd>, +len: {Nv.Wds.length(gs) == 8n : Nat}, +placed: Placed(xs, q), +ok: {Exps.are_old(es) == True{} : Bool}) ->
  {Nt.Exp.runs(Rl.Exps.at(es, y), ls, m, app(gs, xs), pages) == Nt.Exp.runs(Exps.put(es, y, q), ls, m, gs, pages) : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(Rl.Exp.at(e, y), ls, m, app(gs, xs), pages), Nt.Exp.run(Exp.put(e, y, q), ls, m, gs, pages), exp.same(e, y, q, ls, m, gs, pages, xs, len, placed, K.and.l(Exp.is_old(e), Exps.are_old(rest), ok))) : {Nt.Wds.cons(_, Nt.Exp.runs(Rl.Exps.at(rest, y), ls, m, app(gs, xs), pages)) == Nt.Wds.cons(Nt.Exp.run(Exp.put(e, y, q), ls, m, gs, pages), Nt.Exp.runs(Exps.put(rest, y, q), ls, m, gs, pages)) : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.Exp.runs(Rl.Exps.at(rest, y), ls, m, app(gs, xs), pages), Nt.Exp.runs(Exps.put(rest, y, q), ls, m, gs, pages), exps.go(rest, y, q, ls, m, gs, pages, xs, len, placed, K.and.r(Exp.is_old(e), Exps.are_old(rest), ok))) : {Nt.Wds.cons(Nt.Exp.run(Exp.put(e, y, q), ls, m, gs, pages), _) == Nt.Wds.cons(Nt.Exp.run(Exp.put(e, y, q), ls, m, gs, pages), Nt.Exp.runs(Exps.put(rest, y, q), ls, m, gs, pages)) : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

# States
# ------

def expr(+e: Nt.Exp, +y: Rt.Layout, +q: Places, +ls: List<&2, Nt.Wd>, s: Nt.State, +xs: List<&2, Nt.Wd>, +len: Eight(s), +placed: Placed(xs, q), +ok: {Exp.is_old(e) == True{} : Bool}) -> {Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls) == Nt.State.exp(s, Exp.put(e, y, q), ls) : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exp.same(e, y, q, ls, m, gs, pages, xs, len, placed, ok)

def exprs(+es: List<&2, Nt.Exp>, +y: Rt.Layout, +q: Places, +ls: List<&2, Nt.Wd>, s: Nt.State, +xs: List<&2, Nt.Wd>, +len: Eight(s), +placed: Placed(xs, q), +ok: {Exps.are_old(es) == True{} : Bool}) -> {Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls) == Nt.State.exps(s, Exps.put(es, y, q), ls) : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{+m, +gs, +pages, _, _}:
      exps.go(es, y, q, ls, m, gs, pages, xs, len, placed, ok)

def test(+o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +y: Rt.Layout, +q: Places, +ls: List<&2, Nt.Wd>, +s: Nt.State, +xs: List<&2, Nt.Wd>, +len: Eight(s), +placed: Placed(xs, q), +a: {Exp.is_old(x) == True{} : Bool}, +b: {Exp.is_old(z) == True{} : Bool}) ->
  {Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls) == Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(x, y), ls), Nt.State.exp(s, Exp.put(x, y, q), ls), expr(x, y, q, ls, s, xs, len, placed, a)) : {Nt.Exp.test.run(o, _, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(z, y), ls)) == Nt.Exp.test.run(o, Nt.State.exp(s, Exp.put(x, y, q), ls), Nt.State.exp(s, Exp.put(z, y, q), ls)) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(z, y), ls), Nt.State.exp(s, Exp.put(z, y, q), ls), expr(z, y, q, ls, s, xs, len, placed, b)) : {Nt.Exp.test.run(o, Nt.State.exp(s, Exp.put(x, y, q), ls), _) == Nt.Exp.test.run(o, Nt.State.exp(s, Exp.put(x, y, q), ls), Nt.State.exp(s, Exp.put(z, y, q), ls)) : Maybe<&2, Bool>}
  {==}

# a is the state b with xs behind its registers
def Next(+a: Nt.State, +b: Nt.State, +xs: List<&2, Nt.Wd>) -> Data:
  Sp.And({a == State.wide(b, xs) : Nt.State}, Eight(b))

def Next.maybe(a: Maybe<&2, Nt.State>, b: Maybe<&2, Nt.State>, +xs: List<&2, Nt.Wd>) -> Data:
  match a b:
    case Some{+t} Some{+u}:
      Next(t, u, xs)
    case None{} None{}:
      Unit
    case Some{_} None{}:
      Empty
    case None{} Some{_}:
      Empty

def Next.made(a: Nt.Made, b: Nt.Made, +xs: List<&2, Nt.Wd>) -> Data:
  match a b:
    case Nt.Made{v, +t} Nt.Made{w, +u}:
      Sp.And({v == w : Nt.Wd}, Next(t, u, xs))
    case Nt.Made.wrong{} Nt.Made.wrong{}:
      Unit
    case Nt.Made{_, _} Nt.Made.wrong{}:
      Empty
    case Nt.Made.wrong{} Nt.Made{_, _}:
      Empty

def set.next(s: Nt.State, +i: Nat, +w: Nt.Wd, +xs: List<&2, Nt.Wd>, +len: Eight(s), +lt: {Nat.is_lt(i, 8n) == True{} : Bool}) -> Next(Nt.State.set(State.wide(s, xs), i, w), Nt.State.set(s, i, w), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      ((%Equal.sym(List<&2, Nt.Wd>, Nt.Wds.set(app(gs, xs), i, w), app(Nt.Wds.set(gs, i, w), xs), set.app(gs, i, w, xs, lt.eight(i, Nv.Wds.length(gs), len, lt))) : {Nt.State{m, _, pages, max, oks} == Nt.State{m, app(Nt.Wds.set(gs, i, w), xs), pages, max, oks} : Nt.State};
        {==} : {Nt.State{m, Nt.Wds.set(app(gs, xs), i, w), pages, max, oks} == Nt.State{m, app(Nt.Wds.set(gs, i, w), xs), pages, max, oks} : Nt.State}),
        Equal.trans(Nat, Nv.Wds.length(Nt.Wds.set(gs, i, w)), Nv.Wds.length(gs), 8n, set.len(gs, i, w, lt.eight(i, Nv.Wds.length(gs), len, lt)), len))

def store.if(ok: Bool, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: List<&2, Nt.Wd>, +len: {Nv.Wds.length(gs) == 8n : Nat}) ->
  Next.maybe(Nt.State.store.if(ok, a, w, m, app(gs, xs), pages, max, oks), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), xs):
  match ok:
    case True{}:
      ({==}, len)
    case False{}:
      Unit{}

def store.next(s: Nt.State, +a: Nat, +w: Nt.Wd, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.maybe(Nt.State.store(State.wide(s, xs), a, w), Nt.State.store(s, a, w), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, gs, pages, max, oks, xs, len)

def put.of(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.maybe(Nt.State.put.of(w, State.wide(s, xs), a), Nt.State.put.of(w, s, a), xs):
  match w:
    case Some{+x}:
      store.next(s, a, x, xs, len)
    case None{}:
      Unit{}

def put.next(s: Nt.State, p: Nt.Place, +b: Word(8n), +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.maybe(Nt.State.put(State.wide(s, xs), p, b), Nt.State.put(s, p, b), xs):
  match s p:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nt.Place{+a, +i}:
      put.of(Nt.Raw.put(i, Nt.Mem.get(m, a), b), Nt.State{m, gs, pages, max, oks}, a, xs, len)

def grow.if(in: Bool, oks: List<&2, Bool>, +n: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +xs: List<&2, Nt.Wd>, +len: {Nv.Wds.length(gs) == 8n : Nat}) ->
  Next.made(Nt.State.grow.if(in, n, m, app(gs, xs), pages, max, oks), Nt.State.grow.if(in, n, m, gs, pages, max, oks), xs):
  match in oks:
    case True{} Con{True{}, _}:
      ({==}, ({==}, len))
    case True{} Con{False{}, _}:
      ({==}, ({==}, len))
    case True{} Nil{}:
      ({==}, ({==}, len))
    case False{} Con{_, _}:
      ({==}, ({==}, len))
    case False{} Nil{}:
      ({==}, ({==}, len))

def grow.next(s: Nt.State, +n: Nat, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.made(Nt.State.grow(State.wide(s, xs), n), Nt.State.grow(s, n), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), oks, n, m, gs, pages, max, xs, len)

def flat.if(in: Bool, oks: List<&2, Bool>, +n: Nat, +f: Nt.Wd, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +xs: List<&2, Nt.Wd>, +len: {Nv.Wds.length(gs) == 8n : Nat}) ->
  Next.made(Nt.State.flat.grow.if(in, n, f, m, app(gs, xs), pages, max, oks), Nt.State.flat.grow.if(in, n, f, m, gs, pages, max, oks), xs):
  match in oks:
    case True{} Con{True{}, _}:
      ({==}, ({==}, len))
    case True{} Con{False{}, _}:
      ({==}, ({==}, len))
    case True{} Nil{}:
      ({==}, ({==}, len))
    case False{} Con{_, _}:
      ({==}, ({==}, len))
    case False{} Nil{}:
      ({==}, ({==}, len))

def flat.next(s: Nt.State, +n: Nat, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.made(Nt.State.flat.grow(State.wide(s, xs), n), Nt.State.flat.grow(s, n), xs):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      flat.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max), oks, n, Nt.Mem.get(m, Nt.Flat.at()), m, gs, pages, max, xs, len)

def flat.of(w: Maybe<&2, Nt.Wd>, s: Nt.State, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.maybe(Nt.State.flat.of(w, State.wide(s, xs)), Nt.State.flat.of(w, s), xs):
  match w s:
    case Some{+x} Nt.State{+m, +gs, +pages, +max, +oks}:
      ({==}, len)
    case None{} Nt.State{_, _, _, _, _}:
      Unit{}

def flat.same(s: Nt.State, +xs: List<&2, Nt.Wd>) -> {Nt.State.flat(State.wide(s, xs)) == Nt.State.flat(s) : Nt.Wd}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def cell.if(ok: Bool, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +h: Nat, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +xs: List<&2, Nt.Wd>, +len: {1n+Nv.Wds.length(gs) == 8n : Nat}) ->
  Next.made(Nt.State.cell.if(ok, t, ws, h, m, app(gs, xs), pages, max, oks), Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks), xs):
  match ok:
    case True{}:
      ({==}, ({==}, len))
    case False{}:
      Unit{}

def len.no(-G: Data, e: {0n == 8n : Nat}) -> G:
  K.ff(G, (%Equal.sym(Nat, 0n, 8n, e) : {Nat.is_eq(_, 8n) == True{} : Bool}; {==} : {Nat.is_eq(0n, 8n) == True{} : Bool}))

def cell.next(s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, +len: Eight(s)) -> Next.made(Nt.State.cell(State.wide(s, xs), t, ws), Nt.State.cell(s, t, ws), xs):
  match s:
    case Nt.State{+m, Nil{}, +pages, +max, +oks}:
      len.no(Next.made(Nt.State.cell(State.wide(Nt.State{m, Nil{}, pages, max, oks}, xs), t, ws), Nt.State.cell(Nt.State{m, Nil{}, pages, max, oks}, t, ws), xs), len)
    case Nt.State{+m, Con{Nt.Wd.adr{+h}, +gs}, +pages, +max, +oks}:
      +n = List.length(&2, Nt.Wd, ws)
      cell.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, h, m, gs, pages, max, oks, xs, len)
    case Nt.State{_, Con{Nt.Wd.ptr{_, _, _, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.ctor{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.odd{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.lab{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.rfl{}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.opq{}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.nil{}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.nat{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.word{_, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.u32{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.fun{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.exp{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.none{}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.hdr{_, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.fwd{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.num{_}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.arr{_, _, _, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.flat{_, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.slot{_, _}, _}, _, _, _}:
      Unit{}
    case Nt.State{_, Con{Nt.Wd.raw{_}, _}, _, _, _}:
      Unit{}

# Results
# -------

# a is the result b with xs behind its registers
def Wide(a: Nt.Res, b: Nt.Res, +xs: List<&2, Nt.Wd>) -> Data:
  match b:
    case Nt.Res.ret{w, +t}:
      Sp.And({a == Nt.Res.ret{w, State.wide(t, xs)} : Nt.Res}, Eight(t))
    case Nt.Res.trap{}:
      {a == Nt.Res.trap{} : Nt.Res}
    case Nt.Res.wrong{}:
      {a == Nt.Res.wrong{} : Nt.Res}
    case Nt.Res.more{}:
      {a == Nt.Res.more{} : Nt.Res}

def wide.eq(-a: Nt.Res, b: Nt.Res, -xs: List<&2, Nt.Wd>, h: Wide(a, b, xs)) -> {a == Res.wide(b, xs) : Nt.Res}:
  match b h:
    case Nt.Res.ret{_, _} Tuple{e, _}:
      e
    case Nt.Res.trap{} e:
      e
    case Nt.Res.wrong{} e:
      e
    case Nt.Res.more{} e:
      e

def same.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Nt.Wd -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.word(w, f), Nt.Res.word(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def same.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: List<&2, Nt.Wd> -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.words(w, f), Nt.Res.words(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def same.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Nat -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.adr(w, f), Nt.Res.adr(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def same.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Nt.Place -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.place(w, f), Nt.Res.place(w, g), xs):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      {==}

def same.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Nat -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.num(w, f), Nt.Res.num(w, g), xs):
  match w:
    case Some{Nt.Wd.num{+n}}:
      h(n)
    case None{}:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}

def same.byte.word(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Word(8n) -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g), xs):
  match n b:
    case 8n +b0:
      h(b0)
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 9n+_ _:
      {==}

def same.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Word(8n) -> Wide(f(x), g(x), xs)) -> Wide(Nt.Res.byte(w, f), Nt.Res.byte(w, g), xs):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      same.byte.word(n, b, f, g, xs, h)
    case None{}:
      {==}
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}

def same.state(a: Maybe<&2, Nt.State>, b: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +xs: List<&2, Nt.Wd>, n: Next.maybe(a, b, xs), h: @+t: Nt.State -> @+e: Eight(t) -> Wide(f(State.wide(t, xs)), g(t), xs)) -> Wide(Nt.Res.state(a, f), Nt.Res.state(b, g), xs):
  match a b n:
    case Some{+t} Some{+u} Tuple{e, +l}:
      %Equal.sym(Nt.State, t, State.wide(u, xs), e) : Wide(f(_), g(u), xs)
      h(u, l)
    case None{} None{} _:
      {==}
    case Some{+t} None{} x:
      Empty.absurd(Wide(Nt.Res.state(Some{t}, f), Nt.Res.wrong{}, xs), x)
    case None{} Some{+u} x:
      Empty.absurd(Wide(Nt.Res.wrong{}, Nt.Res.state(Some{u}, g), xs), x)

def same.made(a: Nt.Made, b: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +xs: List<&2, Nt.Wd>, n: Next.made(a, b, xs), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) -> Wide(Nt.Res.made(a, f), Nt.Res.made(b, g), xs):
  match a b n:
    case Nt.Made{+v, +t} Nt.Made{+w, +u} Tuple{d, Tuple{e, +l}}:
      %Equal.sym(Nt.State, t, State.wide(u, xs), e) : Wide(f(v, _), g(w, u), xs)
      %Equal.sym(Nt.Wd, v, w, d) : Wide(f(_, State.wide(u, xs)), g(w, u), xs)
      h(w, u, l)
    case Nt.Made.wrong{} Nt.Made.wrong{} _:
      {==}
    case Nt.Made{+v, +t} Nt.Made.wrong{} x:
      Empty.absurd(Wide(Nt.Res.made(Nt.Made{v, t}, f), Nt.Res.wrong{}, xs), x)
    case Nt.Made.wrong{} Nt.Made{+w, +u} x:
      Empty.absurd(Wide(Nt.Res.wrong{}, Nt.Res.made(Nt.Made{w, u}, g), xs), x)

def same.then(+a: Nt.Res, b: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +xs: List<&2, Nt.Wd>, n: Wide(a, b, xs), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) -> Wide(Nt.Res.then(a, f), Nt.Res.then(b, g), xs):
  match b n:
    case Nt.Res.ret{+w, +u} Tuple{e, +l}:
      %Equal.sym(Nt.Res, a, Nt.Res.ret{w, State.wide(u, xs)}, e) : Wide(Nt.Res.then(_, f), g(w, u), xs)
      h(w, u, l)
    case Nt.Res.trap{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.trap{}, e) : Wide(Nt.Res.then(_, f), Nt.Res.trap{}, xs)
      {==}
    case Nt.Res.wrong{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.wrong{}, e) : Wide(Nt.Res.then(_, f), Nt.Res.wrong{}, xs)
      {==}
    case Nt.Res.more{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, e) : Wide(Nt.Res.then(_, f), Nt.Res.more{}, xs)
      {==}

def need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +u: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +xs: List<&2, Nt.Wd>, +l: Eight(u), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) -> Wide(Nt.Res.need.if(b, w, State.wide(u, xs), f), Nt.Res.need.if(b, w, u, g), xs):
  match b:
    case Some{True{}}:
      ({==}, l)
    case Some{False{}}:
      h(w, u, l)
    case None{}:
      {==}

def same.need(+a: Nt.Res, b: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +xs: List<&2, Nt.Wd>, n: Wide(a, b, xs), h: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) -> Wide(Nt.Res.need(a, f), Nt.Res.need(b, g), xs):
  match b n:
    case Nt.Res.ret{+w, +u} Tuple{e, +l}:
      %Equal.sym(Nt.Res, a, Nt.Res.ret{w, State.wide(u, xs)}, e) : Wide(Nt.Res.need(_, f), Nt.Res.need(Nt.Res.ret{w, u}, g), xs)
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, f, g, xs, l, h)
    case Nt.Res.trap{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.trap{}, e) : Wide(Nt.Res.need(_, f), Nt.Res.trap{}, xs)
      {==}
    case Nt.Res.wrong{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.wrong{}, e) : Wide(Nt.Res.need(_, f), Nt.Res.wrong{}, xs)
      {==}
    case Nt.Res.more{} e:
      %Equal.sym(Nt.Res, a, Nt.Res.more{}, e) : Wide(Nt.Res.need(_, f), Nt.Res.more{}, xs)
      {==}

def same.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @u: Unit -> Wide(f(Unit{}), f2(Unit{}), xs), k: @u: Unit -> Wide(g(Unit{}), g2(Unit{}), xs)) -> Wide(Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2), xs):
  match b:
    case Some{True{}}:
      h(Unit{})
    case Some{False{}}:
      k(Unit{})
    case None{}:
      {==}

def same.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, +xs: List<&2, Nt.Wd>, h: @+x: Nt.Wd -> Wide(f(x), f2(x), xs), k: @u: Unit -> Wide(g(Unit{}), g2(Unit{}), xs)) -> Wide(Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, f2, g2), xs):
  match b w:
    case Some{True{}} Some{+x}:
      h(x)
    case Some{True{}} None{}:
      {==}
    case Some{False{}} _:
      k(Unit{})
    case None{} _:
      {==}

# Programs
# --------

def entry.if(b: Bool, +v: Nat, +u: Nat, +r: Bool, +y: Rt.Layout, +q: Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, eq: {b == True{} : Bool} -> {v == u : Nat}, +e: Entry(v, y, q, us, fs, gs), t: {r == True{} : Bool} -> Entry(u, y, q, us, fs, gs), in: {Bool.or(b, r) == True{} : Bool}) -> Entry(u, y, q, us, fs, gs):
  match b:
    case True{}:
      %eq({==}) : Entry(_, y, q, us, fs, gs)
      e
    case False{}:
      t(in)

def entry(vs: List<&2, Nat>, +u: Nat, +y: Rt.Layout, +q: Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, linked: Entries(vs, y, q, us, fs, gs), in: {Nats.has(vs, u) == True{} : Bool}) -> Entry(u, y, q, us, fs, gs):
  match vs linked:
    case Nil{} _:
      K.ff(Entry(u, y, q, us, fs, gs), in)
    case Con{+v, +rest} Tuple{e, t}:
      entry.if(Nat.is_eq(v, u), v, u, Nats.has(rest, u), y, q, us, fs, gs, h => K.eq.nat(v, u, h), e, h => entry(rest, u, y, q, us, fs, gs, t, h), in)

def code.then.if(b: Bool, +p: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +ok: {Ins.is_old(c, us) == True{} : Bool}, h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), k: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code.if(b, Rl.Ins.at(c, y)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code.if(b, Ins.put(c, y, q)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), g)), xs):
  match b:
    case True{}:
      same.then(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), f, g, xs, h(c, ok), k)
    case False{}:
      {==}

def code.then(+p: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), e: Entry(u, y, q, us, fs, gs), h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), k: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), g)), xs):
  match e:
    case Tuple{+n, Tuple{+c, Tuple{e1, Tuple{e2, +ok}}}}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, e1) : Wide(Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), g)), xs)
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Ins.put(c, y, q)}}, e2) : Wide(Nt.Res.code(Nt.Fun.code(Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), g)), xs)
      code.then.if(Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), p, c, ws, s, f, g, y, q, xs, placed, us, fs, gs, linked, ok, h, k)

def code.need.if(b: Bool, +p: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +ok: {Ins.is_old(c, us) == True{} : Bool}, h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), k: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code.if(b, Rl.Ins.at(c, y)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code.if(b, Ins.put(c, y, q)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), g)), xs):
  match b:
    case True{}:
      same.need(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), f, g, xs, h(c, ok), k)
    case False{}:
      {==}

def code.need(+p: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), e: Entry(u, y, q, us, fs, gs), h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), k: @+w: Nt.Wd -> @+t: Nt.State -> @+e: Eight(t) -> Wide(f(w, State.wide(t, xs)), g(w, t), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), g)), xs):
  match e:
    case Tuple{+n, Tuple{+c, Tuple{e1, Tuple{e2, +ok}}}}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, e1) : Wide(Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), g)), xs)
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Ins.put(c, y, q)}}, e2) : Wide(Nt.Res.code(Nt.Fun.code(Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), f)), Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), g)), xs)
      code.need.if(Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), p, c, ws, s, f, g, y, q, xs, placed, us, fs, gs, linked, ok, h, k)

def code.jump.if(b: Bool, +p: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +ok: {Ins.is_old(c, us) == True{} : Bool}, h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code.if(b, Rl.Ins.at(c, y)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), Nt.Res.code(Nt.Fun.code.if(b, Ins.put(c, y, q)), b => Nt.Ins.run(p, b, ws, s, fs)), xs):
  match b:
    case True{}:
      h(c, ok)
    case False{}:
      {==}

def code.jump(+p: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), e: Entry(u, y, q, us, fs, gs), h: @+c: Nt.Ins -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs)) ->
  Wide(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs):
  match e:
    case Tuple{+n, Tuple{+c, Tuple{e1, Tuple{e2, +ok}}}}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, e1) : Wide(Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs)
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, Ins.put(c, y, q)}}, e2) : Wide(Nt.Res.code(Nt.Fun.code(Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}}, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs)
      code.jump.if(Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), p, c, ws, s, y, q, xs, placed, us, fs, gs, linked, ok, h)

def jump.go(f: Nt.Fn, +p: Nat, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +ok: {Bool.and(Fn.is_of(f, us), Exps.are_old(es)) == True{} : Bool},
  h: @+u: Nat -> @+in: {Nats.has(us, u) == True{} : Bool} -> @+ws: List<&2, Nt.Wd> -> Wide(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs)) ->
  Wide(Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs))), xs):
  match f:
    case Nt.Fn.rt{+u}:
      %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), Nt.State.exps(s, Exps.put(es, y, q), ls), exprs(es, y, q, ls, s, xs, len, placed, K.and.r(Nats.has(us, u), Exps.are_old(es), ok))) : Wide(Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs))), xs)
      same.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs)), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), xs, h(u, K.and.l(Nats.has(us, u), Exps.are_old(es), ok)))
    case Nt.Fn.def{+a, +k, +u}:
      K.ff(Wide(Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.def{a, k, u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, State.wide(s, xs), gs))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.def{a, k, u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs))), xs), ok)

# Runs
# ----

def let.case(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs)),
    Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs)), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.word(_, w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs)), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs)), xs)
  same.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), xs, +w => h(Nt.Wds.snoc(ls, w), s, len))

def if.case(+n: Nat, +o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(x) == True{} : Bool}, +ok1: {Exp.is_old(z) == True{} : Bool}, i: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(h, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(h, y, q), ls, s, fs), xs), j: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(m, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(m, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.if(Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), u => Nt.Ins.run(n, Rl.Ins.at(h, y), ls, State.wide(s, xs), gs), u => Nt.Ins.run(n, Rl.Ins.at(m, y), ls, State.wide(s, xs), gs)),
    Nt.Res.if(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), u => Nt.Ins.run(n, Ins.put(h, y, q), ls, s, fs), u => Nt.Ins.run(n, Ins.put(m, y, q), ls, s, fs)), xs):
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), test(o, x, z, y, q, ls, s, xs, len, placed, ok0, ok1)) : Wide(Nt.Res.if(_, u => Nt.Ins.run(n, Rl.Ins.at(h, y), ls, State.wide(s, xs), gs), u => Nt.Ins.run(n, Rl.Ins.at(m, y), ls, State.wide(s, xs), gs)), Nt.Res.if(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), u => Nt.Ins.run(n, Ins.put(h, y, q), ls, s, fs), u => Nt.Ins.run(n, Ins.put(m, y, q), ls, s, fs)), xs)
  same.if(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), u => Nt.Ins.run(n, Rl.Ins.at(h, y), ls, State.wide(s, xs), gs), u => Nt.Ins.run(n, Rl.Ins.at(m, y), ls, State.wide(s, xs), gs), u => Nt.Ins.run(n, Ins.put(h, y, q), ls, s, fs), u => Nt.Ins.run(n, Ins.put(m, y, q), ls, s, fs), xs, u => i(ls, s, len), u => j(ls, s, len))

def cell.case(+n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exps.are_old(es) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.made(Nt.State.cell(State.wide(s, xs), t, ws), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))),
    Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), Nt.State.exps(s, Exps.put(es, y, q), ls), exprs(es, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.words(_, ws => Nt.Res.made(Nt.State.cell(State.wide(s, xs), t, ws), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs)
  same.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.made(Nt.State.cell(State.wide(s, xs), t, ws), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)), xs, +ws => same.made(Nt.State.cell(State.wide(s, xs), t, ws), Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs), xs, cell.next(s, t, ws, xs, len), +w => +t2 => +l2 => h(Nt.Wds.snoc(ls, w), t2, l2)))

def store.case(+n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(a) == True{} : Bool}, +ok1: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), i), b => Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Res.state(Nt.State.store(State.wide(s, xs), b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))),
    Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, Exp.put(a, y, q), ls), i), b => Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), expr(a, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.adr(Nt.Wd.plus(_, i), b => Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Res.state(Nt.State.store(State.wide(s, xs), b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))), Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, Exp.put(a, y, q), ls), i), b => Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok1)) : Wide(Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, Exp.put(a, y, q), ls), i), b => Nt.Res.word(_, w => Nt.Res.state(Nt.State.store(State.wide(s, xs), b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))), Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, Exp.put(a, y, q), ls), i), b => Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs)
  same.adr(Nt.Wd.plus(Nt.State.exp(s, Exp.put(a, y, q), ls), i), b => Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(State.wide(s, xs), b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))), b => Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs, +b => same.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.store(State.wide(s, xs), b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)), xs, +w => same.state(Nt.State.store(State.wide(s, xs), b, w), Nt.State.store(s, b, w), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs), xs, store.next(s, b, w, xs, len), +t2 => +l2 => h(ls, t2, l2))))

def set.case(+n: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Nat.is_lt(i, 8n) == True{} : Bool}, +ok1: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, Nt.State.set(State.wide(s, xs), i, w), gs)),
    Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), ls, Nt.State.set(s, i, w), fs)), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok1)) : Wide(Nt.Res.word(_, w => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, Nt.State.set(State.wide(s, xs), i, w), gs)), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), ls, Nt.State.set(s, i, w), fs)), xs)
  same.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, Nt.State.set(State.wide(s, xs), i, w), gs), w => Nt.Ins.run(n, Ins.put(d, y, q), ls, Nt.State.set(s, i, w), fs), xs, +w => same.state(Some{Nt.State.set(State.wide(s, xs), i, w)}, Some{Nt.State.set(s, i, w)}, s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs), xs, set.next(s, i, w, xs, len, ok0), +t2 => +l2 => h(ls, t2, l2)))

def put.case(+n: Nat, +a: Nt.Exp, +x: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(a) == True{} : Bool}, +ok1: {Exp.is_old(x) == True{} : Bool}, +ok2: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.place(Nt.Wd.place(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(x, y), ls)), r => Nt.Res.byte(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))),
    Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), expr(a, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.place(Nt.Wd.place(_, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(x, y), ls)), r => Nt.Res.byte(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))), Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(x, y), ls), Nt.State.exp(s, Exp.put(x, y, q), ls), expr(x, y, q, ls, s, xs, len, placed, ok1)) : Wide(Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), _), r => Nt.Res.byte(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))), Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok2)) : Wide(Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(_, b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)))), Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)))), xs)
  same.place(Nt.Wd.place(Nt.State.exp(s, Exp.put(a, y, q), ls), Nt.State.exp(s, Exp.put(x, y, q), ls)), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))), r => Nt.Res.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs, +r => same.byte(Nt.State.exp(s, Exp.put(e, y, q), ls), b => Nt.Res.state(Nt.State.put(State.wide(s, xs), r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)), b => Nt.Res.state(Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)), xs, +b => same.state(Nt.State.put(State.wide(s, xs), r, b), Nt.State.put(s, r, b), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs), xs, put.next(s, r, b, xs, len), +t2 => +l2 => h(ls, t2, l2))))

def grow.case(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.num(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), j => Nt.Res.made(Nt.State.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))),
    Nt.Res.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.num(_, j => Nt.Res.made(Nt.State.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))), Nt.Res.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs)
  same.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)), xs, +j => same.made(Nt.State.grow(State.wide(s, xs), j), Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs), xs, grow.next(s, j, xs, len), +w => +t2 => +l2 => h(Nt.Wds.snoc(ls, w), t2, l2)))

def flat_grow.case(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.num(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), j => Nt.Res.made(Nt.State.flat.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))),
    Nt.Res.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.num(_, j => Nt.Res.made(Nt.State.flat.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))), Nt.Res.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs)
  same.num(Nt.State.exp(s, Exp.put(e, y, q), ls), j => Nt.Res.made(Nt.State.flat.grow(State.wide(s, xs), j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)), j => Nt.Res.made(Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)), xs, +j => same.made(Nt.State.flat.grow(State.wide(s, xs), j), Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs), xs, flat.next(s, j, xs, len), +w => +t2 => +l2 => h(Nt.Wds.snoc(ls, w), t2, l2)))

def flat_get.case(+n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(State.wide(s, xs)), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls)), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs)),
    Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Exp.put(e, y, q), ls)), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs)), xs):
  %Equal.sym(Nt.Wd, Nt.State.flat(State.wide(s, xs)), Nt.State.flat(s), flat.same(s, xs)) : Wide(Nt.Res.word(Nt.Flat.get(_, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls)), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Exp.put(e, y, q), ls)), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs)), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), _), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Exp.put(e, y, q), ls)), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs)), xs)
  same.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Exp.put(e, y, q), ls)), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), xs, +w => h(Nt.Wds.snoc(ls, w), s, len))

def flat_set.case(+n: Nat, +a: Nt.Exp, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(a) == True{} : Bool}, +ok1: {Exp.is_old(e) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(State.wide(s, xs)), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w), State.wide(s, xs)), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))),
    Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok1)) : Wide(Nt.Res.word(_, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(State.wide(s, xs)), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w), State.wide(s, xs)), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs)
  %Equal.sym(Nt.Wd, Nt.State.flat(State.wide(s, xs)), Nt.State.flat(s), flat.same(s, xs)) : Wide(Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(_, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w), State.wide(s, xs)), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), expr(a, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), _, w), State.wide(s, xs)), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs))), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs))), xs)
  same.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), State.wide(s, xs)), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs)), xs, +w => same.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), State.wide(s, xs)), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s), s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), ls, s2, gs), s2 => Nt.Ins.run(n, Ins.put(d, y, q), ls, s2, fs), xs, flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, Exp.put(a, y, q), ls), w), s, xs, len), +t2 => +l2 => h(ls, t2, l2)))

def ret.case(+n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(e) == True{} : Bool}, ) ->
  Wide(Nt.Res.word(Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), w => Nt.Res.ret{w, State.wide(s, xs)}),
    Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.ret{w, s}), xs):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(e, y), ls), Nt.State.exp(s, Exp.put(e, y, q), ls), expr(e, y, q, ls, s, xs, len, placed, ok0)) : Wide(Nt.Res.word(_, w => Nt.Res.ret{w, State.wide(s, xs)}), Nt.Res.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.ret{w, s}), xs)
  same.word(Nt.State.exp(s, Exp.put(e, y, q), ls), w => Nt.Res.ret{w, State.wide(s, xs)}, w => Nt.Res.ret{w, s}, xs, +w => ({==}, len))

def then.case(+p: Nat, +n: Nat, +f: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +in: {Nats.has(us, f) == True{} : Bool}, +ok: {Exps.are_old(es) == True{} : Bool}, k: @+c: Nt.Ins -> @+ws: List<&2, Nt.Wd> -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)))),
    Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)))), xs):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), Nt.State.exps(s, Exps.put(es, y, q), ls), exprs(es, y, q, ls, s, xs, len, placed, ok)) : Wide(Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)))), xs)
  same.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs, +ws => code.then(p, f, ws, s, w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs), y, q, xs, placed, us, fs, gs, linked, entry(us, f, y, q, us, fs, gs, linked, in), +c2 => +ok2 => k(c2, ws, ok2), +w => +t2 => +l2 => h(Nt.Wds.snoc(ls, w), t2, l2)))

def need.case(+p: Nat, +n: Nat, +f: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +in: {Nats.has(us, f) == True{} : Bool}, +ok: {Exps.are_old(es) == True{} : Bool}, k: @+c: Nt.Ins -> @+ws: List<&2, Nt.Wd> -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)))),
    Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)))), xs):
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), Nt.State.exps(s, Exps.put(es, y, q), ls), exprs(es, y, q, ls, s, xs, len, placed, ok)) : Wide(Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)))), Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)))), xs)
  same.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))), xs, +ws => code.need(p, f, ws, s, w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs), y, q, xs, placed, us, fs, gs, linked, entry(us, f, y, q, us, fs, gs, linked, in), +c2 => +ok2 => k(c2, ws, ok2), +w => +t2 => +l2 => h(Nt.Wds.snoc(ls, w), t2, l2)))

def fix.case(+n: Nat, +p: Nat, +f: Nat, +es: List<&2, Nt.Exp>, +o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +a: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +in: {Nats.has(us, f) == True{} : Bool}, +ok: {Exps.are_old(es) == True{} : Bool}, k: @+c: Nt.Ins -> @+ws: List<&2, Nt.Wd> -> @+ok: {Ins.is_old(c, us) == True{} : Bool} -> Wide(Nt.Ins.run(p, Rl.Ins.at(c, y), ws, State.wide(s, xs), gs), Nt.Ins.run(p, Ins.put(c, y, q), ws, s, fs), xs), h2: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs), +ok0: {Exp.is_old(x) == True{} : Bool}, +ok1: {Exp.is_old(z) == True{} : Bool}, +ok2: {Exp.is_old(a) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.fix(Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))))),
    Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))))), xs):
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), test(o, x, z, y, q, ls, s, xs, len, placed, ok0, ok1)) : Wide(Nt.Res.fix(_, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))))), Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))))), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), expr(a, y, q, ls, s, xs, len, placed, ok2)) : Wide(Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), _, w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs))))), Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs))))), xs)
  same.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.words(Nt.State.exps(State.wide(s, xs), Rl.Exps.at(es, y), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, State.wide(s, xs), gs), w => s2 => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), s2, gs)))), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.words(Nt.State.exps(s, Exps.put(es, y, q), ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s2, fs)))), xs, +w => h(Nt.Wds.snoc(ls, w), s, len), u => need.case(p, n, f, es, d, ls, s, len, y, q, xs, placed, us, fs, gs, linked, in, ok, k, h2))

def fix.more.case(+n: Nat, +o: Nt.Test, +x: Nt.Exp, +z: Nt.Exp, +a: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +ok0: {Exp.is_old(x) == True{} : Bool}, +ok1: {Exp.is_old(z) == True{} : Bool}, +ok2: {Exp.is_old(a) == True{} : Bool}, h: @+ls: List<&2, Nt.Wd> -> @+s: Nt.State -> @+len: Eight(s) -> Wide(Nt.Ins.run(n, Rl.Ins.at(d, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(d, y, q), ls, s, fs), xs)) ->
  Wide(Nt.Res.fix(Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.more{}),
    Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}), xs):
  %Equal.sym(Maybe<&2, Bool>, Nt.State.test(State.wide(s, xs), o, Rl.Exp.at(x, y), Rl.Exp.at(z, y), ls), Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), test(o, x, z, y, q, ls, s, xs, len, placed, ok0, ok1)) : Wide(Nt.Res.fix(_, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.more{}), Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}), xs)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(State.wide(s, xs), Rl.Exp.at(a, y), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), expr(a, y, q, ls, s, xs, len, placed, ok2)) : Wide(Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), _, w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.more{}), Nt.Res.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}), xs)
  same.fix(Nt.State.test(s, o, Exp.put(x, y, q), Exp.put(z, y, q), ls), Nt.State.exp(s, Exp.put(a, y, q), ls), w => Nt.Ins.run(n, Rl.Ins.at(d, y), Nt.Wds.snoc(ls, w), State.wide(s, xs), gs), u => Nt.Res.more{}, w => Nt.Ins.run(n, Ins.put(d, y, q), Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, xs, +w => h(Nt.Wds.snoc(ls, w), s, len), u => {==})

def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +len: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), +ok: {Ins.is_old(c, us) == True{} : Bool}) ->
  Wide(Nt.Ins.run(n, Rl.Ins.at(c, y), ls, State.wide(s, xs), gs), Nt.Ins.run(n, Ins.put(c, y, q), ls, s, fs), xs):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      let.case(0n, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 0n Nt.Ins.if{+o, +x, +z, +h, +m}:
      if.case(0n, o, x, z, h, m, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok), K.and.l(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)), +ls2 => +s2 => +l2 => run(0n, h, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.l(Ins.is_old(h, us), Ins.is_old(m, us), K.and.r(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)))), +ls2 => +s2 => +l2 => run(0n, m, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Ins.is_old(h, us), Ins.is_old(m, us), K.and.r(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)))))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      cell.case(0n, t, es, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exps.are_old(es), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), ok)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      store.case(0n, a, i, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      set.case(0n, i, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      put.case(0n, a, x, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok), K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok)), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok))), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok)))))
    case 0n Nt.Ins.grow{+e, +d}:
      grow.case(0n, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      flat_grow.case(0n, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      flat_get.case(0n, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      flat_set.case(0n, a, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 0n Nt.Ins.ret{+e}:
      ret.case(0n, e, ls, s, len, y, q, xs, placed, us, fs, gs, ok)
    case 0n Nt.Ins.trap{}:
      {==}
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 0n Nt.Ins.fix{+o, +x, +z, +a, +f, +es, +d}:
      fix.more.case(0n, o, x, z, a, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok), K.and.l(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)), K.and.l(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok))), +ls2 => +s2 => +l2 => run(0n, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)))))))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      let.case(1n+p, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 1n+(+p) Nt.Ins.if{+o, +x, +z, +h, +m}:
      if.case(1n+p, o, x, z, h, m, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok), K.and.l(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)), +ls2 => +s2 => +l2 => run(1n+p, h, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.l(Ins.is_old(h, us), Ins.is_old(m, us), K.and.r(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)))), +ls2 => +s2 => +l2 => run(1n+p, m, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Ins.is_old(h, us), Ins.is_old(m, us), K.and.r(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us)), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Ins.is_old(h, us), Ins.is_old(m, us))), ok)))))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      cell.case(1n+p, t, es, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exps.are_old(es), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), ok)))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      store.case(1n+p, a, i, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      set.case(1n+p, i, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Nat.is_lt(i, 8n), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      put.case(1n+p, a, x, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok), K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok)), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok))), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(x), Bool.and(Exp.is_old(e), Ins.is_old(d, us))), ok)))))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      grow.case(1n+p, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      flat_grow.case(1n+p, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      flat_get.case(1n+p, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(e), Ins.is_old(d, us), ok), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), ok)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      flat_set.case(1n+p, a, e, d, ls, s, len, y, q, xs, placed, us, fs, gs, K.and.l(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok), K.and.l(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok)), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exp.is_old(e), Ins.is_old(d, us), K.and.r(Exp.is_old(a), Bool.and(Exp.is_old(e), Ins.is_old(d, us)), ok))))
    case 1n+(+p) Nt.Ins.ret{+e}:
      ret.case(1n+p, e, ls, s, len, y, q, xs, placed, us, fs, gs, ok)
    case 1n+(+p) Nt.Ins.trap{}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      then.case(p, 1n+p, f, es, d, ls, s, len, y, q, xs, placed, us, fs, gs, linked, K.and.l(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), ok), K.and.l(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), ok)), +c2 => +ws => +ok2 => run(p, c2, ws, s, len, y, q, xs, placed, us, fs, gs, linked, ok2), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), ok))))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +z, +a, +f, +es, +d}:
      fix.case(1n+p, p, f, es, o, x, z, a, d, ls, s, len, y, q, xs, placed, us, fs, gs, linked, K.and.l(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)))), K.and.l(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok))))), +c2 => +ws => +ok2 => run(p, c2, ws, s, len, y, q, xs, placed, us, fs, gs, linked, ok2), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)))))), K.and.l(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok), K.and.l(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)), K.and.l(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok))), +ls2 => +s2 => +l2 => run(1n+p, d, ls2, s2, l2, y, q, xs, placed, us, fs, gs, linked, K.and.r(Exps.are_old(es), Ins.is_old(d, us), K.and.r(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)), K.and.r(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))), K.and.r(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us)))), K.and.r(Exp.is_old(x), Bool.and(Exp.is_old(z), Bool.and(Exp.is_old(a), Bool.and(Nats.has(us, f), Bool.and(Exps.are_old(es), Ins.is_old(d, us))))), ok)))))))
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      jump.go(f, p, es, ls, s, len, y, q, xs, placed, us, fs, gs, linked, ok, +u => +in => +ws => code.jump(p, u, ws, s, y, q, xs, placed, us, fs, gs, linked, entry(us, u, y, q, us, fs, gs, linked, in), +c2 => +ok2 => run(p, c2, ws, s, len, y, q, xs, placed, us, fs, gs, linked, ok2)))
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Wide(Nt.Ins.run(1n+p, Rl.Ins.at(Nt.Ins.goto{i, es}, y), ls, State.wide(s, xs), gs), Nt.Ins.run(1n+p, Ins.put(Nt.Ins.goto{i, es}, y, q), ls, s, fs), xs), ok)

# A function of a closed set us of functions of the runtime does with its places in registers what it does with these places in its code; and the
# result has the first eight registers still
def same.wide(+u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +eight: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), in: {Nats.has(us, u) == True{} : Bool}) -> Wide(Sp.Fn.run(p, Nt.Fn.rt{u}, ws, State.wide(s, xs), gs), Sp.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), xs):
  code.jump(p, u, ws, s, y, q, xs, placed, us, fs, gs, linked, entry(us, u, y, q, us, fs, gs, linked, in), +c => +ok => run(p, c, ws, s, eight, y, q, xs, placed, us, fs, gs, linked, ok))

def same(+u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +eight: Eight(s), +y: Rt.Layout, +q: Places, +xs: List<&2, Nt.Wd>, +placed: Placed(xs, q), +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +linked: Entries(us, y, q, us, fs, gs), in: {Nats.has(us, u) == True{} : Bool}) -> {Sp.Fn.run(p, Nt.Fn.rt{u}, ws, State.wide(s, xs), gs) == Res.wide(Sp.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), xs) : Nt.Res}:
  wide.eq(Sp.Fn.run(p, Nt.Fn.rt{u}, ws, State.wide(s, xs), gs), Sp.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), xs, same.wide(u, p, ws, s, eight, y, q, xs, placed, us, fs, gs, linked, in))

# The places of the layout
# ------------------------
#
# With them the code is the old one

def adr.if(b: Bool, c: Bool, d: Bool, +a: Nat, +x: Nat, +y: Nat, +z: Nat, e: {b == True{} : Bool} -> {x == a : Nat}, f: {c == True{} : Bool} -> {y == a : Nat}, g: {d == True{} : Bool} -> {z == a : Nat}) -> {Adr.if(b, c, d, a, Places{x, y, z}) == a : Nat}:
  match b c d:
    case True{} _ _:
      e({==})
    case False{} True{} _:
      f({==})
    case False{} False{} True{}:
      g({==})
    case False{} False{} False{}:
      {==}

def adr.same(+a: Nat, +y: Rt.Layout) -> {Adr.put(a, y, Places.of(y)) == a : Nat}:
  adr.if(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.old(y),
    e => Equal.sym(Nat, a, Rt.Layout.start(y), K.eq.nat(a, Rt.Layout.start(y), e)), e => Equal.sym(Nat, a, Rt.Layout.lim(y), K.eq.nat(a, Rt.Layout.lim(y), e)), e => Equal.sym(Nat, a, Rt.Layout.old(y), K.eq.nat(a, Rt.Layout.old(y), e)))

def exp.put.same(e: Nt.Exp, +y: Rt.Layout) -> {Exp.put(e, y, Places.of(y)) == e : Nt.Exp}:
  match e:
    case Nt.Exp.imm{Nt.Wd.adr{+a}}:
      %Equal.sym(Nat, Adr.put(a, y, Places.of(y)), a, adr.same(a, y)) : {Rt.A(_) == Rt.A(a) : Nt.Exp}
      {==}
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.num{_}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      {==}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      {==}
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Exp.load{_, i} == Nt.Exp.load{x, i} : Nt.Exp}
      {==}
    case Nt.Exp.field{+k, +x, +i}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Exp.field{k, _, i} == Nt.Exp.field{k, x, i} : Nt.Exp}
      {==}
    case Nt.Exp.byte{+x, +z}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Exp.byte{_, Exp.put(z, y, Places.of(y))} == Nt.Exp.byte{x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Exp.put(z, y, Places.of(y)), z, exp.put.same(z, y)) : {Nt.Exp.byte{x, _} == Nt.Exp.byte{x, z} : Nt.Exp}
      {==}
    case Nt.Exp.op{+o, +x, +z}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Exp.op{o, _, Exp.put(z, y, Places.of(y))} == Nt.Exp.op{o, x, z} : Nt.Exp}
      %Equal.sym(Nt.Exp, Exp.put(z, y, Places.of(y)), z, exp.put.same(z, y)) : {Nt.Exp.op{o, x, _} == Nt.Exp.op{o, x, z} : Nt.Exp}
      {==}
    case Nt.Exp.if{+o, +x, +z, +a, +b}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Exp.if{o, _, Exp.put(z, y, Places.of(y)), Exp.put(a, y, Places.of(y)), Exp.put(b, y, Places.of(y))} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Exp.put(z, y, Places.of(y)), z, exp.put.same(z, y)) : {Nt.Exp.if{o, x, _, Exp.put(a, y, Places.of(y)), Exp.put(b, y, Places.of(y))} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Exp.put(a, y, Places.of(y)), a, exp.put.same(a, y)) : {Nt.Exp.if{o, x, z, _, Exp.put(b, y, Places.of(y))} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      %Equal.sym(Nt.Exp, Exp.put(b, y, Places.of(y)), b, exp.put.same(b, y)) : {Nt.Exp.if{o, x, z, a, _} == Nt.Exp.if{o, x, z, a, b} : Nt.Exp}
      {==}

def exps.put.same(es: List<&2, Nt.Exp>, +y: Rt.Layout) -> {Exps.put(es, y, Places.of(y)) == es : List<&2, Nt.Exp>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Con{_, Exps.put(rest, y, Places.of(y))} == Con{e, rest} : List<&2, Nt.Exp>}
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(rest, y, Places.of(y)), rest, exps.put.same(rest, y)) : {Con{e, _} == Con{e, rest} : List<&2, Nt.Exp>}
      {==}

def ins.put.same(c: Nt.Ins, +y: Rt.Layout) -> {Ins.put(c, y, Places.of(y)) == c : Nt.Ins}:
  match c:
    case Nt.Ins.let{+e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.let{_, Ins.put(d, y, Places.of(y))} == Nt.Ins.let{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.let{e, _} == Nt.Ins.let{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.if{+o, +x, +z, +h, +m}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Ins.if{o, _, Exp.put(z, y, Places.of(y)), Ins.put(h, y, Places.of(y)), Ins.put(m, y, Places.of(y))} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(z, y, Places.of(y)), z, exp.put.same(z, y)) : {Nt.Ins.if{o, x, _, Ins.put(h, y, Places.of(y)), Ins.put(m, y, Places.of(y))} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(h, y, Places.of(y)), h, ins.put.same(h, y)) : {Nt.Ins.if{o, x, z, _, Ins.put(m, y, Places.of(y))} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(m, y, Places.of(y)), m, ins.put.same(m, y)) : {Nt.Ins.if{o, x, z, h, _} == Nt.Ins.if{o, x, z, h, m} : Nt.Ins}
      {==}
    case Nt.Ins.call{+u, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(es, y, Places.of(y)), es, exps.put.same(es, y)) : {Nt.Ins.call{u, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.call{u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.call{u, es, _} == Nt.Ins.call{u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.store{+a, +i, +e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(a, y, Places.of(y)), a, exp.put.same(a, y)) : {Nt.Ins.store{_, i, Exp.put(e, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.store{a, i, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.store{a, i, e, _} == Nt.Ins.store{a, i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.set{+i, +e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.set{i, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.set{i, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.set{i, e, _} == Nt.Ins.set{i, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_get{+e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.flat_get{_, Ins.put(d, y, Places.of(y))} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.flat_get{e, _} == Nt.Ins.flat_get{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_set{+a, +e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(a, y, Places.of(y)), a, exp.put.same(a, y)) : {Nt.Ins.flat_set{_, Exp.put(e, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.flat_set{a, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.flat_set{a, e, _} == Nt.Ins.flat_set{a, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.jump{+f, +es}:
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(es, y, Places.of(y)), es, exps.put.same(es, y)) : {Nt.Ins.jump{f, _} == Nt.Ins.jump{f, es} : Nt.Ins}
      {==}
    case Nt.Ins.goto{+e, +es}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.goto{_, Exps.put(es, y, Places.of(y))} == Nt.Ins.goto{e, es} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(es, y, Places.of(y)), es, exps.put.same(es, y)) : {Nt.Ins.goto{e, _} == Nt.Ins.goto{e, es} : Nt.Ins}
      {==}
    case Nt.Ins.ret{+e}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.ret{_} == Nt.Ins.ret{e} : Nt.Ins}
      {==}
    case Nt.Ins.cell{+t, +es, +d}:
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(es, y, Places.of(y)), es, exps.put.same(es, y)) : {Nt.Ins.cell{t, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.cell{t, es, _} == Nt.Ins.cell{t, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.fix{+o, +x, +z, +a, +u, +es, +d}:
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Ins.fix{o, _, Exp.put(z, y, Places.of(y)), Exp.put(a, y, Places.of(y)), u, Exps.put(es, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(z, y, Places.of(y)), z, exp.put.same(z, y)) : {Nt.Ins.fix{o, x, _, Exp.put(a, y, Places.of(y)), u, Exps.put(es, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(a, y, Places.of(y)), a, exp.put.same(a, y)) : {Nt.Ins.fix{o, x, z, _, u, Exps.put(es, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(List<&2, Nt.Exp>, Exps.put(es, y, Places.of(y)), es, exps.put.same(es, y)) : {Nt.Ins.fix{o, x, z, a, u, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.fix{o, x, z, a, u, es, _} == Nt.Ins.fix{o, x, z, a, u, es, d} : Nt.Ins}
      {==}
    case Nt.Ins.put{+a, +x, +e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(a, y, Places.of(y)), a, exp.put.same(a, y)) : {Nt.Ins.put{_, Exp.put(x, y, Places.of(y)), Exp.put(e, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(x, y, Places.of(y)), x, exp.put.same(x, y)) : {Nt.Ins.put{a, _, Exp.put(e, y, Places.of(y)), Ins.put(d, y, Places.of(y))} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.put{a, x, _, Ins.put(d, y, Places.of(y))} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.put{a, x, e, _} == Nt.Ins.put{a, x, e, d} : Nt.Ins}
      {==}
    case Nt.Ins.grow{+e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.grow{_, Ins.put(d, y, Places.of(y))} == Nt.Ins.grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.grow{e, _} == Nt.Ins.grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.flat_grow{+e, +d}:
      %Equal.sym(Nt.Exp, Exp.put(e, y, Places.of(y)), e, exp.put.same(e, y)) : {Nt.Ins.flat_grow{_, Ins.put(d, y, Places.of(y))} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      %Equal.sym(Nt.Ins, Ins.put(d, y, Places.of(y)), d, ins.put.same(d, y)) : {Nt.Ins.flat_grow{e, _} == Nt.Ins.flat_grow{e, d} : Nt.Ins}
      {==}
    case Nt.Ins.trap{}:
      {==}
