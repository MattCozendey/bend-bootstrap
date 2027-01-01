# The code of Rt.turn, by a run that keeps a rule
# ===============================================
#
# For Run.run.law of ./lanes_x2_runs.bend. This code only loads the first word of the cell of the function that waits, and goes to it. LEMMA turn: with one step of fuel it comes where the plain run comes (On of ./lanes_run_legs.bend), if the function
# that waits has no mark (Free), and an end is asked for only when what waits is no function (Fit). Without Fit this is false: the block of the function starts with no fuel, and there it may make a frame and be stuck, but the rule of Run.run.law lets no run make a frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Native/proofs/checked_leg.bend as Cl
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_tail.bend as Tl
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../Link/proofs/ins_walk.bend as Wk
import ./lanes_run_input.bend as Ri
import ./lanes_run_legs.bend as Rl
import ./seen/own_sim_tail.bend as Tq

def Words() -> Data:
  List<&2, Nt.Wd>

# With the last step of the fuel
# ------------------------------

def Is.stop(a: Wk.Aim) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Unit
    case Wk.Aim.last{_, _}:
      Empty
    case Wk.Aim.trap{}:
      Empty

# a function that comes with no fuel: the stop is there, as nothing comes behind it
def zero.alt(+q: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +ws: Words(), +s: Nt.State, +b: Nt.Ins, +g: P.Stop, h: Rl.Later(Rl.All(), fs, 0n, f, ws, s, b, g)) -> Rl.Later(q, fs, 0n, f, ws, s, b, g):
  match h:
    case Tuple{True{}, e}:
      (True{}, e)
    case Tuple{False{}, t}:
      Empty.absurd(Rl.Later(q, fs, 0n, f, ws, s, b, g), Rl.none(Rl.All(), b, ws, s, fs, g, t))

def zero(+q: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +ws: Words(), +s: Nt.State, +g: P.Stop, +no: {Ck.Marked(q, f) == False{} : Bool}, h: Cl.Found(Rl.All(), 0n, f, ws, s, fs, g)) -> Cl.Found(q, 0n, f, ws, s, fs, g):
  (+b, (+e, t)) = h
  (b, ((%Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(q, fs, f), Nt.Fun.find(fs, f), Rl.plain(q, fs, f, no)) : {Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}; e), zero.alt(q, fs, f, ws, s, b, g, t)))

def jump(a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +c: Nt.Ins, +ls: Words(), +s: Nt.State, +f: Nt.Fn, +ws: Words(), +s2: Nt.State, +no: {Ck.Marked(q, f) == False{} : Bool}, +ae: {Cs.Run(Rl.All(), 1n, c, ls, s, fs) == Leg.jump(0n, f, ws, s2) : Nt.Res}, +qe: {Cs.Run(q, 1n, c, ls, s, fs) == Leg.jump(0n, f, ws, s2) : Nt.Res},
  i: Is.stop(a), h: Rl.From(a, Rl.All(), 1n, c, ls, s, fs)) -> Rl.From(a, q, 1n, c, ls, s, fs):
  match a i h:
    case Wk.Aim.stop{+g} _ h:
      Rl.passes(q, fs, 0n, c, ls, s, f, ws, s2, g, qe, zero(q, fs, f, ws, s2, g, no, Rl.hits(Rl.All(), fs, 0n, c, ls, s, f, ws, s2, g, ae, h)))
    case Wk.Aim.last{+w, +t} i _:
      Empty.absurd(Rl.From(Wk.Aim.last{w, t}, q, 1n, c, ls, s, fs), i)
    case Wk.Aim.trap{} i _:
      Empty.absurd(Rl.From(Wk.Aim.trap{}, q, 1n, c, ls, s, fs), i)

def goto.hits(+q: Ck.Rule, +fs: P.Fs(), +x: Nt.Wd, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +g: P.Stop, +ex: {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, +no: {Ck.Marked(q, f) == False{} : Bool}, h: Cl.Hits(Rl.All(), Leg.goto(0n, x, ws, s), fs, g)) -> Cl.Hits(q, Leg.goto(0n, x, ws, s), fs, g):
  (+f2, (+e, t)) = h
  (f, (ex, zero(q, fs, f, ws, s, g, no, (%K.some.inj(Nt.Fn, f2, f, Equal.trans(Maybe<&2, Nt.Fn>, Some{f2}, Nt.Wd.fn(x), Some{f}, Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f2}, e), ex)) : Cl.Found(Rl.All(), 0n, _, ws, s, fs, g); t))))

def goto(a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +c: Nt.Ins, +ls: Words(), +s: Nt.State, +x: Nt.Wd, +f: Nt.Fn, +ws: Words(), +s2: Nt.State, +ex: {Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, +no: {Ck.Marked(q, f) == False{} : Bool}, +ae: {Cs.Run(Rl.All(), 1n, c, ls, s, fs) == Leg.goto(0n, x, ws, s2) : Nt.Res},
  +qe: {Cs.Run(q, 1n, c, ls, s, fs) == Leg.goto(0n, x, ws, s2) : Nt.Res}, i: Is.stop(a), h: Rl.From(a, Rl.All(), 1n, c, ls, s, fs)) -> Rl.From(a, q, 1n, c, ls, s, fs):
  match a i h:
    case Wk.Aim.stop{+g} _ h:
      Cl.passes(q, 1n, c, ls, s, fs, g, (%Equal.sym(Nt.Res, Cs.Run(q, 1n, c, ls, s, fs), Leg.goto(0n, x, ws, s2), qe) : Cl.Hits(q, _, fs, g);
        goto.hits(q, fs, x, f, ws, s2, g, ex, no, (%ae : Cl.Hits(Rl.All(), _, fs, g); Ch.hits(Rl.All(), 1n, c, ls, s, fs, g, h)))))
    case Wk.Aim.last{+w, +t} i _:
      Empty.absurd(Rl.From(Wk.Aim.last{w, t}, q, 1n, c, ls, s, fs), i)
    case Wk.Aim.trap{} i _:
      Empty.absurd(Rl.From(Wk.Aim.trap{}, q, 1n, c, ls, s, fs), i)

# a leg that ends in the same way under both rules
def same.end(+q: Ck.Rule, +fs: P.Fs(), +c: Nt.Ins, +ls: Words(), +s: Nt.State, +w: Nt.Wd, +s2: Nt.State, +qe: {Cs.Run(q, 1n, c, ls, s, fs) == Leg.done(w, s2) : Nt.Res}) -> {Ck.Ins.run(q, 1n, c, ls, s, fs) == Nt.Res.ret{w, s2} : Nt.Res}:
  Equal.trans(Nt.Res, Ck.Ins.run(q, 1n, c, ls, s, fs), Cl.Last(q, Cs.Run(q, 1n, c, ls, s, fs), fs), Nt.Res.ret{w, s2}, Cl.last(q, 1n, c, ls, s, fs), (%Equal.sym(Nt.Res, Cs.Run(q, 1n, c, ls, s, fs), Leg.done(w, s2), qe) : {Cl.Last(q, _, fs) == Nt.Res.ret{w, s2} : Nt.Res}; {==}))

def same.run(+q: Ck.Rule, +fs: P.Fs(), +c: Nt.Ins, +ls: Words(), +s: Nt.State, +w: Nt.Wd, +s2: Nt.State, +r: Nt.Res, +ae: {Cs.Run(Rl.All(), 1n, c, ls, s, fs) == Leg.done(w, s2) : Nt.Res}, +qe: {Cs.Run(q, 1n, c, ls, s, fs) == Leg.done(w, s2) : Nt.Res}, h: {Ck.Ins.run(Rl.All(), 1n, c, ls, s, fs) == r : Nt.Res}) ->
  {Ck.Ins.run(q, 1n, c, ls, s, fs) == r : Nt.Res}:
  Equal.trans(Nt.Res, Ck.Ins.run(q, 1n, c, ls, s, fs), Nt.Res.ret{w, s2}, r, same.end(q, fs, c, ls, s, w, s2, qe), Equal.trans(Nt.Res, Nt.Res.ret{w, s2}, Ck.Ins.run(Rl.All(), 1n, c, ls, s, fs), r, Equal.sym(Nt.Res, Ck.Ins.run(Rl.All(), 1n, c, ls, s, fs), Nt.Res.ret{w, s2}, same.end(Rl.All(), fs, c, ls, s, w, s2, ae)), h))

def done(a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +c: Nt.Ins, +ls: Words(), +s: Nt.State, +s2: Nt.State, +ae: {Cs.Run(Rl.All(), 1n, c, ls, s, fs) == Leg.done(Nt.Status.none(), s2) : Nt.Res}, +qe: {Cs.Run(q, 1n, c, ls, s, fs) == Leg.done(Nt.Status.none(), s2) : Nt.Res}, h: Rl.From(a, Rl.All(), 1n, c, ls, s, fs)) ->
  Rl.From(a, q, 1n, c, ls, s, fs):
  match a h:
    case Wk.Aim.stop{+g} h:
      Empty.absurd(Rl.From(Wk.Aim.stop{g}, q, 1n, c, ls, s, fs), (%ae : Cl.Hits(Rl.All(), _, fs, g); Ch.hits(Rl.All(), 1n, c, ls, s, fs, g, h)))
    case Wk.Aim.last{+w, +t} h:
      same.run(q, fs, c, ls, s, Nt.Status.none(), s2, Nt.Res.ret{w, t}, ae, qe, h)
    case Wk.Aim.trap{} h:
      same.run(q, fs, c, ls, s, Nt.Status.none(), s2, Nt.Res.trap{}, ae, qe, h)

# The legs
# --------

# the lane o with the word v waiting
def St(+o: Ow.Own, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +v: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Ow.state(o, m, Gc.Regs{hp, lim, from, to, top, full, end, v}, g)

def Ws(+v: Nt.Wd, +w: Nt.Wd) -> Words():
  [v, w, Ts.Turn.frame()]

def res.if(+b: Maybe<&2, Bool>, v: Bool, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, e: {b == Some{v} : Maybe<&2, Bool>}) -> {Nt.Res.if(b, f, g) == Bool.pick(Nt.Res, v, f(Unit{}), g(Unit{})) : Nt.Res}:
  Sr.res.if(b, v, f, g, e)

def none.leg(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +w: Nt.Wd, +fs: P.Fs()) -> {Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, Nt.Wd.nil{}, g), fs) == Leg.jump(0n, Nt.Fn.rt{Fs.Prog.start()}, [w, Ts.Turn.frame()], St(o, m, hp, lim, from, to, top, full, end, Nt.Wd.nil{}, g)) : Nt.Res}:
  {==}

# a word v that is not nil: the code goes on behind the first test
def next.leg(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +v: Nt.Wd, +w: Nt.Wd, +fs: P.Fs(), +nn: {Nt.Test.run(Nt.Test.nil{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs) == Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.next(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs) : Nt.Res}:
  res.if(Nt.Test.run(Nt.Test.nil{}, v, Nt.Wd.none{}), False{}, u => Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.first(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), u => Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.next(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), nn)

def To() -> Nt.Ins:
  Nt.Ins.goto{Sl.Exp.code(Rt.Reg(Nt.Reg.next())), Sl.Call.words(False{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), Rt.W(Ts.Turn.frame()))}

# what waits is no function, or it is one
def test.leg(b: Bool, +o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +v: Nt.Wd, +w: Nt.Wd, +fs: P.Fs(), +nn: {Nt.Test.run(Nt.Test.nil{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +tf: {Nt.Test.run(Nt.Test.fun{}, v, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs) == Bool.pick(Nt.Res, b, Cs.Run(Ri.R(sh, fk, mk), 1n, To(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), Cs.Run(Ri.R(sh, fk, mk), 1n, Sl.Ins.stuck(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs)) : Nt.Res}:
  Equal.trans(Nt.Res, Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.next(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs),
    Bool.pick(Nt.Res, b, Cs.Run(Ri.R(sh, fk, mk), 1n, To(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), Cs.Run(Ri.R(sh, fk, mk), 1n, Sl.Ins.stuck(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs)), next.leg(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, v, w, fs, nn),
    res.if(Nt.Test.run(Nt.Test.fun{}, v, Nt.Wd.none{}), b, u => Cs.Run(Ri.R(sh, fk, mk), 1n, To(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), u => Cs.Run(Ri.R(sh, fk, mk), 1n, Sl.Ins.stuck(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs), tf))

def res.word(+x: Maybe<&2, Nt.Wd>, +w: Nt.Wd, -f: Nt.Wd -> Nt.Res, e: {x == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Res.word(x, f) == f(w) : Nt.Res}:
  Ri.res.word(x, w, f, e)

def goto.leg(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +v: Nt.Wd, +w: Nt.Wd, +c: Nt.Wd, +fs: P.Fs(), +e: {Ck.State.exp(Ri.R(sh, fk, mk), St(o, m, hp, lim, from, to, top, full, end, v, g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{c} : Maybe<&2, Nt.Wd>}) ->
  {Cs.Run(Ri.R(sh, fk, mk), 1n, To(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), fs) == Leg.goto(0n, c, Ws(v, w), St(o, m, hp, lim, from, to, top, full, end, v, g)) : Nt.Res}:
  res.word(Ck.State.exp(Ri.R(sh, fk, mk), St(o, m, hp, lim, from, to, top, full, end, v, g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]), c, x => Leg.goto(0n, x, Ws(v, w), St(o, m, hp, lim, from, to, top, full, end, v, g)), e)

# The cell of the function that waits
# -----------------------------------

def loaded(b: Bool, +x: Maybe<&2, Nt.Wd>, +c: Nt.Wd, h: {Bool.pick(Maybe<&2, Nt.Wd>, b, x, None{}) == Some{c} : Maybe<&2, Nt.Wd>}) -> Gc.And({b == True{} : Bool}, {x == Some{c} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      K.none.some(Nt.Wd, Gc.And({False{} == True{} : Bool}, {x == Some{c} : Maybe<&2, Nt.Wd>}), c, h)

# a lane never loads the word 0
def one(o: Ow.Own, a: Nat, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +st: Nat, live: Ow.Live(o, y, lq, max, r, g, new, old), b: Ri.Begins(o, st), h: {Os.Ok(o, a) == True{} : Bool}) -> Gc.Le(1n, a):
  match o a live b h:
    case Ow.Own.all{} +a0 _ b _:
      Empty.absurd(Gc.Le(1n, a0), b)
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} 1n+(+k) _ _ _:
      K.le.of_zero(k)
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} 0n Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, hi}, _}}, _}} _ h:
      K.ff(Gc.Le(1n, 0n), Equal.trans(Bool, False{}, Os.In(ks, 0n), True{}, Equal.sym(Bool, Os.In(ks, 0n), False{}, Os.high.no(ks, hi)), h))

def R.load(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +pages: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +c: Nt.Wd, up: {Os.Ok(o, a) == True{} : Bool} -> Gc.Le(1n, a), h: {Ck.Mem.load(Os.rule(o), m, pages, Nt.Wd.ptr{t, d, a, u}, 0n) == Some{c} : Maybe<&2, Nt.Wd>}) -> {Ck.Mem.load(Ri.R(sh, fk, mk), m, pages, Nt.Wd.ptr{t, d, a, u}, 0n) == Some{c} : Maybe<&2, Nt.Wd>}:
  +two = loaded(Os.Ok(o, a), Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, 0n), c, h)
  %Equal.sym(Bool, Ck.Ok(Ri.R(sh, fk, mk), a), True{}, Ri.load(sh, fk, mk, a, up(Gl.fst({Os.Ok(o, a) == True{} : Bool}, {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, 0n) == Some{c} : Maybe<&2, Nt.Wd>}, two)))) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, 0n), None{}) == Some{c} : Maybe<&2, Nt.Wd>}
  Gl.snd({Os.Ok(o, a) == True{} : Bool}, {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, 0n) == Some{c} : Maybe<&2, Nt.Wd>}, two)

def code.at(l: Nat, +o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +st: Nat, +f: Nt.Fn, +xs: Gc.Tree, +j: Sv.Ad, +w: Nt.Wd, +live: Ow.Live(o, y, lq, max, Gc.Regs{hp, lim, from, to, top, full, end, Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), j)}, g, new, old), +b: Ri.Begins(o, st),
  h: {Os.State.exp(o, St(o, m, hp, lim, from, to, top, full, end, Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), j), g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{Tl.Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}) ->
  {Ck.State.exp(Ri.R(sh, fk, mk), St(o, m, hp, lim, from, to, top, full, end, Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), j), g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{Tl.Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l live h:
    case 0n _ _:
      {==}
    case 1n+(+p) +live h:
      R.load(o, sh, fk, mk, m, Hp.Eng.pages(g), Nt.Cell.fun{}, False{}, Sv.Ad.a(j), Sv.Ad.u(j), Nt.Wd.hdr{2n+p, f}, e => one(o, Sv.Ad.a(j), y, lq, max, Gc.Regs{hp, lim, from, to, top, full, end, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(j), Sv.Ad.u(j)}}, g, new, old, st, live, b, e), h)

# The end
# -------

def Ad() -> Data:
  Sv.Ad

# the word of the value k, at j
def Value(+k: Fl.Val, +j: Sv.Ad) -> Nt.Wd:
  Sv.Val.word(k, j)

# the function that waits has no mark
def Free(f: Maybe<&2, Fl.Val>) -> Data:
  match f:
    case Some{Fl.Val.fun{+f1, _}}:
      {Ck.Is.bulk(f1) == False{} : Bool}
    case _:
      Unit

# an end is asked for only when no function waits
def Halts(f: Maybe<&2, Fl.Val>) -> Data:
  match f:
    case Some{+k}:
      {Sv.Is.fun(k) == False{} : Bool}
    case None{}:
      Empty

def Fit(a: Wk.Aim, +f: Maybe<&2, Fl.Val>) -> Data:
  match a:
    case Wk.Aim.stop{_}:
      Unit
    case Wk.Aim.last{_, _}:
      Halts(f)
    case Wk.Aim.trap{}:
      Empty

def fit.none(a: Wk.Aim, h: Fit(a, None{})) -> Is.stop(a):
  match a h:
    case Wk.Aim.stop{_} _:
      Unit{}
    case Wk.Aim.last{_, _} h:
      h
    case Wk.Aim.trap{} h:
      h

def fit.fun(a: Wk.Aim, +f1: Nt.Fn, +vs1: Fl.Val, h: Fit(a, Some{Fl.Val.fun{f1, vs1}})) -> Is.stop(a):
  match a h:
    case Wk.Aim.stop{_} _:
      Unit{}
    case Wk.Aim.last{_, _} h:
      K.ft(Empty, h)
    case Wk.Aim.trap{} h:
      h

def no.mark(mk: Bool, +b: Bool, h: {b == False{} : Bool}) -> {(mk && b) == False{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {(mk && _) == False{} : Bool}
  Ri.no(mk)

# nothing waits: the first turn
def none(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, i: Is.stop(aim)) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, Nt.Wd.nil{}, g)):
  h => jump(aim, Ri.R(sh, fk, mk), fs, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, Nt.Wd.nil{}, g), Nt.Fn.rt{Fs.Prog.start()}, [w, Ts.Turn.frame()], St(o, m, hp, lim, from, to, top, full, end, Nt.Wd.nil{}, g), Ri.no(mk), none.leg(o, Nil{}, None{}, False{}, m, hp, lim, from, to, top, full, end, g, w, fs), none.leg(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, w, fs), i, h)

# what waits is no function
def other(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +v: Nt.Wd, +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +nn: {Nt.Test.run(Nt.Test.nil{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +tf: {Nt.Test.run(Nt.Test.fun{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g)):
  h => done(aim, Ri.R(sh, fk, mk), fs, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g), St(o, m, hp, lim, from, to, top, full, end, v, g), test.leg(False{}, o, Nil{}, None{}, False{}, m, hp, lim, from, to, top, full, end, g, v, w, fs, nn, tf), test.leg(False{}, o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, v, w, fs, nn, tf), h)

# what waits is a function: its cell v says c
def call(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +v: Nt.Wd, +c: Nt.Wd, +f1: Nt.Fn, +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +nn: {Nt.Test.run(Nt.Test.nil{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +tf: {Nt.Test.run(Nt.Test.fun{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  +ex: {Nt.Wd.fn(c) == Some{f1} : Maybe<&2, Nt.Fn>}, +no: {Ck.Is.bulk(f1) == False{} : Bool}, +ea: {Ck.State.exp(Ri.R(Nil{}, None{}, False{}), St(o, m, hp, lim, from, to, top, full, end, v, g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{c} : Maybe<&2, Nt.Wd>}, +eq: {Ck.State.exp(Ri.R(sh, fk, mk), St(o, m, hp, lim, from, to, top, full, end, v, g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{c} : Maybe<&2, Nt.Wd>}, i: Is.stop(aim)) ->
  Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, v, g)):
  +s = St(o, m, hp, lim, from, to, top, full, end, v, g)
  +e = Leg.goto(0n, c, Ws(v, w), s)
  h => goto(aim, Ri.R(sh, fk, mk), fs, Ts.Turn.code(), [w], s, c, f1, Ws(v, w), s, ex, no.mark(mk, Ck.Is.bulk(f1), no),
    Equal.trans(Nt.Res, Cs.Run(Rl.All(), 1n, Ts.Turn.code(), [w], s, fs), Cs.Run(Rl.All(), 1n, To(), [w], s, fs), e, test.leg(True{}, o, Nil{}, None{}, False{}, m, hp, lim, from, to, top, full, end, g, v, w, fs, nn, tf), goto.leg(o, Nil{}, None{}, False{}, m, hp, lim, from, to, top, full, end, g, v, w, c, fs, ea)),
    Equal.trans(Nt.Res, Cs.Run(Ri.R(sh, fk, mk), 1n, Ts.Turn.code(), [w], s, fs), Cs.Run(Ri.R(sh, fk, mk), 1n, To(), [w], s, fs), e, test.leg(True{}, o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, v, w, fs, nn, tf), goto.leg(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, v, w, c, fs, eq)), i, h)

def fix.live(+m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +o: Ow.Own, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +v: Nt.Wd,
  live: SsQ.Here.tight(o, Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, v}, g, new, old})) -> Ow.Live(o, y, lq, max, Gc.Regs{hp, lim, from, to, top, full, end, v}, g, new, old):
  match live:
    case Tuple{Tuple{lv, _}, _}:
      lv

def called(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +f1: Nt.Fn, +vs1: Fl.Val, +j: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +st: Nat, +b: Ri.Begins(o, st), +term: Ss.T(Fl.Val.is_term(Fl.Val.fun{f1, vs1})), +live: SsQ.Here.tight(o, x, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, Sv.Val.word(Fl.Val.fun{f1, vs1}, j)}, g, new, old}),
  +holds: SsQ.Here.holds(o, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, Sv.Val.word(Fl.Val.fun{f1, vs1}, j)}, g, new, old}, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, j)), +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +no: {Ck.Is.bulk(f1) == False{} : Bool}, i: Fit(aim, Some{Fl.Val.fun{f1, vs1}})) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, Sv.Val.word(Fl.Val.fun{f1, vs1}, j), g)):
  match x fine live:
    case Ss.Fix{+y, +lq, +max, +sb, +sp} +fine +live:
      +l = Fl.Val.length(vs1)
      +xs = Re.Val.tree(vs1, True{})
      +v = Sv.Val.word(Fl.Val.fun{f1, vs1}, j)
      +cd = {Tq.fun.code(o, l, f1, xs, Ss.Fix{y, lq, max, sb, sp}, fine, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, v}, g, new, old}, live, Rt.Reg(Nt.Reg.next()), [w], j, {==}, holds) : {Os.State.exp(o, St(o, m, hp, lim, from, to, top, full, end, v, g), Sl.Exp.code(Rt.Reg(Nt.Reg.next())), [w]) == Some{Tl.Held.head(l, Nt.Wd.fun{f1}, f1)} : Maybe<&2, Nt.Wd>}}
      +lv = fix.live(m, hp, lim, from, to, top, full, end, g, new, old, o, y, lq, max, sb, sp, v, live)
      call(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, v, Tl.Held.head(l, Nt.Wd.fun{f1}, f1), f1, w, fs, aim, Sv.test.nil(Fl.Val.fun{f1, vs1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.fun{f1, vs1}, j, Nt.Wd.none{}, term), Tl.fun.fn(l, f1), no,
        code.at(l, o, Nil{}, None{}, False{}, m, hp, lim, from, to, top, full, end, g, y, lq, max, new, old, st, f1, xs, j, w, lv, b, cd), code.at(l, o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, y, lq, max, new, old, st, f1, xs, j, w, lv, b, cd), fit.fun(aim, f1, vs1, i))

# the value k waits, at j
def value(+o: Ow.Own, +sh: Ck.Spans(), +fk: Ri.Forks(), +mk: Bool, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, k: Fl.Val, +j: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(o, x), +st: Nat, +b: Ri.Begins(o, st), +term: Ss.T(Fl.Val.is_term(k)), +live: SsQ.Here.tight(o, x, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, Sv.Val.word(k, j)}, g, new, old}),
  +holds: SsQ.Here.holds(o, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, Sv.Val.word(k, j)}, g, new, old}, Re.Tree.of(k), Sv.Val.word(k, j)), +w: Nt.Wd, +fs: P.Fs(), +aim: Wk.Aim, +free: Free(Some{k}), +i: Fit(aim, Some{k})) -> Rl.On(aim, Ri.R(sh, fk, mk), fs, 1n, Ts.Turn.code(), [w], St(o, m, hp, lim, from, to, top, full, end, Sv.Val.word(k, j), g)):
  match k term live holds free i:
    case Fl.Val.fun{+f1, +vs1} +term +live +holds +free +i:
      called(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, new, old, f1, vs1, j, x, fine, st, b, term, live, holds, w, fs, aim, free, i)
    case Fl.Val.lab{+k1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.lab{k1}, j), w, fs, aim, Sv.test.nil(Fl.Val.lab{k1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.lab{k1}, j, Nt.Wd.none{}, term))
    case Fl.Val.rfl{} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.rfl{}, j), w, fs, aim, Sv.test.nil(Fl.Val.rfl{}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.rfl{}, j, Nt.Wd.none{}, term))
    case Fl.Val.opq{} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.opq{}, j), w, fs, aim, Sv.test.nil(Fl.Val.opq{}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.opq{}, j, Nt.Wd.none{}, term))
    case Fl.Val.tup{+q1, +a1, +b1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, j), w, fs, aim, Sv.test.nil(Fl.Val.tup{q1, a1, b1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.tup{q1, a1, b1}, j, Nt.Wd.none{}, term))
    case Fl.Val.ctor{+k1, +vs1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.ctor{k1, vs1}, j), w, fs, aim, Sv.test.nil(Fl.Val.ctor{k1, vs1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.ctor{k1, vs1}, j, Nt.Wd.none{}, term))
    case Fl.Val.nat{+n1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.nat{n1}, j), w, fs, aim, Sv.test.nil(Fl.Val.nat{n1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.nat{n1}, j, Nt.Wd.none{}, term))
    case Fl.Val.u32{+u1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.u32{u1}, j), w, fs, aim, Sv.test.nil(Fl.Val.u32{u1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.u32{u1}, j, Nt.Wd.none{}, term))
    case Fl.Val.word{+n1, +w1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.word{n1, w1}, j), w, fs, aim, Sv.test.nil(Fl.Val.word{n1, w1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.word{n1, w1}, j, Nt.Wd.none{}, term))
    case Fl.Val.exp{+f1, +vs1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.exp{f1, vs1}, j), w, fs, aim, Sv.test.nil(Fl.Val.exp{f1, vs1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.exp{f1, vs1}, j, Nt.Wd.none{}, term))
    case Fl.Val.odd{+k1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.odd{k1}, j), w, fs, aim, Sv.test.nil(Fl.Val.odd{k1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.odd{k1}, j, Nt.Wd.none{}, term))
    case Fl.Val.nil{} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.nil{}, j), w, fs, aim, Sv.test.nil(Fl.Val.nil{}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.nil{}, j, Nt.Wd.none{}, term))
    case Fl.Val.con{+a1, +b1} +term _ _ _ _:
      other(o, sh, fk, mk, m, hp, lim, from, to, top, full, end, g, Sv.Val.word(Fl.Val.con{a1, b1}, j), w, fs, aim, Sv.test.nil(Fl.Val.con{a1, b1}, j, Nt.Wd.none{}, term), Sv.test.fun(Fl.Val.con{a1, b1}, j, Nt.Wd.none{}, term))
