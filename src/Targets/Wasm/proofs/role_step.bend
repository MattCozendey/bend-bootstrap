# A step of the module of a role is a step of the role in the low language
# =========================================================================
#
# Rel says that a machine of WASM stands for a role of the low language (St.Cell). LEMMA steps: with it, one step of the module, for any row, is that of the
# role (goes_map.bend says what this means), and the two stand for each other again. LEMMA reads: the bytes that the role has, the host reads.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rup
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/goes_map.bend as G
import ../../Pair/Model/host.bend as H
import ../../Pair/role.bend as Ro
import ../tuning.bend as Tune
import ../Model/shared/shared/memory.bend as Mm
import ../Model/shared/exec.bend as Ex
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Module/proof.bend as Mp
import ../shared/proofs/access.bend as A
import ../shared/proofs/grow.bend as Gw
import ../shared/proofs/inst.bend as In
import ../shared/proofs/memstep.bend as Ms
import ../shared/proofs/module.bend as M
import ../Link/proofs/nums.bend as Nu
import ../Link/proofs/place.bend as Pc
import ../Link/proofs/state.bend as Sa
import ../Link/proofs/slots.bend as Sl
import ../Link/proofs/world.bend as Wl
import ../Link/proofs/world_of.bend as Wo
import ../Link/proofs/does.bend as Do
import ../Link/proofs/host.bend as Ho
import ../Link/proofs/fine.bend as Fn
import ../Link/proofs/subset.bend as Su
import ../Link/proofs/start.bend as Sta
import ../Link/proofs/turn_seen.bend as Ts
import ../Link/proofs/turn_put.bend as Tp
import ../Link/proofs/turn.bend as Tu
import ../Link/proofs/session.bend as Se
import ../Link/proofs/session_of.bend as So
import ./role_turn.bend as Rt2
import ./role_read.bend as Rr

def Res() -> Data:
  Wh.Wasm.Resident

def Funs(ps: List<&2, Nt.Part>) -> List<&2, Nt.Fun>:
  Nt.Parts.funs(ps)

# a program as the linker takes it: its first part is the runtime
def Prog(ps: List<&2, Nt.Part>, r0: Sa.Wds(), pages: Nat) -> Nt.Program:
  Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), r0, pages}

# The relation
# ------------

# fx steps of the module are enough for fy of the role
def Fits(due: Bool, +fx: Nat, +fy: Nat, +ps: List<&2, Nt.Part>, +n: Nu.Nums) -> Data:
  match due:
    case True{}:
      {Nat.is_le(Tu.Cost(fy, Funs(ps), n), fx) == True{} : Bool}
    case False{}:
      Unit

# what stays the same through the steps of a machine
def Fixed(+fix: Ex.Wasm.Fixed, +a: U32, +r: U32, +o: Ms.Out, +n: Nu.Nums, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>) -> Data:
  K.P2(Ho.Host(fix, a, r), K.P2(Wl.World(Funs(ps), fix, o, n, Funs(ps), ds), Nu.Made(n)))

# a machine that runs, in the state s of the role
def Live.at(+due: Bool, +fx: Nat, +fy: Nat, +inst: W.Wasm.Instance, +y: St.Cell) -> Data:
  Sigma<&2, &2, List<&2, Nt.Part>, ps => Sigma<&2, &2, Sa.Wds(), r0 => Sigma<&2, &2, Nat, pages => Sigma<&2, &2, Nt.State, s => Sigma<&2, &2, Ex.Wasm.Fixed, fix => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, r =>
    Sigma<&2, &2, Ms.Out, o => Sigma<&2, &2, Nu.Nums, n => Sigma<&2, &2, List<&2, Nat>, ds => Sigma<&2, &2, Pc.Values(), gl => Sigma<&2, &2, Ms.Two, mem => Sigma<&2, &2, Do.Asks(), cs =>
      K.P2({y == St.Cell{Prog(ps, r0, pages), s} : St.Cell}, K.P2({inst == W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs} : W.Wasm.Instance}, K.P2(Fixed(fix, a, r, o, n, ps, ds), K.P2(Do.Glob(fix, n, gl, mem, s), Fits(due, fx, fy, ps, n)))))>>>>>>>>>>>>>

# the state that a role starts with on the engine d
def Start.state(d: W.Wasm.Engine) -> Nt.State:
  match d:
    case W.Wasm.Engine{m, oks, _, _, _}:
      Sta.State(So.Most(m), oks)

def Engine.max(d: W.Wasm.Engine) -> Nat:
  match d:
    case W.Wasm.Engine{m, _, _, _, _}:
      So.Most(m)

# a machine that did not start yet. w: the module that the linker makes of the program
def New.at(+due: Bool, +fx: Nat, +fy: Nat, +w: T.Bytes(), +d: W.Wasm.Engine, +y: St.Cell) -> Data:
  Sigma<&2, &2, List<&2, Nt.Part>, ps => Sigma<&2, &2, List<&2, Nat>, ds => Sigma<&2, &2, Ho.Ss(), ss => Sigma<&2, &2, Nu.Nums, n => Sigma<&2, &2, Nat, z => Sigma<&2, &2, Nat, a => Sigma<&2, &2, Nat, r => Sigma<&2, &2, T.Bytes(), ns =>
    K.P2({y == St.Cell{Prog(ps, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())), Start.state(d)} : St.Cell}, K.P2({w == M.Mod.bytes(Mp.Mod(z, Sl.Slots.fns(ss, n), a, r, ns)) : T.Bytes()},
      K.P2(K.P2(Sl.Good(Sl.Linked{ss, n, z, a, r, ns}, Funs(ps)), K.P2(Fn.Valid(Funs(ps), ds), Wo.Labs(Funs(ps), n))), K.P2({Nat.is_le(Rt.Start.pages(~Tune.layout()), Engine.max(d)) == True{} : Bool}, Fits(due, fx, fy, ps, n)))))>>>>>>>>

# on: the machine made a step before
def Rel(on: Bool, +due: Bool, +fx: Nat, +fy: Nat, long: Nat, x: Res(), +y: St.Cell) -> Data:
  match on x:
    case _ Wh.Wasm.Resident.live{+inst}:
      Live.at(due, fx, fy, inst, y)
    case False{} Wh.Wasm.Resident.new{+w, +d}:
      New.at(due, fx, fy, w, d, y)
    case True{} Wh.Wasm.Resident.new{_, _}:
      Empty
    case _ Wh.Wasm.Resident.closed{_}:
      Empty

# The reads
# ---------

def read.live(s: Nt.State, +a: Nat, +k: Nat, +bs: T.Bytes(), +p: Nt.Program, +fix: Ex.Wasm.Fixed, +x: U32, +r: U32, +h: Ho.Host(fix, x, r), +o: Ms.Out, +n: Nu.Nums, +gl: Pc.Values(), +mem: Ms.Two, +cs: Do.Asks(), +hg: Do.Glob(fix, n, gl, mem, s),
  +e: {St.Cell.read(St.Cell{p, s}, a, k) == Some{bs} : Rr.MB()}) -> {Wh.Wasm.read(Wh.Wasm.Resident.live{W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}}, a, k) == Some{bs} : Rr.MB()}:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +gr}:
      %Equal.sym(Maybe<&2, Mm.Wasm.Mem>, W.Wasm.run.mem(W.Wasm.Instance{fix, Ms.St(o, gl, pg, mem, gr), cs}), Some{A.Pages(pg, Ms.Two.b(mem))}, Tu.run.mem(fix, x, r, h, o, gl, pg, mem, gr, cs)) : {Maybe.bind(&2, Mm.Wasm.Mem, T.Bytes(), _, y => Wh.Wasm.slice(a, k, y)) == Some{bs} : Rr.MB()}
      Rr.slice.is(m, pg, Ms.Two.b(mem), n, a, k, bs, Tu.glob.few(fix, n, gl, mem, m, gs, pg, max, gr, hg), K.p2.fst(Sa.Mems(m, 0n, Ms.Two.b(mem), n), Sa.InMem(m, 0n, pg), Tu.glob.words(fix, n, gl, mem, m, gs, pg, max, gr, hg)), e)

def read.at(-due: Bool, -fx: Nat, -fy: Nat, +inst: W.Wasm.Instance, +y: St.Cell, w: Live.at(due, fx, fy, inst, y), +a: Nat, +k: Nat, +bs: T.Bytes(), +e: {St.Cell.read(y, a, k) == Some{bs} : Rr.MB()}) -> {Wh.Wasm.read(Wh.Wasm.Resident.live{inst}, a, k) == Some{bs} : Rr.MB()}:
  (+ps, w1) = w
  (+r0, w2) = w1
  (+pages, w3) = w2
  (+s, w4) = w3
  (+fix, w5) = w4
  (+x, w6) = w5
  (+r, w7) = w6
  (+o, w8) = w7
  (+n, w9) = w8
  (+ds, w10) = w9
  (+gl, w11) = w10
  (+mem, w12) = w11
  (+cs, w13) = w12
  (+ey, w14) = w13
  (+ei, w15) = w14
  (w16, w17) = w15
  (+h, _) = w16
  (+hg, _) = w17
  %Equal.sym(W.Wasm.Instance, inst, W.Wasm.Instance{fix, Do.Store(o, gl, mem, s), cs}, ei) : {Wh.Wasm.read(Wh.Wasm.Resident.live{_}, a, k) == Some{bs} : Rr.MB()}
  read.live(s, a, k, bs, Prog(ps, r0, pages), fix, x, r, h, o, n, gl, mem, cs, hg, (%ey : {St.Cell.read(_, a, k) == Some{bs} : Rr.MB()}; e))

# LEMMA
def reads(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, x: Res(), +y: St.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +k: Nat, +bs: T.Bytes(), +e: {St.Cell.read(y, a, k) == Some{bs} : Rr.MB()}) -> {Wh.Wasm.read(x, a, k) == Some{bs} : Rr.MB()}:
  match x:
    case Wh.Wasm.Resident.live{+inst}:
      read.at(due, fx, fy, inst, y, w, a, k, bs, e)
    case Wh.Wasm.Resident.new{+q, +d}:
      Empty.absurd({Wh.Wasm.read(Wh.Wasm.Resident.new{q, d}, a, k) == Some{bs} : Rr.MB()}, w)
    case Wh.Wasm.Resident.closed{+o}:
      Empty.absurd({Wh.Wasm.read(Wh.Wasm.Resident.closed{o}, a, k) == Some{bs} : Rr.MB()}, w)

# One turn
# --------

# the fuel f of the module against the fuel g of the role. b: more than the steps of the turn
def Fuel(due: Bool, +g: Nat, +f: Nat, +b: Nat) -> Data:
  match due:
    case True{}:
      {Nat.is_le(b, f) == True{} : Bool}
    case False{}:
      {g == f : Nat}

def Same(+due: Bool, +fx: Nat, +fy: Nat, y: Maybe<&2, H.Pulse<St.Cell>>, x: Maybe<&2, H.Pulse<Res()>>) -> Data:
  G.Pulse.same(Res(), St.Cell, a => b => Rel(True{}, due, fx, fy, 0n, a, b), due, y, x)

def early.no(due: Bool, +g: Nat, +f: Nat, +b: Nat, h: Fuel(due, g, f, b), l: {Nat.is_lt(f, b) == True{} : Bool}) -> {due == False{} : Bool}:
  match due:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(f, f), True{}, Equal.sym(Bool, Nat.is_eq(f, f), False{}, K.lt.ne(f, f, K.lt.le.lt(f, b, f, l, h))), K.eq.refl(f)))

# the machine gives up
def up(y: Maybe<&2, H.Pulse<St.Cell>>, -due: Bool, -fx: Nat, -fy: Nat, +a: Res(), +e: Oc.Outcome, h: G.Quits(due, e)) -> Same(due, fx, fy, y, Some{H.Pulse.end{a, e}}):
  match y:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Inr{Inr{h}}
    case Some{H.Pulse.reply{_, _}}:
      h

def early(-y: Maybe<&2, H.Pulse<St.Cell>>, +due: Bool, -fx: Nat, -fy: Nat, +g: Nat, +f: Nat, +b: Nat, +u: W.Wasm.Turn, h: Fuel(due, g, f, b), k: @+a: Res() -> G.Quits(due, Oc.Outcome.not_done{}) -> Same(due, fx, fy, y, Some{H.Pulse.end{a, Oc.Outcome.not_done{}}}), z: Tu.Early(f, b, u)) -> Same(due, fx, fy, y, Some{Wh.Wasm.answered(u)}):
  (+e, l) = z
  %Equal.sym(W.Wasm.Turn, u, W.Wasm.Turn.not_done{}, e) : Same(due, fx, fy, y, Some{Wh.Wasm.answered(_)})
  k(Wh.Wasm.Resident.closed{Oc.Outcome.not_done{}})(Inr{({==}, early.no(due, g, f, b, h, l))})

def refused(-y: Maybe<&2, H.Pulse<St.Cell>>, +due: Bool, -fx: Nat, -fy: Nat, -cs: Do.Asks(), +u: W.Wasm.Turn, k: @+a: Res() -> G.Quits(due, Oc.Outcome.out_of_stack{}) -> Same(due, fx, fy, y, Some{H.Pulse.end{a, Oc.Outcome.out_of_stack{}}}), z: Tu.Refused(cs, u)) -> Same(due, fx, fy, y, Some{Wh.Wasm.answered(u)}):
  (_, +e) = z
  %Equal.sym(W.Wasm.Turn, u, W.Wasm.Turn.out_of_stack{}, e) : Same(due, fx, fy, y, Some{Wh.Wasm.answered(_)})
  k(Wh.Wasm.Resident.closed{Oc.Outcome.out_of_stack{}})(Inl{{==}})

# the role comes short although it is due
def late(x: H.Pulse<Res()>, +due: Bool, -fx: Nat, -fy: Nat, +y: St.Cell, h: {due == True{} : Bool}) -> Same(due, fx, fy, Some{H.Pulse.end{y, Oc.Outcome.not_done{}}}, Some{x}):
  match x:
    case H.Pulse.end{_, _}:
      Inl{(h, {==})}
    case H.Pulse.reply{_, _}:
      (h, {==})

def more.no(due: Bool, +g: Nat, +f: Nat, +b: Nat, h: Fuel(due, g, f, b), l: {Nat.is_le(f, g) == False{} : Bool}) -> {due == True{} : Bool}:
  match due:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_le(f, g), False{}, Equal.sym(Bool, Nat.is_le(f, g), True{}, (%h : {Nat.is_le(_, g) == True{} : Bool}; K.le.refl(g))), l))

# the turn of the role ends with o, and that of the module, u, with t
def over(+y: St.Cell, +o: Oc.Outcome, +t: W.Wasm.Turn, +due: Bool, -fx: Nat, -fy: Nat, +g: Nat, +f: Nat, +b: Nat, -cs: Do.Asks(), +u: W.Wasm.Turn, +a: Res(), +et: {Wh.Wasm.answered(t) == H.Pulse.end{a, o} : H.Pulse<Res()>}, h: Fuel(due, g, f, b), x: Either<&2, &2, Tu.Early(f, b, u), Either<&2, &2, Tu.Refused(cs, u), {u == t : W.Wasm.Turn}>>) ->
  Same(due, fx, fy, Some{H.Pulse.end{y, o}}, Some{Wh.Wasm.answered(u)}):
  match x:
    case Inl{z}:
      early(Some{H.Pulse.end{y, o}}, due, fx, fy, g, f, b, u, h, +c => q => Inr{Inr{q}}, z)
    case Inr{Inl{z}}:
      refused(Some{H.Pulse.end{y, o}}, due, fx, fy, cs, u, +c => q => Inr{Inr{q}}, z)
    case Inr{Inr{z}}:
      %Equal.sym(W.Wasm.Turn, u, t, z) : Same(due, fx, fy, Some{H.Pulse.end{y, o}}, Some{Wh.Wasm.answered(_)})
      %Equal.sym(H.Pulse<Res()>, Wh.Wasm.answered(t), H.Pulse.end{a, o}, et) : Same(due, fx, fy, Some{H.Pulse.end{y, o}}, Some{_})
      Inr{Inl{{==}}}

# the machine asks, in the state s
def asks(+req: T.Bytes(), +s: Nt.State, +due: Bool, +fx: Nat, +fy: Nat, -f: Nat, -b: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fix: Ex.Wasm.Fixed, +a: U32, +r: U32, +o: Ms.Out, +n: Nu.Nums, +ds: List<&2, Nat>, -cs: Do.Asks(), +u: W.Wasm.Turn,
  h: Fixed(fix, a, r, o, n, ps, ds), +ft: Fits(due, fx, fy, ps, n), z: Tu.Asks(req, s, f, b, fix, o, n, cs, u)) -> Same(due, fx, fy, Some{H.Pulse.reply{St.Cell{Prog(ps, r0, pages), s}, req}}, Some{Wh.Wasm.answered(u)}):
  (+h1, h2) = h
  (+h3, +h4) = h2
  (+gl, z1) = z
  (+mem, z2) = z1
  (+es, z3) = z2
  (+left, z4) = z3
  (+q, z5) = z4
  (+e, z6) = z5
  (+hg, z7) = z6
  (_, z8) = z7
  (+eq, _) = z8
  %Equal.sym(W.Wasm.Turn, u, W.Wasm.Turn.effect{req, W.Wasm.Instance{fix, Do.Store(q, gl, mem, s), es}, left}, e) : Same(due, fx, fy, Some{H.Pulse.reply{St.Cell{Prog(ps, r0, pages), s}, req}}, Some{Wh.Wasm.answered(_)})
  ({==}, (ps, (r0, (pages, (s, (fix, (a, (r, (q, (n, (ds, (gl, (mem, (es, ({==}, ({==}, ((h1, (Wl.world.same(Funs(ps), fix, o, q, n, Funs(ps), ds, eq, h3), h4)), (hg, ft))))))))))))))))))

# t: the turn of the role from its state s0
def turn.is(t: Nt.Turn, +s0: Nt.State, +due: Bool, +fx: Nat, +fy: Nat, +g: Nat, +f: Nat, +b: Nat, +ps: List<&2, Nt.Part>, +r0: Sa.Wds(), +pages: Nat, +fix: Ex.Wasm.Fixed, +a: U32, +r: U32, +o: Ms.Out, +n: Nu.Nums, +ds: List<&2, Nat>, -cs: Do.Asks(), +u: W.Wasm.Turn,
  +h: Fixed(fix, a, r, o, n, ps, ds), +ft: Fits(due, fx, fy, ps, n), +hf: Fuel(due, g, f, b), x: Tu.Turned(t, g, f, b, fix, o, n, cs, u)) -> Same(due, fx, fy, St.Turn.pulse(t, St.Cell{Prog(ps, r0, pages), s0}), Some{Wh.Wasm.answered(u)}):
  match t:
    case Nt.Turn.halt{+out}:
      over(St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.halt{Nil{}, out}, W.Wasm.Turn.halt{out}, due, fx, fy, g, f, b, cs, u, Wh.Wasm.Resident.closed{Oc.Outcome.halt{Nil{}, out}}, {==}, hf, x)
    case Nt.Turn.memory{}:
      over(St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.out_of_memory{}, W.Wasm.Turn.out_of_memory{}, due, fx, fy, g, f, b, cs, u, Wh.Wasm.Resident.closed{Oc.Outcome.out_of_memory{}}, {==}, hf, x)
    case Nt.Turn.none{}:
      over(St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.no_result{}, W.Wasm.Turn.no_result{}, due, fx, fy, g, f, b, cs, u, Wh.Wasm.Resident.closed{Oc.Outcome.no_result{}}, {==}, hf, x)
    case Nt.Turn.trap{}:
      over(St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.trap{}, W.Wasm.Turn.trap{}, due, fx, fy, g, f, b, cs, u, Wh.Wasm.Resident.closed{Oc.Outcome.trap{}}, {==}, hf, x)
    case Nt.Turn.wrong{}:
      Unit{}
    case Nt.Turn.ask{+req, +s}:
      match x:
        case Inl{z}:
          early(Some{H.Pulse.reply{St.Cell{Prog(ps, r0, pages), s}, req}}, due, fx, fy, g, f, b, u, hf, +c => q => q, z)
        case Inr{Inl{z}}:
          refused(Some{H.Pulse.reply{St.Cell{Prog(ps, r0, pages), s}, req}}, due, fx, fy, cs, u, +c => q => q, z)
        case Inr{Inr{z}}:
          asks(req, s, due, fx, fy, f, b, ps, r0, pages, fix, a, r, o, n, ds, cs, u, h, ft, z)
    case Nt.Turn.more{}:
      match x:
        case Inl{z}:
          late(Wh.Wasm.answered(u), due, fx, fy, St.Cell{Prog(ps, r0, pages), s0}, more.no(due, g, f, b, hf, z))
        case Inr{Inl{z}}:
          refused(Some{H.Pulse.end{St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.not_done{}}}, due, fx, fy, cs, u, +c => q => Inr{Inr{q}}, z)
        case Inr{Inr{+z}}:
          %Equal.sym(W.Wasm.Turn, u, W.Wasm.Turn.not_done{}, z) : Same(due, fx, fy, Some{H.Pulse.end{St.Cell{Prog(ps, r0, pages), s0}, Oc.Outcome.not_done{}}}, Some{Wh.Wasm.answered(_)})
          Inr{Inl{{==}}}
