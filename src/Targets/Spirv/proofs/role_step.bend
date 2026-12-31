# One step of a role as a SPIR-V program
# ======================================
#
# The machine that waits stands for a state of the low language (Rests). LEMMA begun: from the start of a dispatch with a row, the host does what
# the turn of the low language does, with the answers of the host in the slot of the low machine (paged.bend).

import Base
import ../../../Shared/order.bend as O
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Shared/proofs/lin.bend as Li
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/impl.bend as Rt
import ../../../Compiler/Runtime/program.bend as Rp
import ../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/place.bend as Pl
import ../../shared/label.bend as Lb
import ../../shared/roles/proofs/state.bend as St
import ../../shared/roles/proofs/paged.bend as Pg
import ../../shared/roles/proofs/goes_map.bend as G
import ../../shared/roles/proofs/goes_slot.bend as Gs
import ../../Pair/Model/host.bend as H
import ../../Pair/role.bend as Ro
import ../tuning.bend as Tune
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Model/shared/memory.bend as Mm
import ../Shader/proofs/lane.bend as L
import ../Machine/proofs/host/model.bend as Md
import ../Machine/proofs/host/law.bend as Lw
import ../Machine/proofs/host/run.bend as R
import ../Machine/proofs/host/awake.bend as Aw
import ../Machine/proofs/host/serve.bend as Sr
import ../Machine/proofs/host/past.bend as Pa
import ../Machine/proofs/host/slice.bend as Sc
import ../Machine/proofs/host/stand.bend as Sd
import ../Machine/proofs/host/loads.bend as Ld
import ../Link/impl.bend as Lk
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/step.bend as Sp
import ../Link/proofs/host_step.bend as Hs
import ../Link/proofs/session.bend as Ss
import ../Link/proofs/ins.bend as In
import ../Link/proofs/laws.bend as La
import ../Link/proofs/turn_out.bend as To

def Res() -> Data:
  Sh.Spirv.Resident

def Pulse() -> Data:
  Maybe<&2, H.Pulse<St.Cell>>

# The step of a host against a turn
# ---------------------------------

def Same(rel: Res() -> St.Cell -> Data, due: Bool, y: Pulse(), s: Sc.Slice()) -> Data:
  G.Pulse.same(Res(), St.Cell, rel, due, y, s)

def late(-rel: Res() -> St.Cell -> Data, +due: Bool, +y: St.Cell, s: Sc.Slice(), +d: {due == True{} : Bool}) -> Same(rel, due, Some{H.Pulse.end{y, Oc.Outcome.not_done{}}}, s):
  match s:
    case None{}:
      (d, {==})
    case Some{H.Pulse.end{_, +o}}:
      Inl{(d, {==})}
    case Some{H.Pulse.reply{_, _}}:
      (d, {==})

# the fuel of the host was too short
def short(-rel: Res() -> St.Cell -> Data, +due: Bool, t: Nt.Turn, +y: St.Cell, +d: {due == False{} : Bool}) -> Same(rel, due, St.Turn.pulse(t, y), Sc.Ends(Oc.Outcome.not_done{})):
  match t y:
    case Nt.Turn.ask{_, _} St.Cell{_, _}:
      Inr{({==}, d)}
    case Nt.Turn.halt{_} _:
      Inr{Inr{Inr{({==}, d)}}}
    case Nt.Turn.memory{} _:
      Inr{Inr{Inr{({==}, d)}}}
    case Nt.Turn.none{} _:
      Inr{Inr{Inr{({==}, d)}}}
    case Nt.Turn.trap{} _:
      Inr{Inr{Inr{({==}, d)}}}
    case Nt.Turn.more{} _:
      Inr{Inr{Inr{({==}, d)}}}
    case Nt.Turn.wrong{} _:
      Unit{}

def over(-rel: Res() -> St.Cell -> Data, +due: Bool, t: Nt.Turn, +y: St.Cell, +o: Oc.Outcome, e: {To.Turn.outcome(t, Nil{}) == Some{o} : Maybe<&2, Oc.Outcome>}) -> Same(rel, due, St.Turn.pulse(t, y), Sc.Ends(o)):
  match t y:
    case Nt.Turn.ask{+q, +s} St.Cell{+p, +z}:
      K.none.some(Oc.Outcome, Same(rel, due, St.Turn.pulse(Nt.Turn.ask{q, s}, St.Cell{p, z}), Sc.Ends(o)), o, e)
    case Nt.Turn.halt{+out} +y0:
      %K.some.inj(Oc.Outcome, Oc.Outcome.halt{Nil{}, out}, o, e) : Same(rel, due, St.Turn.pulse(Nt.Turn.halt{out}, y0), Sc.Ends(_))
      Inr{Inl{{==}}}
    case Nt.Turn.memory{} +y0:
      %K.some.inj(Oc.Outcome, Oc.Outcome.out_of_memory{}, o, e) : Same(rel, due, St.Turn.pulse(Nt.Turn.memory{}, y0), Sc.Ends(_))
      Inr{Inl{{==}}}
    case Nt.Turn.none{} +y0:
      %K.some.inj(Oc.Outcome, Oc.Outcome.no_result{}, o, e) : Same(rel, due, St.Turn.pulse(Nt.Turn.none{}, y0), Sc.Ends(_))
      Inr{Inl{{==}}}
    case Nt.Turn.trap{} +y0:
      %K.some.inj(Oc.Outcome, Oc.Outcome.no_result{}, o, e) : Same(rel, due, St.Turn.pulse(Nt.Turn.trap{}, y0), Sc.Ends(_))
      Inr{Inr{Inl{{==}}}}
    case Nt.Turn.more{} +y0:
      K.none.some(Oc.Outcome, Same(rel, due, St.Turn.pulse(Nt.Turn.more{}, y0), Sc.Ends(o)), o, e)
    case Nt.Turn.wrong{} +y0:
      Unit{}

# a host that gives up stands for each step
def quits(-rel: Res() -> St.Cell -> Data, +due: Bool, m: Pulse(), +o: Oc.Outcome, h: G.Quits(due, o)) -> Same(rel, due, m, Sc.Ends(o)):
  match m:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Inr{Inr{h}}
    case Some{H.Pulse.reply{_, _}}:
      h

# Fuel
# ----

# b steps are in the f steps of a role that is due
def Time(due: Bool, +b: Nat, +f: Nat) -> Data:
  match due:
    case True{}:
      L.Le(b, f)
    case False{}:
      Unit

def Seen(+i: Nat, +f: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +s: Sc.Slice(), +due: Bool) -> Data:
  Either<&2, &2, {Sc.Adv(i, f, h, x) == s : Sc.Slice()}, K.P2({Sc.Adv(i, f, h, x) == Sc.Ends(Oc.Outcome.not_done{}) : Sc.Slice()}, {due == False{} : Bool})>

def seen.more(+i: Nat, +f: Nat, +d: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +s: Sc.Slice(), +e: {Sc.Adv(i, Nat.add(f, d), h, x) == s : Sc.Slice()},
  m: {Sc.Adv(i, f, h, x) == Sc.Ends(Oc.Outcome.not_done{}) : Sc.Slice()} | {Sc.Adv(i, Nat.add(f, d), h, x) == Sc.Adv(i, f, h, x) : Sc.Slice()}) -> Seen(i, f, h, x, s, False{}):
  match m:
    case Inl{+a}:
      Inr{(a, {==})}
    case Inr{+a}:
      Inl{Equal.trans(Sc.Slice(), Sc.Adv(i, f, h, x), Sc.Adv(i, Nat.add(f, d), h, x), s, Equal.sym(Sc.Slice(), Sc.Adv(i, Nat.add(f, d), h, x), Sc.Adv(i, f, h, x), a), e)}

def seen.order(+i: Nat, +f: Nat, +u: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +s: Sc.Slice(), go: @+g: Nat -> {Sc.Adv(i, Nat.add(u, g), h, x) == s : Sc.Slice()}, w: Sd.Order(f, u)) -> Seen(i, f, h, x, s, False{}):
  match w:
    case Inl{(+d, +e)}:
      Inl{(%Equal.sym(Nat, f, Nat.add(u, d), e) : {Sc.Adv(i, _, h, x) == s : Sc.Slice()}; go(d))}
    case Inr{(+d, +e)}:
      +e1 = Equal.trans(Nat, u, Nat.add(1n+f, d), Nat.add(f, 1n+d), e, Equal.sym(Nat, Nat.add(f, 1n+d), 1n+Nat.add(f, d), K.add.succ(f, d)))
      seen.more(i, f, 1n+d, h, x, s, (%e1 : {Sc.Adv(i, _, h, x) == s : Sc.Slice()}; %K.add.zero(u) : {Sc.Adv(i, _, h, x) == s : Sc.Slice()}; go(0n)), Sc.more(f, i, 1n+d, h, x))

def seen(due: Bool, +i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +b: Nat, +x: Sv.Spirv.Next, +s: Sc.Slice(), t: Time(due, b, f), c: Sd.Comes(i, words, g, most, b, x, s)) -> Seen(i, f, Lw.Host(words, g, most), x, s, due):
  match due t c:
    case True{} t0 Tuple{+u, Tuple{+hu, go}}:
      Inl{(%K.le.sub(u, f, K.le.trans(u, b, f, hu, t0)) : {Sc.Adv(i, _, Lw.Host(words, g, most), x) == s : Sc.Slice()}; go(Nat.sub(f, u)))}
    case False{} _ Tuple{+u, Tuple{+hu, go}}:
      seen.order(i, f, u, Lw.Host(words, g, most), x, s, go, Sd.order(f, u))

# what the host does, when it comes to s
def by(-rel: Res() -> St.Cell -> Data, +i: Nat, +f: Nat, +h: Sv.Spirv.Host, +x: Sv.Spirv.Next, +s: Sc.Slice(), +due: Bool, +t: Nt.Turn, +y: St.Cell, a: Same(rel, due, St.Turn.pulse(t, y), s), w: Seen(i, f, h, x, s, due)) -> Same(rel, due, St.Turn.pulse(t, y), Sc.Adv(i, f, h, x)):
  match w:
    case Inl{+e}:
      %Equal.sym(Sc.Slice(), Sc.Adv(i, f, h, x), s, e) : Same(rel, due, St.Turn.pulse(t, y), _)
      a
    case Inr{(+e, +d)}:
      %Equal.sym(Sc.Slice(), Sc.Adv(i, f, h, x), Sc.Ends(Oc.Outcome.not_done{}), e) : Same(rel, due, St.Turn.pulse(t, y), _)
      short(rel, due, t, y, d)

# A program and its machine
# -------------------------

# a module, where its functions are, and the host that runs it
type Prog is Data:
  Prog{c: Rp.Source, ds: List<&2, Nat>, top: Nat, ps: Pl.Places, ls: Lb.Labels, turn: U32, alloc: U32, run: U32, ba: Nt.Ins, br: Nt.Ins, words: Nat, g: U32, most: U32}

def Fine(e: Prog) -> Data:
  match e:
    case Prog{+c, _, +top, +ps, +ls, +turn, +alloc, +run, +ba, +br, +words, +g, +most}:
      K.P2({U32.is_lt(most, 65536) == True{} : Bool}, K.P2({N.fits(Nu.n24(), top) == True{} : Bool}, K.P2(Li.Le(5n, top),
        K.P2(Re.Place.at(Re.Nums{ps, ls}, Lk.Fn.turn(), turn), K.P2(Re.Place.at(Re.Nums{ps, ls}, Nt.Fn.rt{Rt.Rt.alloc()}, alloc), K.P2(Re.Place.at(Re.Nums{ps, ls}, Nt.Fn.rt{Rt.Rt.run()}, run),
          K.P2({Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>},
            K.P2({Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>},
              K.P2(L.Le(Lw.Single(), words), R.Yes(U32.is_lt(0, g)))))))))))

def Low(+c: Rp.Source, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +most: U32, +oks: List<&2, Bool>) -> St.Cell:
  St.Cell{Rp.Source.program(~Tune.layout(), c), Nt.State{ws, gs, pg, U32.to_nat(most), oks}}

# the most steps of the model in a turn with the fuel fy, and those of the host for them
def Turns(+c: Rp.Source, +fy: Nat) -> Nat:
  Ss.TurnStepBound(In.FnBound(fy, Ss.Program.funs(c)))

def Cost(+c: Rp.Source, +fy: Nat) -> Nat:
  Lw.Bound(Nat.add(Nu.n48(), Turns(c, fy)), O.Page.never())

# from the start db of a dispatch, the model comes in j steps to the start of a turn in the state of the low language
def Comes(e: Prog, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +bank: Bool, +db: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +j: Nat, +m: Mm.Buffers, +g2: Sr.Grows(), +xs: Md.Bytes(), +qs: Md.Bytes()) -> Data:
  match e:
    case Prog{+c, +ds, +top, +ps, +ls, +turn, _, _, _, _, _, _, +most}:
      K.P2({Sv.Spirv.control(db, 1) == 0 : U32}, K.P2(L.Le(j, Nu.n48()), K.P2(To.Stand(c, ds, top, ps, ls, turn, bank, most, ws, gr, pg, m),
        To.Starts(top, turn, bank, Md.Steps(j, Md.Next(Mm.Buffers.settle(db), Md.Rest{ts, gs, xs, qs}), most), m, g2, xs, qs))))

# x waits for a row, and y is its state in the low language
def Rests(e: Prog, +x: Res(), +y: St.Cell) -> Data:
  match e:
    case Prog{+c, +ds, +top, +ps, +ls, +turn, +alloc, +run, +ba, +br, +words, +g, +most}:
      Sigma<&2, &2, List<&2, Nt.Wd>, ws => Sigma<&2, &2, List<&2, Nt.Wd>, gr => Sigma<&2, &2, Nat, pg => Sigma<&2, &2, List<&2, Bool>, oks => Sigma<&2, &2, Bool, bank => Sigma<&2, &2, Mm.Buffers, db => Sigma<&2, &2, List<&2, Nat>, os => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
        Sigma<&2, &2, Sr.Grows(), gs => Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, m => Sigma<&2, &2, Sr.Grows(), g2 => Sigma<&2, &2, T.Bytes(), q =>
          K.P2({x == Sd.Live(words, g, most, db, os, ts, gs) : Res()}, K.P2({y == Low(c, ws, gr, pg, most, oks) : St.Cell},
            K.P2(Comes(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, ws, gr, pg, bank, db, ts, gs, j, m, g2, Nil{}, [q]), {Mm.Buffers.at(m, 1) == Mm.Buffers.at(Mm.Buffers.settle(db), 1) : Maybe<&2, Mm.Buffer>})))>>>>>>>>>>>>>

def Fits(due: Bool, +fx: Nat, +fy: Nat, +c: Rp.Source) -> Data:
  match due:
    case True{}:
      L.Le(Cost(c, fy), fx)
    case False{}:
      Unit

def Prog.src(e: Prog) -> Rp.Source:
  match e:
    case Prog{c, _, _, _, _, _, _, _, _, _, _, _, _}:
      c

# LEMMA steps relates machines after their first step in this way
def Live(+due: Bool, +fx: Nat, +fy: Nat, +x: Res(), +y: St.Cell) -> Data:
  Sigma<&2, &2, Prog, e => K.P2(Fine(e), K.P2(Fits(due, fx, fy, Prog.src(e)), Rests(e, x, y)))>

# The turn
# --------

def Fuel(due: Bool, +fy: Nat, +f: Nat, +ts: List<&2, Sv.Spirv.Round>) -> Nat:
  match due:
    case True{}:
      fy
    case False{}:
      Lw.Long(f, ts)

def fuel.met(due: Bool, +fx: Nat, +fy: Nat, +f: Nat, +ts: List<&2, Sv.Spirv.Round>, +long: Nat, +most: Nat, +n: Nat, h: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, n)) -> Ro.Due.is_met(Ro.Due{due, fy, long, most}, Fuel(due, fy, f, ts), n):
  match due:
    case True{}:
      K.and.i(Nat.is_le(fy, fy), Nat.is_le(n, long), K.le.refl(fy), K.and.r(Nat.is_le(fx, f), Nat.is_le(n, long), h))
    case False{}:
      Unit{}

# the steps of n turns of the model are in the fuel, when the role is due
def in.time(due: Bool, +c: Rp.Source, +fx: Nat, +fy: Nat, +f: Nat, +long: Nat, +most: Nat, +size: Nat, +ts: List<&2, Sv.Spirv.Round>, +g: U32, +n: Nat, h: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, size), ft: Fits(due, fx, fy, c),
  le: L.Le(n, Nat.add(Nu.n48(), Turns(c, Fuel(due, fy, f, ts))))) -> Time(due, Lw.Bound(n, Lw.Peak(g, ts)), f):
  match due:
    case True{}:
      K.le.trans(Lw.Bound(n, Lw.Peak(g, ts)), Cost(c, fy), f, Ss.lw.bound.mono(O.Page.never(), {==}, n, Nat.add(Nu.n48(), Turns(c, fy)), Lw.Peak(g, ts), le), K.le.trans(Cost(c, fy), fx, f, ft, K.and.l(Nat.is_le(fx, f), Nat.is_le(size, long), h)))
    case False{}:
      Unit{}

def sums(+j: Nat, +k: Nat, +t: Nat, +hj: L.Le(j, Nu.n48()), +hk: L.Le(k, t)) -> L.Le(Nat.add(j, k), Nat.add(Nu.n48(), t)):
  Ss.le.add(j, Nu.n48(), k, t, hj, hk)

# the start of a dispatch with the row bs, and what the model does there
def Here(+words: Nat, +g: U32, +most: U32, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes()) -> Sv.Spirv.Next:
  Sc.Next(words, g, most, db, os, ts, gs, [bs], Nil{})

def Begin(+db: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes()) -> Md.Cfg:
  Md.Next(Mm.Buffers.settle(db), Md.Rest{ts, gs, [bs], Nil{}})

def no.ins.of(+r1: Md.Rest, +s: Md.Rest, +ei: {Md.Rest.ins(r1) == Nil{} : Md.Bytes()}, p: Pa.Past(r1, s)) -> {Md.Rest.ins(s) == Nil{} : Md.Bytes()}:
  (_, (+gone, +eg)) = p
  Sd.none.left(gone, Md.Rest.ins(s), Equal.trans(Md.Bytes(), Nil{}, Md.Rest.ins(r1), List.append(&2, Pa.Bs(), gone, Md.Rest.ins(s)), Equal.sym(Md.Bytes(), Md.Rest.ins(r1), Nil{}, ei), eg))

# a request in a run without inputs
def no.ins(+c: Md.Cfg, +j: Nat, +most: U32, +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +s: Md.Rest, +e: {Md.Steps(j, c, most) == Md.Cfg.on{vs, mb, b, s} : Md.Cfg}, h: To.Quiet(c, Nil{}, Nil{})) -> {Md.Rest.ins(s) == Nil{} : Md.Bytes()}:
  (+vs1, (+m1, (+b1, (+r1, (+ei, (_, +e1)))))) = h
  +p = {(%e : Pa.Grown(r1, _); %Equal.sym(Md.Cfg, c, Md.Cfg.on{vs1, m1, b1, r1}, e1) : Pa.Grown(r1, Md.Steps(j, _, most)); Pa.steps.past(j, r1, Md.Cfg.on{vs1, m1, b1, r1}, most, Pa.self(r1))) : Pa.Past(r1, s)}
  no.ins.of(r1, s, ei, p)
