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
import ../Machine/proofs/host/may.bend as Hm
import ../Machine/proofs/host/sure.bend as Sure
import ../Machine/proofs/host/slice.bend as Sc
import ../Machine/proofs/host/stand.bend as Sd
import ../Machine/proofs/host/loads.bend as Ld
import ../Link/impl.bend as Lk
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/step.bend as Sp
import ../Link/proofs/frames.bend as Fr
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
        K.P2(Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), turn), K.P2(Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.alloc()}, alloc), K.P2(Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, run),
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

# the host against the turn t
def At(rel: Res() -> St.Cell -> Data, +due: Bool, +t: Nt.Turn, +y: St.Cell, +i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes()) -> Data:
  Same(rel, due, St.Turn.pulse(t, y), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)))

# the host of a role gives only what the program asks for
def unasked(+g: U32, +most: U32, h: R.Fits(g, most)) -> {Md.Shared(most) == False{} : Bool}:
  (_, p) = h
  Md.shared.not(most, p)

# The turn goes on
def goes.on(-rel: Res() -> St.Cell -> Data, due: Bool, +fb: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +bank: Bool, +t: Nt.Turn, +y: St.Cell, +i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most),
  +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +et: {t == Nt.Turn.more{} : Nt.Turn},
  h: To.Goes(Ss.TurnContext{fb, Fuel(due, fy, f, ts), c, ds, top, ps, ls, Nil{}, turn, bank, Nil{}, Nil{}, most}, Md.Steps(j, Begin(db, ts, gs, bs), most))) -> At(rel, due, t, y, i, f, words, g, most, db, os, ts, gs, bs):
  match due h:
    case True{} _:
      %Equal.sym(Nt.Turn, t, Nt.Turn.more{}, et) : At(rel, True{}, _, y, i, f, words, g, most, db, os, ts, gs, bs)
      late(rel, True{}, y, Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)), {==})
    case False{} Tuple{+k, Tuple{+vs, Tuple{+mb, Tuple{+b, Tuple{+r, Tuple{+hk, Tuple{+hq, +on}}}}}}}:
      %Equal.sym(Nt.Turn, t, Nt.Turn.more{}, et) : At(rel, False{}, _, y, i, f, words, g, most, db, os, ts, gs, bs)
      %Equal.sym(Sc.Slice(), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)), Sc.Ends(Oc.Outcome.not_done{}),
        Sd.works(i, words, g, most, few, some, Nat.add(j, k), db, os, ts, gs, [bs], vs, mb, b, r, hq,
          Equal.trans(Md.Cfg, Md.Steps(Nat.add(j, k), Begin(db, ts, gs, bs), most), Md.Steps(k, Md.Steps(j, Begin(db, ts, gs, bs), most), most), Md.Cfg.on{vs, mb, b, r}, Sc.steps.add(j, k, Begin(db, ts, gs, bs), most), Hm.free(k, Md.Steps(j, Begin(db, ts, gs, bs), most), most, unasked(g, most, some), Md.Cfg.on{vs, mb, b, r}, {==}, on)),
          f, K.le.trans(Lw.Long(f, ts), k, Nat.add(j, k), hk, K.le.right(j, k)))) : Same(rel, False{}, St.Turn.pulse(Nt.Turn.more{}, y), _)
      Inr{Inl{{==}}}

# The turn ends
def end.steps(+j: Nat, +d: Nat, +k: Nat, +c: Md.Cfg, +most: U32, +o: Oc.Outcome, +ek: {k == 1n+d : Nat}, +e: {Md.Steps(k, Md.Steps(j, c, most), most) == Md.Cfg.end{o} : Md.Cfg}) -> {Md.Steps(1n+Nat.add(j, d), c, most) == Md.Cfg.end{o} : Md.Cfg}:
  %K.add.succ(j, d) : {Md.Steps(_, c, most) == Md.Cfg.end{o} : Md.Cfg}
  Equal.trans(Md.Cfg, Md.Steps(Nat.add(j, 1n+d), c, most), Md.Steps(1n+d, Md.Steps(j, c, most), most), Md.Cfg.end{o}, Sc.steps.add(j, 1n+d, c, most), (%ek : {Md.Steps(_, Md.Steps(j, c, most), most) == Md.Cfg.end{o} : Md.Cfg}; e))

def ends(-rel: Res() -> St.Cell -> Data, +due: Bool, +fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +bank: Bool, +t: Nt.Turn, +y: St.Cell, +i: Nat, +f: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most),
  +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +size: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, size), +ft: Fits(due, fx, fy, c),
  h: To.Ends(Ss.TurnContext{In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), Fuel(due, fy, f, ts), c, ds, top, ps, ls, Nil{}, turn, bank, Nil{}, Nil{}, most}, t, Md.Steps(j, Begin(db, ts, gs, bs), most))) -> At(rel, due, t, y, i, f, words, g, most, db, os, ts, gs, bs):
  (+k, (+o, (+eo, (+hk, ((+d, (+vs, (+mb, (+b, (+r, (+ek, (+hq, +on))))))), +e))))) = h
  by(rel, i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs), Sc.Ends(o), due, t, y, over(rel, due, t, y, o, eo),
    seen(due, i, f, words, g, most, Lw.Bound(1n+Nat.add(j, d), Lw.Peak(g, ts)), Here(words, g, most, db, os, ts, gs, bs), Sc.Ends(o),
      in.time(due, c, fx, fy, f, long, mo, size, ts, g, 1n+Nat.add(j, d), met, ft, (%K.add.succ(j, d) : L.Le(_, Nat.add(Nu.n48(), Turns(c, Fuel(due, fy, f, ts)))); %ek : L.Le(Nat.add(j, _), Nat.add(Nu.n48(), Turns(c, Fuel(due, fy, f, ts)))); sums(j, k, Turns(c, Fuel(due, fy, f, ts)), hj, hk))),
      Sd.stops(i, words, g, most, few, some, Nat.add(j, d), db, os, ts, gs, [bs], vs, mb, b, r, hq,
        Equal.trans(Md.Cfg, Md.Steps(Nat.add(j, d), Begin(db, ts, gs, bs), most), Md.Steps(d, Md.Steps(j, Begin(db, ts, gs, bs), most), most), Md.Cfg.on{vs, mb, b, r}, Sc.steps.add(j, d, Begin(db, ts, gs, bs), most), Hm.free(d, Md.Steps(j, Begin(db, ts, gs, bs), most), most, unasked(g, most, some), Md.Cfg.on{vs, mb, b, r}, {==}, on)),
        o, end.steps(j, d, k, Begin(db, ts, gs, bs), most, o, ek, Hm.free(k, Md.Steps(j, Begin(db, ts, gs, bs), most), most, unasked(g, most, some), Md.Cfg.end{o}, {==}, e)))))

# The turn asks
# -------------

# the request [q] of the program, r steps before the next turn
def asks.end(+j2: Nat, +r: Nat, +k2: Nat, +c1: Md.Cfg, +n: Md.Cfg, +most: U32, +ek: {k2 == Nat.add(1n+j2, r) : Nat}, +en: {Md.Steps(1n+j2, c1, most) == n : Md.Cfg}) -> {Md.Steps(k2, c1, most) == Md.Steps(r, n, most) : Md.Cfg}:
  %Equal.sym(Nat, k2, Nat.add(1n+j2, r), ek) : {Md.Steps(_, c1, most) == Md.Steps(r, n, most) : Md.Cfg}
  %en : {Md.Steps(Nat.add(1n+j2, r), c1, most) == Md.Steps(r, _, most) : Md.Cfg}
  Sc.steps.add(1n+j2, r, c1, most)

def starts.quiet(+top: Nat, +turn: U32, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +g3: Sr.Grows(), +xs: Md.Bytes(), +qs: Md.Bytes(), h: To.Starts(top, turn, bank, c, m, g3, xs, qs)) -> To.Quiet(c, xs, qs):
  To.quiet.of(c, c, m, U32.add(turn, 1), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), 4294967295, g3, xs, qs, {==}, h)

def quiet.sound(+c: Md.Cfg, +xs: Md.Bytes(), +qs: Md.Bytes(), h: To.Quiet(c, xs, qs)) -> Hm.Sound(c):
  (+v1, (+m1, (+b1, (+r1, (_, (_, +e)))))) = h
  %Equal.sym(Md.Cfg, c, Md.Cfg.on{v1, m1, b1, r1}, e) : Hm.Sound(_)
  {==}

def asks.view(+r: Nat, +ms: Mm.Buffers, +t2: List<&2, Sv.Spirv.Round>, +g3: Sr.Grows(), +q: T.Bytes(), +most: U32, h: To.Quiet(Md.Steps(r, Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), most), Nil{}, [q])) -> Sd.View(ms, t2, g3, Nil{}, [q]):
  (+v1, (+m1, (+b1, (+r1, (_, (_, +e)))))) = h
  Sd.view(r, ms, t2, g3, Nil{}, [q], most, Md.Cfg.on{v1, m1, b1, r1}, {==}, e)

def asks.where(+j: Nat, +k1: Nat, +j2: Nat, +c: Md.Cfg, +d: Md.Cfg, +most: U32, +on: {Md.Steps(j2, Md.Steps(k1, Md.Steps(j, c, most), most), most) == d : Md.Cfg}) -> {Md.Steps(Nat.add(Nat.add(j, k1), j2), c, most) == d : Md.Cfg}:
  Equal.trans(Md.Cfg, Md.Steps(Nat.add(Nat.add(j, k1), j2), c, most), Md.Steps(j2, Md.Steps(Nat.add(j, k1), c, most), most), d, Sc.steps.add(Nat.add(j, k1), j2, c, most),
    (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(j, k1), c, most), Md.Steps(k1, Md.Steps(j, c, most), most), Sc.steps.add(j, k1, c, most)) : {Md.Steps(j2, _, most) == d : Md.Cfg}; on))

def asks.few(+j: Nat, +k1: Nat, +j2: Nat, +r: Nat, +k2: Nat, +t: Nat, +ek: {k2 == Nat.add(1n+j2, r) : Nat}, +hj: L.Le(j, Nu.n48()), +hb: L.Le(Nat.add(k1, k2), t)) -> L.Le(Nat.add(Nat.add(Nat.add(j, k1), j2), 1n), Nat.add(Nu.n48(), t)):
  +h = {(%ek : L.Le(Nat.add(k1, _), t); hb) : L.Le(Nat.add(k1, 1n+Nat.add(j2, r)), t)}
  Li.le([j, k1, j2, r, t], [Li.Two{Li.E.v{0n}, Li.E.k{Nu.n48()}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.v{4n}}],
    Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.k{1n}}, Li.E.a{Li.E.k{Nu.n48()}, Li.E.v{4n}}, (hj, (h, Unit{})), {==})

def asks.late(+j2: Nat, +r: Nat, +k2: Nat, +ek: {k2 == Nat.add(1n+j2, r) : Nat}, +h: L.Le(k2, 15n)) -> L.Le(r, Nu.n48()):
  K.le.trans(r, k2, Nu.n48(), (%Equal.sym(Nat, k2, Nat.add(1n+j2, r), ek) : L.Le(r, _); K.le.right(1n+j2, r)), K.le.trans(k2, 15n, Nu.n48(), h, {==}))

# the next dispatch of the host is that of the model
def asks.rests(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +bank: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +m3: Mm.Buffers, +g3: Sr.Grows(), +q: T.Bytes(), +r: Nat, +ms: Mm.Buffers, +t2: List<&2, Sv.Spirv.Round>,
  +sd: To.Stand(c, ds, top, ps, ls, turn, bank, most, ws, gr, pg, m3), +sts: To.Starts(top, turn, bank, Md.Steps(r, Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), most), m3, g3, Nil{}, [q]), +hr: L.Le(r, Nu.n48()), +hm: {Mm.Buffers.at(m3, 1) == Mm.Buffers.at(ms, 1) : Maybe<&2, Mm.Buffer>},
  +us: List<&2, U32>, +dd: Mm.Buffers, +b: Nat, +rr: Md.Rest, +ev: {Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}) == Md.Cfg.on{us, dd, b, rr} : Md.Cfg},
  +d2: Mm.Buffers, +o2: List<&2, Nat>, +t3: List<&2, Sv.Spirv.Round>, +g4: Sr.Grows(), +one: {Sv.Spirv.control(d2, 1) == 0 : U32}, +ew: {Md.Next(Mm.Buffers.settle(d2), Md.Rest{t3, g4, Nil{}, [q]}) == Md.Cfg.on{us, dd, b, rr} : Md.Cfg}) ->
  Live(due, fx, fy, Sd.Live(words, g, most, d2, o2, t3, g4), Low(c, ws, gr, pg, most, Nil{})):
  +same = Equal.trans(Md.Cfg, Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), Md.Cfg.on{us, dd, b, rr}, Md.Next(Mm.Buffers.settle(d2), Md.Rest{t3, g4, Nil{}, [q]}), ev, Equal.sym(Md.Cfg, Md.Next(Mm.Buffers.settle(d2), Md.Rest{t3, g4, Nil{}, [q]}), Md.Cfg.on{us, dd, b, rr}, ew))
  (Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, (fine, (ft,
    (ws, (gr, (pg, (Nil{}, (bank, (d2, (o2, (t3, (g4, (r, (m3, (g3, (q, ({==}, ({==},
      ((one, (hr, (sd, (%same : To.Starts(top, turn, bank, Md.Steps(r, _, most), m3, g3, Nil{}, [q]); sts)))),
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 1), Mm.Buffers.at(ms, 1), Mm.Buffers.at(Mm.Buffers.settle(d2), 1), hm,
          Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ms, 1), Mm.Buffers.at(dd, 1), Mm.Buffers.at(Mm.Buffers.settle(d2), 1),
            Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(dd, 1), Mm.Buffers.at(ms, 1), Ld.next.cells(ms, t2, g3, Nil{}, [q], us, dd, b, rr, ev)), Ld.next.cells(Mm.Buffers.settle(d2), t3, g4, Nil{}, [q], us, dd, b, rr, ew))))))))))))))))))))))

def asks.replies(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +bank: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +m3: Mm.Buffers, +g3: Sr.Grows(), +q: T.Bytes(), +r: Nat, +ms: Mm.Buffers, +t2: List<&2, Sv.Spirv.Round>,
  +sd: To.Stand(c, ds, top, ps, ls, turn, bank, most, ws, gr, pg, m3), +sts: To.Starts(top, turn, bank, Md.Steps(r, Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), most), m3, g3, Nil{}, [q]), +hr: L.Le(r, Nu.n48()), +hm: {Mm.Buffers.at(m3, 1) == Mm.Buffers.at(ms, 1) : Maybe<&2, Mm.Buffer>},
  +us: List<&2, U32>, +dd: Mm.Buffers, +b: Nat, +rr: Md.Rest, +ev: {Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}) == Md.Cfg.on{us, dd, b, rr} : Md.Cfg}, +t: Nt.Turn, +et: {t == Nt.Turn.ask{q, Nt.State{ws, gr, pg, U32.to_nat(most), Nil{}}} : Nt.Turn}, +z: Nt.State,
  +i: Nat, +f: Nat, +x: Sv.Spirv.Next, +bound: Nat, +time: Time(due, bound, f), h: Sd.Waits(i, words, g, most, bound, 1n, x, q, Md.Cfg.on{us, dd, b, rr})) ->
  Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}), Sc.Adv(i, f, Lw.Host(words, g, most), x)):
  (+d2, (+o2, (+t3, (+g4, (+jj, ((+one, (+hjj, +ew)), co)))))) = h
  +x2 = Sd.Live(words, g, most, d2, o2, t3, g4)
  +y : St.Cell = St.Cell{Rp.Source.program(~Tune.layout(), c), z}
  +ew0 = {(%K.le.zero(jj, hjj) : {Md.Steps(_, Md.Next(Mm.Buffers.settle(d2), Md.Rest{t3, g4, Nil{}, [q]}), most) == Md.Cfg.on{us, dd, b, rr} : Md.Cfg}; ew) : {Md.Next(Mm.Buffers.settle(d2), Md.Rest{t3, g4, Nil{}, [q]}) == Md.Cfg.on{us, dd, b, rr} : Md.Cfg}}
  by(a => v => Live(due, fx, fy, a, v), i, f, Lw.Host(words, g, most), x, Some{H.Pulse.reply{x2, q}}, due, t, y,
    (%Equal.sym(Nt.Turn, t, Nt.Turn.ask{q, Nt.State{ws, gr, pg, U32.to_nat(most), Nil{}}}, et) : Same(a => v => Live(due, fx, fy, a, v), due, St.Turn.pulse(_, y), Some{H.Pulse.reply{x2, q}});
      ({==}, asks.rests(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, due, fine, ft, bank, ws, gr, pg, m3, g3, q, r, ms, t2, sd, sts, hr, hm, us, dd, b, rr, ev, d2, o2, t3, g4, one, ew0))),
    seen(due, i, f, words, g, most, bound, x, Some{H.Pulse.reply{x2, q}}, time, co))
def asks.viewed(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +size: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, size),
  +nb: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +m3: Mm.Buffers, +g3: Sr.Grows(), +q: T.Bytes(), +r: Nat, +ms: Mm.Buffers, +t2: List<&2, Sv.Spirv.Round>,
  +sd: To.Stand(c, ds, top, ps, ls, turn, nb, most, ws, gr, pg, m3), +sts: To.Starts(top, turn, nb, Md.Steps(r, Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), most), m3, g3, Nil{}, [q]), +hr: L.Le(r, Nu.n48()), +hm: {Mm.Buffers.at(m3, 1) == Mm.Buffers.at(ms, 1) : Maybe<&2, Mm.Buffer>},
  +t: Nt.Turn, +et: {t == Nt.Turn.ask{q, Nt.State{ws, gr, pg, U32.to_nat(most), Nil{}}} : Nt.Turn}, +z: Nt.State, +a: Nat, +le: L.Le(Nat.add(a, 1n), Nat.add(Nu.n48(), Turns(c, Fuel(due, fy, f, ts)))),
  +vs: List<&2, U32>, +mb: Mm.Buffers, +b: Nat, +s: Md.Rest, +ei: {Md.Rest.ins(s) == Nil{} : Md.Bytes()}, +er: {Md.Rest.reqs(s) == Nil{} : Md.Bytes()}, +ea: {Md.Steps(a, Begin(db, ts, gs, bs), most) == Md.Cfg.on{vs, mb, b, s} : Md.Cfg},
  +en: {Md.Steps(1n, Md.Cfg.on{vs, mb, b, s}, most) == Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}) : Md.Cfg}, v: Sd.View(ms, t2, g3, Nil{}, [q])) ->
  Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs))):
  (_, (+us, (+dd, +ev))) = v
  +n : Nat = 1n+Sv.Spirv.turn(t2)
  +rr : Md.Rest = Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, t2), g3, Nil{}, [q]}
  asks.replies(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, due, fine, ft, nb, ws, gr, pg, m3, g3, q, r, ms, t2, sd, sts, hr, hm, us, dd, n, rr, ev, t, et, z, i, f, Here(words, g, most, db, os, ts, gs, bs), Lw.Bound(Nat.add(a, 1n), Lw.Peak(g, ts)),
    in.time(due, c, fx, fy, f, long, mo, size, ts, g, Nat.add(a, 1n), met, ft, le),
    Sd.asks(i, words, g, most, few, some, a, 1n, db, os, ts, gs, [bs], vs, mb, b, s, ei, er, ea, us, dd, n, rr, q, {==},
      Equal.trans(Md.Cfg, Md.Steps(1n, Md.Cfg.on{vs, mb, b, s}, most), Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]}), Md.Cfg.on{us, dd, n, rr}, en, ev)))

def asks(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +size: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, size),
  +bank: Bool, +t: Nt.Turn, +z: Nt.State, h: To.Asks(Ss.TurnContext{In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), Fuel(due, fy, f, ts), c, ds, top, ps, ls, Nil{}, turn, bank, Nil{}, Nil{}, most}, t, Md.Steps(j, Begin(db, ts, gs, bs), most))) ->
  Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs))):
  (+q, (+ws, (+gr, (+pg, (+m3, (+g3, (+k1, (+k2, (+et, ((+hb, +h15), (+qu0, (+sd, (+st1, (+j2, (+r, (+ms, (+t2, (+vs, (+mb, (+b, (+s, (+ek, (+hq, (+on0, (+en0, +hm))))))))))))))))))))))))) = h
  +nb = Bool.not(bank)
  +c0 = Md.Steps(j, Begin(db, ts, gs, bs), most)
  +c1 = Md.Steps(k1, c0, most)
  +n = Md.Next(ms, Md.Rest{t2, g3, Nil{}, [q]})
  +e1 = Hm.same(k1, c0, most, unasked(g, most, some), quiet.sound(Sure.Steps(k1, c0, most), Nil{}, Nil{}, qu0))
  +qu = {(%e1 : To.Quiet(_, Nil{}, Nil{}); qu0) : To.Quiet(c1, Nil{}, Nil{})}
  +st2 = {(%e1 : To.Starts(top, turn, nb, Sure.Steps(k2, _, most), m3, g3, Nil{}, [q]); st1) : To.Starts(top, turn, nb, Sure.Steps(k2, c1, most), m3, g3, Nil{}, [q])}
  +fine2 = quiet.sound(Sure.Steps(k2, c1, most), Nil{}, [q], starts.quiet(top, turn, nb, Sure.Steps(k2, c1, most), m3, g3, Nil{}, [q], st2))
  +st0 = {(%Hm.same(k2, c1, most, unasked(g, most, some), fine2) : To.Starts(top, turn, nb, _, m3, g3, Nil{}, [q]); st2) : To.Starts(top, turn, nb, Md.Steps(k2, c1, most), m3, g3, Nil{}, [q])}
  +on = Hm.free(j2, c1, most, unasked(g, most, some), Md.Cfg.on{vs, mb, b, s}, {==}, (%e1 : {Sure.Steps(j2, _, most) == Md.Cfg.on{vs, mb, b, s} : Md.Cfg}; on0))
  +en1 = {(%e1 : {Sure.Steps(1n+j2, _, most) == n : Md.Cfg}; en0) : {Sure.Steps(1n+j2, c1, most) == n : Md.Cfg}}
  +en = Hm.free(1n+j2, c1, most, unasked(g, most, some), n, (%en1 : Hm.Sound(_); Hm.sound.part(1n+j2, r, c1, most, (%ek : Hm.Sound(Sure.Steps(_, c1, most)); fine2))), en1)
  +e2 = asks.end(j2, r, k2, c1, n, most, ek, en)
  +sts = {(%e2 : To.Starts(top, turn, nb, _, m3, g3, Nil{}, [q]); st0) : To.Starts(top, turn, nb, Md.Steps(r, n, most), m3, g3, Nil{}, [q])}
  asks.viewed(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, few, some, due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, size, met, nb, ws, gr, pg, m3, g3, q, r, ms, t2, sd, sts, asks.late(j2, r, k2, ek, h15), hm, t, et, z,
    Nat.add(Nat.add(j, k1), j2), asks.few(j, k1, j2, r, k2, Turns(c, Fuel(due, fy, f, ts)), ek, hj, hb), vs, mb, b, s, no.ins(c1, j2, most, vs, mb, b, s, on, qu), hq,
    asks.where(j, k1, j2, Begin(db, ts, gs, bs), Md.Cfg.on{vs, mb, b, s}, most, on),
    (%on : {Md.Steps(1n, _, most) == n : Md.Cfg}; Equal.trans(Md.Cfg, Md.Steps(1n, Md.Steps(j2, c1, most), most), Md.Steps(Nat.add(j2, 1n), c1, most), n, Equal.sym(Md.Cfg, Md.Steps(Nat.add(j2, 1n), c1, most), Md.Steps(1n, Md.Steps(j2, c1, most), most), Sc.steps.add(j2, 1n, c1, most)),
      (%K.add.comm(1n, j2) : {Md.Steps(_, c1, most) == n : Md.Cfg}; en))),
    asks.view(r, ms, t2, g3, q, most, starts.quiet(top, turn, nb, Md.Steps(r, n, most), m3, g3, Nil{}, [q], sts)))

# The step
# --------

def does(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +size: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, size),
  +bank: Bool, +t: Nt.Turn, +z: Nt.State, h: To.Does(Ss.TurnContext{In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), Fuel(due, fy, f, ts), c, ds, top, ps, ls, Nil{}, turn, bank, Nil{}, Nil{}, most}, t, Md.Steps(j, Begin(db, ts, gs, bs), most))) ->
  Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs))):
  match h:
    case Inl{+e}:
      %Equal.sym(Nt.Turn, t, Nt.Turn.wrong{}, e) : Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(_, St.Cell{Rp.Source.program(~Tune.layout(), c), z}), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)))
      Unit{}
    case Inr{Inl{Tuple{+e, go}}}:
      goes.on(a => y => Live(due, fx, fy, a, y), due, In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), fy, c, ds, top, ps, ls, turn, bank, t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}, i, f, words, g, most, few, some, db, os, ts, gs, bs, j, e, go)
    case Inr{Inr{Inl{e}}}:
      ends(a => y => Live(due, fx, fy, a, y), due, fx, fy, c, ds, top, ps, ls, turn, bank, t, St.Cell{Rp.Source.program(~Tune.layout(), c), z}, i, f, words, g, most, few, some, db, os, ts, gs, bs, j, hj, long, mo, size, met, ft, e)
    case Inr{Inr{Inr{a}}}:
      asks(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, few, some, due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, size, met, bank, t, z, a)

def Met(due: Bool, +fx: Nat, +f: Nat, +long: Nat, +n: Nat) -> Data:
  match due:
    case True{}:
      {Nat.is_le(fx, f) && Nat.is_le(n, long) == True{} : Bool}
    case False{}:
      Unit

def met.data(due: Bool, +fx: Nat, +f: Nat, +long: Nat, +mo: Nat, +n: Nat, h: Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, n)) -> Met(due, fx, f, long, n):
  match due:
    case True{}:
      h
    case False{}:
      Unit{}

def met.back(due: Bool, +fx: Nat, +f: Nat, +long: Nat, +mo: Nat, +n: Nat, h: Met(due, fx, f, long, n)) -> Ro.Due.is_met(Ro.Due{due, fx, long, mo}, f, n):
  match due:
    case True{}:
      h
    case False{}:
      Unit{}

# what a step of the host owes when it does mx
def Owes(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +mo: Nat, +bs: T.Bytes(), +y: St.Cell, +mx: Sc.Slice()) -> Type:
  Gs.Step(Res(), St.Cell, a => y => Live(due, fx, fy, a, y), due, fy, long, mo, Ro.size(bs), k => g => Pg.drive(Gs.Slot(k), False{}, g, y, bs), mx)

def owes.of(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most), +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +met: Met(due, fx, f, long, Ro.size(bs)),
  +bank: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +ok0: List<&2, Bool>, h: To.Out(Ss.TurnContext{In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), Fuel(due, fy, f, ts), c, ds, top, ps, ls, Nil{}, turn, bank, Nil{}, Nil{}, most}, bs, ws, gr, pg, Md.Steps(j, Begin(db, ts, gs, bs), most))) ->
  Owes(due, fx, fy, long, mo, bs, Low(c, ws, gr, pg, most, ok0), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs))):
  (+oks, d) = h
  (Pg.slot(oks), (Fuel(due, fy, f, ts), (fuel.met(due, fx, fy, f, ts, long, mo, Ro.size(bs), met.back(due, fx, f, long, mo, Ro.size(bs), met)),
    %Equal.sym(List<&2, Bool>, Pg.Answers(Pg.slot(oks)), oks, Pg.named(oks)) : Same(a => y => Live(due, fx, fy, a, y), due, St.Turn.pulse(Nt.Program.turn(Fuel(due, fy, f, ts), Rp.Source.program(~Tune.layout(), c), bs, Nt.State{ws, gr, pg, U32.to_nat(most), _}), St.Cell{Rp.Source.program(~Tune.layout(), c), Nt.State{ws, gr, pg, U32.to_nat(most), _}}), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)));
    does(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, few, some, due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, Ro.size(bs), met.back(due, fx, f, long, mo, Ro.size(bs), met), bank,
      Nt.Program.turn(Fuel(due, fy, f, ts), Rp.Source.program(~Tune.layout(), c), bs, Nt.State{ws, gr, pg, U32.to_nat(most), oks}), Nt.State{ws, gr, pg, U32.to_nat(most), oks}, d))))

def begun.at(+fx: Nat, +fy: Nat, +c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +turn: U32, +alloc: U32, +run: U32, +ba: Nt.Ins, +br: Nt.Ins, +words: Nat, +g: U32, +most: U32, +lt: {U32.is_lt(most, 65536) == True{} : Bool}, +t24: {N.fits(Nu.n24(), top) == True{} : Bool}, +t5: Li.Le(5n, top), +p1: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Lk.Fn.turn(), turn), +p2: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.alloc()}, alloc), +p3: Re.Place.at(Re.Nums{ps, ls, Nil{}}, Nt.Fn.rt{Rt.Rt.run()}, run),
  +f1: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, ba}} : Maybe<&2, Nt.Fun>}, +f2: {Nt.Fun.find(Ss.Program.funs(c), Nt.Fn.rt{Rt.Rt.run()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.run()}, 2n, br}} : Maybe<&2, Nt.Fun>}, +few: L.Le(Lw.Single(), words), +some: R.Fits(g, most),
  +due: Bool, +fine: Fine(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}), +ft: Fits(due, fx, fy, c), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +met: Met(due, fx, f, long, Ro.size(bs)),
  +bank: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +ok0: List<&2, Bool>, +m: Mm.Buffers, +g2: Sr.Grows(), co: Comes(Prog{c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most}, ws, gr, pg, bank, db, ts, gs, j, m, g2, [bs], Nil{})) ->
  Owes(due, fx, fy, long, mo, bs, Low(c, ws, gr, pg, most, ok0), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs))):
  (_, (_, ((+env, (bl, +si)), at))) = co
  owes.of(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, few, some, due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, met, bank, ws, gr, pg, ok0,
    To.run.turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), bs)), In.FnBound(Fuel(due, fy, f, ts), Ss.Program.funs(c)), Fuel(due, fy, f, ts), c, La.exec.pair(c, Fuel(due, fy, f, ts)), ds, top, ps, ls, turn, alloc, run, ba, br, ws, gr, pg, bank, bs, Nil{}, Md.Steps(j, Begin(db, ts, gs, bs), most), m, g2, Nil{}, most,
      lt, t24, t5, p1, p2, p3, f1, f2, env, bl, {==}, si, at))

def Begun(e: Prog, +fx: Nat, +fy: Nat, +due: Bool, +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +long: Nat, +mo: Nat, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +ok0: List<&2, Bool>) -> Type:
  match e:
    case Prog{+c, _, _, _, _, _, _, _, _, _, +words, +g, +most}:
      Owes(due, fx, fy, long, mo, bs, Low(c, ws, gr, pg, most, ok0), Sc.Adv(i, f, Lw.Host(words, g, most), Here(words, g, most, db, os, ts, gs, bs)))

# LEMMA
def begun(e: Prog, +fx: Nat, +fy: Nat, +due: Bool, +fine: Fine(e), +ft: Fits(due, fx, fy, Prog.src(e)), +i: Nat, +f: Nat, +db: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +bs: T.Bytes(), +j: Nat, +hj: L.Le(j, Nu.n48()), +long: Nat, +mo: Nat, +met: Met(due, fx, f, long, Ro.size(bs)),
  +bank: Bool, +ws: List<&2, Nt.Wd>, +gr: List<&2, Nt.Wd>, +pg: Nat, +ok0: List<&2, Bool>, +m: Mm.Buffers, +g2: Sr.Grows(), +co: Comes(e, ws, gr, pg, bank, db, ts, gs, j, m, g2, [bs], Nil{})) -> Begun(e, fx, fy, due, i, f, db, os, ts, gs, bs, long, mo, ws, gr, pg, ok0):
  match e:
    case Prog{+c, +ds, +top, +ps, +ls, +turn, +alloc, +run, +ba, +br, +words, +g, +most}:
      (+lt, (+t24, (+t5, (+p1, (+p2, (+p3, (+f1, (+f2, (+few, +some))))))))) = fine
      begun.at(fx, fy, c, ds, top, ps, ls, turn, alloc, run, ba, br, words, g, most, lt, t24, t5, p1, p2, p3, f1, f2, few, (some, lt), due, fine, ft, i, f, db, os, ts, gs, bs, j, hj, long, mo, met, bank, ws, gr, pg, ok0, m, g2, co)
