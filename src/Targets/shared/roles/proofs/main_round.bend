# One call of a main, up to the next one
# ======================================
#
# A main runs at the call of n0 on the rows rs, with the heap h0 where the code of the call starts (Does of main_calls.bend). FACT turned: then the step ends, or
# the main goes on (Main.next of steps.bend), or it comes to an offer (Main.offers), or it is at the same place at a call that is nearer to a block. What is
# asked of the program is in Known. The offer is a premise (Offer.from): main_offers.bend has it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L2
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ./any/sim_round.bend as Rd9
import ./any/sim_spec.bend as Ss9
import ./any/since.bend as Si
import ./any/site.bend as Kx
import ./closed.bend as Cl
import ./cut_hook.bend as Ck
import ./cut_names.bend as Cn
import ./joined_call.bend as J
import ../../../../Compiler/Select/proofs/join_turn.bend as Jt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ./main_calls.bend as Mc
import ./main_end_spec.bend as Me
import ./main_next_call.bend as Nc
import ./main_passes.bend as Ps
import ./main_walk.bend as Mw
import ./more_run.bend as M
import ./next_later.bend as Nl
import ./role_call.bend as Rc
import ./rows_wrong.bend as Rw
import ./since_here.bend as Sc
import ./site_homes.bend as Hs
import ./source_call.bend as So
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./value_joined.bend as Vj
import ./value_main.bend as Vm

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The end of a stretch, with an offer or without
# ----------------------------------------------

def Out(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Either<Sp.Main.next(names, r, run, t, a, b, n, e), Sp.Main.offers(names, r, run, t, a, b, n, e)>

def offers.later(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: Sp.Main.offers(names, r, run, t, a, b, n, e)) -> Sp.Main.offers(names, r, run, t, a, c, Nat.add(k, n), e):
  (+p, (+d, (+f, (+rs, (+path, (+j, (+o, (+ls, (+h, (+m, (+i, (x, (l, (+u, more)))))))))))))) = h
  (p, (d, (f, (rs, (path, (j, (o, (ls, (h, (m, (i, (x, (l, (Nl.fuel(b, c, k, n, m, up, u), more))))))))))))))

# k steps go before it
def later(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +c: Nat, +k: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(k, b), c), h: Out(names, r, run, t, a, b, n, e)) -> Out(names, r, run, t, a, c, Nat.add(k, n), e):
  match h:
    case Inl{x}:
      Inl{Nl.later(names, r, run, t, a, b, c, k, n, e, up, x)}
    case Inr{x}:
      Inr{offers.later(names, r, run, t, a, b, c, k, n, e, up, x)}

# at most w steps go before it: m of n are left
def after(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +w: Nat, +b: Nat, +c: Nat, +n: Nat, +m: Nat, +e: Nt.Res, +up: Gc.Le(Nat.add(w, b), c), l: Ck.Left(w, n, m), h: Out(names, r, run, t, a, b, m, e)) -> Out(names, r, run, t, a, c, n, e):
  (+l1, +l2) = l
  +k = Nat.sub(n, m)
  +en = {K.le.sub(m, n, l1) : {Nat.add(m, k) == n : Nat}}
  +kw = {L2.lin([m, k, w], L2.V{1n}, L2.V{2n}, [L2.F{L2.P{L2.V{0n}, L2.V{1n}}, L2.P{L2.V{2n}, L2.V{0n}}}], ((%Equal.sym(Nat, Nat.add(m, k), n, en) : Gc.Le(_, Nat.add(w, m)); l2), Unit{}), {==}) : Gc.Le(k, w)}
  %en : Out(names, r, run, t, a, c, _, e)
  %K.add.comm(k, m) : Out(names, r, run, t, a, c, _, e)
  later(names, r, run, t, a, b, c, k, m, e, L2.lin([k, w, b, c], L2.P{L2.V{0n}, L2.V{2n}}, L2.V{3n}, [L2.F{L2.V{0n}, L2.V{1n}}, L2.F{L2.P{L2.V{1n}, L2.V{2n}}, L2.V{3n}}], (kw, (up, Unit{})), {==}), h)

def fuel.left(+n: Nat, +m: Nat, f: Sp.Fuel(1n, n, m)) -> Ck.Left(1n, n, m):
  (+lt, +le) = f
  (K.lt.weak(m, n, lt), le)

# What is asked of the program
# ----------------------------

# own: the blocks of the main without the stubs
def Known(~limits: Cfg.Limits, +x: Ss.Fix, +b: Nat, +s: Sl.Slots, +q: Fs.Prog, +own: M.Bs()) -> Data:
  K.P2(Sc.Fits(Si.Count(x), s), K.P2(Je.Ok(q), K.P2(Rc.Has(Js.New(~limits, q), Ss.Fix.bs(x)), K.P2(Rw.Has.join(Ss.Fix.bs(x), b),
    K.P2({Fl.Block.find(Fs.Prog.blocks(q), Cu.Hook.fn()) == None{} : Maybe<&2, Fl.Block>}, Rc.Has(Js.New(~limits, q), own))))))

# no home of the program is the one of the hook
def flip(g: Nt.Home, e: {Nt.Home.is_eq(g, Cu.Home.hook()) == False{} : Bool}) -> T(Bool.not(Nt.Home.is_eq(Cu.Home.hook(), g))):
  match g:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, Nil{}}:
      K.ft(T(Bool.not(Nt.Home.is_eq(Cu.Home.hook(), Nt.Home.def{Nt.Side.value{}, Nil{}}))), e)
    case Nt.Home.def{Nt.Side.value{}, Con{_, _}}:
      {==}

def homes.apart(ps: List<&2, Fs.Part>, +n: T(Fs.Parts.are_named(ps)), a: Cn.All.apart(ps, Cu.Home.hook())) -> T(Fd.Apart(Fs.Parts.blocks(ps), Cu.Home.hook())):
  match ps a:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest} Tuple{a1, a2}:
      +x1 = Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{})) && Bool.not(Fs.Parts.has(rest, g))
      +x3 = Fs.Blocks.are_of(bs, g, 0n)
      +x4 = Fs.Parts.are_named(rest)
      Fd.apart.app(bs, Fs.Parts.blocks(rest), Cu.Home.hook(), Fd.apart.of(bs, g, 0n, K.and.r(x1, x3, K.and.l(x1 && x3, x4, n)), Cu.Home.hook(), flip(g, a1)), homes.apart(rest, K.and.r(x1 && x3, x4, n), a2))

def hook.apart(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +ap: T(Cu.Parts.are_apart(ps))) -> T(Fd.Apart(Fs.Prog.blocks(Fs.Prog{st, ps}), Cu.Home.hook())):
  Fd.apart.app(st, Fs.Parts.blocks(ps), Cu.Home.hook(), Fd.apart.of(st, Nt.Home.rt{}, Fs.Prog.start(), Jb.ok.start(st, ps, Js.Raw(Fs.Prog{st, ps}), ok), Cu.Home.hook(), {==}),
    homes.apart(ps, Jb.ok.parts(st, ps, Js.Raw(Fs.Prog{st, ps}), ok), Cn.all.apart(ps, Cu.Home.hook(), Cn.not.is(Fs.Parts.has(ps, Cu.Home.hook()), K.and.r(Bool.not(Fs.Parts.has(ps, Cu.Home.cuts())), Bool.not(Fs.Parts.has(ps, Cu.Home.hook())), ap)))))

def hook.none(+st: M.Bs(), +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +ap: T(Cu.Parts.are_apart(ps))) -> {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Cu.Hook.fn()) == None{} : Maybe<&2, Fl.Block>}:
  Fd.find.none(Fs.Prog.blocks(Fs.Prog{st, ps}), Cu.Home.hook(), 0n, hook.apart(st, ps, ok, ap))

# A function that the program does not have
# -----------------------------------------

def none.step(w: Fl.Way, +bs: M.Bs(), +f: Nt.Fn, +vs: Fl.Val, +fs: M.Fs(), +e: {Fl.Block.find(bs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs}) == Fl.Step.wrong{} : Fl.Step}:
  match w:
    case Fl.Way.run{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.run{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case Fl.Way.exp{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.exp{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case Fl.Way.frame{}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.frame{}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}
    case Fl.Way.fun{+z}:
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), None{}, e) : {Ss.Block.step(Fl.Way.fun{z}, _, vs, fs) == Fl.Step.wrong{} : Fl.Step}
      {==}

def now.wrong(+bs: M.Bs(), +s: Fl.Step, e: {s == Fl.Step.wrong{} : Fl.Step}) -> Vj.Wrong(bs, s):
  (0n, (%Jt.zero.run(bs, s) : {_ == Fl.Step.wrong{} : Fl.Step}; e))

def own.none(~limits: Cfg.Limits, +q: Fs.Prog, +ok: Je.Ok(q), +own: M.Bs(), +has: Rc.Has(Js.New(~limits, q), own), +w: Fl.Way, +f: Nt.Fn, +vs: Fl.Val, +fs: M.Fs(), e: {Fl.Block.find(own, f) == None{} : Maybe<&2, Fl.Block>}) -> Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Ss.Call.block{f, w, vs, fs})):
  +d = {Ss.Call.block{f, w, vs, fs} : Ss.Call}
  Rw.both(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), d), Vj.new.raw(~limits, q, Ss.Call.step(Js.Raw(q), d), Ss.Call.step(Js.Mid(~limits, q), d), Ss.Call.step(Js.New(~limits, q), d), Fl.Step.wrong{}, {==}, J.same.call(~limits, q, ok, d),
    Rw.less(Js.New(~limits, q), own, has, d, now.wrong(own, Ss.Call.step(own, d), none.step(w, own, f, vs, fs, e)))))

def foreign(~limits: Cfg.Limits, c0: Ss.Call, +q: Fs.Prog, +ok: Je.Ok(q), +own: M.Bs(), +has: Rc.Has(Js.New(~limits, q), own), +hk: {Fl.Block.find(Fs.Prog.blocks(q), Cu.Hook.fn()) == None{} : Maybe<&2, Fl.Block>}, +fs: M.Fs(), +gs: M.Fs(), nd: Nc.Go.done(c0), h: Mc.Foreign(own, L.Call.over(c0, fs))) -> Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, gs))):
  match c0 h:
    case Ss.Call.done{+v} _:
      K.ft(Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(Ss.Call.done{v}, gs))), nd)
    case Ss.Call.block{+f, +w, +vs, +js} Inl{+e}:
      +d = {Ss.Call.block{f, w, vs, List.append(&2, Fl.Frame, js, gs)} : Ss.Call}
      now.wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), d), none.step(w, Fs.Prog.blocks(q), f, vs, List.append(&2, Fl.Frame, js, gs), (%Sam.fn.eq(Cu.Hook.fn(), f, e) : {Fl.Block.find(Fs.Prog.blocks(q), _) == None{} : Maybe<&2, Fl.Block>}; hk)))
    case Ss.Call.block{+f, +w, +vs, +js} Inr{e}:
      own.none(~limits, q, ok, own, has, w, f, vs, List.append(&2, Fl.Frame, js, gs), e)
    case Ss.Call.eval{+v, +js} h:
      Empty.absurd(Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(Ss.Call.eval{v, js}, gs))), h)
    case Ss.Call.apply{+t, +f, +xs, +js} h:
      Empty.absurd(Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(Ss.Call.apply{t, f, xs, js}, gs))), h)
    case Ss.Call.call{+t, +u, +f, +y, +js} h:
      Empty.absurd(Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(Ss.Call.call{t, u, f, y, js}, gs))), h)

# the source program is right
def right.no(+q: Fs.Prog, +c: Ss.Call, +d: Ss.Call, right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), c)), +e: {c == d : Ss.Call}, h: Vj.Wrong(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), d))) -> Empty:
  (+k, a) = h
  right(k)((%Equal.sym(Ss.Call, c, d, e) : {Fl.State.run(k, Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), _)) == Fl.Step.wrong{} : Fl.Step}; a))

def base.role(+b: Nat, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sp.Now.is_call(n0, rs)) -> {Sa.Now.on(n0, Sa.Rows.role(b, rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.role(b, Nc.Base.rows(n0, rs))) : Ss.Call}:
  K.p2.fst({Sa.Now.on(n0, Sa.Rows.role(b, rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.role(b, Nc.Base.rows(n0, rs))) : Ss.Call}, {Sa.Now.on(n0, Sa.Rows.real(rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(Nc.Base.rows(n0, rs))) : Ss.Call}, Nc.based(b, n0, rs, ic))

def base.real(+b: Nat, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sp.Now.is_call(n0, rs)) -> {Sa.Now.on(n0, Sa.Rows.real(rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(Nc.Base.rows(n0, rs))) : Ss.Call}:
  K.p2.snd({Sa.Now.on(n0, Sa.Rows.role(b, rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.role(b, Nc.Base.rows(n0, rs))) : Ss.Call}, {Sa.Now.on(n0, Sa.Rows.real(rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(Nc.Base.rows(n0, rs))) : Ss.Call}, Nc.based(b, n0, rs, ic))

# FACT: a main calls no function that it does not have
def foreign.no(~limits: Cfg.Limits, +x: Ss.Fix, +b: Nat, +s: Sl.Slots, +q: Fs.Prog, +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), h: Mc.Foreign(own, Sa.Now.on(n0, Sa.Rows.role(b, rs)))) -> Empty:
  (_, (+ok, (_, (_, (+hk, +has))))) = kn
  right.no(q, Sa.Now.on(n0, Sa.Rows.real(rs)), L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(Nc.Base.rows(n0, rs))), right, base.real(b, n0, rs, ic),
    foreign(~limits, Nc.Base.call(n0, rs), q, ok, own, has, hk, Sa.Rows.role(b, Nc.Base.rows(n0, rs)), Sa.Rows.real(Nc.Base.rows(n0, rs)), Nc.base.done(n0, rs, ic), (%base.role(b, n0, rs, ic) : Mc.Foreign(own, _); h)))

# FACT: the main is not wrong
def wrong.no(~limits: Cfg.Limits, +x: Ss.Fix, +b: Nat, +s: Sl.Slots, +q: Fs.Prog, +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), h: Vj.Wrong(Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))))) -> Empty:
  (_, (+ok, (+has, (+j, _)))) = kn
  right.no(q, Sa.Now.on(n0, Sa.Rows.real(rs)), L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(Nc.Base.rows(n0, rs))), right, base.real(b, n0, rs, ic),
    Rw.source(~limits, q, ok, Ss.Fix.bs(x), has, b, j, Nc.Base.call(n0, rs), Nc.Base.rows(n0, rs), (%base.role(b, n0, rs, ic) : Vj.Wrong(Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), _)); h)))

# How a round ends with no next call
# ----------------------------------

def gives.up(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res, h: Sp.Gives.up(e)) -> Out(names, r, run, t, a, b, n, e):
  Inl{Inl{Inr{Inl{h}}}}

def ends.stuck(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res, +x: Ss.Fix, +s: Fl.Step, h: Ss.Ends.stuck(x, s, e)) -> Out(names, r, run, t, a, b, n, e):
  match h:
    case Tuple{_, Inl{w}}:
      gives.up(names, r, run, t, a, b, n, e, Inr{Inl{w}})
    case Tuple{_, Inr{w}}:
      gives.up(names, r, run, t, a, b, n, e, Inr{Inr{w}})

def ends.memory(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res, +x: Ss.Fix, +s: Fl.Step, h: Ss.Ends.memory(x, s, e)) -> Out(names, r, run, t, a, b, n, e):
  match h:
    case Tuple{w, _}:
      gives.up(names, r, run, t, a, b, n, e, Inl{w})

def ends.more(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +n: Nat, +e: Nt.Res, h: Ss.Ends.more(b, n, e)) -> Out(names, r, run, t, a, b, n, e):
  Inl{Inl{Inl{Inr{h}}}}

# the steps of one round
def Few(+x: Ss.Fix) -> Nat:
  1n+Sn.Code.steps(x)

def wide(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(b, c), h: Out(names, r, run, t, a, b, n, e)) -> Out(names, r, run, t, a, c, n, e):
  later(names, r, run, t, a, b, c, 0n, n, e, up, h)

# With steps of Flow
# ------------------

def rows.fine(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, r0: Nc.Runs(x, gs, b, s, cs, q, run, p, n0, rs, t, h0)) -> Sa.Rows.fine(cs, run, Nc.Base.rows(n0, rs)):
  (+o, (+ws, w)) = r0
  Nc.base.fine(cs, run, n0, rs, Nc.runs.fine(x, gs, b, s, cs, q, run, p, n0, rs, t, o, ws, h0, w))

# the call d is made next, where the state s0 of Flow is after k0 steps
def goes(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +h0: Ss.Here, +r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0),
  +k0: Nat, +s0: Fl.State, +d: Ss.Call, +n: Nat, +m: Nat, +e: Nt.Res, +ph: Ss.Path(k0, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), s0), +en: Tn.Ends.in(s0, d), l: Nc.Lands(x, gs, h0, d, n, m, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e):
  (+fits, (+ok, (+has, (+j, _)))) = kn
  +c0 = Nc.Base.call(n0, rs)
  +rs0 = Nc.Base.rows(n0, rs)
  +st = {(k0, (s0, ((%base.role(b, n0, rs, ic) : Ss.Path(k0, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), _), s0); ph), en))) : So.Steps(Ss.Fix.bs(x), c0, d, Sa.Rows.role(b, rs0))}
  wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, Few(x), n, e, {==}, Inl{Inr{Inl{Nc.goes(~limits, x, gs, b, s, cs, q, w0, i, us, p, n0, rs, t, h0, fits, ok, has, j, c0, rs0, Nc.base.done(n0, rs, ic),
    (Equal.cong(Ss.Call, Fl.Step, z => Ss.Call.step(Fs.Prog.blocks(q), z), Sa.Now.on(n0, Sa.Rows.real(rs)), L.Call.over(c0, Sa.Rows.real(rs0)), base.real(b, n0, rs, ic)), Nc.base.mines(n0, rs)), rows.fine(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0, r0), r0, mr, right, d, n, m, e, l, st,
    So.steps.follow(~limits, c0, q, Ss.Fix.bs(x), d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), (ok, (has, Rc.rows.none(b, rs0))), st))}}})

# A call of the runtime
# ---------------------

# the end of the stretch, or the next call at the same place
def Turned(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +n: Nat, +e: Nt.Res) -> Type:
  Either<Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e), Ps.Passed(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, rs, t, Rd.Call.rank(Nc.Base.call(n0, rs)), n, e) & Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs))>

def turned.on(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +n: Nat, +e: Nt.Res, h: Ps.On(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, n0, rs, t, Rd.Call.rank(Nc.Base.call(n0, rs)), n, e)) -> Turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, n, e):
  match h:
    case Inl{g}:
      Inl{wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, Few(x), n, e, {==}, Inl{Inr{Inl{g}}})}
    case Inr{l}:
      Inr{l}

# FACT
def round(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +h0: Ss.Here, +r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0), +n: Nat, +e: Nt.Res,
  h: Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, n, Sa.Now.on(n0, Sa.Rows.role(b, rs)), e)) -> Turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, n, e):
  match h:
    case Inl{w}:
      Empty.absurd(Turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, n, e), wrong.no(~limits, x, b, s, q, own, kn, n0, rs, ic, right, w))
    case Inr{Inl{w}}:
      Inl{ends.stuck(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e, x, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), w)}
    case Inr{Inr{Inl{w}}}:
      Inl{wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Sn.Code.steps(x), Few(x), n, e, L2.le.up(1n, Sn.Code.steps(x)), ends.more(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Sn.Code.steps(x), n, e, w))}
    case Inr{Inr{Inr{Inl{w}}}}:
      Inl{ends.memory(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e, x, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), w)}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+k0, Tuple{+s0, Tuple{+d, Tuple{+m, Tuple{+ph, Tuple{_, Tuple{+en, Tuple{_, Tuple{+fu, +at}}}}}}}}}}}}}}:
      Inl{goes(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, k0, s0, d, n, m, e, ph, en, (fu, at))}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+m, Tuple{_, Tuple{+go, Tuple{+lt, Tuple{_, Tuple{+fu, +at}}}}}}}}}}}}:
      +c0 = Nc.Base.call(n0, rs)
      +rs0 = Nc.Base.rows(n0, rs)
      +fits = K.p2.fst(Sc.Fits(Si.Count(x), s), K.P2(Je.Ok(q), K.P2(Rc.Has(Js.New(~limits, q), Ss.Fix.bs(x)), K.P2(Rw.Has.join(Ss.Fix.bs(x), b), K.P2({Fl.Block.find(Fs.Prog.blocks(q), Cu.Hook.fn()) == None{} : Maybe<&2, Fl.Block>}, Rc.Has(Js.New(~limits, q), own))))), kn)
      turned.on(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, n, e, Ps.passes(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0, fits, ic, r0, mr, d, n, m, e, (fu, at),
        (%Ps.rank.over(c0, Sa.Rows.role(b, rs0), Nc.base.done(n0, rs, ic)) : Gc.Lt(Rd.Call.rank(d), _); %base.role(b, n0, rs, ic) : Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(_)); lt),
        So.passes(q, c0, d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), (%base.role(b, n0, rs, ic) : Tn.Goes.over(_, d); go))))

# A block of the program
# ----------------------

# when c is a block, c0 is this block with no frames
def Same.block(c: Ss.Call, +c0: Ss.Call) -> Data:
  match c:
    case Ss.Call.block{+f, +w, +vs, _}:
      {c0 == Ss.Call.block{f, w, vs, Nil{}} : Ss.Call}
    case _:
      Unit

def base.same(+b: Nat, n0: Sa.Now, rs: Nc.Rows(), h: Sp.Now.is_call(n0, rs)) -> Same.block(Sa.Now.on(n0, Sa.Rows.role(b, rs)), Nc.Base.call(n0, rs)):
  match n0 rs h:
    case Sa.Now.call{Ss.Call.done{+v}} +rs0 h:
      Empty.absurd(Same.block(Sa.Now.on(Sa.Now.call{Ss.Call.done{v}}, Sa.Rows.role(b, rs0)), Ss.Call.done{v}), h)
    case Sa.Now.call{Ss.Call.block{_, _, _, _}} _ _:
      {==}
    case Sa.Now.call{Ss.Call.eval{_, _}} _ _:
      Unit{}
    case Sa.Now.call{Ss.Call.apply{_, _, _, _}} _ _:
      Unit{}
    case Sa.Now.call{Ss.Call.call{_, _, _, _, _}} _ _:
      Unit{}
    case Sa.Now.give{+v} Nil{} h:
      Empty.absurd(Same.block(Sa.Now.on(Sa.Now.give{v}, Nil{}), Ss.Call.done{v}), h)
    case Sa.Now.give{_} Con{Sa.Row{Fl.Frame{_, _}, None{}}, _} _:
      {==}
    case Sa.Now.give{+v} Con{Sa.Row{Fl.Frame{+f, +vs}, Some{+j}}, +rest} h:
      Empty.absurd(Same.block(Sa.Now.on(Sa.Now.give{v}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{f, vs}, Some{j}}, rest})), Ss.Call.done{v}), h)

def block.base(+b: Nat, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: M.Fs(), +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sp.Now.is_call(n0, rs), ec: {Sa.Now.on(n0, Sa.Rows.role(b, rs)) == Ss.Call.block{f, w, vs, fs} : Ss.Call}) -> {Nc.Base.call(n0, rs) == Ss.Call.block{f, w, vs, Nil{}} : Ss.Call}:
  (%ec : Same.block(_, Nc.Base.call(n0, rs)); base.same(b, n0, rs, ic))

# the main offers the call d, in a heap after h0
def Offers(+g: Kx.Gs, +h0: Ss.Here, +x: Ss.Fix, +d: Ss.Call, +m: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Nc.Wds(), xs => Hp.Ex(Ss.Here, h => Gc.And(Kx.Offered(g, d, m, xs, Ss.Here.state(h), e), Gc.And(Ss.Here.tight(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(d), xs), Gc.And(Ss.T(Ss.Call.is_good(d)), Si.Since(x, h0, h)))))))

# what is said of an offer: s0 is the end of the block, which calls d
def Offer.from(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>) -> Type:
  @+n0: Sa.Now -> @+rs: Nc.Rows() -> @+ic: Sp.Now.is_call(n0, rs) -> Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)) -> Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))) -> @+f: Nt.Fn -> @+w: Fl.Way -> @+vs: Fl.Val -> @+eb: {Nc.Base.call(n0, rs) == Ss.Call.block{f, w, vs, Nil{}} : Ss.Call} -> @+h0: Ss.Here -> @+r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0) -> @+cs2: List<&2, Cu.Cut> -> @+mid: Hs.Mid(cs2, cuts) ->
  @+k0: Nat -> @+s0: Fl.State -> @+d: Ss.Call -> @+n: Nat -> @+m: Nat -> @+e: Nt.Res -> @+ph: Ss.Path(k0, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), s0) -> @+st: {Fl.State.step(Ss.Fix.bs(x), s0) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step} ->
  @+tl: {Ss.Tail.call(s0) == Some{d} : Maybe<&2, Ss.Call>} -> @+fu: Rd.Fuel(n, 1n, m) -> @+of: Offers(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs2, ns), Nil{}}, h0, x, d, m, e) -> Sp.Main.offers(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e)

def block.ends(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +h0: Ss.Here, +r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0), +n: Nat, +e: Nt.Res, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +cs2: List<&2, Cu.Cut>, +mid: Hs.Mid(cs2, cuts), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +eb: {Nc.Base.call(n0, rs) == Ss.Call.block{f, w, vs, Nil{}} : Ss.Call},
  offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), h: Kx.Ends(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs2, ns), Nil{}}, h0, x, Sn.Code.steps(x), 1n, n, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e):
  match h:
    case Inl{w}:
      Empty.absurd(Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e), wrong.no(~limits, x, b, s, q, own, kn, n0, rs, ic, right, w))
    case Inr{Inl{w}}:
      ends.stuck(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e, x, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), w)
    case Inr{Inr{Inl{w}}}:
      wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Sn.Code.steps(x), Few(x), n, e, L2.le.up(1n, Sn.Code.steps(x)), ends.more(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Sn.Code.steps(x), n, e, w))
    case Inr{Inr{Inr{Inl{w}}}}:
      ends.memory(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e, x, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), w)
    case Inr{Inr{Inr{Inr{Tuple{+k0, Tuple{+s0, Tuple{+d, Tuple{+m, Tuple{+ph, Tuple{+st, Tuple{+tl, Tuple{+fu, Tuple{+o, Tuple{+xs, Tuple{+h2, Tuple{Inl{er}, Tuple{+nm, +hs}}}}}}}}}}}}}}}}}:
      goes(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, k0, s0, d, n, m, e, ph, Inl{tl}, (fu, (o, (xs, (h2, (er, (nm, hs)))))))
    case Inr{Inr{Inr{Inr{Tuple{+k0, Tuple{+s0, Tuple{+d, Tuple{+m, Tuple{+ph, Tuple{+st, Tuple{+tl, Tuple{+fu, Tuple{+o, Tuple{+xs, Tuple{+h2, Tuple{Inr{+of}, Tuple{+nm, +hs}}}}}}}}}}}}}}}}}:
      wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, Few(x), n, e, {==}, Inr{offer(n0)(rs)(ic)(mr)(right)(f)(w)(vs)(eb)(h0)(r0)(cs2)(mid)(k0)(s0)(d)(n)(m)(e)(ph)(st)(tl)(fu)((xs, (h2, (of, hs))))})

# FACT
def block(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +h0: Ss.Here, +r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0), +n: Nat, +e: Nt.Res, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts),
  +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: M.Fs(), +ec: {Sa.Now.on(n0, Sa.Rows.role(b, rs)) == Ss.Call.block{f, w, vs, fs} : Ss.Call}, h: Mc.Block.does(x, gs, b, bk, ns, cuts, f, w, vs, fs, h0, n, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Few(x), n, e):
  (+c2, (+cs2, (+st, (+mid, z)))) = h
  +es = {Equal.trans(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, fs}), Fl.Step.next{Fl.State{c2, vs, fs}}, Equal.cong(Ss.Call, Fl.Step, z0 => Ss.Call.step(Ss.Fix.bs(x), z0), Sa.Now.on(n0, Sa.Rows.role(b, rs)), Ss.Call.block{f, w, vs, fs}, ec), st) : {Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step}}
  block.ends(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, n, e, bk, ns, cuts, cs2, mid, f, w, vs, block.base(b, f, w, vs, fs, n0, rs, ic, ec), offer,
    (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), Fl.Step.next{Fl.State{c2, vs, fs}}, es) : Kx.Ends(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs2, ns), Nil{}}, h0, x, Sn.Code.steps(x), 1n, n, _, e); z))

# The code before the block, and the next call at the same place
# --------------------------------------------------------------

# the steps from one call to the next one
def One(+max: Nat, +x: Ss.Fix) -> Nat:
  Nat.add(Mw.Big(max), 5n+Sn.Code.steps(x))

# what holds from the calls of a rank below k, in l steps
def Rest(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +k: Nat, +l: Nat) -> Type:
  @+n0: Sa.Now -> @+rs: Nc.Rows() -> @+ic: Sp.Now.is_call(n0, rs) -> @+lt: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), k) -> Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)) -> Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts) -> @+o: Ss.Go -> @+ws: Nc.Wds() -> @+h: Ss.Here ->
  @+main: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, n0, rs, t, o, ws, h) -> @+n: Nat -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), l, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs))

def bare.rank(c: Ss.Call, +rs: Nc.Rows()) -> {Rd.Call.rank(Nc.Base.call(Sa.Now.call{c}, rs)) == Rd.Call.rank(c) : Nat}:
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# a call at the same place is as far
def far.same(p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +c: Ss.Call, +rs2: Nc.Rows(), +e: {Sp.Now.stage(n0, rs) == 2n : Nat}) -> {Sp.Runs.far(p, Sa.Now.call{c}, rs2) == Sp.Runs.far(p, n0, rs) : Sp.Far}:
  match p:
    case Sa.Place{+t1, +m1, _, _, _, _}:
      Equal.cong(Nat, Sp.Far, z => Sp.Far{t1, m1, z}, 2n, Sp.Now.stage(n0, rs), Equal.sym(Nat, Sp.Now.stage(n0, rs), 2n, e))

def lower(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), +k: Nat, +l: Nat, +lk: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k), rest: Rest(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts, k, l), +n: Nat, +e: Nt.Res,
  h: Ps.Passed(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, rs, t, Rd.Call.rank(Nc.Base.call(n0, rs)), n, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n+l, n, e):
  (+c, (+rs2, (+o, (+ws, (+h2, (+m, (+lt, (+ic, (+er, (+fu, (+main, +em))))))))))) = h
  +lt2 = {K.lt.le.lt(Rd.Call.rank(c), Rd.Call.rank(Nc.Base.call(n0, rs)), k, lt, K.lt.le(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k, lk)) : Gc.Lt(Rd.Call.rank(c), k)}
  after(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, l, 1n+l, n, m, e, K.le.refl(1n+l), fuel.left(n, m, fu),
    (%Equal.sym(Nt.Res, e, Ss.Go.run(m, o, ws, Ss.Here.state(h2), gs), er) : Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), l, m, _);
      %far.same(p, n0, rs, c, rs2, Ps.stage.of(n0, rs, Rd.Call.rank(c), lt, Nc.early(n0, rs))) : Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, _, l, m, Ss.Go.run(m, o, ws, Ss.Here.state(h2), gs));
      rest(Sa.Now.call{c})(rs2)(ic)((%Equal.sym(Nat, Rd.Call.rank(Nc.Base.call(Sa.Now.call{c}, rs2)), Rd.Call.rank(c), bare.rank(c, rs2)) : Gc.Lt(_, k); lt2))(
        (%Equal.sym(List<&2, Th.Mine>, Sa.Rows.mines(rs2), Sa.Rows.mines(rs), em) : Th.Mines.right(Ro.Run{q, w0, i, us}, _); mr))(offer)(o)(ws)(h2)(main)(m)))

def few.one(+max: Nat, +x: Ss.Fix, +l: Nat) -> Gc.Le(Nat.add(3n, Few(x)), Nat.add(One(max, x), l)):
  L2.lin([Mw.Big(max), Sn.Code.steps(x), l], L2.P{L2.C{4n}, L2.V{1n}}, L2.P{L2.P{L2.V{0n}, L2.P{L2.C{5n}, L2.V{1n}}}, L2.V{2n}}, Nil{}, Unit{}, {==})

def less.one(+max: Nat, +x: Ss.Fix, +l: Nat) -> Gc.Le(Nat.add(3n, 1n+l), Nat.add(One(max, x), l)):
  L2.lin([Mw.Big(max), Sn.Code.steps(x), l], L2.P{L2.C{4n}, L2.V{2n}}, L2.P{L2.P{L2.V{0n}, L2.P{L2.C{5n}, L2.V{1n}}}, L2.V{2n}}, Nil{}, Unit{}, {==})

def big.one(+max: Nat, +x: Ss.Fix, +l: Nat) -> Gc.Le(Mw.Big(max), Nat.add(One(max, x), l)):
  L2.lin([Mw.Big(max), Sn.Code.steps(x), l], L2.V{0n}, L2.P{L2.P{L2.V{0n}, L2.P{L2.C{5n}, L2.V{1n}}}, L2.V{2n}}, Nil{}, Unit{}, {==})

def turned(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +max: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), +k: Nat, +l: Nat, +lk: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k), rest: Rest(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts, k, l), +n: Nat, +m: Nat, +e: Nt.Res, +left: Ck.Left(3n, n, m),
  h: Turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, m, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e):
  match h:
    case Inl{g}:
      after(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 3n, Few(x), Nat.add(One(max, x), l), n, m, e, few.one(max, x, l), left, g)
    case Inr{Tuple{+g, mr}}:
      after(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 3n, 1n+l, Nat.add(One(max, x), l), n, m, e, less.one(max, x, l), left, lower(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, mr, bk, ns, cuts, offer, k, l, lk, rest, m, e, g))

# what the code of the call c does
def does(~limits: Cfg.Limits, c: Ss.Call, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +h0: Ss.Here, +r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0), +max: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), +k: Nat, +l: Nat, +lk: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k), rest: Rest(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts, k, l),
  +n: Nat, +m: Nat, +e: Nt.Res, +left: Ck.Left(3n, n, m), +ec: {Sa.Now.on(n0, Sa.Rows.role(b, rs)) == c : Ss.Call}, h: Mc.Does(x, gs, b, bk, ns, cuts, c, h0, m, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e):
  match c h:
    case Ss.Call.done{_} h:
      Empty.absurd(Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e), h)
    case Ss.Call.block{+f, +w, +vs, +fs} h:
      after(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 3n, Few(x), Nat.add(One(max, x), l), n, m, e, few.one(max, x, l), left, block(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, m, e, bk, ns, cuts, offer, f, w, vs, fs, ec, h))
    case Ss.Call.eval{+v, +fs} h:
      turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, max, bk, ns, cuts, offer, k, l, lk, rest, n, m, e, left, round(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, m, e, (%Equal.sym(Ss.Call, Sa.Now.on(n0, Sa.Rows.role(b, rs)), Ss.Call.eval{v, fs}, ec) : Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, m, _, e); h)))
    case Ss.Call.apply{+t1, +v, +u, +fs} h:
      turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, max, bk, ns, cuts, offer, k, l, lk, rest, n, m, e, left, round(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, m, e, (%Equal.sym(Ss.Call, Sa.Now.on(n0, Sa.Rows.role(b, rs)), Ss.Call.apply{t1, v, u, fs}, ec) : Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, m, _, e); h)))
    case Ss.Call.call{+t1, +lb, +v, +u, +fs} h:
      turned(names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, max, bk, ns, cuts, offer, k, l, lk, rest, n, m, e, left, round(~limits, names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, r0, m, e, (%Equal.sym(Ss.Call, Sa.Now.on(n0, Sa.Rows.role(b, rs)), Ss.Call.call{t1, lb, v, u, fs}, ec) : Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, m, _, e); h)))

# FACT
def one(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~limits, x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +max: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), +k: Nat, +l: Nat, +lk: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k), rest: Rest(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts, k, l),
  +n: Nat, +e: Nt.Res, h: Mc.Comes((o2 => ws2 => h2 => Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, n0, rs, t, o2, ws2, h2)), x, max, gs, b, ns, bk, cuts, own, Sa.Now.on(n0, Sa.Rows.role(b, rs)), n, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e):
  match h:
    case Inl{w}:
      Empty.absurd(Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e), foreign.no(~limits, x, b, s, q, own, kn, n0, rs, ic, right, w))
    case Inr{Inl{w}}:
      Empty.absurd(Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e), wrong.no(~limits, x, b, s, q, own, kn, n0, rs, ic, right, now.wrong(Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Sa.Now.on(n0, Sa.Rows.role(b, rs))), w)))
    case Inr{Inr{Inl{w}}}:
      gives.up(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e, Inr{Inr{w}})
    case Inr{Inr{Inr{Inl{w}}}}:
      wide(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Mw.Big(max), Nat.add(One(max, x), l), n, e, big.one(max, x, l), ends.more(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Mw.Big(max), n, e, w))
    case Inr{Inr{Inr{Inr{Inl{w}}}}}:
      gives.up(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e, Inl{w})
    case Inr{Inr{Inr{Inr{Inr{Tuple{+o, Tuple{+ws, Tuple{+h0, Tuple{+m, Tuple{+left, Tuple{+main, +g}}}}}}}}}}}:
      does(~limits, Sa.Now.on(n0, Sa.Rows.role(b, rs)), names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, h0, (o, (ws, main)), max, bk, ns, cuts, offer, k, l, lk, rest, n, m, e, left, {==}, g)

# with the limits of a target, so that the solver sees it
def wasm.one(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +own: M.Bs(), +kn: Known(~Tune.limits(), x, b, s, q, own), +ic: Sp.Now.is_call(n0, rs), right: Vm.Right(Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rs)), +max: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, offer: Offer.from(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts), +k: Nat, +l: Nat, +lk: Gc.Lt(Rd.Call.rank(Nc.Base.call(n0, rs)), 1n+k), rest: Rest(names, x, gs, b, s, cs, q, w0, i, us, t, p, bk, ns, cuts, k, l),
  +n: Nat, +e: Nt.Res, h: Mc.Comes((o2 => ws2 => h2 => Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, p, n0, rs, t, o2, ws2, h2)), x, max, gs, b, ns, bk, cuts, own, Sa.Now.on(n0, Sa.Rows.role(b, rs)), n, e)) -> Out(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), Nat.add(One(max, x), l), n, e):
  one(~Tune.limits(), names, x, gs, b, s, cs, q, w0, i, us, t, p, n0, rs, own, kn, ic, right, mr, max, bk, ns, cuts, offer, k, l, lk, rest, n, e, h)
