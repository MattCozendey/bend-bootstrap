# A call of a main comes to the next call
# =======================================
#
# A main ran at the call of n0 on the frames of rs, and its code started on the heap h0. Its role goes on with the call d. FACT goes: when Flow made steps,
# the source program came to d too, and the main goes on further than before (Main.goes of steps.bend). FACT passes: when Flow made none, the main is at the
# same place, at a call that is nearer to a block, or it gives a value to a frame. The frames that the block pushed are rows with no offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L2
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Tn
import ../../../Pair/role.bend as Ro
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../main.bend as Ma
import ../slots.bend as Sl
import ./any/sim_spec.bend as Ss9
import ./any/since.bend as Si
import ./closed.bend as Cl
import ./collect_here.bend as He
import ./cut_hook.bend as Ck
import ./main_end_spec.bend as Me
import ./more_run.bend as M
import ./push_place.bend as Pu
import ./role_call.bend as Rc
import ./rows_wrong.bend as Rw
import ./since_here.bend as Sc
import ./source_call.bend as So
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./value_joined.bend as Vj
import ./value_main.bend as Vm

def Wds() -> Data:
  List<&2, Nt.Wd>

def Rows() -> Data:
  List<&2, Sa.Row>

# The call without the frames below it
# ------------------------------------

def Base.call(n: Sa.Now, rs: Rows()) -> Ss.Call:
  match n rs:
    case Sa.Now.call{c} _:
      L.Call.bare(c)
    case Sa.Now.give{v} Con{Sa.Row{Fl.Frame{f, vs}, None{}}, _}:
      Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{}}
    case Sa.Now.give{v} _:
      Ss.Call.done{v}

def Base.rows(n: Sa.Now, rs: Rows()) -> Rows():
  match n rs:
    case Sa.Now.give{_} Con{Sa.Row{_, None{}}, rest}:
      rest
    case _ rs0:
      rs0

# n is this call on these rows, for the role and for the source program
def Based(+b: Nat, +n: Sa.Now, +rs: Rows(), +c: Ss.Call, +rs0: Rows()) -> Data:
  K.P2({Sa.Now.on(n, Sa.Rows.role(b, rs)) == L.Call.over(c, Sa.Rows.role(b, rs0)) : Ss.Call}, {Sa.Now.on(n, Sa.Rows.real(rs)) == L.Call.over(c, Sa.Rows.real(rs0)) : Ss.Call})

def based(+b: Nat, n: Sa.Now, rs: Rows(), h: Sp.Now.is_call(n, rs)) -> Based(b, n, rs, Base.call(n, rs), Base.rows(n, rs)):
  match n rs h:
    case Sa.Now.call{Ss.Call.done{+v}} +rs0 h:
      Empty.absurd(Based(b, Sa.Now.call{Ss.Call.done{v}}, rs0, Ss.Call.done{v}, rs0), h)
    case Sa.Now.call{Ss.Call.block{+f, +w, +vs, +js}} +rs0 _:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.eval{+v, +js}} +rs0 _:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.apply{+t, +f, +p, +js}} +rs0 _:
      ({==}, {==})
    case Sa.Now.call{Ss.Call.call{+t, +q, +f, +x, +js}} +rs0 _:
      ({==}, {==})
    case Sa.Now.give{+v} Nil{} h:
      Empty.absurd(Based(b, Sa.Now.give{v}, Nil{}, Ss.Call.done{v}, Nil{}), h)
    case Sa.Now.give{+v} Con{Sa.Row{Fl.Frame{+f, +vs}, None{}}, +rest} _:
      ({==}, {==})
    case Sa.Now.give{+v} Con{Sa.Row{Fl.Frame{+f, +vs}, Some{+j}}, +rest} h:
      Empty.absurd(Based(b, Sa.Now.give{v}, Con{Sa.Row{Fl.Frame{f, vs}, Some{j}}, rest}, Ss.Call.done{v}, Con{Sa.Row{Fl.Frame{f, vs}, Some{j}}, rest}), h)

def base.fine(+cs: List<&2, Cu.Cut>, +run: Ro.Run, n: Sa.Now, rs: Rows(), h: Sa.Rows.fine(cs, run, rs)) -> Sa.Rows.fine(cs, run, Base.rows(n, rs)):
  match n rs:
    case Sa.Now.call{_} _:
      h
    case Sa.Now.give{_} Nil{}:
      h
    case Sa.Now.give{_} Con{Sa.Row{_, None{}}, _}:
      h
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      h

def base.mines(n: Sa.Now, rs: Rows()) -> {Sa.Rows.mines(Base.rows(n, rs)) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}:
  match n rs:
    case Sa.Now.call{_} _:
      {==}
    case Sa.Now.give{_} Nil{}:
      {==}
    case Sa.Now.give{_} Con{Sa.Row{_, None{}}, _}:
      {==}
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      {==}

# a value that goes to a frame starts its block at once
def Early(+n: Sa.Now, +rs: Rows()) -> Data:
  Either<&2, &2, {Sp.Now.stage(n, rs) == 2n : Nat}, {Rd.Call.rank(Base.call(n, rs)) == 0n : Nat}>

def early(n: Sa.Now, rs: Rows()) -> Early(n, rs):
  match n rs:
    case Sa.Now.call{_} _:
      Inl{{==}}
    case Sa.Now.give{_} Nil{}:
      Inr{{==}}
    case Sa.Now.give{_} Con{Sa.Row{Fl.Frame{_, _}, None{}}, _}:
      Inr{{==}}
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      Inr{{==}}

def Is.done(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      True{}
    case _:
      False{}

def base.done(n: Sa.Now, rs: Rows(), h: Sp.Now.is_call(n, rs)) -> {Is.done(Base.call(n, rs)) == False{} : Bool}:
  match n rs h:
    case Sa.Now.call{Ss.Call.done{+v}} +rs0 h:
      Empty.absurd({True{} == False{} : Bool}, h)
    case Sa.Now.call{Ss.Call.block{_, _, _, _}} _ _:
      {==}
    case Sa.Now.call{Ss.Call.eval{_, _}} _ _:
      {==}
    case Sa.Now.call{Ss.Call.apply{_, _, _, _}} _ _:
      {==}
    case Sa.Now.call{Ss.Call.call{_, _, _, _, _}} _ _:
      {==}
    case Sa.Now.give{_} Nil{} h:
      Empty.absurd({True{} == False{} : Bool}, h)
    case Sa.Now.give{_} Con{Sa.Row{Fl.Frame{_, _}, None{}}, _} _:
      {==}
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _} h:
      Empty.absurd({True{} == False{} : Bool}, h)

# The rows after the block
# ------------------------

def push.fine(js: M.Fs(), +cs: List<&2, Cu.Cut>, +run: Ro.Run, +rs: Rows(), h: Sa.Rows.fine(cs, run, rs)) -> Sa.Rows.fine(cs, run, Rc.Rows.push(js, rs)):
  match js:
    case Nil{}:
      h
    case Con{+f, +rest}:
      push.fine(rest, cs, run, rs, h)

def push.mines(js: M.Fs(), +rs: Rows()) -> {Sa.Rows.mines(Rc.Rows.push(js, rs)) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}:
  match js:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      push.mines(rest, rs)

def placed(d: Ss.Call, rs: Rows()) -> Sp.Now.is_placed(Rc.Now.next(d), rs):
  match d rs:
    case Ss.Call.done{_} _: Unit{}
    case Ss.Call.block{_, _, _, _} _: Unit{}
    case Ss.Call.eval{_, _} _: Unit{}
    case Ss.Call.apply{_, _, _, _} _: Unit{}
    case Ss.Call.call{_, _, _, _, _} _: Unit{}

# d0 on the rows rs, for the role and for the source program
def next.role(+b: Nat, +d0: Ss.Call, +rs: Rows()) -> {L.Call.over(d0, Sa.Rows.role(b, rs)) == Sa.Now.on(Rc.Now.next(d0), Sa.Rows.role(b, Rc.Rows.push(L.Call.frames(d0), rs))) : Ss.Call}:
  Rc.next.on(d0, Sa.Rows.role(b, rs), Sa.Rows.role(b, Rc.Rows.push(L.Call.frames(d0), rs)), Rc.push.role(L.Call.frames(d0), b, rs))

def next.real(+d0: Ss.Call, +rs: Rows()) -> {L.Call.over(d0, Sa.Rows.real(rs)) == Sa.Now.on(Rc.Now.next(d0), Sa.Rows.real(Rc.Rows.push(L.Call.frames(d0), rs))) : Ss.Call}:
  Rc.next.on(d0, Sa.Rows.real(rs), Sa.Rows.real(Rc.Rows.push(L.Call.frames(d0), rs)), Rc.push.real(L.Call.frames(d0), rs))

# The state of a main at the next call
# ------------------------------------

def knows.same(+t: Ro.Talk, +rs: Rows(), +rs2: Rows(), +ss: Th.Seens(), +h: Ss.Here, +em: {Sa.Rows.mines(rs2) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, k: He.Knows(t, rs, ss, h)) -> He.Knows(t, rs2, ss, h):
  %Equal.sym(List<&2, Th.Mine>, Sa.Rows.mines(rs2), Sa.Rows.mines(rs), em) : Th.Main.has(t, _, ss, He.Here.words(h))
  k

def keeps.to(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: Rows(), +rs2: Rows(), +t: Ro.Talk, +h0: Ss.Here, +h: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), +em: {Sa.Rows.mines(rs2) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, +si: Si.Since(x, h0, h),
  k: Hp.Ex(Th.Seens(), ss => Gc.And(He.Keeps(s, ss, h0), He.Knows(t, rs, ss, h0)))) -> Sa.Main.keeps(Sa.Role{x, gs, b, s, cs, q}, rs2, t, h):
  (+ss, (kp, has)) = k
  He.main.out(x, gs, b, s, cs, q, rs2, t, h, ss, Sc.keeps(x, s, ss, h0, h, fits, kp, si), knows.same(t, rs, rs2, ss, h, em, He.knows.back(t, rs, ss, h0, h, Sc.same(x, s, h0, h, fits, si), has)))

def runs.to(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +o0: Ss.Go, +ws0: Wds(), +h0: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), w: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o0, ws0, h0),
  +p2: Sa.Place, +n2: Sa.Now, +rs2: Rows(), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, at: Sa.Run.at(run, p2, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n2, Sa.Rows.real(rs2)))), fine: Sa.Rows.fine(cs, run, rs2), +em: {Sa.Rows.mines(rs2) == Sa.Rows.mines(rs) : List<&2, Th.Mine>},
  call: Sa.Call.at(x, Sa.Now.on(n2, Sa.Rows.role(b, rs2)), o, ws, h), +si: Si.Since(x, h0, h), talks: Sa.Main.talks(t, p2)) -> Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p2, n2, rs2, t, o, ws, h):
  (_, (_, (keeps, ((marked, +zero), _)))) = w
  (at, (fine, (keeps.to(x, gs, b, s, cs, q, rs, rs2, t, h0, h, fits, em, si, He.main.in(x, gs, b, s, cs, q, rs, t, h0, keeps)), ((Sc.marked(x, h0, h, marked, si), He.zero.back(h0, h, zero, Sc.same(x, s, h0, h, fits, si))), (call, talks)))))

def runs.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +o0: Ss.Go, +ws0: Wds(), +h0: Ss.Here, w: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o0, ws0, h0)) ->
  Sa.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs)))):
  (at, _) = w
  at

def runs.fine(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +o0: Ss.Go, +ws0: Wds(), +h0: Ss.Here, w: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o0, ws0, h0)) -> Sa.Rows.fine(cs, run, rs):
  (_, (fine, _)) = w
  fine

def runs.talks(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +o0: Ss.Go, +ws0: Wds(), +h0: Ss.Here, w: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o0, ws0, h0)) -> Sa.Main.talks(t, p):
  (_, (_, (_, (_, (_, talks))))) = w
  talks

# With steps of Flow
# ------------------

def far(p: Sa.Place, +m: Nat, +n0: Sa.Now, +rs: Rows(), +n2: Sa.Now, +rs2: Rows()) -> Sp.Far.less(Sp.Runs.far(p, n0, rs), Sp.Runs.far(Pu.Place.more(p, 1n+m), n2, rs2)):
  match p:
    case Sa.Place{_, +m1, _, _, _, _}:
      Inr{({==}, Inl{K.le.lt(m1, Nat.add(m1, 1n+m), (%K.add.comm(1n+m, m1) : Gc.Le(1n+m1, _); L2.le.up(m, m1)))})}

# where the main was: the call c0 on the rows rs0 is the one of n0 on rs, or what this call passed on at once
def From(+b: Nat, +q: Fs.Prog, +n0: Sa.Now, +rs: Rows(), +c0: Ss.Call, +rs0: Rows()) -> Data:
  K.P2({Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}, {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>})

def Runs(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +h0: Ss.Here) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Wds(), ws => Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o, ws, h0)))

def after(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w0: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +p: Sa.Place, +n0: Sa.Now, +rs: Rows(), +t: Ro.Talk, +h0: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), +c0: Ss.Call, +rs0: Rows(), +from: From(b, q, n0, rs, c0, rs0),
  +fine0: Sa.Rows.fine(cs, Ro.Run{q, w0, i, us}, rs0), +d0: Ss.Call, +k: Nat, +u: Fl.State, +g: {Fl.State.run(k, Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0)))) == Fl.Step.next{u} : Fl.Step},
  +e2: {Fl.State.run(1n+k, Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0)))) == Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step},
  +o: Ss.Go, +ws: Wds(), +h: Ss.Here, call: Sa.Call.at(x, L.Call.over(d0, Sa.Rows.role(b, rs0)), o, ws, h), +si: Si.Since(x, h0, h), r0: Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0)) ->
  Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, Pu.Place.more(p, 1n+k), Rc.Now.next(d0), Rc.Rows.push(L.Call.frames(d0), rs0), t, o, ws, h):
  (+ef, +em) = from
  (+o0, (+ws0, +w)) = r0
  +run = {Ro.Run{q, w0, i, us} : Ro.Run}
  +bs = Fs.Prog.blocks(q)
  +js = L.Call.frames(d0)
  +s0 = Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0)))
  +a = {Pu.is.at(run, p, s0, (%ef : Sa.Run.at(run, p, _); runs.at(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w))) : Pu.Is.at(run, p, s0)}
  +at2 = {Pu.run.step(run, p, k, u, Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))), Pu.run.on(run, p, s0, k, Fl.Step.next{u}, a, g), Pu.run.on(run, p, s0, 1n+k, Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))), a, e2)) :
    Sa.Run.at(run, Pu.Place.more(p, 1n+k), Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))))}
  runs.to(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, fits, w, Pu.Place.more(p, 1n+k), Rc.Now.next(d0), Rc.Rows.push(js, rs0), o, ws, h, (%next.real(d0, rs0) : Sa.Run.at(run, Pu.Place.more(p, 1n+k), Ss.Call.step(bs, _)); at2),
    push.fine(js, cs, run, rs0, fine0), Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), push.mines(js, rs0), em),
    (%next.role(b, d0, rs0) : Sa.Call.at(x, _, o, ws, h); call), si, Ck.talks.more(t, p, 1n+k, runs.talks(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w)))
