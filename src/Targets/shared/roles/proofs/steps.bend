# The steps of a role, from the row to the message
# =================================================
#
# The plan of the proof that a role is right in the low language. A step of a role is a chain of stretches of code. Here is what each
# stretch owes, as a type X.law. All of them speak of the same few ends of a stretch, so that they fit together. At the end Main.law and
# Work.law say what follows: the role is right in the low language.
#
# Each law is closed, so that a proof takes it as a parameter. steps says how many steps of the low language are enough for a stretch of
# the role r: with so many it does not come short. n: the steps that are given, e: the run.
#
#   20 from the bytes of the row to Rt.run                                  Main.enter.law, Work.enter.law
#   12, 16 the commands of the row                                          Row.is_right of main_row_spec.bend and of work_row_spec.bend
#   13 a main goes on after its row                                         Act.law
#   10 a call of the program comes to the next call or to an offer          Main.block.law, Main.stuck.law, Cut.law
#   14 a main offers a call, or goes on without                             Offer.law
#   13 a value comes to a frame with an offer                               Join.law
#   15 the turn ends                                                        Done.law
#   17 a helper goes on after its row, takes the next call, ends a call     Go.law, Next.law, Reply.law, Refuse.law
#   11 a call of the program in a helper comes to the next call             Work.block.law, Stuck.law
#   18 a helper says what is done                                           Finish.law
#   9 a collection of either role, inside 10, 11 and 20
#
# The other premises are facts of Flow and of the source program: Safe.law, Never.law, Answer.law, Ends.law, Kinds.law, Told.law, Turns.law.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Session/impl.bend as Sn
import ../../reach.bend as Re
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../names.bend as Nm
import ../block.bend as Bl
import ../cut.bend as Cu
import ../main.bend as Ma
import ../worker.bend as Wo
import ./call_spec.bend as C
import ./block_spec.bend as S
import ./talk_held.bend as Th
import ./cut_offer.bend as Co
import ./any/fine.bend as Hv
import ./never.bend as Nv
import ./offer_off.bend as Oo
import ./role_fine.bend as Rf
import ./paged.bend as Pd
import ./names_spec.bend as Ns
import ./cut_ok.bend as Ok
import ./state.bend as Sa
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./main_end_spec.bend as Me

# Ends that both roles have
# -------------------------

# Flow goes on from s. A step that is no next one stays where it is
def Step.is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case Fl.Step.done{_}:
      False{}
    case Fl.Step.stuck{}:
      False{}
    case Fl.Step.wrong{}:
      False{}

# Flow goes no further from s, and s is no value either
def Step.is_lost(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      False{}
    case Fl.Step.done{_}:
      False{}
    case Fl.Step.stuck{}:
      True{}
    case Fl.Step.wrong{}:
      True{}

# the run gives up, which a role always may
def Gives.up(+e: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.none(), z} : Nt.Res}), {e == Nt.Res.trap{} : Nt.Res}))

def Run.prog(r: Ro.Run) -> Fs.Prog:
  match r:
    case Ro.Run{q, _, _, _}:
      q

# a function of the role: f gives its number from the first one of the role
def Role.call(r: Sa.Role, f: Nat -> Nat, +n: Nat, +ws: List<&2, Nt.Wd>, h: Ss.Here) -> Nt.Res:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}:
      Gc.Fn.run(n, Nt.Fn.rt{f(b)}, ws, Ss.Here.state(h), gs)

# m steps are left of n: at least one is gone, and at most b
def Fuel(+b: Nat, +n: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Lt(m, n), Gc.Le(n, Nat.add(b, m)))

# a message has at most one block for each call that is done. So its size has a bound that only the memory gives
def Tell.is_small(w: Ro.Tell) -> Data:
  match w:
    case Ro.Tell{es, _, _}:
      Gc.Le(List.length(&2, Ro.Entry, es), Wo.Done.most())

# the step ends with the message w in the state z
def Says(+w: Ro.Tell, +z: Nt.State, +e: Nt.Res) -> Data:
  Gc.And({e == Nt.Res.ret{Nt.Status.more(), z} : Nt.Res}, Gc.And({Nt.State.read(z) == Some{Ro.Tell.bytes(w)} : Maybe<&2, T.Bytes()>}, Tell.is_small(w)))

# the program of the run is the one of the book of its bytes, it is well formed, and no home of it has the name of a cut or of the hook
def Run.good(~limits: Cfg.Limits, r: Ro.Run) -> Data:
  match r:
    case Ro.Run{+q, +p, _, _}:
      Hp.Ex(Nat, n => Hp.Ex(List<&2, Bk.Def>, ds => Hp.Ex(List<&2, Nt.Home>, hs => Gc.And({Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, Gc.And(Pr.Homes.are_ok(~limits, n, ds, hs), Gc.And({q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog}, Gc.And({Fs.Prog.is_ok(q) == True{} : Bool}, Ss.T(Ok.Apart(q)))))))))

# the run of the source program is wrong. Safe.law says that it never is
def Run.wrong(r: Ro.Run) -> Data:
  match r:
    case Ro.Run{+q, _, +i, +rs}:
      Hp.Ex(Nat, n => {Fs.Flow.run(n, q, i, rs) == Nt.End.wrong{} : Nt.End})

# the host asks for memory and writes the row ss there. Then Rt.run gets it, in a heap where at holds
def Enters(+gs: List<&2, Nt.Fun>, +y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, -at: Ss.Here -> Data, +b: Nat, +n: Nat, +u: Nt.Turn) -> Data:
  Gc.Alt({u == Nt.Turn.memory{} : Nt.Turn}, Gc.Alt(Gc.And({u == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, b)), Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Gc.And(Gc.And(at(h), Ms.Row.there(y, ss, a, h)),
    {u == Ri.Status(Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), gs)) : Nt.Turn})))))

# Main
# ====

# How far a main is
# -----------------
#
# Each stretch, and so each step, makes this larger: the turn, the steps of Flow in it, and what happens at one place. In a run that
# ends the first two have a bound.

type Far is Data:
  Far{t: Nat, m: Nat, k: Nat}

def Far.less(a: Far, b: Far) -> Data:
  match a b:
    case Far{+t, +m, +k} Far{+u, +n, +j}:
      Gc.Alt(Gc.Lt(t, u), Gc.And({t == u : Nat}, Gc.Alt(Gc.Lt(m, n), Gc.And({m == n : Nat}, Gc.Lt(k, j)))))

# At one place this can come, in this order: 0 an offer, 1 the step ends with it, 2 the call goes on, 3 it gives its value to a frame with an offer,
# 4 the step ends since there is no answer, 5 the frame goes on. A call that evaluates a finished value takes no step of Flow from 2 to 3
def Now.stage(c: Sa.Now, rs: List<&2, Sa.Row>) -> Nat:
  match c rs:
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      3n
    case Sa.Now.give{_} _:
      5n
    case Sa.Now.call{_} _:
      2n

def Runs.far(p: Sa.Place, c: Sa.Now, rs: List<&2, Sa.Row>) -> Far:
  match p:
    case Sa.Place{t, m, _, _, _, _}:
      Far{t, m, Now.stage(c, rs)}

# just before an offer
def Offers.far(p: Sa.Place) -> Far:
  match p:
    case Sa.Place{t, m, _, _, _, _}:
      Far{t, m, 0n}

# in the cut of a frame
def Cuts.far(p: Sa.Place) -> Far:
  match p:
    case Sa.Place{t, m, _, _, _, _}:
      Far{t, m, 5n}

# between two steps. After a request the program is at the start of the next turn
def Rests.far(p: Sa.Place, s: Sa.Rest) -> Far:
  match p s:
    case Sa.Place{t, _, _, _, _, _} Sa.Rest.new{}:
      Far{t, 0n, 0n}
    case Sa.Place{t, _, _, _, _, _} Sa.Rest.asked{_}:
      Far{1n+t, 0n, 0n}
    case Sa.Place{t, m, _, _, _, _} Sa.Rest.offered{_}:
      Far{t, m, 1n}
    case Sa.Place{t, m, _, _, _, _} Sa.Rest.waits{_}:
      Far{t, m, 4n}

# How a stretch of a main ends
# ----------------------------

# what the row and the end of a main need of its program
def Main.made(~memory: Rt.Layout, +q: Fs.Prog) -> Ms.Built:
  Ms.Built{memory, Nm.Prog.names(q), Tu.pays()}

# r is the main of the program of run, src is its program in the low language, and its memory has max pages. Nothing is known of what the engine gives
def Main.is_of(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run) -> Data:
  match run:
    case Ro.Run{+q, +p, +i, +rs}:
      Gc.And(Gc.And(Run.good(~limits, Ro.Run{q, p, i, rs}), {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}),
        Gc.And({r == Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max) : Sa.Role}, Gc.And(Rf.Role.fine(r), Gc.And(Ms.Main.built(Main.made(~memory, q), names, r), Me.Main.fits(r, Ro.Run{q, p, i, rs}, Tu.pays())))))

# a value for a frame is Now.give, also when the frame has an offer. Call.done is the value of the turn, so no frame waits then
def Now.is_placed(c: Sa.Now, rs: List<&2, Sa.Row>) -> Data:
  match c rs:
    case Sa.Now.call{Ss.Call.done{_}} Con{_, _}:
      Empty
    case _ _:
      Unit

# the program goes on with m steps, further than a
def Main.goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Sigma<Sa.Place, p => Sigma<Sa.Now, c => Sigma<List<&2, Sa.Row>, rs => Sigma<Ss.Go, o => Sigma<List<&2, Nt.Wd>, ws => Sigma<Ss.Here, h => Sigma<Nat, m =>
    {e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res} & Fuel(b, n, m) & Far.less(a, Runs.far(p, c, rs)) &
      Sa.Main.runs(r, run, p, c, rs, t, o, ws, h) & Now.is_placed(c, rs) & Th.Mines.right(run, Sa.Rows.mines(rs))>>>>>>>

# the cut of a frame goes on with m steps, further than a. j: its offer, whose value y is there
def Main.cut(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Sigma<Sa.Place, p => Sigma<Fl.Val, v => Sigma<Fl.Val, y => Sigma<Fl.Frame, f => Sigma<Sa.Held, j => Sigma<List<&2, Sa.Row>, rs => Sigma<Ss.Go, o => Sigma<List<&2, Nt.Wd>, ws => Sigma<Ss.Here, h => Sigma<Nat, m =>
    {e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res} & Fuel(b, n, m) & Far.less(a, Cuts.far(p)) &
      Sa.Main.cuts(r, run, p, v, y, f, j, rs, t, o, ws, h) & Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs}))>>>>>>>>>>

# the main waits for the next row, further than a
def Main.left(+r: Sa.Role, +run: Ro.Run, +a: Far, +h: Ss.Here) -> Ro.Talk -> Type:
  t => Sigma<Sa.Place, p => Sigma<Sa.Rest, s => Sigma<List<&2, Sa.Row>, rs => Far.less(a, Rests.far(p, s)) & Sa.Main.between(r, run, t, p, s, rs, h) & Th.Mines.right(run, Sa.Rows.mines(rs))>>>

# the message w is right with any program g beside the state: what it says is in the memory
def Main.tells(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +e: Nt.Res) -> Type:
  Sigma<Ro.Tell, w => Sigma<Ss.Here, h => Says(w, Ss.Here.state(h), e) &
    (@+g: Nt.Program -> Ro.Tell.is_right(~Sa.Cell, ~Sa.Cell.read, w, run, True{}, names, Sa.Cell.at(Ss.Here.state(h), g), t, Main.left(r, run, a, h)))>>

def Main.halts(+run: Ro.Run, +t: Ro.Talk, +e: Nt.Res) -> Type:
  Sigma<Nt.State, z => Sigma<T.Bytes(), out => {e == Nt.Res.ret{Nt.Status.ok(), z} : Nt.Res} & {Nt.State.read(z) == Some{out} : Maybe<&2, T.Bytes()>} &
    (@+due: Bool -> Ro.End.is_right(Oc.Outcome.halt{Nil{}, out}, run, True{}, due, t))>>

# the step ends, or the source program is wrong
def Main.ends(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Either<Gc.Alt(Run.wrong(run), Ss.Ends.more(b, n, e)), Either<Gives.up(e), Either<Main.halts(run, t, e), Main.tells(names, r, run, t, a, e)>>>

# WHAT A STRETCH OF A MAIN COMES TO: the step ends, or the program goes on, also with a cut. t: the talk after the row; a: how far the main was
def Main.next(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Either<Main.ends(names, r, run, t, a, b, n, e), Either<Main.goes(r, run, t, a, b, n, e), Main.cut(r, run, t, a, b, n, e)>>

# 20: from the bytes to Rt.run
# ----------------------------

# FACT: the numbers of a main are small enough, for both targets: they have the same ones
def pays.fine() -> Oo.Fine(Tu.pays()):
  ({==}, {==})

# st is the state of a main before a step
def Main.before(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State) -> Data:
  Gc.Alt(Gc.And(Sa.Role.starts(memory, Ss.Fix.max(Sa.Role.fix(r)), True{}, run, t, st), Gc.And({s == Sa.Rest.new{} : Sa.Rest}, Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs))),
    Hp.Ex(Ss.Here, h => Gc.And({st == Ss.Here.state(h) : Nt.State}, Sa.Main.between(r, run, t, p, s, rs, h))))

# steps: also for the bytes of the row
def Main.enter.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+st: Nt.State -> Main.before(~memory, r, run, t, p, s, rs, st) -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+n: Nat ->
  Enters(Me.Role.funs(r), Ms.Role.y(r), ss, h => Ms.Main.steps(r, run, t, p, s, rs, h), steps(r)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))

# 13: after the row
# -----------------

# From Fun.act a main comes to a call of the program: the one that it had, the frame that waited for its value, or the first one of a
# turn (Turn.is_right of main_end_spec.bend has this case)
def Act.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+i: Maybe<&2, T.Bytes()> -> @+h: Ss.Here -> @+k: Ss.Here ->
  Ms.Main.acts(Main.made(~memory, Run.prog(run)), r, run, t, p, s, rs, i, h, k) -> Th.Mines.right(run, Sa.Rows.mines(rs)) ->
  @+n: Nat -> Main.next(names, r, run, t, Rests.far(p, s), steps(r), n, Role.call(r, b => Ma.Code.act(b), n, Nil{}, k))

# 10: a call of the program
# -------------------------

# the program makes the call c itself: it is no value for a frame with an offer, and no end of the turn
def Now.is_call(c: Sa.Now, rs: List<&2, Sa.Row>) -> Data:
  match c rs:
    case Sa.Now.call{Ss.Call.done{_}} _:
      Empty
    case Sa.Now.give{_} Nil{}:
      Empty
    case Sa.Now.give{_} Con{Sa.Row{_, Some{_}}, _}:
      Empty
    case _ _:
      Unit

# g is the cut of the frame function f, which has k values besides the one that it waits for, and mask says which of them go over
def Cuts.at(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn, +k: Nat, +mask: U32) -> Data:
  match cs:
    case Nil{}:
      Empty
    case Con{Cu.Cut{h, n, m, Fl.Block{u, _, _, _}}, rest}:
      Gc.Alt(Gc.And(Gc.And({h == f : Nt.Fn}, {u == g : Nt.Fn}), Gc.And({Nat.sub(n, 1n) == k : Nat}, {m == mask : U32})), Cuts.at(rest, f, g, k, mask))

# A block comes to a jump whose frame can wait: the program is at the call d with the frame f on top, which has no offer. ls: the words ws of this
# call, and what the offer needs: the function of d, the name of f, its mask, and the function g of its cut. o: what the run
# has there itself, at the place path after j steps, or the values that go over of a frame that gets stuck. With this offer the row of f is right. The block of
# the message can say another one, with a list of one value as this value
def Offer.at(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +d: Ss.Call, +f: Fl.Frame, +rs: List<&2, Sa.Row>, +path: Pa.Path, +j: Nat, +o: Pa.Offer, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r f:
    case Sa.Role{+x, +gs, +u, +s, +cs, +q} Fl.Frame{+fn, +vs}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(U32, name => Hp.Ex(U32, mask => Hp.Ex(Nt.Fn, g => Gc.And(
        {ls == List.append(&2, Nt.Wd, ws, [Nt.Wd.hdr{2n+List.length(&2, Nt.Wd, ws), Ss.Call.fn(d)}, S.Wd.u32(name), S.Wd.u32(mask), Nt.Wd.fun{g}]) : List<&2, Nt.Wd>},
        Gc.And(Gc.And(Ss.T(Sa.Call.ends_with_frames(d)), Gc.Lt(List.length(&2, Nt.Wd, ws), Ma.Args.most())), Gc.And(
          Gc.And(Gc.And({B.Names.fn(names, name) == Some{fn} : Maybe<&2, Nt.Fn>}, Cuts.at(cs, fn, g, Fl.Val.length(vs), mask)),
            Gc.And({o == Co.Row.offer(fn, vs, mask) : Pa.Offer}, Sa.Held.fine(cs, run, Fl.Frame{fn, vs}, Sa.Held{g, path, j, o, Th.Mine{o, Th.Now.open{}}}))),
          Sa.Main.runs(Sa.Role{x, gs, u, s, cs, q}, run, p, Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{fn, vs}, None{}}, rs}, t, Ss.Go.jump{Ss.Call.fn(d)}, ws, h))))))))

# its number: the functions of the writer of blocks come before it
def Offer.code(+run: Ro.Run, +b: Nat, +k: Nat) -> Nat:
  Ma.Code.offer(b, k, List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), Nm.Prog.names(Run.prog(run)), Bl.No())))

# the function that offers a call of k words
def Offer.run(+run: Ro.Run, +r: Sa.Role, +k: Nat, +m: Nat, +ls: List<&2, Nt.Wd>, h: Ss.Here) -> Nt.Res:
  Role.call(r, b => Offer.code(run, b, k), m, ls, h)

# the program is at an offer with m steps, further than a
def Main.offers(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Far, +b: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Sigma<Sa.Place, p => Sigma<Ss.Call, d => Sigma<Fl.Frame, f => Sigma<List<&2, Sa.Row>, rs => Sigma<Pa.Path, path => Sigma<Nat, j => Sigma<Pa.Offer, o => Sigma<List<&2, Nt.Wd>, ls => Sigma<Ss.Here, h => Sigma<Nat, m => Sigma<Nat, k =>
    {e == Offer.run(run, r, k, m, ls, h) : Nt.Res} & {List.length(&2, Nt.Wd, ls) == 4n+k : Nat} & Fuel(b, n, m) & Far.less(a, Offers.far(p)) &
      Offer.at(names, r, run, t, p, d, f, rs, path, j, o, ls, h) & Th.Mines.right(run, Sa.Rows.mines(rs))>>>>>>>>>>>

def Main.block.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+c: Sa.Now -> @+rs: List<&2, Sa.Row> -> Now.is_call(c, rs) -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Sa.Main.runs(r, run, p, c, rs, t, o, ws, h) -> Th.Mines.right(run, Sa.Rows.mines(rs)) ->
  @+n: Nat -> Either<Main.next(names, r, run, t, Runs.far(p, c, rs), steps(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))),
    Main.offers(names, r, run, t, Runs.far(p, c, rs), steps(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)))>

# Where the source program goes no further, and has no value either, the step ends
def Main.stuck.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+c: Sa.Now -> @+rs: List<&2, Sa.Row> -> Now.is_call(c, rs) -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Sa.Main.runs(r, run, p, c, rs, t, o, ws, h) -> {Step.is_lost(Ss.Call.step(Fs.Prog.blocks(Run.prog(run)), Sa.Now.on(c, Sa.Rows.real(rs)))) == True{} : Bool} ->
  @+n: Nat -> @+e: Nt.Res -> {e == Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res} -> Gc.Alt(Run.wrong(run), Gc.Alt(Ss.Ends.more(steps(r), n, e), Gives.up(e)))

# The cut of a frame comes to its hook, which gives the value of the offer to the frames that the block of the frame pushed
def Cut.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+v: Fl.Val -> @+y: Fl.Val -> @+f: Fl.Frame -> @+j: Sa.Held -> @+rs: List<&2, Sa.Row> -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Sa.Main.cuts(r, run, p, v, y, f, j, rs, t, o, ws, h) -> Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs})) ->
  @+n: Nat -> Main.next(names, r, run, t, Cuts.far(p), steps(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)))

# 14: an offer
# ------------

# The step ends with the note of a new offer, or the call goes on without one
def Offer.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+d: Ss.Call -> @+f: Fl.Frame -> @+rs: List<&2, Sa.Row> -> @+path: Pa.Path -> @+j: Nat -> @+o: Pa.Offer -> @+ls: List<&2, Nt.Wd> -> @+h: Ss.Here -> @+k: Nat -> {List.length(&2, Nt.Wd, ls) == 4n+k : Nat} ->
  Offer.at(names, r, run, t, p, d, f, rs, path, j, o, ls, h) -> Th.Mines.right(run, Sa.Rows.mines(rs)) ->
  @+n: Nat -> Main.next(names, r, run, t, Offers.far(p), steps(r), n, Offer.run(run, r, k, n, ls, h))

# 13: a value comes to a frame with an offer
# ------------------------------------------

# The main waits for the end of the offer, or it has it: then the frame goes on by itself or in its cut with the value of the offer
def Join.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+v: Fl.Val -> @+f: Fl.Frame -> @+j: Sa.Held -> @+rs: List<&2, Sa.Row> -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Sa.Main.runs(r, run, p, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}, t, o, ws, h) -> Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{j}}, rs})) ->
  @+n: Nat -> Main.next(names, r, run, t, Runs.far(p, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), steps(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)))

# 15: the turn ends
# -----------------

# End.is_right of main_end_spec.bend, in the words of this file. The bound is that of the value v
def Done.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+c: Sa.Now -> @+v: Fl.Val -> {Sa.Now.on(c, Nil{}) == Ss.Call.done{v} : Ss.Call} -> @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here ->
  Sa.Main.runs(r, run, p, c, Nil{}, t, o, ws, h) ->
  @+n: Nat -> Main.ends(names, r, run, t, Runs.far(p, c, Nil{}), Me.End.steps(max, v), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)))

# A helper
# ========
#
# us: calls that those of the talk can stand for (state.bend). Each law here is for one us, and Work.step.law for all of them.

# How far a helper is in a step
# -----------------------------

# q: how many calls wait, k: 0 while a call runs, 1 between two calls, 2 at the end; i: the steps of the call that runs
type Near is Data:
  Near{q: Nat, k: Nat, i: Nat}

def Near.less(a: Near, b: Near) -> Data:
  match a b:
    case Near{+q, +k, +i} Near{+p, +l, +j}:
      Gc.Alt(Gc.Lt(p, q), Gc.And({q == p : Nat}, Gc.Alt(Gc.Lt(k, l), Gc.And({k == l : Nat}, Gc.Lt(i, j)))))

def Runs.near(+qs: Th.Nexts(), +i: Nat) -> Near:
  Near{List.length(&2, Th.Next, qs), 0n, i}

def Idle.near(+qs: Th.Nexts()) -> Near:
  Near{List.length(&2, Th.Next, qs), 1n, 0n}

def Last.near(+qs: Th.Nexts()) -> Near:
  Near{List.length(&2, Th.Next, qs), 2n, 0n}

# Between two calls
# -----------------

# what this step counts: the calls that are done, and the collections. Base.at comes with a call
def Idle.counts(+ds: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  +n = List.length(&2, Th.Call, ds)
  Gc.And(Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Lt(n, Wo.Done.most())), Hp.Ex(Nat, i => Gc.And(Sa.Low.at(h, Wo.Turns.at(), i), Gc.Lt(i, Wo.Turns.most()))))

# the calls ds are done, with the values vs, and no call runs: at Fun.next
def Work.idle(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +u, +s, +cs, +q}:
      Gc.And(Sa.Work.keeps(Sa.Role{x, gs, u, s, cs, q}, t, Nil{}, ds, qs, h), Gc.And(Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))), Gc.And(Ss.Here.tight(x, h), Gc.And(Idle.counts(ds, h), Sa.Work.talk(t))))))

# the step ends: at Fun.finish with the word w of the stop c
def Work.last(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +w: Nt.Wd, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +u, +s, +cs, +q}:
      +n = List.length(&2, Th.Call, ds)
      Gc.And(Gc.And(Sa.Work.keeps(Sa.Role{x, gs, u, s, cs, q}, t, run, ds, qs, h), Sa.Stop.fine(run, c, cs, Ss.Fix.bs(x), us)), Gc.And(Sa.Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))), Gc.And(Gc.And(Ss.Here.tight(x, h), Ss.Here.holds(h, Sa.Stop.tree(u, c), w)),
          Gc.And(Gc.And(Sa.Low.at(h, Wo.Done.at(), n), Gc.Le(n, Wo.Done.most())), Sa.Work.talk(t))))))

# How a stretch of a helper ends
# ------------------------------

# a call runs with m steps, further than a
def Work.goes(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Hp.Ex(Nat, i => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, Th.Call>, ds => Hp.Ex(List<&2, Maybe<&2, Fl.Val>>, vs => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Ss.Go, g => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m =>
    Gc.And({e == Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Gc.And(Fuel(b, n, m), Gc.And(Near.less(a, Runs.near(qs, i)), Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)))))))))))))))

# the hook gets no value of the call that runs, which could not be read
def Work.refused(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Hp.Ex(List<&2, Th.Call>, ds => Hp.Ex(List<&2, Maybe<&2, Fl.Val>>, vs => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Ss.Go, g => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m =>
    Gc.And({e == Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Gc.And(Fuel(b, n, m), Gc.And(Near.less(a, Runs.near(qs, 0n)), Sa.Work.refuses(r, t, us, k, o, ds, vs, qs, g, ws, h)))))))))))))

# no call runs
def Work.idles(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(List<&2, Th.Call>, ds => Hp.Ex(List<&2, Maybe<&2, Fl.Val>>, vs => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m =>
    Gc.And({e == Role.call(r, u => Wo.Code.next(u), m, Nil{}, h) : Nt.Res}, Gc.And(Fuel(b, n, m), Gc.And(Near.less(a, Idle.near(qs)), Work.idle(r, t, us, ds, vs, qs, h)))))))))

# the step comes to its message
def Work.closes(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(List<&2, Th.Call>, run => Hp.Ex(Sa.Stop, c => Hp.Ex(List<&2, Th.Call>, ds => Hp.Ex(List<&2, Maybe<&2, Fl.Val>>, vs => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m =>
    Gc.And({e == Role.call(r, u => Wo.Code.finish(u), m, [w], h) : Nt.Res}, Gc.And(Fuel(b, n, m), Gc.And(Near.less(a, Last.near(qs)), Work.last(r, t, us, run, c, ds, vs, qs, w, h))))))))))))

# WHAT A STRETCH OF A HELPER COMES TO, for the calls us: one of them is wrong, or the step ends or goes on. a: how far the helper was
def Work.next(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(Gives.up(e), Gc.Alt(Work.goes(r, t, us, a, b, n, e), Gc.Alt(Work.refused(r, t, us, a, b, n, e), Gc.Alt(Work.idles(r, t, us, a, b, n, e), Work.closes(r, t, us, a, b, n, e)))))))

# 20: from the bytes to Rt.run
# ----------------------------

# r is the helper of the program of run, src is its program in the low language, and its memory has max pages
def Work.is_of(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run) -> Data:
  match run:
    case Ro.Run{+q, +p, +i, +rs}:
      Gc.And(Gc.And(Run.good(~limits, Ro.Run{q, p, i, rs}), {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}),
        Gc.And({r == Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max) : Sa.Role}, Gc.And(Rf.Role.fine(r), Ws.Work.built(memory, Nm.Prog.names(q), names, r))))

# st is the state of a helper before a step, for the calls us
def Work.before(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +st: Nt.State) -> Data:
  Gc.Alt(Gc.And(Sa.Role.starts(memory, Ss.Fix.max(Sa.Role.fix(r)), False{}, run, t, st), {us == Nil{} : Ro.Table(Pa.Offer)}), Gc.And(Sa.Work.talk(t), Sa.Work.is_at(r, t, st, us)))

def Work.enter.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+st: Nt.State -> Work.before(~memory, r, run, t, us, st) -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+n: Nat ->
  Enters(Me.Role.funs(r), Ms.Role.y(r), ss, h => Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Sa.Stop, c => Hp.Ex(Th.Nexts(), qs => Ws.Work.steps(r, t, us, js, c, qs, h)))),
    steps(r)(By.len(Ro.Says.bytes(ss))), n, Nt.Program.turn(n, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st))

# 17: a helper goes on
# --------------------

# after the row no call is done, and none runs: this is what Fun.next needs
def Rest.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+qs: Th.Nexts() -> @+h: Ss.Here -> @+k: Ss.Here -> Ws.Work.goes(r, t, us, Nil{}, Sa.Stop.none{}, qs, h, k) ->
  Work.idle(r, t, us, Nil{}, Nil{}, qs, k)

# a stop that left a cell for the function that goes on
def Stop.has_cell(c: Sa.Stop) -> Data:
  match c:
    case Sa.Stop.none{}:
      Empty
    case Sa.Stop.next{}:
      Unit
    case Sa.Stop.refused{}:
      Unit
    case Sa.Stop.at{_}:
      Unit

# the stop c goes on. t: the new talk. us: the calls of the old one, where this call is too. After Stop.none a new call can start, which need not be one
# of us: Rest.law and Next.law have that stop, with the calls of the new talk
def Go.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+js: List<&2, Th.Call> -> @+c: Sa.Stop -> Stop.has_cell(c) -> @+qs: Th.Nexts() -> @+h: Ss.Here -> @+k: Ss.Here -> Ws.Work.goes(r, t, us, js, c, qs, h, k) ->
  @+n: Nat -> @+e: Nt.Res -> Ws.Starts(r, c, k, n, e) -> Work.next(r, t, us, Near{1n+List.length(&2, Th.Next, qs), 0n, 0n}, steps(r), n, e)

# Fun.next: the next call that somebody needs starts, or there is none and the step ends. A call that could not be read comes to the hook (Work.refused)
def Next.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> Sa.Works.same(Sa.Talk.work(t), us) -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+h: Ss.Here ->
  Work.idle(r, t, us, ds, vs, qs, h) -> @+n: Nat -> Work.next(r, t, us, Idle.near(qs), steps(r), n, Role.call(r, u => Wo.Code.next(u), n, Nil{}, h))

# the hook gets the value of the call that runs: the call is done. With a value that is no term one of us is wrong (Sa.Works.wrong)
def Reply.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+k: U32 -> @+o: Pa.Offer -> @+i: Nat -> @+v: Fl.Val -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() ->
  @+g: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h) ->
  @+n: Nat -> Work.next(r, t, us, Runs.near(qs, i), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)))

# or it gets none, for a call that could not be read
def Refuse.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+k: U32 -> @+o: Pa.Offer -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() ->
  @+g: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Sa.Work.refuses(r, t, us, k, o, ds, vs, qs, g, ws, h) ->
  @+n: Nat -> Work.next(r, t, us, Runs.near(qs, 0n), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)))

# 11: a call of the program in a helper
# -------------------------------------

# c is not the hook with a value: Reply.law has that one
def Call.is_own(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case Ss.Call.block{+f, _, _, _}:
      {Nt.Fn.is_eq(f, Cu.Hook.fn()) == False{} : Bool}
    case Ss.Call.eval{_, _}:
      Unit
    case Ss.Call.apply{_, _, _, _}:
      Unit
    case Ss.Call.call{_, _, _, _, _}:
      Unit

# The call c comes to the next call after some steps of Flow. Or the step ends after a collection, with the words of the next call
def Work.block.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+k: U32 -> @+o: Pa.Offer -> @+i: Nat -> @+c: Ss.Call -> Call.is_own(c) -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() ->
  @+g: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h) ->
  @+n: Nat -> Work.next(r, t, us, Runs.near(qs, i), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)))

# Where Flow goes no further the step ends too. The states of Flow do not say it: a run of Flow that is stuck stays stuck for any number of steps. A
# function that asks for room first can close the step, and the next step gets stuck
def Stuck.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+k: U32 -> @+o: Pa.Offer -> @+i: Nat -> @+c: Ss.Call -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() ->
  @+g: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h) -> {Step.is_next(Ss.Call.step(Ss.Fix.bs(Sa.Role.fix(r)), c)) == False{} : Bool} ->
  @+n: Nat -> @+e: Nt.Res -> {e == Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res} -> Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(steps(r), n, e), Gc.Alt(Gives.up(e), Work.closes(r, t, us, Runs.near(qs, i), steps(r), n, e))))

# 18: the message of a helper
# ---------------------------

def Calls.tickets(ds: List<&2, Th.Call>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Th.Call{k, _}, rest}:
      Con{k, Calls.tickets(rest)}

# the talk after the call k has ended (Told.ready and Told.none)
def Talk.ended(t: Ro.Talk, +k: U32) -> Ro.Talk:
  match t:
    case Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked}

def Talk.ends(ks: List<&2, U32>, t: Ro.Talk) -> Ro.Talk:
  match ks:
    case Nil{}:
      t
    case Con{+k, rest}:
      Talk.ends(rest, Talk.ended(t, k))

def Talk.with(t: Ro.Talk, s: Ro.Sent) -> Ro.Talk:
  match t s:
    case Ro.Talk{got, _, _, wait, open, work, rest, asked} Ro.Sent{sent, lent}:
      Ro.Talk{got, sent, lent, wait, open, work, rest, asked}

# the note n for the call with the ticket k, which gave v: the block has a value that looks like v in memory. Or there is no value
def Note.tells(n: Ro.Note, +k: U32, v: Maybe<&2, Fl.Val>, s: Ro.Sent) -> Data:
  match n v s:
    case Ro.Note.ready{+j, +at} Some{+u} Ro.Sent{+sent, _}:
      Gc.And({j == k : U32}, Hp.Ex(Fl.Val, w => Gc.And({Ro.Item.value(Ro.Table.get(~B.Item, sent, at)) == Some{w} : Maybe<&2, Fl.Val>}, Gc.And(Ss.T(Fl.Val.is_term(w)), Sa.Level.same(w, u)))))
    case Ro.Note.none{+j} _ _:
      {j == k : U32}
    case _ _ _:
      Empty

# one note for each call. The first one comes first
def Notes.tell(ns: List<&2, Ro.Note>, ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +s: Ro.Sent) -> Data:
  match ns ds vs:
    case Nil{} Nil{} Nil{}:
      Unit
    case Con{n, more} Con{Th.Call{+k, _}, rest} Con{v, us}:
      Gc.And(Note.tells(n, k, v, s), Notes.tell(more, rest, us, s))
    case _ _ _:
      Empty

# the low words but the first one, and the slots, are those of h. The first one says where the message is
def Low.same(+r: Sa.Role, h: Ss.Here, z: Nt.State) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      +k = Nat.sub(Rt.Layout.start(Ms.Role.y(r)), 1n)
      {Hp.Mem.words(k, Gc.State.mem(z), 1n) == Hp.Mem.words(k, m, 1n) : List<&2, Nt.Wd>}

# WHAT THE MESSAGE OF A HELPER SAYS, for the calls us: each call of ds has a note, whose value is the one that this call gives, and the helper is right
# for the calls that are left. prog: the program beside the state
def Work.tells(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +h: Ss.Here, +e: Nt.Res) -> Data:
  +ks = List.reverse(&2, U32, Calls.tickets(ds))
  Hp.Ex(List<&2, Ro.Entry>, es => Hp.Ex(List<&2, Ro.Note>, ns => Hp.Ex(Ro.Sent, s => Hp.Ex(Nt.State, z => Gc.And(Gc.And(Says(Ro.Tell{es, ns, Ro.Last.go{}}, z, e), Low.same(r, h, z)),
    Gc.And({Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, names, Sa.Cell.at(z, prog), Some{Ro.Talk.sent(t)}) == Some{s} : Maybe<&2, Ro.Sent>},
      Gc.And(Notes.tell(ns, List.reverse(&2, Th.Call, ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), s), Sa.Work.is_at(r, Talk.ends(ks, Talk.with(t, s)), z, Ro.Table.cut(~Pa.Offer, ks, us)))))))))

def Finish.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+js: List<&2, Th.Call> -> @+c: Sa.Stop -> @+ds: List<&2, Th.Call> -> @+vs: List<&2, Maybe<&2, Fl.Val>> -> @+qs: Th.Nexts() -> @+w: Nt.Wd -> @+h: Ss.Here ->
  Work.last(r, t, us, js, c, ds, vs, qs, w, h) -> @+n: Nat -> @+e: Nt.Res -> {e == Role.call(r, u => Wo.Code.finish(u), n, [w], h) : Nt.Res} ->
  Gc.Alt(Ss.Ends.more(steps(r), n, e), Gc.Alt(Gives.up(e), Work.tells(names, Rup.Source.program(~memory, src), r, t, us, ds, vs, h, e)))

# Facts of the source program
# ===========================

# the source program is never wrong
def Safe.law(~limits: Cfg.Limits) -> Type:
  @+run: Ro.Run -> Run.good(~limits, run) -> Run.wrong(run) -> Empty

# a call that a run needs is never wrong for a helper (never.bend)
def Never.law(~limits: Cfg.Limits) -> Type:
  Nv.Never(~limits)

# What a call gives in a helper it gives in the source program too: v is the value of the call t for all frames that it is safe with. Told.ready of role.bend asks for it
def Answer.law(~limits: Cfg.Limits) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) -> @+path: Pa.Path -> @+k: Nat -> @+t: Pa.Offer ->
  {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>} -> @+g: Nt.Fn -> Nv.Is.cut(q, g, t) -> @+m: Nat -> @+v: Fl.Val ->
  {Nv.Helper.at(~limits, q, g, t, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step} ->
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, Fs.Prog.blocks(q), t) == Some{b} : Maybe<&2, Nc.Beside>} &
    (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(Fs.Prog.blocks(q), b, f, fs) -> Nc.Beside.gives(Fs.Prog.blocks(q), b, v))>

# a number of steps for each session that comes to a trace. It can use the proof that the session does
def Bounds(~limits: Cfg.Limits) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
  @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Nat

# in a helper each call that the run of this session needs ends in so many steps
def Ends.law(~limits: Cfg.Limits, ~bound: Bounds(~limits)) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
  @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  @+u: Pa.Offer -> Nv.Real(q, i, rs, u) -> @+g: Nt.Fn -> Nv.Is.cut(q, g, u) -> {Step.is_next(Nv.Helper.at(~limits, q, g, u, bound(q, p, i, rs, good, ns, tr, gives))) == False{} : Bool}

# THE KINDS OF THE VALUES of a program of a book: each level of a frame of its run is a term or a list of terms, and what the helper of a call that the
# run has itself gives to its hook is a term
def Kinds.law(~limits: Cfg.Limits) -> Type:
  (@+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) ->
    @+path: Pa.Path -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+gs: Nc.Holes() -> {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, gs}} : Maybe<&2, Pa.Place>} -> Ss.T(Sa.Levels.are_kinds(vs))) &
  (@+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) ->
    @+u: Pa.Offer -> Nv.Real(q, i, rs, u) -> @+g: Nt.Fn -> Nv.Is.cut(q, g, u) -> @+m: Nat -> @+v: Fl.Val ->
    {Nv.Helper.at(~limits, q, g, u, m) == Ss.Call.step(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.call{})), Ss.Give.call(v, [Sa.Hook.frame()])) : Fl.Step} -> Ss.T(Fl.Val.is_term(v)))

# with b steps the turn that comes after asked ends
def Turns.end(+b: Nat, r: Ro.Run) -> Type:
  match r:
    case Ro.Run{+q, _, +i, +rs}:
      @+t: Nat -> @+n: Nat -> @+us: List<&2, T.Bytes()> -> @+asked: List<&2, T.Bytes()> -> @+k: Maybe<&2, Fl.Val> -> @+j: T.Bytes() -> Sa.Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j) ->
      {Fs.Flow.turn(b, Fs.Prog.blocks(q), k, j) == Fs.Turn.more{} : Fs.Turn} -> Empty

# each turn of the source program is one of its session (turns_gives.bend: halts and asks)
def Told.law(~limits: Cfg.Limits) -> Type:
  @+run: Ro.Run -> Run.good(~limits, run) -> Me.Told(run)

# and with a trace each turn ends in so many steps (turns_gives.bend: back)
def Turns.law(~limits: Cfg.Limits, ~bound: Bounds(~limits)) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+good: Run.good(~limits, Ro.Run{q, p, i, rs}) -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace ->
  @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Turns.end(bound(q, p, i, rs, good, ns, tr, gives), Ro.Run{q, p, i, rs})

# A step of a main
# ================

# the step need not come to its end. Or the session has a trace, and the fuel f is enough: steps says how much for the role, the run, the bound
# of Turns.law and the bytes of the row. most: how many bytes its message has at most
def Main.paid(~limits: Cfg.Limits, ~bound: Bounds(~limits), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat) -> Data:
  match due run:
    case Ro.Due{False{}, _, _, _} _:
      Unit
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs}:
      Gc.And(Gc.Le(most(r), m), Hp.Ex(Run.good(~limits, Ro.Run{q, p, i, rs}), good => Hp.Ex(List<&2, Nat>, ns => Hp.Ex(Sn.Session.Trace, tr => Hp.Ex({Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, e =>
        Gc.Le(steps(r)(Ro.Run{q, p, i, rs})(bound(q, p, i, rs, good, ns, tr, e))(long), f))))))

# the main after its step, with the same program, further than a
def Main.stays(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +prog: Nt.Program, +a: Far) -> Sa.Cell -> Ro.Talk -> Type:
  y => +u => Sigma<Nt.State, st => Sigma<Sa.Place, p => Sigma<Sa.Rest, s => Sigma<List<&2, Sa.Row>, rs => {y == Sa.Cell.at(st, prog) : Sa.Cell} & Far.less(a, Rests.far(p, s)) &
    Main.before(~memory, r, run, u, p, s, rs, st) & Th.Mines.right(run, Sa.Rows.mines(rs))>>>>

# WHAT A STEP OF A MAIN OWES: for each right row its pulse is right, and it stands for the new talk
def Main.step.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bound: Bounds(~limits), ~steps: Sa.Role -> Ro.Run -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+st: Nt.State -> Main.before(~memory, r, run, t, p, s, rs, st) -> Th.Mines.right(run, Sa.Rows.mines(rs)) ->
  @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> -> {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(run, cs) ->
  @+due: Ro.Due -> @+f: Nat -> Main.paid(~limits, ~bound, ~steps, ~most, due, r, run, Ro.size(Ro.Says.bytes(ss)), f) ->
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st), Sa.Cell.at(st, Rup.Source.program(~memory, src))), run, True{}, due, names, u,
    Main.stays(~memory, r, run, Rup.Source.program(~memory, src), Rests.far(p, s)))

# A step of a helper
# ==================
#
# What the laws of its stretches give together, for all calls that those of the talk can stand for. Ends.law and Never.law come in here: they hold
# for the calls that the run has itself, and one of the lists of Work.state has all of these.

# the step need not come to its end. Or the session has a trace, and the fuel f is enough: steps says how much for the role, the bound of Ends.law,
# and the bytes of the row. most: how many bytes its message has at most
def Work.paid(~limits: Cfg.Limits, ~bound: Bounds(~limits), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat) -> Data:
  match due run:
    case Ro.Due{False{}, _, _, _} _:
      Unit
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs}:
      Gc.And(Gc.Le(most(r), m), Hp.Ex(Run.good(~limits, Ro.Run{q, p, i, rs}), good => Hp.Ex(List<&2, Nat>, ns => Hp.Ex(Sn.Session.Trace, tr => Hp.Ex({Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, e =>
        Gc.Le(steps(r)(bound(q, p, i, rs, good, ns, tr, e))(long), f))))))

# How many steps are enough for a step of a helper with q calls that wait or run. Each one ends after z steps of Flow (Ends.law). The rest are the
# bounds of the stretches: enter (with the row), go, next, block, hook (Reply.law and Refuse.law) and finish
def Work.fuel(+enter: Nat, +go: Nat, +next: Nat, +block: Nat, +hook: Nat, +finish: Nat, +q: Nat, +z: Nat) -> Nat:
  Nat.add(enter, Nat.add(go, Nat.add(finish, Nat.mul(1n+q, Nat.add(next, Nat.add(hook, Nat.mul(1n+z, block)))))))

# the helper after its step, with the same program
def Work.stays(~memory: Rt.Layout, +r: Sa.Role, +run: Ro.Run, +prog: Nt.Program) -> Sa.Cell -> Ro.Talk -> Type:
  y => +u => Sigma<Nt.State, st => {y == Sa.Cell.at(st, prog) : Sa.Cell} & Sa.Work.state(memory, r, run, u, st)>

# WHAT A STEP OF A HELPER OWES: for each right row its pulse is right, and it stands for the new talk
def Work.step.law(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bound: Bounds(~limits), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Work.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+st: Nt.State -> Sa.Work.state(memory, r, run, t, st) ->
  @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> -> {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(run, cs) ->
  @+due: Ro.Due -> @+f: Nat -> Work.paid(~limits, ~bound, ~steps, ~most, due, r, run, Ro.size(Ro.Says.bytes(ss)), f) ->
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st), Sa.Cell.at(st, Rup.Source.program(~memory, src))), run, False{}, due, names, u,
    Work.stays(~memory, r, run, Rup.Source.program(~memory, src)))

# What follows
# ============

# the program src in the low language, on a memory with max pages, and the answers oks of the engine
def First(~memory: Rt.Layout, +src: Rup.Source, +max: Nat, +oks: List<&2, Bool>) -> Sa.Cell:
  Sa.Cell{Rup.Source.program(~memory, src), Gc.Start.state(memory, max, oks)}

def Goes(+n: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +names: B.Names, +x: Sa.Cell, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~Sa.Cell, ~Pd.look, ~Pd.drive, ~Re.Reach.never{}, ~Re.Reach.never{}, n, r, main, due, names, x, t)

def Max.fits(~memory: Rt.Layout, +max: Nat) -> Data:
  Gc.And(Gc.Le(Rt.Layout.pages(memory), max), Gc.Le(max, U32.to_nat(Gc.Pages.most())))

# P3 AND P4: THE ROLE src IS RIGHT IN THE LOW LANGUAGE, WITH THE ANSWERS OF THE HOST IN EACH STEP (paged.bend)
def Role.safe(~memory: Rt.Layout, +src: Rup.Source, +main: Bool, +names: B.Names, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+n: Nat -> @+max: Nat -> Max.fits(~memory, max) -> @+oks: List<&2, Bool> ->
  Goes(n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, names, First(~memory, src, max, oks), Ro.Talk.new(main, rs))

# P5: AND IT COMES TO ITS END, WITH ONE FUEL FOR ALL ENGINES WITH max PAGES
def Role.ends(~memory: Rt.Layout, +src: Rup.Source, +main: Bool, +names: B.Names, +q: Fs.Prog, +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+max: Nat -> Max.fits(~memory, max) ->
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+oks: List<&2, Bool> -> {Nat.is_le(steps, n) == True{} : Bool} ->
    Goes(n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, names, First(~memory, src, max, oks), Ro.Talk.new(main, rs))>>>

# THE MAIN LAWS: the roles of the program q of a book, which read and write blocks with the names of q, are right
def Main.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+q: Fs.Prog -> @+p: T.Bytes() -> Run.good(~limits, Ro.Run{q, p, Nil{}, Nil{}}) -> {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>} ->
  Role.safe(~memory, src, True{}, Ns.Names.law(Nm.Prog.names(q)), q, p) & Role.ends(~memory, src, True{}, Ns.Names.law(Nm.Prog.names(q)), q, p)

def Work.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+q: Fs.Prog -> @+p: T.Bytes() -> Run.good(~limits, Ro.Run{q, p, Nil{}, Nil{}}) -> {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>} ->
  Role.safe(~memory, src, False{}, Ns.Names.law(Nm.Prog.names(q)), q, p) & Role.ends(~memory, src, False{}, Ns.Names.law(Nm.Prog.names(q)), q, p)

# What Prog.main and Prog.worker give is what the laws of the stretches ask for
def Main.built.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> Run.good(~limits, Ro.Run{q, p, i, rs}) -> {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>} ->
  Main.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(q)), Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), Ro.Run{q, p, i, rs})

def Work.built.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+q: Fs.Prog -> @+p: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> Run.good(~limits, Ro.Run{q, p, i, rs}) -> {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>} ->
  Work.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(q)), Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), Ro.Run{q, p, i, rs})

# In the memory of the WASM target
# --------------------------------

def One(r: Sa.Role) -> Nat:
  1n

def Two(r: Sa.Role) -> Nat -> Nat:
  k => k

def Three(r: Sa.Role) -> Nat -> Nat -> Nat:
  k => _ => k

def Four(r: Sa.Role) -> Ro.Run -> Nat -> Nat -> Nat:
  _ => k => _ => k

def None.bound() -> Bounds(~Tune.limits()):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => 0n

# the laws, written out: the solver takes no template that nothing uses
def Wasm.main() -> Type:
  Main.enter.law(~Tune.layout(), ~Tune.limits(), ~(r => Two(r))) & Act.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Main.block.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Main.stuck.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Cut.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) &
    Offer.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Join.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Done.law(~Tune.layout(), ~Tune.limits()) &
    Main.built.law(~Tune.layout(), ~Tune.limits()) & Main.law(~Tune.layout(), ~Tune.limits())

def Wasm.work() -> Type:
  Work.enter.law(~Tune.layout(), ~Tune.limits(), ~(r => Two(r))) & Rest.law(~Tune.layout(), ~Tune.limits()) & Go.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Next.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) &
    Reply.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Refuse.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Work.block.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Stuck.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) & Finish.law(~Tune.layout(), ~Tune.limits(), ~(r => One(r))) &
    Work.built.law(~Tune.layout(), ~Tune.limits()) & Work.law(~Tune.layout(), ~Tune.limits())

def Wasm.facts() -> Type:
  Safe.law(~Tune.limits()) & Never.law(~Tune.limits()) & Answer.law(~Tune.limits()) & Ends.law(~Tune.limits(), ~None.bound()) & Kinds.law(~Tune.limits()) & Told.law(~Tune.limits()) & Turns.law(~Tune.limits(), ~None.bound()) &
    Main.step.law(~Tune.layout(), ~Tune.limits(), ~None.bound(), ~(r => Four(r)), ~(r => One(r))) & Work.step.law(~Tune.layout(), ~Tune.limits(), ~None.bound(), ~(r => Three(r)), ~(r => One(r)))
