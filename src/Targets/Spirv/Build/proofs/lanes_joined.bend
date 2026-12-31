# A call beside is not wrong after Select's join, when it is not wrong before
# ===========================================================================
#
# A helper lane is in the middle of a run of the program, so the laws of Select, which go from the start of a turn, do not reach it. Each fact here goes from any step,
# any call or any value that comes to any frames, for p as Drive makes it (Js.Raw(p)) and as Select compiles it (Js.New(~limits, p)).
# For the last two parts of Right in lanes_jump_tasks.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Recode/proofs/end.bend as Re
import ../../../../Compiler/Recode/proofs/turn.bend as Rt
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_tail.bend as Ta
import ../../../../Compiler/Select/proofs/join_turn.bend as Jt
import ../../../../Compiler/Select/proofs/join_turns.bend as Ju
import ../../../../Compiler/Select/proofs/lanes_calls.bend as Ca
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/roles/proofs/value_joined.bend as Vj
import ../../../shared/roles/proofs/joined_call.bend as Jc
import ../../tuning.bend as Tune

def Bs() -> Data:
  List<&2, Fl.Block>

# no run from the step s is wrong
def Never(+bs: Bs(), +s: Fl.Step) -> Type:
  @+n: Nat -> {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step} -> Empty

# From p to what Select compiles
# ------------------------------

def never.else(+bs: Bs(), +s: Fl.Step, never: Never(bs, s), h: Vj.Else(bs, s, bs, s, Fl.Step.wrong{})) -> Empty:
  match h:
    case Inl{Tuple{+n, e}}:
      never(n)(e)
    case Inr{Tuple{+n, e}}:
      never(n)(e)

def never.same(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.Step, +t: Fl.Step, z: Vj.Same(~limits, p, s, u, t), never: Never(Js.Raw(p), s)) -> Never(Js.New(~limits, p), t):
  +n => e => never.else(Js.Raw(p), s, never, Vj.new.raw(~limits, p, s, u, t, Fl.Step.wrong{}, {==}, z, (n, e)))

# FACT: from one step in both
def at(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, never: Never(Js.Raw(p), s)) -> Never(Js.New(~limits, p), s):
  never.same(~limits, p, s, s, s, Vj.same.at(~limits, p, ok, s), never)

# FACT: from a value that comes to frames
def ret(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), v, fs))) -> Never(Js.New(~limits, p), Fl.Step.ret(Js.New(~limits, p), v, fs)):
  never.same(~limits, p, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs), Vj.same.ret(~limits, p, ok, v, fs), never)

# FACT: from a call
def call(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, never: Never(Js.Raw(p), Ss.Call.step(Js.Raw(p), c))) -> Never(Js.New(~limits, p), Ss.Call.step(Js.New(~limits, p), c)):
  never.same(~limits, p, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.Mid(~limits, p), c), Ss.Call.step(Js.New(~limits, p), c), Jc.same.call(~limits, p, ok, c), never)

# The call beside of an offer
# ---------------------------

def wrong.no(+bs: Bs(), +s: Fl.Step, never: Never(bs, s), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}>) -> Empty:
  (+n, e) = h
  never(n)(e)

def needs.start(+bs: Bs(), +b: Nc.Beside, +r: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, need: Fo.Needed(bs, Fl.Frame{f, vs}, x, b, r, fs)) -> Ca.Reaches(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, fs}), Fo.Beside.start_of(r, fs)):
  (s, _) = need
  s

# FACT: the code of a call beside is that of a block after the join. It is not wrong on all frames, when there are frames on which the blocks of p run it with no wrong step
def beside(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +b: Nc.Beside, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})), w: Fo.Beside.is_wrong(Js.New(~limits, p), b)) -> Empty:
  wrong.no(Js.New(~limits, p), Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), at(~limits, p, ok, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), never), w(f)(fs))

# FACT: from any state of a run that is not wrong, the state after n steps is not wrong
def after(+bs: Bs(), +s: Fl.Step, +t: Fl.Step, +n: Nat, +e: {Fl.State.run(n, bs, s) == t : Fl.Step}, never: Never(bs, s)) -> Never(bs, t):
  +m => h => never(Nat.add(n, m))(Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), Fl.Step.wrong{}, Rf.run.add(n, m, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, e) : {Fl.State.run(m, bs, _) == Fl.Step.wrong{} : Fl.Step}; h)))

# an offer of the frame Frame{f, vs}, with the call b beside. x: any value that may come to the frame
def offer.like(+x: Fl.Val, +vs: Fl.Val, +i: Nat, +o: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) == Fl.Val.at(Fl.Val.con{x, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, 0n) == Fl.Val.at(Fl.Val.con{x, vs}, 0n) : Maybe<&2, Fl.Val>}, o)
    case 1n+j:
      {==}

def offer.wrong(+bs: Bs(), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +fs: List<&2, Fl.Frame>, +b: Nc.Beside, +q: Cc.Free(b), never: Never(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, fs})), w: Fo.Beside.is_wrong(bs, b), h: Cc.Ends(k, bs, [0n], b, f, vs, x)) -> Empty:
  match h:
    case Inl{Tuple{_, g}}:
      wrong.no(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, fs}), never, g(fs))
    case Inr{Tuple{+r, Tuple{_, Tuple{l, need}}}}:
      wrong.no(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, fs}), never,
        Cc.chain(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, fs}), Fo.Beside.start_of(r, fs), Fl.Step.wrong{}, needs.start(bs, b, r, f, vs, x, fs, need(fs)), Fo.wrong.like(bs, b, r, fs, q, l, w)))

# FACT: the call beside of an offer is not wrong on all frames, when for one value x of the frame and some frames below it the blocks of p go on with no wrong step.
# x need not be the value that comes in a run of the program
def offer(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(k, Js.New(~limits, p), [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>}, +x: Fl.Val, +fs: List<&2, Fl.Frame>,
  never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), x, Con{Fl.Frame{f, vs}, fs})), w: Fo.Beside.is_wrong(Js.New(~limits, p), b)) -> Empty:
  +bs = Js.New(~limits, p)
  offer.wrong(bs, k, f, vs, x, fs, b, Cc.find.free(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, Nil{}}), [0n], b, found), ret(~limits, p, ok, x, Con{Fl.Frame{f, vs}, fs}, never), w,
    Fo.needs.ends(Nc.Beside.is_one(bs, b), k, bs, [0n], f, vs, Fl.Val.opq{}, b, vs, x, ({==}, +i => +o => offer.like(x, vs, i, o)), Cc.found.needs(bs, k, [0n], f, vs, Fl.Val.opq{}, b, found)))

# The frame of the call beside takes a value
# ------------------------------------------

# FACT: after the join a frame takes a value, when it does before
def takes(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: {Rf.is_next(Fl.Step.ret(Js.Raw(p), v, fs)) == True{} : Bool}) -> {Rf.is_next(Fl.Step.ret(Js.New(~limits, p), v, fs)) == True{} : Bool}:
  Equal.trans(Bool, Rf.is_next(Fl.Step.ret(Js.New(~limits, p), v, fs)), Rf.is_next(Fl.Step.ret(Js.Raw(p), v, fs)), True{},
    Equal.sym(Bool, Rf.is_next(Fl.Step.ret(Js.Raw(p), v, fs)), Rf.is_next(Fl.Step.ret(Js.New(~limits, p), v, fs)),
      Equal.trans(Bool, Rf.is_next(Fl.Step.ret(Js.Raw(p), v, fs)), Rf.is_next(Fl.Step.ret(Js.Mid(~limits, p), v, fs)), Rf.is_next(Fl.Step.ret(Js.New(~limits, p), v, fs)),
        Ju.ends.is(Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Jt.ends(~limits, p, Fl.Step.ret(Js.Raw(p), v, fs), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Je.ret(~limits, fs, p, ok, v))),
        Ju.ends.is(Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs), Rt.ends(Ju.Twin(~limits, p), Fl.Step.ret(Js.Mid(~limits, p), v, fs), Fl.Step.ret(Js.New(~limits, p), v, fs), Re.ret(fs, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p), v))))), h)

def start.next(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, never: @h: {Fl.Step.start(ok, c, vs, fs) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> {Rf.is_next(Fl.Step.start(ok, c, vs, fs)) == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, never({==}))

def enter.next(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, never: @h: {Fl.Step.enter(b, Fl.Way.frame{}, vs, fs) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> {Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, vs, fs)) == True{} : Bool}:
  match b:
    case None{}:
      Empty.absurd({False{} == True{} : Bool}, never({==}))
    case Some{Fl.Block{_, +w, +n, +c}}:
      start.next(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, never)

def ret.next(+bs: Bs(), +v: Fl.Val, f: Fl.Frame, +fs: List<&2, Fl.Frame>, never: @h: {Fl.Step.ret(bs, v, Con{f, fs}) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> {Rf.is_next(Fl.Step.ret(bs, v, Con{f, fs})) == True{} : Bool}:
  match f:
    case Fl.Frame{+g, +vs}:
      enter.next(Fl.Block.find(bs, g), Fl.Val.con{v, vs}, fs, never)

# FACT: after the join the frame f takes the value v, when the blocks of p go on from v with no wrong step
def frame.takes(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), v, Con{f, fs}))) -> {Rf.is_next(Fl.Step.ret(Js.New(~limits, p), v, Con{f, fs})) == True{} : Bool}:
  takes(~limits, p, ok, v, Con{f, fs}, ret.next(Js.Raw(p), v, f, fs, never(0n)))

def start.any(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>) -> {Rf.is_next(Fl.Step.start(ok, c, vs, fs)) == Rf.is_next(Fl.Step.start(ok, c, ws, gs)) : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.any(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +ws: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, +e: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}) ->
  {Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, vs, fs)) == Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, ws, gs)) : Bool}:
  match b:
    case None{}:
      {==}
    case Some{Fl.Block{_, +w, +n, +c}}:
      %e : {Rf.is_next(Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)) == Rf.is_next(Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, _), c, ws, gs)) : Bool}
      start.any(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, ws, fs, gs)

def Beside.frame(b: Nc.Beside) -> Fl.Frame:
  match b:
    case Nc.Beside{_, _, _, g, _, _}:
      g

# whether a frame takes a value depends on its name and on the number of its values, and so it is the same for r, which is b with other values
def like.takes(+bs: Bs(), b: Nc.Beside, r: Nc.Beside, l: Nc.Beside.is_like(b, r), +v: Fl.Val, +y: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Fl.Frame>, h: {Rf.is_next(Fl.Step.ret(bs, y, Con{Beside.frame(r), gs})) == True{} : Bool}) ->
  {Rf.is_next(Fl.Step.ret(bs, v, Con{Beside.frame(b), fs})) == True{} : Bool}:
  match b r:
    case Nc.Beside{_, _, _, Fl.Frame{+g, +vs}, _, _} Nc.Beside{_, _, _, Fl.Frame{+j, +ws}, _, _}:
      (_, (_, (+gj, (_, (_, (+n, _)))))) = l
      %Equal.sym(Nt.Fn, g, j, gj) : {Rf.is_next(Fl.Step.enter(Fl.Block.find(bs, _), Fl.Way.frame{}, Fl.Val.con{v, vs}, fs)) == True{} : Bool}
      Equal.trans(Bool, Rf.is_next(Fl.Step.enter(Fl.Block.find(bs, j), Fl.Way.frame{}, Fl.Val.con{v, vs}, fs)), Rf.is_next(Fl.Step.enter(Fl.Block.find(bs, j), Fl.Way.frame{}, Fl.Val.con{y, ws}, gs)), True{},
        enter.any(Fl.Block.find(bs, j), Fl.Val.con{v, vs}, Fl.Val.con{y, ws}, fs, gs, n), h)

# FACT: the frame of the call beside b takes a value (Takes of lanes_wrong.bend), when the blocks of p go on with no wrong step from some value y that comes to the frame of r.
# r is b with other values, as the program comes to it from a value of the frame of the offer
def offer.takes(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +b: Nc.Beside, +r: Nc.Beside, l: Nc.Beside.is_like(b, r), +y: Fl.Val, +gs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, Con{Beside.frame(r), gs}))) ->
  {Rf.is_next(Fl.Step.ret(Js.New(~limits, p), Fl.Val.opq{}, [Beside.frame(b)])) == True{} : Bool}:
  like.takes(Js.New(~limits, p), b, r, l, Fl.Val.opq{}, y, Nil{}, gs, frame.takes(~limits, p, ok, y, Beside.frame(r), gs, never))

# Frames that wait
# ----------------

def Frs() -> Data:
  List<&2, Fl.Frame>

# What one can ask of a run. It is one question, since a proof can be used only once
type Ask is Data:
  # is it wrong after n steps
  Ask.wrong{n: Nat}
  # after n steps it is at the end u of a block that calls d, and there the frame f waits on gs
  Ask.waits{n: Nat, u: Fl.State, d: Ss.Call, js: List<&2, Fl.Frame>, f: Fl.Frame, gs: List<&2, Fl.Frame>}

# after n steps the run from t is at the end u of a block that calls d, where f waits on gs and js on f
def At.call(+bs: Bs(), +t: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +js: Frs(), +f: Fl.Frame, +gs: Frs()) -> Data:
  K.P2({Fl.State.run(n, bs, t) == Fl.Step.next{u} : Fl.Step}, K.P2({Ss.Tail.call(u) == Some{d} : Ta.MC()}, {L.Call.frames(d) == List.append(&2, Fl.Frame, js, Con{f, gs}) : Frs()}))

# the answer to a. G: what is said of a frame that waits
def Tells(+bs: Bs(), +t: Fl.Step, a: Ask, G: @f: Fl.Frame -> @gs: Frs() -> Type) -> Type:
  match a:
    case Ask.wrong{+n}:
      {Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step} -> Empty
    case Ask.waits{+n, +u, +d, +js, +f, +gs}:
      @+e: At.call(bs, t, n, u, d, js, f, gs) -> G(f)(gs)

# no run from t is wrong. And k times: where a frame waits, there is a value with which it goes on in the same way
def Live(k: Nat, +bs: Bs(), +t: Fl.Step) -> Type:
  match k:
    case 0n:
      Never(bs, t)
    case 1n+m:
      @+a: Ask -> Tells(bs, t, a, +f => +gs => Sigma<Fl.Val, y => Live(m, bs, Fl.Step.ret(bs, y, Con{f, gs}))>)

def Goes.on(+k: Nat, +bs: Bs(), +f: Fl.Frame, +gs: Frs()) -> Type:
  Sigma<Fl.Val, y => Live(k, bs, Fl.Step.ret(bs, y, Con{f, gs}))>

def live.never(k: Nat, +bs: Bs(), +t: Fl.Step, h: Live(k, bs, t)) -> Never(bs, t):
  match k:
    case 0n:
      h
    case 1n+m:
      +n => h(Ask.wrong{n})

# the run from s is wrong, or it comes to each call that the run from t comes to
def Follows(+as: Bs(), +bs: Bs(), +s: Fl.Step, +t: Fl.Step) -> Type:
  @+d: Ss.Call -> @+i: Nat -> @+e: Jc.At(i, bs, t, d) -> Jc.Comes(as, s, d)

def tail.at(+i: Nat, +bs: Bs(), +t: Fl.Step, +u: Fl.State, +d: Ss.Call, +e: {Fl.State.run(i, bs, t) == Fl.Step.next{u} : Fl.Step}, +g: {Ss.Tail.call(u) == Some{d} : Ta.MC()}) -> Jc.At(i, bs, t, d):
  %Equal.sym(Fl.Step, Fl.State.run(i, bs, t), Fl.Step.next{u}, e) : {Ta.Step.tail(_) == Some{d} : Ta.MC()}
  g

def ret.follows(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +y: Fl.Val, +fs: Frs()) -> Follows(Js.Raw(p), Js.New(~limits, p), Fl.Step.ret(Js.Raw(p), y, fs), Fl.Step.ret(Js.New(~limits, p), y, fs)):
  +d => +i => +e => (%Equal.sym(Fl.Step, Fl.Step.ret(Js.Raw(p), y, fs), Ss.Call.step(Js.Raw(p), Ss.Give.call(y, fs)), Lp.ret.makes(Js.Raw(p), y, fs)) : Jc.Comes(Js.Raw(p), _, d);
    Jc.both(~limits, p, ok, Ss.Give.call(y, fs), d, i, (%Lp.ret.makes(Js.New(~limits, p), y, fs) : Jc.At(i, Js.New(~limits, p), _, d); e)))

def comes.goes(+k: Nat, +bs: Bs(), +s: Fl.Step, +d: Ss.Call, +js: Frs(), +f: Fl.Frame, +gs: Frs(), +w: {L.Call.frames(d) == List.append(&2, Fl.Frame, js, Con{f, gs}) : Frs()}, h: Live(1n+k, bs, s), c: Jc.Comes(bs, s, d)) -> Goes.on(k, bs, f, gs):
  match c:
    case Inl{Tuple{+n, +e}}:
      Empty.absurd(Goes.on(k, bs, f, gs), h(Ask.wrong{n})(e))
    case Inr{Tuple{+n, Tuple{+u, Tuple{+e, +g}}}}:
      h(Ask.waits{n, u, d, js, f, gs})((e, (g, w)))

def waits.back(+k: Nat, +as: Bs(), +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +n: Nat, +u: Fl.State, +d: Ss.Call, +js: Frs(), +f: Fl.Frame, +gs: Frs(), fo: Follows(as, bs, s, t), h: Live(1n+k, as, s), z: At.call(bs, t, n, u, d, js, f, gs)) -> Goes.on(k, as, f, gs):
  (+e, (+g, +w)) = z
  comes.goes(k, as, s, d, js, f, gs, w, h, fo(d)(n)(tail.at(n, bs, t, u, d, e, g)))

# From p to what Select compiles, for two steps that go together. rets: the same for a value that comes to frames
def goes.through(~limits: Cfg.Limits, +k: Nat, +p: Fs.Prog, +f: Fl.Frame, +gs: Frs(), rets: @+y: Fl.Val -> Live(k, Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, Con{f, gs})) -> Live(k, Js.New(~limits, p), Fl.Step.ret(Js.New(~limits, p), y, Con{f, gs})), h: Goes.on(k, Js.Raw(p), f, gs)) -> Goes.on(k, Js.New(~limits, p), f, gs):
  (+y, l) = h
  (y, rets(y)(l))

def tells.through(~limits: Cfg.Limits, a: Ask, +k: Nat, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step, never: Never(Js.Raw(p), s) -> Never(Js.New(~limits, p), t), fo: Follows(Js.Raw(p), Js.New(~limits, p), s, t),
  rets: @+f: Fl.Frame -> @+gs: Frs() -> @+y: Fl.Val -> Live(k, Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, Con{f, gs})) -> Live(k, Js.New(~limits, p), Fl.Step.ret(Js.New(~limits, p), y, Con{f, gs})), h: Live(1n+k, Js.Raw(p), s)) -> Tells(Js.New(~limits, p), t, a, +f => +gs => Goes.on(k, Js.New(~limits, p), f, gs)):
  match a:
    case Ask.wrong{+n}:
      never(live.never(1n+k, Js.Raw(p), s, h))(n)
    case Ask.waits{+n, +u, +d, +js, +f, +gs}:
      z => goes.through(~limits, k, p, f, gs, rets(f)(gs), waits.back(k, Js.Raw(p), Js.New(~limits, p), s, t, n, u, d, js, f, gs, fo, h, z))

# FACT: a value y that comes to frames
def live.ret(~limits: Cfg.Limits, k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +fs: Frs(), +y: Fl.Val, h: Live(k, Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, fs))) -> Live(k, Js.New(~limits, p), Fl.Step.ret(Js.New(~limits, p), y, fs)):
  match k:
    case 0n:
      ret(~limits, p, ok, y, fs, h)
    case 1n+(+m):
      +a => tells.through(~limits, a, m, p, Fl.Step.ret(Js.Raw(p), y, fs), Fl.Step.ret(Js.New(~limits, p), y, fs), j => ret(~limits, p, ok, y, fs, j), ret.follows(~limits, p, ok, y, fs), +f => +gs => +x => l => live.ret(~limits, m, p, ok, Con{f, gs}, x, l), h)

def live.two(~limits: Cfg.Limits, k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +t: Fl.Step, never: Never(Js.Raw(p), s) -> Never(Js.New(~limits, p), t), fo: Follows(Js.Raw(p), Js.New(~limits, p), s, t), h: Live(k, Js.Raw(p), s)) -> Live(k, Js.New(~limits, p), t):
  match k:
    case 0n:
      never(h)
    case 1n+(+m):
      +a => tells.through(~limits, a, m, p, s, t, never, fo, +f => +gs => +x => l => live.ret(~limits, m, p, ok, Con{f, gs}, x, l), h)

# FACT: a call c
def live.call(~limits: Cfg.Limits, +k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, h: Live(k, Js.Raw(p), Ss.Call.step(Js.Raw(p), c))) -> Live(k, Js.New(~limits, p), Ss.Call.step(Js.New(~limits, p), c)):
  live.two(~limits, k, p, ok, Ss.Call.step(Js.Raw(p), c), Ss.Call.step(Js.New(~limits, p), c), j => call(~limits, p, ok, c, j), +d => +i => +e => Jc.both(~limits, p, ok, c, d, i, e), h)

def at.follows.if(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +d: Ss.Call, h: Jc.Comes(Js.Mid(~limits, p), s, d)) -> Jc.Comes(Js.Raw(p), s, d):
  match h:
    case Inl{w}:
      Jc.wrong.back(Js.Raw(p), Js.Mid(~limits, p), s, s, d, Vj.back(Js.Raw(p), Js.Mid(~limits, p), s, s, Fl.Step.wrong{}, {==}, +n => Vj.join.like(~limits, p, n, s, s, Jt.goes(~limits, n, p, ok, s, s, Inl{{==}})), w))
    case Inr{Tuple{+m, Tuple{+u, Tuple{+e, +g}}}}:
      Jc.join.goes(~limits, 1n+m, p, ok, m, s, s, d, Inl{{==}}, K.lt.next(m), tail.at(m, Js.Mid(~limits, p), s, u, d, e, g))

def at.follows(~limits: Cfg.Limits, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, +d: Ss.Call, +i: Nat, +e: Jc.At(i, Js.New(~limits, p), s, d)) -> Jc.Comes(Js.Raw(p), s, d):
  at.follows.if(~limits, p, ok, s, d, Jc.code.goes(1n+i, Ju.Twin(~limits, p), Vj.twin.ok(~limits, p), i, s, s, d, Inl{{==}}, K.lt.next(i), e))

# FACT: one step s in both, as the start of a turn
def live.at(~limits: Cfg.Limits, +k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, h: Live(k, Js.Raw(p), s)) -> Live(k, Js.New(~limits, p), s):
  live.two(~limits, k, p, ok, s, s, j => at(~limits, p, ok, s, j), +d => +i => +e => at.follows(~limits, p, ok, s, d, i, e), h)

# With the numbers of the SPIR-V target, so that the solver sees them
# -------------------------------------------------------------------

def spirv.ret(+p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), v, fs))) -> Never(Js.New(~Tune.limits(), p), Fl.Step.ret(Js.New(~Tune.limits(), p), v, fs)):
  ret(~Tune.limits(), p, ok, v, fs, never)

def spirv.call(+p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, never: Never(Js.Raw(p), Ss.Call.step(Js.Raw(p), c))) -> Never(Js.New(~Tune.limits(), p), Ss.Call.step(Js.New(~Tune.limits(), p), c)):
  call(~Tune.limits(), p, ok, c, never)

def spirv.at(+p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, never: Never(Js.Raw(p), s)) -> Never(Js.New(~Tune.limits(), p), s):
  at(~Tune.limits(), p, ok, s, never)

def spirv.beside(+p: Fs.Prog, +ok: Je.Ok(p), +b: Nc.Beside, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})), w: Fo.Beside.is_wrong(Js.New(~Tune.limits(), p), b)) -> Empty:
  beside(~Tune.limits(), p, ok, b, f, fs, never, w)

def spirv.takes(+p: Fs.Prog, +ok: Je.Ok(p), +v: Fl.Val, +f: Fl.Frame, +fs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), v, Con{f, fs}))) -> {Rf.is_next(Fl.Step.ret(Js.New(~Tune.limits(), p), v, Con{f, fs})) == True{} : Bool}:
  frame.takes(~Tune.limits(), p, ok, v, f, fs, never)

def spirv.offer(+p: Fs.Prog, +ok: Je.Ok(p), +k: Nat, +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +found: {Nc.Frame.beside(k, Js.New(~Tune.limits(), p), [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>}, +x: Fl.Val, +fs: List<&2, Fl.Frame>,
  never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), x, Con{Fl.Frame{f, vs}, fs})), w: Fo.Beside.is_wrong(Js.New(~Tune.limits(), p), b)) -> Empty:
  offer(~Tune.limits(), p, ok, k, f, vs, b, found, x, fs, never, w)

def spirv.offer.takes(+p: Fs.Prog, +ok: Je.Ok(p), +b: Nc.Beside, +r: Nc.Beside, l: Nc.Beside.is_like(b, r), +y: Fl.Val, +gs: List<&2, Fl.Frame>, never: Never(Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, Con{Beside.frame(r), gs}))) ->
  {Rf.is_next(Fl.Step.ret(Js.New(~Tune.limits(), p), Fl.Val.opq{}, [Beside.frame(b)])) == True{} : Bool}:
  offer.takes(~Tune.limits(), p, ok, b, r, l, y, gs, never)

def spirv.live.at(+k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +s: Fl.Step, h: Live(k, Js.Raw(p), s)) -> Live(k, Js.New(~Tune.limits(), p), s):
  live.at(~Tune.limits(), k, p, ok, s, h)

def spirv.live.ret(+k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +fs: Frs(), +y: Fl.Val, h: Live(k, Js.Raw(p), Fl.Step.ret(Js.Raw(p), y, fs))) -> Live(k, Js.New(~Tune.limits(), p), Fl.Step.ret(Js.New(~Tune.limits(), p), y, fs)):
  live.ret(~Tune.limits(), k, p, ok, fs, y, h)

def spirv.live.call(+k: Nat, +p: Fs.Prog, +ok: Je.Ok(p), +c: Ss.Call, h: Live(k, Js.Raw(p), Ss.Call.step(Js.Raw(p), c))) -> Live(k, Js.New(~Tune.limits(), p), Ss.Call.step(Js.New(~Tune.limits(), p), c)):
  live.call(~Tune.limits(), k, p, ok, c, h)
