# lanes: calls that run apart give the answer of the run of one lane
# ==================================================================
#
# A lane runs the functions of the low language, as sim_spec.bend says: from a call to the next one. Another lane may
# run the call beside the one that a frame waits for (Native/calls.bend) in its own piece of the memory. This lane, the
# owner, may take the value when it comes to that call, or later, while it runs the call itself, or never.
#
# A trace says how a lane came to a call. It has only the helpers whose value was taken, so it is the same whatever the
# others did, whatever was offered, and whichever lane ran first.

import Base
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss

def Frames() -> Data:
  List<&2, Fl.Frame>

# Calls over frames
# -----------------

# the call c with the frames fs below its own. At the end of c its value goes to fs
def Call.over(c: Ss.Call, +fs: Frames()) -> Ss.Call:
  match c:
    case Ss.Call.done{v}:
      Ss.Give.call(v, fs)
    case Ss.Call.block{f, w, vs, js}:
      Ss.Call.block{f, w, vs, List.append(&2, Fl.Frame, js, fs)}
    case Ss.Call.eval{v, js}:
      Ss.Call.eval{v, List.append(&2, Fl.Frame, js, fs)}
    case Ss.Call.apply{t, f, p, js}:
      Ss.Call.apply{t, f, p, List.append(&2, Fl.Frame, js, fs)}
    case Ss.Call.call{t, q, f, x, js}:
      Ss.Call.call{t, q, f, x, List.append(&2, Fl.Frame, js, fs)}

def Call.frames(c: Ss.Call) -> Frames():
  match c:
    case Ss.Call.done{_}:
      Nil{}
    case Ss.Call.block{_, _, _, js}:
      js
    case Ss.Call.eval{_, js}:
      js
    case Ss.Call.apply{_, _, _, js}:
      js
    case Ss.Call.call{_, _, _, _, js}:
      js

# c without its frames
def Call.bare(c: Ss.Call) -> Ss.Call:
  match c:
    case Ss.Call.done{v}:
      Ss.Call.done{v}
    case Ss.Call.block{f, w, vs, _}:
      Ss.Call.block{f, w, vs, Nil{}}
    case Ss.Call.eval{v, _}:
      Ss.Call.eval{v, Nil{}}
    case Ss.Call.apply{t, f, p, _}:
      Ss.Call.apply{t, f, p, Nil{}}
    case Ss.Call.call{t, q, f, x, _}:
      Ss.Call.call{t, q, f, x, Nil{}}

def Call.is_done(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      True{}
    case _:
      False{}

def Frames.is_none(fs: Frames()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# Places of a lane
# ----------------

# a lane is about to call o with the words ws in the memory and with the registers of s
type At is Data:
  At{o: Ss.Go, ws: List<&2, Nt.Wd>, s: Nt.State}

def At.run(+n: Nat, a: At, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match a:
    case At{o, +ws, +s}:
      Ss.Go.run(n, o, ws, s, fs)

# Has(s, zs, ws): in the memory of s, as the lane sees it, the words ws hold the trees zs. The lane at a calls c
def At.is(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, a: At, +c: Ss.Call) -> Data:
  match a:
    case At{+o, ws, s}:
      Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.T(Ss.Go.suits(o, c)), Gc.And(Has(s, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c)))))

# the run of the low language from a comes to b after j jumps, when it has m steps or more left there
def At.comes(+fs: List<&2, Nt.Fun>, +j: Nat, +m: Nat, +a: At, +b: At) -> Type:
  @+p: Nat -> {At.run(Nat.add(j, Nat.add(m, p)), a, fs) == At.run(Nat.add(m, p), b, fs) : Nt.Res}

# Traces
# ------

# a call that ran apart. The frame f was offered with the values vs, which have the holes hs, on the frames js of the
# one who offered it. The owner had it with the values ws and gave it x, on the frames fs. b and r: the call beside as
# the helper and as the owner come to it, found within k steps. d and e: the first call that the helper makes in it, and
# the one that the owner is at when it takes the value y
type Fork is Data:
  Fork{k: Nat, hs: Nc.Holes(), f: Nt.Fn, vs: Fl.Val, js: List<&2, Fl.Frame>, ws: Fl.Val, x: Fl.Val, fs: List<&2, Fl.Frame>,
    b: Nc.Beside, r: Nc.Beside, d: Ss.Call, e: Ss.Call, y: Fl.Val}

# how a lane came from one call to another
type Trace is Data:
  # it is still there
  Trace.here{}
  # after t it ran on by itself to the next call d, now at a: j and m as in At.comes, 1+i steps of Flow
  Trace.goes{t: Trace, j: Nat, m: Nat, i: Nat, d: Ss.Call, a: At}
  # after t the memory changed, by other lanes or by a collection, and the lane is at a with the same call
  Trace.stays{t: Trace, a: At}
  # after t a value came back to the frame of q; since then the lane did w. A helper entered this frame at start, did u up
  # to its first call beside, and then h. The lane takes its value and is now at a, where the frame of this call gets it
  Trace.takes{t: Trace, w: Trace, start: At, u: Trace, h: Trace, q: Fork, a: At}

# where the lane is after t, when it was at a before
def Trace.at(t: Trace, a: At) -> At:
  match t:
    case Trace.here{}:
      a
    case Trace.goes{_, _, _, _, _, b}:
      b
    case Trace.stays{_, b}:
      b
    case Trace.takes{_, _, _, _, _, _, b}:
      b

def Fork.next(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, _, _, _, _, _, fs, _, r, _, _, y}:
      Ss.Give.call(y, Nc.Beside.frames(r, fs))

# the call that it makes there, when it made c before
def Trace.call(t: Trace, c: Ss.Call) -> Ss.Call:
  match t:
    case Trace.here{}:
      c
    case Trace.goes{t0, _, _, _, d, _}:
      Call.over(d, Call.frames(Trace.call(t0, c)))
    case Trace.stays{t0, _}:
      Trace.call(t0, c)
    case Trace.takes{_, _, _, _, _, q, _}:
      Fork.next(q)

# how often the lane itself ran on to a next call, also in work that it left when it took a value
def Trace.count(t: Trace) -> Nat:
  match t:
    case Trace.here{}:
      0n
    case Trace.goes{t0, _, _, _, _, _}:
      1n+Trace.count(t0)
    case Trace.stays{t0, _}:
      Trace.count(t0)
    case Trace.takes{t0, w, _, _, _, _, _}:
      Nat.add(Trace.count(t0), Trace.count(w))

# What a step of a lane owes
# --------------------------

def Step.is_next(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

# Flow gets from the call c to d in 1+i steps, and has not ended before the last one, whatever frames wait below. It uses
# only whether there are any: the last value of a run is no list
def Goes(+bs: List<&2, Fl.Block>, +i: Nat, +c: Ss.Call, +d: Ss.Call, +fs: Frames()) -> Type:
  @+gs: Frames() -> {Frames.is_none(gs) == Frames.is_none(fs) : Bool} ->
    ({Step.is_next(Fl.State.run(i, bs, Ss.Call.step(bs, Call.over(c, gs)))) == True{} : Bool} &
      {Fl.State.run(1n+i, bs, Ss.Call.step(bs, Call.over(c, gs))) == Ss.Call.step(bs, Call.over(d, gs)) : Fl.Step})

# the call b is still at work after n steps, and its next step makes the call d. Whatever frames wait below it
def Makes(+bs: List<&2, Fl.Block>, +b: Nc.Beside, +d: Ss.Call) -> Type:
  Sigma<Nat, n =>
    ((@+f: Fl.Frame -> @+fs: Frames() -> Nc.Stage.holds(Nc.Stage.more{}, bs, Con{f, fs}, Fl.State.run(n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})))) &
      (@+f: Fl.Frame -> @+fs: Frames() -> {Fl.State.run(1n+n, bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs})) == Ss.Call.step(bs, Call.over(d, Con{f, fs})) : Fl.Step}))>

# NO ARRAY WORD CROSSES: the word w that is taken holds the value y in cells ps, and none of its words is one of a flat array
def Crosses(a: At, +y: Fl.Val) -> Data:
  match a:
    case At{_, Con{+w, _}, Nt.State{+m, _, _, _, _}}:
      Hp.Ex(List<&2, Gc.Spot>, ps => Gc.Holds(Re.Tree.of(y), m, Nil{}, ps, w))
    case _:
      Empty

# the frames and values of q are those of one fork
def Fork.is(+bs: List<&2, Fl.Block>, q: Fork) -> Type:
  match q:
    case Fork{+k, +hs, +f, +vs, _, +ws, +x, _, +b, +r, +d, +e, _}:
      Nc.Alike(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) &
        {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>} &
        {Nc.Frame.beside(k, bs, hs, Fl.Frame{f, ws}, x) == Some{r} : Maybe<&2, Nc.Beside>} &
        Makes(bs, b, d) & Makes(bs, r, e)

# where the owner is when the value x came back to the frame, and when it takes y: in the call beside
def Fork.back(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, f, _, _, ws, x, fs, _, _, _, _, _}:
      Ss.Give.call(x, Con{Fl.Frame{f, ws}, fs})

def Fork.late(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, _, _, _, _, _, fs, _, r, _, e, _}:
      Call.over(e, Nc.Beside.frames(r, fs))

# the helper enters the frame with nothing in the place of x, and comes to the call beside: these calls are over Fork.js
def Fork.enter(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, f, vs, _, _, _, _, _, _, _, _, _}:
      Ss.Give.call(Fl.Val.opq{}, [Fl.Frame{f, vs}])

def Fork.starts(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, _, _, _, _, _, _, b, _, d, _, _}:
      Call.over(d, Nc.Beside.frames(b, Nil{}))

def Fork.js(q: Fork) -> Frames():
  match q:
    case Fork{_, _, _, _, js, _, _, _, _, _, _, _, _}:
      js

# from there on its calls are over the frame that waits for y, so it ends when a value comes back to this frame
def Fork.base(q: Fork) -> Frames():
  match q:
    case Fork{_, _, _, _, js, _, _, _, b, _, _, _, _}:
      Nc.Beside.frames(b, js)

def Fork.first(q: Fork) -> Ss.Call:
  match q:
    case Fork{_, _, _, _, _, _, _, _, _, _, d, _, _}:
      d

def Fork.value(q: Fork) -> Fl.Val:
  match q:
    case Fork{_, _, _, _, _, _, _, _, _, _, _, _, y}:
      y

# A SHOWN WORD STILL HOLDS ITS VALUE AT THE JOIN: in the memory as it is now the first word at b holds the value of q, and
# the second one holds the frame that waits for it, with its real values and the frames below it
def Holds.still(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, b: At, q: Fork, +base: Frames()) -> Data:
  At.is(Has, b, Call.over(Fork.next(q), base))

# t is a trace of a lane that was at a with the call c. All its calls are over the frames base, which it does not leave
def Trace.is(-Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data, +bs: List<&2, Fl.Block>, +ns: List<&2, Nt.Fun>, t: Trace, +a: At, +c: Ss.Call, +base: Frames()) -> Type:
  match t:
    case Trace.here{}:
      At.is(Has, a, Call.over(c, base))
    case Trace.goes{+t0, +j, +m, +i, +d, +b}:
      +c0 = Trace.call(t0, c)
      Trace.is(Has, bs, ns, t0, a, c, base) & {Call.is_done(c0) == False{} : Bool} & At.comes(ns, 1n+j, m, Trace.at(t0, a), b) &
        Goes(bs, i, Call.bare(c0), d, List.append(&2, Fl.Frame, Call.frames(c0), base)) & At.is(Has, b, Call.over(Call.over(d, Call.frames(c0)), base))
    case Trace.stays{+t0, +b}:
      Trace.is(Has, bs, ns, t0, a, c, base) & At.is(Has, b, Call.over(Trace.call(t0, c), base))
    case Trace.takes{+t0, +w, +s, +u, +h, +q, +b}:
      Trace.is(Has, bs, ns, t0, a, c, base) & {Trace.call(t0, c) == Fork.back(q) : Ss.Call} &
        Trace.is(Has, bs, ns, w, Trace.at(t0, a), Fork.back(q), base) & {Trace.call(w, Fork.back(q)) == Fork.late(q) : Ss.Call} &
        Trace.is(Has, bs, ns, u, s, Fork.enter(q), Fork.js(q)) & {Trace.call(u, Fork.enter(q)) == Fork.starts(q) : Ss.Call} &
        Trace.is(Has, bs, ns, h, Trace.at(u, s), Fork.first(q), Fork.base(q)) & {Trace.call(h, Fork.first(q)) == Ss.Call.done{Fork.value(q)} : Ss.Call} &
        Fork.is(bs, q) &
        Holds.still(Has, b, q, base) & Crosses(b, Fork.value(q))

# Laws
# ----

def Wrong(+bs: List<&2, Fl.Block>, +c: Ss.Call) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Fl.Step.wrong{} : Fl.Step}>

# the run has ended, with a value or with no result
def Step.is_end(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

# LAW: whichever calls run apart, a lane is always at a call that the run without helpers makes too. t: any trace of the
# first lane, which starts with the call c. Only a program that is wrong without helpers is excepted
law lanes_go_where_one_lane_goes:
  for -Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data
  for +bs: List<&2, Fl.Block>
  for +ns: List<&2, Nt.Fun>
  for +t: Trace
  for +a: At
  for +c: Ss.Call
  for runs: Trace.is(Has, bs, ns, t, a, c, Nil{})
  Either<Wrong(bs, c), Sigma<Nat, n => {Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, Trace.call(t, c)) : Fl.Step}>>

# LAW: the answer is the one of the run without helpers. The lane is at its end with the value v: then this run gives v
# too, and the word of the lane holds v
law lanes_give_the_answer_of_one_lane:
  for -Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data
  for +bs: List<&2, Fl.Block>
  for +ns: List<&2, Nt.Fun>
  for +t: Trace
  for +a: At
  for +c: Ss.Call
  for +v: Fl.Val
  for runs: Trace.is(Has, bs, ns, t, a, c, Nil{})
  for ends: {Trace.call(t, c) == Ss.Call.done{v} : Ss.Call}
  At.is(Has, Trace.at(t, a), Ss.Call.done{v}) &
    Either<Wrong(bs, c), Sigma<Nat, n => {Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Fl.Step.done{v} : Fl.Step}>>

# LAW: helpers never make a lane do more. When the run without them ends within n steps, the lane itself runs on to a
# next call at most n times, whatever it takes and however late, also counting work that it left
law lanes_end_when_one_lane_ends:
  for -Has: Nt.State -> Gc.Tree -> List<&2, Nt.Wd> -> Data
  for +bs: List<&2, Fl.Block>
  for +ns: List<&2, Nt.Fun>
  for +t: Trace
  for +a: At
  for +c: Ss.Call
  for +n: Nat
  for runs: Trace.is(Has, bs, ns, t, a, c, Nil{})
  for ends: {Step.is_end(Fl.State.run(n, bs, Ss.Call.step(bs, c))) == True{} : Bool}
  {Nat.is_le(Trace.count(t), n) == True{} : Bool}
