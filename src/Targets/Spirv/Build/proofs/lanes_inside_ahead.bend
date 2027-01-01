# One more turn of the plain machine in the call
# ===============================================
#
# A lane of the state is in its call in one of three ways (Task.goes.far of ./lanes_now.bend): it goes on since the call, it comes back to the start of the call, or the first lane collects before the call. Here each way is said of the variables
# and of the slice from which the lane runs, and not of what it has saved: Goes.on, Comes.on, Gathers.on.
#
# PREMISES, each said for one kind of turn of ./lanes_inside_law.bend:
#   Goes.law      one turn more since the call, or the turn comes to the next call (L.Goes, the jumps)     Turns.law of ./lanes_turns.bend
#   Comes.law     one turn less before the call, or the first one behind it                                the way back of ./lanes_now.bend
#   Gathers.law   one turn more of the collection, or it comes to the call                                 the same
# The kind bulk is not among them: its turn is no turn of the machine alone. Each gives the turn of the machine on the slice of the lane (Did), the same way behind it, and that the walks from the start of the way have an end (Stops of ./lanes_most_turns.bend): so the number of the turns stays under the bound.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_ground.bend as E
import ./lanes_quits_saves.bend as Qs
import ./lanes_inside_law.bend as I
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_busy.bend as Bu
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_step.bend as St
import ./lanes_inside_mute.bend as Mu
import ./lanes_saves_on.bend as So
import ./lanes_most_turns.bend as Tn

def Vs() -> Data:
  List<&2, U32>

def Wds() -> Data:
  List<&2, Nt.Wd>

def Es() -> Data:
  List<&2, S.Entry>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Notes() -> Data:
  List<&2, S.Noted>

# The state before the turn
# -------------------------

# what Run.law of ./lanes_inside_step.bend is told, but for the meaning
def Before(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Gc.And(Gc.And(Gc.And({I.Among(q) == True{} : Bool}, I.Wide(h)), Gc.And(L.Bounds(h), {L.Deed.of(L.Here.n(h), x) == q : L.Deed})), Gc.And(Gc.And(I.Works(h, x), I.Saves(h, x, u)), Gc.And(Gc.And(I.Old(h, a, i, C.St.bs(u)), Bu.Told(L.Here.l(h), L.Here.two(h), C.St.bs(u))),
    Gc.And(Gc.And(St.Open(h, a, i, cs, C.St.bs(u)), {N.All.tasks(a) == Tl.Tasks.at(xs, Nc.Runs(L.Here.l(h), own, c, es), ys) : St.Ts()}),
      N.Task.goes.far(Some{i}, St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), cs, C.St.bs(u), Nc.Runs(L.Here.l(h), own, c, es))))))

# the slice of the lane, before the save
def V(+h: L.Here, +x: Me.St) -> Mm.Buffers:
  Qs.At(L.Here.l(h), L.Here.two(h), C.St.bs(x))

# The three ways
# --------------

def Machine(+z: S.Cpu, +vs: Vs()) -> Data:
  Gc.And(S.Vars.cpu(vs, z), S.Placed(z))

# what stays over the turn: the machine x and the buffers u at the call, the memory m and the shown cells ks of then, the forks hs since then and those ys that are noted
type At is Data:
  At{x: S.Cpu, u: Mm.Buffers, m: List<&2, Nt.Wd>, ks: List<&2, Gc.Spot>, hs: List<&2, N.Half>, xs: List<&2, S.Noted>, ys: List<&2, N.Half>}

# where the walk is: after j turns at the machine z and the buffers w, which are t with the notes
type Now is Data:
  Now{j: Nat, z: S.Cpu, w: Mm.Buffers, t: Mm.Buffers, last: Bool}

def Goes.on(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: At, now: Now, +vs: Vs(), +v: Mm.Buffers) -> Data:
  match g at now:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} At{+x, +u, +m, +ks, +hs, +xs, +ys} Now{+j, +z, +w, +t, +last}:
      Gc.And(N.Since(j, l, N.Prog{bs, n, y, top, two, ms}, x, u, z, w, last, hs), Gc.And(Gc.And(Machine(z, vs), Gc.And(Gc.And(N.Status.now(l, two, w, v), N.Unread(last, w, v)), N.Arrays.none(l, w))),
        Gc.And(N.Notes.kept(ys, N.Task.count(own, es, xs), s, w, t), Gc.And(Se.Lane.held(l, y, ks, cs, s, m, t, v, two), N.Scan.same(t, v, two)))))

# j turns before the call c
def Comes.on(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +j: Nat, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, +ms}:
      Gc.And(Gc.And(Machine(x, vs), Gc.And(N.Loads.same(S.Cells.mem(cs), u, v, two), Gc.And(N.Scan.same(u, v, two), S.Control.is(u, 0, 0)))), Gc.And(N.Calls.in(u, two), N.Loads.way(j, n, ms, top, two, c, k, x, u, cs, s)))

def Gathers.on(g: N.Prog, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +m: Wds(), +ks: Spots(), +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +last: Bool, +vs: Vs(), +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, _, +y, _, +two, _}:
      Gc.And(N.Collects.on(j, two, x, u, z, w, last), Gc.And(Gc.And(Machine(z, vs), Gc.And(N.Status.now(0n, two, w, v), N.Unread(last, w, v))), Gc.And(Se.Lane.held(0n, y, ks, cs, s, m, w, v, two), N.Scan.same(w, v, two))))

# What the turn does besides
# --------------------------

# Steady of ./lanes_inside_slice.bend, on the slice of the lane
def Calm(l: Nat, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Is.Steady(0n, two, v, w)
    case 1n+_:
      Is.Sames(Is.Named(), 0n, two, v, w)

# the program is parked while the first lane works for an offer
def Aside(l: Nat, own: Maybe<&2, S.Own>, +s: S.Space, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l own:
    case 0n Some{_}:
      Gc.And(Is.Counts(s, v, w), Sc.Buffer.same(w, v, 2))
    case _ _:
      Unit

# the turn reads no word of the arrays that a helper does not have
def Seen(m: Gt.Mid, +more: Vs()) -> Data:
  match m:
    case Gt.Mid{+k, +xs, +y, _, _}:
      Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.flat_get{})), Gc.Alt(Gt.Zero(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y), Gt.Zero(Ma.V(G.Me()), Gt.Lane.vars(xs, more), y)))

# a jump with a frame finds the flags of the frame (Frames of ./lanes_inside_mute.bend)
def Looks(+vs: Vs(), +more: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Gt.Mid, m => Gc.And(Gt.Mid.is(vs, v, m), Gc.And(Mu.Mid.frames(m), Seen(m, more))))

# a helper reads 0 in place of the first words of the arrays, whatever they are in v (Arrays of ../../Machine/group.bend). So its turn is no turn of the machine on v
def Blank(+vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Gc.And(Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, us, y), R.Is(Mu.Num(), us, y, Ma.Op.number(Ma.Op.flat_get{}))), Gc.And(Gc.And(Mu.Header(Gt.Lane.vars(us, more), y), Mu.Helper(Gt.Lane.vars(us, more), y)),
    Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, Gt.Heads.none(us), y, ws, w)))))

def Turned(+vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, w), Looks(vs, more, v)), Blank(vs, more, v, ws, w))

# one turn of the machine, from vs and v to ws and w. It writes only what is of the lane, and asks nothing
def Did(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Turned(vs, more, v, ws, w), S.Control.is(w, 0, 0)), Gc.And(Gc.And(Sv.Writes(g, l, cs, v, w), Il.Links(N.Prog.two(g), v, w)), Gc.And(Calm(l, N.Prog.two(g), v, w), Aside(l, own, s, v, w))))

# the first lane keeps the word that says how many pages there are, and its memory does not end before where it ended
def Rises(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  match l:
    case 0n:
      {Me.Read(w, 0, G.Pages.all()) == Me.Read(v, 0, G.Pages.all()) : Maybe<&2, U32>} & E.Ends.up(v, w)
    case 1n+_:
      Unit

# The premises
# ------------

# the lane has the variables vm of the machine first, and then its own
def Cut(+vs: Vs(), +vm: Vs(), +more: Vs()) -> Data:
  Gc.And({vs == Gt.Lane.vars(vm, more) : Vs()}, Gt.Full(vm))

def Space.is(+l: Nat, +cs: S.Cells, +s: S.Space) -> Data:
  {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}

# the number f, with again: a collection made room for the call
def Again(+ag: Bool, f: N.Far) -> N.Far:
  match f:
    case N.Far.on{_, j, last}:
      N.Far.on{ag, j, last}
    case N.Far.gathers{j, last}:
      N.Far.gathers{j, last}
    case N.Far.to{j}:
      N.Far.to{j}

# the first lane has the number f since its call c
def Count.is(+g: N.Prog, l: Nat, +c: Ss.Call, +s: S.Space, +i: N.Far, +f: N.Far) -> Data:
  match l:
    case 0n:
      Hp.Ex(Bool, ag => Gc.And({i == Again(ag, f) : N.Far}, N.Roomed(ag, g, c, s)))
    case 1n+_:
      Unit

def Start.is(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: At) -> Data:
  match g at:
    case N.Prog{_, +n, +y, +top, +two, +ms} At{+x, +u, +m, +ks, +hs, +xs, +ys}:
      Gc.And(Gc.And(Gc.And(N.Calls.in(u, two), N.Helper.far(l, y, u, ks, s)), N.Call.at(n, ms, top, l, c, k, x, u, Se.Cells.seen(cs, m, ks), s)), Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs)))

# what the state says of the words of the task, on a view u of the lane
def Words(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: At, +u: Mm.Buffers) -> Data:
  match at:
    case At{_, _, +m, +ks, _, +xs, +ys}:
      N.Task.words(own, c, k, es, xs, ys, u, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)

def Forks(at: At, +gs: N.Halfs()) -> At:
  match at:
    case At{x, u, m, ks, hs, xs, ys}:
      At{x, u, m, ks, List.append(&2, N.Half, hs, gs), xs, ys}

def Number(now: Now) -> N.Far:
  match now:
    case Now{j, _, _, _, last}:
      N.Far.on{False{}, j, last}

# the walks from the machine x and the buffers u come to an end
def Stops(+two: Nat, +x: S.Cpu, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, n => Tn.Stops(n, two, S.Cpu.vars(x, Gr.U(two)), u)>

def Start.stops(+two: Nat, at: At) -> Type:
  match at:
    case At{+x, +u, _, _, _, _, _}:
      Stops(two, x, u)

# j turns since the call, and no answer waits
def Later(+j: Nat, now: Now) -> Data:
  match now:
    case Now{+i, _, _, _, +last}:
      Gc.And({i == j : Nat}, {last == False{} : Bool})

def Turns(now: Now) -> Nat:
  match now:
    case Now{j, _, _, _, _}:
      j

def Went(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +at: At, +j: Nat, +vs: Vs(), +more: Vs(), +v: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, w => Sigma<&2, &1, Now, now => Gc.And(Did(g, l, own, cs, s, vs, more, v, ws, w), Gc.And(Later(1n+j, now), Goes.on(g, l, own, es, cs, s, Forks(at, N.Turn.half(ws, w)), now, ws, w))) & (Start.stops(N.Prog.two(g), at) & Rises(l, v, w))>>>

# PREMISE
def Goes.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: At -> @+now: Now ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Before(q, h, x, u, a, i, cs, xs, ys, own, c, es) -> Cut(C.St.vs(x), vm, more) -> Space.is(L.Here.l(h), cs, s) -> Start.is(St.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, at) -> Count.is(St.Prog(I.Tn(h)), L.Here.l(h), c, s, i, Number(now)) ->
      Goes.on(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, V(h, x)) -> Words(St.Prog(I.Tn(h)), own, c, es, k, cs, s, at, So.Out(N.Prog.two(St.Prog(I.Tn(h))), C.St.vs(x), V(h, x))) -> L.OneOf(N.Means(I.Tn(h), a) & Went(St.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, Turns(now), vm, more, V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))

def Came(j: Nat, +g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +more: Vs(), +v: Mm.Buffers) -> Type:
  match j:
    case 0n:
      Went(g, 0n, None{}, Nil{}, cs, s, At{x, u, S.Cells.mem(cs), Se.Cells.shown(cs), Nil{}, Nil{}, Nil{}}, 0n, vs, more, v)
    case 1n+(+p):
      Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, w => Sigma<&2, &1, S.Cpu, y => Gc.And(Did(g, 0n, None{}, cs, s, vs, more, v, ws, w), Hp.Ex(Mm.Buffers, t => Comes.on(g, c, k, cs, s, p, y, t, ws, w))) & Rises(0n, v, w)>>>

# PREMISE
def Comes.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+c: Ss.Call -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+j: Nat -> @+y: S.Cpu -> @+t: Mm.Buffers ->
    {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Before(q, h, x, u, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}) -> Cut(C.St.vs(x), vm, more) -> Space.is(0n, cs, s) ->
      Comes.on(St.Prog(I.Tn(h)), c, k, cs, s, j, y, t, vm, V(h, x)) -> L.OneOf(N.Means(I.Tn(h), a) & Came(j, St.Prog(I.Tn(h)), c, k, cs, s, y, t, vm, more, V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))

# the call before which the first lane collects, at the machine x0
def Before.call(g: N.Prog, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +u: Mm.Buffers, +m: Wds(), +ks: Spots()) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, +ms}:
      Gc.And(N.Calls.in(u, two), Gc.And(N.Call.at(n, ms, top, 0n, c, k, x0, u, Se.Cells.seen(cs, m, ks), s), N.Gathers.at(n, top, c, x0, x, u)))

# a collection leaves the word of the arrays 0
def Gathered(+g: N.Prog, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +m: Wds(), +ks: Spots(), +j: Nat, +vs: Vs(), +more: Vs(), +v: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, w => Gc.And(Did(g, 0n, None{}, cs, s, vs, more, v, ws, w), Gc.And({Me.Read(w, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, t => Gathers.on(g, cs, s, x, u, m, ks, 1n+j, z, t, False{}, ws, w))))) & (Stops(N.Prog.two(g), x, u) & Rises(0n, v, w))>>

# PREMISE
def Gathers.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+x0: S.Cpu -> @+x1: S.Cpu -> @+u1: Mm.Buffers -> @+m: Wds() -> @+ks: Spots() -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+last: Bool ->
    {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Before(q, h, x, u, a, N.Far.gathers{j, last}, cs, xs, ys, None{}, c, es) -> Cut(C.St.vs(x), vm, more) -> Space.is(0n, cs, s) -> Before.call(St.Prog(I.Tn(h)), c, es, k, cs, s, x0, x1, u1, m, ks) ->
      Gathers.on(St.Prog(I.Tn(h)), cs, s, x1, u1, m, ks, j, z, w, last, vm, V(h, x)) -> L.OneOf(N.Means(I.Tn(h), a) & Gathered(St.Prog(I.Tn(h)), cs, s, x1, u1, m, ks, j, vm, more, V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))
