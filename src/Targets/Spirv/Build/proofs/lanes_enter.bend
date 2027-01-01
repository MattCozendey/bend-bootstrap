# A lane takes an offer: the statements
# =====================================
#
# UNFINISHED: statements only. A statement is a Type here, X.law; a proof has this type.
#
# lanesboard's Works (../../Machine/proofs/takes_text.bend) ends where Enter of ../../Machine/group.bend begins, with the address of the record in T. Enter has three parts: it
# reads the frame of the offer from the record; Fresh and Clean give the lane its memory (lanes_begin.bend); and the rest makes the own work, and the call that enters the
# frame with a hole. Then Group.decide runs Top one time, which says what the last entry is.
#
# NOT HERE: which offer it is (Works), Fresh and Clean, that the task is one of the program, and the turns after it. The code runs as lane 0 on the view of the slice.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_now.bend as Nw

# The parts of the code
# ---------------------

def Begin() -> Sh.Code:
  G.Seq(G.When(G.V(G.Me()), G.Fresh()), G.Clean())

def Locals() -> Sh.Code:
  Ma.Let(G.T2(), Ma.Shl(G.V(Ma.Fp()), 1), Ma.Put(0, G.V(G.T2()), G.K(0), Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(1)), G.K(Wo.High(Wo.Kind.opq(), 0)), Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(2)), G.V(G.GL()), Ma.Put(0, Ma.Add(G.V(G.T2()), G.K(3)), G.V(G.GH()),
    Ma.Let(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(G.V(G.GL()), 2)}, G.K(1)), Ma.Let(Ma.Acc(), G.None32(), Ma.End())))))))

def Rest() -> Sh.Code:
  G.Hold(G.K(17), G.K(1), Ma.Let(G.Ent(), G.K(1), Ma.Let(G.Fc(), G.K(1), Ma.Let(G.Ripe(), G.K(1), Ma.Let(G.Ready(), G.K(0), G.Hold(G.K(64), G.M(G.K(G.At.own())), G.Hold(G.K(65), G.K(3), G.Root.put(G.K(0), G.V(G.GL()), G.V(G.GH()),
    Ma.Let(Ma.Sp(), G.K(1), Ma.Let(G.Join(), G.K(1), Ma.Let(Ma.Fp(), Ma.Deep(G.K(1)), Ma.Let(Ma.Alt(), Ma.Add(G.V(Ma.Fp()), Ma.Shr(G.V(Ma.Two()), 1)), Locals()))))))))))))

# they are Enter
def parts() -> {G.Enter() == Ma.Let(G.GL(), G.Rec(G.V(G.T()), G.K(0)), Ma.Let(G.GH(), G.Rec(G.V(G.T()), G.K(1)), G.Hold(G.K(G.At.own()), G.V(G.T()), G.Seq(Begin(), Rest())))) : Sh.Code}:
  {==}

# What the parts leave
# --------------------

# the lane knows the frame l, h of the record id, and says that this is its own work
def Named.vars(+vs: List<&2, U32>, +l: U32, +h: U32) -> List<&2, U32>:
  Le.Puts([Le.Known{G.GH(), h}, Le.Known{G.GL(), l}], vs)

def Named(+v: Mm.Buffers, +two: Nat, +id: Nat) -> Mm.Buffers:
  St.After([St.Store{0, J.Link.word(two, G.At.own()), S.Bytes(id)}], v)

# control is the slice of a lane, whose frames have top words of 64 bits
def Slice(+v: Mm.Buffers, +two: Nat, +top: Nat) -> Data:
  Gc.And({two == Nat.double(top) : Nat}, Gc.And(Gc.Le(2n, top), Gc.And({N.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>})))

# the lane has its memory s, with no cell, and the cells c have what they had for all lanes
def Has(+n: Lr.Nums, +ms: Lw.Marks(), +lane: Nat, +c: S.Cells, +s: S.Space, +u: Mm.Buffers) -> Data:
  Gc.And(J.Stands(lane, c, s, u), Gc.And({S.Space.lay(s) == S.Lay{Nil{}, Nil{}} : S.Lay}, Gc.And(S.Space.at(n, u, s), Lw.Words(S.Cells.mem(c), n, ms, u, 1, 0n))))

# w points to the frame f on the frames fs, which are shown
def Shown(c: S.Cells, +f: Fl.Frame, +fs: S.Frames(), +w: Nt.Wd) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{f, fs}), w)

def Offer.fn(o: S.Offer) -> Nt.Fn:
  match o:
    case S.Offer{Fl.Frame{f, _}, _}:
      f

# the words of the call that enters the frame: a hole, and the frame
def Words(+w: Nt.Wd) -> List<&2, Nt.Wd>:
  [Nt.Wd.opq{}, w]

def Trees(c: S.Cells, +s: S.Space, +o: S.Offer, +fs: S.Frames(), +w: Nt.Wd) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(S.Offer.enter(o, fs)), Words(w))

# the machine is at the start of the function at the place at, one call deep
def Cpu(+ws: List<&2, U32>, +top: Nat, +at: U32) -> Data:
  Gc.And(S.Vars.has(ws, Ma.Pc(), U32.inc(at)), Gc.And(S.Vars.has(ws, Ma.Fp(), Gr.U(Fr.Fp(1n, top, False{}))), Gc.And(S.Vars.has(ws, Ma.Alt(), Gr.U(Fr.Alt(1n, top, False{}))), Gc.And(S.Vars.has(ws, Ma.Sp(), 1), S.Vars.has(ws, Ma.Acc(), 4294967295)))))

# the own work is there, but the variables Watch and Phase are not set yet: Tracks without Last
def Works(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: List<&2, U32>, +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      +own = {Some{S.Own{id, o, fs}} : Maybe<&2, S.Own>}
      Gc.And(Gc.And(S.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(ws, G.Ent(), 1), Gc.And(S.Vars.has(ws, G.Fc(), 1), S.Vars.has(ws, G.Join(), 1)))),
        Gc.And(S.Own.at(own, u, two), Gc.And(S.Watched.at(S.Watched.own(own, True{}, Nil{}), m, S.Space.lay(s), shown, S.Space.watch(s, 0n)), Gc.And(S.Space.at(n, u, s), Lw.Words(m, n, ms, u, 1, 0n)))))

def Enter.vars() -> List<&2, U32>:
  [G.GL(), G.GH(), G.T(), G.Ent(), G.Fc(), G.Ripe(), G.Ready(), G.U0(), G.Join(), G.T2(), Ma.Sp(), Ma.Fp(), Ma.Alt(), Ma.Pc(), Ma.Acc()]

def Rest.links(+two: Nat, +top: Nat) -> List<&2, U32>:
  +t = Ls.At(Fr.Fp(1n, top, False{}))
  [J.Link.word(two, 17), J.Link.word(two, 64), J.Link.word(two, 65), t, U32.add(t, 1), U32.add(t, 2), U32.add(t, 3)]

# THE LANE ENTERS the frame of the offer o, whose record is id. l, h: the pointer to this frame, the word w, as the record has it; at: the place of its function. ws1, u1: after Begin,
# where the lane has the memory s and the cells are c. Then the own work is there, and the machine is at the call S.Offer.enter(o, fs). The first watched frame is the word w itself
def Enter.law() -> Type:
  @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+top: Nat -> @+lane: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+c: S.Cells -> @+s: S.Space -> @+ws1: List<&2, U32> -> @+u1: Mm.Buffers ->
  @+l: U32 -> @+h: U32 -> @+w: Nt.Wd -> @+at: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> Slice(v, two, top) -> Slice(u1, two, top) ->
  S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> S.Vars.has(vs, Ma.Two(), Gr.U(two)) -> S.Vars.has(vs, G.T(), S.Bytes(id)) -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool} ->
  S.Note.is(v, id, 0, l) -> S.Note.is(v, id, 1, h) -> Lr.Is(n, w, l, h) -> Lr.Place.at(n, Offer.fn(o), at) ->
  J.Runs(Begin(), Named.vars(vs, l, h), Named(v, two, id), ws1, u1) -> J.Sets(Named.vars(vs, l, h), ws1, [G.T()]) -> S.Link.is(u1, two, G.At.own(), S.Bytes(id)) -> Has(n, ms, lane, c, s, u1) -> Shown(c, S.Offer.frame(o), fs, w) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Enter(), vs, v, ws, u) & Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s) & Cpu(ws, top, at) & Ls.Words(Words(w), n, u, 0, Fr.Fp(1n, top, False{})) & Trees(S.Cells.with(c, m), s, o, fs, w) &
      S.Link.is(u, two, 17, 1) & S.Vars.has(ws, G.Ripe(), 1) & S.Vars.has(ws, G.Ready(), 0) & S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]) &
        J.Sets(vs, ws, Enter.vars()) & J.Writes(u1, u, Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]) & {Nt.Mem.get(m, S.Space.watch(s, 0n)) == w : Nt.Wd}>>>

# when the two words of the room of the watched frames were numbers, they say now that there is one frame
def Counted(+m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +s: S.Space) -> Type:
  @+k: Nat -> Nw.Room.now(m0, s, k) -> Nw.Room.now(m, s, 1n)

# TOP SAYS WHAT THE LAST ENTRY IS, after the lane has entered: then it tracks its task
def Enter.top.law() -> Type:
  @+n: Lr.Nums -> @+ms: Lw.Marks() -> @+two: Nat -> @+lane: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+c: S.Cells -> @+s: S.Space ->
  {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} -> J.Stands(lane, c, s, v) -> S.Vars.has(vs, G.On(), 1) -> S.Vars.has(vs, G.Ripe(), 1) -> Works(id, o, fs, vs, v, n, ms, two, c, s) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, ws, u, n, ms, two, S.Cells.with(c, m), s) & Counted(S.Cells.mem(c), m, s) & S.Wrote(S.Cells.mem(c), m, [J.Watch.spot(s)]) &
      J.Sets(vs, ws, J.Top.vars()) & J.Writes(v, u, Nil{}, J.Top.words(s))>>>
