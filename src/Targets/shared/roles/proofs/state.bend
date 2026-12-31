# The state of a role between two steps, and what it stands for
# =============================================================
#
# Three machines run together. The source program runs in Flow as it is written (the run that no helper touches). The
# program of the role runs in Flow, as Select compiled it, with the cuts and the hook. And the role runs in the low
# language. The first and the second one are at the same call of a function; the second one has the frame of a join over each frame
# that waits for a value. The words of the third one hold the trees of the second one.
#
# All relations here are Data but the promise that the values of the pair are right (Rows.gives) and those that name it.

import Base
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../worker.bend as Wo
import ./closed.bend as Cl
import ./mark.bend as Mk
import ./block_spec.bend as S
import ./slots_table.bend as St

# The low language as a machine of a pair
# ---------------------------------------

# a role and where it is
type Cell is Data:
  Cell{p: Nt.Program, s: Nt.State}

def Cell.at(s: Nt.State, p: Nt.Program) -> Cell:
  Cell{p, s}

# n bytes from the address a on. An address counts bytes here
def Cell.read(x: Cell, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Cell{_, Nt.State{m, _, +pages, _, _}}:
      Nt.Mem.bytes(n, a, 0n, m, pages)

def Turn.pulse(t: Nt.Turn, +x: Cell) -> Maybe<&2, H.Pulse<Cell>>:
  match t x:
    case Nt.Turn.ask{bs, s} Cell{p, _}:
      Some{H.Pulse.reply{Cell{p, s}, bs}}
    case Nt.Turn.halt{out} y:
      Some{H.Pulse.end{y, Oc.Outcome.halt{Nil{}, out}}}
    case Nt.Turn.memory{} y:
      Some{H.Pulse.end{y, Oc.Outcome.out_of_memory{}}}
    case Nt.Turn.none{} y:
      Some{H.Pulse.end{y, Oc.Outcome.no_result{}}}
    case Nt.Turn.trap{} y:
      Some{H.Pulse.end{y, Oc.Outcome.trap{}}}
    case Nt.Turn.more{} y:
      Some{H.Pulse.end{y, Oc.Outcome.not_done{}}}
    case Nt.Turn.wrong{} _:
      None{}

# one step with the row bs, of f steps for each call of the module
def Cell.drive(live: H.Live, mapped: Bool, f: Nat, +x: Cell, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Cell>>:
  match x:
    case Cell{+p, +s}:
      Turn.pulse(Nt.Program.turn(f, p, bs, s), Cell{p, s})

# The program of a role
# ---------------------

# x: the layout of the role, and its blocks in Flow: those that Select compiled, the cuts, the hook and the stubs.
# gs: all functions of the role. b: the number of its first own one. s: its slots. cs: its cuts. q: the source program
type Role is Data:
  Role{x: Ss.Fix, gs: Cl.Funs(), b: Nat, s: Sl2.Slots, cs: List<&2, Cu.Cut>, q: Fs.Prog}

# The frame of a join is a frame of Flow too, whose block is stuck. The blocks of the start stand without a gap, so the four
# functions of a main before Code.join get a block that nobody calls
def Stub(b: Nat, w: Fl.Way, n: Nat) -> Fl.Block:
  Fl.Block{Nt.Fn.rt{b}, w, n, Fl.Code.stuck{}}

def Stubs(+b: Nat) -> List<&2, Fl.Block>:
  [Stub(b, Fl.Way.run{}, 0n), Stub(Nat.add(1n, b), Fl.Way.run{}, 0n), Stub(Nat.add(2n, b), Fl.Way.run{}, 0n), Stub(Nat.add(3n, b), Fl.Way.run{}, 0n), Stub(Ma.Code.join(b), Fl.Way.frame{}, 2n)]

# the word of a function that captured nothing
def Fun.val(g: Nt.Fn) -> Fl.Val:
  Fl.Val.fun{g, Fl.Val.nil{}}

# the cut of the frame function f is g
def Cuts.have(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn) -> Data:
  match cs:
    case Nil{}:
      Empty
    case Con{Cu.Cut{+h, _, _, Fl.Block{+k, _, _, _}}, rest}:
      Gc.Alt(Gc.And({f == h : Nt.Fn}, {g == k : Nt.Fn}), Cuts.have(rest, f, g))

# The run of the source program
# -----------------------------

# after t turns, whose requests were asked, the function k gets j. n: the steps of each turn; k0, i0: the first turn;
# rs: the responses from there on, and us those that are left
def Turns.at(t: Nat, +n: Nat, +bs: List<&2, Fl.Block>, +k0: Maybe<&2, Fl.Val>, +i0: T.Bytes(), rs: List<&2, T.Bytes()>, +us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>, +k: Maybe<&2, Fl.Val>, +j: T.Bytes()) -> Data:
  match t rs asked:
    case 0n +vs Nil{}:
      Gc.And({k0 == k : Maybe<&2, Fl.Val>}, Gc.And({i0 == j : T.Bytes()}, {vs == us : List<&2, T.Bytes()>}))
    case 1n+m Con{+r, rest} Con{+a, more}:
      Hp.Ex(Fl.Val, f => Gc.And({Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, Turns.at(m, n, bs, Some{f}, r, rest, us, more, k, j)))
    case _ _ _:
      Empty

# where the run of the source program is: in the turn t of the function k on j, after some steps, at s
type Place is Data:
  Place{t: Nat, k: Maybe<&2, Fl.Val>, j: T.Bytes(), us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>}

def Run.at(r: Ro.Run, p: Place, +s: Fl.Step) -> Data:
  match r p:
    case Ro.Run{+q, _, +i, +rs} Place{+t, +k, +j, +us, +asked}:
      Hp.Ex(Nat, n => Hp.Ex(Nat, m => Gc.And(Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j),
        {Fl.State.run(m, Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}) == s : Fl.Step})))

# The frames of a main
# --------------------

type Answer is Data:
  Answer.open{}
  Answer.local{}
  Answer.value{v: Fl.Val}

# an offer that waits. g: the cut of its frame. The offer real is at the place path after k steps, and o stands for it
type Held is Data:
  Held{g: Nt.Fn, o: Pa.Offer, path: Pa.Path, k: Nat, real: Pa.Offer, a: Answer}

# a frame of the program, and the offer that waits for it
type Row is Data:
  Row{f: Fl.Frame, h: Maybe<&2, Held>}

# the frames of the source program
def Rows.real(rs: List<&2, Row>) -> List<&2, Fl.Frame>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Row{f, _}, rest}:
      Con{f, Rows.real(rest)}

def Join.frame(+b: Nat, g: Nt.Fn) -> Fl.Frame:
  Fl.Frame{Nt.Fn.rt{Ma.Code.join(b)}, Fl.Val.con{Fun.val(g), Fl.Val.nil{}}}

# those of the role
def Rows.role(+b: Nat, rs: List<&2, Row>) -> List<&2, Fl.Frame>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Row{f, None{}}, rest}:
      Con{f, Rows.role(b, rest)}
    case Con{Row{f, Some{Held{g, _, _, _, _, _}}}, rest}:
      Con{Join.frame(b, g), Con{f, Rows.role(b, rest)}}

# the offers that wait, the last one first
def Rows.helds(rs: List<&2, Row>) -> List<&2, Held>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Row{_, None{}}, rest}:
      Rows.helds(rest)
    case Con{Row{_, Some{h}}, rest}:
      Con{h, Rows.helds(rest)}

# Offer.is_like as Data
def Level.same(sent: Fl.Val, +real: Fl.Val) -> Data:
  Gc.Alt({sent == real : Fl.Val}, {Fl.Val.con{sent, Fl.Val.nil{}} == real : Fl.Val})

def Levels.same(sent: Fl.Val, real: Fl.Val) -> Data:
  match sent real:
    case Fl.Val.con{+x, xs} Fl.Val.con{+y, ys}:
      Gc.And(Level.same(x, y), Levels.same(xs, ys))
    case Fl.Val.nil{} Fl.Val.nil{}:
      Unit
    case _ _:
      Empty

def Offer.same(sent: Pa.Offer, real: Pa.Offer) -> Data:
  match sent real:
    case Pa.Offer{+f, vs, +hs} Pa.Offer{+g, us, +ks}:
      Gc.And({f == g : Nt.Fn}, Gc.And({hs == ks : Nc.Holes()}, Levels.same(vs, us)))

# the offer h waits for the frame f of the run r
def Held.fine(+cs: List<&2, Cu.Cut>, r: Ro.Run, +f: Fl.Frame, h: Held) -> Data:
  match r f h:
    case Ro.Run{+q, _, +i, +rs} Fl.Frame{+u, +vs} Held{+g, +o, +path, +k, +real, _}:
      Gc.And(Cuts.have(cs, u, g), Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>},
        Gc.And({Pa.Place.offer(k, Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}) == Some{real} : Maybe<&2, Pa.Offer>}, Offer.same(o, real))))

def Rows.fine(+cs: List<&2, Cu.Cut>, +r: Ro.Run, rs: List<&2, Row>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Row{_, None{}}, rest}:
      Rows.fine(cs, r, rest)
    case Con{Row{f, Some{h}}, rest}:
      Gc.And(Held.fine(cs, r, f, h), Rows.fine(cs, r, rest))

# the pair keeps its promise for each value that came
def Held.gives(+r: Ro.Run, h: Held) -> Type:
  match h:
    case Held{_, +o, _, _, _, Answer.value{+v}}:
      Ro.Offer.gives(r, o, v)
    case _:
      Unit

def Helds.give(+r: Ro.Run, hs: List<&2, Held>) -> Type:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      Held.gives(r, h) & Helds.give(r, rest)

# Slots
# -----

# the word w holds the tree z
def Word.holds(h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd) -> Data:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.Holds(z, m, new, old, w)

# the slot x has the state t, and its word holds the tree z
def Slot.has(x: St.Slot(), +t: Nat, +z: Gc.Tree, +h: Ss.Here) -> Data:
  match x:
    case None{}:
      Empty
    case Some{St.Full{+p, +w}}:
      Gc.And({1n+p == t : Nat}, Word.holds(h, z, w))

def Slot.is_free(+x: St.Slot()) -> Data:
  {x == None{} : St.Slot()}

# the word a of the memory has the number n
def Low.at(h: Ss.Here, +a: Nat, +n: Nat) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      {Nt.Mem.get(m, a) == Nt.Wd.num{n} : Nt.Wd}

# and the word a the U32 u
def Low.word(h: Ss.Here, +a: Nat, +u: U32) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      {Nt.Mem.get(m, a) == S.Wd.u32(u) : Nt.Wd}

# the slots of the role are xs
def Table.at(+s: Sl2.Slots, +xs: St.Slots(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      St.Table(xs, m, Sl2.Slots.states(s), Sl2.Slots.most(s))

# the function that a helper calls for the offer o. Its argument is the value that is not there
def Offer.val(g: Nt.Fn, o: Pa.Offer) -> Fl.Val:
  match o:
    case Pa.Offer{_, vs, _}:
      Fl.Val.fun{g, vs}

# the slot x has the item i. A call that has no cut here can not be read
def Item.at(+cs: List<&2, Cu.Cut>, i: B.Item, +x: St.Slot(), +h: Ss.Here) -> Data:
  match i:
    case B.Item.val{+v}:
      Gc.And(Slot.has(x, Sl2.State.number(Sl2.State.value{}), Re.Tree.of(v), h), Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{}))))
    case B.Item.hole{}:
      Empty
    case B.Item.call{Pa.Offer{+f, +vs, +hs}}:
      Hp.Ex(Nt.Fn, +g => Gc.And(Cuts.have(cs, f, g), Gc.And(Slot.has(x, Sl2.State.number(Sl2.State.value{}), Re.Tree.of(Offer.val(g, Pa.Offer{f, vs, hs})), h), Ss.T(Re.Val.is_good(vs, Re.Place.held{})))))

# a cell with a value has what the talk says of it. One that is free here may be known there: then the role gives up when it is used
def Cell.means(+cs: List<&2, Cu.Cut>, +x: St.Slot(), +k: Nat, +got: Ro.Blocks(), +h: Ss.Here) -> Data:
  Gc.Alt(Slot.is_free(x), Hp.Ex(B.Item, +i => Gc.And({Ro.Table.get(~B.Item, got, U32.from_nat(k)) == Some{i} : Maybe<&2, B.Item>}, Item.at(cs, i, x, h))))

# the slots of each number are that of its ticket and that of its cell. xs: those from the number k on
def Cells.mean(+cs: List<&2, Cu.Cut>, xs: St.Slots(), +k: Nat, +got: Ro.Blocks(), +h: Ss.Here) -> Data:
  match xs:
    case Con{_, Con{x, rest}}:
      Gc.And(Cell.means(cs, x, k, got, h), Cells.mean(cs, rest, 1n+k, got, h))
    case Con{_, Nil{}}:
      Unit
    case Nil{}:
      Unit

# Main
# ----

# what the slot of an offer that waits has, and what the talk says of it. j: its ticket
def Held.slot(+j: Nat, g: Held, +x: St.Slot(), +open: Ro.Table(Ro.Open), +h: Ss.Here) -> Data:
  match g:
    case Held{_, +o, _, _, _, Answer.open{}}:
      Gc.And({St.Slot.state(x) == Sl2.State.number(Sl2.State.open{}) : Nat}, {Ro.Table.get(~Ro.Open, open, U32.from_nat(j)) == Some{Ro.Open{None{}, o}} : Maybe<&2, Ro.Open>})
    case Held{_, _, _, _, _, Answer.local{}}:
      Gc.And({St.Slot.state(x) == Sl2.State.number(Sl2.State.local{}) : Nat}, {Ro.Table.get(~Ro.Open, open, U32.from_nat(j)) == None{} : Maybe<&2, Ro.Open>})
    case Held{_, _, _, _, _, Answer.value{+v}}:
      Gc.And(Slot.has(x, Sl2.State.number(Sl2.State.value{}), Re.Tree.of(v), h), Gc.And({Ro.Table.get(~Ro.Open, open, U32.from_nat(j)) == None{} : Maybe<&2, Ro.Open>},
        Gc.And(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})))))

# the offers that wait, the first one first, have the tickets from j on, and no other ticket is in use
def Tickets.mean(gs: List<&2, Held>, xs: St.Slots(), +j: Nat, +open: Ro.Table(Ro.Open), +h: Ss.Here) -> Data:
  match gs xs:
    case Con{g, rest} Con{x, Con{_, more}}:
      Gc.And(Held.slot(j, g, x, open, h), Tickets.mean(rest, more, 1n+j, open, h))
    case Con{g, +rest} Con{x, Nil{}}:
      Gc.And(Held.slot(j, g, x, open, h), {rest == Nil{} : List<&2, Held>})
    case Con{_, _} Nil{}:
      Empty
    case Nil{} Con{+x, Con{_, more}}:
      Gc.And(Slot.is_free(x), Tickets.mean(Nil{}, more, 1n+j, open, h))
    case Nil{} Con{+x, Nil{}}:
      Slot.is_free(x)
    case Nil{} Nil{}:
      Unit

# the ticket 0 is never used
def Tickets.first(+gs: List<&2, Held>, xs: St.Slots(), +open: Ro.Table(Ro.Open), +h: Ss.Here) -> Data:
  match xs:
    case Con{+x, Con{_, rest}}:
      Gc.And(Slot.is_free(x), Tickets.mean(gs, rest, 1n, open, h))
    case Con{+x, Nil{}}:
      Gc.And(Slot.is_free(x), {gs == Nil{} : List<&2, Held>})
    case Nil{}:
      {gs == Nil{} : List<&2, Held>}

# each open offer has a ticket from 1 to n
def Opens.below(os: Ro.Table(Ro.Open), +n: Nat) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{Ro.Row{+k, _}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n)), Opens.below(rest, n))

# the numbers that steer main. d: words up to the next offer, c: those after the next collection, m: the most words of an offer.
# They change no result, so nothing is said of them but that each is a number of 32 bits
def Free.at(+h: Ss.Here) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, c => Hp.Ex(Nat, m => Gc.And(Gc.And(Low.at(h, Ma.Dist.at(), d), Gc.And(Low.at(h, Ma.Carry.at(), c), Low.at(h, Ma.Most.at(), m))),
    Gc.And({Nt.Nat.fits(d) == True{} : Bool}, Gc.And({Nt.Nat.fits(c) == True{} : Bool}, {Nt.Nat.fits(m) == True{} : Bool}))))))

# what main keeps in its low words and slots while the offers of rs wait
def Main.keeps(r: Role, +rs: List<&2, Row>, +got: Ro.Blocks(), +open: Ro.Table(Ro.Open), +h: Ss.Here) -> Data:
  match r:
    case Role{_, _, _, +s, +cs, _}:
      +hs = Rows.helds(rs)
      +n = List.length(&2, Held, hs)
      Gc.And(Free.at(h), Gc.And(Gc.And(Low.at(h, Ma.Ticket.at(), 1n+n), Gc.Le(n, Ma.Open.most())), Gc.And(Opens.below(open, n),
        Hp.Ex(St.Slots(), xs => Gc.And(Table.at(s, xs, h), Gc.And(Tickets.first(List.reverse(&2, Held, hs), xs, open, h), Cells.mean(cs, xs, 0n, got, h)))))))

# where the program is: it calls a function, or gives a value to the frame on top
type Now is Data:
  Now.call{c: Ss.Call}
  Now.give{v: Fl.Val}

# the call c with other frames
def Call.on(c: Ss.Call, fs: List<&2, Fl.Frame>) -> Ss.Call:
  match c:
    case Ss.Call.done{v}:
      Ss.Call.done{v}
    case Ss.Call.block{f, w, vs, _}:
      Ss.Call.block{f, w, vs, fs}
    case Ss.Call.eval{v, _}:
      Ss.Call.eval{v, fs}
    case Ss.Call.apply{t, f, p, _}:
      Ss.Call.apply{t, f, p, fs}
    case Ss.Call.call{t, q, f, x, _}:
      Ss.Call.call{t, q, f, x, fs}

def Now.on(n: Now, fs: List<&2, Fl.Frame>) -> Ss.Call:
  match n:
    case Now.call{c}:
      Call.on(c, fs)
    case Now.give{v}:
      Ss.Give.call(v, fs)

# the words ws of the heap h make the call c, which the low language makes by o
def Call.at(+x: Ss.Fix, +c: Ss.Call, o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, c))), Gc.And(Ss.Here.tight(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c)))))

# WHILE THE PROGRAM OF A MAIN RUNS. The source program is at the call n with its frames, and the role is at it with those
# of the joins, with the words ws in the heap h
def Main.runs(r: Role, +run: Ro.Run, +p: Place, +n: Now, +rs: List<&2, Row>, +got: Ro.Blocks(), +open: Ro.Table(Ro.Open), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), Now.on(n, Rows.real(rs)))), Gc.And(Rows.fine(cs, run, rs),
        Gc.And(Main.keeps(Role{x, gs, b, s, cs, q}, rs, got, open, h), Gc.And(Mk.Here.marked(h), Call.at(x, Now.on(n, Rows.role(b, rs)), o, ws, h)))))

# why a step ended
type Rest is Data:
  # nothing ran yet
  Rest.new{}
  # with the offer of the frame on top: the call c goes on
  Rest.offered{c: Ss.Call}
  # the value v came to the frame on top, whose offer has no answer
  Rest.waits{v: Fl.Val}
  # with a request: the function k takes the response
  Rest.asked{k: Fl.Val}

def Rest.number(s: Rest) -> Nat:
  match s:
    case Rest.offered{_}:
      1n
    case Rest.waits{_}:
      2n
    case _:
      0n

# a cell of the kind of a frame with the word w and the trees zs
def Kept.tree(w: Nt.Wd, zs: Gc.Tree) -> Gc.Tree:
  Re.Cell.tree(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{w}, zs})

# the frames without the join on top: the call that goes on gets them from its words
def Rows.under(+b: Nat, rs: List<&2, Row>) -> List<&2, Fl.Frame>:
  match rs:
    case Con{Row{f, _}, rest}:
      Con{f, Rows.role(b, rest)}
    case Nil{}:
      Nil{}

def Rows.cut(rs: List<&2, Row>) -> Maybe<&2, Nt.Fn>:
  match rs:
    case Con{Row{_, Some{Held{g, _, _, _, _, _}}}, _}:
      Some{g}
    case _:
      None{}

def Maybe.tree(k: Maybe<&2, Nt.Fn>) -> Gc.Tree:
  match k:
    case Some{g}:
      Re.Tree.of(Fun.val(g))
    case None{}:
      Gc.Tree.nil{}

# the tree of Reg.next then
def Rest.tree(+b: Nat, s: Rest, +rs: List<&2, Row>) -> Gc.Tree:
  match s:
    case Rest.new{}:
      Gc.Tree.leaf{Nt.Wd.nil{}}
    case Rest.offered{+c}:
      +zs = Ss.Call.trees(Call.on(c, Rows.under(b, rs)))
      Kept.tree(Nt.Wd.hdr{2n+Gc.Tree.count(zs), Ss.Call.fn(c)}, Gc.Tree.con{Maybe.tree(Rows.cut(rs)), zs})
    case Rest.waits{v}:
      Kept.tree(Nt.Wd.hdr{3n, Nt.Fn.rt{Ma.Code.join(b)}}, Re.Pair.trees(Re.Frames.tree(Rows.role(b, rs)), Re.Tree.of(v)))
    case Rest.asked{k}:
      Re.Tree.of(k)

# what the source program does then, and what the talk waits for
def Rest.now(s: Rest) -> Maybe<&2, Now>:
  match s:
    case Rest.offered{c}:
      Some{Now.call{c}}
    case Rest.waits{v}:
      Some{Now.give{v}}
    case _:
      None{}

def Rest.is_at(s: Rest, +run: Ro.Run, p: Place, +rs: List<&2, Row>) -> Data:
  match s run p:
    case Rest.new{} Ro.Run{_, _, +i, +us} Place{+t, +k, +j, +vs, +asked}:
      Gc.And({rs == Nil{} : List<&2, Row>}, {Place{t, k, j, vs, asked} == Place{0n, None{}, i, us, Nil{}} : Place})
    case Rest.asked{+f} Ro.Run{+q, +y, +i, +us} Place{+t, +k, +j, +vs, +asked}:
      Gc.And({rs == Nil{} : List<&2, Row>}, Hp.Ex(Nat, n => Hp.Ex(T.Bytes(), a => Hp.Ex(List<&2, T.Bytes()>, bs => Gc.And({asked == List.append(&2, T.Bytes(), bs, [a]) : List<&2, T.Bytes()>},
        Gc.And(Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, us, vs, bs, k, j), {Fs.Flow.turn(n, Fs.Prog.blocks(q), k, j) == Fs.Turn.ask{a, f} : Fs.Turn}))))))
    case Rest.offered{+c} Ro.Run{+q, +y, +i, +us} +p1:
      Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Call.on(c, Rows.real(rs))))
    case Rest.waits{+v} Ro.Run{+q, +y, +i, +us} +p1:
      Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Rows.real(rs))))

def Rest.wait(s: Rest, n: Nat) -> Ro.Wait:
  match s:
    case Rest.new{}:
      Ro.Wait.begin{}
    case Rest.offered{_}:
      Ro.Wait.none{}
    case Rest.waits{_}:
      Ro.Wait.any{[U32.from_nat(n)]}
    case Rest.asked{_}:
      Ro.Wait.response{}

# the talk of a main. What was sent is free again: each offer has the key 0
def Main.talk(t: Ro.Talk, +s: Rest, p: Place, +rs: List<&2, Row>, +got: Ro.Blocks(), +open: Ro.Table(Ro.Open)) -> Data:
  match t p:
    case Ro.Talk{+got2, _, _, +wait, +open2, +work, +rest, +asked2} Place{_, _, _, +us, +asked}:
      Gc.And({got2 == got : Ro.Blocks()}, Gc.And({open2 == open : Ro.Table(Ro.Open)}, Gc.And({work == Nil{} : Ro.Table(Pa.Offer)}, Gc.And({rest == us : List<&2, T.Bytes()>},
        Gc.And({asked2 == asked : List<&2, T.Bytes()>}, {wait == Rest.wait(s, List.length(&2, Held, Rows.helds(rs))) : Ro.Wait})))))

# the word of Reg.next holds the tree z
def Next.holds(h: Ss.Here, +z: Gc.Tree) -> Data:
  match h:
    case Ss.Here{+m, +r, _, +new, +old}:
      Ah.Holds(z, m, new, old, Mk.Regs.next(r))

# BETWEEN TWO STEPS OF A MAIN
def Main.rests(r: Role, +run: Ro.Run, +t: Ro.Talk, +p: Place, +s: Rest, +rs: List<&2, Row>, +got: Ro.Blocks(), +open: Ro.Table(Ro.Open), +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +sl, +cs, +q}:
      Gc.And(Main.talk(t, s, p, rs, got, open), Gc.And(Rest.is_at(s, run, p, rs), Gc.And(Rows.fine(cs, run, rs), Gc.And(Main.keeps(Role{x, gs, b, sl, cs, q}, rs, got, open, h),
        Gc.And(Low.at(h, Ma.Rest.at(), Rest.number(s)), Gc.And(Ss.Here.live(x, h), Next.holds(h, Rest.tree(b, s, rs))))))))

def Talk.first(run: Ro.Run, +main: Bool, +t: Ro.Talk) -> Data:
  match run:
    case Ro.Run{_, _, _, rs}:
      {t == Ro.Talk.new(main, rs) : Ro.Talk}

# nothing ran yet. y: the layout of the target, whose nursery has the slots too
def Role.starts(+y: Rt.Layout, +main: Bool, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Data:
  Gc.And(Talk.first(run, main, t), Hp.Ex(Nat, max => Hp.Ex(List<&2, Bool>, oks => Gc.And({st == Gc.Start.state(y, max, oks) : Nt.State}, Gc.And(Gc.Le(Rt.Layout.pages(y), max), Gc.Le(max, U32.to_nat(Gc.Pages.most())))))))

# THE STATE st OF A MAIN STANDS FOR THE TALK t
def Main.state(+y: Rt.Layout, +r: Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Type:
  Either<Role.starts(y, True{}, run, t, st),
    Sigma<Place, p => Sigma<Rest, s => Sigma<List<&2, Row>, rs => Sigma<Ro.Blocks(), got => Sigma<Ro.Table(Ro.Open), open => Sigma<Ss.Here, h =>
      {st == Ss.Here.state(h) : Nt.State} & Main.rests(r, run, t, p, s, rs, got, open, h) & Helds.give(run, Rows.helds(rs))>>>>>>>

# A helper
# --------
#
# A list of one value has the word of this value. So a call that a helper gets stands for more than one: its levels are those that were
# sent, or some of them are lists of one value. The relation is for any such calls us, and it holds for all of them at once (Work.state).

# the calls us stand where the calls work do
def Works.same(work: Ro.Table(Pa.Offer), us: Ro.Table(Pa.Offer)) -> Data:
  match work us:
    case Con{Ro.Row{+k, o}, rest} Con{Ro.Row{+j, u}, more}:
      Gc.And({k == j : U32}, Gc.And(Offer.same(o, u), Works.same(rest, more)))
    case Nil{} Nil{}:
      Unit
    case _ _:
      Empty

def Hook.frame() -> Fl.Frame:
  Fl.Frame{Cu.Hook.fn(), Fl.Val.nil{}}

# the call o runs in the blocks bs from the cut of its frame to the call c, over the hook
def Job.at(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, o: Pa.Offer, +c: Ss.Call) -> Data:
  match o:
    case Pa.Offer{+f, +vs, +hs}:
      Hp.Ex(Nt.Fn, g => Hp.Ex(Nat, n => Gc.And(Cuts.have(cs, f, g),
        {Fl.State.run(n, bs, Fl.Step.app(bs, False{}, Fl.Val.fun{g, vs}, Fl.Val.nullary(Pg.Program.name.nil()), [Hook.frame()])) == Ss.Call.step(bs, c) : Fl.Step})))

# a call that waits: its ticket, and what its slot has: the call, nothing when it was cancelled, or a word that no call has
type Queued is Data:
  Queued.call{}
  Queued.gone{}
  Queued.bad{}

type Ticket is Data:
  Ticket{t: U32, q: Queued}

# what the slot x of the state t has
def Queued.at(+cs: List<&2, Cu.Cut>, q: Queued, o: Maybe<&2, Pa.Offer>, +t: Nat, +x: St.Slot(), +h: Ss.Here) -> Data:
  match q o:
    case Queued.call{} Some{Pa.Offer{+f, +vs, +hs}}:
      Hp.Ex(Nt.Fn, +g => Gc.And(Cuts.have(cs, f, g), Gc.And(Slot.has(x, t, Re.Tree.of(Offer.val(g, Pa.Offer{f, vs, hs})), h), Ss.T(Re.Val.is_good(vs, Re.Place.held{})))))
    case Queued.bad{} Some{_}:
      Slot.has(x, t, Gc.Tree.leaf{Nt.Wd.opq{}}, h)
    case Queued.gone{} None{}:
      Slot.has(x, t, Gc.Tree.leaf{Nt.Wd.nil{}}, h)
    case _ _:
      Empty

# the state of the slot of a ticket of the queue. next: those after it
def Queue.link(next: List<&2, Ticket>) -> Nat:
  match next:
    case Nil{}:
      1n
    case Con{Ticket{t, _}, _}:
      2n+U32.to_nat(t)

type Linked is Data:
  Linked{n: Nat, q: Queued}

# the ticket t in the queue, with the state of its slot
def Queue.find(ts: List<&2, Ticket>, +t: U32) -> Maybe<&2, Linked>:
  match ts:
    case Nil{}:
      None{}
    case Con{Ticket{+u, q}, +rest}:
      Bool.pick(Maybe<&2, Linked>, U32.is_eq(u, t), Some{Linked{Queue.link(rest), q}}, Queue.find(rest, t))

def Queue.slot(+cs: List<&2, Cu.Cut>, f: Maybe<&2, Linked>, o: Maybe<&2, Pa.Offer>, +x: St.Slot(), +h: Ss.Here) -> Data:
  match f:
    case None{}:
      Slot.is_free(x)
    case Some{Linked{+n, q}}:
      Queued.at(cs, q, o, n, x, h)

# each slot of a ticket has what the queue says. us: the calls of the talk
def Queue.mean(+cs: List<&2, Cu.Cut>, xs: St.Slots(), +k: Nat, +ts: List<&2, Ticket>, +us: Ro.Table(Pa.Offer), +h: Ss.Here) -> Data:
  match xs:
    case Con{x, Con{_, rest}}:
      Gc.And(Queue.slot(cs, Queue.find(ts, U32.from_nat(k)), Ro.Table.get(~Pa.Offer, us, U32.from_nat(k)), x, h), Queue.mean(cs, rest, 1n+k, ts, us, h))
    case Con{x, Nil{}}:
      Queue.slot(cs, Queue.find(ts, U32.from_nat(k)), Ro.Table.get(~Pa.Offer, us, U32.from_nat(k)), x, h)
    case Nil{}:
      Unit

def Queue.has(ts: List<&2, Ticket>, +t: U32) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{Ticket{u, _}, rest}:
      Bool.or(U32.is_eq(u, t), Queue.has(rest, t))

# no ticket is there twice, and each one has a slot that is in use. n: how many are
def Queue.fine(ts: List<&2, Ticket>, +n: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Ticket{+t, _}, +rest}:
      Gc.And({Queue.has(rest, t) == False{} : Bool}, Gc.And(Gc.Lt(Nat.double(U32.to_nat(t)), n), Queue.fine(rest, n)))

def Queue.first(ts: List<&2, Ticket>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{Ticket{t, _}, _}:
      1n+U32.to_nat(t)

def Queue.last(ts: List<&2, Ticket>, n: Nat) -> Nat:
  match ts:
    case Nil{}:
      n
    case Con{Ticket{t, _}, rest}:
      Queue.last(rest, 1n+U32.to_nat(t))

# the call that is under way: its ticket, and its next call
type Busy is Data:
  Busy{t: U32, c: Ss.Call}

# a call that is done in this step, and its value; none: there is no value
type Ended is Data:
  Ended{t: U32, v: Maybe<&2, Fl.Val>}

# each call of the talk is under way, or waits, or is done
def Busy.is(b: Maybe<&2, Busy>, +k: U32) -> Data:
  match b:
    case None{}:
      Empty
    case Some{Busy{+t, _}}:
      {t == k : U32}

def Dones.have(ds: List<&2, Ended>, +k: U32) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{Ended{+t, _}, rest}:
      Gc.Alt({t == k : U32}, Dones.have(rest, k))

def Works.are_known(us: Ro.Table(Pa.Offer), +busy: Maybe<&2, Busy>, +ts: List<&2, Ticket>, +ds: List<&2, Ended>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Ro.Row{+k, _}, rest}:
      Gc.And(Gc.Alt(Busy.is(busy, k), Gc.Alt({Queue.has(ts, k) == True{} : Bool}, Dones.have(ds, k))), Works.are_known(rest, busy, ts, ds))

# whether a call runs, and its ticket
def Busy.low(b: Maybe<&2, Busy>, +h: Ss.Here) -> Data:
  match b:
    case None{}:
      Low.at(h, Wo.Busy.at(), 0n)
    case Some{Busy{+t, _}}:
      Gc.And(Low.at(h, Wo.Busy.at(), 1n), Low.word(h, Wo.Ticket.at(), t))

def Busy.fine(b: Maybe<&2, Busy>, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer)) -> Data:
  match b:
    case None{}:
      Unit
    case Some{Busy{+t, +c}}:
      Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, t) == Some{o} : Maybe<&2, Pa.Offer>}, Gc.And(Job.at(cs, bs, o, c), Ss.T(Ss.Call.is_good(c)))))

# how many words the call made. They change no result: a value can always be refused
def Made.at(+h: Ss.Here) -> Data:
  Hp.Ex(Nat, m => Gc.And(Low.at(h, Wo.Made.at(), m), {Nt.Nat.fits(m) == True{} : Bool}))

# what a helper keeps in its low words and slots. ts: the queue
def Work.keeps(r: Role, +us: Ro.Table(Pa.Offer), +busy: Maybe<&2, Busy>, +ts: List<&2, Ticket>, +ds: List<&2, Ended>, +got: Ro.Blocks(), +h: Ss.Here) -> Data:
  match r:
    case Role{+x, _, _, +s, +cs, _}:
      Gc.And(Made.at(h), Gc.And(Busy.low(busy, h), Gc.And(Busy.fine(busy, cs, Ss.Fix.bs(x), us), Gc.And(Gc.And(Low.at(h, Wo.First.at(), Queue.first(ts)), Low.at(h, Wo.Last.at(), Queue.last(ts, 0n))),
        Gc.And(Works.are_known(us, busy, ts, ds), Hp.Ex(St.Slots(), xs => Gc.And(Table.at(s, xs, h), Gc.And(Queue.fine(ts, St.Len(xs)), Gc.And(Queue.mean(cs, xs, 0n, ts, us, h), Cells.mean(cs, xs, 0n, got, h))))))))))

# the cells of the calls that are done, the last one first (Wo.Fun.reply). A value that is not there is a word that no value has
def Done.tree(v: Maybe<&2, Fl.Val>) -> Gc.Tree:
  match v:
    case Some{u}:
      Re.Tree.of(u)
    case None{}:
      Re.Tree.of(Fun.val(Nt.Fn.rt{Sl.Rt.done()}))

def Dones.tree(ds: List<&2, Ended>, +z: Gc.Tree) -> Data:
  match ds:
    case Nil{}:
      {z == Gc.Tree.leaf{Nt.Wd.nil{}} : Gc.Tree}
    case Con{Ended{+t, +v}, rest}:
      Hp.Ex(Gc.Tree, +y => Hp.Ex(U32, n => Gc.And({z == Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{y, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}, Dones.tree(rest, y))))

# v is what its call comes to in the blocks bs
def Dones.fine(ds: List<&2, Ended>, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer)) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Ended{+t, None{}}, rest}:
      Gc.And({Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, us, t)) == True{} : Bool}, Dones.fine(rest, cs, bs, us))
    case Con{Ended{+t, Some{+v}}, rest}:
      Gc.And(Busy.fine(Some{Busy{t, Ss.Give.call(v, [Hook.frame()])}}, cs, bs, us), Dones.fine(rest, cs, bs, us))

# WHILE A CALL OF A HELPER RUNS: c, with the words ws in the heap h
def Work.runs(r: Role, +us: Ro.Table(Pa.Offer), +t: U32, +c: Ss.Call, +ts: List<&2, Ticket>, +ds: List<&2, Ended>, +got: Ro.Blocks(), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Work.keeps(Role{x, gs, b, s, cs, q}, us, Some{Busy{t, c}}, ts, ds, got, h), Gc.And(Dones.fine(ds, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Dones.tree(ds, z), Next.holds(h, z))), Call.at(x, c, o, ws, h))))

# what Reg.next has at the end of a step: the call that did not come to its end
def Stop.tree(+b: Nat, busy: Maybe<&2, Busy>) -> Gc.Tree:
  match busy:
    case None{}:
      Gc.Tree.leaf{Nt.Wd.nil{}}
    case Some{Busy{_, +c}}:
      +zs = Ss.Call.trees(c)
      +n = Gc.Tree.count(zs)
      Kept.tree(Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}, Gc.Tree.con{Re.Tree.of(Fun.val(Ss.Call.fn(c))), zs})

# the talk of a helper. It makes no offers, and what it sent is never read again
def Work.talk(t: Ro.Talk, +work: Ro.Table(Pa.Offer), +got: Ro.Blocks()) -> Data:
  match t:
    case Ro.Talk{+got2, _, _, +wait, +open, +work2, _, +asked}:
      Gc.And({got2 == got : Ro.Blocks()}, Gc.And({work2 == work : Ro.Table(Pa.Offer)}, Gc.And({open == Nil{} : Ro.Table(Ro.Open)}, Gc.And({asked == Nil{} : List<&2, T.Bytes()>}, {wait == Ro.Wait.none{} : Ro.Wait}))))

# BETWEEN TWO STEPS OF A HELPER, for the calls us
def Work.rests(r: Role, +us: Ro.Table(Pa.Offer), +busy: Maybe<&2, Busy>, +ts: List<&2, Ticket>, +got: Ro.Blocks(), +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Work.keeps(Role{x, gs, b, s, cs, q}, us, busy, ts, Nil{}, got, h), Gc.And(Ss.Here.live(x, h), Next.holds(h, Stop.tree(b, busy))))

# THE STATE st OF A HELPER STANDS FOR THE TALK t: for all calls that those of the talk can stand for
def Work.state(+y: Rt.Layout, +r: Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Type:
  Either<Role.starts(y, False{}, run, t, st),
    Sigma<Ro.Table(Pa.Offer), work => Sigma<Ro.Blocks(), got => Work.talk(t, work, got) &
      (@+us: Ro.Table(Pa.Offer) -> Works.same(work, us) -> Sigma<Maybe<&2, Busy>, busy => Sigma<List<&2, Ticket>, ts => Sigma<Ss.Here, h =>
        {st == Ss.Here.state(h) : Nt.State} & Work.rests(r, us, busy, ts, got, h)>>>)>>>
