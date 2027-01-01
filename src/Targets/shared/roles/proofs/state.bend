# The state of a role between two steps, and what it stands for
# =============================================================
#
# Three machines run together. The source program runs in Flow as it is written (the run that no helper touches). The
# program of the role runs in Flow, as Select compiled it, with the cuts and the hook. And the role runs in the low
# language. The first and the second one are at the same call of a function; the second one has the frame of a join over each frame
# that waits for a value. The words of the third one hold the trees of the second one.
#
# What the slots and the low words have of the offers, calls and cells is in talk_held.bend: Main.has and Worker.has.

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
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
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
import ./call_spec.bend as C
import ./talk_held.bend as Th

# The low language as a machine of a pair
# ---------------------------------------

# a role and where it is
type Cell is Data:
  Cell{p: Nt.Program, s: Nt.State}

def Cell.at(s: Nt.State, p: Nt.Program) -> Cell:
  Cell{p, s}

# n bytes from the address a on, when the memory has all of them. An address counts bytes here
def Cell.read(x: Cell, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Cell{_, Nt.State{+m, _, +pages, _, _}}:
      Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pages))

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

def Role.fix(r: Role) -> Ss.Fix:
  match r:
    case Role{x, _, _, _, _, _}:
      x

def Role.cuts(r: Role) -> List<&2, Cu.Cut>:
  match r:
    case Role{_, _, _, _, cs, _}:
      cs

# The frame of a join is a frame of Flow too, whose block is stuck. The blocks of the start stand without a gap, so the four
# functions of a main before Code.join get a block that nobody calls
def Stub(b: Nat, w: Fl.Way, n: Nat) -> Fl.Block:
  Fl.Block{Nt.Fn.rt{b}, w, n, Fl.Code.stuck{}}

def Stubs(+b: Nat) -> List<&2, Fl.Block>:
  [Stub(b, Fl.Way.run{}, 0n), Stub(Nat.add(1n, b), Fl.Way.run{}, 0n), Stub(Nat.add(2n, b), Fl.Way.run{}, 0n), Stub(Nat.add(3n, b), Fl.Way.run{}, 0n), Stub(Ma.Code.join(b), Fl.Way.frame{}, 2n)]

# the word of a function that captured nothing
def Fun.val(g: Nt.Fn) -> Fl.Val:
  Fl.Val.fun{g, Fl.Val.nil{}}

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

# where the run of the source program is: in the turn t of the function k on j, after m steps, at s. The last of these steps is a real one: the
# program goes on before it
type Place is Data:
  Place{t: Nat, m: Nat, k: Maybe<&2, Fl.Val>, j: T.Bytes(), us: List<&2, T.Bytes()>, asked: List<&2, T.Bytes()>}

def Run.at(r: Ro.Run, p: Place, +s: Fl.Step) -> Data:
  match r p:
    case Ro.Run{+q, _, +i, +rs} Place{+t, +m, +k, +j, +us, +asked}:
      Hp.Ex(Nat, n => Gc.And(Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j),
        Gc.And({Fl.State.run(m, Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}) == s : Fl.Step},
          Ss.T(Rf.is_next(Fl.State.run(Nat.sub(m, 1n), Fs.Prog.blocks(q), Fl.Step.next{Fs.Turn.start(k, j)}))))))

# The frames of a main
# --------------------

# an offer that waits. g: the cut of its frame. The offer real is at the place path after k steps, and mine stands for it
type Held is Data:
  Held{g: Nt.Fn, path: Pa.Path, k: Nat, real: Pa.Offer, mine: Th.Mine}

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
    case Con{Row{f, Some{Held{g, _, _, _, _}}}, rest}:
      Con{Join.frame(b, g), Con{f, Rows.role(b, rest)}}

# the offers that wait, the last one first
def Rows.mines(rs: List<&2, Row>) -> List<&2, Th.Mine>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Row{_, None{}}, rest}:
      Rows.mines(rest)
    case Con{Row{_, Some{Held{_, _, _, _, m}}}, rest}:
      Con{m, Rows.mines(rest)}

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

# u is the call that the place x needs after k steps, or x is a frame that gets stuck before it needs one, with its values that go over
# (Offer.is_needed and Offer.is_stuck of role.bend, with u itself)
def Place.has(+bs: List<&2, Fl.Block>, x: Pa.Place, +k: Nat, +u: Pa.Offer) -> Data:
  match x u:
    case Pa.Place{Fl.Frame{+f, +vs}, +gs} Pa.Offer{+g, +us, +hs}:
      Gc.Alt({Pa.Place.offer(k, bs, Pa.Place{Fl.Frame{f, vs}, gs}) == Some{Pa.Offer{g, us, hs}} : Maybe<&2, Pa.Offer>},
        Gc.And(Gc.And({f == g : Nt.Fn}, {Ro.Holes.are_in(gs, hs) == True{} : Bool}), Gc.And({us == Ro.Values.left(vs, hs, 1n) : Fl.Val},
          {Ro.Step.sticks(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs) == True{} : Bool})))

def Offer.holes(o: Pa.Offer) -> Nc.Holes():
  match o:
    case Pa.Offer{_, _, hs}:
      hs

# the code of the block b, which has n values, can be cut when those at hs are not there
def Block.is_cut(b: Maybe<&2, Fl.Block>, +n: Nat, +hs: Nc.Holes()) -> Bool:
  match b:
    case Some{Fl.Block{_, _, _, c}}:
      Maybe.is_some(&2, Fl.Code, Cu.Code.cut(c, n, hs, Cu.End.value{}))
    case None{}:
      False{}

# the offer h waits for the frame f of the run r. Without Block.is_cut a frame could get stuck at a hole after its push, where its cut is past the hook
def Held.fine(+cs: List<&2, Cu.Cut>, r: Ro.Run, +f: Fl.Frame, h: Held) -> Data:
  match r f h:
    case Ro.Run{+q, _, +i, +rs} Fl.Frame{+u, +vs} Held{+g, +path, +k, +real, Th.Mine{+o, _}}:
      Gc.And(C.Cuts.has(cs, u, g, Fl.Val.length(vs)), Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{u, vs}, [0n]}} : Maybe<&2, Pa.Place>},
        Gc.And(Place.has(Fs.Prog.blocks(q), Pa.Place{Fl.Frame{u, vs}, [0n]}, k, real), Gc.And(Offer.same(o, real), Ss.T(Block.is_cut(Fl.Block.find(Fs.Prog.blocks(q), u), 1n+Fl.Val.length(vs), Offer.holes(real)))))))

def Rows.fine(+cs: List<&2, Cu.Cut>, +r: Ro.Run, rs: List<&2, Row>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Row{_, None{}}, rest}:
      Rows.fine(cs, r, rest)
    case Con{Row{f, Some{h}}, rest}:
      Gc.And(Held.fine(cs, r, f, h), Rows.fine(cs, r, rest))

# Low words and slots
# -------------------

# the word a of the memory has the number n
def Low.at(h: Ss.Here, +a: Nat, +n: Nat) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      {Nt.Mem.get(m, a) == Nt.Wd.num{n} : Nt.Wd}

# the slots of the role stand for ss
def Table.at(+s: Sl2.Slots, +ss: Th.Seens(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Hp.Ex(St.Slots(), xs => Th.Table(ss, xs, m, new, old, Sl2.Slots.states(s), Sl2.Slots.most(s)))

# the frame below all others, which a role writes in its first step and which stays
def Bottom.at(+h: Ss.Here) -> Data:
  Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())

# Reg.from is an address, and not past Reg.top, which is in the memory: a collection of a role takes the words between them (collect_keeps.bend)
def Spans.at(h: Ss.Here) -> Data:
  match h:
    case Ss.Here{_, Gc.Regs{_, _, +from, _, +top, _, +end, _}, _, _, _}:
      Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end)))

# what stays of both roles from the first step on
def Floor.at(+h: Ss.Here) -> Data:
  Gc.And(Bottom.at(h), Spans.at(h))

# Main
# ----

# the numbers that steer main. d: words up to the next offer, c: those after the next collection, m: the most words of an offer.
# They change no result. The code adds d or c to an address, so they are small. The writer of an offer has room for m words
def Small(+n: Nat) -> Data:
  Gc.Le(n, U32.to_nat(1073741824))

def Free.at(+h: Ss.Here) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, c => Hp.Ex(Nat, m => Gc.And(Gc.And(Low.at(h, Ma.Dist.at(), d), Gc.And(Low.at(h, Ma.Carry.at(), c), Low.at(h, Ma.Most.at(), m))),
    Gc.And(Small(d), Gc.And(Small(c), Gc.Le(m, Ma.Offer.words())))))))

# what main keeps in its low words and slots while the offers of rs wait. t: only its cells, offers and calls are read
def Main.keeps(r: Role, +rs: List<&2, Row>, +t: Ro.Talk, +h: Ss.Here) -> Data:
  match r h:
    case Role{_, _, _, +s, _, _} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Free.at(Ss.Here{m, g, e, new, old}), Hp.Ex(Th.Seens(), ss => Gc.And(Table.at(s, ss, Ss.Here{m, g, e, new, old}), Gc.And(Th.Main.has(t, Rows.mines(rs), ss, m), Floor.at(Ss.Here{m, g, e, new, old})))))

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

# while the program runs the talk waits for nothing
def Main.talks(t: Ro.Talk, p: Place) -> Data:
  match t p:
    case Ro.Talk{_, _, _, +wait, _, _, +rest, +asked2} Place{_, _, _, _, +us, +asked}:
      Gc.And({rest == us : List<&2, T.Bytes()>}, Gc.And({asked2 == asked : List<&2, T.Bytes()>}, {wait == Ro.Wait.none{} : Ro.Wait}))

# WHILE THE PROGRAM OF A MAIN RUNS. The source program is at the call n with its frames, and the role is at it with those
# of the joins, with the words ws in the heap h
def Main.runs(r: Role, +run: Ro.Run, +p: Place, +n: Now, +rs: List<&2, Row>, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), Now.on(n, Rows.real(rs)))), Gc.And(Rows.fine(cs, run, rs),
        Gc.And(Main.keeps(Role{x, gs, b, s, cs, q}, rs, t, h), Gc.And(Gc.And(Mk.Here.marked(h), Low.at(h, Ma.Rest.at(), 0n)), Gc.And(Call.at(x, Now.on(n, Rows.role(b, rs)), o, ws, h), Main.talks(t, p))))))

# The cut of a frame
# ------------------
#
# When a frame with an offer gets its value and the main has the value y of the offer, the cut of the frame runs in place of the frame. Its
# hook takes y from the slot of the offer, which has no ticket any more.

# what main keeps then: the offers of rs, and the value y after them
def Cut.keeps(r: Role, +rs: List<&2, Row>, +y: Fl.Val, +t: Ro.Talk, +h: Ss.Here) -> Data:
  match r h:
    case Role{_, _, _, +s, _, _} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Free.at(Ss.Here{m, g, e, new, old}), Hp.Ex(Th.Seens(), ss => Gc.And(Table.at(s, ss, Ss.Here{m, g, e, new, old}), Gc.And(Gc.And(Th.Main.has(t, Rows.mines(rs), ss, m), Floor.at(Ss.Here{m, g, e, new, old})),
        Gc.And(Gc.Le(1n+List.length(&2, Th.Mine, Rows.mines(rs)), Ma.Open.most()), {Th.Seens.at(ss, Nat.mul(2n, 1n+List.length(&2, Th.Mine, Rows.mines(rs)))) == Some{Th.Now.seen(Th.Now.value{y})} : Maybe<&2, Th.Seen>})))))

def Held.end(j: Held, +y: Fl.Val) -> Held:
  match j:
    case Held{g, path, k, real, Th.Mine{o, _}}:
      Held{g, path, k, real, Th.Mine{o, Th.Now.value{y}}}

def Held.cut(j: Held) -> Nt.Fn:
  match j:
    case Held{g, _, _, _, _}:
      g

# WHILE THE CUT OF THE FRAME f RUNS on the value v. Its words are those of the call of f, and the source program is at this call. The word
# of the cell of f names f. rs: the frames below, j: the offer
def Main.cuts(r: Role, +run: Ro.Run, +p: Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Held, +rs: List<&2, Row>, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Con{f, Rows.real(rs)}))), Gc.And(Rows.fine(cs, run, Con{Row{f, Some{Held.end(j, y)}}, rs}),
        Gc.And(Cut.keeps(Role{x, gs, b, s, cs, q}, rs, y, t, h), Gc.And(Gc.And(Mk.Here.marked(h), Low.at(h, Ma.Rest.at(), 0n)), Gc.And(Main.talks(t, p),
          Gc.And({Ss.Go.fn(o) == Some{Held.cut(j)} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(v, Con{f, Rows.role(b, rs)})), ws), Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{f, Rows.role(b, rs)})))))))))))

# why a step ended
type Rest is Data:
  # nothing ran yet. Role.starts has this state, and Main.between never
  Rest.new{}
  # with the offer of the frame on top: the call c goes on
  Rest.offered{c: Ss.Call}
  # the value v came to the frame on top, whose offer has no answer
  Rest.waits{v: Fl.Val}
  # with a request: the function k takes the response
  Rest.asked{k: Fl.Val}

def Rest.is_new(s: Rest) -> Bool:
  match s:
    case Rest.new{}:
      True{}
    case _:
      False{}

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
    case Con{Row{_, Some{Held{g, _, _, _, _}}}, _}:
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
    case Rest.new{} Ro.Run{_, _, +i, +us} Place{+t, +m, +k, +j, +vs, +asked}:
      Gc.And({rs == Nil{} : List<&2, Row>}, {Place{t, m, k, j, vs, asked} == Place{0n, 0n, None{}, i, us, Nil{}} : Place})
    case Rest.asked{+f} Ro.Run{+q, +y, +i, +us} Place{+t, _, +k, +j, +vs, +asked}:
      Gc.And({rs == Nil{} : List<&2, Row>}, Hp.Ex(Nat, n => Hp.Ex(T.Bytes(), a => Hp.Ex(List<&2, T.Bytes()>, bs => Gc.And({asked == List.append(&2, T.Bytes(), bs, [a]) : List<&2, T.Bytes()>},
        Gc.And(Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, us, vs, bs, k, j), {Fs.Flow.turn(n, Fs.Prog.blocks(q), k, j) == Fs.Turn.ask{a, f} : Fs.Turn}))))))
    case Rest.offered{+c} Ro.Run{+q, +y, +i, +us} +p1:
      Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Call.on(c, Rows.real(rs))))
    case Rest.waits{+v} Ro.Run{+q, +y, +i, +us} +p1:
      Run.at(Ro.Run{q, y, i, us}, p1, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Rows.real(rs))))

# whether the last word of the call c has its frames: an offer comes at the jump of such a call only
def Call.ends_with_frames(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      False{}
    case Ss.Call.block{_, Fl.Way.run{}, _, _}:
      True{}
    case Ss.Call.block{_, Fl.Way.fun{d}, _, _}:
      Bool.not(d)
    case Ss.Call.block{_, Fl.Way.exp{}, _, _}:
      True{}
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      False{}
    case Ss.Call.eval{_, _}:
      True{}
    case Ss.Call.apply{_, _, _, _}:
      True{}
    case Ss.Call.call{_, _, _, _, _}:
      True{}

def Rows.are_offered(+rs: List<&2, Row>) -> Data:
  Ss.T(Maybe.is_some(&2, Nt.Fn, Rows.cut(rs)))

# the words of Reg.next are good, and few enough to go on. After an offer and while main waits, the frame on top has an offer
def Rest.fine(+b: Nat, s: Rest, +rs: List<&2, Row>) -> Data:
  match s:
    case Rest.new{}:
      Unit
    case Rest.offered{+c}:
      Gc.And(Gc.And(Rows.are_offered(rs), Ss.T(Call.ends_with_frames(c))), Gc.And(Ss.T(Ss.Call.is_good(Call.on(c, Rows.role(b, rs)))), Gc.Lt(Gc.Tree.count(Ss.Call.trees(c)), 1n+Ma.Args.most())))
    case Rest.waits{+v}:
      Gc.And(Rows.are_offered(rs), Ss.T(Ss.Call.is_good(Ss.Give.call(v, Rows.role(b, rs)))))
    case Rest.asked{+k}:
      Gc.And(Ss.T(Fl.Val.is_term(k)), Ss.T(Re.Val.is_good(k, Re.Place.value{})))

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

# what the talk says of the turns
def Main.talk(t: Ro.Talk, +s: Rest, p: Place, +rs: List<&2, Row>) -> Data:
  match t p:
    case Ro.Talk{_, _, _, +wait, _, _, +rest, +asked2} Place{_, _, _, _, +us, +asked}:
      Gc.And({rest == us : List<&2, T.Bytes()>}, Gc.And({asked2 == asked : List<&2, T.Bytes()>}, {wait == Rest.wait(s, List.length(&2, Th.Mine, Rows.mines(rs))) : Ro.Wait}))

# the word of Reg.next holds the tree z
def Next.holds(h: Ss.Here, +z: Gc.Tree) -> Data:
  match h:
    case Ss.Here{+m, +r, _, +new, +old}:
      Ah.Holds(z, m, new, old, Mk.Regs.next(r))

# BETWEEN TWO STEPS OF A MAIN
def Main.rests(r: Role, +run: Ro.Run, +t: Ro.Talk, +p: Place, +s: Rest, +rs: List<&2, Row>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +sl, +cs, +q}:
      Gc.And(Main.talk(t, s, p, rs), Gc.And(Rest.is_at(s, run, p, rs), Gc.And(Gc.And(Rest.fine(b, s, rs), Rows.fine(cs, run, rs)), Gc.And(Main.keeps(Role{x, gs, b, sl, cs, q}, rs, t, h),
        Gc.And(Low.at(h, Ma.Rest.at(), Rest.number(s)), Gc.And(Ss.Here.live(x, h), Next.holds(h, Rest.tree(b, s, rs))))))))

# the same after a step: one ran, so its end is there
def Main.between(r: Role, +run: Ro.Run, +t: Ro.Talk, +p: Place, +s: Rest, +rs: List<&2, Row>, +h: Ss.Here) -> Data:
  Gc.And({Rest.is_new(s) == False{} : Bool}, Main.rests(r, run, t, p, s, rs, h))

def Talk.first(run: Ro.Run, +main: Bool, +t: Ro.Talk) -> Data:
  match run:
    case Ro.Run{_, _, _, rs}:
      {t == Ro.Talk.new(main, rs) : Ro.Talk}

# nothing ran yet. y: the layout of the target, whose nursery has the slots too; max: the pages that the engine can give
def Role.starts(+y: Rt.Layout, +max: Nat, +main: Bool, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Data:
  Gc.And(Talk.first(run, main, t), Hp.Ex(List<&2, Bool>, oks => Gc.And({st == Gc.Start.state(y, max, oks) : Nt.State}, Gc.And(Gc.Le(Rt.Layout.pages(y), max), Gc.Le(max, U32.to_nat(Gc.Pages.most()))))))

# THE STATE st OF A MAIN STANDS FOR THE TALK t
def Main.state(+y: Rt.Layout, +r: Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Type:
  Either<Role.starts(y, Ss.Fix.max(Role.fix(r)), True{}, run, t, st),
    Sigma<Place, p => Sigma<Rest, s => Sigma<List<&2, Row>, rs => Sigma<Ss.Here, h =>
      {st == Ss.Here.state(h) : Nt.State} & Main.between(r, run, t, p, s, rs, h) & Th.Mines.right(run, Rows.mines(rs))>>>>>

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

# the call o runs in the blocks bs from the cut of its frame to the call c in n steps, over the hook
def Job.at(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, o: Pa.Offer, +n: Nat, +c: Ss.Call) -> Data:
  match o:
    case Pa.Offer{+f, +vs, +hs}:
      Hp.Ex(Nt.Fn, +g => Gc.And(C.Cuts.has(cs, f, g, Fl.Val.length(vs)),
        {Fl.State.run(n, bs, Fl.Step.app(bs, False{}, Fl.Val.fun{g, vs}, Fl.Val.nullary(Pg.Program.name.nil()), [Hook.frame()])) == Ss.Call.step(bs, c) : Fl.Step}))

def Fn.is_hook(f: Nt.Fn) -> Bool:
  Nt.Fn.is_eq(f, Cu.Hook.fn())

def Val.is_nil(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

# the last frame is that of the hook, and no other one
def Frames.over(fs: List<&2, Fl.Frame>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Fl.Frame{f, vs}, Nil{}}:
      Fn.is_hook(f) && Val.is_nil(vs)
    case Con{Fl.Frame{f, _}, rest}:
      Bool.not(Fn.is_hook(f)) && Frames.over(rest)

# the values and the frames of the hook when it gets a value
def Hook.has(w: Fl.Way, vs: Fl.Val, fs: List<&2, Fl.Frame>) -> Bool:
  match w vs fs:
    case Fl.Way.frame{} Fl.Val.con{_, Fl.Val.nil{}} Nil{}:
      True{}
    case _ _ _:
      False{}

# c comes over the hook: it gives a value to it, or it is a call of the program with the hook below all its frames. The states of Flow do not say it,
# as two blocks can have one code
def Call.over(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      False{}
    case Ss.Call.block{+f, w, vs, +fs}:
      Bool.pick(Bool, Fn.is_hook(f), Hook.has(w, vs, fs), Frames.over(fs))
    case Ss.Call.eval{_, fs}:
      Frames.over(fs)
    case Ss.Call.apply{_, _, _, fs}:
      Frames.over(fs)
    case Ss.Call.call{_, _, _, _, fs}:
      Frames.over(fs)

# the call with the ticket t is at c after n steps. us: the calls
def Jobs.at(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +t: U32, +n: Nat, +c: Ss.Call) -> Data:
  Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, t) == Some{o} : Maybe<&2, Pa.Offer>}, Gc.And(Job.at(cs, bs, o, n, c), Gc.And(Ss.T(Ss.Call.is_good(c)), Ss.T(Call.over(c))))))

# how many words the call that runs made. They change no result: a value can always be refused
def Made.at(run: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  match run:
    case Nil{}:
      Unit
    case Con{_, _}:
      Hp.Ex(Nat, m => Gc.And(Low.at(h, Wo.Made.at(), m), Small(m)))

# the address from which on the words of the call count
def Base.at(h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +g, _, _, _}:
      Hp.Ex(Nat, a => Gc.And({Nt.Mem.get(m, Wo.Base.at()) == Nt.Wd.adr{a} : Nt.Wd}, Gc.Le(a, Gc.Regs.hp(g))))

# what a step counts while a call runs: the calls that are done, and the collections
def Counts.at(+ds: List<&2, Th.Call>, +h: Ss.Here) -> Data:
  +n = List.length(&2, Th.Call, ds)
  Gc.And(Gc.And(Low.at(h, Wo.Done.at(), n), Gc.Lt(n, Wo.Done.most())), Gc.And(Hp.Ex(Nat, i => Gc.And(Low.at(h, Wo.Turns.at(), i), Gc.Lt(i, Wo.Turns.most()))), Base.at(h)))

# what a helper keeps in its low words and slots. run: the call that runs; ds: those that are done in this step; qs: those that wait
def Work.keeps(r: Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  match r h:
    case Role{_, _, _, +s, +cs, _} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Made.at(run, Ss.Here{m, g, e, new, old}), Hp.Ex(Th.Seens(), ss => Gc.And(Table.at(s, ss, Ss.Here{m, g, e, new, old}), Gc.And(Th.Worker.has(t, cs, run, ds, qs, ss, m), Floor.at(Ss.Here{m, g, e, new, old})))))

# the value of a call that is done; none: there is no value, and the word is one that no value has
def Done.tree(v: Maybe<&2, Fl.Val>) -> Gc.Tree:
  match v:
    case Some{u}:
      Re.Tree.of(u)
    case None{}:
      Re.Tree.of(Fun.val(Nt.Fn.rt{Sl.Rt.done()}))

# the cells of the calls that are done, the last one first (Wo.Fun.reply). n: how many words the value has, or Wo.Value.words() when it has more
def Dones.tree(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +z: Gc.Tree) -> Data:
  match ds vs:
    case Nil{} Nil{}:
      {z == Gc.Tree.leaf{Nt.Wd.nil{}} : Gc.Tree}
    case Con{Th.Call{+t, _}, rest} Con{+v, more}:
      Hp.Ex(Gc.Tree, +y => Hp.Ex(U32, n => Gc.And({z == Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{y, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}) : Gc.Tree}, Gc.And(Gc.Le(U32.to_nat(n), Wo.Value.words()), Dones.tree(rest, more, y)))))
    case _ _:
      Empty

# v is what its call comes to in the blocks bs
def Dones.fine(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer)) -> Data:
  match ds vs:
    case Nil{} Nil{}:
      Unit
    case Con{_, rest} Con{None{}, more}:
      Dones.fine(rest, more, cs, bs, us)
    case Con{Th.Call{+t, _}, rest} Con{Some{+v}, more}:
      Gc.And(Gc.And(Ss.T(Fl.Val.is_term(v)), Hp.Ex(Nat, n => Jobs.at(cs, bs, us, t, n, Ss.Give.call(v, [Hook.frame()])))), Dones.fine(rest, more, cs, bs, us))
    case _ _:
      Empty

# a helper only waits for calls, and asks nothing
def Work.talk(t: Ro.Talk) -> Data:
  match t:
    case Ro.Talk{_, _, _, +wait, _, _, _, +asked}:
      Gc.And({asked == Nil{} : List<&2, T.Bytes()>}, {wait == Ro.Wait.none{} : Ro.Wait})

# WHILE A CALL OF A HELPER RUNS: that with the ticket k, after i steps at the call c, with the words ws in the heap h. vs: the values of those of ds
def Work.runs(r: Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Work.keeps(Role{x, gs, b, s, cs, q}, t, [Th.Call{k, u}], ds, qs, h), Gc.And(Gc.And(Jobs.at(cs, Ss.Fix.bs(x), us, k, i, c), Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us)),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Dones.tree(ds, vs, z), Next.holds(h, z))), Gc.And(Call.at(x, c, o, ws, h), Gc.And(Counts.at(ds, h), Work.talk(t))))))

# how a step of a helper stops
type Stop is Data:
  # with nothing to do, or with as many calls done as a step can have
  Stop.none{}
  # before Fun.next: there was no room for the next call, or too many collections came
  Stop.next{}
  # the call that runs could not be read, and there was no room to say so
  Stop.refused{}
  # the call that runs is at c
  Stop.at{c: Ss.Call}

# how many words the function that goes on takes
def Stop.words(s: Stop) -> Nat:
  match s:
    case Stop.none{}:
      0n
    case Stop.next{}:
      0n
    case Stop.refused{}:
      2n
    case Stop.at{d}:
      Gc.Tree.count(Ss.Call.trees(d))

# the function f of the runtime and its words, as a collection leaves them
def Stop.cell(+b: Nat, +f: Nt.Fn, +zs: Gc.Tree) -> Gc.Tree:
  +n = Gc.Tree.count(zs)
  Kept.tree(Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wo.Code.resume(b, n)}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f}}, zs})

# the words of the hook when a call has no value
def Refused.trees() -> Gc.Tree:
  Gc.Tree.con{Done.tree(None{}), Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.nil{}}, Gc.Tree.nil{}}}

# what Reg.next has then
def Stop.tree(+b: Nat, s: Stop) -> Gc.Tree:
  match s:
    case Stop.none{}:
      Gc.Tree.leaf{Nt.Wd.nil{}}
    case Stop.next{}:
      Stop.cell(b, Nt.Fn.rt{Wo.Code.next(b)}, Gc.Tree.nil{})
    case Stop.refused{}:
      Stop.cell(b, Cu.Hook.fn(), Refused.trees())
    case Stop.at{+d}:
      Stop.cell(b, Ss.Call.fn(d), Ss.Call.trees(d))

def Stop.fine(run: List<&2, Th.Call>, s: Stop, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer)) -> Data:
  match run s:
    case Nil{} Stop.none{}:
      Unit
    case Nil{} Stop.next{}:
      Unit
    case Con{_, Nil{}} Stop.refused{}:
      Unit
    case Con{Th.Call{+k, _}, Nil{}} Stop.at{+d}:
      Gc.And(Hp.Ex(Nat, n => Jobs.at(cs, bs, us, k, n, d)), Gc.Lt(Gc.Tree.count(Ss.Call.trees(d)), Wo.Words.most()))
    case _ _:
      Empty

# BETWEEN TWO STEPS OF A HELPER, for the calls us
def Work.rests(r: Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Stop, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Work.keeps(Role{x, gs, b, s, cs, q}, t, run, Nil{}, qs, h), Gc.And(Stop.fine(run, c, cs, Ss.Fix.bs(x), us), Gc.And(Ss.Here.live(x, h), Next.holds(h, Stop.tree(b, c)))))

# WHEN THE CALL k OF A HELPER HAS NO VALUE, since it could not be read: at the hook with the words ws
def Work.refuses(r: Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +u: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Work.keeps(Role{x, gs, b, s, cs, q}, t, [Th.Call{k, u}], ds, qs, h), Gc.And(Dones.fine(ds, vs, cs, Ss.Fix.bs(x), us),
        Gc.And(Hp.Ex(Gc.Tree, z => Gc.And(Dones.tree(ds, vs, z), Next.holds(h, z))), Gc.And(Gc.And({Ss.Go.fn(o) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, Refused.trees(), ws))),
          Gc.And(Counts.at(ds, h), Work.talk(t))))))

def Talk.work(t: Ro.Talk) -> Ro.Table(Pa.Offer):
  match t:
    case Ro.Talk{_, _, _, _, _, work, _, _}:
      work

# x before each one of vss, then tail
def Levels.with(+x: Fl.Val, vss: List<&2, Fl.Val>, tail: List<&2, Fl.Val>) -> List<&2, Fl.Val>:
  match vss:
    case Nil{}:
      tail
    case Con{vs, rest}:
      Con{Fl.Val.con{x, vs}, Levels.with(x, rest, tail)}

# all levels that vs can stand for
def Levels.likes(vs: Fl.Val) -> List<&2, Fl.Val>:
  match vs:
    case Fl.Val.con{+x, xs}:
      +rest = Levels.likes(xs)
      Levels.with(x, rest, Levels.with(Fl.Val.con{x, Fl.Val.nil{}}, rest, Nil{}))
    case Fl.Val.nil{}:
      [Fl.Val.nil{}]
    case _:
      Nil{}

# a row before each one of uss, then tail
def Works.with(+k: U32, +o: Pa.Offer, uss: List<&2, Ro.Table(Pa.Offer)>, tail: List<&2, Ro.Table(Pa.Offer)>) -> List<&2, Ro.Table(Pa.Offer)>:
  match uss:
    case Nil{}:
      tail
    case Con{us, rest}:
      Con{Con{Ro.Row{k, o}, us}, Works.with(k, o, rest, tail)}

def Works.each(+k: U32, +f: Nt.Fn, +hs: Nc.Holes(), vss: List<&2, Fl.Val>, +uss: List<&2, Ro.Table(Pa.Offer)>) -> List<&2, Ro.Table(Pa.Offer)>:
  match vss:
    case Nil{}:
      Nil{}
    case Con{vs, rest}:
      Works.with(k, Pa.Offer{f, vs, hs}, uss, Works.each(k, f, hs, rest, uss))

# all calls that those of work can stand for: each us with Works.same(work, us)
def Works.likes(work: Ro.Table(Pa.Offer)) -> List<&2, Ro.Table(Pa.Offer)>:
  match work:
    case Nil{}:
      [Nil{}]
    case Con{Ro.Row{k, Pa.Offer{f, vs, hs}}, rest}:
      Works.each(k, f, hs, Levels.likes(vs), Works.likes(rest))

# the run of a call is wrong. It is never one that a place of the program needs
def Job.wrong(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, o: Pa.Offer) -> Data:
  match o:
    case Pa.Offer{+f, +vs, _}:
      Hp.Ex(Nt.Fn, +g => Hp.Ex(Nat, n => Gc.And(C.Cuts.has(cs, f, g, Fl.Val.length(vs)),
        {Fl.State.run(n, bs, Fl.Step.app(bs, False{}, Fl.Val.fun{g, vs}, Fl.Val.nullary(Pg.Program.name.nil()), [Hook.frame()])) == Fl.Step.wrong{} : Fl.Step})))

# the call comes to the hook with a value that is no term: a list, where the call that the run has itself gives its one value (Kinds.law of steps.bend)
def Job.loose(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +o: Pa.Offer) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Fl.Val, v => Gc.And(Job.at(cs, bs, o, n, Ss.Give.call(v, [Hook.frame()])), {Fl.Val.is_term(v) == False{} : Bool})))

# a list of terms, which ends with nil
def Val.is_list(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.con{a, b}:
      Fl.Val.is_term(a) && Val.is_list(b)
    case _:
      False{}

def Levels.are_kinds(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.con{+x, rest}:
      Bool.or(Fl.Val.is_term(x), Val.is_list(x)) && Levels.are_kinds(rest)
    case _:
      False{}

# a level of the call is no term and no list of terms
def Offer.mixed(o: Pa.Offer) -> Data:
  match o:
    case Pa.Offer{_, +vs, _}:
      {Levels.are_kinds(vs) == False{} : Bool}

# one of the calls us is none that a place of the program needs
def Works.wrong(r: Role, +us: Ro.Table(Pa.Offer)) -> Data:
  match r:
    case Role{+x, _, _, _, +cs, _}:
      Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, k) == Some{o} : Maybe<&2, Pa.Offer>}, Gc.Alt(Job.wrong(cs, Ss.Fix.bs(x), o), Gc.Alt(Job.loose(cs, Ss.Fix.bs(x), o), Offer.mixed(o))))))

def Work.is_at(+r: Role, +t: Ro.Talk, +st: Nt.State, +us: Ro.Table(Pa.Offer)) -> Data:
  Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Stop, c => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Ss.Here, h =>
    Gc.And({st == Ss.Here.state(h) : Nt.State}, Work.rests(r, t, us, js, c, qs, h))))))

# for all calls of uss, but those that are wrong
def Work.all(uss: List<&2, Ro.Table(Pa.Offer)>, +r: Role, +t: Ro.Talk, +st: Nt.State) -> Data:
  match uss:
    case Nil{}:
      Unit
    case Con{+us, rest}:
      Gc.And(Gc.Alt(Works.wrong(r, us), Work.is_at(r, t, st, us)), Work.all(rest, r, t, st))

# Offer.is_real, as Data and without Fs.Safe: the run has the call u itself, and o stands for it
def Offer.stands(r: Ro.Run, +o: Pa.Offer, +u: Pa.Offer) -> Data:
  match r:
    case Ro.Run{+q, _, +i, +rs}:
      +bs = Fs.Prog.blocks(q)
      Hp.Ex(Pa.Path, path => Hp.Ex(Pa.Place, x => Hp.Ex(Nat, k => Gc.And({Pa.Path.fork(bs, path, i, rs) == Some{x} : Maybe<&2, Pa.Place>}, Gc.And(Place.has(bs, x, k, u), Offer.same(o, u))))))

# each call stands for one that the program needs. The claims of the rows say it
def Works.stand(+run: Ro.Run, work: Ro.Table(Pa.Offer)) -> Data:
  match work:
    case Nil{}:
      Unit
    case Con{Ro.Row{_, +o}, rest}:
      Gc.And(Hp.Ex(Pa.Offer, u => Offer.stands(run, o, u)), Works.stand(run, rest))

# THE STATE st OF A HELPER STANDS FOR THE TALK t: for all calls that those of the talk can stand for, but those that are wrong
def Work.state(+y: Rt.Layout, +r: Role, +run: Ro.Run, +t: Ro.Talk, +st: Nt.State) -> Type:
  Either<Role.starts(y, Ss.Fix.max(Role.fix(r)), False{}, run, t, st),
    Work.talk(t) & Works.stand(run, Talk.work(t)) & Work.all(Works.likes(Talk.work(t)), r, t, st)>
