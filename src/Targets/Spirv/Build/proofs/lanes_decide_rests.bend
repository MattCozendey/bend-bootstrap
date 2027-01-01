# A lane decides: over the words that its pass writes
# ===================================================
#
# Behind ./lanes_decide_counts.bend. The pass and the save write only control and links of the lane l (Fs.Zones of ./lanes_rest.bend with no record and no note), and make no cell. LEMMA stays: all that is not of the lane holds
# as before. So it is for each way in which a lane rests, and for a lane that goes on with a task that it has.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_decide_counts.bend as Dc
import ./lanes_first_step.bend as Fs
import ./lanes_lane.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_whole.bend as Wh
import ./lanes_room_rest.bend as Rm
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S
import ./lanes_echo_half.bend as Eh

# The step
# --------

def cells(+y: Rt.Layout, +l: Nat, cs: S.Cells, +f: S.Cells.fine(y, cs), +o: N.Spaces.order(N.Cells.lanes(cs), y), +w: N.Spaces.few(N.Cells.lanes(cs))) -> Re.Cells.step(y, l, Nil{}, Nil{}, cs, cs):
  match cs f o w:
    case S.Cells{+m, +shown, +notes, +ss} +f +o +w:
      ((f, f), (((Nil{}, ({==}, Unit{})), {==}), (((((Nil{}, (notes, ({==}, (Unit{}, Fs.had.self(notes))))), Fs.had.app(notes, Nil{})), (Unit{}, Unit{})), ((o, w), (Nil{}, ({==}, Unit{})))))))

def ends(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: N.Cells.real(N.Prog.layout(g), u, cs)) -> Re.Ends.right(l, g, cs, w):
  match l:
    case 0n:
      Fs.ends(g, cs, u, w, sz, h)
    case 1n+_:
      Unit{}

# what the state says of the cells
def Cells(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs)))))

def held(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, h: Cells(g, cs, u)) -> Eh.Held(g, u, cs):
  match h:
    case Tuple{f, Tuple{r, _}}:
      (r, f)

# what the pass wrote: u before it, w after the save
def Wrote(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w), Gc.And(Re.Links.fine(ls), Gc.And(Re.Links.miss(ls), Gc.And(Re.Echo.over(g, l, Nil{}, ls, u, w), Re.Memory.fits(u))))))

def step(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, c: Cells(g, cs, u), k: Wrote(g, l, ls, cs, u, w)) -> Re.Step(g, l, Nil{}, ls, Nil{}, cs, cs, u, w):
  match c k:
    case Tuple{f, Tuple{re, Tuple{o, fw}}} Tuple{a, Tuple{+k, Tuple{lf, Tuple{_, Tuple{_, mf}}}}}:
      +sz = {Rr.size.keeps(Re.Zones(g, l, cs, Nil{}, ls, Nil{}), u, w, 1, k, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      (a, (k, (cells(N.Prog.layout(g), l, cs, f, o, fw), ((Inl{{==}}, Unit{}), (lf, (ends(l, g, cs, u, w, sz, re), Fs.fits.of(u, w, sz, mf)))))))

def missed(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, ls, cs, u, w)) -> Re.Links.miss(ls):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a

def over(+g: N.Prog, +l: Nat, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, ls, cs, u, w)) -> Re.Echo.over(g, l, Nil{}, ls, u, w):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a

# All that is not of the lane
# ---------------------------

# the first lane has its space, and says itself that the checkpoint holds
def First(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>) -> Data:
  match l:
    case 0n:
      Gc.And(Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}), N.Check.now(g, q, cs, w, m, ck))
    case 1n+_:
      Unit

def alone(l: Nat, +g: N.Prog, +q: Ss.Fix, +r: U32, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, h: First(l, g, q, cs, w, m, ck)) -> Ro.Alone.right(l, g, r, Nil{}, cs, cs, u):
  match l h:
    case 0n Tuple{a, _}:
      a
    case 1n+_ _:
      Inl{{==}}

def check(l: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +w: Mm.Buffers, +m: U32, +ck: Maybe<&2, Ss.Call>, h: First(l, g, q, cs, w, m, ck)) -> Ro.Check.right(l, g, q, cs, w, m, ck):
  match l h:
    case 0n Tuple{_, b}:
      b
    case 1n+_ _:
      Unit{}

def told(+g: N.Prog, +cs: S.Cells, +w: Mm.Buffers) -> Al.Told.new(g, Nil{}, cs, cs, w):
  (Nil{}, (Nil{}, (N.Cells.notes(cs), (({==}, ({==}, Fs.had.self(N.Cells.notes(cs)))), Unit{}))))

# what is read twice of the state
def Seen(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Cells(g, cs, u), N.Noted(N.Numbers(a), N.Cells.notes(cs)))

def seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, u, m, p, k, c)) -> Seen(g, a, cs, u):
  match h:
    case Tuple{Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, w}, _}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, no}, _}, _}}}}, _}, _}:
      ((f, (re, (o, w))), no)

def join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +l: Nat, +a: S.All, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Wrote(g, l, ls, cs, u, w),
  bf: Re.Back.fine(l, g, Nil{}, Nil{}, cs, u), +fi: First(l, g, q, cs, w, m, N.All.check(a)), sn: Seen(g, a, cs, u), h: Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, u, m, p, k, c)) -> Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, w, m, p, k, c):
  match sn h:
    case Tuple{+ce, +no} Tuple{hb, hd}:
      +ids = {Rm.ids(a, cs, no) : Al.Ids.noted(a, cs)}
      Rj.rest.but()(ix)(g)(q)(s)(r)(e)(wd)(l)(Nil{})(ls)(Nil{})(cs)(cs)(u)(w)(a)(w0)(m)(p)(k)(c)(hw)(h0)(hr)(step(g, l, ls, cs, u, w, ce, wr))(missed(g, l, ls, cs, u, w, wr))(bf)(over(g, l, ls, cs, u, w, wr))((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(ids)(ids)(told(g, cs, w))(Inl{{==}})(alone(l, g, q, r, cs, u, w, m, N.All.check(a), fi))(check(l, g, q, cs, w, m, N.All.check(a), fi))(hb)(hd)

# LEMMA
def stays(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +l: Nat, +a: S.All, +ls: List<&2, U32>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +wr: Wrote(g, l, ls, cs, u, w),
  bf: Re.Back.fine(l, g, Nil{}, Nil{}, cs, u), +fi: First(l, g, q, cs, w, m, N.All.check(a)), +h: Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, u, m, p, k, c)) -> Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, w, m, p, k, c):
  join(ix, g, q, s, r, e, wd, w0, l, a, ls, cs, u, w, m, p, k, c, hw, h0, hr, wr, bf, fi, seen(ix, g, q, s, r, e, wd, w0, l, a, cs, u, m, p, k, c, h), h)

# LEMMA. With what the lane has at the end the state is whole: b has the tasks of a, but for what the lane has in its hand
def ends.whole(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +l: Nat, +a: S.All, +b: S.All, +cs: S.Cells, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, y: Al.Alike(a, b, l), on: S.All.once(b), dm: N.Done.mode(N.All.tasks(b), m), one: Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))), ho: Wh.Holds(l, N.All.tasks(b), m, w, N.Prog.two(g), e),
  ow: Al.Tasks.own(ix, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w), sl: Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c), h: Dc.Out(ix, g, q, s, r, e, wd, w0, l, a, cs, w, m, p, k, c)) -> Lc.On.with(ix, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, cs):
  Wh.fill()(ix)(g)(q)(s)(r)(e)(wd)(l)(cs)(w)(a)(b)(w0)(m)(p)(k)(c)(y)(on)(dm)(one)(ho)(ow)(sl)(h)
