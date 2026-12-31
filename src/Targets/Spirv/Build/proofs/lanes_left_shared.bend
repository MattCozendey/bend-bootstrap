import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Lb
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_given.bend as Gv
import ./lanes_left_offers.bend as Lo
import ./lanes_left_starts.bend as Ls
import ./lanes_left_way.bend as Lw
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# What the state after some lanes says to a lane that leaves
# ==========================================================
#
# The lane 1 + k is next. While all lanes work (N.Mid.on of ./lanes_now.bend), and also when the first lane has stopped the others in this dispatch (N.Mid.off), the state says the same of the other lanes, of the tasks us, and of what
# this dispatch reads: Shared. From it come the words of the first lane, and the boards.

def Xs() -> Data:
  List<&2, U32>

def T(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, Me.Bit(c), e, w}

# c: as in ./lanes_left_decided.bend. cl: the cells of the state. p, m, d: its pieces
def Shared(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +w0: Nat, +k: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32) -> Data:
  Gc.And(Lh.Part(us, N.All.tasks(a)), Gc.And(N.Others.now.far(i, T(g, q, s, c, e, w), 1n+k, a, us, cl, cs, p, m, d), N.Read.now(T(g, q, s, c, e, w), 1n+k, w0, N.All.tasks(a), cs)))

# The first lane
# --------------

def Firsts(+two: Nat, +b: Bool, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, f => Hp.Ex(U32, w => Fa.First(two, b, cs, p, f, w))))

def width(+two: Nat, +r: U32, +w0: Nat, +m: U32, +cs: Mm.Buffers, h: Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(cs, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w0)))), S.Link.is(cs, two, U32.add(G.At.width(), r), Gr.U(w0)))) -> Hp.Ex(U32, x => S.Link.is(cs, two, U32.add(G.At.width(), r), x)):
  match h:
    case Inl{Tuple{_, Tuple{+x, Tuple{+a, _}}}}:
      (x, a)
    case Inr{+a}:
      (Gr.U(w0), a)

def firsts.of(+two: Nat, +b: Bool, +cs: Mm.Buffers, +p: U32, +hp: S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), p), f: Hp.Ex(U32, x => S.Link.is(cs, two, U32.add(G.At.free.said(), Me.Bit(b)), x)), w: Hp.Ex(U32, x => S.Link.is(cs, two, U32.add(G.At.width(), Me.Bit(b)), x))) -> Firsts(two, b, cs):
  match f w:
    case Tuple{+f0, +hf} Tuple{+w1, +hw}:
      (p, (f0, (w1, (hp, (hf, hw)))))

def firsts.at(+two: Nat, +b: Bool, +e: U32, +w0: Nat, +cs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, f: Hp.Ex(U32, x => S.Link.is(cs, two, U32.add(G.At.free.said(), Me.Bit(b)), x)), h: N.Firsts(cs, two, Me.Bit(b), e, w0, m, p, k, c)) -> Firsts(two, b, cs):
  match h:
    case Tuple{_, Tuple{+w, +hp}}:
      firsts.of(two, b, cs, N.Pieces.word(m, p, k, c), hp, f, width(two, Me.Bit(b), w0, m, cs, w))

def moved(+two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(cs, bs), h: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(b)))) -> Hp.Ex(U32, x => S.Link.is(cs, two, U32.add(G.At.free.said(), Me.Bit(b)), x)):
  match h:
    case Tuple{+x, +a}:
      (x, Ks.read(cs, bs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.free.said(), Me.Bit(b))), x, ks, a))

# LEMMA. bs: the memory that the lane reads
def firsts(+g: N.Prog, +c: Bool, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(cs, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), h: Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, d => N.Firsts(cs, N.Prog.two(g), N.Other(Me.Bit(c)), e, w0, m, p, k, d)))))) -> Firsts(N.Prog.two(g), Bool.not(c), cs):
  match h:
    case Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+d, +a}}}}:
      firsts.at(N.Prog.two(g), Bool.not(c), e, w0, cs, m, p, k, d, moved(N.Prog.two(g), Bool.not(c), bs, cs, ks, Gv.free(N.Prog.two(g), w, bs, Bool.not(c), gv)), (%Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), Lh.turn(c)) : N.Firsts(cs, N.Prog.two(g), _, e, w0, m, p, k, d); a))

# The lane itself
# ---------------

# LEMMA. The state has what it sees
def view(+k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +d: U32, h: Lr.One(k, T(g, q, s, c, e, w), g, e, 1n+k, ts, said, cl, cs, p, m, d)) -> Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, _}, _}}:
      (v, vw)

# a link of the lane in bs is one in cs
def link(+two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: U32, +x: U32, +sm: Sw.Small(two), +ks: Ks.Same(cs, bs), +hi: Gc.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, h: Hp.Ex(Mm.Buffers, v => S.View.of(cs, l, two, v)), a: N.Lane.link(bs, two, l, q, x)) -> N.Lane.link(cs, two, l, q, x):
  match h:
    case Tuple{+v, +vw}:
      (v, (vw, Ls.of.lane(bs, cs, two, l, v, i, q, x, sm, ks, hi, e, vw, a)))

# The boards
# ----------

def same.first(+n: Nat, +k: Nat, +w: Nat, +ts0: List<&2, S.Task>, +ts: List<&2, S.Task>, +e: {Nat.sub(w, 1n+k) == 1n+n : Nat}, h: N.Offers.same(Nat.sub(w, 1n+k), 1n+k, ts0, ts)) -> {S.Tasks.offers(ts0, 1n+k) == S.Tasks.offers(ts, 1n+k) : List<&2, Nat>}:
  K.p2.fst({S.Tasks.offers(ts0, 1n+k) == S.Tasks.offers(ts, 1n+k) : List<&2, Nat>}, N.Offers.same(n, 2n+k, ts0, ts), (%e : N.Offers.same(_, 1n+k, ts0, ts); h))

def sub.zero(p: Nat) -> {p == Nat.sub(p, 0n) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

def less(w: Nat, l: Nat, h: Gc.Le(1n+l, w)) -> {Nat.sub(w, l) == 1n+Nat.sub(w, 1n+l) : Nat}:
  match w l h:
    case 0n +l h:
      K.ff({Nat.sub(0n, l) == 1n+Nat.sub(0n, 1n+l) : Nat}, h)
    case 1n+(+p) 0n _:
      Equal.cong(Nat, Nat, z => 1n+z, p, Nat.sub(p, 0n), sub.zero(p))
    case 1n+(+p) 1n+(+m) h:
      less(p, m, h)

# a list of tasks that gives it nothing, whether the first task is in it or not
def none.part(+us: List<&2, S.Task>, +ts: List<&2, S.Task>, +k: Nat, p: Lh.Part(us, ts), +h: {S.Tasks.offers(us, 1n+k) == Nil{} : List<&2, Nat>}) -> {S.Tasks.offers(ts, 1n+k) == Nil{} : List<&2, Nat>}:
  match p:
    case Inl{+e}:
      %e : {S.Tasks.offers(_, 1n+k) == Nil{} : List<&2, Nat>}
      h
    case Inr{Tuple{+e, +l}}:
      Lo.rest(ts, k, l, (%e : {S.Tasks.offers(_, 1n+k) == Nil{} : List<&2, Nat>}; h))

def is.one(c: Bool) -> {U32.is_eq(N.Other(Me.Bit(c)), 1) == Bool.not(c) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, h: La.Boarded(De.H(g, q, s, c, e, w, d, 1n+k, w0, most, a, j, us), Me.St{vs, bs})) -> Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0):
  match h:
    case Inl{+x}:
      Inl{x}
    case Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, Tuple{+br, _}}}}}:
      Inr{(xs, ((%is.one(c) : Bt.Shown(xs, 0n, bs, N.Prog.two(g), _, e); sh), ((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), ln) : Gc.Le(_, w0); Mx.min.r(w, w0)), br)))}

def Boards(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, bw => Lb.Some.board(k, two, b, bw, e, vs, bs))

def slot(+k: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +i: Nat, sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hi: Gc.Le(1n+i, 128n), +a: S.Link.is(v, two, Gr.U(i), Tk.Val(v, two, Gr.U(i)))) -> Bt.Slot.is(bs, two, 1n+k, i, Tk.Val(v, two, Gr.U(i))):
  match sm:
    case Tuple{+f, _}:
      Sw.link.slot(bs, 1n+k, two, v, i, Tk.Val(v, two, Gr.U(i)), f, vw, a)

def place(+k: Nat, +two: Nat, b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v)) -> Hp.Ex(U32, x => Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), x)):
  match b:
    case True{}:
      (Tk.Val(v, two, 114), slot(k, two, bs, v, 114n, sm, vw, {==}, Tk.val(bs, two, 1n+k, v, 114n, {==}, sm, vw)))
    case False{}:
      (Tk.Val(v, two, 109), slot(k, two, bs, v, 109n, sm, vw, {==}, Tk.val(bs, two, 1n+k, v, 109n, {==}, sm, vw)))

def epoch(+k: Nat, +two: Nat, +e: U32, +bs: Mm.Buffers, sm: Sw.Small(two), h: N.Lane.link(bs, two, 1n+k, G.At.epoch(), e)) -> Bt.Slot.is(bs, two, 1n+k, 47n, e):
  match sm h:
    case Tuple{+f, _} Tuple{+v, Tuple{+vw, +a}}:
      Sw.link.slot(bs, 1n+k, two, v, 47n, e, f, vw, a)

def board.of(+g: N.Prog, +c: Bool, +e: U32, +k: Nat, +w0: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ts0: List<&2, S.Task>, +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +ks: Ks.Same(cs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +bo: N.Boards.now(w0, cs, N.Prog.two(g), N.Other(Me.Bit(c)), e, ts0), +no: {S.Tasks.offers(ts0, 1n+k) == Nil{} : List<&2, Nat>}, +ep: Bt.Slot.is(bs, N.Prog.two(g), 1n+k, 47n, e),
    d: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), h: Hp.Ex(U32, x => Bt.Slot.is(bs, N.Prog.two(g), 1n+k, Bt.Place(Bool.not(c), 0n), x))) -> Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs):
  match d h:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{Tuple{_, Tuple{_, +bk}}, Tuple{_, Tuple{Tuple{+c2, +c4}, Tuple{+hf, _}}}}} Tuple{+bw, +sb}:
      +r = Le.room(vs, en)
      (bw, Lb.board(k, N.Prog.two(g), tn, Bool.not(c), bw, e, vs, bs, cs, w0, ts0, sm, sl, r, Lv.placed(1n+k, vs, bs, N.Prog.two(g), tn, sl, r, c2, c4, hf), bk, sb, ep, l64, n64, sy, ks, (%Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), Lh.turn(c)) : N.Boards.now(w0, cs, N.Prog.two(g), _, e, ts0); bo), no, rd))

# LEMMA. no: the tasks of now give the lane no offer
def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: List<&2, S.Task>, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +sm: Sw.Small(N.Prog.two(g)), +ks: Ks.Same(cs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), +no: {S.Tasks.offers(ts, 1n+k) == Nil{} : List<&2, Nat>},
    +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +d: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), h: N.Read.now(T(g, q, s, c, e, w), 1n+k, w0, ts, cs)) -> Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs):
  match ep h:
    case Tuple{+v, Tuple{+vw, +a}} Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      +n0 = {Equal.trans(List<&2, Nat>, S.Tasks.offers(ts0, 1n+k), S.Tasks.offers(ts, 1n+k), Nil{}, same.first(Nat.sub(w, 2n+k), k, w, ts0, ts, less(w, 1n+k, hw), sa), no) : {S.Tasks.offers(ts0, 1n+k) == Nil{} : List<&2, Nat>}}
      board.of(g, c, e, k, w0, tn, vs, bs, cs, ts0, l64, n64, ks, sy, rd, bo, n0, epoch(k, N.Prog.two(g), e, bs, sm, (v, (vw, a))), d, place(k, N.Prog.two(g), Bool.not(c), bs, v, sm, vw))
