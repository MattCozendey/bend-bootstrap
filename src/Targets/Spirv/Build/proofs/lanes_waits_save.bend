# The save of a lane that found no result
# =======================================
#
# After the pass (Rested of ./lanes_waits_found.bend) the lane saves its words. LEMMA mine: it runs, and the slice of the lane is as before but for the word of the results. LEMMA gone: the same for a lane without a task, of which the words
# 7, 8 and 10 of the machine may become others.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_boots_host.bend as Bh
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_ways_join.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Pv
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_rests_save.bend as Ss
import ./lanes_rests_slot.bend as Mw
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_vars.bend as Wv

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The words of the slice
# ----------------------

def in.size(+two: Nat, +p: Nat, +h: Gc.Le(1n+p, 128n)) -> {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}:
  K.le.lt(p, Sl.Slice.size(two), F.low(two, p, h))

# the word p of control, in the memory of x
def raw(+two: Nat, +l: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), +ks: Ks.Same(u, bs), +vw: S.View.of(u, l, two, v), h: S.Control.is(v, Gr.U(p), x)) -> {Me.Read(bs, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Some{x} : Mu()}:
  +j = U32.add(Ko.Start(l, two), Gr.U(p))
  Equal.trans(Mu(), Me.Read(bs, 0, j), Me.Read(u, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, j), Me.Read(bs, 0, j), Sv.read(u, bs, 0, j, ks)),
    Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Kb.in.view(v, u, l, two, p, in.size(two, p, hp), vw)), h))

# and back
def back(+two: Nat, +l: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), +ks: Ks.Same(u, bs), +vw: S.View.of(u, l, two, v), h: {Me.Read(bs, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Some{x} : Mu()}) -> S.Control.is(v, Gr.U(p), x):
  +j = U32.add(Ko.Start(l, two), Gr.U(p))
  Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Some{x}, Kb.in.view(v, u, l, two, p, in.size(two, p, hp), vw), Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(bs, 0, j), Some{x}, Sv.read(u, bs, 0, j, ks), h))

# any two views say the same
def link(+two: Nat, +l: Nat, +q: Nat, +x: U32, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +hq: Gc.Le(1n+q, 128n), +vw: S.View.of(u, l, two, v), +ww: S.View.of(u, l, two, w), h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(w, two, Gr.U(q), x):
  +p = Nat.add(Sl.Slice.links(two), q)
  +j = U32.add(Ko.Start(l, two), Gr.U(p))
  +lt = K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq))
  %Gr.nat(Sl.Slice.links(two), q) : {Me.Read(w, 0, _) == Some{x} : Mu()}
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, j), Some{x}, Kb.in.view(w, u, l, two, p, lt, ww),
    Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(v, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Kb.in.view(v, u, l, two, p, lt, vw)), (%Equal.sym(U32, Gr.U(p), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)) : {Me.Read(v, 0, _) == Some{x} : Mu()}; h)))

# The machine
# -----------

def reads(c: S.Cpu, +two: Nat, +l: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +ks: Ks.Same(u, bs), +vw: S.View.of(u, l, two, v), h: S.Cpu.saved(c, v)) -> Rr.Reads(c, bs, Ko.Start(l, two)):
  match c h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, Tuple{+b, Tuple{+d, Tuple{+e, +f}}}}:
      (raw(two, l, 6n, pc, u, bs, v, {==}, ks, vw, a), (raw(two, l, 7n, fp, u, bs, v, {==}, ks, vw, b), (raw(two, l, 8n, alt, u, bs, v, {==}, ks, vw, d), (raw(two, l, 9n, sp, u, bs, v, {==}, ks, vw, e), raw(two, l, 10n, acc, u, bs, v, {==}, ks, vw, f)))))

# x is the value of the variable i
def val(+m: Mu(), +zs: Xs(), +i: U32, +x: U32, hz: Bt.Vars.has(zs, i, x), h: {m == Some{x} : Mu()}) -> {m == Some{T.D(zs, i)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, zs, i, 0), Some{x}, hz) : {m == Some{Maybe.default(&2, U32, _, 0)} : Mu()}
  h

def d(+zs: Xs(), +i: U32, +x: U32, hz: Bt.Vars.has(zs, i, x)) -> {T.D(zs, i) == x : U32}:
  %Equal.sym(Mu(), Me.At(U32, zs, i, 0), Some{x}, hz) : {Maybe.default(&2, U32, _, 0) == x : U32}
  {==}

# a variable that the pass leaves
def left(+vs: Xs(), +zs: Xs(), +i: U32, +x: U32, +hv: Bt.Vars.has(vs, i, x), +hz: Bt.Vars.has(zs, i, T.D(vs, i))) -> Bt.Vars.has(zs, i, x):
  %d(vs, i, x, hv) : Bt.Vars.has(zs, i, _)
  hz

def word(+two: Nat, +l: Nat, +p: Nat, +i: U32, +x: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +hp: Gc.Le(1n+p, 128n), +ks: Ks.Same(u, bs), +vw: S.View.of(u, l, two, v), +hv: Bt.Vars.has(vs, i, x), +hz: Bt.Vars.has(zs, i, T.D(vs, i)), h: {Me.Read(bs, 0, U32.add(Ko.Start(l, two), Gr.U(p))) == Some{x} : Mu()}) -> S.Control.is(v, Gr.U(p), T.D(zs, i)):
  val(Me.Read(v, 0, Gr.U(p)), zs, i, x, left(vs, zs, i, x, hv, hz), back(two, l, p, x, u, bs, v, hp, ks, vw, h))

# What the save needs
# -------------------

def asks(+zs: Xs(), +fc: U32, +rp: U32, +hf: Bt.Vars.has(zs, G.Fc(), fc), +hr: Bt.Vars.has(zs, G.Ripe(), rp), +le: {U32.is_lt(fc, rp) == False{} : Bool}) -> {So.Asks(zs) == False{} : Bool}:
  %Equal.sym(U32, T.D(zs, G.Fc()), fc, d(zs, G.Fc(), fc, hf)) : {Bool.and(U32.is_lt(_, T.D(zs, G.Ripe())), U32.is_lt(_, 8)) == False{} : Bool}
  %Equal.sym(U32, T.D(zs, G.Ripe()), rp, d(zs, G.Ripe(), rp, hr)) : {Bool.and(U32.is_lt(fc, _), U32.is_lt(fc, 8)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(fc, rp), False{}, le) : {Bool.and(_, U32.is_lt(fc, 8)) == False{} : Bool}
  {==}

# what the slice says of the offers, as numbers
def below(+two: Nat, +v: Mm.Buffers, +fc: U32, +rp: U32, +a44: S.Link.is(v, two, 44, fc), +a45: S.Link.is(v, two, 45, rp), h: Lw.Below(two, v)) -> {U32.is_lt(fc, rp) == False{} : Bool}:
  match h:
    case Tuple{+x, Tuple{+y, Tuple{Tuple{+b44, +b45}, +le}}}:
      +e = {K.some.inj(U32, x, fc, Equal.trans(Mu(), Some{x}, S.Link(v, two, 44), Some{fc}, Equal.sym(Mu(), S.Link(v, two, 44), Some{x}, b44), a44)) : {x == fc : U32}}
      +f = {K.some.inj(U32, y, rp, Equal.trans(Mu(), Some{y}, S.Link(v, two, 45), Some{rp}, Equal.sym(Mu(), S.Link(v, two, 45), Some{y}, b45), a45)) : {y == rp : U32}}
      %e : {U32.is_lt(_, rp) == False{} : Bool}
      %f : {U32.is_lt(x, _) == False{} : Bool}
      No.le.not(y, x, Bh.le.size(y, x, le))

def below.move(+two: Nat, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +vw: S.View.of(u, l, two, v), +ww: S.View.of(u, l, two, w), h: Lw.Below(two, v)) -> Lw.Below(two, w):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{Tuple{+a, +b}, +le}}}:
      (x, (y, ((link(two, l, 44n, x, u, v, w, {==}, vw, ww, a), link(two, l, 45n, y, u, v, w, {==}, vw, ww, b)), le)))

# The run
# -------

def Runs(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>})

def ran(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +x: Mm.Buffers, h: V.Ended(La.Save.code(), Gr.U(l), zs, bs, ws, x, Ko.Start(l, two), Ko.Size(two))) -> Runs(two, l, zs, bs):
  match h:
    case Tuple{+ds, Tuple{+e, _}}:
      (Me.St{ws, ds}, e)

def runs(+two: Nat, +l: Nat, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +tw: Sv.Twin(u, bs), +vu: S.View.of(u, l, two, v), +s0: S.Control.is(v, 0, 0), h: Sv.Rests(two, l, zs)) -> Runs(two, l, zs, bs):
  match h:
    case Tuple{+r, Tuple{+fr, Tuple{+ba, _}}}:
      ran(two, l, zs, bs, So.Out.vars(two, zs, v), So.Out(two, zs, v), So.saves(two, Gr.U(l), zs, v, bs, Ko.Start(l, two), 0, ((r, Sv.sized(two, l, u, v, f, vu)), (fr, (s0, {==}))), Sv.sees(two, l, zs, bs, v, f, ba, Sv.view(l, two, u, bs, v, tw, vu))))

# the slice of the lane 1 + k, and that nothing else moved
def Saves(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +rv: U32, +u: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => Gc.And({La.Does(La.Save.code(), Gr.U(1n+k), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}, Gc.And(Mv.Moved(N.Prog.two(g), 1n+k, rv, u, C.St.bs(y)), F.Keep(g, k, cl, u, C.St.bs(y)))))

def Gives(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => Gc.And({La.Does(La.Save.code(), Gr.U(1n+k), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}, Gc.And(Mw.Moved(N.Prog.two(g), 1n+k, u, C.St.bs(y)), F.Keep(g, k, cl, u, C.St.bs(y)))))

def fit(+two: Nat, +ro: Re.Room(two)) -> {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}:
  K.p2.snd({Nm.fits(Nu.n32(), Ko.Size(two)) == True{} : Bool}, {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, Pv.small(two, ro))

def full(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +hv: Sv.Vals(N.Prog.two(g), zs, v), +h: Sv.Rests(N.Prog.two(g), 1n+k, zs), r: Runs(N.Prog.two(g), 1n+k, zs, bs)) -> Saves(g, k, cl, zs, T.D(zs, G.Ready()), u, bs):
  match r:
    case Tuple{+y, +e}:
      +f = fit(N.Prog.two(g), ro)
      (y, (e, (Sv.moved(N.Prog.two(g), 1n+k, zs, u, bs, y, v, f, tw, vu, s0, hv, h, e), Sv.keeps(g, 1n+k, cl, zs, u, bs, y, v, f, hl, ro, tw, vu, s0, h, e))))

def part(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +hv: Ss.Vals(N.Prog.two(g), zs, v), +h: Sv.Rests(N.Prog.two(g), 1n+k, zs), r: Runs(N.Prog.two(g), 1n+k, zs, bs)) -> Gives(g, k, cl, zs, u, bs):
  match r:
    case Tuple{+y, +e}:
      +f = fit(N.Prog.two(g), ro)
      (y, (e, (Ss.moved(N.Prog.two(g), 1n+k, zs, u, bs, y, v, f, tw, vu, s0, hv, h, e), Sv.keeps(g, 1n+k, cl, zs, u, bs, y, v, f, hl, ro, tw, vu, s0, h, e))))

# After the pass
# --------------

# the links that the save writes, in its order
def Five(+two: Nat, +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, 44, T.D(zs, G.Fc())), Gc.And(S.Link.is(v, two, 22, T.D(zs, G.Spec())), Gc.And(S.Link.is(v, two, 21, T.D(zs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(zs, G.Ent())), S.Link.is(v, two, 45, T.D(zs, G.Ripe()))))))

def Fin(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs()) -> Data:
  L.Has.all(Wv.Fin(1n+k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, 45), rv, Gr.U(1n+j), vs), zs)

def five(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +sm: Sw.Small(two), +vw: S.View.of(u, 1n+k, two, v), +a20: S.Link.is(v, two, 20, Gr.U(1n+j)), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), h: Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Five(two, zs, v):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+en, Tuple{+hf, Tuple{+hj, Tuple{+hs, Tuple{+hr, _}}}}}}}}}}}}}}}}}:
      (val(S.Link(v, two, 44), zs, G.Fc(), Gr.U(1n+j), hf, a44), (val(S.Link(v, two, 22), zs, G.Spec(), Tk.Val(v, two, 22), hs, Tk.val(u, two, 1n+k, v, 22n, {==}, sm, vw)), (val(S.Link(v, two, 21), zs, G.Join(), Tk.Val(v, two, 21), hj, Tk.val(u, two, 1n+k, v, 21n, {==}, sm, vw)),
        (val(S.Link(v, two, 20), zs, G.Ent(), Gr.U(1n+j), (%Nm.u32.from(1n+j) : Bt.Vars.has(zs, G.Ent(), _); en), a20), val(S.Link(v, two, 45), zs, G.Ripe(), Tk.Val(v, two, 45), hr, Tk.val(u, two, 1n+k, v, 45n, {==}, sm, vw))))))

def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +sm: Sw.Small(two), +vw: S.View.of(u, 1n+k, two, v), +a44: S.Link.is(v, two, 44, Gr.U(1n+j)), +be: Lw.Below(two, v), +r: L.Room(zs), h: Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Sv.Rests(two, 1n+k, zs):
  match h:
    case Tuple{_, Tuple{+ba, Tuple{_, Tuple{_, Tuple{+rl, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+fa, Tuple{_, Tuple{+hf, Tuple{_, Tuple{_, Tuple{+hr, _}}}}}}}}}}}}}}}}}:
      (r, ((fa, rl), (ba, asks(zs, Gr.U(1n+j), Tk.Val(v, two, 45), hf, hr, below(two, v, Gr.U(1n+j), Tk.Val(v, two, 45), a44, Tk.val(u, two, 1n+k, v, 45n, {==}, sm, vw), be)))))

def ready(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), h: Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Bt.Vars.has(zs, G.Ready(), rv):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+rd, _}}}}}}}}}}}}}}}}}}:
      rd

def cpu(c: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, two, v), +fv: Five(two, zs, v), +rd: Rr.Reads(c, bs, Ko.Start(1n+k, two)), +rg: Rr.Regs(c, vs), h: Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Sv.Vals(two, zs, v):
  match c rd rg h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, +a10}}}} Tuple{+g6, Tuple{+g7, Tuple{+g8, Tuple{+g9, +g10}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, _}}}}}}}}}}}}}}}}}}}}}}}:
      (fv, (word(two, 1n+k, 10n, Ma.Acc(), acc, u, bs, v, vs, zs, {==}, ks, vw, g10, r5, a10), (word(two, 1n+k, 9n, Ma.Sp(), sp, u, bs, v, vs, zs, {==}, ks, vw, g9, r4, a9), (word(two, 1n+k, 8n, Ma.Alt(), alt, u, bs, v, vs, zs, {==}, ks, vw, g8, r3, a8),
        (word(two, 1n+k, 7n, Ma.Fp(), fp, u, bs, v, vs, zs, {==}, ks, vw, g7, r2, a7), word(two, 1n+k, 6n, Ma.Pc(), pc, u, bs, v, vs, zs, {==}, ks, vw, g6, r1, a6))))))

def most(+two: Nat, +zs: Xs(), +v: Mm.Buffers, h: Five(two, zs, v)) -> Gc.And(S.Link.is(v, two, 44, T.D(zs, G.Fc())), Gc.And(S.Link.is(v, two, 21, T.D(zs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(zs, G.Ent())), S.Link.is(v, two, 45, T.D(zs, G.Ripe()))))):
  match h:
    case Tuple{+a, Tuple{_, +b}}:
      (a, b)

def cpu.low(c: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, two, v), +fv: Five(two, zs, v), +rd: Rr.Reads(c, bs, Ko.Start(1n+k, two)), +rg: Rr.Two.regs(c, vs), h: Fin(k, two, tn, b, p, j, rv, v, vs, zs)) -> Ss.Vals(two, zs, v):
  match c rd rg h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a6, Tuple{_, Tuple{_, Tuple{+a9, _}}}} Tuple{+g6, +g9} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+r1, Tuple{_, Tuple{_, Tuple{+r4, _}}}}}}}}}}}}}}}}}}}}}}:
      (most(two, zs, v, fv), (word(two, 1n+k, 9n, Ma.Sp(), sp, u, bs, v, vs, zs, {==}, ks, vw, g9, r4, a9), word(two, 1n+k, 6n, Ma.Pc(), pc, u, bs, v, vs, zs, {==}, ks, vw, g6, r1, a6)))

# LEMMA. u: the memory of the state; v: what the lane sees there
def mine(+c: S.Cpu, +g: N.Prog, +k: Nat, +cl: S.Cells, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +a20: S.Link.is(v, N.Prog.two(g), 20, Gr.U(1n+j)), +a44: S.Link.is(v, N.Prog.two(g), 44, Gr.U(1n+j)), +be: Lw.Below(N.Prog.two(g), v), +r: L.Room(zs),
  +rd: Rr.Reads(c, bs, Ko.Start(1n+k, N.Prog.two(g))), +rg: Rr.Regs(c, vs), +h: Fin(k, N.Prog.two(g), tn, b, p, j, rv, v, vs, zs)) -> Saves(g, k, cl, zs, rv, u, bs):
  +two = N.Prog.two(g)
  +sm = Pv.small(two, ro)
  +fv = {five(k, two, tn, b, p, j, rv, u, v, vs, zs, sm, vw, a20, a44, h) : Five(two, zs, v)}
  +rs = {rests(k, two, tn, b, p, j, rv, u, v, vs, zs, sm, vw, a44, be, r, h) : Sv.Rests(two, 1n+k, zs)}
  %d(zs, G.Ready(), rv, ready(k, two, tn, b, p, j, rv, v, vs, zs, h)) : Saves(g, k, cl, zs, _, u, bs)
  full(g, k, cl, zs, u, bs, v, hl, ro, tw, vw, s0, cpu(c, k, two, tn, b, p, j, rv, u, bs, v, vs, zs, ks, vw, fv, rd, rg, h), rs, runs(two, 1n+k, zs, u, bs, v, fit(two, ro), tw, vw, s0, rs))

# LEMMA
def gone(+c: S.Cpu, +g: N.Prog, +k: Nat, +cl: S.Cells, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rv: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Xs(), +zs: Xs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(u, bs), +ks: Ks.Same(u, bs), +vw: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +a20: S.Link.is(v, N.Prog.two(g), 20, Gr.U(1n+j)), +a44: S.Link.is(v, N.Prog.two(g), 44, Gr.U(1n+j)), +be: Lw.Below(N.Prog.two(g), v), +r: L.Room(zs),
  +rd: Rr.Reads(c, bs, Ko.Start(1n+k, N.Prog.two(g))), +rg: Rr.Two.regs(c, vs), +h: Fin(k, N.Prog.two(g), tn, b, p, j, rv, v, vs, zs)) -> Gives(g, k, cl, zs, u, bs):
  +two = N.Prog.two(g)
  +sm = Pv.small(two, ro)
  +fv = {five(k, two, tn, b, p, j, rv, u, v, vs, zs, sm, vw, a20, a44, h) : Five(two, zs, v)}
  +rs = {rests(k, two, tn, b, p, j, rv, u, v, vs, zs, sm, vw, a44, be, r, h) : Sv.Rests(two, 1n+k, zs)}
  part(g, k, cl, zs, u, bs, v, hl, ro, tw, vw, s0, cpu.low(c, k, two, tn, b, p, j, rv, u, bs, v, vs, zs, ks, vw, fv, rd, rg, h), rs, runs(two, 1n+k, zs, u, bs, v, fit(two, ro), tw, vw, s0, rs))
