# What is known of a lane whose pass ended its work
# =================================================
#
# LEMMA facts: Facts.law of ./lanes_ended_case.bend. Chain: what the pass wrote (./lanes_ended_writes.bend), from the memory of the state on. LEMMAS chain, raw, host, stays.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_now.bend as An
import ./lanes_ended_case.bend as Ec
import ./lanes_ended_pass.bend as Ep
import ./lanes_ended_writes.bend as Ew
import ./lanes_ghost.bend as Gh
import ./lanes_gone_now.bend as Gn
import ./lanes_inside_find.bend as If
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_law.bend as Ll
import ./lanes_links.bend as Ln
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as Fr
import ./lanes_rests_known.bend as Kn
import ./lanes_run_lens.bend as Rl2
import ./lanes_state.bend as S
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Wa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Chain(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers) -> Data:
  Gc.And(Sv.Twin(cs, bs), Gc.And(Gc.Le(Nat.add(n, f), 8n), Ew.Steps(n, f, two, 1n+k, bs, m1, c1)))

# What stays
# ----------

def kept(+cs: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, tw: Sv.Twin(cs, bs), +h: {Me.Read(cs, b, i) == Some{x} : Mu()}) -> {Me.Read(bs, b, i) == Some{x} : Mu()}:
  match tw:
    case Tuple{+ks, _}:
      Ks.read(bs, cs, b, i, x, Ks.flip(cs, bs, ks), h)

# LEMMA. A word of a slice up to the one of the lane, before its links
def raw(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +m: Nat, +p: Nat, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +b: Ew.Below(two, 1n+k, m, p), ch: Chain(n, f, two, k, cs, bs, m1, c1), +h: {Me.Read(cs, 0, Ew.Ow(two, m, p)) == Some{x} : Mu()}) -> {Me.Read(c1, 0, Ew.Ow(two, m, p)) == Some{x} : Mu()}:
  match ch:
    case Tuple{+tw, Tuple{+h8, +st}}:
      Equal.trans(Mu(), Me.Read(c1, 0, Ew.Ow(two, m, p)), Me.Read(bs, 0, Ew.Ow(two, m, p)), Some{x}, Ew.word(n, f, two, 1n+k, m, p, bs, m1, c1, h8, hl, ro, b, st), kept(cs, bs, 0, Ew.Ow(two, m, p), x, tw, h))

def low.nat(+a: Nat, +p: Nat, +z: Nat, +r: Nat, +h: Gc.Le(1n+p, z)) -> Gc.Le(1n+Nat.add(0n, p), Nat.add(Nat.add(z, a), r)):
  K.le.trans(1n+p, z, Nat.add(Nat.add(z, a), r), h, K.le.trans(z, Nat.add(z, a), Nat.add(Nat.add(z, a), r), K.le.add(z, a), K.le.add(Nat.add(z, a), r)))

def first.below(+two: Nat, +k: Nat, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> Ew.Below(two, 1n+k, 0n, p):
  ({==}, (hp, low.nat(Nat.mul(k, Sl.Slice.size(two)), p, Sl.Slice.size(two), Sl.Slice.links(two), hp)))

# LEMMA. A word of the first slice
def first(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +p: Nat, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +ch: Chain(n, f, two, k, cs, bs, m1, c1), +h: {Me.Read(cs, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(c1, 0, Gr.U(p)) == Some{x} : Mu()}:
  +e = {Gr.nat(0n, p) : {Gr.U(p) == Ew.Ow(two, 0n, p) : U32}}
  %Equal.sym(U32, Gr.U(p), Ew.Ow(two, 0n, p), e) : {Me.Read(c1, 0, _) == Some{x} : Mu()}
  raw(n, f, two, k, cs, bs, m1, c1, 0n, p, x, hl, ro, first.below(two, k, p, hp), ch, (%e : {Me.Read(cs, 0, _) == Some{x} : Mu()}; h))

# LEMMA. A link of the first lane
def first.link(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +q: Nat, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +hq: Gc.Le(1n+q, 128n), +ch: Chain(n, f, two, k, cs, bs, m1, c1), +h: S.Link.is(cs, two, Gr.U(q), x)) -> S.Link.is(c1, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(c1, 0, _) == Some{x} : Mu()}
  first(n, f, two, k, cs, bs, m1, c1, Nat.add(z, q), x, hl, ro, Sl.link.word(two, q, hq), ch, (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(cs, 0, _) == Some{x} : Mu()}; h))

def pieces(b: Bool, +n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +ch: Chain(n, f, two, k, cs, bs, m1, c1), +h: S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), x)) -> S.Link.is(c1, two, U32.add(G.At.pieces(), Me.Bit(b)), x):
  match b:
    case True{}:
      first.link(n, f, two, k, cs, bs, m1, c1, 1n+U32.to_nat(G.At.pieces()), x, hl, ro, {==}, ch, h)
    case False{}:
      first.link(n, f, two, k, cs, bs, m1, c1, U32.to_nat(G.At.pieces()), x, hl, ro, {==}, ch, h)

# LEMMA
def shares(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, ch: Chain(n, f, two, k, cs, bs, m1, c1)) -> Sc.Shared.same(c1, bs):
  match ch:
    case Tuple{_, Tuple{_, +st}}:
      K.p2.snd({W.Size(c1, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(c1, bs), Ew.bufs(n, f, two, 1n+k, bs, m1, c1, st))

def third(+c1: Mm.Buffers, +bs: Mm.Buffers, h: Sc.Shared.same(c1, bs)) -> Sc.Buffer.same(c1, bs, 3):
  match h:
    case Tuple{_, Tuple{_, +d}}:
      d

# LEMMA. A word of the host
def host(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +x: U32, +ch: Chain(n, f, two, k, cs, bs, m1, c1), +h: {Me.Read(cs, 3, j) == Some{x} : Mu()}) -> {Me.Read(c1, 3, j) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(c1, 3, j), Me.Read(bs, 3, j), Some{x}, Gh.same(bs, c1, 3, j, third(c1, bs, shares(n, f, two, k, cs, bs, m1, c1, ch))), kept(cs, bs, 3, j, x, K.p2.fst(Sv.Twin(cs, bs), Gc.And(Gc.Le(Nat.add(n, f), 8n), Ew.Steps(n, f, two, 1n+k, bs, m1, c1)), ch), h))

# The links of the lane
# ---------------------

def stays.at(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +q: Nat, +x: U32, +sm: Sw.Small(two), +sq: Se.Small(q), +hq: Gc.Le(1n+q, 128n), +o: Mk.Off(n, f, q), +ne: Ew.No(Nat.is_eq(q, 17n)), +ch: Chain(n, f, two, k, cs, bs, m1, c1), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v), +h: S.Link.is(v, two, Gr.U(q), x), +u: Mm.Buffers, +vu: S.View.of(c1, 1n+k, two, u)) -> S.Link.is(u, two, Gr.U(q), x):
  match ch:
    case Tuple{+tw, Tuple{+h8, +st}}:
      +l = {1n+k : Nat}
      +a = {Mk.link.of(bs, l, two, v, q, Gr.U(q), x, sm, Sv.view(l, two, cs, bs, v, tw, vw), {==}, h) : Bt.Slot.is(bs, two, l, q, x)}
      Mk.of.link(c1, l, two, u, q, Gr.U(q), x, sm, vu, hq, {==}, Equal.trans(Mu(), Bt.Slot(c1, two, l, q), Bt.Slot(bs, two, l, q), Some{x}, Ew.slot(n, f, two, l, q, bs, m1, c1, h8, sq, o, ne, st), a))

# LEMMA
def view(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +sm: Sw.Small(two), ch: Chain(n, f, two, k, cs, bs, m1, c1), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v)) -> Hp.Ex(Mm.Buffers, u => S.View.of(c1, 1n+k, two, u)):
  match ch:
    case Tuple{+tw, Tuple{+h8, +st}}:
      Sw.view.move(1n+k, two, v, bs, c1, sm, Sv.view(1n+k, two, cs, bs, v, tw, vw), K.p2.fst({W.Size(c1, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(c1, bs), Ew.bufs(n, f, two, 1n+k, bs, m1, c1, st)))

def stays.on(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +q: Nat, +x: U32, +sm: Sw.Small(two), +sq: Se.Small(q), +hq: Gc.Le(1n+q, 128n), +o: Mk.Off(n, f, q), +ne: Ew.No(Nat.is_eq(q, 17n)), +ch: Chain(n, f, two, k, cs, bs, m1, c1), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v), +y: S.Link.is(v, two, Gr.U(q), x), h: Hp.Ex(Mm.Buffers, u => S.View.of(c1, 1n+k, two, u))) -> N.Lane.link(c1, two, 1n+k, Gr.U(q), x):
  match h:
    case Tuple{+u, +vu}:
      (u, (vu, stays.at(n, f, two, k, cs, bs, m1, c1, q, x, sm, sq, hq, o, ne, ch, v, vw, y, u, vu)))

# LEMMA
def stays(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +q: Nat, +x: U32, +sm: Sw.Small(two), +sq: Se.Small(q), +hq: Gc.Le(1n+q, 128n), +o: Mk.Off(n, f, q), +ne: Ew.No(Nat.is_eq(q, 17n)), +ch: Chain(n, f, two, k, cs, bs, m1, c1), h: N.Lane.link(cs, two, 1n+k, Gr.U(q), x)) -> N.Lane.link(c1, two, 1n+k, Gr.U(q), x):
  match h:
    case Tuple{+v, Tuple{+vw, +y}}:
      stays.on(n, f, two, k, cs, bs, m1, c1, q, x, sm, sq, hq, o, ne, ch, v, vw, y, view(n, f, two, k, cs, bs, m1, c1, sm, ch, v, vw))

# a link before those of the entries
def far(+n: Nat, +f: Nat, +q: Nat, +h: Gc.Le(1n+q, 64n)) -> Mk.Off(n, f, q):
  Inl{Li.le([f, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, (h, Unit{}), {==})}

def one.more(+a: Nat, +b: Nat, +h: Gc.Le(1n, b)) -> Gc.Le(1n+a, Nat.add(a, b)):
  Li.le([a, b], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h, Unit{}), {==})

# LEMMA. The first word of the slice
def zero(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +ch: Chain(n, f, two, k, cs, bs, m1, c1), h: Ca.Right(two, 1n+k, cs)) -> {Me.Read(c1, 0, U32.add(Ko.Start(1n+k, two), 0)) == Some{0} : Mu()}:
  match h:
    case Tuple{+v, Tuple{+vw, +z}}:
      +t = Nat.mul(1n+k, Sl.Slice.size(two))
      raw(n, f, two, k, cs, bs, m1, c1, 1n+k, 0n, 0, hl, ro, (hl, ({==}, (%Equal.sym(Nat, Nat.add(t, 0n), t, K.add.zero(t)) : Gc.Le(1n+_, Nat.add(t, Sl.Slice.links(two))); one.more(t, Sl.Slice.links(two), {==})))), ch, An.ctl.raw(two, 1n+k, cs, v, vw, z))

# From the case
# -------------

# LEMMA
def right(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +hl: Gc.Le(2n+k, 64n)) -> Ca.Right(N.Prog.two(g), 1n+k, cs):
  match b mo:
    case True{} Tuple{+m0, Tuple{+p, Tuple{+n, Tuple{+z, Tuple{Tuple{+ot, _}, _}}}}}:
      Ca.one(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, N.All.tasks(a), cl, cs, p, n, z, hl, ot)
    case False{} Tuple{+p, Tuple{+n, Tuple{+z, Tuple{+ot, _}}}}:
      Ca.one(None{}, g, q, s, Me.Bit(c), e, wd, 1n+k, k, a, S.Tasks.rest(N.All.tasks(a)), cl, cs, p, n, z, hl, ot)

def swap(+a: Nat, +b: Nat, +c: Nat, +h: Gc.Le(Nat.add(a, b), c)) -> Gc.Le(Nat.add(b, a), c):
  %K.add.comm(a, b) : Gc.Le(_, c)
  h

# LEMMA
def chain(+two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +f: Nat, +n: Nat, +sm: Sw.Small(two), +tw: Sv.Twin(cs, bs), +h8: Gc.Le(Nat.add(f, n), 8n), +mk: {Bt.Marked(n, f, bs, two, 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}, +e: {c1 == Ep.Five(two, 1n+k, m1) : Mm.Buffers}, wk: If.Works(1n+k, two, cs)) -> Chain(n, f, two, k, cs, bs, m1, c1):
  match wk:
    case Tuple{+v, Tuple{+vw, +y}}:
      (tw, (swap(f, n, 8n, h8), Ew.steps(n, f, two, 1n+k, 1, bs, m1, c1, swap(f, n, 8n, h8), mk, Mk.link.of(bs, 1n+k, two, v, 17n, 17, 1, sm, Sv.view(1n+k, two, cs, bs, v, tw, vw), {==}, y), e)))

# The end
# -------

def turned(+bs: Mm.Buffers, +cs: Mm.Buffers, tw: Sv.Twin(cs, bs)) -> Sv.Twin(bs, cs):
  match tw:
    case Tuple{+ks, Tuple{+a, Tuple{+b, +d}}}:
      (Ks.flip(cs, bs, ks), (Equal.sym(Mb(), Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), a), (Equal.sym(Mb(), Mm.Buffers.at(cs, 2), Mm.Buffers.at(bs, 2), b), Equal.sym(Mb(), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), d))))

def reads.of(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, dc: Fa.Decided(k, two, tn, b, vs, bs)) -> Gc.And({Me.Read(bs, 0, 2) == Some{tn} : Mu()}, {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}):
  match dc:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+h, _}}}}:
      h

def over(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32, +x: U32, +tw: Sv.Twin(cs, bs), h: N.Lane.link(bs, two, l, i, x)) -> N.Lane.link(cs, two, l, i, x):
  match h:
    case Tuple{+v, Tuple{+vw, +y}}:
      (v, (Sv.view(l, two, bs, cs, v, turned(bs, cs, tw), vw), y))

def last(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +p: U32, +n: Nat, +f: Nat, +m1: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +ln: {List.length(&2, U32, yv) == List.length(&2, U32, vs) : Nat}, +ro: Re.Room(N.Prog.two(g)), +hl: Gc.Le(2n+k, 64n), +ch: Chain(n, f, N.Prog.two(g), k, cs, bs, m1, c1), +ri: Ca.Right(N.Prog.two(g), 1n+k, cs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(cs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +r2: {Me.Read(cs, 0, 2) == Some{tn} : Mu()}, +r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), wh: Wn.Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, yv),
  +sv: {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : Maybe<&2, Me.St>}, af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}, Some{cl}, cs):
  match dc kn wh:
    case Tuple{Tuple{_, Tuple{+sl, +sm}}, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, +hl2}}}} Tuple{+wa, Tuple{+wb, +wv}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +r = {Gn.room(vs, yv, wv) : L.Room(yv)}
      +hb = {Wn.base(l, two, tn, yv, wa) : Bt.Vars.has(yv, G.Base(), Ko.Start(l, two))}
      +bk = {Wn.banked(k, Bool.not(c), p, yv, wb) : Bt.Vars.has(yv, G.Bank(), Me.Bit(Bool.not(c)))}
      ((stays(n, f, two, k, cs, bs, m1, c1, 47n, e, sm, {==}, {==}, far(n, f, 47n, {==}), {==}, ch, ep),
          (Wn.sound(Gr.U(l), Ko.Start(l, two), yv, c1, r, hb, zero(n, f, two, k, cs, bs, m1, c1, hl, ro, ch, ri)), Unit{})),
        (Kn.known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), k, tn, Bool.not(c), p, yv, c1, {==}, sl, r, Ln.fine(two, sm), first(n, f, two, k, cs, bs, m1, c1, 2n, tn, hl, ro, Fr.low(two, 2n, {==}), ch, r2), host(n, f, two, k, cs, bs, m1, c1, 4, Gr.U(two), ch, r4),
          pieces(Bool.not(c), n, f, two, k, cs, bs, m1, c1, p, hl, ro, ch, hp), wa, wb, Wn.bank(c, yv, bk), Wa.left(vs, yv, G.Vars(), Gr.U(wd), hv, wv), Equal.trans(Nat, List.length(&2, U32, yv), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hl2)), (Me.St{zv, w}, (sv, af))))

def back(+cs: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, tw: Sv.Twin(cs, bs), +h: {Me.Read(bs, b, i) == Some{x} : Mu()}) -> {Me.Read(cs, b, i) == Some{x} : Mu()}:
  match tw:
    case Tuple{+ks, _}:
      Ks.read(cs, bs, b, i, x, ks, h)

def facts.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), re: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1),
  +sv: {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : Maybe<&2, Me.St>}, af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}, Some{cl}, cs):
  match ca re:
    case Tuple{Tuple{Tuple{+ro, Tuple{+hl, Tuple{+tw, Tuple{+ep, +kn}}}}, Tuple{_, Tuple{Tuple{+sm, Tuple{_, Tuple{+wk, _}}}, +mo}}}, Tuple{+dc, _}} Tuple{Tuple{_, +hp}, Tuple{Tuple{_, +h8}, Tuple{+m1, Tuple{+rv, Tuple{Tuple{+go, +mk}, Tuple{+e5, Tuple{+ha, _}}}}}}}:
      +n = As.Gives(xv, 1n+k)
      +ch = {chain(N.Prog.two(g), k, cs, bs, m1, c1, fc, n, sm, tw, h8, mk, e5, wk) : Chain(n, fc, N.Prog.two(g), k, cs, bs, m1, c1)}
      +rd = {reads.of(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc) : Gc.And({Me.Read(bs, 0, 2) == Some{tn} : Mu()}, {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()})}
      last(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, p, n, fc, m1, yv, c1, zv, w, Rl2.lens(Pa.Pass(), Gr.U(1n+k), 0, vs, bs, yv, c1, go), ro, hl, ch, right(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo, hl), hp, over(bs, cs, N.Prog.two(g), 1n+k, G.At.epoch(), e, tw, ep), back(cs, bs, 0, 2, tn, tw, Lo.fst({Me.Read(bs, 0, 2) == Some{tn} : Mu()}, {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, rd)),
        back(cs, bs, 3, 4, Gr.U(N.Prog.two(g)), tw, Lo.snd({Me.Read(bs, 0, 2) == Some{tn} : Mu()}, {Me.Read(bs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Mu()}, rd)), dc, kn, Gn.places(1n+k, N.Prog.two(g), tn, Bool.not(c), p, Nat.add(fc, n), rv, vs, yv, ha), sv, af)

# LEMMA
def facts() -> Ec.Facts.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +t => +xs => +ys => +id => +o => +fs => +cx => +es => +xv => +p => +fc => +yv => +c1 => +zv => +w => ca => _ => re => +sv => af => Ll.saved(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}, Some{cl}, Me.St{vs, cs}, facts.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1, zv, w, ca, re, sv, af))
