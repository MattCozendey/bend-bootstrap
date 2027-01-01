# The end of the pass of a lane that gives its work up
# ====================================================
#
# As ./lanes_waits_now.bend, but the pass writes two words: one of a record, and the link 17 of the lane (First and Then of ./lanes_gives_two.bend). LEMMA keep: each other word of the lanes' memory stays. LEMMA now: what the lane knows then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_two.bend as Gt
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_facts.bend as Fa
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_own_zones.bend as Oz
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_rests_known.bend as Kn
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_still_lane.bend as Sl2
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_save.bend as Sa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# The link 17 and the other words
# -------------------------------

def Adr(+two: Nat, +m: Nat, +p: Nat) -> U32:
  U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(p))

def Hit(+two: Nat, +l: Nat, +n: Nat) -> Bool:
  Nat.is_eq(Nat.sub(Nat.sub(n, Nat.mul(l, Sl.Slice.size(two))), Sl.Slice.links(two)), 17n)

def own.hit(+two: Nat, +l: Nat, +p: Nat, +b: Bool, h: {Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 17n) == b : Bool}) -> {Hit(two, l, Nat.add(Nat.mul(l, Sl.Slice.size(two)), p)) == b : Bool}:
  +a = Nat.mul(l, Sl.Slice.size(two))
  %Equal.sym(Nat, Nat.sub(Nat.add(a, p), a), p, K.sub.add(a, p)) : {Nat.is_eq(Nat.sub(_, Sl.Slice.links(two)), 17n) == b : Bool}
  h

def link.hit(+two: Nat, +l: Nat, +q: Nat, +b: Bool, h: {Nat.is_eq(q, 17n) == b : Bool}) -> {Hit(two, l, Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), q))) == b : Bool}:
  +z = Sl.Slice.links(two)
  own.hit(two, l, Nat.add(z, q), b, (%Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : {Nat.is_eq(_, 17n) == b : Bool}; h))

# a word of the first slice
def first.hit(+two: Nat, +k: Nat, +p: Nat, +h: Gc.Le(p, Sl.Slice.size(two))) -> {Hit(two, 1n+k, Nat.add(Nat.mul(0n, Sl.Slice.size(two)), p)) == False{} : Bool}:
  +a = Nat.mul(1n+k, Sl.Slice.size(two))
  %Equal.sym(Nat, Nat.sub(p, a), 0n, Sl2.low(p, a, K.le.trans(p, Sl.Slice.size(two), a, h, K.le.add(Sl.Slice.size(two), Nat.mul(k, Sl.Slice.size(two)))))) : {Nat.is_eq(Nat.sub(_, Sl.Slice.links(two)), 17n) == False{} : Bool}
  {==}

def miss.if(b: Bool, +two: Nat, +l: Nat, +m: Nat, +p: Nat, +e: {U32.is_eq(Adr(two, m, p), Adr(two, l, Nat.add(Sl.Slice.links(two), 17n))) == b : Bool}, +hl: Gc.Le(1n+l, 64n), +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +ro: Re.Room(two), +h: {Hit(two, l, Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)) == False{} : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} e:
      +z = Sl.Slice.size(two)
      +q = Nat.add(Sl.Slice.links(two), 17n)
      +x = {No.eq.of(Adr(two, m, p), Adr(two, l, q), e) : {Adr(two, m, p) == Adr(two, l, q) : U32}}
      +n = {Equal.trans(Nat, Nat.add(Nat.mul(m, z), p), U32.to_nat(Adr(two, m, p)), Nat.add(Nat.mul(l, z), q), Equal.sym(Nat, U32.to_nat(Adr(two, m, p)), Nat.add(Nat.mul(m, z), p), Oz.place(m, two, p, hm, hp, ro)),
        (%Equal.sym(U32, Adr(two, m, p), Adr(two, l, q), x) : {U32.to_nat(_) == Nat.add(Nat.mul(l, z), q) : Nat}; Oz.place(l, two, q, hl, Sl.link.word(two, 17n, {==}), ro))) : {Nat.add(Nat.mul(m, z), p) == Nat.add(Nat.mul(l, z), q) : Nat}}
      Equal.trans(Bool, True{}, Hit(two, l, Nat.add(Nat.mul(l, z), q)), False{}, Equal.sym(Bool, Hit(two, l, Nat.add(Nat.mul(l, z), q)), True{}, link.hit(two, l, 17n, True{}, {==})), (%n : {Hit(two, l, _) == False{} : Bool}; h))

# LEMMA. The word p of the slice m
def keep(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +m: Nat, +p: Nat, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, l, ds, c2), +hl: Gc.Le(1n+l, 64n), +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +ro: Re.Room(two), +h: {Hit(two, l, Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)) == False{} : Bool}) -> {Me.Read(c2, 0, Adr(two, m, p)) == Me.Read(bs, 0, Adr(two, m, p)) : Mu()}:
  +i = Adr(two, m, p)
  +j = U32.add(Ko.Start(l, two), Gt.Lk17(two))
  +ne = {(%Gr.nat(Sl.Slice.links(two), 17n) : {U32.is_eq(i, U32.add(Ko.Start(l, two), _)) == False{} : Bool}; miss.if(U32.is_eq(i, Adr(two, l, Nat.add(Sl.Slice.links(two), 17n))), two, l, m, p, {==}, hl, hm, hp, ro, h)) : {U32.is_eq(i, j) == False{} : Bool}}
  Equal.trans(Mu(), Me.Read(c2, 0, i), Me.Read(ds, 0, i), Me.Read(bs, 0, i), W.other(ds, 0, j, 0, c2, 0, i, t, (%Equal.sym(Bool, U32.is_eq(i, j), False{}, ne) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==})), W.other(bs, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, ds, 0, i, a, {==}))

def to(+bs: Mm.Buffers, +c2: Mm.Buffers, +i: U32, +x: U32, +e: {Me.Read(c2, 0, i) == Me.Read(bs, 0, i) : Mu()}, h: {Me.Read(bs, 0, i) == Some{x} : Mu()}) -> {Me.Read(c2, 0, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(c2, 0, i), Me.Read(bs, 0, i), Some{x}, e, h)

# Three words
# -----------

# a link of the first slice
def first.link(+two: Nat, +k: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +q: Nat, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, 1n+k, ds, c2), +hl: Gc.Le(2n+k, 64n), +hq: Gc.Le(1n+q, 128n), +ro: Re.Room(two), h: S.Link.is(bs, two, Gr.U(q), x)) -> S.Link.is(c2, two, Gr.U(q), x):
  +p = Nat.add(Sl.Slice.links(two), q)
  +hp = {Sl.link.word(two, q, hq) : Gc.Le(1n+p, Sl.Slice.size(two))}
  %Gr.nat(Sl.Slice.links(two), q) : {Me.Read(c2, 0, _) == Some{x} : Mu()}
  %Equal.sym(U32, Gr.U(Nat.add(0n, p)), U32.add(Gr.U(0n), Gr.U(p)), Gr.nat(0n, p)) : {Me.Read(c2, 0, _) == Some{x} : Mu()}
  to(bs, c2, Adr(two, 0n, p), x, keep(two, 1n+k, id, b, bs, ds, c2, 0n, p, a, t, hl, {==}, hp, ro, first.hit(two, k, p, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hp))),
    (%Gr.nat(0n, p) : {Me.Read(bs, 0, _) == Some{x} : Mu()}; (%Equal.sym(U32, Gr.U(p), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), Gr.nat(Sl.Slice.links(two), q)) : {Me.Read(bs, 0, _) == Some{x} : Mu()}; h)))

def pieces(+two: Nat, +k: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, c: Bool, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, 1n+k, ds, c2), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), h: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(c)), x)) -> S.Link.is(c2, two, U32.add(G.At.pieces(), Me.Bit(c)), x):
  match c h:
    case True{} h:
      first.link(two, k, id, b, bs, ds, c2, 53n, x, a, t, hl, {==}, ro, h)
    case False{} h:
      first.link(two, k, id, b, bs, ds, c2, 52n, x, a, t, hl, {==}, ro, h)

def turns(+two: Nat, +k: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, 1n+k, ds, c2), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), h: {Me.Read(bs, 0, 2) == Some{x} : Mu()}) -> {Me.Read(c2, 0, 2) == Some{x} : Mu()}:
  +h2 = {F.low(two, 2n, {==}) : Gc.Le(3n, Sl.Slice.size(two))}
  to(bs, c2, 2, x, keep(two, 1n+k, id, b, bs, ds, c2, 0n, 2n, a, t, hl, {==}, h2, ro, first.hit(two, k, 2n, K.le.trans(2n, 3n, Sl.Slice.size(two), {==}, h2))), h)

def start(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, l, ds, c2), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), h: {Me.Read(bs, 0, U32.add(Ko.Start(l, two), 0)) == Some{x} : Mu()}) -> {Me.Read(c2, 0, U32.add(Ko.Start(l, two), 0)) == Some{x} : Mu()}:
  to(bs, c2, U32.add(Ko.Start(l, two), 0), x, keep(two, l, id, b, bs, ds, c2, l, 0n, a, t, hl, hl, F.low(two, 0n, {==}), ro, own.hit(two, l, 0n, False{}, {==})), h)

def slot(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +q: Nat, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, l, ds, c2), +hl: Gc.Le(1n+l, 64n), +hq: Gc.Le(1n+q, 128n), +nq: {Nat.is_eq(q, 17n) == False{} : Bool}, +ro: Re.Room(two), h: Bt.Slot.is(bs, two, l, q, x)) -> Bt.Slot.is(c2, two, l, q, x):
  +p = Nat.add(Sl.Slice.links(two), q)
  +z = Nat.mul(l, Sl.Slice.size(two))
  %Equal.sym(U32, Gr.U(Nat.add(z, p)), U32.add(Gr.U(z), Gr.U(p)), Gr.nat(z, p)) : {Me.Read(c2, 0, _) == Some{x} : Mu()}
  to(bs, c2, Adr(two, l, p), x, keep(two, l, id, b, bs, ds, c2, l, p, a, t, hl, hl, Sl.link.word(two, q, hq), ro, link.hit(two, l, q, False{}, nq)), (%Gr.nat(z, p) : {Me.Read(bs, 0, _) == Some{x} : Mu()}; h))

def epoch(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +x: U32, +a: Gt.First(id, b, bs, ds), +t: Gt.Then(two, l, ds, c2), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +v2: Mm.Buffers, +w2: S.View.of(c2, l, two, v2), sm: Sw.Small(two), h: N.Lane.link(bs, two, l, G.At.epoch(), x)) -> N.Lane.link(c2, two, l, G.At.epoch(), x):
  match sm h:
    case Tuple{+f, _} Tuple{+v, Tuple{+vw, +e}}:
      (v2, (w2, Sw.slot.link(c2, l, two, v2, 47n, x, f, {==}, w2, slot(two, l, id, b, bs, ds, c2, 47n, x, a, t, hl, {==}, {==}, ro, Sw.link.slot(bs, l, two, v, 47n, x, f, vw, e)))))

# What it knows
# -------------

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +id: Nat, +ds: Mm.Buffers, +c2: Mm.Buffers, +v2: Mm.Buffers, +tn: U32, +p: U32, +v: Mm.Buffers, +zs: Xs(), +r: L.Room(zs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ks: Ks.Same(bs, cs), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0),
  +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +fi: Gt.First(id, Bool.not(c), bs, ds), +th: Gt.Then(N.Prog.two(g), 1n+k, ds, c2), +w2: S.View.of(c2, 1n+k, N.Prog.two(g), v2),
  dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), wh: Wn.Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, zs), sv: Wn.After(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), zs, c2, Some{cl}, cs)) -> Ll.Now(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{zs, c2}, Some{cl}, cs):
  match dc kn wh:
    case Tuple{Tuple{_, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c0, +c4}, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, +hn}}}} Tuple{+wa, Tuple{+wb, +wc}}:
      +two = N.Prog.two(g)
      +b = Bool.not(c)
      +l = {1n+k : Nat}
      +h = {O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us) : La.Here}
      +x4 = {Equal.trans(Mu(), Me.Read(c2, 3, 4), Me.Read(ds, 3, 4), Some{Gr.U(two)}, W.other(ds, 0, U32.add(Ko.Start(l, two), Gt.Lk17(two)), 0, c2, 3, 4, th, {==}), Equal.trans(Mu(), Me.Read(ds, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, W.other(bs, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, ds, 3, 4, fi, {==}), c4)) : {Me.Read(c2, 3, 4) == Some{Gr.U(two)} : Mu()}}
      ((epoch(two, l, id, b, bs, ds, c2, e, fi, th, hl, ro, v2, w2, sm, ep), (Wn.sound(Gr.U(1n+k), Ko.Start(1n+k, two), zs, c2, r, Wn.base(1n+k, two, tn, zs, wa), start(two, l, id, b, bs, ds, c2, 0, fi, th, hl, ro, Sa.raw(two, 1n+k, 0n, 0, cs, bs, v, {==}, Ks.flip(bs, cs, ks), vw, s0))), Unit{})),
        (Kn.known(h, k, tn, b, p, zs, c2, {==}, sl, r, Ln.fine(two, sm), turns(two, k, id, b, bs, ds, c2, tn, fi, th, hl, ro, c0), x4, pieces(two, k, id, b, bs, ds, c2, b, p, fi, th, hl, ro, Ks.read(bs, cs, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.pieces(), Me.Bit(b))), p, ks, hp)), wa, wb, Wn.bank(c, zs, Wn.banked(k, b, p, zs, wb)), Sa.left(vs, zs, G.Vars(), Gr.U(wd), hv, wc),
          Equal.trans(Nat, List.length(&2, U32, zs), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hn)), sv))

# The end of the run
# ------------------

# LEMMA. c2: the memory after the pass
def ended(+h: La.Here, +wc: Wz.Cells(), +u0: Mm.Buffers, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +zs: Xs(), +c2: Mm.Buffers, +y: Me.St, +q: Bool, +a: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{zs, c2}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +run: {La.Run(Pa.Pass(), n, Me.St{vs, bs}) == Some{y} : Out()}, +v: La.Var(y, Ma.Run(), Me.Bit(q)), w: Ll.Now(False{}, h, Me.St{zs, c2}, wc, u0)) -> Ll.Now(q, h, y, wc, u0):
  +e = {Wn.one.of(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Me.St{zs, c2}, y, a, run) : {Me.St{zs, c2} == y : Me.St}}
  %e : Ll.Now(q, h, _, wc, u0)
  %Wn.quiet(q, zs, r0, (%Equal.sym(Me.St, Me.St{zs, c2}, y, e) : La.Var(_, Ma.Run(), Me.Bit(q)); v)) : Ll.Now(_, h, Me.St{zs, c2}, wc, u0)
  w
