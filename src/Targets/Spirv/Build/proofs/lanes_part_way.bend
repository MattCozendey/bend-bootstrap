# From one piece to the form of the laws
# ======================================
#
# For the laws of ./lanes_done_parts.bend. LEMMA way: Legs of ./lanes_part_join.bend give Way.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_follow.bend as Fo
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X

# The schedule
# ------------

def Gv(+fr: Bool, +as: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Bool.pick(Data, fr, Wy.Gives(as, most, two, d, v), Unit)

def Comes(+as: Tr.Acts(), +p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  Hp.Ex(Bool, last => Pj.Came(as, p, waits, last, d, v, e, y))

def comes.con(+a: Tr.Act, +rest: Tr.Acts(), +p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, s: Dw.Steps(a, p, waits, b, d, v, d1, u), h: Comes(rest, p, b, d1, u, e, y)) -> Comes(Con{a, rest}, p, waits, d, v, e, y):
  (+last, k) = h
  (last, (d1, (u, (b, (s, k)))))

def gv.turn(fr: Bool, +rest: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), h: Gv(fr, Con{Tr.Act.turn{}, rest}, most, two, d, v)) -> Gv(fr, rest, most, two, d1, u):
  match fr h:
    case False{} _:
      Unit{}
    case True{} Tuple{+d2, Tuple{+w, Tuple{+hs, Tuple{t, k}}}}:
      Dw.at(x => y => Wy.Gives(rest, most, two, x, y), d2, w, hs, d1, u, gs, Tr.step.one(Tr.Act.turn{}, two, d, v, d2, w, hs, d1, u, gs, t, s), k)

def gv.bulk(fr: Bool, +d3: S.Cpu, +y: Mm.Buffers, +rest: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Gv(fr, Con{Tr.Act.bulk{d3, y}, rest}, most, two, d, v)) -> Gv(fr, rest, most, two, d3, y):
  match fr h:
    case False{} _:
      Unit{}
    case True{} k:
      k

def gv.host(fr: Bool, +y: Mm.Buffers, +rest: Tr.Acts(), +most: U32, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Gv(fr, Con{Tr.Act.host{y}, rest}, most, two, d, v)) -> Gc.And(Dw.If(fr, Wy.Fills(most, v, y)), Gv(fr, rest, most, two, d, y)):
  match fr h:
    case False{} _:
      (Unit{}, Unit{})
    case True{} k:
      k

def hosted.turn(+rest: Tr.Acts(), +two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), h: Sy.Hosted(Con{Tr.Act.turn{}, rest}, waits, 0n, two, d, v)) -> Sy.Hosted(rest, False{}, 0n, two, d1, u):
  (+d2, (+w, (+hs, ((t, _), k)))) = h
  Dw.at(x => y => Sy.Hosted(rest, False{}, 0n, two, x, y), d2, w, hs, d1, u, gs, Tr.step.one(Tr.Act.turn{}, two, d, v, d2, w, hs, d1, u, gs, t, s), k)

# where the step goes, when the schedule says it
def bulk.to(+d3: S.Cpu, +w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d1, u, gs)) -> Gc.And({d1 == d3 : S.Cpu}, {u == w : Mm.Buffers}):
  ((x, (z, _)), _) = s
  (x, z)

def host.to(+w: Mm.Buffers, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), s: Tr.Step(Tr.Act.host{w}, two, d, v, d1, u, gs)) -> Gc.And({d1 == d : S.Cpu}, {u == w : Mm.Buffers}):
  ((x, (z, _)), _) = s
  (x, z)

def comes.bulk(+d3: S.Cpu, +w: Mm.Buffers, +rest: Tr.Acts(), +call: Bool, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +s: Tr.Step(Tr.Act.bulk{d3, w}, N.Prog.two(g), d, v, d1, u, gs), o: Gc.And({d1 == d3 : S.Cpu}, {u == w : Mm.Buffers}),
  k: Fo.Stays(v, d, d3), h: Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), d3, w), gv: Gv(fr, rest, most, N.Prog.two(g), d3, w), f: Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), d1, u) -> Gv(fr, rest, most, N.Prog.two(g), d1, u) -> Comes(rest, Dw.Part{call, fr, most, w0, g}, False{}, d1, u, e, y)) -> Comes(Con{Tr.Act.bulk{d3, w}, rest}, Dw.Part{call, fr, most, w0, g}, waits, d, v, e, y):
  (+x, +z) = o
  +x2 = Equal.sym(S.Cpu, d1, d3, x)
  +z2 = Equal.sym(Mm.Buffers, u, w, z)
  comes.con(Tr.Act.bulk{d3, w}, rest, Dw.Part{call, fr, most, w0, g}, waits, False{}, d, v, d1, u, e, y, ((gs, s), ({==}, (%x2 : Fo.Stays(v, d, _); k))),
    f((%x2 : Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), _, u); (%z2 : Sy.Hosted(rest, False{}, 0n, N.Prog.two(g), d3, _); h)), (%x2 : Gv(fr, rest, most, N.Prog.two(g), _, u); (%z2 : Gv(fr, rest, most, N.Prog.two(g), d3, _); gv))))

def comes.host(+w: Mm.Buffers, +rest: Tr.Acts(), +call: Bool, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +s: Tr.Step(Tr.Act.host{w}, N.Prog.two(g), d, v, d1, u, gs), o: Gc.And({d1 == d : S.Cpu}, {u == w : Mm.Buffers}),
  n: N.Break.next(waits, v, w, b), k: Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)), h: Sy.Hosted(rest, b, 0n, N.Prog.two(g), d, w), gv: Gc.And(Dw.If(fr, Wy.Fills(most, v, w)), Gv(fr, rest, most, N.Prog.two(g), d, w)),
  f: Sy.Hosted(rest, b, 0n, N.Prog.two(g), d1, u) -> Gv(fr, rest, most, N.Prog.two(g), d1, u) -> Comes(rest, Dw.Part{call, fr, most, w0, g}, b, d1, u, e, y)) -> Comes(Con{Tr.Act.host{w}, rest}, Dw.Part{call, fr, most, w0, g}, waits, d, v, e, y):
  (+x, +z) = o
  (fi, gv1) = gv
  +x2 = Equal.sym(S.Cpu, d1, d, x)
  +z2 = Equal.sym(Mm.Buffers, u, w, z)
  comes.con(Tr.Act.host{w}, rest, Dw.Part{call, fr, most, w0, g}, waits, b, d, v, d1, u, e, y, ((gs, s), ((%z2 : N.Break.next(waits, v, _, b); n), (k, fi))),
    f((%x2 : Sy.Hosted(rest, b, 0n, N.Prog.two(g), _, u); (%z2 : Sy.Hosted(rest, b, 0n, N.Prog.two(g), d, _); h)), (%x2 : Gv(fr, rest, most, N.Prog.two(g), _, u); (%z2 : Gv(fr, rest, most, N.Prog.two(g), d, _); gv1))))

def comes(as: Tr.Acts(), +call: Bool, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, N.Prog.two(g), d, v, e, y, hs), h: Sy.Hosted(as, waits, 0n, N.Prog.two(g), d, v), gv: Gv(fr, as, most, N.Prog.two(g), d, v)) ->
  Comes(as, Dw.Part{call, fr, most, w0, g}, waits, d, v, e, y):
  match as t h gv:
    case Nil{} Tuple{a, Tuple{b, _}} _ _:
      (waits, (a, (b, {==})))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t1}}}}}} h0 gv0:
      comes.con(Tr.Act.turn{}, rest, Dw.Part{call, fr, most, w0, g}, waits, False{}, d, v, d1, u, e, y, ((gs, s), ({==}, Unit{})),
        comes(rest, call, fr, most, w0, g, False{}, d1, u, e, y, ks, t1, hosted.turn(rest, N.Prog.two(g), waits, d, v, d1, u, gs, s, h0), gv.turn(fr, rest, most, N.Prog.two(g), d, v, d1, u, gs, s, gv0)))
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t1}}}}}} Tuple{k, h1} gv0:
      comes.bulk(d3, w, rest, call, fr, most, w0, g, waits, d, v, d1, u, gs, e, y, s, bulk.to(d3, w, N.Prog.two(g), d, v, d1, u, gs, s), k, h1, gv.bulk(fr, d3, w, rest, most, N.Prog.two(g), d, v, gv0), a => b => comes(rest, call, fr, most, w0, g, False{}, d1, u, e, y, ks, t1, a, b))
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t1}}}}}} Tuple{+b, Tuple{Tuple{n, k}, h1}} gv0:
      comes.host(w, rest, call, fr, most, w0, g, waits, b, d, v, d1, u, gs, e, y, s, host.to(w, N.Prog.two(g), d, v, d1, u, gs, s), n, k, h1, gv.host(fr, w, rest, most, N.Prog.two(g), d, v, gv0), a => c => comes(rest, call, fr, most, w0, g, b, d1, u, e, y, ks, t1, a, c))

# The way
# -------

def P5(+call: Bool, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog) -> Dw.Part:
  Dw.Part{call, fr, most, w0, g}

def track(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y)) -> Tr.Track(as, Dw.Part.two(p), d, v, e, y, Nil{}):
  match as h:
    case Nil{} Tuple{a, Tuple{b, _}}:
      (a, (b, {==}))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, r}}}}:
      (d1, (u, (Nil{}, (Nil{}, (s, ({==}, track(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, r)))))))

def says(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y)) -> Sy.Says(as, old, waits, Ck.Rule.all(), Pj.Places(p), Dw.Part.two(p), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, Tuple{Tuple{x, z}, Tuple{w, _}}}, r}}}}:
      (d1, (u, (Nil{}, (s, (x, (z, (b, (w, says(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, r)))))))))

def counted(as: Tr.Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y)) -> Dp.Counted(as, Dw.call.of(p), waits, Dw.Part.prog(p), d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, Tuple{_, Tuple{w, Tuple{l, c}}}}, r}}}}:
      (d1, (u, (Nil{}, (b, ((s, w), (l, (c, counted(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, r))))))))

def between(rest: Tr.Acts(), +old: Nat, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(rest, old, P5(True{}, fr, most, w0, g), waits, last, d, v, e, y)) -> Dp.Between(rest, g, d):
  match rest h:
    case Nil{} _:
      Unit{}
    case Con{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, x}, _}, _}}}}:
      x

def before(as: Tr.Acts(), +old: Nat, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, P5(True{}, fr, most, w0, g), waits, last, d, v, e, y)) -> Dp.Before(as, g, d, v):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, +r}}}}:
      (d1, (u, (Nil{}, (s, (between(rest, Nat.sub(old, 1n), fr, most, w0, g, b, last, d1, u, e, y, r), before(rest, Nat.sub(old, 1n), fr, most, w0, g, b, last, d1, u, e, y, r))))))

def before.if(call: Bool, +as: Tr.Acts(), +old: Nat, +fr: Bool, +most: U32, +w0: Bool, +g: N.Prog, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, P5(call, fr, most, w0, g), waits, last, d, v, e, y)) -> Bool.pick(Data, call, Dp.Before(as, g, d, v), Unit):
  match call h:
    case True{} h0:
      before(as, old, fr, most, w0, g, waits, last, d, v, e, y, h0)
    case False{} _:
      Unit{}

def goes(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, h: Pj.Gone(_ => x => y => P(x)(y), Dw.Part.of(z, call, waits), waits, n, group, as, d, v, zh, vh)) -> Dw.Goes(P, call, waits, z, n, group, as, d, v, zh, vh):
  (+bs, h1) = h
  (+e, h2) = h1
  (+u, h3) = h2
  (+b, h4) = h3
  ((k, +r), x) = h4
  +p = {Dw.Part.of(z, call, waits) : Dw.Part}
  (bs, (e, (u, ((k, (track(bs, Dw.len(as), p, waits, b, d, v, e, u, r), (before.if(call, bs, Dw.len(as), Dp.Free(z), X.Fixed.most(z), waits, X.Fixed.g(z), waits, b, d, v, e, u, r), (counted(bs, Dw.len(as), p, waits, b, d, v, e, u, r), (Ck.Rule.all(), says(bs, Dw.len(as), p, waits, b, d, v, e, u, r)))))), x))))

def way.of(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, h: Pj.Legs(_ => x => y => P(x)(y), Dw.Part.of(z, call, waits), waits, n, d, v), c: Comes(as, Dw.Part.of(z, call, waits), waits, d, v, zh, vh), sg: Wy.Single(as)) -> Dw.Goes(P, call, waits, z, n, group, as, d, v, zh, vh):
  (+last, k) = c
  goes(P, call, waits, z, n, group, as, d, v, zh, vh, h(group)(as)(last)(zh)(vh)(k)(sg))

# LEMMA
def way(-P: (S.Cpu -> Mm.Buffers -> Type), +call: Bool, +waits: Bool, +z: X.Fixed, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Pj.Legs(_ => x => y => P(x)(y), Dw.Part.of(z, call, waits), waits, n, d, v)) -> Dp.Way(P, call, waits, z, n, d, v):
  +group => +as => +zh => +vh => +hh => t => hs => sg => gv => way.of(P, call, waits, z, n, group, as, d, v, zh, vh, h, comes(as, call, Dp.Free(z), X.Fixed.most(z), waits, X.Fixed.g(z), waits, d, v, zh, vh, hh, t, hs, gv), sg)
