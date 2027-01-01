# The pass of a jump on the buffers of the machine
# ================================================
#
# A kind shows its pass on the slice of the lane (Written of ./lanes_behind_put.bend). LEMMA passed: then the same pass runs on the buffers, the lane can save at its end, and what it saves keeps the words of the others

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_saved.bend as Sv
import ./lanes_behind_stays.bend as Bs2
import ./lanes_enter_starts.bend as Eh
import ./lanes_inside_view.bend as Iv
import ./lanes_joins_lane.bend as Jl
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# b4: behind the operation, b5: at the end of the pass, ds: when the lane has saved there. u0: when it saves before the pass
def At(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +u0: Mm.Buffers, +p: Pu.Put, +b4: Mm.Buffers, +b5: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Lc.Behind(Gu.U(l), Me.St{vs, bs}) == Me.St{Pu.Put.vars(p), b4} : Me.St}, {L.Run(Pa.Pass(), Gu.U(l), Me.St{vs, bs}) == L.Does(Lc.After.code(), Gu.U(l), Lc.Behind(Gu.U(l), Me.St{vs, bs})) : Mst()}),
    Gc.And(V.Sees(Pu.Put.vars(p), Pu.Put.slice(p), b4, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), Gc.And(Gc.And({L.Does(Lc.Quiet.code(), Gu.U(l), Me.St{Pu.Put.vars(p), b4}) == Some{Me.St{Pu.Put.ends(p), b5}} : Mst()},
      {L.Does(L.Save.code(), Gu.U(l), Me.St{Pu.Put.ends(p), b5}) == Some{Me.St{So.Out.vars(N.Prog.two(g), Pu.Put.ends(p), Pu.Put.last(p)), ds}} : Mst()}), Gc.And(S.View.of(ds, l, N.Prog.two(g), So.Out(N.Prog.two(g), Pu.Put.ends(p), Pu.Put.last(p))), Jl.Stays(g, l, Nil{}, cs, u0, ds)))))

def Passed(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +u0: Mm.Buffers, +p: Pu.Put) -> Data:
  Hp.Ex(Mm.Buffers, b4 => Hp.Ex(Mm.Buffers, b5 => Hp.Ex(Mm.Buffers, ds => At(g, l, cs, vs, bs, u0, p, b4, b5, ds))))

def rel.of(+l: Nat, +two: Nat, +vs: Vs(), h: Iv.Fixed(l, two, vs)) -> S.Vars.has(vs, G.Rel(), Ko.Rel(two)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{r, _}}}}}}}:
      (%Eh.rel(two) : S.Vars.has(vs, G.Rel(), _); r)

def fail.of(+l: Nat, +two: Nat, +vs: Vs(), h: Iv.Fixed(l, two, vs)) -> S.Vars.has(vs, G.Fail(), 0):
  match h:
    case Tuple{f, _}:
      f

def view.of(+qs: Vs(), +v: Mm.Buffers, +ds: Mm.Buffers, +l: Nat, +two: Nat, h: V.Sees(qs, v, ds, Ko.Start(l, two), Ko.Size(two))) -> S.View.of(ds, l, two, v):
  match h:
    case Tuple{_, Tuple{_, k}}:
      k

def sized.of(+two: Nat, +own: Maybe<&2, S.Own>, +es: Pu.Es(), +n: Nat, +z1: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, h: Sv.Behind(two, own, es, n, z1, v2, vs, v, qs, u2)) -> So.Sized(two, u2):
  match h:
    case Tuple{Tuple{s, _}, _}:
      s

def last.sees(+n: U32, +x: Me.St, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +b4: Mm.Buffers, +b5: Mm.Buffers, h: Bs2.Ran(n, x, ps, u, qs, u2, start, size, b4, b5)) -> V.Sees(qs, u2, b5, start, size):
  match h:
    case Tuple{_, Tuple{_, s}}:
      s

def lane.sees(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, v, us)) -> Gc.And(V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), S.View.of(us, l, two, So.Out(two, vs, v))):
  match h:
    case Tuple{a, _}:
      a

def saved(+g: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +u0: Me.St, +v: Mm.Buffers, +o: Bh.Jump, +xs: Vs(), +c: U32, +gm: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +b4: Mm.Buffers, +b5: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +s1: V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), +r1: Le.Room(vs), +z1: S.Control.is(v, 0, 0), +fx: Iv.Fixed(l, N.Prog.two(g), vs), +su: {L.Does(L.Save.code(), Gu.U(l), Me.St{vs, bs}) == Some{u0} : Mst()}, +r2: Le.Room(qs), +z2: S.Control.is(u2, 0, 0), +f2: S.Vars.has(qs, G.Fail(), 0), +h2: S.Vars.has(qs, G.Rel(), Ko.Rel(N.Prog.two(g))),
  +rn: Bs2.Ran(Gu.U(l), Me.St{vs, bs}, ps, u, qs, u2, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)), b4, b5), lk: Gc.And(Sa.Like(Bs2.Zs(g, l, cs), bs, b5), Sa.Like(Bs2.Ys(g, l, Nil{}), bs, b5)),
  h: V.Ended(L.Save.code(), Gu.U(l), qs, b5, So.Out.vars(N.Prog.two(g), qs, u2), So.Out(N.Prog.two(g), qs, u2), Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Passed(g, l, cs, vs, bs, C.St.bs(u0), Pu.Put{o, xs, c, gm, a, ws, u, ps, qs, u2, js, ks, js2, ks2}):
  (((+e1, +e2), +s4), (+e3, +s5)) = rn
  (+ds, (+sw, +s3)) = h
  (b4, (b5, (ds, ((e1, e2), (s4, ((e3, sw), (view.of(So.Out.vars(N.Prog.two(g), qs, u2), So.Out(N.Prog.two(g), qs, u2), ds, l, N.Prog.two(g), s3),
    Bs2.stays(g, l, cs, Nil{}, vs, bs, qs, b5, u0, Me.St{So.Out.vars(N.Prog.two(g), qs, u2), ds}, v, u2, hl, ro, r1, r2, rel.of(l, N.Prog.two(g), vs, fx), h2, s1, s5, lk, su, sw, (fail.of(l, N.Prog.two(g), vs, fx), z1), (f2, z2)))))))))

def ran(+g: N.Prog, +l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Pu.Es(), +n: Nat, +zz: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +u0: Me.St, +v: Mm.Buffers, +o: Bh.Jump, +xs: Vs(), +c: U32, +gm: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  la: Iv.Lane(l, N.Prog.two(g), vs, bs, v, C.St.bs(u0)), +su: {L.Does(L.Save.code(), Gu.U(l), Me.St{vs, bs}) == Some{u0} : Mst()}, en: Pu.Ended(N.Prog.two(g), own, es, n, zz, v2, vs, v, qs, u2),
  h: Hp.Ex(Mm.Buffers, b4 => Hp.Ex(Mm.Buffers, b5 => Gc.And(Bs2.Ran(Gu.U(l), Me.St{vs, bs}, ps, u, qs, u2, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)), b4, b5), Gc.And(Sa.Like(Bs2.Zs(g, l, cs), bs, b5), Sa.Like(Bs2.Ys(g, l, Nil{}), bs, b5)))))) ->
  Passed(g, l, cs, vs, bs, C.St.bs(u0), Pu.Put{o, xs, c, gm, a, ws, u, ps, qs, u2, js, ks, js2, ks2}):
  match la en h:
    case Tuple{Tuple{+s1, _}, Tuple{Tuple{+r1, _}, Tuple{+z1, +fx}}} Tuple{Tuple{bh, Tuple{_, +z2}}, Tuple{+r2, Tuple{+f2, +h2}}} Tuple{+b4, Tuple{+b5, Tuple{+rn, +lk}}}:
      +s5 = {last.sees(Gu.U(l), Me.St{vs, bs}, ps, u, qs, u2, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)), b4, b5, rn) : V.Sees(qs, u2, b5, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))}
      saved(g, l, cs, vs, bs, u0, v, o, xs, c, gm, a, ws, u, ps, qs, u2, js, ks, js2, ks2, b4, b5, hl, ro, s1, r1, z1, fx, su, r2, z2, f2, h2, rn, lk,
        So.saves(N.Prog.two(g), Gu.U(l), qs, u2, b5, Ko.Start(l, N.Prog.two(g)), 0, ((r2, sized.of(N.Prog.two(g), own, es, n, zz, v2, vs, v, qs, u2, bh)), ((f2, h2), (z2, {==}))), s5))

# LEMMA
def passed(+g: N.Prog, +l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Pu.Es(), +n: Nat, +zz: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +u0: Me.St, +v: Mm.Buffers, p: Pu.Put, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +la: Iv.Lane(l, N.Prog.two(g), vs, bs, v, C.St.bs(u0)), +su: {L.Does(L.Save.code(), Gu.U(l), Me.St{vs, bs}) == Some{u0} : Mst()},
  h: Pu.Written(g, l, cs, own, es, n, zz, v2, vs, v, p)) -> Passed(g, l, cs, vs, bs, C.St.bs(u0), p):
  match p h:
    case Pu.Put{+o, +xs, +c, +gm, +a, +ws, +u, +ps, +qs, +u2, +js, +ks, +js2, +ks2} Tuple{Tuple{Tuple{+f, +lx}, +wr}, +en}:
      ran(g, l, cs, own, es, n, zz, v2, vs, bs, u0, v, o, xs, c, gm, a, ws, u, ps, qs, u2, js, ks, js2, ks2, hl, ro, la, su, en,
        Bs2.ran(o, g, l, cs, Nil{}, vs, v, bs, xs, c, gm, a, ws, u, ps, qs, u2, hl, ro, lx, K.p2.fst(V.Sees(vs, v, bs, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))), S.View.of(C.St.bs(u0), l, N.Prog.two(g), So.Out(N.Prog.two(g), vs, v)), lane.sees(l, N.Prog.two(g), vs, bs, v, C.St.bs(u0), la)), f, js, ks, js2, ks2, wr))
