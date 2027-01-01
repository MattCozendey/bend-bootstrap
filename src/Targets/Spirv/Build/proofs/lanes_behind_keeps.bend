# What a jump leaves as it was
# ============================
#
# The pass of a jump, up to the state behind the operation, and from there to its end when nothing more comes (Quiet.code of ./lanes_lane_call.bend). LEMMA chain: on the buffers too it writes only what it writes on the view, so the buffers before and after
# it are alike but for the zones zs (Like of ./lanes_saved.bend). LEMMA keeps: and with the saves before and behind it, too.
# js, ks: the words of control and of the cells that Before writes; js2, ks2: those that the end of the pass writes

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../../../Shared/proofs/u32.bend as U
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_pops_turn.bend as Pt
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_pass_behind.bend as Bh
import ./lanes_on_view.bend as V
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/stores.bend as Ts
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/lets.bend as Le
import ./lanes_saved.bend as Sa
import ./lanes_turn_keeps.bend as Tk
import ./lanes_known_on.bend as Ko
import ./lanes_joins_keeps.bend as Jk
import ./lanes_save_keeps.bend as Sk
import ./lanes_jump_steps.bend as Js

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# Alike, twice
# ------------

def but.at(+zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, h: Gc.Alt({Tt.Writes(zs, b, i) == True{} : Bool}, {Me.Read(x, b, i) == Me.Read(y, b, i) : Mu()}), g: Gc.Alt({Tt.Writes(zs, b, i) == True{} : Bool}, {Me.Read(y, b, i) == Me.Read(z, b, i) : Mu()})) ->
  Gc.Alt({Tt.Writes(zs, b, i) == True{} : Bool}, {Me.Read(x, b, i) == Me.Read(z, b, i) : Mu()}):
  match h g:
    case Inl{a} _:
      Inl{a}
    case Inr{_} Inl{a}:
      Inl{a}
    case Inr{a} Inr{b2}:
      Inr{Equal.trans(Mu(), Me.Read(x, b, i), Me.Read(y, b, i), Me.Read(z, b, i), a, b2)}

def but.then(n: Nat, +zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, +b: U32, h: Sa.Words.but(n, zs, x, y, b), g: Sa.Words.but(n, zs, y, z, b)) -> Sa.Words.but(n, zs, x, z, b):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{a, r} Tuple{c, q}:
      (but.at(zs, x, y, z, b, Gu.U(p), a, c), but.then(p, zs, x, y, z, b, r, q))

# the same, of the two buffers alone
def Words(n: Nat, +zs: Zo.Zones(), +x: Mb(), +y: Mb(), +b: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      Gc.And(Gc.Alt({Tt.Writes(zs, b, Gu.U(p)) == True{} : Bool}, {W.Read.at(x, Gu.U(p)) == W.Read.at(y, Gu.U(p)) : Mu()}), Words(p, zs, x, y, b))

def words(n: Nat, +zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +b: U32, h: Sa.Words.but(n, zs, x, y, b)) -> Words(n, zs, Mm.Buffers.at(x, b), Mm.Buffers.at(y, b), b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (a, words(p, zs, x, y, b, r))

def words.back(n: Nat, +zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +b: U32, h: Words(n, zs, Mm.Buffers.at(x, b), Mm.Buffers.at(y, b), b)) -> Sa.Words.but(n, zs, x, y, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (a, words.back(p, zs, x, y, b, r))

def like.at(+zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, +b: U32, h: Sa.Like.at(zs, x, y, b), g: Sa.Like.at(zs, y, z, b)) -> Sa.Like.at(zs, x, z, b):
  match h g:
    case Inl{a} Inl{c}:
      Inl{Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(y, b), Mm.Buffers.at(z, b), a, c)}
    case Inl{+a} Inr{Tuple{o, Tuple{+c, r}}}:
      +e = Equal.sym(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(y, b), a)
      Inr{(o, ((%e : {W.Size.of(_) == W.Size(z, b) : Mu()}; c), words.back(Sa.Long(x, b), zs, x, z, b, (%e : Words(U32.to_nat(Maybe.default(&2, U32, W.Size.of(_), 0)), zs, _, Mm.Buffers.at(z, b), b); words(Sa.Long(y, b), zs, y, z, b, r)))))}
    case Inr{Tuple{o, Tuple{+a, r}}} Inl{+c}:
      Inr{(o, ((%c : {W.Size(x, b) == W.Size.of(_) : Mu()}; a), words.back(Sa.Long(x, b), zs, x, z, b, (%c : Words(Sa.Long(x, b), zs, Mm.Buffers.at(x, b), _, b); words(Sa.Long(x, b), zs, x, y, b, r)))))}
    case Inr{Tuple{o, Tuple{+a, +r}}} Inr{Tuple{_, Tuple{+c, +q}}}:
      Inr{(o, (Equal.trans(Mu(), W.Size(x, b), W.Size(y, b), W.Size(z, b), a, c), but.then(Sa.Long(x, b), zs, x, y, z, b, r, (%Equal.sym(Mu(), W.Size(x, b), W.Size(y, b), a) : Sa.Words.but(U32.to_nat(Maybe.default(&2, U32, _, 0)), zs, y, z, b); q))))}

def like.then(+zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, h: Sa.Like(zs, x, y), g: Sa.Like(zs, y, z)) -> Sa.Like(zs, x, z):
  match h g:
    case Tuple{a, Tuple{b, Tuple{c, d}}} Tuple{a2, Tuple{b2, Tuple{c2, d2}}}:
      (like.at(zs, x, y, z, 0, a, a2), (like.at(zs, x, y, z, 1, b, b2), (like.at(zs, x, y, z, 2, c, c2), like.at(zs, x, y, z, 3, d, d2))))

# One part of the pass
# --------------------

def none(+v: Mm.Buffers) -> J.Writes(v, v, Nil{}, Nil{}):
  (Nil{}, ({==}, (Unit{}, Unit{})))

# c from vs, v to ws, u, and bs, ds: the buffers
def part(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +js: Vs(), +ks: Vs(), +zs: Zo.Zones(), +o: {Sa.Zones.on(zs, 0) == True{} : Bool}, +lo: {Sc.Code.is_local(c) == True{} : Bool}, +se: V.Sees(vs, v, bs, start, size), +ru: J.Runs(c, vs, v, ws, u), +ic: Tk.Control.in(js, zs, start), +ik: Tk.Cells.in(ks, zs), w: J.Writes(v, u, js, ks), +e: {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Ms()}) -> Sa.Like(zs, bs, ds):
  Tk.like(c, n, vs, v, bs, ws, u, ds, start, size, js, ks, zs, o, (lo, (se, (ru, e))), ic, ik, w)

# The pass
# --------

def On(+xs: Vs(), +g: U32) -> Vs():
  Pt.On(xs, g)

# the end of the pass, and where it and Before write
def End(+v: Mm.Buffers, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +zs: Zo.Zones(), +start: U32) -> Data:
  Gc.And(J.Runs(Lc.Quiet.code(), ps, u, qs, u2), Gc.And(Gc.And(J.Writes(v, u, js, ks), Gc.And(Tk.Control.in(js, zs, start), Tk.Cells.in(ks, zs))), Gc.And(J.Writes(u, u2, js2, ks2), Gc.And(Tk.Control.in(js2, zs, start), Tk.Cells.in(ks2, zs)))))

def Passed(+n: U32, +x: Me.St, +ps: Vs(), +u: Mm.Buffers, +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones()) -> Data:
  Hp.Ex(Mm.Buffers, b4 => Hp.Ex(Mm.Buffers, b5 => Gc.And(Gc.And(Gc.And({Lc.Behind(n, x) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, x) == L.Does(Lc.After.code(), n, Lc.Behind(n, x)) : Ms()}), V.Sees(ps, u, b4, start, size)),
    Gc.And(Gc.And({L.Does(Lc.Quiet.code(), n, Me.St{ps, b4}) == Some{Me.St{qs, b5}} : Ms()}, V.Sees(qs, u2, b5, start, size)), Sa.Like(zs, C.St.bs(x), b5)))))

def four.head(+o: Bh.Jump, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), h: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps)) -> Gc.And(J.Runs(L.Fetch.code(), vs, v, xs, v), Js.Codes.in(o, vs, xs, c, g, a, ws)):
  match h:
    case Tuple{Tuple{+head, _}, Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, Tuple{+ha, _}}}, Tuple{+ht, Tuple{+hf, _}}}}}:
      (head, ((st, (hc, co)), ((gn, (hg, ha)), (ht, hf))))

def four.next(+o: Bh.Jump, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), h: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps)) -> Gc.And(J.Runs(Bh.Op(o), xs, v, On(xs, g), v), Gc.And(J.Runs(L.Before.code(), On(xs, g), v, ws, u), J.Runs(L.Op.code(), ws, u, ps, u))):
  match h:
    case Tuple{Tuple{_, Tuple{+mk, Tuple{+bef, +op}}}, Tuple{Tuple{_, Tuple{_, +co}}, Tuple{Tuple{_, Tuple{_, Tuple{_, +sp}}}, Tuple{+ht, Tuple{+hf, +hk}}}}}:
      (mk, (Js.before.run(On(xs, g), v, ws, u, sp, bef), Js.op.run(o, ws, u, ps, c, ht, hf, hk, co, op)))

def five(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +b4: Mm.Buffers, +lk: Sa.Like(zs, bs, b4), +s4: V.Sees(ps, u, b4, start, size), +bh: Gc.And({Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(Lc.After.code(), n, Lc.Behind(n, Me.St{vs, bs})) : Ms()}),
  +js: Vs(), +ks: Vs(), +ru: J.Runs(Lc.Quiet.code(), ps, u, qs, u2), +ic: Tk.Control.in(js, zs, start), +ik: Tk.Cells.in(ks, zs), +w: J.Writes(u, u2, js, ks), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h: V.Ended(Lc.Quiet.code(), n, ps, b4, qs, u2, start, size)) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  (+b5, (+e, +s5)) = h
  (b4, (b5, ((bh, s4), ((e, s5), like.then(zs, bs, b4, b5, lk, part(Lc.Quiet.code(), n, ps, u, b4, qs, u2, b5, start, size, js, ks, zs, on, {==}, s4, ru, ic, ik, w, e))))))

def fourth(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +b3: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{On(xs, g), b2}} : Ms()}, +r3: {L.Does(L.Before.code(), n, Me.St{On(xs, g), b2}) == Some{Me.St{ws, b3}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Sa.Like(zs, bs, b3), +s3: V.Sees(ws, u, b3, start, size), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +js: Vs(), +ks: Vs(), +ru: J.Runs(Lc.Quiet.code(), ps, u, qs, u2), +ic: Tk.Control.in(js, zs, start), +ik: Tk.Cells.in(ks, zs), +w: J.Writes(u, u2, js, ks), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h: V.Ended(L.Op.code(), n, ws, b3, ps, u, start, size)) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  match k h:
    case Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, +ha}}, Tuple{+ht, +hf}}} Tuple{+b4, Tuple{+r4, +s4}}:
      +x = {Me.St{vs, bs} : Me.St}
      +x1 = {Me.St{xs, b1} : Me.St}
      +x2 = {Me.St{On(xs, g), b2} : Me.St}
      +x3 = {Me.St{ws, b3} : Me.St}
      +x4 = {Me.St{ps, b4} : Me.St}
      +j = {((r1, (r2, (r3, r4))), ((st, Js.which(o, n, xs, b1, c, hc, co)), ((g, (hg, gn)), ((a, ha), Js.unchanged(n, ws, b3, ht, hf))))) : Bh.Steps(o, n, x, x1, x2, x3, x4)}
      five(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, b4, like.then(zs, bs, b3, b4, lk, part(L.Op.code(), n, ws, u, b3, ps, u, b4, start, size, Nil{}, Nil{}, zs, on, {==}, s3, op, Unit{}, Unit{}, none(u), r4)), s4, (Bh.is.behind(o, n, x, x1, x2, x3, x4, lx, j), Bh.behind(o, n, x, x1, x2, x3, x4, lx, j)), js, ks, ru, ic, ik, w, on,
        V.does(Lc.Quiet.code(), n, ps, u, b4, qs, u2, start, size, {==}, s4, ru))

def third(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{On(xs, g), b2}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Sa.Like(zs, bs, b2), +s2: V.Sees(On(xs, g), v, b2, start, size), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +en: End(v, ps, u, qs, u2, js, ks, js2, ks2, zs, start), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h: V.Ended(L.Before.code(), n, On(xs, g), b2, ws, u, start, size)) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  match en h:
    case Tuple{+ru, Tuple{Tuple{+w1, Tuple{+ic1, +ik1}}, Tuple{+w2, Tuple{+ic2, +ik2}}}} Tuple{+b3, Tuple{+r3, +s3}}:
      fourth(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, lx, b1, b2, b3, r1, r2, r3, k, like.then(zs, bs, b2, b3, lk, part(L.Before.code(), n, On(xs, g), v, b2, ws, u, b3, start, size, js, ks, zs, on, {==}, s2, bef, ic1, ik1, w1, r3)), s3, op, js2, ks2, ru, ic2, ik2, w2, on,
        V.does(L.Op.code(), n, ws, u, b3, ps, u, start, size, {==}, s3, op))

def second(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +b1: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Sa.Like(zs, bs, b1), +s1: V.Sees(xs, v, b1, start, size), +mk: J.Runs(Bh.Op(o), xs, v, On(xs, g), v), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +en: End(v, ps, u, qs, u2, js, ks, js2, ks2, zs, start), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h: V.Ended(Bh.Op(o), n, xs, b1, On(xs, g), v, start, size)) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  (+b2, (+r2, +s2)) = h
  third(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, lx, b1, b2, r1, r2, k, like.then(zs, bs, b1, b2, lk, part(Bh.Op(o), n, xs, v, b1, On(xs, g), v, b2, start, size, Nil{}, Nil{}, zs, on, Js.local(o), s1, mk, Unit{}, Unit{}, none(v), r2)), s2, bef, op, js, ks, js2, ks2, en, on,
    V.does(L.Before.code(), n, On(xs, g), v, b2, ws, u, start, size, {==}, s2, bef))

def first(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +s: V.Sees(vs, v, bs, start, size), +head: J.Runs(L.Fetch.code(), vs, v, xs, v), +mk: J.Runs(Bh.Op(o), xs, v, On(xs, g), v), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +en: End(v, ps, u, qs, u2, js, ks, js2, ks2, zs, start), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  (+b1, (+r1, +s1)) = h
  second(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, lx, b1, r1, k, part(L.Fetch.code(), n, vs, v, bs, xs, v, b1, start, size, Nil{}, Nil{}, zs, on, {==}, s, head, Unit{}, Unit{}, none(v), r1), s1, mk, bef, op, js, ks, js2, ks2, en, on,
    V.does(Bh.Op(o), n, xs, v, b1, On(xs, g), v, start, size, Js.local(o), s1, mk))

def chain.of(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +en: End(v, ps, u, qs, u2, js, ks, js2, ks2, zs, start), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, h1: Gc.And(J.Runs(L.Fetch.code(), vs, v, xs, v), Js.Codes.in(o, vs, xs, c, g, a, ws)), h2: Gc.And(J.Runs(Bh.Op(o), xs, v, On(xs, g), v), Gc.And(J.Runs(L.Before.code(), On(xs, g), v, ws, u), J.Runs(L.Op.code(), ws, u, ps, u)))) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  (+head, +k) = h1
  (+mk, (+bef, +op)) = h2
  first(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, lx, k, s, head, mk, bef, op, js, ks, js2, ks2, en, on, V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head))

# LEMMA
def chain(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +qs: Vs(), +u2: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +f: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps),
  +js: Vs(), +ks: Vs(), +js2: Vs(), +ks2: Vs(), +en: End(v, ps, u, qs, u2, js, ks, js2, ks2, zs, start), +on: {Sa.Zones.on(zs, 0) == True{} : Bool}) -> Passed(n, Me.St{vs, bs}, ps, u, qs, u2, start, size, zs):
  chain.of(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, qs, u2, start, size, zs, lx, s, js, ks, js2, ks2, en, on, four.head(o, vs, v, xs, c, g, a, ws, u, ps, f), four.next(o, vs, v, xs, c, g, a, ws, u, ps, f))

# LEMMA. u0, w0: the saves before the pass and at its end
def keeps(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: Vs(), +bs: Mm.Buffers, +qs: Vs(), +ds: Mm.Buffers, +u0: Me.St, +w0: Me.St, +v: Mm.Buffers, +v2: Mm.Buffers, +sp: Sk.Spots.in(Sk.Saved(), zs, Ko.Start(l, two), Ko.Rel(two)), +r: Le.Room(vs), +r2: Le.Room(qs), +h1: Ke.Has(vs, G.Rel(), Ko.Rel(two)), +h2: Ke.Has(qs, G.Rel(), Ko.Rel(two)),
  +s1: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +s2: V.Sees(qs, v2, ds, Ko.Start(l, two), Ko.Size(two)), +lk: Sa.Like(zs, bs, ds), +su: {L.Does(L.Save.code(), Gu.U(l), Me.St{vs, bs}) == Some{u0} : Ms()}, +sw: {L.Does(L.Save.code(), Gu.U(l), Me.St{qs, ds}) == Some{w0} : Ms()}, +c1: Jk.Calm(vs, v), +c2: Jk.Calm(qs, v2)) -> Sa.Keeps(zs, C.St.bs(u0), C.St.bs(w0)):
  (bs, (ds, (lk, (Jk.one(l, two, zs, vs, bs, u0, v, sp, r, s1, h1, su, c1), Jk.one(l, two, zs, qs, ds, w0, v2, sp, r2, s2, h2, sw, c2)))))
