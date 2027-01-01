# What the pass at a jump with a wrong number of words did
# ========================================================
#
# LEMMA pass of ./lanes_inside_six_slice.bend says how the pass ends on the slice. LEMMA fell says it in the words of Falls.law of ./lanes_trap_law.bend: the pass stopped, it is the turn of the machine, and it wrote the 6 and no more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_jumps.bend as J
import ./lanes_pops_turn.bend as Pt
import ./lanes_on_view.bend as V
import ./lanes_lane.bend as L
import ./lanes_turn_last.bend as Tl
import ./lanes_turn_fails.bend as Tf
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_fail_writes.bend as Fw
import ./lanes_quits_wide.bend as Wi
import ./lanes_trap_law.bend as Tra
import ./lanes_inside_six_slice.bend as Si

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Fresh(js: Vs(), +ks: Vs()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.not(Bt.Numbers.has(ks, j)) && Fresh(rest, ks)

def same(+vs: Vs(), +ws: Vs(), +ks: Vs(), +i: U32, r: Le.Room(vs), no: {Bt.Numbers.has(ks, i) == False{} : Bool}, h: J.Sets(vs, ws, ks)) -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  (+us, (+e, (a, b))) = h
  %Equal.sym(Vs(), ws, Le.Puts(us, vs), e) : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Mu()}
  Le.but(us, ks, vs, r, a, b)(i)(no)

def stay(js: Vs(), +vs: Vs(), +ws: Vs(), +ks: Vs(), +r: Le.Room(vs), +ok: Le.Yes(Fresh(js, ks)), +h: J.Sets(vs, ws, ks)) -> Fw.Stay(js, vs, ws):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (same(vs, ws, ks, j, r, K.not.t(Bt.Numbers.has(ks, j), K.and.l(Bool.not(Bt.Numbers.has(ks, j)), Fresh(rest, ks), ok)), h), stay(rest, vs, ws, ks, r, K.and.r(Bool.not(Bt.Numbers.has(ks, j)), Fresh(rest, ks), ok), h))

# the variables js stay in the turn
def stays(+js: Vs(), +vs: Vs(), +xs: Vs(), +ws: Vs(), +r: Le.Room(vs), +r1: Le.Room(xs), +o1: Le.Yes(Fresh(js, Pt.Head.vars())), +o2: {Bt.Numbers.has(js, Ma.Run()) == False{} : Bool}, +o3: Le.Yes(Fresh(js, [Ma.Pc(), Ma.Left(), Ma.Run()])), +s1: J.Sets(vs, xs, Pt.Head.vars()), +s2: J.Sets(Si.Off(xs), ws, [Ma.Pc(), Ma.Left(), Ma.Run()])) -> Fw.Stay(js, vs, ws):
  Fw.stay.then(js, vs, Si.Off(xs), ws, Fw.stay.set(js, Ma.Run(), 0, vs, xs, o2, stay(js, vs, xs, Pt.Head.vars(), r, o1, s1)), stay(js, Si.Off(xs), ws, [Ma.Pc(), Ma.Left(), Ma.Run()], Le.room.puts([Le.Known{Ma.Run(), 0}], xs, r1), o3, s2))

def one(+j: U32, +vs: Vs(), +ws: Vs(), h: Fw.Stay([j], vs, ws)) -> {Me.At(U32, ws, j, 0) == Me.At(U32, vs, j, 0) : Mu()}:
  (a, _) = h
  a

# what the pass from x did
def Ends(+n: U32, +x: Me.St) -> Data:
  Hp.Ex(Me.St, y => Gc.And({L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(L.Stopped(n, y), Tra.Fell(Nil{}, x, y))))

def ends(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +start: U32, +xs: Vs(), +cs: Mm.Buffers, +r: Le.Room(vs), +r1: Le.Room(xs), +b: Sc.Based(vs, start), +st: S.Vars.has(vs, G.Stage(), 0), +rd: {Me.Read(bs, 0, start) == Some{0} : Mu()}, h: Si.Stopped(n, vs, bs, start, xs, cs)) -> Ends(n, Me.St{vs, bs}):
  (+ws, h1) = h
  (+run, h2) = h1
  (h3, h4) = h2
  (+w, +hr) = h3
  (+s1, +s2) = h4
  +fc = T.D(vs, G.Fc())
  +hf = {T.held(vs, G.Fc(), r, {==}) : S.Vars.has(vs, G.Fc(), fc)}
  +sp = {K.some.inj(U32, start, Tra.Spot(vs), Equal.trans(Mu(), Some{start}, Me.At(U32, vs, G.Base(), 0), Some{Tra.Spot(vs)}, Equal.sym(Mu(), Me.At(U32, vs, G.Base(), 0), Some{start}, b), T.held(vs, G.Base(), r, {==}))) : {start == Tra.Spot(vs) : U32}}
  +x = {Me.St{vs, bs} : Me.St}
  +y = {Me.St{ws, cs} : Me.St}
  (y, (Equal.trans(Maybe<&2, Me.St>, L.Run(Pa.Pass(), n, x), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, bs), Some{y}, Tf.turn(n, vs, bs, st), run), (hr,
    (bs, ((%sp : Gc.And({Me.Read(bs, 0, _) == Some{0} : Mu()}, {Me.Write(bs, 0, _, 6) == Some{cs} : Maybe<&2, Mm.Buffers>}); (rd, w)),
      ((stays(Wi.Kept(), vs, xs, ws, r, r1, {==}, {==}, {==}, s1, s2), (fc, (fc, (hf, (Equal.trans(Mu(), Me.At(U32, ws, G.Fc(), 0), Me.At(U32, vs, G.Fc(), 0), Some{fc}, one(G.Fc(), vs, ws, stays([G.Fc()], vs, xs, ws, r, r1, {==}, {==}, {==}, s1, s2)), hf), K.le.refl(U32.to_nat(fc))))))),
        (Pl.from.none(Wi.Words(Tra.Spot(vs), T.D(vs, G.Rel()), Nil{}), bs), Inl{{==}})))))))

def ends.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +start: U32, +xs: Vs(), +r: Le.Room(vs), +r1: Le.Room(xs), +b: Sc.Based(vs, start), +st: S.Vars.has(vs, G.Stage(), 0), h: Si.Passes(n, vs, bs, start, xs)) -> Ends(n, Me.St{vs, bs}):
  (+rd, h1) = h
  (+cs, h2) = h1
  ends(n, vs, bs, start, xs, cs, r, r1, b, st, rd, h2)

def based(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, se: V.Sees(vs, v, bs, start, size)) -> Sc.Based(vs, start):
  (_, s1) = se
  (b, _) = s1
  b

# LEMMA
def fell(+n: U32, +k: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +l: Tl.Long(Me.St{vs, bs}), +se: V.Sees(vs, v, bs, start, size), +st: S.Vars.has(vs, G.Stage(), 0), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +tr: Si.Trap(k, xs, v), +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}) -> Ends(n, Me.St{vs, bs}):
  ends.of(n, vs, bs, start, xs, T.room(vs, l), T.room.run(Ks.Turn.head(), vs, v, xs, v, h, l), based(vs, v, bs, start, size, se), st, Si.pass(n, k, vs, v, bs, start, size, xs, l, se, h, tr, z))
