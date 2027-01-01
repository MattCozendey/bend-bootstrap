# A turn with the cells from the variables of the model
# =====================================================
#
# For ./lanes_follow_bulk.bend. The lane made a turn with the cells from its variables. The model takes Mk.Owns for the own ones, and its list may have another length. LEMMA same: from there the turn ends with the same buffers and the same registers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lane_mark_same.bend as Lm
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk.bend as Lb
import ./lanes_scans.bend as Sc
import ./lanes_follow_owns.bend as Fo

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Cat(+xs: Vs(), +ys: Vs()) -> Vs():
  List.append(&2, U32, xs, ys)

def Z() -> Vs():
  Mk.Zeros(60n)

def Len(+xs: Vs()) -> Nat:
  List.length(&2, U32, xs)

def Runs(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}

def assoc(xs: Vs(), +ys: Vs(), +zs: Vs()) -> {Cat(Cat(xs, ys), zs) == Cat(xs, Cat(ys, zs)) : Vs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Vs(), Vs(), l => Con{x, l}, Cat(Cat(rest, ys), zs), Cat(rest, Cat(ys, zs)), assoc(rest, ys, zs))

def split(+vs: Vs(), +xs: Vs(), +zs: Vs(), +f: Gt.Full(vs)) -> {Ts.Only(Cat(Cat(vs, xs), zs), Lm.Kept()) == Cat(Ts.Only(vs, Ts.Kept()), Ts.Only(Cat(xs, zs), Lm.Own())) : Vs()}:
  %Equal.sym(Vs(), Cat(Cat(vs, xs), zs), Cat(vs, Cat(xs, zs)), assoc(vs, xs, zs)) : {Ts.Only(_, Lm.Kept()) == Cat(Ts.Only(vs, Ts.Kept()), Ts.Only(Cat(xs, zs), Lm.Own())) : Vs()}
  Lb.only.app(vs, Ts.Kept(), Cat(xs, zs), Lm.Own(), Lb.len.kept(vs, f))

# both lists with zeros behind them
def One(+vs: Vs(), +xs: Vs()) -> Vs():
  Cat(Cat(vs, xs), Z())

def Two(+rel: U32, +us: Vs(), +xs: Vs()) -> Vs():
  Cat(Cat(us, Fo.Owns(rel)), Mk.Zeros(Len(xs)))

def agree(+rel: U32, +vs: Vs(), +us: Vs(), +xs: Vs(), +fv: Gt.Full(vs), +fu: Gt.Full(us), +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vs()}, +o: Fo.Has(rel, xs)) -> {Ts.Only(One(vs, xs), Lm.Kept()) == Ts.Only(Two(rel, us, xs), Lm.Kept()) : Vs()}:
  +a = {Ts.Only(Cat(xs, Z()), Lm.Own()) : Vs()}
  +b = {Ts.Only(Cat(Fo.Owns(rel), Mk.Zeros(Len(xs))), Lm.Own()) : Vs()}
  K.trans4(Vs(), Ts.Only(One(vs, xs), Lm.Kept()), Cat(Ts.Only(vs, Ts.Kept()), a), Cat(Ts.Only(us, Ts.Kept()), a), Cat(Ts.Only(us, Ts.Kept()), b), Ts.Only(Two(rel, us, xs), Lm.Kept()),
    split(vs, xs, Z(), fv), Equal.cong(Vs(), Vs(), l => Cat(l, a), Ts.Only(vs, Ts.Kept()), Ts.Only(us, Ts.Kept()), q), Equal.cong(Vs(), Vs(), l => Cat(Ts.Only(us, Ts.Kept()), l), a, b, Fo.owns(rel, xs, o)),
    Equal.sym(Vs(), Ts.Only(Two(rel, us, xs), Lm.Kept()), Cat(Ts.Only(us, Ts.Kept()), b), split(us, Fo.Owns(rel), Mk.Zeros(Len(xs)), fu)))

def fits(+vs: Vs(), +xs: Vs(), +zs: Vs(), +f: Gt.Full(vs)) -> La.Fits(Cat(Cat(vs, xs), zs)):
  (Gt.Shape(Cat(xs, zs)), (%Equal.sym(Vs(), Cat(Cat(vs, xs), zs), Cat(vs, Cat(xs, zs)), assoc(vs, xs, zs)) : {Gt.Shape(_) == Cat(Gt.First(), Gt.Shape(Cat(xs, zs))) : Vs()};
    (%f : {Gt.Shape(Cat(vs, Cat(xs, zs))) == Cat(_, Gt.Shape(Cat(xs, zs))) : Vs()}; Lb.shape.app(vs, Cat(xs, zs)))))

# The registers
# -------------

def has.up(+ws: Vs(), +ys: Vs(), +m: Vs(), +i: U32, +x: U32, h: S.Vars.has(ws, i, x)) -> S.Vars.has(Cat(Cat(ws, ys), m), i, x):
  Gt.at.app(Cat(ws, ys), m, i, 0, x, Gt.at.app(ws, ys, i, 0, x, h))

def at.kept(+vs: Vs(), +us: Vs(), +i: U32, +x: U32, +q: {Ts.Only(vs, Lm.Kept()) == Ts.Only(us, Lm.Kept()) : Vs()}, +h: Ts.Yes(Ts.Mask.has(Lm.Kept(), i, 0)), a: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  K.trans3(Mu(), Me.At(U32, us, i, 0), Me.At(U32, Ts.Only(us, Lm.Kept()), i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, Ts.Only(us, Lm.Kept()), i, 0), Me.At(U32, us, i, 0), Ts.at(us, Lm.Kept(), i, 0, h)),
    (%q : {Me.At(U32, _, i, 0) == Me.At(U32, vs, i, 0) : Mu()}; Ts.at(vs, Lm.Kept(), i, 0, h)), a)

def reg(+ws: Vs(), +ys: Vs(), +m: Vs(), +w2: Vs(), +m2: Vs(), +i: U32, +x: U32, +q: {Ts.Only(Cat(Cat(ws, ys), m), Lm.Kept()) == Ts.Only(Cat(w2, m2), Lm.Kept()) : Vs()}, +h: Ts.Yes(Ts.Mask.has(Lm.Kept(), i, 0)), +sz: Lb.Sized(w2), +z: Ts.Yes(Gt.Has(Lb.All(), i, 0)), a: S.Vars.has(ws, i, x)) -> S.Vars.has(w2, i, x):
  Lb.front.at.of(w2, m2, i, x, at.kept(Cat(Cat(ws, ys), m), Cat(w2, m2), i, x, q, h, has.up(ws, ys, m, i, x, a)), Ts.some(w2, i, 0, (%Equal.sym(Vs(), Gt.Shape(w2), Lb.All(), sz) : Ts.Yes(Gt.Has(_, i, 0)); z)))

def cpu(d: S.Cpu, +ws: Vs(), +ys: Vs(), +m: Vs(), +w2: Vs(), +m2: Vs(), +q: {Ts.Only(Cat(Cat(ws, ys), m), Lm.Kept()) == Ts.Only(Cat(w2, m2), Lm.Kept()) : Vs()}, +sz: Lb.Sized(w2), c: S.Vars.cpu(ws, d)) -> S.Vars.cpu(w2, d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (reg(ws, ys, m, w2, m2, Ma.Pc(), pc, q, {==}, sz, {==}, a), (reg(ws, ys, m, w2, m2, Ma.Fp(), fp, q, {==}, sz, {==}, b), (reg(ws, ys, m, w2, m2, Ma.Alt(), alt, q, {==}, sz, {==}, e), (reg(ws, ys, m, w2, m2, Ma.Sp(), sp, q, {==}, sz, {==}, f), reg(ws, ys, m, w2, m2, Ma.Acc(), acc, q, {==}, sz, {==}, g)))))

# The turn
# --------

def Ends(+u: Mm.Buffers, +y: Mm.Buffers, +w2: Vs(), +d1: S.Cpu) -> Data:
  K.P2({y == u : Mm.Buffers}, S.Vars.cpu(w2, d1))

def St.vs(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def St.bs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, m}:
      m

def ends(+rel: U32, +us: Vs(), +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +ys: Vs(), +m: Vs(), +u: Mm.Buffers, +w2: Vs(), +m2: Vs(), +y: Mm.Buffers, +d1: S.Cpu, +sz: Lb.Sized(w2), +c: S.Vars.cpu(ws, d1), +r: Runs(Two(rel, us, xs), v, Cat(w2, m2), y), h: La.Same(Lm.Kept(), R.Run(G.Group.turn(), 0, 0, Two(rel, us, xs), v), Me.St{Cat(Cat(ws, ys), m), u})) -> Ends(u, y, w2, d1):
  match h:
    case Tuple{+zs, Tuple{+g, Tuple{+q, _}}}:
      +e = {K.some.inj(Me.St, Me.St{zs, u}, Me.St{Cat(w2, m2), y}, Equal.trans(R.End(), Some{Me.St{zs, u}}, R.Run(G.Group.turn(), 0, 0, Two(rel, us, xs), v), Some{Me.St{Cat(w2, m2), y}}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, Two(rel, us, xs), v), Some{Me.St{zs, u}}, g), r)) : {Me.St{zs, u} == Me.St{Cat(w2, m2), y} : Me.St}}
      (Equal.sym(Mm.Buffers, u, y, Equal.cong(Me.St, Mm.Buffers, s => St.bs(s), Me.St{zs, u}, Me.St{Cat(w2, m2), y}, e)),
        cpu(d1, ws, ys, m, w2, m2, (%Equal.cong(Me.St, Vs(), s => St.vs(s), Me.St{zs, u}, Me.St{Cat(w2, m2), y}, e) : {Ts.Only(Cat(Cat(ws, ys), m), Lm.Kept()) == Ts.Only(_, Lm.Kept()) : Vs()}; q), sz, c))

def goes(+rel: U32, +xs: Vs(), o: Fo.Has(rel, xs)) -> N.More.has(xs, G.Goes(), 0):
  (_, o1) = o
  (_, o2) = o1
  (a, _) = o2
  a

def again(+rel: U32, +xs: Vs(), o: Fo.Has(rel, xs)) -> N.More.has(xs, G.Again(), 0):
  (_, o1) = o
  (_, o2) = o1
  (_, a) = o2
  a

def same.at(+k: U32, +pc: U32, +rel: U32, +vs: Vs(), +us: Vs(), +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +ys: Vs(), +u: Mm.Buffers, +w2: Vs(), +y: Mm.Buffers, +d1: S.Cpu, +fv: Gt.Full(vs), +fu: Gt.Full(us), +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vs()}, +hp: S.Vars.has(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +t: Lm.Two(k), +ck: {Me.Read(v, 3, U32.add(pc, 1)) == Some{k} : Mu()},
  +o: Fo.Has(rel, xs), +cw: S.Vars.cpu(ws, d1), +run: Runs(Cat(us, Fo.Owns(rel)), v, w2, y), ra: Sc.Any(Cat(ws, ys), u, R.Run(G.Group.turn(), 0, 0, One(vs, xs), v)), rb: Sc.Any(w2, y, R.Run(G.Group.turn(), 0, 0, Two(rel, us, xs), v))) -> Ends(u, y, w2, d1):
  (+m, +ea) = ra
  (+m2, +eb) = rb
  +o5 = {goes(rel, xs, o) : N.More.has(xs, G.Goes(), 0)}
  +o6 = {again(rel, xs, o) : N.More.has(xs, G.Again(), 0)}
  ends(rel, us, xs, v, ws, ys, m, u, w2, m2, y, d1, Lb.sized.run(Cat(us, Fo.Owns(rel)), v, w2, y, Lb.sized.app(us, Fo.Owns(rel), fu, {==}), run), cw, eb,
    Lm.turn(k, One(vs, xs), Two(rel, us, xs), v, Me.St{Cat(Cat(ws, ys), m), u}, pc, agree(rel, vs, us, xs, fv, fu, q, o), fits(vs, xs, Z(), fv), fits(us, Fo.Owns(rel), Mk.Zeros(Len(xs)), fu), has.up(vs, xs, Z(), Ma.Pc(), pc, hp), c, t, ck,
      Gt.at.app(Cat(vs, xs), Z(), G.Goes(), 0, 0, Gt.own(vs, xs, G.Goes(), 0, fv, {==}, o5)), Gt.at.app(Cat(vs, xs), Z(), G.Again(), 0, 0, Gt.own(vs, xs, G.Again(), 0, fv, {==}, o6)), ea))

# LEMMA
def same(+k: U32, +pc: U32, +two: Nat, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +w2: Vs(), +y: Mm.Buffers, +d1: S.Cpu, +fv: Gt.Full(vs), +fu: Gt.Full(us), +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vs()}, +hp: S.Vars.has(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +t: Lm.Two(k), +ck: {Me.Read(v, 3, U32.add(pc, 1)) == Some{k} : Mu()},
  +cw: S.Vars.cpu(ws, d1), +run: Runs(Cat(us, Mk.Owns(two)), v, w2, y), b: N.Bulk(two, vs, v, ws, u)) -> Ends(u, y, w2, d1):
  (+xs, b1) = b
  (+ys, b2) = b1
  (_, b3) = b2
  (+o, b4) = b3
  (_, +r) = b4
  +rel = {Gr.U(Sl.Slice.links(two)) : U32}
  same.at(k, pc, rel, vs, us, xs, v, ws, ys, u, w2, y, d1, fv, fu, q, hp, c, t, ck, o, cw, run, Sc.any(G.Group.turn(), 0, 0, Cat(vs, xs), Z(), v, Cat(ws, ys), u, r), Sc.any(G.Group.turn(), 0, 0, Cat(us, Fo.Owns(rel)), Mk.Zeros(Len(xs)), v, w2, y, run))
