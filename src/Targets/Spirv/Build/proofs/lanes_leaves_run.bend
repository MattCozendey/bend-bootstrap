# The call beside of a lane that leaves, as one run
# =================================================
#
# ./lanes_leaves_beside.bend takes Beside to Leave, ./lanes_leaves_fit.bend says that Leave has what it reads, and ./lanes_leaves_code.bend runs it. LEMMA run: these three as one run of Beside. LEMMA stays: a variable that neither the
# marks nor Show sets is behind Leave as before it. LEMMA at.end: what Leave sets last. LEMMA quiet: no late result is looked at, since the turn is taken.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/late.bend as Lt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice_zero.bend as Z
import ../../Machine/proofs/sure.bend as Su
import ./lanes_beside_last.bend as La
import ./lanes_beside_none.bend as Bn
import ./lanes_jumps.bend as J
import ./lanes_leave.bend as Lv
import ./lanes_leaves_beside.bend as Lb
import ./lanes_leaves_code.bend as Co
import ./lanes_leaves_fit.bend as Fi
import ./lanes_leaves_puts.bend as Up
import ./lanes_leaves_show.bend as Lw
import ./lanes_leaves_words.bend as Wo
import ./lanes_places.bend as Pc
import ./lanes_state.bend as S

def Vals() -> Data:
  List<&2, U32>

def Ones() -> Data:
  List<&2, Lv.One>

def End() -> Data:
  Maybe<&2, Me.St>

# No late result
# --------------

def back(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, h)

def low(b: Bool, +p: U32, +e: {U32.is_ne(U32.and(p, 1), 0) == b : Bool}) -> {U32.is_lt(1, U32.and(p, 1)) == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, U32.and(p, 1), 1, Lt.one(p, e)) : {U32.is_lt(1, _) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(U32, U32.and(p, 1), 0, U.u32.eq(U32.and(p, 1), 0, back(U32.is_eq(U32.and(p, 1), 0), e))) : {U32.is_lt(1, _) == False{} : Bool}
      {==}

# LEMMA: the turn is taken, so the lane does not look for a late result
def quiet(+g: U32, +p: U32) -> {J.Jump.lates(g, 1, 0, p) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(1, U32.and(p, 1)), False{}, low(U32.is_ne(U32.and(p, 1), 0), p, {==})) : {U32.is_ne(U32.and(g, J.Bit(_)), 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(g, 0), 0, Hf.u32.and.zero(g)) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

# The variables behind Leave
# --------------------------

# what the end of Leave sets
def Last.vars() -> Vals():
  [Ma.Run(), G.Taken(), Ma.Many.var(), Ma.Next(), G.Join()]

# k: not a variable that Leave sets
def Free(+k: U32) -> Data:
  Gc.And(Gc.And(Co.Named(k), {U32.is_eq(G.Base(), k) == False{} : Bool}), Gc.And(Su.Yes(Su.Calm(G.Show(), Lw.E0(), Su.Free{}, [k])), {Bt.Numbers.has(Last.vars(), k) == False{} : Bool}))

def vars.of(+zs: Vals(), e: End()) -> Vals():
  match e:
    case None{}:
      zs
    case Some{x}:
      Z.St.vars(x)

# behind Show, from the run that is there
def shown(+zs: Vals(), +ds: Mm.Buffers, +ps: Vals(), +cs: Mm.Buffers, +two: Nat, +k: U32, +x: U32, +h: S.Vars.has(ps, k, x), +es: {Me.Code.run(G.Show(), 0, 0, 0, ps, cs) == Some{Me.St{zs, ds}} : End()}, r: Su.Runs(G.Show(), 0, Lw.E0(), 0n, two, Su.Free{}, [k], ps, cs)) -> S.Vars.has(zs, k, x):
  (+ws, (+us, (+er, (_, ((+sm, _), _))))) = r
  +e = {Equal.cong(End(), Vals(), o => vars.of(zs, o), Some{Me.St{ws, us}}, Some{Me.St{zs, ds}}, Equal.trans(End(), Some{Me.St{ws, us}}, Me.Code.run(G.Show(), 0, 0, 0, ps, cs), Some{Me.St{zs, ds}}, Equal.sym(End(), Me.Code.run(G.Show(), 0, 0, 0, ps, cs), Some{Me.St{ws, us}}, er), es)) : {ws == zs : Vals()}}
  %e : S.Vars.has(_, k, x)
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, ps, k, 0), Some{x}, sm, h)

def room.of(+two: Nat, +zs: Vals(), +ds: Mm.Buffers, h: Lw.Here(two, zs, ds)) -> Le.Room(zs):
  match h:
    case Tuple{Tuple{_, r}, _}:
      r

# from the variables with the base 0 to the variables
def unzero(+xs: Vals(), +ws: Vals(), +k: U32, +x: U32, +n: {U32.is_eq(G.Base(), k) == False{} : Bool}, +e: {ws == Z.Z(xs) : Vals()}, h: S.Vars.has(ws, k, x)) -> S.Vars.has(xs, k, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, xs, k, 0), Me.At(U32, Z.Z(xs), k, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, Z.Z(xs), k, 0), Me.At(U32, xs, k, 0), Le.with.other(xs, G.Base(), k, 0, 0, n)), (%e : S.Vars.has(_, k, x); h))

# what Co.Done says of the variables
def Seen(+vs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Ones(), +pc: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +xs: Vals()) -> Data:
  Gc.And({Lw.Fin(pc, zs) == Z.Z(xs) : Vals()}, Gc.And({Me.Code.run(G.Show(), 0, 0, 0, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs) == Some{Me.St{zs, ds}} : End()}, Gc.And(Lw.Here(two, Up.Vars(Z.Z(vs), two, id, a, ba, ws), cs), Lw.Here(two, zs, ds))))

def seen(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +id: Nat, +a: Nat, +ba: Nat, +x: U32, +gl: U32, +gh: U32, +ph: U32, +fl: U32, +fh: U32, +e: U32, +ws: Ones(), +pc: U32, +a0: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +xs: Vals(), d: Co.Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs)) -> Seen(vs, two, id, a, ba, ws, pc, cs, zs, ds, xs) & Co.Done(vs, v, two, b, id, a, ba, x, gl, gh, ph, fl, fh, e, ws, pc, a0, cs, zs, ds, xs):
  match d:
    case Tuple{+r, Tuple{Tuple{+ez, +z}, Tuple{+es, Tuple{Tuple{+h1, +h2}, more}}}}:
      ((ez, (es, (h1, h2))), (r, ((ez, z), (es, ((h1, h2), more)))))

# LEMMA
def stays(+vs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Ones(), +pc: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +xs: Vals(), +k: U32, +y: U32, f: Free(k), +h: S.Vars.has(vs, k, y), d: Seen(vs, two, id, a, ba, ws, pc, cs, zs, ds, xs)) -> S.Vars.has(xs, k, y):
  ((+nm, +nb), (+ca, +nl)) = f
  (+ez, (+es, (+h1, +h2))) = d
  +ps = {Up.Vars(Z.Z(vs), two, id, a, ba, ws) : Vals()}
  +hp = {Co.vars.keep(Z.Z(vs), two, id, a, ba, ws, k, y, nm, Co.zero.keep(vs, k, y, nb, h)) : S.Vars.has(ps, k, y)}
  +hz = {shown(zs, ds, ps, cs, two, k, y, hp, es, Su.calm(G.Show(), 0, Lw.E0(), 0n, two, Su.Free{}, [k], ps, cs, h1, Unit{}, ca)) : S.Vars.has(zs, k, y)}
  unzero(xs, Lw.Fin(pc, zs), k, y, nb, ez, Equal.trans(Maybe<&2, U32>, Me.At(U32, Lw.Fin(pc, zs), k, 0), Me.At(U32, zs, k, 0), Some{y}, Le.but(Lw.Fins(pc), Last.vars(), zs, room.of(two, zs, ds, h2), {==}, {==})(k)(nl), hz))

def Ends(+xs: Vals(), +pc: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(xs, Ma.Run(), 0), S.Vars.has(xs, G.Taken(), 1)), Gc.And(S.Vars.has(xs, Ma.Many.var(), 0), Gc.And(S.Vars.has(xs, Ma.Next(), pc), S.Vars.has(xs, G.Join(), 1))))

# LEMMA
def at.end(+vs: Vals(), +two: Nat, +id: Nat, +a: Nat, +ba: Nat, +ws: Ones(), +pc: U32, +cs: Mm.Buffers, +zs: Vals(), +ds: Mm.Buffers, +xs: Vals(), d: Seen(vs, two, id, a, ba, ws, pc, cs, zs, ds, xs)) -> Ends(xs, pc):
  (+ez, (_, (_, +h2))) = d
  +r = {room.of(two, zs, ds, h2) : Le.Room(zs)}
  +us = {Lw.Fins(pc) : Le.Sets()}
  +fs = {Lw.Fin(pc, zs) : Vals()}
  ((unzero(xs, fs, Ma.Run(), 0, {==}, ez, Le.knows(us, zs, Ma.Run(), 0, r, {==}, {==})), unzero(xs, fs, G.Taken(), 1, {==}, ez, Le.knows(us, zs, G.Taken(), 1, r, {==}, {==}))),
    (unzero(xs, fs, Ma.Many.var(), 0, {==}, ez, Le.knows(us, zs, Ma.Many.var(), 0, r, {==}, {==})), (unzero(xs, fs, Ma.Next(), pc, {==}, ez, Le.knows(us, zs, Ma.Next(), pc, r, {==}, {==})), unzero(xs, fs, G.Join(), 1, {==}, ez, Le.knows(us, zs, G.Join(), 1, r, {==}, {==})))))

# The run
# -------

# zs: where Leave starts; the rest as Co.Done
def Ran(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32) -> Type:
  Sigma<Vals(), zs => Sigma<U32, ph => Sigma<U32, fl => Sigma<U32, fh => Sigma<Ones(), ws => Sigma<Mm.Buffers, cs => Sigma<Vals(), ts => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs =>
    J.Runs(G.Beside(), vs, v, xs, Lw.Left(two, ds)) & J.Sets(vs, zs, Bn.Begin.vars()) & Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, ws, pc, a0, cs, ts, ds, xs) & Gc.And(Wo.Like(Pc.Ones(own, as), ws), {List.length(&2, Lv.One, ws) == J.Offered(own, as) : Nat})>>>>>>>>>

def joined(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +zs: Vals(), +ph: U32, +fl: U32, +fh: U32, +ws: Ones(), +eq: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Leave(), 0, 0, 0, zs, v) : End()}, +js: J.Sets(vs, zs, Bn.Begin.vars()), +li: Gc.And(Wo.Like(Pc.Ones(own, as), ws), {List.length(&2, Lv.One, ws) == J.Offered(own, as) : Nat}),
  c: Sigma<Mm.Buffers, cs => Sigma<Vals(), ts => Sigma<Mm.Buffers, ds => Sigma<Vals(), xs => Co.Done(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, ws, pc, a0, cs, ts, ds, xs)>>>>) -> Ran(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  (+cs, (+ts, (+ds, (+xs, (+run, more))))) = c
  (zs, (ph, (fl, (fh, (ws, (cs, (ts, (ds, (xs, (Equal.trans(End(), Me.Code.run(G.Beside(), 0, 0, 0, vs, v), Me.Code.run(G.Leave(), 0, 0, 0, zs, v), Some{Me.St{xs, Lw.Left(two, ds)}}, eq, run), (js, ((run, more), li))))))))))))

def fitted(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +zs: Vals(), +eq: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Leave(), 0, 0, 0, zs, v) : End()}, +js: J.Sets(vs, zs, Bn.Begin.vars()), +p: S.Vars.has(zs, Ma.Pc(), pc), +q: Z.Has(zs, a0), h: Fi.Fits(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e)) -> Ran(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  (+ph, (+fl, (+fh, (+ws, (+ft, +li))))) = h
  joined(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0, zs, ph, fl, fh, ws, eq, js, li, Co.code(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, ws, pc, a0, ft, p, q))

# LEMMA. fits: for the variables where Leave starts (Fi.fit)
def run(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +j: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +pc: U32, +a0: U32, +r: Le.Room(vs), +p: S.Vars.has(vs, Ma.Pc(), pc), +q: Z.Has(vs, a0), c: Lb.Comes(vs, v, g, gh, j),
  fits: @+zs: Vals() -> J.Sets(vs, zs, Bn.Begin.vars()) -> S.Vars.has(zs, G.GL(), g) -> S.Vars.has(zs, G.GH(), gh) -> Fi.Fits(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e)) -> Ran(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0):
  (+zs, (+eq, (+js, (+hg, (+hh, _))))) = c
  fitted(own, as, id, vs, v, two, b, g, gh, hp, b0, l, e, pc, a0, zs, eq, js, Bn.stays(vs, zs, Ma.Pc(), pc, r, {==}, js, p), Bn.stays(vs, zs, G.Base(), a0, r, {==}, js, q), fits(zs)(js)(hg)(hh))

# the variables that the turn still needs are free in Leave
def free.code() -> Gc.And(Free(Ma.Code()), Gc.And(Free(Ma.Left()), Gc.And(Free(G.Fail()), Gc.And(Free(G.Goes()), Gc.And(Free(G.Late.var()), Free(G.Again())))))):
  (((({==}, {==}), {==}), ({==}, {==})), (((({==}, {==}), {==}), ({==}, {==})), (((({==}, {==}), {==}), ({==}, {==})), (((({==}, {==}), {==}), ({==}, {==})), (((({==}, {==}), {==}), ({==}, {==})), ((({==}, {==}), {==}), ({==}, {==})))))))
