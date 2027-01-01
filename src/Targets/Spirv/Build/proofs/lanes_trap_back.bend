# The status goes back to 0
# =========================
#
# Save.code of ./lanes_lane.bend starts with Wrong of ../../Machine/group.bend. The lane works for an offer and the status is 6: then Fail gets 1 and the status 0, and the rest of the save is that of a lane that has Fail and the status 0 (LEMMA same).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/top_again.bend as Ta
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_trap_law.bend as Law
import ./lanes_trap_save.bend as Tv

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

# The word is written again
# -------------------------

def has.with(d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n)) -> {Me.Has(Mm.Buffer.with_word(d, i, x), j) == Me.Has(d, j) : Bool}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def Again(+j: U32, +ds: Mm.Buffers, +d6: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, d2 => Gc.And(Tv.Zero(j, ds, d2), {Me.Write(d6, 0, j, 0) == Some{d2} : Ms()}))

def again.at(+j: U32, +ds: Mm.Buffers, +d6: Mm.Buffers, +r: {Me.Read(ds, 0, j) == Some{0} : Mu()}, c: W.Changed(ds, 0, j, 6, d6)) -> Again(j, ds, d6):
  match c:
    case Tuple{+d, Tuple{+a, Tuple{+h, +e}}}:
      +k = {Mm.Buffer.with_word(d, j, Me.Word.of(6)) : Mm.Buffer}
      +z = {Mm.Buffer.with_word(d, j, Me.Word.of(0)) : Mm.Buffer}
      +m = {Mm.Buffers.with(ds, 0, k) : Mm.Buffers}
      +d2 = {Mm.Buffers.with(ds, 0, z) : Mm.Buffers}
      +q = {Sc.write.done(m, 0, j, 0, k, W.with.same(ds, 0, k), Equal.trans(Bool, Me.Has(k, j), Me.Has(d, j), True{}, has.with(d, j, j, Me.Word.of(6)), h)) : {Me.Write(m, 0, j, 0) == Some{Mm.Buffers.with(m, 0, Mm.Buffer.with_word(k, j, Me.Word.of(0)))} : Ms()}}
      (d2, ((r, Sc.write.done(ds, 0, j, 0, d, a, h)), (%e : {Me.Write(_, 0, j, 0) == Some{d2} : Ms()};
        (%Ta.word.twice(d, j, Me.Word.of(6), Me.Word.of(0)) : {Me.Write(m, 0, j, 0) == Some{Mm.Buffers.with(ds, 0, _)} : Ms()};
          (%Tw.with.twice(ds, 0, k, Mm.Buffer.with_word(k, j, Me.Word.of(0))) : {Me.Write(m, 0, j, 0) == Some{_} : Ms()}; q)))))

def again(+j: U32, +ds: Mm.Buffers, +d6: Mm.Buffers, h: Law.Six(j, ds, d6)) -> Again(j, ds, d6):
  match h:
    case Tuple{+r, +w}:
      again.at(j, ds, d6, r, W.changed(ds, 0, j, 6, d6, w))

# The steps of a code
# -------------------

def Is(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32) -> Data:
  {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()}

def Run(c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mst():
  Me.Code.run(c, n, 0, 0, vs, bs)

def Then(r: Mst(), +d: Sh.Code, +n: U32) -> Mst():
  Me.St.then(r, ws => ds => Run(d, n, ws, ds))

def pick(q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +h: Is(t, n, vs, bs, x), +e: {U32.is_ne(x, 0) == q : Bool}) -> {Run(Sh.Code.if{t, a, b, d}, n, vs, bs) == Then(Bool.pick(Mst(), q, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) : Mst()}:
  %Equal.sym(Mu(), Me.Exp.eval(t, n, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, y => Then(Bool.pick(Mst(), U32.is_ne(y, 0), Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n)) == Then(Bool.pick(Mst(), q, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) : Mst()}
  %Equal.sym(Bool, U32.is_ne(x, 0), q, e) : {Then(Bool.pick(Mst(), _, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) == Then(Bool.pick(Mst(), q, Run(a, n, vs, bs), Run(b, n, vs, bs)), d, n) : Mst()}
  {==}

def put(+at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +x: U32, +m: Mm.Buffers, +g: Is(at, n, vs, bs, j), +h: Is(e, n, vs, bs, x), +w: {Me.Write(bs, 0, j, x) == Some{m} : Ms()}) -> {Run(Sh.Code.put{0, at, e, d}, n, vs, bs) == Run(d, n, vs, m) : Mst()}:
  %Equal.sym(Mu(), Me.Exp.eval(at, n, vs, bs), Some{j}, g) : {Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, x), cs => Run(d, n, vs, cs)))) == Run(d, n, vs, m) : Mst()}
  %Equal.sym(Mu(), Me.Exp.eval(e, n, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, 0, j, x), cs => Run(d, n, vs, cs))) == Run(d, n, vs, m) : Mst()}
  %Equal.sym(Ms(), Me.Write(bs, 0, j, x), Some{m}, w) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => Run(d, n, vs, cs)) == Run(d, n, vs, m) : Mst()}
  {==}

# Wrong
# -----

def Test() -> Sh.Exp:
  Sc.Exp.slice(Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6))))

def Spot() -> Sh.Exp:
  G.Group.index(0, G.K(0))

def Away() -> Sh.Code:
  G.Group.slice(Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End())))

def wrong.is() -> {G.Group.slice(G.Wrong()) == Sh.Code.if{Test(), Away(), Ma.End(), Ma.End()} : Sh.Code}:
  {==}

def spot(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +hb: S.Vars.has(vs, G.Base(), j)) -> Is(Spot(), n, vs, bs, j):
  +e = {Sc.eval.op(Sh.Bin.add{}, G.V(G.Base()), G.K(0), n, vs, bs, j, 0, U32.add(j, 0), hb, {==}, {==}) : Is(Spot(), n, vs, bs, U32.add(j, 0))}
  %Gr.zero(j) : Is(Spot(), n, vs, bs, _)
  e

def test(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +me: U32, +as: U32, +x: U32, +z: U32, +hb: S.Vars.has(vs, G.Base(), j), +hm: S.Vars.has(vs, G.Me(), me), +ha: S.Vars.has(vs, G.Aside(), as), +r: {Me.Read(bs, 0, j) == Some{x} : Mu()}, +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +e: {Me.Bit(U32.is_eq(x, 6)) == z : U32}, +e1: {U32.and(1, z) == z : U32}) -> Is(Test(), n, vs, bs, z):
  Sc.eval.op(Sh.Bin.and{}, Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, Spot()}, G.K(6)), n, vs, bs, 1, z, z,
    Sc.eval.op(Sh.Bin.ne{}, G.Lent(), G.K(0), n, vs, bs, U32.or(me, as), 0, 1, Sc.eval.op(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), n, vs, bs, me, as, U32.or(me, as), hm, ha, {==}), {==}, Equal.cong(Bool, Mu(), q => Some{Me.Bit(q)}, U32.is_ne(U32.or(me, as), 0), True{}, nz)),
    Sc.eval.op(Sh.Bin.eq{}, Sh.Exp.at{0, Spot()}, G.K(6), n, vs, bs, x, 6, z, Sc.eval.at(0, Spot(), n, vs, bs, j, x, spot(n, vs, bs, j, hb), r), {==}, Equal.cong(U32, Mu(), q => Some{q}, Me.Bit(U32.is_eq(x, 6)), z, e)), Equal.cong(U32, Mu(), q => Some{q}, U32.and(1, z), z, e1))

def Vars(+vs: Vs()) -> Vs():
  Me.With(U32, vs, G.Fail(), 0, 1)

# the status is 6
def six(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +d2: Mm.Buffers, +j: U32, +me: U32, +as: U32, +hb: S.Vars.has(vs, G.Base(), j), +hm: S.Vars.has(vs, G.Me(), me), +ha: S.Vars.has(vs, G.Aside(), as), +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +r: {Me.Read(bs, 0, j) == Some{6} : Mu()}, +w: {Me.Write(bs, 0, j, 0) == Some{d2} : Ms()}) ->
    {Run(G.Group.slice(G.Wrong()), n, vs, bs) == Some{Me.St{Vars(vs), d2}} : Mst()}:
  Equal.trans(Mst(), Run(G.Group.slice(G.Wrong()), n, vs, bs), Then(Run(Away(), n, vs, bs), Ma.End(), n), Some{Me.St{Vars(vs), d2}}, pick(True{}, Test(), Away(), Ma.End(), Ma.End(), n, vs, bs, 1, test(n, vs, bs, j, me, as, 6, 1, hb, hm, ha, r, nz, {==}, {==}), {==}),
    Equal.cong(Mst(), Mst(), q => Then(q, Ma.End(), n), Run(Away(), n, vs, bs), Some{Me.St{Vars(vs), d2}}, put(Spot(), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()), n, vs, bs, j, 0, d2, spot(n, vs, bs, j, hb), {==}, w)))

# it is 0
def none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +j: U32, +me: U32, +as: U32, +hb: S.Vars.has(vs, G.Base(), j), +hm: S.Vars.has(vs, G.Me(), me), +ha: S.Vars.has(vs, G.Aside(), as), +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +r: {Me.Read(bs, 0, j) == Some{0} : Mu()}) -> {Run(G.Group.slice(G.Wrong()), n, vs, bs) == Some{Me.St{vs, bs}} : Mst()}:
  pick(False{}, Test(), Away(), Ma.End(), Ma.End(), n, vs, bs, 0, test(n, vs, bs, j, me, as, 0, 0, hb, hm, ha, r, nz, {==}, {==}), {==})

# The save
# --------

def rest(+d: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: {Run(G.Group.slice(G.Wrong()), n, vs, bs) == Some{Me.St{ws, ds}} : Mst()}) -> {Run(G.Group.slice(G.Seq(G.Wrong(), d)), n, vs, bs) == Run(G.Group.slice(d), n, ws, ds) : Mst()}:
  Equal.cong(Mst(), Mst(), q => Then(q, G.Group.slice(d), n), Run(G.Group.slice(G.Wrong()), n, vs, bs), Some{Me.St{ws, ds}}, h)

def Tail() -> Sh.Code:
  G.Seq(L.Fail.code(), G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code())))

# LEMMA
def same(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +d2: Mm.Buffers, +j: U32, +me: U32, +as: U32, +hb: S.Vars.has(vs, G.Base(), j), +hm: S.Vars.has(vs, G.Me(), me), +ha: S.Vars.has(vs, G.Aside(), as), +gb: S.Vars.has(Vars(vs), G.Base(), j), +gm: S.Vars.has(Vars(vs), G.Me(), me), +ga: S.Vars.has(Vars(vs), G.Aside(), as),
  +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +r: {Me.Read(bs, 0, j) == Some{6} : Mu()}, +w: {Me.Write(bs, 0, j, 0) == Some{d2} : Ms()}) -> {L.Does(L.Save.code(), n, Me.St{vs, bs}) == L.Does(L.Save.code(), n, Me.St{Vars(vs), d2}) : Mst()}:
  +z = {W.there(bs, 0, j, 0, d2, w) : {Me.Read(d2, 0, j) == Some{0} : Mu()}}
  Equal.trans(Mst(), L.Does(L.Save.code(), n, Me.St{vs, bs}), Run(G.Group.slice(Tail()), n, Vars(vs), d2), L.Does(L.Save.code(), n, Me.St{Vars(vs), d2}), rest(Tail(), n, vs, bs, Vars(vs), d2, six(n, vs, bs, d2, j, me, as, hb, hm, ha, nz, r, w)),
    Equal.sym(Mst(), L.Does(L.Save.code(), n, Me.St{Vars(vs), d2}), Run(G.Group.slice(Tail()), n, Vars(vs), d2), rest(Tail(), n, Vars(vs), d2, Vars(vs), d2, none(n, Vars(vs), d2, j, me, as, gb, gm, ga, nz, z))))
