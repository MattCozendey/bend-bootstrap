# From the words that a lane saved to the words when it has told the others
# =======================================================================
#
# ./lanes_end_facts.bend cuts the last code in pieces. Here they are put together up to Last: the lane wrote its board and turned its bank, and each other word is as Saved of ./lanes_lane.bend has it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ../../Shader/proofs/code.bend as C
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# The state after the first piece
# -------------------------------

def Middle(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers) -> Data:
  Gc.And({T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, Gc.And({T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, Gc.And(Ef.Fix(l, two, b, w, us), Gc.And(L.Room(us), Et.Longs(two, ds)))))

def keep(+k: U32, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +nv: {Na.Never(Ef.Front(), k) == True{} : Bool}, +e: {T.Code(Ef.Front(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Ef.Has(vs, k, x)) -> Ef.Has(us, k, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, us, k, 0), Me.At(U32, vs, k, 0), Some{x}, Na.names(Ef.Front(), k, nv)(n)(vs)(bs)(us)(ds)(e), h)

def fix(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {T.Code(Ef.Front(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Ef.Fix(l, two, b, w, vs)) -> Ef.Fix(l, two, b, w, us):
  match h:
    case (h0, (h1, (h2, (h3, (h4, (h5, h6)))))):
      (keep(G.Me(), Gr.U(l), n, vs, bs, us, ds, {==}, e, h0), (keep(G.Base(), Ln.Start(l, two), n, vs, bs, us, ds, {==}, e, h1), (keep(Ma.Two(), Gr.U(two), n, vs, bs, us, ds, {==}, e, h2), (keep(G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Areas(two)), n, vs, bs, us, ds, {==}, e, h3),
        (keep(G.On(), 1, n, vs, bs, us, ds, {==}, e, h4), (keep(G.Bank(), Me.Bit(b), n, vs, bs, us, ds, {==}, e, h5), keep(G.Vars(), Gr.U(w), n, vs, bs, us, ds, {==}, e, h6)))))))

def enough(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {T.Code(Ef.Front(), n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, h: Le.Enough(vs)) -> Le.Enough(us):
  %Equal.sym(Nat, List.length(&2, U32, us), List.length(&2, U32, vs), Le.lens(Ef.Front(), {==})(n)(vs)(bs)(us)(ds)(e)) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}
  h

def middle.of(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +en: Le.Enough(vs), +f: Ef.Fix(l, two, b, w, vs), +g: Et.Longs(two, yb), x: Ef.Two.runs(T.Code(Ef.Front(), Gr.U(l), vs, bs), Ef.Rest(), Gr.U(l), Me.St{yv, yb})) -> Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Middle(l, two, b, w, vs, bs, yv, yb, us, ds))):
  match x:
    case (+us, (+ds, (+e, +r))):
      (us, (ds, (e, (r, (fix(l, two, b, w, Gr.U(l), vs, bs, us, ds, e, f), (Le.room(us, enough(Gr.U(l), vs, bs, us, ds, e, en)),
        Et.longs.move(two, yb, ds, Equal.sym(Maybe<&2, U32>, W.Size(yb, 0), W.Size(ds, 0), Sz.sizes(Ef.Rest(), 0, {==})(Gr.U(l))(us)(ds)(yv)(yb)(r)), g)))))))

def middle(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +en: Le.Enough(vs), +f: Ef.Fix(l, two, b, w, vs), +g: Et.Longs(two, yb), +r: {T.Code(Lane.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Middle(l, two, b, w, vs, bs, yv, yb, us, ds))):
  middle.of(l, two, b, w, vs, bs, yv, yb, en, f, g, Ef.saved(Gr.U(l), vs, bs, Me.St{yv, yb}, r))

# The last code is what comes after it
# ------------------------------------

def taking(+l: Nat, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +h: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}) -> {Me.Exp.eval(Ma.Lt(Sh.Exp.lane{}, G.Width()), Gr.U(l), vs, bs) == Some{1} : Maybe<&2, U32>}:
  Wd.op(Sh.Bin.lt{}, Sh.Exp.lane{}, G.Width(), Gr.U(l), vs, bs, Gr.U(l), Gr.U(w), 1, {==}, hv, (%Equal.sym(Bool, U32.is_lt(Gr.U(l), Gr.U(w)), True{}, h) : {Some{Me.Bit(_)} == Some{1} : Maybe<&2, U32>}; {==}))

def told(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +hw: {U32.is_lt(Gr.U(l), Gr.U(w)) == True{} : Bool}, +hv: Ef.Has(vs, G.Vars(), Gr.U(w)), +e: {T.Code(Ef.Front(), Gr.U(l), vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, +on: Ef.Has(us, G.On(), 1)) ->
    {Lane.Run(Lane.End(), Gr.U(l), Me.St{vs, bs}) == T.Code(Ef.Tell(), Gr.U(l), us, ds) : Maybe<&2, Me.St>}:
  +n = Gr.U(l)
  +t = G.When(G.V(G.On()), Ef.Tell())
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Lane.End(), n, 0, 0, vs, bs), T.Code(G.Group.end(), n, vs, bs), T.Code(Ef.Tell(), n, us, ds), Ef.yes(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()), n, vs, bs, 1, taking(l, w, vs, bs, hv, hw), {==}),
    Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Ef.Front(), t), n, vs, bs), T.Code(t, n, us, ds), T.Code(Ef.Tell(), n, us, ds), Ef.after(Ef.Front(), t, n, vs, bs, us, ds, {==}, e), Ef.yes(G.V(G.On()), G.Group.slice(Ef.Tell()), n, us, ds, 1, on, {==})))

# What the lane has in its variables
# ----------------------------------

# as: the place where the first lane parked, or 0. lo: where the cells of the lane start
type Vals is Data:
  Vals{as: U32, rp: U32, fc: U32, sp: U32, lo: U32, en: U32, jo: U32, rd: U32}

def Vals.has(v: Vals, +us: Vs()) -> Data:
  match v:
    case Vals{as, rp, fc, sp, lo, en, jo, rd}:
      Gc.And(Ef.Has(us, G.Aside(), as), Gc.And(Ef.Has(us, G.Ripe(), rp), Gc.And(Ef.Has(us, G.Fc(), fc), Gc.And(Ef.Has(us, G.Spec(), sp), Gc.And(Ef.Has(us, G.Lo(), lo), Gc.And(Ef.Has(us, G.Ent(), en), Gc.And(Ef.Has(us, G.Join(), jo), Ef.Has(us, G.Ready(), rd))))))))

def vals.of(+us: Vs(), a: Hp.Ex(U32, x => Ef.Has(us, G.Aside(), x)), b: Hp.Ex(U32, x => Ef.Has(us, G.Ripe(), x)), c: Hp.Ex(U32, x => Ef.Has(us, G.Fc(), x)), d: Hp.Ex(U32, x => Ef.Has(us, G.Spec(), x)), e: Hp.Ex(U32, x => Ef.Has(us, G.Lo(), x)), f: Hp.Ex(U32, x => Ef.Has(us, G.Ent(), x)), g: Hp.Ex(U32, x => Ef.Has(us, G.Join(), x)), h: Hp.Ex(U32, x => Ef.Has(us, G.Ready(), x))) -> Hp.Ex(Vals, v => Vals.has(v, us)):
  match a b c d e f g h:
    case Tuple{+a, a1} Tuple{+b, b1} Tuple{+c, c1} Tuple{+d, d1} Tuple{+e, e1} Tuple{+f, f1} Tuple{+g, g1} Tuple{+h, h1}:
      (Vals{a, b, c, d, e, f, g, h}, (a1, (b1, (c1, (d1, (e1, (f1, (g1, h1))))))))

def val(+us: Vs(), +i: U32, +rm: L.Room(us), +o: L.Yes(L.Ok(i))) -> Hp.Ex(U32, x => Ef.Has(us, i, x)):
  Ts.some.of(Me.At(U32, us, i, 0), L.there(us, i, rm, o))

def vals(+us: Vs(), +rm: L.Room(us)) -> Hp.Ex(Vals, v => Vals.has(v, us)):
  vals.of(us, val(us, G.Aside(), rm, {==}), val(us, G.Ripe(), rm, {==}), val(us, G.Fc(), rm, {==}), val(us, G.Spec(), rm, {==}), val(us, G.Lo(), rm, {==}), val(us, G.Ent(), rm, {==}), val(us, G.Join(), rm, {==}), val(us, G.Ready(), rm, {==}))

def Vals.own(v: Vals, +fc: U32) -> St.Own:
  match v:
    case Vals{_, rp, _, sp, _, en, jo, rd}:
      St.Own{rp, en, jo, sp, fc, rd}

def Vals.fc(v: Vals) -> U32:
  match v:
    case Vals{_, _, fc, _, _, _, _, _}:
      fc

def own.facts(+l: Nat, +two: Nat, +b: Bool, +w: Nat, v: Vals, +us: Vs(), f: Ef.Fix(l, two, b, w, us), h: Vals.has(v, us)) -> L.Has.all(V.Un(St.Own.vars(Vals.own(v, Vals.fc(v)), Ln.Start(l, two)), Areas(two)), us):
  match v f h:
    case Vals{_, _, _, _, _, _, _, _} Tuple{_, Tuple{h1, Tuple{_, Tuple{h3, _}}}} Tuple{_, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{_, Tuple{a6, Tuple{a7, a8}}}}}}}:
      (h3, (h1, (a2, (a6, (a7, (a4, (a3, (a8, Unit{}))))))))

# The first entry has a small number
# ----------------------------------

# the word 44 is at most 8
def Few(+l: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(V.Holds(1n, 44, x, Areas(two), Ln.Start(l, two), yb), Gc.Le(U32.to_nat(x), 8n)))

def no.bits(q: Bool) -> {U32.and(Me.Bit(q), 0) == 0 : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def Older() -> Sh.Exp:
  Ma.And(Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8)))

def older(+n: U32, +us: Vs(), +ds: Mm.Buffers, +fc: U32, +rp: U32, +h1: Ef.Has(us, G.Fc(), fc), +h2: Ef.Has(us, G.Ripe(), rp), +e: {U32.is_lt(fc, 8) == False{} : Bool}) -> {Me.Exp.eval(Older(), n, us, ds) == Some{0} : Maybe<&2, U32>}:
  +x = Me.Bit(U32.is_lt(fc, rp))
  Wd.op(Sh.Bin.and{}, Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8)), n, us, ds, x, 0, 0, Wd.op(Sh.Bin.lt{}, G.V(G.Fc()), G.V(G.Ripe()), n, us, ds, fc, rp, x, h1, h2, {==}),
    Wd.op(Sh.Bin.lt{}, G.V(G.Fc()), G.K(8), n, us, ds, fc, 8, 0, h1, {==}, (%Equal.sym(Bool, U32.is_lt(fc, 8), False{}, e) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}; {==})), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(x, 0), 0, no.bits(U32.is_lt(fc, rp))))

# a question whose answer is no
def no(+t: Sh.Exp, +a: Sh.Code, +n: U32, +us: Vs(), +ds: Mm.Buffers, +e: {Me.Exp.eval(t, n, us, ds) == Some{0} : Maybe<&2, U32>}) -> {Me.Code.run(G.When(t, a), n, 0, 0, us, ds) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, us, ds), Some{0}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, us, ds), Some{Me.St{us, ds}}), us => ds => Some{Me.St{us, ds}})) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}
  {==}

def Left.out() -> Sh.Code:
  G.When(Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End()))

def stays(+n: U32, +us: Vs(), +ds: Mm.Buffers, +fc: U32, +rp: U32, +h1: Ef.Has(us, G.Fc(), fc), +h2: Ef.Has(us, G.Ripe(), rp), +e: {U32.is_lt(fc, 8) == False{} : Bool}) -> {T.Code(Ef.Rest(), n, us, ds) == T.Code(St.Six(), n, us, ds) : Maybe<&2, Me.St>}:
  Ef.next(G.Skip(), Lane.Kept.code(), n, us, ds, us, ds, no(Older(), G.Group.slice(Left.out()), n, us, ds, older(n, us, ds, fc, rp, h1, h2, e)))

def same.bufs(+m: Maybe<&2, Me.St>, +us: Vs(), +cs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +a: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, +b: {m == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}) -> {cs == yb : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{us, cs}, Me.St{yv, yb}, K.some.inj(Me.St, Me.St{us, cs}, Me.St{yv, yb}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, cs}}, m, Some{Me.St{yv, yb}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, cs}}, a), b)))

def fifth(o: St.Own, +rs: Ar.Areas(), +s: U32, +cs: Mm.Buffers, h: V.All(St.Own.cells(o, Nil{}), rs, s, cs)) -> V.Holds(1n, 44, St.Own.fc(o), rs, s, cs):
  match o h:
    case St.Own{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{h5, _}}}}}:
      h5

def one.value(+j: U32, +cs: Mm.Buffers, +x: U32, +y: U32, +a: {Me.Read(cs, 0, j) == Some{x} : Maybe<&2, U32>}, +b: {Me.Read(cs, 0, j) == Some{y} : Maybe<&2, U32>}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(cs, 0, j), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, j), Some{x}, a), b))

def few.at(+l: Nat, +two: Nat, +yb: Mm.Buffers, +fc: U32, a: V.Holds(1n, 44, fc, Areas(two), Ln.Start(l, two), yb), h: Few(l, two, yb)) -> Gc.Le(U32.to_nat(fc), 8n):
  match a h:
    case Tuple{+a, _} Tuple{+x, Tuple{Tuple{+b, _}, le}}:
      %one.value(Ar.Addr(Areas(two), Ln.Start(l, two), 1n, 44), yb, x, fc, b, a) : Gc.Le(U32.to_nat(_), 8n)
      le

def few.six(+l: Nat, +two: Nat, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +o: St.Own, +r: {T.Code(St.Six(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +h: Few(l, two, yb), x: Hp.Ex(Mm.Buffers, cs => Eo.Six(o, l, two, Ln.Halves(two), Gr.U(l), us, ds, cs))) -> Gc.Le(U32.to_nat(St.Own.fc(o)), 8n):
  match x:
    case (+cs, (+e, (al, _))):
      few.at(l, two, yb, St.Own.fc(o), (%same.bufs(T.Code(St.Six(), Gr.U(l), us, ds), us, cs, yv, yb, e, r) : V.Holds(1n, 44, St.Own.fc(o), Areas(two), Ln.Start(l, two), _); fifth(o, Areas(two), Ln.Start(l, two), cs, al)), h)

def few.vals(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +as: U32, +rp: U32, +fc: U32, +sp: U32, +lo: U32, +en: U32, +jo: U32, +rd: U32, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +f: Ef.Fix(l, two, b, w, us), +r: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +h: Few(l, two, yb), +e: {U32.is_lt(fc, 8) == False{} : Bool}, hv: Vals.has(Vals{as, rp, fc, sp, lo, en, jo, rd}, us)) -> Gc.Le(U32.to_nat(fc), 8n):
  match hv:
    case (+a1, (+a2, (+a3, +more))):
      +o = {St.Own{rp, en, jo, sp, fc, rd} : St.Own}
      few.six(l, two, us, ds, yv, yb, o, Equal.trans(Maybe<&2, Me.St>, T.Code(St.Six(), Gr.U(l), us, ds), T.Code(Ef.Rest(), Gr.U(l), us, ds), Some{Me.St{yv, yb}}, Equal.sym(Maybe<&2, Me.St>, T.Code(Ef.Rest(), Gr.U(l), us, ds), T.Code(St.Six(), Gr.U(l), us, ds), stays(Gr.U(l), us, ds, fc, rp, a3, a2, e)), r), h,
        Eo.six(o, l, two, Ln.Halves(two), Gr.U(l), us, ds, Ln.halves(two), hl, Ln.fine(two, Et.small(two, ds, g)), rm, g, own.facts(l, two, b, w, Vals{as, rp, fc, sp, lo, en, jo, rd}, us, f, (a1, (a2, (a3, more))))))

def few.if(q: Bool, +l: Nat, +two: Nat, +b: Bool, +w: Nat, v: Vals, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +f: Ef.Fix(l, two, b, w, us), +r: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +h: Few(l, two, yb), +hv: Vals.has(v, us), +e: {U32.is_lt(Vals.fc(v), 8) == q : Bool}) -> Gc.Le(U32.to_nat(Vals.fc(v)), 8n):
  match q v hv:
    case True{} Vals{+as, +rp, +fc, +sp, +lo, +en, +jo, +rd} _:
      K.lt.weak(U32.to_nat(fc), 8n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(fc), 8n), U32.is_lt(fc, 8), True{}, Equal.sym(Bool, U32.is_lt(fc, 8), Nat.is_lt(U32.to_nat(fc), 8n), Nt.lt.to(fc, 8)), e))
    case False{} Vals{+as, +rp, +fc, +sp, +lo, +en, +jo, +rd} +hv:
      few.vals(l, two, b, w, as, rp, fc, sp, lo, en, jo, rd, us, ds, yv, yb, hl, g, rm, f, r, h, e, hv)

# THE NUMBER OF THE FIRST ENTRY is at most 8, as the words say it when the lane has saved them
def few(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +v: Vals, +us: Vs(), +ds: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g: Et.Longs(two, ds), +rm: L.Room(us), +f: Ef.Fix(l, two, b, w, us), +r: {T.Code(Ef.Rest(), Gr.U(l), us, ds) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +h: Few(l, two, yb), +hv: Vals.has(v, us)) -> Gc.Le(U32.to_nat(Vals.fc(v)), 8n):
  few.if(U32.is_lt(Vals.fc(v), 8), l, two, b, w, v, us, ds, yv, yb, hl, g, rm, f, r, h, hv, {==})
