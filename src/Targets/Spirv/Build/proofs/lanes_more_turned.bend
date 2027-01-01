# What a lane with more entries did, as the state behind it asks it
# =================================================================
#
# The lane l of the cells S.Cells{m, shown, notes, ss} has the space s. Behind the turn it has the space s2, and the cells js shown and ns noted more.
#
#   on    LEMMA: Turned of ./lanes_more_on.bend
#   off   LEMMA: Turned of ./lanes_more_off.bend

import Base
import Base
import ./lanes_rest_all.bend as Al
import ./lanes_apart.bend as Ap
import ./lanes_ground.bend as E
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_lane_call.bend as Lc
import ./lanes_enter_step.bend as Les
import ./lanes_more_cells.bend as Mc
import ./lanes_more_first.bend as Mf
import ./lanes_more_off.bend as Mfx
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_on.bend as Mnx
import ./lanes_more_places.bend as Mpx
import ./lanes_more_told.bend as Mtl
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_real.bend as Rr
import ./lanes_room_rest.bend as Rrx
import ./lanes_rest.bend as Rst
import ./lanes_room_state.bend as Rsx
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_rest_told_only.bend as To
import ./lanes_watch.bend as Wa
import ./lanes_goes.bend as Ges
import ./lanes_ground_memory.bend as Grm
import ./lanes_enter_first.bend as Enf

def Lanes() -> Data:
  List<&2, S.Lane>

def Spots() -> Data:
  H.Spots()

def Bs() -> Data:
  Mm.Buffers

def Check() -> Data:
  Maybe<&2, Ssp.Call>

def Cells(+k: H.Mem(), +js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: Lanes(), +l: Nat, +s2: S.Space) -> S.Cells:
  S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}

def Base(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      base

# what the turn says of the two spaces
def Spaces(+y: Rt.Layout, +l: Nat, +ss: Lanes(), +s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Gc.And(Ap.Of(ss, l, s), Mpx.Right(l, y, s, s2)), Gc.And(Grm.Paged(y, Ges.Space.regs(s2)), {Base(s2) == Base(s) : Nat}))

# The places of the lane
# ----------------------

def cover.nil(+ps: Spots(), +qs: Spots(), h: P.Cover(ps, qs)) -> P.Cover(ps, Ap.app(qs, Nil{})):
  %Equal.sym(Spots(), Ap.app(qs, Nil{}), qs, To.nil.app(qs)) : P.Cover(ps, _)
  h

def own(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s)) -> {Rst.Own.spans(ss, l, y) == S.Space.spans(y, s) : Spots()}:
  Equal.trans(Spots(), Rst.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), S.Space.spans(y, s), Les.own(ss, y, l, s, of), To.nil.app(S.Space.spans(y, s)))

def room(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s)) -> {Rst.Own.room(ss, l, y) == Wa.Room(y, s) : Spots()}:
  Equal.trans(Spots(), Rst.Own.room(ss, l, y), Rst.Places.rest(Ap.app(S.Space.spans(y, s), Nil{})), Wa.Room(y, s), Equal.cong(Spots(), Spots(), z => Rst.Places.rest(z), Rst.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), Les.own(ss, y, l, s, of)), Mc.room.of(y, s))

def lane(l: Nat, +g: N.Prog, +q: Ssp.Fix, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +ck: Check(), +sp: Spaces(N.Prog.layout(g), l, ss, s, s2), hk: Rsx.Some.call(ck)) ->
  Ro.Grows.lane(l, g, q, Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), ck):
  match l sp hk:
    case 0n _ _:
      Unit{}
    case 1n++j Tuple{Tuple{+of, Tuple{c1, c2}}, _} hk:
      +y = N.Prog.layout(g)
      +ts = {P.Lanes.put(ss, 1n+j, s2) : Lanes()}
      +of2 = {Enf.of(ss, 1n+j, s2) : Ap.Of(ts, 1n+j, s2)}
      (hk, ((%Equal.sym(Spots(), Rst.Own.spans(ts, 1n+j, y), S.Space.spans(y, s2), own(y, ts, 1n+j, s2, of2)) : P.Cover(_, Ap.app(Rst.Own.spans(ss, 1n+j, y), Nil{}));
        cover.nil(S.Space.spans(y, s2), Rst.Own.spans(ss, 1n+j, y), (%Equal.sym(Spots(), Rst.Own.spans(ss, 1n+j, y), S.Space.spans(y, s), own(y, ss, 1n+j, s, of)) : P.Cover(S.Space.spans(y, s2), _); c1))),
        ((%Equal.sym(Spots(), Rst.Own.room(ts, 1n+j, y), Wa.Room(y, s2), room(y, ts, 1n+j, s2, of2)) : P.Cover(_, Rst.New.places(ss, 1n+j, y, Nil{}));
          %Equal.sym(Spots(), Rst.New.places(ss, 1n+j, y, Nil{}), Wa.Room(y, s), Mc.room(y, ss, 1n+j, s, of)) : P.Cover(Wa.Room(y, s2), _); c2), Unit{})))

# The pages
# ---------

def paged(+y: Rt.Layout, +k: Nat, s: S.Space, +rest: Lanes(), h: Grm.Paged(y, Ges.Space.regs(s)), t: N.Spaces.pages(rest, y)) -> N.Spaces.pages(Con{S.Lane{k, s}, rest}, y):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, b}:
      (a, (b, t))

def paged.out(+y: Rt.Layout, +k: Nat, s: S.Space, +rest: Lanes(), h: N.Spaces.pages(Con{S.Lane{k, s}, rest}, y)) -> Gc.And(Grm.Paged(y, Ges.Space.regs(s)), N.Spaces.pages(rest, y)):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{a, Tuple{b, t}}:
      ((a, b), t)

def pages.pick(b: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +s0: S.Space, +s2: S.Space, +rest: Lanes(), +pg: Grm.Paged(y, Ges.Space.regs(s2)), h: Gc.And(Grm.Paged(y, Ges.Space.regs(s0)), N.Spaces.pages(rest, y)), ih: N.Spaces.pages(rest, y) -> N.Spaces.pages(P.Lanes.put(rest, l, s2), y)) ->
  N.Spaces.pages(Bool.pick(Lanes(), b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}), y):
  match b h:
    case True{} Tuple{_, t}:
      paged(y, l, s2, rest, pg, t)
    case False{} Tuple{a, t}:
      paged(y, k, s0, P.Lanes.put(rest, l, s2), a, ih(t))

def pages(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s2: S.Space, +pg: Grm.Paged(y, Ges.Space.regs(s2)), h: N.Spaces.pages(ss, y)) -> N.Spaces.pages(P.Lanes.put(ss, l, s2), y):
  match ss:
    case Nil{}:
      paged(y, l, s2, Nil{}, pg, Unit{})
    case Con{S.Lane{+k, +s0}, +rest}:
      pages.pick(Nat.is_eq(k, l), y, k, l, s0, s2, rest, pg, paged.out(y, k, s0, rest, h), t => pages(rest, y, l, s2, pg, t))

# The first lane
# --------------

def limits.head(+y: Rt.Layout, +q: Ssp.Fix, +c: Ssp.Call, +k: Nat, s: S.Space, +rest: Lanes(), e: {Base(s) == Rt.Layout.start(y) : Nat}) -> N.Root.limits(Con{S.Lane{k, s}, rest}, y, q, Some{c}):
  match s:
    case S.Space{_, _, _, _, _, _}:
      (e, Unit{})

def limits.base(+y: Rt.Layout, +q: Ssp.Fix, +ck: Check(), +k: Nat, s: S.Space, +rest: Lanes(), h: N.Root.limits(Con{S.Lane{k, s}, rest}, y, q, ck)) -> {Base(s) == Rt.Layout.start(y) : Nat}:
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{e, _}:
      e

def limits.pick(b: Bool, +y: Rt.Layout, +q: Ssp.Fix, +c: Ssp.Call, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: Lanes(), +eb: {Base(s2) == Base(s) : Nat}, e: {Base(s0) == Rt.Layout.start(y) : Nat}, n: Ges.Named(rest, l, s0, s, b)) -> N.Root.limits(Bool.pick(Lanes(), b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}), y, q, Some{c}):
  match b n:
    case True{} n:
      limits.head(y, q, c, l, s2, rest, Equal.trans(Nat, Base(s2), Base(s), Rt.Layout.start(y), eb, (%K.some.inj(S.Space, s0, s, n) : {Base(_) == Rt.Layout.start(y) : Nat}; e)))
    case False{} _:
      limits.head(y, q, c, k, s0, P.Lanes.put(rest, l, s2), e)

def limits(ss: Lanes(), +y: Rt.Layout, +q: Ssp.Fix, +c: Ssp.Call, +ck: Check(), +l: Nat, +s: S.Space, +s2: S.Space, +eb: {Base(s2) == Base(s) : Nat}, +of: Ap.Of(ss, l, s), h: N.Root.limits(ss, y, q, ck)) -> N.Root.limits(P.Lanes.put(ss, l, s2), y, q, Some{c}):
  match ss:
    case Nil{}:
      K.none.some(S.Space, N.Root.limits([S.Lane{l, s2}], y, q, Some{c}), s, of)
    case Con{S.Lane{+k, +s0}, +rest}:
      limits.pick(Nat.is_eq(k, l), y, q, c, k, l, s0, s, s2, rest, eb, limits.base(y, q, ck, k, s0, rest, h), of)

# the first lane is the head of the list
def lead(ss: Lanes(), +s: S.Space, f: Ges.First(ss), of: Ap.Of(ss, 0n, s)) -> Hp.Ex(Lanes(), rest => {ss == Con{S.Lane{0n, s}, rest} : Lanes()}):
  match ss f:
    case Nil{} f:
      Empty.absurd(Hp.Ex(Lanes(), rest => {Nil{} == Con{S.Lane{0n, s}, rest} : Lanes()}), f)
    case Con{S.Lane{1n+p, +s0}, +rest} e:
      K.zero.succ(Hp.Ex(Lanes(), r => {Con{S.Lane{1n+p, s0}, rest} == Con{S.Lane{0n, s}, r} : Lanes()}), p, Equal.sym(Nat, 1n+p, 0n, e))
    case Con{S.Lane{0n, +s0}, +rest} _:
      (rest, Equal.cong(S.Space, Lanes(), z => Con{S.Lane{0n, z}, rest}, s0, s, K.some.inj(S.Space, s0, s, of)))

# with more entries the mode is that of many lanes, so there is a checkpoint
def some.in(+y: Rt.Layout, ck: Check(), +b: Nat, cs: S.Cells, h: N.Check.kept(y, ck, b, G.Mode.many(), cs)) -> Rsx.Some.call(ck):
  match ck cs h:
    case None{} S.Cells{_, _, _, _} Tuple{e, _}:
      K.ft(Rsx.Some.call(None{}), e)
    case Some{+c} _ _:
      (c, {==})

def some(+g: N.Prog, +q: Ssp.Fix, +cs: S.Cells, +u: Bs(), +ck: Check(), h: N.Memory.now(g, q, cs, u, G.Mode.many(), ck)) -> Rsx.Some.call(ck):
  match h:
    case Tuple{Tuple{+b, Tuple{_, Tuple{k, _}}}, _}:
      some.in(N.Prog.layout(g), ck, b, cs, k)

def check.at(+g: N.Prog, +q: Ssp.Fix, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +rest: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +c: Ssp.Call, +e: {ss == Con{S.Lane{0n, s}, rest} : Lanes()}, +lt: Mf.Later(s, s2), st: Rst.Step(g, 0n, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, 0n, s2), u, w),
  h: N.Check.now(g, q, S.Cells{m, shown, notes, ss}, w, G.Mode.many(), Some{c})) -> N.Check.now(g, q, Cells(k, js, shown, ns, notes, ss, 0n, s2), w, G.Mode.many(), Some{c}):
  %Equal.sym(Lanes(), ss, Con{S.Lane{0n, s}, rest}, e) : N.Check.now(g, q, Cells(k, js, shown, ns, notes, _, 0n, s2), w, G.Mode.many(), Some{c})
  Mf.first.of(g, q, m, k, shown, Ap.app(js, shown), notes, Ap.app(ns, notes), s, s2, rest, Mz.Links(), u, w, c, lt, (%e : Rst.Step(g, 0n, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, _}, Cells(k, js, shown, ns, notes, _, 0n, s2), u, w); st), (%e : N.Check.now(g, q, S.Cells{m, shown, notes, _}, w, G.Mode.many(), Some{c}); h))

def check.of(+g: N.Prog, +q: Ssp.Fix, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +c: Ssp.Call, +lt: Mf.Later(s, s2), st: Rst.Step(g, 0n, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, 0n, s2), u, w),
  ld: Hp.Ex(Lanes(), rest => {ss == Con{S.Lane{0n, s}, rest} : Lanes()}), h: N.Check.now(g, q, S.Cells{m, shown, notes, ss}, w, G.Mode.many(), Some{c})) -> N.Check.now(g, q, Cells(k, js, shown, ns, notes, ss, 0n, s2), w, G.Mode.many(), Some{c}):
  match ld:
    case Tuple{+rest, +e}:
      check.at(g, q, m, shown, notes, k, js, ns, ss, rest, s, s2, u, w, c, e, lt, st, h)

def check(l: Nat, +g: N.Prog, +q: Ssp.Fix, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +ck: Check(), +sp: Spaces(N.Prog.layout(g), l, ss, s, s2), +fi: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +st: Rst.Step(g, l, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), u, w),
  +mi: Rst.Links.miss(Mz.Links()), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), up: E.Ends.up(u, w), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), hk: Rsx.Some.call(ck), h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, u, G.Mode.many(), ck)) -> Ro.Check.right(l, g, q, Cells(k, js, shown, ns, notes, ss, l, s2), w, G.Mode.many(), ck):
  match l sp st hk:
    case 0n Tuple{Tuple{+of, +lt}, _} +st Tuple{+c, +ek}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Cells(k, js, shown, ns, notes, ss, 0n, s2) : S.Cells}
      %Equal.sym(Check(), ck, Some{c}, ek) : N.Check.now(g, q, c2, w, G.Mode.many(), _)
      check.of(g, q, m, shown, notes, k, js, ns, ss, s, s2, u, w, c, lt, st, lead(ss, s, Ges.first.of(N.Prog.layout(g), shown, notes, ss, Ges.cells.last(N.Prog.layout(g), m, shown, notes, ss, fi)), of),
        Rsx.moved(g, 0n, Nil{}, Mz.Links(), m, shown, notes, ss, c2, u, w, st, mi, re, up, lo, q, G.Mode.many(), c, (%ek : N.Check.now(g, q, cs, u, G.Mode.many(), _); Rsx.check.of(g, q, cs, u, G.Mode.many(), ck, h))))
    case 1n+_ _ _ _:
      Unit{}

# The turn
# --------

def miss() -> Rst.Links.miss(Mz.Links()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))

def noted(ids: List<&2, Nat>, +ns: Spots(), +notes: Spots(), h: N.Noted(ids, notes)) -> N.Noted(ids, Ap.app(ns, notes)):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, t}:
      (Les.has.right(ns, notes, x, S.Record.words(), a), noted(rest, ns, notes, t))

def alone(l: Nat, +g: N.Prog, +r: U32, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s2: S.Space, +u: Bs()) -> Ro.Alone.right(l, g, r, Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), u):
  match l:
    case 0n:
      (s2, Enf.of(ss, 0n, s2))
    case 1n+_:
      Inl{{==}}

# what is behind the turn, and what the turn gives it
def Gives(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +x: Nat) -> Data:
  Gc.And(Gc.And(Spaces(N.Prog.layout(g), l, ss, s, s2), Rst.Step(g, l, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), u, w)),
    Gc.And(Gc.And(Wa.Fits16(x), Wa.Pages(w, x)), Lc.Start.now(g, ep, said, Cells(k, js, shown, ns, notes, ss, l, s2), w, l, own, e, es)))

def told(g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +x: Nat, +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), h: Gives(g, ep, said, l, own, e, es, m, shown, notes, k, js, ns, ss, s, s2, u, w, x)) -> Al.Told.new(g, Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), w):
  match g h:
    case N.Prog{+bp, +n, +y, +top, +two, +ms} Tuple{Tuple{_, +st}, Tuple{Tuple{+fx, +px}, sn}}:
      Mtl.told(bp, n, y, top, two, ms, ep, said, l, own, e, es, m, ss, k, js, shown, ns, notes, P.Lanes.put(ss, l, s2), w, x, fx, px, Rr.real.step(N.Prog{bp, n, y, top, two, ms}, l, Nil{}, Mz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), u, w, st, re), sn)

def grown(+l: Nat, +g: N.Prog, +q: Ssp.Fix, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +ck: Check(), +sp: Spaces(N.Prog.layout(g), l, ss, s, s2), +hk: Rsx.Some.call(ck), h: Gc.And(N.Spaces.pages(ss, N.Prog.layout(g)), N.Root.limits(ss, N.Prog.layout(g), q, ck))) -> Ro.Grows(l, g, q, Nil{}, S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), ck):
  match sp hk h:
    case Tuple{Tuple{+of, +ri}, Tuple{+pg, +eb}} Tuple{+c, +ek} Tuple{pa, li}:
      +y = N.Prog.layout(g)
      Inr{((pages(ss, y, l, s2, pg, pa), (%Equal.sym(Check(), ck, Some{c}, ek) : N.Root.limits(P.Lanes.put(ss, l, s2), y, q, _); limits(ss, y, q, c, ck, l, s, s2, eb, of, li))), lane(l, g, q, m, shown, notes, k, js, ns, ss, s, s2, ck, ((of, ri), (pg, eb)), (c, ek)))}

# LEMMA
def on(+g: N.Prog, +q: Ssp.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +x: Nat, +a: S.All, +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), up: E.Ends.up(u, w), +ba: Rst.Back.fine(l, g, Nil{}, Nil{}, S.Cells{m, shown, notes, ss}, u), +gi: Gives(g, ep, said, l, own, e, es, m, shown, notes, k, js, ns, ss, s, s2, u, w, x), h: Rrx.Has(g, q, a, S.Cells{m, shown, notes, ss}, u, G.Mode.many())) ->
  Mnx.Turned(N.Turn{g, q, s0, r, e0, wd}, l, Mz.Links(), S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, l, s2), u, w, a, G.Mode.many()):
  ((+sp, +st), _) = gi
  (+fi, (+re, (_, (_, (_, (+no, +me)))))) = h
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +ck = {N.All.check(a) : Check()}
  +hk = {some(g, q, cs, u, ck, me) : Rsx.Some.call(ck)}
  ((st, (miss(), ba)), ((Inl{({==}, ({==}, {==}))}, told(g, ep, said, l, own, e, es, m, shown, notes, k, js, ns, ss, s, s2, u, w, x, re, gi)), ((Rrx.ids(a, cs, no), Rrx.ids(a, Cells(k, js, shown, ns, notes, ss, l, s2), noted(N.Numbers(a), ns, notes, no))),
    (grown(l, g, q, m, shown, notes, k, js, ns, ss, s, s2, ck, sp, hk, Rsx.pages.of(g, q, cs, u, G.Mode.many(), ck, me)),
      (alone(l, g, r, m, shown, notes, k, js, ns, ss, s2, u), check(l, g, q, m, shown, notes, k, js, ns, ss, s, s2, u, w, ck, sp, fi, st, miss(), re, up, lo, hk, me))))))

# LEMMA
def off(+g: N.Prog, +q: Ssp.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +ep: U32, +said: List<&2, Nat>, +j: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +k: H.Mem(), +js: Spots(), +ns: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Bs(), +w: Bs(), +x: Nat, +a: S.All, +ck: Check(), +hk: Rsx.Some.call(ck), +gi: Gives(g, ep, said, 1n+j, own, e, es, m, shown, notes, k, js, ns, ss, s, s2, u, w, x), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +no: N.Noted(N.Numbers(a), notes)) ->
  Mfx.Turned(N.Turn{g, q, s0, r, e0, wd}, j, Mz.Links(), S.Cells{m, shown, notes, ss}, Cells(k, js, shown, ns, notes, ss, 1n+j, s2), u, w, a):
  ((+sp, +st), _) = gi
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  ((st, miss()), ((Inl{({==}, ({==}, {==}))}, told(g, ep, said, 1n+j, own, e, es, m, shown, notes, k, js, ns, ss, s, s2, u, w, x, re, gi)), ((Rrx.ids(a, cs, no), Rrx.ids(a, Cells(k, js, shown, ns, notes, ss, 1n+j, s2), noted(N.Numbers(a), ns, notes, no))),
    ((ck, lane(1n+j, g, q, m, shown, notes, k, js, ns, ss, s, s2, ck, sp, hk)), alone(1n+j, g, r, m, shown, notes, k, js, ns, ss, s2, u)))))
