# The pass that shows, as it runs, and what the lane sees behind its save
# =======================================================================
#
# From the pass without Show (Ta.Goes of its last part), the run of Show and the run of Top after it, all on what the lane sees.
#
#   same     LEMMA: two saves write the same words
#   made     LEMMA: the three parts of the pass on the buffers, and what the lane sees at the end
#   orders   LEMMA: this is what the save, Top and Show write over the end of the pass without Show

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_pair.bend as Pr
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_swap.bend as Sx
import ./lanes_more_vars.bend as Mv

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Ms() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The same words
# --------------

# as writes of the same words in the same order
def Same(as: St.Stores(), cs: St.Stores()) -> Data:
  match as cs:
    case Nil{} Nil{}:
      Unit
    case Con{St.Store{b, i, _}, as} Con{St.Store{c, j, _}, cs}:
      Gc.And(Gc.And({b == c : U32}, {i == j : U32}), Same(as, cs))
    case _ _:
      Empty

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def more(ds: St.Stores(), +c: U32, +j: U32, +x: U32, +cs: St.Stores(), h: Sx.Covers(ds, cs)) -> Sx.Covers(ds, Con{St.Store{c, j, x}, cs}):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, _}, rest} Tuple{w, h}:
      (or.r(St.Same(c, j, b, i), Sx.Has(cs, b, i), w), more(rest, c, j, x, cs, h))

def self(+b: U32, +i: U32) -> Yes(St.Same(b, i, b, i)):
  K.and.i(U32.is_eq(b, b), U32.is_eq(i, i), Q.eq.same(b), Q.eq.same(i))

def head(+b: U32, +i: U32, +c: U32, +j: U32, +e: {b == c : U32}, +f: {i == j : U32}) -> Yes(St.Same(c, j, b, i)):
  %Equal.sym(U32, b, c, e) : Yes(St.Same(c, j, _, i))
  %Equal.sym(U32, i, j, f) : Yes(St.Same(c, j, c, _))
  self(c, j)

def or.left(a: Bool, +b: Bool, h: Yes(a)) -> Yes(Bool.or(a, b)):
  match a h:
    case True{} _:
      {==}
    case False{} h:
      K.ff(Yes(b), h)

def covers(as: St.Stores(), cs: St.Stores(), h: Same(as, cs)) -> Sx.Covers(as, cs):
  match as cs h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} h:
      Empty.absurd(Unit, h)
    case Con{St.Store{+b, +i, +x}, +rest} Nil{} h:
      Empty.absurd(Sx.Covers(Con{St.Store{b, i, x}, rest}, Nil{}), h)
    case Con{St.Store{+b, +i, _}, +rest} Con{St.Store{+c, +j, +y}, +cs} Tuple{Tuple{+e, +f}, h}:
      (or.left(St.Same(c, j, b, i), Sx.Has(cs, b, i), head(b, i, c, j, e, f)), more(rest, c, j, y, cs, covers(rest, cs, h)))

# LEMMA
def same(+two: Nat, +vs: Vs(), +ws: Vs(), +v: Bs(), +u: Bs()) -> Sx.Covers(So.Puts(two, vs, v), So.Puts(two, ws, u)):
  covers(So.Puts(two, vs, v), So.Puts(two, ws, u),
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))

# The pass
# --------

# vs1, v1: behind Show; ws, m: at the end; ds, es, us: the buffers behind Show, at the end and behind the save
def Made(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +vs1: Vs(), +v1: Bs(), +ws: Vs(), +m: Bs(), +ds: Bs(), +es: Bs(), +us: Bs()) -> Data:
  Gc.And(Gc.And({L.Does(Lc.Due.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{vs1, ds}} : Ms()}, V.Sees(vs1, v1, ds, Ko.Start(l, two), Ko.Size(two))),
    Gc.And(Gc.And({L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs1, ds}) == Some{Me.St{ws, es}} : Ms()}, V.Sees(ws, m, es, Ko.Start(l, two), Ko.Size(two))), Pr.Saved(Lc.After.code(), l, two, vs, v, bs, ws, m, es, us)))

def made.saved(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +vs1: Vs(), +v1: Bs(), +ws: Vs(), +m: Bs(), +ds: Bs(), +es: Bs(), +e1: {L.Does(Lc.Due.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{vs1, ds}} : Ms()}, +s1: V.Sees(vs1, v1, ds, Ko.Start(l, two), Ko.Size(two)),
  +e2: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs1, ds}) == Some{Me.St{ws, es}} : Ms()}, +s2: V.Sees(ws, m, es, Ko.Start(l, two), Ko.Size(two)), h: Hp.Ex(Bs(), us => Pr.Saved(Lc.After.code(), l, two, vs, v, bs, ws, m, es, us))) ->
  Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), us => Made(l, two, vs, v, bs, vs1, v1, ws, m, ds, es, us)))):
  match h:
    case (+us, h):
      (ds, (es, (us, ((e1, s1), ((e2, s2), h)))))

def made.end(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +vs1: Vs(), +v1: Bs(), +ws: Vs(), +m: Bs(), +ds: Bs(), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +r1: Lv.Ran(Lc.Due.code(), 0, vs, v, vs1, v1), +r2: Lv.Ran(Lc.Quiet.code(), 0, vs1, v1, ws, m), +q: So.Quiet(two, ws, m, 0),
  +e1: {L.Does(Lc.Due.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{vs1, ds}} : Ms()}, +s1: V.Sees(vs1, v1, ds, Ko.Start(l, two), Ko.Size(two)), h: V.Ended(Lc.Quiet.code(), Gr.U(l), vs1, ds, ws, m, Ko.Start(l, two), Ko.Size(two))) -> Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), us => Made(l, two, vs, v, bs, vs1, v1, ws, m, ds, es, us)))):
  match h:
    case (+es, (+e2, +s2)):
      made.saved(l, two, vs, v, bs, vs1, v1, ws, m, ds, es, e1, s1, e2, s2, Pr.saved(Lc.After.code(), l, two, vs, v, bs, ws, m, es, {==}, se, Ag.seq(Lc.Due.code(), Lc.Quiet.code(), vs, v, vs1, v1, ws, m, r1, r2), Pr.does.seq(Lc.Due.code(), Lc.Quiet.code(), Gr.U(l), vs, bs, vs1, ds, ws, es, e1, e2), q, s2))

def made.due(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +vs1: Vs(), +v1: Bs(), +ws: Vs(), +m: Bs(), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +r1: Lv.Ran(Lc.Due.code(), 0, vs, v, vs1, v1), +r2: Lv.Ran(Lc.Quiet.code(), 0, vs1, v1, ws, m), +q: So.Quiet(two, ws, m, 0),
  h: V.Ended(Lc.Due.code(), Gr.U(l), vs, bs, vs1, v1, Ko.Start(l, two), Ko.Size(two))) -> Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), us => Made(l, two, vs, v, bs, vs1, v1, ws, m, ds, es, us)))):
  match h:
    case (+ds, (+e1, +s1)):
      made.end(l, two, vs, v, bs, vs1, v1, ws, m, ds, se, r1, r2, q, e1, s1, V.does(Lc.Quiet.code(), Gr.U(l), vs1, v1, ds, ws, m, Ko.Start(l, two), Ko.Size(two), {==}, s1, r2))

# LEMMA
def made(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +vs1: Vs(), +v1: Bs(), +ws: Vs(), +m: Bs(), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +r1: Lv.Ran(Lc.Due.code(), 0, vs, v, vs1, v1), +r2: Lv.Ran(Lc.Quiet.code(), 0, vs1, v1, ws, m), +q: So.Quiet(two, ws, m, 0)) ->
  Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), us => Made(l, two, vs, v, bs, vs1, v1, ws, m, ds, es, us)))):
  made.due(l, two, vs, v, bs, vs1, v1, ws, m, se, r1, r2, q, V.does(Lc.Due.code(), Gr.U(l), vs, v, bs, vs1, v1, Ko.Start(l, two), Ko.Size(two), {==}, se, r1))

# At the end
# ----------

# hs: what Show writes, ts: what Top writes behind it
def Last(+g: Ta.Gave, +i: Nat, +ts: St.Stores(), +hs: St.Stores(), +v: Bs()) -> Bs():
  St.After(Ta.Gives(g, Gr.U(i)), St.After(ts, St.After(hs, v)))

# LEMMA: what the save asks
def last.quiet(+two: Nat, +vs: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +g: Ta.Gave, +i: Nat, +ts: St.Stores(), +hs: St.Stores(), +v: Bs(), +sm: Sw.Small(two), +sz: So.Sized(two, v), +rw: Le.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +hr: Tw.Is(ws, G.Rel(), Gr.U(Ed.Lk(two))), +a: Mv.Of(Mv.All(us, sh)),
  +lo: Gc.Le(64n, i), +wi: Ta.Within(g, i, Ed.Lk(two)), +s0: S.Control.is(v, 0, 0), +th: St.There(hs, v), +tt: St.There(ts, v), +tg: St.There(Ta.Gives(g, Gr.U(i)), v), +n1: Yes(St.Not(hs, 0, 0)), +n2: Yes(St.Not(ts, 0, 0))) -> So.Quiet(two, Mv.End(vs, ws, us, sh), Last(g, i, ts, hs, v), 0):
  (_, +f30) = sm
  +v1 = St.After(hs, v)
  +v2 = St.After(ts, v1)
  +gs = Ta.Gives(g, Gr.U(i))
  +t2 = {Sx.there.after(ts, hs, v, th, tt) : St.There(ts, v1)}
  +t3 = {Sx.there.after(gs, ts, v1, t2, Sx.there.after(gs, hs, v, th, tg)) : St.There(gs, v2)}
  +s3 = {Qu.sized.after(two, gs, v2, t3, Qu.sized.after(two, ts, v1, t2, Qu.sized.after(two, hs, v, th, sz))) : So.Sized(two, St.After(gs, v2))}
  +z0 = {Equal.trans(Maybe<&2, U32>, Me.Read(St.After(gs, v2), 0, 0), Me.Read(v2, 0, 0), Some{0}, St.kept(gs, v2, 0, 0, t3, Ed.no.frame(g, 0n, i, Ed.Lk(two), lo, {==}, Ed.fits.links(two, f30), Inl{{==}}, wi)),
    Equal.trans(Maybe<&2, U32>, Me.Read(v2, 0, 0), Me.Read(v1, 0, 0), Some{0}, St.kept(ts, v1, 0, 0, t2, n2), Equal.trans(Maybe<&2, U32>, Me.Read(v1, 0, 0), Me.Read(v, 0, 0), Some{0}, St.kept(hs, v, 0, 0, th, n1), s0))) : S.Control.is(St.After(gs, v2), 0, 0)}
  +rx = {Le.room.puts(Mv.All(us, sh), Le.Puts(Mv.Olds(vs), ws), Le.room.puts(Mv.Olds(vs), ws, rw)) : Le.Room(Mv.End(vs, ws, us, sh))}
  ((rx, s3), ((Mv.stays(vs, ws, us, sh, G.Fail(), 0, rw, {==}, {==}, a, fw), Mv.stays(vs, ws, us, sh, G.Rel(), Gr.U(Ed.Lk(two)), rw, {==}, {==}, a, hr)), (z0, {==})))

# LEMMA. ss: the save of this pass
def orders(+two: Nat, +ws: Vs(), +xs: Vs(), +t: U32, +i: Nat, +p: La.Two, +g: Ta.Gave, +ts: St.Stores(), +hs: St.Stores(), +v: Bs(), +t1: St.There(So.Puts(two, xs, Last(g, i, ts, hs, v)), v), +t2: St.There(So.Puts(two, ws, Ed.Last(p, g, t, i, v)), v), +t3: St.There(Ta.Gives(g, Gr.U(i)), v), +t4: St.There(ts, v), +t5: St.There(La.Puts(p, t), v), +t6: St.There(hs, v),
  +a1: Sx.Apart(Ta.Gives(g, Gr.U(i)), ts), +a2: Sx.Apart(Ta.Gives(g, Gr.U(i)), hs), +a3: Sx.Apart(Ta.Gives(g, Gr.U(i)), La.Puts(p, t)), +c2: Sx.Covers(La.Puts(p, t), ts)) ->
  {St.After(So.Puts(two, xs, Last(g, i, ts, hs, v)), St.After(ts, St.After(hs, So.Out(two, ws, Ed.Last(p, g, t, i, v))))) == So.Out(two, xs, Last(g, i, ts, hs, v)) : Bs()}:
  Sx.order(So.Puts(two, xs, Last(g, i, ts, hs, v)), So.Puts(two, ws, Ed.Last(p, g, t, i, v)), Ta.Gives(g, Gr.U(i)), ts, La.Puts(p, t), hs, v, t1, t2, t3, t4, t5, t6, a1, a2, a3, same(two, ws, xs, Ed.Last(p, g, t, i, v), Last(g, i, ts, hs, v)), c2)
