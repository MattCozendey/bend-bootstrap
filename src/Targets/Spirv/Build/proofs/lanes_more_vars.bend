# The variables of a pass that shows, up to its end
# =================================================
#
# After Show and Top the lane has other variables than without them, but the end of the pass names none of them.
#
#   shown    LEMMA: what Show sets
#   quiet    LEMMA: the end of the pass, from the run without Show and the run of Top after Show
#   stays    LEMMA: a variable that neither names is as without Show
#   top      LEMMA: a variable of Late.vars is as Top left it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_clean_code.bend as Cc
import ./lanes_jumps.bend as J
import ./lanes_lane_call.bend as Lc
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_show_code.bend as Sc
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_late.bend as La
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_tail.bend as Ta
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# all variables that Show, Clear and Top set
def Js() -> Vs():
  [G.Goes(), G.Again(), G.Aged(), G.Fc(), G.Ripe(), G.Spec(), G.Ready(), G.Watch(), G.Phase(), G.T(), G.U0()]

def Of(us: Le.Sets()) -> Data:
  Gc.And(Yes(Le.Sets.ok(us)), Yes(Le.Sets.of(us, Js())))

# What Show sets
# --------------

def add(+i: U32, +x: U32, +us: Le.Sets(), +o: Yes(Le.Ok(i)), +h: Yes(Bt.Numbers.has(Js(), i)), a: Of(us)) -> Of(Con{Le.Known{i, x}, us}):
  (+p, +q) = a
  (K.and.i(Le.Ok(i), Le.Sets.ok(us), o, p), K.and.i(Bt.Numbers.has(Js(), i), Le.Sets.of(us, Js()), h, q))

def one(e: Rs.One, +ba: U32, +i: U32, +us: Le.Sets(), a: Of(us)) -> Of(Rs.One.vars(e, ba, i, us)):
  match e:
    case Rs.One{True{}, _, _, _, _, _, _}:
      add(G.U0(), Rc.Root(ba, i), us, {==}, {==}, a)
    case Rs.One{False{}, _, _, _, _, _, _}:
      a

def all(es: Rs.Ones(), +ba: U32, +i: U32, +us: Le.Sets(), a: Of(us)) -> Of(Rs.All.vars(es, ba, i, us)):
  match es:
    case Nil{}:
      a
    case Con{+e, rest}:
      all(rest, ba, U32.inc(i), Rs.One.vars(e, ba, i, us), one(e, ba, i, us, a))

def frozen(+o: U32, +us: Le.Sets(), a: Of(us)) -> Of(Cc.Frozen.vars(o, us)):
  add(G.T(), U32.add(o, Cc.Slack8()), Con{Le.Known{G.T(), o}, us}, {==}, {==}, add(G.T(), o, us, {==}, {==}, a))

def nexts(q: Bool, +u: U32, +us: Le.Sets(), a: Of(us)) -> Of(Sc.Nexts.vars(q, u, us)):
  match q:
    case True{}:
      frozen(u, Con{Le.Known{G.U0(), u}, us}, add(G.U0(), u, us, {==}, {==}, a))
    case False{}:
      a

# LEMMA
def shown(+es: Rs.Ones(), +b: Bool, +q: Bool, +ba: U32, +p: U32, +tp: U32, +nb: U32, +ripe: U32) -> Of(Sr.Vars(es, b, q, ba, p, tp, nb, ripe, Nil{})):
  +o = Sc.Free(b, tp, p)
  +us = Rs.All.vars(es, ba, 0, Nil{})
  +u2 = Cc.Frozen.vars(o, us)
  +u3 = Sc.Nexts.vars(q, U32.add(o, nb), u2)
  add(G.Again(), 1, Con{Le.Known{G.Ripe(), ripe}, u3}, {==}, {==}, add(G.Ripe(), ripe, u3, {==}, {==}, nexts(q, U32.add(o, nb), u2, frozen(o, us, all(es, ba, 0, Nil{}, ({==}, {==}))))))

# All of them
# -----------

def both(us: Le.Sets(), +ws: Le.Sets(), h: Of(us), g: Of(ws)) -> Of(List.append(&2, Le.Known, us, ws)):
  match us h:
    case Nil{} _:
      g
    case Con{Le.Known{+i, +x}, +rest} Tuple{+p, +q}:
      add(i, x, List.append(&2, Le.Known, rest, ws), K.and.l(Le.Ok(i), Le.Sets.ok(rest), p), K.and.l(Bt.Numbers.has(Js(), i), Le.Sets.of(rest, Js()), q), both(rest, ws, (K.and.r(Le.Ok(i), Le.Sets.ok(rest), p), K.and.r(Bt.Numbers.has(Js(), i), Le.Sets.of(rest, Js()), q)), g))

def has.if(q: Bool, +k: U32, +i: U32, +js: Vs(), +b: Bool, +e: {U32.is_eq(k, i) == q : Bool}, +h: Yes(Bt.Numbers.has(js, k)), g: {b == True{} : Bool} -> Yes(Bt.Numbers.has(js, i)), w: Yes(Bool.or(q, b))) -> Yes(Bt.Numbers.has(js, i)):
  match q:
    case True{}:
      %Q.eq.of(k, i, e) : Yes(Bt.Numbers.has(js, _))
      h
    case False{}:
      g(w)

def has(ks: Vs(), +js: Vs(), +i: U32, +a: Yes(Le.Among(ks, js)), h: Yes(Bt.Numbers.has(ks, i))) -> Yes(Bt.Numbers.has(js, i)):
  match ks h:
    case Nil{} h:
      K.ff(Yes(Bt.Numbers.has(js, i)), h)
    case Con{+k, +rest} h:
      has.if(U32.is_eq(k, i), k, i, js, Bt.Numbers.has(rest, i), {==}, K.and.l(Bt.Numbers.has(js, k), Le.Among(rest, js), a), g => has(rest, js, i, K.and.r(Bt.Numbers.has(js, k), Le.Among(rest, js), a), g), h)

def wide(us: Le.Sets(), +ks: Vs(), +js: Vs(), +a: Yes(Le.Among(ks, js)), h: Yes(Le.Sets.of(us, ks))) -> Yes(Le.Sets.of(us, js)):
  match us h:
    case Nil{} _:
      {==}
    case Con{Le.Known{+i, _}, +rest} +h:
      K.and.i(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), has(ks, js, i, a, K.and.l(Bt.Numbers.has(ks, i), Le.Sets.of(rest, ks), h)), wide(rest, ks, js, a, K.and.r(Bt.Numbers.has(ks, i), Le.Sets.of(rest, ks), h)))

# sh: of Show, us: of Top
def All(+us: Le.Sets(), +sh: Le.Sets()) -> Le.Sets():
  List.append(&2, Le.Known, us, Con{Le.Known{G.Again(), 0}, Con{Le.Known{G.Goes(), 0}, sh}})

# LEMMA
def all.of(+us: Le.Sets(), +sh: Le.Sets(), +ok: Yes(Le.Sets.ok(us)), +of: Yes(Le.Sets.of(us, J.Top.vars())), a: Of(sh)) -> Of(All(us, sh)):
  both(us, Con{Le.Known{G.Again(), 0}, Con{Le.Known{G.Goes(), 0}, sh}}, (ok, wide(us, J.Top.vars(), Js(), {==}, of)), add(G.Again(), 0, Con{Le.Known{G.Goes(), 0}, sh}, {==}, {==}, add(G.Goes(), 0, sh, {==}, {==}, a)))

# the variables after Show and Top
def Topped(+vs: Vs(), +us: Le.Sets(), +sh: Le.Sets()) -> Vs():
  Le.Puts(us, Ag.none(Le.Puts(sh, vs)))

def topped(+vs: Vs(), +us: Le.Sets(), +sh: Le.Sets()) -> {Le.Puts(All(us, sh), vs) == Topped(vs, us, sh) : Vs()}:
  T.puts.app(us, Con{Le.Known{G.Again(), 0}, Con{Le.Known{G.Goes(), 0}, sh}}, vs)

# The end
# -------

def Olds(+vs: Vs()) -> Le.Sets():
  Ag.Olds(La.Late.vars(), vs)

# the variables at the end. ws: without Show
def End(+vs: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets()) -> Vs():
  Le.Puts(All(us, sh), Le.Puts(Olds(vs), ws))

# LEMMA. u0: the variables before the last part, without Show
def quiet(+vs: Vs(), +u0: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +v1: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, u0), +a: Of(All(us, sh)), +ag: Tw.Is(Ag.cleared(Le.Puts(sh, vs)), G.Again(), 1), +t: Lv.Ran(G.Top(), 0, Ag.none(Le.Puts(sh, vs)), v1, Topped(vs, us, sh), w), h: Lv.Ran(Ta.End.code(), 0, u0, w, ws, u)) ->
  Lv.Ran(Lc.Quiet.code(), 0, Le.Puts(sh, vs), v1, End(vs, ws, us, sh), u):
  (_, +of) = a
  Ag.runs(Le.Puts(sh, vs), v1, Topped(vs, us, sh), w, End(vs, ws, us, sh), u, ag, t, (%topped(vs, us, sh) : Lv.Ran(Ta.End.code(), 0, _, w, End(vs, ws, us, sh), u); Ag.end(All(us, sh), vs, u0, ws, w, u, r, s, Ag.free(All(us, sh), Js(), Ta.End.code(), {==}, of), h)))

# One variable
# ------------

def olds.ok(+vs: Vs()) -> Yes(Le.Sets.ok(Olds(vs))):
  {==}

# LEMMA
def stays(+vs: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +i: U32, +x: U32, +r: Le.Room(ws), +n: {Bt.Numbers.has(Js(), i) == False{} : Bool}, +m: {Bt.Numbers.has(La.Late.vars(), i) == False{} : Bool}, a: Of(All(us, sh)), h: Tw.Is(ws, i, x)) -> Tw.Is(End(vs, ws, us, sh), i, x):
  (+ok, +of) = a
  +xs = Le.Puts(Olds(vs), ws)
  +rx = Le.room.puts(Olds(vs), ws, r)
  Le.knows(All(us, sh), xs, i, x, rx, ok, Equal.trans(Mu(), Le.Look(All(us, sh), xs, i), Me.At(U32, xs, i, 0), Some{x}, Le.look.but(All(us, sh), Js(), xs, i, of, n),
    Equal.trans(Mu(), Me.At(U32, xs, i, 0), Le.Look(Olds(vs), ws, i), Some{x}, Le.look(Olds(vs), ws, i, r, olds.ok(vs)), Equal.trans(Mu(), Le.Look(Olds(vs), ws, i), Me.At(U32, ws, i, 0), Some{x}, Le.look.but(Olds(vs), La.Late.vars(), ws, i, {==}, m), h))))

def look.if(q: Bool, +x: U32, +a: Mu(), +b: Mu(), e: {a == b : Mu()}) -> {Bool.pick(Mu(), q, Some{x}, a) == Bool.pick(Mu(), q, Some{x}, b) : Mu()}:
  match q:
    case True{}:
      {==}
    case False{}:
      e

def look(us: Le.Sets(), +xs: Vs(), +ys: Vs(), +i: U32, +e: {Me.At(U32, xs, i, 0) == Me.At(U32, ys, i, 0) : Mu()}) -> {Le.Look(us, xs, i) == Le.Look(us, ys, i) : Mu()}:
  match us:
    case Nil{}:
      e
    case Con{Le.Known{+j, +x}, +rest}:
      look.if(U32.is_eq(j, i), x, Le.Look(rest, xs, i), Le.Look(rest, ys, i), look(rest, xs, ys, i, e))

# LEMMA. e: i is one of Late.vars
def top(+vs: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +i: U32, +x: U32, +r: Le.Room(vs), +rw: Le.Room(ws), +o: Yes(Le.Ok(i)), +e: {Le.Look(Olds(vs), ws, i) == Some{T.D(vs, i)} : Mu()}, a: Of(All(us, sh)), h: Tw.Is(Topped(vs, us, sh), i, x)) -> Tw.Is(End(vs, ws, us, sh), i, x):
  (+ok, _) = a
  +ut = All(us, sh)
  +xs = Le.Puts(Olds(vs), ws)
  +h2 = {(%Equal.sym(Vs(), Le.Puts(ut, vs), Topped(vs, us, sh), topped(vs, us, sh)) : Tw.Is(_, i, x); h) : Tw.Is(Le.Puts(ut, vs), i, x)}
  +ex = {Equal.trans(Mu(), Me.At(U32, xs, i, 0), Some{T.D(vs, i)}, Me.At(U32, vs, i, 0), Equal.trans(Mu(), Me.At(U32, xs, i, 0), Le.Look(Olds(vs), ws, i), Some{T.D(vs, i)}, Le.look(Olds(vs), ws, i, rw, olds.ok(vs)), e), Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{T.D(vs, i)}, T.held(vs, i, r, o))) : {Me.At(U32, xs, i, 0) == Me.At(U32, vs, i, 0) : Mu()}}
  Le.knows(ut, xs, i, x, Le.room.puts(Olds(vs), ws, rw), ok, Equal.trans(Mu(), Le.Look(ut, xs, i), Le.Look(ut, vs, i), Some{x}, look(ut, xs, vs, i, ex), Equal.trans(Mu(), Le.Look(ut, vs, i), Me.At(U32, Le.Puts(ut, vs), i, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, Le.Puts(ut, vs), i, 0), Le.Look(ut, vs, i), Le.look(ut, vs, i, r, ok)), h2)))
