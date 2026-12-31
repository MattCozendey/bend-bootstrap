# A turn of the machine, as the first lane does it
# ================================================
#
# Road.turn of lanes_boots.bend asks for turns of G.Group.turn, with the own variables of the lane behind those of the machine. The link, and the ways of lanes_track.bend, speak of turns of Ma.Turn. LEMMA goes: a turn of Ma.Turn whose
# operation has nothing to do with forks (Gt.Mid.quiet) is one of G.Group.turn, and the lane is Idle after it. LEMMA ran: what it leaves in the variables that count the turns, when the operation leaves a status that fits (Fits).
# LEMMA plain: each operation but the one that asks the host (host, number 70) leaves the machine running.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/passes_code.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_walk.bend as Pw
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr
import ./lanes_boots.bend as B

def Vs() -> Data:
  List<&2, U32>

# The own variables
# -----------------

def own(+m: Gt.Mid, +more: Vs(), +i: U32, +x: U32, +n: {U32.is_eq(G.Flat(), i) == False{} : Bool}, h: B.Own.is(more, i, x)) -> B.Own.is(Gt.Mid.more(m, more), i, x):
  Gt.turn.own(m, more, i, x, n, h)

def looks(+m: Gt.Mid, +k: U32, +more: Vs(), h: B.Looks(k, more)) -> B.Looks(k, Gt.Mid.more(m, more)):
  match h:
    case Tuple{e, o}:
      (e, own(m, more, G.Late.var(), 2, {==}, o))

def late(+m: Gt.Mid, +k: U32, +more: Vs(), h: Gc.Alt(B.Own.is(more, G.Late.var(), 0), B.Looks(k, more))) -> Gc.Alt(B.Own.is(Gt.Mid.more(m, more), G.Late.var(), 0), B.Looks(k, Gt.Mid.more(m, more))):
  match h:
    case Inl{o}:
      Inl{own(m, more, G.Late.var(), 0, {==}, o)}
    case Inr{l}:
      Inr{looks(m, k, more, l)}

def watch(+m: Gt.Mid, +more: Vs(), h: Gc.Alt(B.Own.is(more, G.Watch(), 0), B.Own.is(more, G.Watch(), 4294967295))) -> Gc.Alt(B.Own.is(Gt.Mid.more(m, more), G.Watch(), 0), B.Own.is(Gt.Mid.more(m, more), G.Watch(), 4294967295)):
  match h:
    case Inl{o}:
      Inl{own(m, more, G.Watch(), 0, {==}, o)}
    case Inr{o}:
      Inr{own(m, more, G.Watch(), 4294967295, {==}, o)}

# LEMMA
def idle(+m: Gt.Mid, +two: Nat, +k: U32, +more: Vs(), h: B.Idle(two, k, more)) -> B.Idle(two, k, Gt.Mid.more(m, more)):
  ((a1, (a2, (a3, (a4, a5)))), ((b1, (b2, (b3, b4))), ((c1, (c2, (c3, (c4, c5)))), ((d1, (d2, d3)), e)))) = h
  ((own(m, more, G.Me(), 0, {==}, a1), (own(m, more, G.On(), 1, {==}, a2), (own(m, more, G.Rel(), Gr.U(Sl.Slice.links(two)), {==}, a3), (own(m, more, G.Mode(), k, {==}, a4), own(m, more, G.Stage(), 0, {==}, a5))))),
    ((own(m, more, G.Ent(), 0, {==}, b1), (own(m, more, G.Fc(), 0, {==}, b2), (own(m, more, G.Ripe(), 0, {==}, b3), own(m, more, G.Aged(), 0, {==}, b4)))),
      ((own(m, more, G.Goes(), 0, {==}, c1), (own(m, more, G.Again(), 0, {==}, c2), (own(m, more, G.Join(), 0, {==}, c3), (late(m, k, more, c4), own(m, more, G.Fail(), 0, {==}, c5))))),
        ((own(m, more, G.Aside(), 0, {==}, d1), (own(m, more, G.Wish(), 0, {==}, d2), own(m, more, G.Early.var(), 0, {==}, d3))), watch(m, more, e)))))

# LEMMA
def goes(m: Gt.Mid, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +full: Gt.Full(vs), +g: B.Own.is(more, G.Goes(), 0), +a: B.Own.is(more, G.Again(), 0), mid: Gt.Mid.is(vs, v, m), quiet: Gt.Mid.quiet(m, more), run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, u)) ->
  Gt.Runs(G.Group.turn(), 0, 0, List.append(&2, U32, vs, more), v, List.append(&2, U32, ws, Gt.Mid.more(m, more)), u):
  match m mid quiet:
    case Gt.Mid{+k, +xs, +y, +ys, +z} Tuple{h, Tuple{e, c}} +q:
      Gt.turn.of(k, vs, more, v, xs, y, ys, z, ws, u, full, g, a, h, e, c, q, run)

# A number that is not 0 is more than 0
# -------------------------------------

def Over(+a: Cmp, +b: Cmp) -> Data:
  Gc.Alt(Gc.And({a == EQ{} : Cmp}, {b == EQ{} : Cmp}), Gc.And({a == GT{} : Cmp}, {b == LT{} : Cmp}))

def over.con(b: Bool, +s: Cmp, +t: Cmp, h: Over(s, t)) -> Over(Word.cmp.fin(b, False{}, s), Word.cmp.fin(False{}, b, t)):
  match b h:
    case True{} Inl{Tuple{+p, +q}}:
      %Equal.sym(Cmp, s, EQ{}, p) : Over(Word.cmp.fin(True{}, False{}, _), Word.cmp.fin(False{}, True{}, t))
      %Equal.sym(Cmp, t, EQ{}, q) : Over(Word.cmp.fin(True{}, False{}, EQ{}), Word.cmp.fin(False{}, True{}, _))
      Inr{({==}, {==})}
    case False{} Inl{Tuple{+p, +q}}:
      %Equal.sym(Cmp, s, EQ{}, p) : Over(Word.cmp.fin(False{}, False{}, _), Word.cmp.fin(False{}, False{}, t))
      %Equal.sym(Cmp, t, EQ{}, q) : Over(Word.cmp.fin(False{}, False{}, EQ{}), Word.cmp.fin(False{}, False{}, _))
      Inl{({==}, {==})}
    case +c Inr{Tuple{+p, +q}}:
      %Equal.sym(Cmp, s, GT{}, p) : Over(Word.cmp.fin(c, False{}, _), Word.cmp.fin(False{}, c, t))
      %Equal.sym(Cmp, t, LT{}, q) : Over(Word.cmp.fin(c, False{}, GT{}), Word.cmp.fin(False{}, c, _))
      Inr{({==}, {==})}

def over(n: Nat, w: Word(n)) -> Over(Word.cmp(n, w, Word.zero(n)), Word.cmp(n, Word.zero(n), w)):
  match n w:
    case 0n _:
      Inl{({==}, {==})}
    case 1n+(+p) WCon{+b, +r}:
      over.con(b, Word.cmp(p, r, Word.zero(p)), Word.cmp(p, Word.zero(p), r), over(p, r))

def less.of(+a: Cmp, +b: Cmp, h: Over(a, b)) -> {Cmp.is_lt(b) == Bool.not(Cmp.is_eq(a)) : Bool}:
  match h:
    case Inl{Tuple{+p, +q}}:
      %Equal.sym(Cmp, a, EQ{}, p) : {Cmp.is_lt(b) == Bool.not(Cmp.is_eq(_)) : Bool}
      %Equal.sym(Cmp, b, EQ{}, q) : {Cmp.is_lt(_) == False{} : Bool}
      {==}
    case Inr{Tuple{+p, +q}}:
      %Equal.sym(Cmp, a, GT{}, p) : {Cmp.is_lt(b) == Bool.not(Cmp.is_eq(_)) : Bool}
      %Equal.sym(Cmp, b, LT{}, q) : {Cmp.is_lt(_) == True{} : Bool}
      {==}

def less(x: U32) -> {U32.is_lt(0, x) == U32.is_ne(x, 0) : Bool}:
  match x:
    case U32{+w}:
      less.of(Word.cmp(32n, w, Word.zero(32n)), Word.cmp(32n, Word.zero(32n), w), over(32n, w))

# The end of the turn
# -------------------

# the operation left the status q in control, and the variables ys: the machine runs on when q is 0
def Fits(+ys: Vs(), +q: U32) -> Data:
  Gc.Alt(Gc.And({q == 0 : U32}, S.Vars.has(ys, Ma.Run(), 1)), Gc.And({U32.is_eq(q, 0) == False{} : Bool}, S.Vars.has(ys, Ma.Run(), 0)))

# more: there were turns left, l of them
def Ends(more: Bool, +l: U32, +r: U32, +ws: Vs()) -> Data:
  match more:
    case True{}:
      Gc.And(S.Vars.has(ws, Ma.Run(), r), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))
    case False{}:
      S.Vars.has(ws, Ma.Run(), 0)

def Less() -> Sh.Code:
  Sh.Code.set{Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Sh.Code.end{}}

def Last() -> Sh.Code:
  Sh.Code.set{Ma.Run(), G.K(0), Sh.Code.end{}}

def St.vs(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def ends.if(b: Bool, +l: U32, +r: U32, +us: Vs(), +cs: Mm.Buffers, +z: Me.St, +hl: S.Vars.has(us, Ma.Left(), l), +hr: S.Vars.has(us, Ma.Run(), r), h: Pc.Ran(Ps.Arm(b, Less(), Last()), 0, 0, 0, us, cs, z)) -> Ends(b, l, r, St.vs(z)):
  match b:
    case True{}:
      X.given(U32, Me.St, Ends(True{}, l, r, St.vs(z)), Me.Exp.eval(Ma.Sub(G.V(Ma.Left()), G.K(1)), 0, us, cs), x => Some{Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}}, z, h,
        +x => p => q => (%K.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Left(), 0, x), cs}, z, q) : Ends(True{}, l, r, St.vs(_));
          (Ps.held.other(us, Ma.Left(), Ma.Run(), r, x, {==}, hr), (%Equal.sym(U32, U32.sub(l, 1), x, Pw.less.val(us, cs, 0, l, x, hl, p)) : S.Vars.has(Me.With(U32, us, Ma.Left(), 0, x), Ma.Left(), _); Ps.held.now(us, Ma.Left(), l, x, hl)))))
    case False{}:
      %K.some.inj(Me.St, Me.St{Me.With(U32, us, Ma.Run(), 0, 0), cs}, z, h) : Ends(False{}, l, r, St.vs(_))
      Ps.held.zero(us, Ma.Left(), l, hl)

def ends.of(+l: U32, +r: U32, +ys: Vs(), +z: Me.St, +hl: S.Vars.has(ys, Ma.Left(), l), +hr: S.Vars.has(ys, Ma.Run(), r), h: Pc.Comes(Pc.Rest(2n, Ma.Tested(Ks.Turn.tail())), 0, 0, 0, [Ma.Left(), Ma.Run()], ys, z)) -> Ends(U32.is_ne(l, 0), l, r, St.vs(z)):
  match h:
    case Tuple{+us, Tuple{+cs, Tuple{Tuple{+a, Tuple{+b, _}}, +g}}}:
      +hu = Ps.held.kept(ys, us, Ma.Left(), l, a, hl)
      ends.if(U32.is_ne(l, 0), l, r, us, cs, z, hu, Ps.held.kept(ys, us, Ma.Run(), r, b, hr), Ps.arm(G.V(Ma.Left()), Less(), Last(), 0, us, cs, z, l, U32.is_ne(l, 0), hu, {==}, g))

def ends(+l: U32, +r: U32, +ys: Vs(), +y: Mm.Buffers, +z: Me.St, +hl: S.Vars.has(ys, Ma.Left(), l), +hr: S.Vars.has(ys, Ma.Run(), r), +h: Pc.Ran(Ma.Tested(Ks.Turn.tail()), 0, 0, 0, ys, y, z)) -> Ends(U32.is_ne(l, 0), l, r, St.vs(z)):
  ends.of(l, r, ys, z, hl, hr, Pc.comes(2n, Ma.Tested(Ks.Turn.tail()), 0, 0, 0, [Ma.Left(), Ma.Run()], ys, ys, y, z, h, {==}, To.kept.all([Ma.Left(), Ma.Run()], ys)))

def ran.zero(more: Bool, +l: U32, +ws: Vs(), +e: {U32.is_ne(l, 0) == more : Bool}, h: Ends(more, l, 1, ws)) ->
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(0, 0) && U32.is_lt(0, l)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(0, 0) && U32.is_lt(0, l))), S.Vars.has(ws, Ma.Run(), 0))):
  match more:
    case True{}:
      Inl{(Equal.trans(Bool, U32.is_lt(0, l), U32.is_ne(l, 0), True{}, less(l), e), h)}
    case False{}:
      Inr{((%Equal.sym(Bool, U32.is_lt(0, l), False{}, Equal.trans(Bool, U32.is_lt(0, l), U32.is_ne(l, 0), False{}, less(l), e)) : S.Yes(Bool.not(_)); {==}), h)}

def ends.run(more: Bool, +l: U32, +ws: Vs(), h: Ends(more, l, 0, ws)) -> S.Vars.has(ws, Ma.Run(), 0):
  match more h:
    case True{} Tuple{r, _}:
      r
    case False{} r:
      r

def ran.stop(+l: U32, +q: U32, +ws: Vs(), +n: {U32.is_eq(q, 0) == False{} : Bool}, h: Ends(U32.is_ne(l, 0), l, 0, ws)) ->
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, l)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(q, 0) && U32.is_lt(0, l))), S.Vars.has(ws, Ma.Run(), 0))):
  Inr{((%Equal.sym(Bool, U32.is_eq(q, 0), False{}, n) : S.Yes(Bool.not(_ && U32.is_lt(0, l))); {==}), ends.run(U32.is_ne(l, 0), l, ws, h))}

def ran.of(+l: U32, +q: U32, +ys: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +hl: S.Vars.has(ys, Ma.Left(), l), f: Fits(ys, q), +h: Pc.Ran(Ma.Tested(Ks.Turn.tail()), 0, 0, 0, ys, y, Me.St{ws, u})) ->
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, l)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(q, 0) && U32.is_lt(0, l))), S.Vars.has(ws, Ma.Run(), 0))):
  match f:
    case Inl{Tuple{+e, +r}}:
      %Equal.sym(U32, q, 0, e) : Gc.Alt(Gc.And(S.Yes(U32.is_eq(_, 0) && U32.is_lt(0, l)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(_, 0) && U32.is_lt(0, l))), S.Vars.has(ws, Ma.Run(), 0)))
      ran.zero(U32.is_ne(l, 0), l, ws, {==}, ends(l, 1, ys, y, Me.St{ws, u}, hl, r, h))
    case Inr{Tuple{+n, +r}}:
      ran.stop(l, q, ws, n, ends(l, 0, ys, y, Me.St{ws, u}, hl, r, h))

# What the operations leave
# -------------------------

# the operation number k of os, whose first one has the number i, never sets the variable w
def Leaves(os: List<&2, Ma.Op>, +k: U32, +i: U32, +w: U32) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+o, rest}:
      Bool.pick(Bool, U32.is_eq(i, k), To.Code.leaves(Ma.Op.code(o), [w]), Leaves(rest, k, U32.inc(i), w))

def left.one(+vs: Vs(), +ws: Vs(), +w: U32, +x: U32, k: To.Kept([w], vs, ws), h: S.Vars.has(vs, w, x)) -> S.Vars.has(ws, w, x):
  match k:
    case Tuple{+a, _}:
      Ps.held.kept(vs, ws, w, x, a, h)

def leaves.if(b: Bool, +o: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +w: U32, +x: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, w, x), ok: {Bool.pick(Bool, b, To.Code.leaves(Ma.Op.code(o), [w]), Leaves(rest, k, U32.inc(i), w)) == True{} : Bool},
  run: {Bool.pick(R.End(), b, R.Run(Ma.Op.code(o), k, i, vs, v), R.Run(Ma.Ops.cases(rest), k, U32.inc(i), vs, v)) == Some{Me.St{ws, u}} : R.End()}, next: {Leaves(rest, k, U32.inc(i), w) == True{} : Bool} -> Gt.Runs(Ma.Ops.cases(rest), k, U32.inc(i), vs, v, ws, u) -> S.Vars.has(ws, w, x)) -> S.Vars.has(ws, w, x):
  match b:
    case True{}:
      left.one(vs, ws, w, x, To.kept(Ma.Op.code(o), 0, k, i, [w], vs, vs, v, Me.St{ws, u}, run, ok, To.kept.all([w], vs)), h)
    case False{}:
      next(ok)(run)

# LEMMA
def leaves(os: List<&2, Ma.Op>, +k: U32, +i: U32, +w: U32, +x: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, w, x), ok: {Leaves(os, k, i, w) == True{} : Bool}, run: Gt.Runs(Ma.Ops.cases(os), k, i, vs, v, ws, u)) -> S.Vars.has(ws, w, x):
  match os:
    case Nil{}:
      left.one(vs, ws, w, x, To.kept(Ma.End(), 0, k, i, [w], vs, vs, v, Me.St{ws, u}, run, {==}, To.kept.all([w], vs)), h)
    case Con{+o, +rest}:
      leaves.if(U32.is_eq(i, k), o, rest, k, i, w, x, vs, v, ws, u, h, ok, run, y => r => leaves(rest, k, U32.inc(i), w, x, vs, v, ws, u, h, y, r))

# Both together
# -------------

def shape.len(vs: Vs()) -> {List.length(&2, U32, Gt.Shape(vs)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, Gt.Shape(rest)), List.length(&2, U32, rest), shape.len(rest))

def full.to(+vs: Vs(), h: B.Full(vs, Ma.Vars.count())) -> Gt.Full(vs):
  Wm.full.len(vs, Gt.First(), h)

def full.back(+vs: Vs(), h: Gt.Full(vs)) -> B.Full(vs, Ma.Vars.count()):
  Equal.trans(Nat, List.length(&2, U32, vs), List.length(&2, U32, Gt.Shape(vs)), U32.to_nat(Ma.Vars.count()), Equal.sym(Nat, List.length(&2, U32, Gt.Shape(vs)), List.length(&2, U32, vs), shape.len(vs)), Equal.cong(Vs(), Nat, x => List.length(&2, U32, x), Gt.Shape(vs), Gt.First(), h))

# the variables after the operation of the turn, and its number
def Mid.after(m: Gt.Mid) -> Vs():
  match m:
    case Gt.Mid{_, _, _, ws, _}:
      ws

def Mid.number(m: Gt.Mid) -> U32:
  match m:
    case Gt.Mid{k, _, _, _, _}:
      k

def mid.run(m: Gt.Mid, +vs: Vs(), +v: Mm.Buffers, +l: U32, +hl: S.Vars.has(vs, Ma.Left(), l), +q: U32, f: Fits(Mid.after(m), q), +ws: Vs(), +u: Mm.Buffers, mid: Gt.Mid.is(vs, v, m), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, u)) ->
  Gc.Alt(Gc.And(S.Yes(U32.is_eq(q, 0) && U32.is_lt(0, l)), Gc.And(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Left(), U32.sub(l, 1)))), Gc.And(S.Yes(Bool.not(U32.is_eq(q, 0) && U32.is_lt(0, l))), S.Vars.has(ws, Ma.Run(), 0))):
  match m f mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} g Tuple{+h, Tuple{+e, +c}}:
      +hx = {left.one(vs, xs, Ma.Left(), l, To.kept(Ks.Turn.head(), 0, 0, 0, [Ma.Left()], vs, vs, v, Me.St{xs, y}, h, {==}, To.kept.all([Ma.Left()], vs)), hl) : S.Vars.has(xs, Ma.Left(), l)}
      ran.of(l, q, ys, z, ws, u, left.one(xs, ys, Ma.Left(), l, To.kept(Ma.Ops.cases(Ma.Ops.all()), 0, k, 0, [Ma.Left()], xs, xs, y, Me.St{ys, z}, c, {==}, To.kept.all([Ma.Left()], xs)), hx), g,
        Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), Gt.turn.last(k, vs, v, xs, y, ys, z, h, e, c)), run))

# LEMMA plain
def plain(m: Gt.Mid, +vs: Vs(), +v: Mm.Buffers, +on: S.Vars.has(vs, Ma.Run(), 1), ok: {Leaves(Ma.Ops.all(), Mid.number(m), 0, Ma.Run()) == True{} : Bool}, mid: Gt.Mid.is(vs, v, m)) -> Fits(Mid.after(m), 0):
  match m ok mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} +o Tuple{+h, Tuple{_, +c}}:
      Inl{({==}, leaves(Ma.Ops.all(), k, 0, Ma.Run(), 1, xs, y, ys, z, left.one(vs, xs, Ma.Run(), 1, To.kept(Ks.Turn.head(), 0, 0, 0, [Ma.Run()], vs, vs, v, Me.St{xs, y}, h, {==}, To.kept.all([Ma.Run()], vs)), on), o, c))}

# LEMMA ran
def ran(+m: Gt.Mid, +two: Nat, +i: U32, +q: U32, +vs: Vs(), +v: Mm.Buffers, +z: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +y: S.Cpu, runs: B.Runs(vs, two, z, i), mid: Gt.Mid.is(vs, v, m), f: Fits(Mid.after(m), q), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, u), c: S.Vars.cpu(ws, y)) -> B.Ran(ws, two, y, i, q):
  (fu, (_, (t, (_, l)))) = runs
  (full.back(ws, Gt.turn.full(vs, v, ws, u, full.to(vs, fu), run)), (c, (Wm.two.turn(vs, v, ws, u, Gr.U(two), t, run), mid.run(m, vs, v, i, l, q, f, ws, u, mid, run))))

# LEMMA turn: what Turned of lanes_boots.bend says of the variables. k: the mode
def turn(+m: Gt.Mid, +two: Nat, +k: U32, +i: U32, +q: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +z: S.Cpu, +ws: Vs(), +u: Mm.Buffers, +y: S.Cpu, +runs: B.Runs(vs, two, z, i), +idl: B.Idle(two, k, more), +mid: Gt.Mid.is(vs, v, m), quiet: Gt.Mid.quiet(m, more), f: Fits(Mid.after(m), q),
  +run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, u), c: S.Vars.cpu(ws, y)) ->
  Gc.And({Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, more), v) == Some{Me.St{List.append(&2, U32, ws, Gt.Mid.more(m, more)), u}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, two, y, i, q), B.Idle(two, k, Gt.Mid.more(m, more)))):
  (+fu, _) = runs
  (_, (_, ((g, (a, _)), _))) = idl
  (goes(m, vs, more, v, ws, u, full.to(vs, fu), g, a, mid, quiet, run), (ran(m, two, i, q, vs, v, z, ws, u, y, runs, mid, f, run, c), idle(m, two, k, more, idl)))

# From a step of a way
# --------------------

# the turn that takes the machine from d and v to d1 and u, with the variables vs
def Makes(+vs: Vs(), +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, u), S.Vars.cpu(ws, d1)))

# LEMMA step: a turn of a way (Tr.Step) is one with the variables that the dispatch has now
def step(+two: Nat, +i: U32, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), runs: B.Runs(vs, two, d, i), h: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)) -> Makes(vs, v, d1, u):
  (fu, (c, (t, _))) = runs
  (+us, (+ws, ((fv, (b, t2)), ((_, run), (e, _))))) = h
  Wm.any(us, vs, v, ws, u, d, d1, Gr.U(two), fv, full.to(vs, fu), b, c, t2, t, run, e)
