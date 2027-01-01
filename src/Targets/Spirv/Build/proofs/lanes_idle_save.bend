# The save of a lane that has nothing to do
# =========================================
#
# ./lanes_waits_save.bend for a lane that may have forgotten its words (Loaded of ./lanes_lane.bend): then Kept.code wrote other words than those that stood there. The lane 1 + k had the variables vs and saw v in bs; Kept.code left us
# there, and the pass left the variables zs and the memory bs. LEMMA saves: Save.code runs from there, and between us and the memory after it the slice of the lane moved as a lane without work may move it, and nothing else did.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_enter_back.bend as Eb
import ./lanes_first_back.bend as Fb
import ./lanes_joins_keeps.bend as Jk
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_ready_sim.bend as Rs
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Pv
import ./lanes_rests_first.bend as F
import ./lanes_rests_save.bend as Ss
import ./lanes_rests_slice.bend as W
import ./lanes_rests_slot.bend as Mw
import ./lanes_save_keeps.bend as Sk
import ./lanes_saved.bend as Sa
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_waits_save.bend as Ws

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# what the lane sees after Kept.code
def Us(+two: Nat, +vs: Xs(), +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Kb.Six(two, vs), v)

# Two saves over different words
# ------------------------------

def one.blind(s: Bool, +x: U32, +a: Mu(), +b: Mu(), +r: Bool, +h: {Bool.and(Bool.not(s), r) == False{} : Bool}, next: {r == False{} : Bool} -> {a == b : Mu()}) -> {Bool.pick(Mu(), s, Some{x}, a) == Bool.pick(Mu(), s, Some{x}, b) : Mu()}:
  match s:
    case True{}:
      {==}
    case False{}:
      next(h)

# a word that is written does not show what stood there
def blind(cs: St.Stores(), +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +h: {St.Not(cs, b, i) == False{} : Bool}) -> {St.Get(cs, v, b, i) == St.Get(cs, u, b, i) : Mu()}:
  match cs:
    case Nil{}:
      K.ft({Me.Read(v, b, i) == Me.Read(u, b, i) : Mu()}, h)
    case Con{St.Store{+c, +j, +x}, +rest}:
      one.blind(St.Same(c, j, b, i), x, St.Get(rest, v, b, i), St.Get(rest, u, b, i), St.Not(rest, b, i), h, g => blind(rest, v, u, b, i, g))

def cut(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, +r: Bool, h: {Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, r)))))) == True{} : Bool}) -> {Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, True{})))))) == True{} : Bool}:
  match a b c d e f:
    case False{} _ _ _ _ _:
      h
    case True{} False{} _ _ _ _:
      h
    case True{} True{} False{} _ _ _:
      h
    case True{} True{} True{} False{} _ _:
      h
    case True{} True{} True{} True{} False{} _:
      h
    case True{} True{} True{} True{} True{} False{}:
      h
    case True{} True{} True{} True{} True{} True{}:
      {==}

def Free(+j: U32, +i: U32) -> Bool:
  Bool.not(St.Same(0, j, 0, i))

def Low(+zs: Xs()) -> St.Stores():
  [St.Store{0, 10, T.D(zs, Ma.Acc())}, St.Store{0, 9, T.D(zs, Ma.Sp())}, St.Store{0, 8, T.D(zs, Ma.Alt())}, St.Store{0, 7, T.D(zs, Ma.Fp())}, St.Store{0, 6, T.D(zs, Ma.Pc())}]

# what Kept.code writes, the save writes too
def over(+two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +i: U32, h: {St.Not(So.Puts(two, zs, v), 0, i) == True{} : Bool}) -> {St.Not(Kb.Six(two, vs), 0, i) == True{} : Bool}:
  cut(Free(Kb.At(two, 103), i), Free(Kb.At(two, 44), i), Free(Kb.At(two, 22), i), Free(Kb.At(two, 21), i), Free(Kb.At(two, 20), i), Free(Kb.At(two, 45), i), St.Not(Low(zs), 0, i), h)

def word.if(q: Bool, +two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +i: U32, +e: {St.Not(So.Puts(two, zs, v), 0, i) == q : Bool}, +t: St.There(Kb.Six(two, vs), v)) -> {St.Get(So.Puts(two, zs, v), v, 0, i) == St.Get(So.Puts(two, zs, v), Us(two, vs, v), 0, i) : Mu()}:
  match q:
    case False{}:
      blind(So.Puts(two, zs, v), v, Us(two, vs, v), 0, i, e)
    case True{}:
      Equal.trans(Mu(), St.Get(So.Puts(two, zs, v), v, 0, i), Me.Read(v, 0, i), St.Get(So.Puts(two, zs, v), Us(two, vs, v), 0, i), St.get.not(So.Puts(two, zs, v), v, 0, i, e),
        Equal.sym(Mu(), St.Get(So.Puts(two, zs, v), Us(two, vs, v), 0, i), Me.Read(v, 0, i), Equal.trans(Mu(), St.Get(So.Puts(two, zs, v), Us(two, vs, v), 0, i), Me.Read(Us(two, vs, v), 0, i), Me.Read(v, 0, i), St.get.not(So.Puts(two, zs, v), Us(two, vs, v), 0, i, e),
          St.kept(Kb.Six(two, vs), v, 0, i, t, over(two, vs, zs, v, i, e)))))

# the writes do not depend on what stood there, when the lane passes over no call
def puts(+two: Nat, +zs: Xs(), +v: Mm.Buffers, +u: Mm.Buffers, +no: {So.Asks(zs) == False{} : Bool}) -> {So.Puts(two, zs, v) == So.Puts(two, zs, u) : St.Stores()}:
  +a = {Ns.over.no(two, zs, v, Sv.over(two, zs, v, no)) : {So.Fc.on(two, zs, v) == T.D(zs, G.Fc()) : U32}}
  +b = {Ns.over.no(two, zs, u, Sv.over(two, zs, u, no)) : {So.Fc.on(two, zs, u) == T.D(zs, G.Fc()) : U32}}
  Equal.cong(U32, St.Stores(), f => Con{St.Store{0, Kb.At(two, 103), T.D(zs, G.Ready())}, Con{St.Store{0, Kb.At(two, 44), f}, Con{St.Store{0, Kb.At(two, 22), T.D(zs, G.Spec())}, Con{St.Store{0, Kb.At(two, 21), T.D(zs, G.Join())}, Con{St.Store{0, Kb.At(two, 20), T.D(zs, G.Ent())}, Con{St.Store{0, Kb.At(two, 45), T.D(zs, G.Ripe())}, Low(zs)}}}}}}, So.Fc.on(two, zs, v), So.Fc.on(two, zs, u),
    Equal.trans(U32, So.Fc.on(two, zs, v), T.D(zs, G.Fc()), So.Fc.on(two, zs, u), a, Equal.sym(U32, So.Fc.on(two, zs, u), T.D(zs, G.Fc()), b)))

# LEMMA. Each word after the save is the same, whether Kept.code came before it or not
def word(+two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +i: U32, +no: {So.Asks(zs) == False{} : Bool}, +t: St.There(Kb.Six(two, vs), v), +sv: So.Sized(two, v), +su: So.Sized(two, Us(two, vs, v))) -> {Me.Read(So.Out(two, zs, v), 0, i) == Me.Read(So.Out(two, zs, Us(two, vs, v)), 0, i) : Mu()}:
  +u = Us(two, vs, v)
  Equal.trans(Mu(), Me.Read(So.Out(two, zs, v), 0, i), St.Get(So.Puts(two, zs, v), v, 0, i), Me.Read(So.Out(two, zs, u), 0, i), St.get(So.Puts(two, zs, v), v, 0, i, So.there(two, zs, v, sv)),
    Equal.trans(Mu(), St.Get(So.Puts(two, zs, v), v, 0, i), St.Get(So.Puts(two, zs, v), u, 0, i), Me.Read(So.Out(two, zs, u), 0, i), word.if(St.Not(So.Puts(two, zs, v), 0, i), two, vs, zs, v, i, {==}, t),
      (%Equal.sym(St.Stores(), So.Puts(two, zs, v), So.Puts(two, zs, u), puts(two, zs, v, u, no)) : {St.Get(_, u, 0, i) == Me.Read(So.Out(two, zs, u), 0, i) : Mu()};
        Equal.sym(Mu(), Me.Read(So.Out(two, zs, u), 0, i), St.Get(So.Puts(two, zs, u), u, 0, i), St.get(So.Puts(two, zs, u), u, 0, i, So.there(two, zs, u, su))))))

# The slice
# ---------

def turn.one(+lk: Nat, +u: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +e: {Me.Read(x, 0, Gr.U(p)) == Me.Read(y, 0, Gr.U(p)) : Mu()}, h: W.One.sim(lk, u, y, p)) -> W.One.sim(lk, u, x, p):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Equal.trans(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(y, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), e, a)}

def turn(n: Nat, +two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +no: {So.Asks(zs) == False{} : Bool}, +t: St.There(Kb.Six(two, vs), v), +sv: So.Sized(two, v), +su: So.Sized(two, Us(two, vs, v)), h: W.Words(n, So.Lk(two), Us(two, vs, v), So.Out(two, zs, Us(two, vs, v)))) -> W.Words(n, So.Lk(two), Us(two, vs, v), So.Out(two, zs, v)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, more}:
      (turn.one(So.Lk(two), Us(two, vs, v), So.Out(two, zs, Us(two, vs, v)), So.Out(two, zs, v), p, word(two, vs, zs, v, Gr.U(p), no, t, sv, su), a), turn(p, two, vs, zs, v, no, t, sv, su, more))

def same.of(+b: U32, +x: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: Sc.Buffer.same(x, v, b), +c: Sc.Buffer.same(u, v, b)) -> Sc.Buffer.same(x, u, b):
  Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), a, Equal.sym(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), c))

def shared.of(+x: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, h: Sc.Shared.same(x, v), +c1: Sc.Buffer.same(u, v, 1), +c2: Sc.Buffer.same(u, v, 2), +c3: Sc.Buffer.same(u, v, 3)) -> Sc.Shared.same(x, u):
  match h:
    case Tuple{+a1, Tuple{+a2, +a3}}:
      (same.of(1, x, v, u, a1, c1), (same.of(2, x, v, u, a2, c2), same.of(3, x, v, u, a3, c3)))

def shared(+two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +t: St.There(Kb.Six(two, vs), v), +sv: So.Sized(two, v)) -> Sc.Shared.same(So.Out(two, zs, v), Us(two, vs, v)):
  shared.of(So.Out(two, zs, v), v, Us(two, vs, v), Rs.shared(two, v, So.Out(two, zs, v), Ns.sees(two, zs, v, sv)), Kb.after.same(Kb.Six(two, vs), v, 1, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), Kb.after.same(Kb.Six(two, vs), v, 2, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))),
    Kb.after.same(Kb.Six(two, vs), v, 3, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

# What the lane knows
# -------------------

# the links stay in the variables, and the words 6 and 9 of the machine are the ones of the slice
def Stay(+vs: Xs(), +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({T.D(vs, G.Fc()) == T.D(zs, G.Fc()) : U32}, Gc.And({T.D(vs, G.Join()) == T.D(zs, G.Join()) : U32}, Gc.And({T.D(vs, G.Ent()) == T.D(zs, G.Ent()) : U32}, {T.D(vs, G.Ripe()) == T.D(zs, G.Ripe()) : U32}))),
    Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), S.Control.is(v, 6, T.D(zs, Ma.Pc()))))

def link(+two: Nat, +vs: Xs(), +v: Mm.Buffers, +q: U32, +x: U32, +y: U32, +t: St.There(Kb.Six(two, vs), v), +e: {x == y : U32}, g: Fb.Got(Kb.Six(two, vs), v, two, q, x)) -> S.Link.is(Us(two, vs, v), two, q, y):
  %e : S.Link.is(Us(two, vs, v), two, q, _)
  Equal.trans(Mu(), Me.Read(Us(two, vs, v), 0, Kb.At(two, q)), St.Get(Kb.Six(two, vs), v, 0, Kb.At(two, q)), Some{x}, St.get(Kb.Six(two, vs), v, 0, Kb.At(two, q), t), g)

def ctl(+two: Nat, +vs: Xs(), +v: Mm.Buffers, +i: U32, +x: U32, +t: St.There(Kb.Six(two, vs), v), +n: {St.Not(Kb.Six(two, vs), 0, i) == True{} : Bool}, h: S.Control.is(v, i, x)) -> S.Control.is(Us(two, vs, v), i, x):
  Equal.trans(Mu(), Me.Read(Us(two, vs, v), 0, i), Me.Read(v, 0, i), Some{x}, St.kept(Kb.Six(two, vs), v, 0, i, t, n), h)

def vals(+two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +t: St.There(Kb.Six(two, vs), v), +n9: {St.Not(Kb.Six(two, vs), 0, 9) == True{} : Bool}, +n6: {St.Not(Kb.Six(two, vs), 0, 6) == True{} : Bool}, h: Stay(vs, zs, v)) -> Ss.Vals(two, zs, Us(two, vs, v)):
  match h:
    case Tuple{Tuple{+a, Tuple{+b, Tuple{+c, +d}}}, Tuple{+p, +q}}:
      ((link(two, vs, v, 44, T.D(vs, G.Fc()), T.D(zs, G.Fc()), t, a, Fb.got.fc(two, vs, v)), (link(two, vs, v, 21, T.D(vs, G.Join()), T.D(zs, G.Join()), t, b, Fb.got.join(two, vs, v)), (link(two, vs, v, 20, T.D(vs, G.Ent()), T.D(zs, G.Ent()), t, c, Fb.got.ent(two, vs, v)), link(two, vs, v, 45, T.D(vs, G.Ripe()), T.D(zs, G.Ripe()), t, d, Fb.got.ripe(two, vs, v))))),
        (ctl(two, vs, v, 9, T.D(zs, Ma.Sp()), t, n9, p), ctl(two, vs, v, 6, T.D(zs, Ma.Pc()), t, n6, q)))

# The run
# -------

# the slice of the lane 1 + k, and that nothing else moved
def Gives(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => Gc.And({La.Does(La.Save.code(), Gr.U(1n+k), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}, Gc.And(Mw.Moved(N.Prog.two(g), 1n+k, us, C.St.bs(y)), F.Keep(g, k, cl, us, C.St.bs(y)))))

def self(+bs: Mm.Buffers) -> Sv.Twin(bs, bs):
  (Inl{(Nil{}, (0, (Nil{}, (Me.St{Nil{}, bs}, (Unit{}, ({==}, {==}))))))}, ({==}, ({==}, {==})))

def kept(+l: Nat, +two: Nat, +zn: Zo.Zones(), +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +lo: Jk.Low(l, two, zn), h: Kb.Saves(l, two, Gr.U(l), vs, bs, v, ws, us)) -> Sa.From(zn, bs, us):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{+rl, +ba}}, +run}}:
      Sk.done.from(zn, bs, us, ws, Ko.Start(l, two), Ko.Rel(two), Sk.goes(La.Kept.code(), Sk.Saved(), zn, Ko.Start(l, two), Ko.Rel(two), Jk.saved(l, two, zn, hl, ro, lo), {==})(Gr.U(l))(vs)(bs)(ws)(us)((ba, rl))(run))

def sized(+two: Nat, +vs: Xs(), +v: Mm.Buffers, +t: St.There(Kb.Six(two, vs), v), h: So.Sized(two, v)) -> So.Sized(two, Us(two, vs, v)):
  match h:
    case Tuple{+f, +z}:
      (f, Equal.trans(Mu(), Wr.Size(Us(two, vs, v), 0), Wr.Size(v, 0), Some{Gr.U(Ko.Size(two))}, St.after.size(Kb.Six(two, vs), v, 0, t), z))

def sim(+two: Nat, +vs: Xs(), +zs: Xs(), +v: Mm.Buffers, +t: St.There(Kb.Six(two, vs), v), +sv: So.Sized(two, v), +n9: {St.Not(Kb.Six(two, vs), 0, 9) == True{} : Bool}, +n6: {St.Not(Kb.Six(two, vs), 0, 6) == True{} : Bool}, +no: {So.Asks(zs) == False{} : Bool}, +st: Stay(vs, zs, v)) -> W.Sim(two, Us(two, vs, v), So.Out(two, zs, v)):
  +u = Us(two, vs, v)
  +su = {sized(two, vs, v, t, sv) : So.Sized(two, u)}
  (turn(Sl.Slice.size(two), two, vs, zs, v, no, t, sv, su, K.p2.fst(W.Words(Sl.Slice.size(two), So.Lk(two), u, So.Out(two, zs, u)), Sc.Shared.same(So.Out(two, zs, u), u), Ss.sim(two, zs, u, su, Ss.stands(two, zs, u, no, vals(two, vs, zs, v, t, n9, n6, st))))), shared(two, vs, zs, v, t, sv))

def ends(+g: N.Prog, +k: Nat, +cl: S.Cells, +vs: Xs(), +zs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +h: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), +s0: S.Control.is(v, 0, 0), +st: Stay(vs, zs, v), +rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), +sm: Sw.Small(N.Prog.two(g)), +vw: S.View.of(bs, 1n+k, N.Prog.two(g), v), q: Sv.Rests(N.Prog.two(g), 1n+k, zs), r: Ws.Runs(N.Prog.two(g), 1n+k, zs, bs)) -> Gives(g, k, cl, zs, bs, us):
  match q r:
    case Tuple{+r0, Tuple{+fr, Tuple{+ba, +no}}} Tuple{+y, +e}:
      +two = N.Prog.two(g)
      +zn = {Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}) : Zo.Zones()}
      +lo = {Jk.step(g, 1n+k, cl, Nil{}, Nil{}, Nil{}) : Jk.Low(1n+k, two, zn)}
      +f = Ws.fit(two, ro)
      +t = {Kb.there(two, vs, v, Kb.room(bs, two, 1n+k, v, sm, vw)) : St.There(Kb.Six(two, vs), v)}
      +sv = {Sv.sized(two, 1n+k, bs, v, f, vw) : So.Sized(two, v)}
      +se = Sv.sees(two, 1n+k, zs, bs, v, f, ba, vw)
      (y, (e, ((Us(two, vs, v), (So.Out(two, zs, v), ((K.p2.fst(S.View.of(us, 1n+k, two, Us(two, vs, v)), Sc.Kept(Ln.Start(1n+k, two), Sl.Slice.size(two), bs, us, 0), Kb.end(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, us, 0, h)), So.found(two, Gr.U(1n+k), zs, v, bs, Ko.Start(1n+k, two), 0, y, ((r0, sv), (fr, (s0, {==}))), se, e)),
          sim(two, vs, zs, v, t, sv, Eb.not.reg(two, vs, 9n, f, {==}), Eb.not.reg(two, vs, 6n, f, {==}), no, st)))),
        (bs, (bs, ((Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}}))), (kept(1n+k, two, zn, vs, bs, v, ws, us, hl, ro, lo, h), Sv.from(two, 1n+k, zn, zs, bs, y, v, hl, ro, lo, se, s0, rs, e))))))))

# LEMMA
def saves(+g: N.Prog, +k: Nat, +cl: S.Cells, +vs: Xs(), +zs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +us: Mm.Buffers, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +h: Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, us), +s0: S.Control.is(v, 0, 0), +st: Stay(vs, zs, v), +rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), p: K.P2(Sw.Small(N.Prog.two(g)), S.View.of(bs, 1n+k, N.Prog.two(g), v))) -> Gives(g, k, cl, zs, bs, us):
  match p:
    case Tuple{+sm, +vw}:
      +two = N.Prog.two(g)
      ends(g, k, cl, vs, zs, bs, v, ws, us, hl, ro, h, s0, st, rs, sm, vw, rs, Ws.runs(two, 1n+k, zs, bs, bs, v, Ws.fit(two, ro), self(bs), vw, s0, rs))
