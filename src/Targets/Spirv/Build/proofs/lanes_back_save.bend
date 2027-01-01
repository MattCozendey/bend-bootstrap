# The save of a lane that has turns again
# =======================================
#
# After the pass the memory c1 has the word 1 at the link 17 of the lane, and u has the 4 there that says it leaves; the other words are the same. La.Left.code is the save, and then the 4 comes back. LEMMA saves: it runs, and its end is as u, but for the words
# of ./lanes_ready_slice.bend. So the state between two lanes that holds at u holds there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ./lanes_steps.bend as T
import ../../Machine/proofs/cells.bend as Ce
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_gives_ran.bend as Ra
import ./lanes_gives_two.bend as Gt
import ./lanes_jumps.bend as J
import ./lanes_joins_keeps.bend as Jk
import ./lanes_kept_back.bend as Kb
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_ready_save.bend as Sv
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_sim.bend as Rs
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_ready_slice.bend as Ws
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_on.bend as So
import ./lanes_settle_writes.bend as Sz
import ./lanes_save_plain.bend as Sp
import ./lanes_waits_save.bend as Wa
import ./lanes_shows_pair.bend as Pa
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Ms() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# the link 17 of the lane l, in the memory
def L17(+two: Nat, +l: Nat) -> U32:
  U32.add(Ko.Start(l, two), Gt.Lk17(two))

# THE WORD j IS THE SAME, or it is the link 17
def One(+two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +j: U32) -> Data:
  Gc.Alt(Yes(U32.is_eq(j, L17(two, l))), {Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()})

def Slice(n: Nat, +two: Nat, +l: Nat, +u: Bs(), +c1: Bs()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(One(two, l, u, c1, U32.add(Ko.Start(l, two), Gr.U(p))), Slice(p, two, l, u, c1))

def All(n: Nat, +two: Nat, +l: Nat, +u: Bs(), +c1: Bs()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(One(two, l, u, c1, Gr.U(p)), All(p, two, l, u, c1))

def Passed(+two: Nat, +l: Nat, +u: Bs(), +c1: Bs()) -> Data:
  Gc.And(Gc.And({W.Size(u, 0) == W.Size(c1, 0) : Mu()}, Sc.Shared.same(u, c1)), Gc.And({Me.Read(c1, 0, L17(two, l)) == Some{1} : Mu()}, Gc.And(Slice(Ko.Size(two), two, l, u, c1), All(Sa.Long(u, 0), two, l, u, c1))))

# One word on the view
# --------------------

# v with x at the link 17
def With(+two: Nat, +x: U32, +v: Bs()) -> Bs():
  St.Do(v, 0, Gt.Lk17(two), x)

def At17(+two: Nat, +v: Bs()) -> Data:
  W.In(v, 0, Gt.Lk17(two))

def same.if(z: Bool, +two: Nat, +x: U32, +v: Bs(), +i: U32, +h: At17(two, v), +e: {U32.is_eq(Gt.Lk17(two), i) == z : Bool}) -> {Me.Read(With(two, x, v), 0, i) == Bool.pick(Mu(), z, Some{x}, Me.Read(v, 0, i)) : Mu()}:
  %e : {Me.Read(With(two, x, v), 0, i) == Bool.pick(Mu(), _, Some{x}, Me.Read(v, 0, i)) : Mu()}
  St.get.do(v, 0, Gt.Lk17(two), x, 0, i, h)

def not17(+two: Nat, +p: Nat, +ro: Re.Room(two), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +h: Not(Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 17n))) -> Not(U32.is_eq(Gt.Lk17(two), Gr.U(p))):
  No.eq.sym(Gr.U(p), Gt.Lk17(two), False{}, Ra.apart(two, p, ro, hp, h))

# a word of v that is not the link 17
def ctl(+two: Nat, +x: U32, +v: Bs(), +p: Nat, +y: U32, +ro: Re.Room(two), +i: At17(two, v), +hp: Gc.Le(1n+p, 128n), +h0: Not(Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 17n)), h: S.Control.is(v, Gr.U(p), y)) -> S.Control.is(With(two, x, v), Gr.U(p), y):
  Equal.trans(Mu(), Me.Read(With(two, x, v), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{y}, same.if(False{}, two, x, v, Gr.U(p), i, not17(two, p, ro, F.low(two, p, hp), h0)), h)

def link(+two: Nat, +x: U32, +v: Bs(), +q: Nat, +y: U32, +ro: Re.Room(two), +i: At17(two, v), +hq: Gc.Le(1n+q, 128n), +h0: Not(Nat.is_eq(q, 17n)), h: S.Link.is(v, two, Gr.U(q), y)) -> S.Link.is(With(two, x, v), two, Gr.U(q), y):
  +z = Sl.Slice.links(two)
  +j = {Gr.nat(z, q) : {Gr.U(Nat.add(z, q)) == U32.add(Gr.U(z), Gr.U(q)) : U32}}
  %j : {Me.Read(With(two, x, v), 0, _) == Some{y} : Mu()}
  Equal.trans(Mu(), Me.Read(With(two, x, v), 0, Gr.U(Nat.add(z, q))), Me.Read(v, 0, Gr.U(Nat.add(z, q))), Some{y}, same.if(False{}, two, x, v, Gr.U(Nat.add(z, q)), i, not17(two, Nat.add(z, q), ro, Sl.link.word(two, q, hq), (%Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : Not(Nat.is_eq(_, 17n)); h0))),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), j) : {Me.Read(v, 0, _) == Some{y} : Mu()}; h))

def vals(+two: Nat, +zs: Xs(), +x: U32, +v: Bs(), +ro: Re.Room(two), +i: At17(two, v), h: Sv.Has(two, zs, v)) -> Sv.Has(two, zs, With(two, x, v)):
  match h:
    case Tuple{Tuple{+a, Tuple{+c, Tuple{+d, +e}}}, Tuple{+m1, Tuple{+g, Tuple{+m2, Tuple{+m3, +m}}}}}:
      ((link(two, x, v, 44n, T.D(zs, G.Fc()), ro, i, {==}, {==}, a), (link(two, x, v, 21n, T.D(zs, G.Join()), ro, i, {==}, {==}, c), (link(two, x, v, 20n, T.D(zs, G.Ent()), ro, i, {==}, {==}, d), link(two, x, v, 45n, T.D(zs, G.Ripe()), ro, i, {==}, {==}, e)))),
        (ctl(two, x, v, 10n, T.D(zs, Ma.Acc()), ro, i, {==}, {==}, m1), (ctl(two, x, v, 9n, T.D(zs, Ma.Sp()), ro, i, {==}, {==}, g), (ctl(two, x, v, 8n, T.D(zs, Ma.Alt()), ro, i, {==}, {==}, m2), (ctl(two, x, v, 7n, T.D(zs, Ma.Fp()), ro, i, {==}, {==}, m3), ctl(two, x, v, 6n, T.D(zs, Ma.Pc()), ro, i, {==}, {==}, m))))))

def in17(+two: Nat, +v: Bs(), +s: So.Sized(two, v)) -> At17(two, v):
  So.link.at(two, v, 17n, s, {==})

def write(+two: Nat, +x: U32, +v: Bs(), +i: At17(two, v)) -> {Me.Write(v, 0, Gt.Lk17(two), x) == Some{With(two, x, v)} : Maybe<&2, Bs()>}:
  St.do.is(v, 0, Gt.Lk17(two), x, i)

def shared(+two: Nat, +x: U32, +v: Bs(), +i: At17(two, v)) -> Sc.Shared.same(With(two, x, v), v):
  +w = write(two, x, v, i)
  (Sc.buffer.keep(v, 0, Gt.Lk17(two), x, With(two, x, v), 1, {==}, w), (Sc.buffer.keep(v, 0, Gt.Lk17(two), x, With(two, x, v), 2, {==}, w), Sc.buffer.keep(v, 0, Gt.Lk17(two), x, With(two, x, v), 3, {==}, w)))

def back(+u: Bs(), +v: Bs(), h: Sc.Shared.same(u, v)) -> Sc.Shared.same(v, u):
  match h:
    case Tuple{+a, Tuple{+b, +c}}:
      (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), a), (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(v, 3), c)))

# What the lane sees after the pass
# ---------------------------------

# the word a of the slice is the link 17 of the memory: then it is the link 17
def same17(+s: U32, +a: U32, +b: U32, h: {U32.is_eq(U32.add(s, a), U32.add(s, b)) == True{} : Bool}) -> {a == b : U32}:
  Ce.near.eq(s, a, b, No.eq.of(U32.add(s, a), U32.add(s, b), h))

def view.word(z: Bool, +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +v: Bs(), +p: Nat, +i: At17(two, v), +h1: {Me.Read(c1, 0, L17(two, l)) == Some{1} : Mu()}, +vu: {Me.Read(v, 0, Gr.U(p)) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}, +e: {U32.is_eq(Gt.Lk17(two), Gr.U(p)) == z : Bool}, o: One(two, l, u, c1, U32.add(Ko.Start(l, two), Gr.U(p)))) -> {Me.Read(With(two, 1, v), 0, Gr.U(p)) == Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  match z o:
    case True{} _:
      +q = {No.eq.of(Gt.Lk17(two), Gr.U(p), e) : {Gt.Lk17(two) == Gr.U(p) : U32}}
      Equal.trans(Mu(), Me.Read(With(two, 1, v), 0, Gr.U(p)), Some{1}, Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), same.if(True{}, two, 1, v, Gr.U(p), i, e), Equal.sym(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Some{1}, (%q : {Me.Read(c1, 0, U32.add(Ko.Start(l, two), _)) == Some{1} : Mu()}; h1)))
    case False{} Inl{+y}:
      +q = {same17(Ko.Start(l, two), Gr.U(p), Gt.Lk17(two), y) : {Gr.U(p) == Gt.Lk17(two) : U32}}
      K.ft({Me.Read(With(two, 1, v), 0, Gr.U(p)) == Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}, Equal.trans(Bool, True{}, U32.is_eq(Gt.Lk17(two), Gr.U(p)), False{}, (%Equal.sym(U32, Gr.U(p), Gt.Lk17(two), q) : {True{} == U32.is_eq(Gt.Lk17(two), _) : Bool}; Equal.sym(Bool, U32.is_eq(Gt.Lk17(two), Gt.Lk17(two)), True{}, No.eq.same(Gt.Lk17(two)))), e))
    case False{} Inr{+y}:
      Equal.trans(Mu(), Me.Read(With(two, 1, v), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), same.if(False{}, two, 1, v, Gr.U(p), i, e), Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), vu, Equal.sym(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), y)))

def view.words(n: Nat, +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +v: Bs(), +i: At17(two, v), +h1: {Me.Read(c1, 0, L17(two, l)) == Some{1} : Mu()}, +vu: S.View.of(u, l, two, v), +hn: Gc.Le(n, Ko.Size(two)), o: Slice(n, two, l, u, c1)) -> Sc.Words.same(n, With(two, 1, v), c1, Ko.Start(l, two)):
  match n o:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, rest}:
      (view.word(U32.is_eq(Gt.Lk17(two), Gr.U(p)), two, l, u, c1, v, p, i, h1, Kb.in.view(v, u, l, two, p, K.le.lt(p, Sl.Slice.size(two), hn), vu), {==}, a), view.words(p, two, l, u, c1, v, i, h1, vu, K.le.trans(p, 1n+p, Ko.Size(two), K.le.succ(p, p, K.le.refl(p)), hn), rest))

def view(+two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +v: Bs(), +s: So.Sized(two, v), +vu: S.View.of(u, l, two, v), h: Passed(two, l, u, c1)) -> S.View.of(c1, l, two, With(two, 1, v)):
  match vu h:
    case Tuple{+w, Tuple{+z, +o}} Tuple{Tuple{_, +sh}, Tuple{+h1, Tuple{+sl, _}}}:
      +i = {in17(two, v, s) : At17(two, v)}
      (view.words(Ko.Size(two), two, l, u, c1, v, i, h1, (w, (z, o)), K.le.refl(Ko.Size(two)), sl), (Equal.trans(Mu(), W.Size(With(two, 1, v), 0), W.Size(v, 0), Some{Gr.U(Ko.Size(two))}, St.do.size(v, 0, Gt.Lk17(two), 1, 0, i), z), Sv.shared.then(With(two, 1, v), v, c1, shared(two, 1, v, i), Sv.shared.then(v, u, c1, o, sh))))

# The end of the code
# -------------------

def Four() -> Sh.Code:
  G.Hold(G.K(17), G.K(4), Ma.End())

def four(+two: Nat, +zs: Xs(), +v: Bs(), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(two)), +i: At17(two, v)) -> J.Runs(Four(), zs, v, zs, With(two, 4, v)):
  %Equal.sym(Mu(), Me.At(U32, zs, G.Rel(), 0), Some{Ko.Rel(two)}, hr) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Some{17}, d => Me.Bin.eval(Sh.Bin.add{}, c, d))), +j => Maybe.bind(&2, U32, Me.St, Some{4}, x => Maybe.bind(&2, Bs(), Me.St, Me.Write(v, 0, j, x), cs => Me.Code.run(Ma.End(), 0, 0, 0, zs, cs)))) == Some{Me.St{zs, With(two, 4, v)}} : Ms()}
  %Equal.sym(Maybe<&2, Bs()>, Me.Write(v, 0, Gt.Lk17(two), 4), Some{With(two, 4, v)}, write(two, 4, v, i)) : {Maybe.bind(&2, Bs(), Me.St, _, cs => Me.Code.run(Ma.End(), 0, 0, 0, zs, cs)) == Some{Me.St{zs, With(two, 4, v)}} : Ms()}
  {==}

def wrote.of(m: Maybe<&2, Bs()>, +zs: Xs(), +w: Bs(), h: {Maybe.bind(&2, Bs(), Me.St, m, cs => Some{Me.St{zs, cs}}) == Some{Me.St{zs, w}} : Ms()}) -> {m == Some{w} : Maybe<&2, Bs()>}:
  match m:
    case None{}:
      K.none.some(Me.St, {None{} == Some{w} : Maybe<&2, Bs()>}, Me.St{zs, w}, h)
    case Some{+ds}:
      Equal.cong(Bs(), Maybe<&2, Bs()>, x => Some{x}, ds, w, Equal.cong(Me.St, Bs(), z => C.St.bs(z), Me.St{zs, ds}, Me.St{zs, w}, K.some.inj(Me.St, Me.St{zs, ds}, Me.St{zs, w}, h)))

# on the memory
def real(+two: Nat, +l: Nat, +n: U32, +zs: Xs(), +w1: Bs(), +w: Bs(), +hb: Sc.Based(zs, Ko.Start(l, two)), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(two)), h: {La.Does(Four(), n, Me.St{zs, w1}) == Some{Me.St{zs, w}} : Ms()}) -> {Me.Write(w1, 0, L17(two, l), 4) == Some{w} : Maybe<&2, Bs()>}:
  +r = {(%hr : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Me.At(U32, zs, G.Base(), 0), +c => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +c2 => Maybe.bind(&2, U32, U32, Some{17}, d => Me.Bin.eval(Sh.Bin.add{}, c2, d))), d => Me.Bin.eval(Sh.Bin.add{}, c, d))), +j => Maybe.bind(&2, U32, Me.St, Some{4}, x => Maybe.bind(&2, Bs(), Me.St, Me.Write(w1, 0, j, x), cs => Me.Code.run(Ma.End(), n, 0, 0, zs, cs)))) == Some{Me.St{zs, w}} : Ms()}; h) :
    {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Me.At(U32, zs, G.Base(), 0), +c => Some{U32.add(c, Gt.Lk17(two))}), +j => Maybe.bind(&2, Bs(), Me.St, Me.Write(w1, 0, j, 4), cs => Some{Me.St{zs, cs}})) == Some{Me.St{zs, w}} : Ms()}}
  wrote.of(Me.Write(w1, 0, L17(two, l), 4), zs, w, (%hb : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, +c => Some{U32.add(c, Gt.Lk17(two))}), +j => Maybe.bind(&2, Bs(), Me.St, Me.Write(w1, 0, j, 4), cs => Some{Me.St{zs, cs}})) == Some{Me.St{zs, w}} : Ms()}; r))

# The words of the end
# --------------------

def out.word(z: Bool, +two: Nat, +v: Bs(), +o: Bs(), +p: Nat, +i: At17(two, v), +i2: At17(two, o), +l4: S.Link.is(v, two, 17, 4), +e: {U32.is_eq(Gt.Lk17(two), Gr.U(p)) == z : Bool}, h: Ws.One.sim(Sl.Slice.links(two), With(two, 1, v), o, p)) -> Ws.One.sim(Sl.Slice.links(two), v, With(two, 4, o), p):
  match z h:
    case True{} _:
      Inr{Equal.trans(Mu(), Me.Read(With(two, 4, o), 0, Gr.U(p)), Some{4}, Me.Read(v, 0, Gr.U(p)), same.if(True{}, two, 4, o, Gr.U(p), i2, e), Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Some{4}, (%No.eq.of(Gt.Lk17(two), Gr.U(p), e) : {Me.Read(v, 0, _) == Some{4} : Mu()}; l4)))}
    case False{} Inl{+a}:
      Inl{a}
    case False{} Inr{+a}:
      Inr{Equal.trans(Mu(), Me.Read(With(two, 4, o), 0, Gr.U(p)), Me.Read(o, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), same.if(False{}, two, 4, o, Gr.U(p), i2, e), Equal.trans(Mu(), Me.Read(o, 0, Gr.U(p)), Me.Read(With(two, 1, v), 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), a, same.if(False{}, two, 1, v, Gr.U(p), i, e)))}

def out.words(n: Nat, +two: Nat, +v: Bs(), +o: Bs(), +i: At17(two, v), +i2: At17(two, o), +l4: S.Link.is(v, two, 17, 4), h: Ws.Words(n, Sl.Slice.links(two), With(two, 1, v), o)) -> Ws.Words(n, Sl.Slice.links(two), v, With(two, 4, o)):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (out.word(U32.is_eq(Gt.Lk17(two), Gr.U(p)), two, v, o, p, i, i2, l4, {==}, a), out.words(p, two, v, o, i, i2, l4, rest))

def sim(+two: Nat, +v: Bs(), +o: Bs(), +i: At17(two, v), +i2: At17(two, o), +l4: S.Link.is(v, two, 17, 4), h: Ws.Sim(two, With(two, 1, v), o)) -> Ws.Sim(two, v, With(two, 4, o)):
  match h:
    case Tuple{+w, +s}:
      (out.words(Sl.Slice.size(two), two, v, o, i, i2, l4, w), Sv.shared.then(With(two, 4, o), o, v, shared(two, 4, o, i2), Sv.shared.then(o, With(two, 1, v), v, s, shared(two, 1, v, i))))

# a word of control, in the memory
def real.at(z: Bool, +zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +w1: Bs(), +w: Bs(), +j: U32, +n: Not(Tt.Writes(zn, 0, j)), +f: Sa.From(zn, c1, w1), +u4: {Me.Read(u, 0, L17(two, l)) == Some{4} : Mu()}, +wr: {Me.Write(w1, 0, L17(two, l), 4) == Some{w} : Maybe<&2, Bs()>}, +e: {U32.is_eq(j, L17(two, l)) == z : Bool}, o: One(two, l, u, c1, j)) -> {Me.Read(u, 0, j) == Me.Read(w, 0, j) : Mu()}:
  match z o:
    case True{} _:
      %Equal.sym(U32, j, L17(two, l), No.eq.of(j, L17(two, l), e)) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(u, 0, L17(two, l)), Some{4}, Me.Read(w, 0, L17(two, l)), u4, Equal.sym(Mu(), Me.Read(w, 0, L17(two, l)), Some{4}, W.there(w1, 0, L17(two, l), 4, w, wr)))
    case False{} Inl{+a}:
      K.ft({Me.Read(u, 0, j) == Me.Read(w, 0, j) : Mu()}, Equal.trans(Bool, True{}, U32.is_eq(j, L17(two, l)), False{}, Equal.sym(Bool, U32.is_eq(j, L17(two, l)), True{}, a), e))
    case False{} Inr{+a}:
      Equal.trans(Mu(), Me.Read(u, 0, j), Me.Read(c1, 0, j), Me.Read(w, 0, j), Equal.sym(Mu(), Me.Read(c1, 0, j), Me.Read(u, 0, j), a), Equal.trans(Mu(), Me.Read(c1, 0, j), Me.Read(w1, 0, j), Me.Read(w, 0, j), Equal.sym(Mu(), Me.Read(w1, 0, j), Me.Read(c1, 0, j), Sz.read.of(zn, c1, w1, j, n, f)),
        Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(w1, 0, j), W.other(w1, 0, L17(two, l), 4, w, 0, j, wr, (%Equal.sym(Bool, U32.is_eq(j, L17(two, l)), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==})))))

def real.if(q: Bool, +zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +w1: Bs(), +w: Bs(), +j: U32, +e: {Tt.Writes(zn, 0, j) == q : Bool}, +f: Sa.From(zn, c1, w1), +u4: {Me.Read(u, 0, L17(two, l)) == Some{4} : Mu()}, +wr: {Me.Write(w1, 0, L17(two, l), 4) == Some{w} : Maybe<&2, Bs()>}, +o: One(two, l, u, c1, j)) -> Gc.Alt({Tt.Writes(zn, 0, j) == True{} : Bool}, {Me.Read(u, 0, j) == Me.Read(w, 0, j) : Mu()}):
  match q:
    case True{}:
      Inl{e}
    case False{}:
      Inr{real.at(U32.is_eq(j, L17(two, l)), zn, two, l, u, c1, w1, w, j, e, f, u4, wr, {==}, o)}

def real.words(n: Nat, +zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +w1: Bs(), +w: Bs(), +f: Sa.From(zn, c1, w1), +u4: {Me.Read(u, 0, L17(two, l)) == Some{4} : Mu()}, +wr: {Me.Write(w1, 0, L17(two, l), 4) == Some{w} : Maybe<&2, Bs()>}, o: All(n, two, l, u, c1)) -> Sa.Words.but(n, zn, u, w, 0):
  match n o:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+a, rest}:
      (real.if(Tt.Writes(zn, 0, Gr.U(p)), zn, two, l, u, c1, w1, w, Gr.U(p), {==}, f, u4, wr, a), real.words(p, zn, two, l, u, c1, w1, w, f, u4, wr, rest))

def like(+zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Bs(), +c1: Bs(), +w1: Bs(), +w: Bs(), +on: Yes(Sa.Zones.on(zn, 0)), +f: Sa.From(zn, c1, w1), +u4: {Me.Read(u, 0, L17(two, l)) == Some{4} : Mu()}, +wr: {Me.Write(w1, 0, L17(two, l), 4) == Some{w} : Maybe<&2, Bs()>}, +sz: {W.Size(w, 0) == W.Size(c1, 0) : Mu()}, sh: Sc.Shared.same(u, w), h: Passed(two, l, u, c1)) -> Sa.Like(zn, u, w):
  match sh h:
    case Tuple{+a, Tuple{+b, +c}} Tuple{Tuple{+z, _}, Tuple{_, Tuple{_, +al}}}:
      (Inr{(on, (Equal.trans(Mu(), W.Size(u, 0), W.Size(c1, 0), W.Size(w, 0), z, Equal.sym(Mu(), W.Size(w, 0), W.Size(c1, 0), sz)), real.words(Sa.Long(u, 0), zn, two, l, u, c1, w1, w, f, u4, wr, al)))}, (Inl{a}, (Inl{b}, Inl{c})))

# The whole
# ---------

def vars.same(+two: Nat, +zs: Xs(), +v: Bs(), +no: Not(So.Asks(zs))) -> {So.Out.vars(two, zs, v) == zs : Xs()}:
  %Equal.sym(Bool, So.Over(two, zs, v), False{}, Sv.over(two, zs, v, no)) : {Le.Puts(Sp.Fc.vars(_, T.D(zs, G.Fc()), Nil{}), zs) == zs : Xs()}
  {==}

def Saves(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Bs(), +c1: Bs()) -> Data:
  Hp.Ex(Me.St, y => Gc.And({La.Does(La.Left.code(), Gr.U(1n+k), Me.St{zs, c1}) == Some{y} : Ms()}, Gc.And(Mv.Moved(N.Prog.two(g), 1n+k, T.D(zs, G.Ready()), u, C.St.bs(y)), F.Keep(g, k, cl, u, C.St.bs(y)))))

def seen(+two: Nat, +l: Nat, +zs: Xs(), +o: Bs(), +w: Bs(), h: V.Sees(zs, o, w, Ko.Start(l, two), Ko.Size(two))) -> S.View.of(w, l, two, o):
  match h:
    case Tuple{_, Tuple{_, +a}}:
      a

def shared.of(+two: Nat, +l: Nat, +u: Bs(), +v: Bs(), h: S.View.of(u, l, two, v)) -> Sc.Shared.same(v, u):
  match h:
    case Tuple{_, Tuple{_, +a}}:
      a

def end(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Bs(), +c1: Bs(), +v: Bs(), +o: Bs(), +w1: Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +l4: S.Link.is(v, N.Prog.two(g), 17, 4), +pa: Passed(N.Prog.two(g), 1n+k, u, c1), +i: At17(N.Prog.two(g), v), +i2: At17(N.Prog.two(g), o), +hb: Sc.Based(zs, Ko.Start(1n+k, N.Prog.two(g))), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(N.Prog.two(g))), +lo: S.Link.is(o, N.Prog.two(g), G.At.ready(), T.D(zs, G.Ready())), +sm: Ws.Sim(N.Prog.two(g), With(N.Prog.two(g), 1, v), o),
  +f: Sa.From(Re.Zones(g, 1n+k, cl, Nil{}, Nil{}, Nil{}), c1, w1), +e1: {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{zs, c1}) == Some{Me.St{zs, w1}} : Ms()}, h: V.Ended(Four(), Gr.U(1n+k), zs, w1, zs, With(N.Prog.two(g), 4, o), Ko.Start(1n+k, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Saves(g, k, cl, zs, u, c1):
  match h:
    case Tuple{+w, Tuple{+e2, +se}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +x = With(two, 4, o)
      +vx = {seen(two, l, zs, x, w, se) : S.View.of(w, l, two, x)}
      +s4 = {sim(two, v, o, i, i2, l4, sm) : Ws.Sim(two, v, x)}
      +e = {Pa.does.seq(La.Save.code(), Four(), Gr.U(l), zs, c1, zs, w1, zs, w, e1, e2) : {La.Does(La.Left.code(), Gr.U(l), Me.St{zs, c1}) == Some{Me.St{zs, w}} : Ms()}}
      +j = {Gr.nat(Sl.Slice.links(two), 17n) : {Gr.U(Nat.add(Sl.Slice.links(two), 17n)) == Gt.Lk17(two) : U32}}
      +u4 = {(%j : {Me.Read(u, 0, U32.add(Ko.Start(l, two), _)) == Some{4} : Mu()}; Equal.trans(Mu(), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(Nat.add(Sl.Slice.links(two), 17n)))), Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 17n))), Some{4},
        Equal.sym(Mu(), Me.Read(v, 0, Gr.U(Nat.add(Sl.Slice.links(two), 17n))), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(Nat.add(Sl.Slice.links(two), 17n)))), Kb.in.view(v, u, l, two, Nat.add(Sl.Slice.links(two), 17n), K.le.lt(Nat.add(Sl.Slice.links(two), 17n), Sl.Slice.size(two), Sl.link.word(two, 17n, {==})), vu)),
          (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), 17n)), Gt.Lk17(two), j) : {Me.Read(v, 0, _) == Some{4} : Mu()}; l4))) : {Me.Read(u, 0, L17(two, l)) == Some{4} : Mu()}}
      +zn = Re.Zones(g, l, cl, Nil{}, Nil{}, Nil{})
      (Me.St{zs, w}, (e, ((v, (x, ((vu, vx), (s4, link(two, 4, o, 103n, T.D(zs, G.Ready()), ro, i2, {==}, {==}, lo))))), (u, (w, (like(zn, two, l, u, c1, w1, w, {==}, f, u4, real(two, l, Gr.U(l), zs, w1, w, hb, hr, e2), Pu.sizes(G.Group.slice(La.Left.code()), 0, Gr.U(l), 0, zs, c1, zs, w, e),
        Sv.shared.then(u, v, w, back(v, u, shared.of(two, l, u, v, vu)), Sv.shared.then(v, x, w, back(x, v, K.p2.snd(Ws.Words(Sl.Slice.size(two), Sl.Slice.links(two), v, x), Sc.Shared.same(x, v), s4)), shared.of(two, l, w, x, vx))), pa), (Pl.from.none(zn, u), Pl.from.none(zn, w))))))))

def saved(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Bs(), +c1: Bs(), +v: Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +l4: S.Link.is(v, N.Prog.two(g), 17, 4), +pa: Passed(N.Prog.two(g), 1n+k, u, c1), +i: At17(N.Prog.two(g), v), +f: {Nm.fits(Nu.n30(), Ko.Size(N.Prog.two(g))) == True{} : Bool}, +s1: S.Control.is(With(N.Prog.two(g), 1, v), 0, 0), +se: V.Sees(zs, With(N.Prog.two(g), 1, v), c1, Ko.Start(1n+k, N.Prog.two(g)), Ko.Size(N.Prog.two(g))),
  +sm: Ws.Sim(N.Prog.two(g), With(N.Prog.two(g), 1, v), So.Out(N.Prog.two(g), zs, With(N.Prog.two(g), 1, v))), +hb: Sc.Based(zs, Ko.Start(1n+k, N.Prog.two(g))), +hr: S.Vars.has(zs, G.Rel(), Ko.Rel(N.Prog.two(g))), +rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), h: V.Ended(La.Save.code(), Gr.U(1n+k), zs, c1, zs, So.Out(N.Prog.two(g), zs, With(N.Prog.two(g), 1, v)), Ko.Start(1n+k, N.Prog.two(g)), Ko.Size(N.Prog.two(g)))) -> Saves(g, k, cl, zs, u, c1):
  match h:
    case Tuple{+w1, Tuple{+e1, +so}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +v1 = With(two, 1, v)
      +o = So.Out(two, zs, v1)
      +i2 = {in17(two, o, Sv.sized(two, l, w1, o, f, seen(two, l, zs, o, w1, so))) : At17(two, o)}
      end(g, k, cl, zs, u, c1, v, o, w1, hl, ro, vu, l4, pa, i, i2, hb, hr, Ns.six.ready(two, zs, v1, Ns.written(two, zs, v1, Sv.sized(two, l, c1, v1, f, seen(two, l, zs, v1, c1, se)))), sm, Sv.from(two, l, Re.Zones(g, l, cl, Nil{}, Nil{}, Nil{}), zs, c1, Me.St{zs, w1}, v1, hl, ro, Jk.step(g, l, cl, Nil{}, Nil{}, Nil{}), se, s1, rs, e1), e1,
        V.does(Four(), Gr.U(l), zs, o, w1, zs, With(two, 4, o), Ko.Start(l, two), Ko.Size(two), {==}, so, four(two, zs, o, hr, i2)))

def starts(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Bs(), +c1: Bs(), +v: Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +l4: S.Link.is(v, N.Prog.two(g), 17, 4), +hv: Sv.Has(N.Prog.two(g), zs, v), +rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), h: Sv.Rests(N.Prog.two(g), 1n+k, zs), +pa: Passed(N.Prog.two(g), 1n+k, u, c1)) -> Saves(g, k, cl, zs, u, c1):
  match h:
    case Tuple{+r, Tuple{Tuple{+fa, +rl}, Tuple{+ba, +no}}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +v1 = With(two, 1, v)
      +f = Wa.fit(two, ro)
      +sz = {Sv.sized(two, l, u, v, f, vu) : So.Sized(two, v)}
      +i = {in17(two, v, sz) : At17(two, v)}
      +v2 = {view(two, l, u, c1, v, sz, vu, pa) : S.View.of(c1, l, two, v1)}
      +z1 = {Sv.sized(two, l, c1, v1, f, v2) : So.Sized(two, v1)}
      +s1 = {ctl(two, 1, v, 0n, 0, ro, i, {==}, {==}, s0) : S.Control.is(v1, 0, 0)}
      +se = {Sv.sees(two, l, zs, c1, v1, f, ba, v2) : V.Sees(zs, v1, c1, Ko.Start(l, two), Ko.Size(two))}
      saved(g, k, cl, zs, u, c1, v, hl, ro, vu, l4, pa, i, f, s1, se, Rs.sim(two, zs, v1, z1, Sv.stands(two, zs, v1, no, vals(two, zs, 1, v, ro, i, hv))), ba, rl, rs,
        (%vars.same(two, zs, v1, no) : V.Ended(La.Save.code(), Gr.U(l), zs, c1, _, So.Out(two, zs, v1), Ko.Start(l, two), Ko.Size(two)); So.saves(two, Gr.U(l), zs, v1, c1, Ko.Start(l, two), 0, ((r, z1), ((fa, rl), (s1, {==}))), se)))

# LEMMA
def saves(+g: N.Prog, +k: Nat, +cl: S.Cells, +zs: Xs(), +u: Bs(), +c1: Bs(), +v: Bs(), +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +vu: S.View.of(u, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +l4: S.Link.is(v, N.Prog.two(g), 17, 4), +hv: Sv.Has(N.Prog.two(g), zs, v), +rs: Sv.Rests(N.Prog.two(g), 1n+k, zs), +pa: Passed(N.Prog.two(g), 1n+k, u, c1)) -> Saves(g, k, cl, zs, u, c1):
  starts(g, k, cl, zs, u, c1, v, hl, ro, vu, s0, l4, hv, rs, rs, pa)
