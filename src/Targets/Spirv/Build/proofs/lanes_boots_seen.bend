# What the first lane knows of its entries and of the arrays, before the first call of a turn
# ===========================================================================================
#
# L.Works of ./lanes_lane.bend asks for more than Idle of ./lanes_boots.bend: that Top ran some passes ago and would change nothing now, the pages of a helper, and whether there are arrays. It is so after the start of a dispatch in which the
# program has registers. LEMMA seeing: the turns before the call keep it, as Tops.stay of ./lanes_boots.bend says of each one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_lane.bend as L

def Vs() -> Data:
  List<&2, U32>

def All(+vs: Vs(), +more: Vs()) -> Vs():
  List.append(&2, U32, vs, more)

# The pages of a helper, by its class
def Piece(+two: Nat, +zs: Vs(), +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, c => Gc.And(S.Link.is(u, two, G.At.class(), c), S.Vars.has(zs, G.Piece(), O.Right(G.Helper.pages(), U32.to_nat(U32.and(c, 31))))))

def Flat(+zs: Vs(), +u: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(u, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(S.Vars.has(zs, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))

def Seen(+two: Nat, +zs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Vars.has(zs, G.Ready(), 0), Gc.And(S.Vars.has(zs, G.Allowed(), 0), S.Vars.has(zs, G.Phase(), 0))), Gc.And(Gc.And(Piece(two, zs, u), Flat(zs, u)), L.Watches(0, Me.St{zs, cs})))

# only when the program has its input, and the registers were there when the dispatch began
def Seeing(o: B.Says, +two: Nat, +zs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match o:
    case B.Says.has{}:
      Gc.Alt(S.Control.is(u, G.Reg.start(), 0), Seen(two, zs, u, cs))
    case _:
      Unit

# Some turns
# ----------

def at.same(+vs: Vs(), +more: Vs(), +ws: Vs(), +ys: Vs(), +i: U32, +x: U32, +f: Gt.Full(vs), +g: Gt.Full(ws), +n: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}, +e: B.Own.same(more, ys, i), +h: S.Vars.has(All(vs, more), i, x)) -> S.Vars.has(All(ws, ys), i, x):
  +a = Gt.at.past(vs, more, i, 0, Gt.has.full(vs, i, f, n))
  Gt.own(ws, ys, i, x, g, n, Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, i, Ma.Vars.count()), Me.At(U32, more, i, Ma.Vars.count()), Some{x}, e,
    (%Gt.past.full(vs, f) : {Me.At(U32, more, i, _) == Some{x} : Maybe<&2, U32>}; (%a : {_ == Some{x} : Maybe<&2, U32>}; h))))

def append(a: Nat, +b: Nat, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +p: L.Passes(a, n, x, y), +q: L.Passes(b, n, y, z)) -> L.Passes(Nat.add(a, b), n, x, z):
  match a p:
    case 0n +e:
      %Equal.sym(Me.St, x, y, e) : L.Passes(b, n, _, z)
      q
    case 1n++a Tuple{+u, Tuple{+g, +p}}:
      (u, (g, append(a, b, n, u, y, z, p, q)))

# y, x, z: some passes ago, now, and some passes after that
def same.both(+y: Me.St, +x: Me.St, +z: Me.St, +i: U32, +a: U32, +hx: L.Var(x, i, a), +hz: L.Var(z, i, a), h: L.Same.var(y, x, i)) -> L.Same.var(y, z, i):
  match h:
    case Tuple{+b, Tuple{+p, +q}}:
      (b, (p, (%K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, C.St.vs(x), i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(x), i, 0), Some{a}, hx), q)) : L.Var(z, i, _); hz)))

def same.on(+y: Me.St, +vs: Vs(), +more: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ys: Vs(), +ds: Mm.Buffers, +i: U32, +f: Gt.Full(vs), +g: Gt.Full(ws), +n: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}, +e: B.Own.same(more, ys, i), h: L.Same.var(y, Me.St{All(vs, more), cs}, i)) -> L.Same.var(y, Me.St{All(ws, ys), ds}, i):
  match h:
    case Tuple{+b, Tuple{+p, +q}}:
      (b, (p, at.same(vs, more, ws, ys, i, b, f, g, n, e, q)))

def watches(+j: Nat, +vs: Vs(), +more: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ys: Vs(), +ds: Mm.Buffers, +f: Gt.Full(vs), +g: Gt.Full(ws), +e1: B.Own.is(more, G.Ent(), 0), +c1: B.Own.is(more, G.Fc(), 0), +e2: B.Own.is(ys, G.Ent(), 0), +c2: B.Own.is(ys, G.Fc(), 0),
  +wa: B.Own.same(more, ys, G.Watch()), +ph: B.Own.same(more, ys, G.Phase()), +ps: L.Passes(j, 0, Me.St{All(vs, more), cs}, Me.St{All(ws, ys), ds}), h: L.Watches(0, Me.St{All(vs, more), cs})) -> L.Watches(0, Me.St{All(ws, ys), ds}):
  match h:
    case Tuple{+k, Tuple{+y, Tuple{+p, Tuple{+t, Tuple{a, Tuple{b, Tuple{c, d}}}}}}}:
      +x = {Me.St{All(vs, more), cs} : Me.St}
      +z = {Me.St{All(ws, ys), ds} : Me.St}
      (Nat.add(k, j), (y, (append(k, j, 0, y, x, z, p, ps), (t, (same.both(y, x, z, G.Ent(), 0, Gt.own(vs, more, G.Ent(), 0, f, {==}, e1), Gt.own(ws, ys, G.Ent(), 0, g, {==}, e2), a), (same.both(y, x, z, G.Fc(), 0, Gt.own(vs, more, G.Fc(), 0, f, {==}, c1), Gt.own(ws, ys, G.Fc(), 0, g, {==}, c2), b),
        (same.on(y, vs, more, cs, ws, ys, ds, G.Watch(), f, g, {==}, wa, c), same.on(y, vs, more, cs, ws, ys, ds, G.Phase(), f, g, {==}, ph, d))))))))

def flat(+vs: Vs(), +more: Vs(), +u: Mm.Buffers, +ws: Vs(), +ys: Vs(), +w: Mm.Buffers, +f: Gt.Full(vs), +g: Gt.Full(ws), s: B.Flat.stay(more, u, ys, w), h: Flat(All(vs, more), u)) -> Flat(All(ws, ys), w):
  match s h:
    case Inl{+e} _:
      Inr{(1, (Gt.own(ws, ys, G.Flat(), 1, g, {==}, e), {==}))}
    case Inr{Tuple{_, +r}} Inl{+z}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(w, 2, 0), Me.Read(u, 2, 0), Some{0}, r, z)}
    case Inr{Tuple{+e, _}} Inr{Tuple{+x, Tuple{+v, +n}}}:
      Inr{(x, (at.same(vs, more, ws, ys, G.Flat(), x, f, g, {==}, e, v), n))}

def piece(+two: Nat, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +ws: Vs(), +ys: Vs(), +w: Mm.Buffers, +f: Gt.Full(vs), +g: Gt.Full(ws), +e: B.Own.same(more, ys, G.Piece()), cl: @+c: U32 -> S.Link.is(u, two, G.At.class(), c) -> S.Link.is(w, two, G.At.class(), c), h: Piece(two, All(vs, more), u)) -> Piece(two, All(ws, ys), w):
  match h:
    case Tuple{+c, Tuple{l, +v}}:
      (c, (cl(c)(l), at.same(vs, more, ws, ys, G.Piece(), O.Right(G.Helper.pages(), U32.to_nat(U32.and(c, 31))), f, g, {==}, e, v)))

def no.regs(+u: Mm.Buffers, +a: U32, +h: S.Control.is(u, G.Reg.start(), a), +n: {U32.is_eq(a, 0) == False{} : Bool}, +z: S.Control.is(u, G.Reg.start(), 0)) -> {False{} == True{} : Bool}:
  +e = K.some.inj(U32, a, 0, Equal.trans(Maybe<&2, U32>, Some{a}, Me.Read(u, 0, G.Reg.start()), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, G.Reg.start()), Some{a}, h), z))
  Equal.sym(Bool, True{}, False{}, (%e : {U32.is_eq(_, 0) == False{} : Bool}; n))

# LEMMA. j passes, which are turns as Tops.stay says
def seeing(o: B.Says, +two: Nat, +j: Nat, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ys: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +f: Gt.Full(vs), +g: Gt.Full(ws), +e1: B.Own.is(more, G.Ent(), 0), +c1: B.Own.is(more, G.Fc(), 0), +e2: B.Own.is(ys, G.Ent(), 0), +c2: B.Own.is(ys, G.Fc(), 0),
  cl: @+c: U32 -> S.Link.is(u, two, G.At.class(), c) -> S.Link.is(w, two, G.At.class(), c), +ps: L.Passes(j, 0, Me.St{All(vs, more), cs}, Me.St{All(ws, ys), ds}), t: B.Tops.stay(o, more, u, ys, w), h: Seeing(o, two, All(vs, more), u, cs)) -> Seeing(o, two, All(ws, ys), w, ds):
  match o t h:
    case B.Says.has{} Tuple{Tuple{+a, Tuple{+ha, +n}}, _} Inl{+z}:
      K.ft(Seeing(B.Says.has{}, two, All(ws, ys), w, ds), Equal.sym(Bool, False{}, True{}, no.regs(u, a, ha, n, z)))
    case B.Says.has{} Tuple{_, Tuple{Tuple{+r, Tuple{+al, +ph}}, Tuple{Tuple{+pc, +wa}, fl}}} Inr{Tuple{Tuple{+hr, Tuple{+ha, +hp}}, Tuple{Tuple{hc, hf}, hw}}}:
      Inr{((at.same(vs, more, ws, ys, G.Ready(), 0, f, g, {==}, r, hr), (at.same(vs, more, ws, ys, G.Allowed(), 0, f, g, {==}, al, ha), at.same(vs, more, ws, ys, G.Phase(), 0, f, g, {==}, ph, hp))),
        ((piece(two, vs, more, u, ws, ys, w, f, g, pc, cl, hc), flat(vs, more, u, ws, ys, w, f, g, fl, hf)), watches(j, vs, more, cs, ws, ys, ds, f, g, e1, c1, e2, c2, wa, ph, ps, hw)))}
    case B.Says.wants{} _ _:
      Unit{}
    case B.Says.gives{_} _ _:
      Unit{}

# one pass of the loop, as Run of ./lanes_lane.bend speaks of it
def pass(+vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: S.Vars.has(vs, Ma.Run(), 1), +e: {L.Run(Pa.Pass(), 0, Me.St{vs, cs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> L.Passes(1n, 0, Me.St{vs, cs}, Me.St{ws, ds}):
  (Me.St{ws, ds}, (((1, (r, {==})), e), {==}))
