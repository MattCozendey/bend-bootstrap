# What the first lane knows when it has decided
# =============================================
#
# Knows of ./lanes_lane.bend at the end of the pass in which the first lane decides. Most of it was so before the pass, and the pass sets none of these variables (./lanes_owner_keeps.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/word.bend as W
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_lane.bend as La
import ./lanes_make_numbers.bend as Mn
import ./lanes_code_says.bend as St
import ./lanes_first_vars.bend as Fv
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/top_text.bend as To
import ./lanes_first_known.bend as Fk
import ./lanes_first_stays.bend as Fs
import ./lanes_owner_keeps.bend as Ke
import ../../../../Shared/proofs/u32.bend as Nu

def Xs() -> Data:
  List<&2, U32>

# What was so before
# ------------------

# the pass leaves each of them
def All.kept(us: L.Sets()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{L.Known{+i, _}, rest}:
      Gc.And({Ke.Keeps(i) == True{} : Bool}, All.kept(rest))

def carry(us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, k: All.kept(us), +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +hs: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), h: L.Has.all(us, vs)) -> L.Has.all(us, ws):
  match us k h:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, rest} Tuple{+k0, k1} Tuple{+h0, h1}:
      (Ke.keeps(i, x, 0, vs, bs, ws, cs, k0, run, hs, hm, ha, h0), carry(rest, vs, bs, ws, cs, k1, run, hs, hm, ha, h1))

# tn: the turns of a dispatch. bk: the bank that the lane reads. w: the lanes. g: where the checkpoint is, or 0. jo: Join
def Old(+two: Nat, +tn: U32, +bk: U32, +w: Nat, +g: U32, +jo: U32) -> L.Sets():
  [L.Known{G.Base(), 0}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{G.Turns(), tn}, L.Known{G.On(), 1}, L.Known{G.Bank(), bk}, L.Known{G.Vars(), Gr.U(w)}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Early.var(), g}, L.Known{G.Join(), jo}]

def olds(+two: Nat, +tn: U32, +bk: U32, +w: Nat, +g: U32, +jo: U32) -> All.kept(Old(two, tn, bk, w, g, jo)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))

# What is so after it
# -------------------

# md: the mode. cl: the class of the pieces. al: what the lane may give away. wi: whether it wants a stop. l: how it looks for the forks. x: the first word of the arrays. k: its entries
def New(+two: Nat, +md: U32, +cl: U32, +al: U32, +wi: U32, +l: U32, +x: U32, +k: Nat) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Mode(), md}, L.Known{G.Aside(), 0}, L.Known{G.Piece(), Pt.Piece.of(cl)}, L.Known{G.Allowed(), al}, L.Known{G.Wish(), wi}, L.Known{G.Late.var(), l}, L.Known{G.Flat(), Me.Bit(U32.is_ne(x, 0))}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Aged(), To.Less(k, U32.from_nat(k))}]

# the words of the memory
def Memory(+es: Mm.Buffers, +two: Nat, +tn: U32, +bk: U32, +md: U32, +cl: U32, +g: U32, +x: U32) -> Data:
  Gc.And(Gc.And({Me.Read(es, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, Gc.And({Me.Read(es, 0, 2) == Some{tn} : Maybe<&2, U32>}, {Me.Read(es, 2, 0) == Some{x} : Maybe<&2, U32>})),
    Gc.And(S.Link.is(es, two, G.At.parity(), bk), Gc.And(S.Link.is(es, two, G.At.mode(), md), Gc.And(S.Link.is(es, two, G.At.park(), 0), Gc.And(S.Link.is(es, two, G.At.class(), cl), Gc.And(S.Link.is(es, two, G.At.ground(), g), S.Link.is(es, two, G.At.echo(), 0)))))))

# offers are for pieces, a stop is for a checkpoint, and a lane that has to learn has no entry
def Rules(+md: U32, +cl: U32, +al: U32, +wi: U32, +g: U32, +l: U32, +k: Nat, +jo: U32) -> Data:
  Gc.And(Gc.And(Gc.Alt({al == 0 : U32}, {md == G.Mode.many() : U32}), Gc.Alt({wi == 0 : U32}, {U32.is_eq(g, 0) == False{} : Bool})), Gc.And(Fs.Late.is(k, md, l), Gc.And(Gc.Alt({U32.is_eq(md, G.Mode.new()) == False{} : Bool}, Gc.And({k == 0n : Nat}, {jo == 0 : U32})), Mn.Class(cl))))

# Each clause
# -----------

def flat(q: Bool, +x: U32, +ws: Xs(), +es: Mm.Buffers, +e: {U32.is_eq(x, 0) == q : Bool}, +hx: {Me.Read(es, 2, 0) == Some{x} : Maybe<&2, U32>}, h: Bt.Vars.has(ws, G.Flat(), Me.Bit(Bool.not(q)))) -> Gc.Alt({Me.Read(es, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(La.Var(Me.St{ws, es}, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match q:
    case True{}:
      Inl{(%Nu.u32.eq(x, 0, e) : {Me.Read(es, 2, 0) == Some{_} : Maybe<&2, U32>}; hx)}
    case False{}:
      Inr{(1, (h, {==}))}

def allowed(+md: U32, +al: U32, +ws: Xs(), +es: Mm.Buffers, +ha: Bt.Vars.has(ws, G.Allowed(), al), +hm: Bt.Vars.has(ws, G.Mode(), md), h: Gc.Alt({al == 0 : U32}, {md == G.Mode.many() : U32})) -> Gc.Alt(La.Var(Me.St{ws, es}, G.Allowed(), 0), La.Var(Me.St{ws, es}, G.Mode(), G.Mode.many())):
  match h:
    case Inl{+e}:
      Inl{(%e : Bt.Vars.has(ws, G.Allowed(), _); ha)}
    case Inr{+e}:
      Inr{(%e : Bt.Vars.has(ws, G.Mode(), _); hm)}

def stops(q: Bool, +g: U32, +wi: U32, +two: Nat, +ws: Xs(), +es: Mm.Buffers, +e: {U32.is_eq(g, 0) == q : Bool}, +hg: S.Link.is(es, two, G.At.ground(), g), +hw: Bt.Vars.has(ws, G.Wish(), wi), +he: Bt.Vars.has(ws, G.Early.var(), g), h: Gc.Alt({wi == 0 : U32}, {q == False{} : Bool})) ->
    Gc.Alt(Gc.And(La.Var(Me.St{ws, es}, G.Wish(), 0), La.Var(Me.St{ws, es}, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(es, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))):
  match q h:
    case False{} _:
      Inr{(g, (hg, e))}
    case True{} Inl{+z}:
      Inl{((%z : Bt.Vars.has(ws, G.Wish(), _); hw), (%Nu.u32.eq(g, 0, e) : Bt.Vars.has(ws, G.Early.var(), _); he))}
    case True{} Inr{+z}:
      K.ft(Gc.Alt(Gc.And(La.Var(Me.St{ws, es}, G.Wish(), 0), La.Var(Me.St{ws, es}, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(es, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))), z)

def learns.new(+k: Nat, +jo: U32, +md: U32, +ws: Xs(), +es: Mm.Buffers, +em: {md == G.Mode.new() : U32}, +hm: Bt.Vars.has(ws, G.Mode(), md), +hk: Bt.Vars.has(ws, G.Ent(), U32.from_nat(k)), +hj: Bt.Vars.has(ws, G.Join(), jo), +hg: Bt.Vars.has(ws, G.Aged(), To.Less(k, U32.from_nat(k))), h: Gc.Alt({U32.is_eq(md, G.Mode.new()) == False{} : Bool}, Gc.And({k == 0n : Nat}, {jo == 0 : U32}))) ->
    Gc.And(La.Var(Me.St{ws, es}, G.Aged(), 0), Gc.And(La.Var(Me.St{ws, es}, G.Mode(), G.Mode.new()), Gc.And(La.Var(Me.St{ws, es}, G.Ent(), 0), La.Var(Me.St{ws, es}, G.Join(), 0)))):
  match h:
    case Inl{+n}:
      K.ft(Gc.And(La.Var(Me.St{ws, es}, G.Aged(), 0), Gc.And(La.Var(Me.St{ws, es}, G.Mode(), G.Mode.new()), Gc.And(La.Var(Me.St{ws, es}, G.Ent(), 0), La.Var(Me.St{ws, es}, G.Join(), 0)))), (%em : {U32.is_eq(_, G.Mode.new()) == False{} : Bool}; n))
    case Inr{(+a, +b)}:
      ((%a : Bt.Vars.has(ws, G.Aged(), To.Less(_, U32.from_nat(_))); hg), ((%em : Bt.Vars.has(ws, G.Mode(), _); hm), ((%a : Bt.Vars.has(ws, G.Ent(), U32.from_nat(_)); hk), (%b : Bt.Vars.has(ws, G.Join(), _); hj))))

def late.new(+l: U32, +k: Nat, +jo: U32, +md: U32, +ws: Xs(), +es: Mm.Buffers, +e: {l == 2 : U32}, +hl: Bt.Vars.has(ws, G.Late.var(), l), h: Gc.And(La.Var(Me.St{ws, es}, G.Aged(), 0), Gc.And(La.Var(Me.St{ws, es}, G.Mode(), G.Mode.new()), Gc.And(La.Var(Me.St{ws, es}, G.Ent(), 0), La.Var(Me.St{ws, es}, G.Join(), 0))))) ->
  Gc.And(Gc.And(La.Var(Me.St{ws, es}, G.Late.var(), 2), La.Var(Me.St{ws, es}, G.Aged(), 0)), Gc.And(La.Var(Me.St{ws, es}, G.Mode(), G.Mode.new()), Gc.And(La.Var(Me.St{ws, es}, G.Ent(), 0), La.Var(Me.St{ws, es}, G.Join(), 0)))):
  match h:
    case (a, b):
      (((%e : Bt.Vars.has(ws, G.Late.var(), _); hl), a), b)

def learns(+k: Nat, +jo: U32, +md: U32, +l: U32, +ws: Xs(), +es: Mm.Buffers, +hl: Bt.Vars.has(ws, G.Late.var(), l), +hm: Bt.Vars.has(ws, G.Mode(), md), +hk: Bt.Vars.has(ws, G.Ent(), U32.from_nat(k)), +hj: Bt.Vars.has(ws, G.Join(), jo), +hg: Bt.Vars.has(ws, G.Aged(), To.Less(k, U32.from_nat(k))), +h: Gc.Alt({U32.is_eq(md, G.Mode.new()) == False{} : Bool}, Gc.And({k == 0n : Nat}, {jo == 0 : U32})), i: Fs.Late.is(k, md, l)) -> La.Learns(Me.St{ws, es}):
  match i:
    case Inl{+e}:
      Inl{(%e : Bt.Vars.has(ws, G.Late.var(), _); hl)}
    case Inr{Inl{+e}}:
      Inr{Inl{(%e : Bt.Vars.has(ws, G.Late.var(), _); hl)}}
    case Inr{Inr{(+e, +em)}}:
      Inr{Inr{late.new(l, k, jo, md, ws, es, e, hl, learns.new(k, jo, md, ws, es, em, hm, hk, hj, hg, h))}}

# the word 0 of control is not 6
def ask(+ws: Xs(), +es: Mm.Buffers, +e: Sh.Exp, +n: U32, +y: U32, +r: L.Room(ws), +h: {V.Num(e, n, ws, es) == Some{y} : Maybe<&2, U32>}) -> {La.Ask(e, n, Me.St{ws, es}) == y : U32}:
  %Equal.sym(Maybe<&2, U32>, V.Num(e, n, ws, es), Some{y}, h) : {La.Asked(Maybe.bind(&2, U32, Me.St, _, x => Some{Me.St{Me.With(U32, ws, G.T(), 0, x), es}})) == y : U32}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, G.T(), 0, y), G.T(), 0), Some{y}, L.with.same(ws, G.T(), 0, y, L.there(ws, G.T(), r, {==}))) : {Maybe.default(&2, U32, _, 0) == y : U32}
  {==}

def none(b: Bool, h: {b == False{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({U32.is_ne(Me.Bit(True{}), 0) == False{} : Bool}, h)
    case False{}:
      {==}

def six(+ws: Xs(), +es: Mm.Buffers, +s: U32, +hb: Bt.Vars.has(ws, G.Base(), 0), +hs: S.Control.is(es, 0, s)) -> {V.Num(Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), 0, ws, es) == Some{Me.Bit(U32.is_eq(s, 6))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Some{0}, hb) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.add{}, a, b))), i => Me.Read(es, 0, i)), +a => Maybe.bind(&2, U32, U32, Some{6}, b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{Me.Bit(U32.is_eq(s, 6))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(es, 0, 0), Some{s}, hs) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{6}, b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{Me.Bit(U32.is_eq(s, 6))} : Maybe<&2, U32>}
  {==}

def sound(+ws: Xs(), +es: Mm.Buffers, +s: U32, +r: L.Room(ws), +hb: Bt.Vars.has(ws, G.Base(), 0), +hs: S.Control.is(es, 0, s), +ne: {U32.is_eq(s, 6) == False{} : Bool}) -> La.Sound(0, Me.St{ws, es}):
  %Equal.sym(U32, La.Ask(Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), 0, Me.St{ws, es}), Me.Bit(U32.is_eq(s, 6)), ask(ws, es, Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), 0, Me.Bit(U32.is_eq(s, 6)), r, six(ws, es, s, hb, hs))) : {U32.is_ne(_, 0) == False{} : Bool}
  none(U32.is_eq(s, 6), ne)

# LAW. st: the status. The lane still knows its epoch, and may begin another one
def knows.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +ws: Xs(), +es: Mm.Buffers, +tn: U32, +md: U32, +cl: U32, +al: U32, +wi: U32, +l: U32, +x: U32, +k: Nat, +g: U32, +jo: U32, +st: U32, +r: L.Room(ws), +hs: S.Control.is(es, 0, st), +ne: {U32.is_eq(st, 6) == False{} : Bool}, +ep: N.Lane.link(es, M.Turn.two(t), 0n, G.At.epoch(), La.Turn.e(t)), +mo: S.Yes(U32.is_lt(U32.inc(La.Turn.e(t)), 4294967294)), +ph: La.Stays(La.Phase.code(), 0, Me.St{ws, es}), +ln: {List.length(&2, U32, ws) == List.length(&2, U32, M.Vars(d)) : Nat},
    o: L.Has.all(Old(M.Turn.two(t), tn, N.Other(La.Turn.r(t)), M.Turn.w(t), g, jo), ws), n: L.Has.all(New(M.Turn.two(t), md, cl, al, wi, l, x, k), ws), m: Memory(es, M.Turn.two(t), tn, N.Other(La.Turn.r(t)), md, cl, g, x), q: Rules(md, cl, al, wi, g, l, k, jo)) -> La.Knows(La.Here{t, d, 0n, w0, most, a, j, b0}, Me.St{ws, es}):
  match o n m q:
    case Tuple{+ba, Tuple{+tw, Tuple{+re, Tuple{+ht, Tuple{+ho, Tuple{+hb, Tuple{+hv, Tuple{+hf, Tuple{+hg, Tuple{+ha, Tuple{+he, Tuple{+hj, _}}}}}}}}}}}} Tuple{+me, Tuple{+hm, Tuple{+has, Tuple{+hp, Tuple{+hal, Tuple{+hw, Tuple{+hl, Tuple{+hfl, Tuple{+hk, Tuple{+hg0, _}}}}}}}}}} Tuple{Tuple{+c4, Tuple{+c2, +cx}}, Tuple{+l1, Tuple{+l2, Tuple{+l3, Tuple{+l4, Tuple{+l5, +l6}}}}}} Tuple{Tuple{+q1, +q2}, Tuple{+q3, Tuple{+q4, +q5}}}:
      +two = M.Turn.two(t)
      +own = {(me, (ba, (tw, (re, Unit{})))) : L.Has.all(Fv.Own(two), ws)}
      ((Fk.fixed(ws, es, two, tn, r, c4, c2, own, ht, ho), (Fk.words(ws, es, two, N.Other(La.Turn.r(t)), md, 0, cl, r, own, (hb, (hm, (has, (hp, Unit{})))), l1, l2, l3, l4, q5), (hb, (hv, ln)))), ({==},
        ((allowed(md, al, ws, es, hal, hm, q1), (stops(U32.is_eq(g, 0), g, wi, two, ws, es, {==}, l5, hw, he, q2), flat(U32.is_eq(x, 0), x, ws, es, {==}, cx, hfl))), (hf, (hg, (ha, (learns(k, jo, md, l, ws, es, hl, hm, hk, hj, hg0, q4, q3), (ep, (ph, (mo, (sound(ws, es, st, r, ba, hs, ne), l6)))))))))))
