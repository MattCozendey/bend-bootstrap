# roles: the reader of a block at the word of an offer
# ====================================================
#
# A call on the stack is what the row means (read_good.bend: alone). So no row that means a value has this word.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ./block_items.bend as I
import ./read_good.bend as Gd
import ./read_state.bend as St
import ./read_code.bend as Rc
import ./read_step.bend as Sp

# what the word of an offer needs: the frame of its name, and all of the stack as its values
def Whole(+f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +t: Maybe<&2, B.Took>, +g: Maybe<&2, Nt.Fn>, +cs: B.Cells(), +x: B.Item) -> Data:
  Gc.And({g == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({t == Some{B.Took{vs, hs, Nil{}}} : Maybe<&2, B.Took>}, Gc.And({cs == Nil{} : B.Cells()}, {x == B.Item.call{Pa.Offer{f, vs, Con{0n, hs}}} : B.Item})))

def Wholes(+t: Maybe<&2, B.Took>, +g: Maybe<&2, Nt.Fn>, +cs: B.Cells(), +x: B.Item) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Fl.Val, vs => Hp.Ex(List<&2, Nat>, hs => Whole(f, vs, hs, t, g, cs, x))))

def whole.of(+f: Nt.Fn, +vs: Fl.Val, +hs: List<&2, Nat>, +s0: B.Stack(), +cs: B.Cells(), +x: B.Item, h: Gd.Alone(Pa.Offer{f, vs, Con{0n, hs}}, s0, cs, x)) -> Wholes(Some{B.Took{vs, hs, s0}}, Some{f}, cs, x):
  (ec, (+es, ex)) = h
  (f, (vs, (hs, ({==}, ((%Equal.sym(B.Stack(), s0, Nil{}, es) : {Some{B.Took{vs, hs, _}} == Some{B.Took{vs, hs, Nil{}}} : Maybe<&2, B.Took>}; {==}), (ec, ex))))))

# FACT: so the row means this offer
def whole(g: Maybe<&2, Nt.Fn>, t: Maybe<&2, B.Took>, +cs: B.Cells(), +bn: B.Names, +kids: B.Vals(), +x: B.Item, m: Gd.Means(cs, bn, kids, B.Got.offer(g, cs, t), x)) -> Wholes(t, g, cs, x):
  match g t m:
    case Some{+f} Some{B.Took{+vs, +hs, +s0}} m1: whole.of(f, vs, hs, s0, cs, x, Gd.alone(cs, s0, bn, kids, Pa.Offer{f, vs, Con{0n, hs}}, x, m1))
    case Some{+f} None{} m1: Gd.none.no(Wholes(None{}, Some{f}, cs, x), cs, bn, kids, x, m1)
    case None{} Some{+t1} m1: Gd.none.no(Wholes(Some{t1}, None{}, cs, x), cs, bn, kids, x, m1)
    case None{} None{} m1: Gd.none.no(Wholes(None{}, None{}, cs, x), cs, bn, kids, x, m1)

# OPEN: the run at the word of an offer. St.Ext lets no row come here that is a call
def closed(x: B.Item, +r: Gc.Regs, +y: Rt.Layout, +n: Nat, +s: Nat, +t: Pa.Offer, -d: Data, e: St.Ext(x, r, y, n, s), h: {x == B.Item.call{t} : B.Item}) -> d:
  match x e h:
    case B.Item.val{+v} _ h1: K.ff(d, Equal.cong(B.Item, Bool, i => Gd.Item.is_call(i), B.Item.val{v}, B.Item.call{t}, h1))
    case B.Item.hole{} e1 _: Empty.absurd(d, e1)
    case B.Item.call{_} Tuple{_, e1} _: Empty.absurd(d, e1)

def offer.of(+c: St.Ctx, +t: Maybe<&2, B.Took>, +g: Maybe<&2, Nt.Fn>, +cs: B.Cells(), -d: Data, w: Wholes(t, g, cs, St.C.x(c))) -> d:
  (+f, (+vs, (+hs, (_, (_, (_, ex)))))) = w
  closed(St.C.x(c), St.C.r(c), St.C.y(c), St.C.n(c), St.C.s(c), Pa.Offer{f, vs, Con{0n, hs}}, d, St.C.call(c), ex)

def offer(+c: St.Ctx, +p: Nat, +h: Nat, +i: Nat, +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +b4: Word(8n), +b5: Word(8n), +b6: Word(8n), +b7: Word(8n), +rest: Sp.Bytes(), +j: Nat, +st: B.Stack(), +m: I.Mem(), +new: St.Spots(), +old: St.Spots(), +ok: Sp.Ok(c, 2n+p, h, i, Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}, 1n+j, st, m, new, old), +et: {Sd.Byte.to_u32(b4) == 15 : U32}, +k: Nat, +ec: {B.Word.count(B.Bytes.word(b4, b5, b6, b7)) == k : Nat}, no: I.Cond(St.C.u(c), Empty),
  +mean: Sp.Means(c, Sp.Cs(rest), B.Word.read(St.C.bn(c), St.C.kids(c), 15n, k, B.Bytes.word(b0, b1, b2, b3), st, Sp.Cs(rest)))) -> Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)):
  offer.of(c, B.Stack.take(k, st, True{}, Fl.Val.nil{}, Nil{}), B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)), Sp.Cs(rest), Sp.Res(c, Rc.Run(c, 2n+p, h, i, Nat.add(St.Len(st), St.C.s(c)), m)),
    whole(B.Names.fn(St.C.bn(c), B.Bytes.word(b0, b1, b2, b3)), B.Stack.take(k, st, True{}, Fl.Val.nil{}, Nil{}), Sp.Cs(rest), St.C.bn(c), St.C.kids(c), St.C.x(c), mean))
