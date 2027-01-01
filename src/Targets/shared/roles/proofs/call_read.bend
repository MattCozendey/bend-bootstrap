# roles: a helper gets the cut of the frame with its values, or none, for a row that is a call
# ===========================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./call_spec.bend as C
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./read_state.bend as St
import ./read_step.bend as Sp
import ./block_read.bend as Br
import ./call_laws.bend as Lw

def called.of(+c: St.Ctx, +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +top: Nat, +r: Nt.Res, h: Sp.Full.at(c, B.Item.call{Pa.Offer{f, vs, hs}}, top, r)) ->
  C.Called(St.C.cs(c), f, vs, St.C.y(c), St.C.l(c), St.C.max(c), St.C.m0(c), St.C.new(c), St.C.old(c), St.C.r(c), St.C.g(c), top, r):
  match h:
    case Tuple{+w, Tuple{+n, Tuple{+h1, Tuple{+new2, Tuple{+old2, Tuple{e, Tuple{Tuple{_, le}, Tuple{live, Tuple{keeps, Tuple{a, _}}}}}}}}}}:
      (w, (n, (h1, (new2, (old2, (e, (le, (live, (keeps, a)))))))))

def low.le(cs: List<&2, Cu.Cut>, +low: Nat, +top: Nat, +le: Gc.Le(low, top)) -> Gc.Le(Sp.Top.call(cs, low, top), top):
  match cs:
    case Nil{}: le
    case Con{_, _}: K.le.refl(top)

def wide(+c: St.Ctx, +x: B.Item, +low: Nat, +top: Nat, +r: Nt.Res, +up: Gc.Le(low, top), h: Sp.Full.at(c, x, low, r)) -> Sp.Full.at(c, x, top, r):
  match h:
    case Tuple{+w, Tuple{+n, Tuple{+h1, Tuple{+new2, Tuple{+old2, Tuple{e, Tuple{Tuple{lo, le}, more}}}}}}}:
      (w, (n, (h1, (new2, (old2, (e, ((lo, K.le.trans(h1, low, top, le, up)), more)))))))

def helper.top(+c: St.Ctx, +t: Pa.Offer, +r: Nt.Res, room: C.Room(St.C.y(c), St.C.r(c), St.C.n(c), St.C.s(c)), h: Sp.Full.at(c, B.Item.call{t}, Sp.Top.call(St.C.cs(c), Nat.add(St.C.n(c), St.C.hp(c)), Nat.add(St.C.n(c), St.C.s(c))), r)) -> Sp.Full.at(c, B.Item.call{t}, Nat.add(St.C.n(c), St.C.s(c)), r):
  (+e, _) = room
  wide(c, B.Item.call{t}, Sp.Top.call(St.C.cs(c), Nat.add(St.C.n(c), St.C.hp(c)), Nat.add(St.C.n(c), St.C.s(c))), Nat.add(St.C.n(c), St.C.s(c)), r, low.le(St.C.cs(c), Nat.add(St.C.n(c), St.C.hp(c)), Nat.add(St.C.n(c), St.C.s(c)), Sp.room.le(St.C.r(c), St.C.n(c), St.C.s(c), e)), h)

# FACT: and the row and the words below the cells stay as they were
def full(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +d: Nat, +cs: List<&2, Cu.Cut>, +linked: Gc.Funs.in(Con{C.Part.fun(d, cs, ns), Bl.Block.funs(b, ns, Wk.Read.call(d))}, fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +named: C.Cuts.named(cs, ns, us), +kids: B.Vals(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +room: C.Room(y, r, n, s), +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{Pa.Offer{f, vs, hs}}} : Maybe<&2, B.Item>}, +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Sp.Full.at(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))}), B.Item.call{Pa.Offer{f, vs, hs}}, Nat.add(n, s), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)):
  helper.top(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))}), Pa.Offer{f, vs, hs}, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs), room, L.fst(Sp.Full(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), Unit, Br.all(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))}, Unit{}, k, steps)))

def Lw.call.read(fs, b, ns, d, cs, linked, fine, us, named, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, room, f, vs, hs, means, k, steps):
  called.of(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, False{}, d, cs, Inr{(room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))}), f, vs, hs, Nat.add(n, s), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs), full(fs, b, ns, d, cs, linked, fine, us, named, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, room, f, vs, hs, means, k, steps))

# The reader of main
# ------------------

# the run gives none, and all stays as it was
def Quit(+c: St.Ctx, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, h => Hp.Ex(St.Spots(), new2 => Hp.Ex(St.Spots(), old2 =>
    Gc.And({r == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(n, Hp.Regs.at(St.C.r(c), h), St.C.g(c))} : Nt.Res}, Gc.And(Gc.And(Gc.Le(St.C.hp(c), h), Gc.Le(h, Nat.add(St.C.n(c), St.C.hp(c)))), Gc.And(Hp.Live(St.C.y(c), St.C.l(c), St.C.max(c), Hp.Regs.at(St.C.r(c), h), St.C.g(c), new2, old2),
      Gc.And(Ah.Keeps(St.C.m0(c), St.C.new(c), St.C.old(c), n, new2, old2), St.Rows(c, n)))))))))

def none.is(t: Pa.Offer, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +new: St.Spots(), +old: St.Spots(), h: Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(B.Item.call{t}, Nil{}, m, new, old, w))) -> {w == Nt.Wd.none{} : Nt.Wd}:
  match t h:
    case _ Inl{e}: e
    case Pa.Offer{_, _, _} Inr{Tuple{_, Tuple{e, _}}}: Empty.absurd({w == Nt.Wd.none{} : Nt.Wd}, e)

def quit.of(+c: St.Ctx, +t: Pa.Offer, +r: Nt.Res, +ec: {St.C.cs(c) == Nil{} : List<&2, Cu.Cut>}, h: Sp.Full.at(c, B.Item.call{t}, Nat.add(St.C.n(c), St.C.hp(c)), r)) -> Quit(c, r):
  match h:
    case Tuple{+w, Tuple{+n, Tuple{+h1, Tuple{+new2, Tuple{+old2, Tuple{+e, Tuple{le, Tuple{live, Tuple{keeps, Tuple{a, rows}}}}}}}}}}:
      (n, (h1, (new2, (old2, ((%none.is(t, w, n, new2, old2, (%ec : Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Sp.Shows(B.Item.call{t}, _, n, new2, old2, w)); a)) : {r == Nt.Res.ret{_, Hp.State.of(n, Hp.Regs.at(St.C.r(c), h1), St.C.g(c))} : Nt.Res}; e), (le, (live, (keeps, rows))))))))

# FACT: a reader that takes no call gives none for a row that is one
def main(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, Bl.No()), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +t1: Pa.Offer, +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{t1}} : Maybe<&2, B.Item>}, +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Quit(Br.ctx(fs, b, ns, Bl.No(), linked, fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{t1}, means, False{}, 0n, Nil{}, Inl{({==}, {==})}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)):
  quit.of(Br.ctx(fs, b, ns, Bl.No(), linked, fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{t1}, means, False{}, 0n, Nil{}, Inl{({==}, {==})}), t1, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs), {==}, L.fst(Sp.Full(Br.ctx(fs, b, ns, Bl.No(), linked, fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{t1}, means, False{}, 0n, Nil{}, Inl{({==}, {==})}), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), Unit, Br.all(fs, b, ns, Bl.No(), linked, fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{t1}, means, False{}, 0n, Nil{}, Inl{({==}, {==})}, Unit{}, k, steps)))
