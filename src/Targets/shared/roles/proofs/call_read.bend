# roles: a helper gets the cut of the frame with its values, or none, for a row that is a call
# ===========================================================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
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
    case Tuple{+w, Tuple{+n, Tuple{+h1, Tuple{+new2, Tuple{+old2, Tuple{e, Tuple{le, Tuple{live, Tuple{keeps, Tuple{a, _}}}}}}}}}}:
      (w, (n, (h1, (new2, (old2, (e, (le, (live, (keeps, a)))))))))

# FACT: and the row and the words below the cells stay as they were
def full(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +d: Nat, +cs: List<&2, Cu.Cut>, +linked: Gc.Funs.in(Con{C.Part.fun(d, cs, ns), Bl.Block.funs(b, ns, Wk.Read.call(d))}, fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +named: C.Cuts.named(cs, ns, us), +kids: B.Vals(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +xs: List<&2, Word(8n)>, +bs: List<&2, Word(8n)>, +zs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +size: {By.len(bs) == Nat.mul(8n, n) : Nat}, +there: By.words(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs)), m, a), +s: Nat, +t: Nat, +places: S.Places(y, m, r, new, old, n, a, By.len(List.append(&2, Word(8n), xs, List.append(&2, Word(8n), bs, zs))), s, t, List.length(&2, Fl.Val, kids)), +held: S.Kids.at(kids, m, new, old, t), +room: C.Room(y, r, n, s), +f: Nt.Fn, +vs: Fl.Val, +hs: Nc.Holes(), +means: {B.Body.is(Ns.Names.of(ns, us), kids, bs) == Some{B.Item.call{Pa.Offer{f, vs, hs}}} : Maybe<&2, B.Item>}, +good: {Re.Val.is_good(vs, Re.Place.held{}) == True{} : Bool}, +k: Nat, +steps: Gc.Le(Nat.add(Nat.mul(16n, n), 32n), k)) -> Sp.Full(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, good, False{}, d, cs, (room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)):
  L.fst(Sp.Full(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, good, False{}, d, cs, (room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs)), Unit, Br.all(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, good, False{}, d, cs, (room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named))), Unit{}, k, steps))

def Lw.call.read(fs, b, ns, d, cs, linked, fine, us, named, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, room, f, vs, hs, means, good, k, steps):
  called.of(Br.ctx(fs, b, ns, Wk.Read.call(d), L.snd({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), fine, us, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, B.Item.call{Pa.Offer{f, vs, hs}}, means, good, False{}, d, cs, (room, ({==}, (L.fst({Nt.Fun.find(fs, Nt.Fn.rt{Wk.Code.part(d)}) == Some{C.Part.fun(d, cs, ns)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Bl.Block.funs(b, ns, Wk.Read.call(d)), fs), linked), named)))), f, vs, hs, Nat.add(n, s), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.read(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(xs)}, Nt.Wd.num{Nat.add(By.len(xs), By.len(bs))}, Nt.Wd.adr{s}], Hp.State.of(m, r, g), fs), full(fs, b, ns, d, cs, linked, fine, us, named, kids, y, layout, q, max, m, r, g, new, old, live, xs, bs, zs, a, n, size, there, s, t, places, held, room, f, vs, hs, means, good, k, steps))
