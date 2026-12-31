# The row of a helper is right for each real call
# ===============================================
#
# The writer of blocks gives no row for a word (block_laws.bend: block.write says what a row means), or the value of this word is one of the
# offer (Offer.gives of ../../../Pair/role.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fsp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./block_spec.bend as S
import ./fits_spec.bend as Fi
import ./fits_laws.bend as Fl2
import ./trees_like.bend as L
import ./offer_gives.bend as G

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# the run r of the writer gives none, or v is a value of the offer o
def Row(+r: Nt.Res, +run: Ro.Run, +o: Pa.Offer, +v: Fl.Val) -> Type:
  Hp.Ex(Nt.State, t => {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) | Ro.Offer.gives(run, o, v)

def row.of(+q: Fsp.Prog, +p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +o: Pa.Offer, +v: Fl.Val, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat, +r: Nt.Res, +t: T(Fl.Val.is_term(v)),
  at: S.Entries.at([S.Entry.val{v}], m, new, old, z, 2n+z), gives: G.Word.gives(q, i, rs, o, m, new, old, Nt.Mem.get(m, z)),
  h: Gc.Alt(Hp.Ex(Nt.State, u => {r == Nt.Res.ret{Nt.Wd.none{}, u} : Nt.Res}), Fi.Entries.fit([S.Entry.val{v}]))) -> Row(r, Ro.Run{q, p, i, rs}, o, v):
  match at h:
    case _ Inl{e}:
      Inl{e}
    case Tuple{Tuple{Tuple{good, holds}, _}, _} Inr{Tuple{Tuple{_, own}, _}}:
      Inr{G.word.offer(q, p, i, rs, o, v, m, new, old, Nt.Mem.get(m, z), (t, (good, own)), holds, gives)}

# LAW: the word at z has the value of each real call that o stands for, and v is a term in it. The writer gives none for it, or v is a value of o.
# The other premises are those of block.write
def row.offer(+pq: Fsp.Prog, +pp: List<&2, Word(8n)>, +pi: List<&2, Word(8n)>, +prs: List<&2, List<&2, Word(8n)>>, +po: Pa.Offer, +v: Fl.Val, +fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +kids: B.Vals(), +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +n: Nat, +a: Nat, +z: Nat, +at: S.Entries.at([S.Entry.val{v}], m, new, old, z, Nat.add(Nat.double(1n), z)), +low: Gc.Le(Nat.add(Nat.add(1n, n), a), z), +room: S.Room(Nat.add(Nat.double(Nat.add(1n, n)), Nat.sub(z, a)), a, new, old, Gc.Regs.end(r)), +k: Nat, +steps: Gc.Le(S.Steps(Nat.add(1n, n), ns), k),
  +t: T(Fl.Val.is_term(v)), gives: G.Word.gives(pq, pi, prs, po, m, new, old, Nt.Mem.get(m, z))) ->
  Row(Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(1n), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs), Ro.Run{pq, pp, pi, prs}, po, v):
  row.of(pq, pp, pi, prs, po, v, m, new, old, z, Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(1n), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs), t, at, gives,
    Fl2.block.fits(fs, b, ns, o, linked, fine, us, kids, y, fit, q, max, m, r, g, new, old, live, [S.Entry.val{v}], n, a, z, at, low, room, k, steps, [B.Item.val{S.Val.sent(v)}], {==}))
