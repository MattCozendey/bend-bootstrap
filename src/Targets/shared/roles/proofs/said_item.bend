# roles: a block that the writer gave says its item
# =================================================
#
# The law reads a block only when its values are good. The writer gives none when a value has no row (block.fits), so a block that it gave
# always has the item that its entries leave.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./slots_table.bend as T
import ./block_spec.bend as S
import ./block_laws.bend as Lw
import ./fits_laws.bend as Fl2
import ./fits_spec.bend as Fs2
import ./block_good.bend as Bg

def Got() -> Data:
  Maybe<&2, B.Got>

# the entries es leave the item i
def Leaves(+es: List<&2, S.Entry>, +bn: B.Names, +i: B.Item) -> Data:
  Gc.And({S.Entries.read(es, bn, Nil{}, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{[i], Nil{}}} : Got()}, Bg.Is.item(i))

def Gives.num(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.num{_}, _}:
      True{}
    case _:
      False{}

# one of both is known: there is no block, or the entries fit
def Known(+es: List<&2, S.Entry>, +r: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Fs2.Entries.fit(es))

def wrote.item(+es: List<&2, S.Entry>, +bn: B.Names, +i: B.Item, lv: Leaves(es, bn, i), +m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Gc.Regs, +g: Hp.Eng, +a: Nat, +k: Nat, +r: Nt.Res, +z: Nat, +top: Nat, +at: S.Entries.at(es, m, new, old, z, top), kn: Known(es, r),
  o: S.Wrote(S.Entries.item(es, bn, Nil{}), bn, Nil{}, m, new, old, s, g, a, k, r)) -> S.Wrote(Some{i}, bn, Nil{}, m, new, old, s, g, a, k, r):
  match lv kn o:
    case _ _ Tuple{+n, Tuple{both, Inl{e}}}:
      (n, (both, Inl{e}))
    case _ Inl{Tuple{+t, +no}} Tuple{+n, Tuple{both, Inr{Tuple{+bs, Tuple{+e, _}}}}}:
      K.ft(S.Wrote(Some{i}, bn, Nil{}, m, new, old, s, g, a, k, r), Equal.cong(Nt.Res, Bool, x => Gives.num(x), Nt.Res.ret{Nt.Wd.num{By.len(bs)}, Hp.State.of(n, s, g)}, Nt.Res.ret{Nt.Wd.none{}, t},
        Equal.trans(Nt.Res, Nt.Res.ret{Nt.Wd.num{By.len(bs)}, Hp.State.of(n, s, g)}, r, Nt.Res.ret{Nt.Wd.none{}, t}, Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.num{By.len(bs)}, Hp.State.of(n, s, g)}, e), no)))
    case Tuple{+ev, +isi} Inr{+fit} Tuple{+n, Tuple{both, Inr{Tuple{+bs, Tuple{e, Tuple{wd, Tuple{le, +is1}}}}}}}:
      (n, (both, Inr{(bs, (e, (wd, (le, Equal.trans(Maybe<&2, B.Item>, B.Body.is(bn, Nil{}, bs), S.Entries.item(es, bn, Nil{}), Some{i}, is1, Bg.given(es, bn, Nil{}, i, isi, Unit{}, m, new, old, z, top, at, fit, ev))))))}))

# FACT: block.write, with the item that the entries leave
def write.item(+fs: List<&2, Nt.Fun>, +b: Nat, +ns: Nm.Names, +o: Nt.Ins, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +fine: Ns.Names.fine(ns), +us: List<&2, B.Func>, +y: Rt.Layout, +fit: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +es: List<&2, S.Entry>, +n: Nat, +a: Nat, +z: Nat, +at: S.Entries.at(es, m, new, old, z, Nat.add(Nat.double(S.Count(es)), z)), +low: Gc.Le(Nat.add(Nat.add(S.Count(es), n), a), z), +room: S.Room(Nat.add(Nat.double(Nat.add(S.Count(es), n)), Nat.sub(z, a)), a, new, old, Gc.Regs.end(r)), +k: Nat, +steps: Gc.Le(S.Steps(Nat.add(S.Count(es), n), ns), k),
  +i: B.Item, +lv: Leaves(es, Ns.Names.of(ns, us), i)) ->
  S.Wrote(Some{i}, Ns.Names.of(ns, us), Nil{}, m, new, old, r, g, a, Nat.add(S.Count(es), n), Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)):
  +bn = Ns.Names.of(ns, us)
  +run = Gc.Fn.run(k, Nt.Fn.rt{Bl.Code.next(b)}, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, Nt.Wd.adr{Nat.add(Nat.double(S.Count(es)), z)}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Hp.State.of(m, r, g), fs)
  wrote.item(es, bn, i, lv, m, new, old, r, g, a, Nat.add(S.Count(es), n), run, z, Nat.add(Nat.double(S.Count(es)), z), at,
    Fl2.block.fits(fs, b, ns, o, linked, fine, us, Nil{}, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps, [i], K.p2.fst({S.Entries.read(es, bn, Nil{}, Some{B.Got{Nil{}, Nil{}}}) == Some{B.Got{[i], Nil{}}} : Got()}, Bg.Is.item(i), lv)),
    Lw.block.write(fs, b, ns, o, linked, fine, us, Nil{}, y, fit, q, max, m, r, g, new, old, live, es, n, a, z, at, low, room, k, steps))
