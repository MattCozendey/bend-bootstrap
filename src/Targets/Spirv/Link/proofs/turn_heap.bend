# The turns of a scan on a right heap, and the function of the runtime
# ===================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gs
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../Compiler/Runtime/proofs/gc_scan.bend as Sc
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../../../Compiler/Runtime/proofs/scan_heap.bend as Hs
import ./turn_row.bend as Tw

# LAW: the premise of Row on its steps holds on a right heap, at the start of a scan and between two steps
def ends(+n: Nat, +z: In.Zone, +end: Nat, +fine: In.Zone.fine(z), +cap: Ft.Cap(Gs.Pages.most(), end), +room: Gs.Le(In.Zone.ens(z), end), +s: S.Pass, +held: Hs.Held(z, s), +c: Hs.Count(s, In.Zone.ens(z), n)) ->
  Tw.Ends(n, s, In.Zone.lo(z), In.Zone.hi(z), end, S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))):
  +g = {Hs.fines(n, z, end, fine, cap, room, s, held, c) : Hs.Fines(z, end, n, s)}
  ({==}, (K.p2.snd(S.Fine(n, s, In.Zone.lo(z), In.Zone.hi(z), end), {S.Pass.more(S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, g),
    K.p2.fst(S.Fine(n, s, In.Zone.lo(z), In.Zone.hi(z), end), {S.Pass.more(S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, g)))

# LAW: Rt.scan ends with the words and the old space's end of e, with which the last turn of Row leaves
def code(+v: Lk.Env, +z: In.Zone, +n: Nat, +k: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +e: S.Pass, fv: Lk.Env.fine(v), two: Gs.Le(2n, x), low: Gs.Le(2n, In.Zone.lo(z)), ord: Gs.Le(In.Zone.lo(z), In.Zone.hi(z)), high: Gs.Le(In.Zone.hi(z), Lk.Env.end(v)),
  xt: Gs.Le(x, top), te: Gs.Le(top, Lk.Env.end(v)), fuel: Gs.Le(Nat.add(n, 3n+In.Zone.hi(z)), k), h: Tw.Ends(n, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v), e)) ->
  {Sc.Scan(v, z, k, x, ws, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(e), S.Pass.up(e))} : Nt.Res}:
  (+a, h1) = h
  (+b, +f) = h1
  %a : {Sc.Scan(v, z, k, x, ws, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(_), S.Pass.up(_))} : Nt.Res}
  Co.scan.code()(v, z, n, k, ws, top, x, fv, two, low, ord, high, xt, te, fuel, f, (%Equal.sym(S.Pass, S.Pass.steps(n, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z)), e, a) : {S.Pass.more(_) == False{} : Bool}; b))
