# The variables of the first lane at the end of the pass in which it decides
# ==========================================================================
#
# After the last part of the pass (Quits and Tops of ./lanes_owner_last.bend). ru: whether the lane has turns. When it has, Top cut what is said of the entries to those that there are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_owner_last.bend as La

def Xs() -> Data:
  List<&2, U32>

# Fc, Ripe, Spec and Ready at the end
def Fc.end(ru: Bool, +k: Nat, +fc: U32) -> U32:
  Bool.pick(U32, ru, To.Less(k, fc), fc)

def Spec.end(ru: Bool, +k: Nat, +sp: U32) -> U32:
  Bool.pick(U32, ru, Me.Pick(Me.Bit(U32.is_ge(U32.from_nat(k), sp)), sp, 0), sp)

def Ready.end(ru: Bool, +k: Nat, +rv: U32) -> U32:
  Bool.pick(U32, ru, U32.and(rv, To.Mask(k)), rv)

def Same(+two: Nat, +k: Nat, +md: U32, +ru: Bool, +b: Bool) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{Ma.Run(), Me.Bit(ru)}, L.Known{G.Me(), 0}, L.Known{G.Mode(), md}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Ent(), U32.from_nat(k)}]

def Cuts(+ru: Bool, +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> L.Sets():
  [L.Known{G.Fc(), Fc.end(ru, k, fc)}, L.Known{G.Ripe(), Fc.end(ru, k, rp)}, L.Known{G.Spec(), Spec.end(ru, k, sp)}, L.Known{G.Ready(), Ready.end(ru, k, rv)}]

def Ends(+ws2: Xs(), +two: Nat, +k: Nat, +md: U32, +ru: Bool, +b: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> Data:
  Gc.And(L.Room(ws2), Gc.And(L.Has.all(Same(two, k, md, ru, b), ws2), L.Has.all(Cuts(ru, k, fc, rv, rp, sp), ws2)))

# With no turns
# -------------

def quits(+ws: Xs(), +two: Nat, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws), h: L.Has.all(La.Vars(two, k, md, False{}, fc, rv, lt, rp, sp, fl, b), ws)) -> Ends(ws, two, k, md, False{}, b, fc, rv, rp, sp):
  match h:
    case (a0, (a1, (a2, (_, (a4, (a5, (a6, (a7, (a8, (a9, (_, (b1, (_, (b3, (b4, _))))))))))))))):
      (r, ((a0, (a1, (a2, (a4, (a5, (a6, (a7, (b1, Unit{})))))))), (a8, (b3, (b4, (a9, Unit{}))))))

# With turns
# ----------

def Set.vars() -> Xs():
  [G.Phase(), G.Watch(), G.Ready(), G.Spec(), G.Ripe(), G.Fc(), G.Aged()]

def Us(+two: Nat, +a: Nat, +k: Nat, +q: Bool, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: Ar.Val, +ph: Ar.Val) -> L.Sets():
  V.Un(To.Watched(k, q, wt, ph, To.Cut(k, U32.from_nat(k), fc, rp, sp, rv)), La.Ts(two, a))

# what the lists say
def Lists(+vs: Xs(), +us: L.Sets(), +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32) -> Data:
  Gc.And(L.Yes(L.Sets.ok(us)), Gc.And(L.Yes(L.Sets.of(us, Set.vars())), L.Looks(Cuts(True{}, k, fc, rv, rp, sp), us, vs)))

def lists(k: Nat, q: Bool, +vs: Xs(), +two: Nat, +a: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: Ar.Val, +ph: Ar.Val) -> Lists(vs, Us(two, a, k, q, fc, rv, rp, sp, wt, ph), k, fc, rv, rp, sp):
  match k q:
    case 0n True{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))
    case 0n False{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))
    case 1n+_ True{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))
    case 1n+_ False{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

def tops.of(+w2: Xs(), +us: L.Sets(), +two: Nat, +k: Nat, +md: U32, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +b: Bool, +r: L.Room(w2), +h: L.Has.all(Same(two, k, md, True{}, b), w2), l: Lists(w2, us, k, fc, rv, rp, sp)) -> Ends(L.Puts(us, w2), two, k, md, True{}, b, fc, rv, rp, sp):
  match l:
    case (+g, (+o, +c)):
      (L.room.puts(us, w2, r), (L.keep(Same(two, k, md, True{}, b), us, Set.vars(), w2, r, g, o, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), L.looks(Cuts(True{}, k, fc, rv, rp, sp), us, w2, r, g, c)))

def First(+x: U32, +lt1: U32) -> L.Sets():
  [L.Known{G.Late.var(), lt1}, L.Known{G.Flat(), x}]

def same.of(+ws: Xs(), +two: Nat, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, h: L.Has.all(La.Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws)) -> L.Has.all(Same(two, k, md, True{}, b), ws):
  match h:
    case (a0, (a1, (a2, (_, (a4, (a5, (a6, (a7, (_, (_, (_, (b1, _)))))))))))):
      (a0, (a1, (a2, (a4, (a5, (a6, (a7, (b1, Unit{}))))))))

def known(+ws: Xs(), +x: U32, +lt1: U32, +two: Nat, +k: Nat, +md: U32, +b: Bool, +r: L.Room(ws), +h: L.Has.all(Same(two, k, md, True{}, b), ws)) -> L.Has.all(Same(two, k, md, True{}, b), De.Known(ws, x, lt1)):
  L.keep(Same(two, k, md, True{}, b), First(x, lt1), [G.Late.var(), G.Flat()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def tops(+ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws), +h: L.Has.all(La.Vars(two, k, md, True{}, fc, rv, lt, rp, sp, fl, b), ws),
    t: La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b)) -> Ends(ws2, two, k, md, True{}, b, fc, rv, rp, sp):
  match t:
    case (+ph, (+lt1, (_, (_, (_, (+e, _)))))):
      +q = U32.is_eq(U32.from_nat(k), To.Less(k, fc))
      +w2 = De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)
      %Equal.sym(Xs(), ws2, L.Puts(Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), w2), e) : Ends(_, two, k, md, True{}, b, fc, rv, rp, sp)
      tops.of(w2, Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), two, k, md, fc, rv, rp, sp, b, L.room.puts(First(Me.Bit(U32.is_ne(x, 0)), lt1), ws, r), known(ws, Me.Bit(U32.is_ne(x, 0)), lt1, two, k, md, b, r, same.of(ws, two, k, md, fc, rv, lt, rp, sp, fl, b, h)), lists(k, q, w2, two, a, fc, rv, rp, sp, wt, Ar.Num{ph}))

# LAW
def ends(ru: Bool, +ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws), +h: L.Has.all(La.Vars(two, k, md, ru, fc, rv, lt, rp, sp, fl, b), ws),
    t: Gc.Alt(Gc.And({ru == False{} : Bool}, La.Quits(ws, cs, ws2, es)), Gc.And({ru == True{} : Bool}, La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, ru, fc, rv, lt, rp, sp, fl, b)))) -> Ends(ws2, two, k, md, ru, b, fc, rv, rp, sp):
  match ru t:
    case False{} Inl{(_, (+e, _))}:
      %Equal.sym(Xs(), ws2, ws, e) : Ends(_, two, k, md, False{}, b, fc, rv, rp, sp)
      quits(ws, two, k, md, fc, rv, lt, rp, sp, fl, b, r, h)
    case False{} Inr{(e, _)}:
      K.ff(Ends(ws2, two, k, md, False{}, b, fc, rv, rp, sp), e)
    case True{} Inl{(e, _)}:
      K.ft(Ends(ws2, two, k, md, True{}, b, fc, rv, rp, sp), e)
    case True{} Inr{(_, t2)}:
      tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, r, h, t2)
