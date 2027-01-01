import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./lane/since.bend as NwQ

# The address of a new frame
# ==========================
#
# A cell that is made on the way is in none of the cells that the start of the way knows: not in those of the lane, and not in the shown ones. So no word of the start points to it.

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the address a is in no cell of these, and is none of the bottom frame
def Out(+new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Gc.And(Hp.Spots.apart(old, a, 1n), Hp.Spots.apart(ks, a, 1n))))

# so it is with the cell of the word w, from the state h
def Fresh(o: Ow.Own, h: Ss.Here, +w: Nt.Wd) -> Data:
  match o h:
    case Ow.Own.lane{_, +ks, _, _, _, _, _, _, _, _} Ss.Here{_, _, _, +new, +old}:
      Out(new, old, ks, Ck.Adr(w, 0n))
    case _ _:
      Unit

# From an earlier state
# ---------------------

def apart.app(ps: Spots(), +qs: Spots(), +a: Nat, h: Hp.Spots.apart(List.append(&2, Gc.Spot, ps, qs), a, 1n)) -> Hp.Spots.apart(qs, a, 1n):
  match ps h:
    case Nil{} g:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, g}:
      apart.app(rest, qs, a, g)

def apart.less(+ps: Spots(), +qs: Spots(), +a: Nat, more: Hp.Spots.more(ps, qs), h: Hp.Spots.apart(qs, a, 1n)) -> Hp.Spots.apart(ps, a, 1n):
  (+ls, +e) = more
  apart.app(ls, ps, a, (%e : Hp.Spots.apart(_, a, 1n); h))

def out.less(+new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +ks: Spots(), +a: Nat, k1: Hp.Spots.more(new, new2), k2: Hp.Spots.more(old, old2), h: Out(new2, old2, ks, a)) -> Out(new, old, ks, a):
  (l, (n, (o, s))) = h
  (l, (apart.less(new, new2, a, k1, n), (apart.less(old, old2, a, k2, o), s)))

# LEMMA
def since(o: Ow.Own, -x: Ss.Fix, h: Ss.Here, i: Ss.Here, +w: Nt.Wd, s: NwQ.Since(o, x, h, i), f: Fresh(o, i, w)) -> Fresh(o, h, w):
  match o h i s f:
    case Ow.Own.lane{_, +ks, _, _, _, _, _, _, _, _} Ss.Here{_, _, _, +new, +old} Ss.Here{_, _, _, +new2, +old2} Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{k1, Tuple{k2, _}}}}, _}, _}, _}} g:
      out.less(new, old, new2, old2, ks, Ck.Adr(w, 0n), k1, k2, g)
    case Ow.Own.all{} _ _ _ _:
      Unit{}

# At the cell itself
# ------------------

def Nth.adr(ws: Words(), i: Nat) -> Nat:
  match ws i:
    case Con{Nt.Wd.adr{a}, _} 0n:
      a
    case Con{_, rest} 1n+p:
      Nth.adr(rest, p)
    case _ _:
      0n

# the address in the register i behind a new cell
def Made.reg(r: Nt.Made, +i: Nat) -> Nat:
  match r:
    case Nt.Made{_, Nt.State{_, gs, _, _, _}}:
      Nth.adr(gs, i)
    case _:
      0n

def Made.adr(r: Nt.Made) -> Nat:
  match r:
    case Nt.Made{w, _}:
      Ck.Adr(w, 0n)
    case _:
      0n

def Made.ok(r: Nt.Made) -> Bool:
  match r:
    case Nt.Made{_, _}:
      True{}
    case _:
      False{}

def made.if(b: Bool, +t: Nt.Cell, +ws: Words(), +h: Nat, +m: Words(), +gs: Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +w: Nt.Wd, +s: Nt.State, e: {Nt.State.cell.if(b, t, ws, h, m, gs, pages, max, oks) == Nt.Made{w, s} : Nt.Made}) ->
  Gc.And({h == Ck.Adr(w, 0n) : Nat}, Gc.And({Nat.add(List.length(&2, Nt.Wd, ws), h) == Made.reg(Nt.Made{w, s}, 0n) : Nat}, {Nth.adr(gs, 0n) == Made.reg(Nt.Made{w, s}, 1n) : Nat})):
  match b e:
    case True{} +g:
      +r = {Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), h, True{}}, Nt.State{Nt.Mem.put(ws, m, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, ws), h)}, gs}, pages, max, oks}} : Nt.Made}
      (Equal.cong(Nt.Made, Nat, z => Made.adr(z), r, Nt.Made{w, s}, g), (Equal.cong(Nt.Made, Nat, z => Made.reg(z, 0n), r, Nt.Made{w, s}, g), Equal.cong(Nt.Made, Nat, z => Made.reg(z, 1n), r, Nt.Made{w, s}, g)))
    case False{} g:
      K.ff(Gc.And({h == Ck.Adr(w, 0n) : Nat}, Gc.And({Nat.add(List.length(&2, Nt.Wd, ws), h) == Made.reg(Nt.Made{w, s}, 0n) : Nat}, {Nth.adr(gs, 0n) == Made.reg(Nt.Made{w, s}, 1n) : Nat})), Equal.cong(Nt.Made, Bool, z => Made.ok(z), Nt.Made.wrong{}, Nt.Made{w, s}, g))

def one.more(n: Nat, +hp: Nat, some: Gc.Le(1n, n)) -> Gc.Le(1n+hp, Nat.add(n, hp)):
  match n some:
    case 0n e:
      K.ff(Gc.Le(1n+hp, hp), e)
    case 1n+(+p) _:
      K.le.right(p, hp)

def room.one(+y: Nat, +n: Nat, +hp: Nat, +lim: Nat, +hp2: Nat, +lim2: Nat, +some: Gc.Le(1n, n), e0: {Nat.add(n, hp) == hp2 : Nat}, e1: {lim == lim2 : Nat}, le: Gc.Le(hp2, Nat.add(y, lim2))) -> Gc.Le(1n+hp, Nat.add(y, lim)):
  K.le.trans(1n+hp, Nat.add(n, hp), Nat.add(y, lim), one.more(n, hp, some), (%Equal.sym(Nat, lim, lim2, e1) : Gc.Le(Nat.add(n, hp), Nat.add(y, _)); %Equal.sym(Nat, Nat.add(n, hp), hp2, e0) : Gc.Le(_, Nat.add(y, lim2)); le))

def out.skip(+new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, -q: Data, h: Gc.And(Gc.Le(4n, a), Gc.And(q, Gc.And(Hp.Spots.apart(new, a, 1n), Gc.And(Hp.Spots.apart(old, a, 1n), Hp.Spots.apart(ks, a, 1n)))))) -> Out(new, old, ks, a):
  (l, (_, z)) = h
  (l, z)

def out.at(+new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +b: Nat, -q: Data, e: {a == b : Nat}, h: Gc.And(Gc.Le(4n, a), Gc.And(q, Gc.And(Hp.Spots.apart(new, a, 1n), Gc.And(Hp.Spots.apart(old, a, 1n), Hp.Spots.apart(ks, a, 1n)))))) -> Out(new, old, ks, b):
  %e : Out(new, old, ks, _)
  out.skip(new, old, ks, a, q, h)

def cell.out(+y: Rt.Layout, +q: R.Places, +r: Gc.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +ens: Nat, +w: Nt.Wd, +ap: Lh.Apart(y, q, ks, ens), +le: Gc.Le(Gc.Regs.end(r), ens), +f: Lc.Fits(y, q, r, new, old), +k: Nat, +hp2: Nat, +lim2: Nat, +some: Gc.Le(1n, k), most: Gc.Le(hp2, Nat.add(Rt.Layout.spare(y), lim2)),
  h: Gc.And({Gc.Regs.hp(r) == Ck.Adr(w, 0n) : Nat}, Gc.And({Nat.add(k, Gc.Regs.hp(r)) == hp2 : Nat}, {Hp.Regs.lim(r) == lim2 : Nat}))) -> Out(new, old, ks, Ck.Adr(w, 0n)):
  (e, (e0, e1)) = h
  out.at(new, old, ks, Gc.Regs.hp(r), Ck.Adr(w, 0n), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), e, Lh.free(y, q, r, new, old, ks, ens, ap, le, f, 1n, room.one(Rt.Layout.spare(y), k, Gc.Regs.hp(r), Hp.Regs.lim(r), hp2, lim2, some, e0, e1, most)))

# LEMMA
def cell(o: Ow.Own, x: Ss.Fix, h: Ss.Here, i: Ss.Here, +t: Nt.Cell, +ws: Words(), +w: Nt.Wd, +some: Gc.Le(1n, List.length(&2, Nt.Wd, ws)), lh: SsQ.Here.live(o, x, h), li: SsQ.Here.live(o, x, i), e: {Nt.State.cell(SsQ.Here.state(o, h), t, ws) == Nt.Made{w, SsQ.Here.state(o, i)} : Nt.Made}) -> Fresh(o, h, w):
  match o x h i lh li e:
    case Ow.Own.lane{+q, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Ss.Fix{+y, _, _, _, _} Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +g, +new, +old} Ss.Here{+n, Gc.Regs{+hp2, +lim2, +from2, +to2, +top2, +full2, +end2, +next2}, +g2, +new2, +old2} Tuple{Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, _}}, _} Tuple{Tuple{+f2, _}, _} +eq:
      +r = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      +r2 = {Gc.Regs{hp2, lim2, from2, to2, top2, full2, end2, next2} : Gc.Regs}
      +gs = {List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], us) : Words()}
      +k = {List.length(&2, Nt.Wd, ws) : Nat}
      +own9 = {Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb} : Ow.Own}
      +fact = {made.if(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(k, hp), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())) && Nt.Cell.fits(t, k, ws), t, ws, hp, m, gs, Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), w, Ow.state(own9, n, r2, g2), eq) :
        Gc.And({hp == Ck.Adr(w, 0n) : Nat}, Gc.And({Nat.add(k, hp) == hp2 : Nat}, {lim == lim2 : Nat}))}
      cell.out(y, q, r, new, old, ks, ens, w, ap, le, f, k, hp2, lim2, some, Ow.lane.most(y, q, r2, new2, old2, f2), fact)
    case Ow.Own.all{} _ _ _ _ _ _:
      Unit{}

# The last of some frames
# -----------------------

# as are the addresses of the new frames, and w is the word of the last one: there is none, or it is in no cell that h knows
def New(+o: Ow.Own, +h: Ss.Here, +as: List<&2, Nat>, +w: Nt.Wd) -> Data:
  Gc.Alt({as == Nil{} : List<&2, Nat>}, Fresh(o, h, w))

def new.since(+o: Ow.Own, -x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, +as: List<&2, Nat>, +w: Nt.Wd, s: NwQ.Since(o, x, h, i), n: New(o, i, as, w)) -> New(o, h, as, w):
  match n:
    case Inl{e}:
      Inl{e}
    case Inr{f}:
      Inr{since(o, x, h, i, w, s, f)}

def is.nil(as: List<&2, Nat>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case _:
      False{}

def con.none(-A: Data, +a: Nat, +as: List<&2, Nat>, e: {Con{a, as} == Nil{} : List<&2, Nat>}) -> A:
  K.ff(A, Equal.cong(List<&2, Nat>, Bool, z => is.nil(z), Con{a, as}, Nil{}, e))
