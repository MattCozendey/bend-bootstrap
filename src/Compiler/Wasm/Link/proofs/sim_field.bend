# Link: the field of a constructor
# ================================
#
# A constructor may have a cell or be a number. When Native gives the word of the field, the
# code pushes it.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../Native/proofs/fields.bend as Nf
import ../../../Names/proof.bend as Np
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./uses.bend as Us
import ./sim_part.bend as Pa
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/kit.bend as K

# A cell or a number
# ------------------

# the code looks whether the word x is a number (c)
def tee.t(+p: Pc.Pl, s0: Nt.Special, +i: Nat, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps}))

def packed(+s0: Nt.Special, +c: Bool, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +ec: {U321.Lt(hx, lx, 8192, 0) == c : Bool}, g: Sr.Gets(Ps.In(p, ps, st), Bool.pick(Pc.Is(), c, Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))), st, hx, lx, Nil{}, st, w)) ->
  Sr.Gets(p, tee.t(p, s0, i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +t3 = Em.Special.field(s0, i, Pc.Pl.t(p), Nil{})
  +t2 = Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))
  +t1 = U321.Lt(hx, lx, 8192, 0)
  +ys = {Con{Em.Instr.if{t3, t2}, ps} : Pc.Is()}
  Pa.after(p, tee.t(p, s0, i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ys, Con{Fg.El.t{t1}, st}, hx, lx, ps, st, w,
    Pa.frag(p, tee.t(p, s0, i, ps), ys, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.as.lt()], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{t1}, st}, hx, lx, r, {==}, {==}),
    (%Equal.sym(Bool, t1, c, ec) : Sr.Gets(p, ys, Con{Fg.El.t{_}, st}, hx, lx, ps, st, w); Pa.branch(p, c, t3, t2, ps, st, hx, lx, w, g) : Sr.Gets(p, ys, Con{Fg.El.t{t1}, st}, hx, lx, ps, st, w)))

# in the branch for a cell
def is.cell(+s0: Nt.Special, +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +ep: K.No(Ct.Packed(x)), +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, tee.t(p, s0, i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +t2 = Em.Put.load(i, Nil{})
  +t1 = Ps.In(p, ps, st)
  packed(s0, False{}, p, i, ps, st, h, l, hx, lx, w, r, (%ep : {U321.Lt(hx, lx, 8192, 0) == _ : Bool}; Fi.packed(x, Pc.Pl.n(p), hx, lx, md, wh, v)),
    (%Pa.in.t(p, ps, st) : Sr.Gets(t1, Em.Put.get(_, t2), st, hx, lx, Nil{}, st, w); Pa.after(t1, Em.Put.get(Pc.Pl.t(t1), t2), st, hx, lx, t2, Con{Fg.El.w{hx, lx}, st}, hx, lx, Nil{}, st, w, Pa.frag(t1, Em.Put.get(Pc.Pl.t(t1), t2), t2, [Fg.Fr.get{}], st, hx, lx, Con{Fg.El.w{hx, lx}, st}, hx, lx, Pa.in.ready(p, ps, st, r), {==}, {==}), Sl.load(x, t1, i, Nil{}, st, hx, lx, hx, lx, Pa.in.ready(p, ps, st, r), w, hp, ws, m, gs, pages, few, Sa.sees.in(p, ps, st, hp, ws, m, gs, pages, s), (%Equal.sym(Nu.Nums, Pc.Pl.n(t1), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, x, hx, lx); rx : Re.Is(Pc.Pl.n(t1), x, hx, lx)), e)) : Sr.Gets(t1, Em.Put.get(Pc.Pl.t(p), t2), st, hx, lx, Nil{}, st, w)))

# in the branch for a number
def is.num(+s0: Nt.Special, +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +ep: K.Yes(Ct.Packed(x)), g: Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, Pc.Pl.t(Ps.In(p, ps, st)), Nil{}), st, hx, lx, Nil{}, st, w)) -> Sr.Gets(p, tee.t(p, s0, i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  packed(s0, True{}, p, i, ps, st, h, l, hx, lx, w, r, (%ep : {U321.Lt(hx, lx, 8192, 0) == _ : Bool}; Fi.packed(x, Pc.Pl.n(p), hx, lx, md, wh, v)),
    (%Pa.in.t(p, ps, st) : Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, _, Nil{}), st, hx, lx, Nil{}, st, w); g : Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), st, hx, lx, Nil{}, st, w)))

# the code of the first field of a Word names both Bools
def know.t(-n: Nu.Nums, h: Us.Knows(Em.Field.put(Nt.Special.wcon{}, 0n, 0, Nil{}), n)) -> Nu.Used(n, Nt.Name.bool(True{})):
  (a, _) = h
  (x, _) = a
  x

def know.f(-n: Nu.Nums, h: Us.Knows(Em.Field.put(Nt.Special.wcon{}, 0n, 0, Nil{}), n)) -> Nu.Used(n, Nt.Name.bool(False{})):
  (a, _) = h
  (_, b) = a
  (x, _) = b
  x

def cell(s0: Nt.Special, +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: K.Yes(Ct.is_value(x)), +ep: K.No(Ct.Packed(x)), +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match s0:
    case Nt.Special.none{}:
      Sl.load(x, p, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, rx, e)
    case Nt.Special.zero{}:
      is.cell(Nt.Special.zero{}, x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, wh, v, ep, e)
    case Nt.Special.succ{}:
      is.cell(Nt.Special.succ{}, x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, wh, v, ep, e)
    case Nt.Special.wnil{}:
      is.cell(Nt.Special.wnil{}, x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, wh, v, ep, e)
    case Nt.Special.wcon{}:
      is.cell(Nt.Special.wcon{}, x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, wh, v, ep, e)
    case Nt.Special.u32{}:
      is.cell(Nt.Special.u32{}, x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, wh, v, ep, e)
