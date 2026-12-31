# Link: quotients and remainders
# ==============================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ./ops_case.bend as Oc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/divide.bend as Dv
import ../../shared/proofs/frag.bend as Fg
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_div.bend as Sv
import ./good.bend as Go
import ./ops_nat.bend as Bt
import ../../../../Shared/proofs/nums.bend as Nu

# Nats
# ----

def nat_div(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_div{}}, x, y):
  Oc.first.nat(Nt.Prim.nat_div{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +a =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.nat_div{}}, Nt.Wd.nat{a}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.nat_div{}}, Nt.Wd.nat{a}, Nt.Wd.nat{c}, True{}, Nt.Wd.nat{Nat.div(a, c)}, {==},
        +n => +ox => Bt.nat.some(Nat.div(a, c), Lm.fits.back(Nat.div(a, c), Dv.div.fits(Nu.n32(), a, c, Cm.nat.fits(a, n, ox)))),
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Sv.div.of(p, ps, Em.Kind.nat(), 2064, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_mod(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_mod{}}, x, y):
  Oc.first.nat(Nt.Prim.nat_mod{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +a =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.nat_mod{}}, Nt.Wd.nat{a}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.nat_mod{}}, Nt.Wd.nat{a}, Nt.Wd.nat{c}, True{}, Nt.Wd.nat{Nat.mod(a, c)}, {==},
        +n => +ox => Bt.nat.some(Nat.mod(a, c), Lm.fits.back(Nat.mod(a, c), Dv.mod.fits(Nu.n32(), a, c, Cm.nat.fits(a, n, ox)))),
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Sv.rem.of(p, ps, Em.Kind.nat(), 2064, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

# U32s
# ----

def u32_div(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_div{}}, x, y):
  Oc.first.u32(Nt.Prim.u32_div{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +x0 =>
    Oc.right(9n, Nt.Op.prim{Nt.Prim.u32_div{}}, Nt.Wd.u32{x0}, y, {==}, +y0 =>
      Oc.run(Nt.Op.prim{Nt.Prim.u32_div{}}, Nt.Wd.u32{x0}, Nt.Wd.u32{y0}, True{}, Nt.Number.wd(Nt.Number.u32{U32.div(U32{x0}, U32{y0})}), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => _ =>
          Go.u32(U32.div(U32{x0}, U32{y0}), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_div{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{y0}}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Sv.u32_div(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))

def u32_mod(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.u32_mod{}}, x, y):
  Oc.first.u32(Nt.Prim.u32_mod{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +x0 =>
    Oc.right(9n, Nt.Op.prim{Nt.Prim.u32_mod{}}, Nt.Wd.u32{x0}, y, {==}, +y0 =>
      Oc.run(Nt.Op.prim{Nt.Prim.u32_mod{}}, Nt.Wd.u32{x0}, Nt.Wd.u32{y0}, True{}, Nt.Number.wd(Nt.Number.u32{U32.mod(U32{x0}, U32{y0})}), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => _ => _ => _ => _ =>
          Go.u32(U32.mod(U32{x0}, U32{y0}), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.u32_mod{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2192, U32{y0}}, Con{Fg.El.w{0, U32{x0}}, st}}, h, l, ps, st, Sv.u32_mod(p, ps, U32{x0}, U32{y0}, st, h, l, r)))))
