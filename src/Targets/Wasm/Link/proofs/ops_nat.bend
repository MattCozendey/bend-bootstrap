# Link: arithmetic on Nats
# ========================
#
# For each such operation: when Native gives a result, the code leaves its word (Go.Good).

import Base
import ./ops_case.bend as Oc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/frag.bend as Fg
import ./compare.bend as Cm
import ./place.bend as Pc
import ./sim_op.bend as Op
import ./sim_prim.bend as Pn
import ./good.bend as Go
import ../../../../Shared/proofs/nums.bend as Nu

# Results
# -------

# a Nat, or none{} when no word holds it
def nat.res(b: Bool, +M: Nat, +p: Pc.Pl, -xs: Pc.Is(), -su: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -st: Pc.Els(), +eb: {Nt.Nat.fits(M) == b : Bool}, g: Op.Gives(p, xs, su, h, l, ps, Pn.Nh(b), Pn.Nl(b, M), st)) -> Go.Good(p, xs, su, h, l, ps, Nt.Wd.nat.if(b, M), st):
  match b:
    case True{}:
      (((%Equal.sym(Bool, Nt.Nat.fits(M), True{}, eb) : {Nt.Op.fit(_, Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.nat{M}) == Some{Nt.Wd.nat{M}} : Maybe<&2, Nt.Wd>}), Unit{}), g)
    case False{}:
      (({==}, Unit{}), g)

# a Nat that fits
def nat.is(+M: Nat, h: {Nt.Nat.fits(M) == True{} : Bool}) -> {Nt.Wd.nat.if(Nt.Nat.fits(M), M) == Nt.Wd.nat{M} : Nt.Wd}:
  %Equal.sym(Bool, Nt.Nat.fits(M), True{}, h) : {Nt.Wd.nat.if(_, M) == Nt.Wd.nat{M} : Nt.Wd}
  {==}

# the bits of a U32
def bits(u: U32) -> Word(Nu.n32()):
  match u:
    case U32{w}:
      w

def bits.of(u: U32) -> {u == U32{bits(u)} : U32}:
  match u:
    case U32{_}:
      {==}

def bits.wd(u: U32) -> {Nt.Number.wd(Nt.Number.u32{u}) == Nt.Wd.u32{bits(u)} : Nt.Wd}:
  match u:
    case U32{_}:
      {==}

def sub.fits.if(b: Bool, +a: Nat, +c: Nat, +e: {Nat.is_le(c, a) == b : Bool}, h: {N.fits(Nu.n32(), a) == True{} : Bool}) -> {N.fits(Nu.n32(), Nat.sub(a, c)) == True{} : Bool}:
  match b:
    case True{}:
      N.fits.part(c, Nu.n32(), Nat.sub(a, c), (%Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, K.le.sub(c, a, e)) : {N.fits(Nu.n32(), _) == True{} : Bool}; h : {N.fits(Nu.n32(), Nat.add(c, Nat.sub(a, c))) == True{} : Bool}))
    case False{}:
      %Equal.sym(Nat, Nat.sub(a, c), 0n, Pn.sub.none(a, c, e)) : {N.fits(Nu.n32(), _) == True{} : Bool}
      {==}

def sub.fits(+a: Nat, +c: Nat, h: {N.fits(Nu.n32(), a) == True{} : Bool}) -> {Nt.Nat.fits(Nat.sub(a, c)) == True{} : Bool}:
  Lm.fits.back(Nat.sub(a, c), sub.fits.if(Nat.is_le(c, a), a, c, {==}, h))

# Nats
# ----

def nat.some(+a: Nat, fits: {Nt.Nat.fits(a) == True{} : Bool}) ->
  {Some{Nt.Wd.nat.if(Nt.Nat.fits(a), a)} == Some{Nt.Wd.nat{a}} : Maybe<&2, Nt.Wd>}:
  Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, v => Some{v}, Nt.Wd.nat.if(Nt.Nat.fits(a), a), Nt.Wd.nat{a}, nat.is(a, fits))

def nat_add(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_add{}}, x, y):
  Oc.first.nat(Nt.Prim.nat_add{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +a =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.nat_add{}}, Nt.Wd.nat{a}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.nat_add{}}, Nt.Wd.nat{a}, Nt.Wd.nat{c}, True{}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c)), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => _ =>
          nat.res(Nt.Nat.fits(Nat.add(a, c)), Nat.add(a, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_add{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{2064, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_add(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_mul(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_mul{}}, x, y):
  Oc.first.nat(Nt.Prim.nat_mul{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +a =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.nat_mul{}}, Nt.Wd.nat{a}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.nat_mul{}}, Nt.Wd.nat{a}, Nt.Wd.nat{c}, True{}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c)), {==},
        _ => _ => {==},
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => _ =>
          nat.res(Nt.Nat.fits(Nat.mul(a, c)), Nat.mul(a, c), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_mul{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(c)}, Con{Fg.El.w{0, U32.from_nat(a)}, st}}, h, l, ps, st, {==}, Pn.nat_mul(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_sub(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_sub{}}, x, y):
  Oc.first.nat(Nt.Prim.nat_sub{}, x, y, _ => _ => {==}, _ => _ => _ => {==}, +a =>
    Oc.right(7n, Nt.Op.prim{Nt.Prim.nat_sub{}}, Nt.Wd.nat{a}, y, {==}, +c =>
      Oc.run(Nt.Op.prim{Nt.Prim.nat_sub{}}, Nt.Wd.nat{a}, Nt.Wd.nat{c}, True{}, Nt.Wd.nat{Nat.sub(a, c)}, {==},
        +n => +ox => nat.some(Nat.sub(a, c), sub.fits(a, c, Cm.nat.fits(a, n, ox))),
        +p => +ps => +st => +h => +l => +r => _ => +ox => +oy => _ => +fv =>
          ((fv, Unit{}), Pn.nat_sub(p, ps, a, c, Cm.nat.fits(a, Pc.Pl.n(p), ox), Cm.nat.fits(c, Pc.Pl.n(p), oy), st, h, l, r)))))

def nat_double(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_double{}}, x, y):
  Oc.left(7n, Nt.Op.prim{Nt.Prim.nat_double{}}, x, y, {==}, +a =>
    Oc.run(Nt.Op.prim{Nt.Prim.nat_double{}}, Nt.Wd.nat{a}, y, True{}, Nt.Wd.nat.if(Nt.Nat.fits(Nat.double(a)), Nat.double(a)), {==}, _ => _ => {==},
      +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => _ =>
        nat.res(Nt.Nat.fits(Nat.double(a)), Nat.double(a), p, Em.Op.fin(Nt.Op.prim{Nt.Prim.nat_double{}}, Pc.Pl.t(p), ps), Con{Fg.El.w{2064, U32.from_nat(a)}, st}, h, l, ps, st, {==}, Pn.nat_double(p, ps, a, Cm.nat.fits(a, Pc.Pl.n(p), ox), st, h, l, r))))

def nat_pred.go(n: Nat, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_pred{}}, Nt.Wd.nat{n}, y):
  match n:
    case 0n: Oc.failed(Nt.Op.prim{Nt.Prim.nat_pred{}}, Nt.Wd.nat{0n}, y)
    case 1n++a:
      Oc.run(Nt.Op.prim{Nt.Prim.nat_pred{}}, Nt.Wd.nat{1n+a}, y, True{}, Nt.Wd.nat{a}, {==},
        +n => +ox => nat.some(a, Lm.fits.back(a, N.fits.pred(Nu.n32(), a, Cm.nat.fits(1n+a, n, ox)))),
        +p => +ps => +st => +h => +l => +r => _ => +ox => _ => _ => +fv =>
          ((fv, Unit{}), Pn.nat_pred(p, ps, a, Cm.nat.fits(1n+a, Pc.Pl.n(p), ox), st, h, l, r)))

def nat_pred(+x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y):
  Oc.left(7n, Nt.Op.prim{Nt.Prim.nat_pred{}}, x, y, {==}, +a => nat_pred.go(a, y))
