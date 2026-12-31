# Link: the codes of operations and expressions fit
# =================================================
#
# The code of an expression pushes its word (put). It is valid when the expression is
# (Nt.Exp.is_valid).

import Base
import ../../../../Shared/f32.bend as F32
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/typed.bend as T
import ./adds.bend as Ad
import ./words.bend as Wo
import ./tests.bend as Te
import ../../../../Shared/proofs/nums.bend as Nu

def Is() -> Data:
  Ad.Is()

def Vs() -> Data:
  Ad.Vs()

# Operations
# ----------

type AddsV is Data:
  AddsV{ty: Maybe<&2, T.Out>, sn: Bool, ft: Bool, st: Nat}

def AddsV.ty(v: AddsV) -> Maybe<&2, T.Out>:
  match v: case AddsV{ty, _, _, _}: ty

def AddsV.sn(v: AddsV) -> Bool:
  match v: case AddsV{_, sn, _, _}: sn

def AddsV.ft(v: AddsV) -> Bool:
  match v: case AddsV{_, _, ft, _}: ft

def AddsV.st(v: AddsV) -> Nat:
  match v: case AddsV{_, _, _, st}: st

def AddsV.of(+xs: Is(), +c: Ad.Cx, +vs: Vs()) -> AddsV:
  AddsV{Ad.Typed(xs, c, vs), Ad.Seen(xs, c), Ad.Fits(xs, c), Ad.Sets(xs)}

def AddsV.refl(-xs: Is(), -ps: Is(), -vs: Vs(), -us: Vs(), -c: Ad.Cx,
  +e: {AddsV.of(xs, c, vs) == AddsV.of(ps, c, us) : AddsV}) -> Ad.Adds(xs, ps, vs, us, c):
  (Equal.cong(AddsV, Maybe<&2, T.Out>, AddsV.ty, AddsV.of(xs, c, vs), AddsV.of(ps, c, us), e),
   (Equal.cong(AddsV, Bool, AddsV.sn, AddsV.of(xs, c, vs), AddsV.of(ps, c, us), e),
    (Equal.cong(AddsV, Bool, AddsV.ft, AddsV.of(xs, c, vs), AddsV.of(ps, c, us), e),
     (0n, Equal.cong(AddsV, Nat, AddsV.st, AddsV.of(xs, c, vs), AddsV.of(ps, c, us), e)))))

# the width of what Prim.mid leaves
def Prim.wide(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.u32_add{}: False{}
    case Nt.Prim.u32_sub{}: False{}
    case Nt.Prim.u32_mul{}: False{}
    case _: True{}

def prim.mid(p: Nt.Prim, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Prim.mid(p, ps), ps, Con{True{}, us}, Con{Prim.wide(p), us}, c):
  Nv.prim.at.f(Nu.n99(), AddsV, p,
    q => AddsV.of(Em.Prim.mid(q, ps), c, Con{True{}, us}),
    q => AddsV.of(ps, c, Con{Prim.wide(q), us}),
    q => v => {AddsV.of(Em.Prim.mid(q, ps), c, Con{True{}, us}) == v : AddsV} -> Ad.Adds(Em.Prim.mid(q, ps), ps, Con{True{}, us}, Con{Prim.wide(q), us}, c),
    q => e => AddsV.refl(Em.Prim.mid(q, ps), ps, Con{True{}, us}, Con{Prim.wide(q), us}, c, e), {==}, Unit{})({==})

# d kinds less, for d <= 34
def Down.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(U32.add(2, U32.from_nat(n)), 0)))

def Tail.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(Em.Kind.word(n), Em.Flag.data())))

def down(+d: U32, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: Wo.Plus(Em.Hi(d, 0))) -> Ad.Adds(Em.Kind.down(d, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Bool.not(H.sign(Em.Hi(d, 0))), Ad.Fits(ps, c), Ad.Fits(ps, c), h, {==}), (0n, {==}))))

def tail(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: {Nat.is_le(n, Nu.n32()) == True{} : Bool}) -> Ad.Adds(Em.Put.low(Em.Put.shr(1, Em.I64(Em.Hi(Em.Kind.word(n), Em.Flag.data()), 0, Em.Put.or(ps)))), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, Nu.n32(), n, {==}, h), {==}), (0n, {==}))))

def One.plus(n: Nat) -> Bool:
  Bool.not(H.sign(Em.Hi(U32.add(1, U32.from_nat(n)), 0)))

def fit(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, h: {Nat.is_le(n, Nu.n32()) == True{} : Bool}) -> Ad.Adds(Em.I64(0, Em.Kind.mask(n), Em.Put.and(Em.I64(Em.Hi(Em.Kind.word(n), Em.Flag.data()), 0, Em.Put.or(ps)))), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, (Ad.and(Tail.plus(n), Ad.Fits(ps, c), Ad.Fits(ps, c), Wo.each(~Tail.plus, Nu.n32(), n, {==}, h), {==}), (0n, {==}))))

# p: its number of bits is no more than 32
def Prim.is_valid(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.u32_fit{n}: Nat.is_le(n, Nu.n32())
    case Nt.Prim.word_u32{n}: Nat.is_le(n, Nu.n32())
    case Nt.Prim.word_nat{n}: Nat.is_le(n, Nu.n32())
    case Nt.Prim.word_tail{n}: Nat.is_le(n, Nu.n32())
    case _: True{}

type SeenK is Data:
  SeenK.none{}
  SeenK.t1{}
  SeenK.t2{}
  SeenK.t3{}
  SeenK.t4{}

def SeenK.b(k: SeenK, +t: U32, +c: Ad.Cx, b: Bool) -> Bool:
  match k:
    case SeenK.none{}: b
    case SeenK.t1{}: Ad.Lim.has(Ad.Cx.l(c), t) && b
    case SeenK.t2{}: Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && b)
    case SeenK.t3{}: Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && b))
    case SeenK.t4{}: Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && (Ad.Lim.has(Ad.Cx.l(c), t) && b)))

def seenk.ok(k: SeenK, +t: U32, +c: Ad.Cx, -b: Bool, h: Te.Ok(t, c)) -> {SeenK.b(k, t, c, b) == b : Bool}:
  match k:
    case SeenK.none{}: {==}
    case SeenK.t1{}: Te.t1(t, c, b, h)
    case SeenK.t2{}: Te.t2(t, c, b, h)
    case SeenK.t3{}: Te.t3(t, c, b, h)
    case SeenK.t4{}: Te.t4(t, c, b, h)

def AddsV.seen(k: SeenK, -xs: Is(), -ps: Is(), -vs: Vs(), -us: Vs(), +t: U32, +c: Ad.Cx, h: Te.Ok(t, c),
  +e: {AddsV.of(xs, c, vs) == AddsV{Ad.Typed(ps, c, us), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)} : AddsV}) -> Ad.Adds(xs, ps, vs, us, c):
  (Equal.cong(AddsV, Maybe<&2, T.Out>, AddsV.ty, AddsV.of(xs, c, vs), AddsV{Ad.Typed(ps, c, us), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)}, e),
   (Equal.trans(Bool, Ad.Seen(xs, c), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Seen(ps, c),
      Equal.cong(AddsV, Bool, AddsV.sn, AddsV.of(xs, c, vs), AddsV{Ad.Typed(ps, c, us), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)}, e),
      seenk.ok(k, t, c, Ad.Seen(ps, c), h)),
    (Equal.cong(AddsV, Bool, AddsV.ft, AddsV.of(xs, c, vs), AddsV{Ad.Typed(ps, c, us), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)}, e),
     (0n, Equal.cong(AddsV, Nat, AddsV.st, AddsV.of(xs, c, vs), AddsV{Ad.Typed(ps, c, us), SeenK.b(k, t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)}, e)))))

def Prim.fin.k(p: Nt.Prim) -> SeenK:
  match p:
    case Nt.Prim.nat_add{}: SeenK.t2{}
    case Nt.Prim.nat_sub{}: SeenK.t2{}
    case Nt.Prim.nat_mul{}: SeenK.t2{}
    case Nt.Prim.nat_div{}: SeenK.t2{}
    case Nt.Prim.nat_mod{}: SeenK.t2{}
    case Nt.Prim.u32_div{}: SeenK.t2{}
    case Nt.Prim.u32_mod{}: SeenK.t2{}
    case Nt.Prim.u32_shln{}: SeenK.t2{}
    case Nt.Prim.u32_shrn{}: SeenK.t2{}
    case Nt.Prim.nat_double{}: SeenK.t4{}
    case Nt.Prim.f32{_}: SeenK.t1{}
    case _: SeenK.none{}

type SpecK is Data:
  SpecK.none{}
  SpecK.fit{}
  SpecK.wu32{}
  SpecK.wnat{}
  SpecK.wtail{}
  SpecK.count{}
  SpecK.f32{}

def Prim.spec.k(p: Nt.Prim) -> SpecK:
  match p:
    case Nt.Prim.u32_fit{_}: SpecK.fit{}
    case Nt.Prim.word_u32{_}: SpecK.wu32{}
    case Nt.Prim.word_nat{_}: SpecK.wnat{}
    case Nt.Prim.word_tail{_}: SpecK.wtail{}
    case Nt.Prim.u32_count{_}: SpecK.count{}
    case Nt.Prim.f32{_}: SpecK.f32{}
    case _: SpecK.none{}

def SpecK.eq(a: SpecK, b: SpecK) -> Bool:
  match a b:
    case SpecK.none{} SpecK.none{}: True{}
    case SpecK.fit{} SpecK.fit{}: True{}
    case SpecK.wu32{} SpecK.wu32{}: True{}
    case SpecK.wnat{} SpecK.wnat{}: True{}
    case SpecK.wtail{} SpecK.wtail{}: True{}
    case SpecK.count{} SpecK.count{}: True{}
    case SpecK.f32{} SpecK.f32{}: True{}
    case _ _: False{}

def Prim.fin.d(sp: SpecK, +p: Nt.Prim, +ps: Is(), +us: Vs(), +t: U32, +c: Ad.Cx) -> AddsV:
  match sp:
    case SpecK.none{}: AddsV{Ad.Typed(ps, c, Con{True{}, us}), SeenK.b(Prim.fin.k(p), t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)}
    case _: AddsV.of(Em.Prim.fin(p, t, ps), c, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us))

def prim.fin.count(c0: Nt.Count, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx) -> Ad.Adds(Em.Prim.fin(Nt.Prim.u32_count{c0}, t, ps), ps, Te.Two(Nt.Prim.is_two(Nt.Prim.u32_count{c0}), Prim.wide(Nt.Prim.u32_count{c0}), us), Con{True{}, us}, c):
  match c0:
    case Nt.Count.ones{}: ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Count.zeros{}: ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Count.log{}: ({==}, ({==}, ({==}, (0n, {==}))))

def prim.fin.f32(f0: F32.Flo, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, h: Te.Ok(t, c)) -> Ad.Adds(Em.Prim.fin(Nt.Prim.f32{f0}, t, ps), ps, Te.Two(Nt.Prim.is_two(Nt.Prim.f32{f0}), Prim.wide(Nt.Prim.f32{f0}), us), Con{True{}, us}, c):
  match f0:
    case F32.Flo.add{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.sub{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.mul{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.div{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.sqrt{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.floor{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.ceil{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.trunc{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case F32.Flo.convert{}: ({==}, (Te.t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))

def prim.fin.by(sp: SpecK, +p: Nt.Prim, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, h: Te.Ok(t, c), v: {Prim.is_valid(p) == True{} : Bool},
  esp: {Prim.spec.k(p) == sp : SpecK},
  e: {AddsV.of(Em.Prim.fin(p, t, ps), c, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us)) == Prim.fin.d(sp, p, ps, us, t, c) : AddsV}) -> Ad.Adds(Em.Prim.fin(p, t, ps), ps, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us), Con{True{}, us}, c):
  match sp:
    case SpecK.none{}: AddsV.seen(Prim.fin.k(p), Em.Prim.fin(p, t, ps), ps, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us), Con{True{}, us}, t, c, h, e)
    case SpecK.fit{}: Nv.prim.at(Nu.n24(), p, q => SpecK.eq(SpecK.fit{}, Prim.spec.k(q)), q => {Prim.is_valid(q) == True{} : Bool} -> Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.fit{}, k0), Prim.spec.k(p), SpecK.fit{}, esp), {==}, +n => _ => v0 => fit(n, ps, us, c, v0))(v)
    case SpecK.wu32{}: Nv.prim.at(Nu.n25(), p, q => SpecK.eq(SpecK.wu32{}, Prim.spec.k(q)), q => {Prim.is_valid(q) == True{} : Bool} -> Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.wu32{}, k0), Prim.spec.k(p), SpecK.wu32{}, esp), {==}, +n => _ => v0 => down(U32.add(1, U32.from_nat(n)), ps, us, c, Wo.each(~One.plus, Nu.n32(), n, {==}, v0)))(v)
    case SpecK.wnat{}: Nv.prim.at(Nu.n26(), p, q => SpecK.eq(SpecK.wnat{}, Prim.spec.k(q)), q => {Prim.is_valid(q) == True{} : Bool} -> Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.wnat{}, k0), Prim.spec.k(p), SpecK.wnat{}, esp), {==}, +n => _ => v0 => down(U32.add(2, U32.from_nat(n)), ps, us, c, Wo.each(~Down.plus, Nu.n32(), n, {==}, v0)))(v)
    case SpecK.wtail{}: Nv.prim.at(Nu.n28(), p, q => SpecK.eq(SpecK.wtail{}, Prim.spec.k(q)), q => {Prim.is_valid(q) == True{} : Bool} -> Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.wtail{}, k0), Prim.spec.k(p), SpecK.wtail{}, esp), {==}, +n => _ => v0 => tail(n, ps, us, c, v0))(v)
    case SpecK.count{}: Nv.prim.at(Nu.n22(), p, q => SpecK.eq(SpecK.count{}, Prim.spec.k(q)), q => Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.count{}, k0), Prim.spec.k(p), SpecK.count{}, esp), {==}, +c0 => _ => prim.fin.count(c0, ps, us, t, c))
    case SpecK.f32{}: Nv.prim.at(Nu.n29(), p, q => SpecK.eq(SpecK.f32{}, Prim.spec.k(q)), q => Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c), Equal.cong(SpecK, Bool, k0 => SpecK.eq(SpecK.f32{}, k0), Prim.spec.k(p), SpecK.f32{}, esp), {==}, +f0 => _ => prim.fin.f32(f0, ps, us, t, c, h))

def prim.fin(p: Nt.Prim, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Te.Ok(t, c), v: {Prim.is_valid(p) == True{} : Bool}) -> Ad.Adds(Em.Prim.fin(p, t, ps), ps, Te.Two(Nt.Prim.is_two(p), Prim.wide(p), us), Con{True{}, us}, c):
  Nv.prim.at.f(Nu.n99(), AddsV, p,
    q => AddsV.of(Em.Prim.fin(q, t, ps), c, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us)),
    q => Prim.fin.d(Prim.spec.k(q), q, ps, us, t, c),
    q => w => {Prim.is_valid(q) == True{} : Bool} -> {AddsV.of(Em.Prim.fin(q, t, ps), c, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us)) == w : AddsV} -> Ad.Adds(Em.Prim.fin(q, t, ps), ps, Te.Two(Nt.Prim.is_two(q), Prim.wide(q), us), Con{True{}, us}, c),
    +q => v0 => e => prim.fin.by(Prim.spec.k(q), q, ps, us, t, c, h, v0, {==}, e), {==}, Unit{})(v, {==})

def Op.wide(o: Nt.Op) -> Bool:
  match o:
    case Nt.Op.prim{p}: Prim.wide(p)
    case _: True{}

def op.mid(o: Nt.Op, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Op.mid(o, ps), ps, Con{True{}, us}, Con{Op.wide(o), us}, c):
  Nv.op.at.f(9n, AddsV, o,
    q => AddsV.of(Em.Op.mid(q, ps), c, Con{True{}, us}),
    q => AddsV.of(ps, c, Con{Op.wide(q), us}),
    q => v => {AddsV.of(Em.Op.mid(q, ps), c, Con{True{}, us}) == v : AddsV} -> Ad.Adds(Em.Op.mid(q, ps), ps, Con{True{}, us}, Con{Op.wide(q), us}, c),
    q => e => AddsV.refl(Em.Op.mid(q, ps), ps, Con{True{}, us}, Con{Op.wide(q), us}, c, e),
    {==}, +p => _ => prim.mid(p, ps, us, c))({==})

def prim.valid(p: Nt.Prim, h: {Nt.Op.is_valid(Nt.Op.prim{p}) == True{} : Bool}) -> {Prim.is_valid(p) == True{} : Bool}:
  Nv.prim.at.f(Nu.n99(), Bool, p, q => Prim.is_valid(q), q => Nt.Op.is_valid(Nt.Op.prim{q}),
    q => b => {Nt.Op.is_valid(Nt.Op.prim{q}) == True{} : Bool} -> {b == True{} : Bool},
    _ => h0 => h0, {==}, Unit{})(h)

def Op.fin.k(o: Nt.Op) -> SeenK:
  match o:
    case Nt.Op.cons{}: SeenK.t2{}
    case Nt.Op.snoc{}: SeenK.t2{}
    case Nt.Op.build{}: SeenK.t2{}
    case Nt.Op.size{}: SeenK.t2{}
    case Nt.Op.from{}: SeenK.t2{}
    case Nt.Op.count{}: SeenK.t3{}
    case Nt.Op.right{}: SeenK.t4{}
    case Nt.Op.left{}: SeenK.t4{}
    case _: SeenK.none{}

def op.fin(o: Nt.Op, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Te.Ok(t, c), v: {Nt.Op.is_valid(o) == True{} : Bool}) -> Ad.Adds(Em.Op.fin(o, t, ps), ps, Te.Two(Em.Op.is_two(o), Op.wide(o), us), Con{True{}, us}, c):
  Nv.op.at.f(9n, AddsV, o,
    q => AddsV.of(Em.Op.fin(q, t, ps), c, Te.Two(Em.Op.is_two(q), Op.wide(q), us)),
    q => AddsV{Ad.Typed(ps, c, Con{True{}, us}), SeenK.b(Op.fin.k(q), t, c, Ad.Seen(ps, c)), Ad.Fits(ps, c), Ad.Sets(ps)},
    q => w => {Nt.Op.is_valid(q) == True{} : Bool} -> {AddsV.of(Em.Op.fin(q, t, ps), c, Te.Two(Em.Op.is_two(q), Op.wide(q), us)) == w : AddsV} -> Ad.Adds(Em.Op.fin(q, t, ps), ps, Te.Two(Em.Op.is_two(q), Op.wide(q), us), Con{True{}, us}, c),
    +q => _ => e => AddsV.seen(Op.fin.k(q), Em.Op.fin(q, t, ps), ps, Te.Two(Em.Op.is_two(q), Op.wide(q), us), Con{True{}, us}, t, c, h, e),
    {==}, +p => v0 => _ => prim.fin(p, ps, us, t, c, h, prim.valid(p, v0)))(v, {==})

def Shift.small(n: Nat) -> Bool:
  U32.is_lt(U32.from_nat(n), 64)

def shift.small(+n: Nat, h: {Nat.is_lt(n, Nu.n32()) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(n), 64) == True{} : Bool}:
  Wo.each(~Shift.small, Nu.n31(), n, {==}, K.lt.le(n, Nu.n32(), h))

# a shift by a constant
def by.shift.if(ok: Bool, op: Em.Opcode, +n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx, e: {Nat.is_lt(n, Nu.n32()) == ok : Bool},
  ok_ty: {Ad.Typed(Em.Shift.by(True{}, op, U32.from_nat(n), ps), c, Con{True{}, us}) == Ad.Typed(ps, c, Con{True{}, us}) : Maybe<&2, T.Out>},
  ok_sn: {Ad.Seen(Em.Shift.by(True{}, op, U32.from_nat(n), ps), c) == Ad.Seen(ps, c) : Bool},
  ok_ft: {Ad.Fits(Em.Shift.by(True{}, op, U32.from_nat(n), ps), c) == (U32.is_lt(U32.from_nat(n), 64) && Ad.Fits(ps, c)) : Bool},
  ok_st: {Ad.Sets(Em.Shift.by(True{}, op, U32.from_nat(n), ps)) == Ad.Sets(ps) : Nat}) -> Ad.Adds(Em.Shift.by(ok, op, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match ok:
    case True{}:
      (ok_ty, (ok_sn, (Equal.trans(Bool, Ad.Fits(Em.Shift.by(True{}, op, U32.from_nat(n), ps), c), U32.is_lt(U32.from_nat(n), 64) && Ad.Fits(ps, c), Ad.Fits(ps, c), ok_ft, Ad.and(U32.is_lt(U32.from_nat(n), 64), Ad.Fits(ps, c), Ad.Fits(ps, c), shift.small(n, e), {==})), (0n, ok_st))))
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def by.shl(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, Nu.n32()), Em.Opcode.shl32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  by.shift.if(Nat.is_lt(n, Nu.n32()), Em.Opcode.shl32{}, n, ps, us, c, {==}, {==}, {==}, {==}, {==})

def by.shr(+n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Shift.by(Nat.is_lt(n, Nu.n32()), Em.Opcode.shr32{}, U32.from_nat(n), ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  by.shift.if(Nat.is_lt(n, Nu.n32()), Em.Opcode.shr32{}, n, ps, us, c, {==}, {==}, {==}, {==}, {==})
