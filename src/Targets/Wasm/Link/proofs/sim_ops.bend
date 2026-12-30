# Link: each operation
# ====================
#
# mid and fin: the two parts of the code of any operation, when Native gives a result.

import Base
import ../../../../Shared/f32.bend as F32
import ./ops_flo.bend as Of
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./sim_op2.bend as Tw
import ./sim_prim.bend as Pn
import ./sim_prim2.bend as Pu
import ./good.bend as Go
import ./ops_word.bend as Wo
import ./ops_none.bend as No
import ./ops_adr.bend as Oa
import ./ops_arr.bend as Oy
import ./ops_tag.bend as Ot
import ./ops_nat.bend as On
import ./ops_u32.bend as Ou
import ./ops_div.bend as Od
import ./ops_u.bend as Ow
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./uses.bend as Us
import ./sim_tests.bend as Se
import ../../../../Program/impl.bend as Pg
import ../../shared/proofs/code.bend as C
import ../../Model/shared/shared/syntax.bend as Sx
import ./ops_view.bend as Vw

# A Bool
# ------

def bit.if(a: Bool, b: Bool) -> {a == Maybe.default(&2, Bool, Pg.Program.unbit.if(a, b), False{}) : Bool}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# x is the constructor True when its bit is
def bit.of(x: Nt.Wd) -> {Ct.Bare(x, Nt.Name.bool(True{})) == Wo.Bit(x) : Bool}:
  Nv.wd.at.f(1n, Bool, x, v => Ct.Bare(v, Nt.Name.bool(True{})), v => Wo.Bit(v),
    v => b => {b == Wo.Bit(v) : Bool}, _ => {==}, {==},
    +k => bit.if(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())))

def bit.value(x: Nt.Wd, h: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) -> {Ct.is_value(x) == True{} : Bool}:
  Nv.wd.at(1n, x, v => Maybe.is_some(&2, Bool, Nt.Wd.bit(v)), v => {Ct.is_value(v) == True{} : Bool}, h, {==}, _ => _ => {==})

def some.of(u: Maybe<&2, Bool>, -c: Nat, -x0: Word(c), -w: Nt.Wd, -f: Maybe<&2, Bool> -> Maybe<&2, Nt.Wd>,
  e0: {f(None{}) == None{} : Maybe<&2, Nt.Wd>}, e: {f(u) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, u) == True{} : Bool}:
  match u:
    case Some{_}: {==}
    case None{}: K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, None{}) == True{} : Bool}, w, Equal.trans(Maybe<&2, Nt.Wd>, None{}, f(None{}), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, f(None{}), None{}, e0), e))

def cons.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.cons{}, x, v), w, _ => {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, e, {==},
    +c => +x0 => +e0 => some.of(Nt.Wd.bit(x), c, x0, w, u => Nt.Op.cons.of(u, c, x0), {==}, (%No.cons(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)))

def snoc.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.snoc{}, x, v), w, _ => {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, e, {==},
    +c => +x0 => +e0 => some.of(Nt.Wd.bit(x), c, x0, w, u => Nt.Op.snoc.of(u, c, x0), {==}, (%No.snoc(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)))

# a value is no bytes of the host
def whole(x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, v: {Ct.is_value(x) == True{} : Bool}, w: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
  Nv.wd.at.f2(18n, 20n, Type, x, u => Re.Is(n, u, hx, lx), u => Re.Whole(n, u, hx, lx),
    u => T => {Ct.is_value(u) == True{} : Bool} -> T -> Re.Whole(n, u, hx, lx),
    _ => _ => r => r, {==},
    +ws => +pg => v1 => _ => K.ff(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), v1),
    +bs => v1 => _ => K.ff(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), v1))(v, w)

def bit.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +s: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) ->
  Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}, st}):
  +v = bit.value(x, s)
  %bit.of(x) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  %Fi.bare(x, Pc.Pl.n(p), hx, lx, m, whole(x, Pc.Pl.n(p), hx, lx, v, rx), v, Nt.Name.bool(True{}), ut) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  Pc.frag(p, Em.Put.bit(ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{0, Bool.to_u32(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)))}, st}, h, l, r, {==}, {==})

# All operations
# --------------

# what mid leaves of the word x
def Prim.Mid(q: Nt.Prim, hx: U32, lx: U32) -> Fg.El:
  match q:
    case Nt.Prim.nat_mul{}: Fg.El.w{0, lx}
    case Nt.Prim.nat_div{}: Fg.El.w{0, lx}
    case Nt.Prim.nat_mod{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_div{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_mod{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_shln{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_shrn{}: Fg.El.w{0, lx}
    case Nt.Prim.u32_add{}: Fg.El.u{lx}
    case Nt.Prim.u32_sub{}: Fg.El.u{lx}
    case Nt.Prim.u32_mul{}: Fg.El.u{lx}
    case _: Fg.El.w{hx, lx}

def Mid(o: Nt.Op, x: Nt.Wd, hx: U32, lx: U32) -> Fg.El:
  match o:
    case Nt.Op.prim{q}: Prim.Mid(q, hx, lx)
    case Nt.Op.cons{}: Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}
    case Nt.Op.snoc{}: Fg.El.w{0, Bool.to_u32(Wo.Bit(x))}
    case Nt.Op.build{}: Fg.El.w{U32.shln(lx, 7n), 0}
    case Nt.Op.move{}: Fg.El.w{hx, 0}
    case Nt.Op.size{}: Fg.El.w{0, U32.shrn(hx, 13n)}
    case _: Fg.El.w{hx, lx}

type MidK is Data:
  MidK.low{}
  MidK.wrap{}
  MidK.none{}

def Prim.mid.k(q: Nt.Prim) -> MidK:
  match q:
    case Nt.Prim.nat_mul{}: MidK.low{}
    case Nt.Prim.nat_div{}: MidK.low{}
    case Nt.Prim.nat_mod{}: MidK.low{}
    case Nt.Prim.u32_div{}: MidK.low{}
    case Nt.Prim.u32_mod{}: MidK.low{}
    case Nt.Prim.u32_shln{}: MidK.low{}
    case Nt.Prim.u32_shrn{}: MidK.low{}
    case Nt.Prim.u32_add{}: MidK.wrap{}
    case Nt.Prim.u32_sub{}: MidK.wrap{}
    case Nt.Prim.u32_mul{}: MidK.wrap{}
    case _: MidK.none{}

def MidK.code(k: MidK, ps: Pc.Is()) -> Pc.Is():
  match k:
    case MidK.low{}: Em.Put.low(ps)
    case MidK.wrap{}: Em.Put.wrap(ps)
    case MidK.none{}: ps

def MidK.el(k: MidK, hx: U32, lx: U32) -> Fg.El:
  match k:
    case MidK.low{}: Fg.El.w{0, lx}
    case MidK.wrap{}: Fg.El.u{lx}
    case MidK.none{}: Fg.El.w{hx, lx}

def midk.run(k: MidK, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, MidK.code(k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{MidK.el(k, hx, lx), st}):
  match k:
    case MidK.low{}: Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case MidK.wrap{}: Pu.wrap(p, ps, hx, lx, st, h, l, r)
    case MidK.none{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def prim.mid(q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Prim.mid(q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Prim.Mid(q, hx, lx), st}):
  Nv.prim.at.f(99n, Pair(Pc.Is(), Fg.El), q,
    z => (Em.Prim.mid(z, ps), Prim.Mid(z, hx, lx)),
    z => (MidK.code(Prim.mid.k(z), ps), MidK.el(Prim.mid.k(z), hx, lx)),
    _ => pr => Pc.Runs(p, Pair.fst(Pc.Is(), Fg.El, pr), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Pair.snd(Pc.Is(), Fg.El, pr), st}),
    +z => midk.run(Prim.mid.k(z), p, ps, hx, lx, st, h, l, r), {==}, Unit{})

type OpMidK is Data:
  OpMidK.prim{}
  OpMidK.cons{}
  OpMidK.snoc{}
  OpMidK.build{}
  OpMidK.move{}
  OpMidK.size{}
  OpMidK.none{}

def Op.mid.k(o: Nt.Op) -> OpMidK:
  match o:
    case Nt.Op.prim{_}: OpMidK.prim{}
    case Nt.Op.cons{}: OpMidK.cons{}
    case Nt.Op.snoc{}: OpMidK.snoc{}
    case Nt.Op.build{}: OpMidK.build{}
    case Nt.Op.move{}: OpMidK.move{}
    case Nt.Op.size{}: OpMidK.size{}
    case _: OpMidK.none{}

def OpMidK.eq(a: OpMidK, b: OpMidK) -> Bool:
  match a b:
    case OpMidK.prim{} OpMidK.prim{}: True{}
    case OpMidK.cons{} OpMidK.cons{}: True{}
    case OpMidK.snoc{} OpMidK.snoc{}: True{}
    case OpMidK.build{} OpMidK.build{}: True{}
    case OpMidK.move{} OpMidK.move{}: True{}
    case OpMidK.size{} OpMidK.size{}: True{}
    case OpMidK.none{} OpMidK.none{}: True{}
    case _ _: False{}

def OpMidK.pr(k: OpMidK, +o: Nt.Op, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32) -> Pair(Pc.Is(), Fg.El):
  match k:
    case OpMidK.none{}: (ps, Fg.El.w{hx, lx})
    case _: (Em.Op.mid(o, ps), Mid(o, x, hx, lx))

def mid.by(k: OpMidK, +o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)), +e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>},
  ek: {Op.mid.k(o) == k : OpMidK}) -> Pc.Runs(p, Pair.fst(Pc.Is(), Fg.El, OpMidK.pr(k, o, ps, x, hx, lx)), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Pair.snd(Pc.Is(), Fg.El, OpMidK.pr(k, o, ps, x, hx, lx)), st}):
  match k:
    case OpMidK.none{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case OpMidK.prim{}: Nv.op.at(9n, o, z => OpMidK.eq(OpMidK.prim{}, Op.mid.k(z)), z => Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.prim{}, k0), Op.mid.k(o), OpMidK.prim{}, ek), {==}, +q => _ => prim.mid(q, p, ps, hx, lx, st, h, l, r))
    case OpMidK.cons{}: Nv.op.at(2n, o, z => OpMidK.eq(OpMidK.cons{}, Op.mid.k(z)), z => Us.Knows(Em.Op.mid(z, Nil{}), Pc.Pl.n(p)) -> {Nt.Op.run(z, x, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.cons{}, k0), Op.mid.k(o), OpMidK.cons{}, ek), {==}, _ => g0 => e0 => bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, K.p2.fst(Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), Unit, g0), cons.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(Nt.Op.cons{}, x, y, w, e0)))))(g, e)
    case OpMidK.snoc{}: Nv.op.at(3n, o, z => OpMidK.eq(OpMidK.snoc{}, Op.mid.k(z)), z => Us.Knows(Em.Op.mid(z, Nil{}), Pc.Pl.n(p)) -> {Nt.Op.run(z, x, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.snoc{}, k0), Op.mid.k(o), OpMidK.snoc{}, ek), {==}, _ => g0 => e0 => bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, K.p2.fst(Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), Unit, g0), snoc.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(Nt.Op.snoc{}, x, y, w, e0)))))(g, e)
    case OpMidK.build{}: Nv.op.at(6n, o, z => OpMidK.eq(OpMidK.build{}, Op.mid.k(z)), z => Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.build{}, k0), Op.mid.k(o), OpMidK.build{}, ek), {==}, _ => Tw.build.mid(p, ps, hx, lx, st, h, l, r))
    case OpMidK.move{}: Nv.op.at(10n, o, z => OpMidK.eq(OpMidK.move{}, Op.mid.k(z)), z => Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.move{}, k0), Op.mid.k(o), OpMidK.move{}, ek), {==}, _ => Tw.move.mid(p, ps, hx, lx, st, h, l, r))
    case OpMidK.size{}: Nv.op.at(13n, o, z => OpMidK.eq(OpMidK.size{}, Op.mid.k(z)), z => Pc.Runs(p, Em.Op.mid(z, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(z, x, hx, lx), st}), Equal.cong(OpMidK, Bool, k0 => OpMidK.eq(OpMidK.size{}, k0), Op.mid.k(o), OpMidK.size{}, ek), {==}, _ => Tw.size.mid(p, ps, hx, lx, st, h, l, r))

def mid(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Pc.Runs(p, Em.Op.mid(o, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Mid(o, x, hx, lx), st}):
  Nv.op.at.f(99n, Pair(Pc.Is(), Fg.El), o,
    z => (Em.Op.mid(z, ps), Mid(z, x, hx, lx)),
    z => OpMidK.pr(Op.mid.k(z), z, ps, x, hx, lx),
    z => pr => Us.Knows(Em.Op.mid(z, Nil{}), Pc.Pl.n(p)) -> {Nt.Op.run(z, x, y) == Some{w} : Maybe<&2, Nt.Wd>} -> Pc.Runs(p, Pair.fst(Pc.Is(), Fg.El, pr), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Pair.snd(Pc.Is(), Fg.El, pr), st}),
    +z => g0 => e0 => mid.by(Op.mid.k(z), z, p, ps, x, y, hx, lx, st, h, l, w, r, m, rx, g0, e0, {==}), {==}, Unit{})(g, e)

def prim.fin(q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Se.Second(Em.Op.is_two(Nt.Op.prim{q}), Pc.Pl.n(p), y, hy, ly),
  +e: {Nt.Op.calc(Nt.Op.prim{q}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(Nt.Op.prim{q}, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(Nt.Op.prim{q}), hy, ly, Mid(Nt.Op.prim{q}, x, hx, lx), st), h, l, ps, w, st):
  match q:
    case Nt.Prim.nat_add{}: On.nat_add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_sub{}: On.nat_sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_mul{}: On.nat_mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_div{}: Od.nat_div(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_mod{}: Od.nat_mod(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_div{}: Od.u32_div(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_mod{}: Od.u32_mod(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_add{}: Ou.u32_add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_sub{}: Ou.u32_sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_mul{}: Ou.u32_mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_and{}: Ou.u32_and(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_or{}: Ou.u32_or(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_xor{}: Ou.u32_xor(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_shln{}: Ou.u32_shln(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.u32_shrn{}: Ou.u32_shrn(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Prim.nat_double{}: On.nat_double(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.nat_pred{}: On.nat_pred(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_not{}: Ou.u32_not(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_inc{}: Ou.u32_inc(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_shl{}: Ou.u32_shl(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_shr{}: Ou.u32_shr(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_to_nat{}: Ou.u32_to_nat(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_count{+c0}: Ou.u32_count(x, c0, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_from_nat{}: Ou.u32_from_nat(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.u32_fit{+j}: Ou.u32_fit(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_u32{+j}: Ou.word_u32(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.f32{+o}: Of.fin(F32.Flo.is_two(o), o, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, {==}, ry, Of.reads(o, x, y, w, e))
    case Nt.Prim.u32_word{}: Ou.u32_word(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_nat{+j}: Ou.word_nat(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Prim.word_tail{+j}: Ou.word_tail(x, y, j, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)

def fin(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Se.Second(Em.Op.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Em.Op.is_two(o), hy, ly, Mid(o, x, hx, lx), st), h, l, ps, w, st):
  match o:
    case Nt.Op.prim{q}: prim.fin(q, p, ps, x, y, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.plus{}: Oa.plus(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.minus{}: Oa.minus(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.at{}: Oa.at(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.span{}: Oa.span(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.add{}: Oa.add(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.sub{}: Oa.sub(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.slot{}: Oa.slot(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.half{}: Oa.half(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.words{}: Oa.words(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.build{}: Ot.build(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.move{}: Ot.move(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.q1{}: Ot.q1(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.succ{}: Ot.succ(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.label{}: Ot.label(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.odd{}: Ot.odd(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.data{}: Ot.data(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.adr{}: Ot.adr(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.fwd{}: Ot.fwd(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.u32_of_num{}: Ot.u32_of_num(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.cons{}: Wo.cons(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case Nt.Op.snoc{}: Wo.snoc(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, ry, e, f)
    case Nt.Op.to_u32{}: Wo.to_u32(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.size{}: Wo.size(y, x, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.mul{}: Oy.mul(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.num{}: Oy.num(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.arr{}: Oy.arr(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.share{}: Ow.share(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.fresh{}: Ow.fresh(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.keep{}: Ow.keep(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.own{}: Ow.own(x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, m, rx, ry, e, f)
    case Nt.Op.count{}: Oy.count(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.from{}: Oy.from(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.right{}: Oy.right(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
    case Nt.Op.left{}: Oy.left(x, y, p, ps, hx, lx, st, h, l, w, r, m, rx, e, f)
