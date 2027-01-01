# Link: each operation
# ====================
#
# mid and fin: the two parts of the code of any operation, when Native gives a result.

import Base
import ./ops_case.bend as Oc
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
import ../../../../Program/impl.bend as Pg
import ../../shared/proofs/code.bend as C
import ../../Model/shared/shared/syntax.bend as Sx
import ./ops_view.bend as Vw
import ../../../shared/proofs/fit.bend as Fit
import ../../../../Shared/proofs/nums.bend as Nms

# A Bool
# ------

def bit.if(a: Bool, b: Bool) -> {a == Maybe.default(&2, Bool, Pg.Program.unbit.if(a, b), False{}) : Bool}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# x is the constructor True when its bit is
def bit.of(x: Nt.Wd) -> {Ct.Bare(x, Nt.Name.bool(True{})) == Oc.Bit(x) : Bool}:
  Nv.wd.at.f(1n, Bool, x, v => Ct.Bare(v, Nt.Name.bool(True{})), v => Oc.Bit(v),
    v => b => {b == Oc.Bit(v) : Bool}, _ => {==}, {==},
    +k => bit.if(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())))

def bit.value(x: Nt.Wd, h: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) -> {Ct.is_value(x) == True{} : Bool}:
  Nv.wd.at(1n, x, v => Maybe.is_some(&2, Bool, Nt.Wd.bit(v)), v => {Ct.is_value(v) == True{} : Bool}, h, {==}, _ => _ => {==})

def some.of(u: Maybe<&2, Bool>, -w: Nt.Wd, -f: Maybe<&2, Bool> -> Maybe<&2, Nt.Wd>,
  e0: {f(None{}) == None{} : Maybe<&2, Nt.Wd>}, e: {f(u) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, u) == True{} : Bool}:
  match u:
    case Some{_}: {==}
    case None{}: K.none.some(Nt.Wd, {Maybe.is_some(&2, Bool, None{}) == True{} : Bool}, w, Equal.trans(Maybe<&2, Nt.Wd>, None{}, f(None{}), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, f(None{}), None{}, e0), e))

def cons.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.cons{}, x, v), w, _ => {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, e, {==},
    +c => +x0 => +e0 => some.of(Nt.Wd.bit(x), w, u => Nt.Op.cons.of(u, c, x0), {==}, (%No.cons(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)))

def snoc.bit(y: Nt.Wd, +x: Nt.Wd, -w: Nt.Wd, +e: {Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}:
  Vw.at(8n, Nt.Wd, y, v => Nt.Op.calc(Nt.Op.snoc{}, x, v), w, _ => {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}, e, {==},
    +c => +x0 => +e0 => some.of(Nt.Wd.bit(x), w, u => Nt.Op.snoc.of(u, c, x0), {==}, (%No.snoc(x, c, x0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e0)))

# a value is no bytes of the host
def whole(x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, v: {Ct.is_value(x) == True{} : Bool}, w: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
  Nv.wd.at.f2(Nms.n18(), Nms.n20(), Type, x, u => Re.Is(n, u, hx, lx), u => Re.Whole(n, u, hx, lx),
    u => T => {Ct.is_value(u) == True{} : Bool} -> T -> Re.Whole(n, u, hx, lx),
    _ => _ => r => r, {==},
    +ws => +pg => v1 => _ => K.ff(Re.Whole(n, Nt.Wd.flat{ws, pg}, hx, lx), v1),
    +bs => v1 => _ => K.ff(Re.Whole(n, Nt.Wd.raw{bs}, hx, lx), v1))(v, w)

def bit.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +s: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) ->
  Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(Oc.Bit(x))}, st}):
  +v = bit.value(x, s)
  %bit.of(x) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  %Fi.bare(x, Pc.Pl.n(p), hx, lx, m, whole(x, Pc.Pl.n(p), hx, lx, v, rx), v, Nt.Name.bool(True{}), ut) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  Pc.frag(p, Em.Put.bit(ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{0, Bool.to_u32(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)))}, st}, h, l, r, {==}, {==})

# All operations
# --------------

def midk.run(k: Oc.MidK, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Oc.MidK.code(k, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Oc.MidK.el(k, hx, lx), st}):
  match k:
    case Oc.MidK.low{}: Pn.low.mid(p, ps, hx, lx, st, h, l, r)
    case Oc.MidK.wrap{}: Pu.wrap(p, ps, hx, lx, st, h, l, r)
    case Oc.MidK.none{}: Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def prim.mid(q: Nt.Prim, +p: Pc.Pl, +ps: Pc.Is(), +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p)) -> Pc.Runs(p, Em.Prim.mid(q, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Oc.Prim.Mid(q, hx, lx), st}):
  Nv.prim.at.f(Nms.n99(), Pc.Is(), q, z => Em.Prim.mid(z, ps), z => Oc.MidK.code(Oc.Prim.mid.k(z), ps),
    z => xs => Pc.Runs(p, xs, Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Oc.Prim.Mid(z, hx, lx), st}),
    +z => midk.run(Oc.Prim.mid.k(z), p, ps, hx, lx, st, h, l, r), {==}, Unit{})

type OpMidK is Data:
  OpMidK.prim{q: Nt.Prim}
  OpMidK.cons{}
  OpMidK.snoc{}
  OpMidK.build{}
  OpMidK.move{}
  OpMidK.size{}
  OpMidK.none{}

def Op.mid.k(o: Nt.Op) -> OpMidK:
  match o:
    case Nt.Op.prim{q}: OpMidK.prim{q}
    case Nt.Op.cons{}: OpMidK.cons{}
    case Nt.Op.snoc{}: OpMidK.snoc{}
    case Nt.Op.build{}: OpMidK.build{}
    case Nt.Op.move{}: OpMidK.move{}
    case Nt.Op.size{}: OpMidK.size{}
    case _: OpMidK.none{}

# Only the six nonempty prefixes need an instruction-specific proof.
type Prefix is Data:
  Prefix{p: Pc.Pl, ps: Pc.Is(), x: Nt.Wd, y: Nt.Wd, hx: U32, lx: U32, st: Pc.Els(), h: U32, l: U32, w: Nt.Wd}

def Prefix.Need(z: Prefix, +o: Nt.Op) -> Type:
  match z:
    case Prefix{+p, +ps, +x, y, +hx, +lx, +st, h, l, w}:
      Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)) -> {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>} ->
      Pc.Runs(p, Em.Op.mid(o, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Oc.Mid(o, x, hx, lx), st})

def Prefix.Id(z: Prefix, o: Nt.Op) -> Type:
  match z:
    case Prefix{+p, +ps, +x, y, +hx, +lx, +st, h, l, w}:
      Us.Knows(Nil{}, Pc.Pl.n(p)) -> {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>} ->
      Pc.Runs(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{hx, lx}, st})

def OpMidK.Need(k: OpMidK, z: Prefix, o: Nt.Op) -> Type:
  match k:
    case OpMidK.none{}: Prefix.Id(z, o)
    case OpMidK.prim{q}: Prefix.Need(z, Nt.Op.prim{q})
    case OpMidK.cons{}: Prefix.Need(z, Nt.Op.cons{})
    case OpMidK.snoc{}: Prefix.Need(z, Nt.Op.snoc{})
    case OpMidK.build{}: Prefix.Need(z, Nt.Op.build{})
    case OpMidK.move{}: Prefix.Need(z, Nt.Op.move{})
    case OpMidK.size{}: Prefix.Need(z, Nt.Op.size{})

def mid.by(k: OpMidK, -o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx)) ->
  OpMidK.Need(k, Prefix{p, ps, x, y, hx, lx, st, h, l, w}, o):
  match k:
    case OpMidK.none{}: _ => _ => Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case OpMidK.prim{q}: _ => _ => prim.mid(q, p, ps, hx, lx, st, h, l, r)
    case OpMidK.cons{}: g => e => bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, K.p2.fst(Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), Unit, g), cons.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.cons{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Fit.calc(Nt.Op.cons{}, x, y, w, e))))
    case OpMidK.snoc{}: g => e => bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, K.p2.fst(Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), Unit, g), snoc.bit(y, x, w, K.p2.fst({Nt.Op.calc(Nt.Op.snoc{}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Fit.calc(Nt.Op.snoc{}, x, y, w, e))))
    case OpMidK.build{}: _ => _ => Tw.build.mid(p, ps, hx, lx, st, h, l, r)
    case OpMidK.move{}: _ => _ => Tw.move.mid(p, ps, hx, lx, st, h, l, r)
    case OpMidK.size{}: _ => _ => Tw.size.mid(p, ps, hx, lx, st, h, l, r)

def mid(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Pc.Runs(p, Em.Op.mid(o, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Oc.Mid(o, x, hx, lx), st}):
  +z = {Prefix{p, ps, x, y, hx, lx, st, h, l, w} : Prefix}
  Nv.op.at.f(Nms.n99(), Type, o, u => Prefix.Need(z, u), u => OpMidK.Need(Op.mid.k(u), z, u),
    _ => T => T, +u => mid.by(Op.mid.k(u), u, p, ps, x, y, hx, lx, st, h, l, w, r, m, rx), {==}, Unit{})(g, e)

def prim.fin(q: Nt.Prim, +x: Nt.Wd, +y: Nt.Wd, frame: Oc.Step(Nt.Op.prim{q}, x, y)) ->
  Oc.Done(Nt.Op.prim{q}, x, y, frame):
  match q frame:
    case Nt.Prim.nat_add{} step: On.nat_add(x, y, step)
    case Nt.Prim.nat_sub{} step: On.nat_sub(x, y, step)
    case Nt.Prim.nat_mul{} step: On.nat_mul(x, y, step)
    case Nt.Prim.nat_div{} step: Od.nat_div(x, y, step)
    case Nt.Prim.nat_mod{} step: Od.nat_mod(x, y, step)
    case Nt.Prim.u32_div{} step: Od.u32_div(x, y, step)
    case Nt.Prim.u32_mod{} step: Od.u32_mod(x, y, step)
    case Nt.Prim.u32_add{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_add{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        _ => j => Fg.El.u{j}, a => b => Nt.Wd.u32{On.bits(U32.add(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_add(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_sub{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_sub{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        _ => j => Fg.El.u{j}, a => b => Nt.Wd.u32{On.bits(U32.sub(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_sub(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_mul{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_mul{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        _ => j => Fg.El.u{j}, a => b => Nt.Wd.u32{On.bits(U32.mul(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_mul(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_and{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_and{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        i => j => Fg.El.w{i, j}, a => b => Nt.Wd.u32{On.bits(U32.and(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_and(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_or{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_or{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        i => j => Fg.El.w{i, j}, a => b => Nt.Wd.u32{On.bits(U32.or(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_or(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_xor{} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}:
      Ou.binary(Nt.Prim.u32_xor{}, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, rx, ry, e,
        i => j => Fg.El.w{i, j}, a => b => Nt.Wd.u32{On.bits(U32.xor(U32{a}, U32{b}))},
        _ => _ => {==}, _ => _ => _ => {==}, {==}, _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==},
        +a => +b => (({==}, Unit{}), Pu.u32_xor(p, ps, U32{a}, U32{b}, st, h, l, r)))
    case Nt.Prim.u32_shln{} step: Ou.u32_shln(x, y, step)
    case Nt.Prim.u32_shrn{} step: Ou.u32_shrn(x, y, step)
    case Nt.Prim.nat_double{} step: On.nat_double(x, y, step)
    case Nt.Prim.nat_pred{} step: On.nat_pred(x, y, step)
    case Nt.Prim.u32_not{} Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, _, +rx, _, +e, _}:
      Ou.unary(Nt.Prim.u32_not{}, x, y, p, ps, hx, lx, st, h, l, w, rx, e,
        a => Nt.Wd.u32{On.bits(U32.not(U32{a}))}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==},
        +a => (({==}, Unit{}), Pu.u32_not(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.u32_inc{} Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, _, +rx, _, +e, _}:
      Ou.unary(Nt.Prim.u32_inc{}, x, y, p, ps, hx, lx, st, h, l, w, rx, e,
        a => Nt.Wd.u32{On.bits(U32.inc(U32{a}))}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==},
        +a => (({==}, Unit{}), Pu.u32_inc(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.u32_shl{} Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, _, +rx, _, +e, _}:
      Ou.unary(Nt.Prim.u32_shl{}, x, y, p, ps, hx, lx, st, h, l, w, rx, e,
        a => Nt.Wd.u32{On.bits(U32.shl(U32{a}))}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==},
        +a => (({==}, Unit{}), Pu.u32_shl(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.u32_shr{} Oc.Frame{+p, +ps, +hx, +lx, _, _, +st, +h, +l, +w, +r, _, +rx, _, +e, _}:
      Ou.unary(Nt.Prim.u32_shr{}, x, y, p, ps, hx, lx, st, h, l, w, rx, e,
        a => Nt.Wd.u32{On.bits(U32.shr(U32{a}))}, _ => _ => {==}, _ => _ => _ => {==}, _ => {==},
        +a => (({==}, Unit{}), Pu.u32_shr(p, ps, U32{a}, st, h, l, r)))
    case Nt.Prim.u32_to_nat{} step: Ou.u32_to_nat(x, y, step)
    case Nt.Prim.u32_count{+c0} step: Ou.u32_count(x, c0, y, step)
    case Nt.Prim.u32_from_nat{} step: Ou.u32_from_nat(x, y, step)
    case Nt.Prim.u32_fit{+j} step: Ou.u32_fit(x, y, j, step)
    case Nt.Prim.word_u32{+j} step: Ou.word_u32(x, y, j, step)
    case Nt.Prim.f32{+o} Oc.Frame{+p, +ps, +hx, +lx, +hy, +ly, +st, +h, +l, +w, +r, _, +rx, +ry, +e, _}: Of.fin(F32.Flo.is_two(o), o, x, y, p, ps, hx, lx, hy, ly, st, h, l, w, r, rx, {==}, ry, Of.reads(o, x, y, w, e))
    case Nt.Prim.u32_word{} step: Ou.u32_word(x, y, step)
    case Nt.Prim.word_nat{+j} step: Ou.word_nat(x, y, j, step)
    case Nt.Prim.word_tail{+j} step: Ou.word_tail(x, y, j, step)

def fin(o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd) -> Oc.Proof(o, x, y):
  match o:
    case Nt.Op.prim{q}: prim.fin(q, x, y)
    case Nt.Op.plus{}: Oa.plus(x, y)
    case Nt.Op.minus{}: Oa.minus(x, y)
    case Nt.Op.at{}: Oa.at(x, y)
    case Nt.Op.span{}: Oa.span(x, y)
    case Nt.Op.add{}: Oa.add(x, y)
    case Nt.Op.sub{}: Oa.sub(x, y)
    case Nt.Op.slot{}: Oa.slot(x, y)
    case Nt.Op.half{}: Oa.half(x, y)
    case Nt.Op.words{}: Oa.words(x, y)
    case Nt.Op.build{}: Ot.build(x, y)
    case Nt.Op.move{}: Ot.move(x, y)
    case Nt.Op.q1{}: Ot.q1(x, y)
    case Nt.Op.succ{}: Ot.succ(x, y)
    case Nt.Op.label{}: Ot.label(x, y)
    case Nt.Op.odd{}: Ot.odd(x, y)
    case Nt.Op.data{}: Ot.data(x, y)
    case Nt.Op.adr{}: Ot.adr(x, y)
    case Nt.Op.fwd{}: Ot.fwd(x, y)
    case Nt.Op.u32_of_num{}: Ot.u32_of_num(x, y)
    case Nt.Op.cons{}: Wo.cons(y, x)
    case Nt.Op.snoc{}: Wo.snoc(y, x)
    case Nt.Op.to_u32{}: Wo.to_u32(x, y)
    case Nt.Op.size{}: Wo.size(y, x)
    case Nt.Op.mul{}: Oy.mul(x, y)
    case Nt.Op.num{}: Oy.num(x, y)
    case Nt.Op.arr{}: Oy.arr(x, y)
    case Nt.Op.share{}: Ow.share(x, y)
    case Nt.Op.fresh{}: Ow.fresh(x, y)
    case Nt.Op.keep{}: Ow.keep(x, y)
    case Nt.Op.own{}: Ow.own(x, y)
    case Nt.Op.count{}: Oy.count(x, y)
    case Nt.Op.from{}: Oy.from(x, y)
    case Nt.Op.right{}: Oy.right(x, y)
    case Nt.Op.left{}: Oy.left(x, y)
