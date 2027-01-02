# Link: each operation
# ====================
#
# mid and fin: the two parts of the code of any operation, when Native gives a result.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/calc.bend as Nc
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
import ./ops_prims.bend as Bt
import ./ops_table.bend as Os
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./uses.bend as Us
import ./sim_tests.bend as Se
import ../../../../Program/impl.bend as Pg
import ../../shared/proofs/code.bend as C
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/proofs/split.bend as By

# A Bool
# ------

# a value is no bytes of the host
def whole(x: Nt.Wd, -n: Nu.Nums, -hx: U32, -lx: U32, v: {Ct.is_value(x) == True{} : Bool}, w: Re.Is(n, x, hx, lx)) -> Re.Whole(n, x, hx, lx):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      w
    case Nt.Wd.ctor{_}:
      w
    case Nt.Wd.odd{_}:
      w
    case Nt.Wd.lab{_}:
      w
    case Nt.Wd.rfl{}:
      w
    case Nt.Wd.opq{}:
      w
    case Nt.Wd.nil{}:
      w
    case Nt.Wd.nat{_}:
      w
    case Nt.Wd.word{_, _}:
      w
    case Nt.Wd.u32{_}:
      w
    case Nt.Wd.fun{_}:
      w
    case Nt.Wd.exp{_}:
      w
    case Nt.Wd.none{}:
      w
    case Nt.Wd.hdr{_, _}:
      w
    case Nt.Wd.fwd{_}:
      w
    case Nt.Wd.adr{_}:
      w
    case Nt.Wd.num{_}:
      w
    case Nt.Wd.slot{_, _}:
      w
    case Nt.Wd.raw{_}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.flat{_, _}:
      K.ff(Re.Whole(n, x, hx, lx), v)
    case Nt.Wd.arr{_, _, _, _}:
      w

def bit.mid(+p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ut: Nu.Used(Pc.Pl.n(p), Nt.Name.bool(True{})), +s: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) == True{} : Bool}) ->
  Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(Bt.Bit(x))}, st}):
  +v = {\{Nt.Wd.ptr: _ => _ => _ => _ => h2 => {==}; \{Nt.Wd.ctor: _ => h2 => {==}; \{Nt.Wd.odd: _ => h2 => {==}; \{Nt.Wd.lab: _ => h2 => {==}; \{Nt.Wd.rfl: h2 => {==}; \{Nt.Wd.opq: h2 => {==}; \{Nt.Wd.nil: h2 => {==}; \{Nt.Wd.nat: _ => h2 => {==}; \{Nt.Wd.word: _ => _ => h2 => {==}; \{Nt.Wd.u32: _ => h2 => {==}; \{Nt.Wd.fun: _ => h2 => {==}; \{Nt.Wd.exp: _ => h2 => {==}; \{Nt.Wd.none: h2 => h2; \{Nt.Wd.hdr: _ => _ => h2 => h2; \{Nt.Wd.fwd: _ => h2 => h2; \{Nt.Wd.adr: _ => h2 => h2; \{Nt.Wd.num: _ => h2 => h2; \{Nt.Wd.slot: _ => _ => h2 => h2; \{Nt.Wd.raw: _ => h2 => h2; \{Nt.Wd.flat: _ => _ => h2 => h2; \{Nt.Wd.arr: _ => _ => _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @x3: Nt.Wd -> @h2: {Maybe.is_some(&2, Bool, Nt.Wd.bit(x3)) == True{} : Bool} -> {Ct.is_value(x3) == True{} : Bool}}(x, s)
  %{\{Nt.Wd.ptr: \{Nt.Cell.ctor: _ => _ => _ => _ => _ => {==}; \{Nt.Cell.pair: _ => _ => _ => _ => {==}; \{Nt.Cell.con: _ => _ => _ => {==}; \{Nt.Cell.fun: _ => _ => _ => {==}; \{Nt.Cell.exp: _ => _ => _ => {==}; \{Nt.Cell.frame: _ => _ => _ => {==}; \{}}}}}}}; \{Nt.Wd.ctor: +k => {\{True: _ => {==}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {a2 == Maybe.default(&2, Bool, Pg.Program.unbit.if(a2, b2), False{}) : Bool}}(Sd.Name.is_eq(k, Pg.Program.name.true()), Sd.Name.is_eq(k, Pg.Program.name.false())); \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Wd.word: \{Zero: _ => {==}; \{Succ: _ => _ => {==}; \{}}}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> {Ct.Bare(x2, Nt.Name.bool(True{})) == Bt.Bit(x2) : Bool}}(x) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  %Fi.bare(x, Pc.Pl.n(p), hx, lx, m, whole(x, Pc.Pl.n(p), hx, lx, v, rx), v, Nt.Name.bool(True{}), ut) : Pc.Runs(p, Em.Put.bit(ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Fg.El.w{0, Bool.to_u32(_)}, st})
  Pc.frag(p, Em.Put.bit(ps), ps, [Fg.Fr.as{C.As.ten{Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16), 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}, Fg.Fr.as{C.As.op{C.Op.extend{False{}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.w{0, Bool.to_u32(Bool.and(U32.is_eq(hx, Em.Hi(Nu.Lab(Pc.Pl.n(p), Nt.Name.bool(True{})), 16)), U32.is_eq(lx, 0)))}, st}, h, l, r, {==}, {==})

def mid(o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), g: Us.Knows(Em.Op.mid(o, Nil{}), Pc.Pl.n(p)),
  +e: {Nt.Op.run(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> Pc.Runs(p, Em.Op.mid(o, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, Con{Bt.Mid(o, x, hx, lx), st}):
  match o:
    case Nt.Op.prim{q}:
      match q:
        case Nt.Prim.nat_mul{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.nat_div{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.nat_mod{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_div{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_mod{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_shln{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_shrn{}:
          Pn.low.mid(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_add{}:
          Pu.wrap(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_sub{}:
          Pu.wrap(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.u32_mul{}:
          Pu.wrap(p, ps, hx, lx, st, h, l, r)
        case Nt.Prim.nat_add{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.nat_sub{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_and{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_or{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_xor{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.nat_double{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.nat_pred{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_not{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_inc{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_shl{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_shr{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_to_nat{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_count{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_from_nat{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_fit{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.word_u32{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.f32{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.u32_word{}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.word_nat{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
        case Nt.Prim.word_tail{_}:
          Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.cons{}:
      (ut, _) = g
      bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, ut, Nc.calc(Nt.Op.cons{}, x, y, w, u => v => {Maybe.is_some(&2, Bool, Nt.Wd.bit(u)) == True{} : Bool}, K.p2.fst({Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(o, x, y, w, e)), +a => +b => ev => {\{Nt.Bits: +c => +x0 => e3 => By.maybe(Bool, Nt.Wd.bit(a), u2 => @e2: {Nt.Op.cons.of(u2, c, x0) == Some{w} : Maybe<&2, Nt.Wd>} -> {Maybe.is_some(&2, Bool, u2) == True{} : Bool}, e2 => K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e2), _ => e2 => {==})(e3); \{}} : @b2: Nt.Bits -> @e3: {Nt.Op.value(Nt.Op.cons{}, a, b2) == Some{w} : Maybe<&2, Nt.Wd>} -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(a)) == True{} : Bool}}(b, ev)))
    case Nt.Op.snoc{}:
      (ut, _) = g
      bit.mid(p, ps, x, hx, lx, st, h, l, r, m, rx, ut, Nc.calc(Nt.Op.snoc{}, x, y, w, u3 => v2 => {Maybe.is_some(&2, Bool, Nt.Wd.bit(u3)) == True{} : Bool}, K.p2.fst({Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Go.calc(o, x, y, w, e)), +a2 => +b3 => ev2 => {\{Nt.Bits: +c2 => +x02 => e32 => By.maybe(Bool, Nt.Wd.bit(a2), u22 => @e22: {Nt.Op.snoc.of(u22, c2, x02) == Some{w} : Maybe<&2, Nt.Wd>} -> {Maybe.is_some(&2, Bool, u22) == True{} : Bool}, e22 => K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e22), _ => e22 => {==})(e32); \{}} : @b22: Nt.Bits -> @e32: {Nt.Op.value(Nt.Op.snoc{}, a2, b22) == Some{w} : Maybe<&2, Nt.Wd>} -> {Maybe.is_some(&2, Bool, Nt.Wd.bit(a2)) == True{} : Bool}}(b3, ev2)))
    case Nt.Op.build{}:
      Tw.build.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.move{}:
      Tw.move.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.size{}:
      Tw.size.mid(p, ps, hx, lx, st, h, l, r)
    case Nt.Op.plus{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.minus{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.at{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.span{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.add{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.sub{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.slot{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.q1{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.succ{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.to_u32{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.label{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.odd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.data{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.adr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.fwd{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.u32_of_num{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.half{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.words{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.mul{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.num{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.arr{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.share{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.keep{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.own{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.fresh{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.count{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.from{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.right{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)
    case Nt.Op.left{}:
      Pc.none(p, ps, Con{Fg.El.w{hx, lx}, st}, h, l)

def fin(+o: Nt.Op, +p: Pc.Pl, +ps: Pc.Is(), +x: Nt.Wd, +y: Nt.Wd, +hx: U32, +lx: U32, +hy: U32, +ly: U32, +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +r: Pc.Ready(p), +m: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +ry: Se.Second(Nt.Op.is_two(o), Pc.Pl.n(p), y, hy, ly),
  +e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}, +f: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Go.Good(p, Em.Op.fin(o, Pc.Pl.t(p), ps), Se.Opnds(Nt.Op.is_two(o), hy, ly, Bt.Mid(o, x, hx, lx), st), h, l, ps, w, st):
  Bt.op(o, x, y, w, p, ps, hx, lx, hy, ly, st, h, l, rx, ry, e, f, +a => +b => Os.value(o, a, b, p, ps, hx, lx, hy, ly, st, h, l, r, m, x))
