# Link: the field of a constructor
# ================================
#
# A constructor may have a cell or be a number. When Native gives the word of the field, the
# code pushes it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/frag.bend as Fg
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./special.bend as Sp
import ./ctors.bend as Ct
import ./finds.bend as Fi
import ./uses.bend as Us
import ./sim_part.bend as Pa
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/u32.bend as U321

# What Native gives
# -----------------

def if.ok(b: Bool, -m: Sa.Wds(), -pages: Nat, x: Nt.Wd, -i: Nat, -w: Nt.Wd, e: {Nt.Exp.field.if(b, m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Nv.wd.at.f(99n, Maybe<&2, Nt.Wd>, x, v => Nt.Exp.field.if(False{}, m, pages, v, i), _ => None{}, _ => r => {r == Some{w} : Maybe<&2, Nt.Wd>} -> {False{} == True{} : Bool}, _ => e0 => K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e0), {==}, Unit{})(e)

def ptr.load(b: Bool, -m: Sa.Wds(), -pages: Nat, -t: Nt.Cell, -d: Bool, -a: Nat, -u: Bool, -i: Nat, -w: Nt.Wd, e: {Nt.Exp.field.if(b, m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}: e
    case False{}: K.none.some(Nt.Wd, {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

# a constructor without fields has none
def bare(-G: Type, +a: Bool, +i: Nat, -m: Sa.Wds(), -pages: Nat, +x: Nt.Wd, -w: Nt.Wd, e: {Nt.Exp.field.if(a && Nat.is_lt(i, 0n), m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  K.lt.zero(G, i, K.and.r(a, Nat.is_lt(i, 0n), if.ok(a && Nat.is_lt(i, 0n), m, pages, x, i, w, e)))

# A cell or a number
# ------------------

# the code looks whether the word x is a number (c)
def packed(+s0: Nt.Special, +c: Bool, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +ec: {U321.Lt(hx, lx, 8192, 0) == c : Bool}, g: Sr.Gets(Ps.In(p, ps, st), Bool.pick(Pc.Is(), c, Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))), st, hx, lx, Nil{}, st, w)) ->
  Sr.Gets(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +ys = {Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps} : Pc.Is()}
  Pa.after(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), Con{Fg.El.w{hx, lx}, st}, h, l, ys, Con{Fg.El.t{U321.Lt(hx, lx, 8192, 0)}, st}, hx, lx, ps, st, w,
    Pa.frag(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), ys, [Fg.Fr.tee{}, Fg.Fr.as{C.As.i64{8192, 0}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.lt{False{}}}}}], Con{Fg.El.w{hx, lx}, st}, h, l, Con{Fg.El.t{U321.Lt(hx, lx, 8192, 0)}, st}, hx, lx, r, {==}, {==}),
    (%Equal.sym(Bool, U321.Lt(hx, lx, 8192, 0), c, ec) : Sr.Gets(p, ys, Con{Fg.El.t{_}, st}, hx, lx, ps, st, w); Pa.branch(p, c, Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{})), ps, st, hx, lx, w, g) : Sr.Gets(p, ys, Con{Fg.El.t{U321.Lt(hx, lx, 8192, 0)}, st}, hx, lx, ps, st, w)))

# the word x of a cell is in the local
def cell(+x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, ps)), st, hx, lx, ps, st, w):
  Pa.after(p, Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, ps)), st, hx, lx, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, hx, lx, ps, st, w,
    Pa.frag(p, Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, ps)), Em.Put.load(i, ps), [Fg.Fr.get{}], st, hx, lx, Con{Fg.El.w{hx, lx}, st}, hx, lx, r, {==}, {==}),
    Sl.load(x, p, i, ps, st, hx, lx, hx, lx, r, w, hp, ws, m, gs, pages, few, s, rx, e))

# in the branch for a cell
def is.cell(+s0: Nt.Special, +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +ep: {Ct.Packed(x) == False{} : Bool}, +e: {Nt.Mem.load(m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  packed(s0, False{}, p, i, ps, st, h, l, hx, lx, w, r, Equal.trans(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), False{}, Fi.packed(x, Pc.Pl.n(p), hx, lx, md, wh, v), ep),
    (%Pa.in.t(p, ps, st) : Sr.Gets(Ps.In(p, ps, st), Em.Put.get(_, Em.Put.load(i, Nil{})), st, hx, lx, Nil{}, st, w); cell(x, Ps.In(p, ps, st), i, Nil{}, st, hx, lx, w, Pa.in.ready(p, ps, st, r), hp, ws, m, gs, pages, few, Sa.sees.in(p, ps, st, hp, ws, m, gs, pages, s), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, x, hx, lx); rx : Re.Is(Pc.Pl.n(Ps.In(p, ps, st)), x, hx, lx)), e) : Sr.Gets(Ps.In(p, ps, st), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{})), st, hx, lx, Nil{}, st, w)))

# in the branch for a number
def is.num(+s0: Nt.Special, +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), x, hx, lx), +v: {Ct.is_value(x) == True{} : Bool}, +ep: {Ct.Packed(x) == True{} : Bool}, g: Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, Pc.Pl.t(Ps.In(p, ps, st)), Nil{}), st, hx, lx, Nil{}, st, w)) -> Sr.Gets(p, Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  packed(s0, True{}, p, i, ps, st, h, l, hx, lx, w, r, Equal.trans(Bool, U321.Lt(hx, lx, 8192, 0), Ct.Packed(x), True{}, Fi.packed(x, Pc.Pl.n(p), hx, lx, md, wh, v), ep),
    (%Pa.in.t(p, ps, st) : Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, _, Nil{}), st, hx, lx, Nil{}, st, w); g : Sr.Gets(Ps.In(p, ps, st), Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), st, hx, lx, Nil{}, st, w)))

def succ.num(i: Nat, +c: Nat, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{1n+c}, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), Nt.Wd.nat{1n+c}, hx, lx), +v: {Ct.is_value(Nt.Wd.nat{1n+c}) == True{} : Bool}, +e: {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{Nt.Wd.nat{1n+c}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match i:
    case 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.nat{c}, w, e) : Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, _)
      is.num(Nt.Special.succ{}, Nt.Wd.nat{1n+c}, p, 0n, ps, st, h, l, hx, lx, Nt.Wd.nat{c}, r, hp, ws, m, gs, pages, few, s, md, rx, wh, {==}, {==}, Pa.succ(c, 0n, Ps.In(p, ps, st), Nil{}, st, hx, lx, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, Nt.Wd.nat{1n+c}, hx, lx); rx : Re.Is(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Wd.nat{1n+c}, hx, lx))))
    case 1n++j:
      K.lt.zero(Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, 1n+j, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), j, if.ok(Nat.is_lt(j, 0n), m, pages, Nt.Wd.nat{1n+c}, 1n+j, w, e))

def u32.num(i: Nat, +x0: Word(32n), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx), +v: {Ct.is_value(Nt.Wd.u32{x0}) == True{} : Bool}, +e: {Nt.Exp.field.run(m, pages, Nt.Name.u32(), Some{Nt.Wd.u32{x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match i:
    case 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.word{32n, x0}, w, e) : Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, _)
      is.num(Nt.Special.u32{}, Nt.Wd.u32{x0}, p, 0n, ps, st, h, l, hx, lx, Nt.Wd.word{32n, x0}, r, hp, ws, m, gs, pages, few, s, md, rx, wh, {==}, {==}, Pa.u32(x0, 0n, Ps.In(p, ps, st), Nil{}, st, hx, lx, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, Nt.Wd.u32{x0}, hx, lx); rx : Re.Is(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Wd.u32{x0}, hx, lx))))
    case 1n++j:
      K.lt.zero(Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, 1n+j, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), j, if.ok(Nat.is_lt(j, 0n), m, pages, Nt.Wd.u32{x0}, 1n+j, w, e))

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

def wcon.num(i: Nat, +c: Nat, +b0: Bool, +x0: Word(c), +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +wh: Re.Whole(Pc.Pl.n(p), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx), +v: {Ct.is_value(Nt.Wd.word{1n+c, WCon{b0, x0}}) == True{} : Bool}, +kn: Us.Knows(Em.Field.put(Nt.Special.wcon{}, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{Nt.Wd.word{1n+c, WCon{b0, x0}}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match i:
    case 0n:
      %K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b0)}, w, e) : Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, 0n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, _)
      is.num(Nt.Special.wcon{}, Nt.Wd.word{1n+c, WCon{b0, x0}}, p, 0n, ps, st, h, l, hx, lx, Nt.Wd.ctor{Nt.Name.bool(b0)}, r, hp, ws, m, gs, pages, few, s, md, rx, wh, {==}, {==}, Pa.first(c, b0, x0, Ps.In(p, ps, st), Nil{}, st, hx, lx, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx); rx : Re.Is(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx)), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Nu.Used(_, Nt.Name.bool(True{})); know.t(Pc.Pl.n(p), kn) : Nu.Used(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Name.bool(True{}))), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Nu.Used(_, Nt.Name.bool(False{})); know.f(Pc.Pl.n(p), kn) : Nu.Used(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Name.bool(False{})))))
    case 1n:
      %K.some.inj(Nt.Wd, Nt.Wd.word{c, x0}, w, e) : Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, 1n, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, _)
      is.num(Nt.Special.wcon{}, Nt.Wd.word{1n+c, WCon{b0, x0}}, p, 1n, ps, st, h, l, hx, lx, Nt.Wd.word{c, x0}, r, hp, ws, m, gs, pages, few, s, md, rx, wh, {==}, {==}, Pa.others(c, b0, x0, 0n, Ps.In(p, ps, st), Nil{}, st, hx, lx, Pa.in.ready(p, ps, st, r), (%Equal.sym(Nu.Nums, Pc.Pl.n(Ps.In(p, ps, st)), Pc.Pl.n(p), Ps.In.n(p, ps, st)) : Re.Is(_, Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx); rx : Re.Is(Pc.Pl.n(Ps.In(p, ps, st)), Nt.Wd.word{1n+c, WCon{b0, x0}}, hx, lx))))
    case 2n++j:
      K.lt.zero(Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, 2n+j, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), j, if.ok(Nat.is_lt(j, 0n), m, pages, Nt.Wd.word{1n+c, WCon{b0, x0}}, 2n+j, w, e))

# Fields
# ------

type FieldK is Data:
  FieldK.ptr{k0: Tb.Key(), c: Nat, d: Bool, a: Nat, u: Bool}
  FieldK.ctor{k0: Tb.Key()}
  FieldK.odd{k0: Tb.Key()}
  FieldK.nat{c: Nat}
  FieldK.word{c: Nat, x0: Word(c)}
  FieldK.u32{x0: Word(32n)}
  FieldK.no{}

def FieldK.of(w: Nt.Wd) -> FieldK:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}: FieldK.ptr{k0, c, d, a, u}
    case Nt.Wd.ctor{k0}: FieldK.ctor{k0}
    case Nt.Wd.odd{k0}: FieldK.odd{k0}
    case Nt.Wd.nat{c}: FieldK.nat{c}
    case Nt.Wd.word{c, x0}: FieldK.word{c, x0}
    case Nt.Wd.u32{x0}: FieldK.u32{x0}
    case _: FieldK.no{}

def FieldK.d(fk: FieldK, v: Nt.Wd, -m: Sa.Wds(), -pages: Nat, -k: Tb.Key(), -i: Nat, -w: Nt.Wd, -P: Nt.Wd -> Type) -> Type:
  match fk:
    case FieldK.ptr{k0, c, d, a, u}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u})
    case FieldK.ctor{k0}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ctor{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ctor{k0})
    case FieldK.odd{k0}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.odd{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.odd{k0})
    case FieldK.nat{c}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.nat{c})
    case FieldK.word{c, x0}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.word{c, x0})
    case FieldK.u32{x0}: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.u32{x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.u32{x0})
    case FieldK.no{}: {None{} == Some{w} : Maybe<&2, Nt.Wd>} -> P(v)

def field.by(fk: FieldK, +v: Nt.Wd, -m: Sa.Wds(), -pages: Nat, -k: Tb.Key(), -i: Nat, -w: Nt.Wd, -P: Nt.Wd -> Type,
  h_ptr: @+k0: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}),
  h_ctor: @+k0: Tb.Key() -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ctor{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ctor{k0}),
  h_odd: @+k0: Tb.Key() -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.odd{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.odd{k0}),
  h_nat: @+c: Nat -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.nat{c}),
  h_word: @+c: Nat -> @+x0: Word(c) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.word{c, x0}),
  h_u32: @+x0: Word(32n) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.u32{x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.u32{x0})) -> FieldK.d(fk, v, m, pages, k, i, w, P):
  match fk:
    case FieldK.ptr{+k0, +c, +d, +a, +u}: h_ptr(k0, c, d, a, u)
    case FieldK.ctor{+k0}: h_ctor(k0)
    case FieldK.odd{+k0}: h_odd(k0)
    case FieldK.nat{+c}: h_nat(c)
    case FieldK.word{+c, +x0}: h_word(c, x0)
    case FieldK.u32{+x0}: h_u32(x0)
    case FieldK.no{}: e => K.none.some(Nt.Wd, P(v), w, e)

def field.ptr.eq(t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, -m: Sa.Wds(), -pages: Nat, -k: Tb.Key(), -i: Nat, -w: Nt.Wd, -P: Nt.Wd -> Type) ->
  {({Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ptr{t, d, a, u}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ptr{t, d, a, u})) == FieldK.d(FieldK.of(Nt.Wd.ptr{t, d, a, u}), Nt.Wd.ptr{t, d, a, u}, m, pages, k, i, w, P) : Type}:
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{_}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def field.eq(x: Nt.Wd, -m: Sa.Wds(), -pages: Nat, -k: Tb.Key(), -i: Nat, -w: Nt.Wd, -P: Nt.Wd -> Type) ->
  {({Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(x)) == FieldK.d(FieldK.of(x), x, m, pages, k, i, w, P) : Type}:
  Nv.wd.at.f(0n, Type, x,
    v => {Nt.Exp.field.run(m, pages, k, Some{v}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(v),
    v => FieldK.d(FieldK.of(v), v, m, pages, k, i, w, P),
    v => T => {T == FieldK.d(FieldK.of(v), v, m, pages, k, i, w, P) : Type},
    _ => {==}, {==}, +t => +d => +a => +u => field.ptr.eq(t, d, a, u, m, pages, k, i, w, P))

def field.elim(+x: Nt.Wd, -m: Sa.Wds(), -pages: Nat, -k: Tb.Key(), -i: Nat, -w: Nt.Wd, -P: Nt.Wd -> Type, e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  h_ptr: @+k0: Tb.Key() -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}),
  h_ctor: @+k0: Tb.Key() -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.ctor{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.ctor{k0}),
  h_odd: @+k0: Tb.Key() -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.odd{k0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.odd{k0}),
  h_nat: @+c: Nat -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.nat{c}),
  h_word: @+c: Nat -> @+x0: Word(c) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.word{c, x0}),
  h_u32: @+x0: Word(32n) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.u32{x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Wd.u32{x0})) -> P(x):
  f : {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(x) = (%Equal.sym(Type, {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> P(x), FieldK.d(FieldK.of(x), x, m, pages, k, i, w, P), field.eq(x, m, pages, k, i, w, P)) : _; field.by(FieldK.of(x), x, m, pages, k, i, w, P, h_ptr, h_ctor, h_odd, h_nat, h_word, h_u32))
  f(e)

def none.nat(c: Nat, +k: Tb.Key(), +says: Sp.Other(k), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +m: Sa.Wds(), +pages: Nat, e: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c:
    case 0n: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.zero(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 0n), m, pages, Nt.Wd.nat{0n}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e))
    case 1n++c0: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.succ(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 1n), m, pages, Nt.Wd.nat{1n+c0}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e))

def none.word(c: Nat, x0: Word(c), +k: Tb.Key(), +says: Sp.Other(k), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +m: Sa.Wds(), +pages: Nat, e: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c x0:
    case 0n WNil{}: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.wnil(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 0n), m, pages, Nt.Wd.word{0n, WNil{}}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e))
    case 1n++c0 WCon{+b0, +x1}: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.wcon(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 2n), m, pages, Nt.Wd.word{1n+c0, WCon{b0, x1}}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e))

def of.none(x: Nt.Wd, +k: Tb.Key(), +says: Sp.Other(k), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  field.elim(x, m, pages, k, i, w, v => @+rx0: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), e,
    +k0 => +c => +d => +a => +u => e0 => +rx0 => Sl.load(Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}, p, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, rx0, ptr.load(Sd.Name.is_eq(k0, k) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, u, i, w, e0)),
    +k0 => e0 => _ => bare(Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.ctor{k0}, w, e0),
    +k0 => e0 => _ => bare(Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.odd{k0}, w, e0),
    +c => e0 => _ => none.nat(c, k, says, p, i, ps, st, h, l, hx, lx, w, m, pages, e0),
    +c => +x0 => e0 => _ => none.word(c, x0, k, says, p, i, ps, st, h, l, hx, lx, w, m, pages, e0),
    +x0 => e0 => _ => K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.u32(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 1n), m, pages, Nt.Wd.u32{x0}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e0)))(rx)

def of.spec(+s0: Nt.Special, +k: Tb.Key(), x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  ep: {Em.Field.put(s0, i, Pc.Pl.t(p), ps) == Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})) : Pc.Is()},
  h_nat: @+c: Nat -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> @+rx0: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hx, lx) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w),
  h_word: @+c: Nat -> @+x0: Word(c) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> @+rx0: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w),
  h_u32: @+x0: Word(32n) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.u32{x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>} -> @+rx0: Re.Is(Pc.Pl.n(p), Nt.Wd.u32{x0}, hx, lx) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w)) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  field.elim(x, m, pages, k, i, w, v => @+rx0: Re.Is(Pc.Pl.n(p), v, hx, lx) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), e,
    +k0 => +c => +d => +a => +u => e0 => +rx0 => (%Equal.sym(Pc.Is(), Em.Field.put(s0, i, Pc.Pl.t(p), ps), Em.Put.tee(Pc.Pl.t(p), Em.Is.packed(Con{Em.Instr.if{Em.Special.field(s0, i, Pc.Pl.t(p), Nil{}), Em.Put.get(Pc.Pl.t(p), Em.Put.load(i, Nil{}))}, ps})), ep) : Sr.Gets(p, _, Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w); is.cell(s0, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, u}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx0, rx0, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, k) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, u, i, w, e0))),
    +k0 => e0 => _ => bare(Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.ctor{k0}, w, e0),
    +k0 => e0 => _ => bare(Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.odd{k0}, w, e0),
    h_nat, h_word, h_u32)(rx)

def no.nat(-G: Type, c: Nat, +m: Sa.Wds(), +pages: Nat, +k: Tb.Key(), +i: Nat, -w: Nt.Wd,
  e0: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{0n}}, i) == None{} : Maybe<&2, Nt.Wd>},
  e1: @+c0: Nat -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{1n+c0}}, i) == None{} : Maybe<&2, Nt.Wd>},
  e: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  match c:
    case 0n: K.none.some(Nt.Wd, G, w, (%e0 : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e))
    case 1n++c0: K.none.some(Nt.Wd, G, w, (%e1(c0) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e))

def no.word(-G: Type, c: Nat, x0: Word(c), +m: Sa.Wds(), +pages: Nat, +k: Tb.Key(), +i: Nat, -w: Nt.Wd,
  e0: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{0n, WNil{}}}, i) == None{} : Maybe<&2, Nt.Wd>},
  e1: @+c0: Nat -> @+b0: Bool -> @+x1: Word(c0) -> {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{1n+c0, WCon{b0, x1}}}, i) == None{} : Maybe<&2, Nt.Wd>},
  e: {Nt.Exp.field.run(m, pages, k, Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  match c x0:
    case 0n WNil{}: K.none.some(Nt.Wd, G, w, (%e0 : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e))
    case 1n++c0 WCon{+b0, +x1}: K.none.some(Nt.Wd, G, w, (%e1(c0, b0, x1) : {_ == Some{w} : Maybe<&2, Nt.Wd>}; e))

def zero.nat(c: Nat, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +m: Sa.Wds(), +pages: Nat, e: {Nt.Exp.field.run(m, pages, Nt.Name.zero(), Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c:
    case 0n: bare(Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), True{}, i, m, pages, Nt.Wd.nat{0n}, w, e)
    case 1n+_: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.zero(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.zero(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of.spec(Nt.Special.zero{}, Nt.Name.zero(), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e, {==},
    +c => e0 => _ => zero.nat(c, p, i, ps, st, h, l, hx, lx, w, m, pages, e0),
    +c => +x0 => e0 => _ => no.word(Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, x0, m, pages, Nt.Name.zero(), i, w, {==}, _ => _ => _ => {==}, e0),
    _ => e0 => _ => K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e0))

def succ.nat(c: Nat, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.nat{c}, hx, lx), e: {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{Nt.Wd.nat{c}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c:
    case 0n: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case 1n++c0: succ.num(i, c0, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, e)

def of.succ(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of.spec(Nt.Special.succ{}, Nt.Name.succ(), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e, {==},
    +c => e0 => +rx0 => succ.nat(c, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx0, e0),
    +c => +x0 => e0 => _ => no.word(Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, x0, m, pages, Nt.Name.succ(), i, w, {==}, _ => _ => _ => {==}, e0),
    _ => e0 => _ => K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e0))

def wnil.word(c: Nat, x0: Word(c), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +m: Sa.Wds(), +pages: Nat, e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wnil(), Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c x0:
    case 0n WNil{}: bare(Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), True{}, i, m, pages, Nt.Wd.word{0n, WNil{}}, w, e)
    case 1n+_ WCon{_, _}: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.wnil(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wnil(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of.spec(Nt.Special.wnil{}, Pg.Program.name.wnil(), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e, {==},
    +c => e0 => _ => no.nat(Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, m, pages, Pg.Program.name.wnil(), i, w, {==}, _ => {==}, e0),
    +c => +x0 => e0 => _ => wnil.word(c, x0, p, i, ps, st, h, l, hx, lx, w, m, pages, e0),
    _ => e0 => _ => K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e0))

def wcon.word(c: Nat, x0: Word(c), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), Nt.Wd.word{c, x0}, hx, lx), +kn: Us.Knows(Em.Field.put(Nt.Special.wcon{}, i, 0, Nil{}), Pc.Pl.n(p)), e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{Nt.Wd.word{c, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match c x0:
    case 0n WNil{}: K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case 1n++c0 WCon{+b0, +x1}: wcon.num(i, c0, b0, x1, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, kn, e)

def of.wcon(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(Nt.Special.wcon{}, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of.spec(Nt.Special.wcon{}, Pg.Program.name.wcon(), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e, {==},
    +c => e0 => _ => no.nat(Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, m, pages, Pg.Program.name.wcon(), i, w, {==}, _ => {==}, e0),
    +c => +x0 => e0 => +rx0 => wcon.word(c, x0, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx0, kn, e0),
    _ => e0 => _ => K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e0))

def of.u32(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.u32(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of.spec(Nt.Special.u32{}, Nt.Name.u32(), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e, {==},
    +c => e0 => _ => no.nat(Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, m, pages, Nt.Name.u32(), i, w, {==}, _ => {==}, e0),
    +c => +x0 => e0 => _ => no.word(Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), c, x0, m, pages, Nt.Name.u32(), i, w, {==}, _ => _ => _ => {==}, e0),
    +x0 => e0 => +rx0 => u32.num(i, x0, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx0, rx0, {==}, e0))

def of(s0: Nt.Special, +k: Tb.Key(), says: Sp.Says(s0, k), +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(s0, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match s0:
    case Nt.Special.zero{}: of.zero(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.zero(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.succ{}: of.succ(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.wnil{}: of.wnil(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Pg.Program.name.wnil(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.wcon{}: of.wcon(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, kn, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.u32{}: of.u32(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.u32(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.none{}: of.none(x, k, says, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e)

# the field i of the constructor k that the word x is
def field(+k: Tb.Key(), +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(Nt.Special.of(k), i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of(Nt.Special.of(k), k, Sp.says(k), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, kn, e)
