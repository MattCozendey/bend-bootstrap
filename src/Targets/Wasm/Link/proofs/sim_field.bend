# Link: the field of a constructor
# ================================
#
# A constructor may have a cell or be a number. When Native gives the word of the field, the
# code pushes it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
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
  match b x:
    case True{} _:
      {==}
    case False{} Nt.Wd.ptr{_, _, _, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.ctor{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.odd{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.opq{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.nil{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.nat{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.word{_, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.none{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.num{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)
    case False{} Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, e)

def ptr.load(b: Bool, -m: Sa.Wds(), -pages: Nat, -t: Nt.Cell, -d: Bool, -a: Nat, -u: Bool, -i: Nat, -w: Nt.Wd, e: {Nt.Exp.field.if(b, m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(Nt.Wd, {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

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

def of.none(x: Nt.Wd, +k: Tb.Key(), +says: Sp.Other(k), +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1621}:
      Sl.load(Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1621}, p, i, ps, st, h, l, hx, lx, r, w, hp, ws, m, gs, pages, few, s, rx, ptr.load(Sd.Name.is_eq(k0, k) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1621, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1622}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1623}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1624}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1625}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1626}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1627}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1628}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, k), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.zero(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 0n), m, pages, Nt.Wd.nat{0n}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.nat{1n++c}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.succ(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 1n), m, pages, Nt.Wd.nat{1n+c}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.wnil(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 0n), m, pages, Nt.Wd.word{0n, WNil{}}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.wcon(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 2n), m, pages, Nt.Wd.word{1n+c, WCon{b0, x0}}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.u32{+x0}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, (%Sp.not.u32(k, says) : {Nt.Exp.field.if(_ && Nat.is_lt(i, 1n), m, pages, Nt.Wd.u32{x0}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {None{} == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.none{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.zero(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.zero(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1629}:
      is.cell(Nt.Special.zero{}, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1629}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, Nt.Name.zero()) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1629, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1630}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1631}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1632}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1633}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1634}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1635}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1636}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.zero()), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.zero()), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), True{}, i, m, pages, Nt.Wd.nat{0n}, w, e)
    case Nt.Wd.nat{1n+_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{1n+_, WCon{_, _}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.zero{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.succ(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1637}:
      is.cell(Nt.Special.succ{}, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1637}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, Nt.Name.succ()) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1637, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1638}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1639}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1640}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1641}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1642}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1643}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1644}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.succ()), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.succ()), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{1n++c}:
      succ.num(i, c, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{1n+_, WCon{_, _}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.succ{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.wnil(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wnil(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1645}:
      is.cell(Nt.Special.wnil{}, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1645}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, Pg.Program.name.wnil()) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1645, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1646}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1647}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1648}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1649}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1650}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1651}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1652}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Pg.Program.name.wnil()), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Pg.Program.name.wnil()), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{1n+_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{0n, WNil{}}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), True{}, i, m, pages, Nt.Wd.word{0n, WNil{}}, w, e)
    case Nt.Wd.word{1n+_, WCon{_, _}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wnil{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.wcon(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(Nt.Special.wcon{}, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1653}:
      is.cell(Nt.Special.wcon{}, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1653}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, Pg.Program.name.wcon()) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1653, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1654}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1655}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1656}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1657}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1658}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1659}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1660}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Pg.Program.name.wcon()), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Pg.Program.name.wcon()), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{1n+_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{1n++c, WCon{+b0, +x0}}:
      wcon.num(i, c, b0, x0, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, kn, e)
    case Nt.Wd.u32{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.wcon{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of.u32(x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +e: {Nt.Exp.field.run(m, pages, Nt.Name.u32(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +c}, +d, +a, +uw1661}:
      is.cell(Nt.Special.u32{}, Nt.Wd.ptr{Nt.Cell.ctor{k0, c}, d, a, uw1661}, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, {==}, ptr.load(Sd.Name.is_eq(k0, Nt.Name.u32()) && Nat.is_lt(i, c), m, pages, Nt.Cell.ctor{k0, c}, d, a, uw1661, i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, _, _, uw1662}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, _, _, uw1663}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q2{}}, _, _, uw1664}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, uw1665}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, uw1666}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, uw1667}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, uw1668}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.ctor{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.u32()), i, m, pages, Nt.Wd.ctor{k0}, w, e)
    case Nt.Wd.odd{+k0}:
      bare(Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), Sd.Name.is_eq(k0, Nt.Name.u32()), i, m, pages, Nt.Wd.odd{k0}, w, e)
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{0n}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.nat{1n+_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{0n, WNil{}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.word{1n+_, WCon{_, _}}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.u32{+x0}:
      u32.num(i, x0, p, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, rx, {==}, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, Sr.Gets(p, Em.Field.put(Nt.Special.u32{}, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w), w, e)

def of(s0: Nt.Special, +k: Tb.Key(), says: Sp.Says(s0, k), +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(s0, i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(s0, i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  match s0:
    case Nt.Special.zero{}:
      of.zero(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.zero(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.succ{}:
      of.succ(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.succ(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.wnil{}:
      of.wnil(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Pg.Program.name.wnil(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.wcon{}:
      of.wcon(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, kn, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Pg.Program.name.wcon(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.u32{}:
      of.u32(x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, (%says : {Nt.Exp.field.run(m, pages, _, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}; e : {Nt.Exp.field.run(m, pages, Nt.Name.u32(), Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}))
    case Nt.Special.none{}:
      of.none(x, k, says, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, e)

# the field i of the constructor k that the word x is
def field(+k: Tb.Key(), +x: Nt.Wd, +p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +w: Nt.Wd, +r: Pc.Ready(p), +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages), +md: Nu.Made(Pc.Pl.n(p)), +rx: Re.Is(Pc.Pl.n(p), x, hx, lx), +kn: Us.Knows(Em.Field.put(Nt.Special.of(k), i, 0, Nil{}), Pc.Pl.n(p)), +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Sr.Gets(p, Em.Field.put(Nt.Special.of(k), i, Pc.Pl.t(p), ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  of(Nt.Special.of(k), k, Sp.says(k), x, p, i, ps, st, h, l, hx, lx, w, r, hp, ws, m, gs, pages, few, s, md, rx, kn, e)
