# Link: more pages
# ================
#
# grow: Ins.grow does what Native says, when the code after it does (ih).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_read.bend as Sr
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./writes.bend as Wr
import ./ins_let.bend as Il
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nums.bend as Nms

# The number of pages
# -------------------

# the top bit of a word with one more bit
def top.go(w: Nat, -b: Bool, x: Word(w)) -> {Sd.Word.msb.go(Nat.add(w, 1n), b, Sd.Word.pad(w, 1n, x)) == False{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+c, +rest}:
      top.go(p, c, rest)

def top(+w: Nat, x: Word(1n+w)) -> {Sd.Word.msb(1n+Nat.add(w, 1n), Sd.Word.pad(1n+w, 1n, x)) == False{} : Bool}:
  match x:
    case WCon{+c, +rest}:
      top.go(w, c, rest)

def sign.few(+p: Nat, +h: {N.fits(Nms.n31(), p) == True{} : Bool}) -> {H.sign(U32.from_nat(p)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(p), U32{N.from(Nms.n32(), p)}, N.u32.from(p)) : {H.sign(_) == False{} : Bool}
  %N.pad(p, Nms.n31(), 1n, h) : {Sd.Word.msb(Nms.n32(), _) == False{} : Bool}
  top(Nms.n30(), N.from(Nms.n31(), p))

def bits(-n: Nat, h: {N.fits(Nat.add(Nms.n16(), 15n), n) == True{} : Bool}) -> {N.fits(Nms.n31(), n) == True{} : Bool}:
  h

# the number of pages is less than 2^31
def pages.sign(+p: Nat, +h: A.Few(p)) -> {H.sign(U32.from_nat(p)) == False{} : Bool}:
  sign.few(p, N.fits.le(Nms.n31(), p, Q.times2(Nms.n16(), 1n), (%A.most() : {Nat.is_le(p, _) == True{} : Bool}; A.few.le(p, h) : {Nat.is_le(p, Q.times2(Nms.n16(), 1n)) == True{} : Bool}), bits(Q.times2(Nms.n16(), 1n), Dou.fits.times2(Nms.n16(), 15n, 1n, {==}))))

def pages.word(+p: Nat, +h: A.Few(p), -n: Nu.Nums) -> Re.Is(n, Nt.Wd.num{p}, 0, U32.from_nat(p)):
  ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.num{p}), Nt.Nat.fits(p), True{}, Equal.trans(Bool, Nt.Nat.fits(p), N.fits(Nms.n32(), p), True{}, Lm.fits.eq(p), A.pages.fit(p, h))), Unit{}), ({==}, {==}))

# The step
# --------

def GrowCont(+x: En.Run, +ys: Pc.Is(), f: Nt.Wd -> Nt.State -> Nt.Res) -> Type:
  @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_ls(En.Run.with_pages(x, p2, oks2), Nt.Wds.snoc(En.Run.ws(x), w), ls2)) -> En.Run.code(En.Run.with_ls(En.Run.with_pages(x, p2, oks2), Nt.Wds.snoc(En.Run.ws(x), w), ls2), f(w, Nt.State{En.Run.m(x), En.Run.gs(x), p2, En.Run.max(x), oks2}), h2, l2, ys)

def GrownEq(+x: En.Run, h: U32, l: U32, ys: Pc.Is(), c: Nat, v: U32, p2: Nat, oks2: List<&2, Bool>) -> Data:
  {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, En.Run.pages(x)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), Ex.Wasm.grants(En.Run.oks(x)), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), En.Run.mem(x), En.Run.oks(x))) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), En.Run.n(x)), Nil{}), Con{S.I(v), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), p2, En.Run.mem(x), oks2)) : R.Cfg}

# the engine gives the number v, and the memory has p2 pages then
def step(+x: En.Run, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +v: U32, +hi: U32, +p2: Nat, +oks2: List<&2, Bool>, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +few: A.Few(En.Run.pages(x)), +rd: Fg.InLocals(En.Run.t(x), En.Run.ls(x)),
  eq: GrownEq(x, h, l, ys, c, v, p2, oks2), sg: {Bool.pick(U32, H.sign(v), 4294967295, 0) == hi : U32},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))) ->
  R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_pages(x, p2, oks2), Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys), Con{Fg.El.w{hi, v}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))):
  +ys0 = Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)
  +ys1 = Em.Put.op(Em.Opcode.extend_s{}, ys0)
  +ys2 = {Con{Em.Instr.grow{}, ys1} : Pc.Is()}
  +x2 = {En.Run.with_pages(x, p2, oks2) : En.Run}
  R.trans(En.Run.fx(x), c0, En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, v}, Nil{}}, h, l), q0, En.Run.cost(x, ys2), En.Run.cost(x, ys0), pre,
    R.trans(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys1, Con{Fg.El.u{v}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, v}, Nil{}}, h, l), En.Run.cost(x, ys2), En.Run.cost(x, ys1), En.Run.cost(x, ys0),
      R.one(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys1, Con{Fg.El.u{v}, Nil{}}, h, l), En.Run.cost(x, ys1), Equal.trans(R.Cfg, R.Cfg.step(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l)), Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(Nat.is_le(Nat.add(c, En.Run.pages(x)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), Ex.Wasm.grants(En.Run.oks(x)), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), En.Run.mem(x), En.Run.oks(x))), En.Run.pos(x2, ys1, Con{Fg.El.u{v}, Nil{}}, h, l), Gw.grow(En.Run.fx(x), En.Run.env(x), En.Run.o(x), En.Run.gl(x), En.Run.pages(x), En.Run.mem(x), En.Run.oks(x), c, C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), En.Run.base(x), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), few, fc), eq)),
      (%sg : R.Goes(En.Run.fx(x), En.Run.pos(x2, ys1, Con{Fg.El.u{v}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{_, v}, Nil{}}, h, l), En.Run.cost(x, ys1), En.Run.cost(x, ys0));
       Pa.frag(En.Run.pl(x2), ys1, ys0, [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{v}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(v), 4294967295, 0), v}, Nil{}}, h, l, rd, {==}, {==})
       : R.Goes(En.Run.fx(x), En.Run.pos(x2, ys1, Con{Fg.El.u{v}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, v}, Nil{}}, h, l), En.Run.cost(x, ys1), En.Run.cost(x, ys0)))))

# Native gives the word w, and the engine the number v
def given(+x: En.Run, +w: Nt.Wd, +r: Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +v: U32, +hi: U32, +p2: Nat, +oks2: List<&2, Bool>, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +few: A.Few(En.Run.pages(x)), +rd: Fg.InLocals(En.Run.t(x), En.Run.ls(x)),
  eq: GrownEq(x, h, l, ys, c, v, p2, oks2), sg: {Bool.pick(U32, H.sign(v), 4294967295, 0) == hi : U32}, ri: Re.Is(En.Run.n(x), w, hi, v), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv2: En.Run.live(En.Run.with_pages(x, p2, oks2)),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv3: En.Run.live(En.Run.with_ls(En.Run.with_pages(x, p2, oks2), Nt.Wds.snoc(En.Run.ws(x), w), ls2)) -> En.Run.code(En.Run.with_ls(En.Run.with_pages(x, p2, oks2), Nt.Wds.snoc(En.Run.ws(x), w), ls2), r, h2, l2, ys)) -> En.Run.does(x, r, c0, q0):
  Il.bind.at(r, En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), p2, En.Run.max(x), oks2, En.Run.hp(x), c0, q0, ys, w, hi, v, ri, lt, lv2, step(x, h, l, c0, q0, ys, c, v, hi, p2, oks2, fc, few, rd, eq, sg, pre), ih)

def grow.yes(+x: En.Run, +oks0: List<&2, Bool>, +rest: List<&2, Bool>, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +e2: {Nat.is_le(Nat.add(c, En.Run.pages(x)), En.Run.max(x)) == True{} : Bool}, +few: A.Few(En.Run.pages(x)), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x),
  eq: GrownEq(En.Run.with_pages(x, En.Run.pages(x), oks0), h, l, ys, c, U32.from_nat(En.Run.pages(x)), Nat.add(c, En.Run.pages(x)), rest),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_pages(x, En.Run.pages(x), oks0), Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, f(Nt.Wd.num{En.Run.pages(x)}, Nt.State{En.Run.m(x), En.Run.gs(x), Nat.add(c, En.Run.pages(x)), En.Run.max(x), rest}), c0, q0):
  +p = En.Run.pages(x)
  +x0 = {En.Run.with_pages(x, p, oks0) : En.Run}
  given(x0, Nt.Wd.num{p}, f(Nt.Wd.num{p}, Nt.State{En.Run.m(x), En.Run.gs(x), Nat.add(c, p), En.Run.max(x), rest}), h, l, c0, q0, ys, c, U32.from_nat(p), 0, Nat.add(c, p), rest, fc, few, En.Run.ready(x, lv), eq,
    (%Equal.sym(Bool, H.sign(U32.from_nat(p)), False{}, pages.sign(p, few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}),
    pages.word(p, few, En.Run.n(x)), lt,
    Li.make(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), Nat.add(c, p), En.Run.max(x),
      Li.locs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv),
      Li.regs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv),
      Li.mems(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv),
      Wr.within.grown(En.Run.m(x), p, Nat.add(c, p), En.Run.max(x), En.Run.mem(x), En.Run.n(x), Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv), K.le.right(c, p)),
      e2, Li.fixed(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv),
      Li.shape(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv)),
    pre, ih(Nt.Wd.num{p}, Nat.add(c, p), rest))

# in: the pages are within the limit
def grow.if(in: Bool, oks: List<&2, Bool>, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  +e1: {Nat.is_le(Nat.add(c, En.Run.pages(x)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))) == in : Bool}, +e2: {Nat.is_le(Nat.add(c, En.Run.pages(x)), En.Run.max(x)) == in : Bool},
  +few: A.Few(En.Run.pages(x)), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_pages(x, En.Run.pages(x), oks), Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.made(Nt.State.grow.if(in, c, En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), oks), f), c0, q0):
  match in oks:
    case True{} Con{True{}, +rest}:
      +p = En.Run.pages(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      grow.yes(x, Con{True{}, rest}, rest, f, h, l, c0, q0, ys, c, fc, e2, few, lt, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, p), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Con{True{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), Con{True{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(p)), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), Nat.add(c, p), En.Run.mem(x), rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(True{}, Ex.Wasm.grants(Con{True{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), Con{True{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(p)), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), Nat.add(c, p), En.Run.mem(x), _)) : R.Cfg}; {==}), pre, ih)
    case True{} Con{False{}, +rest}:
      +p = En.Run.pages(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      +x0 = {En.Run.with_pages(x, p, Con{False{}, rest}) : En.Run}
      given(x0, Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), rest}), h, l, c0, q0, ys, c, 4294967295, 4294967295, p, rest, fc, few, En.Run.ready(x, lv),
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, p), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Con{False{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), Con{False{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), p, En.Run.mem(x), rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(True{}, Ex.Wasm.grants(Con{False{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), Con{False{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), p, En.Run.mem(x), _)) : R.Cfg}; {==}),
        {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, p, rest))
    case True{} Nil{}:
      +p = En.Run.pages(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      grow.yes(x, Nil{}, Nil{}, f, h, l, c0, q0, ys, c, fc, e2, few, lt, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, p), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(Nil{}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), Nil{})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(p)), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), Nat.add(c, p), En.Run.mem(x), Nil{})) : R.Cfg}; {==}), pre, ih)
    case False{} +oks0:
      +p = En.Run.pages(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      +x0 = {En.Run.with_pages(x, p, oks0) : En.Run}
      given(x0, Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), oks0}), h, l, c0, q0, ys, c, 4294967295, 4294967295, p, oks0, fc, few, En.Run.ready(x, lv),
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, p), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), False{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Grown(_, Ex.Wasm.grants(oks0), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, p, En.Run.mem(x), oks0)) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), p, En.Run.mem(x), oks0)) : R.Cfg}; {==}),
        {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, p, oks0))

# the number c is on the stack
def grow.num(+x: En.Run, +c: Nat, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x), +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), Nt.Wd.num{c}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.made(Nt.State.grow(En.Run.state(x), c), f), c0, q0):
  (+ok, (_, x2)) = ri
  +p = En.Run.pages(x)
  +ys2 = {Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))} : Pc.Is()}
  +ys3 = Em.Put.wrap(ys2)
  grow.if(Nat.is_le(Nat.add(c, p), En.Run.max(x)), En.Run.oks(x), x, f, h, l, c0, q0, ys, c, Cm.num.fits(c, En.Run.n(x), ok),
    (%K.p2.snd({Nat.is_le(p, En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), p, En.Run.max(x), lv)) : {Nat.is_le(Nat.add(c, p), _) == Nat.is_le(Nat.add(c, p), En.Run.max(x)) : Bool}; {==}),
    {==}, En.Run.few(x, lv), lt, lv,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, ys3), En.Run.cost(x, ys2), pre,
      (%x2 : R.Goes(En.Run.fx(x), En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{_}, Nil{}}, h, l), En.Run.cost(x, ys3), En.Run.cost(x, ys2));
       Pa.frag(En.Run.pl(x), ys3, ys2, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.u{lo}, Nil{}}, h, l, En.Run.ready(x, lv), {==}, {==})
       : R.Goes(En.Run.fx(x), En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.cost(x, ys3), En.Run.cost(x, ys2)))), ih)

def grow.word(a: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x), +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), a, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.num(Some{a}, c => Nt.Res.made(Nt.State.grow(En.Run.state(x), c), f)), c0, q0):
  Nv.wd.at.f(Nms.n16(), Nt.Res, a, u => Nt.Res.num(Some{u}, c => Nt.Res.made(Nt.State.grow(En.Run.state(x), c), f)), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hi, lo) -> En.Run.does(x, res, c0, q0),
    _ => _ => Unit{}, {==},
    c => ri0 => grow.num(x, c, f, h, l, c0, q0, ys, lt, lv, hi, lo, ri0, pre, ih))(ri)

def grow.first(+w: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x), ih: GrowCont(x, ys, f),
  q: Sr.Gets(En.Run.pl(x), xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Nil{}, w)) ->
  En.Run.code(x, Nt.Res.num(Some{w}, c => Nt.Res.made(Nt.State.grow(En.Run.state(x), c), f)), h, l, xs):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  grow.word(w, x, f, h2, l2, En.Run.pos(x, xs, Nil{}, h, l), En.Run.cost(x, xs), ys, lt, lv, hi, lo, ri, to, ih)

# Ins.grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w), ih: @+w: Nt.Wd -> @+p2: Nat -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, p2, max) -> En.Code(f(w, Nt.State{m, gs, p2, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      grow.first(w, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, f, h, l, xs, ys, lt, lv, ih, gx(w, ea))
    case None{}:
      Unit{}
