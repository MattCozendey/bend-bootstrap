# Link: the second memory
# =======================
#
# get, set, grow: Ins.flat_get, Ins.flat_set and Ins.flat_grow do what Native says, when the code
# after them does (ih).

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./state.bend as Sa
import ./ops_tag.bend as Ot
import ./sim_read.bend as Sr
import ./sim_load.bend as Sl
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./writes.bend as Wr
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/cost.bend as Co
import ./low.bend as Lo
import ./compare.bend as Cm
import ./steps.bend as Ps
import ./ins_let.bend as Il
import ./flat_state.bend as Fs
import ./ins_grow.bend as Iw

def few(+fx: Ex.Wasm.Fixed, +pages: Nat, +max: Nat, h: K.P2({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat})) -> A.Few(max):
  (_, e) = h
  %Equal.sym(Nat, max, Gw.Limit(Ex.Wasm.Fixed.pages(fx)), e) : A.Few(_)
  Gw.limit.few(Ex.Wasm.Fixed.pages(fx))

# A read
# ------

# c: the address a is in the second memory. pre: the code before leaves the word of a
def get.is(c: Bool, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))) == c : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z)), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  Do.Does(Nt.Res.word(Nt.Flat.get.if(c, Nt.Mem.get(m, Nt.Flat.at()), a), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case False{}:
      Unit{}
    case True{}:
      +ar = {Fs.arrays(m, pages, max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)}
      +hq = {Fs.has(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, ec, ar) : A.Has(Ms.Two.q(mem), a)}
      +fm = {few(fx, pages, max, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : A.Few(max)}
      +fq = {Fs.few(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, fm, ar) : A.Few(Ms.Two.q(mem))}
      +w = {Fs.At(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a) : Nt.Wd}
      +hi = {H.hi(A.Mem.word(a, Ms.Two.f(mem))) : U32}
      +lo = {H.lo(A.Mem.word(a, Ms.Two.f(mem))) : U32}
      Il.bind.at(f(w), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, q0, ys, w, hi, lo, Fs.read(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, Fs.has.max(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, hq, ar), ar), lt, lv,
        R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z), pre,
          R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z), Mo.Cost(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}, n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z),
            Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}),
            Mo.far.load(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, o, gl, pages, mem, oks, a, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Nil{}, fq, hq))), ih(w))

def get.at(x: Nt.Wd, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), rx: Re.Is(n, x, hx, lx), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z)), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  Do.Does(Nt.Res.word(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), Some{x}), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{+a}:
      get.is(Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, hx, c0, q0, ys, lt, lv, {==},
        (%Sl.low.is(n, Nt.Wd.adr{a}, hx, lx, a, rx, {==}) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, _}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), n, z))), ih)
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def get.first(+x: Nt.Wd, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Nil{}, x), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), Some{x}), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  get.at(x, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, hi, lo, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), ys, lt, lv, ri, to, ih)

# Ins.flat_get. a: the word of its expression; f: what comes after it
def get(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Nil{}, w), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), a), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+x}:
      get.first(x, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, lt, lv, gx(x, ea), ih)
    case None{}:
      Unit{}

# A write
# -------

# the word is on the stack, after the address
def set.word(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))) == True{} : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w), ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}), gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +ar = {Fs.arrays(m, pages, max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)}
  +hq = {Fs.has(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, ec, ar) : A.Has(Ms.Two.q(mem), a)}
  +fm = {few(fx, pages, max, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : A.Few(max)}
  +fq = {Fs.few(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, fm, ar) : A.Few(Ms.Two.q(mem))}
  +mem2 = {Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), H.W64(hi, lo))) : Ms.Two}
  +m2 = {Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}) : Sa.Wds()}
  En.go(r, k, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z), o, n, callers, cs, pre,
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), n, z), o, n, callers, cs, Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}),
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), n, z), Mo.Cost(Con{Em.Instr.flat_store{}, ys}, n, z), o, n, callers, cs, to,
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem2, oks)), En.Depth(bs), Mo.Cost(Con{Em.Instr.flat_store{}, ys}, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, Mo.far.store(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, gl, pages, mem, oks, a, hi, lo, ys, Nil{}, fq, hq),
    ih(mem2, h2, l2, Li.make(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.ghost(m, Ms.Two.b(mem), n, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)),
      Fs.within.new(m, pages, max, mem, mem2, n, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.write(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, w, H.W64(hi, lo), fm, Fs.has.max(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, hq, ar), ar, (%Equal.sym(U32, H.hi(H.W64(hi, lo)), hi, H.hi.of(hi, lo)) : Re.Is(n, w, _, H.lo(H.W64(hi, lo))); %Equal.sym(U32, H.lo(H.W64(hi, lo)), lo, H.lo.of(hi, lo)) : Re.Is(n, w, hi, _); ri : Re.Is(n, w, H.hi(H.W64(hi, lo)), H.lo(H.W64(hi, lo)))))),
      K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))))

def set.is(c: Bool, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))) == c : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(c, Nt.Mem.get(m, Nt.Flat.at()), a, w), Nt.State{m, gs, pages, max, oks}), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case True{}:
      set.word(w, f(Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}), gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, hx, c0, q0, e, ys, lv, ec, pre, q, ih(Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))})))
    case False{}:
      Unit{}

def set.at(x: Nt.Wd, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), rx: Re.Is(n, x, hx, lx), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z)), ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Some{x}, w), Nt.State{m, gs, pages, max, oks}), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{+a}:
      set.is(Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, hx, c0, q0, e, ys, lv, {==},
        (%Sl.low.is(n, Nt.Wd.adr{a}, hx, lx, a, rx, {==}) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, _}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), n, z))), ge(Em.Eight(a), h, l), ih)
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def set.first(+x: Nt.Wd, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Nil{}, x), ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Some{x}, w), Nt.State{m, gs, pages, max, oks}), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  set.at(x, w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, hi, lo, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), e, ys, lv, ri, to, ge, ih)

# Ins.flat_set. a, b: the words of its two expressions; f: what comes after it
def set(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Nil{}, w), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(b, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), a, w), Nt.State{m, gs, pages, max, oks}), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a b:
    case Some{+x} Some{+w}:
      set.first(x, w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, xs, ys, lv, gx(x, ea), ge(w, eb), ih)
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

# More pages
# ----------

def grow.step(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +pages: Nat, +oks: List<&2, Bool>, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +mem2: Ms.Two, +oks2: List<&2, Bool>, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(Ms.Two.q(mem)), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem2, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32},
  pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z))) -> R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), q0, Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)):
  R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), q0, Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z), pre,
    R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z),
      R.one(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Equal.trans(R.Cfg, R.Cfg.step(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))), Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Gw.far_grow(fx, S.Env{bs, 1n, callers, cs}, o, gl, pages, mem, oks, c, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), base, Fg.put(ls, t, Ps.Value(h, l)), few, fc), eq)),
      (%sg : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{_, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z));
       Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem2, oks2}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{x}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, Nil{}}, h, l, rd, {==}, {==})
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem2, oks2)), Mo.Cost(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)))))

def grow.given(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +mem2: Ms.Two, +oks2: List<&2, Bool>, +fc: {N.fits(32n, c) == True{} : Bool}, +few: A.Few(Ms.Two.q(mem)), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem2, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32}, ri: Re.Is(n, w, hi, x), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h, l, ws, m2, gs, pages, max, oks2, hp, c0, q0, ys, w, hi, x, ri, lt, lv2, grow.step(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, pages, oks, c0, q0, ys, c, x, hi, mem2, oks2, fc, few, rd, eq, sg, pre), ih)

# in: the pages are within the limit
def grow.if(in: Bool, oks: List<&2, Bool>, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(32n, c) == True{} : Bool}, +e1: {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))) == in : Bool}, +e2: {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), max) == in : Bool}, +few: A.Few(Ms.Two.q(mem)), +ep: {Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())) == Ms.Two.q(mem) : Nat}, +ar: Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) ->
  Do.Does(Nt.Res.made(Nt.State.flat.grow.if(in, c, Nt.Mem.get(m, Nt.Flat.at()), m, gs, pages, max, oks), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match in oks:
    case True{} Con{True{}, +rest}:
      grow.given(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, f(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, Con{True{}, rest}, hp, c0, q0, ys, c, U32.from_nat(Ms.Two.q(mem)), 0, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, rest, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c, pages, mem, Con{True{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(True{}, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c, pages, mem, Con{True{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, _)) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(Ms.Two.q(mem))), False{}, Iw.pages.sign(Ms.Two.q(mem), few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), (%Equal.sym(Nat, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Ms.Two.q(mem), ep) : Re.Is(n, Nt.Wd.num{_}, 0, U32.from_nat(Ms.Two.q(mem))); Iw.pages.word(Ms.Two.q(mem), few, n)), lt, Li.make(fx, n, hp, ws, ls, t, gl, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.ghost(m, Ms.Two.b(mem), n, Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Fs.within.new(m, pages, max, mem, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, n, Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.grown(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, c, e2, ar)), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), pre, ih(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, rest))
    case True{} Con{False{}, +rest}:
      grow.given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, m, gs, pages, max, Con{False{}, rest}, hp, c0, q0, ys, c, 4294967295, 4294967295, mem, rest, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c, pages, mem, Con{False{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(True{}, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c, pages, mem, Con{False{}, rest})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, _)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, m, mem, rest))
    case True{} Nil{}:
      grow.given(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, f(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, Nt.State{Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, Nil{}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, Nil{}, hp, c0, q0, ys, c, U32.from_nat(Ms.Two.q(mem)), 0, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, Nil{}, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), True{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Nil{}), base, o, gl, c, pages, mem, Nil{})) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, Nil{})) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(Ms.Two.q(mem))), False{}, Iw.pages.sign(Ms.Two.q(mem), few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), (%Equal.sym(Nat, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())), Ms.Two.q(mem), ep) : Re.Is(n, Nt.Wd.num{_}, 0, U32.from_nat(Ms.Two.q(mem))); Iw.pages.word(Ms.Two.q(mem), few, n)), lt, Li.make(fx, n, hp, ws, ls, t, gl, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.ghost(m, Ms.Two.b(mem), n, Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Fs.within.new(m, pages, max, mem, Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, n, Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.grown(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, c, e2, ar)), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), pre, ih(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))}, Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())))}), Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)}, Nil{}))
    case False{} +oks0:
      grow.given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks0}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, m, gs, pages, max, oks0, hp, c0, q0, ys, c, 4294967295, 4294967295, mem, oks0, fc, few, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))), False{}, e1) : {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(oks0), base, o, gl, c, pages, mem, oks0)) == S.At(S.Env{bs, 1n, callers, cs}, C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n), Nil{}), Con{S.I(4294967295), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem, oks0)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, m, mem, oks0))

def grow.num(+c: Nat, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hi: U32, +lo: U32, ri: Re.Is(n, Nt.Wd.num{c}, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> Do.Does(Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+ok, qx) = ri
  (_, x2) = qx
  +ar = {Fs.arrays(m, pages, max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)}
  +ep = {K.p2.fst({Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())) == Ms.Two.q(mem) : Nat}, K.P2({Nat.is_le(Ms.Two.q(mem), max) == True{} : Bool}, Sa.Cells(A.Pages.words(max), 0n, Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), Ms.Two.f(mem), n)), ar) : {Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at())) == Ms.Two.q(mem) : Nat}}
  +fq = {Fs.few(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, few(fx, pages, max, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), ar) : A.Few(Ms.Two.q(mem))}
  grow.if(Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max), oks, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, hp, c0, q0, ys, c, Cm.num.fits(c, n, ok),
    (%K.p2.snd({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), _) == Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) : Bool}; %ep : {Nat.is_le(Nat.add(c, _), max) == Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) : Bool}; {==} : {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(fx))) == Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) : Bool}),
    (%ep : {Nat.is_le(Nat.add(c, _), max) == Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) : Bool}; {==} : {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), max) == Nat.is_le(Nat.add(c, Nt.Flat.pages(Nt.Mem.get(m, Nt.Flat.at()))), max) : Bool}), fq, ep, ar, lt, lv,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z), pre,
      (%x2 : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{_}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z));
       Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.u{lo}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==})
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z), Mo.Cost(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}, n, z)))), ih)

def grow.word(a: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hi: U32, +lo: U32, ri: Re.Is(n, a, hi, lo), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> Do.Does(Nt.Res.num(Some{a}, c => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match a:
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{+c}:
      grow.num(c, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, q0, ys, lt, lv, hi, lo, ri, pre, ih)
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}

def grow.first(+w: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w)) -> En.Code(Nt.Res.num(Some{w}, c => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  grow.word(w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), ys, lt, lv, hi, lo, ri, to, ih)

# Ins.flat_grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      grow.first(w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, lt, lv, ih, gx(w, ea))
    case None{}:
      Unit{}
