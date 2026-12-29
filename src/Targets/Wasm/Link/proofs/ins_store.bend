# Link: a write of a word
# =======================
#
# store: Ins.store does what Native says, when the code after it does (ih).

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

# A word
# ------

def mems.store(+m: Sa.Wds(), +a0: Nat, +i: Nat, +pages: Nat, +mem: Mm.Wasm.Bytes, +w: Nt.Wd, +hi: U32, +lo: U32, -n: Nu.Nums, +few: A.Few(pages), +has: A.Has(pages, Nat.add(a0, i)), +q: Sa.InMem(m, 0n, pages), h: Sa.Mems(m, 0n, mem, n), ri: Re.Is(n, w, hi, lo)) ->
  Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(Nat.add(a0, i), mem, H.W64(hi, lo)), n):
  %K.add.comm(i, a0) : Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(_, mem, H.W64(hi, lo)), n)
  %K.add.zero(Nat.add(i, a0)) : Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(_, mem, H.W64(hi, lo)), n)
  Sa.mems.set(m, Nat.add(i, a0), 0n, pages, mem, w, H.W64(hi, lo), n, few,
    (%Equal.sym(Nat, Nat.add(Nat.add(i, a0), 0n), Nat.add(a0, i), Equal.trans(Nat, Nat.add(Nat.add(i, a0), 0n), Nat.add(i, a0), Nat.add(a0, i), K.add.zero(Nat.add(i, a0)), K.add.comm(i, a0))) : A.Has(pages, _); has : A.Has(pages, Nat.add(Nat.add(i, a0), 0n))),
    q, h, (%Equal.sym(U32, H.hi(H.W64(hi, lo)), hi, H.hi.of(hi, lo)) : Re.Is(n, w, _, H.lo(H.W64(hi, lo))); %Equal.sym(U32, H.lo(H.W64(hi, lo)), lo, H.lo.of(hi, lo)) : Re.Is(n, w, hi, _); ri : Re.Is(n, w, H.hi(H.W64(hi, lo)), H.lo(H.W64(hi, lo)))))

# the word is on the stack, after the address
def store.word(+a0: Nat, +i: Nat, +w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +has: A.Has(pages, Nat.add(a0, i)), +ne: {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool}, q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +zs = {Con{Em.Instr.store{Em.Eight(i)}, ys} : Pc.Is()}
  +few = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  +mem2 = {Ms.Mem.set(Nat.add(a0, i), mem, H.W64(hi, lo)) : Ms.Two}
  En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(xs, n, z), Mo.Cost(zs, n, z), o, n, callers, cs, to, 
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, zs, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, mem2, oks)), En.Depth(bs), Mo.Cost(zs, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, 
      Mo.store(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h2, l2, o, gl, pages, mem, oks, a0, i, hi, lo, ys, Nil{}, few, has), 
      ih(mem2, h2, l2, Li.make(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), mems.store(m, a0, i, pages, Ms.Two.b(mem), w, hi, lo, n, few, has, Li.in.first(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), ri), Wr.within.set(m, Nat.add(i, a0), w, pages, max, mem, A.Mem.set(Nat.add(a0, i), Ms.Two.b(mem), H.W64(hi, lo)), n, (%K.add.comm(a0, i) : A.Has(pages, _); has : A.Has(pages, Nat.add(i, a0))), ne, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))

# the code before (pre) leaves the word hx, lx
def store.wrap(+w: Nt.Wd, +r: Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hx: U32, +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)), +has: A.Has(pages, Nat.add(a0, i)), +ne: {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool}, ge: @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  +xs = {Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}) : Pc.Is()}
  En.go(r, k, fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z), o, n, callers, cs, pre, 
    En.go(r, k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), En.Depth(bs), Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z), Mo.Cost(xs, n, z), o, n, callers, cs, 
      Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), xs, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}), 
      store.word(a0, i, w, r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, has, ne, ge(h, l), ih)))

def store.is(c: Bool, +w: Nt.Wd, f: Nt.State -> Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hx: U32, +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)), +ec: {(Nt.Mem.has(Nat.add(i, a0), pages) && Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()))) == c : Bool}, ge: @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max) -> En.Code(f(Nt.State{Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.state(Nt.State.store.if(c, Nat.add(i, a0), w, m, gs, pages, max, oks), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case True{}:
      +has = {(%K.add.comm(i, a0) : A.Has(pages, _); (%Sr.has.eq(Nat.add(i, a0), pages) : {_ == True{} : Bool}; K.and.l(Nt.Mem.has(Nat.add(i, a0), pages), Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), ec) : A.Has(pages, Nat.add(i, a0))) : A.Has(pages, Nat.add(a0, i))) : A.Has(pages, Nat.add(a0, i))}
      +ne = {Wr.not.true(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()), K.and.r(Nt.Mem.has(Nat.add(i, a0), pages), Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), ec)) : {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool}}
      store.wrap(w, f(Nt.State{Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max, oks}), a0, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, hx, c0, q0, pre, has, ne, ge, ih)
    case False{}:
      Unit{}

# the code of the address is before that of the word. b: what Native gives for the word
def store.adr(b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hx: U32, +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+w: Nt.Wd -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max) -> En.Code(f(Nt.State{Nt.Wds.set(m, Nat.add(i, a0), w), gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pages, max, oks}, Nat.add(i, a0), w), f)), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match b:
    case Some{+w}:
      store.is(Nt.Mem.has(Nat.add(i, a0), pages) && Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), w, f, a0, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, hx, c0, q0, pre, {==}, ge(w, eb), ih(w))
    case None{}:
      Unit{}

# the word x is the address, or a pointer
def store.at(x: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)), rx: Re.Is(n, x, hx, lx), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> Do.Does(Nt.Res.adr(Nt.Wd.plus(Some{x}, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pages, max, oks}, j, w), f))), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match x:
    case Nt.Wd.ptr{+t0, +d0, +a0, +uw656}:
      store.adr(b, y0, eb, f, a0, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, hx, c0, q0, (%Sl.low.is(n, Nt.Wd.ptr{t0, d0, a0, uw656}, hx, lx, a0, rx, Ot.cell.lo(t0, d0, a0, uw656, n)) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, _}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z))),
        w => ew => h2 => l2 => ge(w, ew, Em.Eight(a0), h2, l2), w => ih(Nt.Wds.set(m, Nat.add(i, a0), w)))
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
    case Nt.Wd.adr{+a0}:
      store.adr(b, y0, eb, f, a0, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, hx, c0, q0, (%Sl.low.is(n, Nt.Wd.adr{a0}, hx, lx, a0, rx, {==}) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, _}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), n, z))),
        w => ew => h2 => l2 => ge(w, ew, Em.Eight(a0), h2, l2), w => ih(Nt.Wds.set(m, Nat.add(i, a0), w)))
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

def store.first(+x: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Nil{}, x), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.adr(Nt.Wd.plus(Some{x}, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pages, max, oks}, j, w), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  store.at(x, b, y0, eb, f, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, ys, tl, md, lv, hi, lo, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, xs, Nil{}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(xs, n, z), to, ri, ge, ih)

# Ins.store. a, b: the words of its two expressions; f: what comes after it
def store(a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Nil{}, x), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.adr(Nt.Wd.plus(a, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pages, max, oks}, j, w), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+x}:
      store.first(x, b, y0, eb, f, i, e, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, xs, ys, tl, md, lv, gx(x, ea), ge, ih)
    case None{}:
      Unit{}
