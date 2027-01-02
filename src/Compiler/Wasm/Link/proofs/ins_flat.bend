# Link: the second memory
# =======================
#
# get, set, grow: Ins.flat_get, Ins.flat_set and Ins.flat_grow do what Native says, when the code
# after them does (ih).

import Base
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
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
import ../../../../Shared/proofs/limits.bend as Lm
import ../../shared/proofs/cost.bend as Co
import ./low.bend as Lo
import ./compare.bend as Cm
import ./steps.bend as Ps
import ./ins_let.bend as Il
import ./flat_state.bend as Fs
import ./ins_grow.bend as Iw
import ../../../../Wasm/shared/shared/syntax.bend as Syn
import ../../../Spirv/Link/proofs/terms.bend as Te

def wrap.flat_grow(ws: Sa.Wds(), ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.wrap(Con{Em.Instr.flat_grow{}, Sa.op.extend_s(ws, ys)})

def wrap.flat_load(ws: Sa.Wds(), ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Put.wrap(Con{Em.Instr.flat_load{}, Sa.set.Len(ws, ys)})

def put.At(e: Nt.Exp, t: U32, hp: Em.Hp, ys: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})

def few(+fx: Ex.Wasm.Fixed, +pages: Nat, +max: Nat, h: K.P2(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat})) -> A.Few(max):
  (_, e) = h
  %Equal.sym(Nat, max, Gw.Limit.pages(fx), e) : A.Few(_)
  Gw.limit.few(Ex.Wasm.Fixed.pages(fx))

# Ins.flat_get. a: the word of its expression; f: what comes after it
def get(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: Sa.Yes.Len(ws, t), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, wrap.flat_load(ws, ys), Nil{}, w), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), a), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+x}:
      +t18: Em.Instr = Em.Instr.flat_load{}
      +t9 = wrap.flat_load(ws, ys)
      +t8 = Nt.Mem.get(m, Nt.Flat.at())
      +t7 = Sa.set.Len(ws, ys)
      -t4 = Fg.Vals(Nil{}, base)
      +t3 = Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks)
      +t2 = Ms.St(o, gl, pages, mem, oks)
      +t1: S.Env = S.Env{bs, 1n, callers, cs}
      {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to => {\{Nt.Wd.ptr: _ => _ => _ => _ => rx2 => Unit{}; \{Nt.Wd.ctor: _ => rx2 => Unit{}; \{Nt.Wd.odd: _ => rx2 => Unit{}; \{Nt.Wd.lab: _ => rx2 => Unit{}; \{Nt.Wd.rfl: rx2 => Unit{}; \{Nt.Wd.opq: rx2 => Unit{}; \{Nt.Wd.nil: rx2 => Unit{}; \{Nt.Wd.nat: _ => rx2 => Unit{}; \{Nt.Wd.word: _ => _ => rx2 => Unit{}; \{Nt.Wd.u32: _ => rx2 => Unit{}; \{Nt.Wd.fun: _ => rx2 => Unit{}; \{Nt.Wd.exp: _ => rx2 => Unit{}; \{Nt.Wd.none: rx2 => Unit{}; \{Nt.Wd.hdr: _ => _ => rx2 => Unit{}; \{Nt.Wd.fwd: _ => rx2 => Unit{}; \{Nt.Wd.adr: +a2 => rx2 => (-t14 = A.Mem.word(Nat.add(a2, 0n), Ms.Two.f(mem)); (+t11 = A.Mem.word(a2, Ms.Two.f(mem)); (-t10 = Ms.Num(Q.times2(3n, a2)); (-t6 = Ex.Wasm.exec.load(Syn.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{t10, t4}, t2); (-t5 = Mo.Pos(t1, n, t9, Con{Fg.El.w{hi, Em.Eight(a2)}, Nil{}}, base, ls, t, h22, l22, t2); {\{False: ec2 => Unit{}; \{True: ec2 => (+ar = {Fs.arrays(m, pages, max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : Sa.Arrays(t8, max, mem, n)}; +hq = {Fs.has(t8, max, mem, n, a2, ec2, ar) : A.Has(Ms.Two.q(mem), a2)}; +fm = {few(fx, pages, max, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : A.Few(max)}; +fq = {Fs.few(t8, max, mem, n, fm, ar) : A.Few(Ms.Two.q(mem))}; +t16 = Ms.has.fits(Ms.Two.q(mem), a2, fq, hq); +w2 = {Fs.At(Te.ws.get(m), a2) : Nt.Wd}; +hi2 = {H.hi(t11) : U32}; +lo2 = {H.lo(t11) : U32}; -t15 = Mo.Pos(t1, n, t7, Con{Fg.El.w{hi2, lo2}, Nil{}}, base, ls, t, h22, l22, t2); Il.bind.at(f(w2), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, oks, hp, t3, Mo.Cost(xs, n, z), ys, w2, hi2, lo2, Fs.read(t8, max, mem, n, a2, Fs.has.max(t8, max, mem, n, a2, hq, ar), ar), lt, lv, R.trans(fx, t3, t5, t15, Mo.Cost(xs, n, z), Mo.Cost(t9, n, z), Mo.Cost(t7, n, z), (%Sl.low.is(n, Nt.Wd.adr{a2}, hi, lo, a2, rx2, {==}) : R.Goes(fx, t3, Mo.Pos(t1, n, t9, Con{Fg.El.w{hi, _}, Nil{}}, base, ls, t, h22, l22, t2), Mo.Cost(xs, n, z), Mo.Cost(t9, n, z)); to : R.Goes(fx, t3, t5, Mo.Cost(xs, n, z), Mo.Cost(t9, n, z))), R.trans(fx, t5, Mo.Pos(t1, n, Con{t18, t7}, Con{Fg.El.u{Em.Eight(a2)}, Nil{}}, base, ls, t, h22, l22, t2), t15, Mo.Cost(t9, n, z), Mo.Cost(Con{t18, t7}, n, z), Mo.Cost(t7, n, z), Pa.frag(Pc.Pl{fx, o, n, z, t1, base, ls, t, gl, pages, mem, oks}, t9, Con{t18, t7}, [Fg.as.wrap()], Con{Fg.El.w{hi, Em.Eight(a2)}, Nil{}}, h22, l22, Con{Fg.El.u{Em.Eight(a2)}, Nil{}}, h22, l22, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}), (+k = Lo.Low.code(t7, n); -t20 = C.As.code(Con{C.As.far_load{}, k}, Nil{}); -t17 = C.As.code(k, Nil{}); +vs = Fg.put(ls, t, Ps.Value(h22, l22)); +s = t2; -t19 = S.At(t1, Con{C.load.far(), t17}, Con{t10, t4}, vs, s); +y = U32.from_nat(Q.times2(3n, a2)); +v = t11; -t13 = S.At(t1, t17, Fg.Vals(Con{Fg.El.w{H.hi(v), H.lo(v)}, Nil{}}, base), vs, s); %Equal.sym(U32, Em.Eight(a2), U32.from_nat(Q.times2(3n, a2)), Ps.eight(a2, t16)) : Mo.Goes(fx, Mo.Pos(t1, n, Con{t18, t7}, Con{Fg.El.u{_}, Nil{}}, base, ls, t, h22, l22, t2), Mo.Pos(t1, n, t7, Con{Fg.El.w{H.hi(v), H.lo(v)}, Nil{}}, base, ls, t, h22, l22, t2), Con{t18, t7}, t7, n, z); R.one(fx, Fg.Pos(t1, Con{C.As.far_load{}, k}, Con{Fg.El.u{y}, Nil{}}, base, ls, t, h22, l22, s), Fg.Pos(t1, k, Con{Fg.El.w{H.hi(v), H.lo(v)}, Nil{}}, base, ls, t, h22, l22, s), Co.Cost(k, z), (%{{==} : {t19 == S.At(t1, t20, Fg.Vals(Con{Fg.El.u{U32.from_nat(Q.times2(3n, a2))}, Nil{}}, base), vs, s) : R.Cfg}} : {R.Cfg.step(fx, _) == t13 : R.Cfg}; %Equal.sym(Word(64n), H.W64(H.hi(v), H.lo(v)), v, H.eta(v)) : {R.Cfg.step(fx, t19) == S.At(t1, t17, Con{S.V(_), t4}, vs, s) : R.Cfg}; Ms.plain(fx, t1, C.load.far(), t6, t17, Con{t10, t4}, Con{S.V(t11), t4}, vs, t2, t2, {==}, labels => results => {==}, (%K.add.zero(a2) : {t6 == Ex.Wasm.Plain.ok{Con{S.V(A.Mem.word(_, Ms.Two.f(mem))), t4}, t2} : Ex.Wasm.Plain}; {\{Ms.Out: +ts => +es => +ds => +xs => +bits => (-t12 = Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, mem, oks); (%Equal.sym(Word(64n), Ex.Wasm.addr(t10), N.from(64n, Q.times2(3n, a2)), Ms.addr(Q.times2(3n, a2), t16)) : {Ex.Wasm.loaded(64n, Mm.Wasm.Mem.load(8n, A.Pages(Ms.Two.q(mem), Ms.Two.f(mem)), _, H.W64(0, 0)), w => Syn.Wasm.Value.i64{w}, t4, t12) == Ex.Wasm.Plain.ok{Con{S.V(t14), t4}, t12} : Ex.Wasm.Plain}; Equal.cong(Maybe<&2, Word(64n)>, Ex.Wasm.Plain, r => Ex.Wasm.loaded(64n, r, w => Syn.Wasm.Value.i64{w}, t4, t12), Mm.Wasm.Mem.load(8n, A.Pages(Ms.Two.q(mem), Ms.Two.f(mem)), N.from(64n, Q.times2(3n, a2)), N.from(64n, 0n)), Some{t14}, A.load.word(a2, 0n, Ms.Two.q(mem), Ms.Two.f(mem), Ms.few.fits(Ms.Two.q(mem), fq), N.fits.more(32n, 32n, Q.times2(3n, a2), t16), {==}, (%Equal.sym(Nat, Nat.add(a2, 0n), a2, K.add.zero(a2)) : A.Has(Ms.Two.q(mem), _); hq : A.Has(Ms.Two.q(mem), Nat.add(a2, 0n))))))); \{}} : @o2: Ms.Out -> {Ex.Wasm.exec.load(Syn.Wasm.Numtype.i64{}, None{}, C.arg.far(), Con{t10, t4}, Ms.St(o2, gl, pages, mem, oks)) == Ex.Wasm.Plain.ok{Con{S.V(t14), t4}, Ms.St(o2, gl, pages, mem, oks)} : Ex.Wasm.Plain}}(o) : {t6 == Ex.Wasm.Plain.ok{Con{S.V(t11), t4}, t2} : Ex.Wasm.Plain})) : {R.Cfg.step(fx, S.At(t1, t20, Fg.Vals(Con{Fg.El.u{y}, Nil{}}, base), vs, s)) == t13 : R.Cfg}))))), ih(w2))); \{}}} : @c2: Bool -> @+ec2: {Nt.Mem.has(a2, Te.pages.get(m)) == c2 : Bool} -> Do.Does(Nt.Res.word(Nt.Flat.get.if(c2, t8, a2), f), k, fx, t3, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(Nt.Mem.has(a2, Te.pages.get(m)), {==})))))); \{Nt.Wd.num: _ => rx2 => Unit{}; \{Nt.Wd.slot: _ => _ => rx2 => Unit{}; \{Nt.Wd.raw: _ => rx2 => Unit{}; \{Nt.Wd.flat: _ => _ => rx2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => rx2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @x2: Nt.Wd -> @rx2: Re.Is(n, x2, hi, lo) -> Do.Does(Nt.Res.word(Nt.Flat.get(t8, Some{x2}), f), k, fx, t3, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(x, ri); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, t1, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, t9, Nil{}, x) -> En.Code(Nt.Res.word(Nt.Flat.get(t8, Some{x}), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs)}(gx(x, ea))
    case None{}:
      Unit{}

# A write
# -------

# the word is on the stack, after the address
def set.word(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: K.Yes(Nt.Mem.has(a, Te.pages.get(m))), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(put.At(e, t, hp, ys)), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(put.At(e, t, hp, ys)), n, z)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, put.At(e, t, hp, ys), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w), ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, Te.set.flat(m, a, w), gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  +t20: Fg.El = Fg.El.w{hi, lo}
  +t18 = Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), H.W64(hi, lo)))
  +t17 = Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  +t15 = Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
  +t14: Em.Instr = Em.Instr.flat_store{}
  -t11 = Ms.Num(Q.times2(3n, a))
  +t9 = Nt.Mem.get(m, Nt.Flat.at())
  +t6 = put.At(e, t, hp, ys)
  +t22 = Em.Put.wrap(t6)
  -t4 = Fg.Vals(Nil{}, base)
  +t2 = Ms.St(o, gl, pages, mem, oks)
  +t1: S.Env = S.Env{bs, 1n, callers, cs}
  +t12 = Mo.Pos(t1, n, t6, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, base, ls, t, h, l, t2)
  +t10 = Mo.Pos(t1, n, t22, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, t2)
  +t7 = Mo.Pos(t1, n, Con{t14, ys}, Con{t20, Con{Fg.El.u{Em.Eight(a)}, Nil{}}}, base, ls, t, h2, l2, t2)
  +ar = {Fs.arrays(m, pages, max, mem, n, t17) : Sa.Arrays(t9, max, mem, n)}
  +hq = {Fs.has(t9, max, mem, n, a, ec, ar) : A.Has(Ms.Two.q(mem), a)}
  +fm = {few(fx, pages, max, t15) : A.Few(max)}
  +fq = {Fs.few(t9, max, mem, n, fm, ar) : A.Few(Ms.Two.q(mem))}
  +t13 = Ms.has.fits(Ms.Two.q(mem), a, fq, hq)
  +mem2 = {t18 : Ms.Two}
  +m2 = {Te.set.flat(m, a, w) : Sa.Wds()}
  En.go(r, k, fx, c0, t10, En.Depth(bs), q0, Mo.Cost(t22, n, z), o, n, callers, cs, pre,
    En.go(r, k, fx, t10, t12, En.Depth(bs), Mo.Cost(t22, n, z), Mo.Cost(t6, n, z), o, n, callers, cs, Pa.frag(Pc.Pl{fx, o, n, z, t1, base, ls, t, gl, pages, mem, oks}, t22, t6, [Fg.as.wrap()], Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}),
    En.go(r, k, fx, t12, t7, En.Depth(bs), Mo.Cost(t6, n, z), Mo.Cost(Con{t14, ys}, n, z), o, n, callers, cs, to,
    En.go(r, k, fx, t7, Mo.Pos.Env(bs, callers, cs, n, ys, base, ls, t, h2, l2, o, gl, pages, mem2, oks), En.Depth(bs), Mo.Cost(Con{t14, ys}, n, z), Mo.Cost(ys, n, z), o, n, callers, cs, (+k = Lo.Low.code(ys, n); -t21 = C.As.code(Con{C.As.far_store{}, k}, Nil{}); -t19 = C.As.code(k, Nil{}); +vs = Fg.put(ls, t, Ps.Value(h2, l2)); +s = t2; +y = U32.from_nat(Q.times2(3n, a)); +w = H.W64(hi, lo); -t16 = Ms.Two.far(mem, A.Mem.set(Nat.add(a, 0n), Ms.Two.f(mem), w)); -t5 = Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(w), Con{t11, t4}}, t2); -t3 = Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), w)), oks); %Equal.sym(U32, Em.Eight(a), U32.from_nat(Q.times2(3n, a)), Ps.eight(a, t13)) : Mo.Goes(fx, Mo.Pos(t1, n, Con{t14, ys}, Con{t20, Con{Fg.El.u{_}, Nil{}}}, base, ls, t, h2, l2, t2), Mo.Pos(t1, n, ys, Nil{}, base, ls, t, h2, l2, Ms.St(o, gl, pages, t18, oks)), Con{t14, ys}, ys, n, z); R.one(fx, Fg.Pos(t1, Con{C.As.far_store{}, k}, Con{t20, Con{Fg.El.u{y}, Nil{}}}, base, ls, t, h2, l2, s), Fg.Pos(t1, k, Nil{}, base, ls, t, h2, l2, t3), Co.Cost(k, z), (%{{==} : {S.At(t1, Con{C.store.far(), t19}, Con{S.V(H.W64(hi, lo)), Con{t11, t4}}, vs, s) == S.At(t1, t21, Fg.Vals(Con{t20, Con{Fg.El.u{U32.from_nat(Q.times2(3n, a))}, Nil{}}}, base), vs, s) : R.Cfg}} : {R.Cfg.step(fx, _) == S.At(t1, t19, t4, vs, t3) : R.Cfg}; Ms.plain(fx, t1, C.store.far(), t5, t19, Con{S.V(w), Con{t11, t4}}, t4, vs, t2, t3, {==}, labels => results => {==}, (%K.add.zero(a) : {t5 == Ex.Wasm.Plain.ok{t4, Ms.St(o, gl, pages, Ms.Two.far(mem, A.Mem.set(_, Ms.Two.f(mem), w)), oks)} : Ex.Wasm.Plain}; {\{Ms.Out: +ts => +es => +ds => +xs => +bits => (-t8 = Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, mem, oks); (%Equal.sym(Word(64n), Ex.Wasm.addr(t11), N.from(64n, Q.times2(3n, a)), Ms.addr(Q.times2(3n, a), t13)) : {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(Ms.Two.q(mem), Ms.Two.f(mem)), _, H.W64(0, 0), w), 1, t4, t8) == Ex.Wasm.Plain.ok{t4, Ms.St(Ms.Out{ts, es, ds, xs, bits}, gl, pages, t16, oks)} : Ex.Wasm.Plain}; (%A.store.word(a, 0n, Ms.Two.q(mem), Ms.Two.f(mem), w, Ms.few.fits(Ms.Two.q(mem), fq), N.fits.more(32n, 32n, Q.times2(3n, a), t13), {==}, (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : A.Has(Ms.Two.q(mem), _); hq : A.Has(Ms.Two.q(mem), Nat.add(a, 0n)))) : {Ex.Wasm.stored(Mm.Wasm.Mem.store(8n, A.Pages(Ms.Two.q(mem), Ms.Two.f(mem)), N.from(64n, Q.times2(3n, a)), N.from(64n, 0n), w), 1, t4, t8) == Ex.Wasm.stored(_, 1, t4, t8) : Ex.Wasm.Plain}; {==}))); \{}} : @o2: Ms.Out -> {Ex.Wasm.exec.store(None{}, C.arg.far(), Con{S.V(w), Con{t11, t4}}, Ms.St(o2, gl, pages, mem, oks)) == Ex.Wasm.Plain.ok{t4, Ms.St(o2, gl, pages, t16, oks)} : Ex.Wasm.Plain}}(o) : {t5 == Ex.Wasm.Plain.ok{t4, t3} : Ex.Wasm.Plain})) : {R.Cfg.step(fx, S.At(t1, t21, Fg.Vals(Con{t20, Con{Fg.El.u{y}, Nil{}}}, base), vs, s)) == S.At(t1, t19, t4, vs, t3) : R.Cfg}))),
    ih(mem2, h2, l2, Li.make(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Fs.ghost(m, Ms.Two.b(mem), n, Nt.Flat.sets(Te.ws.get(m), a, w), Te.pages.get(m), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)),
      Fs.within.new(m, pages, max, mem, mem2, n, Nt.Flat.sets(Te.ws.get(m), a, w), Te.pages.get(m), t17, Fs.write(t9, max, mem, n, a, w, H.W64(hi, lo), fm, Fs.has.max(t9, max, mem, n, a, hq, ar), ar, (%Equal.sym(U32, H.hi(H.W64(hi, lo)), hi, H.hi.of(hi, lo)) : Re.Is(n, w, _, H.lo(H.W64(hi, lo))); %Equal.sym(U32, H.lo(H.W64(hi, lo)), lo, H.lo.of(hi, lo)) : Re.Is(n, w, hi, _); ri : Re.Is(n, w, H.hi(H.W64(hi, lo)), H.lo(H.W64(hi, lo)))))),
      K.p2.fst(K.Yes(Nat.is_le(pages, max)), {max == Gw.Limit.pages(fx) : Nat}, t15), Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)))))))

def set.is(c: Bool, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: {Nt.Mem.has(a, Te.pages.get(m)) == c : Bool}, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(put.At(e, t, hp, ys)), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(put.At(e, t, hp, ys)), n, z)), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, put.At(e, t, hp, ys), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(c, Nt.Mem.get(m, Nt.Flat.at()), a, w), Nt.State{m, gs, pages, max, oks}), f), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  match c:
    case True{}:
      set.word(w, f(Nt.State{Te.set.flat(m, a, w), gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, hx, c0, q0, e, ys, lv, ec, pre, q, ih(Te.set.flat(m, a, w)))
    case False{}:
      Unit{}

def set.at(x: Nt.Wd, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), rx: Re.Is(n, x, hx, lx), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.wrap(put.At(e, t, hp, ys)), Con{Fg.El.w{hx, lx}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Em.Put.wrap(put.At(e, t, hp, ys)), n, z)), ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, put.At(e, t, hp, ys), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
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
      -t1 = Em.Put.wrap(put.At(e, t, hp, ys))
      set.is(Nt.Mem.has(a, Te.pages.get(m)), w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, a, hx, c0, q0, e, ys, lv, {==},
        (%Sl.low.is(n, x, hx, lx, a, rx, {==}) : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, t1, Con{Fg.El.w{hx, _}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(t1, n, z)); pre : R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, t1, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(t1, n, z))), ge(Em.Eight(a), h, l), ih)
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

def set.first(+x: Nt.Wd, +w: Nt.Wd, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), q: Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(put.At(e, t, hp, ys)), Nil{}, x), ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, put.At(e, t, hp, ys), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), Some{x}, w), Nt.State{m, gs, pages, max, oks}), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  (+hi, q1) = q
  (+lo, q2) = q1
  (ri, q3) = q2
  (+h2, q4) = q3
  (+l2, to) = q4
  set.at(x, w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, hi, lo, Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks), Mo.Cost(xs, n, z), e, ys, lv, ri, to, ge, ih)

# Ins.flat_set. a, b: the words of its two expressions; f: what comes after it
def set(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(put.At(e, t, hp, ys)), Nil{}, w), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, put.At(e, t, hp, ys), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(b, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), a, w), Nt.State{m, gs, pages, max, oks}), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a b:
    case Some{+x} Some{+w}:
      set.first(x, w, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, xs, ys, lv, gx(x, ea), ge(w, eb), ih)
    case _ None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
def grow.given(+w: Nt.Wd, +r: Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +m2: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x: U32, +hi: U32, +mem2: Ms.Two, +oks2: List<&2, Bool>, +fc: K.Yes(N.fits(32n, c)), +few: A.Few(Ms.Two.q(mem)), +rd: Fg.InLocals(t, ls),
  eq: {Gw.Grown.at(S.Env{bs, 1n, callers, cs}, Sa.code.code(ws, ys, n), Fg.put(ls, t, Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit.pages(fx)), Ex.Wasm.grants(oks), base, o, gl, c, pages, mem, oks)) == S.At(S.Env{bs, 1n, callers, cs}, Sa.code.code(ws, ys, n), Con{S.I(x), base}, Fg.put(ls, t, Ps.Value(h, l)), Ms.St(o, gl, pages, mem2, oks2)) : R.Cfg}, sg: {Bool.pick(U32, H.sign(x), 4294967295, 0) == hi : U32}, ri: Re.Is(n, w, hi, x), +lt: Sa.Yes.Len(ws, t), +lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max), pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.flat_grow{}, Sa.op.extend_s(ws, ys)}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(Con{Em.Instr.flat_grow{}, Sa.op.extend_s(ws, ys)}, n, z)), ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(r, k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> Do.Does(r, k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  -t7 = Ms.St(o, gl, pages, mem2, oks2)
  +t6 = Sa.set.Len(ws, ys)
  +t5: S.Env = S.Env{bs, 1n, callers, cs}
  +t4 = Sa.op.extend_s(ws, ys)
  -t3 = Mo.Pos(t5, n, t6, Con{Fg.El.w{hi, x}, Nil{}}, base, ls, t, h, l, t7)
  -t2 = Mo.Pos(t5, n, t4, Con{Fg.El.u{x}, Nil{}}, base, ls, t, h, l, t7)
  -t1 = Mo.Pos(t5, n, Con{Em.Instr.flat_grow{}, t4}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks))
  Il.bind.at(r, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h, l, ws, m2, gs, pages, max, oks2, hp, c0, q0, ys, w, hi, x, ri, lt, lv2, R.trans(fx, c0, t1, t3, q0, Mo.Cost(Con{Em.Instr.flat_grow{}, t4}, n, z), Mo.Cost(t6, n, z), pre, R.trans(fx, t1, t2, t3, Mo.Cost(Con{Em.Instr.flat_grow{}, t4}, n, z), Mo.Cost(t4, n, z), Mo.Cost(t6, n, z), R.one(fx, t1, t2, Mo.Cost(t4, n, z), (%eq : {R.Cfg.step(fx, t1) == _ : R.Cfg}; Gw.far_grow(fx, t5, o, gl, pages, mem, oks, c, Sa.code.code(ws, ys, n), base, Fg.put(ls, t, Ps.Value(h, l)), few, fc))), (%sg : R.Goes(fx, t2, Mo.Pos(t5, n, t6, Con{Fg.El.w{_, x}, Nil{}}, base, ls, t, h, l, t7), Mo.Cost(t4, n, z), Mo.Cost(t6, n, z)); Pa.frag(Pc.Pl{fx, o, n, z, t5, base, ls, t, gl, pages, mem2, oks2}, t4, t6, [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{x}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(x), 4294967295, 0), x}, Nil{}}, h, l, rd, {==}, {==}) : R.Goes(fx, t2, t3, Mo.Cost(t4, n, z), Mo.Cost(t6, n, z))))), ih)

# Ins.flat_grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: Sa.Yes.Len(ws, t), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, wrap.flat_grow(ws, ys), Nil{}, w), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      -t27 = K.Yes(Nat.is_le(pages, max))
      -t26 = Ms.St(o, gl, pages, mem, oks)
      +t25 = Li.regs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t24 = Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t23 = Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t22 = Li.fixed(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      -t21 = S.I(U32.from_nat(Ms.Two.q(mem)))
      +t18 = Nt.Mem.get(m, Nt.Flat.at())
      +t17 = wrap.flat_grow(ws, ys)
      +t15: Nt.Wd = Nt.Wd.num{Te.pages.get(m)}
      +t14: Em.Instr = Em.Instr.flat_grow{}
      +t13 = Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t10 = Sa.op.extend_s(ws, ys)
      +t8 = Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      -t7 = Sa.code.code(ws, ys, n)
      +t5 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t2: S.Env = S.Env{bs, 1n, callers, cs}
      +t1 = Mo.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks)
      {\{Tuple: +hi => \{Tuple: +lo => \{Tuple: ri => \{Tuple: +h22 => \{Tuple: +l22 => to => (-t6 = Mo.Pos(t2, n, t17, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h22, l22, t26); (-t3 = Fg.put(ls, t, Ps.Value(h22, l22)); {\{Nt.Wd.ptr: _ => _ => _ => _ => ri2 => Unit{}; \{Nt.Wd.ctor: _ => ri2 => Unit{}; \{Nt.Wd.odd: _ => ri2 => Unit{}; \{Nt.Wd.lab: _ => ri2 => Unit{}; \{Nt.Wd.rfl: ri2 => Unit{}; \{Nt.Wd.opq: ri2 => Unit{}; \{Nt.Wd.nil: ri2 => Unit{}; \{Nt.Wd.nat: _ => ri2 => Unit{}; \{Nt.Wd.word: _ => _ => ri2 => Unit{}; \{Nt.Wd.u32: _ => ri2 => Unit{}; \{Nt.Wd.fun: _ => ri2 => Unit{}; \{Nt.Wd.exp: _ => ri2 => Unit{}; \{Nt.Wd.none: ri2 => Unit{}; \{Nt.Wd.hdr: _ => _ => ri2 => Unit{}; \{Nt.Wd.fwd: _ => ri2 => Unit{}; \{Nt.Wd.adr: _ => ri2 => Unit{}; \{Nt.Wd.num: +c2 => (-t19 = Nat.add(c2, Ms.Two.q(mem)); (+t16 = Te.set.get(m, c2); (+t12 = Fs.ghost(m, Ms.Two.b(mem), n, Te.ws.get(m), Nat.add(c2, Te.pages.get(m)), Li.mems(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)); (-t11 = Mo.Pos(t2, n, Con{t14, t10}, Con{Fg.El.u{U32.from_nat(c2)}, Nil{}}, base, ls, t, h22, l22, t26); (+t9 = Ms.Two.b2(mem, c2); (-t4 = Nat.is_le(t19, Gw.Limit.pages(fx)); \{Tuple: +ok => (+t20 = Cm.num.fits(c2, n, ok); \{Tuple: +_ => x2 => (+ar = {Fs.arrays(m, pages, max, mem, n, t13) : Sa.Arrays(t18, max, mem, n)}; +ep = {K.p2.fst({Te.pages.get(m) == Ms.Two.q(mem) : Nat}, K.P2(K.Yes(Nat.is_le(Ms.Two.q(mem), max)), Sa.Cells(A.Pages.words(max), 0n, Te.ws.get(m), Ms.Two.f(mem), n)), ar) : {Te.pages.get(m) == Ms.Two.q(mem) : Nat}}; +fq = {Fs.few(t18, max, mem, n, few(fx, pages, max, t8), ar) : A.Few(Ms.Two.q(mem))}; {\{True: \{Con: \{True: +rest => e12 => e22 => pre2 => grow.given(t15, f(t15, Nt.State{t16, gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, t16, gs, pages, max, Con{True{}, rest}, hp, t1, Mo.Cost(xs, n, z), ys, c2, U32.from_nat(Ms.Two.q(mem)), 0, t9, rest, t20, fq, t5, (%Equal.sym(Bool, t4, True{}, e12) : {Gw.Grown.at(t2, t7, t3, Gw.Far(_, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c2, pages, mem, Con{True{}, rest})) == S.At(t2, t7, Con{t21, base}, t3, Ms.St(o, gl, pages, t9, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(t2, t7, t3, Gw.Far(True{}, Ex.Wasm.grants(Con{True{}, rest}), base, o, gl, c2, pages, mem, Con{True{}, rest})) == S.At(t2, t7, Con{t21, base}, t3, Ms.St(o, gl, pages, t9, _)) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(Ms.Two.q(mem))), False{}, Iw.pages.sign(Ms.Two.q(mem), fq)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), (%Equal.sym(Nat, Te.pages.get(m), Ms.Two.q(mem), ep) : Re.Is(n, Nt.Wd.num{_}, 0, U32.from_nat(Ms.Two.q(mem))); Iw.pages.word(Ms.Two.q(mem), fq, n)), lt, Li.make(fx, n, hp, ws, ls, t, gl, t9, t16, gs, pages, max, t24, t25, t12, Fs.within.new(m, pages, max, mem, t9, n, Te.ws.get(m), Nat.add(c2, Te.pages.get(m)), t13, Fs.grown(t18, max, mem, n, c2, e22, ar)), K.p2.fst(t27, {max == Gw.Limit.pages(fx) : Nat}, t8), t22, t23), pre2, ih(t15, t16, t9, rest)); \{False: +rest => e12 => e22 => pre2 => grow.given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, rest}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, m, gs, pages, max, Con{False{}, rest}, hp, t1, Mo.Cost(xs, n, z), ys, c2, 4294967295, 4294967295, mem, rest, t20, fq, t5, (%Equal.sym(Bool, t4, True{}, e12) : {Gw.Grown.at(t2, t7, t3, Gw.Far(_, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c2, pages, mem, Con{False{}, rest})) == S.At(t2, t7, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(t2, t7, t3, Gw.Far(True{}, Ex.Wasm.grants(Con{False{}, rest}), base, o, gl, c2, pages, mem, Con{False{}, rest})) == S.At(t2, t7, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, _)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre2, ih(Nt.Wd.none{}, m, mem, rest)); \{}}}; \{Nil: e12 => e22 => pre2 => grow.given(t15, f(t15, Nt.State{t16, gs, pages, max, Nil{}}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, t16, gs, pages, max, Nil{}, hp, t1, Mo.Cost(xs, n, z), ys, c2, U32.from_nat(Ms.Two.q(mem)), 0, t9, Nil{}, t20, fq, t5, (%Equal.sym(Bool, t4, True{}, e12) : {Gw.Grown.at(t2, t7, t3, Gw.Far(_, Ex.Wasm.grants(Nil{}), base, o, gl, c2, pages, mem, Nil{})) == S.At(t2, t7, Con{t21, base}, t3, Ms.St(o, gl, pages, t9, Nil{})) : R.Cfg}; {==}), (%Equal.sym(Bool, H.sign(U32.from_nat(Ms.Two.q(mem))), False{}, Iw.pages.sign(Ms.Two.q(mem), fq)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}), (%Equal.sym(Nat, Te.pages.get(m), Ms.Two.q(mem), ep) : Re.Is(n, Nt.Wd.num{_}, 0, U32.from_nat(Ms.Two.q(mem))); Iw.pages.word(Ms.Two.q(mem), fq, n)), lt, Li.make(fx, n, hp, ws, ls, t, gl, t9, t16, gs, pages, max, t24, t25, t12, Fs.within.new(m, pages, max, mem, t9, n, Te.ws.get(m), Nat.add(c2, Te.pages.get(m)), t13, Fs.grown(t18, max, mem, n, c2, e22, ar)), K.p2.fst(t27, {max == Gw.Limit.pages(fx) : Nat}, t8), t22, t23), pre2, ih(t15, t16, t9, Nil{})); \{}}}; \{False: +oks0 => e12 => e22 => pre2 => grow.given(Nt.Wd.none{}, f(Nt.Wd.none{}, Nt.State{m, gs, pages, max, oks0}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, m, gs, pages, max, oks0, hp, t1, Mo.Cost(xs, n, z), ys, c2, 4294967295, 4294967295, mem, oks0, t20, fq, t5, (%Equal.sym(Bool, t4, False{}, e12) : {Gw.Grown.at(t2, t7, t3, Gw.Far(_, Ex.Wasm.grants(oks0), base, o, gl, c2, pages, mem, oks0)) == S.At(t2, t7, Con{S.I(4294967295), base}, t3, Ms.St(o, gl, pages, mem, oks0)) : R.Cfg}; {==}), {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre2, ih(Nt.Wd.none{}, m, mem, oks0)); \{}}} : @in2: Bool -> @oks3: List<&2, Bool> -> @+e12: {t4 == in2 : Bool} -> @+e22: {Nat.is_le(t19, max) == in2 : Bool} -> @pre2: R.Goes(fx, t1, Mo.Pos(t2, n, Con{t14, t10}, Con{Fg.El.u{U32.from_nat(c2)}, Nil{}}, base, ls, t, h22, l22, Ms.St(o, gl, pages, mem, oks3)), Mo.Cost(xs, n, z), Mo.Cost(Con{t14, t10}, n, z)) -> Do.Does(Nt.Res.made(Nt.State.flat.grow.if(in2, c2, t18, m, gs, pages, max, oks3), f), k, fx, t1, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(Nat.is_le(Nat.add(c2, Te.pages.get(m)), max), oks, (%K.p2.snd(t27, {max == Gw.Limit.pages(fx) : Nat}, t8) : {Nat.is_le(t19, _) == Nat.is_le(Nat.add(c2, Te.pages.get(m)), max) : Bool}; %ep : {Nat.is_le(Nat.add(c2, _), max) == Nat.is_le(Nat.add(c2, Te.pages.get(m)), max) : Bool}; {==} : {t4 == Nat.is_le(Nat.add(c2, Te.pages.get(m)), max) : Bool}), (%ep : {Nat.is_le(Nat.add(c2, _), max) == Nat.is_le(Nat.add(c2, Te.pages.get(m)), max) : Bool}; {==} : {Nat.is_le(t19, max) == Nat.is_le(Nat.add(c2, Te.pages.get(m)), max) : Bool}), R.trans(fx, t1, t6, t11, Mo.Cost(xs, n, z), Mo.Cost(t17, n, z), Mo.Cost(Con{t14, t10}, n, z), to, (%x2 : R.Goes(fx, t6, Mo.Pos(t2, n, Con{t14, t10}, Con{Fg.El.u{_}, Nil{}}, base, ls, t, h22, l22, t26), Mo.Cost(t17, n, z), Mo.Cost(Con{t14, t10}, n, z)); Pa.frag(Pc.Pl{fx, o, n, z, t2, base, ls, t, gl, pages, mem, oks}, t17, Con{t14, t10}, [Fg.as.wrap()], Con{Fg.El.w{hi, lo}, Nil{}}, h22, l22, Con{Fg.El.u{lo}, Nil{}}, h22, l22, t5, {==}, {==}) : R.Goes(fx, t6, t11, Mo.Cost(t17, n, z), Mo.Cost(Con{t14, t10}, n, z)))))); \{}}); \{}})))))); \{Nt.Wd.slot: _ => _ => ri2 => Unit{}; \{Nt.Wd.raw: _ => ri2 => Unit{}; \{Nt.Wd.flat: _ => _ => ri2 => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => ri2 => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @a2: Nt.Wd -> @ri2: Re.Is(n, a2, hi, lo) -> Do.Does(Nt.Res.num(Some{a2}, c3 => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c3), f)), k, fx, t1, Nat.add(En.Depth(bs), Mo.Cost(xs, n, z)), o, n, callers, cs)}(w, ri))); \{}}; \{}}; \{}}; \{}}; \{}} : @q5: Sr.Gets(Pc.Pl{fx, o, n, z, t2, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, t17, Nil{}, w) -> En.Code(Nt.Res.num(Some{w}, c5 => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c5), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs)}(gx(w, ea))
    case None{}:
      Unit{}
