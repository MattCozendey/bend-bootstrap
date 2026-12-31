# Link: the second memory
# =======================
#
# get, set, grow: Ins.flat_get, Ins.flat_set and Ins.flat_grow do what Native says, when the code
# after them does (ih).

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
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
import ../../../../Shared/proofs/nums.bend as Nms

def few(+fx: Ex.Wasm.Fixed, +pages: Nat, +max: Nat, h: K.P2({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat})) -> A.Few(max):
  (_, e) = h
  %Equal.sym(Nat, max, Gw.Limit(Ex.Wasm.Fixed.pages(fx)), e) : A.Few(_)
  Gw.limit.few(Ex.Wasm.Fixed.pages(fx))

# A read
# ------

def GetCont(+x: En.Run, +ys: Pc.Is(), f: Nt.Wd -> Nt.Res) -> Type:
  @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_ls(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2)) -> En.Run.code(En.Run.with_ls(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2), f(w), h2, l2, ys)

# c: the address a is in the second memory. pre: the code before leaves the word of a
def get.is(c: Bool, x: En.Run, f: Nt.Wd -> Nt.Res, +h: U32, +l: U32, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))) == c : Bool},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)}), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)}))),
  ih: GetCont(x, ys, f)) -> En.Run.does(x, Nt.Res.word(Nt.Flat.get.if(c, Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), a), f), c0, q0):
  match c x:
    case False{} En.Run{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case True{} En.Run{+k, +fx, +o, +n, +z, +bs, +callers, +cs, +base, +ls, +t, +gl, +mem, +ws, +m, +gs, +pages, +max, +oks, +hp}:
      +ar = {Fs.arrays(m, pages, max, mem, n, Li.in(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : Sa.Arrays(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n)}
      +hq = {Fs.has(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, ec, ar) : A.Has(Ms.Two.q(mem), a)}
      +fm = {few(fx, pages, max, Li.most(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)) : A.Few(max)}
      +fq = {Fs.few(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, fm, ar) : A.Few(Ms.Two.q(mem))}
      +w = {Fs.At(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())), a) : Nt.Wd}
      +hi = {H.hi(A.Mem.word(a, Ms.Two.f(mem))) : U32}
      +lo = {H.lo(A.Mem.word(a, Ms.Two.f(mem))) : U32}
      +ys0 = Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)
      +ys1 = {Con{Em.Instr.flat_load{}, ys0} : Pc.Is()}
      +ys2 = Em.Put.wrap(ys1)
      Il.bind.at(f(w), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, q0, ys, w, hi, lo, Fs.read(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, Fs.has.max(Nt.Mem.get(m, Nt.Flat.at()), max, mem, n, a, hq, ar), ar), lt, lv,
        R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys2, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys0, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), q0, Mo.Cost(ys2, n, z), Mo.Cost(ys0, n, z), pre,
          R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys2, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys1, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, ys0, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(ys2, n, z), Mo.Cost(ys1, n, z), Mo.Cost(ys0, n, z),
            Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, ys2, ys1, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), {==}, {==}),
            Mo.far.load(fx, S.Env{bs, 1n, callers, cs}, n, z, base, ls, t, h, l, o, gl, pages, mem, oks, a, ys0, Nil{}, fq, hq))), ih(w))

def get.at(a: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.Res, +h: U32, +l: U32, +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), rx: Re.Is(En.Run.n(x), a, hx, lx),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)}), Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)}))),
  ih: GetCont(x, ys, f)) -> En.Run.does(x, Nt.Res.word(Nt.Flat.get(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{a}), f), c0, q0):
  +cd = Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)})
  Nv.wd.at.f(15n, Nt.Res, a, u => Nt.Res.word(Nt.Flat.get(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{u}), f), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hx, lx) -> En.Run.does(x, res, c0, q0),
    _ => _ => Unit{}, {==},
    a0 => rx0 => get.is(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))), x, f, h, l, a0, hx, c0, q0, ys, lt, lv, {==},
      (%Sl.low.is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx, a0, rx0, {==}) : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, _}, Nil{}}, h, l), q0, En.Run.cost(x, cd)); pre : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, cd))), ih))(rx)

def get.first(+a: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.Res, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), q: Sr.Gets(En.Run.pl(x), xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)}), Nil{}, a), ih: GetCont(x, ys, f)) ->
  En.Run.code(x, Nt.Res.word(Nt.Flat.get(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{a}), f), h, l, xs):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  get.at(a, x, f, h2, l2, hi, lo, En.Run.pos(x, xs, Nil{}, h, l), En.Run.cost(x, xs), ys, lt, lv, ri, to, ih)

# Ins.flat_get. a: the word of its expression; f: what comes after it
def get(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)}), Nil{}, w), ih: @+w: Nt.Wd -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem, m, gs, pages, max) -> En.Code(f(w), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(Nt.Flat.get(Nt.Mem.get(m, Nt.Flat.at()), a), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      get.first(w, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, f, h, l, xs, ys, lt, lv, gx(w, ea), ih)
    case None{}:
      Unit{}

# A write
# -------

def SetCont(+x: En.Run, +ys: Pc.Is(), f: Nt.State -> Nt.Res) -> Type:
  @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, m2)) -> En.Run.code(En.Run.with_m(x, mem2, m2), f(En.Run.state.m(x, m2)), h2, l2, ys)

# the word is on the stack, after the address
def set.word(+x: En.Run, +w: Nt.Wd, +r: Nt.Res, +h: U32, +l: U32, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: En.Run.live(x),
  +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))) == True{} : Bool},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})))),
  q: Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))}))) -> En.Run.code(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))})), r, h2, l2, ys)) -> En.Run.does(x, r, c0, q0):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +ar = {Fs.arrays(m, En.Run.pages(x), En.Run.max(x), mem, En.Run.n(x), Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)) : Sa.Arrays(fl, En.Run.max(x), mem, En.Run.n(x))}
  +hq = {Fs.has(fl, En.Run.max(x), mem, En.Run.n(x), a, ec, ar) : A.Has(Ms.Two.q(mem), a)}
  +fm = {few(En.Run.fx(x), En.Run.pages(x), En.Run.max(x), Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)) : A.Few(En.Run.max(x))}
  +fq = {Fs.few(fl, En.Run.max(x), mem, En.Run.n(x), fm, ar) : A.Few(Ms.Two.q(mem))}
  +mem2 = {Ms.Two.far(mem, A.Mem.set(a, Ms.Two.f(mem), H.W64(hi, lo))) : Ms.Two}
  +m2 = {Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(fl), a, w), Nt.Flat.pages(fl)}) : Sa.Wds()}
  +cd1 = {Con{Em.Instr.flat_store{}, ys} : Pc.Is()}
  +cd2 = Em.Exp.put(e, En.Run.at(x), cd1)
  +cd3 = Em.Put.wrap(cd2)
  En.Run.go(x, r, c0, En.Run.pos(x, cd3, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l), q0, En.Run.cost(x, cd3), pre,
    En.Run.go(x, r, En.Run.pos(x, cd3, Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l), En.Run.pos(x, cd2, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l), En.Run.cost(x, cd3), En.Run.cost(x, cd2),
      Pa.frag(En.Run.pl(x), cd3, cd2, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, En.Run.ready(x, lv), {==}, {==}),
      En.Run.go(x, r, En.Run.pos(x, cd2, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l), En.Run.pos(x, cd1, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}}, h2, l2), En.Run.cost(x, cd2), En.Run.cost(x, cd1), to,
        En.Run.go(x, r, En.Run.pos(x, cd1, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}}, h2, l2), En.Run.pos(En.Run.with_m(x, mem2, m2), ys, Nil{}, h2, l2), En.Run.cost(x, cd1), En.Run.cost(x, ys),
          Mo.far.store(En.Run.fx(x), En.Run.env(x), En.Run.n(x), En.Run.z(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), h2, l2, En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem, En.Run.oks(x), a, hi, lo, ys, Nil{}, fq, hq),
          ih(mem2, h2, l2, Li.make(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem2, m2, En.Run.gs(x), En.Run.pages(x), En.Run.max(x),
            Li.locs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
            Li.regs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
            Fs.ghost(m, Ms.Two.b(mem), En.Run.n(x), Nt.Flat.sets(Nt.Flat.ws(fl), a, w), Nt.Flat.pages(fl), Li.mems(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
            Fs.within.new(m, En.Run.pages(x), En.Run.max(x), mem, mem2, En.Run.n(x), Nt.Flat.sets(Nt.Flat.ws(fl), a, w), Nt.Flat.pages(fl), Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), Fs.write(fl, En.Run.max(x), mem, En.Run.n(x), a, w, H.W64(hi, lo), fm, Fs.has.max(fl, En.Run.max(x), mem, En.Run.n(x), a, hq, ar), ar, (%Equal.sym(U32, H.hi(H.W64(hi, lo)), hi, H.hi.of(hi, lo)) : Re.Is(En.Run.n(x), w, _, H.lo(H.W64(hi, lo))); %Equal.sym(U32, H.lo(H.W64(hi, lo)), lo, H.lo.of(hi, lo)) : Re.Is(En.Run.n(x), w, hi, _); ri : Re.Is(En.Run.n(x), w, H.hi(H.W64(hi, lo)), H.lo(H.W64(hi, lo)))))),
            K.p2.fst({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
            Li.fixed(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
            Li.shape(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)))))))

def set.is(c: Bool, +x: En.Run, +w: Nt.Wd, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +a: Nat, +hx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: En.Run.live(x),
  +ec: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))) == c : Bool},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, Em.Eight(a)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})))),
  q: Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{Em.Eight(a)}, Nil{}}, h, l, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{Em.Eight(a)}, Nil{}}, w),
  ih: SetCont(x, ys, f)) -> En.Run.does(x, Nt.Res.state(Nt.State.flat.of(Nt.Flat.set.if(c, Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), a, w), En.Run.state(x)), f), c0, q0):
  match c:
    case True{}:
      +fl = Nt.Mem.get(En.Run.m(x), Nt.Flat.at())
      +m2 = Nt.Wds.set(En.Run.m(x), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(fl), a, w), Nt.Flat.pages(fl)})
      set.word(x, w, f(En.Run.state.m(x, m2)), h, l, a, hx, c0, q0, e, ys, lv, ec, pre, q, ih(m2))
    case False{}:
      Unit{}

def set.at(a: Nt.Wd, +x: En.Run, +w: Nt.Wd, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat, +e: Nt.Exp, +ys: Pc.Is(), +lv: En.Run.live(x), rx: Re.Is(En.Run.n(x), a, hx, lx),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})), Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})))),
  ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w),
  ih: SetCont(x, ys, f)) -> En.Run.does(x, Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{a}, w), En.Run.state(x)), f), c0, q0):
  +cd = Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys}))
  Nv.wd.at.f(15n, Nt.Res, a, u => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{u}, w), En.Run.state(x)), f), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hx, lx) -> En.Run.does(x, res, c0, q0),
    _ => _ => Unit{}, {==},
    a0 => rx0 => set.is(Nt.Mem.has(a0, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))), x, w, f, h, l, a0, hx, c0, q0, e, ys, lv, {==},
      (%Sl.low.is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx, a0, rx0, {==}) : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, _}, Nil{}}, h, l), q0, En.Run.cost(x, cd)); pre : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, cd))), ge(Em.Eight(a0), h, l), ih))(rx)

def set.first(+a: Nt.Wd, +x: En.Run, +w: Nt.Wd, f: Nt.State -> Nt.Res, +h: U32, +l: U32, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x),
  q: Sr.Gets(En.Run.pl(x), xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys})), Nil{}, a),
  ge: @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w),
  ih: SetCont(x, ys, f)) -> En.Run.code(x, Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), Some{a}, w), En.Run.state(x)), f), h, l, xs):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  set.at(a, x, w, f, h2, l2, hi, lo, En.Run.pos(x, xs, Nil{}, h, l), En.Run.cost(x, xs), e, ys, lv, ri, to, ge, ih)

# Ins.flat_set. a, b: the words of its two expressions; f: what comes after it
def set(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +e: Nt.Exp, +xs: Pc.Is(), +ys: Pc.Is(), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys})), Nil{}, w), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.flat_store{}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) ->
  En.Code(Nt.Res.word(b, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.Mem.get(m, Nt.Flat.at()), a, w), Nt.State{m, gs, pages, max, oks}), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a b:
    case Some{+a0} Some{+w}:
      set.first(a0, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, w, f, h, l, e, xs, ys, lv, gx(a0, ea), ge(w, eb), ih)
    case Some{_} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case None{} None{}: Unit{}

# More pages
# ----------

def GrowCont(+x: En.Run, +ys: Pc.Is(), f: Nt.Wd -> Nt.State -> Nt.Res) -> Type:
  @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_step(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2, mem2, m2, oks2)) -> En.Run.code(En.Run.with_step(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2, mem2, m2, oks2), f(w, En.Run.state.mo(x, m2, oks2)), h2, l2, ys)

def FarEq(+x: En.Run, h: U32, l: U32, ys: Pc.Is(), c: Nat, x0: U32, mem2: Ms.Two, oks2: List<&2, Bool>) -> Data:
  {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), Ex.Wasm.grants(En.Run.oks(x)), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), En.Run.mem(x), En.Run.oks(x))) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), En.Run.n(x)), Nil{}), Con{S.I(x0), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem2, oks2)) : R.Cfg}

def grow.step(+x: En.Run, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x0: U32, +hi: U32, +mem2: Ms.Two, +oks2: List<&2, Bool>, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +few: A.Few(Ms.Two.q(En.Run.mem(x))), +rd: En.Run.live(x),
  eq: FarEq(x, h, l, ys, c, x0, mem2, oks2),
  sg: {Bool.pick(U32, H.sign(x0), 4294967295, 0) == hi : U32},
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))) ->
  R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_grow(x, mem2, En.Run.m(x), oks2), Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys), Con{Fg.El.w{hi, x0}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))):
  +ys0 = Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)
  +ys1 = Em.Put.op(Em.Opcode.extend_s{}, ys0)
  +ys2 = {Con{Em.Instr.flat_grow{}, ys1} : Pc.Is()}
  +x2 = {En.Run.with_grow(x, mem2, En.Run.m(x), oks2) : En.Run}
  R.trans(En.Run.fx(x), c0, En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, x0}, Nil{}}, h, l), q0, En.Run.cost(x, ys2), En.Run.cost(x, ys0), pre,
    R.trans(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys1, Con{Fg.El.u{x0}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, x0}, Nil{}}, h, l), En.Run.cost(x, ys2), En.Run.cost(x, ys1), En.Run.cost(x, ys0),
      R.one(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.pos(x2, ys1, Con{Fg.El.u{x0}, Nil{}}, h, l), En.Run.cost(x, ys1), Equal.trans(R.Cfg, R.Cfg.step(En.Run.fx(x), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l)), Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), Ex.Wasm.grants(En.Run.oks(x)), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), En.Run.mem(x), En.Run.oks(x))), En.Run.pos(x2, ys1, Con{Fg.El.u{x0}, Nil{}}, h, l), Gw.far_grow(En.Run.fx(x), En.Run.env(x), En.Run.o(x), En.Run.gl(x), En.Run.pages(x), En.Run.mem(x), En.Run.oks(x), c, C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), En.Run.base(x), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), few, fc), eq)),
      (%sg : R.Goes(En.Run.fx(x), En.Run.pos(x2, ys1, Con{Fg.El.u{x0}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{_, x0}, Nil{}}, h, l), En.Run.cost(x, ys1), En.Run.cost(x, ys0));
       Pa.frag(En.Run.pl(x2), ys1, ys0, [Fg.Fr.as{C.As.op{C.Op.extend{True{}}}}], Con{Fg.El.u{x0}, Nil{}}, h, l, Con{Fg.El.w{Bool.pick(U32, H.sign(x0), 4294967295, 0), x0}, Nil{}}, h, l, En.Run.ready(x, rd), {==}, {==})
       : R.Goes(En.Run.fx(x), En.Run.pos(x2, ys1, Con{Fg.El.u{x0}, Nil{}}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{hi, x0}, Nil{}}, h, l), En.Run.cost(x, ys1), En.Run.cost(x, ys0)))))

def grow.given(+x: En.Run, +w: Nt.Wd, +r: Nt.Res, +h: U32, +l: U32, +m2: Sa.Wds(), +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +x0: U32, +hi: U32, +mem2: Ms.Two, +oks2: List<&2, Bool>, +fc: {N.fits(Nms.n32(), c) == True{} : Bool}, +few: A.Few(Ms.Two.q(En.Run.mem(x))), +lv: En.Run.live(x),
  eq: FarEq(x, h, l, ys, c, x0, mem2, oks2),
  sg: {Bool.pick(U32, H.sign(x0), 4294967295, 0) == hi : U32}, ri: Re.Is(En.Run.n(x), w, hi, x0),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv2: En.Run.live(En.Run.with_grow(x, mem2, m2, oks2)),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv3: En.Run.live(En.Run.with_step(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2, mem2, m2, oks2)) -> En.Run.code(En.Run.with_step(x, Nt.Wds.snoc(En.Run.ws(x), w), ls2, mem2, m2, oks2), r, h2, l2, ys)) -> En.Run.does(x, r, c0, q0):
  Il.bind.at(r, En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem2, h, l, En.Run.ws(x), m2, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), oks2, En.Run.hp(x), c0, q0, ys, w, hi, x0, ri, lt, lv2, grow.step(x, h, l, c0, q0, ys, c, x0, hi, mem2, oks2, fc, few, lv, eq, sg, pre), ih)

def grow.live(+x: En.Run, +c: Nat, +e2: {Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), En.Run.max(x)) == True{} : Bool},
  ar: Sa.Arrays(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), En.Run.max(x), En.Run.mem(x), En.Run.n(x)), +lv: En.Run.live(x), +oks2: List<&2, Bool>) ->
  En.Run.live(En.Run.with_grow(x, Ms.Two{Ms.Two.b(En.Run.mem(x)), Nat.add(c, Ms.Two.q(En.Run.mem(x))), Ms.Two.f(En.Run.mem(x))}, Nt.Wds.set(En.Run.m(x), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())))}), oks2)):
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +mem2 = {Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)} : Ms.Two}
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +m2 = Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(fl), Nat.add(c, Nt.Flat.pages(fl))})
  Li.make(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem2, m2, En.Run.gs(x), En.Run.pages(x), En.Run.max(x),
    Li.locs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
    Li.regs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
    Fs.ghost(m, Ms.Two.b(mem), En.Run.n(x), Nt.Flat.ws(fl), Nat.add(c, Nt.Flat.pages(fl)), Li.mems(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
    Fs.within.new(m, En.Run.pages(x), En.Run.max(x), mem, mem2, En.Run.n(x), Nt.Flat.ws(fl), Nat.add(c, Nt.Flat.pages(fl)), Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), Fs.grown(fl, En.Run.max(x), mem, En.Run.n(x), c, e2, ar)),
    K.p2.fst({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
    Li.fixed(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
    Li.shape(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv))

def grow.yes(+x: En.Run, +oks0: List<&2, Bool>, +rest: List<&2, Bool>, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  +e2: {Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), En.Run.max(x)) == True{} : Bool},
  +few: A.Few(Ms.Two.q(En.Run.mem(x))), +ep: {Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())) == Ms.Two.q(En.Run.mem(x)) : Nat},
  +ar: Sa.Arrays(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), En.Run.max(x), En.Run.mem(x), En.Run.n(x)),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x),
  eq: FarEq(En.Run.with_grow(x, En.Run.mem(x), En.Run.m(x), oks0), h, l, ys, c, U32.from_nat(Ms.Two.q(En.Run.mem(x))), Ms.Two{Ms.Two.b(En.Run.mem(x)), Nat.add(c, Ms.Two.q(En.Run.mem(x))), Ms.Two.f(En.Run.mem(x))}, rest),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_grow(x, En.Run.mem(x), En.Run.m(x), oks0), Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, f(Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()))}, En.Run.state.mo(x, Nt.Wds.set(En.Run.m(x), Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())), Nat.add(c, Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())))}), rest)), c0, q0):
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +m2 = Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(fl), Nat.add(c, Nt.Flat.pages(fl))})
  +mem2 = {Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)} : Ms.Two}
  +x0 = {En.Run.with_grow(x, mem, m, oks0) : En.Run}
  grow.given(x0, Nt.Wd.num{Nt.Flat.pages(fl)}, f(Nt.Wd.num{Nt.Flat.pages(fl)}, En.Run.state.mo(x, m2, rest)), h, l, m2, c0, q0, ys, c, U32.from_nat(Ms.Two.q(mem)), 0, mem2, rest, fc, few, lv, eq,
    (%Equal.sym(Bool, H.sign(U32.from_nat(Ms.Two.q(mem))), False{}, Iw.pages.sign(Ms.Two.q(mem), few)) : {Bool.pick(U32, _, 4294967295, 0) == 0 : U32}; {==}),
    (%Equal.sym(Nat, Nt.Flat.pages(fl), Ms.Two.q(mem), ep) : Re.Is(En.Run.n(x), Nt.Wd.num{_}, 0, U32.from_nat(Ms.Two.q(mem))); Iw.pages.word(Ms.Two.q(mem), few, En.Run.n(x))),
    lt, grow.live(x0, c, e2, ar, lv, rest), pre, ih(Nt.Wd.num{Nt.Flat.pages(fl)}, m2, mem2, rest))

# in: the pages are within the limit
def grow.if(in: Bool, oks: List<&2, Bool>, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(), +c: Nat, +fc: {N.fits(Nms.n32(), c) == True{} : Bool},
  +e1: {Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))) == in : Bool},
  +e2: {Nat.is_le(Nat.add(c, Ms.Two.q(En.Run.mem(x))), En.Run.max(x)) == in : Bool},
  +few: A.Few(Ms.Two.q(En.Run.mem(x))), +ep: {Nt.Flat.pages(Nt.Mem.get(En.Run.m(x), Nt.Flat.at())) == Ms.Two.q(En.Run.mem(x)) : Nat},
  +ar: Sa.Arrays(Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), En.Run.max(x), En.Run.mem(x), En.Run.n(x)),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_grow(x, En.Run.mem(x), En.Run.m(x), oks), Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))})),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.made(Nt.State.flat.grow.if(in, c, Nt.Mem.get(En.Run.m(x), Nt.Flat.at()), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), oks), f), c0, q0):
  match in oks:
    case True{} Con{True{}, +rest}:
      +mem = En.Run.mem(x)
      +mem2 = {Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)} : Ms.Two}
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      grow.yes(x, Con{True{}, rest}, rest, f, h, l, c0, q0, ys, c, fc, e2, few, ep, ar, lt, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Con{True{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, Con{True{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem2, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(True{}, Ex.Wasm.grants(Con{True{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, Con{True{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem2, _)) : R.Cfg}; {==}), pre, ih)
    case True{} Con{False{}, +rest}:
      +mem = En.Run.mem(x)
      +m = En.Run.m(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      +x0 = {En.Run.with_grow(x, mem, m, Con{False{}, rest}) : En.Run}
      grow.given(x0, Nt.Wd.none{}, f(Nt.Wd.none{}, En.Run.state.mo(x, m, rest)), h, l, m, c0, q0, ys, c, 4294967295, 4294967295, mem, rest, fc, few, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Con{False{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, Con{False{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem, rest)) : R.Cfg}; %K.drop.zero(Bool, rest) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(True{}, Ex.Wasm.grants(Con{False{}, rest}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, Con{False{}, rest})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem, _)) : R.Cfg}; {==}),
        {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, m, mem, rest))
    case True{} Nil{}:
      +mem = En.Run.mem(x)
      +mem2 = {Ms.Two{Ms.Two.b(mem), Nat.add(c, Ms.Two.q(mem)), Ms.Two.f(mem)} : Ms.Two}
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      grow.yes(x, Nil{}, Nil{}, f, h, l, c0, q0, ys, c, fc, e2, few, ep, ar, lt, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), True{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(Nil{}), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, Nil{})) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(U32.from_nat(Ms.Two.q(mem))), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem2, Nil{})) : R.Cfg}; {==}), pre, ih)
    case False{} +oks0:
      +mem = En.Run.mem(x)
      +m = En.Run.m(x)
      +ys1 = Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))
      +x0 = {En.Run.with_grow(x, mem, m, oks0) : En.Run}
      grow.given(x0, Nt.Wd.none{}, f(Nt.Wd.none{}, En.Run.state.mo(x, m, oks0)), h, l, m, c0, q0, ys, c, 4294967295, 4294967295, mem, oks0, fc, few, lv,
        (%Equal.sym(Bool, Nat.is_le(Nat.add(c, Ms.Two.q(mem)), Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x)))), False{}, e1) : {Gw.Grown.at(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Gw.Far(_, Ex.Wasm.grants(oks0), En.Run.base(x), En.Run.o(x), En.Run.gl(x), c, En.Run.pages(x), mem, oks0)) == S.At(En.Run.env(x), C.As.code(Lo.Low.code(ys1, En.Run.n(x)), Nil{}), Con{S.I(4294967295), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), Ms.St(En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem, oks0)) : R.Cfg}; {==}),
        {==}, (({==}, Unit{}), ({==}, {==})), lt, lv, pre, ih(Nt.Wd.none{}, m, mem, oks0))

def grow.num(+x: En.Run, +c: Nat, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), Nt.Wd.num{c}, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.made(Nt.State.flat.grow(En.Run.state(x), c), f), c0, q0):
  (+ok, (_, x2)) = ri
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +ar = {Fs.arrays(m, En.Run.pages(x), En.Run.max(x), mem, En.Run.n(x), Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)) : Sa.Arrays(fl, En.Run.max(x), mem, En.Run.n(x))}
  +ep = {K.p2.fst({Nt.Flat.pages(fl) == Ms.Two.q(mem) : Nat}, K.P2({Nat.is_le(Ms.Two.q(mem), En.Run.max(x)) == True{} : Bool}, Sa.Cells(A.Pages.words(En.Run.max(x)), 0n, Nt.Flat.ws(fl), Ms.Two.f(mem), En.Run.n(x))), ar) : {Nt.Flat.pages(fl) == Ms.Two.q(mem) : Nat}}
  +fq = {Fs.few(fl, En.Run.max(x), mem, En.Run.n(x), few(En.Run.fx(x), En.Run.pages(x), En.Run.max(x), Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)), ar) : A.Few(Ms.Two.q(mem))}
  +ys2 = {Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))} : Pc.Is()}
  +ys3 = Em.Put.wrap(ys2)
  grow.if(Nat.is_le(Nat.add(c, Nt.Flat.pages(fl)), En.Run.max(x)), En.Run.oks(x), x, f, h, l, c0, q0, ys, c, Cm.num.fits(c, En.Run.n(x), ok),
    (%K.p2.snd({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)) : {Nat.is_le(Nat.add(c, Ms.Two.q(mem)), _) == Nat.is_le(Nat.add(c, Nt.Flat.pages(fl)), En.Run.max(x)) : Bool}; %ep : {Nat.is_le(Nat.add(c, _), En.Run.max(x)) == Nat.is_le(Nat.add(c, Nt.Flat.pages(fl)), En.Run.max(x)) : Bool}; {==}),
    (%ep : {Nat.is_le(Nat.add(c, _), En.Run.max(x)) == Nat.is_le(Nat.add(c, Nt.Flat.pages(fl)), En.Run.max(x)) : Bool}; {==}), fq, ep, ar, lt, lv,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), q0, En.Run.cost(x, ys3), En.Run.cost(x, ys2), pre,
      (%x2 : R.Goes(En.Run.fx(x), En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{_}, Nil{}}, h, l), En.Run.cost(x, ys3), En.Run.cost(x, ys2));
       Pa.frag(En.Run.pl(x), ys3, ys2, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.u{lo}, Nil{}}, h, l, En.Run.ready(x, lv), {==}, {==})
       : R.Goes(En.Run.fx(x), En.Run.pos(x, ys3, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.pos(x, ys2, Con{Fg.El.u{U32.from_nat(c)}, Nil{}}, h, l), En.Run.cost(x, ys3), En.Run.cost(x, ys2)))), ih)

def grow.word(a: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +c0: R.Cfg, +q0: Nat, +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), a, hi, lo),
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}))),
  ih: GrowCont(x, ys, f)) -> En.Run.does(x, Nt.Res.num(Some{a}, c => Nt.Res.made(Nt.State.flat.grow(En.Run.state(x), c), f)), c0, q0):
  Nv.wd.at.f(Nms.n16(), Nt.Res, a, u => Nt.Res.num(Some{u}, c => Nt.Res.made(Nt.State.flat.grow(En.Run.state(x), c), f)), _ => Nt.Res.wrong{},
    u => res => Re.Is(En.Run.n(x), u, hi, lo) -> En.Run.does(x, res, c0, q0),
    _ => _ => Unit{}, {==},
    c => ri0 => grow.num(x, c, f, h, l, c0, q0, ys, lt, lv, hi, lo, ri0, pre, ih))(ri)

def grow.first(+w: Nt.Wd, +x: En.Run, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(),
  +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool},
  +lv: En.Run.live(x), ih: GrowCont(x, ys, f),
  q: Sr.Gets(En.Run.pl(x), xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))}), Nil{}, w)) ->
  En.Run.code(x, Nt.Res.num(Some{w}, c => Nt.Res.made(Nt.State.flat.grow(En.Run.state(x), c), f)), h, l, xs):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  grow.word(w, x, f, h2, l2, En.Run.pos(x, xs, Nil{}, h, l), En.Run.cost(x, xs), ys, lt, lv, hi, lo, ri, to, ih)

# Ins.flat_grow. a: the word of its expression; f: what comes after it
def grow(a: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+w: Nt.Wd -> @ew: {x0 == Some{w} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))}), Nil{}, w), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+oks2: List<&2, Bool> -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(w, Nt.State{m2, gs, pages, max, oks2}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, ys)) -> En.Code(Nt.Res.num(a, c => Nt.Res.made(Nt.State.flat.grow(Nt.State{m, gs, pages, max, oks}, c), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+w}:
      grow.first(w, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, f, h, l, xs, ys, lt, lv, ih, gx(w, ea))
    case None{}:
      Unit{}

