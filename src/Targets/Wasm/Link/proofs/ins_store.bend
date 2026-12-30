# Link: a write of a word
# =======================
#
# store: Ins.store does what Native says, when the code after it does (ih).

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

# A word
# ------

def mems.store(+m: Sa.Wds(), +a0: Nat, +i: Nat, +pages: Nat, +mem: Mm.Wasm.Bytes(), +w: Nt.Wd, +hi: U32, +lo: U32, -n: Nu.Nums, +few: A.Few(pages), +has: A.Has(pages, Nat.add(a0, i)), +q: Sa.InMem(m, 0n, pages), h: Sa.Mems(m, 0n, mem, n), ri: Re.Is(n, w, hi, lo)) ->
  Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(Nat.add(a0, i), mem, H.W64(hi, lo)), n):
  %K.add.comm(i, a0) : Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(_, mem, H.W64(hi, lo)), n)
  %K.add.zero(Nat.add(i, a0)) : Sa.Mems(Nt.Wds.set(m, Nat.add(i, a0), w), 0n, A.Mem.set(_, mem, H.W64(hi, lo)), n)
  Sa.mems.set(m, Nat.add(i, a0), 0n, pages, mem, w, H.W64(hi, lo), n, few,
    (%Equal.sym(Nat, Nat.add(Nat.add(i, a0), 0n), Nat.add(a0, i), Equal.trans(Nat, Nat.add(Nat.add(i, a0), 0n), Nat.add(i, a0), Nat.add(a0, i), K.add.zero(Nat.add(i, a0)), K.add.comm(i, a0))) : A.Has(pages, _); has : A.Has(pages, Nat.add(Nat.add(i, a0), 0n))),
    q, h, (%Equal.sym(U32, H.hi(H.W64(hi, lo)), hi, H.hi.of(hi, lo)) : Re.Is(n, w, _, H.lo(H.W64(hi, lo))); %Equal.sym(U32, H.lo(H.W64(hi, lo)), lo, H.lo.of(hi, lo)) : Re.Is(n, w, hi, _); ri : Re.Is(n, w, H.hi(H.W64(hi, lo)), H.lo(H.W64(hi, lo)))))

def StoreCont(+x: En.Run, +ys: Pc.Is(), f: Nt.State -> Nt.Res) -> Type:
  @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, m2)) -> En.Run.code(En.Run.with_m(x, mem2, m2), f(En.Run.state.m(x, m2)), h2, l2, ys)

def ValGet(+x: En.Run, -y0: Maybe<&2, Nt.Wd>, +i: Nat, +e: Nt.Exp, +ys: Pc.Is()) -> Type:
  @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{y}, Nil{}}, w)

# the word is on the stack, after the address
def store.word(+x: En.Run, +a0: Nat, +i: Nat, +w: Nt.Wd, +r: Nt.Res, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x), +has: A.Has(En.Run.pages(x), Nat.add(a0, i)), +ne: {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool},
  q: Sr.Gets(En.Run.pl(x), xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w))) -> En.Run.code(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w)), r, h2, l2, ys)) -> En.Run.does(x, r, En.Run.pos(x, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l), En.Run.cost(x, xs)):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  +zs = {Con{Em.Instr.store{Em.Eight(i)}, ys} : Pc.Is()}
  +few = En.Run.few(x, lv)
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +mem2 = {Ms.Mem.set(Nat.add(a0, i), mem, H.W64(hi, lo)) : Ms.Two}
  +m2 = Nt.Wds.set(m, Nat.add(i, a0), w)
  En.Run.go(x, r, En.Run.pos(x, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l), En.Run.pos(x, zs, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}}, h2, l2), En.Run.cost(x, xs), En.Run.cost(x, zs), to,
    En.Run.go(x, r, En.Run.pos(x, zs, Con{Fg.El.w{hi, lo}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}}, h2, l2), En.Run.pos(En.Run.with_m(x, mem2, m2), ys, Nil{}, h2, l2), En.Run.cost(x, zs), En.Run.cost(x, ys),
      Mo.store(En.Run.fx(x), En.Run.env(x), En.Run.n(x), En.Run.z(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), h2, l2, En.Run.o(x), En.Run.gl(x), En.Run.pages(x), mem, En.Run.oks(x), a0, i, hi, lo, ys, Nil{}, few, has),
      ih(mem2, h2, l2, Li.make(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem2, m2, En.Run.gs(x), En.Run.pages(x), En.Run.max(x),
        Li.locs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
        Li.regs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
        mems.store(m, a0, i, En.Run.pages(x), Ms.Two.b(mem), w, hi, lo, En.Run.n(x), few, has, Li.in.first(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), Li.mems(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), ri),
        Wr.within.set(m, Nat.add(i, a0), w, En.Run.pages(x), En.Run.max(x), mem, A.Mem.set(Nat.add(a0, i), Ms.Two.b(mem), H.W64(hi, lo)), En.Run.n(x), (%K.add.comm(a0, i) : A.Has(En.Run.pages(x), _); has : A.Has(En.Run.pages(x), Nat.add(i, a0))), ne, Li.in(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
        K.p2.fst({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)),
        Li.fixed(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv),
        Li.shape(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), mem, m, En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv)))))

# the code before (pre) leaves the word hx, lx
def store.wrap(+x: En.Run, +w: Nt.Wd, +r: Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +hx: U32, +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})))),
  +has: A.Has(En.Run.pages(x), Nat.add(a0, i)), +ne: {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool},
  ge: @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w))) -> En.Run.code(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w)), r, h2, l2, ys)) -> En.Run.does(x, r, c0, q0):
  +xs = {Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys}) : Pc.Is()}
  +xs0 = Em.Put.wrap(xs)
  En.Run.go(x, r, c0, En.Run.pos(x, xs0, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, xs0), pre,
    En.Run.go(x, r, En.Run.pos(x, xs0, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), En.Run.pos(x, xs, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l), En.Run.cost(x, xs0), En.Run.cost(x, xs),
      Pa.frag(En.Run.pl(x), xs0, xs, [Fg.Fr.as{C.As.op{C.Op.wrap{}}}], Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h, l, En.Run.ready(x, lv), {==}, {==}),
      store.word(x, a0, i, w, r, h, l, xs, ys, lv, has, ne, ge(h, l), ih)))

def store.is(c: Bool, +x: En.Run, +w: Nt.Wd, f: Nt.State -> Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +hx: U32, +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})))),
  +ec: {(Nt.Mem.has(Nat.add(i, a0), En.Run.pages(x)) && Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()))) == c : Bool},
  ge: @+h2: U32 -> @+l2: U32 -> Sr.Gets(En.Run.pl(x), Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{Em.Eight(a0)}, Nil{}}, w),
  ih: @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: En.Run.live(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w))) -> En.Run.code(En.Run.with_m(x, mem2, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w)), f(En.Run.state.m(x, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w))), h2, l2, ys)) ->
  En.Run.does(x, Nt.Res.state(Nt.State.store.if(c, Nat.add(i, a0), w, En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x)), f), c0, q0):
  match c:
    case True{}:
      +p = En.Run.pages(x)
      +has = {(%K.add.comm(i, a0) : A.Has(p, _); (%Sr.has.eq(Nat.add(i, a0), p) : {_ == True{} : Bool}; K.and.l(Nt.Mem.has(Nat.add(i, a0), p), Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), ec) : A.Has(p, Nat.add(i, a0))) : A.Has(p, Nat.add(a0, i))) : A.Has(p, Nat.add(a0, i))}
      +ne = {Wr.not.true(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()), K.and.r(Nt.Mem.has(Nat.add(i, a0), p), Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), ec)) : {Nat.is_eq(Nat.add(i, a0), Nt.Flat.at()) == False{} : Bool}}
      store.wrap(x, w, f(En.Run.state.m(x, Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w))), a0, i, e, h, l, ys, lv, hx, c0, q0, pre, has, ne, ge, ih)
    case False{}:
      Unit{}

# the code of the address is before that of the word. b: what Native gives for the word
def store.adr(b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +x: En.Run, f: Nt.State -> Nt.Res, +a0: Nat, +i: Nat, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +hx: U32, +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})))),
  ge: ValGet(x, y0, i, e, ys), ih: StoreCont(x, ys, f)) ->
  En.Run.does(x, Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(En.Run.state(x), Nat.add(i, a0), w), f)), c0, q0):
  match b:
    case Some{+w}:
      store.is(Nt.Mem.has(Nat.add(i, a0), En.Run.pages(x)) && Bool.not(Nat.is_eq(Nat.add(i, a0), Nt.Flat.at())), x, w, f, a0, i, e, h, l, ys, lv, hx, c0, q0, pre, {==}, ge(w, eb, Em.Eight(a0)), ih(Nt.Wds.set(En.Run.m(x), Nat.add(i, a0), w)))
    case None{}:
      Unit{}

# the word xw is the address, or a pointer
def store.at(xw: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +x: En.Run, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +h: U32, +l: U32, +ys: Pc.Is(), +lv: En.Run.live(x), +hx: U32, +lx: U32, +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})), Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})))),
  rx: Re.Is(En.Run.n(x), xw, hx, lx), ge: ValGet(x, y0, i, e, ys), ih: StoreCont(x, ys, f)) ->
  En.Run.does(x, Nt.Res.adr(Nt.Wd.plus(Some{xw}, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(En.Run.state(x), j, w), f))), c0, q0):
  +cd = Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys}))
  Nv.wd.at.f2(0n, 15n, Maybe<&2, Nat>, xw, u => Nt.Wd.plus(Some{u}, i), _ => None{},
    u => r => Re.Is(En.Run.n(x), u, hx, lx) -> R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, lx}, Nil{}}, h, l), q0, En.Run.cost(x, cd)) -> ValGet(x, y0, i, e, ys) -> (@f0: (Nt.State -> Nt.Res) -> StoreCont(x, ys, f0) -> En.Run.does(x, Nt.Res.adr(r, j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(En.Run.state(x), j, w), f0))), c0, q0)),
    _ => _ => _ => _ => _ => _ => Unit{}, {==},
    t0 => d0 => a0 => u0 => rx0 => pre0 => ge0 => f0 => ih0 => store.adr(b, y0, eb, x, f0, a0, i, e, h, l, ys, lv, hx, c0, q0,
      (%Sl.low.is(En.Run.n(x), Nt.Wd.ptr{t0, d0, a0, u0}, hx, lx, a0, rx0, Ot.cell.lo(t0, d0, a0, u0, En.Run.n(x))) : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, _}, Nil{}}, h, l), q0, En.Run.cost(x, cd)); pre0 : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, cd))), ge0, ih0),
    a0 => rx0 => pre0 => ge0 => f0 => ih0 => store.adr(b, y0, eb, x, f0, a0, i, e, h, l, ys, lv, hx, c0, q0,
      (%Sl.low.is(En.Run.n(x), Nt.Wd.adr{a0}, hx, lx, a0, rx0, {==}) : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, _}, Nil{}}, h, l), q0, En.Run.cost(x, cd)); pre0 : R.Goes(En.Run.fx(x), c0, En.Run.pos(x, cd, Con{Fg.El.w{hx, Em.Eight(a0)}, Nil{}}, h, l), q0, En.Run.cost(x, cd))), ge0, ih0))(rx, pre, ge, f, ih)

def store.first(+xw: Nt.Wd, +b: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, +x: En.Run, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +h: U32, +l: U32, +xs: Pc.Is(), +ys: Pc.Is(), +lv: En.Run.live(x),
  q: Sr.Gets(En.Run.pl(x), xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, En.Run.at(x), Con{Em.Instr.store{Em.Eight(i)}, ys})), Nil{}, xw),
  ge: ValGet(x, y0, i, e, ys), ih: StoreCont(x, ys, f)) ->
  En.Run.code(x, Nt.Res.adr(Nt.Wd.plus(Some{xw}, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(En.Run.state(x), j, w), f))), h, l, xs):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  store.at(xw, b, y0, eb, x, f, i, e, h2, l2, ys, lv, hi, lo, En.Run.pos(x, xs, Nil{}, h, l), En.Run.cost(x, xs), to, ri, ge, ih)

# Ins.store. a, b: the words of its two expressions; f: what comes after it
def store(a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, -x0: Maybe<&2, Nt.Wd>, -y0: Maybe<&2, Nt.Wd>, +ea: {x0 == a : Maybe<&2, Nt.Wd>}, +eb: {y0 == b : Maybe<&2, Nt.Wd>}, f: Nt.State -> Nt.Res, +i: Nat, +e: Nt.Exp, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +xs: Pc.Is(), +ys: Pc.Is(), +tl: En.Blocks(bs), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), gx: @+x: Nt.Wd -> @ex: {x0 == Some{x} : Maybe<&2, Nt.Wd>} -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, xs, Nil{}, h, l, Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys})), Nil{}, x), ge: @+w: Nt.Wd -> @ew: {y0 == Some{w} : Maybe<&2, Nt.Wd>} -> @+y: U32 -> @+h2: U32 -> @+l2: U32 -> Sr.Gets(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, ys}), Con{Fg.El.u{y}, Nil{}}, h2, l2, Con{Em.Instr.store{Em.Eight(i)}, ys}, Con{Fg.El.u{y}, Nil{}}, w), ih: @+m2: Sa.Wds() -> @+mem2: Ms.Two -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, hp, ws, ls, t, gl, mem2, m2, gs, pages, max) -> En.Code(f(Nt.State{m2, gs, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.adr(Nt.Wd.plus(a, i), j => Nt.Res.word(b, w => Nt.Res.state(Nt.State.store(Nt.State{m, gs, pages, max, oks}, j, w), f))), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, xs):
  match a:
    case Some{+xw}:
      store.first(xw, b, y0, eb, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, f, i, e, h, l, xs, ys, lv, gx(xw, ea), ge, ih)
    case None{}:
      Unit{}
