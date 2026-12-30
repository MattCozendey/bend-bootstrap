# Link: a word, or a call that may give none
# ==========================================
#
# fix: Ins.fix does what Native says, when the code after it does (ih).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_read.bend as Sr
import ./sim_exp.bend as Se
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./ins_let.bend as Il
import ./ins_fill.bend as Ih
import ./ins_need.bend as In
import ./ins_block.bend as Ib
import ./ins_load.bend as Ld
import ./ins_call.bend as Ic
import ./ins_fn.bend as Fn
import ./ins_test.bend as It

# Helpers
# -------

def FixLab(+x: En.Run, +ys: Pc.Is()) -> En.Labels():
  Con{Ex.Wasm.Label{1n, None{}, C.As.code(Lo.Low.code(Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys), En.Run.n(x)), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, En.Run.base(x)), 0n), Nil{}}, En.Run.bs(x)}

def FixIn(+x: En.Run, +ys: Pc.Is()) -> En.Run:
  En.Run.with_bs(x, FixLab(x, ys))

def FixBase(+x: En.Run, +ys: Pc.Is()) -> Nat:
  En.Run.dcost(x, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))

def FixCont(+x: En.Run, +r: Nt.Res, +w: Nt.Wd, +ys: Pc.Is()) -> Kind(&1):
  @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), Nt.Wds.snoc(En.Run.ws(x), w), ls2, En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x)) -> En.Run.code(En.Run.with_ls(x, En.Run.ws(x), ls2), r, h2, l2, ys)

def FixGlCont(+x: En.Run, +r: Nt.Res, +w: Nt.Wd, +ys: Pc.Is()) -> Kind(&1):
  @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.whole(En.Run.hp(x)), Nt.Wds.snoc(En.Run.ws(x), w), ls2, En.Run.t(x), gl2, En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x)) -> En.Code(r, En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), ls2, En.Run.t(x), gl2, En.Run.mem(x), h2, l2, En.Run.pages(x), En.Run.oks(x), ys)

def FixCallCont(+x: En.Run, +d: Nt.Ins, +fs: List<&2, Nt.Fun>, +ys: Pc.Is()) -> Kind(&1):
  @+w: Nt.Wd -> @+m3: Sa.Wds() -> @+gs3: Sa.Wds() -> @+pages3: Nat -> @+max3: Nat -> @+oks3: List<&2, Bool> -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> @+ls3: Pc.Values() -> @+h3: U32 -> @+l3: U32 -> @+lv3: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.whole(En.Run.hp(x)), Nt.Wds.snoc(En.Run.ws(x), w), ls3, En.Run.t(x), gl3, mem3, m3, gs3, pages3, max3) -> En.Code(Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), cs3, En.Run.base(x), ls3, En.Run.t(x), gl3, mem3, h3, l3, pages3, oks3, ys)

# The end of a block
# ------------------

# the word w goes on to the code after it, which binds it
def join(+r: Nt.Res, +x: En.Run, +h: U32, +l: U32, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), w, hi, lo), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x), ih: FixCont(x, r, w, ys)) ->
  Do.Does(r, En.Run.k(x), En.Run.fx(x), En.Run.pos(FixIn(x, ys), Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, h, l), Nat.add(FixBase(x, ys), Mo.Cost(Nil{}, En.Run.n(x), En.Run.z(x))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  +p1 = En.Run.pos(FixIn(x, ys), Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, h, l)
  +cd = Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)
  +p2 = En.Run.pos(x, cd, Con{Fg.El.w{hi, lo}, Nil{}}, h, l)
  +b0 = FixBase(x, ys)
  Do.step(r, En.Run.k(x), En.Run.fx(x), p1, p2, Nat.add(b0, 1n), b0, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x),
    (%K.add.comm(1n, b0) : R.Goes(En.Run.fx(x), p1, p2, _, b0); R.one(En.Run.fx(x), p1, p2, b0, S.end(En.Run.fx(x), En.Run.env(x), 1n, Nat.sub(List.length(&2, Sx.Wasm.Value, En.Run.base(x)), 0n), C.As.code(Lo.Low.code(cd, En.Run.n(x)), Nil{}), Con{Ps.Value(hi, lo), En.Run.base(x)}, Fg.put(En.Run.ls(x), En.Run.t(x), Ps.Value(h, l)), En.Run.st(x))) : R.Goes(En.Run.fx(x), p1, p2, Nat.add(b0, 1n), b0)),
    Il.bind.at(r, En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), p2, En.Run.cost(x, cd), ys, w, hi, lo, ri, lt, lv, R.here(En.Run.fx(x), p2, En.Run.cost(x, cd)), ih))

# The branch of a word
# --------------------

def word.last(+r: Nt.Res, +x: En.Run, +h: U32, +l: U32, +a: Nt.Exp, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, ri: Re.Is(En.Run.n(x), w, hi, lo), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +c0: R.Cfg,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(FixIn(x, ys), Em.Hp.fill(En.Run.hp(x), Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{}))), En.Run.cost(x, Em.Hp.fill(En.Run.hp(x), Nil{}))),
  ih: FixGlCont(x, r, w, ys),
  q: Ih.Filled(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), hi, lo, Nil{})) ->
  Do.Does(r, En.Run.k(x), En.Run.fx(x), c0, Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  (+gl2, (+ls2, (+h2, (+l2, (lv2, to))))) = q
  +x2 = {En.Run.with_hp(En.Run.with_gl(En.Run.with_ls(x, En.Run.ws(x), ls2), gl2), Em.Hp.whole(En.Run.hp(x))) : En.Run}
  +p1 = En.Run.pos(FixIn(x, ys), Em.Hp.fill(En.Run.hp(x), Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, h, l)
  +p2 = En.Run.pos(FixIn(x2, ys), Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, h2, l2)
  En.go(r, En.Run.k(x), En.Run.fx(x), c0, p2, FixBase(x, ys), En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{}))), 1n, En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x),
    R.trans(En.Run.fx(x), c0, p1, p2, En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{}))), En.Run.cost(x, Em.Hp.fill(En.Run.hp(x), Nil{})), 1n, pre, to),
    join(r, x2, h2, l2, ys, w, hi, lo, ri, lt, lv2, ih(gl2)))

def word.of(+w: Nt.Wd, +r: Nt.Res, +x: En.Run, +h: U32, +l: U32, +a: Nt.Exp, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x),
  q: Sr.Gets(En.Run.pl(FixIn(x, ys)), Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})), Nil{}, h, l, Em.Hp.fill(En.Run.hp(x), Nil{}), Nil{}, w),
  ih: FixGlCont(x, r, w, ys)) ->
  Do.Does(r, En.Run.k(x), En.Run.fx(x), En.Run.pos(FixIn(x, ys), Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})), Nil{}, h, l), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  (+hi, (+lo, (ri, (+h2, (+l2, to))))) = q
  word.last(r, x, h2, l2, a, ys, w, hi, lo, ri, lt, En.Run.pos(FixIn(x, ys), Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})), Nil{}, h, l), to, ih,
    Ih.fill(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h2, l2, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), hi, lo, Nil{}, lv))

# e: the word of the expression a, which the code binds
def word(e: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Nt.Res, +x: En.Run, +h: U32, +l: U32, +a: Nt.Exp, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +g: La.Labs(a, En.Run.n(x)), +v: {Nt.Exp.is_valid(a, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +ee: {Nt.Exp.run(a, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)) == e : Maybe<&2, Nt.Wd>}, +lv: En.Run.live(x), ih: @+w: Nt.Wd -> FixGlCont(x, f(w), w, ys)) ->
  Do.Does(Nt.Res.word(e, f), En.Run.k(x), En.Run.fx(x), En.Run.pos(FixIn(x, ys), Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})), Nil{}, h, l), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Exp.put(a, En.Run.at(x), Em.Hp.fill(En.Run.hp(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match e:
    case Some{+w}:
      word.of(w, f(w), x, h, l, a, ys, lt, lv,
        Se.exp(a, En.Run.pl(FixIn(x, ys)), Em.Hp.fill(En.Run.hp(x), Nil{}), Nil{}, h, l, w, En.Run.ready(x, lv), md, En.Run.hp(x), En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.few(x, lv), Li.sees(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(FixIn(x, ys)), En.Run.base(x), En.Run.oks(x), lv), g, v, ee), ih(w))
    case None{}:
      Unit{}

# The branch of a call
# --------------------

def loaded(+d: Nt.Ins, +fs: List<&2, Nt.Fun>, +x: En.Run, +h: U32, +l: U32, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, +ri: Re.Is(En.Run.n(x), w, hi, lo), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.state(x)),
  ih: FixCont(En.Run.with_hp(x, Em.Hp.whole(En.Run.hp(x))), Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w), En.Run.state(x), fs), w, ys),
  q: Ld.Loaded(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), Con{Fg.El.w{hi, lo}, Nil{}}, Em.Need.put(En.Run.t(x), Nil{}))) ->
  Do.Does(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, En.Run.state(x), w2 => s2 => Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), En.Run.k(x), En.Run.fx(x), En.Run.pos(FixIn(x, ys), Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})), Con{Fg.El.w{hi, lo}, Nil{}}, h, l), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  (+ls2, (+h2, (+l2, (+lv2, to)))) = q
  +x2 = {En.Run.with_hp(En.Run.with_ls(x, En.Run.ws(x), ls2), Em.Hp.whole(En.Run.hp(x))) : En.Run}
  +p1 = En.Run.pos(FixIn(x, ys), Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})), Con{Fg.El.w{hi, lo}, Nil{}}, h, l)
  +p2 = En.Run.pos(FixIn(x2, ys), Em.Need.put(En.Run.t(x), Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, h2, l2)
  Do.step(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, En.Run.state(x), w2 => s2 => Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), En.Run.k(x), En.Run.fx(x), p1, p2, Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})))), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Need.put(En.Run.t(x), Nil{}))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x),
    R.more(En.Run.fx(x), p1, p2, En.Run.cost(x, Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{}))), En.Run.cost(x, Em.Need.put(En.Run.t(x), Nil{})), FixBase(x, ys), to),
    In.need(Nt.Test.run(Nt.Test.none{}, w, w), w, w2 => s2 => Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs), En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), ls2, En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h2, l2, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), Em.Hp.whole(En.Run.hp(x)), FixBase(x, ys), hi, lo, ri, md, lv2, Ld.glob.regs(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), gb), {==},
      join(Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w), En.Run.state(x), fs), x2, hi, lo, ys, w, hi, lo, ri, lt, lv2, ih)))

# after the call: the word none ends this function too
def state(s: Nt.State, +d: Nt.Ins, +fs: List<&2, Nt.Fun>, +x: En.Run, +h: U32, +l: U32, +ys: Pc.Is(), +w: Nt.Wd, +hi: U32, +lo: U32, +ri: Re.Is(En.Run.n(x), w, hi, lo), a: Sa.Locs(En.Run.ws(x), En.Run.ls(x), En.Run.n(x)), +sh: Li.Shape(En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x)), +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gb: Do.Glob(En.Run.fx(x), En.Run.n(x), En.Run.gl(x), En.Run.mem(x), s), ih: FixCallCont(x, d, fs, ys)) ->
  Do.Does(Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, w2 => s2 => Nt.Ins.run(En.Run.k(x), d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), En.Run.k(x), En.Run.fx(x), Mo.Pos(En.Run.env(FixIn(x, ys)), En.Run.n(x), Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})), Con{Fg.El.w{hi, lo}, Nil{}}, En.Run.base(x), En.Run.ls(x), En.Run.t(x), h, l, Do.Store(En.Run.o(x), En.Run.gl(x), En.Run.mem(x), s)), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Hp.load(En.Run.hp(x), Em.Need.put(En.Run.t(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  match s:
    case Nt.State{+m3, +gs3, +pages3, +max3, +oks3}:
      +x3 = {En.Run{En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.ws(x), m3, gs3, pages3, max3, oks3, En.Run.hp(x)} : En.Run}
      loaded(d, fs, x3, h, l, ys, w, hi, lo, ri, lt, md, gb, ih(w, m3, gs3, pages3, max3, oks3, En.Run.gl(x), En.Run.mem(x), En.Run.cs(x)),
        Ld.load(En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), m3, gs3, pages3, max3, oks3, En.Run.hp(x), Con{Fg.El.w{hi, lo}, Nil{}}, Em.Need.put(En.Run.t(x), Nil{}), a, sh, gb))

def need.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res) -> {Nt.Res.need(r, f) == Nt.Res.then(r, w => s => Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f)) : Nt.Res}:
  match r:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def asks(+es: List<&2, Nt.Exp>, +u: Nat, +d: Nt.Ins, +p: Nat, +x: En.Run, +h: U32, +l: U32, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ys: Pc.Is(), calls: Ic.Calls(p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +wo: Wl.World(fs, En.Run.fx(x), En.Run.o(x), En.Run.n(x), fs, ds), +md: Nu.Made(En.Run.n(x)), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +lv: En.Run.live(x), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, En.Run.callers(x))), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, En.Run.n(x), En.Run.z(x)),
  ih: FixCallCont(En.Run{1n+p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x)}, d, fs, ys)) ->
  Do.Does(Nt.Res.words(Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)), +us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => Nt.Res.need(Nt.Ins.run(p, c, us, En.Run.state(x), fs), w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)))), 1n+p, En.Run.fx(x), En.Run.pos(FixIn(x, ys), Em.Call.put(u, es, En.Run.at(x), Em.Need.put(En.Run.t(x), Nil{})), Nil{}, h, l), Nat.add(FixBase(x, ys), En.Run.cost(x, Em.Call.put(u, es, En.Run.at(x), Em.Need.put(En.Run.t(x), Nil{})))), En.Run.o(x), En.Run.n(x), En.Run.callers(x), En.Run.cs(x)):
  Fn.run(Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)), es, +w1 => s1 => Nt.Res.need.if(Nt.Test.run(Nt.Test.none{}, w1, w1), w1, s1, w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), r => Nt.Res.need(r, w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), r => need.then(r, w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(En.Run.ws(x), w2), s2, fs)), p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), FixLab(x, ys), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), h, l, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x), u, fs, ds, Em.Need.put(En.Run.t(x), Nil{}), FixBase(x, ys), calls, wo, md, g, v, {==}, lv, dep, lz,
    w => s => hi => lo => h3 => l3 => gl3 => mem3 => cs3 => ri => hg => state(s, d, fs, En.Run{1n+p, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), cs3, En.Run.base(x), En.Run.ls(x), En.Run.t(x), gl3, mem3, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), En.Run.oks(x), En.Run.hp(x)}, h3, l3, ys, w, hi, lo, ri, Li.locs(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), Li.shape(En.Run.fx(x), En.Run.n(x), En.Run.hp(x), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x), lv), lt, md, hg, ih))

# Ins.fix
# -------

# with no fuel for the call
def last(+q: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +fs: List<&2, Nt.Fun>, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gt: Wl.Test.labs(q, x, y, n), +vt: {(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))) == True{} : Bool}, +ga: La.Labs(a, n), +va: {Nt.Exp.is_valid(a, Sa.Len(ws)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), ih1: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 0n, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.fix(Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)), Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.more{}), 0n, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{Em.Exp.put(a, Em.At{t, hp}, Em.Hp.fill(hp, Nil{})), Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)})):
  +r0 = {En.Run{0n, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
  +b1 = Em.Exp.put(a, Em.At{t, hp}, Em.Hp.fill(hp, Nil{}))
  +b2 = Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))
  +tail = Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)
  +ts = Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages))
  Ib.if(ts, ts, {==}, Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.more{}, 0n, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{b1, b2}, tail}), b1, b2, tail,
    c => ec => It.test(q, x, y, Con{Em.Instr.if{b1, b2}, tail}, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c, md, gt, vt, lv, ec),
    h2 => l2 => word(Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), r0, h2, l2, a, ys, lt, md, ga, va, {==}, lv, ih1),
    h2 => l2 => Inr{{==}})

def fix(+q: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ys: Pc.Is(), calls: Ic.Calls(p, fx, o, n, fs, ds), +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +gt: Wl.Test.labs(q, x, y, n), +vt: {(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))) == True{} : Bool}, +ga: La.Labs(a, n), +va: {Nt.Exp.is_valid(a, Sa.Len(ws)) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +dep: {Nat.is_le(Nat.add(Nt.Fn.depth(Nt.Fn.rt{u}, ds), 2n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames()) == True{} : Bool}, lz: Fn.Costs(p, fs, n, z), ih1: @+w: Nt.Wd -> @+gl2: Pc.Values() -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls2, t, gl2, mem, m, gs, pages, max) -> En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, z, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, ys), ih2: @+w: Nt.Wd -> @+m3: Sa.Wds() -> @+gs3: Sa.Wds() -> @+pages3: Nat -> @+max3: Nat -> @+oks3: List<&2, Bool> -> @+gl3: Pc.Values() -> @+mem3: Ms.Two -> @+cs3: Do.Asks() -> @+ls3: Pc.Values() -> @+h3: U32 -> @+l3: U32 -> @+lv3: Li.Live(fx, n, Em.Hp.whole(hp), Nt.Wds.snoc(ws, w), ls3, t, gl3, mem3, m3, gs3, pages3, max3) -> En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, z, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, ys)) -> En.Code(Nt.Res.fix(Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)), Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.words(Nt.Exp.runs(es, ws, m, gs, pages), +us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => Nt.Res.need(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w2), s2, fs))))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{Em.Exp.put(a, Em.At{t, hp}, Em.Hp.fill(hp, Nil{})), Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)})):
  +r0 = {En.Run{1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp} : En.Run}
  +b1 = Em.Exp.put(a, Em.At{t, hp}, Em.Hp.fill(hp, Nil{}))
  +b2 = Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))
  +tail = Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)
  +ts = Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages))
  Ib.if(ts, ts, {==}, Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), u0 => Nt.Res.words(Nt.Exp.runs(es, ws, m, gs, pages), +us => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, us)), c => Nt.Res.need(Nt.Ins.run(p, c, us, Nt.State{m, gs, pages, max, oks}, fs), w2 => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w2), s2, fs)))), 1n+p, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{b1, b2}, tail}), b1, b2, tail,
    c => ec => It.test(q, x, y, Con{Em.Instr.if{b1, b2}, tail}, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c, md, gt, vt, lv, ec),
    h2 => l2 => word(Nt.Exp.run(a, ws, m, gs, pages), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), r0, h2, l2, a, ys, lt, md, ga, va, {==}, lv, ih1),
    h2 => l2 => asks(es, u, d, p, r0, h2, l2, fs, ds, ys, calls, wo, md, g, v, lt, lv, dep, lz, ih2))
