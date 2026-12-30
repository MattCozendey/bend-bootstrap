# Link: a new cell
# ================
#
# cell: Ins.cell does what Native says, when the code after it does (ih).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/grow.bend as Gw
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_op.bend as Op
import ./world.bend as Wl
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./new_mem.bend as Nm
import ./writes.bend as Wr
import ./new_args.bend as Ar
import ./new_stores.bend as St
import ./new_seen.bend as Ns
import ./new_word.bend as Nw
import ./ins_room.bend as Ir
import ./ins_let.bend as Il
import ./ins_exps.bend as Ie
import ./cells.bend as Ce
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Shared/proofs/double.bend as Dou

# Facts
# -----

# the pointer is a word of a run
def held(y: Nt.Cell, +us: Sa.Wds(), +n: Nu.Nums, g: La.Cell.labs(n, y), ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}) -> Re.Held(n, y):
  match y:
    case Nt.Cell.ctor{+k, +m0}:
      +c = Sa.Len(us)
      +q = {K.and.l(Nat.is_eq(m0, c) && Nat.is_lt(0n, c) && Nat.is_lt(c, 16n), Nt.Wd.all_flagged(us), Nw.fits.ctor(us, k, m0, c, ft)) : {(Nat.is_eq(m0, c) && Nat.is_lt(0n, c) && Nat.is_lt(c, 16n)) == True{} : Bool}}
      +q2 = {K.and.l(Nat.is_eq(m0, c) && Nat.is_lt(0n, c), Nat.is_lt(c, 16n), q) : {(Nat.is_eq(m0, c) && Nat.is_lt(0n, c)) == True{} : Bool}}
      %Equal.sym(Nat, m0, c, K.eq.nat(m0, c, K.and.l(Nat.is_eq(m0, c), Nat.is_lt(0n, c), q2))) : K.P2(Nu.Used(n, k), K.P2({Nat.is_lt(0n, _) == True{} : Bool}, {Nat.is_lt(_, 16n) == True{} : Bool}))
      (g, (K.and.r(Nat.is_eq(m0, c), Nat.is_lt(0n, c), q2), K.and.r(Nat.is_eq(m0, c) && Nat.is_lt(0n, c), Nat.is_lt(c, 16n), q)))
    case Nt.Cell.pair{_}: Unit{}
    case Nt.Cell.con{}: Unit{}
    case Nt.Cell.fun{}: Unit{}
    case Nt.Cell.exp{}: Unit{}
    case Nt.Cell.frame{}: Unit{}

def ptr.is(+y: Nt.Cell, +d: Bool, +b: Nat, +n: Nu.Nums, +f: {N.fits(32n, Q.times2(3n, b)) == True{} : Bool}, h: Re.Held(n, y)) -> Re.Is(n, Nt.Wd.ptr{y, d, b, True{}}, Re.Hi(n, Nt.Wd.ptr{y, d, b, True{}}), Re.Lw(n, Nt.Wd.ptr{y, d, b, True{}})):
  Re.own(n, Nt.Wd.ptr{y, d, b, True{}}, (La.ptr.fit(y, d, True{}, b, Lm.fits8.back(b, f)), h))

# The code
# --------

def put.other(us: Sa.Wds(), +a: Nat, +i: Nat, +m: Sa.Wds(), +j: Nat, +h: {Nat.is_lt(j, Nat.add(i, a)) == True{} : Bool}) -> {Nt.Mem.get(Nm.Put(us, a, i, m), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match us:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(Nm.Put(rest, a, 1n+i, m), Nat.add(i, a), w), j), Nt.Mem.get(Nm.Put(rest, a, 1n+i, m), j), Nt.Mem.get(m, j),
        Wr.get.other(Nm.Put(rest, a, 1n+i, m), Nat.add(i, a), j, w, Wr.later(j, Nat.add(i, a), h)), put.other(rest, a, 1n+i, m, j, K.lt.succ(j, Nat.add(i, a), h)))

# the words us are after those of the memory of arrays
def within.put(+us: Sa.Wds(), +a: Nat, +i: Nat, +pages: Nat, +m: Sa.Wds(), +max: Nat, +mem: Ms.Two, +b: Mm.Wasm.Bytes(), +n: Nu.Nums, h: {Nat.is_lt(Nt.Flat.at(), Nat.add(i, a)) == True{} : Bool}, q: Sa.InMem(Nm.Put(us, a, i, m), 0n, pages), w: Sa.Within(m, pages, max, mem, n)) ->
  Sa.Within(Nm.Put(us, a, i, m), pages, max, Ms.Two.with(mem, b), n):
  (_, (c, d)) = w
  (q, (c, (%Equal.sym(Nt.Wd, Nt.Mem.get(Nm.Put(us, a, i, m), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), put.other(us, a, i, m, Nt.Flat.at(), h)) : Sa.Arrays(_, max, Ms.Two.with(mem, b), n);
    d : Sa.Arrays(Nt.Mem.get(Nm.Put(us, a, i, m), Nt.Flat.at()), max, Ms.Two.with(mem, b), n))))

def CellCont(+x: En.Run, +es: List<&2, Nt.Exp>, +ys: Pc.Is(), f: Nt.Wd -> Nt.State -> Nt.Res) -> Type:
  @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.past(En.Run.hp(x), List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(En.Run.ws(x), w), ls2, En.Run.t(x), En.Run.gl(x), mem2, m2, gs2, En.Run.pages(x), En.Run.max(x)) -> En.Code(f(w, Nt.State{m2, gs2, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), ls2, En.Run.t(x), En.Run.gl(x), mem2, h2, l2, En.Run.pages(x), En.Run.oks(x), ys)

def with_hp(+x: En.Run, hp2: Em.Hp, gl2: Pc.Values(), gs2: Sa.Wds()) -> En.Run:
  En.Run{En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), gl2, En.Run.mem(x), En.Run.ws(x), En.Run.m(x), gs2, En.Run.pages(x), En.Run.max(x), En.Run.oks(x), hp2}

# the pointer is on the stack, and the words are in the memory
def last(+x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +i: Nat, +a: Nat,
  +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(En.Run.ls(x), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(En.Run.pages(x))) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +held1: Re.Held(En.Run.n(x), y), +xs: Pc.Els(),
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), Nm.Put(us, a, i, En.Run.m(x)), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_m(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), En.Run.m(x)), Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys), Con{Fg.El.w{Re.Hi(En.Run.n(x), Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(En.Run.n(x), Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}}, h, l), q0, En.Run.cost(x, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f)) ->
  En.Run.does(x, f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), c0, q0):
  %eb : En.Run.does(x, f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), _, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), _), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), _)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), c0, q0)
  %Equal.sym(Sa.Wds(), Nt.Mem.put(us, En.Run.m(x), Nat.add(i, a)), Nm.Put(us, a, i, En.Run.m(x)), Nm.put.native(us, a, i, En.Run.m(x))) : En.Run.does(x, f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}, Nt.State{_, Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), c0, q0)
  +mem2 = Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x))))
  +m2 = Nm.Put(us, a, i, En.Run.m(x))
  +gl0 = {Con{xv, us1} : Pc.Values()}
  +gs0 = {Con{Nt.Wd.adr{b}, rest} : Sa.Wds()}
  +gs2 = {Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest} : Sa.Wds()}
  +few = Li.is_few(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv)
  +ptr = {Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}} : Nt.Wd}
  Il.bind.at(f(ptr, Nt.State{m2, gs2, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), En.Run.k(x), En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, h, l, En.Run.ws(x), m2, gs2, En.Run.pages(x), En.Run.max(x), En.Run.oks(x), Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), c0, q0, ys, ptr, Re.Hi(En.Run.n(x), ptr), Re.Lw(En.Run.n(x), ptr), ptr.is(y, Nt.Cell.is_data(y, us), Nat.add(i, a), En.Run.n(x), Ms.has.fits(En.Run.pages(x), Nat.add(i, a), few, Ir.first.has(us, y, i, a, En.Run.pages(x), ft, bd)), held1), lt,
    Li.make(En.Run.fx(x), En.Run.n(x), Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs2, En.Run.pages(x), En.Run.max(x),
      Li.locs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv),
      (Ir.hold.next(j, k0, Sa.Len(us), List.length(&2, Nt.Exp, es), i, a, En.Run.pages(x), En.Run.ls(x), xv, En.Run.n(x), few, len, ek, at, fa, pa, bd, Ir.regs.when(j, k0, Nt.Wd.adr{b}, rest, xv, us1, En.Run.ls(x), En.Run.n(x), Li.regs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv))), K.p2.snd(Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, xv, En.Run.ls(x), En.Run.n(x)), Sa.Locs(rest, us1, En.Run.n(x)), Li.regs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv))),
      Li.mems(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv),
      Li.in(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv),
      K.p2.fst({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv)),
      Li.fixed(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv),
      Li.shape(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl0, mem2, m2, gs0, En.Run.pages(x), En.Run.max(x), lv)),
    pre, ih(ptr, m2, gs2, mem2))

def pushed(+x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +i: Nat, +a: Nat,
  +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(En.Run.ls(x), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(En.Run.pages(x))) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +held1: Re.Held(En.Run.n(x), y), +xs: Pc.Els(),
  +lv1: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), Nm.Put(us, a, i, En.Run.m(x)), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(En.Run.with_m(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), En.Run.m(x)), Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), Nil{}, h, l), q0, En.Run.cost(x, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)))),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f),
  q: Pc.Runs(En.Run.pl(En.Run.with_m(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), En.Run.m(x))), Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)), Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys), Con{Fg.El.w{Re.Hi(En.Run.n(x), Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(En.Run.n(x), Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}})) ->
  En.Run.does(x, f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), c0, q0):
  (+h2, (+l2, to)) = q
  +x2 = {En.Run.with_m(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Ms.Two.with(En.Run.mem(x), Nm.Store(xs, a, i, Ms.Two.b(En.Run.mem(x)))), En.Run.m(x)) : En.Run}
  +ys0 = Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)
  +ys1 = Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, ys0)
  +ptr = {Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}} : Nt.Wd}
  last(x, y, es, us, j, k0, b, rest, xv, us1, f, h2, l2, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, md, held1, xs, lv1, c0, q0,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x2, ys1, Nil{}, h, l), En.Run.pos(x2, ys0, Con{Fg.El.w{Re.Hi(En.Run.n(x), ptr), Re.Lw(En.Run.n(x), ptr)}, Nil{}}, h2, l2), q0, En.Run.cost(x, ys1), En.Run.cost(x, ys0), pre, to), ih)

# the words are on the stack: the code writes them, and makes the pointer
def written(+x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +i: Nat, +a: Nat,
  +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(En.Run.ls(x), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(En.Run.pages(x))) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +held1: Re.Held(En.Run.n(x), y), +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>}, +xs: Pc.Els(), +fit: Nm.Fit(En.Run.n(x), es, us, xs),
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  +c0: R.Cfg, +q0: Nat,
  pre: R.Goes(En.Run.fx(x), c0, En.Run.pos(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))), Ar.Pairs(xs, Op.Al(a), Nil{}), h, l), q0, En.Run.cost(x, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f)) ->
  En.Run.does(x, f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), c0, q0):
  +x0 = {with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}) : En.Run}
  +mem = En.Run.mem(x)
  +m = En.Run.m(x)
  +mem2 = Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem)))
  +m2 = Nm.Put(us, a, i, m)
  +x2 = {En.Run.with_m(x0, mem2, m2) : En.Run}
  +few = En.Run.few(x0, lv)
  +f8 = {Ms.has.fits(En.Run.pages(x), Nat.add(i, a), few, Ir.first.has(us, y, i, a, En.Run.pages(x), ft, bd)) : {N.fits(32n, Q.times2(3n, Nat.add(i, a))) == True{} : Bool}}
  +fal = {N.fits.le(32n, Q.times2(3n, a), Q.times2(3n, Nat.add(i, a)), Dou.times2.le(3n, a, Nat.add(i, a), Co.add.r(i, a)), f8) : {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}}
  +ea = {K.p2.snd({Op.Ah(a) == 0 : U32}, {Op.Al(a) == Ar.Off(a) : U32}, Ei.small(a, fal)) : {Op.Al(a) == Ar.Off(a) : U32}}
  +mm = {Nm.put.mems(es, us, xs, a, i, En.Run.pages(x), m, Ms.Two.b(mem), En.Run.n(x), few, fit, bd, Li.in.first(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv), Li.mems(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv)) : K.P2(Sa.InMem(m2, 0n, En.Run.pages(x)), Sa.Mems(m2, 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), En.Run.n(x)))}
  +lv1 = {Li.make(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem2, m2, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x),
    Li.locs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv),
    Li.regs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv),
    K.p2.snd(Sa.InMem(m2, 0n, En.Run.pages(x)), Sa.Mems(m2, 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), En.Run.n(x)), mm),
    within.put(us, a, i, En.Run.pages(x), m, En.Run.max(x), mem, Nm.Store(xs, a, i, Ms.Two.b(mem)), En.Run.n(x), (%Equal.sym(Nat, Nat.add(i, a), b, eb) : {Nat.is_lt(Nt.Flat.at(), _) == True{} : Bool}; p1 : {Nat.is_lt(Nt.Flat.at(), Nat.add(i, a)) == True{} : Bool}), K.p2.fst(Sa.InMem(m2, 0n, En.Run.pages(x)), Sa.Mems(m2, 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), En.Run.n(x)), mm), Li.in(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv)),
    K.p2.fst({Nat.is_le(En.Run.pages(x), En.Run.max(x)) == True{} : Bool}, {En.Run.max(x) == Gw.Limit(Ex.Wasm.Fixed.pages(En.Run.fx(x))) : Nat}, Li.most(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv)),
    Li.fixed(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv),
    Li.shape(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv)) : Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem2, m2, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x))}
  +ys0 = Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys)
  +ys1 = Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, ys0)
  +ys2 = Em.Stores.put(es, k0, ys1)
  +ptr = {Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}} : Nt.Wd}
  pushed(x, y, es, us, j, k0, b, rest, xv, us1, f, h, l, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, md, held1, xs, lv1, c0, q0,
    R.trans(En.Run.fx(x), c0, En.Run.pos(x0, ys2, Ar.Pairs(xs, Op.Al(a), Nil{}), h, l), En.Run.pos(x2, ys1, Nil{}, h, l), q0, En.Run.cost(x, ys2), En.Run.cost(x, ys1), pre,
      (%Equal.sym(U32, Op.Al(a), Ar.Off(a), ea) : R.Goes(En.Run.fx(x), En.Run.pos(x0, ys2, Ar.Pairs(xs, _, Nil{}), h, l), En.Run.pos(x2, ys1, Nil{}, h, l), En.Run.cost(x, ys2), En.Run.cost(x, ys1));
       %Equal.sym(U32, k0, Ar.Off(i), ek) : R.Goes(En.Run.fx(x), En.Run.pos(x0, Em.Stores.put(es, _, ys1), Ar.Pairs(xs, Ar.Off(a), Nil{}), h, l), En.Run.pos(x2, ys1, Nil{}, h, l), En.Run.cost(x, Em.Stores.put(es, _, ys1)), En.Run.cost(x, ys1));
       St.stores(es, us, xs, a, i, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, h, l, En.Run.pages(x), En.Run.oks(x), ys1, Nil{}, few, fit, bd)
       : R.Goes(En.Run.fx(x), En.Run.pos(x0, ys2, Ar.Pairs(xs, Op.Al(a), Nil{}), h, l), En.Run.pos(x2, ys1, Nil{}, h, l), En.Run.cost(x, ys2), En.Run.cost(x, ys1)))), ih,
    (%Equal.sym(U32, k0, Ar.Off(i), ek) : Pc.Runs(En.Run.pl(x2), Em.New.put(Em.Cell.seen(y, es), y, es, j, _, ys0), Nil{}, h, l, ys0, Con{Fg.El.w{Re.Hi(En.Run.n(x), ptr), Re.Lw(En.Run.n(x), ptr)}, Nil{}});
     Nw.made(Em.Cell.seen(y, es), y, es, us, xs, i, a, j, En.Run.fx(x), En.Run.o(x), En.Run.n(x), En.Run.z(x), En.Run.bs(x), En.Run.callers(x), En.Run.cs(x), En.Run.base(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem2, En.Run.pages(x), En.Run.oks(x), ys0, Nil{}, h, l, En.Run.ready(x0, lv), at, Li.apart(Em.Hp.local{j, k0}, En.Run.t(x), En.Run.ls(x), Li.shape.hp(Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Li.shape(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv))), few, md, Em.Hp.local{j, k0}, En.Run.ws(x), m, m2, Con{Nt.Wd.adr{b}, rest}, Li.sees(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, mem2, m2, Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(x), En.Run.base(x), En.Run.oks(x), lv1), f8, fit, Ns.stored(es, us, xs, a, i, En.Run.pages(x), Ms.Two.b(mem), En.Run.n(x), few, fit, bd), bd, ft, eu, held1, {==})
     : Pc.Runs(En.Run.pl(x2), ys1, Nil{}, h, l, ys0, Con{Fg.El.w{Re.Hi(En.Run.n(x), ptr), Re.Lw(En.Run.n(x), ptr)}, Nil{}})))

def argued(+x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(), +i: Nat, +a: Nat,
  +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(En.Run.ls(x), U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(En.Run.pages(x))) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f),
  q: Ar.Args(es, En.Run.pl(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest})), j, Em.Hp.local{j, k0}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))), Nil{}, h, l, us, a)) ->
  En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))):
  (+xs, (+fit, (+h2, (+l2, to)))) = q
  +x0 = {with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}) : En.Run}
  +cd = Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))
  written(x, y, es, us, j, k0, b, rest, xv, us1, f, h2, l2, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, p1, md, held(y, us, En.Run.n(x), gy, ft), eu, xs, fit, lv, En.Run.pos(x0, cd, Nil{}, h, l), En.Run.cost(x, cd), to, ih)

# the address a is in the local for the register hp, i words before the new cell
def viewed(+x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(),
  +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +bb: {Nat.is_le(Nat.add(Sa.Len(us), b), A.Pages.words(En.Run.pages(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f), q: Ir.View(j, k0, b, En.Run.ls(x))) ->
  En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, En.Run.m(x), b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))):
  (+i, (+a, (+eb, (+ek, (+at, (fa0, pa0)))))) = q
  +fa = {fa0 : {N.fits(32n, a) == True{} : Bool}}
  +pa = {pa0 : {Nat.is_lt(0n, a) == True{} : Bool}}
  +x0 = {with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}) : En.Run}
  argued(x, y, es, us, j, k0, b, rest, xv, us1, f, h, l, ys, i, a, eb, ek, at, fa, pa, (%Equal.sym(Nat, Nat.add(i, a), b, eb) : {Nat.is_le(Nat.add(Sa.Len(us), _), A.Pages.words(En.Run.pages(x))) == True{} : Bool}; bb : {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(En.Run.pages(x))) == True{} : Bool}), ft, len, lt, p1, md, gy, g, v, eu, lv, ih,
    Ar.args(es, En.Run.pl(x0), j, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))), Nil{}, h, l, us, a, En.Run.ready(x0, lv), md, Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.few(x0, lv), Li.sees(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), En.Run.o(x), En.Run.z(x), En.Run.env(x), En.Run.base(x), En.Run.oks(x), lv), at, Li.apart(Em.Hp.local{j, k0}, En.Run.t(x), En.Run.ls(x), Li.shape.hp(Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Li.shape(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x), lv))), g, v, eu))

def view.of(+j: U32, +k0: U32, +b: Nat, -xv: Sx.Wasm.Value, +ls: Pc.Values(), -n: Nu.Nums, +pb: {Nat.is_lt(0n, b) == True{} : Bool}, hd: Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, xv, ls, n)) -> Ir.View(j, k0, b, ls):
  (_, (+i, (+ek, (_, h3)))) = hd
  Ir.view(i, j, k0, b, ls, n, ek, pb, h3)

def above.zero(b: Nat, h: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match b:
    case 0n: K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+_: {==}

# c: whether the memory has room for the cell, and its words are those of such a cell
def checked(c: Bool, +x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(),
  +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{Nt.Wd.adr{b}, rest}, En.Run.pages(x), En.Run.max(x)),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), es, ys, f), hd: Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, xv, En.Run.ls(x), En.Run.n(x)),
  +ec: {(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(En.Run.pages(x), Nt.Page.words())) && Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us)) == c : Bool}) ->
  En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{Nt.Wd.adr{b}, rest}), Nt.Res.made(Nt.State.cell.if(c, y, us, b, En.Run.m(x), rest, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)), f), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))):
  match c:
    case True{}:
      +p = En.Run.pages(x)
      +e1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(p, Nt.Page.words())), Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us), ec) : {(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(p, Nt.Page.words()))) == True{} : Bool}}
      +p1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), b), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(p, Nt.Page.words())), e1) : {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}}
      viewed(x, y, es, us, j, k0, b, rest, xv, us1, f, h, l, ys, len, lt, p1, md, gy, g, v, K.and.r(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(p, Nt.Page.words())), Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us), ec), (%Ir.words.same(p) : {Nat.is_le(Nat.add(Sa.Len(us), b), _) == True{} : Bool}; K.and.r(Nat.is_lt(Nt.Flat.at(), b), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(p, Nt.Page.words())), e1) : {Nat.is_le(Nat.add(Sa.Len(us), b), A.Pages.words(p)) == True{} : Bool}), eu, lv, ih, view.of(j, k0, b, xv, En.Run.ls(x), En.Run.n(x), above.zero(b, p1), hd))
    case False{}:
      Unit{}

# g0: the register hp
def adr(g0: Nt.Wd, +x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +rest: Sa.Wds(), +xv: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(),
  +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{g0, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{g0, rest}, En.Run.pages(x), En.Run.max(x)),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{g0, rest}), es, ys, f), hd: Sa.Hold(Em.Hp.local{j, k0}, g0, xv, En.Run.ls(x), En.Run.n(x))) ->
  En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{g0, rest}), Nt.Res.made(Nt.State.cell(Nt.State{En.Run.m(x), Con{g0, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}, y, us), f), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))):
  +cd = Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))
  Nv.wd.at.f(15n, Nt.Res, g0, u => Nt.Res.made(Nt.State.cell(Nt.State{En.Run.m(x), Con{u, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}, y, us), f), _ => Nt.Res.wrong{},
    u => res => @+eu0: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), Con{u, rest}, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>} -> @+lv0: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{u, rest}, En.Run.pages(x), En.Run.max(x)) -> @hd0: Sa.Hold(Em.Hp.local{j, k0}, u, xv, En.Run.ls(x), En.Run.n(x)) -> En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Con{xv, us1}, Con{u, rest}), res, h, l, cd),
    _ => _ => _ => _ => Unit{}, {==},
    b => eu0 => lv0 => hd0 => checked((Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(En.Run.pages(x), Nt.Page.words())) && Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us)), x, y, es, us, j, k0, b, rest, xv, us1, f, h, l, ys, len, lt, md, gy, g, v, eu0, lv0, ih, hd0, {==}))(eu, lv, hd)

def regs(gs: Sa.Wds(), gl: Pc.Values(), +x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(),
  +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), gs, En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), gl, En.Run.mem(x), En.Run.m(x), gs, En.Run.pages(x), En.Run.max(x)),
  ih: CellCont(with_hp(x, Em.Hp.local{j, k0}, gl, gs), es, ys, f)) ->
  En.Run.code(with_hp(x, Em.Hp.local{j, k0}, gl, gs), Nt.Res.made(Nt.State.cell(Nt.State{En.Run.m(x), gs, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}, y, us), f), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))):
  match gs gl:
    case Con{+g0, +rest} Con{+xv, +us1}:
      adr(g0, x, y, es, us, j, k0, rest, xv, us1, f, h, l, ys, len, lt, md, gy, g, v, eu, lv, ih, K.p2.fst(Sa.Hold(Em.Hp.local{j, k0}, g0, xv, En.Run.ls(x), En.Run.n(x)), Sa.Locs(rest, us1, En.Run.n(x)), Li.regs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Con{xv, us1}, En.Run.mem(x), En.Run.m(x), Con{g0, rest}, En.Run.pages(x), En.Run.max(x), lv)))
    case Nil{} +gl0:
      Unit{}
    case Con{+g0, +rest} Nil{}:
      K.ff(En.Run.code(with_hp(x, Em.Hp.local{j, k0}, Nil{}, Con{g0, rest}), Nt.Res.made(Nt.State.cell(Nt.State{En.Run.m(x), Con{g0, rest}, En.Run.pages(x), En.Run.max(x), En.Run.oks(x)}, y, us), f), h, l, Em.Args.put(es, j, Em.At{En.Run.t(x), Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))))), Li.regs(En.Run.fx(x), En.Run.n(x), Em.Hp.local{j, k0}, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), Nil{}, En.Run.mem(x), En.Run.m(x), Con{g0, rest}, En.Run.pages(x), En.Run.max(x), lv))

def local(hp: Em.Hp, +x: En.Run, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), f: Nt.Wd -> Nt.State -> Nt.Res, +h: U32, +l: U32, +ys: Pc.Is(),
  +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(En.Run.ws(x)), U32.to_nat(En.Run.t(x))) == True{} : Bool}, +md: Nu.Made(En.Run.n(x)), +gy: La.Cell.labs(En.Run.n(x), y), +g: Wl.Exps.labs(es, En.Run.n(x)), +v: {Nt.Exp.all_valid(es, Sa.Len(En.Run.ws(x))) == True{} : Bool}, +eu: {Nt.Exp.runs(es, En.Run.ws(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x)) == Some{us} : Maybe<&2, Sa.Wds()>},
  +lv: Li.Live(En.Run.fx(x), En.Run.n(x), hp, En.Run.ws(x), En.Run.ls(x), En.Run.t(x), En.Run.gl(x), En.Run.mem(x), En.Run.m(x), En.Run.gs(x), En.Run.pages(x), En.Run.max(x)),
  +hl: {Ce.Hp.is_local(hp) == True{} : Bool}, ih: CellCont(with_hp(x, hp, En.Run.gl(x), En.Run.gs(x)), es, ys, f)) ->
  En.Run.code(with_hp(x, hp, En.Run.gl(x), En.Run.gs(x)), Nt.Res.made(Nt.State.cell(En.Run.state(x), y, us), f), h, l, Em.Cell.put(y, es, Em.At{En.Run.t(x), hp}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))):
  match hp:
    case Em.Hp.local{+j, +k0}:
      regs(En.Run.gs(x), En.Run.gl(x), x, y, es, us, j, k0, f, h, l, ys, len, lt, md, gy, g, v, eu, lv, ih)
    case Em.Hp.global{}:
      K.ff(En.Run.code(with_hp(x, Em.Hp.global{}, En.Run.gl(x), En.Run.gs(x)), Nt.Res.made(Nt.State.cell(En.Run.state(x), y, us), f), h, l, Em.Cell.put(y, es, Em.At{En.Run.t(x), Em.Hp.global{}}, Em.Put.set(U32.from_nat(Sa.Len(En.Run.ws(x))), ys))), hl)

# Ins.cell. a: the words of its expressions; f: what comes after it. It is in a function that
# has the register hp in a local
def cell(a: Maybe<&2, Sa.Wds()>, +y: Nt.Cell, +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hl: {Ce.Hp.is_local(hp) == True{} : Bool}, ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(hp, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.words(a, us => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pages, max, oks}, y, us), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Cell.put(y, es, Em.At{t, hp}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))):
  match a:
    case Some{+us}:
      local(hp, En.Run{k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, ws, m, gs, pages, max, oks, hp}, y, es, us, f, h, l, ys, Ie.runs.len(es, ws, m, gs, pages, us, ea), lt, md, gy, g, v, ea, lv, hl, ih)
    case None{}:
      Unit{}
