# Link: a new cell
# ================
#
# cell: Ins.cell does what Native says, when the code after it does (ih).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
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
    case Nt.Cell.pair{_}:
      Unit{}
    case Nt.Cell.con{}:
      Unit{}
    case Nt.Cell.fun{}:
      Unit{}
    case Nt.Cell.exp{}:
      Unit{}
    case Nt.Cell.frame{}:
      Unit{}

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
def within.put(+us: Sa.Wds(), +a: Nat, +i: Nat, +pages: Nat, +m: Sa.Wds(), +max: Nat, +mem: Ms.Two, +b: Mm.Wasm.Bytes, +n: Nu.Nums, h: {Nat.is_lt(Nt.Flat.at(), Nat.add(i, a)) == True{} : Bool}, q: Sa.InMem(Nm.Put(us, a, i, m), 0n, pages), w: Sa.Within(m, pages, max, mem, n)) ->
  Sa.Within(Nm.Put(us, a, i, m), pages, max, Ms.Two.with(mem, b), n):
  (_, r) = w
  (c, d) = r
  (q, (c, (%Equal.sym(Nt.Wd, Nt.Mem.get(Nm.Put(us, a, i, m), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), put.other(us, a, i, m, Nt.Flat.at(), h)) : Sa.Arrays(_, max, Ms.Two.with(mem, b), n);
    d : Sa.Arrays(Nt.Mem.get(Nm.Put(us, a, i, m), Nt.Flat.at()), max, Ms.Two.with(mem, b), n))))

# the pointer is on the stack, and the words are in the memory
def last(+y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +i: Nat, +a: Nat, +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +held1: Re.Held(n, y), +xs: Pc.Els(), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max), +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), q0, Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys)) ->
  Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, m, b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, pages, max, oks}), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  %eb : Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), _, True{}}, Nt.State{Nt.Mem.put(us, m, _), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), _)}, rest}, pages, max, oks}), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs)
  %Equal.sym(Sa.Wds(), Nt.Mem.put(us, m, Nat.add(i, a)), Nm.Put(us, a, i, m), Nm.put.native(us, a, i, m)) : Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}, Nt.State{_, Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, pages, max, oks}), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs)
  +few = Li.is_few(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv)
  Il.bind.at(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}, Nt.State{Nm.Put(us, a, i, m), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), h, l, ws, Nm.Put(us, a, i, m), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, pages, max, oks, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), c0, q0, ys, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}, Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), ptr.is(y, Nt.Cell.is_data(y, us), Nat.add(i, a), n, Ms.has.fits(pages, Nat.add(i, a), few, Ir.first.has(us, y, i, a, pages, ft, bd)), held1), lt,
    Li.make(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, pages, max, Li.locs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv), (Ir.hold.next(j, k0, Sa.Len(us), List.length(&2, Nt.Exp, es), i, a, pages, ls, x, n, few, len, ek, at, fa, pa, bd, Ir.regs.when(j, k0, Nt.Wd.adr{b}, rest, x, us1, ls, n, Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv))), K.p2.snd(Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, x, ls, n), Sa.Locs(rest, us1, n), Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv))), Li.mems(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.in(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv),
      K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv)), Li.fixed(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, lv)),
    pre, ih(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}, Nm.Put(us, a, i, m), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), Nat.add(i, a))}, rest}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem)))))

def pushed(+y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +i: Nat, +a: Nat, +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +held1: Re.Held(n, y), +xs: Pc.Els(), +lv1: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max), +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), q0, Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys), q: Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks}, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}})) -> Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, m, b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, pages, max, oks}), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  (+h2, q1) = q
  (+l2, to) = q1
  last(y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h2, l2, ws, m, pages, max, oks, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, md, held1, xs, lv1, c0, q0, R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}}, base, ls, t, h2, l2, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), q0, Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), Mo.Cost(Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), n, z), pre, to), ih)

# the words are on the stack: the code writes them, and makes the pointer
def written(+y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +i: Nat, +a: Nat, +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(n), +held1: Re.Held(n, y), +eu: {Nt.Exp.runs(es, ws, m, Con{Nt.Wd.adr{b}, rest}, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +xs: Pc.Els(), +fit: Nm.Fit(n, es, us, xs), +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max), +c0: R.Cfg, +q0: Nat, pre: R.Goes(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Ar.Pairs(xs, Op.Al(a), Nil{}), base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), q0, Mo.Cost(Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), n, z)), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys)) -> Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, m, b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, pages, max, oks}), k, fx, c0, Nat.add(En.Depth(bs), q0), o, n, callers, cs):
  +few = Li.is_few(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv)
  +f8 = {Ms.has.fits(pages, Nat.add(i, a), few, Ir.first.has(us, y, i, a, pages, ft, bd)) : {N.fits(32n, Q.times2(3n, Nat.add(i, a))) == True{} : Bool}}
  +fal = {N.fits.le(32n, Q.times2(3n, a), Q.times2(3n, Nat.add(i, a)), Dou.times2.le(3n, a, Nat.add(i, a), Co.add.r(i, a)), f8) : {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}}
  +ea = {K.p2.snd({Op.Ah(a) == 0 : U32}, {Op.Al(a) == Ar.Off(a) : U32}, Ei.small(a, fal)) : {Op.Al(a) == Ar.Off(a) : U32}}
  +mm = {Nm.put.mems(es, us, xs, a, i, pages, m, Ms.Two.b(mem), n, few, fit, bd, Li.in.first(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.mems(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv)) : K.P2(Sa.InMem(Nm.Put(us, a, i, m), 0n, pages), Sa.Mems(Nm.Put(us, a, i, m), 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), n))}
  +lv1 = {Li.make(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, Li.locs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), K.p2.snd(Sa.InMem(Nm.Put(us, a, i, m), 0n, pages), Sa.Mems(Nm.Put(us, a, i, m), 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), n), mm), within.put(us, a, i, pages, m, max, mem, Nm.Store(xs, a, i, Ms.Two.b(mem)), n, (%Equal.sym(Nat, Nat.add(i, a), b, eb) : {Nat.is_lt(Nt.Flat.at(), _) == True{} : Bool}; p1 : {Nat.is_lt(Nt.Flat.at(), Nat.add(i, a)) == True{} : Bool}), K.p2.fst(Sa.InMem(Nm.Put(us, a, i, m), 0n, pages), Sa.Mems(Nm.Put(us, a, i, m), 0n, Nm.Store(xs, a, i, Ms.Two.b(mem)), n), mm), Li.in(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv)),
      K.p2.fst({Nat.is_le(pages, max) == True{} : Bool}, {max == Gw.Limit(Ex.Wasm.Fixed.pages(fx)) : Nat}, Li.most(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv)), Li.fixed(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv)) : Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max)}
  pushed(y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, md, held1, xs, lv1, c0, q0,
    R.trans(fx, c0, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Ar.Pairs(xs, Op.Al(a), Nil{}), base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), q0, Mo.Cost(Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), n, z), Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z), pre,
      (%Equal.sym(U32, Op.Al(a), Ar.Off(a), ea) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Ar.Pairs(xs, _, Nil{}), base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), n, z), Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z));
       %Equal.sym(U32, k0, Ar.Off(i), ek) : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, _, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Ar.Pairs(xs, Ar.Off(a), Nil{}), base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(es, _, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), n, z), Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z));
       St.stores(es, us, xs, a, i, fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us1}, mem, h, l, pages, oks, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, few, fit, bd)
       : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Ar.Pairs(xs, Op.Al(a), Nil{}), base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks)), Mo.Cost(Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), n, z), Mo.Cost(Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), n, z)))), ih,
    (%Equal.sym(U32, k0, Ar.Off(i), ek) : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks}, Em.New.put(Em.Cell.seen(y, es), y, es, j, _, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}});
     Nw.made(Em.Cell.seen(y, es), y, es, us, xs, i, a, j, fx, o, n, z, bs, callers, cs, base, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), pages, oks, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Nil{}, h, l, Li.ready(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), at, Li.apart(Em.Hp.local{j, k0}, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv))), few, md, Em.Hp.local{j, k0}, ws, m, Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, Li.sees(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), Nm.Put(us, a, i, m), Con{Nt.Wd.adr{b}, rest}, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv1), f8, fit, Ns.stored(es, us, xs, a, i, pages, Ms.Two.b(mem), n, few, fit, bd), bd, ft, eu, held1, {==})
     : Pc.Runs(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us1}, pages, Ms.Two.with(mem, Nm.Store(xs, a, i, Ms.Two.b(mem))), oks}, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)), Nil{}, h, l, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys), Con{Fg.El.w{Re.Hi(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}}), Re.Lw(n, Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), Nat.add(i, a), True{}})}, Nil{}})))

def argued(+y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +i: Nat, +a: Nat, +eb: {Nat.add(i, a) == b : Nat}, +ek: {k0 == Ar.Off(i) : U32}, +at: Sa.At(ls, U32.to_nat(j), Ps.Value(Op.Ah(a), Op.Al(a))), +fa: {N.fits(32n, a) == True{} : Bool}, +pa: {Nat.is_lt(0n, a) == True{} : Bool}, +bd: {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, Con{Nt.Wd.adr{b}, rest}, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys), q: Ar.Args(es, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us1}, pages, mem, oks}, j, Em.Hp.local{j, k0}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Nil{}, h, l, us, a)) -> Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, m, b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, pages, max, oks}), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), n, z)), o, n, callers, cs):
  (+xs, q1) = q
  (+fit, q2) = q1
  (+h2, q3) = q2
  (+l2, to) = q3
  written(y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h2, l2, ws, m, pages, max, oks, ys, i, a, eb, ek, at, fa, pa, bd, ft, len, lt, p1, md, held(y, us, n, gy, ft), eu, xs, fit, lv, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Mo.Cost(Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), n, z), to, ih)

# the address a is in the local for the register hp, i words before the new cell
def viewed(+y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +p1: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ft: {Nt.Cell.fits(y, Sa.Len(us), us) == True{} : Bool}, +bb: {Nat.is_le(Nat.add(Sa.Len(us), b), A.Pages.words(pages)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, Con{Nt.Wd.adr{b}, rest}, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys), q: Ir.View(j, k0, b, ls)) -> Do.Does(f(Nt.Wd.ptr{y, Nt.Cell.is_data(y, us), b, True{}}, Nt.State{Nt.Mem.put(us, m, b), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, us), b)}, rest}, pages, max, oks}), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), n, z)), o, n, callers, cs):
  (+i, q1) = q
  (+a, q2) = q1
  (+eb, q3) = q2
  (+ek, q4) = q3
  (+at, q5) = q4
  (fa0, pa0) = q5
  +fa = {fa0 : {N.fits(32n, a) == True{} : Bool}}
  +pa = {pa0 : {Nat.is_lt(0n, a) == True{} : Bool}}
  argued(y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, i, a, eb, ek, at, fa, pa, (%Equal.sym(Nat, Nat.add(i, a), b, eb) : {Nat.is_le(Nat.add(Sa.Len(us), _), A.Pages.words(pages)) == True{} : Bool}; bb : {Nat.is_le(Nat.add(Sa.Len(us), Nat.add(i, a)), A.Pages.words(pages)) == True{} : Bool}), ft, len, lt, p1, md, gy, g, v, eu, lv, ih,
    Ar.args(es, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, Con{x, us1}, pages, mem, oks}, j, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), Nil{}, h, l, us, a, Li.ready(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), md, Em.Hp.local{j, k0}, ws, m, Con{Nt.Wd.adr{b}, rest}, pages, Li.is_few(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv), Li.sees(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv), at, Li.apart(Em.Hp.local{j, k0}, t, ls, Li.shape.hp(Em.Hp.local{j, k0}, ws, ls, t, Li.shape(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max, lv))), g, v, eu))

def view.of(+j: U32, +k0: U32, +b: Nat, -x: Sx.Wasm.Value, +ls: Pc.Values(), -n: Nu.Nums, +pb: {Nat.is_lt(0n, b) == True{} : Bool}, hd: Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, x, ls, n)) -> Ir.View(j, k0, b, ls):
  (_, h0) = hd
  (+i, h1) = h0
  (+ek, h2) = h1
  (_, h3) = h2
  Ir.view(i, j, k0, b, ls, n, ek, pb, h3)

def above.zero(b: Nat, h: {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+_:
      {==}

# c: whether the memory has room for the cell, and its words are those of such a cell
def checked(c: Bool, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +b: Nat, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, Con{Nt.Wd.adr{b}, rest}, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{Nt.Wd.adr{b}, rest}, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys), hd: Sa.Hold(Em.Hp.local{j, k0}, Nt.Wd.adr{b}, x, ls, n), +ec: {(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us)) == c : Bool}) -> Do.Does(Nt.Res.made(Nt.State.cell.if(c, y, us, b, m, rest, pages, max, oks), f), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), n, z)), o, n, callers, cs):
  match c:
    case True{}:
      +e1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())), Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us), ec) : {(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words()))) == True{} : Bool}}
      +p1 = {K.and.l(Nat.is_lt(Nt.Flat.at(), b), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())), e1) : {Nat.is_lt(Nt.Flat.at(), b) == True{} : Bool}}
      viewed(y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, len, lt, p1, md, gy, g, v, K.and.r(Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())), Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us), ec), (%Ir.words.same(pages) : {Nat.is_le(Nat.add(Sa.Len(us), b), _) == True{} : Bool}; K.and.r(Nat.is_lt(Nt.Flat.at(), b), Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())), e1) : {Nat.is_le(Nat.add(Sa.Len(us), b), A.Pages.words(pages)) == True{} : Bool}), eu, lv, ih, view.of(j, k0, b, x, ls, n, above.zero(b, p1), hd))
    case False{}:
      Unit{}

# g0: the register hp
def adr(g0: Nt.Wd, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, +rest: Sa.Wds(), +x: Sx.Wasm.Value, +us1: Pc.Values(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, Con{g0, rest}, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{g0, rest}, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, Con{x, us1}, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, Con{x, us1}, mem2, h2, l2, pages, oks, ys), hd: Sa.Hold(Em.Hp.local{j, k0}, g0, x, ls, n)) -> Do.Does(Nt.Res.made(Nt.State.cell(Nt.State{m, Con{g0, rest}, pages, max, oks}, y, us), f), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), Nil{}, base, ls, t, h, l, Ms.St(o, Con{x, us1}, pages, mem, oks)), Nat.add(En.Depth(bs), Mo.Cost(Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys)))), n, z)), o, n, callers, cs):
  match g0:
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
    case Nt.Wd.adr{+b}:
      checked((Nat.is_lt(Nt.Flat.at(), b) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, us), b), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(y, List.length(&2, Nt.Wd, us), us)), y, es, us, j, k0, b, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, len, lt, md, gy, g, v, eu, lv, ih, hd, {==})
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

def regs(gs: Sa.Wds(), gl: Pc.Values(), +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), +j: U32, +k0: U32, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, Em.Hp.local{j, k0}, ws, ls, t, gl, mem, m, gs, pages, max), ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(Em.Hp.local{j, k0}, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pages, max, oks}, y, us), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))))):
  match gs gl:
    case Con{+g0, +rest} Con{+x, +us1}:
      adr(g0, y, es, us, j, k0, rest, x, us1, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, len, lt, md, gy, g, v, eu, lv, ih, K.p2.fst(Sa.Hold(Em.Hp.local{j, k0}, g0, x, ls, n), Sa.Locs(rest, us1, n), Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Con{x, us1}, mem, m, Con{g0, rest}, pages, max, lv)))
    case Nil{} +gl0:
      Unit{}
    case Con{+g0, +rest} Nil{}:
      K.ff(En.Code(Nt.Res.made(Nt.State.cell(Nt.State{m, Con{g0, rest}, pages, max, oks}, y, us), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, Nil{}, mem, h, l, pages, oks, Em.Args.put(es, j, Em.At{t, Em.Hp.local{j, k0}}, Em.Stores.put(es, k0, Em.New.put(Em.Cell.seen(y, es), y, es, j, k0, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))))), Li.regs(fx, n, Em.Hp.local{j, k0}, ws, ls, t, Nil{}, mem, m, Con{g0, rest}, pages, max, lv))

def local(hp: Em.Hp, +y: Nt.Cell, +es: List<&2, Nt.Exp>, +us: Sa.Wds(), f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ys: Pc.Is(), +len: {List.length(&2, Nt.Exp, es) == Sa.Len(us) : Nat}, +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +eu: {Nt.Exp.runs(es, ws, m, gs, pages) == Some{us} : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hl: {Ce.Hp.is_local(hp) == True{} : Bool}, ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(hp, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pages, max, oks}, y, us), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Cell.put(y, es, Em.At{t, hp}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))):
  match hp:
    case Em.Hp.local{+j, +k0}:
      regs(gs, gl, y, es, us, j, k0, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, mem, h, l, ws, m, pages, max, oks, ys, len, lt, md, gy, g, v, eu, lv, ih)
    case Em.Hp.global{}:
      K.ff(En.Code(Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pages, max, oks}, y, us), f), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Cell.put(y, es, Em.At{t, Em.Hp.global{}}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))), hl)

# Ins.cell. a: the words of its expressions; f: what comes after it. It is in a function that
# has the register hp in a local
def cell(a: Maybe<&2, Sa.Wds()>, +y: Nt.Cell, +es: List<&2, Nt.Exp>, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +ys: Pc.Is(), +lt: {Nat.is_lt(Sa.Len(ws), U32.to_nat(t)) == True{} : Bool}, +md: Nu.Made(n), +gy: La.Cell.labs(n, y), +g: Wl.Exps.labs(es, n), +v: {Nt.Exp.all_valid(es, Sa.Len(ws)) == True{} : Bool}, +ea: {Nt.Exp.runs(es, ws, m, gs, pages) == a : Maybe<&2, Sa.Wds()>}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +hl: {Ce.Hp.is_local(hp) == True{} : Bool}, ih: @+w: Nt.Wd -> @+m2: Sa.Wds() -> @+gs2: Sa.Wds() -> @+mem2: Ms.Two -> @+ls2: Pc.Values() -> @+h2: U32 -> @+l2: U32 -> @+lv2: Li.Live(fx, n, Em.Hp.past(hp, List.length(&2, Nt.Exp, es)), Nt.Wds.snoc(ws, w), ls2, t, gl, mem2, m2, gs2, pages, max) -> En.Code(f(w, Nt.State{m2, gs2, pages, max, oks}), k, fx, o, n, z, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, ys)) -> En.Code(Nt.Res.words(a, us => Nt.Res.made(Nt.State.cell(Nt.State{m, gs, pages, max, oks}, y, us), f)), k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Cell.put(y, es, Em.At{t, hp}, Em.Put.set(U32.from_nat(Sa.Len(ws)), ys))):
  match a:
    case Some{+us}:
      local(hp, y, es, us, f, k, fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, ys, Ie.runs.len(es, ws, m, gs, pages, us, ea), lt, md, gy, g, v, ea, lv, hl, ih)
    case None{}:
      Unit{}
