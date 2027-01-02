# Link: what the functions of a program do
# ========================================
#
# ins: the code of Emit does what Native says of the instructions, for each fuel. calls: so does
# each function of the program, when a run calls it.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./place.bend as Pc
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_exp.bend as Se
import ./codes.bend as Cd
import ./world.bend as Wl
import ./does.bend as Do
import ./live.bend as Li
import ./ends.bend as En
import ../../../../Program/impl.bend as Pg
import ./adds.bend as Ad
import ./cells.bend as Ce
import ./ins_test.bend as It
import ./ins_let.bend as Il
import ./ins_ret.bend as Ir
import ./ins_set.bend as Ig
import ./ins_store.bend as Is
import ./ins_put.bend as Ip
import ./ins_grow.bend as Iw
import ./ins_flat.bend as If
import ./ins_cell.bend as Ih
import ./ins_call.bend as Ic
import ./ins_calls.bend as Ik
import ./ins_fix.bend as Ix
import ./ins_jump.bend as Ij
import ./ins_goto.bend as Io
import ./ins_start.bend as St
import ./ins_again.bend as Ag
import ./low.bend as Lo
import ./locals.bend as Lc
import ./bodies.bend as Bo
import ./called.bend as Cl
import ./ins_exps.bend as Ie
import ../../../../Shared/proofs/arith.bend as A
import ./ins_block.bend as Ins
import ./ins_fn.bend as Ins2
import ./moves.bend as Mov
import ../../shared/proofs/run.bend as Run
import ./ins_need.bend as Ins3
import ./ins_load.bend as Ins4
import ../../../../Shared/proofs/u32.bend as U322
import ./steps.bend as Ste
import ../../../../Shared/proofs/lin.bend as Lin
import ./ins_after.bend as Ins5
import ../../shared/proofs/index.bend as Ind
import ../../shared/proofs/locals.bend as Loc
import ../../../Runtime/proofs/terms.bend as Te
import ../../../Spirv/Link/proofs/terms.bend as Te2
import ./terms.bend as Te3

# The next local
# --------------

def is_valid.Len(c: Nt.Ins, ws: Sa.Wds(), fs: List<&2, Nt.Fun>, ds: List<&2, Nat>, dd: Nat) -> Bool:
  Nt.Ins.is_valid(c, 1n+Sa.Len(ws), fs, ds, dd)

def at.at(t: U32, ws: Sa.Wds()) -> Bool:
  Cd.Lim.at(Ad.Lim.at{U32.to_nat(t)}, Sa.Len(ws))

def inc.of2(ws: Sa.Wds()) -> U32:
  U32.inc(U32.from_nat(Sa.Len(ws)))

def code.Len(d: Nt.Ins, ws: Sa.Wds(), t: U32, hp: Em.Hp, me: Em.Self) -> List<&2, Em.Instr>:
  Em.Ins.code(d, U32.inc(U32.from_nat(Sa.Len(ws))), Em.At{t, hp}, me)

def wrap.grow(+ws: Sa.Wds(), d: Nt.Ins, t: U32, hp: Em.Hp, me: Em.Self) -> List<&2, Em.Instr>:
  Em.Put.wrap(Con{Em.Instr.grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), code.Len(d, ws, t, hp, me)))})

def room.Len(d: Nt.Ins, ws: Sa.Wds(), t: U32, hp: Em.Hp) -> Bool:
  Cd.Ins.room(d, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))

def num.next(+ws: Sa.Wds(), +w: Nt.Wd) -> {U32.from_nat(Sa.Len(Nt.Wds.snoc(ws, w))) == inc.of2(ws) : U32}:
  %Sa.snoc.len(ws, w) : {U32.from_nat(Sa.Len(Nt.Wds.snoc(ws, w))) == U32.from_nat(_) : U32}
  {==}

def valid.next(+ws: Sa.Wds(), +w: Nt.Wd, +c: Nt.Ins, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dd: Nat, h: K.Yes(is_valid.Len(c, ws, fs, ds, dd))) -> K.Yes(Nt.Ins.is_valid(c, Sa.Len(Nt.Wds.snoc(ws, w)), fs, ds, dd)):
  %Equal.sym(Nat, Sa.Len(Nt.Wds.snoc(ws, w)), 1n+Sa.Len(ws), Sa.snoc.len(ws, w)) : K.Yes(Nt.Ins.is_valid(c, _, fs, ds, dd))
  h

# b: whether the register hp is in a local, which does not change
def room.next(+ws: Sa.Wds(), +w: Nt.Wd, +c: Nt.Ins, +t: U32, +b: Bool, +b2: Bool, e: {b2 == b : Bool}, h: K.Yes(Cd.Ins.room(c, 1n+Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, b))) -> K.Yes(Cd.Ins.room(c, Sa.Len(Nt.Wds.snoc(ws, w)), Ad.Lim.at{U32.to_nat(t)}, b2)):
  %Equal.sym(Bool, b2, b, e) : K.Yes(Cd.Ins.room(c, Sa.Len(Nt.Wds.snoc(ws, w)), Ad.Lim.at{U32.to_nat(t)}, _))
  %Equal.sym(Nat, Sa.Len(Nt.Wds.snoc(ws, w)), 1n+Sa.Len(ws), Sa.snoc.len(ws, w)) : K.Yes(Cd.Ins.room(c, _, Ad.Lim.at{U32.to_nat(t)}, b))
  h

# The depth of a call
# -------------------

# The start of a function
# -----------------------

def here.fits(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+k0))):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, h4) = h3
  (a, _) = h4
  a

def here.valid(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> K.Yes(Nt.Ins.is_valid(c, k0, fs, ds, Nt.Fn.depth(f, ds))):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (a, _) = h3
  a

def here.labs(-fx: Ex.Wasm.Fixed, -o: Ms.Out, -n: Nu.Nums, -fs: List<&2, Nt.Fun>, -ds: List<&2, Nat>, -f: Nt.Fn, -k0: Nat, -c: Nt.Ins, h: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds)) -> Wl.Ins.labs(c, n):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, h4) = h3
  (_, a) = h4
  a

# sim: what the code of the function does
def entered(s: Nt.State, +f: Nt.Fn, +k0: Nat, +c: Nt.Ins, +us: Sa.Wds(), +xs: Pc.Els(), +p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +callers: Do.Frames(), +cs: Do.Asks(), +gl: Pc.Values(), +mem: Ms.Two, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ef: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k0, c}} : Maybe<&2, Nt.Fun>}, +here: Wl.Here(Nt.Fun{f, k0, c}, fx, o, n, fs, ds), +row: Ie.Row(n, us, xs), +el: {Sa.Len(us) == k0 : Nat}, +gb: Do.Glob(fx, n, gl, mem, s),
  sim: @+m0: Sa.Wds() -> @+gs: Sa.Wds() -> @+pages: Nat -> @+max: Nat -> @+oks: List<&2, Bool> -> St.Sim(c, us, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs)) ->
  Do.Does(Nt.Ins.run(p, c, us, s, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, k0, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, k0, c})))), Do.Store(o, gl, mem, s)), Co.Cost(Wl.Code(Nt.Fun{f, k0, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs):
  match s:
    case Nt.State{+m0, +gs, +pages, +max, +oks}:
      %el : Do.Does(Nt.Ins.run(p, c, us, s, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Wl.Code(Nt.Fun{f, _, c}, n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(Em.Fun.put(Nt.Fun{f, _, c})))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Wl.Code(Nt.Fun{f, _, c}, n), Wl.Most(p, fs, n)), o, n, callers, cs)
      +mm = Lc.Last(c, Sa.Len(us), 0n)
      +b = Bo.IsLoop(f, Sa.Len(us), c)
      +fm = St.fits.last(c, Sa.Len(us), (%Equal.sym(Nat, Sa.Len(us), k0, el) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+_))); here.fits(fx, o, n, fs, ds, f, k0, c, here) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))))))
      +hn = Lc.last.n(c, Sa.Len(us), 0n)
      +ls = {List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))) : Pc.Values()}
      %Equal.sym(Em.Body, Em.Fun.put(Nt.Fun{f, Sa.Len(us), c}), Bo.Shape(b, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), f, Sa.Len(us), U32.from_nat(Sa.Len(us)), c), Bo.shape(f, Sa.Len(us), c)) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Body.xs(_), n), Nil{}), Nil{}, Ca.Locals(Ie.Values(xs), F.Locals.types(Wl.Body.ls(_))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Body.xs(_), n), Wl.Most(p, fs, n)), o, n, callers, cs)
      %Equal.sym(Pc.Values(), Ca.Locals(Ie.Values(xs), F.Locals.types(Some{U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us))))})), List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us))))))), St.locals(Ie.Values(xs), U32.add(2, U32.sub(Bo.Seen.locals(Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}})), U32.from_nat(Sa.Len(us)))))) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Wl.Most(p, fs, n)), o, n, callers, cs)
      %Equal.sym(Em.Seen, Em.Ins.seen(c, U32.from_nat(Sa.Len(us)), Em.Seen{0, False{}}), Em.Seen{U32.from_nat(mm), Lc.Cells(c, False{})}, St.seen.is(c, Sa.Len(us), (%Equal.sym(Nat, Sa.Len(us), k0, el) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+_))); here.fits(fx, o, n, fs, ds, f, k0, c, here) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))))))) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(Bo.Seen.locals(_), U32.from_nat(Sa.Len(us))))))), Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Wl.Most(p, fs, n)), o, n, callers, cs)
      %St.tmp(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.from_nat(mm), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U322.to.from(mm, St.few.fits(mm, fm))) : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), _) == Some{Ste.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>}; St.zero.at(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), mm, Ie.row.len(us, xs, n, row), hn, (%Equal.sym(Nat, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), 2n+mm, Bo.declared(mm, Sa.Len(us), hn, fm)) : K.Yes(Nat.is_lt(mm, _)); K.le.lt(mm, 2n+mm, K.le.succ(mm, mm, K.le.refl(mm))) : K.Yes(Nat.is_lt(mm, Nat.add(Sa.Len(us), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))))) : {List.get(&2, Sx.Wasm.Value, List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))))), U32.to_nat(U32.from_nat(mm))) == Some{Ste.Value(0, 0)} : Maybe<&2, Sx.Wasm.Value>})) : Do.Does(Nt.Ins.run(p, c, us, Nt.State{m0, gs, pages, max, oks}, fs), p, fx, S.At(S.Env.top(callers, cs), C.As.code(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Nil{}), Nil{}, _, Ms.St(o, gl, pages, mem, oks)), Co.Cost(Lo.Low.code(Bo.Wrap(b, St.Own(c, Sa.Len(us), Bo.Me(b, f, Sa.Len(us)))), n), Wl.Most(p, fs, n)), o, n, callers, cs)
      St.start.if(b, f, ls, c, us, {==}, p, Wl.Most(p, fs, n), fx, o, n, callers, cs, gl, mem, m0, gs, pages, max, oks, fs, (%Equal.sym(Nat, Sa.Len(us), k0, el) : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, _, c}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, Sa.Len(us), c}} : Maybe<&2, Nt.Fun>}), Ie.row.locs(us, xs, St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))), n, row), (%Equal.sym(Nat, Sa.Len(us), k0, el) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+_))); here.fits(fx, o, n, fs, ds, f, k0, c, here) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c), 2n+Sa.Len(us))))), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(mm)), mm, U322.to.from(mm, St.few.fits(mm, fm))) : K.Yes(Nat.is_lt(1n+_, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))))); %Equal.sym(Nat, Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))), 2n+mm, (%Bo.declared(mm, Sa.Len(us), hn, fm) : {Sa.LenV(List.append(&2, Sx.Wasm.Value, Ie.Values(xs), St.Zeros(U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us)))))))) == _ : Nat}; St.len(Ie.Values(xs), U32.to_nat(U32.add(2, U32.sub(U32.from_nat(mm), U32.from_nat(Sa.Len(us))))), Sa.Len(us), Ie.row.len(us, xs, n, row)))) : K.Yes(Nat.is_lt(1n+mm, _)); K.le.lt(1n+mm, 2n+mm, K.le.refl(2n+mm))), gb, sim(m0, gs, pages, max, oks))

# The instructions
# ----------------

def ins(k: Nat, c: Nt.Ins, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +dd: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +tl: En.Blocks(bs), +md: Nu.Made(n), +wo: Wl.World(fs, fx, o, n, fs, ds), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +v: K.Yes(Nt.Ins.is_valid(c, Sa.Len(ws), fs, ds, dd)), +lb: Wl.Ins.labs(c, n), +rm: K.Yes(Cd.Ins.room(c, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))), +fr: K.Yes(Nat.is_le(Nat.add(dd, 1n+List.length(&2, Ex.Wasm.Frame, callers)), Pg.Program.frames())), +me: Em.Self, +rd: St.Again(me, fs, n, bs, t)) -> En.Code(Te3.run.State(k, c, ws, m, gs, pages, max, oks, fs), k, fx, o, n, Wl.Most(k, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Sa.code.Len(c, ws, t, hp, me)):
  match k c:
    case +v0 Nt.Ins.ret{+e}:
      Ir.ret(Nt.Exp.run(e, ws, m, gs, pages), v0, fx, o, n, Wl.Most(v0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, tl, md, lv, lb, v, {==})
    case +v0 Nt.Ins.trap{}:
      +t2 = Ms.St(o, gl, pages, mem, oks)
      +xs = {Em.Put.op(Em.Opcode.unreachable{}, Nil{}) : Pc.Is()}
      -t3 = Mov.Pos.Env(bs, callers, cs, n, xs, base, ls, t, h, l, o, gl, pages, mem, oks)
      +a = Nat.add(En.Depth(bs), Mov.Cost(xs, n, Wl.Most(v0, fs, n)))
      Inr{(t2, (cs, Run.wide(fx, t3, Run.Cfg.off{Run.End.trap{}, t2, cs}, 1n, 0n, a, 0n, Run.one(fx, t3, Run.Cfg.off{Run.End.trap{}, t2, cs}, 0n, S.unreachable(fx, S.Env{bs, 1n, callers, cs}, Nil{}, base, Fg.put(ls, t, Ste.Value(h, l)), t2)), K.le.trans(1n, Mov.Cost(xs, n, Wl.Most(v0, fs, n)), a, {==}, Lin.le.up(En.Depth(bs), Mov.Cost(xs, n, Wl.Most(v0, fs, n)))), {==})))}
    case 0n Nt.Ins.fix{+q, +x, +y, +a, +u, +es, +d}:
      -t16 = Wl.Test.labs(q, x, y, n)
      +t15 = Te3.of2.of2(u, es, fs, ds, dd)
      +t14 = Sa.all_valid.Len(es, ws)
      +t13: Nt.State = Nt.State{m, gs, pages, max, oks}
      -t12 = K.P2(La.Labs(a, n), Wl.p2.labs(es, n, d))
      +t10 = Nt.Test.is_valid(q)
      +t9 = Sa.is_valid.Len(a, ws)
      +t8 = Sa.is_valid.Len(y, ws)
      +t7 = Sa.is_valid.Len(x, ws)
      +t6 = Em.Call.put(u, es, Em.At{t, hp}, Em.Need.put(t, Nil{}))
      +t5 = Em.Ins.code(d, inc.of2(ws), Em.At{t, Em.Hp.whole(hp)}, me)
      +t11 = Em.Put.set(U32.from_nat(Sa.Len(ws)), t5)
      +t4 = K.and.l(t10 && t7 && t8 && t9, t14, K.and.l(t10 && t7 && t8 && t9 && t14, t15, K.and.l(t10 && t7 && t8 && t9 && t14 && t15, is_valid.Len(d, ws, fs, ds, dd), v)))
      Ins.if(Te2.run.run(q, x, ws, m, gs, pages, y), Te2.run.run(q, x, ws, m, gs, pages, y), {==}, Nt.Exp.run(a, ws, m, gs, pages), w2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w2), t13, fs), u0 => Nt.Res.more{}, 0n, fx, o, n, Wl.Most(0n, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{Em.Instr.if{Te3.put.At(a, t, hp), t6}, t11}), Te3.put.At(a, t, hp), t6, t11, c => ec => It.test(q, x, y, Con{Em.Instr.if{Te3.put.At(a, t, hp), t6}, t11}, fx, o, n, Wl.Most(0n, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c, md, K.p2.fst(t16, t12, lb), K.and.l(t10 && t7 && t8, t9, t4), lv, ec), h22 => l22 => Ix.word(Nt.Exp.run(a, ws, m, gs, pages), w2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w2), t13, fs), 0n, fx, o, n, Wl.Most(0n, fs, n), bs, callers, cs, base, ls, t, gl, mem, h22, l22, ws, m, gs, pages, max, oks, hp, a, t5, K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), md, K.p2.fst(La.Labs(a, n), Wl.p2.labs(es, n, d), K.p2.snd(t16, t12, lb)), K.and.r(t10 && t7 && t8, t9, t4), {==}, lv, w => gl2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), t13, fs), 0n, fx, o, n, Wl.Most(0n, fs, n), bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, Em.Ins.code(d, _, Em.At{t, Em.Hp.whole(hp)}, me)); ins(0n, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, Em.Hp.whole(hp), tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(t10 && t7 && t8 && t9 && t14 && t15, is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.labs(es, n, d), K.p2.snd(t16, t12, lb))), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(0n, d, Nt.Wds.snoc(ws, w), t13, fs), 0n, fx, o, n, Wl.Most(0n, fs, n), bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, t5))), h22 => l22 => Inr{{==}})
    case 0n Nt.Ins.call{_, _, _}:
      Inr{{==}}
    case 0n Nt.Ins.jump{_, _}:
      Inr{{==}}
    case 0n Nt.Ins.goto{_, _}:
      Inr{{==}}
    case +k0 Nt.Ins.let{+e, +d}:
      +t18: Nt.State = Nt.State{m, gs, pages, max, oks}
      +t17 = code.Len(d, ws, t, hp, me)
      +t19 = Em.Put.set(U32.from_nat(Sa.Len(ws)), t17)
      Il.let(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t18, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, t19), t17, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t19, Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv,
        w => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t18, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t18, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, t17)))
    case +k0 Nt.Ins.if{+q, +x, +y, +a, +b}:
      -t32 = Wl.Test.labs(q, x, y, n)
      +t31 = Nt.Test.is_valid(q)
      +t30 = Sa.is_valid.Len(y, ws)
      +t29 = Sa.is_valid.Len(x, ws)
      +t28 = Em.Ins.code(b, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, Em.Self.in(me))
      +t27 = Em.Ins.code(a, U32.from_nat(Sa.Len(ws)), Em.At{t, hp}, Em.Self.in(me))
      -t26 = Cd.Ins.room(b, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))
      +t25 = Cd.Ins.room(a, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(hp))
      -t24 = K.P2(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n))
      +t23 = Ag.in(me, fs, n, bs, t, Ex.Wasm.Label{1n, None{}, Nil{}, Te3.sub.of2(base), Nil{}}, rd)
      +t22 = Nt.Ins.is_valid(a, Sa.Len(ws), fs, ds, dd)
      +t21: Em.Instr = Em.Instr.if{t27, t28}
      +t20 = K.and.l(t31 && t29 && t30 && t22, Nt.Ins.is_valid(b, Sa.Len(ws), fs, ds, dd), v)
      Il.if(Te2.run.run(q, x, ws, m, gs, pages, y), Te2.run.run(q, x, ws, m, gs, pages, y), {==}, u => Te3.run.State(k0, a, ws, m, gs, pages, max, oks, fs), u => Te3.run.State(k0, b, ws, m, gs, pages, max, oks, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, Em.Test.put(q, x, y, Em.At{t, hp}, Con{t21, Nil{}}), t27, t28, tl, c0 => ec => It.test(q, x, y, Con{t21, Nil{}}, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, c0, md, K.p2.fst(t32, t24, lb), K.and.l(t31 && t29 && t30, t22, t20), lv, ec),
        tl2 => h2 => l2 => ins(k0, a, fs, ds, dd, fx, o, n, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Te3.sub.of2(base), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, tl2, md, wo, lv, K.and.r(t31 && t29 && t30, t22, t20), K.p2.fst(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n), K.p2.snd(t32, t24, lb)), K.and.l(t25, t26, rm), fr, Em.Self.in(me), t23),
        tl2 => h2 => l2 => ins(k0, b, fs, ds, dd, fx, o, n, Con{Ex.Wasm.Label{1n, None{}, Nil{}, Te3.sub.of2(base), Nil{}}, bs}, callers, cs, base, ls, t, gl, mem, h2, l2, ws, m, gs, pages, max, oks, hp, tl2, md, wo, lv, K.and.r(t31 && t29 && t30 && t22, Nt.Ins.is_valid(b, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(Wl.Ins.labs(a, n), Wl.Ins.labs(b, n), K.p2.snd(t32, t24, lb)), K.and.r(t25, t26, rm), fr, Em.Self.in(me), t23))
    case +k0 Nt.Ins.store{+a, +i, +e, +d}:
      +t40 = Sa.code.Len(d, ws, t, hp, me)
      +t39 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t38 = Sa.is_valid.Len(e, ws)
      +t37 = Sa.is_valid.Len(a, ws)
      +t36 = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t35 = K.and.l(t37 && t38, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      +t34 = Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, t40}))
      +t33 = Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv)
      Is.store(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), i, e, k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(a, Em.At{t, hp}, t34), t40, tl, md, lv, w => ew => Se.exp(a, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t34, Nil{}, h, l, w, t39, md, hp, ws, m, gs, pages, t36, t33, K.p2.fst(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb), K.and.l(t37, t38, t35), ew),
        w => ew => y => h2 => l2 => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Con{Em.Instr.store{Em.Eight(i)}, t40}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, t39, md, hp, ws, m, gs, pages, t36, t33, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), K.and.r(t37, t38, t35), ew), m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(t37 && t38, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), rm, fr, me, rd))
    case +k0 Nt.Ins.set{0n, +e, +d}:
      +t41 = Em.Ins.code(d, U32.from_nat(Sa.Len(ws)), Em.At{t, Em.Hp.whole(hp)}, me)
      Ig.set.hp(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Em.Hp.set(hp, t41)), t41, tl, md, lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Hp.set(hp, t41), Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.r(Nat.is_lt(0n, 8n), Sa.is_valid.Len(e, ws), K.and.l(Nat.is_lt(0n, 8n) && Sa.is_valid.Len(e, ws), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)), ew),
        w => gl2 => ls2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, ws, m, Nt.Wds.set(gs, 0n, w), pages, max, oks, Em.Hp.whole(hp), tl, md, wo, lv2, K.and.r(Nat.is_lt(0n, 8n) && Sa.is_valid.Len(e, ws), Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), (%Equal.sym(Bool, Ce.Hp.is_local(Em.Hp.whole(hp)), Ce.Hp.is_local(hp), Cd.whole.local(hp)) : K.Yes(Cd.Ins.room(d, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, _)); rm : K.Yes(Cd.Ins.room(d, Sa.Len(ws), Ad.Lim.at{U32.to_nat(t)}, Ce.Hp.is_local(Em.Hp.whole(hp))))), fr, me, rd))
    case +k0 Nt.Ins.set{1n++j, +e, +d}:
      +t44 = Sa.code.Len(d, ws, t, hp, me)
      +t43 = Sa.is_valid.Len(e, ws)
      +t42 = K.and.l(Nat.is_lt(1n+j, 8n) && t43, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      Ig.set.reg(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), j, k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, t44}), t44, tl, md, lv, K.and.l(Nat.is_lt(1n+j, 8n), t43, t42), w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Con{Em.Instr.reg_set{U32.from_nat(1n+j)}, t44}, Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.r(Nat.is_lt(1n+j, 8n), t43, t42), ew),
        w => gl2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl2, mem, h2, l2, ws, m, Nt.Wds.set(gs, 1n+j, w), pages, max, oks, hp, tl, md, wo, lv2, K.and.r(Nat.is_lt(1n+j, 8n) && t43, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), rm, fr, me, rd))
    case +k0 Nt.Ins.put{+a, +x, +e, +d}:
      -t57 = Wl.p2.Labs(e, n, d)
      +t56 = Sa.code.Len(d, ws, t, hp, me)
      +t55: S.Env = S.Env{bs, 1n, callers, cs}
      +t53 = Sa.is_valid.Len(e, ws)
      -t52 = K.P2(La.Labs(x, n), t57)
      +t51 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t50 = Sa.is_valid.Len(x, ws)
      +t49 = Sa.is_valid.Len(a, ws)
      +t48 = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t47 = Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), t55, base, oks, lv)
      +t46 = K.and.l(t49 && t50 && t53, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      +t45 = Em.Put.add(Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store8{}, t56})))
      +t54 = Em.Exp.put(x, Em.At{t, hp}, t45)
      Ip.put(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), {==}, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), {==}, Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), e, k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(a, Em.At{t, hp}, t54), t54, t56, tl, md, lv, w => ew => Se.exp(a, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), t55, base, ls, t, gl, pages, mem, oks}, t54, Nil{}, h, l, w, t51, md, hp, ws, m, gs, pages, t48, t47, K.p2.fst(La.Labs(a, n), t52, lb), K.and.l(t49, t50, K.and.l(t49 && t50, t53, t46)), ew),
        w => ew => st => h2 => l2 => Se.exp(x, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), t55, base, ls, t, gl, pages, mem, oks}, t45, st, h2, l2, w, t51, md, hp, ws, m, gs, pages, t48, t47, K.p2.fst(La.Labs(x, n), t57, K.p2.snd(La.Labs(a, n), t52, lb)), K.and.r(t49, t50, K.and.l(t49 && t50, t53, t46)), ew), w => ew => y => h2 => l2 => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), t55, base, ls, t, gl, pages, mem, oks}, Con{Em.Instr.store8{}, t56}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, t51, md, hp, ws, m, gs, pages, t48, t47, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(x, n), t57, K.p2.snd(La.Labs(a, n), t52, lb))), K.and.r(t49 && t50, t53, t46), ew), m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(t49 && t50 && t53, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(x, n), t57, K.p2.snd(La.Labs(a, n), t52, lb))), rm, fr, me, rd))
    case +k0 Nt.Ins.grow{+e, +d}:
      Iw.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Te2.run.snoc(k0, d, ws, w, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, wrap.grow(ws, d, t, hp, me)), code.Len(d, ws, t, hp, me), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, wrap.grow(ws, d, t, hp, me), Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew),
        w => p2 => oks2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, p2, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, code.Len(d, ws, t, hp, me))))
    case +k0 Nt.Ins.flat_get{+e, +d}:
      +t60: Nt.State = Nt.State{m, gs, pages, max, oks}
      +t59 = code.Len(d, ws, t, hp, me)
      +t58 = Em.Put.wrap(Con{Em.Instr.flat_load{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), t59)})
      If.get(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t60, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, t58), t59, K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t58, Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew),
        w => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t60, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), t60, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, pages, oks, t59)))
    case +k0 Nt.Ins.flat_set{+a, +e, +d}:
      +t68 = Sa.code.Len(d, ws, t, hp, me)
      +t67 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t66 = Sa.is_valid.Len(e, ws)
      +t65 = Sa.is_valid.Len(a, ws)
      +t64 = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t63 = Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.flat_store{}, t68}))
      +t62 = K.and.l(t65 && t66, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      +t61 = Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv)
      If.set(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, e, Em.Exp.put(a, Em.At{t, hp}, t63), t68, lv, w => ew => Se.exp(a, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t63, Nil{}, h, l, w, t67, md, hp, ws, m, gs, pages, t64, t61, K.p2.fst(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb), K.and.l(t65, t66, t62), ew),
        w => ew => y => h2 => l2 => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Con{Em.Instr.flat_store{}, t68}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, t67, md, hp, ws, m, gs, pages, t64, t61, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), K.and.r(t65, t66, t62), ew), m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(t65 && t66, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), rm, fr, me, rd))
    case +k0 Nt.Ins.flat_grow{+e, +d}:
      +t70 = code.Len(d, ws, t, hp, me)
      +t69 = Em.Put.wrap(Con{Em.Instr.flat_grow{}, Em.Put.op(Em.Opcode.extend_s{}, Em.Put.set(U32.from_nat(Sa.Len(ws)), t70))})
      If.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Te2.run.snoc(k0, d, ws, w, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, t69), t70, K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t69, Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew),
        w => m2 => mem2 => oks2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs, pages, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, Nt.Wds.snoc(ws, w), m2, gs, pages, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs, pages, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks2, t70)))
    case +k0 Nt.Ins.cell{+y, +es, +d}:
      +t74 = Ce.Hp.is_local(hp)
      -t72 = room.Len(d, ws, t, hp)
      +t71 = Em.Hp.past(hp, List.length(&2, Nt.Exp, es))
      +t73 = Em.Ins.code(d, inc.of2(ws), Em.At{t, t71}, me)
      Ih.cell(Nt.Exp.runs(es, ws, m, gs, pages), y, es, w => s2 => Te2.run.snoc(k0, d, ws, w, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, t73, K.and.l(at.at(t, ws), t72, K.and.r(t74, (at.at(t, ws) && t72), rm)), md, K.p2.fst(La.Cell.labs(n, y), Wl.p2.labs(es, n, d), lb), K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Cell.labs(n, y), Wl.p2.labs(es, n, d), lb)), K.and.l(Sa.all_valid.Len(es, ws), is_valid.Len(d, ws, fs, ds, dd), v), {==}, lv, K.and.l(t74, (at.at(t, ws) && t72), rm),
        w => m2 => gs2 => mem2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs2, pages, max, oks}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, Em.Ins.code(d, _, Em.At{t, t71}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, Nt.Wds.snoc(ws, w), m2, gs2, pages, max, oks, t71, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.all_valid.Len(es, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Cell.labs(n, y), Wl.p2.labs(es, n, d), lb)), room.next(ws, w, d, t, t74, Ce.Hp.is_local(t71), Cd.past.local(hp, List.length(&2, Nt.Exp, es)), K.and.r(at.at(t, ws), t72, K.and.r(t74, (at.at(t, ws) && t72), rm))), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m2, gs2, pages, max, oks}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem2, h2, l2, pages, oks, t73)))
    case 1n++p Nt.Ins.call{+u, +es, +d}:
      -t78 = is_valid.Len(d, ws, fs, ds, dd)
      +t77 = Sa.all_valid.Len(es, ws)
      +t76 = Te3.of2.of2(u, es, fs, ds, dd)
      +t75 = Em.Ins.code(d, inc.of2(ws), Em.At{t, Em.Hp.whole(hp)}, me)
      Ins2.run(Nt.Exp.runs(es, ws, m, gs, pages), es, w3 => s => Te.run.snoc(p, d, ws, w3, s, fs), r => Nt.Res.then(r, w3 => s => Te.run.snoc(p, d, ws, w3, s, fs)), r => {==}, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, u, fs, ds, Em.Put.set(U32.from_nat(Sa.Len(ws)), t75), En.Depth(bs), f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => ef => +here => row => +el => gb => dep => entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
          m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1)), wo, md, K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lb), K.and.l(t77, t76, K.and.l(t77 && t76, t78, v)), {==}, lv, Cl.frames.next(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd), K.and.r(t77, t76, K.and.l(t77 && t76, t78, v))), fr), f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0), w3 => s => hi => lo => h32 => l32 => gl32 => mem32 => cs32 => ri => hg => Ins5.after.state(s, w2 => s2 => Te.run.snoc(p, d, ws, w2, s2, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs32, base, ls, t, gl32, mem32, h32, l32, ws, hp, t75, w3, hi, lo, ri, Li.locs(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.shape(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), hg, w => m3 => gs3 => pages3 => max3 => oks3 => gl3 => mem3 => cs3 => ls3 => h3 => l3 => lv3 => (%num.next(ws, w) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, Em.Ins.code(d, _, Em.At{t, Em.Hp.whole(hp)}, me)); ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, Nt.Wds.snoc(ws, w), m3, gs3, pages3, max3, oks3, Em.Hp.whole(hp), tl, md, wo, lv3, valid.next(ws, w, d, fs, ds, dd, K.and.r(t77 && t76, t78, v)), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(Em.Hp.whole(hp)), Cd.whole.local(hp), K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, t75))))
    case 1n++p Nt.Ins.fix{+q, +x, +y, +a, +u, +es, +d}:
      +t93 = K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)
      -t92 = Wl.p2.labs(es, n, d)
      +t91 = Em.Hp.whole(hp)
      +t90 = Te3.of2.of2(u, es, fs, ds, dd)
      -t89 = Wl.Test.labs(q, x, y, n)
      +t88 = Em.Ins.code(d, inc.of2(ws), Em.At{t, t91}, me)
      +t87 = Sa.all_valid.Len(es, ws)
      +t86 = Nt.Test.is_valid(q)
      -t85 = K.P2(La.Labs(a, n), t92)
      +t84 = Sa.is_valid.Len(a, ws)
      +t83 = Sa.is_valid.Len(y, ws)
      +t82 = Sa.is_valid.Len(x, ws)
      +t81 = K.and.r(t86 && t82 && t83 && t84 && t87 && t90, is_valid.Len(d, ws, fs, ds, dd), v)
      +t80 = K.and.l(t86 && t82 && t83 && t84 && t87 && t90, is_valid.Len(d, ws, fs, ds, dd), v)
      +t79 = K.and.l(t86 && t82 && t83 && t84 && t87, t90, t80)
      +t94 = K.and.l(t86 && t82 && t83 && t84, t87, t79)
      Ix.fix(q, x, y, a, u, es, d, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, t88, f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => ef => +here => row => +el => gb => dep => entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
          m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1)), wo, md, K.p2.fst(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), t92, K.p2.snd(t89, t85, lb))), K.and.r(t86 && t82 && t83 && t84, t87, t79), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), K.p2.fst(t89, t85, lb), K.and.l(t86 && t82 && t83, t84, t94), K.p2.fst(La.Labs(a, n), t92, K.p2.snd(t89, t85, lb)), K.and.r(t86 && t82 && t83, t84, t94), lv, Cl.frames.next(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, List.length(&2, Nt.Exp, es)), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), dd), K.and.r(t86 && t82 && t83 && t84 && t87, t90, t80)), fr), f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0),
        w => gl2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, Em.Ins.code(d, _, Em.At{t, t91}, me)); ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, pages, max, oks, t91, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, t81), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), t92, K.p2.snd(t89, t85, lb))), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(t91), Cd.whole.local(hp), t93), fr, me, rd) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, pages, max, oks}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls2, t, gl2, mem, h2, l2, pages, oks, t88)),
        w => m3 => gs3 => pages3 => max3 => oks3 => gl3 => mem3 => cs3 => ls3 => h3 => l3 => lv3 => (%num.next(ws, w) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, Em.Ins.code(d, _, Em.At{t, t91}, me)); ins(1n+p, d, fs, ds, dd, fx, o, n, bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, Nt.Wds.snoc(ws, w), m3, gs3, pages3, max3, oks3, t91, tl, md, wo, lv3, valid.next(ws, w, d, fs, ds, dd, t81), K.p2.snd(Wl.Exps.labs(es, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), t92, K.p2.snd(t89, t85, lb))), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(t91), Cd.whole.local(hp), t93), fr, me, rd) : En.Code(Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ws, w), Nt.State{m3, gs3, pages3, max3, oks3}, fs), 1n+p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs3, base, ls3, t, gl3, mem3, h3, l3, pages3, oks3, t88)))
    case 1n++p Nt.Ins.jump{+f, +es}:
      +t96 = Sa.all_valid.Len(es, ws)
      +t95 = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      Ag.jump(me, Nt.Exp.runs(es, ws, m, gs, pages), f, es, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => +ef => +here => row => +el => gb => +dep => entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
          m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1)), wo, md, lb, K.and.l(t96, t95, K.and.l(t96 && t95, Nat.is_le(Nt.Fn.depth(f, ds), dd), v)), {==}, lv, Cl.frames.same(Nt.Fn.depth(f, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.and.r(t96 && t95, Nat.is_le(Nt.Fn.depth(f, ds), dd), v), fr), f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0),
        f0 => k1 => c1 => us0 => ls0 => h0 => l0 => m0 => gs0 => pages0 => max0 => oks0 => gl0 => mem0 => fr0 => cs0 => ef => eb => +here => a0 => +el => r0 => gb => dep => (%el : En.Code(Te3.run.State(p, c1, us0, m0, gs0, pages0, max0, oks0, fs), p, fx, o, n, Wl.Most(p, fs, n), [St.Lab(f0, _, c1, n)], fr0, cs0, Nil{}, ls0, U32.from_nat(Lc.Last(c1, _, 0n)), gl0, mem0, h0, l0, pages0, oks0, St.Own(c1, _, Em.Self.loop{f0, _, 0n})); +sl = Equal.sym(Nat, Sa.Len(us0), k1, el); St.whole(Em.Self.loop{f0, Sa.Len(us0), 0n}, [St.Lab(f0, Sa.Len(us0), c1, n)], ((0n, (Some{C.As.code(Lo.Low.code(St.Own(c1, Sa.Len(us0), Em.Self.loop{f0, Sa.Len(us0), 0n}), n), Nil{})}, (0n, {==}))), Unit{}), ls0, h0, l0, c1, us0, p, Wl.Most(p, fs, n), fx, o, n, fr0, cs0, gl0, mem0, m0, gs0, pages0, max0, oks0, fs, (c1, ((%Equal.sym(Nat, Sa.Len(us0), k1, el) : {Nt.Fun.find(fs, f0) == Some{Nt.Fun{f0, _, c1}} : Maybe<&2, Nt.Fun>}; ef : {Nt.Fun.find(fs, f0) == Some{Nt.Fun{f0, Sa.Len(us0), c1}} : Maybe<&2, Nt.Fun>}), ((%sl : K.Yes(Bo.IsLoop(f0, _, c1)); eb : K.Yes(Bo.IsLoop(f0, Sa.Len(us0), c1))), ({==}, ({==}, {==}))))), a0, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c1), 2n+_))); here.fits(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(N.fits(32n, Nat.add(Cd.Ins.binds(c1), 2n+Sa.Len(us0))))), (%sl : K.Yes(Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c1, _, 0n))), Sa.LenV(ls0))); r0 : K.Yes(Nat.is_lt(1n+U32.to_nat(U32.from_nat(Lc.Last(c1, Sa.Len(us0), 0n))), Sa.LenV(ls0)))), gb, me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m0, gs0, pages0, max0, oks0, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1))), rd)
    case 1n++p Nt.Ins.goto{+e, +es}:
      +t100 = Te3.any_takes.of2(fs, es)
      +t99 = Sa.is_valid.Len(e, ws)
      +t98 = Sa.all_valid.Len(es, ws)
      +t97 = K.and.l(t99 && t98 && t100, Nat.is_le(Nt.Call.limit(), dd), v)
      Io.goto(Nt.Exp.runs(es, ws, m, gs, pages), es, e, p, fx, o, n, Wl.Most(1n+p, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, fs, ds, f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => ef => +here => row => +el => gb => dep => entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
          m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1)), wo, md, K.p2.snd(Wl.Exps.labs(es, n), La.Labs(e, n), lb), K.and.l(t99, t98, K.and.l(t99 && t98, t100, t97)), K.p2.fst(Wl.Exps.labs(es, n), La.Labs(e, n), lb), K.and.r(t99, t98, K.and.l(t99 && t98, t100, t97)), {==}, lv, g1 => Cl.frames.same(Nt.Fn.depth(g1, ds), dd, List.length(&2, Ex.Wasm.Frame, callers), Pg.Program.frames(), K.le.trans(Nt.Fn.depth(g1, ds), Nt.Call.limit(), dd, {\{Nt.Fn.rt: u2 => A.min.r(Maybe.default(&2, Nat, List.get(&2, Nat, ds, u2), Nt.Call.limit()), Nt.Call.limit()); \{Nt.Fn.def: _ => _ => _ => {==}; \{}}} : @g2: Nt.Fn -> K.Yes(Nat.is_le(Nt.Fn.depth(g2, ds), Nt.Call.limit()))}(g1), K.and.r(t99 && t98 && t100, Nat.is_le(Nt.Call.limit(), dd), v)), fr), f0 => d0 => e0 => Wl.cost(fs, f0, d0, n, Wl.Most(p, fs, n), e0), K.and.r(t99 && t98, t100, t97))
    case +k0 Nt.Ins.flat_grow{+e, +d}:
      Iw.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Te2.run.snoc(k0, d, ws, w, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, wrap.grow(ws, d, t, hp, me)), code.Len(d, ws, t, hp, me), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, wrap.grow(ws, d, t, hp, me), Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew),
        w => p2 => oks2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, p2, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, code.Len(d, ws, t, hp, me))))
    case +k0 Nt.Ins.flat_set{+a, +e, +d}:
      +t108 = Sa.code.Len(d, ws, t, hp, me)
      +t107 = Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t106 = Sa.is_valid.Len(e, ws)
      +t105 = Sa.is_valid.Len(a, ws)
      +t104 = Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)
      +t103 = K.and.l(t105 && t106, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v)
      +t102 = Em.Put.wrap(Em.Exp.put(e, Em.At{t, hp}, Con{Em.Instr.store{Em.Eight(i)}, t108}))
      +t101 = Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv)
      Is.store(Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(a, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, {==}, s2 => Nt.Ins.run(k0, d, ws, s2, fs), i, e, k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(a, Em.At{t, hp}, t102), t108, tl, md, lv, w => ew => Se.exp(a, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, t102, Nil{}, h, l, w, t107, md, hp, ws, m, gs, pages, t104, t101, K.p2.fst(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb), K.and.l(t105, t106, t103), ew),
        w => ew => y => h2 => l2 => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Con{Em.Instr.store{Em.Eight(i)}, t108}, Con{Fg.El.u{y}, Nil{}}, h2, l2, w, t107, md, hp, ws, m, gs, pages, t104, t101, K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), K.and.r(t105, t106, t103), ew), m2 => mem2 => h2 => l2 => lv2 => ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls, t, gl, mem2, h2, l2, ws, m2, gs, pages, max, oks, hp, tl, md, wo, lv2, K.and.r(t105 && t106, Nt.Ins.is_valid(d, Sa.Len(ws), fs, ds, dd), v), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), K.p2.snd(La.Labs(a, n), Wl.p2.Labs(e, n, d), lb)), rm, fr, me, rd))
    case +k0 Nt.Ins.flat_get{+e, +d}:
      Iw.grow(Nt.Exp.run(e, ws, m, gs, pages), Nt.Exp.run(e, ws, m, gs, pages), {==}, w => s2 => Te2.run.snoc(k0, d, ws, w, s2, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, Em.Exp.put(e, Em.At{t, hp}, wrap.grow(ws, d, t, hp, me)), code.Len(d, ws, t, hp, me), K.and.l(at.at(t, ws), room.Len(d, ws, t, hp), rm), lv, w => ew => Se.exp(e, Pc.Pl{fx, o, n, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, wrap.grow(ws, d, t, hp, me), Nil{}, h, l, w, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, Wl.Most(k0, fs, n), S.Env{bs, 1n, callers, cs}, base, oks, lv), K.p2.fst(La.Labs(e, n), Wl.Ins.labs(d, n), lb), K.and.l(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v), ew),
        w => p2 => oks2 => ls2 => h2 => l2 => lv2 => (%num.next(ws, w) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, Em.Ins.code(d, _, Em.At{t, hp}, me)); ins(k0, d, fs, ds, dd, fx, o, n, bs, callers, cs, base, ls2, t, gl, mem, h2, l2, Nt.Wds.snoc(ws, w), m, gs, p2, max, oks2, hp, tl, md, wo, lv2, valid.next(ws, w, d, fs, ds, dd, K.and.r(Sa.is_valid.Len(e, ws), is_valid.Len(d, ws, fs, ds, dd), v)), K.p2.snd(La.Labs(e, n), Wl.Ins.labs(d, n), lb), room.next(ws, w, d, t, Ce.Hp.is_local(hp), Ce.Hp.is_local(hp), {==}, K.and.r(at.at(t, ws), room.Len(d, ws, t, hp), rm)), fr, me, rd) : En.Code(Nt.Ins.run(k0, d, Nt.Wds.snoc(ws, w), Nt.State{m, gs, p2, max, oks2}, fs), k0, fx, o, n, Wl.Most(k0, fs, n), bs, callers, cs, base, ls2, t, gl, mem, h2, l2, p2, oks2, code.Len(d, ws, t, hp, me))))
# The functions
# -------------

def calls(+p: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +wo: Wl.World(fs, fx, o, n, fs, ds), +md: Nu.Made(n)) -> Ic.Calls(p, fx, o, n, fs, ds):
  f0 => k1 => c1 => us0 => xs0 => s0 => gl0 => mem0 => fr0 => cs0 => ef => +here => row => +el => gb => dep => entered(s0, f0, k1, c1, us0, xs0, p, fx, o, n, fr0, cs0, gl0, mem0, fs, ds, ef, here, row, el, gb,
          m1 => gs1 => pages1 => max1 => oks1 => me1 => bs1 => tl1 => hp1 => ls1 => t1 => h1 => l1 => rd1 => lv1 => rm1 => ins(p, c1, fs, ds, Nt.Fn.depth(f0, ds), fx, o, n, bs1, fr0, cs0, Nil{}, ls1, t1, gl0, mem0, h1, l1, us0, m1, gs1, pages1, max1, oks1, hp1, tl1, md, wo, lv1, (%Equal.sym(Nat, Sa.Len(us0), k1, el) : K.Yes(Nt.Ins.is_valid(c1, _, fs, ds, Nt.Fn.depth(f0, ds))); here.valid(fx, o, n, fs, ds, f0, k1, c1, here) : K.Yes(Nt.Ins.is_valid(c1, Sa.Len(us0), fs, ds, Nt.Fn.depth(f0, ds)))), here.labs(fx, o, n, fs, ds, f0, k1, c1, here), rm1, dep, me1, rd1))
