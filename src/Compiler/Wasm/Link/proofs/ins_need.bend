# Link: the word none ends a function
# ===================================
#
# need: the code Em.Need.put after a call.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/cost.bend as Co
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
import ./sim_part.bend as Pa
import ./does.bend as Do
import ./moves.bend as Mo
import ./live.bend as Li
import ./ends.bend as En
import ./equal.bend as Eq
import ./finds.bend as Fi
import ./seen.bend as Sn
import ./ins_ret.bend as Ir

# The word is none
# ----------------

# the function ends
def ends(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +rd: Fg.InLocals(t, ls)) -> R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), 1n+Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), 0n):
  +a = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  +b = Mo.Pos(S.Env.in(S.Env{bs, 1n, callers, cs}, 0n, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n)), n, Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), Nil{}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  +c = Mo.Pos(S.Env.in(S.Env{bs, 1n, callers, cs}, 0n, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n)), n, Em.Put.op(Em.Opcode.return{}, Nil{}), Con{Fg.El.w{0, 2}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  R.trans(fx, a, b, R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), 1n+Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), 0n, R.one(fx, a, b, Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), S.when(fx, S.Env{bs, 1n, callers, cs}, True{}, C.As.code(Lo.Low.code(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n), Nil{}), Nil{}, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), base, Fg.put(ls, t, Ps.Value(hi, lo)), Ms.St(o, gl, pages, mem, oks))),
    R.trans(fx, b, c, R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), 2n, 0n, Pa.frag(Pc.Pl{fx, o, n, z, S.Env.in(S.Env{bs, 1n, callers, cs}, 0n, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n)), base, ls, t, gl, pages, mem, oks}, Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), Em.Put.op(Em.Opcode.return{}, Nil{}), [Fg.Fr.as{C.As.i64{0, 2}}], Nil{}, hi, lo, Con{Fg.El.w{0, 2}, Nil{}}, hi, lo, rd, {==}, {==}),
      R.wide(fx, c, R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), 1n, 0n, 2n, 0n, R.one(fx, c, R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), 0n, S.ret(fx, S.Env.in(S.Env{bs, 1n, callers, cs}, 0n, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n)), Ps.Value(0, 2), Nil{}, base, Fg.put(ls, t, Ps.Value(hi, lo)), Ms.St(o, gl, pages, mem, oks), {==})), {==}, {==})))

# The word is not none
# --------------------

# the code finds it in the local t again
def stays(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +pages: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +rd: Fg.InLocals(t, ls)) -> R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), 2n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), 1n):
  +a = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  +b = S.At(S.Env.in(S.Env{bs, 1n, callers, cs}, 0n, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n)), Nil{}, base, Fg.put(ls, t, Ps.Value(hi, lo)), Ms.St(o, gl, pages, mem, oks))
  +c = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Put.get(t, Nil{}), Nil{}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  +d = Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks))
  R.trans(fx, a, b, d, 2n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), 1n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), 1n, R.one(fx, a, b, 1n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), S.when(fx, S.Env{bs, 1n, callers, cs}, False{}, C.As.code(Lo.Low.code(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n), Nil{}), Nil{}, C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), base, Fg.put(ls, t, Ps.Value(hi, lo)), Ms.St(o, gl, pages, mem, oks))),
    R.trans(fx, b, c, d, 1n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), Mo.Cost(Em.Put.get(t, Nil{}), n, z), 1n, R.one(fx, b, c, Mo.Cost(Em.Put.get(t, Nil{}), n, z), S.end(fx, S.Env{bs, 1n, callers, cs}, 0n, Nat.sub(List.length(&2, Sx.Wasm.Value, base), 0n), C.As.code(Lo.Low.code(Em.Put.get(t, Nil{}), n), Nil{}), base, Fg.put(ls, t, Ps.Value(hi, lo)), Ms.St(o, gl, pages, mem, oks))),
      Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Put.get(t, Nil{}), Nil{}, [Fg.Fr.get{}], Nil{}, hi, lo, Con{Fg.El.w{hi, lo}, Nil{}}, hi, lo, rd, {==}, {==})))

# After a call
# ------------

# the test of the code is that of Native
def is.none(+w: Nt.Wd, +n: Nu.Nums, +hi: U32, +lo: U32, +c: Bool, +md: Nu.Made(n), ri: Re.Is(n, w, hi, lo), +e: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{c} : Maybe<&2, Bool>}) -> {Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}:
  +wh = Sn.whole(w, Nt.Test.none{}, w, n, hi, lo, c, ri, e)
  %Equal.sym(U32, hi, Re.Hi(n, w), Fi.hx.eq(w, n, hi, lo, wh)) : {Bool.and(U32.is_eq(_, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}
  %Equal.sym(U32, lo, Re.Lw(n, w), Fi.lx.eq(w, n, hi, lo, wh)) : {Bool.and(U32.is_eq(Re.Hi(n, w), 4294967295), U32.is_eq(_, 4294967295)) == c : Bool}
  Eq.none(w, n, w, c, md, Sn.Whole.ok(n, w, hi, lo, wh), e)

# the code before the test: the word is in the local t too
def asks(+fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +pages: Nat, +oks: List<&2, Bool>, +hi: U32, +lo: U32, +c: Bool, +rd: Fg.InLocals(t, ls), +e: {Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295)) == c : Bool}) -> R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{c}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z)):
  %e : R.Goes(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{_}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z))
  Pa.frag(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Need.put(t, Nil{}), Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, [Fg.Fr.tee{}, Fg.Fr.as{C.As.mask{C.Mask.ones{}}}, Fg.Fr.as{C.As.op{C.Op.rel{Sx.Wasm.Relop.eq{}}}}], Con{Fg.El.w{hi, lo}, Nil{}}, h, l, Con{Fg.El.t{Bool.and(U32.is_eq(hi, 4294967295), U32.is_eq(lo, 4294967295))}, Nil{}}, hi, lo, rd, {==}, {==})

# the code Em.Need.put, with the word w on the stack. a: whether it is none
def need(a: Maybe<&2, Bool>, +w: Nt.Wd, f: Nt.Wd -> Nt.State -> Nt.Res, +k: Nat, +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +q: Nat, +hi: U32, +lo: U32, +ri: Re.Is(n, w, hi, lo), +md: Nu.Made(n), +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), r: Sa.Regs(Em.Hp.global{}, gs, gl, Nil{}, n), +ea: {Nt.Test.run(Nt.Test.none{}, w, w) == a : Maybe<&2, Bool>},
  g: Do.Does(f(w, Nt.State{m, gs, pages, max, oks}), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Nil{}, n, z)), o, n, callers, cs)) -> Do.Does(Nt.Res.need.if(a, w, Nt.State{m, gs, pages, max, oks}, f), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Nat.add(q, Mo.Cost(Em.Need.put(t, Nil{}), n, z)), o, n, callers, cs):
  match a:
    case Some{True{}}:
      Inr{(Ps.Value(0, 2), (gl, (mem, (cs, ((0, (2, ({==}, (({==}, Unit{}), ({==}, {==}))))), (Ir.glob(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, ws, m, gs, pages, max, oks, hp, lv, r), (Do.keeps.same(cs),
        R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), Mo.Cost(Em.Need.put(t, Nil{}), n, z), 0n, Nat.add(q, Mo.Cost(Em.Need.put(t, Nil{}), n, z)), 0n, R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z), 0n, asks(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, hi, lo, True{}, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), is.none(w, n, hi, lo, True{}, md, ri, ea)),
          R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{True{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), R.Cfg.returned([Ps.Value(0, 2)], callers, Ms.St(o, gl, pages, mem, oks), cs), 1n+Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), 0n, Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z), 0n, ends(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, hi, lo, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), K.le.add(Mo.Cost(Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{})), n, z), Mo.Cost(Em.Put.get(t, Nil{}), n, z)), {==})), Co.add.r(q, Mo.Cost(Em.Need.put(t, Nil{}), n, z)), {==}))))))))}
    case Some{False{}}:
      En.go(f(w, Nt.State{m, gs, pages, max, oks}), k, fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), q, Mo.Cost(Em.Need.put(t, Nil{}), n, z), 1n, o, n, callers, cs,
        R.trans(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Em.Need.put(t, Nil{}), Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, h, l, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Cost(Em.Need.put(t, Nil{}), n, z), Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z), 1n, asks(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, h, l, pages, oks, hi, lo, False{}, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), is.none(w, n, hi, lo, False{}, md, ri, ea)),
          R.wide(fx, Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, Con{Fg.El.t{False{}}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), Mo.Pos(S.Env{bs, 1n, callers, cs}, n, Nil{}, Con{Fg.El.w{hi, lo}, Nil{}}, base, ls, t, hi, lo, Ms.St(o, gl, pages, mem, oks)), 2n+Mo.Cost(Em.Put.get(t, Nil{}), n, z), 1n, Mo.Cost(Con{Em.Instr.when{Em.Wd.put(Nt.Status.none(), Em.Put.op(Em.Opcode.return{}, Nil{}))}, Em.Put.get(t, Nil{})}, n, z), 1n, stays(fx, o, n, z, bs, callers, cs, base, ls, t, gl, mem, pages, oks, hi, lo, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv)), {==}, {==})), g)
    case None{}:
      Unit{}
