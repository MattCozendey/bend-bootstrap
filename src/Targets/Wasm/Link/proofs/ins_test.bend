# Link: the test of an instruction
# ================================
#
# test: the code of a test pushes what Native says.

import Base
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/memstep.bend as Ms
import ./nums.bend as Nu
import ./place.bend as Pc
import ./short.bend as Sh
import ./state.bend as Sa
import ./labs.bend as La
import ./sim_code.bend as Sc
import ./sim_exp.bend as Se
import ./world.bend as Wl
import ./does.bend as Do
import ./live.bend as Li
import ./ends.bend as En

# the code of a test of x and y pushes what Native says
def test(+q: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ps: Pc.Is(), +fx: Ex.Wasm.Fixed, +o: Ms.Out, +n: Nu.Nums, +z: Nat, +bs: En.Labels(), +callers: Do.Frames(), +cs: Do.Asks(), +base: Pc.Values(), +ls: Pc.Values(), +t: U32, +gl: Pc.Values(), +mem: Ms.Two, +h: U32, +l: U32, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +hp: Em.Hp, +c: Bool, +md: Nu.Made(n), g: Wl.Test.labs(q, x, y, n), +v: {(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)) && Nt.Exp.is_valid(y, Sa.Len(ws))) == True{} : Bool}, +lv: Li.Live(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max), +ec: {Nt.Exp.test.run(q, Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages)) == Some{c} : Maybe<&2, Bool>}) -> Sh.Fin(Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Test.put(q, x, y, Em.At{t, hp}, ps), Nil{}, h, l, ps, c, Nil{}):
  (gx, g1) = g
  (gm, g2) = g1
  (gy, gf) = g2
  Sc.test(Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), Nt.Exp.run(x, ws, m, gs, pages), Nt.Exp.run(y, ws, m, gs, pages), {==}, {==}, q, c, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, ps, Nil{}, h, l, Em.Exp.put(x, Em.At{t, hp}, Em.Test.mid(q, t, Em.Second.put(Em.Test.is_two(q), qs => Em.Exp.put(y, Em.At{t, hp}, qs), Em.Test.fin(q, t, ps)))), y, hp, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, La.Labs(y, n), gm, gy, gf, K.and.l(Nt.Test.is_valid(q), Nt.Exp.is_valid(x, Sa.Len(ws)), K.and.l(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v)), ec,
    a => ea => Se.exp(x, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Test.mid(q, t, Em.Second.put(Em.Test.is_two(q), qs => Em.Exp.put(y, Em.At{t, hp}, qs), Em.Test.fin(q, t, ps))), Nil{}, h, l, a, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv), gx, K.and.r(Nt.Test.is_valid(q), Nt.Exp.is_valid(x, Sa.Len(ws)), K.and.l(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v)), ea),
    b => eb => g5 => su => h1 => l1 => Se.exp(y, Pc.Pl{fx, o, n, z, S.Env{bs, 1n, callers, cs}, base, ls, t, gl, pages, mem, oks}, Em.Test.fin(q, t, ps), su, h1, l1, b, Li.ready(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), md, hp, ws, m, gs, pages, Li.is_few(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, lv), Li.sees(fx, n, hp, ws, ls, t, gl, mem, m, gs, pages, max, o, z, S.Env{bs, 1n, callers, cs}, base, oks, lv), g5, K.and.r(Nt.Test.is_valid(q) && Nt.Exp.is_valid(x, Sa.Len(ws)), Nt.Exp.is_valid(y, Sa.Len(ws)), v), eb))
