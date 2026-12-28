# selection: joined code goes as the code
# =======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./join_run.bend as Rn
import ./join_last.bend as La
import ./join_end.bend as En
import ./join_base.bend as Ba
import ./join_ins.bend as In
import ./join_spec1.bend as S1
import ./join_ret.bend as Re
import ./join_jump.bend as Ju

# LAW: the code c, joined
def code(z: Nat, c: Fl.Code, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +G: Y.Frs()) -> Ba.Ih(p, z, c, h, all, G):
  match z c:
    case 0n Fl.Code.op{+o, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.op(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, o, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.push{+f, +l, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.push(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, f, l, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.open{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.open(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.split{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.split(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.unpair{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.unpair(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.pair{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.pair(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.data{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.data(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.rfl{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.rfl(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.mat{+a, +k, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.mat(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, k, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.norm{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.norm.of(Sl.Env.sym(env, a), p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(0n, c, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 0n Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.arm.of(Sl.Env.sym(env, a), p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, k, r, c, o, d, code(0n, c, p, ok, h, all, home, G), code(0n, o, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 0n Fl.Code.more{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.more(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.num{+t, +a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.num(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, t, a, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.test{+r, +a, +b, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.test(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, r, a, b, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.len{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.len(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.at{+a, +b, +b2, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.at(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.put(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, x, c, d, code(0n, c, p, ok, h, all, home, G), code(0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.ret{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.ret(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 0n Fl.Code.eval{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.eval(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 0n Fl.Code.app{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.app(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 0n Fl.Code.apply{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.apply(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 0n Fl.Code.jump{+f, +l}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.jump(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l)
    case 0n Fl.Code.min{+a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.min(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a, b)
    case 0n Fl.Code.stuck{}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.stuck(p, 0n, h, all, G, n, env, ks, ws, e, g, F, i)
    case 1n++q Fl.Code.op{+o, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.op(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, o, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.push{+f, +l, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.push(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, f, l, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.open{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.open(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.split{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.split(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.unpair{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.unpair(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.pair{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.pair(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.data{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.data(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.rfl{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.rfl(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.mat{+a, +k, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.mat(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, k, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.norm{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.norm.of(Sl.Env.sym(env, a), p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(1n+q, c, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 1n++q Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.arm.of(Sl.Env.sym(env, a), p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, k, r, c, o, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, o, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 1n++q Fl.Code.more{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.more(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.num{+t, +a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.num(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, t, a, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.test{+r, +a, +b, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.test(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, r, a, b, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.len{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.len(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.at{+a, +b, +b2, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.at(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.put(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, x, c, d, code(1n+q, c, p, ok, h, all, home, G), code(1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.ret{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => Re.ret(p, q, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, +c0 => code(q, c0, p, ok, h, all, home, G))
    case 1n++q Fl.Code.eval{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.eval(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 1n++q Fl.Code.app{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.app(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 1n++q Fl.Code.apply{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.apply(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 1n++q Fl.Code.jump{+f, +l}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => Ju.jump(p, q, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, home, code(q, Fl.Code.ret{Sl.Loc(0n)}, p, ok, h, all, home, G))
    case 1n++q Fl.Code.min{+a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.min(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, a, b)
    case 1n++q Fl.Code.stuck{}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.stuck(p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i)
