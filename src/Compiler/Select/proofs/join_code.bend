# selection: joined code goes as the code
# =======================================

import Base
import ../../shared.bend as Cfg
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
def code(~limits: Cfg.Limits, z: Nat, c: Fl.Code, +p: Fs.Prog, +ok: En.Ok(p), +h: Nt.Home, +all: Rn.Bs(), +home: Js.In(p, h, all), +G: Y.Frs()) -> Ba.Ih(~limits, p, z, c, h, all, G):
  match z c:
    case 0n Fl.Code.op{+o, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.op(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, o, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.push{+f, +l, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.push(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, f, l, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.open{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.open(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.split{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.split(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.unpair{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.unpair(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.pair{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.pair(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.data{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.data(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.rfl{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.rfl(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 0n, c, p, ok, h, all, home, G))
    case 0n Fl.Code.mat{+a, +k, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.mat(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, k, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.norm{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.norm.of(~limits, Sl.Env.sym(env, a), p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 0n, c, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 0n Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.arm.of(~limits, Sl.Env.sym(env, a), p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, k, r, c, o, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, o, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 0n Fl.Code.more{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.more(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.num{+t, +a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.num(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, t, a, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.test{+r, +a, +b, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.test(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, r, a, b, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.len{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.len(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.at{+a, +b, +b2, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.at(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.put(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, x, c, d, code(~limits, 0n, c, p, ok, h, all, home, G), code(~limits, 0n, d, p, ok, h, all, home, G))
    case 0n Fl.Code.ret{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.ret(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 0n Fl.Code.eval{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.eval(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 0n Fl.Code.app{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.app(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 0n Fl.Code.apply{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.apply(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 0n Fl.Code.jump{+f, +l}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.jump(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l)
    case 0n Fl.Code.min{+a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.min(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i, ok, a, b)
    case 0n Fl.Code.stuck{}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.stuck(~limits, p, 0n, h, all, G, n, env, ks, ws, e, g, F, i)
    case 1n++q Fl.Code.op{+o, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.op(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, o, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.push{+f, +l, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.push(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, f, l, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.open{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.open(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.split{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.split(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.unpair{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.unpair(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.pair{+q0, +a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.pair(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, q0, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.data{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.data(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.rfl{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.rfl(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 1n+q, c, p, ok, h, all, home, G))
    case 1n++q Fl.Code.mat{+a, +k, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.mat(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, k, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.norm{+a, +c}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.norm.of(~limits, Sl.Env.sym(env, a), p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, code(~limits, 1n+q, c, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 1n++q Fl.Code.arm{+a, +k, +r, +c, +o, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.arm.of(~limits, Sl.Env.sym(env, a), p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, k, r, c, o, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, o, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G), Y.level(a, env, e, g, La.inv.env(n, env, ks, ws, e, g, F, G, i)))
    case 1n++q Fl.Code.more{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.more(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.num{+t, +a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => S1.i.num(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, t, a, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.test{+r, +a, +b, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.test(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, r, a, b, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.len{+a, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.len(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.at{+a, +b, +b2, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.at(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.put{+a, +b, +b2, +x, +c, +d}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.put(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, a, b, b2, x, c, d, code(~limits, 1n+q, c, p, ok, h, all, home, G), code(~limits, 1n+q, d, p, ok, h, all, home, G))
    case 1n++q Fl.Code.ret{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => Re.ret(~limits, p, q, h, all, G, n, env, ks, ws, e, g, F, i, ok, home, a, +c0 => code(~limits, q, c0, p, ok, h, all, home, G))
    case 1n++q Fl.Code.eval{+a}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.eval(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, a)
    case 1n++q Fl.Code.app{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.app(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 1n++q Fl.Code.apply{+t, +a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.apply(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, t, a, b)
    case 1n++q Fl.Code.jump{+f, +l}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => Ju.jump(~limits, p, q, h, all, G, n, env, ks, ws, e, g, F, i, ok, f, l, home, code(~limits, q, Fl.Code.ret{Sl.Loc(0n)}, p, ok, h, all, home, G))
    case 1n++q Fl.Code.min{+a, +b}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.min(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i, ok, a, b)
    case 1n++q Fl.Code.stuck{}:
      +n => +env => +ks => +ws => +e => +g => +F => +i => In.i.stuck(~limits, p, 1n+q, h, all, G, n, env, ks, ws, e, g, F, i)
