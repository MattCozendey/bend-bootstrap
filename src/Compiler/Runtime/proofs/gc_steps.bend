# collector: runs with fewer steps, and runs in parts
# ===================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_more.bend as Mo
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te
import ../../Wasm/Link/proofs/terms.bend as Te2

# Fewer steps
# -----------

# the run r with p steps is e; or it takes more, and p is below k
def Later(+p: Nat, +k: Nat, +r: Nt.Res, +e: Nt.Res) -> Data:
  Sp.Alt({r == e : Nt.Res}, Sp.And({r == Nt.Res.more{} : Nt.Res}, Sp.Lt(p, k)))

def gap(+a: Nat, +b: Nat, le: Sp.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  %K.le.sub(a, b, le) : {Nat.add(Nat.sub(b, a), a) == _ : Nat}
  K.add.comm(Nat.sub(b, a), a)

# a function that ends with k steps ends in the same way with p steps, or takes more
def later(+p: Nat, +k: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, e: {Sp.Fn.run(k, f, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> Later(p, k, Sp.Fn.run(p, f, ws, s, fs), Nt.Res.ret{w, t}):
  -t2: Nt.Res = Nt.Res.ret{w, t}
  By.maybe(Nt.Ins, Te2.code.find(fs, f, ws), m => @+e2: {Nt.Res.code(m, c => Nt.Ins.run(k, c, ws, s, fs)) == t2 : Nt.Res} -> Later(p, k, Nt.Res.code(m, c => Nt.Ins.run(p, c, ws, s, fs)), t2), +e2 => Inl{e2}, +c => +e2 => (-t1 = Nt.Ins.run(p, c, ws, s, fs); {\{Inl: le => (+j = Nat.sub(p, k); Inl{{\{Inl: h => K.ft({t1 == t2 : Nt.Res}, Equal.cong(Nt.Res, Bool, x => {\{Nt.Res.more: True{}; \{Nt.Res.ret: _ => _ => False{}; \{Nt.Res.trap: False{}; \{Nt.Res.wrong: False{}; \{}}}}} : @r2: Nt.Res -> Bool}(x), Nt.Res.more{}, t2, (%h : {_ == t2 : Nt.Res}; e2))); \{Inr: h => (%gap(k, p, le) : {Nt.Ins.run(_, c, ws, s, fs) == t2 : Nt.Res}; (%e2 : {Nt.Ins.run(Nat.add(j, k), c, ws, s, fs) == _ : Nt.Res}; h)); \{}}} : @m2: Sp.Alt({Nt.Ins.run(k, c, ws, s, fs) == Nt.Res.more{} : Nt.Res}, {Nt.Ins.run(Nat.add(j, k), c, ws, s, fs) == Nt.Ins.run(k, c, ws, s, fs) : Nt.Res}) -> {t1 == t2 : Nt.Res}}(Hp.more(k, j, c, ws, s, fs))}); \{Inr: +lt => (+j = Nat.sub(k, p); -t3 = Nt.Ins.run(Nat.add(j, p), c, ws, s, fs); {\{Inl: h2 => Inr{(h2, K.le.lt(p, k, lt))}; \{Inr: h2 => Inl{Equal.trans(Nt.Res, t1, t3, t2, Equal.sym(Nt.Res, t3, t1, h2), (%Equal.sym(Nat, Nat.add(j, p), k, gap(p, k, K.trans.succ(p, k, lt))) : {Nt.Ins.run(_, c, ws, s, fs) == t2 : Nt.Res}; e2 : {t3 == t2 : Nt.Res}))}; \{}}} : @m3: Sp.Alt({t1 == Nt.Res.more{} : Nt.Res}, {t3 == t1 : Nt.Res}) -> Later(p, k, t1, t2)}(Hp.more(p, j, c, ws, s, fs))); \{}}} : @o2: Sp.Alt(Sp.Le(k, p), Sp.Le(1n+p, k)) -> Later(p, k, t1, t2)}(M.le.or(k, p))))(e)

# Parts
# -----

# a run goes on after a call
def call.step(+q: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +t: Nt.State, +e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +g: {Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == Te.run.snoc(q, d, ls, w, t, fs) : Nt.Res}:
  +r = Te.run.snoc(q, d, ls, w, t, fs)
  D.words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Te.code.find(fs, u, ws), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Te.run.snoc(q, d, ls, w, s2, fs))), r, e,
    D.code.then(Te.code.find(fs, u, ws), b => Nt.Ins.run(q, b, ws, s, fs), w, t, w => s2 => Te.run.snoc(q, d, ls, w, s2, fs), r, g, {==}))

def call.more(+q: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +e: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +g: {Sp.Fn.run(q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+q, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.more{} : Nt.Res}:
  D.words.to(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Te.code.find(fs, u, ws), b => Nt.Res.then(Nt.Ins.run(q, b, ws, s, fs), w => s2 => Te.run.snoc(q, d, ls, w, s2, fs))), Nt.Res.more{}, e,
    By.maybe(Nt.Ins, Te.code.find(fs, u, ws), m => @e2: {Nt.Res.code(m, b => Nt.Ins.run(q, b, ws, s, fs)) == Nt.Res.more{} : Nt.Res} -> {Nt.Res.code(m, b2 => Nt.Res.then(Nt.Ins.run(q, b2, ws, s, fs), w => s2 => Te.run.snoc(q, d, ls, w, s2, fs))) == Nt.Res.more{} : Nt.Res}, e2 => e2, c => e2 => (%Equal.sym(Nt.Res, Nt.Ins.run(q, c, ws, s, fs), Nt.Res.more{}, e2) : {Nt.Res.then(_, w => s2 => Te.run.snoc(q, d, ls, w, s2, fs)) == Nt.Res.more{} : Nt.Res}; {==}))(g))

# a test
def if.yes(+q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Ins.run(1n+q, h, ls, s, fs) : Nt.Res}:
  D.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+q, h, ls, s, fs), u => Nt.Ins.run(1n+q, m, ls, s, fs), Nt.Ins.run(1n+q, h, ls, s, fs), e, {==})

def if.no(+q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Ins.run(1n+q, m, ls, s, fs) : Nt.Res}:
  D.if.to(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(1n+q, h, ls, s, fs), u => Nt.Ins.run(1n+q, m, ls, s, fs), Nt.Ins.run(1n+q, m, ls, s, fs), e, {==})

# a function is run by its code
def fun.code(d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: K.Yes(Nat.is_eq(D.Fun.takes(d), List.length(&2, Nt.Wd, ws)))) ->
  {Sp.Fn.run(q, D.Fun.name(d), ws, s, fs) == Nt.Ins.run(q, D.Fun.body(d), ws, s, fs) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(q, c, ws, s, fs)) == Nt.Ins.run(q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(q, c, ws, s, fs)) == Nt.Ins.run(q, c, ws, s, fs) : Nt.Res}
      {==}
