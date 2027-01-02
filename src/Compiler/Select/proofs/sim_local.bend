# selection: the kind of a number
# ===============================
#
# Select tests a word that comes from a cell in a new local, and uses this local from then on.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ../../../Shared/proofs/split.bend as By

# One level of an environment
# ---------------------------

def set.same(es: List<&2, Nt.Exp>, a: Nat, +z: Nt.Exp, +y: Nt.Exp, h: {List.get(&2, Nt.Exp, es, a) == Some{y} : Maybe<&2, Nt.Exp>}) -> {List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, a, z), a) == Some{z} : Maybe<&2, Nt.Exp>}:
  match es a:
    case Nil{} +a0:
      K.none.some(Nt.Exp, {List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, a0, z), a0) == Some{z} : Maybe<&2, Nt.Exp>}, y, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      set.same(rest, p, z, y, h)

def set.other(es: List<&2, Nt.Exp>, a: Nat, b: Nat, +z: Nt.Exp, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, a, z), b) == List.get(&2, Nt.Exp, es, b) : Maybe<&2, Nt.Exp>}:
  match es a b:
    case Nil{} _ _:
      {==}
    case Con{_, _} 0n 0n:
      K.ft({List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, 0n, z), 0n) == List.get(&2, Nt.Exp, es, 0n) : Maybe<&2, Nt.Exp>}, h)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+p 1n+q:
      set.other(rest, p, q, z, h)

def add.cancel(s: Nat, +a: Nat, +b: Nat, h: {Nat.add(s, a) == Nat.add(s, b) : Nat}) -> {a == b : Nat}:
  match s:
    case 0n:
      h
    case 1n+(+p):
      add.cancel(p, a, b, K.succ.inj(Nat.add(p, a), Nat.add(p, b), h))

def at.other(env: Sl.Env, +i: Nat, +j: Nat, +z: Nt.Exp, li: Gc.Lt(i, Se.Env.size(env)), lj: Gc.Lt(j, Se.Env.size(env)), ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {Sl.Env.at(Sl.Env.set(env, i, z), j) == Sl.Env.at(env, j) : Nt.Exp}:
  match env:
    case Sl.Env{+n, +es}:
      Equal.cong(Maybe<&2, Nt.Exp>, Nt.Exp, m => Sl.Exp.or(m), List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, Nat.sub(n, 1n+i), z), Nat.sub(n, 1n+j)), List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+j)),
        set.other(es, Nat.sub(n, 1n+i), Nat.sub(n, 1n+j), z, By.bool.of(Nat.is_eq(Nat.sub(n, 1n+i), Nat.sub(n, 1n+j)), t => {t == False{} : Bool}, e => (%K.eq.refl(j) : {_ == False{} : Bool}; %K.succ.inj(i, j, (+s = Nat.sub(n, 1n+j); add.cancel(s, 1n+i, 1n+j, (%K.add.comm(1n+i, s) : {_ == Nat.add(s, 1n+j) : Nat}; %K.add.comm(1n+j, s) : {Nat.add(1n+i, s) == _ : Nat}; %K.eq.nat(Nat.sub(n, 1n+i), Nat.sub(n, 1n+j), e) : {Nat.add(1n+i, _) == Nat.add(1n+j, s) : Nat}; Equal.trans(Nat, Nat.add(1n+i, Nat.sub(n, 1n+i)), n, Nat.add(1n+j, Nat.sub(n, 1n+j)), K.le.sub(1n+i, n, K.lt.le(i, n, li)), Equal.sym(Nat, Nat.add(1n+j, Nat.sub(n, 1n+j)), n, K.le.sub(1n+j, n, K.lt.le(j, n, lj)))))))) : {Nat.is_eq(_, j) == False{} : Bool}; ne), e => {==})))

def Is.load(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.load{_, _}:
      True{}
    case _:
      False{}

def at.same(env: Sl.Env, +i: Nat, +z: Nt.Exp, h: Ss.T(Is.load(Sl.Env.at(env, i)))) -> {Sl.Env.at(Sl.Env.set(env, i, z), i) == z : Nt.Exp}:
  match env:
    case Sl.Env{+n, +es}:
      By.maybe.of(Nt.Exp, List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i)), m => @h2: Ss.T(Is.load(Sl.Exp.or(m))) -> {Sl.Exp.or(List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, Nat.sub(n, 1n+i), z), Nat.sub(n, 1n+i))) == z : Nt.Exp}, e => h2 => K.ff({Sl.Exp.or(List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, Nat.sub(n, 1n+i), z), Nat.sub(n, 1n+i))) == z : Nt.Exp}, h2), +y => e => h2 => (%Equal.sym(Maybe<&2, Nt.Exp>, List.get(&2, Nt.Exp, List.set(&2, Nt.Exp, es, Nat.sub(n, 1n+i), z), Nat.sub(n, 1n+i)), Some{z}, set.same(es, Nat.sub(n, 1n+i), z, y, e)) : {Sl.Exp.or(_) == z : Nt.Exp}; {==}))(h)

def ne.gt(i: Nat, j: Nat, h: Gc.Lt(j, i)) -> {Nat.is_eq(i, j) == False{} : Bool}:
  match i j:
    case 0n +j0:
      K.lt.zero({Nat.is_eq(0n, j0) == False{} : Bool}, j0, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ne.gt(p, q, h)

# the levels after the one that changes
def set.after(e: Fl.Val, +env: Sl.Env, +i: Nat, +z: Nt.Exp, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +li: Gc.Lt(i, Se.Env.size(env)), +lt: Gc.Lt(i, j), rel: Se.Env.rel(e, env, j, ls, h)) -> Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h):
  match e rel:
    case Fl.Val.con{+u, +rest} Tuple{c, +r}:
      ((%Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), j), Sl.Env.at(env, j), at.other(env, i, j, z, li, Se.rel.lt(rest, env, j, ls, h, r), K.lt.ne(i, j, lt))) : Se.Exp.holds(_, Re.Tree.of(u), ls, h); c),
        set.after(rest, env, i, z, 1n+j, ls, h, li, K.lt.succ(i, j, lt), r))
    case Fl.Val.nil{} r:
      %Equal.sym(Nat, Se.Env.size(Sl.Env.set(env, i, z)), Se.Env.size(env), {\{Sl.Env: _ => _ => {==}; \{}} : @env2: Sl.Env -> {Se.Env.size(Sl.Env.set(env2, i, z)) == Se.Env.size(env2) : Nat}}(env)) : {j == _ : Nat}
      r
    case Fl.Val.lab{_} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.rfl{} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.opq{} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.tup{_, _, _} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.ctor{_, _} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.nat{_} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.u32{_} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.word{_, _} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.odd{_} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.fun{_, _} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.exp{_, _} _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)

# the level i, whose value is v, gets the expression z, which gives v too
def set.rel(e: Fl.Val, q: Nat, +env: Sl.Env, +i: Nat, +z: Nt.Exp, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, +li: Gc.Lt(i, Se.Env.size(env)), +ei: {i == Nat.add(q, j) : Nat}, at: {Fl.Val.at(e, q) == Some{v} : Maybe<&2, Fl.Val>},
  +same: {Sl.Env.at(Sl.Env.set(env, i, z), i) == z : Nt.Exp}, +holds: Se.Exp.holds(z, Re.Tree.of(v), ls, h), rel: Se.Env.rel(e, env, j, ls, h)) -> Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h):
  match e q rel:
    case Fl.Val.con{+u, +rest} 0n Tuple{_, r}:
      ((%ei : Se.Exp.holds(Sl.Env.at(Sl.Env.set(env, i, z), _), Re.Tree.of(u), ls, h); %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), i), z, same) : Se.Exp.holds(_, Re.Tree.of(u), ls, h); %Equal.sym(Fl.Val, u, v, K.some.inj(Fl.Val, u, v, at)) : Se.Exp.holds(z, Re.Tree.of(_), ls, h); holds),
        set.after(rest, env, i, z, 1n+j, ls, h, li, (%Equal.sym(Nat, i, j, ei) : Gc.Lt(_, 1n+j); K.le.lt(j, 1n+j, K.le.refl(j))), r))
    case Fl.Val.con{+u, +rest} 1n+(+p) Tuple{c, +r}:
      ((%Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.set(env, i, z), j), Sl.Env.at(env, j), at.other(env, i, j, z, li, Se.rel.lt(rest, env, j, ls, h, r),
          ne.gt(i, j, (%Equal.sym(Nat, i, 1n+Nat.add(p, j), ei) : Gc.Lt(j, _); Se.lt.sum(p, j))))) : Se.Exp.holds(_, Re.Tree.of(u), ls, h); c),
        set.rel(rest, p, env, i, z, 1n+j, ls, h, v, li, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : {i == _ : Nat}; ei), at, same, holds, r))
    case Fl.Val.nil{} +q0 _:
      K.none.some(Fl.Val, Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), v, at)
    case Fl.Val.lab{_} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.rfl{} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.opq{} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.tup{_, _, _} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.ctor{_, _} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.nat{_} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.u32{_} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.word{_, _} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.odd{_} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.fun{_, _} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)
    case Fl.Val.exp{_, _} _ _:
      Empty.absurd(Se.Env.rel(e, Sl.Env.set(env, i, z), j, ls, h), rel)

def level.lt(e: Fl.Val, q: Nat, +env: Sl.Env, +j: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, at: {Fl.Val.at(e, q) == Some{v} : Maybe<&2, Fl.Val>}, rel: Se.Env.rel(e, env, j, ls, h)) -> Gc.Lt(Nat.add(q, j), Se.Env.size(env)):
  match e q rel:
    case Fl.Val.con{_, +rest} 0n Tuple{_, r}:
      Se.rel.lt(rest, env, j, ls, h, r)
    case Fl.Val.con{_, +rest} 1n+(+p) Tuple{_, r}:
      %K.add.succ(p, j) : Gc.Lt(_, Se.Env.size(env))
      level.lt(rest, p, env, 1n+j, ls, h, v, at, r)
    case Fl.Val.nil{} +q0 _:
      K.none.some(Fl.Val, Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), v, at)
    case Fl.Val.lab{_} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.rfl{} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.opq{} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.tup{_, _, _} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.ctor{_, _} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.nat{_} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.u32{_} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.word{_, _} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.odd{_} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.fun{_, _} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)
    case Fl.Val.exp{_, _} +q0 _:
      Empty.absurd(Gc.Lt(Nat.add(q0, j), Se.Env.size(env)), rel)

# The test
# --------

def num.at(+x: Ss.Fix, +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +z: Nt.Exp, +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), g: {Nt.State.exp(Ss.Here.state(h), z, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  i1: Sn.Sim(x, n, c, Sp.Pt{env, k, m, ls, h, e, fs}), i2: Sn.Sim(x, n, d, Sp.Pt{env, k, m, ls, h, e, fs})) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm})), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +b = Fl.Val.is_num(t, v)
  St.ends.or(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Sl.Code.gen(c, env, k, m), Sl.Code.gen(d, env, k, m), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
    St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
      St.run.one(n, b, Nt.Test.num{t}, z, Sn.Gen.code(Sl.Code.gen(c, env, k, m)), Sn.Gen.code(Sl.Code.gen(d, env, k, m)), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, a), g, Sv.test.num(v, t, a, Nt.Wd.none{}, term)), Sw.pick.go(b, x, n, c, d, env, k, m, ls, h, e, fs, i1, i2)))

# the word of the level i, by the expression z that the environment has for it
def num.by(+z: Nt.Exp, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Num, +c: Fl.Code, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +live: Ss.Here.live(x, h), +i: Nat, +v: Fl.Val, +a: Sv.Ad,
  +ev: {Fl.Val.at(e, i) == Some{v} : Maybe<&2, Fl.Val>}, +ez: {Sl.Env.at(env, i) == z : Nt.Exp}, +term: Ss.T(Fl.Val.is_term(v)), +g: {Nt.State.exp(Ss.Here.state(h), z, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>},
  +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Sn.Gen.code(Sl.Exp.local(z, i, env, m, +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, k, n2), Sl.Code.gen(d, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match z:
    case Nt.Exp.load{+x1, +j1}:
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), Sl.Code.gen(d, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), ch => cm => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.loc{m}, Sl.Exp.any(), ch, cm}), 0n, y => Nt.Ins.let{z, y}, ls, Ss.Here.state(h), Ss.Fix.fs(x),
        {\{Tuple: +a3 => \{Tuple: g2 => _ => (+y2 = Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), Sl.Code.gen(d, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), ch2 => cm2 => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.loc{m}, Sl.Exp.any(), ch2, cm2})); +p2 = {Sp.Pt{Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, e, fs} : Sp.Pt}; +hl = Sp.at.last(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Sv.Val.word(v, a), h, Re.Tree.of(v), holds); +a2 = {\{Tuple: live2 => \{Tuple: r2 => \{Tuple: len => \{Tuple: +rel => \{Tuple: top => good => (live2, (r2, (len, (set.rel(e, i, env, i, Nt.Exp.loc{m}, 0n, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, v, (%K.add.zero(i) : Gc.Lt(_, Se.Env.size(env)); level.lt(e, i, env, 0n, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, v, ev, rel)), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)), ev, at.same(env, i, Nt.Exp.loc{m}, (%Equal.sym(Nt.Exp, Sl.Env.at(env, i), z, ez) : Ss.T(Is.load(_)); {==})), hl, rel), (top, good))))); \{}}; \{}}; \{}}; \{}}; \{}} : @at2: Sp.At(x, Sp.Pt{env, k, 1n+m, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, e, fs}, room) -> Sp.At(x, Sp.Pt{Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, e, fs}, room)}(Sp.at.local(x, 0n, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Sv.Val.word(v, a), h, live, Sh.after.refl(h))); St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Nt.Ins.let{z, y2}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, y2, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.let(n, z, y2, ls, Ss.Here.state(h), Ss.Fix.fs(x), Sv.Val.word(v, a), g), num.at(x, n, t, c, d, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), h, e, fs, Nt.Exp.loc{m}, v, a3, term, g2, i1(p2, a2), i2(p2, a2)))); \{}}; \{}} : @r3: Hp.Ex(Sv.Ad, a4 => St.Has(h, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Nt.Exp.loc{m}, v, a4)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Nt.Ins.let{z, Sn.Gen.code(Sl.Gen.or(Sl.Code.gen(c, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), Sl.Code.gen(d, Sl.Env.set(env, i, Nt.Exp.loc{m}), k, 1n+m), ch3 => cm3 => Nt.Ins.if{Nt.Test.num{t}, Nt.Exp.loc{m}, Sl.Exp.any(), ch3, cm3}))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(St.has.of(h, Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Nt.Exp.loc{m}, v, Se.exp.eval(Nt.Exp.loc{m}, x, fine, h, live, Re.Tree.of(v), Sp.tree.value(v), Nt.Wds.snoc(ls, Sv.Val.word(v, a)), Sp.at.last(x, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, Sv.Val.word(v, a), h, Re.Tree.of(v), holds)))))
    case Nt.Exp.loc{+l1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.imm{+w1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.reg{+j1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.field{+k1, +x1, +j1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.byte{+x1, +y1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.op{+o1, +x1, +y1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))
    case Nt.Exp.if{+o1, +x1, +y1, +u1, +v1}:
      num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, z, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at))

def sim.num(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t: Nt.Num, +b: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), i1: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, c, q), i2: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Sn.Sim(x, n, Fl.Code.num{t, b, c, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.num{t, b, c, d}, e, fs} : Fl.State}
      St.with.one(x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(Fl.Code.num{t, b, c, d}, env, k, m)), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sn.one.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), {==}, {==}),
        +v => +a => ev => +term => given => {\{Fl.Atom.loc: +i => +ev2 => \{Tuple: _ => \{Tuple: g => holds => num.by(Sl.Env.at(env, i), x, fine, n, t, c, d, room, env, k, m, ls, h, e, fs, at, {\{Tuple: live => _ => live; \{}} : @at2: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room) -> Ss.Here.live(x, h)}(at), i, v, a, ev2, {==}, term, g, holds, i1, i2); \{}}; \{}}; \{Fl.Atom.imm: +u => +ev2 => \{Tuple: _ => \{Tuple: g => _ => num.at(x, n, t, c, d, env, k, m, ls, h, e, fs, Nt.Exp.imm{Sl.Wd.of(u)}, v, a, term, g, i1(Sp.Pt{env, k, m, ls, h, e, fs}, at), i2(Sp.Pt{env, k, m, ls, h, e, fs}, at)); \{}}; \{}}; \{}}} : @b2: Fl.Atom -> @+ev2: {Fl.Atom.val(e, b2) == Some{v} : Maybe<&2, Fl.Val>} -> @given2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b2, v, a) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.pick(Fl.Val.is_num(t, v), c, d, e, fs), Nt.Ins.run(n, Sn.Gen.code(Sl.Atom.local(b2, env, m, +z => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(c, env2, k, n2), Sl.Code.gen(d, env2, k, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, z, Sl.Exp.any(), ch, cm}))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(b, ev, given))
