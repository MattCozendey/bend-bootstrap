# selection: the operation that makes a constructor
# =================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_make.bend as Mk
import ./sim_op.bend as So
import ./sim_heap.bend as Sh
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./rt_help.bend as Rh
import ../../../Shared/proofs/split.bend as By

# A cell with the fields
# ----------------------

def ctor.eq(n: Nat, +k0: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, pos: Ss.T(Nat.is_lt(0n, n))) -> {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, d, xs} == Re.Ctor.tree(n, k0, d, xs) : Gc.Tree}:
  match n:
    case 0n:
      K.ff({Gc.Tree.cell{Nt.Cell.ctor{k0, 0n}, d, xs} == Re.Ctor.tree(0n, k0, d, xs) : Gc.Tree}, pos)
    case 1n+_:
      {==}

# the cell of the constructor k0 whose fields are vs
def ctor.tree(+k0: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +len: {n == Fl.Val.length(vs) : Nat}, pos: Ss.T(Nat.is_lt(0n, Fl.Val.length(vs))), data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}) ->
  {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, Nt.Cell.is_data(Nt.Cell.ctor{k0, n}, ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}:
  %Equal.sym(Nat, n, Fl.Val.length(vs), len) : {Gc.Tree.cell{Nt.Cell.ctor{k0, _}, Nt.Wd.all_data(ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  %Equal.sym(Bool, Nt.Wd.all_data(ws), Fl.Val.is_data.go(vs, True{}), data) : {Gc.Tree.cell{Nt.Cell.ctor{k0, Fl.Val.length(vs)}, _, Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  ctor.eq(Fl.Val.length(vs), k0, Fl.Val.is_data(Fl.Val.ctor{k0, vs}), Re.Val.tree(vs, True{}), pos)

def ctor.good(+k0: List<&2, Word(8n)>, +vs: Fl.Val, high: Ss.T(Nat.is_lt(Fl.Val.length(vs), 16n)), terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})):
  K.and.i(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), high, terms)

# the word of the value of a term is not none
def some.word(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  {\{Tuple: +a => e => (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}; Sv.test.none(v, a, Sv.Val.word(v, a), term)); \{}} : @i2: Hp.Ex(Sv.Ad, a2 => {w == Sv.Tree.word(Re.Tree.of(v), a2) : Nt.Wd}) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def box.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +boxed: Ss.T(Ss.Box.is(Nt.Special.of(k0))), +count: {Fl.Val.length(vs) == Ss.Box.takes(Nt.Special.of(k0)) : Nat}, +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.res.fix(Nt.State.test(Ss.Here.state(h), o, ex, ey, ls), False{}, Nt.State.exp(Ss.Here.state(h), er, ls), w => Nt.Ins.run(0n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, t), {==})
    case 1n+(+p):
      {\{Tuple: +w3 => \{Tuple: +i => \{Tuple: g => \{Tuple: live => \{Tuple: after => +holds => St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w3), Ss.Here.state(i), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.need(Nt.Res.ret{w3, Ss.Here.state(i)}, w2 => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w2), s2, Ss.Fix.fs(x))), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w3), Ss.Here.state(i), Ss.Fix.fs(x)), Sr.run.fix.call(p, o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.ret{w3, Ss.Here.state(i)}, t, exps, g), Sr.need.some(w3, Ss.Here.state(i), w2 => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w2), s2, Ss.Fix.fs(x)), some.word(Fl.Val.ctor{k0, vs}, w3, i, {==}, holds))), Sa.bind.point(x, 1n+p, d, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k0, vs}, i, live, after, w3, holds, good, ih)); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Ss.Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k0, vs}), Ss.Helper.run(x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Ss.box(x, fine, h, Sa.at.live(x, Nat.add(Fl.Val.length(vs), room), env, k, m, ls, h, e, fs, at), k0, vs, boxed, count, Sa.at.room(x, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at, (%Equal.sym(Nat, Fl.Val.length(vs), Ss.Box.takes(Nt.Special.of(k0)), count) : Ss.T(Nat.is_lt(0n, _)); {\{Nt.Special.zero: {==}; \{Nt.Special.succ: {==}; \{Nt.Special.wnil: {==}; \{Nt.Special.wcon: {==}; \{Nt.Special.u32: {==}; \{Nt.Special.none: {==}; \{}}}}}}} : @s22: Nt.Special -> Ss.T(Nat.is_lt(0n, Ss.Box.takes(s22)))}(Nt.Special.of(k0)))), terms, ws, all, p))

# Numbers
# -------

# the code goes on with the number w0 in a new local, which is the value v
def fix.num(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +u0: Nat, +es: List<&2, Nt.Exp>,
  t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{True{}} : Maybe<&2, Bool>}, g: {Nt.State.exp(Ss.Here.state(h), er, ls) == Some{Sl.Wd.of(v)} : Maybe<&2, Nt.Wd>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(v)), Ss.Here.state(h), Ss.Fix.fs(x)),
    Sr.run.fix.has(n, o, ex, ey, er, u0, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), Sl.Wd.of(v), t, g),
    Sa.bind.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, v, h, Sa.at.live(x, Nat.add(a, room), env, k, m, ls, h, e, fs, at), So.after.same(a, h), Sl.Wd.of(v), Sp.flat.holds(v, h, flat), Sp.flat.good(v, flat), ih))

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def one.good(+u: Fl.Val, term: Ss.T(Fl.Val.is_term(u)), good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, good), {==})

def two.good(+u: Fl.Val, +v: Fl.Val, t1: Ss.T(Fl.Val.is_term(u)), g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), t2: Ss.T(Fl.Val.is_term(v)), g2: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) ->
  Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{v, Fl.Val.nil{}}, Re.Place.fields{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), t1, g1), one.good(v, t2, g2))

# Succ
# ----

def succ.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), no: {Sv.Is.small(u) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, [Sl.Atom.exp(env, a)], [Sv.Val.word(u, i)],
    Sn.test.one(h, Nt.Test.small{}, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.small{}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.small(u, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def succ.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match u:
    case Fl.Val.lab{+k1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.rfl{}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.opq{}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}:
      {\{False: +eb2 => (+more = {\{True: \{True: h2 => e2 => {==}; \{False: h2 => e2 => Equal.sym(Bool, True{}, False{}, e2); \{}}}; \{False: +b0 => h2 => e2 => K.ff(Ss.T(b0), h2); \{}}} : @a2: Bool -> @b2: Bool -> @h2: Ss.T(a2) -> @e2: {Bool.and(a2, Bool.not(b2)) == False{} : Bool} -> Ss.T(b2)}(Nt.Nat.fits(n1), Nt.Nat.fits(1n+n1), good, eb2); %Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.nat{1n+n1}, more, Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.test.one(h, Nt.Test.small{}, Sl.Atom.exp(env, a), ls, Nt.Wd.nat{n1}, True{}, g, (%Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb2) : {Some{Bool.not(_)} == Some{True{}} : Maybe<&2, Bool>}; {==})), So.op.one(h, Nt.Op.succ{}, Sl.Atom.exp(env, a), ls, Nt.Wd.nat{n1}, Some{Nt.Wd.nat{1n+n1}}, g, (%Equal.sym(Bool, Nt.Nat.fits(1n+n1), True{}, more) : {Nt.Op.fit(_, Nt.Wd.nat{1n+n1}) == Some{Nt.Wd.nat{1n+n1}} : Maybe<&2, Nt.Wd>}; {==})), ih)); \{True: +eb2 => (%Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); succ.box(Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, (%Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb2) : {Bool.not(_) == False{} : Bool}; {==}), ih)); \{}}} : @b3: Bool -> @+eb2: {Nt.Nat.is_top(n1) == b3 : Bool} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Nt.Nat.is_top(n1), {==})
    case Fl.Val.u32{+u1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.odd{+k1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nil{}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      succ.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)

# U32
# ---

def resize.same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{b, y}, Sd.Word.resize(p, p, t), t, resize.same(p, t))

def u32.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), no: {Fl.Val.is_num(Nt.Num.word{32n}, u) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, [Sl.Atom.exp(env, a)], [Sv.Val.word(u, i)],
    Sn.test.one(h, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.num{Nt.Num.word{32n}}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.num(u, Nt.Num.word{32n}, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def u32.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match u:
    case Fl.Val.lab{+k1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.rfl{}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.opq{}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.u32{+u1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}:
      match n1:
        case 0n:
          u32.box(Fl.Val.word{0n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 1n:
          u32.box(Fl.Val.word{1n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 2n:
          u32.box(Fl.Val.word{2n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 3n:
          u32.box(Fl.Val.word{3n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 4n:
          u32.box(Fl.Val.word{4n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 5n:
          u32.box(Fl.Val.word{5n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 6n:
          u32.box(Fl.Val.word{6n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 7n:
          u32.box(Fl.Val.word{7n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 8n:
          u32.box(Fl.Val.word{8n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 9n:
          u32.box(Fl.Val.word{9n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 10n:
          u32.box(Fl.Val.word{10n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 11n:
          u32.box(Fl.Val.word{11n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 12n:
          u32.box(Fl.Val.word{12n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 13n:
          u32.box(Fl.Val.word{13n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 14n:
          u32.box(Fl.Val.word{14n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 15n:
          u32.box(Fl.Val.word{15n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 16n:
          u32.box(Fl.Val.word{16n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 17n:
          u32.box(Fl.Val.word{17n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 18n:
          u32.box(Fl.Val.word{18n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 19n:
          u32.box(Fl.Val.word{19n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 20n:
          u32.box(Fl.Val.word{20n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 21n:
          u32.box(Fl.Val.word{21n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 22n:
          u32.box(Fl.Val.word{22n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 23n:
          u32.box(Fl.Val.word{23n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 24n:
          u32.box(Fl.Val.word{24n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 25n:
          u32.box(Fl.Val.word{25n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 26n:
          u32.box(Fl.Val.word{26n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 27n:
          u32.box(Fl.Val.word{27n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 28n:
          u32.box(Fl.Val.word{28n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 29n:
          u32.box(Fl.Val.word{29n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 30n:
          u32.box(Fl.Val.word{30n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 31n:
          u32.box(Fl.Val.word{31n, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
        case 32n:
          fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{U32{w1}}, {==}, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.test.one(h, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), ls, Nt.Wd.word{32n, w1}, True{}, g, {==}), So.op.one(h, Nt.Op.to_u32{}, Sl.Atom.exp(env, a), ls, Nt.Wd.word{32n, w1}, Some{Nt.Wd.u32{w1}}, g, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, resize.same(32n, w1)) : {Some{Nt.Wd.u32{_}} == Some{Nt.Wd.u32{w1}} : Maybe<&2, Nt.Wd>}; {==})), ih)
        case 33n+(+m1):
          u32.box(Fl.Val.word{33n+m1, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.odd{+k1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nil{}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      u32.box(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)

# WCon
# ----

# u is a bit, and v is a Word that has place for one more
def Bits.if(b: Bool, n: Nat) -> Bool:
  b && Nat.is_lt(n, 32n)

def Bits.of(m: Maybe<&2, Bool>, v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.word{n, _}:
      Bits.if(Maybe.is_some(&2, Bool, m), n)
    case _:
      False{}

def bits.calc(+v: Fl.Val, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), e: {Nt.Wd.bit(w) == m : Maybe<&2, Bool>}) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      By.nat(Fl.Val.length(vs1), n => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Ctor.tree(n, k1, Fl.Val.is_data(v), Re.Val.tree(vs1, True{})), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => Sv.either(u => {Nt.Test.calc(Nt.Test.bits{}, w, u) == Some{False{}} : Maybe<&2, Bool>}, Sl.Tree.if(Fl.Val.is_data(v), Sl.Tree.of(k1, 1n+p)), a, Nt.Wd.ptr{Nt.Cell.ctor{k1, 1n+p}, Fl.Val.is_data(v), Sv.Ad.a(a), Sv.Ad.u(a)}, {==}, b => s => k => u0 => {==}))
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{+n1, _}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Wd.bit(w), m, e) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n1, 32n)} == Some{Bits.of(m, v)} : Maybe<&2, Bool>}
      {==}
    case Fl.Val.odd{_}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f1, +vs1}:
      By.nat(Fl.Val.length(vs1), n2 => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n2, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, Re.Val.tree(vs1, True{})), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f1, +vs1}:
      By.nat(Fl.Val.length(vs1), n3 => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n3, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, Re.Val.tree(vs1, True{})), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}, term)

def wcon.box(+u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), +h2: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), no: {Bits.of(Sv.Val.bit(u), v) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(_), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], [Sv.Val.word(u, i), Sv.Val.word(v, j)],
    Sw.test.two(h, Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i), Sv.Val.word(v, j), False{}, g1, g2,
      (%no : {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{_} : Maybe<&2, Bool>}; (%Equal.sym(Nt.Sort, Nt.Wd.sort(Sv.Val.word(u, i)), Nt.Sort.value{}, Sv.word.sort(u, i, t1)) : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j))) == Some{Bits.of(Sv.Val.bit(u), v)} : Maybe<&2, Bool>}; bits.calc(v, Sv.Val.word(u, i), Sv.Val.bit(u), j, t2, Sv.word.bit(u, i, t1))))),
    Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, Sv.Val.word(v, j), g2)),
    Sa.all.con(h, Re.Tree.of(u), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, Sv.Val.word(u, i), [Sv.Val.word(v, j)], h1, Sa.all.con(h, Re.Tree.of(v), Gc.Tree.nil{}, Sv.Val.word(v, j), Nil{}, h2, all.nil(h))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : {2n == Ss.Box.takes(_) : Nat}; {==}),
    two.good(u, v, t1, o1, t2, o2), ctor.good(k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, {==}, two.good(u, v, t1, o1, t2, o2)), ih)

def bits.none(v: Fl.Val) -> {Bits.of(None{}, v) == False{} : Bool}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def word.fits(+n1: Nat, h: Ss.T(Nat.is_lt(n1, 32n))) -> Ss.T(Nat.is_le(1n+n1, 32n)):
  K.lt.le(n1, 32n, h)

def wcon.go(u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), +h2: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match u:
    case Fl.Val.ctor{+k1, Fl.Val.nil{}}:
      match v:
        case Fl.Val.lab{+k12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.rfl{}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.opq{}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.tup{+q12, +a12, +b12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.ctor{+k12, +vs12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.nat{+n12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.u32{+u12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.word{+n12, +w12}:
          {\{True: \{Some: +c1 => +eb2 => +em2 => (%Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(k1), Some{c1}, em2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con.if(_, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); fix.num(x, fine, n, d, 2n, room, env, k, m, ls, h, e, fs, at, Fl.Val.word{1n+n12, WCon{c1, w12}}, word.fits(n12, eb2), Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sw.test.two(h, Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Nt.Wd.ctor{k1}, Nt.Wd.word{n12, w12}, True{}, g1, g2, (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(k1), Some{c1}, em2) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n12, 32n)} == Some{True{}} : Maybe<&2, Bool>}; %Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : {Some{True{} && _} == Some{True{}} : Maybe<&2, Bool>}; {==})), So.op.two(h, Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Nt.Wd.ctor{k1}, Nt.Wd.word{n12, w12}, Some{Nt.Wd.word{1n+n12, WCon{c1, w12}}}, g1, g2, (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(k1), Some{c1}, em2) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.cons.of(_, n12, w12), w => Nt.Wd.fit(w)) == Some{Nt.Wd.word{1n+n12, WCon{c1, w12}}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Bool, Nat.is_le(1n+n12, 32n), True{}, word.fits(n12, eb2)) : {Nt.Op.fit(_, Nt.Wd.word{1n+n12, WCon{c1, w12}}) == Some{Nt.Wd.word{1n+n12, WCon{c1, w12}}} : Maybe<&2, Nt.Wd>}; {==})), ih)); \{None: +eb2 => +em2 => (%Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(k1), None{}, em2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con.if(_, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.word{n12, w12}, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(k1), None{}, em2) : {Bits.if(Maybe.is_some(&2, Bool, _), n12) == False{} : Bool}; {==}), ih)); \{}}}; \{False: _ => +eb2 => +em2 => (%Equal.sym(Bool, Nat.is_lt(n12, 32n), False{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.word{n12, w12}, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Bool, Nat.is_lt(n12, 32n), False{}, eb2) : {Bool.and(Maybe.is_some(&2, Bool, Pg.Program.unbit(k1)), _) == False{} : Bool}; K.and.f(Maybe.is_some(&2, Bool, Pg.Program.unbit(k1)))), ih)); \{}}} : @b02: Bool -> @m02: Maybe<&2, Bool> -> @+eb2: {Nat.is_lt(n12, 32n) == b02 : Bool} -> @+em2: {Pg.Program.unbit(k1) == m02 : Maybe<&2, Bool>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(Nat.is_lt(n12, 32n), k1, n12, w12, k0, Fl.Val.con{Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n12, w12}, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Nat.is_lt(n12, 32n), Pg.Program.unbit(k1), {==}, {==})
        case Fl.Val.odd{+k12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.fun{+f12, +vs12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.exp{+f12, +vs12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.nil{}:
          wcon.box(Fl.Val.ctor{k1, v}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
        case Fl.Val.con{+a12, +b12}:
          wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, {==}, ih)
    case Fl.Val.ctor{+k1, Fl.Val.con{+a1, +b1}}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))), o1)
    case Fl.Val.lab{+k1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.rfl{}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.opq{}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.nat{+n1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.u32{+u1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.word{+n1, +w1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.odd{+k1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.fun{+f1, +vs1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.exp{+f1, +vs1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.nil{}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)
    case Fl.Val.con{+a1, +b1}:
      wcon.box(u, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, bits.none(v), ih)

# All constructors
# ----------------

# the constructor s of n fields gets a cell in any case
def Plain(s: Nt.Special, +n: Nat) -> Bool:
  match s:
    case Nt.Special.zero{}:
      Nat.is_lt(0n, n)
    case Nt.Special.succ{}:
      Bool.not(Nat.is_eq(n, 1n))
    case Nt.Special.wnil{}:
      Nat.is_lt(0n, n)
    case Nt.Special.wcon{}:
      Bool.not(Nat.is_eq(n, 2n))
    case Nt.Special.u32{}:
      Bool.not(Nat.is_eq(n, 1n))
    case Nt.Special.none{}:
      True{}

def pack.succ(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: Ss.T(Bool.not(Nat.is_eq(Fl.Val.length(vs), 1n)))) -> {Fl.Val.pack.of(Nt.Special.succ{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
  match vs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.lab{_}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.rfl{}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.opq{}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.nat{_}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.u32{_}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.word{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.odd{_}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.fun{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.exp{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.nil{}}:
      K.ff({Fl.Val.pack.of(Nt.Special.succ{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}, h)
    case Fl.Val.con{Fl.Val.nat{_}, Fl.Val.con{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}

def pack.u32(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: Ss.T(Bool.not(Nat.is_eq(Fl.Val.length(vs), 1n)))) -> {Fl.Val.pack.of(Nt.Special.u32{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
  match vs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nil{}}:
      K.ff({Fl.Val.pack.of(Nt.Special.u32{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}, h)
    case Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}

def pack.wcon(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: Ss.T(Bool.not(Nat.is_eq(Fl.Val.length(vs), 2n)))) -> {Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
  match vs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.lab{_}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.rfl{}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.opq{}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nat{_}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.u32{_}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.word{_, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.odd{_}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.fun{_, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.exp{_, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{+j1, Fl.Val.nil{}}, +r}:
      match r:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{Fl.Val.lab{_}, _}:
          {==}
        case Fl.Val.con{Fl.Val.rfl{}, _}:
          {==}
        case Fl.Val.con{Fl.Val.opq{}, _}:
          {==}
        case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
          {==}
        case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
          {==}
        case Fl.Val.con{Fl.Val.nat{_}, _}:
          {==}
        case Fl.Val.con{Fl.Val.u32{_}, _}:
          {==}
        case Fl.Val.con{Fl.Val.word{+n1, +w1}, +z}:
          match z:
            case Fl.Val.lab{_}:
              {==}
            case Fl.Val.rfl{}:
              {==}
            case Fl.Val.opq{}:
              {==}
            case Fl.Val.tup{_, _, _}:
              {==}
            case Fl.Val.ctor{_, _}:
              {==}
            case Fl.Val.nat{_}:
              {==}
            case Fl.Val.u32{_}:
              {==}
            case Fl.Val.word{_, _}:
              {==}
            case Fl.Val.odd{_}:
              {==}
            case Fl.Val.fun{_, _}:
              {==}
            case Fl.Val.exp{_, _}:
              {==}
            case Fl.Val.nil{}:
              K.ff({Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{j1, z}, Fl.Val.con{Fl.Val.word{n1, w1}, z}}) == Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.ctor{j1, z}, Fl.Val.con{Fl.Val.word{n1, w1}, z}}} : Fl.Val}, h)
            case Fl.Val.con{_, _}:
              {==}
        case Fl.Val.con{Fl.Val.odd{_}, _}:
          {==}
        case Fl.Val.con{Fl.Val.fun{_, _}, _}:
          {==}
        case Fl.Val.con{Fl.Val.exp{_, _}, _}:
          {==}
        case Fl.Val.con{Fl.Val.nil{}, _}:
          {==}
        case Fl.Val.con{Fl.Val.con{_, _}, _}:
          {==}
    case Fl.Val.con{Fl.Val.ctor{_, Fl.Val.con{_, _}}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}

def special.plain(s: Nt.Special, es: List<&2, Nt.Exp>, +k0: List<&2, Word(8n)>, +c: Nt.Ins, h: Ss.T(Plain(s, List.length(&2, Nt.Exp, es)))) -> {Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}:
  match s es:
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.none{} _:
      {==}
    case Nt.Special.succ{} Nil{}:
      {==}
    case Nt.Special.succ{} Con{_, Nil{}}:
      K.ff({Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}, h)
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.u32{} Nil{}:
      {==}
    case Nt.Special.u32{} Con{_, Nil{}}:
      K.ff({Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}, h)
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.wcon{} Nil{}:
      {==}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      {==}
    case Nt.Special.wcon{} Con{_, Con{_, Nil{}}}:
      K.ff({Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}, h)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      {==}

def atoms.held(p: Sp.Pt, -as: List<&2, Fl.Atom>, -vs: Fl.Val, w: Sa.Atoms.word(p, as, vs)) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  match p w:
    case Sp.Pt{_, _, _, _, _, _, _} Tuple{good, _}:
      good

def ctor.plain(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Nt.Special, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)),
  +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(e, as)), +pl: Ss.T(Plain(s, List.length(&2, Fl.Atom, as))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +len = Sa.vals.length(as, e, vs, ev)
  +w = Sa.atoms.word(as, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(List.length(&2, Fl.Atom, as), room), at, fa, vs, ev)
  %Equal.sym(Fl.Val, Fl.Val.pack.of(s, k0, vs), Fl.Val.ctor{k0, vs}, {\{Nt.Special.zero: \{Fl.Val.lab: _ => h2 => {==}; \{Fl.Val.rfl: h2 => {==}; \{Fl.Val.opq: h2 => {==}; \{Fl.Val.tup: _ => _ => _ => h2 => {==}; \{Fl.Val.ctor: _ => _ => h2 => {==}; \{Fl.Val.nat: _ => h2 => {==}; \{Fl.Val.u32: _ => h2 => {==}; \{Fl.Val.word: _ => _ => h2 => {==}; \{Fl.Val.odd: _ => h2 => {==}; \{Fl.Val.fun: _ => _ => h2 => {==}; \{Fl.Val.exp: _ => _ => h2 => {==}; \{Fl.Val.nil: h2 => K.ff({Fl.Val.pack.of(Nt.Special.zero{}, k0, Fl.Val.nil{}) == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h2); \{Fl.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}; \{Nt.Special.succ: +vs2 => h2 => pack.succ(vs2, k0, h2); \{Nt.Special.wnil: \{Fl.Val.lab: _ => h2 => {==}; \{Fl.Val.rfl: h2 => {==}; \{Fl.Val.opq: h2 => {==}; \{Fl.Val.tup: _ => _ => _ => h2 => {==}; \{Fl.Val.ctor: _ => _ => h2 => {==}; \{Fl.Val.nat: _ => h2 => {==}; \{Fl.Val.u32: _ => h2 => {==}; \{Fl.Val.word: _ => _ => h2 => {==}; \{Fl.Val.odd: _ => h2 => {==}; \{Fl.Val.fun: _ => _ => h2 => {==}; \{Fl.Val.exp: _ => _ => h2 => {==}; \{Fl.Val.nil: h2 => K.ff({Fl.Val.pack.of(Nt.Special.wnil{}, k0, Fl.Val.nil{}) == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h2); \{Fl.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}; \{Nt.Special.wcon: +vs2 => h2 => pack.wcon(vs2, k0, h2); \{Nt.Special.u32: +vs2 => h2 => pack.u32(vs2, k0, h2); \{Nt.Special.none: +vs2 => h2 => {==}; \{}}}}}}} : @s2: Nt.Special -> @+vs2: Fl.Val -> @h2: Ss.T(Plain(s2, Fl.Val.length(vs2))) -> {Fl.Val.pack.of(s2, k0, vs2) == Fl.Val.ctor{k0, vs2} : Fl.Val}}(s, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Plain(s, _)); pl))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(Nt.Ins, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))}, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, special.plain(s, Sl.Atom.exps(env, as), k0, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, env)) : Ss.T(Plain(s, _)); pl))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, _, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  {\{Tuple: +good => \{Tuple: +ws => \{Tuple: g => +all => (+lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(h, vs, ws, good, all), len); +le = Sa.exps.length(as, env); So.cell.op(x, fine, n, d, List.length(&2, Fl.Atom, as), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k0, vs}, Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))}, Sl.Atom.exps(env, as), ws, Re.Val.tree(vs, True{}), g, all, (Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), List.length(&2, Nt.Wd, ws), le, Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw)), (K.lt.le(0n, List.length(&2, Nt.Wd, ws), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(0n, _)); K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size))), K.lt.le(List.length(&2, Nt.Wd, ws), 16n, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(_, 16n)); K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size))))), ctor.tree(k0, vs, ws, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), Fl.Val.length(vs), le, Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len)), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(0n, _)); K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size)), Sa.all.data(h, vs, ws, Sa.vals.fields(as, e, vs, ev, atoms.held(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs, w), terms), all)), lw, ctor.good(k0, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(_, 16n)); K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), 16n), size)), Sa.vals.fields(as, e, vs, ev, atoms.held(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs, w), terms)), ih)); \{}}; \{}}; \{}} : @w2: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))}, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(w)

def ctor.go(s: Nt.Special, as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val,
  +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(e, as)), +es: {Nt.Special.of(k0) == s : Nt.Special}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match s as:
    case Nt.Special.zero{} Nil{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), size)
    case Nt.Special.zero{} Con{+a, +rest}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wnil{} Nil{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), size)
    case Nt.Special.wnil{} Con{+a, +rest}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.none{} +as0:
      ctor.plain(x, fine, n, s, k0, as0, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.succ{} Nil{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), size)
    case Nt.Special.succ{} Con{+a, Nil{}}:
      {\{Tuple: +u => \{Tuple: +us => \{Tuple: +e1 => \{Tuple: e2 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, _)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, _})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Tuple: +j => \{Tuple: good => \{Tuple: g => holds => succ.go(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, j, So.term.of(Fl.Atom.val(e, a), u, e1, K.and.l(Fl.Atom.is_term(e, a), True{}, terms)), good, g, holds, ih); \{}}; \{}}; \{}} : @i2: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, j2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(1n, room), at, K.and.l(Fl.Atom.fits(a), True{}, fa), u, e1)))); \{}}; \{}}; \{}}; \{}} : @i3: Sa.Vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sa.vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs, ev))
    case Nt.Special.succ{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.u32{} Nil{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), size)
    case Nt.Special.u32{} Con{+a, Nil{}}:
      {\{Tuple: +u2 => \{Tuple: +us2 => \{Tuple: +e12 => \{Tuple: e22 => e32 => (%e32 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, _)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); %K.some.inj(Fl.Val, Fl.Val.nil{}, us2, e22) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u2, _})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Tuple: +j3 => \{Tuple: good2 => \{Tuple: g2 => holds2 => u32.go(u2, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, j3, So.term.of(Fl.Atom.val(e, a), u2, e12, K.and.l(Fl.Atom.is_term(e, a), True{}, terms)), good2, g2, holds2, ih); \{}}; \{}}; \{}} : @i22: Hp.Ex(Sv.Ad, j22 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u2, j22)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u2, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u2, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(1n, room), at, K.and.l(Fl.Atom.fits(a), True{}, fa), u2, e12)))); \{}}; \{}}; \{}}; \{}} : @i4: Sa.Vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sa.vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs, ev))
    case Nt.Special.u32{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Nil{}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))), size)
    case Nt.Special.wcon{} Con{+a, Nil{}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Nil{}}}:
      {\{Tuple: +u3 => \{Tuple: +us3 => \{Tuple: +e13 => \{Tuple: e23 => e33 => (%e33 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, _)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Tuple: +v => \{Tuple: +zs => \{Tuple: +e222 => \{Tuple: e322 => e4 => (%e4 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u3, _})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e322) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u3, Fl.Val.con{v, _}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Tuple: +i23 => \{Tuple: o1 => \{Tuple: g1 => h1 => \{Tuple: +j4 => \{Tuple: o2 => \{Tuple: g22 => h2 => wcon.go(u3, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i23, j4, So.term.of(Fl.Atom.val(e, a), u3, e13, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms)), So.term.of(Fl.Atom.val(e, b), v, e222, K.and.l(Fl.Atom.is_term(e, b), True{}, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms))), o1, o2, g1, g22, h1, h2, ih); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p12: Hp.Ex(Sv.Ad, j23 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u3, j23)) -> @p22: Hp.Ex(Sv.Ad, j23 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, j23)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u3, Fl.Val.con{v, Fl.Val.nil{}}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u3, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), u3, e13)), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), v, e222)))); \{}}; \{}}; \{}}; \{}} : @i32: Sa.Vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us3) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u3, us3})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sa.vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us3, e23))); \{}}; \{}}; \{}}; \{}} : @i5: Sa.Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs)), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Sa.vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs, ev))
    case Nt.Special.wcon{} Con{+a, Con{+b, Con{+c, +rest}}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)

def sim.ctor(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.ctor{k0, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.ctor{k0, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.ctor{k0, as}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), List.length(&2, Fl.Atom, as), i => Sl.Op.ins(Fl.Op.ctor{k0, as}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.ctor{k0, as}, e), Fl.Op.is_fine(Fl.Op.ctor{k0, as}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.ctor{k0, as}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.ctor{k0, as}, e), Fl.Op.is_fine(Fl.Op.ctor{k0, as}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => {\{Tuple: +vs2 => \{Tuple: +ev3 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.ctor{k0, as}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x))); %Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, env)) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(k0, vs2), Sl.Ctor.ins(Sl.Tree.of(k0, _), k0, Sl.Atom.exps(env, as), Mk.Code(x, n, d, env, k, m, ls, h, e, fs))); {\{Sl.Tree.none: _ => ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, env, k, m, ls, h, e, fs, at, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), K.and.r(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), vs2, ev3, terms, {==}, ih); \{Sl.Tree.leaf: _ => ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, env, k, m, ls, h, e, fs, at, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), K.and.r(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), vs2, ev3, terms, {==}, ih); \{Sl.Tree.node: \{Tuple: name => two => (%Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), name) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(_, vs2), Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, as), Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}); {\{Nil: t2 => +at2 => +fa2 => +ev2 => +terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), vs2}, Nt.Ins.call{Sl.Rt.node(), Nil{}, Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}), 1n, t2); \{Con: +a => \{Nil: t2 => +at2 => +fa2 => +ev2 => +terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), vs2}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}), 0n, K.succ.inj(0n, 1n, t2)); \{Con: +b => \{Nil: _ => +at2 => +fa2 => +ev2 => +terms2 => {\{Tuple: +u => \{Tuple: +us => \{Tuple: +e1 => \{Tuple: e2 => e33 => (%e33 : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), _}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}); {\{Tuple: +v2 => \{Tuple: +zs => \{Tuple: +e22 => \{Tuple: e32 => e4 => (%e4 : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, _}}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}); %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e32) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v2, _}}}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}); Mk.node(x, fine, n, a, b, d, room, env, k, m, ls, h, e, fs, at2, u, v2, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at2, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa2), u, e1), Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at2, K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa2)), v2, e22), So.term.of(Fl.Atom.val(e, a), u, e1, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms2)), So.term.of(Fl.Atom.val(e, b), v2, e22, K.and.l(Fl.Atom.is_term(e, b), True{}, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms2))), ih)); \{}}; \{}}; \{}}; \{}} : @i2: Sa.Vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, us}}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)})}(Sa.vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us, e2))); \{}}; \{}}; \{}}; \{}} : @i3: Sa.Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs2) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), vs2}, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Mk.Code(x, n, d, env, k, m, ls, h, e, fs)})}(Sa.vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs2, ev2)); \{Con: +c => +rest => t2 => +at2 => +fa2 => +ev2 => +terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), vs2}, Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, Con{a, Con{b, Con{c, rest}}}), Mk.Code(x, n, d, env, k, m, ls, h, e, fs)}), List.length(&2, Fl.Atom, rest), Equal.sym(Nat, 1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(2n+List.length(&2, Fl.Atom, rest), 1n, t2)))); \{}}}; \{}}}; \{}}} : @as2: List<&2, Fl.Atom> -> @two2: {List.length(&2, Fl.Atom, as2) == 2n : Nat} -> @+at2: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as2), room)) -> @+fa2: Ss.T(Fl.Atoms.fit(as2)) -> @+ev2: {Fl.Atom.vals(e, as2) == Some{vs2} : Maybe<&2, Fl.Val>} -> @+terms2: Ss.T(Fl.Atoms.are_terms(e, as2)) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{Sl.Name.node(), vs2}, Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, as2), Mk.Code(x, n, d, env, k, m, ls, h, e, fs)})}(as, two, at, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), ev3, terms)); \{}}; \{}}}} : @t3: Sl.Tree -> @i4: Mk.Is.of(t3, k0, List.length(&2, Fl.Atom, as)) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(k0, vs2), Sl.Ctor.ins(t3, k0, Sl.Atom.exps(env, as), Mk.Code(x, n, d, env, k, m, ls, h, e, fs)))}(Sl.Tree.of(k0, List.length(&2, Fl.Atom, as)), Mk.of(k0, List.length(&2, Fl.Atom, as)))); \{}}; \{}} : @i5: So.Mapped(Fl.Atom.vals(e, as), vs3 => Fl.Val.pack(k0, vs3), v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.ctor{k0, as}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(So.mapped(Fl.Atom.vals(e, as), vs => Fl.Val.pack(k0, vs), v, ev))))

def sim.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.con{a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.con{a, b}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.op{Fl.Op.con{a, b}, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m), 2n, i => Sl.Op.ins(Fl.Op.con{a, b}, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(Fl.Op.con{a, b}, e), Fl.Op.is_fine(Fl.Op.con{a, b}, e), v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Sl.Op.ins(Fl.Op.con{a, b}, env, m, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(Fl.Op.con{a, b}, e), Fl.Op.is_fine(Fl.Op.con{a, b}, e), Ss.Fix.bs(x), s, v => Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, {==}, {==}),
          +v => +ev => +terms => {\{Tuple: +u => \{Tuple: +v2 => \{Tuple: +e1 => \{Tuple: +e2 => e3 => (%K.some.inj(Fl.Val, Fl.Val.con{u, v2}, v, e3) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))); {\{Zero: _ => _ => ih2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.con{u, v2}), fs}}, Nt.Ins.run(0n, Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}); \{Succ: +p2 => \{Tuple: +i3 => \{Tuple: +o1 => \{Tuple: +g1 => h1 => \{Tuple: +j => \{Tuple: +o2 => \{Tuple: +g2 => h2 => ih2 => (+good = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v2, Re.Place.value{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), So.term.of(Fl.Atom.val(e, a), u, e1, terms), o1), o2); {\{Tuple: +w => \{Tuple: +l => \{Tuple: g => \{Tuple: live => \{Tuple: after => holds => Sc.call.ret(x, Sn.Code.steps(x), 1n, p2, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.con{u, v2}), fs}}, Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, h, Ss.Fix.fs(x), [Sv.Val.word(u, i3), Sv.Val.word(v2, j)], w, l, Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, Sv.Val.word(u, i3), [Sv.Val.word(v2, j)], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, Sv.Val.word(v2, j), g2)), g, Sa.bind.point(x, 1n+p2, d, 2n, room, env, k, m, ls, h, e, fs, at, Fl.Val.con{u, v2}, l, live, after, w, holds, good, ih2)); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Ss.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{u, v2}), Ss.Helper.run(x, p2, Sl.Rt.cons(), [Sv.Val.word(u, i3), Sv.Val.word(v2, j)], h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p2, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.con{u, v2}), fs}}, Nt.Ins.run(1n+p2, Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(Ss.cons(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==}), u, v2, good, Sv.Val.word(u, i3), Sv.Val.word(v2, j), h1, h2, p2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @n2: Nat -> @i12: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, j2)) -> @i22: Hp.Ex(Sv.Ad, j2 => St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, v2, j2)) -> @ih2: (@+q2: Sp.Pt -> Sp.At(x, q2, room) -> Sn.Sim(x, n2, d, q2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n2, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.con{u, v2}), fs}}, Nt.Ins.run(n2, Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(n, St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, a, u, Sn.atom.word(a, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u, e1)), St.given.word(Sp.Pt{env, k, m, ls, h, e, fs}, b, v2, Sn.atom.word(b, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v2, e2)), ih)); \{}}; \{}}; \{}}; \{}} : @i2: So.Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x2 => y2 => Some{Fl.Val.con{x2, y2}}, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(So.both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, v, ev))))
