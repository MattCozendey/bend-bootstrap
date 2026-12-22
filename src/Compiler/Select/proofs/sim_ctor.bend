# selection: the operation that makes a constructor
# =================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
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
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./rt_help.bend as Rh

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

def ctor.shape(+k0: List<&2, Word(8n)>, +n: Nat, +ws: List<&2, Nt.Wd>, len: {n == List.length(&2, Nt.Wd, ws) : Nat}, low: Ss.T(Nat.is_lt(0n, List.length(&2, Nt.Wd, ws))), high: Ss.T(Nat.is_lt(List.length(&2, Nt.Wd, ws), 16n))) -> Hp.Cell.shape(Nt.Cell.ctor{k0, n}, ws):
  (len, (K.lt.le(0n, List.length(&2, Nt.Wd, ws), low), K.lt.le(List.length(&2, Nt.Wd, ws), 16n, high)))

def ctor.good(+k0: List<&2, Word(8n)>, +vs: Fl.Val, high: Ss.T(Nat.is_lt(Fl.Val.length(vs), 16n)), terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})):
  K.and.i(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), high, terms)

def plain.go(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as), room)), +vs: Fl.Val, +len: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat},
  +low: Ss.T(Nat.is_lt(0n, List.length(&2, Fl.Atom, as))), +high: Ss.T(Nat.is_lt(List.length(&2, Fl.Atom, as), 16n)), +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), w: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))}, Sl.Atom.exps(env, as), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(h, vs, ws, good, all), len)
      +le = Sa.exps.length(as, env)
      So.cell.op(x, fine, n, d, List.length(&2, Fl.Atom, as), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k0, vs}, Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as))}, Sl.Atom.exps(env, as), ws, Re.Val.tree(vs, True{}), g, all,
        ctor.shape(k0, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), ws, Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), List.length(&2, Nt.Wd, ws), le, Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw)),
          (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(0n, _)); low), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(_, 16n)); high)),
        ctor.tree(k0, vs, ws, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)), List.length(&2, Fl.Atom, as), Fl.Val.length(vs), le, Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len)), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(0n, _)); low), Sa.all.data(h, vs, ws, terms, all)),
        lw, ctor.good(k0, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(_, 16n)); high), terms), ih)

# A constructor that could be a number, but is none
# -------------------------------------------------

def some.of(+v: Fl.Val, +w: Nt.Wd, term: Ss.T(Fl.Val.is_term(v)), i: Hp.Ex(Nat, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  match i:
    case Tuple{+a, e}:
      %Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}
      Sv.test.none(v, a, Sv.Val.word(v, a), term)

# the word of the value of a term is not none
def some.word(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: Ss.T(Fl.Val.is_term(v)), holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  some.of(v, w, term, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def box.end(+x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q), +w: Nt.Wd, +i: Ss.Here, g: {Ss.Helper.run(x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, h) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res},
  live: Ss.Here.live(x, i), after: Ss.Here.after(Fl.Val.length(vs), h, i), +holds: Ss.Here.holds(i, Re.Tree.of(Fl.Val.ctor{k0, vs}), w)) -> Ss.Ends(x, Sn.Code.steps(), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.need(Nt.Res.ret{w, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x))), Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(i), Ss.Fix.fs(x)),
      Sr.run.fix.call(p, o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Nt.Res.ret{w, Ss.Here.state(i)}, t, exps, g),
      Sr.need.some(w, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), some.word(Fl.Val.ctor{k0, vs}, w, i, {==}, holds))),
    Sa.bind.point(x, 1n+p, d, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k0, vs}, i, live, after, w, holds, good, ih))

def box.use(+x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, 1n+p, d, q), r: Ss.Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k0, vs}), Ss.Helper.run(x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, h))) ->
  Ss.Ends(x, Sn.Code.steps(), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+w, Tuple{+i, Tuple{g, Tuple{live, Tuple{after, holds}}}}}:
      box.end(x, p, k0, vs, d, room, env, k, m, ls, h, e, fs, at, o, ex, ey, er, es, ws, t, exps, good, ih, w, i, g, live, after, holds)

def box.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +boxed: Ss.T(Ss.Box.is(Nt.Special.of(k0))), +count: {Fl.Val.length(vs) == Ss.Box.takes(Nt.Special.of(k0)) : Nat}, +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(), 1n, 0n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.res.fix(Nt.State.test(Ss.Here.state(h), o, ex, ey, ls), False{}, Nt.State.exp(Ss.Here.state(h), er, ls), w => Nt.Ins.run(0n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, t), {==})
    case 1n+(+p):
      box.use(x, p, k0, vs, d, room, env, k, m, ls, h, e, fs, at, o, ex, ey, er, es, ws, t, exps, good, ih, Ss.box(x, fine, h, Sa.at.live(x, Nat.add(Fl.Val.length(vs), room), env, k, m, ls, h, e, fs, at), k0, vs, boxed, count, Sa.at.room(x, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at), terms, ws, all, p))

# Operations of words
# -------------------

def op.two(h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +e2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g1: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), e2, ls) == Some{y} : Maybe<&2, Nt.Wd>},
  t: {Nt.Op.run(o, w, y) == r : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, e2}, ls) == r : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e, ls), Some{w}, g1) : {Nt.Exp.op.run(o, _, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls)) == r : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r0, g0), e2, ls), Some{y}, g2) : {Nt.Exp.op.run(o, Some{w}, _) == r : Maybe<&2, Nt.Wd>}
      t

def op.one(+h: Ss.Here, +o: Nt.Op, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +r: Maybe<&2, Nt.Wd>, g: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Op.run(o, w, Nt.Wd.none{}) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.op{o, e, Sl.Exp.any()}, ls) == r : Maybe<&2, Nt.Wd>}:
  op.two(h, o, e, Sl.Exp.any(), ls, w, Nt.Wd.none{}, r, g, Se.exp.imm(h, Nt.Wd.none{}, ls), t)

# the code goes on with the number w0 in a new local, which is the value v
def fix.num(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +u0: Nat, +es: List<&2, Nt.Exp>,
  t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{True{}} : Maybe<&2, Bool>}, g: {Nt.State.exp(Ss.Here.state(h), er, ls) == Some{Sl.Wd.of(v)} : Maybe<&2, Nt.Wd>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, v), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m)), Nt.Wds.snoc(ls, Sl.Wd.of(v)), Ss.Here.state(h), Ss.Fix.fs(x)),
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

def succ.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), no: {Sv.Is.small(u) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, [Sl.Atom.exp(env, a)], [Sv.Val.word(u, i)],
    Sn.test.one(h, Nt.Test.small{}, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.small{}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.small(u, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def top.false(a: Bool, b: Bool, h: Ss.T(a), e: {Bool.and(a, Bool.not(b)) == False{} : Bool}) -> Ss.T(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, True{}, False{}, e)
    case False{} +b0:
      K.ff(Ss.T(b0), h)

def succ.fits(+n1: Nat, fits: Ss.T(Nt.Nat.fits(n1))) -> {Nt.Op.run(Nt.Op.succ{}, Nt.Wd.nat{n1}, Nt.Wd.none{}) == Nt.Op.fit(Nt.Nat.fits(1n+n1), Nt.Wd.nat{1n+n1}) : Maybe<&2, Nt.Wd>}:
  {==}

def succ.nat(b: Bool, +n1: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +eb: {Nt.Nat.is_top(n1) == b : Bool}, +term: Ss.T(Fl.Val.is_term(Fl.Val.nat{n1})), +good: Ss.T(Re.Val.is_good(Fl.Val.nat{n1}, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(Fl.Val.nat{n1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.nat{n1}), Sv.Val.word(Fl.Val.nat{n1}, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case False{}:
      +more = top.false(Nt.Nat.fits(n1), Nt.Nat.fits(1n+n1), good, eb)
      %Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.nat{1n+n1}, more, Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)],
        Sn.test.one(h, Nt.Test.small{}, Sl.Atom.exp(env, a), ls, Nt.Wd.nat{n1}, True{}, g, (%Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : {Some{Bool.not(_)} == Some{True{}} : Maybe<&2, Bool>}; {==})),
        op.one(h, Nt.Op.succ{}, Sl.Atom.exp(env, a), ls, Nt.Wd.nat{n1}, Some{Nt.Wd.nat{1n+n1}}, g, (%Equal.sym(Bool, Nt.Nat.fits(1n+n1), True{}, more) : {Nt.Op.fit(_, Nt.Wd.nat{1n+n1}) == Some{Nt.Wd.nat{1n+n1}} : Maybe<&2, Nt.Wd>}; {==})), ih)
    case True{}:
      %Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      succ.box(Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, (%Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : {Bool.not(_) == False{} : Bool}; {==}), ih)

def succ.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match u:
    case Fl.Val.lab{+k1}:
      succ.box(Fl.Val.lab{k1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.rfl{}:
      succ.box(Fl.Val.rfl{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.opq{}:
      succ.box(Fl.Val.opq{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      succ.box(Fl.Val.tup{q1, a1, b1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      succ.box(Fl.Val.ctor{k1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}:
      succ.nat(Nt.Nat.is_top(n1), n1, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, {==}, term, good, g, holds, ih)
    case Fl.Val.u32{+u1}:
      succ.box(Fl.Val.u32{u1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}:
      succ.box(Fl.Val.word{n1, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.odd{+k1}:
      succ.box(Fl.Val.odd{k1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      succ.box(Fl.Val.fun{f1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      succ.box(Fl.Val.exp{f1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nil{}:
      succ.box(Fl.Val.nil{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      succ.box(Fl.Val.con{a1, b1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)

# U32
# ---

def resize.same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{b, y}, Sd.Word.resize(p, p, t), t, resize.same(p, t))

def u32.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), no: {Fl.Val.is_num(Nt.Num.word{32n}, u) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, [Sl.Atom.exp(env, a)], [Sv.Val.word(u, i)],
    Sn.test.one(h, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.num{Nt.Num.word{32n}}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.num(u, Nt.Num.word{32n}, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, Sl.Atom.exp(env, a), ls, Sv.Val.word(u, i), g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    one.good(u, term, good), ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, one.good(u, term, good)), ih)

def u32.full(+w1: Word(32n), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(Fl.Val.word{32n, w1})), +good: Ss.T(Re.Val.is_good(Fl.Val.word{32n, w1}, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(Fl.Val.word{32n, w1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.word{32n, w1}), Sv.Val.word(Fl.Val.word{32n, w1}, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.u32{U32{w1}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{U32{w1}}, {==}, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)],
    Sn.test.one(h, Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), ls, Nt.Wd.word{32n, w1}, True{}, g, {==}),
    op.one(h, Nt.Op.to_u32{}, Sl.Atom.exp(env, a), ls, Nt.Wd.word{32n, w1}, Some{Nt.Wd.u32{w1}}, g, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, resize.same(32n, w1)) : {Some{Nt.Wd.u32{_}} == Some{Nt.Wd.u32{w1}} : Maybe<&2, Nt.Wd>}; {==})), ih)

def u32.word(n1: Nat, +w1: Word(n1), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +good: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.u32(n1, w1, k0, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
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
      u32.full(w1, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, ih)
    case 33n+(+m1):
      u32.box(Fl.Val.word{33n+m1, w1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)

def u32.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Nat, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match u:
    case Fl.Val.lab{+k1}:
      u32.box(Fl.Val.lab{k1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.rfl{}:
      u32.box(Fl.Val.rfl{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.opq{}:
      u32.box(Fl.Val.opq{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}:
      u32.box(Fl.Val.tup{q1, a1, b1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.ctor{+k1, +vs1}:
      u32.box(Fl.Val.ctor{k1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}:
      u32.box(Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.u32{+u1}:
      u32.box(Fl.Val.u32{u1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}:
      u32.word(n1, w1, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, ih)
    case Fl.Val.odd{+k1}:
      u32.box(Fl.Val.odd{k1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}:
      u32.box(Fl.Val.fun{f1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}:
      u32.box(Fl.Val.exp{f1, vs1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.nil{}:
      u32.box(Fl.Val.nil{}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)
    case Fl.Val.con{+a1, +b1}:
      u32.box(Fl.Val.con{a1, b1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, {==}, ih)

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

def bits.sort(+w: Nt.Wd, +y: Nt.Wd, +b: Bool, e: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}, t: {Nt.Test.calc(Nt.Test.bits{}, w, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Test.run(Nt.Test.bits{}, w, y) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Nt.Sort, Nt.Wd.sort(w), Nt.Sort.value{}, e) : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, w, y)) == Some{b} : Maybe<&2, Bool>}
  t

def bits.ctor(n: Nat, +k1: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Nat) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Ctor.tree(n, k1, d, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def bits.fun(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +w: Nt.Wd, +a: Nat) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def bits.exp(n: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +w: Nt.Wd, +a: Nat) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, xs), a)) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def bits.calc(v: Fl.Val, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Nat, term: Ss.T(Fl.Val.is_term(v)), e: {Nt.Wd.bit(w) == m : Maybe<&2, Bool>}) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}:
  match v:
    case Fl.Val.lab{+k1}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      {==}
    case Fl.Val.ctor{+k1, +vs1}:
      bits.ctor(Fl.Val.length(vs1), k1, Fl.Val.is_data(Fl.Val.ctor{k1, vs1}), Re.Val.tree(vs1, True{}), w, m, a)
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{U32{+u1}}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Wd.bit(w), m, e) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n1, 32n)} == Some{Bits.of(m, Fl.Val.word{n1, w1})} : Maybe<&2, Bool>}
      {==}
    case Fl.Val.odd{+k1}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.odd{k1}, a)) == Some{Bits.of(m, Fl.Val.odd{k1})} : Maybe<&2, Bool>}, term)
    case Fl.Val.fun{+f1, +vs1}:
      bits.fun(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), w, a)
    case Fl.Val.exp{+f1, +vs1}:
      bits.exp(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), w, a)
    case Fl.Val.nil{}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.nil{}, a)) == Some{Bits.of(m, Fl.Val.nil{})} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{+a1, +b1}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(Fl.Val.con{a1, b1}, a)) == Some{Bits.of(m, Fl.Val.con{a1, b1})} : Maybe<&2, Bool>}, term)

def bits.test(+u: Fl.Val, +v: Fl.Val, +i: Nat, +j: Nat, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{Bits.of(Sv.Val.bit(u), v)} : Maybe<&2, Bool>}:
  bits.sort(Sv.Val.word(u, i), Sv.Val.word(v, j), Bits.of(Sv.Val.bit(u), v), Sv.word.sort(u, i, t1), bits.calc(v, Sv.Val.word(u, i), Sv.Val.bit(u), j, t2, Sv.word.bit(u, i, t1)))

def wcon.box(+u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +i: Nat, +j: Nat, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, a), ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Nt.State.exp(Ss.Here.state(h), Sl.Atom.exp(env, b), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, i)), +h2: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), no: {Bits.of(Sv.Val.bit(u), v) == False{} : Bool}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %es : Ss.Ends(x, Sn.Code.steps(), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, Sl.Rt.box(_), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.snoc(env, Nt.Exp.loc{m}), k, 1n+m))}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], [Sv.Val.word(u, i), Sv.Val.word(v, j)],
    Sw.test.two(h, Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ls, Sv.Val.word(u, i), Sv.Val.word(v, j), False{}, g1, g2,
      (%no : {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{_} : Maybe<&2, Bool>}; bits.test(u, v, i, j, t1, t2))),
    Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b)], ls, Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, Sc.exps.one(h, Sl.Atom.exp(env, b), ls, Sv.Val.word(v, j), g2)),
    Sa.all.con(h, Re.Tree.of(u), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, Sv.Val.word(u, i), [Sv.Val.word(v, j)], h1, Sa.all.con(h, Re.Tree.of(v), Gc.Tree.nil{}, Sv.Val.word(v, j), Nil{}, h2, all.nil(h))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : {2n == Ss.Box.takes(_) : Nat}; {==}),
    two.good(u, v, t1, o1, t2, o2), ctor.good(k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, {==}, two.good(u, v, t1, o1, t2, o2)), ih)
