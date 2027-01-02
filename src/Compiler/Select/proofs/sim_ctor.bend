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
import ../../../Shared/proofs/sized.bend as Zsized
import ./sim_pair.bend as Ssim_pa
import ./rt_split.bend as Srt_spl
import ./rt_kit.bend as Srt_kit
import ./valid_env.bend as Svalid_
import ./terms.bend as Te

# A cell with the fields
# ----------------------

def Ends.steps(+x: Ss.Fix, +n: Nat, +d: Fl.Code, e: Fl.Val, +s: Nt.Special, +k0: List<&2, Word(8n)>, vs: Fl.Val, fs: List<&2, Fl.Frame>, +env: Sl.Env, as: List<&2, Fl.Atom>, m: Nat, k: Nt.Exp, ls: List<&2, Nt.Wd>, h: Ss.Here) -> Data:
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(s, k0, vs)), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, Sl.Atom.exps(env, as), Sn.code.gen(d, env, m, k)), ls, Ss.Here.state(h), Ss.Fix.fs(x)))

def next.State(d: Fl.Code, e: Fl.Val, k0: List<&2, Word(8n)>, u: Fl.Val, v: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Te.con.con(u, v))), fs}}

def op.to_u32(env: Sl.Env, a: Fl.Atom) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.to_u32{}, Sl.Atom.exp(env, a), Sl.Exp.any()}

def run.num(n: Nat, +env: Sl.Env, +a: Fl.Atom, d: Fl.Code, m: Nat, k: Nt.Exp, ls: List<&2, Nt.Wd>, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, Sl.Atom.exp(env, a), Sl.Exp.any(), op.to_u32(env, a), Sl.Rt.box(Nt.Special.u32{}), [Sl.Atom.exp(env, a)], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))

def op.succ(env: Sl.Env, a: Fl.Atom) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.succ{}, Sl.Atom.exp(env, a), Sl.Exp.any()}

def run.small(n: Nat, +env: Sl.Env, +a: Fl.Atom, d: Fl.Code, m: Nat, k: Nt.Exp, ls: List<&2, Nt.Wd>, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, Sl.Atom.exp(env, a), Sl.Exp.any(), op.succ(env, a), Sl.Rt.box(Nt.Special.succ{}), [Sl.Atom.exp(env, a)], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))

def op.cons(+env: Sl.Env, a: Fl.Atom, b: Fl.Atom) -> Nt.Exp:
  Nt.Exp.op{Nt.Op.cons{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)}

def run.fix(n: Nat, +env: Sl.Env, +a: Fl.Atom, +b: Fl.Atom, d: Fl.Code, m: Nat, k: Nt.Exp, ls: List<&2, Nt.Wd>, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.bits{}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), op.cons(env, a, b), Sl.Rt.box(Nt.Special.wcon{}), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))

def ctor.eq(n: Nat, +k0: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, pos: K.Yes(Nat.is_lt(0n, n))) -> {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, d, xs} == Re.Ctor.tree(n, k0, d, xs) : Gc.Tree}:
  match n:
    case 0n:
      K.ff({Gc.Tree.cell{Nt.Cell.ctor{k0, 0n}, d, xs} == Re.Ctor.tree(0n, k0, d, xs) : Gc.Tree}, pos)
    case 1n+_:
      {==}

# the cell of the constructor k0 whose fields are vs
def ctor.tree(+k0: List<&2, Word(8n)>, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +len: {n == Fl.Val.length(vs) : Nat}, pos: K.Yes(Nat.is_lt(0n, Fl.Val.length(vs))), data: {Nt.Wd.all_data(ws) == Fl.Val.is_data.go(vs, True{}) : Bool}) ->
  {Gc.Tree.cell{Nt.Cell.ctor{k0, n}, Nt.Cell.is_data(Nt.Cell.ctor{k0, n}, ws), Re.Val.tree(vs, True{})} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}:
  +t1 = Re.Val.tree(vs, True{})
  %Equal.sym(Nat, n, Fl.Val.length(vs), len) : {Gc.Tree.cell{Nt.Cell.ctor{k0, _}, Nt.Wd.all_data(ws), t1} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  %Equal.sym(Bool, Nt.Wd.all_data(ws), Fl.Val.is_data.go(vs, True{}), data) : {Gc.Tree.cell{Nt.Cell.ctor{k0, Fl.Val.length(vs)}, _, t1} == Re.Tree.of(Fl.Val.ctor{k0, vs}) : Gc.Tree}
  ctor.eq(Fl.Val.length(vs), k0, Fl.Val.is_data(Fl.Val.ctor{k0, vs}), t1, pos)

def ctor.good(+k0: List<&2, Word(8n)>, +vs: Fl.Val, high: K.Yes(Te.is_lt.of2(vs)), terms: K.Yes(Re.is_good.fields(vs))) -> K.Yes(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})):
  K.and.i(Te.is_lt.of2(vs), Re.is_good.fields(vs), high, terms)

# the word of the value of a term is not none
def some.word(+v: Fl.Val, +w: Nt.Wd, +h: Ss.Here, term: K.Yes(Fl.Val.is_term(v)), holds: Ss.holds.of(h, v, w)) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}:
  {\{Tuple: +a => e => (%Equal.sym(Nt.Wd, w, Sv.word.of(v, a), e) : {Nt.Test.run(Nt.Test.none{}, _, _) == Some{False{}} : Maybe<&2, Bool>}; Sv.test.none(v, a, Sv.Val.word(v, a), term)); \{}} : @i2: Hp.Ex(Sv.Ad, a2 => {w == Sv.word.of(v, a2) : Nt.Wd}) -> {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}}(Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def box.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{False{}} : Maybe<&2, Bool>}, exps: {Ss.exps.state(h, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +boxed: K.Yes(Ss.Box.is(Nt.Special.of(k0))), +count: {Fl.Val.length(vs) == Ss.Box.takes(Nt.Special.of(k0)) : Nat}, +terms: K.Yes(Re.is_good.fields(vs)), good: K.Yes(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sr.res.fix(Nt.State.test(Ss.Here.state(h), o, ex, ey, ls), False{}, Ss.exp.state(h, er, ls), w => Nt.Ins.run(0n, Sn.code.gen(d, env, m, k), Nt.Wds.snoc(ls, w), Ss.Here.state(h), Ss.Fix.fs(x)), u => Nt.Res.more{}, t), {==})
    case 1n+(+p):
      +t4: Fl.Val = Fl.Val.ctor{k0, vs}
      +t3 = Nt.Special.of(k0)
      +t2 = Sn.code.gen(d, env, m, k)
      -t1 = Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(t3), es, t2}, ls, Ss.Here.state(h), Ss.Fix.fs(x))
      {\{Tuple: +w3 => \{Tuple: +i => \{Tuple: g => \{Tuple: live => \{Tuple: after => holds_c => (+holds = {holds_c : Ss.Here.holds(i, Re.Ctor.tree(Fl.Val.length(vs), k0, Fl.Val.is_data.go(vs, True{}), Re.Val.tree(vs, True{})), w3)}; St.ends.same(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t4), fs}}, t1, Nt.Ins.run(1n+p, t2, Nt.Wds.snoc(ls, w3), Ss.Here.state(i), Ss.Fix.fs(x)), (%Sr.need.some(w3, Ss.Here.state(i), w2 => s2 => Nt.Ins.run(1n+p, t2, Nt.Wds.snoc(ls, w2), s2, Ss.Fix.fs(x)), some.word(t4, w3, i, {==}, holds)) : {t1 == _ : Nt.Res}; Sr.run.fix.call(p, o, ex, ey, er, Sl.Rt.box(t3), es, t2, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, Ss.ret.state(w3, i), t, exps, g)), Sa.bind.point(x, 1n+p, d, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at, t4, i, live, after, w3, holds, good, ih))); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Ss.Gives(x, Fl.Val.length(vs), h, Re.Tree.of(t4), Ss.Helper.run(x, p, Sl.Rt.box(t3), ws, h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, t4), fs}}, t1)}(Ss.box(x, fine, h, Sa.at.live(x, Nat.add(Fl.Val.length(vs), room), env, k, m, ls, h, e, fs, at), k0, vs, boxed, count, Sa.at.room(x, Fl.Val.length(vs), room, env, k, m, ls, h, e, fs, at, (%Equal.sym(Nat, Fl.Val.length(vs), Ss.Box.takes(t3), count) : K.Yes(Nat.is_lt(0n, _)); {\{Nt.Special.zero: {==}; \{Nt.Special.succ: {==}; \{Nt.Special.wnil: {==}; \{Nt.Special.wcon: {==}; \{Nt.Special.u32: {==}; \{Nt.Special.none: {==}; \{}}}}}}} : @s22: Nt.Special -> K.Yes(Nat.is_lt(0n, Ss.Box.takes(s22)))}(t3))), terms, ws, all, p))

# Numbers
# -------

# the code goes on with the number w0 in a new local, which is the value v
def fix.num(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(a, room)), +v: Fl.Val, +flat: K.Yes(Fl.Val.is_flat(v)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +u0: Nat, +es: List<&2, Nt.Exp>,
  t: {Nt.State.test(Ss.Here.state(h), o, ex, ey, ls) == Some{True{}} : Maybe<&2, Bool>}, g: {Ss.exp.state(h, er, ls) == Some{Sl.Wd.of(v)} : Maybe<&2, Nt.Wd>}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +t1 = Sn.code.gen(d, env, m, k)
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), Nt.Ins.run(n, Nt.Ins.fix{o, ex, ey, er, u0, es, t1}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, t1, Nt.Wds.snoc(ls, Sl.Wd.of(v)), Ss.Here.state(h), Ss.Fix.fs(x)),
    Sr.run.fix.has(n, o, ex, ey, er, u0, es, t1, ls, Ss.Here.state(h), Ss.Fix.fs(x), Sl.Wd.of(v), t, g),
    Sa.bind.point(x, n, d, a, room, env, k, m, ls, h, e, fs, at, v, h, Sa.at.live(x, Nat.add(a, room), env, k, m, ls, h, e, fs, at), Ssim_pa.after.same(a, h), Sl.Wd.of(v), Sp.flat.holds(v, h, flat), Sp.flat.good(v, flat), ih))

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

# Succ
# ----

def succ.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: K.Yes(Fl.Val.is_term(u)), +good: K.Yes(Re.is_good.value(u)), +g: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, u, i), no: K.No(Sv.Is.small(u)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, run.small(n, env, a, d, m, k, ls, h, x)):
  +t3: Fl.Val = Fl.Val.con{u, Fl.Val.nil{}}
  +t2 = Sv.Val.word(u, i)
  +t1 = Sl.Atom.exp(env, a)
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, t3}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{Nt.Test.small{}, t1, Sl.Exp.any(), op.succ(env, a), Sl.Rt.box(_), [t1], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, t3, d, room, env, k, m, ls, h, e, fs, at, Nt.Test.small{}, t1, Sl.Exp.any(), op.succ(env, a), [t1], [t2],
    Srt_kit.test.one(h, Nt.Test.small{}, t1, ls, t2, False{}, g, (%no : {Nt.Test.run(Nt.Test.small{}, t2, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.small(u, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, t1, ls, t2, g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, t2, Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : K.Yes(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    Srt_spl.fields.one(u, term, good), ctor.good(k0, t3, {==}, Srt_spl.fields.one(u, term, good)), ih)

def succ.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: K.Yes(Fl.Val.is_term(u)), +good: K.Yes(Re.is_good.value(u)), +g: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, u, i), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, run.small(n, env, a, d, m, k, ls, h, x)):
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
      +t3 = Sl.Atom.exp(env, a)
      -t2 = run.small(n, env, a, d, m, k, ls, h, x)
      +t1 = Nt.Nat.is_top(n1)
      {\{False: +eb2 => (+more = {\{True: \{True: h2 => e2 => {==}; \{False: h2 => e2 => Equal.sym(Bool, True{}, False{}, e2); \{}}}; \{False: b0 => h2 => e2 => K.ff(K.Yes(b0), h2); \{}}} : @a2: Bool -> @b2: Bool -> @h2: K.Yes(a2) -> @e2: K.No(Bool.and(a2, Bool.not(b2))) -> K.Yes(b2)}(Nt.Nat.fits(n1), Nt.Nat.fits(1n+n1), good, eb2); %Equal.sym(Bool, t1, False{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Te.con.nat(n1))), fs}}, t2); fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.nat{1n+n1}, more, Nt.Test.small{}, t3, Sl.Exp.any(), op.succ(env, a), Sl.Rt.box(Nt.Special.succ{}), [t3], Srt_kit.test.one(h, Nt.Test.small{}, t3, ls, Nt.Wd.nat{n1}, True{}, g, (%Equal.sym(Bool, t1, False{}, eb2) : {Some{Bool.not(_)} == Some{True{}} : Maybe<&2, Bool>}; {==})), So.op.one(h, Nt.Op.succ{}, t3, ls, Nt.Wd.nat{n1}, Some{Nt.Wd.nat{1n+n1}}, g, (%Equal.sym(Bool, Nt.Nat.fits(1n+n1), True{}, more) : {Nt.Op.fit(_, Nt.Wd.nat{1n+n1}) == Some{Nt.Wd.nat{1n+n1}} : Maybe<&2, Nt.Wd>}; {==})), ih)); \{True: +eb2 => (%Equal.sym(Bool, t1, True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.nat(_, n1, k0, Te.con.nat(n1))), fs}}, t2); succ.box(Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, i, term, good, g, holds, (%Equal.sym(Bool, t1, True{}, eb2) : K.No(Bool.not(_)); {==}), ih)); \{}}} : @b3: Bool -> @+eb2: {t1 == b3 : Bool} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Te.con.nat(n1))), fs}}, t2)}(t1, {==})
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

def u32.box(+u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: K.Yes(Fl.Val.is_term(u)), +good: K.Yes(Re.is_good.value(u)), +g: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, u, i), no: K.No(Fl.Val.is_num(Nt.Num.word{32n}, u)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}), fs}}, run.num(n, env, a, d, m, k, ls, h, x)):
  +t4: Fl.Val = Fl.Val.con{u, Fl.Val.nil{}}
  +t3 = Sv.Val.word(u, i)
  +t2: Nt.Test = Nt.Test.num{Nt.Num.word{32n}}
  +t1 = Sl.Atom.exp(env, a)
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, t4}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{t2, t1, Sl.Exp.any(), op.to_u32(env, a), Sl.Rt.box(_), [t1], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, t4, d, room, env, k, m, ls, h, e, fs, at, t2, t1, Sl.Exp.any(), op.to_u32(env, a), [t1], [t3],
    Srt_kit.test.one(h, t2, t1, ls, t3, False{}, g, (%no : {Nt.Test.run(t2, t3, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.num(u, Nt.Num.word{32n}, i, Nt.Wd.none{}, term))),
    Sc.exps.one(h, t1, ls, t3, g), Sa.all.con(h, Re.Tree.of(u), Gc.Tree.nil{}, t3, Nil{}, holds, all.nil(h)),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : K.Yes(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    Srt_spl.fields.one(u, term, good), ctor.good(k0, t4, {==}, Srt_spl.fields.one(u, term, good)), ih)

def u32.go(u: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(1n, room)), +i: Sv.Ad, +term: K.Yes(Fl.Val.is_term(u)), +good: K.Yes(Re.is_good.value(u)), +g: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: Sv.holds.of(h, u, i), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, run.num(n, env, a, d, m, k, ls, h, x)):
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
          +t1 = Sl.Atom.exp(env, a)
          fix.num(x, fine, n, d, 1n, room, env, k, m, ls, h, e, fs, at, Fl.Val.u32{U32{w1}}, {==}, Nt.Test.num{Nt.Num.word{32n}}, t1, Sl.Exp.any(), op.to_u32(env, a), Sl.Rt.box(Nt.Special.u32{}), [t1], Srt_kit.test.one(h, Nt.Test.num{Nt.Num.word{32n}}, t1, ls, Nt.Wd.word{32n, w1}, True{}, g, {==}), So.op.one(h, Nt.Op.to_u32{}, t1, ls, Nt.Wd.word{32n, w1}, Some{Nt.Wd.u32{w1}}, g, (%Equal.sym(Word(32n), Sd.Word.resize(32n, 32n, w1), w1, Zsized.same(32n, w1)) : {Some{Nt.Wd.u32{_}} == Some{Nt.Wd.u32{w1}} : Maybe<&2, Nt.Wd>}; {==})), ih)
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

def bits.calc(+v: Fl.Val, +w: Nt.Wd, +m: Maybe<&2, Bool>, +a: Sv.Ad, term: K.Yes(Fl.Val.is_term(v)), e: {Nt.Wd.bit(w) == m : Maybe<&2, Bool>}) -> {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}:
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
      By.nat(Fl.Val.length(vs1), n => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.tree.is_data(n, k1, v, vs1), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, +p => Sv.either(u => {Nt.Test.calc(Nt.Test.bits{}, w, u) == Some{False{}} : Maybe<&2, Bool>}, Te.if.is_data(v, k1, p), a, Sv.ptr.ctor(k1, p, v, a), {==}, b => s => k => u0 => {==}))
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
      By.nat(Fl.Val.length(vs1), n2 => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.tree.fun(n2, f1, vs1), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.exp{+f1, +vs1}:
      By.nat(Fl.Val.length(vs1), n3 => {Nt.Test.calc(Nt.Test.bits{}, w, Sv.Tree.word(Re.tree.exp(n3, f1, vs1), a)) == Some{False{}} : Maybe<&2, Bool>}, {==}, _ => {==})
    case Fl.Val.nil{}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}, term)
    case Fl.Val.con{_, _}:
      K.ff({Nt.Test.calc(Nt.Test.bits{}, w, Sv.Val.word(v, a)) == Some{Bits.of(m, v)} : Maybe<&2, Bool>}, term)

def wcon.box(+u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: K.Yes(Fl.Val.is_term(u)), +t2: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(u)), +o2: K.Yes(Re.is_good.value(v)), +g1: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Ss.exp.exp(h, env, b, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Sv.holds.of(h, u, i), +h2: Sv.holds.of(h, v, j), no: K.No(Bits.of(Sv.Val.bit(u), v)), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Te.con.con(u, v)}), fs}}, run.fix(n, env, a, b, d, m, k, ls, h, x)):
  +t7: Nt.Test = Nt.Test.bits{}
  +t6 = Sl.Atom.exp(env, a)
  +t5 = Sl.Atom.exp(env, b)
  +t4 = Sv.Val.word(v, j)
  +t3 = Sv.Val.word(u, i)
  %es : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, Te.con.con(u, v)}), fs}}, Nt.Ins.run(n, Nt.Ins.fix{t7, t6, t5, op.cons(env, a, b), Sl.Rt.box(_), [t6, t5], Sn.code.gen(d, env, m, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  box.go(n, x, fine, k0, Te.con.con(u, v), d, room, env, k, m, ls, h, e, fs, at, t7, t6, t5, op.cons(env, a, b), [t6, t5], [t3, t4],
    Sw.test.two(h, t7, t6, t5, ls, t3, t4, False{}, g1, g2,
      (%no : {Nt.Test.run(t7, t3, t4) == Some{_} : Maybe<&2, Bool>}; (%Equal.sym(Nt.Sort, Nt.Wd.sort(t3), Nt.Sort.value{}, Sv.word.sort(u, i, t1)) : {Nt.Test.run.if(Nt.Test.is_ok(t7, _), Nt.Test.calc(t7, t3, t4)) == Some{Bits.of(Sv.Val.bit(u), v)} : Maybe<&2, Bool>}; bits.calc(v, t3, Sv.Val.bit(u), j, t2, Sv.word.bit(u, i, t1))))),
    Srt_kit.exps.con(h, t6, [t5], ls, t3, [t4], g1, Sc.exps.one(h, t5, ls, t4, g2)),
    Sa.all.con(h, Re.Tree.of(u), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, t3, [t4], h1, Sa.all.con(h, Re.Tree.of(v), Gc.Tree.nil{}, t4, Nil{}, h2, all.nil(h))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : K.Yes(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : {2n == Ss.Box.takes(_) : Nat}; {==}),
    Mk.two.good(u, v, t1, o1, t2, o2), ctor.good(k0, Te.con.con(u, v), {==}, Mk.two.good(u, v, t1, o1, t2, o2)), ih)

def bits.none(v: Fl.Val) -> K.No(Bits.of(None{}, v)):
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

def word.fits(+n1: Nat, h: K.Yes(Nat.is_lt(n1, 32n))) -> K.Yes(Nat.is_le(1n+n1, 32n)):
  K.lt.le(n1, 32n, h)

def wcon.go(u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: K.Yes(Fl.Val.is_term(u)), +t2: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(u)), +o2: K.Yes(Re.is_good.value(v)), +g1: {Ss.exp.exp(h, env, a, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {Ss.exp.exp(h, env, b, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: Sv.holds.of(h, u, i), +h2: Sv.holds.of(h, v, j), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)):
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
          +t8 = Sl.Atom.exp(env, b)
          +t7 = Sl.Atom.exp(env, a)
          -t5 = Te.con.ctor(k1, n12, w12)
          +t4 = Pg.Program.unbit(k1)
          -t3 = run.fix(n, env, a, b, d, m, k, ls, h, x)
          {\{True: \{Some: +c1 => +eb2 => +em2 => (-t6: Nt.Wd = Nt.Wd.word{1n+n12, WCon{c1, w12}}; (%Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, t5)), fs}}, t3); %Equal.sym(Maybe<&2, Bool>, t4, Some{c1}, em2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con.if(_, n12, w12, k0, t5)), fs}}, t3); fix.num(x, fine, n, d, 2n, room, env, k, m, ls, h, e, fs, at, Fl.Val.word{1n+n12, WCon{c1, w12}}, word.fits(n12, eb2), Nt.Test.bits{}, t7, t8, op.cons(env, a, b), Sl.Rt.box(Nt.Special.wcon{}), [t7, t8], Sw.test.two(h, Nt.Test.bits{}, t7, t8, ls, Nt.Wd.ctor{k1}, Nt.Wd.word{n12, w12}, True{}, g1, g2, (%Equal.sym(Maybe<&2, Bool>, t4, Some{c1}, em2) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n12, 32n)} == Some{True{}} : Maybe<&2, Bool>}; %Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : {Some{True{} && _} == Some{True{}} : Maybe<&2, Bool>}; {==})), Srt_kit.exp.op(h, Nt.Op.cons{}, t7, t8, ls, Nt.Wd.ctor{k1}, Nt.Wd.word{n12, w12}, Some{t6}, g1, g2, (%Equal.sym(Maybe<&2, Bool>, t4, Some{c1}, em2) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.cons.of(_, n12, w12), w => Nt.Wd.fit(w)) == Some{t6} : Maybe<&2, Nt.Wd>}; %Equal.sym(Bool, Nat.is_le(1n+n12, 32n), True{}, word.fits(n12, eb2)) : {Nt.Op.fit(_, t6) == Some{t6} : Maybe<&2, Nt.Wd>}; {==})), ih))); \{None: eb2 => +em2 => (%Equal.sym(Bool, Nat.is_lt(n12, 32n), True{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, t5)), fs}}, t3); %Equal.sym(Maybe<&2, Bool>, t4, None{}, em2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con.if(_, n12, w12, k0, t5)), fs}}, t3); wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.word{n12, w12}, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Maybe<&2, Bool>, t4, None{}, em2) : K.No(Bits.if(Maybe.is_some(&2, Bool, _), n12)); {==}), ih)); \{}}}; \{False: _ => +eb2 => em2 => (%Equal.sym(Bool, Nat.is_lt(n12, 32n), False{}, eb2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(_, k1, n12, w12, k0, t5)), fs}}, t3); wcon.box(Fl.Val.ctor{k1, Fl.Val.nil{}}, Fl.Val.word{n12, w12}, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Bool, Nat.is_lt(n12, 32n), False{}, eb2) : K.No(Bool.and(Maybe.is_some(&2, Bool, t4), _)); K.and.f(Maybe.is_some(&2, Bool, t4))), ih)); \{}}} : @b02: Bool -> @m02: Maybe<&2, Bool> -> @+eb2: {Nat.is_lt(n12, 32n) == b02 : Bool} -> @+em2: {t4 == m02 : Maybe<&2, Bool>} -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Pack.con(Nat.is_lt(n12, 32n), k1, n12, w12, k0, t5)), fs}}, t3)}(Nat.is_lt(n12, 32n), t4, {==}, {==})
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
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u, v, fs), run.fix(n, env, a, b, d, m, k, ls, h, x)), o1)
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

def pack.succ(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: K.Yes(Bool.not(Nat.is_eq(Fl.Val.length(vs), 1n)))) -> {Fl.Val.pack.of(Nt.Special.succ{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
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

def pack.u32(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: K.Yes(Bool.not(Nat.is_eq(Fl.Val.length(vs), 1n)))) -> {Fl.Val.pack.of(Nt.Special.u32{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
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

def pack.wcon(vs: Fl.Val, +k0: List<&2, Word(8n)>, h: K.Yes(Bool.not(Nat.is_eq(Fl.Val.length(vs), 2n)))) -> {Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs) == Fl.Val.ctor{k0, vs} : Fl.Val}:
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
              -t1: Fl.Val = Fl.Val.con{Fl.Val.ctor{j1, z}, Fl.Val.con{Fl.Val.word{n1, w1}, z}}
              K.ff({Fl.Val.pack.of(Nt.Special.wcon{}, k0, t1) == Fl.Val.ctor{k0, t1} : Fl.Val}, h)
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

def special.plain(s: Nt.Special, es: List<&2, Nt.Exp>, +k0: List<&2, Word(8n)>, +c: Nt.Ins, h: K.Yes(Plain(s, List.length(&2, Nt.Exp, es)))) -> {Sl.Ctor.special(s, k0, es, c) == Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, es)}, es, c} : Nt.Ins}:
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

def atoms.held(p: Sp.Pt, -as: List<&2, Fl.Atom>, -vs: Fl.Val, w: Sa.Atoms.word(p, as, vs)) -> K.Yes(Re.is_good.held(vs)):
  match p w:
    case Sp.Pt{_, _, _, _, _, _, _} Tuple{good, _}:
      good

def ctor.plain(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Nt.Special, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: K.Yes(Fl.Atoms.fit(as)),
  +size: K.Yes(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: K.Yes(Fl.Atoms.are_terms(e, as)), +pl: K.Yes(Plain(s, List.length(&2, Fl.Atom, as))), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) ->
  Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h):
  +t7: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
  -t6: Fl.Step = Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.ctor{k0, vs}), fs}}
  +t5: Nt.Cell = Nt.Cell.ctor{k0, Te.length.of2(env, as)}
  +t3 = Sn.code.gen(d, env, m, k)
  +t2 = Sl.Atom.exps(env, as)
  -t1 = Nat.is_lt(List.length(&2, Fl.Atom, as), 16n)
  +len = Sa.vals.length(as, e, vs, ev)
  +w = Sa.atoms.word(as, t7, x, fine, Nat.add(List.length(&2, Fl.Atom, as), room), at, fa, vs, ev)
  +t4 = Sa.vals.fields(as, e, vs, ev, atoms.held(t7, as, vs, w), terms)
  %Equal.sym(Fl.Val, Fl.Val.pack.of(s, k0, vs), Fl.Val.ctor{k0, vs}, {\{Nt.Special.zero: \{Fl.Val.lab: _ => h2 => {==}; \{Fl.Val.rfl: h2 => {==}; \{Fl.Val.opq: h2 => {==}; \{Fl.Val.tup: _ => _ => _ => h2 => {==}; \{Fl.Val.ctor: _ => _ => h2 => {==}; \{Fl.Val.nat: _ => h2 => {==}; \{Fl.Val.u32: _ => h2 => {==}; \{Fl.Val.word: _ => _ => h2 => {==}; \{Fl.Val.odd: _ => h2 => {==}; \{Fl.Val.fun: _ => _ => h2 => {==}; \{Fl.Val.exp: _ => _ => h2 => {==}; \{Fl.Val.nil: h2 => K.ff({Fl.Val.pack.of(Nt.Special.zero{}, k0, Fl.Val.nil{}) == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h2); \{Fl.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}; \{Nt.Special.succ: vs2 => h2 => pack.succ(vs2, k0, h2); \{Nt.Special.wnil: \{Fl.Val.lab: _ => h2 => {==}; \{Fl.Val.rfl: h2 => {==}; \{Fl.Val.opq: h2 => {==}; \{Fl.Val.tup: _ => _ => _ => h2 => {==}; \{Fl.Val.ctor: _ => _ => h2 => {==}; \{Fl.Val.nat: _ => h2 => {==}; \{Fl.Val.u32: _ => h2 => {==}; \{Fl.Val.word: _ => _ => h2 => {==}; \{Fl.Val.odd: _ => h2 => {==}; \{Fl.Val.fun: _ => _ => h2 => {==}; \{Fl.Val.exp: _ => _ => h2 => {==}; \{Fl.Val.nil: h2 => K.ff({Fl.Val.pack.of(Nt.Special.wnil{}, k0, Fl.Val.nil{}) == Fl.Val.ctor{k0, Fl.Val.nil{}} : Fl.Val}, h2); \{Fl.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}; \{Nt.Special.wcon: vs2 => h2 => pack.wcon(vs2, k0, h2); \{Nt.Special.u32: vs2 => h2 => pack.u32(vs2, k0, h2); \{Nt.Special.none: vs2 => h2 => {==}; \{}}}}}}} : @s2: Nt.Special -> @+vs2: Fl.Val -> @h2: K.Yes(Plain(s2, Fl.Val.length(vs2))) -> {Fl.Val.pack.of(s2, k0, vs2) == Fl.Val.ctor{k0, vs2} : Fl.Val}}(s, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : K.Yes(Plain(s, _)); pl))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, Sl.Ctor.special(s, k0, t2, t3), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  %Equal.sym(Nt.Ins, Sl.Ctor.special(s, k0, t2, t3), Nt.Ins.cell{t5, t2, t3}, special.plain(s, t2, k0, t3, (%Equal.sym(Nat, Te.length.of2(env, as), List.length(&2, Fl.Atom, as), Svalid_.atoms.length(as, env)) : K.Yes(Plain(s, _)); pl))) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, t6, Nt.Ins.run(n, _, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  {\{Tuple: good => \{Tuple: +ws => \{Tuple: g => +all => (+lw = Equal.trans(Nat, List.length(&2, Nt.Wd, ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Sa.all.length(h, vs, ws, good, all), len); +le = Svalid_.atoms.length(as, env); So.cell.op(x, fine, n, d, List.length(&2, Fl.Atom, as), room, env, k, m, ls, h, e, fs, at, Fl.Val.ctor{k0, vs}, t5, t2, ws, Re.Val.tree(vs, True{}), g, all, (Equal.trans(Nat, Te.length.of2(env, as), List.length(&2, Fl.Atom, as), List.length(&2, Nt.Wd, ws), le, Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw)), (K.lt.le(0n, List.length(&2, Nt.Wd, ws), (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : K.Yes(Nat.is_lt(0n, _)); K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), t1, size))), K.lt.le(List.length(&2, Nt.Wd, ws), 16n, (%Equal.sym(Nat, List.length(&2, Nt.Wd, ws), List.length(&2, Fl.Atom, as), lw) : K.Yes(Nat.is_lt(_, 16n)); K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), t1, size))))), ctor.tree(k0, vs, ws, Te.length.of2(env, as), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : {Te.length.of2(env, as) == _ : Nat}; le), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : K.Yes(Nat.is_lt(0n, _)); K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), t1, size)), Sa.all.data(h, vs, ws, t4, all)), lw, ctor.good(k0, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : K.Yes(Nat.is_lt(_, 16n)); K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), t1, size)), t4), ih)); \{}}; \{}}; \{}} : @w2: Sa.Atoms.word(t7, as, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, t6, Nt.Ins.run(n, Nt.Ins.cell{t5, t2, t3}, ls, Ss.Here.state(h), Ss.Fix.fs(x)))}(w)

def ctor.go(s: Nt.Special, as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +d: Fl.Code, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: K.Yes(Fl.Atoms.fit(as)), +size: K.Yes(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val,
  +ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: K.Yes(Fl.Atoms.are_terms(e, as)), +es: {Nt.Special.of(k0) == s : Nt.Special}, ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h):
  match s as:
    case Nt.Special.zero{} Nil{}:
      K.ff(Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h), size)
    case Nt.Special.zero{} Con{+a, +rest}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wnil{} Nil{}:
      K.ff(Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h), size)
    case Nt.Special.wnil{} Con{+a, +rest}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.none{} +as0:
      ctor.plain(x, fine, n, s, k0, as0, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.succ{} Nil{}:
      K.ff(Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h), size)
    case Nt.Special.succ{} Con{+a, Nil{}}:
      +t2: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t1 = run.small(n, env, a, d, m, k, ls, h, x)
      {\{Tuple: +u => \{Tuple: us => \{Tuple: +e1 => \{Tuple: e2 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, _)), fs}}, t1); %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, _})), fs}}, t1); {\{Tuple: j => \{Tuple: good => \{Tuple: g => holds => succ.go(u, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, j, So.term.of(Fl.Atom.val(e, a), u, e1, K.and.l(Fl.Atom.is_term(e, a), True{}, terms)), good, g, holds, ih); \{}}; \{}}; \{}} : @i2: Hp.Ex(Sv.Ad, j2 => St.Given(t2, a, u, j2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}})), fs}}, t1)}(St.given.word(t2, a, u, Sn.atom.word(a, t2, x, fine, Nat.add(1n, room), at, K.and.l(Fl.Atom.fits(a), True{}, fa), u, e1)))); \{}}; \{}}; \{}}; \{}} : @i3: Sa.Vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs)), fs}}, t1)}(Sa.vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs, ev))
    case Nt.Special.succ{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.u32{} Nil{}:
      K.ff(Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h), size)
    case Nt.Special.u32{} Con{+a, Nil{}}:
      +t4: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t3 = run.num(n, env, a, d, m, k, ls, h, x)
      {\{Tuple: +u2 => \{Tuple: us2 => \{Tuple: +e12 => \{Tuple: e22 => e32 => (%e32 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, _)), fs}}, t3); %K.some.inj(Fl.Val, Fl.Val.nil{}, us2, e22) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u2, _})), fs}}, t3); {\{Tuple: j3 => \{Tuple: good2 => \{Tuple: g2 => holds2 => u32.go(u2, x, fine, n, k0, es, a, d, room, env, k, m, ls, h, e, fs, at, j3, So.term.of(Fl.Atom.val(e, a), u2, e12, K.and.l(Fl.Atom.is_term(e, a), True{}, terms)), good2, g2, holds2, ih); \{}}; \{}}; \{}} : @i22: Hp.Ex(Sv.Ad, j22 => St.Given(t4, a, u2, j22)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u2, Fl.Val.nil{}})), fs}}, t3)}(St.given.word(t4, a, u2, Sn.atom.word(a, t4, x, fine, Nat.add(1n, room), at, K.and.l(Fl.Atom.fits(a), True{}, fa), u2, e12)))); \{}}; \{}}; \{}}; \{}} : @i4: Sa.Vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs)), fs}}, t3)}(Sa.vals.con(Fl.Atom.val(e, a), Some{Fl.Val.nil{}}, vs, ev))
    case Nt.Special.u32{} Con{+a, Con{+b, +rest}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Nil{}:
      K.ff(Ends.steps(x, n, d, e, s, k0, vs, fs, env, as, m, k, ls, h), size)
    case Nt.Special.wcon{} Con{+a, Nil{}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Nil{}}}:
      -t7: Nt.Special = Nt.Special.wcon{}
      +t6: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t5 = run.fix(n, env, a, b, d, m, k, ls, h, x)
      {\{Tuple: +u3 => \{Tuple: +us3 => \{Tuple: +e13 => \{Tuple: e23 => e33 => (%e33 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(t7, k0, _)), fs}}, t5); {\{Tuple: +v => \{Tuple: zs => \{Tuple: +e222 => \{Tuple: e322 => e4 => (%e4 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(t7, k0, Fl.Val.con{u3, _})), fs}}, t5); %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e322) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(t7, k0, Fl.Val.con{u3, Fl.Val.con{v, _}})), fs}}, t5); {\{Tuple: i23 => \{Tuple: o1 => \{Tuple: g1 => h1 => \{Tuple: j4 => \{Tuple: o2 => \{Tuple: g22 => h2 => wcon.go(u3, v, x, fine, n, k0, es, a, b, d, room, env, k, m, ls, h, e, fs, at, i23, j4, So.term.of(Fl.Atom.val(e, a), u3, e13, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms)), So.term.of(Fl.Atom.val(e, b), v, e222, K.and.l(Fl.Atom.is_term(e, b), True{}, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms))), o1, o2, g1, g22, h1, h2, ih); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p12: Hp.Ex(Sv.Ad, j23 => St.Given(t6, a, u3, j23)) -> @p22: Hp.Ex(Sv.Ad, j23 => St.Given(t6, b, v, j23)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, next.State(d, e, k0, u3, v, fs), t5)}(St.given.word(t6, a, u3, Sn.atom.word(a, t6, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), u3, e13)), St.given.word(t6, b, v, Sn.atom.word(b, t6, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), v, e222)))); \{}}; \{}}; \{}}; \{}} : @i32: Sa.Vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us3) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(t7, k0, Fl.Val.con{u3, us3})), fs}}, t5)}(Sa.vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us3, e23))); \{}}; \{}}; \{}}; \{}} : @i5: Sa.Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.pack.of(t7, k0, vs)), fs}}, t5)}(Sa.vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs, ev))
    case Nt.Special.wcon{} Con{+a, Con{+b, Con{+c, +rest}}}:
      ctor.plain(x, fine, n, s, k0, as, d, room, env, k, m, ls, h, e, fs, at, fa, size, vs, ev, terms, {==}, ih)

def sim.ctor(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: K.Yes(Fl.Op.fits(Fl.Op.ctor{k0, as})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.ctor{k0, as}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t11: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t10 = Sl.Name.node()
      +t9 = Fl.Atoms.fit(as)
      +t7: Fl.Op = Fl.Op.ctor{k0, as}
      -t6 = Fl.Fields.fit(List.length(&2, Fl.Atom, as))
      -t5 = Nt.Ins.run(n, Sl.Op.ins(t7, env, m, Sn.code.gen(d, env, m, k)), ls, Ss.Here.state(h), Ss.Fix.fs(x))
      -t4 = Mk.Code(x, n, d, env, k, m, ls, h, e, fs)
      +s = {Fl.State{Fl.Code.op{t7, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), List.length(&2, Fl.Atom, as), i => Sl.Op.ins(t7, env, m, i), ls, Ss.Here.state(h), Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(t7, e), Fl.Op.is_fine(t7, e), v => Te.next.State(d, e, v, fs), t5,
          So.has.step(Fl.Op.run(t7, e), Fl.Op.is_fine(t7, e), Ss.Fix.bs(x), s, v => Te.next.State(d, e, v, fs), {==}, {==}),
          +v => ev => +terms => {\{Tuple: +vs2 => (-t8 = Te.ctor.node(vs2); \{Tuple: +ev3 => e3 => (%e3 : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, t5); %Equal.sym(Nat, Te.length.of2(env, as), List.length(&2, Fl.Atom, as), Svalid_.atoms.length(as, env)) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(k0, vs2), Sl.Ctor.ins(Sl.Tree.of(k0, _), k0, Sl.Atom.exps(env, as), t4)); {\{Sl.Tree.none: _ => ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, env, k, m, ls, h, e, fs, at, K.and.l(t9, t6, fits), K.and.r(t9, t6, fits), vs2, ev3, terms, {==}, ih); \{Sl.Tree.leaf: _ => ctor.go(Nt.Special.of(k0), as, x, fine, n, k0, d, room, env, k, m, ls, h, e, fs, at, K.and.l(t9, t6, fits), K.and.r(t9, t6, fits), vs2, ev3, terms, {==}, ih); \{Sl.Tree.node: \{Tuple: name => two => (%Equal.sym(List<&2, Word(8n)>, k0, t10, name) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(_, vs2), Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, as), t4}); {\{Nil: t2 => at2 => fa2 => ev2 => terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, t8, Nt.Ins.call{Sl.Rt.node(), Nil{}, t4}), 1n, t2); \{Con: +a => \{Nil: t2 => at2 => fa2 => ev2 => terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, t8, Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a)], t4}), 0n, K.succ.inj(0n, 1n, t2)); \{Con: +b => (-t1: Nt.Ins = Nt.Ins.call{Sl.Rt.node(), [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b)], t4}; \{Nil: _ => +at2 => +fa2 => ev2 => +terms2 => {\{Tuple: +u => \{Tuple: +us => \{Tuple: +e1 => \{Tuple: e2 => e33 => (%e33 : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{t10, _}, t1); {\{Tuple: +v2 => \{Tuple: zs => \{Tuple: +e22 => \{Tuple: e32 => e4 => (%e4 : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{t10, Fl.Val.con{u, _}}, t1); %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e32) : Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{t10, Fl.Val.con{u, Fl.Val.con{v2, _}}}, t1); Mk.node(x, fine, n, a, b, d, room, env, k, m, ls, h, e, fs, at2, u, v2, Sn.atom.word(a, t11, x, fine, Nat.add(2n, room), at2, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa2), u, e1), Sn.atom.word(b, t11, x, fine, Nat.add(2n, room), at2, K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa2)), v2, e22), So.term.of(Fl.Atom.val(e, a), u, e1, K.and.l(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms2)), So.term.of(Fl.Atom.val(e, b), v2, e22, K.and.l(Fl.Atom.is_term(e, b), True{}, K.and.r(Fl.Atom.is_term(e, a), Fl.Atoms.are_terms(e, [b]), terms2))), ih)); \{}}; \{}}; \{}}; \{}} : @i2: Sa.Vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.ctor{t10, Fl.Val.con{u, us}}, t1)}(Sa.vals.con(Fl.Atom.val(e, b), Some{Fl.Val.nil{}}, us, e2))); \{}}; \{}}; \{}}; \{}} : @i3: Sa.Vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs2) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, t8, t1)}(Sa.vals.con(Fl.Atom.val(e, a), Fl.Atom.vals(e, [b]), vs2, ev2)); \{Con: c => +rest => t2 => at2 => fa2 => ev2 => terms2 => K.zero.succ(Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, t8, Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, Con{a, Con{b, Con{c, rest}}}), t4}), Te.length.of3(rest), Equal.sym(Nat, 1n+Te.length.of3(rest), 0n, K.succ.inj(1n+Te.length.of3(rest), 0n, K.succ.inj(2n+Te.length.of3(rest), 1n, t2)))); \{}}}); \{}}}; \{}}} : @as2: List<&2, Fl.Atom> -> @two2: {List.length(&2, Fl.Atom, as2) == 2n : Nat} -> @+at2: Sp.At(x, t11, Nat.add(List.length(&2, Fl.Atom, as2), room)) -> @+fa2: K.Yes(Fl.Atoms.fit(as2)) -> @+ev2: {Fl.Atom.vals(e, as2) == Some{vs2} : Maybe<&2, Fl.Val>} -> @+terms2: K.Yes(Fl.Atoms.are_terms(e, as2)) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, t8, Nt.Ins.call{Sl.Rt.node(), Sl.Atom.exps(env, as2), t4})}(as, two, at, K.and.l(t9, t6, fits), ev3, terms)); \{}}; \{}}}} : @t3: Sl.Tree -> @i4: Mk.Is.of(t3, k0, List.length(&2, Fl.Atom, as)) -> Mk.Goal(x, n, d, env, k, m, ls, h, e, fs, Fl.Val.pack(k0, vs2), Sl.Ctor.ins(t3, k0, Sl.Atom.exps(env, as), t4))}(Sl.Tree.of(k0, List.length(&2, Fl.Atom, as)), Mk.of(k0, List.length(&2, Fl.Atom, as)))); \{}}); \{}} : @i5: So.Mapped(Fl.Atom.vals(e, as), vs3 => Fl.Val.pack(k0, vs3), v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), t5)}(So.mapped(Fl.Atom.vals(e, as), vs => Fl.Val.pack(k0, vs), v, ev))))

def sim.con(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, Nat.add(2n, room)), +fits: K.Yes(Fl.Op.fits(Fl.Op.con{a, b})), ih: @+q: Sp.Pt -> Sp.At(x, q, room) -> Sn.Sim(x, n, d, q)) -> Sn.Sim(x, n, Fl.Code.op{Fl.Op.con{a, b}, d}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +t9 = Sn.code.gen(d, env, m, k)
      +t8 = Sl.Atom.exp(env, b)
      +t5: Fl.Op = Fl.Op.con{a, b}
      +t4 = Ss.Here.state(h)
      +t3: Sp.Pt = Sp.Pt{env, k, m, ls, h, e, fs}
      -t1: Nt.Ins = Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(env, a), t8], t9}
      +s = {Fl.State{Fl.Code.op{t5, d}, e, fs} : Fl.State}
      St.ends.with(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Te.gen.snoc(d, env, m, k), 2n, i => Sl.Op.ins(t5, env, m, i), ls, t4, Ss.Fix.fs(x),
        So.with.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Op.run(t5, e), Fl.Op.is_fine(t5, e), v => Te.next.State(d, e, v, fs), Nt.Ins.run(n, Sl.Op.ins(t5, env, m, t9), ls, t4, Ss.Fix.fs(x)),
          So.has.step(Fl.Op.run(t5, e), Fl.Op.is_fine(t5, e), Ss.Fix.bs(x), s, v => Te.next.State(d, e, v, fs), {==}, {==}),
          +v => ev => terms => {\{Tuple: +u => \{Tuple: +v2 => (-t2: Fl.Step = Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, Fl.Val.con{u, v2}), fs}}; \{Tuple: +e1 => \{Tuple: e2 => e3 => (%K.some.inj(Fl.Val, Fl.Val.con{u, v2}, v, e3) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(e, _), fs}}, Nt.Ins.run(n, t1, ls, t4, Ss.Fix.fs(x))); {\{Zero: _ => _ => ih2 => Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, t2, Nt.Ins.run(0n, t1, ls, t4, Ss.Fix.fs(x)), {==}, {==}); \{Succ: +p2 => \{Tuple: +i3 => (+t7 = Sv.Val.word(u, i3); \{Tuple: o1 => \{Tuple: g1 => h1 => \{Tuple: +j => (+t6 = Sv.Val.word(v2, j); \{Tuple: o2 => \{Tuple: g2 => h2 => ih2 => (+good = K.and.i(Fl.Val.is_term(u) && Re.is_good.value(u), Re.is_good.value(v2), K.and.i(Fl.Val.is_term(u), Re.is_good.value(u), So.term.of(Fl.Atom.val(e, a), u, e1, terms), o1), o2); {\{Tuple: +w => \{Tuple: +l => \{Tuple: g => \{Tuple: live => \{Tuple: after => holds => Sc.call.ret(x, Sn.Code.steps(x), 1n, p2, t2, Sl.Rt.cons(), [Sl.Atom.exp(env, a), t8], t9, ls, h, Ss.Fix.fs(x), [t7, t6], w, l, Srt_kit.exps.con(h, Sl.Atom.exp(env, a), [t8], ls, t7, [t6], g1, Sc.exps.one(h, t8, ls, t6, g2)), g, Sa.bind.point(x, 1n+p2, d, 2n, room, env, k, m, ls, h, e, fs, at, Fl.Val.con{u, v2}, l, live, after, w, holds, good, ih2)); \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Ss.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{u, v2}), Ss.Helper.run(x, p2, Sl.Rt.cons(), [t7, t6], h)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, 1n+p2, t2, Nt.Ins.run(1n+p2, t1, ls, t4, Ss.Fix.fs(x)))}(Ss.cons(x, fine, h, Sa.at.live(x, Nat.add(2n, room), env, k, m, ls, h, e, fs, at), Sa.at.room(x, 2n, room, env, k, m, ls, h, e, fs, at, {==}), u, v2, good, t7, t6, h1, h2, p2))); \{}}; \{}}); \{}}; \{}}; \{}}); \{}}; \{}}} : @n2: Nat -> @i12: Hp.Ex(Sv.Ad, j2 => St.Given(t3, a, u, j2)) -> @i22: Hp.Ex(Sv.Ad, j2 => St.Given(t3, b, v2, j2)) -> @ih2: (@+q2: Sp.Pt -> Sp.At(x, q2, room) -> Sn.Sim(x, n2, d, q2)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n2, t2, Nt.Ins.run(n2, t1, ls, t4, Ss.Fix.fs(x)))}(n, St.given.word(t3, a, u, Sn.atom.word(a, t3, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u, e1)), St.given.word(t3, b, v2, Sn.atom.word(b, t3, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v2, e2)), ih)); \{}}; \{}}); \{}}; \{}} : @i2: So.Both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x2 => y2 => Some{Fl.Val.con{x2, y2}}, v) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Te.next.State(d, e, v, fs), Nt.Ins.run(n, t1, ls, t4, Ss.Fix.fs(x)))}(So.both(Fl.Atom.val(e, a), Fl.Atom.val(e, b), x => y => Some{Fl.Val.con{x, y}}, v, ev))))
