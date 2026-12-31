# sim_tail.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./sim_spec.bend as Ss9Q0
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./sim_end.bend as Sn9Q0
import ./proofs_leg_run.bend as Lr0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_tail.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_tail.bend as Own9Q
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/sim_two.bend as Sw
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ./sim_test.bend as St9Q0
import ./leg_test.bend as LtQ0
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/valid_code.bend as Vc
import ../../../../../Compiler/Select/proofs/sim_op.bend as So

def end.goto(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +s: Fl.State, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(SsQ.Here.state(own9, h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>}, live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.goto{i, es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Sn9Q0.ends.more(own9, gs, h, x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{s}, Lg.run(0n, Nt.Ins.goto{i, es}, ls, SsQ.Here.state(own9, h), gs), {==}, {==})
    case 1n+(+p):
      Inr{Inr{Inr{Inr{(0n, (s, (c, (p, (Ph.here(Ss.Fix.bs(x), s), (step, (tail, ((K.le.lt(p, 1n+p, K.le.refl(p)), K.le.refl(1n+p)), (Ss.Go.goto{w}, (ws, (h, (Lr0.run.goto(p, i, es, ls, SsQ.Here.state(own9, h), gs, ws, w, exps, exp), ((fn, {==}), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))))))))}}}}

def end.jump(+own9: Ow.Own, +gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +s: Fl.State, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), step: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>}, live: SsQ.Here.tight(own9, x, h), all: SsQ.Here.all(own9, h, Ss.Call.trees(c), ws), good: Ss.T(SgQ.Call.good(own9, c))) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Sn9Q0.ends.more(own9, gs, h, x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{s}, Lg.run(0n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, SsQ.Here.state(own9, h), gs), {==}, {==})
    case 1n+(+p):
      Inr{Inr{Inr{Inr{(0n, (s, (c, (p, (Ph.here(Ss.Fix.bs(x), s), (step, (tail, ((K.le.lt(p, 1n+p, K.le.refl(p)), K.le.refl(1n+p)), (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (h, (Lr0.run.jump(p, Ss.Call.fn(c), es, ls, SsQ.Here.state(own9, h), gs, ws, exps), (({==}, suits), (live, (all, (good, NwQ.refl(own9, x, h)))))))))))))))))}}}}

def give.end(+own9: Ow.Own, +gs: Cl.Funs(), fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), term: Ss.T(Own9.Give.term(v, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk),
  step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Give.call(v, fs)} : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match fs:
    case Nil{}:
      end.goto(own9, gs, n, x, s, Ss.Call.done{v}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Own9.Frames.head(Nil{}),
        Own9Q.frames.head(own9, Nil{}, x, fine, h, live, k, ls, wk, gk, hk), {==}, step, tail, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Nil{}), Sv.Val.word(v, i), wk, holds, hk), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, Nil{}), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      end.goto(own9, gs, n, x, s, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Own9.Frames.head(Con{Fl.Frame{f, vs}, rest}),
        Own9Q.frames.head(own9, Con{Fl.Frame{f, vs}, rest}, x, fine, h, live, k, ls, wk, gk, hk), {==}, step, tail, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}), Sv.Val.word(v, i), wk, holds, hk),
        K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), SgQ.Way.good(own9, Fl.Way.frame{}, rest), K.and.i(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), good, SgQ.vals(own9, vs, rest, gf)),
          SgQ.give(own9, vs, rest, gf)))

def tail.one(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ.At(own9, x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.One(Ss.Fix.bs(x), s, Sp.Pt.val(p, b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Val.is_term(v)) -> StQ.Given(own9, p, b, v, a) -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r)) -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0.ends.wrong(own9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{term, es}}}}:
      StQ.given.use(own9, p, b, v, Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r), StQ.given.word(own9, p, b, v, SnQ.atom.word(own9, b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, term, g, es))

def tail.any(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ.At(own9, x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.Any(Ss.Fix.bs(x), s, Sp.Pt.val(p, b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Sp.Pt.val(p, b) == Some{v} : Maybe<&2, Fl.Val>} -> StQ.Given(own9, p, b, v, a) -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r)) -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0.ends.wrong(own9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, es}}}:
      StQ.given.use(own9, p, b, v, Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r), StQ.given.word(own9, p, b, v, SnQ.atom.word(own9, b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, g, es))

def tail.two(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: SpQ.At(own9, x, p, room), +a: Fl.Atom, +b: Fl.Atom, fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)), +s: Fl.State,
  -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, -r: Nt.Res, o: Sw.Two(Ss.Fix.bs(x), s, Sp.Pt.val(p, a), Sp.Pt.val(p, b), q, f),
  go: @+v: Fl.Val -> @+w: Fl.Val -> @+i: Sv.Ad -> @+j: Sv.Ad -> {Sp.Pt.val(p, a) == Some{v} : Maybe<&2, Fl.Val>} -> {Sp.Pt.val(p, b) == Some{w} : Maybe<&2, Fl.Val>} -> Ss.T(q(v, w)) -> StQ.Given(own9, p, a, v, i) -> StQ.Given(own9, p, b, w, j) ->
    {Fl.State.step(Ss.Fix.bs(x), s) == f(v, w) : Fl.Step} -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r)) -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0.ends.wrong(own9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+w, Tuple{+ev, Tuple{+ew, Tuple{t, es}}}}}}:
      StQ.given.use(own9, p, a, v, Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r), StQ.given.word(own9, p, a, v, SnQ.atom.word(own9, a, p, x, fine, room, at, fa, v, ev)), +i => g1 =>
        StQ.given.use(own9, p, b, w, Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r), StQ.given.word(own9, p, b, w, SnQ.atom.word(own9, b, p, x, fine, room, at, fb, w, ew)), +j => g2 => go(v, w, i, j, ev, ew, t, g1, g2, es)))

def ret.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +v: Fl.Val, +i: Sv.Ad, +ev: {Sp.Pt.val(pt, a) == Some{v} : Maybe<&2, Fl.Val>}, given: StQ.Given(own9, pt, a, v, i), term: Ss.T(Own9.Give.term(v, Sp.Pt.fs(pt))), kw: Own9Q.Frame.held(own9, pt), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.ret{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.ret(Ss.Fix.bs(x), v, Sp.Pt.fs(pt)) : Fl.Step}) ->
  Ss9Q0.Ends(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.ret{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.give(Sp.Pt.exp(pt, a), Sp.Pt.k(pt)))):
  match given kw:
    case Tuple{good, Tuple{g, holds}} Tuple{+wk, Tuple{gk, hk}}:
      give.end(own9, gs, Sp.Pt.fs(pt), x, fine, n, Fl.State{Fl.Code.ret{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, v, Sp.Pt.exp(pt, a), Sp.Pt.k(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ.at.tight(own9, x, room, pt, at), i, g, holds, good, SaQ.at.top(own9, x, room, pt, at), term, wk, gk, hk, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Sp.Pt.val(pt, a), Some{v}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, Sp.Pt.fs(pt)), _) == Some{Ss.Give.call(v, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>}; {==}))

def ret.go(+own9: Ow.Own, +gs: Cl.Funs(), fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +at: SpQ.At(own9, x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, fs}}, Lg.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, SsQ.Here.state(own9, h), gs)):
  match fs:
    case Nil{}:
      +s = {Fl.State{Fl.Code.ret{a}, e, Nil{}} : Fl.State}
      tail.one(own9, gs, h, x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, Nil{}}, room, at, a, fits, s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Nil{}), Lg.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, SsQ.Here.state(own9, h), gs), Sn.one.step(Fl.Atom.val(e, a), Ss.Fix.bs(x), s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Nil{}), {==}, {==}),
        +v => +i => ev => term => given => step => ret.end(own9, gs, x, fine, n, a, room, Sp.Pt{env, k, m, ls, h, e, Nil{}}, at, v, i, ev, given, term, SnQ.frame.word(own9, Sp.Pt{env, k, m, ls, h, e, Nil{}}, x, fine, room, at), step))
    case Con{+f0, +fs0}:
      +s = {Fl.State{Fl.Code.ret{a}, e, Con{f0, fs0}} : Fl.State}
      tail.any(own9, gs, h, x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, Con{f0, fs0}}, room, at, a, fits, s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Con{f0, fs0}), Lg.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, SsQ.Here.state(own9, h), gs), Sn.any.step(Fl.Atom.val(e, a), Ss.Fix.bs(x), s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Con{f0, fs0}), {==}, {==}),
        +v => +i => ev => given => step => ret.end(own9, gs, x, fine, n, a, room, Sp.Pt{env, k, m, ls, h, e, Con{f0, fs0}}, at, v, i, ev, given, {==}, SnQ.frame.word(own9, Sp.Pt{env, k, m, ls, h, e, Con{f0, fs0}}, x, fine, room, at), step))

def sim.ret(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.ret{a}, p):
  ret.go(own9, gs, Sp.Pt.fs(p), x, fine, n, a, room, Sp.Pt.env(p), Sp.Pt.k(p), Sp.Pt.n(p), Sp.Pt.ls(p), Sp.Pt.h(p), Sp.Pt.e(p), at, fits)

def eval.exp(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), Fl.Val.exp{f, vs}, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(False{}, Fl.Val.exp{f, vs}, fs)} : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  +w = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, w, g, Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term)),
    end.goto(own9, gs, n, x, s, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, [ea, k], ls, h, [w, wk], ScQ.exps.con(own9, h, ea, [k], ls, w, [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), Sl.Exp.code(ea), Own9.Held.head(Fl.Val.length(vs), Nt.Wd.exp{f}, f),
      Own9Q.exp.code(own9, Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), x, fine, h, live, ea, ls, i, g, holds), Own9.exp.fn(Fl.Val.length(vs), f), step, tail, live, SoQ.all.two(own9, h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), w, wk, holds, hk),
      K.and.i(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, fs), good, gf)))

def eval.other(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), no: {Sv.Is.exp(v) == False{} : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.eval{v, fs}} : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, gs, Sv.Val.word(v, i), g, (%no : {Nt.Test.run(Nt.Test.exp{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    end.jump(own9, gs, n, x, s, Ss.Call.eval{v, fs}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], ScQ.exps.con(own9, h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, ScQ.exps.one(own9, h, k, ls, wk, gk)), {==}, step, tail, live, SoQ.all.two(own9, h, Re.Tree.of(v), Re.Frames.tree(fs), Sv.Val.word(v, i), wk, holds, hk),
      K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), SgQ.Frames.good(own9, fs), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf)))

def eval.not(+own9: Ow.Own, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(False{}, v, fs)} : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)):
  Fv.val.at.f(10n, Gc.And(Bool, Ss.Call), v, u => (Sv.Is.exp(u), Ss.Eval.call(False{}, u, fs)), u => (False{}, Ss.Call.eval{u, fs}),
    u => p => @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, i)) -> @+gd0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+t0: Ss.T(Fl.Val.is_term(u)) -> {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), u, fs) : Fl.Step} -> {Ss.Tail.call(s) == Some{Own9.eval.snd(p)} : Maybe<&2, Ss.Call>} -> {Sv.Is.exp(u) == Own9.eval.fst(p) : Bool} -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs)),
    +u => +g0 => +h0 => +gd0 => +t0 => st0 => tl0 => no0 => eval.other(own9, gs, x, n, fs, s, u, ea, k, ls, h, live, i, g0, h0, gd0, gf, t0, wk, gk, hk, no0, st0, tl0), {==},
    +f1 => +vs1 => +g0 => +h0 => +gd0 => +t0 => st0 => tl0 => _ => eval.exp(own9, gs, x, fine, n, f1, vs1, fs, s, ea, k, ls, h, live, i, g0, h0, gd0, gf, t0, wk, gk, hk, st0, tl0))(g, holds, good, term, step, tail, {==})

def eval.go(+own9: Ow.Own, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +eb: {Fl.Val.is_data(v) == b : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, fs)} : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs)):
  match b:
    case True{}:
      St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Sl.Ins.give(ea, k), ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        give.end(own9, gs, fs, x, fine, n, s, v, ea, k, ls, h, live, i, g, holds, good, gf, Own9.give.term(v, fs, term), wk, gk, hk, (%eb : {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval.if(_, Ss.Fix.bs(x), v, fs) : Fl.Step}; step),
          (%eb : {Ss.Tail.call(s) == Some{Ss.Eval.call(_, v, fs)} : Maybe<&2, Ss.Call>}; tail)))
    case False{}:
      St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.eval(ea, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, gs, Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        eval.not(own9, gs, v, x, fine, n, fs, s, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, step, (%eb : {Ss.Tail.call(s) == Some{Ss.Eval.call(_, v, fs)} : Maybe<&2, Ss.Call>}; tail)))

def eval.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +v: Fl.Val, +i: Sv.Ad, +ev: {Sp.Pt.val(pt, a) == Some{v} : Maybe<&2, Fl.Val>}, given: StQ.Given(own9, pt, a, v, i), +term: Ss.T(Fl.Val.is_term(v)), kw: Own9Q.Frame.held(own9, pt), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.eval{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.eval(Ss.Fix.bs(x), v, Sp.Pt.fs(pt)) : Fl.Step}) ->
  Ss9Q0.Ends(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.eval{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.eval(Sp.Pt.exp(pt, a), Sp.Pt.k(pt)))):
  match given kw:
    case Tuple{good, Tuple{g, holds}} Tuple{+wk, Tuple{gk, hk}}:
      eval.go(own9, gs, Fl.Val.is_data(v), x, fine, n, Sp.Pt.fs(pt), Fl.State{Fl.Code.eval{a}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, v, Sp.Pt.exp(pt, a), Sp.Pt.k(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ.at.tight(own9, x, room, pt, at), i, g, holds, good, SaQ.at.top(own9, x, room, pt, at), term, wk, gk, hk, {==}, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Sp.Pt.val(pt, a), Some{v}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, +v => Ss.Eval.call(Fl.Val.is_data(v), v, Sp.Pt.fs(pt)), _) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, Sp.Pt.fs(pt))} : Maybe<&2, Ss.Call>}; {==}))

def sim.eval(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.eval{a}, p):
  +s = {Fl.State{Fl.Code.eval{a}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  tail.one(own9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, a, fits, s, v => Fl.Step.eval(Ss.Fix.bs(x), v, Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Ins.eval(Sp.Pt.exp(p, a), Sp.Pt.k(p))), Sn.one.step(Sp.Pt.val(p, a), Ss.Fix.bs(x), s, v => Fl.Step.eval(Ss.Fix.bs(x), v, Sp.Pt.fs(p)), {==}, {==}),
    +v => +i => ev => term => given => step => eval.end(own9, gs, x, fine, n, a, room, p, at, v, i, ev, given, term, SnQ.frame.word(own9, p, x, fine, room, at), step))

def halt.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +s: Fl.State, +ls: List<&2, Nt.Wd>, +h: Ss.Here, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), gs)):
  Sn9Q0.ends.stuck(own9, gs, h, x, Sn.Code.steps(x), 1n, n, s, Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), gs), SsQ.Here.state(own9, h), step, LtQ0.stuck.run(own9, n, ls, h, gs))

def sim.stuck(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room)) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.stuck{}, p):
  halt.end(own9, gs, x, n, Fl.State{Fl.Code.stuck{}, Sp.Pt.e(p), Sp.Pt.fs(p)}, Sp.Pt.ls(p), Sp.Pt.h(p), {==})

def app.goto(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +i0: Nt.Exp, +w0: Nt.Wd, e0: {Nt.State.exp(SsQ.Here.state(own9, h), i0, ls) == Some{w0} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w0) == Some{f1} : Maybe<&2, Nt.Fn>}) ->
  Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.goto{i0, Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs)):
  end.goto(own9, gs, n, x, s, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Sl.Call.words(d0, ea, eb, k), ls, h, Own9.Call.ws(d0, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk), Own9Q.call.exps(own9, d0, h, ls, ea, eb, k, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, g1, g2, gk), i0, w0, e0, fn, step, tail, live,
    Own9Q.call.all(own9, d0, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, h1, h2, hk),
    K.and.i(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(vs1, Re.Place.held{}), SgQ.Frames.good(own9, fs), K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), o2, o1), gf))

def app.imm.of(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +g0: Nt.Fn, we: {Nt.Wd.fun{g0} == Sv.Val.word(Fl.Val.fun{f1, vs1}, i) : Nt.Wd}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g0}}, Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs)):
  app.goto(own9, gs, x, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, Nt.Exp.imm{Nt.Wd.fun{g0}}, Nt.Wd.fun{g0}, SeQ.exp.imm(own9, h, Nt.Wd.fun{g0}, ls), Own9.fun.named(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), i, g0, we))

def app.imm(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +g0: Nt.Fn, +eq: {ea == Nt.Exp.imm{Nt.Wd.fun{g0}} : Nt.Exp}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  %Equal.sym(Nt.Exp, ea, Nt.Exp.imm{Nt.Wd.fun{g0}}, eq) : Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, _, eb, k), ls, SsQ.Here.state(own9, h), gs))
  app.imm.of(own9, gs, x, n, f1, vs1, d0, fs, s, Nt.Exp.imm{Nt.Wd.fun{g0}}, eb, k, ls, h, live, i, j, u, (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1), h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, g0, Own9Q.imm.word(own9, h, ls, Nt.Wd.fun{g0}, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1)))

def app.fun(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, view: Vc.App.view(ea, d0, eb, k)) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  match view:
    case Inl{Tuple{+g0, eq}}:
      app.imm(own9, gs, x, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, g0, eq)
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, _, ls, SsQ.Here.state(own9, h), gs))
      St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Vc.App.any(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, True{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), g1, Sv.test.fun(Fl.Val.fun{f1, vs1}, i, Nt.Wd.none{}, {==})),
        app.goto(own9, gs, x, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, Sl.Exp.code(ea), Own9.Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1), Own9Q.fun.code(own9, Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, ea, ls, i, g1, h1), Own9.fun.fn(Fl.Val.length(vs1), f1)))

def app.not(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +v: Fl.Val, +d0: Bool, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +i: Sv.Ad, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +term: Ss.T(Fl.Val.is_term(v)), +no: {Sv.Is.fun(v) == False{} : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}, view: Vc.App.view(ea, d0, eb, k)) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  match view:
    case Inl{Tuple{+g0, +eq}}:
      K.ff(Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)), (%no : {_ == True{} : Bool}; K.some.inj(Bool, Sv.Is.fun(v), True{}, (%Sv.test.fun(v, i, Nt.Wd.none{}, term) : {_ == Some{True{}} : Maybe<&2, Bool>};
        %Own9Q.imm.word(own9, h, ls, Nt.Wd.fun{g0}, Sv.Val.word(v, i), (%eq : {Nt.State.exp(SsQ.Here.state(own9, h), _, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}; g1)) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))))
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, _, ls, SsQ.Here.state(own9, h), gs))
      St9Q0.ends.same(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Vc.App.any(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs), Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), gs), LtQ0.run.one(own9, n, False{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, gs, Sv.Val.word(v, i), g1, (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(v, i, Nt.Wd.none{}, term))),
        halt.end(own9, gs, x, n, s, ls, h, step))

def app.go(+own9: Ow.Own, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(SsQ.Here.state(own9, h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(SgQ.Frames.good(own9, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(SsQ.Here.state(own9, h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Ss.App.call(d0, v, u, fs) : Maybe<&2, Ss.Call>}) -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)):
  Fv.val.at.f(9n, Gc.And(Bool, Fl.Step), v, w => (Sv.Is.fun(w), Fl.Step.app(Ss.Fix.bs(x), d0, w, u, fs)), _ => (False{}, Fl.Step.stuck{}),
    w => p => @+g0: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, h, Re.Tree.of(w), Sv.Val.word(w, i)) -> @+o0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+t0: Ss.T(Fl.Val.is_term(w)) -> {Fl.State.step(Ss.Fix.bs(x), s) == Own9.app.snd(p) : Fl.Step} -> {Ss.Tail.call(s) == Ss.App.call(d0, w, u, fs) : Maybe<&2, Ss.Call>} -> {Sv.Is.fun(w) == Own9.app.fst(p) : Bool} -> Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Lg.run(n, Sl.Ins.app(d0, ea, eb, k), ls, SsQ.Here.state(own9, h), gs)),
    +w => +g0 => +h0 => +o0 => +t0 => st0 => _ => no0 => app.not(own9, gs, x, n, w, d0, s, ea, eb, k, ls, h, i, g0, t0, no0, st0, Vc.app.view(ea, d0, eb, k)), {==},
    +f1 => +vs1 => +g0 => +h0 => +o0 => _ => st0 => tl0 => _ => app.fun(own9, gs, x, fine, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g0, h0, o0, g2, h2, o2, gf, wk, gk, hk, st0, tl0, Vc.app.view(ea, d0, eb, k)))(g1, h1, o1, term, step, tail, {==})

def app.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +v: Fl.Val, +u: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, ev: {Sp.Pt.val(pt, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Sp.Pt.val(pt, b) == Some{u} : Maybe<&2, Fl.Val>}, p1: StQ.Given(own9, pt, a, v, i), p2: StQ.Given(own9, pt, b, u, j), term: Ss.T(Fl.Val.is_term(v)), kw: Own9Q.Frame.held(own9, pt),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.app{d0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, Sp.Pt.fs(pt)) : Fl.Step}) -> Ss9Q0.Ends(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.app{d0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.app(d0, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.k(pt)))):
  match p1 p2 kw:
    case Tuple{o1, Tuple{g1, h1}} Tuple{o2, Tuple{g2, h2}} Tuple{+wk, Tuple{gk, hk}}:
      app.go(own9, gs, v, x, fine, n, d0, Sp.Pt.fs(pt), Fl.State{Fl.Code.app{d0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.k(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ.at.tight(own9, x, room, pt, at), i, j, u, g1, h1, o1, g2, h2, o2, SaQ.at.top(own9, x, room, pt, at), wk, gk, hk, term, step, Own9.app.tail(d0, a, b, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, u, ev, eu))

def sim.app(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.app{d0, a, b}, p):
  +s = {Fl.State{Fl.Code.app{d0, a, b}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  tail.two(own9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.app(Ss.Fix.bs(x), d0, v, w, Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Ins.app(d0, Sp.Pt.exp(p, a), Sp.Pt.exp(p, b), Sp.Pt.k(p))),
    Sw.two.step(Sp.Pt.val(p, a), Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.app(Ss.Fix.bs(x), d0, v, w, Sp.Pt.fs(p)), {==}, {==}),
    +v => +u => +i => +j => ev => eu => term => p1 => p2 => step => app.end(own9, gs, x, fine, n, d0, a, b, room, p, at, v, u, i, j, ev, eu, p1, p2, term, SnQ.frame.word(own9, p, x, fine, room, at), step))

def apply.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +t0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +v: Fl.Val, +u: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, ev: {Sp.Pt.val(pt, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Sp.Pt.val(pt, b) == Some{u} : Maybe<&2, Fl.Val>}, p1: StQ.Given(own9, pt, a, v, i), p2: StQ.Given(own9, pt, b, u, j), term: Ss.T(Fl.Val.is_term(v)), kw: Own9Q.Frame.held(own9, pt),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.apply{t0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.apply(Ss.Fix.bs(x), t0, v, u, Sp.Pt.fs(pt)) : Fl.Step}) -> Ss9Q0.Ends(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.apply{t0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t0)}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.k(pt)]})):
  match p1 p2 kw:
    case Tuple{o1, Tuple{g1, h1}} Tuple{o2, Tuple{g2, h2}} Tuple{+wk, Tuple{gk, hk}}:
      end.jump(own9, gs, n, x, Fl.State{Fl.Code.apply{t0, a, b}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Ss.Call.apply{t0, v, u, Sp.Pt.fs(pt)}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.k(pt)], Sp.Pt.ls(pt), Sp.Pt.h(pt), [Sv.Val.word(v, i), Sv.Val.word(u, j), wk],
        ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b), Sp.Pt.k(pt)], Sp.Pt.ls(pt), Sv.Val.word(v, i), [Sv.Val.word(u, j), wk], g1, ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), [Sp.Pt.k(pt)], Sp.Pt.ls(pt), Sv.Val.word(u, j), [wk], g2, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.k(pt), Sp.Pt.ls(pt), wk, gk))), {==}, step, Own9.apply.tail(t0, a, b, Sp.Pt.e(pt), Sp.Pt.fs(pt), v, u, ev, eu),
        SaQ.at.tight(own9, x, room, pt, at), SaQ.all.con(own9, Sp.Pt.h(pt), Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(u), Re.Frames.tree(Sp.Pt.fs(pt))), Sv.Val.word(v, i), [Sv.Val.word(u, j), wk], h1, SoQ.all.two(own9, Sp.Pt.h(pt), Re.Tree.of(u), Re.Frames.tree(Sp.Pt.fs(pt)), Sv.Val.word(u, j), wk, h2, hk)),
        K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), SgQ.Frames.good(own9, Sp.Pt.fs(pt)), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}),
          K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, o1), o2), SaQ.at.top(own9, x, room, pt, at)))

def sim.apply(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +t0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.apply{t0, a, b}, p):
  +s = {Fl.State{Fl.Code.apply{t0, a, b}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  tail.two(own9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.apply(Ss.Fix.bs(x), t0, v, w, Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t0)}, [Sp.Pt.exp(p, a), Sp.Pt.exp(p, b), Sp.Pt.k(p)]}),
    Sw.two.step(Sp.Pt.val(p, a), Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.apply(Ss.Fix.bs(x), t0, v, w, Sp.Pt.fs(p)), {==}, {==}),
    +v => +u => +i => +j => ev => eu => term => p1 => p2 => step => apply.end(own9, gs, x, n, t0, a, b, room, p, at, v, u, i, j, ev, eu, p1, p2, term, SnQ.frame.word(own9, p, x, fine, room, at), step))

def jump.end(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +room: Nat, +pt: Sp.Pt, +at: SpQ.At(own9, x, pt, room), +vs: Fl.Val, ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, w1: SaQ.Atoms.word(own9, pt, as, vs), kw: Own9Q.Frame.held(own9, pt),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.jump{f, as}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}) == Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, Sp.Pt.fs(pt)) : Fl.Step}) -> Ss9Q0.Ends(own9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.jump{f, Sl.Atom.exps.then(Sp.Pt.env(pt), as, [Sp.Pt.k(pt)])})):
  match w1 kw:
    case Tuple{+good, Tuple{+ws, Tuple{g, all}}} Tuple{+wk, Tuple{gk, hk}}:
      end.jump(own9, gs, n, x, Fl.State{Fl.Code.jump{f, as}, Sp.Pt.e(pt), Sp.Pt.fs(pt)}, Ss.Call.block{f, Fl.Way.run{}, vs, Sp.Pt.fs(pt)}, Sl.Atom.exps.then(Sp.Pt.env(pt), as, [Sp.Pt.k(pt)]), Sp.Pt.ls(pt), Sp.Pt.h(pt), List.append(&2, Nt.Wd, ws, [wk]), Own9Q.exps.then(own9, Sp.Pt.exps(pt, as), Sp.Pt.h(pt), Sp.Pt.ls(pt), ws, g, Sp.Pt.k(pt), wk, gk), {==}, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(Sp.Pt.e(pt), as), Some{vs}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, Sp.Pt.fs(pt)}, _) == Some{Ss.Call.block{f, Fl.Way.run{}, vs, Sp.Pt.fs(pt)}} : Maybe<&2, Ss.Call>}; {==}),
        SaQ.at.tight(own9, x, room, pt, at), Own9Q.all.then(own9, Sp.Pt.h(pt), vs, ws, good, all, Re.Frames.tree(Sp.Pt.fs(pt)), wk, hk), K.and.i(Re.Val.is_good(vs, Re.Place.held{}), SgQ.Frames.good(own9, Sp.Pt.fs(pt)), good, SaQ.at.top(own9, x, room, pt, at)))

def tail.op(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r)) -> Ss9Q0.Ends(own9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0.ends.wrong(own9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{_, es}}}}:
      go(v, ev, es)

def sim.jump(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +room: Nat, +p: Sp.Pt, +at: SpQ.At(own9, x, p, room), +fits: Ss.T(Fl.Atoms.fit(as))) -> Sn9Q0.Sim(own9, gs, x, n, Fl.Code.jump{f, as}, p):
  +s = {Fl.State{Fl.Code.jump{f, as}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  tail.op(own9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, s, Fl.Atom.vals(Sp.Pt.e(p), as), True{}, vs => Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.jump{f, Sl.Atom.exps.then(Sp.Pt.env(p), as, [Sp.Pt.k(p)])}),
    So.has.step(Fl.Atom.vals(Sp.Pt.e(p), as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, Sp.Pt.fs(p)), {==}, {==}),
    +vs => +ev => step => jump.end(own9, gs, x, n, f, as, room, p, at, vs, ev, SaQ.atoms.word(own9, as, p, x, fine, room, at, fits, vs, ev), SnQ.frame.word(own9, p, x, fine, room, at), step))
