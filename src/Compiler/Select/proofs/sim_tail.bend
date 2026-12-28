# selection: the last code of a block
# ===================================
#
# It calls the function that goes on: that of the frame below, of a function, of a thunk,
# of a block, or one of the runtime.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./valid_code.bend as Vc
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
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So

# A call
# ------

# s calls c by a word
def end.goto(n: Nat, +x: Ss.Fix, +s: Fl.State, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +i: Nt.Exp, +w: Nt.Wd, exp: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>}, live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.goto{i, es}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{s}, Nt.Ins.run(0n, Nt.Ins.goto{i, es}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+p):
      Inr{Inr{Inr{Inr{(0n, (s, (c, (p, ({==}, (step, (tail, ((K.le.lt(p, 1n+p, K.le.refl(p)), K.le.refl(1n+p)), (Ss.Go.goto{w}, (ws, (h, (Sr.run.goto(p, i, es, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, w, exps, exp), ((fn, {==}), (live, (all, good)))))))))))))))}}}}

# s calls c by the name of the function
def end.jump(n: Nat, +x: Ss.Fix, +s: Fl.State, +c: Ss.Call, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(c)}, c)), step: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{c} : Maybe<&2, Ss.Call>}, live: Ss.Here.tight(x, h), all: Ss.Here.all(h, Ss.Call.trees(c), ws), good: Ss.T(Ss.Call.is_good(c))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Sn.ends.more(x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{s}, Nt.Ins.run(0n, Nt.Ins.jump{Ss.Call.fn(c), es}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+p):
      Inr{Inr{Inr{Inr{(0n, (s, (c, (p, ({==}, (step, (tail, ((K.le.lt(p, 1n+p, K.le.refl(p)), K.le.refl(1n+p)), (Ss.Go.jump{Ss.Call.fn(c)}, (ws, (h, (Sr.run.jump(p, Ss.Call.fn(c), es, ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, exps), (({==}, suits), (live, (all, good)))))))))))))))}}}}

# The frame below
# ---------------

# the first word of the frames fs
def Frames.head(fs: List<&2, Fl.Frame>) -> Nt.Wd:
  match fs:
    case Nil{}:
      Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}
    case Con{Fl.Frame{f, +vs}, _}:
      Nt.Wd.hdr{2n+Fl.Val.length(vs), f}

def head.of(+h: Ss.Here, +l: Maybe<&2, Nt.Wd>, +u: Nt.Wd, r: Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Gc.Tree.leaf{u}, v)))) -> {l == Some{u} : Maybe<&2, Nt.Wd>}:
  match r:
    case Tuple{+v, Tuple{e, holds}}:
      %Sv.leaf.word(h, u, v, holds) : {l == Some{_} : Maybe<&2, Nt.Wd>}
      e

def frames.head(fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Re.Frames.tree(fs), w)) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls) == Some{Frames.head(fs)} : Maybe<&2, Nt.Wd>}:
  match fs:
    case Nil{}:
      head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, Sh.load(x, fine, h, Sh.tight.live(x, h, live), Nt.Cell.frame{}, {==}, False{}, Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, {==}, {==}, k, ls, g))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, Sh.load(x, fine, h, Sh.tight.live(x, h, live), Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, {==}, {==}, k, ls, g))

# the last value of a run is one of a term
def Give.term(v: Fl.Val, fs: List<&2, Fl.Frame>) -> Bool:
  match fs:
    case Nil{}:
      Fl.Val.is_term(v)
    case Con{_, _}:
      True{}

# the value v goes to the frames fs
def give.end(fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), term: Ss.T(Give.term(v, fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk),
  step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Give.call(v, fs)} : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match fs:
    case Nil{}:
      end.goto(n, x, s, Ss.Call.done{v}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Frames.head(Nil{}),
        frames.head(Nil{}, x, fine, h, live, k, ls, wk, gk, hk), {==}, step, tail, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(Nil{}), Sv.Val.word(v, i), wk, holds, hk), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      end.goto(n, x, s, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Nt.Exp.load{k, 0n}, Frames.head(Con{Fl.Frame{f, vs}, rest}),
        frames.head(Con{Fl.Frame{f, vs}, rest}, x, fine, h, live, k, ls, wk, gk, hk), {==}, step, tail, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}), Sv.Val.word(v, i), wk, holds, hk),
        K.and.i(Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), K.and.i(Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(vs, Re.Place.held{}), good, K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), gf)),
          K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(rest), gf)))

# The values of the last code
# ---------------------------
#
# As with.one, with.any and with.two, but the run stays at the state s, which makes the call.

def tail.one(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.One(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Val.is_term(v)) -> St.Given(p, b, v, a) -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{term, es}}}}:
      St.given.use(p, b, v, Ss.Ends(x, y, k, n, Fl.Step.next{s}, r), St.given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, term, g, es))

def tail.any(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +b: Fl.Atom, fits: Ss.T(Fl.Atom.fits(b)), +s: Fl.State, -f: Fl.Val -> Fl.Step, -r: Nt.Res,
  o: Sn.Any(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), b), f),
  go: @+v: Fl.Val -> @+a: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{v} : Maybe<&2, Fl.Val>} -> St.Given(p, b, v, a) -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, es}}}:
      St.given.use(p, b, v, Ss.Ends(x, y, k, n, Fl.Step.next{s}, r), St.given.word(p, b, v, Sn.atom.word(b, p, x, fine, room, at, fits, v, ev)), +a => g => go(v, a, ev, g, es))

def tail.two(+x: Ss.Fix, +fine: Ss.Fix.fine(x), -y: Nat, -k: Nat, -n: Nat, +p: Sp.Pt, -room: Nat, +at: Sp.At(x, p, room), +a: Fl.Atom, +b: Fl.Atom, fa: Ss.T(Fl.Atom.fits(a)), fb: Ss.T(Fl.Atom.fits(b)), +s: Fl.State,
  -q: Fl.Val -> Fl.Val -> Bool, -f: Fl.Val -> Fl.Val -> Fl.Step, -r: Nt.Res, o: Sw.Two(Ss.Fix.bs(x), s, Fl.Atom.val(Sp.Pt.e(p), a), Fl.Atom.val(Sp.Pt.e(p), b), q, f),
  go: @+v: Fl.Val -> @+w: Fl.Val -> @+i: Sv.Ad -> @+j: Sv.Ad -> {Fl.Atom.val(Sp.Pt.e(p), a) == Some{v} : Maybe<&2, Fl.Val>} -> {Fl.Atom.val(Sp.Pt.e(p), b) == Some{w} : Maybe<&2, Fl.Val>} -> Ss.T(q(v, w)) -> St.Given(p, a, v, i) -> St.Given(p, b, w, j) ->
    {Fl.State.step(Ss.Fix.bs(x), s) == f(v, w) : Fl.Step} -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+w, Tuple{+ev, Tuple{+ew, Tuple{t, es}}}}}}:
      St.given.use(p, a, v, Ss.Ends(x, y, k, n, Fl.Step.next{s}, r), St.given.word(p, a, v, Sn.atom.word(a, p, x, fine, room, at, fa, v, ev)), +i => g1 =>
        St.given.use(p, b, w, Ss.Ends(x, y, k, n, Fl.Step.next{s}, r), St.given.word(p, b, w, Sn.atom.word(b, p, x, fine, room, at, fb, w, ew)), +j => g2 => go(v, w, i, j, ev, ew, t, g1, g2, es)))

# Return
# ------

def ret.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +i: Sv.Ad, +ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, v, i), term: Ss.T(Give.term(v, fs)), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.ret{a}, e, fs}) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, fs}}, Nt.Ins.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given kw:
    case Tuple{good, Tuple{g, holds}} Tuple{+wk, Tuple{gk, hk}}:
      give.end(fs, x, fine, n, Fl.State{Fl.Code.ret{a}, e, fs}, v, Sl.Atom.exp(env, a), k, ls, h, Sa.at.tight(x, room, env, k, m, ls, h, e, fs, at), i, g, holds, good, Sa.at.top(x, room, env, k, m, ls, h, e, fs, at), term, wk, gk, hk, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, v => Ss.Give.call(v, fs), _) == Some{Ss.Give.call(v, fs)} : Maybe<&2, Ss.Call>}; {==}))

def ret.go(fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, fs}}, Nt.Ins.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match fs:
    case Nil{}:
      +s = {Fl.State{Fl.Code.ret{a}, e, Nil{}} : Fl.State}
      tail.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, Nil{}}, room, at, a, fits, s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Nil{}), Nt.Ins.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sn.one.step(Fl.Atom.val(e, a), Ss.Fix.bs(x), s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Nil{}), {==}, {==}),
        +v => +i => ev => term => given => step => ret.end(x, fine, n, a, room, env, k, m, ls, h, e, Nil{}, at, v, i, ev, given, term, Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, Nil{}}, x, fine, room, at), step))
    case Con{+f0, +fs0}:
      +s = {Fl.State{Fl.Code.ret{a}, e, Con{f0, fs0}} : Fl.State}
      tail.any(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, Con{f0, fs0}}, room, at, a, fits, s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Con{f0, fs0}), Nt.Ins.run(n, Sl.Ins.give(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sn.any.step(Fl.Atom.val(e, a), Ss.Fix.bs(x), s, v => Fl.Step.ret(Ss.Fix.bs(x), v, Con{f0, fs0}), {==}, {==}),
        +v => +i => ev => given => step => ret.end(x, fine, n, a, room, env, k, m, ls, h, e, Con{f0, fs0}, at, v, i, ev, given, {==}, Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, Con{f0, fs0}}, x, fine, room, at), step))

def sim.ret(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Sn.Sim(x, n, Fl.Code.ret{a}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      ret.go(fs, x, fine, n, a, room, env, k, m, ls, h, e, at, fits)

# Functions and thunks
# --------------------

def Exp.pick(c: Bool, x1: Nt.Exp, x2: Nt.Exp) -> Nt.Exp:
  match c:
    case True{}:
      x1
    case False{}:
      x2

def if.pick(c: Bool, h: Ss.Here, +o: Nt.Test, +e1: Nt.Exp, +x1: Nt.Exp, +x2: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.test(Ss.Here.state(h), o, e1, Sl.Exp.any(), ls) == Some{c} : Maybe<&2, Bool>}, g: {Nt.State.exp(Ss.Here.state(h), Exp.pick(c, x1, x2), ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.if{o, e1, Sl.Exp.any(), x1, x2}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match c h:
    case True{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, Sl.Exp.any(), ls), Some{True{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), x1, ls), Nt.State.exp(Hp.State.of(m, r0, g0), x2, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g
    case False{} Ss.Here{+m, +r0, +g0, +new, +old}:
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(Hp.State.of(m, r0, g0), o, e1, Sl.Exp.any(), ls), Some{False{}}, t) : {Nt.Exp.if.run(_, Nt.State.exp(Hp.State.of(m, r0, g0), x1, ls), Nt.State.exp(Hp.State.of(m, r0, g0), x2, ls)) == Some{w} : Maybe<&2, Nt.Wd>}
      g

# the word that names the code f, for n values
def Held.head(n: Nat, w: Nt.Wd, f: Nt.Fn) -> Nt.Wd:
  match n:
    case 0n:
      w
    case 1n+p:
      Nt.Wd.hdr{2n+p, f}

def fun.fn(n: Nat, +f: Nt.Fn) -> {Nt.Wd.fn(Held.head(n, Nt.Wd.fun{f}, f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def fun.code(l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: Ss.Here.holds(h, Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i))) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.code(ea), ls) == Some{Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      if.pick(False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.fun{f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.fun{f}, False{}, g, {==}), g)
    case 1n+(+p):
      if.pick(True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, Sh.load(x, fine, h, Sh.tight.live(x, h, live), Nt.Cell.fun{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def exp.fn(n: Nat, +f: Nt.Fn) -> {Nt.Wd.fn(Held.head(n, Nt.Wd.exp{f}, f)) == Some{f} : Maybe<&2, Nt.Fn>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def exp.code(l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: Ss.Here.holds(h, Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i))) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.code(ea), ls) == Some{Held.head(l, Nt.Wd.exp{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      if.pick(False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.exp{f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.exp{f}, False{}, g, {==}), g)
    case 1n+(+p):
      if.pick(True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        head.of(h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, Sh.load(x, fine, h, Sh.tight.live(x, h, live), Nt.Cell.exp{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

# Evaluate
# --------

def give.term(v: Fl.Val, fs: List<&2, Fl.Frame>, term: Ss.T(Fl.Val.is_term(v))) -> Ss.T(Give.term(v, fs)):
  match fs:
    case Nil{}:
      term
    case Con{_, _}:
      {==}

def eval.exp(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.exp{f, vs}, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +good: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), Fl.Val.exp{f, vs}, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(False{}, Fl.Val.exp{f, vs}, fs)} : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  +w = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, Ss.Fix.fs(x), w, g, Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term)),
    end.goto(n, x, s, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, [ea, k], ls, h, [w, wk], Sc.exps.con(h, ea, [k], ls, w, [wk], g, Sc.exps.one(h, k, ls, wk, gk)), Sl.Exp.code(ea), Held.head(Fl.Val.length(vs), Nt.Wd.exp{f}, f),
      exp.code(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}), x, fine, h, live, ea, ls, i, g, holds), exp.fn(Fl.Val.length(vs), f), step, tail, live, So.all.two(h, Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs), w, wk, holds, hk),
      K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, gf)))

def eval.other(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), no: {Sv.Is.exp(v) == False{} : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.eval{v, fs}} : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.exp{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, i), g, (%no : {Nt.Test.run(Nt.Test.exp{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    end.jump(n, x, s, Ss.Call.eval{v, fs}, [ea, k], ls, h, [Sv.Val.word(v, i), wk], Sc.exps.con(h, ea, [k], ls, Sv.Val.word(v, i), [wk], g, Sc.exps.one(h, k, ls, wk, gk)), {==}, step, tail, live, So.all.two(h, Re.Tree.of(v), Re.Frames.tree(fs), Sv.Val.word(v, i), wk, holds, hk),
      K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, good), gf)))

def eval.not(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(False{}, v, fs)} : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      eval.other(x, fine, n, fs, s, Fl.Val.lab{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.rfl{}:
      eval.other(x, fine, n, fs, s, Fl.Val.rfl{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.opq{}:
      eval.other(x, fine, n, fs, s, Fl.Val.opq{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.tup{+q1, +a1, +b1}:
      eval.other(x, fine, n, fs, s, Fl.Val.tup{q1, a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.ctor{+k1, +vs1}:
      eval.other(x, fine, n, fs, s, Fl.Val.ctor{k1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.nat{+n1}:
      eval.other(x, fine, n, fs, s, Fl.Val.nat{n1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.u32{+u1}:
      eval.other(x, fine, n, fs, s, Fl.Val.u32{u1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.word{+n1, +w1}:
      eval.other(x, fine, n, fs, s, Fl.Val.word{n1, w1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.odd{+k1}:
      eval.other(x, fine, n, fs, s, Fl.Val.odd{k1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.fun{+f1, +vs1}:
      eval.other(x, fine, n, fs, s, Fl.Val.fun{f1, vs1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.exp{+f1, +vs1}:
      eval.exp(x, fine, n, f1, vs1, fs, s, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, step, tail)
    case Fl.Val.nil{}:
      eval.other(x, fine, n, fs, s, Fl.Val.nil{}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)
    case Fl.Val.con{+a1, +b1}:
      eval.other(x, fine, n, fs, s, Fl.Val.con{a1, b1}, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, {==}, step, tail)

def eval.go(b: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +s: Fl.State, +v: Fl.Val, +ea: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +term: Ss.T(Fl.Val.is_term(v)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +eb: {Fl.Val.is_data(v) == b : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, fs)} : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.give(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        give.end(fs, x, fine, n, s, v, ea, k, ls, h, live, i, g, holds, good, gf, give.term(v, fs, term), wk, gk, hk, (%eb : {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.eval.if(_, Ss.Fix.bs(x), v, fs) : Fl.Step}; step),
          (%eb : {Ss.Tail.call(s) == Some{Ss.Eval.call(_, v, fs)} : Maybe<&2, Ss.Call>}; tail)))
    case False{}:
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.eval(ea, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.data{}, ea, Sl.Ins.give(ea, k), Nt.Ins.if{Nt.Test.exp{}, ea, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(ea), [ea, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [ea, k]}}, ls, h, Ss.Fix.fs(x), Sv.Val.word(v, i), g, (%eb : {Nt.Test.run(Nt.Test.data{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, good))),
        eval.not(v, x, fine, n, fs, s, ea, k, ls, h, live, i, g, holds, good, gf, term, wk, gk, hk, step, (%eb : {Ss.Tail.call(s) == Some{Ss.Eval.call(_, v, fs)} : Maybe<&2, Ss.Call>}; tail)))

def eval.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +i: Sv.Ad, +ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, given: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, v, i), +term: Ss.T(Fl.Val.is_term(v)), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h), step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.eval{a}, e, fs}) == Fl.Step.eval(Ss.Fix.bs(x), v, fs) : Fl.Step}) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.eval{a}, e, fs}}, Nt.Ins.run(n, Sl.Ins.eval(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match given kw:
    case Tuple{good, Tuple{g, holds}} Tuple{+wk, Tuple{gk, hk}}:
      eval.go(Fl.Val.is_data(v), x, fine, n, fs, Fl.State{Fl.Code.eval{a}, e, fs}, v, Sl.Atom.exp(env, a), k, ls, h, Sa.at.tight(x, room, env, k, m, ls, h, e, fs, at), i, g, holds, good, Sa.at.top(x, room, env, k, m, ls, h, e, fs, at), term, wk, gk, hk, {==}, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, +v => Ss.Eval.call(Fl.Val.is_data(v), v, fs), _) == Some{Ss.Eval.call(Fl.Val.is_data(v), v, fs)} : Maybe<&2, Ss.Call>}; {==}))

def sim.eval(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +a: Fl.Atom, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(a))) -> Sn.Sim(x, n, Fl.Code.eval{a}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.eval{a}, e, fs} : Fl.State}
      tail.one(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, a, fits, s, v => Fl.Step.eval(Ss.Fix.bs(x), v, fs), Nt.Ins.run(n, Sl.Ins.eval(Sl.Atom.exp(env, a), k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Sn.one.step(Fl.Atom.val(e, a), Ss.Fix.bs(x), s, v => Fl.Step.eval(Ss.Fix.bs(x), v, fs), {==}, {==}),
        +v => +i => ev => term => given => step => eval.end(x, fine, n, a, room, env, k, m, ls, h, e, fs, at, v, i, ev, given, term, Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at), step))

# A run that stops
# ----------------

def halt.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +s: Fl.State, +ls: List<&2, Nt.Wd>, +h: Ss.Here, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  Sn.ends.stuck(x, Sn.Code.steps(x), 1n, n, s, Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Ss.Here.state(h), step, St.stuck.run(n, ls, h, Ss.Fix.fs(x)))

def sim.stuck(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room)) -> Sn.Sim(x, n, Fl.Code.stuck{}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      halt.end(x, fine, n, Fl.State{Fl.Code.stuck{}, e, fs}, ls, h, {==})

# Call a function
# ---------------

def Call.ws(d0: Bool, wf: Nt.Wd, wx: Nt.Wd, wk: Nt.Wd) -> List<&2, Nt.Wd>:
  match d0:
    case False{}:
      [wf, wx, wk]
    case True{}:
      [wf, wx, wk, Nt.Wd.nil{}]

def call.exps(d0: Bool, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +ef: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +wf: Nt.Wd, +wx: Nt.Wd, +wk: Nt.Wd, g1: {Nt.State.exp(Ss.Here.state(h), ef, ls) == Some{wf} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{wx} : Maybe<&2, Nt.Wd>},
  g3: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), Sl.Call.words(d0, ef, eb, k), ls) == Some{Call.ws(d0, wf, wx, wk)} : Maybe<&2, List<&2, Nt.Wd>>}:
  match d0:
    case False{}:
      Sc.exps.con(h, ef, [eb, k], ls, wf, [wx, wk], g1, Sc.exps.con(h, eb, [k], ls, wx, [wk], g2, Sc.exps.one(h, k, ls, wk, g3)))
    case True{}:
      Sc.exps.con(h, ef, [eb, k, Nt.Exp.imm{Nt.Wd.nil{}}], ls, wf, [wx, wk, Nt.Wd.nil{}], g1, Sc.exps.con(h, eb, [k, Nt.Exp.imm{Nt.Wd.nil{}}], ls, wx, [wk, Nt.Wd.nil{}], g2,
        Sc.exps.con(h, k, [Nt.Exp.imm{Nt.Wd.nil{}}], ls, wk, [Nt.Wd.nil{}], g3, Sc.exps.one(h, Nt.Exp.imm{Nt.Wd.nil{}}, ls, Nt.Wd.nil{}, Se.exp.imm(h, Nt.Wd.nil{}, ls)))))

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def call.all(d0: Bool, +h: Ss.Here, +zf: Gc.Tree, +zx: Gc.Tree, +zk: Gc.Tree, +wf: Nt.Wd, +wx: Nt.Wd, +wk: Nt.Wd, a: Ss.Here.holds(h, zf, wf), b: Ss.Here.holds(h, zx, wx), c: Ss.Here.holds(h, zk, wk)) ->
  Ss.Here.all(h, Gc.Tree.con{zf, Gc.Tree.con{zx, Re.Flag.trees(d0, zk)}}, Call.ws(d0, wf, wx, wk)):
  match d0:
    case False{}:
      Sa.all.con(h, zf, Gc.Tree.con{zx, Gc.Tree.con{zk, Gc.Tree.nil{}}}, wf, [wx, wk], a, Sa.all.con(h, zx, Gc.Tree.con{zk, Gc.Tree.nil{}}, wx, [wk], b, Sa.all.con(h, zk, Gc.Tree.nil{}, wk, Nil{}, c, all.nil(h))))
    case True{}:
      Sa.all.con(h, zf, Gc.Tree.con{zx, Re.Pair.trees(zk, Gc.Tree.leaf{Nt.Wd.nil{}})}, wf, [wx, wk, Nt.Wd.nil{}], a, Sa.all.con(h, zx, Re.Pair.trees(zk, Gc.Tree.leaf{Nt.Wd.nil{}}), wx, [wk, Nt.Wd.nil{}], b,
        So.all.two(h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, wk, Nt.Wd.nil{}, c, Sp.leaf.here(h, Nt.Wd.nil{}, {==}))))

# the word f0 names the code f1
def app.goto(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +i0: Nt.Exp, +w0: Nt.Wd, e0: {Nt.State.exp(Ss.Here.state(h), i0, ls) == Some{w0} : Maybe<&2, Nt.Wd>}, fn: {Nt.Wd.fn(w0) == Some{f1} : Maybe<&2, Nt.Fn>}) ->
  Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.goto{i0, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  end.goto(n, x, s, Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}, Sl.Call.words(d0, ea, eb, k), ls, h, Call.ws(d0, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk), call.exps(d0, h, ls, ea, eb, k, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, g1, g2, gk), i0, w0, e0, fn, step, tail, live,
    call.all(d0, h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), Sv.Val.word(u, j), wk, h1, h2, hk),
    K.and.i(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(vs1, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), o2, o1), gf))

# a function in a word with no cell
def fun.named(l: Nat, +f1: Nt.Fn, +xs: Gc.Tree, +i: Sv.Ad, +g0: Nt.Fn, e: {Nt.Wd.fun{g0} == Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, xs), i) : Nt.Wd}) -> {Nt.Wd.fn(Nt.Wd.fun{g0}) == Some{f1} : Maybe<&2, Nt.Fn>}:
  match l:
    case 0n:
      Equal.cong(Nt.Wd, Maybe<&2, Nt.Fn>, w => Nt.Wd.fn(w), Nt.Wd.fun{g0}, Nt.Wd.fun{f1}, e)
    case 1n+_:
      K.none.some(Nt.Fn, {Nt.Wd.fn(Nt.Wd.fun{g0}) == Some{f1} : Maybe<&2, Nt.Fn>}, g0, Equal.sym(Maybe<&2, Nt.Fn>, Some{g0}, None{}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Fn>, w => Nt.Wd.fn(w), Nt.Wd.fun{g0}, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, e)))

def imm.word(h: Ss.Here, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +y: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.imm{w}, ls) == Some{y} : Maybe<&2, Nt.Wd>}) -> {w == y : Nt.Wd}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      K.some.inj(Nt.Wd, w, y, g)

def app.imm.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +g0: Nt.Fn, we: {Nt.Wd.fun{g0} == Sv.Val.word(Fl.Val.fun{f1, vs1}, i) : Nt.Wd}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g0}}, Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  app.goto(x, fine, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, Nt.Exp.imm{Nt.Wd.fun{g0}}, Nt.Wd.fun{g0}, Se.exp.imm(h, Nt.Wd.fun{g0}, ls), fun.named(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), i, g0, we))

def app.imm(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, +g0: Nt.Fn, +eq: {ea == Nt.Exp.imm{Nt.Wd.fun{g0}} : Nt.Exp}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  %Equal.sym(Nt.Exp, ea, Nt.Exp.imm{Nt.Wd.fun{g0}}, eq) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, _, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)))
  app.imm.of(x, fine, n, f1, vs1, d0, fs, s, Nt.Exp.imm{Nt.Wd.fun{g0}}, eb, k, ls, h, live, i, j, u, (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1), h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, g0, imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(Fl.Val.fun{f1, vs1}, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}; g1)))

def app.fun(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f1: Nt.Fn, +vs1: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(Fl.Val.fun{f1, vs1}, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, i)), +o1: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, Fl.Val.fun{f1, vs1}, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Some{Ss.Call.block{f1, Fl.Way.fun{d0}, Fl.Val.con{u, vs1}, fs}} : Maybe<&2, Ss.Call>}, view: Vc.App.view(ea, d0, eb, k)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match view:
    case Inl{Tuple{+g0, eq}}:
      app.imm(x, fine, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, g0, eq)
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, _, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(Fl.Val.fun{f1, vs1}, i), g1, Sv.test.fun(Fl.Val.fun{f1, vs1}, i, Nt.Wd.none{}, {==})),
        app.goto(x, fine, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, Sl.Exp.code(ea), Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1), fun.code(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, ea, ls, i, g1, h1), fun.fn(Fl.Val.length(vs1), f1)))

# any other value is no function
def app.not(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +no: {Sv.Is.fun(v) == False{} : Bool}, step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}, view: Vc.App.view(ea, d0, eb, k)) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match view:
    case Inl{Tuple{+g0, +eq}}:
      K.ff(Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))), (%no : {_ == True{} : Bool}; K.some.inj(Bool, Sv.Is.fun(v), True{}, (%Sv.test.fun(v, i, Nt.Wd.none{}, term) : {_ == Some{True{}} : Maybe<&2, Bool>};
        %imm.word(h, ls, Nt.Wd.fun{g0}, Sv.Val.word(v, i), (%eq : {Nt.State.exp(Ss.Here.state(h), _, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}; g1)) : {Nt.Test.run(Nt.Test.fun{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))))
    case Inr{eq}:
      %Equal.sym(Nt.Ins, Sl.Ins.app(d0, ea, eb, k), Vc.App.any(d0, ea, eb, k), eq) : Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, _, ls, Ss.Here.state(h), Ss.Fix.fs(x)))
      St.ends.same(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Vc.App.any(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.fun{}, ea, Nt.Ins.goto{Sl.Exp.code(ea), Sl.Call.words(d0, ea, eb, k)}, Sl.Ins.stuck(), ls, h, Ss.Fix.fs(x), Sv.Val.word(v, i), g1, (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(v, i, Nt.Wd.none{}, term))),
        halt.end(x, fine, n, s, ls, h, step))

def app.go(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d0: Bool, +fs: List<&2, Fl.Frame>, +s: Fl.State, +ea: Nt.Exp, +eb: Nt.Exp, +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +i: Sv.Ad, +j: Sv.Ad, +u: Fl.Val, +g1: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Val.word(v, i)} : Maybe<&2, Nt.Wd>}, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g2: {Nt.State.exp(Ss.Here.state(h), eb, ls) == Some{Sv.Val.word(u, j)} : Maybe<&2, Nt.Wd>}, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), step: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}, tail: {Ss.Tail.call(s) == Ss.App.call(d0, v, u, fs) : Maybe<&2, Ss.Call>}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Nt.Ins.run(n, Sl.Ins.app(d0, ea, eb, k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      app.not(x, fine, n, Fl.Val.lab{k1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.rfl{}:
      app.not(x, fine, n, Fl.Val.rfl{}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.opq{}:
      app.not(x, fine, n, Fl.Val.opq{}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.tup{+q1, +a1, +b1}:
      app.not(x, fine, n, Fl.Val.tup{q1, a1, b1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.ctor{+k1, +vs1}:
      app.not(x, fine, n, Fl.Val.ctor{k1, vs1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nat{+n1}:
      app.not(x, fine, n, Fl.Val.nat{n1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.u32{+u1}:
      app.not(x, fine, n, Fl.Val.u32{u1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.word{+n1, +w1}:
      app.not(x, fine, n, Fl.Val.word{n1, w1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.odd{+k1}:
      app.not(x, fine, n, Fl.Val.odd{k1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.fun{+f1, +vs1}:
      app.fun(x, fine, n, f1, vs1, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, step, tail, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.exp{+f1, +vs1}:
      app.not(x, fine, n, Fl.Val.exp{f1, vs1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.nil{}:
      app.not(x, fine, n, Fl.Val.nil{}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))
    case Fl.Val.con{+a1, +b1}:
      app.not(x, fine, n, Fl.Val.con{a1, b1}, d0, fs, s, ea, eb, k, ls, h, live, i, j, u, g1, h1, o1, g2, h2, o2, gf, wk, gk, hk, term, {==}, step, Vc.app.view(ea, d0, eb, k))

def app.tail(+d0: Bool, +a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +u: Fl.Val, ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Fl.Atom.val(e, b) == Some{u} : Maybe<&2, Fl.Val>}) -> {Ss.Tail.call(Fl.State{Fl.Code.app{d0, a, b}, e, fs}) == Ss.App.call(d0, v, u, fs) : Maybe<&2, Ss.Call>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, ev) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, b), z => Ss.App.call(d0, g, z, fs))) == Ss.App.call(d0, v, u, fs) : Maybe<&2, Ss.Call>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, b), Some{u}, eu) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.App.call(d0, v, z, fs)) == Ss.App.call(d0, v, u, fs) : Maybe<&2, Ss.Call>}
  {==}

def app.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +u: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Fl.Atom.val(e, b) == Some{u} : Maybe<&2, Fl.Val>}, p1: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, v, i), p2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, u, j), term: Ss.T(Fl.Val.is_term(v)), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.app{d0, a, b}, e, fs}) == Fl.Step.app(Ss.Fix.bs(x), d0, v, u, fs) : Fl.Step}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.app{d0, a, b}, e, fs}}, Nt.Ins.run(n, Sl.Ins.app(d0, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k), ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match p1 p2 kw:
    case Tuple{o1, Tuple{g1, h1}} Tuple{o2, Tuple{g2, h2}} Tuple{+wk, Tuple{gk, hk}}:
      app.go(v, x, fine, n, d0, fs, Fl.State{Fl.Code.app{d0, a, b}, e, fs}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k, ls, h, Sa.at.tight(x, room, env, k, m, ls, h, e, fs, at), i, j, u, g1, h1, o1, g2, h2, o2, Sa.at.top(x, room, env, k, m, ls, h, e, fs, at), wk, gk, hk, term, step, app.tail(d0, a, b, e, fs, v, u, ev, eu))

def sim.app(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +d0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn.Sim(x, n, Fl.Code.app{d0, a, b}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.app{d0, a, b}, e, fs} : Fl.State}
      tail.two(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.app(Ss.Fix.bs(x), d0, v, w, fs), Nt.Ins.run(n, Sl.Ins.app(d0, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sw.two.step(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.app(Ss.Fix.bs(x), d0, v, w, fs), {==}, {==}),
        +v => +u => +i => +j => ev => eu => term => p1 => p2 => step => app.end(x, fine, n, d0, a, b, room, env, k, m, ls, h, e, fs, at, v, u, i, j, ev, eu, p1, p2, term, Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at), step))

# Call a function with a list
# ---------------------------

def apply.tail(+t0: Bool, +a: Fl.Atom, +b: Fl.Atom, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +u: Fl.Val, ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Fl.Atom.val(e, b) == Some{u} : Maybe<&2, Fl.Val>}) -> {Ss.Tail.call(Fl.State{Fl.Code.apply{t0, a, b}, e, fs}) == Some{Ss.Call.apply{t0, v, u, fs}} : Maybe<&2, Ss.Call>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, a), Some{v}, ev) : {Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t0, g, xs, fs}, Fl.Atom.val(e, b))) == Some{Ss.Call.apply{t0, v, u, fs}} : Maybe<&2, Ss.Call>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(e, b), Some{u}, eu) : {Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t0, v, xs, fs}, _) == Some{Ss.Call.apply{t0, v, u, fs}} : Maybe<&2, Ss.Call>}
  {==}

def apply.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +v: Fl.Val, +u: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, ev: {Fl.Atom.val(e, a) == Some{v} : Maybe<&2, Fl.Val>}, eu: {Fl.Atom.val(e, b) == Some{u} : Maybe<&2, Fl.Val>}, p1: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, a, v, i), p2: St.Given(Sp.Pt{env, k, m, ls, h, e, fs}, b, u, j), term: Ss.T(Fl.Val.is_term(v)), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.apply{t0, a, b}, e, fs}) == Fl.Step.apply(Ss.Fix.bs(x), t0, v, u, fs) : Fl.Step}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.apply{t0, a, b}, e, fs}}, Nt.Ins.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t0)}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k]}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match p1 p2 kw:
    case Tuple{o1, Tuple{g1, h1}} Tuple{o2, Tuple{g2, h2}} Tuple{+wk, Tuple{gk, hk}}:
      end.jump(n, x, Fl.State{Fl.Code.apply{t0, a, b}, e, fs}, Ss.Call.apply{t0, v, u, fs}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k], ls, h, [Sv.Val.word(v, i), Sv.Val.word(u, j), wk],
        Sc.exps.con(h, Sl.Atom.exp(env, a), [Sl.Atom.exp(env, b), k], ls, Sv.Val.word(v, i), [Sv.Val.word(u, j), wk], g1, Sc.exps.con(h, Sl.Atom.exp(env, b), [k], ls, Sv.Val.word(u, j), [wk], g2, Sc.exps.one(h, k, ls, wk, gk))), {==}, step, apply.tail(t0, a, b, e, fs, v, u, ev, eu),
        Sa.at.tight(x, room, env, k, m, ls, h, e, fs, at), Sa.all.con(h, Re.Tree.of(v), Re.Pair.trees(Re.Tree.of(u), Re.Frames.tree(fs)), Sv.Val.word(v, i), [Sv.Val.word(u, j), wk], h1, So.all.two(h, Re.Tree.of(u), Re.Frames.tree(fs), Sv.Val.word(u, j), wk, h2, hk)),
        K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), Re.Frames.are_good(fs), K.and.i(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}),
          K.and.i(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), term, o1), o2), Sa.at.top(x, room, env, k, m, ls, h, e, fs, at)))

def sim.apply(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +t0: Bool, +a: Fl.Atom, +b: Fl.Atom, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atom.fits(a) && Fl.Atom.fits(b))) -> Sn.Sim(x, n, Fl.Code.apply{t0, a, b}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.apply{t0, a, b}, e, fs} : Fl.State}
      tail.two(x, fine, Sn.Code.steps(x), 1n, n, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, a, b, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.apply(Ss.Fix.bs(x), t0, v, w, fs), Nt.Ins.run(n, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.apply(t0)}, [Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), k]}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Sw.two.step(Fl.Atom.val(e, a), Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => w => Fl.Val.is_term(v), v => w => Fl.Step.apply(Ss.Fix.bs(x), t0, v, w, fs), {==}, {==}),
        +v => +u => +i => +j => ev => eu => term => p1 => p2 => step => apply.end(x, fine, n, t0, a, b, room, env, k, m, ls, h, e, fs, at, v, u, i, j, ev, eu, p1, p2, term, Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at), step))

# Go on with a block
# ------------------

def Cons(+a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, List<&2, Nt.Wd>>, +ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, ws1 => Gc.And({a == Some{w} : Maybe<&2, Nt.Wd>}, Gc.And({b == Some{ws1} : Maybe<&2, List<&2, Nt.Wd>>}, {Con{w, ws1} == ws : List<&2, Nt.Wd>}))))

def cons.inv(a: Maybe<&2, Nt.Wd>, b: Maybe<&2, List<&2, Nt.Wd>>, +ws: List<&2, Nt.Wd>, e: {Nt.Wds.cons(a, b) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> Cons(a, b, ws):
  match a b:
    case Some{+w} Some{+ws1}:
      (w, (ws1, ({==}, ({==}, K.some.inj(List<&2, Nt.Wd>, Con{w, ws1}, ws, e)))))
    case Some{+w} None{}:
      K.none.some(List<&2, Nt.Wd>, Cons(Some{w}, None{}, ws), ws, e)
    case None{} +b0:
      K.none.some(List<&2, Nt.Wd>, Cons(None{}, b0, ws), ws, e)

def exps.inv(h: Ss.Here, +e1: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, g: {Nt.State.exps(Ss.Here.state(h), Con{e1, es}, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) -> Cons(Nt.State.exp(Ss.Here.state(h), e1, ls), Nt.State.exps(Ss.Here.state(h), es, ls), ws):
  match h:
    case Ss.Here{+m, +r, +g0, +new, +old}:
      cons.inv(Nt.State.exp(Hp.State.of(m, r, g0), e1, ls), Nt.State.exps(Hp.State.of(m, r, g0), es, ls), ws, g)

# the words of es, then the one of k
def exps.then.of(+h: Ss.Here, +e1: Nt.Exp, +rest: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +wk: Nt.Wd, i: Cons(Nt.State.exp(Ss.Here.state(h), e1, ls), Nt.State.exps(Ss.Here.state(h), rest, ls), ws), +k: Nt.Exp,
  more: @+vs: List<&2, Nt.Wd> -> {Nt.State.exps(Ss.Here.state(h), rest, ls) == Some{vs} : Maybe<&2, List<&2, Nt.Wd>>} -> {Nt.State.exps(Ss.Here.state(h), List.append(&2, Nt.Exp, rest, [k]), ls) == Some{List.append(&2, Nt.Wd, vs, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.State.exps(Ss.Here.state(h), Con{e1, List.append(&2, Nt.Exp, rest, [k])}, ls) == Some{List.append(&2, Nt.Wd, ws, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}:
  match i:
    case Tuple{+w, Tuple{+ws1, Tuple{g1, Tuple{g2, q}}}}:
      %q : {Nt.State.exps(Ss.Here.state(h), Con{e1, List.append(&2, Nt.Exp, rest, [k])}, ls) == Some{List.append(&2, Nt.Wd, _, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}
      Sc.exps.con(h, e1, List.append(&2, Nt.Exp, rest, [k]), ls, w, List.append(&2, Nt.Wd, ws1, [wk]), g1, more(ws1, g2))

def exps.then(es: List<&2, Nt.Exp>, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, g: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +k: Nt.Exp, +wk: Nt.Wd, +gk: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{wk} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), List.append(&2, Nt.Exp, es, [k]), ls) == Some{List.append(&2, Nt.Wd, ws, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      %K.some.inj(List<&2, Nt.Wd>, Nil{}, ws, Equal.trans(Maybe<&2, List<&2, Nt.Wd>>, Some{Nil{}}, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{ws}, Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, Nt.State.exps(Ss.Here.state(h), Nil{}, ls), Some{Nil{}}, Sc.exps.nil(h, ls)), g)) :
        {Nt.State.exps(Ss.Here.state(h), [k], ls) == Some{List.append(&2, Nt.Wd, _, [wk])} : Maybe<&2, List<&2, Nt.Wd>>}
      Sc.exps.one(h, k, ls, wk, gk)
    case Con{+e1, +rest}:
      exps.then.of(h, e1, rest, ls, ws, wk, exps.inv(h, e1, rest, ls, ws, g), k, +vs => g2 => exps.then(rest, h, ls, vs, g2, k, wk, gk))

def all.then.of(vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ah.Holds.all(Re.Val.tree(vs, True{}), ms, new, old, ws), +zk: Gc.Tree, +wk: Nt.Wd, +hk: Ah.Holds(zk, ms, new, old, wk)) ->
  Ah.Holds.all(Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws, [wk])):
  match vs ws all:
    case Fl.Val.con{+a, +b} Con{_, +more} Tuple{one, r}:
      (one, all.then.of(b, more, ms, new, old, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), good), r, zk, wk, hk))
    case Fl.Val.nil{} Nil{} _:
      (hk, Unit{})
    case Fl.Val.con{+a, +b} Nil{} r:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.con{a, b}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, Nil{}, [wk])), r)
    case Fl.Val.nil{} Con{+w, +more} r:
      Empty.absurd(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.nil{}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, Con{w, more}, [wk])), r)
    case Fl.Val.lab{+k1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.lab{k1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.rfl{} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.rfl{}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.opq{} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.opq{}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.tup{+q1, +a1, +b1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.tup{q1, a1, b1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.ctor{+k1, +vs1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.ctor{k1, vs1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.nat{+n1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.nat{n1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.u32{+u1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.u32{u1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.word{+n1, +w1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.word{n1, w1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.odd{+k1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.odd{k1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.fun{+f1, +vs1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.fun{f1, vs1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)
    case Fl.Val.exp{+f1, +vs1} +ws0 _:
      K.ff(Ah.Holds.all(Re.Trees.append(Re.Val.tree(Fl.Val.exp{f1, vs1}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws0, [wk])), good)

def all.then(h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ss.Here.all(h, Re.Val.tree(vs, True{}), ws), +zk: Gc.Tree, +wk: Nt.Wd, hk: Ss.Here.holds(h, zk, wk)) ->
  Ss.Here.all(h, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), List.append(&2, Nt.Wd, ws, [wk])):
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.then.of(vs, ws, ms, new, old, good, all, zk, wk, hk)

def jump.end(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +room: Nat, +env: Sl.Env, +k: Nt.Exp, +m: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +e: Fl.Val, +fs: List<&2, Fl.Frame>, +at: Sp.At(x, Sp.Pt{env, k, m, ls, h, e, fs}, room), +vs: Fl.Val, ev: {Fl.Atom.vals(e, as) == Some{vs} : Maybe<&2, Fl.Val>}, w1: Sa.Atoms.word(Sp.Pt{env, k, m, ls, h, e, fs}, as, vs), kw: Se.Evals(k, Re.Frames.tree(fs), ls, h),
  step: {Fl.State.step(Ss.Fix.bs(x), Fl.State{Fl.Code.jump{f, as}, e, fs}) == Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, fs) : Fl.Step}) -> Ss.Ends(x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, fs}}, Nt.Ins.run(n, Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, ls, Ss.Here.state(h), Ss.Fix.fs(x))):
  match w1 kw:
    case Tuple{+good, Tuple{+ws, Tuple{g, all}}} Tuple{+wk, Tuple{gk, hk}}:
      end.jump(n, x, Fl.State{Fl.Code.jump{f, as}, e, fs}, Ss.Call.block{f, Fl.Way.run{}, vs, fs}, Sl.Atom.exps.then(env, as, [k]), ls, h, List.append(&2, Nt.Wd, ws, [wk]), exps.then(Sl.Atom.exps(env, as), h, ls, ws, g, k, wk, gk), {==}, step,
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(e, as), Some{vs}, ev) : {Maybe.map(&2, Fl.Val, Ss.Call, vs => Ss.Call.block{f, Fl.Way.run{}, vs, fs}, _) == Some{Ss.Call.block{f, Fl.Way.run{}, vs, fs}} : Maybe<&2, Ss.Call>}; {==}),
        Sa.at.tight(x, room, env, k, m, ls, h, e, fs, at), all.then(h, vs, ws, good, all, Re.Frames.tree(fs), wk, hk), K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, Sa.at.top(x, room, env, k, m, ls, h, e, fs, at)))

def tail.op(-x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: So.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> {Fl.State.step(Ss.Fix.bs(x), s) == f(v) : Fl.Step} -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r)) -> Ss.Ends(x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn.ends.wrong(x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{_, es}}}}:
      go(v, ev, es)

def sim.jump(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +room: Nat, p: Sp.Pt, +at: Sp.At(x, p, room), +fits: Ss.T(Fl.Atoms.fit(as))) -> Sn.Sim(x, n, Fl.Code.jump{f, as}, p):
  match p:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.jump{f, as}, e, fs} : Fl.State}
      tail.op(x, Sn.Code.steps(x), 1n, n, s, Fl.Atom.vals(e, as), True{}, vs => Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, fs), Nt.Ins.run(n, Nt.Ins.jump{f, Sl.Atom.exps.then(env, as, [k])}, ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        So.has.step(Fl.Atom.vals(e, as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.enter(Fl.Block.find(Ss.Fix.bs(x), f), Fl.Way.run{}, vs, fs), {==}, {==}),
        +vs => +ev => step => jump.end(x, fine, n, f, as, room, env, k, m, ls, h, e, fs, at, vs, ev, Sa.atoms.word(as, Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at, fits, vs, ev), Sn.frame.word(Sp.Pt{env, k, m, ls, h, e, fs}, x, fine, room, at), step))
