# selection: Rt.eval does what Flow does
# ======================================
#
# Its words are the value w of a term, and the frame k that waits for the value of w. Data and
# functions go to k as they are. A thunk runs. For a pair, one component is evaluated, and a
# frame keeps the other one. A constructor is made a pair first (sim_rsplit.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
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
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ./sim_dispatch.bend as Dp

# The value goes to the frame
# ---------------------------

def give.zero(+v: Fl.Val, fs: List<&2, Fl.Frame>) -> {Rd.Call.rank(Ss.Give.call(v, fs)) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

def rank.some(v: Fl.Val) -> Gc.Lt(0n, Rd.Eval.rank(v)):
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
      {==}
    case Fl.Val.nat{+n1}:
      {==}
    case Fl.Val.u32{+u1}:
      {==}
    case Fl.Val.word{+n1, +w1}:
      {==}
    case Fl.Val.odd{+k1}:
      {==}
    case Fl.Val.fun{+f1, +vs1}:
      {==}
    case Fl.Val.exp{+f1, +vs1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a1, +b1}:
      {==}

def give.words(+v: Fl.Val, fs: List<&2, Fl.Frame>) -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs)), Nat.add(17n, Rd.Call.words(Ss.Call.eval{v, fs}))):
  match fs:
    case Nil{}:
      Sh.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{}))))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Sh.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}))))

# the last code of Rt.eval, where Flow gives v to the frames
def gives(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Rk.pass(x, n, Ss.Call.eval{v, fs}, Ss.Give.call(v, fs), Nt.Ins.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Fl.Step, Fl.Step.eval(Ss.Fix.bs(x), v, fs), Fl.Step.ret(Ss.Fix.bs(x), v, fs), Ss.Call.step(Ss.Fix.bs(x), Ss.Give.call(v, fs)), ret, Rk.give.step(Ss.Fix.bs(x), v, fs)),
    (%Equal.sym(Nat, Rd.Call.rank(Ss.Give.call(v, fs)), 0n, give.zero(v, fs)) : Gc.Lt(_, Rd.Eval.rank(v)); rank.some(v)), _ => give.words(v, fs),
    Mk.give(fs, x, fine, n, v, Rt.L(0n), Rt.L(1n), [Sv.Val.word(v, i), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, Se.exp.loc(h, 0n, [Sv.Val.word(v, i), wk], Sv.Val.word(v, i), {==}), h1, o1, gf, Tl.give.term(v, fs, term), wk, Se.exp.loc(h, 1n, [Sv.Val.word(v, i), wk], wk, {==}), hk))

# Data
def data(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +yes: {Fl.Val.is_data(v) == True{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +word = Sv.Val.word(v, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{v, fs}, [word, wk], h}
  Dp.choose(run, 0n, word, True{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%yes : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, o1)),
    gives(v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, (%Equal.sym(Bool, Fl.Val.is_data(v), True{}, yes) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}; {==})))

# a value that no test knows: a function, or opq
def other(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(v) == False{} : Bool}, +no2: {Sv.Is.exp(v) == False{} : Bool}, +no3: {Sv.Is.ctor(v) == False{} : Bool}, +no4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no5: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no6: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +word = Sv.Val.word(v, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{v, fs}, [word, wk], h}
  Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, o1)),
    Dp.choose(run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      (%no2 : {Nt.Test.run(Nt.Test.exp{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term)),
    Dp.choose(run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==},
      (%no3 : {Nt.Test.run(Nt.Test.is_ctor{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.is_ctor(v, i, Nt.Wd.none{}, term)),
    Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, no4,
    Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, no5,
    Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Dp.Eval.first(Bk.Quan.Q2{}), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), {==}, no6,
    gives(v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, ret)))))))

# A thunk
# -------

def thunk(+f: Nt.Fn, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f, vs}), Sv.Val.word(Fl.Val.exp{f, vs}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.exp{f, vs})), +o1: Ss.T(Re.Val.is_good(Fl.Val.exp{f, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.exp{f, vs}) == False{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +word = Sv.Val.word(Fl.Val.exp{f, vs}, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, [word, wk], h}
  Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.exp{f, vs}, i, term, o1)),
    Dp.choose(run, 0n, word, True{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      Sv.test.exp(Fl.Val.exp{f, vs}, i, Nt.Wd.none{}, term),
    Rk.pass(x, n, Ss.Call.eval{Fl.Val.exp{f, vs}, fs}, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}, Nt.Ins.run(n, Dp.Eval.thunk(), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==}, _ => Sh.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(Fl.Val.exp{f, vs}), Re.Frames.tree(fs)))),
      Mk.thunk(x, fine, n, f, vs, fs, Rt.L(0n), Rt.L(1n), [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], Sv.Val.word(Fl.Val.exp{f, vs}, i), {==}), h1, o1, gf, term, wk, Se.exp.loc(h, 1n, [Sv.Val.word(Fl.Val.exp{f, vs}, i), wk], wk, {==}), hk))))

# A pair
# ------

# the component i1 of a pair is a load
def part(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +i: Sv.Ad, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +i1: Nat, +d: Fl.Val, +at: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +ls: List<&2, Nt.Wd>, +g: {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), ls) == Some{Sv.Val.word(Fl.Val.tup{q, a, b}, i)} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Sv.Ad, j => St.Has(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, j)):
  St.has.of(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, Sh.load(x, fine, h, live, Nt.Cell.pair{q}, {==}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1, i1, Re.Tree.of(d), at, Sp.tree.value(d), Rt.L(0n), ls, g))

# the frame w keeps c, and d is evaluated for it
def pair.last(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +at1: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, +w: Nt.Wd, +h3: Ss.Here, +live3: Ss.Here.tight(x, h3), +hw: Ss.Here.holds(h3, Re.Frames.tree(Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}), w), has: Hp.Ex(Sv.Ad, j => St.Has(h3, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Nt.Exp.load{Rt.L(0n), i1}, d, j))) ->
  Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Ss.Here.state(h3), Ss.Fix.fs(x))):
  match has:
    case Tuple{+j, Tuple{+g, +hd}}:
      Rk.next(x, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}), Ss.Call.eval{d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}}, Nt.Ins.run(n, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Ss.Here.state(h3), Ss.Fix.fs(x)), step, Rk.state.step(Ss.Fix.bs(x), d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, td), good => Wo.eval(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, good),
        Mk.eval.rt(x, fine, n, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, d, Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], h3, live3, j, g, hd, od, K.and.i(Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.Val.is_good(c, Re.Place.value{}), True{}, oc, {==}), gf), td, w, Se.exp.loc(h3, 2n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], w, {==}), hw))

def pair.go(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +at1: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, has: Hp.Ex(Sv.Ad, j => St.Has(h, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Nt.Exp.load{Rt.L(0n), i0}, c, j))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match has:
    case Tuple{+j, Tuple{+g, +hc}}:
      Tk.frame(x, fine, n, h, live, room, f, Rt.L(1n), Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)]), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], wk, Se.exp.loc(h, 1n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], wk, {==}), fs, hk, c, Nt.Exp.load{Rt.L(0n), i0}, j, g, hc, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, r),
        +w => +h3 => +live3 => +after => +hw => pair.last(q, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, f, i0, c, oc, i1, d, td, od, at1, step, w, h3, (live3, Sh.room.after(3n, h, h3, after, 0n, room)), hw, part(x, fine, h3, live3, q, a, b, i, Sh.keep(3n, h, h3, after, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i), h1), i1, d, at1, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Se.exp.loc(h3, 0n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk, w], Sv.Val.word(Fl.Val.tup{q, a, b}, i), {==}))))

def pair.of(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: Ss.T(Re.Val.is_good(c, Re.Place.value{})), +i1: Nat, +d: Fl.Val, +td: Ss.T(Fl.Val.is_term(d)), +od: Ss.T(Re.Val.is_good(d, Re.Place.value{})), +at1: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, +at0: {Hp.Tree.at(Re.Pair.trees(Re.Tree.of(a), Re.Tree.of(b)), i0) == Some{Re.Tree.of(c)} : Maybe<&2, Gc.Tree>}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  pair.go(q, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, f, i0, c, oc, i1, d, td, od, at1, step, part(x, fine, h, live, q, a, b, i, h1, i0, c, at0, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Sv.Val.word(Fl.Val.tup{q, a, b}, i), {==})))

# LAW: the code of Rt.eval on a pair that is no Data
def pair(q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), Sv.Val.word(Fl.Val.tup{q, a, b}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: Ss.T(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.tup{q, a, b}) == False{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.tup{q, a, b}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Bk.Quan.Q0{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q0{}, a, b}, fs}, [word, wk], h}
      Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q0{}, a, b}, i, term, o1)),
        Dp.choose(run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp.choose(run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        pair.of(Bk.Quan.Q0{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, Fl.Rt.pair_b(Bk.Quan.Q0{}), 0n, a, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), 1n, b, K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q0{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q0{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(b, Con{Fl.Frame{Fl.Rt.pair_b(Bk.Quan.Q0{}), Fl.Val.con{a, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))
    case Bk.Quan.Q1{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, a, b}, fs}, [word, wk], h}
      Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, i, term, o1)),
        Dp.choose(run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        Dp.choose(run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, {==},
        pair.of(Bk.Quan.Q1{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, Fl.Rt.pair_a(Bk.Quan.Q1{}), 1n, b, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), 0n, a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q1{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{Fl.Rt.pair_a(Bk.Quan.Q1{}), Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==}))))))
    case Bk.Quan.Q2{}:
      +g3 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1)
      +g2 = K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3)
      +word = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a, b}, i)
      +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q2{}, a, b}, fs}, [word, wk], h}
      Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
        (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{Bk.Quan.Q2{}, a, b}, i, term, o1)),
        Dp.choose(run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Dp.Eval.second(), Dp.Eval.q1(), {==}, {==},
        Dp.choose(run, 0n, word, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Dp.Eval.first(Bk.Quan.Q1{}), Dp.Eval.q2(), {==}, {==},
        Dp.choose(run, 0n, word, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Dp.Eval.first(Bk.Quan.Q2{}), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), {==}, {==},
        pair.of(Bk.Quan.Q2{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, Fl.Rt.pair_a(Bk.Quan.Q2{}), 1n, b, K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), o1), 0n, a, K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), g2), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, a, b}), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Fl.Val.tup{Bk.Quan.Q2{}, a, b}, fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{Fl.Rt.pair_a(Bk.Quan.Q2{}), Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))))
