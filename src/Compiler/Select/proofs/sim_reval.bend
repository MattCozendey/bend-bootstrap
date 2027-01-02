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
import ../../../Shared/proofs/lin.bend as L
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te

# The value goes to the frame
# ---------------------------

# the last code of Rt.eval, where Flow gives v to the frames

def word.tup(q: Bk.Quan, a: Fl.Val, b: Fl.Val, i: Sv.Ad) -> Nt.Wd:
  Sv.Val.word(Fl.Val.tup{q, a, b}, i)

def go.eval() -> Nt.Ins:
  Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])

def Frame.pair_b() -> Nt.Ins:
  Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)]))

def Frame.pair_a() -> Nt.Ins:
  Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)]))

def If1.exp(+q: Bk.Quan) -> Nt.Ins:
  Rt.If1(Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Frame.pair_a(), Rt.If1(Nt.Test.pair{q}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(q), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, go.eval()), Te.give.L())))))

def If1.Q2() -> Nt.Ins:
  Te.If1.Q2()

def If1.L(+q: Bk.Quan) -> Nt.Ins:
  Rt.If1(Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), Rt.If1(Nt.Test.pair{q}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(q), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, go.eval()), If1.Q2()))))

def If1.pair() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q1{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)])), Te.If1.Q2())

def If1.code(+q: Bk.Quan) -> Nt.Ins:
  Rt.If1(Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Rt.If1(Nt.Test.pair{q}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_b(q), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)])), If1.pair())))

def gives(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Te.give.L(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +t1 = Sv.Val.word(v, i)
  Rk.pass(x, n, Ss.Call.eval{v, fs}, Ss.Give.call(v, fs), Nt.Ins.run(n, Te.give.L(), [t1, wk], Ss.Here.state(h), Ss.Fix.fs(x)), (%Rk.give.step(Ss.Fix.bs(x), v, fs) : {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == _ : Fl.Step}; ret),
    (%Equal.sym(Nat, Rd.Call.rank(Ss.Give.call(v, fs)), 0n, {\{Nil: {==}; \{Con: \{Fl.Frame: _ => _ => _ => {==}; \{}}; \{}}} : @fs2: List<&2, Fl.Frame> -> {Rd.Call.rank(Ss.Give.call(v, fs2)) == 0n : Nat}}(fs)) : Gc.Lt(_, Rd.Eval.rank(v)); {\{Fl.Val.lab: _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.tup: _ => _ => _ => {==}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.nat: _ => {==}; \{Fl.Val.u32: _ => {==}; \{Fl.Val.word: _ => _ => {==}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> Gc.Lt(0n, Rd.Eval.rank(v2))}(v)), _ => {\{Nil: L.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})))); \{Con: \{Fl.Frame: f => vs => rest => L.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest})))); \{}}; \{}}} : @fs3: List<&2, Fl.Frame> -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs3)), Nat.add(17n, Rd.Call.words(Ss.Call.eval{v, fs3})))}(fs),
    Mk.give(fs, x, fine, n, v, Rt.L(0n), Rt.L(1n), [t1, wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, Srt_kit.exp.loc(h, 0n, [t1, wk], t1, {==}), h1, o1, gf, Tl.give.term(v, fs, term), wk, Srt_kit.exp.loc(h, 1n, [t1, wk], wk, {==}), hk))

# a value that no test knows: a function, or opq
def other(+v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +no: K.No(Fl.Val.is_data(v)), +no2: K.No(Sv.Is.exp(v)), +no3: K.No(Sv.Is.ctor(v)), +no4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q0{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no5: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +no6: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(v, i), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ret: {Fl.Step.eval(Ss.Fix.bs(x), v, fs) == Fl.Step.ret(Ss.Fix.bs(x), v, fs) : Fl.Step}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Sv.run.word(n, v, i, wk, h, x)):
  +t4: Ss.Call = Ss.Call.eval{v, fs}
  -t3 = Ss.Here.state(h)
  +t1 = Sv.Val.word(v, i)
  -t9 = Nt.Ins.run(n, If1.Q2(), [t1, wk], t3, Ss.Fix.fs(x))
  -t8 = Nt.Ins.run(n, If1.pair(), [t1, wk], t3, Ss.Fix.fs(x))
  -t7 = Nt.Ins.run(n, Te.If1.exp(), [t1, wk], t3, Ss.Fix.fs(x))
  -t6 = Nt.Ins.run(n, Te.If1.pair(), [t1, wk], t3, Ss.Fix.fs(x))
  -t5 = Nt.Ins.run(n, Te.If1.is_ctor(), [t1, wk], t3, Ss.Fix.fs(x))
  +t2 = Srt_kit.exp.loc(h, 0n, [t1, wk], t1, {==})
  Rk.same(x, n, t4, Sv.run.word(n, v, i, wk, h, x), t7, St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), Te.If1.exp(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, (%no : {Sv.run.data(v, i) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(v, i, term, o1))),
    Rk.same(x, n, t4, t7, t5, St.run.one(n, False{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, (%no2 : {Nt.Test.run(Nt.Test.exp{}, t1, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.exp(v, i, Nt.Wd.none{}, term))),
    Rk.same(x, n, t4, t5, t6, St.run.one(n, False{}, Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Te.If1.pair(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, (%no3 : {Sv.run.is_ctor(v, i) == Some{_} : Maybe<&2, Bool>}; Sv.test.is_ctor(v, i, Nt.Wd.none{}, term))),
    Rk.same(x, n, t4, t6, t8, St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), If1.pair(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, no4),
    Rk.same(x, n, t4, t8, t9, St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Frame.pair_a(), If1.Q2(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, no5),
    Rk.same(x, n, t4, t9, Nt.Ins.run(n, Te.give.L(), [t1, wk], t3, Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Rt.Frame(Fl.Rt.pair_a(Bk.Quan.Q2{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, go.eval()), Te.give.L(), [t1, wk], h, Ss.Fix.fs(x), t1, t2, no6),
    gives(v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, ret)))))))
# A thunk
# -------


# A pair
# ------

# the component i1 of a pair is a load
def part(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +i: Sv.Ad, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), word.tup(q, a, b, i)), +i1: Nat, +d: Fl.Val, +at: {Hp.Tree.at(Re.trees.of(a, b), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +ls: List<&2, Nt.Wd>, +g: {Nt.State.exp(Ss.Here.state(h), Rt.L(0n), ls) == Some{word.tup(q, a, b, i)} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Sv.Ad, j => St.Has(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, j)):
  St.has.of(h, ls, Nt.Exp.load{Rt.L(0n), i1}, d, Sh.load(x, fine, h, live, Nt.Cell.pair{q}, {==}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Re.trees.of(a, b), word.tup(q, a, b, i), h1, i1, Re.Tree.of(d), at, Sp.tree.value(d), Rt.L(0n), ls, g))

def pair.of(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), word.tup(q, a, b, i)), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: K.Yes(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: K.Yes(Re.Frames.are_good(fs)), +f: Nt.Fn, +i0: Nat, +c: Fl.Val, +oc: K.Yes(Re.is_good.value(c)), +i1: Nat, +d: Fl.Val, +td: K.Yes(Fl.Val.is_term(d)), +od: K.Yes(Re.is_good.value(d)), +at1: {Hp.Tree.at(Re.trees.of(a, b), i1) == Some{Re.Tree.of(d)} : Maybe<&2, Gc.Tree>}, +step: {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}) == Fl.Step.next{Rk.Eval.state(d, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs})} : Fl.Step}, +at0: {Hp.Tree.at(Re.trees.of(a, b), i0) == Some{Re.Tree.of(c)} : Maybe<&2, Gc.Tree>}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])), [word.tup(q, a, b, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +t4: Ss.Call = Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}
  +t3: Fl.Frame = Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}
  +t2 = Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n)])
  +t1 = word.tup(q, a, b, i)
  {\{Tuple: j => \{Tuple: g => hc => Tk.frame(x, fine, n, h, live, room, f, Rt.L(1n), t2, [t1, wk], wk, Srt_kit.exp.loc(h, 1n, [t1, wk], wk, {==}), fs, hk, c, Nt.Exp.load{Rt.L(0n), i0}, j, g, hc, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t4, r), +w => +h3 => +live3 => +after => hw => (+t5 = Nt.Ins.run(n, t2, [t1, wk, w], Ss.Here.state(h3), Ss.Fix.fs(x)); {\{Tuple: j2 => \{Tuple: g2 => hd => Rk.next(x, n, t4, Rk.Eval.state(d, Con{t3, fs}), Ss.Call.eval{d, Con{t3, fs}}, t5, step, Rk.state.step(Ss.Fix.bs(x), d, Con{t3, fs}, td), good => Wo.eval(d, Con{t3, fs}, good), Mk.eval.rt(x, fine, n, Con{t3, fs}, d, Nt.Exp.load{Rt.L(0n), i1}, Rt.L(2n), [t1, wk, w], h3, (live3, Sh.room.after(3n, h, h3, after, 0n, room)), j2, g2, hd, od, K.and.i(Re.Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(Re.is_good.value(c), True{}, oc, {==}), gf), td, w, Srt_kit.exp.loc(h3, 2n, [t1, wk, w], w, {==}), hw)); \{}}; \{}} : @has2: Hp.Ex(Sv.Ad, j3 => St.Has(h3, [t1, wk, w], Nt.Exp.load{Rt.L(0n), i1}, d, j3)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, t4, t5)}(part(x, fine, h3, live3, q, a, b, i, Sh.keep(3n, h, h3, after, Re.Tree.of(Fl.Val.tup{q, a, b}), t1, h1), i1, d, at1, [t1, wk, w], Srt_kit.exp.loc(h3, 0n, [t1, wk, w], t1, {==}))))); \{}}; \{}} : @has3: Hp.Ex(Sv.Ad, j4 => St.Has(h, [t1, wk], Nt.Exp.load{Rt.L(0n), i0}, c, j4)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, t4, Nt.Ins.run(n, Rt.Frame(f, Rt.L(1n), Nt.Exp.load{Rt.L(0n), i0}, t2), [t1, wk], Ss.Here.state(h), Ss.Fix.fs(x)))}(part(x, fine, h, live, q, a, b, i, h1, i0, c, at0, [t1, wk], Srt_kit.exp.loc(h, 0n, [t1, wk], t1, {==})))

# LAW: the code of Rt.eval on a pair that is no Data
def pair(q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q, a, b}), word.tup(q, a, b, i)), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(Fl.Val.tup{q, a, b})), +o1: K.Yes(Re.Val.is_good(Fl.Val.tup{q, a, b}, Re.Place.value{})), +gf: K.Yes(Re.Frames.are_good(fs)), +no: K.No(Fl.Val.is_data(Fl.Val.tup{q, a, b}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Te.If1.data(), [word.tup(q, a, b, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match q:
    case Bk.Quan.Q0{}:
      +t9 = Re.is_good.value(a)
      +t7 = Fl.Val.is_term(b)
      +t6 = Fl.Val.is_term(a)
      -t3 = Ss.Here.state(h)
      +t2: Fl.Val = Fl.Val.tup{Bk.Quan.Q0{}, a, b}
      +t1 = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a, b}, i)
      -t8 = Nt.Ins.run(n, Te.If1.pair(), [t1, wk], t3, Ss.Fix.fs(x))
      -t5 = Nt.Ins.run(n, Te.If1.is_ctor(), [t1, wk], t3, Ss.Fix.fs(x))
      +t4 = Srt_kit.exp.loc(h, 0n, [t1, wk], t1, {==})
      +g3 = K.and.l(t6 && t7 && t9, Re.is_good.value(b), o1)
      +g2 = K.and.l(t6 && t7, t9, g3)
      Rk.same(x, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.code(q)), [word.tup(q, a, b, i), wk], t3, Ss.Fix.fs(x)), Nt.Ins.run(n, If1.code(q), [word.tup(q, a, b, i), wk], t3, Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.code(q), [word.tup(q, a, b, i), wk], h, Ss.Fix.fs(x), word.tup(q, a, b, i), Srt_kit.exp.loc(h, 0n, [word.tup(q, a, b, i), wk], word.tup(q, a, b, i), {==}), (%no : {Nt.Test.run(Nt.Test.data{}, word.tup(q, a, b, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{q, a, b}, i, term, o1))),
    Rk.same(x, n, Ss.Call.eval{t2, fs}, Nt.Ins.run(n, Te.If1.exp(), [t1, wk], t3, Ss.Fix.fs(x)), t5, St.run.one(n, False{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t1, wk], h, Ss.Fix.fs(x), t1, t4, {==}),
    Rk.same(x, n, Ss.Call.eval{t2, fs}, t5, t8, St.run.one(n, False{}, Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Te.If1.pair(), [t1, wk], h, Ss.Fix.fs(x), t1, t4, {==}),
    Rk.same(x, n, Ss.Call.eval{t2, fs}, t8, Nt.Ins.run(n, Frame.pair_b(), [t1, wk], t3, Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), If1.pair(), [t1, wk], h, Ss.Fix.fs(x), t1, t4, {==}),
    pair.of(Bk.Quan.Q0{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, Fl.Rt.pair_b(Bk.Quan.Q0{}), 0n, a, K.and.r(t6 && t7, t9, g3), 1n, b, K.and.r(t6, t7, g2), K.and.r(t6 && t7 && t9, Re.is_good.value(b), o1), {==}, (%Equal.sym(Bool, Fl.Val.is_data(t2), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), t2, fs) == Fl.Step.next{Rk.Eval.state(b, Con{Fl.Frame{Fl.Rt.pair_b(Bk.Quan.Q0{}), Fl.Val.con{a, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))
    case Bk.Quan.Q1{}:
      +t19 = Re.is_good.value(a)
      +t16 = Fl.Val.is_term(b)
      +t15 = Fl.Val.is_term(a)
      +t13: Ss.Call = Ss.Call.eval{Te.tup.Q1(a, b), fs}
      -t12 = Ss.Here.state(h)
      +t10 = Sv.word.Q1(a, b, i)
      -t18 = Nt.Ins.run(n, If1.pair(), [t10, wk], t12, Ss.Fix.fs(x))
      -t17 = Nt.Ins.run(n, Te.If1.pair(), [t10, wk], t12, Ss.Fix.fs(x))
      -t14 = Nt.Ins.run(n, Te.If1.is_ctor(), [t10, wk], t12, Ss.Fix.fs(x))
      +t11 = Srt_kit.exp.loc(h, 0n, [t10, wk], t10, {==})
      +g3 = K.and.l(t15 && t16 && t19, Re.is_good.value(b), o1)
      +g2 = K.and.l(t15 && t16, t19, g3)
      Rk.same(x, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.L(q)), [word.tup(q, a, b, i), wk], t12, Ss.Fix.fs(x)), Nt.Ins.run(n, If1.L(q), [word.tup(q, a, b, i), wk], t12, Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.L(q), [word.tup(q, a, b, i), wk], h, Ss.Fix.fs(x), word.tup(q, a, b, i), Srt_kit.exp.loc(h, 0n, [word.tup(q, a, b, i), wk], word.tup(q, a, b, i), {==}), (%no : {Nt.Test.run(Nt.Test.data{}, word.tup(q, a, b, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{q, a, b}, i, term, o1))),
    Rk.same(x, n, t13, Nt.Ins.run(n, Te.If1.exp(), [t10, wk], t12, Ss.Fix.fs(x)), t14, St.run.one(n, False{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t10, wk], h, Ss.Fix.fs(x), t10, t11, {==}),
    Rk.same(x, n, t13, t14, t17, St.run.one(n, False{}, Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Te.If1.pair(), [t10, wk], h, Ss.Fix.fs(x), t10, t11, {==}),
    Rk.same(x, n, t13, t17, t18, St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), If1.pair(), [t10, wk], h, Ss.Fix.fs(x), t10, t11, {==}),
    Rk.same(x, n, t13, t18, Nt.Ins.run(n, Frame.pair_a(), [t10, wk], t12, Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Frame.pair_a(), If1.Q2(), [t10, wk], h, Ss.Fix.fs(x), t10, t11, {==}),
    pair.of(Bk.Quan.Q1{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, Fl.Rt.pair_a(Bk.Quan.Q1{}), 1n, b, K.and.r(t15 && t16 && t19, Re.is_good.value(b), o1), 0n, a, K.and.l(t15, t16, g2), K.and.r(t15 && t16, t19, g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(Te.tup.Q1(a, b)), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), Te.tup.Q1(a, b), fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{Fl.Rt.pair_a(Bk.Quan.Q1{}), Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==}))))))
    case Bk.Quan.Q2{}:
      +t33: Fl.Val = Fl.Val.tup{Bk.Quan.Q2{}, a, b}
      +t32 = Fl.Rt.pair_a(Bk.Quan.Q2{})
      +t31 = Re.is_good.value(a)
      +t27 = Fl.Val.is_term(b)
      +t26 = Fl.Val.is_term(a)
      +t24 = Rt.Frame(t32, Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n}, go.eval())
      -t23 = Ss.Here.state(h)
      +t21: Ss.Call = Ss.Call.eval{t33, fs}
      +t20 = Sv.word.tup(a, b, i)
      -t30 = Nt.Ins.run(n, If1.Q2(), [t20, wk], t23, Ss.Fix.fs(x))
      -t29 = Nt.Ins.run(n, If1.pair(), [t20, wk], t23, Ss.Fix.fs(x))
      -t28 = Nt.Ins.run(n, Te.If1.pair(), [t20, wk], t23, Ss.Fix.fs(x))
      -t25 = Nt.Ins.run(n, Te.If1.is_ctor(), [t20, wk], t23, Ss.Fix.fs(x))
      +t22 = Srt_kit.exp.loc(h, 0n, [t20, wk], t20, {==})
      +g3 = K.and.l(t26 && t27 && t31, Re.is_good.value(b), o1)
      +g2 = K.and.l(t26 && t27, t31, g3)
      Rk.same(x, n, Ss.Call.eval{Fl.Val.tup{q, a, b}, fs}, Nt.Ins.run(n, Rt.If1(Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.exp(q)), [word.tup(q, a, b, i), wk], t23, Ss.Fix.fs(x)), Nt.Ins.run(n, If1.exp(q), [word.tup(q, a, b, i), wk], t23, Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.data{}, Rt.L(0n), Te.give.L(), If1.exp(q), [word.tup(q, a, b, i), wk], h, Ss.Fix.fs(x), word.tup(q, a, b, i), Srt_kit.exp.loc(h, 0n, [word.tup(q, a, b, i), wk], word.tup(q, a, b, i), {==}), (%no : {Nt.Test.run(Nt.Test.data{}, word.tup(q, a, b, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.tup{q, a, b}, i, term, o1))),
    Rk.same(x, n, t21, Nt.Ins.run(n, Te.If1.exp(), [t20, wk], t23, Ss.Fix.fs(x)), t25, St.run.one(n, False{}, Nt.Test.exp{}, Rt.L(0n), Te.goto.code(), Te.If1.is_ctor(), [t20, wk], h, Ss.Fix.fs(x), t20, t22, {==}),
    Rk.same(x, n, t21, t25, t28, St.run.one(n, False{}, Nt.Test.is_ctor{}, Rt.L(0n), Te.call.split(), Te.If1.pair(), [t20, wk], h, Ss.Fix.fs(x), t20, t22, {==}),
    Rk.same(x, n, t21, t28, t29, St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Frame.pair_b(), If1.pair(), [t20, wk], h, Ss.Fix.fs(x), t20, t22, {==}),
    Rk.same(x, n, t21, t29, t30, St.run.one(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Frame.pair_a(), If1.Q2(), [t20, wk], h, Ss.Fix.fs(x), t20, t22, {==}),
    Rk.same(x, n, t21, t30, Nt.Ins.run(n, t24, [t20, wk], t23, Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), t24, Te.give.L(), [t20, wk], h, Ss.Fix.fs(x), t20, t22, {==}),
    pair.of(Bk.Quan.Q2{}, a, b, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, t32, 1n, b, K.and.r(t26 && t27 && t31, Re.is_good.value(b), o1), 0n, a, K.and.l(t26, t27, g2), K.and.r(t26 && t27, t31, g3), {==}, (%Equal.sym(Bool, Fl.Val.is_data(t33), False{}, no) : {Fl.Step.eval.if(_, Ss.Fix.bs(x), t33, fs) == Fl.Step.next{Rk.Eval.state(a, Con{Fl.Frame{t32, Fl.Val.con{b, Fl.Val.nil{}}}, fs})} : Fl.Step}; {==}), {==})))))))
