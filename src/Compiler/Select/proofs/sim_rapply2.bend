# selection: Rt.apply does what Flow does, whole
# ==============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as Li
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ./sim_rapply.bend as Ra
import ./sim_dispatch.bend as Dp
import ../../../Shared/proofs/nums.bend as Nu

def rest.term(rest: Fl.Val, +o: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Ss.T(Ra.Rest.term(rest)):
  Fv.val.at.f(12n, Bool, rest, Ra.Rest.term, _ => True{}, u => b => Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> {b == True{} : Bool},
    +_ => _ => {==}, {==},
    +a1 => +b1 => +o0 => K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), o0)))(o)

# at least one argument a, whose label is q0: its parts are the next four locals
def open(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +rest: Fl.Val, +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j)), +o2: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Dp.Apply.open(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +oc = {K.and.r(Fl.Val.is_term(Fl.Val.lab{q0}) && Re.Val.is_good(Fl.Val.lab{q0}, Re.Place.value{}), Re.Val.is_good(Fl.Val.con{a, rest}, Re.Place.value{}), o2) : Ss.T(Re.Val.is_good(Fl.Val.con{a, rest}, Re.Place.value{}))}
  +ot = K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.value{}), oc)
  +or = K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(rest, Re.Place.value{}), oc)
  +ta = K.and.l(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), ot)
  Ra.let(x, n, h, Rt.Head(Rt.L(1n)), Dp.Apply.tail(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], Gc.Tree.leaf{Nt.Wd.lab{q0}}, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, r), Ra.head(Fl.Val.con{a, rest}, x, fine, h, live, Fl.Val.lab{q0}, {==}, Rt.L(1n), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], j, Se.exp.loc(h, 1n, [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), {==}), h2), +w3 => +a3 =>
    Ra.let(x, n, h, Rt.Tail(Rt.L(1n)), Dp.Apply.arg(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3], Re.Tree.of(Fl.Val.con{a, rest}), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, r), Ra.tail(Fl.Val.con{a, rest}, x, fine, h, live, Fl.Val.lab{q0}, {==}, Rt.L(1n), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3], j, Se.exp.loc(h, 1n, [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3], Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), {==}), h2), +w4 => +a4 =>
      Tk.word(h, Fl.Val.con{a, rest}, w4 => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Dp.Apply.arg(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, w4], Ss.Here.state(h), Ss.Fix.fs(x))), w4, a4, +m => +h4 =>
        Ra.let(x, n, h, Rt.Head(Rt.L(4n)), Dp.Apply.rest(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m)], Re.Tree.of(a), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, r), Ra.head(rest, x, fine, h, live, a, ta, Rt.L(4n), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m)], m, Se.exp.loc(h, 4n, [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m)], Sv.Val.word(Fl.Val.con{a, rest}, m), {==}), h4), +w5 => +a5 =>
          Ra.let(x, n, h, Rt.Tail(Rt.L(4n)), Dp.Apply.test(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m), w5], Re.Tree.of(rest), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, r), Ra.tail(rest, x, fine, h, live, a, ta, Rt.L(4n), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m), w5], m, Se.exp.loc(h, 4n, [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m), w5], Sv.Val.word(Fl.Val.con{a, rest}, m), {==}), h4), +w6 => +a6 =>
            Tk.word(h, rest, w6 => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Dp.Apply.test(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk, w3, Sv.Val.word(Fl.Val.con{a, rest}, m), w5, w6], Ss.Here.state(h), Ss.Fix.fs(x))), w6, a6, +l => +h6 =>
              Ra.fin(rest, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), w3, Sv.Val.word(Fl.Val.con{a, rest}, m), w5, l, a3, a5, K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), ot), or, h6, rest.term(rest, or))))))))

def some(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +a: Fl.Val, +rest: Fl.Val, +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j)), +o2: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, fs}, [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), wk], h}
  Dp.choose(run, 1n, Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, Fl.Val.con{a, rest}}, j), False{}, Nt.Test.nil{}, Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Dp.Apply.open(t), {==}, {==}, open(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a, rest, j, h2, o2))

# No argument
# -----------

def give.rank(+v: Fl.Val, fs: List<&2, Fl.Frame>) -> Gc.Lt(Rd.Call.rank(Ss.Give.call(v, fs)), 2n):
  match fs:
    case Nil{}: {==}
    case Con{Fl.Frame{_, _}, _}: {==}

def give.words(+t: Bool, +v: Fl.Val, fs: List<&2, Fl.Frame>) -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs)), Nat.add(Nu.n17(), Rd.Call.words(Ss.Call.apply{t, v, Fl.Val.nil{}, fs}))):
  match fs:
    case Nil{}: Sh.le.up(Nu.n17(), Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{}))))
    case Con{Fl.Frame{+f, +vs}, +rest}: Sh.le.up(Nu.n17(), Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest}))))

def none(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], h}
  Dp.choose(run, 1n, Nt.Wd.nil{}, True{}, Nt.Test.nil{}, Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Dp.Apply.open(t), {==}, {==},
    Rk.pass(x, n, Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, Ss.Give.call(v, fs), Nt.Ins.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(2n)), [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], Ss.Here.state(h), Ss.Fix.fs(x)), Rk.give.step(Ss.Fix.bs(x), v, fs), Inl{{==}}, give.rank(v, fs), _ => give.words(t, v, fs),
      Mk.give(fs, x, fine, n, v, Rt.L(0n), Rt.L(2n), [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, Se.exp.loc(h, 0n, [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], Sv.Val.word(v, i), {==}), h1, o1, gf, Tl.give.term(v, fs, term), wk, Se.exp.loc(h, 2n, [Sv.Val.word(v, i), Nt.Wd.nil{}, wk], wk, {==}), hk)))

# Every list
# ----------

def tail.of(b: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{Fl.Val.lab{q0}, b}), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, b}, j)), +o2: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{q0}, b}, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, b}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Fv.val.at.f(12n, Fl.Step, b, u => Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, u}, fs}), _ => Fl.Step.wrong{},
    u => st => @+h20: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{Fl.Val.lab{q0}, u}), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, u}, j)) -> @+o20: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{q0}, u}, Re.Place.value{})) -> {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, u}, fs}) == st : Fl.Step} -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, u}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, u}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))),
    +u => _ => _ => ew => Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, u}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, u}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), ew), {==},
    +a1 => +b1 => +h20 => +o20 => _ => some(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a1, b1, j, h20, o20))(h2, o2, {==})

def head.of(c: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +b: Fl.Val, +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{c, b}), Sv.Val.word(Fl.Val.con{c, b}, j)), +o2: Ss.T(Re.Val.is_good(Fl.Val.con{c, b}, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{c, b}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{c, b}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Fv.val.at.f(0n, Fl.Step, c, u => Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Fl.Val.con{u, b}, fs}), _ => Fl.Step.wrong{},
    u => st => @+h20: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{u, b}), Sv.Val.word(Fl.Val.con{u, b}, j)) -> @+o20: Ss.T(Re.Val.is_good(Fl.Val.con{u, b}, Re.Place.value{})) -> {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, Fl.Val.con{u, b}, fs}) == st : Fl.Step} -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{u, b}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{u, b}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))),
    +u => _ => _ => ew => Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{u, b}, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(Fl.Val.con{u, b}, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), ew), {==},
    +k1 => +h20 => +o20 => _ => tail.of(b, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, k1, j, h20, o20))(h2, o2, {==})

def code(u: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(u), Sv.Val.word(u, j)), +o2: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Fv.val.at.f2(11n, 12n, Fl.Step, u, w => Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, w, fs}), _ => Fl.Step.wrong{},
    w => st => @+h20: Ss.Here.holds(h, Re.Tree.of(w), Sv.Val.word(w, j)) -> @+o20: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> {Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{t, v, w, fs}) == st : Fl.Step} -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, w, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(w, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))),
    +w => _ => _ => ew => Rk.wrong(x, n, Ss.Call.apply{t, v, w, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), Sv.Val.word(w, j), wk], Ss.Here.state(h), Ss.Fix.fs(x)), ew), {==},
    _ => _ => _ => none(t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf),
    +a1 => +b1 => +h20 => +o20 => _ => head.of(a1, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, b1, j, h20, o20))(h2, o2, {==})

# LAW: the code of Rt.apply on the words of the call
def body(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.apply{t, v, u, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.apply{t, v, u, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +g3 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), Re.Frames.are_good(fs), good)
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3)
  Tk.three(h, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), l, Ss.Here.state(h), Ss.Fix.fs(x))), all, +w1 => +w2 => +wk => +a1 => +a2 => +hk =>
    Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [w, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
      Tk.word(h, u, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), [Sv.Val.word(v, i), w, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w2, a2, +j => +h2 =>
        code(u, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Val.is_good(u, Re.Place.value{}), Re.Frames.are_good(fs), good), j, h2, K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Val.is_good(u, Re.Place.value{}), g3)))))
