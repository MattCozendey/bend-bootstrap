# selection: Rt.apply does what Flow does, whole
# ==============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ./sim_rapply.bend as Ra
import ./rt_kit.bend as Srt_kit
import ./terms.bend as Te


# Every list
# ----------

def word.con(q0: List<&2, Word(8n)>, b: Fl.Val, j: Sv.Ad) -> Nt.Wd:
  Sv.Val.word(Fl.Val.con{Fl.Val.lab{q0}, b}, j)

def let.L(+t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Te.If1.L(t)}}

def let.Head(+t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Head(Rt.L(1n)), Nt.Ins.let{Rt.Tail(Rt.L(1n)), Nt.Ins.let{Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Te.If1.L(t)}}}}

def If1.nil(+t: Bool) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Nt.Ins.let{Rt.Head(Rt.L(1n)), Nt.Ins.let{Rt.Tail(Rt.L(1n)), Nt.Ins.let{Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Te.If1.L(t)}}}})

def run.con(n: Nat, t: Bool, v: Fl.Val, i: Sv.Ad, a1: Fl.Val, b1: Fl.Val, j: Sv.Ad, wk: Nt.Wd, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, If1.nil(t), [Sv.Val.word(v, i), Sv.word.con(a1, b1, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))

def run.word(n: Nat, t: Bool, v: Fl.Val, i: Sv.Ad, q0: List<&2, Word(8n)>, b: Fl.Val, j: Sv.Ad, wk: Nt.Wd, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, If1.nil(t), [Sv.Val.word(v, i), word.con(q0, b, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))

def run.nil(n: Nat, t: Bool, v: Fl.Val, i: Sv.Ad, u: Fl.Val, j: Sv.Ad, wk: Nt.Wd, h: Ss.Here, x: Ss.Fix) -> Nt.Res:
  Nt.Ins.run(n, If1.nil(t), [Sv.Val.word(v, i), Sv.Val.word(u, j), wk], Ss.Here.state(h), Ss.Fix.fs(x))

def tail.of(b: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +q0: List<&2, Word(8n)>, +j: Sv.Ad, +h2: Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{Fl.Val.lab{q0}, b}), word.con(q0, b, j)), +o2: K.Yes(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{q0}, b}, Re.Place.value{}))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x)):
  match b:
    case Fl.Val.lab{+k1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.rfl{}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.opq{}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.ctor{+k1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.nat{+n1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.u32{+u1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.word{+n1, +w1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.odd{+k1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.fun{+f1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.exp{+f1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.nil{}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{Fl.Val.lab{q0}, b}, fs}, run.word(n, t, v, i, q0, b, j, wk, h, x), {==})
    case Fl.Val.con{+a1, +b1}:
      -t9 = Ss.Here.state(h)
      +t8 = Fl.Val.is_term(a1)
      +t6 = Re.is_good.value(a1)
      +t5: Fl.Val = Fl.Val.con{a1, b1}
      +t3 = Sv.Val.word(v, i)
      +t2: Ss.Call = Ss.Call.apply{t, v, Te.con.lab(q0, a1, b1), fs}
      +t1 = Sv.Val.word(Te.con.lab(q0, a1, b1), j)
      +t7 = Srt_kit.exp.loc(h, 1n, [t3, t1, wk], t1, {==})
      Rk.same(x, n, t2, Nt.Ins.run(n, If1.nil(t), [t3, t1, wk], t9, Ss.Fix.fs(x)), Nt.Ins.run(n, let.Head(t), [t3, t1, wk], t9, Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), let.Head(t), [t3, t1, wk], h, Ss.Fix.fs(x), t1, t7, {==}), (+oc = {K.and.r(Fl.Val.is_term(Fl.Val.lab{q0}) && Re.Val.is_good(Fl.Val.lab{q0}, Re.Place.value{}), Re.Val.is_good(t5, Re.Place.value{}), o2) : K.Yes(Re.Val.is_good(t5, Re.Place.value{}))}; +ot = K.and.l(t8 && t6, Re.is_good.value(b1), oc); +or = K.and.r(t8 && t6, Re.is_good.value(b1), oc); +ta = K.and.l(t8, t6, ot); Ra.let(x, n, h, Rt.Head(Rt.L(1n)), Nt.Ins.let{Rt.Tail(Rt.L(1n)), let.L(t)}, [t3, t1, wk], Gc.Tree.leaf{Nt.Wd.lab{q0}}, r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, r), Ra.head(t5, x, fine, h, live, Fl.Val.lab{q0}, {==}, Rt.L(1n), [t3, t1, wk], j, t7, h2), +w3 => a3 => Ra.let(x, n, h, Rt.Tail(Rt.L(1n)), let.L(t), [t3, t1, wk, w3], Re.Tree.of(t5), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, r), Ra.tail(t5, x, fine, h, live, Fl.Val.lab{q0}, {==}, Rt.L(1n), [t3, t1, wk, w3], j, Srt_kit.exp.loc(h, 1n, [t3, t1, wk, w3], t1, {==}), h2), +w4 => a4 => Tk.word(h, t5, w4 => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, Nt.Ins.run(n, let.L(t), [t3, t1, wk, w3, w4], t9, Ss.Fix.fs(x))), w4, a4, +m => +h4 => (+t4 = Sv.word.con(a1, b1, m); Ra.let(x, n, h, Rt.Head(Rt.L(4n)), Nt.Ins.let{Rt.Tail(Rt.L(4n)), Te.If1.nil(t)}, [t3, t1, wk, w3, t4], Re.Tree.of(a1), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, r), Ra.head(b1, x, fine, h, live, a1, ta, Rt.L(4n), [t3, t1, wk, w3, t4], m, Srt_kit.exp.loc(h, 4n, [t3, t1, wk, w3, t4], t4, {==}), h4), +w5 => a5 => Ra.let(x, n, h, Rt.Tail(Rt.L(4n)), Te.If1.nil(t), [t3, t1, wk, w3, t4, w5], Re.Tree.of(b1), r => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, r), Ra.tail(b1, x, fine, h, live, a1, ta, Rt.L(4n), [t3, t1, wk, w3, t4, w5], m, Srt_kit.exp.loc(h, 4n, [t3, t1, wk, w3, t4, w5], t4, {==}), h4), +w6 => a6 => Tk.word(h, b1, w6 => Rd.Round(x, Sn.Code.steps(x), 1n, n, t2, Nt.Ins.run(n, Te.If1.nil(t), [t3, t1, wk, w3, t4, w5, w6], t9, Ss.Fix.fs(x))), w6, a6, l => h6 => Ra.fin(b1, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, q0, a1, t1, w3, t4, w5, l, a3, a5, K.and.r(t8, t6, ot), or, h6, {\{Fl.Val.lab: _ => o3 => {==}; \{Fl.Val.rfl: o3 => {==}; \{Fl.Val.opq: o3 => {==}; \{Fl.Val.tup: _ => _ => _ => o3 => {==}; \{Fl.Val.ctor: _ => _ => o3 => {==}; \{Fl.Val.nat: _ => o3 => {==}; \{Fl.Val.u32: _ => o3 => {==}; \{Fl.Val.word: _ => _ => o3 => {==}; \{Fl.Val.odd: _ => o3 => {==}; \{Fl.Val.fun: _ => _ => o3 => {==}; \{Fl.Val.exp: _ => _ => o3 => {==}; \{Fl.Val.nil: o3 => {==}; \{Fl.Val.con: +a12 => b12 => o3 => K.and.l(Fl.Val.is_term(a12), Re.is_good.value(a12), K.and.l(Fl.Val.is_term(a12) && Re.is_good.value(a12), Re.is_good.value(b12), o3)); \{}}}}}}}}}}}}}} : @rest2: Fl.Val -> @+o3: K.Yes(Re.is_good.value(rest2)) -> K.Yes(Ra.Rest.term(rest2))}(b1, or)))))))))))

def code(u: Fl.Val, +t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +i: Sv.Ad, +wk: Nt.Wd, +h1: Sv.holds.of(h, v, i), +hk: Ss.holds.tree(h, fs, wk), +term: K.Yes(Fl.Val.is_term(v)), +o1: K.Yes(Re.is_good.value(v)), +gf: K.Yes(Re.Frames.are_good(fs)), +j: Sv.Ad, +h2: Sv.holds.of(h, u, j), +o2: K.Yes(Re.is_good.value(u))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x)):
  match u:
    case Fl.Val.lab{+k1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.rfl{}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.opq{}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.ctor{+k1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.nat{+n1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.u32{+u1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.word{+n1, +w1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.odd{+k1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.fun{+f1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.exp{+f1, +vs1}:
      Rk.wrong(x, n, Ss.Call.apply{t, v, u, fs}, run.nil(n, t, v, i, u, j, wk, h, x), {==})
    case Fl.Val.nil{}:
      +t1 = Sv.Val.word(v, i)
      +t2 = Nt.Ins.run(n, Sl.Ins.give(Rt.L(0n), Rt.L(2n)), [t1, Nt.Wd.nil{}, wk], Ss.Here.state(h), Ss.Fix.fs(x))
      Rk.same(x, n, Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, Nt.Ins.run(n, If1.nil(t), [t1, Nt.Wd.nil{}, wk], Ss.Here.state(h), Ss.Fix.fs(x)), t2, St.run.one(n, True{}, Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), let.Head(t), [t1, Nt.Wd.nil{}, wk], h, Ss.Fix.fs(x), Nt.Wd.nil{}, Srt_kit.exp.loc(h, 1n, [t1, Nt.Wd.nil{}, wk], Nt.Wd.nil{}, {==}), {==}), Rk.pass(x, n, Ss.Call.apply{t, v, Fl.Val.nil{}, fs}, Ss.Give.call(v, fs), t2, Rk.give.step(Ss.Fix.bs(x), v, fs), {\{Nil: {==}; \{Con: \{Fl.Frame: _ => _ => _ => {==}; \{}}; \{}}} : @fs2: List<&2, Fl.Frame> -> Gc.Lt(Rd.Call.rank(Ss.Give.call(v, fs2)), 2n)}(fs), _ => {\{Nil: L.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})))); \{Con: \{Fl.Frame: f => vs => rest => L.le.up(17n, Gc.Tree.words(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, rest})))); \{}}; \{}}} : @fs3: List<&2, Fl.Frame> -> Gc.Le(Rd.Call.words(Ss.Give.call(v, fs3)), Nat.add(17n, Rd.Call.words(Ss.Call.apply{t, v, Fl.Val.nil{}, fs3})))}(fs), Mk.give(fs, x, fine, n, v, Rt.L(0n), Rt.L(2n), [t1, Nt.Wd.nil{}, wk], h, (live, Sh.room.less(h, 0n, 3n, room)), i, Srt_kit.exp.loc(h, 0n, [t1, Nt.Wd.nil{}, wk], t1, {==}), h1, o1, gf, Tl.give.term(v, fs, term), wk, Srt_kit.exp.loc(h, 2n, [t1, Nt.Wd.nil{}, wk], wk, {==}), hk)))
    case Fl.Val.con{+a1, +b1}:
      match a1:
        case Fl.Val.lab{+k12}:
          tail.of(b1, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, term, o1, gf, k12, j, h2, o2)
        case Fl.Val.rfl{}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.opq{}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.tup{+q12, +a12, +b2}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.ctor{+k12, +vs12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.nat{+n12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.u32{+u12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.word{+n12, +w12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.odd{+k12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.fun{+f12, +vs12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.exp{+f12, +vs12}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.nil{}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})
        case Fl.Val.con{+a12, +b2}:
          Rk.wrong(x, n, Ss.Call.apply{t, v, Fl.Val.con{a1, b1}, fs}, run.con(n, t, v, i, a1, b1, j, wk, h, x), {==})

# LAW: the code of Rt.apply on the words of the call
def body(+t: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +u: Fl.Val, +fs: List<&2, Fl.Frame>, +good: K.Yes(Ss.Call.is_good(Ss.Call.apply{t, v, u, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 3n), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.apply{t, v, u, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, If1.nil(t), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +t3 = Re.is_good.value(u)
  +t2 = Fl.Val.is_term(v)
  +t1 = Re.is_good.value(v)
  +g3 = K.and.l(t2 && t1 && t3, Re.Frames.are_good(fs), good)
  +g2 = K.and.l(t2 && t1, t3, g3)
  Tk.three(h, Re.Tree.of(v), Re.Tree.of(u), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, If1.nil(t), l, Ss.Here.state(h), Ss.Fix.fs(x))), all, w1 => +w2 => +wk => a1 => a2 => +hk =>
    Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, If1.nil(t), [w, w2, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
      Tk.word(h, u, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, If1.nil(t), [Sv.Val.word(v, i), w, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w2, a2, j => +h2 =>
        code(u, t, x, fine, n, v, fs, h, live, room, i, wk, h1, hk, K.and.l(t2, t1, g2), K.and.r(t2, t1, g2), K.and.r(t2 && t1 && t3, Re.Frames.are_good(fs), good), j, h2, K.and.r(t2 && t1, t3, g3)))))
