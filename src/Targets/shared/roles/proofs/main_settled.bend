# roles: a settled offer, for the relation
# ========================================
#
# Fun.settle comes from Fun.act, when the row had the answer, and from Fun.join, when it was there before. main_settle.bend has
# its code. Here is what comes out for state.bend: the frame goes on with the value of its call, or its cut does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../../../Pair/partner.bend as Pa
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./main_offerless.bend as Mt

# The cut of a frame
# ------------------
#
# The cut g of the frame fr runs on the words of the frame: the value v of the call, and the cell of fr. This cell has the
# header of fr. The slot of the next ticket still has the value y of the offer: the hook takes it. The source program is at fr.

# main keeps the offers of rs, and the value y after them
def Cut.runs(r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +y: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rs: List<&2, St.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Con{fr, St.Rows.real(rs)}))), Gc.And(St.Rows.fine(cs, run, rs),
        Gc.And(St.Cut.keeps(St.Role{x, gs, b, s, cs, q}, rs, y, t, h), Gc.And(Gc.And(Mk.Here.marked(h), St.Low.at(h, Ma.Rest.at(), 0n)), Gc.And(St.Main.talks(t, p), Gc.And({Ss.Go.fn(o) == Some{g} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(x, h),
          Gc.And(Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(v, Con{fr, St.Rows.role(b, rs)})), ws), Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{fr, St.Rows.role(b, rs)})))))))))))

def Cut.goes(+r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +y: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(T.Mem(), ws => Hp.Ex(Ss.Here, h => Gc.And({z == Ss.Go.run(u, o, ws, Ss.Here.state(h), Mr.Funs.of(r)) : Nt.Res}, Gc.And(Cut.runs(r, run, p, v, y, fr, g, rs, t, o, ws, h), Mm.Loose(Mr.Here.mem(h)))))))

# FACT c, what comes out: the frame fr, whose offer has the answer now, gets v
def Role.most(r: St.Role) -> Nat:
  match r:
    case St.Role{_, _, _, s, _, _}: Sl2.Slots.most(s)

def Over(now: Th.Now, +r: St.Role, +run: Ro.Run, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res) -> Data:
  match now:
    case Th.Now.open{}: Empty
    case Th.Now.local{}: Gc.Alt(Se.Short(u, Role.most(r), z), Mr.Main.goes(r, run, p, St.Now.give{v}, Con{St.Row{fr, None{}}, rs}, t, u, z))
    case Th.Now.value{+y}: Cut.goes(r, run, p, v, y, fr, g, rs, t, u, z)

# Values
# ------

# the call of the frame of the join is a good one, so that of the frame below is
def give.good(+b: Nat, +v: Fl.Val, fr: Fl.Frame, +g: Nt.Fn, +fs: List<&2, Fl.Frame>, +h: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{St.Join.frame(b, g), Con{fr, fs}})))) -> Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{fr, fs}))):
  match fr:
    case Fl.Frame{+f, +vs}:
      +gv = Re.Val.is_good(v, Re.Place.value{})
      +one = {Re.Val.is_good(Fl.Val.con{St.Fun.val(g), Fl.Val.nil{}}, Re.Place.held{}) : Bool}
      +fg = {Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs) : Bool}
      +hf = {K.and.r(gv && one, fg, h) : Ss.T(fg)}
      K.and.i(gv && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), K.and.i(gv, Re.Val.is_good(vs, Re.Place.held{}), K.and.l(gv, one, K.and.l(gv && one, fg, h)), K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), hf)),
        K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), hf))

# The last offer
# --------------

def Top.is(+o: Pa.Offer, +now: Th.Now, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem()) -> Data:
  Gc.And(Gc.Le(1n+Mt.len(ms), Ma.Open.most()), Gc.And({Nt.Mem.get(m, 26n) == Nt.Wd.num{2n+Mt.len(ms)} : Nt.Wd}, {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(ms))) == Some{Th.Now.seen(now)} : Maybe<&2, Th.Seen>}))

def has.top(t: Ro.Talk, +o: Pa.Offer, +now: Th.Now, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), h: Th.Main.has(t, Con{Th.Mine{o, now}, ms}, ss, m)) -> Top.is(o, now, ms, ss, m):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, few}, Tuple{e, Tuple{Tuple{s, _}, _}}}}: (few, (e, s))

def top.slot(-o: Pa.Offer, -now: Th.Now, -ms: List<&2, Th.Mine>, -ss: Th.Seens(), -m: T.Mem(), h: Top.is(o, now, ms, ss, m)) -> {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(ms))) == Some{Th.Now.seen(now)} : Maybe<&2, Th.Seen>}:
  (_, (_, h)) = h
  h

def in.len(+ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), +a: Nat, +c: Nat, +tb: Th.Table(ss, xs, m, new, old, a, c), +i: Nat) -> {Nat.is_lt(i, Ts.Len(ss)) == Ke.Is.in(xs, i) : Bool}:
  %Ts.held.len(ss, xs, m, new, old, Ke.tb.held(ss, xs, m, new, old, a, c, tb)) : {Nat.is_lt(i, _) == Ke.Is.in(xs, i) : Bool}
  {==}

# the functions that settle an offer
def Linked(+b: Nat, +pays: Py.Pays, +a: Nat, +c: Nat, +gs: R.Funs()) -> Data:
  Gc.And(Mg.Name(gs, Ma.Fun.settle(b, pays, Sl2.Slots{a, c})), Se.Slots.linked(b, a, c, gs))

def local.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m2: T.Mem(), +hh: Ss.Here, +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +v: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +vw: Nt.Wd,
  +has: Th.Main.has(t, St.Rows.mines(rest), ss, m2), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}))),
  +st: Mg.Stays(y, q, max, a, c, ss, xs, m2, hh), +tk: St.Main.talks(t, p), h: Se.Settled(u, Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), hh, gs, z)) ->
  Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{v}, Con{St.Row{Fl.Frame{f, vs}, None{}}, rest}, t, u, z):
  match h:
    case Tuple{+kw, Tuple{e, +all}}:
      +o = {Ss.Go.goto{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}} : Ss.Go}
      (o, ([vw, kw], (hh, (e, Mr.stays.runs(hh, y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m2, run, p, St.Now.give{v}, Con{St.Row{Fl.Frame{f, vs}, None{}}, rest}, t, o, [vw, kw], has, at, rf, ({==}, {==}), all, good, tk, st)))))

def local.or(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m2: T.Mem(), +hh: Ss.Here, +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +v: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +vw: Nt.Wd,
  +has: Th.Main.has(t, St.Rows.mines(rest), ss, m2), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}))),
  +st: Mg.Stays(y, q, max, a, c, ss, xs, m2, hh), +tk: St.Main.talks(t, p), h: Gc.Alt(Se.Short(u, c, z), Se.Settled(u, Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), hh, gs, z))) ->
  Gc.Alt(Se.Short(u, c, z), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{v}, Con{St.Row{Fl.Frame{f, vs}, None{}}, rest}, t, u, z)):
  match h:
    case Inl{w}: Inl{w}
    case Inr{w}: Inr{local.end(y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m2, hh, run, p, rest, t, u, z, v, f, vs, vw, has, at, rf, good, st, tk, w)}

# FACT: the offer had no value
def local.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +cut: Nt.Fn, +vw: Nt.Wd, +jw: Nt.Wd, +o: Pa.Offer, +has: Th.Main.has(t, Con{Th.Mine{o, Th.Now.local{}}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)})), m, new, old, jw), +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p),
  linked: Linked(b, pays, a, c, gs), loose: Mm.Loose(m), top: Top.is(o, Th.Now.local{}, St.Rows.mines(rest), ss, m), full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))), 1n, Fl.Val.nil{}, m, new, old)) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(u, c, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs)), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{v}, Con{St.Row{Fl.Frame{f, vs}, None{}}, rest}, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs)))):
  match linked loose top full:
    case Tuple{+fs, +fl} Tuple{+d, Tuple{+cc, Tuple{+k, Tuple{Tuple{+ed, +hd}, _}}}} Tuple{+few, Tuple{+e26, _}} Tuple{+w, Tuple{+ea, _}}:
      +ms = {St.Rows.mines(rest) : List<&2, Th.Mine>}
      +n = {1n+Mt.len(ms) : Nat}
      +tb = {Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Th.Table(ss, xs, m, new, old, a, c)}
      +ss2 = {Se.Free.seens(ss, xs, n) : Th.Seens()}
      +xs2 = {Se.Free.slots(xs, n) : T.Slots()}
      +m2 = {Se.Free.mem(m, xs, a, c, n) : T.Mem()}
      +e2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 26n), Nt.Mem.get(Se.Less.mem(m, n), 26n), Nt.Wd.num{n}, Se.free.word(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, n, 26n, Mg.low.ticket()), Me.get.same(m, 26n, Nt.Wd.num{n})) : {Nt.Mem.get(m2, 26n) == Nt.Wd.num{n} : Nt.Wd}}
      +s2 = {L.snd(Ah.Keeps(Se.Less.mem(m, n), new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old), Se.free.both(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, n)) : Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old)}
      +z = {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) : Nt.Res}
      (Se.local.none(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, gs, fs, n, few, e26, w, ea, vw, jw), local.or(y, q, max, ds, ps, gs, b, a, c, cs, pg, ss2, xs2, m2, Se.Local.here(m, r, g, new, old, xs, a, c, n, pays, d), run, p, rest, t, u, z, v, f, vs, vw,
        Mt.has.free(t, o, Th.Now.local{}, ms, ss, m, m2, Ke.Is.in(xs, Se.Last(n)), in.len(ss, xs, m, new, old, a, c, tb, Se.Last(n)), {==}, e2, has), at, rf, good,
        Se.aim.stays(y, q, max, a, c, in, ss2, xs2, m2, r, g, new, old, s2, hl, Mm.Bad.dist(pays, d), Mm.bad.small(Nat.is_lt(d, Py.Pays.most(pays)), d, Py.Pays.most(pays), Mm.pays.most(pays, hp), hd, {==}), Mm.Bad.words(pays, d), Mm.bad.fits(pays, d, hp, hd),
          Equal.trans(Nt.Wd, Nt.Mem.get(m2, 30n), Nt.Mem.get(Se.Less.mem(m, n), 30n), Nt.Wd.num{0n}, Se.free.word(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, n, 30n, Mg.low.rest()), Equal.trans(Nt.Wd, Nt.Mem.get(Se.Less.mem(m, n), 30n), Nt.Mem.get(m, 30n), Nt.Wd.num{0n}, Me.get.other(m, 26n, 30n, Nt.Wd.num{n}, {==}), e30))), tk,
        Se.settle.local(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, hp, gs, fs, fl, n, few, e26, w, ea, vw, jw, u, Re.Tree.of(v), f, vs, St.Rows.role(b, rest), cut, hv, hj, d, hd, ed)))

# the heap at the cut
def cut.runs(h: Ss.Here, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +v: Fl.Val, +yv: Fl.Val, +fr: Fl.Frame, +g: Nt.Fn, +o: Ss.Go, +ws: T.Mem(),
  +has: Th.Main.has(t, St.Rows.mines(rest), ss, m), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), +sl: {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Seen{2n, yv}} : Maybe<&2, Th.Seen>}, +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest),
  +go: {Ss.Go.fn(o) == Some{g} : Maybe<&2, Nt.Fn>}, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(v, Con{fr, St.Rows.role(b, rest)})), ws), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{fr, St.Rows.role(b, rest)}))), +tk: St.Main.talks(t, p), k: Mg.Stays(y, q, max, a, c, ss, xs, m, h)) ->
  Gc.And(Cut.runs(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, yv, fr, g, rest, t, o, ws, h), Mm.Loose(Mr.Here.mem(h))):
  match h all k:
    case Ss.Here{+n1, +r1, +g1, +new1, +old1} +all Tuple{+sd, Tuple{+loose, Tuple{+e26, Tuple{mk, Tuple{hl, e30}}}}}:
      ((at, (rf, ((Mr.free.of(n1, r1, g1, new1, old1, loose), (ss, ((xs, Ke.st.table(y, q, max, a, c, ss, xs, n1, r1, g1, new1, old1, sd)), ((Mr.has.same(t, St.Rows.mines(rest), ss, m, n1, e26, has), Ke.st.floor(y, q, max, a, c, ss, xs, n1, r1, g1, new1, old1, sd)), (few, sl))))),
        ((mk, e30), (tk, (go, ((Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, n1, r1, g1, new1, old1, sd), En.room.of(r1, 0n, hl)), (all, good)))))))), loose)

def value.end(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m2: T.Mem(), +hh: Ss.Here, +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res, +v: Fl.Val, +yv: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +g: Nt.Fn, +vw: Nt.Wd,
  +has: Th.Main.has(t, St.Rows.mines(rest), ss, m2), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rest)), Ma.Open.most()), +sl: {Th.Seens.at(ss, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))) == Some{Th.Seen{2n, yv}} : Maybe<&2, Th.Seen>}, +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest),
  +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}))), +st: Mg.Stays(y, q, max, a, c, ss, xs, m2, hh), +tk: St.Main.talks(t, p), h: Se.Settled(u, Nt.Wd.fun{g}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), hh, gs, z)) ->
  Cut.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, yv, Fl.Frame{f, vs}, g, rest, t, u, z):
  match h:
    case Tuple{+kw, Tuple{e, +all}}:
      +o = {Ss.Go.goto{Nt.Wd.fun{g}} : Ss.Go}
      (o, ([vw, kw], (hh, (e, cut.runs(hh, y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m2, run, p, rest, t, v, yv, Fl.Frame{f, vs}, g, o, [vw, kw], has, few, sl, at, rf, {==}, all, good, tk, st)))))

# FACT: the offer had a value
def value.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +yv: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, +cut: Nt.Fn, +vw: Nt.Wd, +jw: Nt.Wd, +o: Pa.Offer, +has: Th.Main.has(t, Con{Th.Mine{o, Th.Now.value{yv}}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)})), m, new, old, jw), +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p),
  linked: Linked(b, pays, a, c, gs), top: Top.is(o, Th.Now.value{yv}, St.Rows.mines(rest), ss, m), full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest)))), 2n, yv, m, new, old)) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Cut.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, yv, Fl.Frame{f, vs}, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs))):
  match linked top full:
    case Tuple{+fs, _} Tuple{+few, Tuple{+e26, +sl}} Tuple{+w, Tuple{+ea, _}}:
      +ms = {St.Rows.mines(rest) : List<&2, Th.Mine>}
      +n = {1n+Mt.len(ms) : Nat}
      +m1 = {Se.Less.mem(m, n) : T.Mem()}
      +z = {Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) : Nt.Res}
      +sv = {Se.settle.value(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, pays, hp, gs, fs, n, few, e26, w, ea, vw, jw, u, Re.Tree.of(v), Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}, cut, hv, hj) : Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Se.Settled(u, Nt.Wd.fun{cut}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), Se.Aim.here(m1, r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), gs, z))}
      (L.fst({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Se.Settled(u, Nt.Wd.fun{cut}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), Se.Aim.here(m1, r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), gs, z), sv), value.end(y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m1, Se.Aim.here(m1, r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), run, p, rest, t, u, z, v, yv, f, vs, cut, vw,
        Mt.has.kept(t, o, Th.Now.value{yv}, ms, ss, m, m1, {==}, Me.get.same(m, 26n, Nt.Wd.num{n}), has), few, sl, at, rf, good,
        Se.aim.stays(y, q, max, a, c, in, ss, xs, m1, r, g, new, old, Se.less.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, n), hl, Py.Pays.work(pays), Mm.pays.work(pays, hp), Ma.Offer.words(), {==}, Equal.trans(Nt.Wd, Nt.Mem.get(m1, 30n), Nt.Mem.get(m, 30n), Nt.Wd.num{0n}, Me.get.other(m, 26n, 30n, Nt.Wd.num{n}, {==}), e30)), tk,
        L.snd({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Se.Settled(u, Nt.Wd.fun{cut}, vw, Re.Tree.of(v), Re.Frames.tree(Con{Fl.Frame{f, vs}, St.Rows.role(b, rest)}), Se.Aim.here(m1, r, g, new, old, Py.Pays.work(pays), Ma.Offer.words()), gs, z), sv)))

# FACT c: Fun.settle, for an offer that is over
def settled(now: Th.Now, fr: Fl.Frame, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old), +run: Ro.Run, +p: St.Place, +rest: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +cut: Nt.Fn, +vw: Nt.Wd, +jw: Nt.Wd, +o: Pa.Offer, +done: {Mt.Now.is_done(now) == True{} : Bool}, +has: Th.Main.has(t, Con{Th.Mine{o, now}, St.Rows.mines(rest)}, ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(v, Con{fr, St.Rows.real(rest)}))), +rf: St.Rows.fine(cs, run, rest), +good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{fr, St.Rows.role(b, rest)}))),
  +hv: Ah.Holds(Re.Tree.of(v), m, new, old, vw), +hj: Ah.Holds(Se.Join.tree(b, cut, Re.Frames.tree(Con{fr, St.Rows.role(b, rest)})), m, new, old, jw), +hl: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r)), +linked: Linked(b, pays, a, c, gs), +loose: Mm.Loose(m), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p)) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Over(now, St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, v, fr, cut, rest, t, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs))):
  match now fr done has at good hj:
    case Th.Now.open{} _ done _ _ _ _: K.ff(Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.settle(b)}, [vw, jw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Empty), done)
    case Th.Now.local{} Fl.Frame{+f, +vs} _ +has +at +good +hj:
      +top = {has.top(t, o, Th.Now.local{}, St.Rows.mines(rest), ss, m, has) : Top.is(o, Th.Now.local{}, St.Rows.mines(rest), ss, m)}
      local.with(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rest, t, u, v, f, vs, cut, vw, jw, o, has, at, rf, good, hv, hj, hl, e30, tk, linked, loose, top,
        Se.slot.full(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest))), 1n, Fl.Val.nil{}, top.slot(o, Th.Now.local{}, St.Rows.mines(rest), ss, m, top)))
    case Th.Now.value{+yv} Fl.Frame{+f, +vs} _ +has +at +good +hj:
      +top = {has.top(t, o, Th.Now.value{yv}, St.Rows.mines(rest), ss, m, has) : Top.is(o, Th.Now.value{yv}, St.Rows.mines(rest), ss, m)}
      value.with(y, q, max, ds, ps, fine, gs, b, pays, hp, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rest, t, u, v, yv, f, vs, cut, vw, jw, o, has, at, rf, good, hv, hj, hl, e30, tk, linked, top,
        Se.slot.full(ss, xs, m, new, old, a, c, Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h), Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rest))), 2n, yv, top.slot(o, Th.Now.value{yv}, St.Rows.mines(rest), ss, m, top)))
