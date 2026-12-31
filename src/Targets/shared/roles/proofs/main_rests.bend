# roles: from the end of a row to the next call of a main
# =======================================================
#
# What Fun.act, Fun.resume, Fun.settle, Fun.answer and Fun.join do, said with the relation of state.bend. Some facts are asked
# for that it does not have yet, and that the role is one of the program of the run (Same): the numbers of main are at most Ask.most() (Loose), an offer waits for the frame on top, and
# the call that goes on has this frame as its last word (Sure).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg

# What is asked and what comes out
# --------------------------------

def Here.mem(h: Ss.Here) -> T.Mem():
  match h:
    case Ss.Here{m, _, _, _, _}: m

# the frame on top waits for an offer
def Top(rs: List<&2, St.Row>) -> Data:
  match rs:
    case Con{St.Row{_, Some{_}}, _}: Unit
    case Con{St.Row{_, None{}}, _}: Empty
    case Nil{}: Empty

def top.of(rs: List<&2, St.Row>, h: St.Rows.are_offered(rs)) -> Top(rs):
  match rs h:
    case Con{St.Row{_, Some{St.Held{_, _, _, _, _}}}, _} _: Unit{}
    case Con{St.Row{_, None{}}, _} h: K.ff(Empty, h)
    case Nil{} h: K.ff(Empty, h)

def cut.fun(d: Bool, +vs: Fl.Val, +a: Bool, e: Ss.T(Bool.not(d)), g: Ss.T(Ss.Val.is_con(vs) && a)) -> Ss.T(Bool.not(d) && Ss.Val.is_con(vs)):
  match d:
    case False{}: K.and.l(Ss.Val.is_con(vs), a, g)
    case True{}: e

# FACT: a call that an offer can come at has its frames in the last word
def cut.of(c: Ss.Call, +fs: List<&2, Fl.Frame>, e: Ss.T(St.Call.ends_with_frames(c)), g: Ss.T(Ss.Call.is_good(St.Call.on(c, fs)))) -> Ss.T(Mg.Call.is_cut(c)):
  match c e g:
    case Ss.Call.done{_} e _: e
    case Ss.Call.block{_, Fl.Way.run{}, _, _} _ _: {==}
    case Ss.Call.block{_, Fl.Way.fun{+d}, +vs, _} e g: cut.fun(d, vs, Re.Val.is_good(vs, Re.Place.held{}), e, K.and.l(Ss.Val.is_con(vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))
    case Ss.Call.block{_, Fl.Way.exp{}, _, _} _ _: {==}
    case Ss.Call.block{_, Fl.Way.frame{}, _, _} e _: e
    case Ss.Call.eval{_, _} _ _: {==}
    case Ss.Call.apply{_, _, _, _} _ _: {==}
    case Ss.Call.call{_, _, _, _, _} _ _: {==}

# Main.rests (state.bend) without what it says of the talk: the commands of the row have changed that. t: the talk after them
def Main.still(r: St.Role, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +sl, +cs, +q}:
      Gc.And(St.Rest.is_at(s, run, p, rs), Gc.And(Gc.And(St.Rest.fine(b, s, rs), St.Rows.fine(cs, run, rs)), Gc.And(St.Main.keeps(St.Role{x, gs, b, sl, cs, q}, rs, t, h),
        Gc.And(St.Low.at(h, Ma.Rest.at(), St.Rest.number(s)), Gc.And(Ss.Here.live(x, h), St.Next.holds(h, St.Rest.tree(b, s, rs)))))))

def still.of(r: St.Role, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +s: St.Rest, +rs: List<&2, St.Row>, +h: Ss.Here, k: St.Main.rests(r, run, t, p, s, rs, h)) -> Main.still(r, run, t, p, s, rs, h):
  match r k:
    case St.Role{_, _, _, _, _, _} Tuple{_, k}: k

def Funs.of(r: St.Role) -> R.Funs():
  match r:
    case St.Role{_, gs, _, _, _, _}: gs

# the run z, with u steps left, is at the call n of the program
def Main.goes(+r: St.Role, +run: Ro.Run, +p: St.Place, +n: St.Now, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(T.Mem(), ws => Hp.Ex(Ss.Here, h => Gc.And({z == Ss.Go.run(u, o, ws, Ss.Here.state(h), Funs.of(r)) : Nt.Res}, Gc.And(St.Main.runs(r, run, p, n, rs, t, o, ws, h), Mm.Loose(Here.mem(h)))))))

# Parts of the relation
# ---------------------

def has.same(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, h: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(t, ms, ss, n):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{g, Tuple{w, Tuple{k, more}}}:
      (g, (w, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)}, e, k), more)))

def free.of(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), l: Mm.Loose(m)) -> St.Free.at(Ss.Here{m, r, g, new, old}):
  match l:
    case Tuple{+d, Tuple{+c, Tuple{+k, Tuple{Tuple{e1, h1}, Tuple{Tuple{e2, h2}, Tuple{e3, h3}}}}}}:
      (d, (c, (k, ((e1, (e2, e3)), (h1, (h2, h3))))))

# what is known of the heap after the code, and what main keeps there
def keeps.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +rs: List<&2, St.Row>, +t: Ro.Talk,
  +loose: Mm.Loose(m), +tb: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +fo: St.Floor.at(Ss.Here{m, r, g, new, old})) -> St.Main.keeps(St.Role{x, gs, b, Sl2.Slots{a, c}, cs, q}, rs, t, Ss.Here{m, r, g, new, old}):
  (free.of(m, r, g, new, old, loose), (ss, ((xs, tb), (has, fo))))

# an offered call goes on
# -----------------------

def under.top(rs: List<&2, St.Row>, +b: Nat, h: Top(rs)) -> Hp.Ex(Nt.Fn, g => Gc.And({St.Maybe.tree(St.Rows.cut(rs)) == Re.Tree.of(St.Fun.val(g)) : Gc.Tree},
  {St.Rows.role(b, rs) == Con{St.Join.frame(b, g), St.Rows.under(b, rs)} : List<&2, Fl.Frame>})):
  match rs h:
    case Con{St.Row{_, Some{St.Held{+g, _, _, _, _}}}, _} _: (g, ({==}, {==}))
    case Con{St.Row{+f, None{}}, +rest} h: Empty.absurd(Hp.Ex(Nt.Fn, g => Gc.And({Gc.Tree.nil{} == Re.Tree.of(St.Fun.val(g)) : Gc.Tree}, {Con{f, St.Rows.role(b, rest)} == Con{St.Join.frame(b, g), Con{f, St.Rows.role(b, rest)}} : List<&2, Fl.Frame>})), h)
    case Nil{} h: Empty.absurd(Hp.Ex(Nt.Fn, g => Gc.And({Gc.Tree.nil{} == Re.Tree.of(St.Fun.val(g)) : Gc.Tree}, {Nil{} == [St.Join.frame(b, g)] : List<&2, Fl.Frame>})), h)

# the cell in Reg.next, with the words of the call and the frame apart
def offered.tree(+b: Nat, +c: Ss.Call, +rs: List<&2, St.Row>, +g: Nt.Fn, +cut: Ss.T(Mg.Call.is_cut(c)), +eg: {St.Maybe.tree(St.Rows.cut(rs)) == Re.Tree.of(St.Fun.val(g)) : Gc.Tree}) ->
  {St.Rest.tree(b, St.Rest.offered{c}, rs) == Mg.Kept(3n+Gc.Tree.count(Mg.Call.init(c)), Ss.Call.fn(c), Re.Tree.of(St.Fun.val(g)), Mg.Call.init(c), Re.Frames.tree(St.Rows.under(b, rs))) : Gc.Tree}:
  +js = {Mg.Call.init(c) : Gc.Tree}
  +kt = {Re.Frames.tree(St.Rows.under(b, rs)) : Gc.Tree}
  +to = {Mg.Kept(3n+Gc.Tree.count(js), Ss.Call.fn(c), Re.Tree.of(St.Fun.val(g)), js, kt) : Gc.Tree}
  %Equal.sym(Gc.Tree, St.Maybe.tree(St.Rows.cut(rs)), Re.Tree.of(St.Fun.val(g)), eg) : {St.Kept.tree(Nt.Wd.hdr{2n+Gc.Tree.count(Ss.Call.trees(St.Call.on(c, St.Rows.under(b, rs)))), Ss.Call.fn(c)}, Gc.Tree.con{_, Ss.Call.trees(St.Call.on(c, St.Rows.under(b, rs)))}) == to : Gc.Tree}
  %Equal.sym(Gc.Tree, Ss.Call.trees(St.Call.on(c, St.Rows.under(b, rs))), Re.Trees.append(js, Mg.One(kt)), Mg.on.trees(c, St.Rows.under(b, rs), cut)) : {St.Kept.tree(Nt.Wd.hdr{2n+Gc.Tree.count(_), Ss.Call.fn(c)}, Gc.Tree.con{Re.Tree.of(St.Fun.val(g)), _}) == to : Gc.Tree}
  %Equal.sym(Nat, Gc.Tree.count(Re.Trees.append(js, Mg.One(kt))), 1n+Gc.Tree.count(js), Mc.append.one(js, kt)) : {St.Kept.tree(Nt.Wd.hdr{2n+_, Ss.Call.fn(c)}, Gc.Tree.con{Re.Tree.of(St.Fun.val(g)), Re.Trees.append(js, Mg.One(kt))}) == to : Gc.Tree}
  {==}

# a heap after Fun.act and Fun.resume, for the relation
def stays.runs(h: Ss.Here, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +run: Ro.Run, +p: St.Place, +n: St.Now, +rs: List<&2, St.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: T.Mem(),
  +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), St.Now.on(n, St.Rows.real(rs)))), +rf: St.Rows.fine(cs, run, rs), +go: Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(St.Now.on(n, St.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, St.Now.on(n, St.Rows.role(b, rs))))),
  +all: Ss.Here.all(h, Ss.Call.trees(St.Now.on(n, St.Rows.role(b, rs))), ws), +good: Ss.T(Ss.Call.is_good(St.Now.on(n, St.Rows.role(b, rs)))), +tk: St.Main.talks(t, p), k: Mg.Stays(y, q, max, a, c, ss, xs, m, h)) ->
  Gc.And(St.Main.runs(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, n, rs, t, o, ws, h), Mm.Loose(Here.mem(h))):
  match h all k:
    case Ss.Here{+n1, +r1, +g1, +new1, +old1} +all Tuple{+sd, Tuple{+loose, Tuple{+e26, Tuple{mk, Tuple{hl, e30}}}}}:
      +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
      ((at, (rf, (keeps.of(x, gs, b, cs, pg, a, c, ss, xs, n1, r1, g1, new1, old1, rs, t, loose, Ke.st.table(y, q, max, a, c, ss, xs, n1, r1, g1, new1, old1, sd), has.same(t, St.Rows.mines(rs), ss, m, n1, e26, has), Ke.st.floor(y, q, max, a, c, ss, xs, n1, r1, g1, new1, old1, sd)),
        ((mk, e30), ((go, ((Mg.here.live(y, q, max, ds, ps, a, c, ss, xs, n1, r1, g1, new1, old1, sd), En.room.of(r1, 0n, hl)), (all, good))), tk))))), loose)

# the functions of the role that main goes on with
def Linked(+b: Nat, +gs: R.Funs()) -> Data:
  Gc.And(Mg.Name(gs, Ma.Fun.act(b)), Mg.Name(gs, Ma.Fun.resume(b)))

def stand.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +a: Nat, +c: Nat, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +live: Ss.Here.live(Ss.Fix{y, q, max, ds, ps}, Ss.Here{m, r, g, new, old}), +tb: Th.Table(ss, xs, m, new, old, a, c), +fo: St.Floor.at(Ss.Here{m, r, g, new, old})) ->
  Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old):
  (Sh.live.out(y, q, max, ds, ps, m, r, g, new, old, live), (Sh.live.flats(y, q, max, ds, ps, m, r, g, new, old, live), (tb, fo)))

def acted.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +run: Ro.Run, +p: St.Place, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat,
  +k: Ss.Call, +cut: Ss.T(Mg.Call.is_cut(k)), +n: Nat, +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), St.Call.on(k, St.Rows.real(rs)))), +rf: St.Rows.fine(cs, run, rs), +good: Ss.T(Ss.Call.is_good(St.Call.on(k, St.Rows.role(b, rs)))), +tk: St.Main.talks(t, p),
  h: Mg.Acted(u, b, y, q, max, a, c, ss, xs, m, r, g, new, old, gs, Nt.Wd.hdr{n, Ss.Call.fn(k)}, Re.Trees.append(Mg.Call.init(k), Mg.One(Re.Frames.tree(St.Rows.role(b, rs)))))) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.call{k}, rs, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs))):
  match h:
    case Tuple{+kw, Tuple{+gw, Tuple{+d, Tuple{Tuple{+ws, Tuple{Tuple{e, +ze}, +all}}, st}}}}:
      +fs = {St.Rows.role(b, rs) : List<&2, Fl.Frame>}
      +hh = {Mg.Goes.here(y, m, r, g, new, old, Mg.Join.words(b, kw, gw), d) : Ss.Here}
      (ze, (Ss.Go.goto{Nt.Wd.hdr{n, Ss.Call.fn(k)}}, (ws, (hh, (e, stays.runs(hh, y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m, run, p, St.Now.call{k}, rs, t, Ss.Go.goto{Nt.Wd.hdr{n, Ss.Call.fn(k)}}, ws, has, at, rf,
        ((%Equal.sym(Nt.Fn, Ss.Call.fn(St.Call.on(k, fs)), Ss.Call.fn(k), Mg.on.fn(k, fs)) : {Some{Ss.Call.fn(k)} == Some{_} : Maybe<&2, Nt.Fn>}; {==}), {==}),
        (%Equal.sym(Gc.Tree, Ss.Call.trees(St.Call.on(k, fs)), Re.Trees.append(Mg.Call.init(k), Mg.One(Re.Frames.tree(fs))), Mg.on.trees(k, fs, cut)) : Ss.Here.all(hh, _, ws); all), good, tk, st))))))

def offered.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(),
  +run: Ro.Run, +p: St.Place, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +k: Ss.Call, +cut: Ss.T(Mg.Call.is_cut(k)), +fa: Mg.Name(gs, Ma.Fun.act(b)), +fr: Mg.Name(gs, Ma.Fun.resume(b)), +tb: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(t, St.Rows.mines(rs), ss, m),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), St.Call.on(k, St.Rows.real(rs)))), +rf: St.Rows.fine(cs, run, rs), +good: Ss.T(Ss.Call.is_good(St.Call.on(k, St.Rows.role(b, rs)))), +few: Gc.Lt(Gc.Tree.count(Ss.Call.trees(k)), 1n+Ma.Args.most()),
  +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{1n} : Nt.Wd}, +live: Ss.Here.live(Ss.Fix{y, q, max, ds, ps}, Ss.Here{m, r, g, new, old}), +next: Ah.Holds(St.Rest.tree(b, St.Rest.offered{k}, rs), m, new, old, Mk.Regs.next(r)), +room: Gc.Regs.room(r, 3n), +loose: Mm.Loose(m), +fo: St.Floor.at(Ss.Here{m, r, g, new, old}), +tk: St.Main.talks(t, p),
  top: Hp.Ex(Nt.Fn, g => Gc.And({St.Maybe.tree(St.Rows.cut(rs)) == Re.Tree.of(St.Fun.val(g)) : Gc.Tree}, {St.Rows.role(b, rs) == Con{St.Join.frame(b, g), St.Rows.under(b, rs)} : List<&2, Fl.Frame>}))) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.call{k}, rs, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, R.St(m, r, g), gs))):
  match top:
    case Tuple{+gf, Tuple{+eg, +er}}:
      +js = {Mg.Call.init(k) : Gc.Tree}
      +n = {3n+Gc.Tree.count(js) : Nat}
      +gt = {Re.Tree.of(St.Fun.val(gf)) : Gc.Tree}
      +kt = {Re.Frames.tree(St.Rows.under(b, rs)) : Gc.Tree}
      acted.goes(y, q, max, ds, ps, gs, b, a, c, cs, pg, ss, xs, m, r, g, new, old, run, p, rs, t, u, k, cut, n, has, at, rf, good, tk,
        (%Equal.sym(List<&2, Fl.Frame>, St.Rows.role(b, rs), Con{St.Join.frame(b, gf), St.Rows.under(b, rs)}, er) : Mg.Acted(u, b, y, q, max, a, c, ss, xs, m, r, g, new, old, gs, Nt.Wd.hdr{n, Ss.Call.fn(k)}, Re.Trees.append(js, Mg.One(Re.Frames.tree(_))));
          Mg.act.offered(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, stand.of(y, q, max, ds, ps, a, c, ss, xs, m, r, g, new, old, live, tb, fo), b, gs, fa, fr, js, Mg.init.values(k), Ss.Call.fn(k), gt, Sp.tree.value(St.Fun.val(gf)), kt, Sp.frames.value(St.Rows.under(b, rs)), Mg.init.few(k, cut, few),
            (%offered.tree(b, k, rs, gf, cut, eg) : Ah.Holds(_, m, new, old, Mk.Regs.next(r)); next), En.room.to(r, 3n, room), e30, loose, u)))

# the role is one of the program of the run
def Same(run: Ro.Run, +pg: Fs.Prog) -> Data:
  match run:
    case Ro.Run{q, _, _, _}: {q == pg : Fs.Prog}

def offered.at(run: Ro.Run, +pg: Fs.Prog, +p: St.Place, +k: Ss.Call, +rs: List<&2, St.Row>, same: Same(run, pg), at: St.Rest.is_at(St.Rest.offered{k}, run, p, rs)) -> St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), St.Call.on(k, St.Rows.real(rs)))):
  match run same at:
    case Ro.Run{+q, +y, +i, +us} e +at:
      %e : St.Run.at(Ro.Run{q, y, i, us}, p, Ss.Call.step(Fs.Prog.blocks(_), St.Call.on(k, St.Rows.real(rs))))
      at

def Slots.fine(x: Ss.Fix, sl: Sl2.Slots) -> Data:
  match x sl:
    case Ss.Fix{+y, _, _, _, _} Sl2.Slots{+a, +c}: Ke.Slots.in(y, a, c)

# FACT b: after the commands of a row, the call that waited for its offer goes on, in 2 steps. u: the steps left
def offered(x: Ss.Fix, +gs: R.Funs(), +b: Nat, sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +k: Ss.Call, +rs: List<&2, St.Row>, h: Ss.Here, linked: Linked(b, gs), fine: Ss.Fix.fine(x), in: Slots.fine(x, sl), +same: Same(run, pg),
  still: Main.still(St.Role{x, gs, b, sl, cs, pg}, run, t, p, St.Rest.offered{k}, rs, h), +tk: St.Main.talks(t, p), room: Ss.Here.room(h, 3n), loose: Mm.Loose(Here.mem(h)), +u: Nat) ->
  Gc.And({Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, Main.goes(St.Role{x, gs, b, sl, cs, pg}, run, p, St.Now.call{k}, rs, t, u, Gc.Fn.run(2n+u, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(h), gs))):
  match x sl h linked fine in still room loose:
    case Ss.Fix{+y, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} Tuple{+fa, +fr} +fine +in Tuple{+at, Tuple{Tuple{Tuple{Tuple{+off, +ends}, Tuple{+good, +few}}, +rf}, Tuple{Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, +fo}}}}, Tuple{+e30, Tuple{+live, +next}}}}} +room +loose:
      offered.with(y, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, run, p, rs, t, u, k, cut.of(k, St.Rows.role(b, rs), ends, good), fa, fr, tb, has, offered.at(run, pg, p, k, rs, same, at), rf, good, few, e30, live, next, room, loose, fo, tk, under.top(rs, b, top.of(rs, off)))
