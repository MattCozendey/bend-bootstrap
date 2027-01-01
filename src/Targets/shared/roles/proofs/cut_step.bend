# The cut of a frame, from its first code to the next call of the program
# =======================================================================
#
# A main runs the cut of the frame u, whose code is d, on the value v (Main.cuts of state.bend). LEMMA roomed: with the room for d, its code comes to the hook, and from
# there the program goes on (cut_hook.bend), or the step ends. LEMMA enter: with no room, a collection comes first, and the same cut again.
# The facts of the role are premises here (Facts). cut_law.bend has them for the main that the builder gives.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_begin.bend as Bg
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as Bo
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../cut.bend as Cu
import ../main.bend as Ma
import ../pays.bend as Py
import ../slots.bend as Sl
import ./any/fine.bend as Hv
import ./any/since.bend as Si
import ./any/sim_block.bend as Bk9
import ./any/sim_spec.bend as Ss9
import ./closed.bend as Cl
import ./collect_here.bend as He
import ./collect_pure.bend as Cp
import ./collect_role.bend as Cr
import ./cut_hook.bend as Ch
import ./cut_way.bend as Cw
import ./main_answer.bend as An
import ./main_rests.bend as Mr
import ./mark.bend as Mk
import ./state.bend as Sa
import ./steps.bend as Sb
import ./talk_held.bend as Th
import ./value_main.bend as Vm
import ./since_here.bend as Sc
import ./work_enter.bend as We

def Ws() -> Data:
  List<&2, Nt.Wd>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

# as many steps as are enough: for the code, for a collection, and for the hook
def Big(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{+x, _, _, +s, _, _}:
      Nat.add(Gc.Steps(Ss.Fix.max(x)), 9n+Sl.Slots.most(s))

# what is known of the role
def Facts(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog) -> Data:
  Gc.And(An.Hook.linked(b, Sl.Slots.of(z), gs), Gc.And(Ss.Fix.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), Gc.And(Hv.Fine(gs), Gc.And(Mr.Slots.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, Sl.Slots.of(z)), Vm.Has.hook(Fs.Prog.blocks(Fs.Prog{st, ps}))))))

# m steps are left of n, and at most k are gone, with k below 3
def Few(+k: Nat, +n: Nat, +m: Nat) -> Data:
  Gc.And(Gc.Le(k, 2n), Ch.Left(k, n, m))

# The steps
# ---------

def few.big(+a: Nat, +c: Nat, +k: Nat, +n: Nat, +m: Nat, +f: Few(k, n, m), +lt: Gc.Lt(m, 1n+a)) -> Gc.Lt(n, Nat.add(a, 9n+c)):
  (+kk, (_, +up)) = f
  K.le.lt(n, Nat.add(a, 9n+c), L.lin([a, c, k, n, m], L.P{L.C{1n}, L.V{3n}}, L.P{L.V{0n}, L.P{L.C{9n}, L.V{1n}}}, [L.F{L.V{2n}, L.C{2n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.P{L.C{1n}, L.V{0n}}}], (kk, (up, (K.lt.le(m, 1n+a, lt), Unit{}))), {==}))

def few.hook(+a: Nat, +c: Nat, +k: Nat, +kk: Gc.Le(k, 2n)) -> Gc.Le(Nat.add(1n+k, 3n+c), Nat.add(a, 9n+c)):
  L.lin([a, c, k], L.P{L.P{L.C{1n}, L.V{2n}}, L.P{L.C{3n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.C{9n}, L.V{1n}}}, [L.F{L.V{2n}, L.C{2n}}], (kk, Unit{}), {==})

def few.left(+k: Nat, +n: Nat, +m: Nat, +e: Nat, +f: Few(k, n, m), +lt: Gc.Lt(e, m), +le: Gc.Le(m, Nat.add(1n, e))) -> Ch.Left(1n+k, n, e):
  (_, (+dn, +up)) = f
  (K.le.trans(e, m, n, K.le.trans(e, 1n+e, m, L.le.up(1n, e), K.lt.le(e, m, lt)), dn), L.lin([k, n, m, e], L.V{1n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.V{2n}, L.P{L.C{1n}, L.V{3n}}}], (up, (le, Unit{})), {==}))

# The state at the hook
# ---------------------

def fits.of(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), in: Mr.Slots.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, Sl.Slots.of(z))) -> Sc.Fits(Si.Count(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), Sl.Slots.of(z)):
  (+lo, (+hi, _)) = in
  +s = Rt.Layout.start(Sl.Layout.role(z))
  +a = Rt.Layout.start(z)
  +c = U32.to_nat(Sl.Slots.count())
  +n = Nat.sub(s, 24n)
  +e = {Equal.trans(Nat, Nat.add(n, 24n), Nat.add(24n, n), s, K.add.comm(n, 24n), K.le.sub(24n, s, Si.start.low(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, fine))) : {Nat.add(n, 24n) == s : Nat}}
  (K.le.trans(39n, 40n, a, {==}, lo), (%Equal.sym(Nat, Nat.add(n, 24n), s, e) : Gc.Le(Nat.add(c, Nat.add(a, c)), _); hi))

def hook.keeps(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fits: Sc.Fits(Si.Count(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), Sl.Slots.of(z)), +rs: List<&2, Sa.Row>, +y: Fl.Val, +t: Ro.Talk, +h: Ss.Here, +h2: Ss.Here, +zero: Sa.Low.at(h, Ma.Rest.at(), 0n), +si: Si.Since(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, h, h2),
  k: Hp.Ex(Th.Seens(), ss => Gc.And(He.Keeps(Sl.Slots.of(z), ss, h), Gc.And(He.Knows(t, rs, ss, h), He.Value(rs, y, ss))))) -> Gc.And(Sa.Cut.keeps(He.Of(z, max, st, ps, gs, b, cs, q), rs, y, t, h2), Sa.Low.at(h2, Ma.Rest.at(), 0n)):
  (+ss, (kp, (has, val))) = k
  +x = {Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps} : Ss.Fix}
  +same = {Sc.same(x, Sl.Slots.of(z), h, h2, fits, si) : He.Same(He.Here.words(h), h2)}
  (He.cut.out(x, gs, b, Sl.Slots.of(z), cs, q, rs, y, t, h2, ss, Sc.keeps(x, Sl.Slots.of(z), ss, h, h2, fits, kp, si), He.knows.back(t, rs, ss, h, h2, same, has), val), He.zero.back(h, h2, zero, same))

def hook.with(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +y: Fl.Val, +rs: List<&2, Sa.Row>, +g: Fl.Frame, +o2: Ss.Go, +ws2: Ws(), +h2: Ss.Here, fine: Sa.Rows.fine(cs, Ro.Run{q, w, i, us}, rs), marked: Mk.Here.marked(h2), talks: Sa.Main.talks(t, p),
  at: Sa.Call.at(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, Cw.Hook.call(Con{g, Sa.Rows.role(b, rs)}), o2, ws2, h2), k: Gc.And(Sa.Cut.keeps(He.Of(z, max, st, ps, gs, b, cs, q), rs, y, t, h2), Sa.Low.at(h2, Ma.Rest.at(), 0n))) -> An.Hook.runs(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, y, g, rs, t, o2, ws2, h2):
  (keeps, zero) = k
  (fine, (keeps, ((marked, (zero, talks)), at)))

def hook.runs(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fits: Sc.Fits(Si.Count(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), Sl.Slots.of(z)), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +g: Fl.Frame, +o2: Ss.Go, +ws2: Ws(), +h2: Ss.Here, +si: Si.Since(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, h, h2), at: Sa.Call.at(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, Cw.Hook.call(Con{g, Sa.Rows.role(b, rs)}), o2, ws2, h2)) ->
  An.Hook.runs(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, y, g, rs, t, o2, ws2, h2):
  (_, ((_, fine), (keeps, ((marked, +zero), (talks, _))))) = main
  hook.with(z, max, st, ps, gs, b, cs, q, w, i, us, t, p, y, rs, g, o2, ws2, h2, fine, Sc.marked(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, h, h2, marked, si), talks, at, hook.keeps(z, max, st, ps, gs, b, cs, q, fits, rs, y, t, h, h2, zero, si, He.cut.in(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots.of(z), cs, q, rs, y, t, h, keeps)))

# At the next call
# ----------------

def calls.hook(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +facts: Facts(z, max, st, ps, gs, b, cs, q), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +term: Ss.T(Fl.Val.is_term(y)), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, Sa.Rows.real(rs)})), mr: Th.Mines.right(Ro.Run{q, w, i, us}, Sa.Rows.mines(rs)), +k: Nat, +n: Nat, +m: Nat, +few: Few(k, n, m), +e: Nat, +lt: Gc.Lt(e, m), +le: Gc.Le(m, Nat.add(1n, e)),
  +c: Ss.Call, +res: Nt.Res, ic: Ss9.Is.call(gs, h, Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, c, e, res), co: Cw.Comes(Fs.Prog.blocks(q), u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs), c)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res):
  (+linked, (+fine, (_, (+in, _)))) = facts
  (+at, _) = main
  (+o2, (+ws2, (+h2, (+er, (nm, (ti, (al, (gd, +si)))))))) = ic
  (+g, (+eg, (+r, (+same, (+mm, +ev))))) = co
  +x = {Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps} : Ss.Fix}
  +a = {(%eg : Sa.Call.at(x, _, o2, ws2, h2); (nm, (ti, (al, gd)))) : Sa.Call.at(x, Cw.Hook.call(Con{g, Sa.Rows.role(b, rs)}), o2, ws2, h2)}
  %Equal.sym(Nt.Res, res, Ss.Go.run(e, o2, ws2, Ss.Here.state(h2), gs), er) : Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, _)
  Ch.hooked(names, x, gs, b, Sl.Slots.of(z), cs, q, w, i, us, t, p, y, r, term, same, g, rs, o2, ws2, h2, linked, fine, in, hook.runs(z, max, st, ps, gs, b, cs, q, fits.of(z, max, st, ps, fine, in), w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, g, o2, ws2, h2, si, a), Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, Sa.Rows.real(rs)}), at, mm, ev, right, mr, 1n+k, e, n, Big(He.Of(z, max, st, ps, gs, b, cs, q)), few.hook(Gc.Steps(max), Sl.Slots.most(Sl.Slots.of(z)), k, L.fst(Gc.Le(k, 2n), Ch.Left(k, n, m), few)), few.left(k, n, m, e, few, lt, le))

def gives.up(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +n: Nat, +res: Nt.Res, h: Sb.Gives.up(res)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res):
  Inl{Inr{Inl{h}}}

# how the code of the cut ends. It is not wrong, so it comes to the hook or the step ends
def ended(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +facts: Facts(z, max, st, ps, gs, b, cs, q), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +term: Ss.T(Fl.Val.is_term(y)), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, Sa.Rows.real(rs)})), mr: Th.Mines.right(Ro.Run{q, w, i, us}, Sa.Rows.mines(rs)), +k: Nat, +n: Nat, +m: Nat, +few: Few(k, n, m),
  +c: Fl.Code, +d: Fl.Code, +cut: {Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{d} : Maybe<&2, Fl.Code>}, follow: Cw.Follow(Fs.Prog.blocks(q), Fs.Prog.blocks(Fs.Prog{st, ps}), d, u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs)), +hk: Vm.Has.hook(Fs.Prog.blocks(Fs.Prog{st, ps})), +res: Nt.Res,
  e: Ss9.Ends(gs, h, Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), 1n, m, Fl.Step.next{Fl.State{d, Fl.Val.con{v, vs}, Sa.Rows.role(b, rs)}}, res)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res):
  match e:
    case Inl{Tuple{+k2, +e2}}:
      Empty.absurd(Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res), Cw.not.wrong(Fs.Prog.blocks(q), Fs.Prog.blocks(Fs.Prog{st, ps}), d, u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs), follow, k2, e2))
    case Inr{Inl{Tuple{_, a}}}:
      gives.up(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, res, Inr{a})
    case Inr{Inr{Inl{Tuple{+eq, +lt}}}}:
      Ch.next.few(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res, eq, few.big(Gc.Steps(max), Sl.Slots.most(Sl.Slots.of(z)), k, n, m, few, lt))
    case Inr{Inr{Inr{Inl{Tuple{a, _}}}}}:
      gives.up(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, res, Inl{a})
    case Inr{Inr{Inr{Inr{Tuple{+k2, Tuple{+s, Tuple{+cl, Tuple{+e2, Tuple{Tuple{+pa, _}, Tuple{_, Tuple{+tl, Tuple{Tuple{+lt, +le}, ic}}}}}}}}}}}}:
      calls.hook(names, z, max, st, ps, gs, b, cs, q, facts, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, term, right, mr, k, n, m, few, e2, lt, le, cl, res, ic, Cw.comes(Fs.Prog.blocks(q), Fs.Prog.blocks(Fs.Prog{st, ps}), hk, c, [0n], d, u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs), cut, follow, k2, s, cl, pa, tl))

# The code of the cut
# -------------------

# the function f of the call c, with room (run.at of work_enter.bend, for another name)
def run.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +c: Ss.Call, +f: Nt.Fn, +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, f) == Some{Se.Fun.of(m0, f, Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}, +o: Ss.Go, +ws: Ws(), h: Ss.Here, +n: Nat, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>},
  +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(c), ws), +room: Ss.Here.room(h, m0)) -> {Ss.Go.run(n, o, ws, Ss.Here.state(h), gs) == Nt.Ins.run(n, c0, ws, Ss.Here.state(h), gs) : Nt.Res}:
  match h live all room:
    case Ss.Here{+m, +r, +g, +new, +old} +live +all +room:
      +n0 = Gc.Tree.count(Ss.Call.trees(c))
      +len = Cp.all.count(Ss.Call.trees(c), m, new, old, ws, all)
      Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), gs), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), gs), Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), gs), Bg.go.run(m0, o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), gs, found, len),
        We.code.at(m0, y, Bk.fine.layout(y, q, max, st, ps, fine), q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), small, gs, f, n0, c0, found, ws, len, n, room))

def asks.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +c: Ss.Call, +f: Nt.Fn, +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, f) == Some{Se.Fun.of(1n+a, f, Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}, +o: Ss.Go, +ws: Ws(), h: Ss.Here, +n: Nat, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>},
  +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(c), ws)) -> Either<&2, &2, Ss.Here.room(h, 1n+a), We.Asks(n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), Gc.Tree.count(Ss.Call.trees(c)), 1n+a, f, ws, Ss.Here.state(h), gs)>:
  match h live all:
    case Ss.Here{+m, +r, +g, +new, +old} +live +all:
      +n0 = Gc.Tree.count(Ss.Call.trees(c))
      +len = Cp.all.count(Ss.Call.trees(c), m, new, old, ws, all)
      +s = Hp.State.of(m, r, g)
      We.gate(Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), a, r, n, Ss.Go.run(n, o, ws, s, gs), n0, f, ws, s, gs, {==}, +lt =>
        (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Gc.Fn.run(n, f, ws, s, gs), Bg.go.run(1n+a, o, n, f, names, n0, c0, ws, s, gs, found, len)) : We.Asks(n, _, n0, 1n+a, f, ws, s, gs);
          We.ask.at(a, y, Bk.fine.layout(y, q, max, st, ps, fine), q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), small, gs, f, n0, c0, found, ws, len, n, lt)))

# THE CUT WITH ITS CODE. c: the code of the frame, d: that of the cut
def Coded(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +c: Fl.Code, +d: Fl.Code) -> Data:
  Gc.And({Cu.Code.cut(c, 1n+Fl.Val.length(vs), [0n], Cu.End.value{}) == Some{d} : Maybe<&2, Fl.Code>}, Gc.And(Ss.T(Fl.Code.fits(d, U32.to_nat(Fs.Room.most()))), {Nt.Fun.find(gs, Sa.Held.cut(j)) == Some{Se.Fun.of(Fl.Code.room(d), Sa.Held.cut(j), 2n, Sn.Gen.code(E.Way.gen(Fl.Way.frame{}, 1n+Fl.Val.length(vs), d)))} : Maybe<&2, Nt.Fun>}))

# LEMMA: with room. m steps are left of n
def roomed(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +facts: Facts(z, max, st, ps, gs, b, cs, q), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +c: Fl.Code, +d: Fl.Code, +coded: Coded(z, max, st, ps, gs, b, cs, q, y, u, vs, j, c, d), +term: Ss.T(Fl.Val.is_term(y)), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, Sa.Rows.real(rs)})), mr: Th.Mines.right(Ro.Run{q, w, i, us}, Sa.Rows.mines(rs)), follow: Cw.Follow(Fs.Prog.blocks(q), Fs.Prog.blocks(Fs.Prog{st, ps}), d, u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs)),
  +k: Nat, +n: Nat, +m: Nat, +few: Few(k, n, m), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +room: Ss.Here.room(h, Fl.Code.room(d))) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(m, o, ws, Ss.Here.state(h), gs)):
  (_, (+fine, (+ag, (_, +hk)))) = facts
  (+cut, (+fits, +found)) = coded
  (_, (_, (_, (_, (_, (+nm, ((+live, _), (+all, +good)))))))) = main
  +gv = K.and.l(Re.Val.is_good(Fl.Val.con{v, vs}, Re.Place.held{}), Re.Frames.are_good(Sa.Rows.role(b, rs)), good)
  +gf = K.and.r(Re.Val.is_good(Fl.Val.con{v, vs}, Re.Place.held{}), Re.Frames.are_good(Sa.Rows.role(b, rs)), good)
  +x = {Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps} : Ss.Fix}
  %Equal.sym(Nt.Res, Ss.Go.run(m, o, ws, Ss.Here.state(h), gs), Nt.Ins.run(m, Sn.Gen.code(E.Way.gen(Fl.Way.frame{}, 1n+Fl.Val.length(vs), d)), ws, Ss.Here.state(h), gs), run.at(Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps, gs, fine, Ss.Give.call(v, Con{Fl.Frame{u, vs}, Sa.Rows.role(b, rs)}), Sa.Held.cut(j), Fl.Code.room(d), Bk.small(d, fits), Sn.Gen.code(E.Way.gen(Fl.Way.frame{}, 1n+Fl.Val.length(vs), d)), found, o, ws, h, m, nm, live, all, room)) : Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, _)
  ended(names, z, max, st, ps, gs, b, cs, q, facts, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, term, right, mr, k, n, m, few, c, d, cut, follow, hk, Nt.Ins.run(m, Sn.Gen.code(E.Way.gen(Fl.Way.frame{}, 1n+Fl.Val.length(vs), d)), ws, Ss.Here.state(h), gs),
    Bk9.plain.body(gs, ag, x, fine, U32.to_nat(Fs.Room.most()), Fl.Way.frame{}, Fl.Val.con{v, vs}, Sa.Rows.role(b, rs), u, gf, gv, {==}, d, fits, m, h, ws, live, room, all))

# Its room
# --------

# what goes on when the function has its room of a words
def Body(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +n: Nat, +a: Nat) -> Type:
  @+k: Nat -> @+m: Nat -> @+few: Few(k, n, m) -> @+o: Ss.Go -> @+ws: Ws() -> @+h: Ss.Here -> Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h) -> Ss.Here.room(h, a) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(m, o, ws, Ss.Here.state(h), gs))

def after(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +e: Nat, +a: Nat, body: Body(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, 1n+e, a), +res: Nt.Res, k: He.Asked(o2 => ws2 => h2 => Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o2, ws2, h2), max, gs, Sa.Held.cut(j), a, e, res)) ->
  Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), 1n+e, res):
  match k:
    case Inl{Tuple{+eq, +lt}}:
      Ch.next.few(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), 1n+e, res, eq, few.big(Gc.Steps(max), Sl.Slots.most(Sl.Slots.of(z)), 1n, 1n+e, e, ({==}, (L.le.up(1n, e), K.le.refl(1n+e))), K.lt.le.lt(e, Gc.Steps(max), 1n+Gc.Steps(max), lt, L.le.up(1n, Gc.Steps(max)))))
    case Inr{Inl{m}}:
      gives.up(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, 1n+e, res, Inl{m})
    case Inr{Inr{Tuple{+m, Tuple{+ws2, Tuple{+h2, Tuple{+em, Tuple{+er, Tuple{+room, +main}}}}}}}}:
      %Equal.sym(Nt.Res, res, Ss.Go.run(m, Ss.Go.goto{Nt.Wd.hdr{0n, Sa.Held.cut(j)}}, ws2, Ss.Here.state(h2), gs), er) : Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), 1n+e, _)
      body(2n)(m)(({==}, (%Equal.sym(Nat, e, 1n+m, em) : Ch.Left(2n, 1n+_, m); (L.le.up(2n, m), K.le.refl(2n+m)))))(Ss.Go.goto{Nt.Wd.hdr{0n, Sa.Held.cut(j)}})(ws2)(h2)(main)(room)

def asked(n: Nat, +names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +asks: He.Asks(z, pays, b, gs), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +a: Nat, +small: Gc.Le(a, U32.to_nat(Gc.Ask.most())), body: Body(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, a), +res: Nt.Res, q0: We.Asks(n, res, 2n, a, Sa.Held.cut(j), ws, Ss.Here.state(h), gs)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, res):
  match n body q0:
    case 0n _ +e:
      Ch.next.few(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), 0n, res, e, few.big(Gc.Steps(max), Sl.Slots.most(Sl.Slots.of(z)), 0n, 0n, 0n, ({==}, ({==}, {==})), {==}))
    case 1n+(+e) body +er:
      after(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, e, a, body, res, (%Equal.sym(Nt.Res, res, Gc.Fn.run(e, Nt.Fn.rt{Se.Rt.collect(2n)}, Cr.Ls(ws, a, Sa.Held.cut(j)), Ss.Here.state(h), gs), er) : He.Asked(o2 => ws2 => h2 => Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o2, ws2, h2), max, gs, Sa.Held.cut(j), a, e, _);
        He.cuts(z, pays, max, st, ps, gs, b, asks, cs, q, Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h, main, {==}, a, small, e)))

def gated(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +asks: He.Asks(z, pays, b, gs), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +a: Nat, +small: Gc.Le(a, U32.to_nat(Gc.Ask.most())), +n: Nat, body: Body(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, a),
  g: Either<&2, &2, Ss.Here.room(h, a), We.Asks(n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), 2n, a, Sa.Held.cut(j), ws, Ss.Here.state(h), gs)>) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match g:
    case Inl{room}:
      body(0n)(n)(({==}, (K.le.refl(n), K.le.refl(n))))(o)(ws)(h)(main)(room)
    case Inr{+e}:
      asked(n, names, z, max, st, ps, gs, b, cs, q, pays, asks, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, a, small, body, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), e)

def enter.at(a: Nat, +names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +asks: He.Asks(z, pays, b, gs), +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +nm: {Ss.Go.fn(o) == Some{Sa.Held.cut(j)} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}, h), +tight: Ss.Here.room(h, 0n), +all: Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(v, Con{Fl.Frame{u, vs}, Sa.Rows.role(b, rs)})), ws),
  +small: Gc.Le(a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: {Nt.Fun.find(gs, Sa.Held.cut(j)) == Some{Se.Fun.of(a, Sa.Held.cut(j), 2n, c0)} : Maybe<&2, Nt.Fun>}, +n: Nat, body: Body(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, a)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match a:
    case 0n:
      body(0n)(n)(({==}, (K.le.refl(n), K.le.refl(n))))(o)(ws)(h)(main)(tight)
    case 1n+(+a0):
      gated(names, z, max, st, ps, gs, b, cs, q, pays, asks, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, 1n+a0, small, n, body, asks.at(Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps, gs, fine, Ss.Give.call(v, Con{Fl.Frame{u, vs}, Sa.Rows.role(b, rs)}), Sa.Held.cut(j), a0, small, c0, found, o, ws, h, n, nm, live, all))

# LEMMA: the cut has its room, or a collection comes first
def enter(+a: Nat, +names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +asks: He.Asks(z, pays, b, gs), +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(z), Gc.Lim.none{}, max, st, ps}), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +small: Gc.Le(a, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +found: {Nt.Fun.find(gs, Sa.Held.cut(j)) == Some{Se.Fun.of(a, Sa.Held.cut(j), 2n, c0)} : Maybe<&2, Nt.Fun>},
  +n: Nat, body: Body(names, z, max, st, ps, gs, b, cs, q, w, i, us, t, p, v, y, u, vs, j, rs, n, a)) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  (_, (_, (_, (_, (_, (+nm, ((+live, +tight), (+all, _)))))))) = main
  enter.at(a, names, z, max, st, ps, gs, b, cs, q, pays, asks, fine, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, nm, live, tight, all, small, c0, found, n, body)

# LEMMA: so the cut comes to the next call of the program, or the step ends
def cut(+names: Bo.Names, +z: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +facts: Facts(z, max, st, ps, gs, b, cs, q), +pays: Py.Pays, +asks: He.Asks(z, pays, b, gs), +w: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +j: Sa.Held, +rs: List<&2, Sa.Row>, +c: Fl.Code, +d: Fl.Code, +coded: Coded(z, max, st, ps, gs, b, cs, q, y, u, vs, j, c, d), +term: Ss.T(Fl.Val.is_term(y)), right: Vm.Right(Fs.Prog.blocks(q), Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, Sa.Rows.real(rs)})), mr: Th.Mines.right(Ro.Run{q, w, i, us}, Sa.Rows.mines(rs)), follow: Cw.Follow(Fs.Prog.blocks(q), Fs.Prog.blocks(Fs.Prog{st, ps}), d, u, vs, v, y, Sa.Rows.role(b, rs), Sa.Rows.real(rs)),
  +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.cuts(He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, p, v, y, Fl.Frame{u, vs}, j, rs, t, o, ws, h), +n: Nat) -> Sb.Main.next(names, He.Of(z, max, st, ps, gs, b, cs, q), Ro.Run{q, w, i, us}, t, Sb.Cuts.far(p), Big(He.Of(z, max, st, ps, gs, b, cs, q)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  (_, (+fine, _)) = facts
  (_, (+fits, +found)) = coded
  enter(Fl.Code.room(d), names, z, max, st, ps, gs, b, cs, q, pays, asks, fine, w, i, us, t, p, v, y, u, vs, j, rs, o, ws, h, main, Bk.small(d, fits), Sn.Gen.code(E.Way.gen(Fl.Way.frame{}, 1n+Fl.Val.length(vs), d)), found, n,
    +k => +m => +few => +o2 => +ws2 => +h2 => +main2 => +room => roomed(names, z, max, st, ps, gs, b, cs, q, facts, w, i, us, t, p, v, y, u, vs, j, rs, c, d, coded, term, right, mr, follow, k, n, m, few, o2, ws2, h2, main2, room))
