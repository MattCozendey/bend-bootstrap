# A block of a main comes to an offer
# ===================================
#
# The code of a block with its sites ends at the offer of its call d (Offered of any/site.bend), and the frame F on top of d can wait: its function is one of
# the waiters. FACT offers: then the main is at this offer, in the words of steps.bend (Main.offers). The source program is at d, the frame F is a place of
# its run (push_place.bend), and its row with this offer is right (offer_held.bend). all: each place of the run goes on (never_live.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L2
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/lanes_frames.bend as Fr
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../target.bend as Tg
import ../block.bend as Bl
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ./any/since.bend as Si
import ./any/site.bend as Kx
import ./call_spec.bend as C
import ./closed.bend as Cl
import ./cut_hook.bend as Ck
import ./cut_offer.bend as O
import ./cut_place.bend as Cp
import ./cut_real.bend as Cr
import ./joined_call.bend as J
import ./main_next_call.bend as Nc
import ./more_run.bend as M
import ./names_spec.bend as Ns
import ./never_held.bend as Nh
import ./offer_held.bend as Oh
import ./push_place.bend as Pu
import ./role_call.bend as Rc
import ./role_fine.bend as Rf
import ./since_here.bend as Sc
import ./site_homes.bend as Sh
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./value_main.bend as Vm

def Cuts() -> Data:
  List<&2, Cu.Cut>

# The waiters
# -----------

# w comes from a cut of cs for the frame function f
def Waits(+cs: Cuts(), +ns: Nm.Names, +f: Nt.Fn, w: Ma.Waiter) -> Data:
  match w:
    case Ma.Waiter{_, +x, +m, +g}:
      Hp.Ex(Nat, n => Hp.Ex(Fl.Way, y => Hp.Ex(Nat, l => Hp.Ex(Fl.Code, c => Gc.And(Cr.Is.in(cs, Cu.Cut{f, n, m, Fl.Block{g, y, l, c}}), {x == Nm.Names.frame(ns, f) : U32})))))

def waits.up(+a: Cu.Cut, +cs: Cuts(), +ns: Nm.Names, +f: Nt.Fn, w: Ma.Waiter, h: Waits(cs, ns, f, w)) -> Waits(Con{a, cs}, ns, f, w):
  match w h:
    case Ma.Waiter{_, +x, +m, +g} Tuple{+n, Tuple{+y, Tuple{+l, Tuple{+c, Tuple{i, e}}}}}:
      (n, (y, (l, (c, (Inr{i}, e)))))

def waits.if(z: Bool, +f1: Nt.Fn, +n1: Nat, +m1: U32, +g1: Nt.Fn, +y1: Fl.Way, +l1: Nat, +c1: Fl.Code, +rest: Cuts(), +ns: Nm.Names, +f: Nt.Fn, +w: Ma.Waiter, +e: {Nt.Fn.is_eq(f, f1) == z : Bool}, ih: {Ma.Waits.find(Ma.Cuts.waits(rest, ns), f) == Some{w} : Maybe<&2, Ma.Waiter>} -> Waits(rest, ns, f, w),
  h: {Bool.pick(Maybe<&2, Ma.Waiter>, z, Some{Ma.Waiter{f1, Nm.Names.frame(ns, f1), m1, g1}}, Ma.Waits.find(Ma.Cuts.waits(rest, ns), f)) == Some{w} : Maybe<&2, Ma.Waiter>}) -> Waits(Con{Cu.Cut{f1, n1, m1, Fl.Block{g1, y1, l1, c1}}, rest}, ns, f, w):
  match z:
    case True{}:
      %K.some.inj(Ma.Waiter, Ma.Waiter{f1, Nm.Names.frame(ns, f1), m1, g1}, w, h) : Waits(Con{Cu.Cut{f1, n1, m1, Fl.Block{g1, y1, l1, c1}}, rest}, ns, f, _)
      %Equal.sym(Nt.Fn, f, f1, Same.fn.eq(f, f1, e)) : Waits(Con{Cu.Cut{f1, n1, m1, Fl.Block{g1, y1, l1, c1}}, rest}, ns, _, Ma.Waiter{f1, Nm.Names.frame(ns, f1), m1, g1})
      (n1, (y1, (l1, (c1, (Inl{{==}}, {==})))))
    case False{}:
      waits.up(Cu.Cut{f1, n1, m1, Fl.Block{g1, y1, l1, c1}}, rest, ns, f, w, ih(h))

def waits(cs: Cuts(), +ns: Nm.Names, +f: Nt.Fn, +w: Ma.Waiter, h: {Ma.Waits.find(Ma.Cuts.waits(cs, ns), f) == Some{w} : Maybe<&2, Ma.Waiter>}) -> Waits(cs, ns, f, w):
  match cs:
    case Nil{}:
      K.none.some(Ma.Waiter, Waits(Nil{}, ns, f, w), w, h)
    case Con{Cu.Cut{+f1, +n1, +m1, Fl.Block{+g1, +y1, +l1, +c1}}, +rest}:
      waits.if(Nt.Fn.is_eq(f, f1), f1, n1, m1, g1, y1, l1, c1, rest, ns, f, w, {==}, x => waits(rest, ns, f, w, x), h)

def in.left(xs: Cuts(), +ys: Cuts(), +x: Cu.Cut, h: Cr.Is.in(xs, x)) -> Cr.Is.in(List.append(&2, Cu.Cut, xs, ys), x):
  match xs h:
    case Nil{} h:
      Empty.absurd(Cr.Is.in(ys, x), h)
    case Con{+a, +rest} Inl{e}:
      Inl{e}
    case Con{+a, +rest} Inr{h}:
      Inr{in.left(rest, ys, x, h)}

def in.right(xs: Cuts(), +ys: Cuts(), +x: Cu.Cut, h: Cr.Is.in(ys, x)) -> Cr.Is.in(List.append(&2, Cu.Cut, xs, ys), x):
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      Inr{in.right(rest, ys, x, h)}

def in.mid(+cs: Cuts(), +all: Cuts(), +x: Cu.Cut, m: Sh.Mid(cs, all), h: Cr.Is.in(cs, x)) -> Cr.Is.in(all, x):
  (+l, (+r, +e)) = m
  %Equal.sym(Cuts(), all, List.append(&2, Cu.Cut, l, List.append(&2, Cu.Cut, cs, r)), e) : Cr.Is.in(_, x)
  in.right(l, List.append(&2, Cu.Cut, cs, r), x, in.left(cs, r, x, h))

def waits.mid(+cs: Cuts(), +all: Cuts(), +ns: Nm.Names, +f: Nt.Fn, w: Ma.Waiter, m: Sh.Mid(cs, all), h: Waits(cs, ns, f, w)) -> Waits(all, ns, f, w):
  match w h:
    case Ma.Waiter{_, +x, +u, +g} Tuple{+n, Tuple{+y, Tuple{+l, Tuple{+c, Tuple{i, e}}}}}:
      (n, (y, (l, (c, (in.mid(cs, all, Cu.Cut{f, n, u, Fl.Block{g, y, l, c}}, m, i), e)))))

def First.own(x: Cu.Cut) -> Data:
  match x:
    case Cu.Cut{+f, _, _, _}:
      Cp.T(Pu.Fn.is_own(f))

def own.in(cs: Cuts(), +f: Nt.Fn, +n: Nat, +m: U32, +b: Fl.Block, a: Cp.All.own(cs), h: Cr.Is.in(cs, Cu.Cut{f, n, m, b})) -> Cp.T(Pu.Fn.is_own(f)):
  match cs a h:
    case Nil{} _ h:
      Empty.absurd(Cp.T(Pu.Fn.is_own(f)), h)
    case Con{Cu.Cut{+f1, +n1, +m1, +b1}, +rest} Tuple{o, _} Inl{+e}:
      (%e : First.own(_); o)
    case Con{Cu.Cut{+f1, +n1, +m1, +b1}, +rest} Tuple{_, r} Inr{h}:
      own.in(rest, f, n, m, b, r, h)

def First.named(x: Cu.Cut, +ns: Nm.Names, +us: List<&2, B.Func>) -> Data:
  match x:
    case Cu.Cut{+f, _, _, _}:
      {B.Funcs.find(us, Nm.Names.frame(ns, f)) == Some{f} : Maybe<&2, Nt.Fn>}

def named.in(cs: Cuts(), +ns: Nm.Names, +us: List<&2, B.Func>, +f: Nt.Fn, +n: Nat, +m: U32, +b: Fl.Block, a: C.Cuts.named(cs, ns, us), h: Cr.Is.in(cs, Cu.Cut{f, n, m, b})) -> First.named(Cu.Cut{f, n, m, b}, ns, us):
  match cs a h:
    case Nil{} _ h:
      Empty.absurd(First.named(Cu.Cut{f, n, m, b}, ns, us), h)
    case Con{Cu.Cut{+f1, +n1, +m1, +b1}, +rest} Tuple{o, _} Inl{+e}:
      (%e : First.named(_, ns, us); o)
    case Con{Cu.Cut{+f1, +n1, +m1, +b1}, +rest} Tuple{_, r} Inr{h}:
      named.in(rest, ns, us, f, n, m, b, r, h)

def names.fn(ns: Nm.Names, +us: List<&2, B.Func>, +u: U32) -> {B.Names.fn(Ns.Names.of(ns, us), u) == B.Funcs.find(us, u) : Maybe<&2, Nt.Fn>}:
  match ns:
    case Nm.Names{_, _, _, _}:
      {==}

# The frame on top of the call
# ----------------------------

# the rows have the frame F with no offer on top
def Topped(+ws: List<&2, Ma.Waiter>, +w: Ma.Waiter, +rs: Nc.Rows()) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Fl.Val, vs => Hp.Ex(Nc.Rows(), rest => Gc.And({rs == Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest} : Nc.Rows()}, {Ma.Waits.find(ws, f) == Some{w} : Maybe<&2, Ma.Waiter>}))))

def topped(+ws: List<&2, Ma.Waiter>, +w: Ma.Waiter, +b: Nat, rs: Nc.Rows(), no: {Ma.Waits.find(ws, Nt.Fn.rt{Ma.Code.join(b)}) == Some{w} : Maybe<&2, Ma.Waiter>} -> Empty, h: Kx.Top(ws, Some{w}, Sa.Rows.role(b, rs))) -> Topped(ws, w, rs):
  match rs h:
    case Nil{} h:
      Empty.absurd(Topped(ws, w, Nil{}), h)
    case Con{Sa.Row{Fl.Frame{+f, +vs}, None{}}, +rest} h:
      (f, (vs, (rest, ({==}, h))))
    case Con{Sa.Row{+f, Some{Sa.Held{+g, +p, +k, +o, +m}}}, +rest} h:
      Empty.absurd(Topped(ws, w, Con{Sa.Row{f, Some{Sa.Held{g, p, k, o, m}}}, rest}), no(h))

# the call d0 on frames, when its last word has them
def Ends(+d: Ss.Call) -> Data:
  {Sa.Call.ends_with_frames(d) == True{} : Bool}

def frames.of(d0: Ss.Call, fs: M.Fs(), h: Ends(L.Call.over(d0, fs))) -> {Kx.Call.frames(L.Call.over(d0, fs)) == Fr.On(L.Call.frames(d0), fs) : M.Fs()}:
  match d0 fs:
    case Ss.Call.done{+v} Nil{}:
      {==}
    case Ss.Call.done{+v} Con{Fl.Frame{+f, +vs}, +rest}:
      K.ff({rest == Con{Fl.Frame{f, vs}, rest} : M.Fs()}, h)
    case Ss.Call.block{_, _, _, _} _:
      {==}
    case Ss.Call.eval{_, _} _:
      {==}
    case Ss.Call.apply{_, _, _, _} _:
      {==}
    case Ss.Call.call{_, _, _, _, _} _:
      {==}

def done.ends(-G: Type, +v: Fl.Val, fs: M.Fs(), h: Ends(Ss.Give.call(v, fs))) -> G:
  match fs:
    case Nil{}:
      K.ff(G, h)
    case Con{Fl.Frame{_, _}, _}:
      K.ff(G, h)

def real.frames(d0: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), h: Ends(L.Call.over(d0, fs))) -> {L.Call.frames(L.Call.over(d0, gs)) == Fr.On(L.Call.frames(d0), gs) : M.Fs()}:
  match d0:
    case Ss.Call.done{+v}:
      done.ends({L.Call.frames(Ss.Give.call(v, gs)) == gs : M.Fs()}, v, fs, h)
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# the call on other frames is this call with them
def call.on(d0: Ss.Call, +fs: M.Fs(), +gs: M.Fs(), +ks: M.Fs(), +e: {Fr.On(L.Call.frames(d0), gs) == ks : M.Fs()}, h: Ends(L.Call.over(d0, fs))) -> {L.Call.over(d0, gs) == Sa.Call.on(L.Call.over(d0, fs), ks) : Ss.Call}:
  match d0:
    case Ss.Call.done{+v}:
      done.ends({Ss.Give.call(v, gs) == Sa.Call.on(Ss.Give.call(v, fs), ks) : Ss.Call}, v, fs, h)
    case Ss.Call.block{+f, +w, +vs, +js}:
      Equal.cong(M.Fs(), Ss.Call, z => Ss.Call.block{f, w, vs, z}, Fr.On(js, gs), ks, e)
    case Ss.Call.eval{+v, +js}:
      Equal.cong(M.Fs(), Ss.Call, z => Ss.Call.eval{v, z}, Fr.On(js, gs), ks, e)
    case Ss.Call.apply{+t, +f, +p, +js}:
      Equal.cong(M.Fs(), Ss.Call, z => Ss.Call.apply{t, f, p, z}, Fr.On(js, gs), ks, e)
    case Ss.Call.call{+t, +q, +f, +y, +js}:
      Equal.cong(M.Fs(), Ss.Call, z => Ss.Call.call{t, q, f, y, z}, Fr.On(js, gs), ks, e)

# The offer
# ---------

def far(p: Sa.Place, +k: Nat, +n0: Sa.Now, +rs: Nc.Rows()) -> Sp.Far.less(Sp.Runs.far(p, n0, rs), Sp.Offers.far(Pu.Place.more(p, 1n+k))):
  match p:
    case Sa.Place{_, +m1, _, _, _, _}:
      Inr{({==}, Inl{K.le.lt(m1, Nat.add(m1, 1n+k), (%K.add.comm(1n+k, m1) : Gc.Le(1n+m1, _); L2.le.up(k, m1)))})}

def Bytes() -> Data:
  Tg.Bytes()

# the numbers of an offer: those that come before it
def Size(+b: Nat, +q: Fs.Prog) -> Nat:
  List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), Nm.Prog.names(q), Bl.No()))

def long(+xs: Nc.Wds(), +a: Nt.Wd, +b: Nt.Wd, +c: Nt.Wd, +d: Nt.Wd) -> {List.length(&2, Nt.Wd, List.append(&2, Nt.Wd, xs, [a, b, c, d])) == 4n+List.length(&2, Nt.Wd, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Nt.Wd, List.append(&2, Nt.Wd, xs, [a, b, c, d])), Nat.add(List.length(&2, Nt.Wd, xs), 4n), 4n+List.length(&2, Nt.Wd, xs), K.len.app(Nt.Wd, xs, [a, b, c, d]), K.add.comm(List.length(&2, Nt.Wd, xs), 4n))

# the main at the offer: the frame f with vs is on top of the rows, and the offer j is right
def made(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: Cuts(), +q: Fs.Prog, +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +n: Nat, +m: Nat, +e: Nt.Res, +k: Nat, +d: Ss.Call, +f: Nt.Fn, +vs: Fl.Val, +rest: Nc.Rows(), +path: Pa.Path, +j: Nat,
  +f2: Nt.Fn, +nm: Word(32n), +mk: Word(32n), +g: Nt.Fn, +xs: Nc.Wds(), +h: Ss.Here, +fu: Rd.Fuel(n, 1n, m), +ends: Ends(d), +few: Gc.Lt(List.length(&2, Nt.Wd, xs), Ma.Args.most()), +fn: {B.Names.fn(names, U32{nm}) == Some{f} : Maybe<&2, Nt.Fn>}, +at: Sp.Cuts.at(cs, f, g, Fl.Val.length(vs), U32{mk}),
  +hf: Sa.Held.fine(cs, Ro.Run{q, w0, i, us}, Fl.Frame{f, vs}, Sa.Held{g, path, j, O.Row.offer(f, vs, U32{mk}), Th.Mine{O.Row.offer(f, vs, U32{mk}), Th.Now.open{}}}),
  +er: {e == Gc.Fn.run(m, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, xs), Size(b, q))}, List.append(&2, Nt.Wd, xs, Kx.Extra(List.length(&2, Nt.Wd, xs), Ss.Call.fn(d), Ma.Waiter{f2, U32{nm}, U32{mk}, g})), Ss.Here.state(h), gs) : Nt.Res},
  +runs: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, Pu.Place.more(p, 1n+k), Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest}, t, Ss.Go.jump{Ss.Call.fn(d)}, xs, h), mr: Th.Mines.right(Ro.Run{q, w0, i, us}, Sa.Rows.mines(rest))) ->
  Sp.Main.offers(names, Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e):
  +z = List.length(&2, Nt.Wd, xs)
  +ls = {List.append(&2, Nt.Wd, xs, [Nt.Wd.hdr{2n+z, Ss.Call.fn(d)}, Nt.Wd.u32{nm}, Nt.Wd.u32{mk}, Nt.Wd.fun{g}]) : Nc.Wds()}
  (Pu.Place.more(p, 1n+k), (d, (Fl.Frame{f, vs}, (rest, (path, (j, (O.Row.offer(f, vs, U32{mk}), (ls, (h, (m, (z, (er, (long(xs, Nt.Wd.hdr{2n+z, Ss.Call.fn(d)}, Nt.Wd.u32{nm}, Nt.Wd.u32{mk}, Nt.Wd.fun{g}), (fu, (far(p, k, n0, rs),
    ((xs, (U32{nm}, (U32{mk}, (g, ({==}, ((ends, few), (((fn, at), ({==}, hf)), runs))))))), mr))))))))))))))))

# the state of the main there. d0: the call without the frames below, dr: with those of the role
def runs(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: Cuts(), +q: Fs.Prog, +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), +c0: Ss.Call, +rs0: Nc.Rows(), +from: Nc.From(b, q, n0, rs, c0, rs0),
  +fine0: Sa.Rows.fine(cs, Ro.Run{q, w0, i, us}, rs0), r0: Nc.Runs(x, gs, b, s, cs, q, Ro.Run{q, w0, i, us}, p, n0, rs, t, h0), +d0: Ss.Call, +k: Nat, +u: Fl.State, +g: {Fl.State.run(k, Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0)))) == Fl.Step.next{u} : Fl.Step},
  +e2: {Fl.State.run(1n+k, Fs.Prog.blocks(q), Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0)))) == Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step}, +ends: Ends(L.Call.over(d0, Sa.Rows.role(b, rs0))),
  +rs2: Nc.Rows(), +er: {Rc.Rows.push(L.Call.frames(d0), rs0) == rs2 : Nc.Rows()}, +xs: Nc.Wds(), +h: Ss.Here, +call: Sa.Call.at(x, L.Call.over(d0, Sa.Rows.role(b, rs0)), Ss.Go.jump{Ss.Call.fn(L.Call.over(d0, Sa.Rows.role(b, rs0)))}, xs, h), +si: Si.Since(x, h0, h)) ->
  Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, Ro.Run{q, w0, i, us}, Pu.Place.more(p, 1n+k), Sa.Now.call{L.Call.over(d0, Sa.Rows.role(b, rs0))}, rs2, t, Ss.Go.jump{Ss.Call.fn(L.Call.over(d0, Sa.Rows.role(b, rs0)))}, xs, h):
  (+ef, +em) = from
  (+o0, (+ws0, +w)) = r0
  +run = {Ro.Run{q, w0, i, us} : Ro.Run}
  +bs = Fs.Prog.blocks(q)
  +js = L.Call.frames(d0)
  +dr = L.Call.over(d0, Sa.Rows.role(b, rs0))
  +s0 = Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0)))
  +a = {Pu.is.at(run, p, s0, Nc.place.to(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w, c0, rs0, ef)) : Pu.Is.at(run, p, s0)}
  +at2 = {Pu.run.step(run, p, k, u, Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))), Pu.run.on(run, p, s0, k, Fl.Step.next{u}, a, g), Pu.run.on(run, p, s0, 1n+k, Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))), a, e2)) :
    Sa.Run.at(run, Pu.Place.more(p, 1n+k), Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))))}
  +ereal = {Equal.trans(M.Fs(), Fr.On(js, Sa.Rows.real(rs0)), Sa.Rows.real(Rc.Rows.push(js, rs0)), Sa.Rows.real(rs2), Rc.push.real(js, rs0), Equal.cong(Nc.Rows(), M.Fs(), z => Sa.Rows.real(z), Rc.Rows.push(js, rs0), rs2, er)) : {Fr.On(js, Sa.Rows.real(rs0)) == Sa.Rows.real(rs2) : M.Fs()}}
  +erole = {Equal.trans(M.Fs(), Fr.On(js, Sa.Rows.role(b, rs0)), Sa.Rows.role(b, Rc.Rows.push(js, rs0)), Sa.Rows.role(b, rs2), Rc.push.role(js, b, rs0), Equal.cong(Nc.Rows(), M.Fs(), z => Sa.Rows.role(b, z), Rc.Rows.push(js, rs0), rs2, er)) : {Fr.On(js, Sa.Rows.role(b, rs0)) == Sa.Rows.role(b, rs2) : M.Fs()}}
  Nc.runs.to(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, fits, w, Pu.Place.more(p, 1n+k), Sa.Now.call{dr}, rs2, Ss.Go.jump{Ss.Call.fn(dr)}, xs, h,
    (%call.on(d0, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), Sa.Rows.real(rs2), ereal, ends) : Sa.Run.at(run, Pu.Place.more(p, 1n+k), Ss.Call.step(bs, _)); at2),
    (%er : Sa.Rows.fine(cs, run, _); Nc.push.fine(js, cs, run, rs0, fine0)),
    (%er : {Sa.Rows.mines(_) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}; Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)),
    (%call.on(d0, Sa.Rows.role(b, rs0), Sa.Rows.role(b, rs0), Sa.Rows.role(b, rs2), erole, ends) : Sa.Call.at(x, _, Ss.Go.jump{Ss.Call.fn(dr)}, xs, h); call),
    si, Ck.talks.more(t, p, 1n+k, Nc.runs.talks(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w)))

# From the end of the code
# ------------------------

# what the main and the program have. cs0: the cuts whose frames can wait in this block
def Known(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts()) -> Data:
  Gc.And(Gc.And(Je.Ok(Fs.Prog{st, ps}), Gc.And(Rc.Has(Js.New(~limits, Fs.Prog{st, ps}), Ss.Fix.bs(x)), Sc.Fits(Si.Count(x), s))),
    Gc.And(Gc.And({names == Ns.Names.of(Nm.Prog.names(Fs.Prog{st, ps}), fb) : B.Names}, C.Cuts.named(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Nm.Prog.names(Fs.Prog{st, ps}), fb)), Sh.Mid(cs0, Cu.Parts.cuts(ps, 0n, Cu.End.value{}))))

def all.own(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps})) -> Cp.All.own(Cu.Parts.cuts(ps, 0n, Cu.End.value{})):
  Cp.parts.own(ps, 0n, Cu.End.value{}, Jb.ok.parts(st, ps, Fs.Prog.blocks(Fs.Prog{st, ps}), ok))

def not.own(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +ns: Nm.Names, +j: Nat, w: Ma.Waiter, h: Waits(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), ns, Nt.Fn.rt{j}, w)) -> Empty:
  match w h:
    case Ma.Waiter{_, +x, +m, +g} Tuple{+n, Tuple{+y, Tuple{+l, Tuple{+c, Tuple{+i, _}}}}}:
      K.ff(Empty, own.in(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Nt.Fn.rt{j}, n, m, Fl.Block{g, y, l, c}, all.own(st, ps, ok), i))

def no.join(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +cs0: Cuts(), +ns: Nm.Names, +j: Nat, +w: Ma.Waiter, +m: Sh.Mid(cs0, Cu.Parts.cuts(ps, 0n, Cu.End.value{})), h: {Ma.Waits.find(Ma.Cuts.waits(cs0, ns), Nt.Fn.rt{j}) == Some{w} : Maybe<&2, Ma.Waiter>}) -> Empty:
  not.own(st, ps, ok, ns, j, w, waits.mid(cs0, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), ns, Nt.Fn.rt{j}, w, m, waits(cs0, ns, Nt.Fn.rt{j}, w, h)))

# the frame f is a place, its waiter comes from a cut, and the offer is right
def put(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +n: Nat, +m: Nat, +e: Nt.Res, +k: Nat, +d: Ss.Call, +f: Nt.Fn, +vs: Fl.Val, +rest: Nc.Rows(), +path: Pa.Path,
  +f2: Nt.Fn, +nm: Word(32n), +mk: Word(32n), +g: Nt.Fn, +xs: Nc.Wds(), +h: Ss.Here, +fu: Rd.Fuel(n, 1n, m), +ends: Ends(d), +few: Gc.Lt(List.length(&2, Nt.Wd, xs), Ma.Args.most()), +fn: {B.Names.fn(names, U32{nm}) == Some{f} : Maybe<&2, Nt.Fn>},
  +er: {e == Gc.Fn.run(m, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, xs), Size(b, Fs.Prog{st, ps}))}, List.append(&2, Nt.Wd, xs, Kx.Extra(List.length(&2, Nt.Wd, xs), Ss.Call.fn(d), Ma.Waiter{f2, U32{nm}, U32{mk}, g})), Ss.Here.state(h), gs) : Nt.Res},
  +rn: Sa.Main.runs(Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Pu.Place.more(p, 1n+k), Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest}, t, Ss.Go.jump{Ss.Call.fn(d)}, xs, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rest)),
  o: Oh.Offered(Fs.Prog{st, ps}, w0, i, us, f, g, vs, U32{mk}, path)) -> Sp.Main.offers(names, Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e):
  (+at, (+j, +hf)) = o
  made(names, x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, w0, i, us, p, n0, rs, t, n, m, e, k, d, f, vs, rest, path, j, f2, nm, mk, g, xs, h, fu, ends, few, fn, at, hf, er, rn, mr)

def placed(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us), +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +n: Nat, +m: Nat, +e: Nt.Res, +k: Nat, +d: Ss.Call,
  +f: Nt.Fn, +vs: Fl.Val, +rest: Nc.Rows(), +f2: Nt.Fn, +nm: Word(32n), +mk: Word(32n), +g: Nt.Fn, +n1: Nat, +y: Fl.Way, +l: Nat, +c: Fl.Code, +inn: Cr.Is.in(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Cu.Cut{f, n1, U32{mk}, Fl.Block{g, y, l, c}}), +fn: {B.Names.fn(names, U32{nm}) == Some{f} : Maybe<&2, Nt.Fn>},
  place: Pu.Is.place(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Fl.Frame{f, vs}), +xs: Nc.Wds(), +h: Ss.Here, +fu: Rd.Fuel(n, 1n, m), +ends: Ends(d), +few: Gc.Lt(List.length(&2, Nt.Wd, xs), Ma.Args.most()),
  +er: {e == Gc.Fn.run(m, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, xs), Size(b, Fs.Prog{st, ps}))}, List.append(&2, Nt.Wd, xs, Kx.Extra(List.length(&2, Nt.Wd, xs), Ss.Call.fn(d), Ma.Waiter{f2, U32{nm}, U32{mk}, g})), Ss.Here.state(h), gs) : Nt.Res},
  +rn: Sa.Main.runs(Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Pu.Place.more(p, 1n+k), Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest}, t, Ss.Go.jump{Ss.Call.fn(d)}, xs, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rest))) ->
  Sp.Main.offers(names, Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e):
  (+path, +pl) = place
  put(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, m, e, k, d, f, vs, rest, path, f2, nm, mk, g, xs, h, fu, ends, few, fn, er, rn, mr, Oh.held(Fs.Prog{st, ps}, ok, w0, i, us, f, g, vs, n1, U32{mk}, y, l, c, path, inn, pl, all))

def right(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: Je.Ok(Fs.Prog{st, ps}), +fb: List<&2, B.Func>, +en: {names == Ns.Names.of(Nm.Prog.names(Fs.Prog{st, ps}), fb) : B.Names}, +nd: C.Cuts.named(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Nm.Prog.names(Fs.Prog{st, ps}), fb),
  +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us), +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +n: Nat, +m: Nat, +e: Nt.Res, +k: Nat, +d: Ss.Call, +f: Nt.Fn, +vs: Fl.Val, +rest: Nc.Rows(), w: Ma.Waiter, +wt: Waits(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Nm.Prog.names(Fs.Prog{st, ps}), f, w),
  place: {Pu.Fn.is_own(f) == True{} : Bool} -> Pu.Is.place(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Fl.Frame{f, vs}), +xs: Nc.Wds(), +h: Ss.Here, +fu: Rd.Fuel(n, 1n, m), +ends: Ends(d), +few: Gc.Lt(List.length(&2, Nt.Wd, xs), Ma.Args.most()),
  +er: {e == Gc.Fn.run(m, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, xs), Size(b, Fs.Prog{st, ps}))}, List.append(&2, Nt.Wd, xs, Kx.Extra(List.length(&2, Nt.Wd, xs), Ss.Call.fn(d), w)), Ss.Here.state(h), gs) : Nt.Res},
  +rn: Sa.Main.runs(Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Pu.Place.more(p, 1n+k), Sa.Now.call{d}, Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest}, t, Ss.Go.jump{Ss.Call.fn(d)}, xs, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rest))) ->
  Sp.Main.offers(names, Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e):
  match w wt:
    case Ma.Waiter{+f2, U32{+nm}, U32{+mk}, +g} Tuple{+n1, Tuple{+y, Tuple{+l, Tuple{+c, Tuple{+inn, +ex}}}}}:
      +cs = Cu.Parts.cuts(ps, 0n, Cu.End.value{})
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +blk = {Fl.Block{g, y, l, c} : Fl.Block}
      +own = {own.in(cs, f, n1, U32{mk}, blk, all.own(st, ps, ok), inn) : Cp.T(Pu.Fn.is_own(f))}
      +fn = {Equal.trans(Maybe<&2, Nt.Fn>, B.Names.fn(names, U32{nm}), B.Funcs.find(fb, U32{nm}), Some{f}, (%Equal.sym(B.Names, names, Ns.Names.of(ns, fb), en) : {B.Names.fn(_, U32{nm}) == B.Funcs.find(fb, U32{nm}) : Maybe<&2, Nt.Fn>}; names.fn(ns, fb, U32{nm})),
        (%Equal.sym(U32, U32{nm}, Nm.Names.frame(ns, f), ex) : {B.Funcs.find(fb, _) == Some{f} : Maybe<&2, Nt.Fn>}; named.in(cs, ns, fb, f, n1, U32{mk}, blk, nd, inn))) : {B.Names.fn(names, U32{nm}) == Some{f} : Maybe<&2, Nt.Fn>}}
      placed(names, x, gs, b, s, st, ps, ok, w0, i, us, all, p, n0, rs, t, n, m, e, k, d, f, vs, rest, f2, nm, mk, g, n1, y, l, c, inn, fn, place(own), xs, h, fu, ends, few, er, rn, mr)

# the words of the call d in the heap h, which came from h0
def Facts(+x: Ss.Fix, +h0: Ss.Here, +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here) -> Data:
  Gc.And(Ss.Here.tight(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(d), xs), Gc.And(Ss.T(Ss.Call.is_good(d)), Si.Since(x, h0, h))))

def Offers(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +n: Nat, +e: Nt.Res) -> Type:
  Sp.Main.offers(names, Sa.Role{x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, t, Sp.Runs.far(p, n0, rs), 1n, n, e)

# the source program came to d0, and the frame on top can wait
def source.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: Cuts(), +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, r0: Nc.Runs(x, gs, b, s, cs, q, run, p, n0, rs, t, h0), +c0: Ss.Call, +rs0: Nc.Rows(),
  +ef: {Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}) -> Sa.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(c0, Sa.Rows.real(rs0)))):
  (+o0, (+ws0, +w)) = r0
  Nc.place.to(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w, c0, rs0, ef)

def call.at(+x: Ss.Fix, +h0: Ss.Here, +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here, +suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(d)}, d)), fa: Facts(x, h0, d, xs, h)) -> Sa.Call.at(x, d, Ss.Go.jump{Ss.Call.fn(d)}, xs, h):
  (ti, (al, (gd, _))) = fa
  (({==}, suits), (ti, (al, gd)))

def since.of(+x: Ss.Fix, +h0: Ss.Here, +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here, fa: Facts(x, h0, d, xs, h)) -> Si.Since(x, h0, h):
  (_, (_, (_, si))) = fa
  si

def on.top(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts(), kn: Known(~limits, names, x, b, s, st, ps, fb, cs0), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us),
  +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +c0: Ss.Call, +rs0: Nc.Rows(), +from: Nc.From(b, Fs.Prog{st, ps}, n0, rs, c0, rs0), +fine0: Sa.Rows.fine(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Ro.Run{Fs.Prog{st, ps}, w0, i, us}, rs0),
  +r0: Nc.Runs(x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, p, n0, rs, t, h0), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rs)), +n: Nat, +m: Nat, +e: Nt.Res, +fu: Rd.Fuel(n, 1n, m), +xs: Nc.Wds(), +h: Ss.Here, +d0: Ss.Call,
  +fa: Facts(x, h0, L.Call.over(d0, Sa.Rows.role(b, rs0)), xs, h), +k: Nat, +u: Fl.State, +g: {Fl.State.run(k, Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(c0, Sa.Rows.real(rs0)))) == Fl.Step.next{u} : Fl.Step}, +tl: {Ss.Tail.call(u) == Some{L.Call.over(d0, Sa.Rows.real(rs0))} : Maybe<&2, Ss.Call>},
  +e2: {Fl.State.run(1n+k, Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(c0, Sa.Rows.real(rs0)))) == Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step},
  +w: Ma.Waiter, +few: Gc.Lt(List.length(&2, Nt.Wd, xs), Ma.Args.most()), +ends: Ends(L.Call.over(d0, Sa.Rows.role(b, rs0))), +suits: Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(L.Call.over(d0, Sa.Rows.role(b, rs0)))}, L.Call.over(d0, Sa.Rows.role(b, rs0)))),
  +er: {e == Gc.Fn.run(m, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, xs), Size(b, Fs.Prog{st, ps}))}, List.append(&2, Nt.Wd, xs, Kx.Extra(List.length(&2, Nt.Wd, xs), Ss.Call.fn(L.Call.over(d0, Sa.Rows.role(b, rs0))), w)), Ss.Here.state(h), gs) : Nt.Res},
  +tp: Topped(Ma.Cuts.waits(cs0, Nm.Prog.names(Fs.Prog{st, ps})), w, Rc.Rows.push(L.Call.frames(d0), rs0))) -> Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e):
  ((+ok, (_, +fits)), ((+en, +nd), +mid)) = kn
  (+f, (+vs, (+rest, (+ep, +fw)))) = tp
  +cs = Cu.Parts.cuts(ps, 0n, Cu.End.value{})
  +q = {Fs.Prog{st, ps} : Fs.Prog}
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  +run = {Ro.Run{Fs.Prog{st, ps}, w0, i, us} : Ro.Run}
  +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
  +js = L.Call.frames(d0)
  +dr = L.Call.over(d0, Sa.Rows.role(b, rs0))
  +ds = L.Call.over(d0, Sa.Rows.real(rs0))
  +rs2 = {Con{Sa.Row{Fl.Frame{f, vs}, None{}}, rest} : Nc.Rows()}
  +ef = {K.p2.fst({Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}, {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, from) : {Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}}
  +em = {K.p2.snd({Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}, {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, from) : {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}}
  +efr = {Equal.trans(M.Fs(), L.Call.frames(ds), Fr.On(js, Sa.Rows.real(rs0)), Sa.Rows.real(rs2), real.frames(d0, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), ends), Equal.trans(M.Fs(), Fr.On(js, Sa.Rows.real(rs0)), Sa.Rows.real(Rc.Rows.push(js, rs0)), Sa.Rows.real(rs2), Rc.push.real(js, rs0), Equal.cong(Nc.Rows(), M.Fs(), z => Sa.Rows.real(z), Rc.Rows.push(js, rs0), rs2, ep))) :
    {L.Call.frames(ds) == Con{Fl.Frame{f, vs}, Sa.Rows.real(rest)} : M.Fs()}}
  +em2 = {(%ep : {Sa.Rows.mines(_) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}; Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)) : {Sa.Rows.mines(rest) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}}
  +at0 = {source.at(x, gs, b, s, cs, q, run, p, n0, rs, t, h0, r0, c0, rs0, ef) : Sa.Run.at(run, p, Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))))}
  +rn = {runs(x, gs, b, s, cs, q, w0, i, us, p, n0, rs, t, h0, fits, c0, rs0, from, fine0, r0, d0, k, u, g, e2, ends, rs2, ep, xs, h, call.at(x, h0, dr, xs, h, suits, fa), since.of(x, h0, dr, xs, h, fa)) : Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+k), Sa.Now.call{dr}, rs2, t, Ss.Go.jump{Ss.Call.fn(dr)}, xs, h)}
  right(names, x, gs, b, s, st, ps, ok, fb, en, nd, w0, i, us, all, p, n0, rs, t, n, m, e, k, dr, f, vs, rest, w, waits.mid(cs0, cs, ns, f, w, mid, waits(cs0, ns, f, w, fw)),
    +own => Pu.a_frame_of_a_call_is_a_place(run, p, Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))), ds, Fl.Frame{f, vs}, own, at0, (k, (u, (g, (tl, e2)))), (%Equal.sym(M.Fs(), L.Call.frames(ds), Con{Fl.Frame{f, vs}, Sa.Rows.real(rest)}, efr) : Pu.In(Fl.Frame{f, vs}, _); Inl{{==}})),
    xs, h, fu, ends, few, er, rn, (%Equal.sym(List<&2, Th.Mine>, Sa.Rows.mines(rest), Sa.Rows.mines(rs), em2) : Th.Mines.right(run, _); mr))

def Offered(+b: Nat, +q: Fs.Prog, +gs: Cl.Funs(), +cs0: Cuts(), +d: Ss.Call, +m: Nat, +xs: Nc.Wds(), +h: Ss.Here, +e: Nt.Res) -> Data:
  Kx.Offered(Kx.Gs{gs, b, Size(b, q), Ma.Cuts.waits(cs0, Nm.Prog.names(q)), Nil{}}, d, m, xs, Ss.Here.state(h), e)

# d is the call of the role
def with.call(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts(), +kn: Known(~limits, names, x, b, s, st, ps, fb, cs0), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us),
  +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +c0: Ss.Call, +rs0: Nc.Rows(), +from: Nc.From(b, Fs.Prog{st, ps}, n0, rs, c0, rs0), +fine0: Sa.Rows.fine(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Ro.Run{Fs.Prog{st, ps}, w0, i, us}, rs0),
  r0: Nc.Runs(x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, p, n0, rs, t, h0), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rs)), +n: Nat, +m: Nat, +e: Nt.Res, +fu: Rd.Fuel(n, 1n, m), +xs: Nc.Wds(), +h: Ss.Here, +d0: Ss.Call,
  +fa: Facts(x, h0, L.Call.over(d0, Sa.Rows.role(b, rs0)), xs, h), +k: Nat, +u: Fl.State, +g: {Fl.State.run(k, Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(c0, Sa.Rows.real(rs0)))) == Fl.Step.next{u} : Fl.Step}, +tl: {Ss.Tail.call(u) == Some{L.Call.over(d0, Sa.Rows.real(rs0))} : Maybe<&2, Ss.Call>},
  +e2: {Fl.State.run(1n+k, Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(c0, Sa.Rows.real(rs0)))) == Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step}, of: Offered(b, Fs.Prog{st, ps}, gs, cs0, L.Call.over(d0, Sa.Rows.role(b, rs0)), m, xs, h, e)) -> Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e):
  ((+ok, _), (_, +mid)) = kn
  (+w, (+tp, (+few, ((+ends, +suits), +er)))) = of
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  +ws = Ma.Cuts.waits(cs0, ns)
  +js = L.Call.frames(d0)
  +top = {(%Rc.push.role(js, b, rs0) : Kx.Top(ws, Some{w}, _); %frames.of(d0, Sa.Rows.role(b, rs0), ends) : Kx.Top(ws, Some{w}, _); tp) : Kx.Top(ws, Some{w}, Sa.Rows.role(b, Rc.Rows.push(js, rs0)))}
  on.top(~limits, names, x, gs, b, s, st, ps, fb, cs0, kn, w0, i, us, all, p, n0, rs, t, h0, c0, rs0, from, fine0, r0, mr, n, m, e, fu, xs, h, d0, fa, k, u, g, tl, e2, w, few, ends, suits, er, topped(ws, w, b, Rc.Rows.push(js, rs0), z => no.join(st, ps, ok, cs0, ns, Ma.Code.join(b), w, mid, z), top))

def sourced(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts(), +kn: Known(~limits, names, x, b, s, st, ps, fb, cs0), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us),
  +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +c0: Ss.Call, +rs0: Nc.Rows(), +from: Nc.From(b, Fs.Prog{st, ps}, n0, rs, c0, rs0), +fine0: Sa.Rows.fine(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Ro.Run{Fs.Prog{st, ps}, w0, i, us}, rs0),
  r0: Nc.Runs(x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, p, n0, rs, t, h0), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rs)), safe: Vm.Right(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Sa.Now.on(n0, Sa.Rows.real(rs)))),
  +n: Nat, +m: Nat, +e: Nt.Res, +fu: Rd.Fuel(n, 1n, m), +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here, +fa: Facts(x, h0, d, xs, h), +of: Offered(b, Fs.Prog{st, ps}, gs, cs0, d, m, xs, h, e), so: Rc.Source(Fs.Prog{st, ps}, c0, d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0))) -> Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e):
  match so:
    case Inl{Tuple{+k, +a}}:
      +bs = Fs.Prog.blocks(Fs.Prog{st, ps})
      +ef = K.p2.fst({Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))) : Fl.Step}, {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, from)
      Empty.absurd(Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e), safe(k)((%Equal.sym(Fl.Step, Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))), Ss.Call.step(bs, L.Call.over(c0, Sa.Rows.real(rs0))), ef) : {Fl.State.run(k, bs, _) == Fl.Step.wrong{} : Fl.Step}; a)))
    case Inr{Tuple{+d0, Tuple{+ed, Tuple{+k, Tuple{+u, Tuple{+g, Tuple{+tl, +e2}}}}}}}:
      with.call(~limits, names, x, gs, b, s, st, ps, fb, cs0, kn, w0, i, us, all, p, n0, rs, t, h0, c0, rs0, from, fine0, r0, mr, n, m, e, fu, xs, h, d0, (%ed : Facts(x, h0, _, xs, h); fa), k, u, g, tl, e2, (%ed : Offered(b, Fs.Prog{st, ps}, gs, cs0, _, m, xs, h, e); of))

# FACT: a block of a main ends at the offer of the call d
def offers(~limits: Cfg.Limits, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts(), +kn: Known(~limits, names, x, b, s, st, ps, fb, cs0), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us),
  +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +rs0: Nc.Rows(), +from: Nc.From(b, Fs.Prog{st, ps}, n0, rs, Ss.Call.block{f, w, vs, Nil{}}, rs0), +fine0: Sa.Rows.fine(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Ro.Run{Fs.Prog{st, ps}, w0, i, us}, rs0),
  r0: Nc.Runs(x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, p, n0, rs, t, h0), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rs)), safe: Vm.Right(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Sa.Now.on(n0, Sa.Rows.real(rs)))),
  +n: Nat, +m: Nat, +e: Nt.Res, +fu: Rd.Fuel(n, 1n, m), +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here, +fa: Facts(x, h0, d, xs, h), +of: Offered(b, Fs.Prog{st, ps}, gs, cs0, d, m, xs, h, e), +k: Nat, +u: Fl.State, ph: Ss.Path(k, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, Sa.Rows.role(b, rs0)}), u), +tl: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) ->
  Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e):
  ((+ok, (+has, _)), _) = kn
  (+q1, +a) = ph
  +c0 = {Ss.Call.block{f, w, vs, Nil{}} : Ss.Call}
  sourced(~limits, names, x, gs, b, s, st, ps, fb, cs0, kn, w0, i, us, all, p, n0, rs, t, h0, c0, rs0, from, fine0, r0, mr, safe, n, m, e, fu, d, xs, h, fa, of,
    Rc.the_source_does_it_too(~limits, Fs.Prog{st, ps}, ok, Ss.Fix.bs(x), has, k, c0, d, Sa.Rows.role(b, rs0), Sa.Rows.real(rs0), Rc.rows.none(b, rs0), u, Rc.block.above(w, k, Ss.Fix.bs(x), f, vs, Sa.Rows.role(b, rs0), a), q1, tl))

# with the limits of a target, so that the solver sees it
def wasm.offers(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fb: List<&2, B.Func>, +cs0: Cuts(), +kn: Known(~Tune.limits(), names, x, b, s, st, ps, fb, cs0), +w0: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us),
  +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +rs0: Nc.Rows(), +from: Nc.From(b, Fs.Prog{st, ps}, n0, rs, Ss.Call.block{f, w, vs, Nil{}}, rs0), +fine0: Sa.Rows.fine(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Ro.Run{Fs.Prog{st, ps}, w0, i, us}, rs0),
  r0: Nc.Runs(x, gs, b, s, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w0, i, us}, p, n0, rs, t, h0), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w0, i, us}, Sa.Rows.mines(rs)), safe: Vm.Right(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Sa.Now.on(n0, Sa.Rows.real(rs)))),
  +n: Nat, +m: Nat, +e: Nt.Res, +fu: Rd.Fuel(n, 1n, m), +d: Ss.Call, +xs: Nc.Wds(), +h: Ss.Here, +fa: Facts(x, h0, d, xs, h), +of: Offered(b, Fs.Prog{st, ps}, gs, cs0, d, m, xs, h, e), +k: Nat, +u: Fl.State, ph: Ss.Path(k, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, w, vs, Sa.Rows.role(b, rs0)}), u), +tl: {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>}) ->
  Offers(names, x, gs, b, s, st, ps, w0, i, us, p, n0, rs, t, n, e):
  offers(~Tune.limits(), names, x, gs, b, s, st, ps, fb, cs0, kn, w0, i, us, all, p, n0, rs, t, h0, f, w, vs, rs0, from, fine0, r0, mr, safe, n, m, e, fu, d, xs, h, fa, of, k, u, ph, tl)
