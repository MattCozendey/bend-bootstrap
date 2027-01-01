# The places of Native between two calls
# ======================================
#
# For ./lanes_limit.bend. ./told/told_lanes_block.bend says how the run of Native gets from a call to the next one, or to its end: at most over the collector, and then the function again. Here this is a Way of ./lanes_limit_walk.bend, for a program with more functions, and a run that comes to
# no call before (Wy.Alone.run), which ./lanes_hops.bend asks.
# LEMMA next, LEMMA end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/ins_walk.bend as Wk
import ./alone_more.bend as Mr
import ./lane_named.bend as Nm
import ./lane_out_names.bend as On
import ./lane_twice.bend as Tw
import ./lanes_block.bend as Bl
import ./lanes_ground.bend as Gd
import ./lanes_kept_next_law.bend as Kl
import ./lanes_last.bend as La
import ./lanes_limit_walk.bend as Wa
import ./lanes_link.bend as Ln
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_ways.bend as Wy
import ./lanes_wider_runs.bend as Wd
import ./told/told_lanes_block.bend as To

def Fs() -> Data:
  List<&2, Nt.Fun>

def Ws() -> Data:
  List<&2, Nt.Wd>

def Fns() -> Data:
  List<&2, Nt.Fn>

def MI() -> Data:
  Maybe<&2, Nt.Ins>

# More functions
# --------------

def code.on(+x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +f: Nt.Fn, +ws: Ws(), +c: Nt.Ins, h: Bl.Code.is(x, f, ws, c)) -> {Wk.Code(f, ws, gs) == Some{c} : MI()}:
  Wd.code.up(Nt.Fun.find(Bl.Lane.fs(x), f), Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws), c, Mr.finds(Bl.Lane.fs(x), gs, m, f), h)

def rel.to(r: Nt.Res, +q: Nt.Res, +t: Nt.Res, +no: {Cs.Bad(t) == False{} : Bool}, +e: {r == t : Nt.Res}, h: Mr.Rel(r, q)) -> {q == t : Nt.Res}:
  match r e h:
    case Nt.Res.ret{+w, +s} e +h:
      Equal.trans(Nt.Res, q, Nt.Res.ret{w, s}, t, Equal.sym(Nt.Res, Nt.Res.ret{w, s}, q, h), e)
    case Nt.Res.trap{} e +h:
      Equal.trans(Nt.Res, q, Nt.Res.trap{}, t, Equal.sym(Nt.Res, Nt.Res.trap{}, q, h), e)
    case Nt.Res.wrong{} e _:
      K.ft({q == t : Nt.Res}, (%Equal.sym(Nt.Res, Nt.Res.wrong{}, t, e) : {Cs.Bad(_) == False{} : Bool}; no))
    case Nt.Res.more{} e +h:
      Equal.trans(Nt.Res, q, Nt.Res.more{}, t, Equal.sym(Nt.Res, Nt.Res.more{}, q, h), e)

def run.on(+x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +n: Nat, +c: Nt.Ins, +ws: Ws(), +s: Nt.State, +t: Nt.Res, +no: {Cs.Bad(t) == False{} : Bool}, +e: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == t : Nt.Res}) -> {Ho.run(n, c, ws, s, gs) == t : Nt.Res}:
  rel.to(Ho.run(n, c, ws, s, Bl.Lane.fs(x)), Ho.run(n, c, ws, s, gs), t, no, e, Wd.hop(n, c, ws, s, Bl.Lane.fs(x), gs, m))

def fun.up(+d: Maybe<&2, Nt.Fun>, +e: Maybe<&2, Nt.Fun>, +u: Nt.Fun, h: Mr.Finds(d, e), +a: {d == Some{u} : Maybe<&2, Nt.Fun>}) -> {e == Some{u} : Maybe<&2, Nt.Fun>}:
  match h:
    case Inl{+no}:
      K.none.some(Nt.Fun, {e == Some{u} : Maybe<&2, Nt.Fun>}, u, Equal.trans(Maybe<&2, Nt.Fun>, None{}, d, Some{u}, Equal.sym(Maybe<&2, Nt.Fun>, d, None{}, no), a))
    case Inr{+b}:
      Equal.trans(Maybe<&2, Nt.Fun>, e, d, Some{u}, Equal.sym(Maybe<&2, Nt.Fun>, d, e, b), a)

def asked.on(+x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +f: Nt.Fn, +ws: Ws(), +w: Nt.Wd, +us: Ws(), +g: Nt.Fn, h: Tw.Asked(Bl.Lane.fs(x), f, ws, w, us, g)) -> Tw.Asked(gs, f, ws, w, us, g):
  match h:
    case Tuple{+a, Tuple{+b, Inl{+c}}}:
      (a, (b, Inl{code.on(x, gs, m, f, us, Rl.Collect.code(List.length(&2, Nt.Wd, ws)), c)}))
    case Tuple{+a, Tuple{+b, Inr{+c}}}:
      (a, (b, Inr{fun.up(Nt.Fun.find(Bl.Lane.fs(x), f), Nt.Fun.find(gs, f), Rt.Fun.collect(List.length(&2, Nt.Wd, ws)), Mr.finds(Bl.Lane.fs(x), gs, m, f), c)}))

# What is found
# -------------

def Alone(+i: Nat, +fns: Fns(), +gs: Fs(), x: P.Stop, +e: Nt.Res) -> Data:
  match x:
    case P.Stop{+n, +f, +ws, +s}:
      Wy.Alone.run(i, fns, gs, n, f, ws, s, e)

# from the place x to the aim a: the places between, and no call before
def Found(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +z: P.Stop) -> Data:
  Gc.And(Hp.Ex(List<&2, P.Stop>, ks => Wa.Way(ks, a, gs, Gd.Fix.layout(x), Ss.Fix.q(x), z)), Hp.Ex(Nat, i => Alone(i, N.Fns(Ss.Fix.bs(x)), gs, z, Wy.Aim.goal(a))))

def At(+n: Nat, +f: Nt.Fn, +ws: Ws(), +p: Bl.Where, +h: Ss.Here) -> P.Stop:
  P.Stop{n, f, ws, Bl.Lane.state(p, h)}

def good(x: Ss.Fix, +n: Nat, +f: Nt.Fn, +ws: Ws(), p: Bl.Where, h: Ss.Here, b: To.Bounded(x, h)) -> Wa.Good(Gd.Fix.layout(x), Ss.Fix.q(x), At(n, f, ws, p, h)):
  match x p h b:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, +us, _, _, _, _} Ss.Here{_, +r, _, _, _} b:
      (r, (us, ({==}, b)))

def has.or(b: Bool, +c: Bool, +d: Bool, h: {(b || c) == False{} : Bool}, f: {c == False{} : Bool} -> {d == False{} : Bool}) -> {(b || d) == False{} : Bool}:
  match b h:
    case True{} h:
      h
    case False{} h:
      f(h)

def has.same(fs: Fns(), +f: Nt.Fn, h: {Tu.Fns.has(fs, f) == False{} : Bool}) -> {Wy.Fns.has(fs, f) == False{} : Bool}:
  match fs h:
    case Nil{} h:
      h
    case Con{+g, +rest} +h:
      has.or(Nt.Fn.is_eq(g, f), Tu.Fns.has(rest, f), Wy.Fns.has(rest, f), h, e => has.same(rest, f, e))

def Is.con(ws: Ws()) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def asked.con(ws: Ws(), +gs: Fs(), +w: Nt.Wd, +us: Ws(), +g: Nt.Fn, +e: {Is.con(ws) == True{} : Bool}, h: Tw.Asked(gs, Tw.Collector(ws), ws, w, us, g)) -> Hp.Ex(Nt.Wd, v => Hp.Ex(Ws(), vs => Hp.Ex(Nt.Wd, w2 => Tw.Asked(gs, Tw.Collector(ws), Con{v, vs}, w2, us, g)))):
  match ws e h:
    case Nil{} e _:
      K.ft(Hp.Ex(Nt.Wd, v => Hp.Ex(Ws(), vs => Hp.Ex(Nt.Wd, w2 => Tw.Asked(gs, Tw.Collector(Nil{}), Con{v, vs}, w2, us, g)))), Equal.sym(Bool, False{}, True{}, e))
    case Con{+v, +vs} _ h:
      (v, (vs, (w, h)))

# the program without a limit: the names of its functions are the same
def Bare(x: Ss.Fix) -> Ss.Fix:
  match x:
    case Ss.Fix{+y, _, +max, +st, +ps}:
      Ss.Fix{y, Gc.Lim.none{}, max, st, ps}

def name.collector(x: Ss.Fix, +n: Nat, +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +h: Gc.Le(n, Nu.n40())) -> {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), Nt.Fn.rt{Sl.Rt.collect(n)}) == False{} : Bool}:
  match x fine lanes:
    case Ss.Fix{+y, +q, +max, +st, +ps} +fine0 +lanes0:
      On.collector(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, n, fine0, lanes0, h)

def name.output(x: Ss.Fix, +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x))) -> {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), Nt.Fn.rt{Sl.Rt.output()}) == False{} : Bool}:
  match x fine lanes:
    case Ss.Fix{+y, +q, +max, +st, +ps} +fine0 +lanes0:
      On.output(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, fine0, lanes0)

# over the collector, which goes on elsewhere or comes back
def once(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +ws: Ws(), +s: Nt.State, +j: Nat, +f1: Nt.Fn, +us: Ws(), +t: Nt.State, +cd: Bl.Code.is(x, f, ws, c),
  +g: Wa.Good(Gd.Fix.layout(x), Ss.Fix.q(x), P.Stop{j, f1, us, t}), w: Tw.Once(Bl.Lane.fs(x), n, c, ws, s, j, f1, us, t), h: Found(x, a, gs, P.Stop{j, f1, us, t})) -> Found(x, a, gs, P.Stop{n, f, ws, s}):
  ((_, +ef), ((_, +few), +er)) = w
  ((+ks, way), (+i, al)) = h
  +cu = code.on(x, gs, m, f, ws, c, cd)
  +go = run.on(x, gs, m, n, c, ws, s, Ho.tail(j, f1, us, t), {==}, er)
  ((Con{P.Stop{j, f1, us, t}, ks}, (c, ((cu, go), (g, way)))),
    (1n+i, (c, (j, (f1, (us, (t, (cu, (go, (Inl{has.same(N.Fns(Ss.Fix.bs(x)), f1, (%Equal.sym(Nt.Fn, f1, Tw.Collector(ws), ef) : {Tu.Fns.has(N.Fns(Ss.Fix.bs(x)), _) == False{} : Bool}; name.collector(x, List.length(&2, Nt.Wd, ws), fine, lanes, few)))}, al))))))))))

def back(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +j: Nat, +d: Nt.Ins, +ws: Ws(), +vs: Ws(), +s: Nt.State, +f1: Nt.Fn, +us: Ws(), +t: Nt.State, +con: {Is.con(ws) == True{} : Bool}, +cd: Bl.Code.is(x, Tw.Collector(ws), vs, d),
  +g: Wa.Good(Gd.Fix.layout(x), Ss.Fix.q(x), P.Stop{j, f1, us, t}), +er: {Ho.run(1n+j, d, vs, s, Bl.Lane.fs(x)) == Ho.tail(j, f1, us, t) : Nt.Res}, as: Hp.Ex(Nt.Wd, w => Tw.Asked(Bl.Lane.fs(x), Tw.Collector(ws), ws, w, vs, f1)), h: Found(x, a, gs, P.Stop{j, f1, us, t})) -> Found(x, a, gs, P.Stop{1n+j, Tw.Collector(ws), vs, s}):
  (+w, as) = as
  ((+ks, way), (+i, al)) = h
  +cu = code.on(x, gs, m, Tw.Collector(ws), vs, d, cd)
  +go = run.on(x, gs, m, 1n+j, d, vs, s, Ho.tail(j, f1, us, t), {==}, er)
  ((Con{P.Stop{j, f1, us, t}, ks}, (d, ((cu, go), (g, way)))), (1n+i, (d, (j, (f1, (us, (t, (cu, (go, (Inr{asked.con(ws, gs, w, vs, f1, con, asked.on(x, gs, m, Tw.Collector(ws), ws, w, vs, f1, as))}, al))))))))))

def like(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Ws(), +h: Ss.Here, +j: Nat, +f1: Nt.Fn, +us: Ws(), +k: Ss.Here, +en: {n == j : Nat}, +ef: {f == f1 : Nt.Fn}, +ew: {ws == us : Ws()}, +eh: {h == k : Ss.Here}, t: Found(x, a, gs, At(j, f1, us, p, k))) -> Found(x, a, gs, At(n, f, ws, p, h)):
  %Equal.sym(Nat, n, j, en) : Found(x, a, gs, At(_, f, ws, p, h))
  %Equal.sym(Nt.Fn, f, f1, ef) : Found(x, a, gs, At(j, _, ws, p, h))
  %Equal.sym(Ws(), ws, us, ew) : Found(x, a, gs, At(j, f1, _, p, h))
  %Equal.sym(Ss.Here, h, k, eh) : Found(x, a, gs, At(j, f1, us, p, _))
  t

# LEMMA
def before(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +p: Bl.Where, +n: Nat, +f: Nt.Fn, +ws: Ws(), +h: Ss.Here, +j: Nat, +f1: Nt.Fn, +us: Ws(), +k: Ss.Here, +con: {Is.con(ws) == True{} : Bool}, +b0: To.Bounded(x, h), +b1: To.Bounded(x, k),
  w: Bl.Without(x, p, n, f, ws, h, j, f1, us, k), t: Found(x, a, gs, At(j, f1, us, p, k))) -> Found(x, a, gs, At(n, f, ws, p, h)):
  match w:
    case Inl{Tuple{+en, Tuple{+ef, Tuple{+ew, +eh}}}}:
      like(x, a, gs, p, n, f, ws, h, j, f1, us, k, en, ef, ew, eh, t)
    case Inr{Tuple{+c, Tuple{+cd, Tuple{_, Inl{o}}}}}:
      once(x, a, gs, m, fine, lanes, n, f, c, ws, Bl.Lane.state(p, h), j, f1, us, Bl.Lane.state(p, k), cd, good(x, j, f1, us, p, k, b1), o, t)
    case Inr{Tuple{+c, Tuple{+cd, Tuple{_, Inr{Tuple{+vs, Tuple{+d, Tuple{Tuple{_, Tuple{+ef, as}}, Tuple{o, Tuple{+ed, +er}}}}}}}}}}:
      once(x, a, gs, m, fine, lanes, n, f, c, ws, Bl.Lane.state(p, h), 1n+j, Tw.Collector(ws), vs, Bl.Lane.state(p, h), cd, good(x, 1n+j, Tw.Collector(ws), vs, p, h, b0), o,
        back(x, a, gs, m, j, d, ws, vs, Bl.Lane.state(p, h), f1, us, Bl.Lane.state(p, k), con, ed, good(x, j, f1, us, p, k, b1), (%ef : {Ho.run(1n+j, d, vs, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ho.tail(j, _, us, Bl.Lane.state(p, k)) : Nt.Res}; er), (%ef : Hp.Ex(Nt.Wd, w => Tw.Asked(Bl.Lane.fs(x), Tw.Collector(ws), ws, w, vs, _)); as), t))

# The last function
# -----------------

# the next call is the aim
def to.stop(+x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +n: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +c: Nt.Ins, +j: Nat, +f2: Nt.Fn, +us: Ws(), +t: Nt.State, +cd: Bl.Code.is(x, f, ws, c), +g: Wa.Good(Gd.Fix.layout(x), Ss.Fix.q(x), P.Stop{j, f2, us, t}), +er: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Ho.tail(j, f2, us, t) : Nt.Res}) ->
  Found(x, Wk.Aim.stop{P.Stop{j, f2, us, t}}, gs, P.Stop{n, f, ws, s}):
  +cu = code.on(x, gs, m, f, ws, c, cd)
  +go = run.on(x, gs, m, n, c, ws, s, Ho.tail(j, f2, us, t), {==}, er)
  (([P.Stop{j, f2, us, t}], (c, ((cu, go), (g, {==})))), (0n, (c, (cu, go))))

# the aim of a run that ends with r
def Aim.of(r: Nt.Res) -> Wk.Aim:
  match r:
    case Nt.Res.ret{+w, +s}:
      Wk.Aim.last{w, s}
    case _:
      Wk.Aim.trap{}

# r is an end
def Ended(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case Nt.Res.trap{}:
      True{}
    case _:
      False{}

def to.end(r: Nt.Res, +x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +n: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +c: Nt.Ins, +ok: {Ended(r) == True{} : Bool}, +cd: Bl.Code.is(x, f, ws, c), +er: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Bl.Last.is(r) : Nt.Res}) -> Found(x, Aim.of(r), gs, P.Stop{n, f, ws, s}):
  match r ok er:
    case Nt.Res.ret{+w, +t} _ +er:
      +cu = code.on(x, gs, m, f, ws, c, cd)
      +go = run.on(x, gs, m, n, c, ws, s, Ho.done(w, t), {==}, er)
      ((Nil{}, (c, (cu, (%Equal.sym(Nt.Res, Ho.run(n, c, ws, s, gs), Ho.done(w, t), go) : {Wa.Is.tail(_) == False{} : Bool}; {==})))), (0n, (c, (cu, go))))
    case Nt.Res.trap{} _ +er:
      +cu = code.on(x, gs, m, f, ws, c, cd)
      +go = run.on(x, gs, m, n, c, ws, s, Nt.Res.trap{}, {==}, er)
      ((Nil{}, (c, (cu, (%Equal.sym(Nt.Res, Ho.run(n, c, ws, s, gs), Nt.Res.trap{}, go) : {Wa.Is.tail(_) == False{} : Bool}; {==})))), (0n, (c, (cu, go))))
    case Nt.Res.wrong{} ok _:
      K.ff(Found(x, Wk.Aim.trap{}, gs, P.Stop{n, f, ws, s}), ok)
    case Nt.Res.more{} ok _:
      K.ff(Found(x, Wk.Aim.trap{}, gs, P.Stop{n, f, ws, s}), ok)

# over the function that writes the status
def over(+x: Ss.Fix, +a: Wk.Aim, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +n: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +c: Nt.Ins, +j: Nat, +us: Ws(), +t: Nt.State, +cd: Bl.Code.is(x, f, ws, c), +g: Wa.Good(Gd.Fix.layout(x), Ss.Fix.q(x), P.Stop{j, Nt.Fn.rt{Sl.Rt.output()}, us, t}),
  +er: {Ho.run(n, c, ws, s, Bl.Lane.fs(x)) == Ho.tail(j, Nt.Fn.rt{Sl.Rt.output()}, us, t) : Nt.Res}, h: Found(x, a, gs, P.Stop{j, Nt.Fn.rt{Sl.Rt.output()}, us, t})) -> Found(x, a, gs, P.Stop{n, f, ws, s}):
  ((+ks, way), (+i, al)) = h
  +cu = code.on(x, gs, m, f, ws, c, cd)
  +go = run.on(x, gs, m, n, c, ws, s, Ho.tail(j, Nt.Fn.rt{Sl.Rt.output()}, us, t), {==}, er)
  ((Con{P.Stop{j, Nt.Fn.rt{Sl.Rt.output()}, us, t}, ks}, (c, ((cu, go), (g, way)))),
    (1n+i, (c, (j, (Nt.Fn.rt{Sl.Rt.output()}, (us, (t, (cu, (go, (Inl{has.same(N.Fns(Ss.Fix.bs(x)), Nt.Fn.rt{Sl.Rt.output()}, name.output(x, fine, lanes))}, al))))))))))

def quits(+r: Nt.Res, +x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +p: Bl.Where, +j: Nat, +f: Nt.Fn, +vs: Ws(), +h: Ss.Here, +c: Nt.Ins, +ok: {Ended(r) == True{} : Bool}, +cd: Bl.Code.is(x, f, vs, c), q: To.Quits.low(x, p, j, c, vs, h, r)) -> Found(x, Aim.of(r), gs, At(j, f, vs, p, h)):
  match q:
    case Inl{+e}:
      to.end(r, x, gs, m, j, f, vs, Bl.Lane.state(p, h), c, ok, cd, e)
    case Inr{Tuple{+i, Tuple{+us, Tuple{+k, Tuple{+d, Tuple{+b, Tuple{+e, Tuple{+cd2, +e2}}}}}}}}:
      over(x, Aim.of(r), gs, m, fine, lanes, j, f, vs, Bl.Lane.state(p, h), c, i, us, Bl.Lane.state(p, k), cd, good(x, i, Nt.Fn.rt{Sl.Rt.output()}, us, p, k, b), e, to.end(r, x, gs, m, i, Nt.Fn.rt{Sl.Rt.output()}, us, Bl.Lane.state(p, k), d, ok, cd2, e2))

# The next call, and the end
# --------------------------

def named(+f: Nt.Fn, +g: Nt.Fn, +o: Ss.Go, +a: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +b: {Ss.Go.fn(o) == Some{g} : Maybe<&2, Nt.Fn>}) -> {f == g : Nt.Fn}:
  K.some.inj(Nt.Fn, f, g, Equal.trans(Maybe<&2, Nt.Fn>, Some{f}, Ss.Go.fn(o), Some{g}, Equal.sym(Maybe<&2, Nt.Fn>, Ss.Go.fn(o), Some{f}, a), b))

# LEMMA
def next(+x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Ws(), +f: Nt.Fn, +c: Ss.Call, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +f2: Nt.Fn, +us: Ws(), +k: Ss.Here, +con: {Is.con(ws) == True{} : Bool}, +b0: To.Bounded(x, h), +b2: To.Bounded(x, k),
  +nf: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +nf2: {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}, nc: To.Next.call(x, p, h, n, o, ws, c, d, j, o2, us, k)) -> Found(x, Wk.Aim.stop{At(j, f2, us, p, k)}, gs, At(n, f, ws, p, h)):
  (+g, (+g2, (+j1, (+f1, (+vs, (+h1, (+c1, (+as, ((+e1, +e2), ((w, +b1), (+cd1, (+hr, _)))))))))))) = nc
  +er = {Kl.last.hop(as, j1, c1, vs, Bl.Lane.state(p, h1), Bl.Lane.fs(x), j, g2, us, Bl.Lane.state(p, k), hr) : {Ho.run(j1, c1, vs, Bl.Lane.state(p, h1), Bl.Lane.fs(x)) == Ho.tail(j, g2, us, Bl.Lane.state(p, k)) : Nt.Res}}
  %named(g, f, o, e1, nf) : Found(x, Wk.Aim.stop{At(j, f2, us, p, k)}, gs, At(n, _, ws, p, h))
  %named(g2, f2, o2, e2, nf2) : Found(x, Wk.Aim.stop{At(j, _, us, p, k)}, gs, At(n, g, ws, p, h))
  before(x, Wk.Aim.stop{At(j, g2, us, p, k)}, gs, m, fine, lanes, p, n, g, ws, h, j1, f1, vs, h1, con, b0, b1, w, to.stop(x, gs, m, j1, f1, vs, Bl.Lane.state(p, h1), c1, j, g2, us, Bl.Lane.state(p, k), cd1, good(x, j, g2, us, p, k, b2), er))

# LEMMA
def end(+r: Nt.Res, +x: Ss.Fix, +gs: Fs(), +m: Mr.More(Bl.Lane.fs(x), gs), +fine: Nm.Fix.fine(Bare(x)), +lanes: Bl.Fix.lanes(Bare(x)), +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Ws(), +f: Nt.Fn, +ok: {Ended(r) == True{} : Bool}, +con: {Is.con(ws) == True{} : Bool}, +b0: To.Bounded(x, h), +nf: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, ne: To.Next.end(x, p, h, n, o, ws, r)) ->
  Found(x, Aim.of(r), gs, At(n, f, ws, p, h)):
  (+g, (+j1, (+f1, (+vs, (+h1, (+c1, (+e1, ((w, +b1), (+cd1, q))))))))) = ne
  %named(g, f, o, e1, nf) : Found(x, Aim.of(r), gs, At(n, _, ws, p, h))
  before(x, Aim.of(r), gs, m, fine, lanes, p, n, g, ws, h, j1, f1, vs, h1, con, b0, b1, w, quits(r, x, gs, m, fine, lanes, p, j1, f1, vs, h1, c1, ok, cd1, q))
