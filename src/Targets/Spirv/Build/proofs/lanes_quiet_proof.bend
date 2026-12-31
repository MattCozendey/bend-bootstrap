# The proof of Quiet.fine
# =======================
#
# Along the steps of the owner: its values e and those of the helper u are the same but for the holes hs, and the code is quiet for these holes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/proofs/vals.bend as Vs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_walk.bend as Lw
import ../../../../Compiler/Select/forks.bend as Fk
import ./lanes_quiet_way.bend as Q
import ./lanes_quiet.bend as S
import ./lanes_quiet_next.bend as N

def Twin(+bs: P.Bls(), +t: Fl.State, +v: Fl.State) -> Data:
  Gc.And({W.Code.of(v) == W.Code.of(t) : Fl.Code}, Gc.And(A.T(S.Frames.are_like(B.frames.of(t), B.frames.of(v))), S.Next.fine(bs, t, v)))

# js: the frames on which the walk to the call beside starts
def Out(+j: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +u: Fl.Val, +gs: P.Fs(), +js: P.Fs(), +t: Fl.State) -> Data:
  Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Beside.find(j, bs, Wa.St(c, u, js), hs) == Some{r} : W.MB()}), Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Wa.St(c, u, gs), v), Twin(bs, t, v))))

def Later(+m: Nat, +bs: P.Bls()) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+u: Fl.Val -> @+fs: P.Fs() -> @+gs: P.Fs() -> @+js: P.Fs() -> @+t: Fl.State ->
    A.Same(hs, e, u) -> Te.Terms(True{}, e, u) -> A.T(S.Frames.are_like(fs, gs)) -> Q.Ok(c, Fl.Val.length(e), hs) -> Fg.Goes(m, bs, Wa.St(c, e, fs), t) -> Out(m, bs, c, hs, u, gs, js, t)

def long(+c: Fl.Code, +e: Fl.Val, +vs: Fl.Val, +hs: Nc.Holes(), h: Q.Ok(c, Nat.add(Fl.Val.length(vs), Fl.Val.length(e)), hs)) -> Q.Ok(c, Fl.Val.length(Fl.Val.append(e, vs)), hs):
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.append(e, vs)), Nat.add(Fl.Val.length(vs), Fl.Val.length(e)),
    Equal.trans(Nat, Fl.Val.length(Fl.Val.append(e, vs)), Nat.add(Fl.Val.length(e), Fl.Val.length(vs)), Nat.add(Fl.Val.length(vs), Fl.Val.length(e)), Vs.length.append(e, vs), K.add.comm(Fl.Val.length(e), Fl.Val.length(vs)))) : Q.Ok(c, _, hs)
  h

def out.up(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +u: Fl.Val, +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +c2: Fl.Code, +hs2: Nc.Holes(), +u2: Fl.Val, +gs2: P.Fs(), +js2: P.Fs(), +l: A.F(Ex.Leaver(c)),
  f: {Nc.Beside.find(1n+m, bs, Wa.St(c, u, js), hs) == Nc.Beside.find(m, bs, Wa.St(c2, u2, js2), hs2) : W.MB()}, q: {Fl.State.step(bs, Fl.State{c, u, gs}) == Wa.St(c2, u2, gs2) : Fl.Step},
  h: Out(m, bs, c2, hs2, u2, gs2, js2, t)) -> Out(1n+m, bs, c, hs, u, gs, js, t):
  match h:
    case Inl{Tuple{+r, +x}}:
      Inl{(r, Equal.trans(W.MB(), Nc.Beside.find(1n+m, bs, Wa.St(c, u, js), hs), Nc.Beside.find(m, bs, Wa.St(c2, u2, js2), hs2), Some{r}, f, x))}
    case Inr{Tuple{+v, Tuple{+g, +w}}}:
      Inr{(v, (W.goes.up(m, bs, c, u, gs, v, Wa.St(c2, u2, gs2), l, q, g), w))}

# An instruction that uses no hole
# --------------------------------

def find.act(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, w: {N.Does(bs, c, hs, e, t) == o : Ac.Act}, +u: Fl.Val, s: A.Same(hs, e, u), +js: P.Fs()) ->
  {Nc.Beside.find(1n+m, bs, Wa.St(c, u, js), hs) == Nc.Beside.find(m, bs, Ac.Act.step(o, u, js), hs) : W.MB()}:
  %N.does(bs, c, hs, e, t, o, w, u, s, js) : {Nc.Beside.find(1n+m, bs, Wa.St(c, u, js), hs) == Nc.Beside.find(m, bs, _, hs) : W.MB()}
  Wa.goes(c, m, bs, hs, t, u, js)

def kid.ok(+c: Fl.Code, +d: Fl.Code, +k: Nat, +n: Nat, +hs: Nc.Holes(), t: A.T(Ac.Head(c, hs)), ok: Q.Ok(c, n, hs), h: Ac.Good(Ac.Want.kid{c}, d, k)) -> Q.Ok(d, Nat.add(k, n), hs):
  (+i, q) = h
  Q.kid.ok(c, i, Ac.Kid{d, k}, n, hs, t, q, ok)

def head.out(o: Ac.Act, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(c, Fl.Val.length(e), hs), +y: A.T(Ac.Head(c, hs)), +z: A.F(Ex.Leaver(c)), +w: {N.Does(bs, c, hs, e, y) == o : Ac.Act}, h: Fg.Goes(1n+m, bs, Wa.St(c, e, fs), t), ih: Later(m, bs)) ->
  Out(1n+m, bs, c, hs, u, gs, js, t):
  match o:
    case Ac.Act.stay{+d}:
      out.up(m, bs, c, hs, u, gs, js, t, d, hs, u, gs, js, z, find.act(m, bs, c, hs, e, y, Ac.Act.stay{d}, w, u, s, js), N.does(bs, c, hs, e, y, Ac.Act.stay{d}, w, u, s, gs),
        ih(d, hs, e, u, fs, gs, js, t, s, ts, l, kid.ok(c, d, 0n, Fl.Val.length(e), hs, y, ok, N.does.kid(bs, c, hs, e, y, Ac.Act.stay{d}, w)),
          Fg.goes.step(m, bs, c, e, fs, t, Wa.St(d, e, fs), z, N.does(bs, c, hs, e, y, Ac.Act.stay{d}, w, e, A.same.refl(hs, e), fs), h)))
    case Ac.Act.bind{+d, +vs}:
      out.up(m, bs, c, hs, u, gs, js, t, d, hs, Fl.Val.append(u, vs), gs, js, z, find.act(m, bs, c, hs, e, y, Ac.Act.bind{d, vs}, w, u, s, js), N.does(bs, c, hs, e, y, Ac.Act.bind{d, vs}, w, u, s, gs),
        ih(d, hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs), fs, gs, js, t, A.same.append(hs, e, u, vs, s), Te.terms.append(True{}, e, u, vs, A.same.length(hs, e, u, s), ts), l,
          long(d, e, vs, hs, kid.ok(c, d, Fl.Val.length(vs), Fl.Val.length(e), hs, y, ok, N.does.kid(bs, c, hs, e, y, Ac.Act.bind{d, vs}, w))),
          Fg.goes.step(m, bs, c, e, fs, t, Wa.St(d, Fl.Val.append(e, vs), fs), z, N.does(bs, c, hs, e, y, Ac.Act.bind{d, vs}, w, e, A.same.refl(hs, e), fs), h)))
    case Ac.Act.stuck{}:
      Fg.goes.stuck(Out(1n+m, bs, c, hs, u, gs, js, t), m, bs, t, Fg.goes.step(m, bs, c, e, fs, t, Fl.Step.stuck{}, z, N.does(bs, c, hs, e, y, Ac.Act.stuck{}, w, e, A.same.refl(hs, e), fs), h))
    case Ac.Act.wrong{}:
      Fg.goes.not(Out(1n+m, bs, c, hs, u, gs, js, t), m, bs, t, Fg.goes.step(m, bs, c, e, fs, t, Fl.Step.wrong{}, z, N.does(bs, c, hs, e, y, Ac.Act.wrong{}, w, e, A.same.refl(hs, e), fs), h))

# A hole in a cell
# ----------------

def cell.on(+m: Nat, +bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(Fl.Code.op{o, d}, Fl.Val.length(e), hs), +p: A.F(Nc.Op.is_there(o, hs)), +z: A.T(Nc.Op.is_cell(o)), +v: Fl.Val, +q: {Fl.Op.is_fine(o, e) == True{} : Bool}, +r: {Fl.Op.run(o, e) == Some{v} : A.MV()},
  g: Te.Got(Fl.Op.run(o, u)), h: Fg.Goes(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), fs), t), ih: Later(m, bs)) -> Out(1n+m, bs, Fl.Code.op{o, d}, hs, u, gs, js, t):
  (+w, +rw) = g
  +fu = Te.cell.fine(True{}, e, u, o, ts, {==}, z, q)
  out.up(m, bs, Fl.Code.op{o, d}, hs, u, gs, js, t, d, Con{Fl.Val.length(e), hs}, Fl.Val.append(u, A.One(w)), gs, js, {==},
    Re.cell.find(m, bs, o, d, u, hs, js, Fl.Val.length(e), Re.Cell(True{}, Some{w}, d, u, js), Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), p, z, Re.cell.step(bs, o, d, u, js, True{}, Some{w}, fu, rw)),
    Re.cell.step(bs, o, d, u, gs, True{}, Some{w}, fu, rw),
    ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(w)), fs, gs, js, t, A.same.cell(hs, e, u, v, w, s),
      Te.terms.cell(True{}, e, u, v, w, A.same.length(hs, e, u, s), ts, Te.cell.term(e, u, o, v, w, r, rw, z, fu)), l,
      long(d, e, A.One(v), Con{Fl.Val.length(e), hs}, Q.ok.op(o, d, Fl.Val.length(e), hs, Con{Fl.Val.length(e), hs}, Fg.cell.holes(o, Fl.Val.length(e), hs, p, z), ok)), h))

def cell.out(b: Bool, n: A.MV(), +m: Nat, +bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(Fl.Code.op{o, d}, Fl.Val.length(e), hs), +p: A.F(Nc.Op.is_there(o, hs)), +z: A.T(Nc.Op.is_cell(o)), +q: {Fl.Op.is_fine(o, e) == b : Bool}, +r: {Fl.Op.run(o, e) == n : A.MV()},
  h: Fg.Goes(m, bs, Re.Cell(b, n, d, e, fs), t), ih: Later(m, bs)) -> Out(1n+m, bs, Fl.Code.op{o, d}, hs, u, gs, js, t):
  match b n:
    case True{} Some{+v}:
      cell.on(m, bs, o, d, hs, e, u, fs, gs, js, t, s, ts, l, ok, p, z, v, q, r, Te.cell.got(e, u, o, v, A.same.length(hs, e, u, s), z, r), h, ih)
    case True{} None{}:
      Fg.goes.not(Out(1n+m, bs, Fl.Code.op{o, d}, hs, u, gs, js, t), m, bs, t, h)
    case False{} _:
      Fg.goes.not(Out(1n+m, bs, Fl.Code.op{o, d}, hs, u, gs, js, t), m, bs, t, h)

# A push
# ------

def rest.ok(w: Fk.Way, r: Nc.Reads, +b: Bool, a: Q.Alike(w, r), n: A.F(Nc.Reads.is_beside(r)), ok: A.T(Fk.Way.is_ok(Fk.Way.push(b, w)))) -> A.T(Fk.Way.is_ok(w)):
  match w r:
    case Fk.Way{True{}, True{}, +k} Nc.Reads{+t, +c, _}:
      K.ft(A.T(k), Equal.trans(Bool, True{}, t && c, False{}, Equal.cong(Nc.Reads, Bool, z => Q.R.there(z) && Q.R.calls(z), Nc.Reads{True{}, True{}, Nil{}}, Nc.Reads{t, c, Nil{}}, a), n))
    case Fk.Way{True{}, False{}, _} Nc.Reads{_, _, _}:
      ok
    case Fk.Way{False{}, True{}, _} Nc.Reads{_, _, _}:
      ok
    case Fk.Way{False{}, False{}, _} Nc.Reads{_, _, _}:
      ok

def push.like(+g: Nt.Fn, +ws: Fl.Val, +ws2: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), n: {Fl.Val.length(ws) == Fl.Val.length(ws2) : Nat}, l: A.T(S.Frames.are_like(fs, gs))) -> A.T(S.Frames.are_like(Con{Fl.Frame{g, ws}, fs}, Con{Fl.Frame{g, ws2}, gs})):
  K.and.i(Nt.Fn.is_eq(g, g) && Nat.is_eq(Fl.Val.length(ws), Fl.Val.length(ws2)), S.Frames.are_like(fs, gs),
    K.and.i(Nt.Fn.is_eq(g, g), Nat.is_eq(Fl.Val.length(ws), Fl.Val.length(ws2)), Sa.fn.refl(g), (%n : A.T(Nat.is_eq(Fl.Val.length(ws), _)); K.eq.refl(Fl.Val.length(ws)))), l)

def push.on(ok2: Bool, +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs), +ws: Fl.Val, +ws2: Fl.Val, +q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}, +q2: {Fl.Atom.vals(u, as) == Some{ws2} : A.MV()}, +p: {Re.Is.b(d, e, hs) == ok2 : Bool},
  h: Fg.Goes(m, bs, Wa.St(d, e, Con{Fl.Frame{g, ws}, fs}), t), ih: Later(m, bs)) -> Out(1n+m, bs, Fl.Code.push{g, as, d}, hs, u, gs, js, t):
  match ok2:
    case True{}:
      Inl{(Nc.Beside{d, u, hs, Fl.Frame{g, ws2}, Nc.Holes.frame(as, hs), js}, Re.pushed(m, bs, g, as, d, u, hs, js, True{}, Some{ws2}, Re.same.b(d, e, u, hs, True{}, A.same.length(hs, e, u, s), p), q2))}
    case False{}:
      out.up(m, bs, Fl.Code.push{g, as, d}, hs, u, gs, js, t, d, hs, u, Con{Fl.Frame{g, ws2}, gs}, Con{Fl.Frame{g, ws2}, js}, {==},
        Re.pushed(m, bs, g, as, d, u, hs, js, False{}, Some{ws2}, Re.same.b(d, e, u, hs, False{}, A.same.length(hs, e, u, s), p), q2), Re.push.on(bs, g, as, d, u, ws2, gs, q2),
        ih(d, hs, e, u, Con{Fl.Frame{g, ws}, fs}, Con{Fl.Frame{g, ws2}, gs}, Con{Fl.Frame{g, ws2}, js}, t, s, ts, push.like(g, ws, ws2, fs, gs, N.vals.long(e, u, as, ws, ws2, q, q2), l),
          rest.ok(Fk.Code.way(d, Fl.Val.length(e), hs), Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{}), Nc.Atoms.are_there(as, hs), Q.alike(d, Fl.Val.length(e), hs, Nil{}), p, ok), h))

def push.got(+m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs), +ws: Fl.Val, +q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}, w: Te.Got(Fl.Atom.vals(u, as)),
  h: Fg.Goes(m, bs, Wa.St(d, e, Con{Fl.Frame{g, ws}, fs}), t), ih: Later(m, bs)) -> Out(1n+m, bs, Fl.Code.push{g, as, d}, hs, u, gs, js, t):
  (+ws2, +q2) = w
  push.on(Re.Is.b(d, e, hs), m, bs, g, as, d, hs, e, u, fs, gs, js, t, s, ts, l, ok, ws, ws2, q, q2, {==}, h, ih)

def push.out(v: A.MV(), +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(Fl.Code.push{g, as, d}, Fl.Val.length(e), hs), +q: {Fl.Atom.vals(e, as) == v : A.MV()},
  h: Fg.Goes(m, bs, Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}), t), ih: Later(m, bs)) -> Out(1n+m, bs, Fl.Code.push{g, as, d}, hs, u, gs, js, t):
  match v:
    case Some{+ws}:
      push.got(m, bs, g, as, d, hs, e, u, fs, gs, js, t, s, ts, l, ok, ws, q, Re.vals.got(e, u, as, ws, A.same.length(hs, e, u, s), q), h, ih)
    case None{}:
      Fg.goes.not(Out(1n+m, bs, Fl.Code.push{g, as, d}, hs, u, gs, js, t), m, bs, t, h)

# The walk
# --------

def sort.out(+c: Fl.Code, +hs: Nc.Holes(), y: Q.Sort(c, hs), +m: Nat, +bs: P.Bls(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u),
  +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(c, Fl.Val.length(e), hs), h: Fg.Goes(1n+m, bs, Wa.St(c, e, fs), t), ih: Later(m, bs)) -> Out(1n+m, bs, c, hs, u, gs, js, t):
  match y:
    case Inl{Tuple{+k, +z}}:
      head.out(N.Does(bs, c, hs, e, k), m, bs, c, hs, e, u, fs, gs, js, t, s, ts, l, ok, k, z, {==}, h, ih)
    case Inr{Inl{z}}:
      Fg.goes.out(Out(1n+m, bs, c, hs, u, gs, js, t), m, bs, c, e, fs, t, z, h)
    case Inr{Inr{Inl{Tuple{+o, Tuple{+d, Tuple{+q, Tuple{+p, +z}}}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.op{o, d}, q) : Out(1n+m, bs, _, hs, u, gs, js, t)
      cell.out(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, o, d, hs, e, u, fs, gs, js, t, s, ts, l, (%q : Q.Ok(_, Fl.Val.length(e), hs); ok), p, z, {==}, {==},
        Fg.goes.step(m, bs, Fl.Code.op{o, d}, e, fs, t, Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, fs), {==}, Re.cell.step(bs, o, d, e, fs, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==}),
          (%q : Fg.Goes(1n+m, bs, Wa.St(_, e, fs), t); h)), ih)
    case Inr{Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Out(1n+m, bs, _, hs, u, gs, js, t)
      push.out(Fl.Atom.vals(e, as), m, bs, g, as, d, hs, e, u, fs, gs, js, t, s, ts, l, (%q : Q.Ok(_, Fl.Val.length(e), hs); ok), {==},
        Fg.goes.step(m, bs, Fl.Code.push{g, as, d}, e, fs, t, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}}), {==}, {==}, (%q : Fg.Goes(1n+m, bs, Wa.St(_, e, fs), t); h)), ih)

def later(j: Nat, +bs: P.Bls()) -> Later(j, bs):
  match j:
    case 0n:
      +c => +hs => +e => +u => +fs => +gs => +js => +t => +s => +ts => +l => +ok => h =>
        Inr{(Fl.State{c, u, gs}, ({==}, (%Lw.same.state(t, c, e, fs, h) : Twin(bs, _, Fl.State{c, u, gs}); ({==}, (l, N.next(c, bs, hs, e, u, fs, gs, s, ts, l, ok))))))}
    case 1n+(+m):
      +c => +hs => +e => +u => +fs => +gs => +js => +t => +s => +ts => +l => +ok => h =>
        sort.out(c, hs, Q.sort(c, Fl.Val.length(e), hs, ok), m, bs, e, u, fs, gs, js, t, s, ts, l, ok, h, later(m, bs))

# The start of the block
# ----------------------

def start.at(+x: Fl.Val, +vs: Fl.Val, i: Nat, g: A.F(Nc.Holes.has([0n], i))) -> {Fl.Val.at(Fl.Val.con{x, vs}, i) == Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, vs}, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Some{x} == Some{Fl.Val.opq{}} : A.MV()}, g)
    case 1n+_:
      {==}

def start.same(+x: Fl.Val, +vs: Fl.Val) -> A.Same([0n], Fl.Val.con{x, vs}, Fl.Val.con{Fl.Val.opq{}, vs}):
  A.same.of([0n], Fl.Val.con{x, vs}, Fl.Val.con{Fl.Val.opq{}, vs}, ({==}, +i => g => start.at(x, vs, i, g)))

def like.refl(fs: P.Fs()) -> A.T(S.Frames.are_like(fs, fs)):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+g, +ws}, +r}:
      push.like(g, ws, ws, r, r, {==}, like.refl(r))

# m: the block of the frame
def Res(+m: Maybe<&2, Fl.Block>, +bs: P.Bls(), +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State) -> Data:
  Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Beside.find(j, bs, Fl.Step.enter(m, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]) == Some{r} : W.MB()}),
    Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.enter(m, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, js), v), Twin(bs, t, v))))

def start.go(b: Bool, +w: Fl.Way, +n: Nat, +c: Fl.Code, +bs: P.Bls(), +x: Fl.Val, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State, +e: {(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, 1n+Fl.Val.length(vs))) == b : Bool},
  ok: Q.Ok(c, n, [0n]), h: Fg.Goes(j, bs, Fl.Step.start(b, c, Fl.Val.con{x, vs}, js), t)) -> Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Beside.find(j, bs, Fl.Step.start(b, c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]) == Some{r} : W.MB()}),
    Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.start(b, c, Fl.Val.con{Fl.Val.opq{}, vs}, js), v), Twin(bs, t, v)))):
  match b:
    case True{}:
      later(j, bs)(c, [0n], Fl.Val.con{x, vs}, Fl.Val.con{Fl.Val.opq{}, vs}, js, js, Nil{}, t, start.same(x, vs), Te.terms.start([0n], Fl.Val.con{x, vs}, Fl.Val.con{Fl.Val.opq{}, vs}, start.same(x, vs)), like.refl(js),
        (%K.eq.nat(n, 1n+Fl.Val.length(vs), K.and.r(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(n, 1n+Fl.Val.length(vs)), e)) : Q.Ok(c, _, [0n]); ok), h)
    case False{}:
      Fg.goes.not(Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Beside.find(j, bs, Fl.Step.wrong{}, [0n]) == Some{r} : W.MB()}), Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.wrong{}, v), Twin(bs, t, v)))), j, bs, t, h)

def start.res(b: Bool, +w: Fl.Way, +n: Nat, +f: Nt.Fn, +c: Fl.Code, +bs: P.Bls(), +x: Fl.Val, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State, +e: {(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, 1n+Fl.Val.length(vs))) == b : Bool},
  ok: Q.Ok(c, n, [0n]), h: Fg.Goes(j, bs, Fl.Step.start(b, c, Fl.Val.con{x, vs}, js), t)) -> Res(Some{Fl.Block{f, w, n, c}}, bs, vs, js, j, t):
  %Equal.sym(Bool, Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, 1n+Fl.Val.length(vs)), b, e) : Gc.Alt(Hp.Ex(Nc.Beside, r => {Nc.Beside.find(j, bs, Fl.Step.start(_, c, Fl.Val.con{Fl.Val.opq{}, vs}, Nil{}), [0n]) == Some{r} : W.MB()}),
    Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.start(_, c, Fl.Val.con{Fl.Val.opq{}, vs}, js), v), Twin(bs, t, v))))
  start.go(b, w, n, c, bs, x, vs, js, j, t, e, ok, h)

def block.quiet(b: Fl.Block, +a: Fl.Block, e: {Some{b} == Some{a} : Maybe<&2, Fl.Block>}, q: A.T(Fk.Block.is_quiet(a))) -> A.T(Fk.Block.is_quiet(b)):
  +c = b
  %Equal.sym(Fl.Block, c, a, K.some.inj(Fl.Block, c, a, e)) : A.T(Fk.Block.is_quiet(_))
  q

def enter.res(m: Maybe<&2, Fl.Block>, +a: Fl.Block, +bs: P.Bls(), +x: Fl.Val, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State, e: {m == Some{a} : Maybe<&2, Fl.Block>}, q: A.T(Fk.Block.is_quiet(a)),
  h: Fg.Goes(j, bs, Fl.Step.enter(m, Fl.Way.frame{}, Fl.Val.con{x, vs}, js), t)) -> Res(m, bs, vs, js, j, t):
  match m:
    case Some{Fl.Block{+f, +w, +n, +c}}:
      start.res(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, 1n+Fl.Val.length(vs)), w, n, f, c, bs, x, vs, js, j, t, {==}, block.quiet(Fl.Block{f, w, n, c}, a, e, q), h)
    case None{}:
      K.none.some(Fl.Block, Res(None{}, bs, vs, js, j, t), a, e)

def quiet() -> S.Quiet.fine():
  +bs => +f => +vs => +x => +a => +js => +j => +t => e => q => h => enter.res(Fl.Block.find(bs, f), a, bs, x, vs, js, j, t, e, q, h)
