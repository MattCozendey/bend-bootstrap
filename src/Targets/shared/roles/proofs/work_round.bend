# A call of a helper comes to the next call
# =========================================
#
# A round of the low language (role_round.bend) says how a call c of the program ends. Here: when it makes the call d next, a helper that ran at c runs
# at d (Work.runs of state.bend). FACT further: d comes after steps of Flow, and the helper is further than before. FACT passed: d does the same as c.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Then
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./frames_over.bend as Fo
import ./job_next.bend as Jn
import ./main_end_spec.bend as Me
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th

def Us() -> Data:
  Ro.Table(Pa.Offer)

def Calls() -> Data:
  List<&2, Th.Call>

def Vals() -> Data:
  List<&2, Maybe<&2, Fl.Val>>

def Role.bs(r: Sa.Role) -> List<&2, Fl.Block>:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Ss.Fix.bs(x)

def Role.at(r: Sa.Role, +c: Ss.Call, +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Sa.Call.at(x, c, g, ws, h)

# the role makes the call d with p steps left, in the heap h that comes after h0
def Comes(+r: Sa.Role, +k: Nat, +h0: Ss.Here, +d: Ss.Call, +p: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, g => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h =>
    Gc.And({e == Ss.Go.run(p, g, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Gc.And(Role.at(r, d, g, ws, h), Rk.After(k, h0, h))))))

# The helper at the next call
# ---------------------------

def jobs.of(r: Sa.Role, +t: Ro.Talk, +us: Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> Jn.Role.jobs(r, us, k, i, c):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, ((j, _), _)) = w
      j

def moves(r: Sa.Role, +t: Ro.Talk, +us: Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +g0: Ss.Go, +ws0: List<&2, Nt.Wd>, +h0: Ss.Here, +n: Nat, +cv: Rk.Covers(n, Rk.Role.slots(r)), +j: Nat, +d: Ss.Call, +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0), jd: Jn.Role.jobs(r, us, k, j, d), at: Role.at(r, d, g, ws, h), +a: Rk.After(n, h0, h)) -> Sa.Work.runs(r, t, us, k, o, j, d, ds, vs, qs, g, ws, h):
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      (kp, ((_, df), (dn, (_, (ct, tk))))) = w
      (Rk.keeps(Sa.Role{x, gs, b, s, cs, q}, t, [Th.Call{k, o}], ds, qs, n, h0, h, cv, a, kp), ((jd, df), (Rk.dones(ds, vs, n, h0, h, a, dn), (at, (Rk.counts(ds, n, h0, h, Rk.covers.few(n, s, cv), a, ct), tk)))))

# d comes after i2 steps of Flow and one more
def jobs.next(r: Sa.Role, +us: Us(), +k: U32, +i: Nat, +c: Ss.Call, +i2: Nat, +s: Fl.State, +d: Ss.Call, h: Jn.Role.jobs(r, us, k, i, c), p: Ss.Path(i2, Role.bs(r), Ss.Call.step(Role.bs(r), c), s), +e: {Fl.State.step(Role.bs(r), s) == Ss.Call.step(Role.bs(r), d) : Fl.Step},
  +good: Ss.T(Ss.Call.is_good(d)), +over: Ss.T(Sa.Call.over(d))) -> Jn.Role.jobs(r, us, k, Nat.add(i, Nat.add(i2, 1n)), d):
  match r:
    case Sa.Role{+x, _, _, _, +cs, _}:
      Jn.goes(cs, Ss.Fix.bs(x), us, k, i, c, i2, s, d, h, p, e, good, over)

def jobs.same(r: Sa.Role, +us: Us(), +k: U32, +i: Nat, +c: Ss.Call, +d: Ss.Call, h: Jn.Role.jobs(r, us, k, i, c), +e: {Ss.Call.step(Role.bs(r), c) == Ss.Call.step(Role.bs(r), d) : Fl.Step}, +good: Ss.T(Ss.Call.is_good(d)), +over: Ss.T(Sa.Call.over(d))) -> Jn.Role.jobs(r, us, k, i, d):
  match r:
    case Sa.Role{+x, _, _, _, +cs, _}:
      Jn.same(cs, Ss.Fix.bs(x), us, k, i, c, d, h, e, good, over)

def good.of(r: Sa.Role, +d: Ss.Call, +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, at: Role.at(r, d, g, ws, h)) -> Ss.T(Ss.Call.is_good(d)):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, z))) = at
      z

# more steps of the call that runs: nearer to the end
def nearer(+qs: Th.Nexts(), +i: Nat, +m: Nat) -> St.Near.less(St.Runs.near(qs, i), St.Runs.near(qs, Nat.add(i, Nat.add(m, 1n)))):
  Inr{({==}, Inr{({==}, (%Equal.sym(Nat, Nat.add(m, 1n), 1n+m, (%K.add.comm(1n, m) : {_ == 1n+m : Nat}; {==})) : Gc.Lt(i, Nat.add(i, _)); %Equal.sym(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), K.add.succ(i, m)) : Gc.Lt(i, _); K.le.lt(i, 1n+Nat.add(i, m), K.le.add(i, m))))})}

# FACT
def further(+r: Sa.Role, +t: Ro.Talk, +us: Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +g0: Ss.Go, +ws0: List<&2, Nt.Wd>, +h0: Ss.Here, +n0: Nat, +cv: Rk.Covers(n0, Rk.Role.slots(r)), +i2: Nat, +s: Fl.State, +d: Ss.Call,
  +b: Nat, +n: Nat, +p: Nat, +e: Nt.Res, +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0), +ph: Ss.Path(i2, Role.bs(r), Ss.Call.step(Role.bs(r), c), s), +st: {Fl.State.step(Role.bs(r), s) == Ss.Call.step(Role.bs(r), d) : Fl.Step}, +over: Ss.T(Sa.Call.over(d)),
  +fu: St.Fuel(b, n, p), z: Comes(r, n0, h0, d, p, e)) -> St.Work.goes(r, t, us, St.Runs.near(qs, i), b, n, e):
  (+g, (+ws, (+h, (q, (+at, +a))))) = z
  +j = Nat.add(i, Nat.add(i2, 1n))
  (k, (o, (j, (d, (ds, (vs, (qs, (g, (ws, (h, (p, (q, (fu, (nearer(qs, i, i2),
    moves(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0, n0, cv, j, d, g, ws, h, w, jobs.next(r, us, k, i, c, i2, s, d, jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0, w), ph, st, good.of(r, d, g, ws, h, at), over), at, a)))))))))))))))

# the helper is at d, as far as it was at c
def At(+r: Sa.Role, +t: Ro.Talk, +us: Us(), +k: U32, +o: Pa.Offer, +i: Nat, +d: Ss.Call, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +p: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, g => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h => Gc.And({e == Ss.Go.run(p, g, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Sa.Work.runs(r, t, us, k, o, i, d, ds, vs, qs, g, ws, h)))))

# FACT
def passed(+r: Sa.Role, +t: Ro.Talk, +us: Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +g0: Ss.Go, +ws0: List<&2, Nt.Wd>, +h0: Ss.Here, +n0: Nat, +cv: Rk.Covers(n0, Rk.Role.slots(r)), +d: Ss.Call, +p: Nat, +e: Nt.Res,
  +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0), +st: {Ss.Call.step(Role.bs(r), c) == Ss.Call.step(Role.bs(r), d) : Fl.Step}, +over: Ss.T(Sa.Call.over(d)), z: Comes(r, n0, h0, d, p, e)) -> At(r, t, us, k, o, i, d, ds, vs, qs, p, e):
  (+g, (+ws, (+h, (q, (+at, +a))))) = z
  (g, (ws, (h, (q, moves(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0, n0, cv, i, d, g, ws, h, w, jobs.same(r, us, k, i, c, d, jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g0, ws0, h0, w), st, good.of(r, d, g, ws, h, at), over), at, a)))))

# More steps
# ----------

def fuel.on(+b: Nat, +c: Nat, +n: Nat, +m: Nat, +l: Nat, f: St.Fuel(b, n, m), g: St.Fuel(c, m, l)) -> St.Fuel(Nat.add(b, c), n, l):
  (+f1, +f2) = f
  (+g1, +g2) = g
  (K.lt.le.lt(l, m, n, g1, K.lt.weak(m, n, f1)), (%Equal.sym(Nat, Nat.add(Nat.add(b, c), l), Nat.add(b, Nat.add(c, l)), K.add.assoc(b, c, l)) : Gc.Le(n, _); K.le.trans(n, Nat.add(b, m), Nat.add(b, Nat.add(c, l)), f2, K.le.mono(b, m, Nat.add(c, l), g2))))

def less.on(+b: Nat, +c: Nat, +m: Nat, g: Gc.Lt(m, c)) -> Gc.Le(1n+Nat.add(b, m), Nat.add(b, c)):
  %K.add.succ(b, m) : Gc.Le(_, Nat.add(b, c))
  K.le.mono(b, 1n+m, c, K.lt.le(m, c, g))

def fuel.least(+b: Nat, +c: Nat, +n: Nat, +m: Nat, f: St.Fuel(b, n, m), +g: Gc.Lt(m, c)) -> Gc.Lt(n, Nat.add(b, c)):
  (_, +l) = f
  K.le.lt.lt(n, Nat.add(b, m), Nat.add(b, c), l, K.le.lt(Nat.add(b, m), Nat.add(b, c), less.on(b, c, m, g)))

# FACT: what a helper comes to from m steps, it comes to from n
def later(+r: Sa.Role, +t: Ro.Talk, +us: Us(), +a: St.Near, +b: Nat, +c: Nat, +n: Nat, +m: Nat, +e: Nt.Res, +f: St.Fuel(b, n, m), h: St.Work.next(r, t, us, a, c, m, e)) -> St.Work.next(r, t, us, a, Nat.add(b, c), n, e):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{q, +l}}}:
      Inr{Inl{(q, fuel.least(b, c, n, m, f, l))}}
    case Inr{Inr{Inl{w}}}:
      Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+i, Tuple{+d, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(k, (o, (i, (d, (ds, (vs, (qs, (g, (ws, (h2, (l, (q, (fuel.on(b, c, n, m, l, f, fu), w)))))))))))))}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(k, (o, (ds, (vs, (qs, (g, (ws, (h2, (l, (q, (fuel.on(b, c, n, m, l, f, fu), w)))))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inl{Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inl{(ds, (vs, (qs, (h2, (l, (q, (fuel.on(b, c, n, m, l, f, fu), w)))))))}}}}}}
    case Inr{Inr{Inr{Inr{Inr{Inr{Tuple{+rn, Tuple{+s, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+w0, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{(rn, (s, (ds, (vs, (qs, (w0, (h2, (l, (q, (fuel.on(b, c, n, m, l, f, fu), w))))))))))}}}}}}

# The hook, or a call of its own
# ------------------------------

# d gives a value to the hook
def Hooked(+d: Ss.Call) -> Data:
  Hp.Ex(Fl.Val, v => {d == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call})

def Which(+d: Ss.Call) -> Type:
  Either<St.Call.is_own(d), Hooked(d)>

def hook.tail(+f: Nt.Fn, +e: {Sa.Fn.is_hook(f) == True{} : Bool}, +v: Fl.Val, vs: Fl.Val, fs: List<&2, Fl.Frame>, h: Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, vs}, fs))) -> Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, fs}):
  match vs fs:
    case Fl.Val.nil{} Nil{}:
      (v, (%Equal.sym(Nt.Fn, f, Cu.Hook.fn(), Same.fn.eq(f, Cu.Hook.fn(), e)) : {Ss.Call.block{_, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.nil{}}, Nil{}} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}; {==}))
    case Fl.Val.nil{} Con{+j, +js}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.nil{}}, Con{j, js}}), h)
    case Fl.Val.lab{+xa} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.lab{xa}}, js}), h)
    case Fl.Val.rfl{} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.rfl{}}, js}), h)
    case Fl.Val.opq{} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.opq{}}, js}), h)
    case Fl.Val.tup{+xa, +xb, +xc} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.tup{xa, xb, xc}}, js}), h)
    case Fl.Val.ctor{+xa, +xb} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.ctor{xa, xb}}, js}), h)
    case Fl.Val.nat{+xa} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.nat{xa}}, js}), h)
    case Fl.Val.u32{+xa} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.u32{xa}}, js}), h)
    case Fl.Val.word{+xa, +xb} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.word{xa, xb}}, js}), h)
    case Fl.Val.odd{+xa} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.odd{xa}}, js}), h)
    case Fl.Val.fun{+xa, +xb} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.fun{xa, xb}}, js}), h)
    case Fl.Val.exp{+xa, +xb} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.exp{xa, xb}}, js}), h)
    case Fl.Val.con{+xa, +xb} +js:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.con{xa, xb}}, js}), h)

def hook.is(+f: Nt.Fn, +e: {Sa.Fn.is_hook(f) == True{} : Bool}, w: Fl.Way, vs: Fl.Val, +fs: List<&2, Fl.Frame>, h: Ss.T(Sa.Hook.has(w, vs, fs))) -> Hooked(Ss.Call.block{f, w, vs, fs}):
  match w vs:
    case Fl.Way.frame{} Fl.Val.con{+v, +t}:
      hook.tail(f, e, v, t, fs, h)
    case Fl.Way.frame{} Fl.Val.lab{+xa}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.lab{xa}, fs}), h)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.rfl{}, fs}), h)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.opq{}, fs}), h)
    case Fl.Way.frame{} Fl.Val.tup{+xa, +xb, +xc}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.tup{xa, xb, xc}, fs}), h)
    case Fl.Way.frame{} Fl.Val.ctor{+xa, +xb}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.ctor{xa, xb}, fs}), h)
    case Fl.Way.frame{} Fl.Val.nat{+xa}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nat{xa}, fs}), h)
    case Fl.Way.frame{} Fl.Val.u32{+xa}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.u32{xa}, fs}), h)
    case Fl.Way.frame{} Fl.Val.word{+xa, +xb}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.word{xa, xb}, fs}), h)
    case Fl.Way.frame{} Fl.Val.odd{+xa}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.odd{xa}, fs}), h)
    case Fl.Way.frame{} Fl.Val.fun{+xa, +xb}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.fun{xa, xb}, fs}), h)
    case Fl.Way.frame{} Fl.Val.exp{+xa, +xb}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.exp{xa, xb}, fs}), h)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nil{}, fs}), h)
    case Fl.Way.run{} +u:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.run{}, u, fs}), h)
    case Fl.Way.fun{+z} +u:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.fun{z}, u, fs}), h)
    case Fl.Way.exp{} +u:
      K.ff(Hooked(Ss.Call.block{f, Fl.Way.exp{}, u, fs}), h)

def which.block(z: Bool, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Sa.Fn.is_hook(f) == z : Bool}, h: Ss.T(Bool.pick(Bool, z, Sa.Hook.has(w, vs, fs), Sa.Frames.over(fs)))) -> Which(Ss.Call.block{f, w, vs, fs}):
  match z:
    case True{}:
      Inr{hook.is(f, e, w, vs, fs, h)}
    case False{}:
      Inl{e}

# FACT
def which(d: Ss.Call, h: Ss.T(Sa.Call.over(d))) -> Which(d):
  match d:
    case Ss.Call.done{+v}:
      K.ff(Which(Ss.Call.done{v}), h)
    case Ss.Call.block{+f, +w, +vs, +fs}:
      which.block(Sa.Fn.is_hook(f), f, w, vs, fs, {==}, h)
    case Ss.Call.eval{_, _}:
      Inl{Unit{}}
    case Ss.Call.apply{_, _, _, _}:
      Inl{Unit{}}
    case Ss.Call.call{_, _, _, _, _}:
      Inl{Unit{}}
