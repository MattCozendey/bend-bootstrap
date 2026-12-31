# A call of a main passes on with no step of Flow
# ===============================================
#
# Rt.eval, Rt.apply and Rt.call can go over into the next call, and Flow is where it was (Round.pass). FACT passes: then the main is at the same place, at a
# call that is nearer to a block; or it gives a value to a frame, or ends the turn, and that is further (Now.stage of steps.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Tn
import ../../../Pair/role.bend as Ro
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../slots.bend as Sl
import ./any/since.bend as Si
import ./closed.bend as Cl
import ./main_end_spec.bend as Me
import ./main_next_call.bend as Nc
import ./more_run.bend as M
import ./push_place.bend as Pu
import ./role_call.bend as Rc
import ./since_here.bend as Sc
import ./source_call.bend as So
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th

# the main is at the place p, at a call of a lower rank than k, with m of its n steps left
def Passed(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +rs: Nc.Rows(), +t: Ro.Talk, +k: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, c => Hp.Ex(Nc.Rows(), rs2 => Hp.Ex(Ss.Go, o => Hp.Ex(Nc.Wds(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m =>
    Gc.And(Gc.Lt(Rd.Call.rank(c), k), Gc.And(Sp.Now.is_call(Sa.Now.call{c}, rs2), Gc.And({e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res}, Gc.And(Sp.Fuel(1n, n, m),
      Gc.And(Sa.Main.runs(r, run, p, Sa.Now.call{c}, rs2, t, o, ws, h), {Sa.Rows.mines(rs2) == Sa.Rows.mines(rs) : List<&2, Th.Mine>})))))))))))

def On(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +k: Nat, +n: Nat, +e: Nt.Res) -> Type:
  Either<Sp.Main.goes(r, run, t, Sp.Runs.far(p, n0, rs), 1n, n, e), Passed(r, run, p, rs, t, k, n, e) & Th.Mines.right(run, Sa.Rows.mines(rs))>

def rank.over(c: Ss.Call, +fs: M.Fs(), h: Nc.Go.done(c)) -> {Rd.Call.rank(L.Call.over(c, fs)) == Rd.Call.rank(c) : Nat}:
  match c:
    case Ss.Call.done{+v}:
      K.ft({Rd.Call.rank(L.Call.over(Ss.Call.done{v}, fs)) == 0n : Nat}, h)
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# the same place, with a later stage
def later(p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +n2: Sa.Now, +rs2: Nc.Rows(), +l: Gc.Lt(Sp.Now.stage(n0, rs), Sp.Now.stage(n2, rs2))) -> Sp.Far.less(Sp.Runs.far(p, n0, rs), Sp.Runs.far(p, n2, rs2)):
  match p:
    case Sa.Place{_, _, _, _, _, _}:
      Inr{({==}, Inr{({==}, l)})}

def give.stage(+v: Fl.Val, rs: Nc.Rows()) -> Gc.Lt(2n, Sp.Now.stage(Sa.Now.give{v}, rs)):
  match rs:
    case Nil{}:
      {==}
    case Con{Sa.Row{_, None{}}, _}:
      {==}
    case Con{Sa.Row{_, Some{_}}, _}:
      {==}

def stage.of(+n0: Sa.Now, +rs: Nc.Rows(), +j: Nat, +l: Gc.Lt(j, Rd.Call.rank(Nc.Base.call(n0, rs))), h: Nc.Early(n0, rs)) -> {Sp.Now.stage(n0, rs) == 2n : Nat}:
  match h:
    case Inl{e}:
      e
    case Inr{+e}:
      K.lt.zero({Sp.Now.stage(n0, rs) == 2n : Nat}, j, (%e : Gc.Lt(j, _); l))

# the state at the call d0 on the rows rs0
def there(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +o0: Ss.Go, +ws0: Nc.Wds(), +h0: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), +w: Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, o0, ws0, h0), +rs0: Nc.Rows(),
  +fine0: Sa.Rows.fine(cs, run, rs0), +em: {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, +d0: Ss.Call, +es: {Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(Fs.Prog.blocks(q), L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step},
  +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here, call: Sa.Call.at(x, L.Call.over(d0, Sa.Rows.role(b, rs0)), o, ws, h), +si: Si.Since(x, h0, h)) -> Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, p, Rc.Now.next(d0), Rc.Rows.push(L.Call.frames(d0), rs0), t, o, ws, h):
  +bs = Fs.Prog.blocks(q)
  +js = L.Call.frames(d0)
  Nc.runs.to(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, fits, w, p, Rc.Now.next(d0), Rc.Rows.push(js, rs0), o, ws, h,
    (%Nc.next.real(d0, rs0) : Sa.Run.at(run, p, Ss.Call.step(bs, _)); %es : Sa.Run.at(run, p, _); Nc.runs.at(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w)), Nc.push.fine(js, cs, run, rs0, fine0),
    Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em), (%Nc.next.role(b, d0, rs0) : Sa.Call.at(x, _, o, ws, h); call), si, Nc.runs.talks(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w))

def split(d0: Ss.Call, +r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +rs0: Nc.Rows(), +t: Ro.Talk, +b: Nat, +k: Nat, +n: Nat, +m: Nat, +e: Nt.Res, +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here, +fu: Sp.Fuel(1n, n, m), +er: {e == Ss.Go.run(m, o, ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res},
  +em: {Sa.Rows.mines(rs0) == Sa.Rows.mines(rs) : List<&2, Th.Mine>}, +l: Gc.Lt(Rd.Call.rank(L.Call.over(d0, Sa.Rows.role(b, rs0))), k), +two: {Sp.Now.stage(n0, rs) == 2n : Nat}, mr: Th.Mines.right(run, Sa.Rows.mines(rs)),
  +w: Sa.Main.runs(r, run, p, Rc.Now.next(d0), Rc.Rows.push(L.Call.frames(d0), rs0), t, o, ws, h)) -> On(r, run, p, n0, rs, t, k, n, e):
  match d0:
    case Ss.Call.done{+v}:
      Inl{(p, (Sa.Now.give{v}, (rs0, (o, (ws, (h, (m, (er, (fu, (later(p, n0, rs, Sa.Now.give{v}, rs0, (%Equal.sym(Nat, Sp.Now.stage(n0, rs), 2n, two) : Gc.Lt(_, Sp.Now.stage(Sa.Now.give{v}, rs0)); give.stage(v, rs0))),
        (w, (Unit{}, (%Equal.sym(List<&2, Th.Mine>, Sa.Rows.mines(rs0), Sa.Rows.mines(rs), em) : Th.Mines.right(run, _); mr)))))))))))))}
    case Ss.Call.block{+f, +y, +vs, +js}:
      Inr{((Ss.Call.block{f, y, vs, Nil{}}, (Rc.Rows.push(js, rs0), (o, (ws, (h, (m, (l, (Unit{}, (er, (fu, (w, Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)))))))))))), mr)}
    case Ss.Call.eval{+v, +js}:
      Inr{((Ss.Call.eval{v, Nil{}}, (Rc.Rows.push(js, rs0), (o, (ws, (h, (m, (l, (Unit{}, (er, (fu, (w, Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)))))))))))), mr)}
    case Ss.Call.apply{+t1, +f, +xs, +js}:
      Inr{((Ss.Call.apply{t1, f, xs, Nil{}}, (Rc.Rows.push(js, rs0), (o, (ws, (h, (m, (l, (Unit{}, (er, (fu, (w, Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)))))))))))), mr)}
    case Ss.Call.call{+t1, +q1, +f, +y, +js}:
      Inr{((Ss.Call.call{t1, q1, f, y, Nil{}}, (Rc.Rows.push(js, rs0), (o, (ws, (h, (m, (l, (Unit{}, (er, (fu, (w, Equal.trans(List<&2, Th.Mine>, Sa.Rows.mines(Rc.Rows.push(js, rs0)), Sa.Rows.mines(rs0), Sa.Rows.mines(rs), Nc.push.mines(js, rs0), em)))))))))))), mr)}

# FACT
def passes(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +t: Ro.Talk, +h0: Ss.Here, +fits: Sc.Fits(Si.Count(x), s), +ic: Sp.Now.is_call(n0, rs), r0: Nc.Runs(x, gs, b, s, cs, q, run, p, n0, rs, t, h0), mr: Th.Mines.right(run, Sa.Rows.mines(rs)),
  +d: Ss.Call, +n: Nat, +m: Nat, +e: Nt.Res, l: Nc.Lands(x, gs, h0, d, n, m, e), +lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(Nc.Base.call(n0, rs))), h: So.Passes(q, Nc.Base.call(n0, rs), d, Sa.Rows.role(b, Nc.Base.rows(n0, rs)), Sa.Rows.real(Nc.Base.rows(n0, rs)))) ->
  On(Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, t, Rd.Call.rank(Nc.Base.call(n0, rs)), n, e):
  (+o0, (+ws0, +w)) = r0
  (+fu, (+o, (+ws, (+h1, (+er, (nm, (ti, (al, (gd, +si))))))))) = l
  (+d0, (+ed, +es)) = h
  +rs0 = Nc.Base.rows(n0, rs)
  +bs = Fs.Prog.blocks(q)
  +eb = {K.p2.snd({Sa.Now.on(n0, Sa.Rows.role(b, rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.role(b, rs0)) : Ss.Call}, {Sa.Now.on(n0, Sa.Rows.real(rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(rs0)) : Ss.Call}, Nc.based(b, n0, rs, ic)) :
    {Sa.Now.on(n0, Sa.Rows.real(rs)) == L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(rs0)) : Ss.Call}}
  +e2 = {Equal.trans(Fl.Step, Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))), Ss.Call.step(bs, L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(rs0))), Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))),
    Equal.cong(Ss.Call, Fl.Step, z => Ss.Call.step(bs, z), Sa.Now.on(n0, Sa.Rows.real(rs)), L.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(rs0)), eb), es) : {Ss.Call.step(bs, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(bs, L.Call.over(d0, Sa.Rows.real(rs0))) : Fl.Step}}
  split(d0, Sa.Role{x, gs, b, s, cs, q}, run, p, n0, rs, rs0, t, b, Rd.Call.rank(Nc.Base.call(n0, rs)), n, m, e, o, ws, h1, fu, er, Nc.base.mines(n0, rs), (%ed : Gc.Lt(Rd.Call.rank(_), Rd.Call.rank(Nc.Base.call(n0, rs))); lt), stage.of(n0, rs, Rd.Call.rank(d), lt, Nc.early(n0, rs)), mr,
    there(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, fits, w, rs0, Nc.base.fine(cs, run, n0, rs, Nc.runs.fine(x, gs, b, s, cs, q, run, p, n0, rs, t, o0, ws0, h0, w)), Nc.base.mines(n0, rs), d0, e2, o, ws, h1, (%ed : Sa.Call.at(x, _, o, ws, h1); (nm, (ti, (al, gd)))), si))
