# A call of the program in a helper asks for room
# ===============================================
#
# The block c of the call that runs has no room and jumps to Rt.collect (work_room.bend). FACT asks: the helper is at c again, with the room, or this is
# the end of a stretch (Short): more steps, no more memory, or the step ends with c in its cell.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../worker.bend as Wo
import ./collect_role.bend as Cl
import ./main_end_spec.bend as Me
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_collect.bend as Wc
import ./work_room.bend as Wr
import ./work_round.bend as Wd

def Ws() -> Data:
  List<&2, Nt.Wd>

# The ends of a stretch in which no call comes next
# -------------------------------------------------

# a call of us is wrong, or there are too few steps, or the run gives up, or the step comes to its message
def Short(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +a: St.Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(St.Gives.up(e), St.Work.closes(r, t, us, a, b, n, e))))

def short.next(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +a: St.Near, +b: Nat, +n: Nat, +e: Nt.Res, h: Short(r, t, us, a, b, n, e)) -> St.Work.next(r, t, us, a, b, n, e):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{w}}:
      Inr{Inl{w}}
    case Inr{Inr{Inl{w}}}:
      Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{w}}}:
      Inr{Inr{Inr{Inr{Inr{Inr{w}}}}}}

# what comes from m steps, comes from n
def short.later(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +a: St.Near, +b: Nat, +c: Nat, +n: Nat, +m: Nat, +e: Nt.Res, +f: St.Fuel(b, n, m), h: Short(r, t, us, a, c, m, e)) -> Short(r, t, us, a, Nat.add(b, c), n, e):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{q, +l}}}:
      Inr{Inl{(q, Wd.fuel.least(b, c, n, m, f, l))}}
    case Inr{Inr{Inl{w}}}:
      Inr{Inr{Inl{w}}}
    case Inr{Inr{Inr{Tuple{+rn, Tuple{+s, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+w0, Tuple{+h2, Tuple{+l, Tuple{q, Tuple{+fu, w}}}}}}}}}}}}}:
      Inr{Inr{Inr{(rn, (s, (ds, (vs, (qs, (w0, (h2, (l, (q, (Wd.fuel.on(b, c, n, m, l, f, fu), w))))))))))}}}

# The call
# --------

# the call c and what a helper has with it
def holding(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) ->
  Wr.Holding(r, t, [Th.Call{k, o}], ds, vs, qs, Ss.Call.trees(c), ws, h):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (kp, (_, (dn, ((_, (ti, (al, _))), ((d, (tu, _)), _))))) = w
      (kp, (dn, ((ti, al), (d, tu))))

def based(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> Sa.Base.at(h):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, (_, ((_, (_, b)), _))))) = w
      b

def suits(+f: Nt.Fn, c: Ss.Call) -> Ss.T(Ss.Go.suits(Ss.Go.goto{Nt.Wd.hdr{0n, f}}, c)):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# the word of the function of c
def Named(+c: Ss.Call) -> Ss.Go:
  Ss.Go.goto{Nt.Wd.hdr{0n, Ss.Call.fn(c)}}

def again(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +ws2: Ws(), +h2: Ss.Here, b: Sa.Base.at(h2), z: Wr.Holding(r, t, [Th.Call{k, o}], ds, vs, qs, Ss.Call.trees(c), ws2, h2)) -> Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, Named(c), ws2, h2):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (jd, (_, ((_, (_, (_, good))), (_, tk))))) = w
      (kp, (dn, ((ti, al), (d, tu)))) = z
      (kp, (jd, (dn, ((({==}, suits(Ss.Call.fn(c), c)), (ti, (al, good))), ((d, (tu, b)), tk)))))

def lasts(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +w2: Nt.Wd, +h2: Ss.Here, z: Wr.Stopped(r, t, [Th.Call{k, o}], ds, vs, qs, Ss.Call.fn(c), Ss.Call.trees(c), w2, h2)) -> St.Work.last(r, t, us, [Th.Call{k, o}], Sa.Stop.at{c}, ds, vs, qs, w2, h2):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, ((jo, df), (_, (_, (_, tk))))) = w
      (kp, (dn, ((ti, ho), (d, lt)))) = z
      ((kp, ((i, jo), K.le.lt(Gc.Tree.count(Ss.Call.trees(c)), 41n, few))), (df, (dn, ((ti, ho), ((d, K.lt.weak(List.length(&2, Th.Call, ds), Wo.Done.most(), lt)), tk)))))

def goto.run(r: Sa.Role, +m: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State) -> {Gc.Wd.run(m, Nt.Wd.hdr{0n, f}, ws, s, Wr.Role.funs(r)) == Ss.Go.run(m, Ss.Go.goto{Nt.Wd.hdr{0n, f}}, ws, s, Me.Role.funs(r)) : Nt.Res}:
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      {==}

def finish.run(r: Sa.Role, +m: Nat, +w: Nt.Wd, h: Ss.Here) -> {Wr.Finish.run(r, m, w, h) == St.Role.call(r, u => Wo.Code.finish(u), m, [w], h) : Nt.Res}:
  match r h:
    case Sa.Role{_, _, _, _, _, _} Ss.Here{_, _, _, _, _}:
      {==}

# the helper is at c with room for a words, and m steps are left
def Has(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +a: Nat, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Ss.Go.run(m, Named(c), ws, Ss.Here.state(h), Me.Role.funs(r)) : Nt.Res},
    Gc.And(St.Fuel(b, n, m), Gc.And(Ss.Here.room(h, a), Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, Named(c), ws, h)))))))

def Asked(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +a: Nat, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Either<&2, &2, Short(r, t, us, St.Runs.near(qs, i), b, n, e), Has(r, t, us, k, o, i, c, ds, vs, qs, a, b, n, e)>

def last.near(+qs: Th.Nexts(), +i: Nat) -> St.Near.less(St.Runs.near(qs, i), St.Last.near(qs)):
  Inr{({==}, Inl{{==}})}

def of.ends(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +a: Nat, +n: Nat, +e: Nt.Res, z: Wr.Ends(r, t, [Th.Call{k, o}], ds, vs, qs, Ss.Call.fn(c), Ss.Call.trees(c), a, n, e)) -> Asked(r, t, us, k, o, i, c, ds, vs, qs, a, Wr.Steps(r), n, e):
  match z:
    case Inl{m}:
      Inl{Inr{Inl{m}}}
    case Inr{Inl{f}}:
      Inl{Inr{Inr{Inl{Inl{f}}}}}
    case Inr{Inr{Inl{Tuple{+ws2, Tuple{+h2, Tuple{+m, Tuple{+q, Tuple{+fu, Tuple{+ro, Tuple{+b, +hd}}}}}}}}}}:
      Inr{(ws2, (h2, (m, ((%goto.run(r, m, Ss.Call.fn(c), ws2, Ss.Here.state(h2)) : {e == _ : Nt.Res}; q), (fu, (ro, again(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, ws2, h2, b, hd)))))))}
    case Inr{Inr{Inr{Tuple{+w2, Tuple{+h2, Tuple{+m, Tuple{+q, Tuple{+fu, +sd}}}}}}}}:
      Inl{Inr{Inr{Inr{([Th.Call{k, o}], (Sa.Stop.at{c}, (ds, (vs, (qs, (w2, (h2, (m, ((%finish.run(r, m, w2, h2) : {e == _ : Nt.Res}; q), (fu, (last.near(qs, i), lasts(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, w2, h2, sd))))))))))))}}}}

# FACT: the call c asks for a words
def asks(+y: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Ws(), +h: Ss.Here, +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n),
  +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +a: Nat, +la: Gc.Le(Nat.add(42n, a), U32.to_nat(Gc.Ask.most())), +n: Nat) ->
  Asked(r, t, us, k, o, i, c, ds, vs, qs, a, Wr.Steps(r), n, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, Cl.Ls(ws, a, Ss.Call.fn(c)), Ss.Here.state(h), Wr.Role.funs(r))):
  of.ends(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, a, n, Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.collect(Gc.Tree.count(Ss.Call.trees(c)))}, Cl.Ls(ws, a, Ss.Call.fn(c)), Ss.Here.state(h), Wr.Role.funs(r)),
    Wc.proof()(y)(r)(ra)(t)([Th.Call{k, o}])(ds)(vs)(qs)(Ss.Call.fn(c))(Ss.Call.trees(c))(Rp.call(c))(few)(ws)(h)(holding(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w))(based(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w))(a)(la)(n))
