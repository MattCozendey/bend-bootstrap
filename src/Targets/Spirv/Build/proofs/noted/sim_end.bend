# sim_end.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../lanes_state.bend as S
import ../lane_new.bend as Nw
import ../wrong_near.bend as Wn
import ./sim_spec.bend as Ss9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Own9
import ./own_sim_pt.bend as SpQ0
import ../lane/since.bend as NwQ
import ../lane_tops.bend as Tp
import ../lanes_now.bend as N
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../lane/sim_spec.bend as Ln9
import ../../../../../Compiler/Select/proofs/sim_memory.bend as SmA
import ../../../../../Compiler/Select/impl.bend as Sl9
import ../inside/sim_path.bend as Ip

def made.since(+own9: Ow.Own, +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +t: Tp.Top, -r: Nt.Res, -g: Nt.Res, +c: Ss.Call, +ws: List<&2, Nt.Wd>, +j: Ss.Here, s: NwQ.Since(own9, x, h, i), m: Ss9Q0.Made(own9, i, t, r, g, c, ws, j)) -> Ss9Q0.Made(own9, h, t, r, g, c, ws, j):
  match m:
    case Tuple{+as, Tuple{Tuple{e, n}, tr}}:
      (as, ((e, Nw.new.since(own9, x, h, i, as, N.Call.word(c, ws), s, n)), tr))

def callk.since(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +r: Nt.Res, +s: NwQ.Since(own9, x, h, i), g: Ss9Q0.Is.callk(own9, t, gs, i, x, c, p, r)) -> Ss9Q0.Is.callk(own9, t, gs, h, x, c, p, r):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{e, Tuple{f, Tuple{q, Tuple{a, Tuple{good, s2}}}}}}}}:
      (o, (ws, (j, (made.since(own9, h, i, x, t, r, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j)), c, ws, j, s, e), (f, (q, (a, (good, NwQ.join(own9, x, h, i, j, s, s2)))))))))

# the last of the frames is that at w, or a later one
def note.new(+own9: Ow.Own, +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +t: Tp.Top, +w: Nt.Wd, +n: Nat, +m: List<&2, Nt.Wd>, +l: Nat, +v: Nt.Wd, as: List<&2, Nat>, s: NwQ.Since(own9, x, h, i), fr: Nw.Fresh(own9, h, w), a: Nw.New(own9, i, as, v), tr: Tp.Track(as, m, v, w, l, n)) -> Nw.New(own9, h, Con{Ck.Adr(w, 0n), as}, v):
  match as a tr:
    case Nil{} _ Tuple{e, _}:
      Inr{(%Equal.sym(Nt.Wd, v, w, e) : Nw.Fresh(own9, h, _); fr)}
    case Con{+b, +rest} Inl{z} _:
      Nw.con.none(Nw.New(own9, h, Con{Ck.Adr(w, 0n), Con{b, rest}}, v), b, rest, z)
    case Con{_, _} Inr{f} _:
      Inr{Nw.since(own9, x, h, i, v, s, f)}

# A NEW FRAME: what the rest of the run says of the top w, the run with the frame at w says of the top before
def note.callk(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, +r: Nt.Res, +w: Nt.Wd, +s0: NwQ.Since(own9, x, h, i), fr: Nw.Fresh(own9, h, w), +f: Fl.Frame, +fs: List<&2, Fl.Frame>, il: Tp.Is.lane(own9), holds: SsQ.Here.holds(own9, i, Re.Frames.tree(Con{f, fs}), w), nx: {N.Frame.next(Tp.Here.mem(i), w) == Tp.Top.word(t) : Nt.Wd},
  g: Ss9Q0.Is.callk(own9, Tp.Top{w, 1n+Tp.Top.len(t)}, gs, i, x, c, p, r)) -> Ss9Q0.Is.callk(own9, t, gs, h, x, c, p, Lg.Log(Nt.Cell.frame{}, w, r)):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{Tuple{+as, Tuple{Tuple{e, nw}, +tr}}, Tuple{nm, Tuple{q, Tuple{a, Tuple{good, Tuple{+b, +after}}}}}}}}}:
      (o, (ws, (j, ((Con{Ck.Adr(w, 0n), as}, ((Equal.cong(Nt.Res, Nt.Res, z => Lg.Note(z, Ck.Adr(w, 0n)), r, Lg.Logs(as, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j))), e), note.new(own9, h, i, x, t, w, 1n+Tp.Top.len(t), Tp.Here.mem(j), Tp.Len(S.Call.frames(c)), N.Call.word(c, ws), as, s0, fr, nw, tr)), (w, ({==}, (Equal.trans(Nt.Wd, N.Frame.next(Tp.Here.mem(j), w), N.Frame.next(Tp.Here.mem(i), w), Tp.Top.word(t), Tp.next.stays(own9, il, b, i, j, after, f, fs, w, holds), nx), tr))))),
        (nm, (q, (a, (good, NwQ.join(own9, x, h, i, j, s0, (b, after))))))))))

def note.memory(+own9: Ow.Own, +gs: Cl.Funs(), -x: Ss.Fix, -t: Fl.Step, +r: Nt.Res, +w: Nt.Wd, g: Ss9Q0.Ends.memory(own9, gs, x, t, r)) -> Ss9Q0.Ends.memory(own9, gs, x, t, Lg.Log(Nt.Cell.frame{}, w, r)):
  match g:
    case Tuple{Tuple{+s, e}, Tuple{why, Tuple{+q9, Tuple{+h9, Tuple{e9, l9}}}}}:
      ((s, (%Equal.sym(Nt.Res, Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Lg.strip.note(r, Ck.Adr(w, 0n))) : {Leg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}; e)), (why, (q9, (h9, (Equal.trans(Nt.Res, Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Leg.jump(q9, Nt.Fn.rt{Sl9.Rt.output()}, SmA.Args(), SsQ.Here.state(own9, h9)), Lg.strip.note(r, Ck.Adr(w, 0n)), e9), l9)))))

def note.ends(+own9: Ow.Own, +t: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.Step, +r: Nt.Res, +w: Nt.Wd, +s0: NwQ.Since(own9, x, h, i), fr: Nw.Fresh(own9, h, w), +f: Fl.Frame, +fs: List<&2, Fl.Frame>, il: Tp.Is.lane(own9), holds: SsQ.Here.holds(own9, i, Re.Frames.tree(Con{f, fs}), w), nx: {N.Frame.next(Tp.Here.mem(i), w) == Tp.Top.word(t) : Nt.Wd},
  e: Ss9Q0.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(t)}, gs, i, x, b, k, n, s, r)) -> Ss9Q0.Ends(own9, t, gs, h, x, b, k, n, s, Lg.Log(Nt.Cell.frame{}, w, r)):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{Tuple{g, Inl{Tuple{+u, q}}}}}:
      Inr{Inl{(g, Inl{(u, (%Equal.sym(Nt.Res, r, Leg.done(Nt.Status.none(), u), q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Leg.done(Nt.Status.none(), u) : Nt.Res}; {==}))})}}
    case Inr{Inl{Tuple{g, Inr{q}}}}:
      Inr{Inl{(g, Inr{(%Equal.sym(Nt.Res, r, Nt.Res.trap{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.trap{} : Nt.Res}; {==})})}}
    case Inr{Inr{Inl{Tuple{q, l}}}}:
      Inr{Inr{Inl{((%Equal.sym(Nt.Res, r, Nt.Res.more{}, q) : {Lg.Log(Nt.Cell.frame{}, w, _) == Nt.Res.more{} : Nt.Res}; {==}), l)}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{note.memory(own9, gs, x, s, r, w, g)}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, (e1, (e2, (e3, (l, g))))))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, (e2, (e3, (l, note.callk(own9, t, gs, h, i, x, c, p, r, w, s0, fr, f, fs, il, holds, nx, g)))))))))}}}}

def ends.wrong(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, -r: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  Inl{Wn.one(x, s, e)}

def ends.tail(-own9: Ow.Own, -top9: Tp.Top, -gs: Cl.Funs(), -h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, h: Ss9Q0.Ends.tail(own9, top9, gs, h0, x, b, k, n, t, r)) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, t, r):
  match h:
    case Inl{g}:
      Inr{Inr{Inl{g}}}
    case Inr{g}:
      Inr{Inr{Inr{Inr{g}}}}

def ends.stuck(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -s: Fl.State, -r: Nt.Res, +t: Nt.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step},
  g: {r == Leg.done(Nt.Status.none(), t) : Nt.Res}) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  Inr{Inl{((1n, e), Inl{(t, g)})}}

def ends.more(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, -x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, l: Gc.Lt(n, b)) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, t, r):
  Inr{Inr{Inl{(g, l)}}}

def ends.step(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, -r: Nt.Res, +l: Ph.Inner(s), h: Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.State.step(Ss.Fix.bs(x), s), r)) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  match h:
    case Inl{e}:
      Inl{Wn.step(x, s, l, e)}
    case Inr{Inl{((+i, e), g)}}:
      Inr{Inl{((1n+i, e), g)}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{(g, (Inl{l}, z9))}}}}:
      Inr{Inr{Inr{Inl{(g, (Inl{l}, z9))}}}}
    case Inr{Inr{Inr{Inl{(g, (Inr{(+i, (+u, (e, l)))}, z9))}}}}:
      Inr{Inr{Inr{Inl{(g, (Inr{(1n+i, (u, (e, l)))}, z9))}}}}
    case Inr{Inr{Inr{Inr{(+i, (+u, (+c, (+p, ((e, e5), g)))))}}}}:
      Inr{Inr{Inr{Inr{(1n+i, (u, (c, (p, ((Ph.step(Ss.Fix.bs(x), i, s, u, l, e), Ip.step(Ss.Fix.bs(x), i, s, u, l, e5)), g)))))}}}}

def ends.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -t: Fl.Step, -r: Nt.Res, -q: Nt.Res, e: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, g: {r == q : Nt.Res},
  h: Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, t, q)) -> Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{s}, r):
  %Equal.sym(Nt.Res, r, q, g) : Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, Fl.Step.next{s}, _)
  ends.step(own9, top9, gs, h0, x, b, k, n, s, q, l, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), t, e) : Ss9Q0.Ends(own9, top9, gs, h0, x, b, k, n, _, q); h))

def Pt.run(+own9: Ow.Own, +gs: Cl.Funs(), x: Ss.Fix, +p: Sp.Pt, n: Nat, i: Nt.Ins) -> Nt.Res:
  Lg.run(n, i, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs)

def Sim(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Fl.Code, +p: Sp.Pt) -> Data:
  Ss9Q0.Ends(own9, top9, gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.step(p, c), Pt.run(own9, gs, x, p, n, Own9.Pt.code(p, c)))

def Pt.goal(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, d: Fl.Code, +p: Sp.Pt, v: Fl.Val, i: Nt.Ins) -> Data:
  Ss9Q0.Ends(own9, top9, gs, Sp.Pt.h(p), x, Own9.Code.steps(x), 1n, n, Own9.Pt.next(p, d, v), Pt.run(own9, gs, x, p, n, i))

def Continue(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, n: Nat, d: Fl.Code, room: Nat) -> Type:
  @+q: Sp.Pt -> SpQ0.At(own9, top9, x, q, room) -> Sim(own9, top9, gs, x, n, d, q)

def one.since(+own9: Ow.Own, +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +l: List<&2, Fl.Frame>, -r: Nt.Res, -g: Nt.Res, +c: Ss.Call, +ws: List<&2, Nt.Wd>, s: NwQ.Since(own9, x, h, i), m: Ss9Q0.Made.one(own9, i, l, r, g, c, ws)) -> Ss9Q0.Made.one(own9, h, l, r, g, c, ws):
  match m:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+w, Tuple{e, Tuple{f, z}}}}:
      Inr{(w, (e, (Nw.since(own9, x, h, i, w, s, f), z)))}

def call.since(+own9: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, +l: List<&2, Fl.Frame>, +c: Ss.Call, +p: Nat, +r: Nt.Res, +s: NwQ.Since(own9, x, h, i), g: Ss9Q0.Is.call(own9, gs, i, x, l, c, p, r)) -> Ss9Q0.Is.call(own9, gs, h, x, l, c, p, r):
  match g:
    case Tuple{+o, Tuple{+ws, Tuple{+j, Tuple{e, Tuple{f, Tuple{t, Tuple{a, Tuple{good, s2}}}}}}}}:
      (o, (ws, (j, (one.since(own9, h, i, x, l, r, Ln9.Go.leg(p, o, ws, SsQ.Here.state(own9, j)), c, ws, s, e), (f, (t, (a, (good, NwQ.join(own9, x, h, i, j, s, s2)))))))))

def ends.since(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, +r: Nt.Res, s: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends(own9, top9, gs, i, x, b, k, n, t, r)) -> Ss9Q0.Ends(own9, top9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, (e1, (e2, (e3, (l, g))))))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, (e2, (e3, (l, callk.since(own9, top9, gs, h, i, x, c, p, r, s, g)))))))))}}}}

def ends.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, e: Ss9Q0.Ends(own9, top9, gs, h, x, b, k, n, t, r)) -> Ss9Q0.Ends.far(own9, top9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{(+j, (+u, (+c, (+p, ((e1, _), g)))))}}}}:
      Inr{Inr{Inr{Inr{(j, (u, (c, (p, (e1, g)))))}}}}

def ends.tail.far(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -t: Fl.Step, -r: Nt.Res, e: Ss9Q0.Ends.tail(own9, top9, gs, h, x, b, k, n, t, r)) -> Ss9Q0.Ends.tail.far(own9, top9, gs, h, x, b, k, n, t, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{(+j, (+u, (+c, (+p, ((e1, _), g)))))}:
      Inr{(j, (u, (c, (p, (e1, g)))))}
