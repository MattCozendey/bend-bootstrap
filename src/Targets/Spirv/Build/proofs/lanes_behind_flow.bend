# What Flow does, while a lane goes on over some calls
# ====================================================
#
# LEMMA steps: from the blocks of a turn (Blocks of ./lanes_meets.bend) to the steps of the own task (Stepped of ./lanes_grown_next.bend). gs: the frames of the own offer, which no call of the turn takes

import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_below.bend as Kf
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_block.bend as Bl
import ./lanes_far.bend as Fr
import ./lanes_jump_proof.bend as Jo
import ./lanes_jump_tasks.bend as J
import ./lanes_meets.bend as Me
import ./path_ways.bend as Pw
import ./lanes_next_on.bend as No
import ./lanes_next_way.bend as Nw
import ./lanes_now.bend as N
import ./lanes_opens.bend as Op
import ./lanes_state.bend as S
import ./lanes_state.bend as T
import ./lanes_tasks.bend as Ta
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_there_hop.bend as Tp
import ./lanes_went.bend as W
import ./lanes_went_next.bend as Nx
import Base
import ./lanes_far.bend as Fa
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ./lanes_jump_fine.bend as Jf
import ./lanes_grown_next.bend as Gn
import ./lanes_went_flow.bend as Wf

def Gone(+bs: P.Bls(), +gs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +n: Nat) -> Data:
  Gc.Alt(Gc.And(Gc.And(Gc.Le(1n, n), {W.Step.is_done(Ss.Call.step(bs, c)) == False{} : Bool}), Gc.And({Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}, Ss.Above(Nat.sub(n, 1n), bs, Ss.Call.step(bs, c), gs))),
    Gc.And({n == 0n : Nat}, Gc.And({Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, Gc.Le(1n+W.Call.passes(d), W.Call.passes(c)))))

def one(+bs: P.Bls(), +gs: P.Fs(), +c: Ss.Call, +d: Ss.Call, h: Me.Hop(bs, c, d), +o: P.Over(Bl.Call.below(c), gs)) -> Hp.Ex(Nat, n => Gone(bs, gs, c, d, n)):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{+g0, +k}}}}:
      +go = Me.goes.plain(Pw.Call.away(c), bs, i, u, Ss.Call.step(bs, c), d, g0)
      +s = Ss.Call.step(bs, c)
      (1n+i, Inl{((K.le.of_zero(i), Wf.far.done(bs, i, u, s, d, go)), (Wf.far.run(bs, i, u, s, d, go),
        (%Equal.sym(Nat, Nat.sub(i, 0n), i, B.sub.zero(i)) : Ss.Above(_, bs, s, gs); B.path.down(s, i, bs, u, gs, Wf.far.path(bs, i, u, s, d, go), Fa.far.zero(bs, i, u, s, d, gs, go, E.over.trans(Ss.Step.frames(s), Bl.Call.below(c), gs, No.keeps.over(bs, c, k), o))))))})
    case Inr{Tuple{a, t}}:
      (0n, Inr{({==}, (a, Nx.over(c, d, t)))})

def above.zero(j: Nat, +bs: P.Bls(), s: Fl.Step, +gs: P.Fs(), h: Ss.Above(j, bs, s, gs)) -> Ss.Above(0n, bs, s, gs):
  match j s h:
    case 0n _ h:
      h
    case 1n+_ Fl.Step.next{Fl.State{_, _, _}} Tuple{a, _}:
      a
    case 1n+_ Fl.Step.done{_} h:
      h
    case 1n+_ Fl.Step.stuck{} h:
      h
    case 1n+_ Fl.Step.wrong{} h:
      h

def then(+bs: P.Bls(), +gs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +e: Ss.Call, +n: Nat, +m: Nat, h: Gone(bs, gs, c, d, n), k: Gone(bs, gs, d, e, m)) -> Hp.Ex(Nat, n => Gone(bs, gs, c, e, n)):
  match h k:
    case Inl{Tuple{Tuple{+l, +dn}, Tuple{+q, +a}}} Inl{Tuple{_, Tuple{+r, +b}}}:
      +s = Ss.Call.step(bs, c)
      (Nat.add(n, m), Inl{((K.le.trans(1n, n, Nat.add(n, m), l, K.le.add(n, m)), dn),
        (Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), Ss.Call.step(bs, e), Rf.run.add(n, m, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Ss.Call.step(bs, d), q) : {Fl.State.run(m, bs, _) == Ss.Call.step(bs, e) : Fl.Step}; r)),
          B.chain.above(m, n, bs, s, Ss.Call.step(bs, d), gs, a, q, above.zero(Nat.sub(m, 1n), bs, Ss.Call.step(bs, d), gs, b), b)))})
    case Inl{Tuple{+l, Tuple{+q, +a}}} Inr{Tuple{_, Tuple{+r, _}}}:
      (n, Inl{(l, (Equal.trans(Fl.Step, Fl.State.run(n, bs, Ss.Call.step(bs, c)), Ss.Call.step(bs, d), Ss.Call.step(bs, e), q, r), a))})
    case Inr{Tuple{_, Tuple{+r, _}}} Inl{+x}:
      (m, Inl{(%Equal.sym(Fl.Step, Ss.Call.step(bs, c), Ss.Call.step(bs, d), r) : Gc.And(Gc.And(Gc.Le(1n, m), {W.Step.is_done(_) == False{} : Bool}), Gc.And({Fl.State.run(m, bs, _) == Ss.Call.step(bs, e) : Fl.Step}, Ss.Above(Nat.sub(m, 1n), bs, _, gs))); x)})
    case Inr{Tuple{_, Tuple{+r, +l}}} Inr{Tuple{_, Tuple{+r2, +l2}}}:
      (0n, Inr{({==}, (Equal.trans(Fl.Step, Ss.Call.step(bs, c), Ss.Call.step(bs, d), Ss.Call.step(bs, e), r, r2),
        K.le.trans(1n+W.Call.passes(e), W.Call.passes(d), W.Call.passes(c), l2, K.le.trans(W.Call.passes(d), 1n+W.Call.passes(d), W.Call.passes(c), K.le.succ(W.Call.passes(d), W.Call.passes(d), K.le.refl(W.Call.passes(d))), l))))})

def both(+bs: P.Bls(), +gs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +e: Ss.Call, h: Hp.Ex(Nat, n => Gone(bs, gs, c, d, n)), k: Hp.Ex(Nat, n => Gone(bs, gs, d, e, n))) -> Hp.Ex(Nat, n => Gone(bs, gs, c, e, n)):
  (+n, x) = h
  (+m, y) = k
  then(bs, gs, c, d, e, n, m, x, y)

def blocks(n: Nat, +bs: P.Bls(), +gs: P.Fs(), +a: Me.Pose, +b: Me.Pose, h: Me.Blocks(1n+n, bs, a, b), +o: P.Over(Bl.Call.below(Me.Pose.call(a)), gs)) -> Hp.Ex(Nat, m => Gone(bs, gs, Me.Pose.call(a), Me.Pose.call(b), m)):
  match n h:
    case 0n Tuple{+d, Tuple{Tuple{p, _}, Tuple{_, +e}}}:
      %e : Hp.Ex(Nat, m => Gone(bs, gs, Me.Pose.call(a), Me.Pose.call(_), m))
      one(bs, gs, Me.Pose.call(a), Me.Pose.call(d), p, o)
    case 1n+(+k) Tuple{+d, Tuple{Tuple{p, Tuple{_, Inl{z}}}, _}}:
      K.ft(Hp.Ex(Nat, m => Gone(bs, gs, Me.Pose.call(a), Me.Pose.call(b), m)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, z)))
    case 1n+(+k) Tuple{+d, Tuple{Tuple{+p, Tuple{_, Inr{+z}}}, Tuple{_, +r}}}:
      both(bs, gs, Me.Pose.call(a), Me.Pose.call(d), Me.Pose.call(b), one(bs, gs, Me.Pose.call(a), Me.Pose.call(d), p, o), blocks(k, bs, gs, d, b, r, (%Equal.sym(P.Fs(), Bl.Call.below(Me.Pose.call(d)), S.Call.frames(Me.Pose.call(d)), Nw.whole(Me.Pose.call(d), z)) : P.Over(_, gs); No.hop(bs, Me.Pose.call(a), Me.Pose.call(d), gs, p, o))))

# As the count says it
# --------------------

def how(+bs: P.Bls(), +gs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +n: Nat, h: Gone(bs, gs, c, d, n)) -> Gn.How(bs, c, d, n):
  match h:
    case Inl{Tuple{a, _}}:
      Inl{a}
    case Inr{Tuple{z, Tuple{_, l}}}:
      Inr{(z, l)}

def went.none(+bs: P.Bls(), +c: Ss.Call, +d: Ss.Call, +n: Nat, h: Gone(bs, Nil{}, c, d, n)) -> {Fl.State.run(n, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}:
  match h:
    case Inl{Tuple{_, Tuple{q, _}}}:
      q
    case Inr{Tuple{+z, Tuple{+r, _}}}:
      %Equal.sym(Nat, n, 0n, z) : {Fl.State.run(_, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}
      Equal.trans(Fl.Step, Fl.State.run(0n, bs, Ss.Call.step(bs, c)), Ss.Call.step(bs, c), Ss.Call.step(bs, d), Wf.run.none(bs, Ss.Call.step(bs, c)), r)

def went.some(+bs: P.Bls(), +id: Nat, +o: S.Offer, +fs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +n: Nat, h: Gone(bs, W.Own.frames(Some{S.Own{id, o, fs}}), c, d, n), +b: W.Point.begun(Some{S.Own{id, o, fs}}, S.Point.call{d})) -> W.Point.went(Some{S.Own{id, o, fs}}, bs, S.Point.call{c}, S.Point.call{d}, n):
  match h:
    case Inl{Tuple{Tuple{l, _}, q}}:
      Inr{Inl{(l, q)}}
    case Inr{Tuple{z, Tuple{r, l}}}:
      Inl{(z, Inr{((Wf.begun(Some{S.Own{id, o, fs}}, c, d, l), b), r)})}

def went(own: Maybe<&2, S.Own>, +bs: P.Bls(), +c: Ss.Call, +d: Ss.Call, +n: Nat, h: Gone(bs, W.Own.frames(own), c, d, n), +b: W.Point.begun(own, S.Point.call{d})) -> W.Point.went(own, bs, S.Point.call{c}, S.Point.call{d}, n):
  match own:
    case None{}:
      went.none(bs, c, d, n, h)
    case Some{S.Own{+id, +o, +fs}}:
      went.some(bs, id, o, fs, c, d, n, h, b)

def stepped.of(+own: Maybe<&2, S.Own>, +bs: P.Bls(), +c: Ss.Call, +d: Ss.Call, +b: W.Point.begun(own, S.Point.call{d}), h: Hp.Ex(Nat, n => Gone(bs, W.Own.frames(own), c, d, n))) -> Hp.Ex(Nat, n => Gn.Stepped(bs, own, c, d, n)):
  (+n, +x) = h
  (n, (how(bs, W.Own.frames(own), c, d, n, x), (went(own, bs, c, d, n, x, b), b)))

# The frames of the own offer
# ---------------------------

def sits(c: Ss.Call) -> Jf.Sits(S.Call.frames(c), Bl.Call.below(c)):
  match c:
    case Ss.Call.done{_}:
      Inl{E.over.refl(Nil{})}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.con{+a, +vs}, +fs}:
      Inr{(Fl.Frame{f, vs}, {==})}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.lab{_}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.rfl{}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.opq{}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.tup{_, _, _}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.ctor{_, _}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nat{_}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.u32{_}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.word{_, _}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.odd{_}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.fun{_, _}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.exp{_, _}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nil{}, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{_, Fl.Way.run{}, _, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{_, Fl.Way.fun{_}, _, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.block{_, Fl.Way.exp{}, _, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.eval{_, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.apply{_, _, _, +fs}:
      Inl{E.over.refl(fs)}
    case Ss.Call.call{_, _, _, _, +fs}:
      Inl{E.over.refl(fs)}

def enter.below(o: S.Offer, +fs: P.Fs()) -> Gc.Le(E.Len(Bl.Call.below(S.Offer.enter(o, fs))), E.Len(fs)):
  match o:
    case S.Offer{Fl.Frame{_, _}, _}:
      K.le.refl(E.Len(fs))

def over.nil(+gs: P.Fs()) -> P.Over(gs, Nil{}):
  (gs, Equal.sym(P.Fs(), List.append(&2, Fl.Frame, gs, Nil{}), gs, K.app.nil(Fl.Frame, gs)))

def below.some(+id: Nat, +o: S.Offer, +fs: P.Fs(), +c: Ss.Call, +l: Gc.Le(S.Own.depth(Some{S.Own{id, o, fs}}), E.Len(Bl.Call.below(c))), k: Jf.Owned(Some{S.Own{id, o, fs}}, S.Point.call{c})) -> P.Over(Bl.Call.below(c), W.Own.frames(Some{S.Own{id, o, fs}})):
  match k:
    case Inl{+q}:
      E.no.longer(P.Over(Bl.Call.below(c), Nc.Beside.frames(S.Offer.beside(o), fs)), E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(Nc.Beside.frames(S.Offer.beside(o), fs)), E.Len(fs), E.beside.len(S.Offer.beside(o), fs),
        K.le.trans(E.Len(Nc.Beside.frames(S.Offer.beside(o), fs)), E.Len(Bl.Call.below(c)), E.Len(fs), l, (%Equal.sym(Ss.Call, c, S.Offer.enter(o, fs), Jf.call.eq(c, S.Offer.enter(o, fs), q)) : Gc.Le(E.Len(Bl.Call.below(_)), E.Len(fs)); enter.below(o, fs)))))
    case Inr{+v}:
      Jf.sits.low(S.Call.frames(c), Bl.Call.below(c), Nc.Beside.frames(S.Offer.beside(o), fs), sits(c), v, l)

# the call stands above the frames of the own offer, when it is the own one or Flow came to it from there
def below(own: Maybe<&2, S.Own>, +c: Ss.Call, +l: Gc.Le(S.Own.depth(own), E.Len(Bl.Call.below(c))), k: Jf.Owned(own, S.Point.call{c})) -> P.Over(Bl.Call.below(c), W.Own.frames(own)):
  match own:
    case None{}:
      over.nil(Bl.Call.below(c))
    case Some{S.Own{+id, +o, +fs}}:
      below.some(id, o, fs, c, l, k)

# LEMMA
def steps(+n: Nat, +bs: P.Bls(), +own: Maybe<&2, S.Own>, +a: Me.Pose, +b: Me.Pose, h: Me.Blocks(1n+n, bs, a, b), +l: Gc.Le(S.Own.depth(own), E.Len(Bl.Call.below(Me.Pose.call(a)))), k: Jf.Owned(own, S.Point.call{Me.Pose.call(a)}), +bg: {S.Call.is_own(own, Me.Pose.call(b)) == False{} : Bool}) ->
  Hp.Ex(Nat, m => Gn.Stepped(bs, own, Me.Pose.call(a), Me.Pose.call(b), m)):
  stepped.of(own, bs, Me.Pose.call(a), Me.Pose.call(b), bg, blocks(n, bs, W.Own.frames(own), a, b, h, below(own, Me.Pose.call(a), l, k)))
