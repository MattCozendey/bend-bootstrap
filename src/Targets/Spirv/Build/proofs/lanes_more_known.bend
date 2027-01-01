# The program has the block of each frame that a lane noted
# =========================================================
#
# For Roomy.law of ./lanes_shows_split.bend: the lane makes an offer of each frame that it noted. LEMMA means: from the meaning of the state, with M.Knows, which speaks of a list of frames and is used once.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_all.bend as S
import ./lanes_now.bend as N
import ./lanes_blank.bend as Bl
import ./lanes_jump_proof.bend as Pj
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_lists.bend as Li
import ./lanes_live.bend as V
import ./lanes_more_offer.bend as Mf
import ./lanes_offer_real.bend as R
import ./lanes_tasks_entries.bend as E

def Noteds() -> Data:
  List<&2, T.Noted>

def Entries() -> Data:
  List<&2, T.Entry>

def Kinds(xs: Noteds(), +bs: T.Blocks(), +s: Fl.Step) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{T.Noted{+f, _}, rest}:
      Gc.And(Mf.Why(bs, s, f), Kinds(rest, bs, s))

def Knowns(xs: Noteds(), +bs: T.Blocks()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{T.Noted{+f, _}, rest}:
      Gc.And(V.Known(bs, f), Knowns(rest, bs))

# each frame, from the top one on
def kinds(xs: Noteds(), +own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, +k: Nat, h: N.Noted.fine(xs, c, k), +d: Gc.Le(T.Own.depth(own), k), +su: Bl.Sure(own, bs), +r: Gc.And(R.Own.real(bs, s, own), R.Held(T.Call.frames(c), own, bs, s))) -> Kinds(xs, bs, s):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{T.Noted{+f, +fs}, +rest} Tuple{Tuple{+on, +l}, more}:
      +n = K.le.trans(T.Own.depth(own), k, E.Len(fs), d, l)
      (Mf.known(own, bs, s, T.Point.call{c}, f, fs, n, on, su, r), kinds(rest, own, bs, s, c, 1n+E.Len(fs), more, K.le.trans(T.Own.depth(own), E.Len(fs), 1n+E.Len(fs), n, K.le.right(1n, E.Len(fs))), su, r))

# the frames that wait, as a list of their own
def Sub(xs: Noteds(), +bs: T.Blocks(), +fs: T.Frames()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{T.Noted{+f, _}, +rest}:
      Gc.Alt(Gc.And(V.Known(bs, f), Sub(rest, bs, fs)), Hp.Ex(T.Frames(), gs => Gc.And({fs == Con{f, gs} : T.Frames()}, Sub(rest, bs, gs))))

def Waits(+xs: Noteds(), +bs: T.Blocks(), +s: Fl.Step) -> Data:
  Hp.Ex(T.Frames(), fs => Gc.And(V.Waited.all(bs, s, fs), Sub(xs, bs, fs)))

def waits.con(+f: Fl.Frame, +gs: T.Frames(), +rest: Noteds(), +bs: T.Blocks(), +s: Fl.Step, a: Mf.Why(bs, s, f), h: Waits(rest, bs, s)) -> Waits(Con{T.Noted{f, gs}, rest}, bs, s):
  match a h:
    case Inl{k} Tuple{+fs, Tuple{w, u}}:
      (fs, (w, Inl{(k, u)}))
    case Inr{v} Tuple{+fs, Tuple{w, u}}:
      (Con{f, fs}, ((v, w), Inr{(fs, ({==}, u))}))

def waits(xs: Noteds(), +bs: T.Blocks(), +s: Fl.Step, h: Kinds(xs, bs, s)) -> Waits(xs, bs, s):
  match xs h:
    case Nil{} _:
      (Nil{}, (Unit{}, Unit{}))
    case Con{T.Noted{+f, +gs}, +rest} Tuple{a, more}:
      waits.con(f, gs, rest, bs, s, a, waits(rest, bs, s, more))

def knowns(xs: Noteds(), +bs: T.Blocks(), +fs: T.Frames(), h: Sub(xs, bs, fs), k: V.Known.all(bs, fs)) -> Knowns(xs, bs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{T.Noted{+f, +gs}, +rest} Inl{Tuple{a, more}}:
      (a, knowns(rest, bs, fs, more, k))
    case Con{T.Noted{+f, +gs}, +rest} Inr{Tuple{+us, Tuple{+e, more}}}:
      +l = {(%e : V.Known.all(bs, _); k) : V.Known.all(bs, Con{f, us})}
      (K.p2.fst(V.Known(bs, f), V.Known.all(bs, us), l), knowns(rest, bs, us, more, K.p2.snd(V.Known(bs, f), V.Known.all(bs, us), l)))

def ends(+xs: Noteds(), +bs: T.Blocks(), +s: Fl.Step, h: Waits(xs, bs, s), k: V.Knows(bs, s)) -> Knowns(xs, bs):
  (+fs, (w, u)) = h
  knowns(xs, bs, fs, u, k(fs)(w))

# The task
# --------

def deep.con(+e: T.Entry, +rest: Entries(), +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +n: Nat, +l: Gc.Le(n, E.Len(T.Entry.under(e))), f: T.Entry.fine(bs, s, p, e), h: T.Entries.fine(rest, bs, s, p, T.Entry.depth(e)) & Gc.Le(T.Entry.depth(e), N.Entries.deep(rest, T.Entry.depth(e)))) -> T.Entries.fine(Con{e, rest}, bs, s, p, n) & Gc.Le(n, N.Entries.deep(Con{e, rest}, n)):
  (more, +i) = h
  ((l, (f, more)), K.le.trans(n, E.Len(T.Entry.under(e)), N.Entries.deep(rest, T.Entry.depth(e)), l, K.le.trans(E.Len(T.Entry.under(e)), T.Entry.depth(e), N.Entries.deep(rest, T.Entry.depth(e)), K.le.trans(E.Len(T.Entry.under(e)), 1n+E.Len(T.Entry.under(e)), T.Entry.depth(e), K.le.right(1n, E.Len(T.Entry.under(e))), E.under.depth(e)), i)))

def deep(es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +n: Nat, h: T.Entries.fine(es, bs, s, p, n)) -> T.Entries.fine(es, bs, s, p, n) & Gc.Le(n, N.Entries.deep(es, n)):
  match es:
    case Nil{}:
      (h, K.le.refl(n))
    case Con{+e, +rest}:
      (+l, (f, more)) = h
      deep.con(e, rest, bs, s, p, n, l, f, deep(rest, bs, s, p, T.Entry.depth(e), more))

# the task that runs the call c
def Run(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries()) -> T.Task:
  T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}

def sure.to(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +xs: Noteds(), +nf: N.Noted.fine(xs, c, N.Entries.deep(es, T.Own.depth(own))), co: T.Task.comes(bs, s, own, T.Point.call{c}) & Bl.Sure(own, bs), su: T.Point.suits(bs, T.Point.call{c}, T.Hand.runs{l}),
  en: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own)), +i: Gc.Le(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own))), +r: Gc.And(R.Own.real(bs, s, own), R.Held(T.Call.frames(c), own, bs, s)), +sm: R.Small.at(own, T.Point.call{c}, bs, s), kn: V.Knows(bs, s)) -> Pj.Ok(bs, s, Run(own, l, c, es)) & Knowns(xs, bs):
  (co, +sr) = co
  (((co, (su, en)), (K.p2.fst(R.Own.real(bs, s, own), R.Held(T.Call.frames(c), own, bs, s), r), (K.p2.snd(R.Own.real(bs, s, own), R.Held(T.Call.frames(c), own, bs, s), r), sm))), ends(xs, bs, s, waits(xs, bs, s, kinds(xs, own, bs, s, c, N.Entries.deep(es, T.Own.depth(own)), nf, i, sr, r)), kn))

def over(+n: Nat, +k: Nat, +c: Ss.Call, +f: Fl.Frame, +fs: T.Frames(), +rest: Noteds(), +i: Gc.Le(n, k), h: N.Noted.fine(Con{T.Noted{f, fs}, rest}, c, k)) -> Gc.Le(n, E.Len(T.Call.frames(c))):
  ((+on, +m), _) = h
  Bl.deep(T.Point.call{c}, f, fs, n, K.le.trans(n, k, E.Len(fs), i, m), on)

def sure(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +f: Fl.Frame, +fs: T.Frames(), +rest: Noteds(), +nf: N.Noted.fine(Con{T.Noted{f, fs}, rest}, c, N.Entries.deep(es, T.Own.depth(own))), co: T.Task.comes(bs, s, own, T.Point.call{c}), su: T.Point.suits(bs, T.Point.call{c}, T.Hand.runs{l}),
  en: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own)) & Gc.Le(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own))), +r: Gc.And(R.Own.real(bs, s, own), R.Held(T.Call.frames(c), own, bs, s)), +sm: R.Small.at(own, T.Point.call{c}, bs, s), kn: V.Knows(bs, s)) -> Pj.Ok(bs, s, Run(own, l, c, es)) & Knowns(Con{T.Noted{f, fs}, rest}, bs):
  (en, +i) = en
  sure.to(own, l, c, es, bs, s, Con{T.Noted{f, fs}, rest}, nf, Bl.sure(own, bs, s, T.Point.call{c}, over(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own)), c, f, fs, rest, i, nf), co), su, en, i, r, sm, kn)

def ok(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, ns: Noteds(), +nf: N.Noted.fine(ns, c, N.Entries.deep(es, T.Own.depth(own))), h: Pj.Ok(bs, s, Run(own, l, c, es)), kn: V.Knows(bs, s)) -> Pj.Ok(bs, s, Run(own, l, c, es)) & Knowns(ns, bs):
  match ns nf:
    case Nil{} _:
      (h, Unit{})
    case Con{T.Noted{+f, +fs}, +rest} +nf:
      ((co, (su, en)), (+r1, (+r2, +sm))) = h
      sure(own, l, c, es, bs, s, f, fs, rest, nf, co, su, deep(es, bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Own.depth(own), en), (r1, r2), sm, kn)

def close(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +ns: Noteds(), +xs: List<&2, T.Task>, +ys: List<&2, T.Task>, +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, h: Pj.Ok(bs, s, Run(own, l, c, es)) & Knowns(ns, bs), r: Pj.Rest(bs, s, xs, ys, ss, ck) & Li.Nice(S.Tasks.at(xs, Run(own, l, c, es), ys), ss, ck)) ->
  J.Means(bs, s, T.All{S.Tasks.at(xs, Run(own, l, c, es), ys), ss, ck}) & Knowns(ns, bs):
  (k, kn) = h
  (a, b) = r
  (Pj.close(bs, s, xs, Run(own, l, c, es), ys, ss, ck, k, a, b), kn)

def means.of(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +ns: Noteds(), +xs: List<&2, T.Task>, +ys: List<&2, T.Task>, +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +nf: N.Noted.fine(ns, c, N.Entries.deep(es, T.Own.depth(own))),
  h: Pj.Open(bs, s, xs, Run(own, l, c, es), ys, ss, ck), kn: V.Knows(bs, s)) -> J.Means(bs, s, T.All{S.Tasks.at(xs, Run(own, l, c, es), ys), ss, ck}) & Knowns(ns, bs):
  (a, r) = h
  close(own, l, c, es, bs, s, ns, xs, ys, ss, ck, ok(own, l, c, es, bs, s, ns, nf, a, kn), r)

# LEMMA
def means(+own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: Entries(), +bs: T.Blocks(), +s: Fl.Step, +ns: Noteds(), +xs: List<&2, T.Task>, +ys: List<&2, T.Task>, +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +nf: N.Noted.fine(ns, c, N.Entries.deep(es, T.Own.depth(own))),
  h: J.Means(bs, s, T.All{S.Tasks.at(xs, Run(own, l, c, es), ys), ss, ck}), kn: V.Knows(bs, s)) -> J.Means(bs, s, T.All{S.Tasks.at(xs, Run(own, l, c, es), ys), ss, ck}) & Knowns(ns, bs):
  means.of(own, l, c, es, bs, s, ns, xs, ys, ss, ck, nf, Pj.open(bs, s, xs, Run(own, l, c, es), ys, ss, ck, h), kn)
