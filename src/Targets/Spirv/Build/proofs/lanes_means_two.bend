# The meaning of the lanes, twice
# ===============================
#
# Means of ./lanes_now.bend is a type that is no data, as its texts use pairs of types. But each part is data or an equation of data, so who has it once has it twice.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as Al
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_now.bend as N

def Two(-X: Type) -> Type:
  X & X

def pair(-X: Type, -Y: Type, x: Two(X), y: Two(Y)) -> Two(X & Y):
  match x y:
    case Tuple{a, b} Tuple{c, d}:
      ((a, c), (b, d))

def lead(-D: Data, -X: Type, +d: D, x: Two(X)) -> Two(D & X):
  match x:
    case Tuple{a, b}:
      ((d, a), (d, b))

def tail(-X: Type, -D: Data, x: Two(X), +d: D) -> Two(X & D):
  match x:
    case Tuple{a, b}:
      ((a, d), (b, d))

def right(-D: Data, -X: Type, x: Two(X)) -> Two(Either<D, X>):
  match x:
    case Tuple{a, b}:
      (Inr{a}, Inr{b})

def comes(+bs: T.Blocks(), +s: Fl.Step, +t: Fl.Step, h: T.Comes(bs, s, t)) -> Two(T.Comes(bs, s, t)):
  (+n, +q) = h
  ((n, q), (n, q))

def above(+bs: T.Blocks(), +s: Fl.Step, +t: Fl.Step, +fs: T.Frames(), h: T.Comes.above(bs, s, t, fs)) -> Two(T.Comes.above(bs, s, t, fs)):
  (+n, (+q, +a)) = h
  ((n, (q, a)), (n, (q, a)))

def on(+js: T.Frames(), +fs: T.Frames(), h: T.On(js, fs)) -> Two(T.On(js, fs)):
  (+us, +q) = h
  ((us, q), (us, q))

def alike.of(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +d: Al.Same(hs, e, u)) -> Two(Nc.Alike(hs, e, u)):
  (Al.alike.of(hs, e, u, d), Al.alike.of(hs, e, u, d))

def alike(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, h: Nc.Alike(hs, e, u)) -> Two(Nc.Alike(hs, e, u)):
  alike.of(hs, e, u, Al.same.of(hs, e, u, h))

def like(b: Nc.Beside, r: Nc.Beside, h: Nc.Beside.is_like(b, r)) -> Two(Nc.Beside.is_like(b, r)):
  match b r h:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +gs, _} Nc.Beside{+d, +u, +hs2, Fl.Frame{+k, +ws}, +gs2, _} Tuple{+q1, Tuple{+q2, Tuple{+q3, Tuple{+q4, Tuple{a, z}}}}}:
      +e1 = {Fl.Val.con{Fl.Val.opq{}, vs} : Fl.Val}
      +e2 = {Fl.Val.con{Fl.Val.opq{}, ws} : Fl.Val}
      lead({c == d : Fl.Code}, {hs == hs2 : Nc.Holes()} & {g == k : Nt.Fn} & {gs == gs2 : Nc.Holes()} & Nc.Alike(hs, e, u) & Nc.Alike(gs, e1, e2), q1,
        lead({hs == hs2 : Nc.Holes()}, {g == k : Nt.Fn} & {gs == gs2 : Nc.Holes()} & Nc.Alike(hs, e, u) & Nc.Alike(gs, e1, e2), q2,
          lead({g == k : Nt.Fn}, {gs == gs2 : Nc.Holes()} & Nc.Alike(hs, e, u) & Nc.Alike(gs, e1, e2), q3, lead({gs == gs2 : Nc.Holes()}, Nc.Alike(hs, e, u) & Nc.Alike(gs, e1, e2), q4,
            pair(Nc.Alike(hs, e, u), Nc.Alike(gs, e1, e2), alike(hs, e, u, a), alike(gs, e1, e2, z))))))

def Out(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point) -> Type:
  T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))

def At(+o: T.Offer, +fs: T.Frames(), +p: T.Point) -> Data:
  {p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}

def own(+bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +p: T.Point, h: Either<At(o, fs, p), Out(bs, o, fs, p)>) -> Two(Either<At(o, fs, p), Out(bs, o, fs, p)>):
  match h:
    case Inl{+e}:
      (Inl{e}, Inl{e})
    case Inr{Tuple{a, b}}:
      right(At(o, fs, p), Out(bs, o, fs, p), pair(T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)), T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs)),
        above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs), a), on(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs), b)))

def task.comes(own0: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Task.comes(bs, s, own0, p)) -> Two(T.Task.comes(bs, s, own0, p)):
  match own0 h:
    case None{} k:
      comes(bs, s, T.Point.step(bs, p), k)
    case Some{T.Own{_, +o, +fs}} Inl{+e}:
      (Inl{e}, Inl{e})
    case Some{T.Own{_, +o, +fs}} Inr{Tuple{+f, k}}:
      right(Gc.And(T.Offer.blank(bs, o), At(o, fs, p)), T.Offer.comes(bs, o) & Either<At(o, fs, p), Out(bs, o, fs, p)>, lead(T.Offer.comes(bs, o), Either<At(o, fs, p), Out(bs, o, fs, p)>, f, own(bs, o, fs, p, k)))

def waits(+bs: T.Blocks(), +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), h: T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}) ->
  Two(T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}):
  match h:
    case Tuple{+f, Tuple{l, +g}}:
      lead(T.Offer.comes(bs, o), Nc.Beside.is_like(T.Offer.beside(o), r) & {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}, f,
        tail(Nc.Beside.is_like(T.Offer.beside(o), r), {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}, like(T.Offer.beside(o), r, l), g))

def suits(p: T.Point, k: T.Hand, +bs: T.Blocks(), h: T.Point.suits(bs, p, k)) -> Two(T.Point.suits(bs, p, k)):
  match p k h:
    case T.Point.call{+c} T.Hand.runs{_} +e:
      (e, e)
    case T.Point.call{+c} T.Hand.parks{} e:
      Empty.absurd(Two(Empty), e)
    case T.Point.call{+c} T.Hand.leaves{_} e:
      Empty.absurd(Two(Empty), e)
    case T.Point.call{+c} T.Hand.left{} e:
      Empty.absurd(Two(Empty), e)
    case T.Point.waits{_, _, _, _} T.Hand.runs{_} e:
      Empty.absurd(Two(Empty), e)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.parks{} e:
      waits(bs, o, r, fs, e)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.leaves{_} e:
      waits(bs, o, r, fs, e)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.left{} e:
      waits(bs, o, r, fs, e)

def fine.on(+bs: T.Blocks(), +o: T.Offer, +js: T.Frames(), +gs: T.Frames(), h: T.Offer.fine(bs, o) & T.On(js, gs)) -> Two(T.Offer.fine(bs, o) & T.On(js, gs)):
  match h:
    case Tuple{+f, k}:
      lead(T.Offer.fine(bs, o), T.On(js, gs), f, on(js, gs, k))

def entry(e: T.Entry, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Entry.fine(bs, s, p, e)) -> Two(T.Entry.fine(bs, s, p, e)):
  match e h:
    case T.Entry{_, +o, T.Phase.self{+r}, +fs} Tuple{+f, Tuple{l, Tuple{m, Tuple{a, b}}}}:
      +gs = {Nc.Beside.frames(r, fs) : T.Frames()}
      lead(T.Offer.comes(bs, o), Nc.Beside.is_like(T.Offer.beside(o), r) & T.Comes(bs, s, T.Beside.go(r, fs)) & T.Comes.above(bs, T.Beside.go(r, fs), T.Point.step(bs, p), gs) & T.On(T.Point.stay(p), gs), f,
        pair(Nc.Beside.is_like(T.Offer.beside(o), r), T.Comes(bs, s, T.Beside.go(r, fs)) & T.Comes.above(bs, T.Beside.go(r, fs), T.Point.step(bs, p), gs) & T.On(T.Point.stay(p), gs), like(T.Offer.beside(o), r, l),
          pair(T.Comes(bs, s, T.Beside.go(r, fs)), T.Comes.above(bs, T.Beside.go(r, fs), T.Point.step(bs, p), gs) & T.On(T.Point.stay(p), gs), comes(bs, s, T.Beside.go(r, fs), m),
            pair(T.Comes.above(bs, T.Beside.go(r, fs), T.Point.step(bs, p), gs), T.On(T.Point.stay(p), gs), above(bs, T.Beside.go(r, fs), T.Point.step(bs, p), gs, a), on(T.Point.stay(p), gs, b)))))
    case T.Entry.closed{+f, +fs} k:
      on(T.Point.stay(p), Con{f, fs}, k)
    case T.Entry{_, +o, T.Phase.open{}, +fs} k:
      fine.on(bs, o, T.Point.stay(p), Con{T.Offer.frame(o), fs}, k)
    case T.Entry{_, +o, T.Phase.given{}, +fs} k:
      fine.on(bs, o, T.Point.stay(p), Con{T.Offer.frame(o), fs}, k)

def entries(es: List<&2, T.Entry>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +n: Nat, h: T.Entries.fine(es, bs, s, p, n)) -> Two(T.Entries.fine(es, bs, s, p, n)):
  match es h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{+e, +rest} Tuple{+l, Tuple{a, r}}:
      lead({Nat.is_le(n, List.length(&2, Fl.Frame, T.Entry.under(e))) == True{} : Bool}, T.Entry.fine(bs, s, p, e) & T.Entries.fine(rest, bs, s, p, T.Entry.depth(e)), l,
        pair(T.Entry.fine(bs, s, p, e), T.Entries.fine(rest, bs, s, p, T.Entry.depth(e)), entry(e, bs, s, p, a), entries(rest, bs, s, p, T.Entry.depth(e), r)))

def task(t: T.Task, +bs: T.Blocks(), +s: Fl.Step, h: T.Task.fine(bs, s, t)) -> Two(T.Task.fine(bs, s, t)):
  match t h:
    case T.Task{+own0, +k, +p, +es} Tuple{a, Tuple{b, c}}:
      pair(T.Task.comes(bs, s, own0, p), T.Point.suits(bs, p, k) & T.Entries.fine(es, bs, T.Task.start(bs, s, own0), p, T.Own.depth(own0)), task.comes(own0, bs, s, p, a),
        pair(T.Point.suits(bs, p, k), T.Entries.fine(es, bs, T.Task.start(bs, s, own0), p, T.Own.depth(own0)), suits(p, k, bs, b), entries(es, bs, T.Task.start(bs, s, own0), p, T.Own.depth(own0), c)))

def tasks(ts: List<&2, T.Task>, +bs: T.Blocks(), +s: Fl.Step, h: T.Tasks.fine(ts, bs, s)) -> Two(T.Tasks.fine(ts, bs, s)):
  match ts h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{+t, +rest} Tuple{a, r}:
      pair(T.Task.fine(bs, s, t), T.Tasks.fine(rest, bs, s), task(t, bs, s, a), tasks(rest, bs, s, r))

def said(ss: List<&2, T.Said>, +bs: T.Blocks(), h: T.Said.fine(ss, bs)) -> Two(T.Said.fine(ss, bs)):
  match ss h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{T.Said{_, +o, +y}, +rest} Tuple{Tuple{+f, Tuple{+g, +a}}, r}:
      pair(T.Said.one(bs, o, y), T.Said.fine(rest, bs), ((f, (g, a)), (f, (g, a))), said(rest, bs, r))

def check(ck: Maybe<&2, Ss.Call>, +bs: T.Blocks(), +s: Fl.Step, h: T.Check.comes(bs, s, ck)) -> Two(T.Check.comes(bs, s, ck)):
  match ck h:
    case None{} _:
      (Unit{}, Unit{})
    case Some{+c} Tuple{a, +g}:
      tail(T.Comes(bs, s, Ss.Call.step(bs, c)), T.Call.suits(bs, c), comes(bs, s, Ss.Call.step(bs, c), a), g)

def all(a: T.All, +bs: T.Blocks(), +s: Fl.Step, h: T.All.fine(bs, s, a)) -> Two(T.All.fine(bs, s, a)):
  match a h:
    case T.All{+ts, +ss, +ck} Tuple{x, Tuple{y, Tuple{+o, Tuple{+n, c}}}}:
      pair(T.Tasks.fine(ts, bs, s), T.Said.fine(ss, bs) & T.All.once(T.All{ts, ss, ck}) & T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss))) & T.Check.comes(bs, s, ck), tasks(ts, bs, s, x), pair(T.Said.fine(ss, bs), T.All.once(T.All{ts, ss, ck}) & T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss))) & T.Check.comes(bs, s, ck), said(ss, bs, y),
        lead(T.All.once(T.All{ts, ss, ck}), T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss))) & T.Check.comes(bs, s, ck), o, lead(T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss))), T.Check.comes(bs, s, ck), n, check(ck, bs, s, c)))))

# LEMMA: WHO HAS THE MEANING HAS IT TWICE
def means(t: N.Turn, +a: T.All, h: N.Means(t, a)) -> Two(N.Means(t, a)):
  match t h:
    case N.Turn{+g, _, +s, _, _, _} Tuple{f, +r}:
      tail(T.All.fine(N.Prog.blocks(g), s, a), N.All.real(a, N.Prog.blocks(g), s), all(a, N.Prog.blocks(g), s, f), r)
