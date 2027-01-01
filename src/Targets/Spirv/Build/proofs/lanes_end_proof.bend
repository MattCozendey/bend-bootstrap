# The proof of lanes_end.bend
# ===========================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ./lanes_tasks_above.bend as B
import ./lanes_state.bend as T
import ./lanes_all.bend as S
import ./lanes_end.bend as E

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# No frame waits below a value that ends the program
# --------------------------------------------------

def Fs.is_nil(fs: T.Frames()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def app.con(us: T.Frames(), +f: Fl.Frame, +fs: T.Frames()) -> {Fs.is_nil(List.append(&2, Fl.Frame, us, Con{f, fs})) == False{} : Bool}:
  match us:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def on.none(-G: Type, +f: Fl.Frame, +fs: T.Frames(), h: T.On(Nil{}, Con{f, fs})) -> G:
  (+us, q) = h
  K.ft(G, Equal.trans(Bool, True{}, Fs.is_nil(List.append(&2, Fl.Frame, us, Con{f, fs})), False{}, Equal.cong(T.Frames(), Bool, z => Fs.is_nil(z), Nil{}, List.append(&2, Fl.Frame, us, Con{f, fs}), q), app.con(us, f, fs)))

def beside.none(-G: Type, r: Nc.Beside, +fs: T.Frames(), h: T.On(Nil{}, Nc.Beside.frames(r, fs))) -> G:
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      on.none(G, g, List.append(&2, Fl.Frame, js, fs), h)

def entry.none(-G: Type, +bs: T.Blocks(), +s: Fl.Step, +v: Fl.Val, e: T.Entry, h: T.Entry.fine(bs, s, T.Point.call{Ss.Call.done{v}}, e)) -> G:
  match e:
    case T.Entry{+id, +o, T.Phase.self{+r}, +fs}:
      (_, (_, (_, (_, w)))) = h
      beside.none(G, r, fs, w)
    case T.Entry{+id, +o, T.Phase.open{}, +fs}:
      (_, w) = h
      on.none(G, T.Offer.frame(o), fs, w)
    case T.Entry{+id, +o, T.Phase.given{}, +fs}:
      (_, w) = h
      on.none(G, T.Offer.frame(o), fs, w)
    case T.Entry.closed{+f, +fs}:
      on.none(G, f, fs, h)

def entries.none(es: List<&2, T.Entry>, +bs: T.Blocks(), +s: Fl.Step, +v: Fl.Val, +n: Nat, h: T.Entries.fine(es, bs, s, T.Point.call{Ss.Call.done{v}}, n)) -> {es == Nil{} : List<&2, T.Entry>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      (_, (w, _)) = h
      entry.none({Con{e, rest} == Nil{} : List<&2, T.Entry>}, bs, s, v, e, w)

# Other work never ends the program
# ---------------------------------

def Call.is_done(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.done{_}:
      True{}
    case _:
      False{}

def Point.is_done(p: T.Point) -> Bool:
  match p:
    case T.Point.call{c}:
      Call.is_done(c)
    case T.Point.waits{_, _, _, _}:
      False{}

def enter.not(o: T.Offer, +fs: T.Frames()) -> {Call.is_done(T.Offer.enter(o, fs)) == False{} : Bool}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def own.which(-G: Type, +bs: T.Blocks(), +o: T.Offer, +fs: T.Frames(), +v: Fl.Val,
  h: Either<{T.Point.call{Ss.Call.done{v}} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.done{v}, Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(Nil{}, Nc.Beside.frames(T.Offer.beside(o), fs))>) -> G:
  match h:
    case Inl{q}:
      K.ft(G, Equal.trans(Bool, True{}, Call.is_done(T.Offer.enter(o, fs)), False{}, Equal.cong(T.Point, Bool, z => Point.is_done(z), T.Point.call{Ss.Call.done{v}}, T.Point.call{T.Offer.enter(o, fs)}, q), enter.not(o, fs)))
    case Inr{w}:
      (_, z) = w
      beside.none(G, T.Offer.beside(o), fs, z)

def own.not(-G: Type, +bs: T.Blocks(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: T.Frames(), +v: Fl.Val, h: T.Task.comes(bs, s, Some{T.Own{id, o, fs}}, T.Point.call{Ss.Call.done{v}})) -> G:
  match h:
    case Inl{Tuple{_, q}}:
      own.which(G, bs, o, fs, v, Inl{q})
    case Inr{Tuple{_, w}}:
      own.which(G, bs, o, fs, v, w)

# The place of the task
# ---------------------

def tasks.at(xs: S.Tasks(), +t: T.Task, +ys: S.Tasks(), +bs: T.Blocks(), +s: Fl.Step, h: T.Tasks.fine(S.Tasks.at(xs, t, ys), bs, s)) -> T.Task.fine(bs, s, t):
  match xs:
    case Nil{}:
      (a, _) = h
      a
    case Con{+x, +rest}:
      (_, b) = h
      tasks.at(rest, t, ys, bs, s, b)

def help.not(xs: S.Tasks(), -G: Type, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: S.Tasks(), a: T.Tasks.help(S.Tasks.at(xs, T.Task{None{}, h, p, es}, ys))) -> G:
  match xs:
    case Nil{}:
      Empty.absurd(G, a)
    case Con{T.Task{Some{_}, T.Hand.runs{_}, _, _}, +rest}:
      help.not(rest, G, h, p, es, ys, a)
    case Con{T.Task{Some{_}, T.Hand.leaves{_}, _, _}, +rest}:
      help.not(rest, G, h, p, es, ys, a)
    case Con{T.Task{Some{_}, T.Hand.left{}, _, _}, +rest}:
      help.not(rest, G, h, p, es, ys, a)
    case Con{T.Task{Some{_}, T.Hand.parks{}, _, _}, _}:
      Empty.absurd(G, a)
    case Con{T.Task{None{}, _, _, _}, _}:
      Empty.absurd(G, a)

def first(xs: S.Tasks(), +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: S.Tasks(), a: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{None{}, h, p, es}, ys)))) -> {xs == Nil{} : S.Tasks()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      help.not(rest, {Con{x, rest} == Nil{} : S.Tasks()}, h, p, es, ys, a)

# Flow ends with one value
# ------------------------

def done.val(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.done{v}:
      v
    case _:
      Fl.Val.nil{}

def Step.is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

def not.done(-G: Type, +s: Fl.Step, +v: Fl.Val, n: {Step.is_done(s) == False{} : Bool}, h: {s == Fl.Step.done{v} : Fl.Step}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Step.is_done(s), True{}, Equal.sym(Bool, Step.is_done(s), False{}, n), Equal.cong(Fl.Step, Bool, z => Step.is_done(z), s, Fl.Step.done{v}, h)))

def stays(m: Nat, +bs: T.Blocks(), +v: Fl.Val) -> {Fl.State.run(m, bs, Fl.Step.done{v}) == Fl.Step.done{v} : Fl.Step}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def done.done(+a: Fl.Val, +b: Fl.Val, h: {Fl.Step.done{a} == Fl.Step.done{b} : Fl.Step}) -> {a == b : Fl.Val}:
  Equal.cong(Fl.Step, Fl.Val, z => done.val(z), Fl.Step.done{a}, Fl.Step.done{b}, h)

def one.value(n: Nat, m: Nat, +bs: T.Blocks(), s: Fl.Step, +w: Fl.Val, +v: Fl.Val, h: {Fl.State.run(n, bs, s) == Fl.Step.done{w} : Fl.Step}, g: {Fl.State.run(m, bs, s) == Fl.Step.done{v} : Fl.Step}) -> {w == v : Fl.Val}:
  match n m s:
    case 1n+(+k) 1n+(+j) Fl.Step.next{+t}:
      one.value(k, j, bs, Fl.State.step(bs, t), w, v, h, g)
    case 0n +j Fl.Step.next{+t}:
      not.done({w == v : Fl.Val}, Fl.Step.next{t}, w, {==}, h)
    case 1n+(+k) 0n Fl.Step.next{+t}:
      not.done({w == v : Fl.Val}, Fl.Step.next{t}, v, {==}, g)
    case +k +j Fl.Step.done{+x}:
      Equal.trans(Fl.Val, w, x, v, done.done(w, x, Equal.trans(Fl.Step, Fl.Step.done{w}, Fl.State.run(k, bs, Fl.Step.done{x}), Fl.Step.done{x}, Equal.sym(Fl.Step, Fl.State.run(k, bs, Fl.Step.done{x}), Fl.Step.done{w}, h), stays(k, bs, x))),
        done.done(x, v, Equal.trans(Fl.Step, Fl.Step.done{x}, Fl.State.run(j, bs, Fl.Step.done{x}), Fl.Step.done{v}, Equal.sym(Fl.Step, Fl.State.run(j, bs, Fl.Step.done{x}), Fl.Step.done{x}, stays(j, bs, x)), g)))
    case 0n +j Fl.Step.stuck{}:
      not.done({w == v : Fl.Val}, Fl.Step.stuck{}, w, {==}, h)
    case 1n+_ +j Fl.Step.stuck{}:
      not.done({w == v : Fl.Val}, Fl.Step.stuck{}, w, {==}, h)
    case 0n +j Fl.Step.wrong{}:
      not.done({w == v : Fl.Val}, Fl.Step.wrong{}, w, {==}, h)
    case 1n+_ +j Fl.Step.wrong{}:
      not.done({w == v : Fl.Val}, Fl.Step.wrong{}, w, {==}, h)

# The end
# -------

def Ended(+bs: T.Blocks(), +s: Fl.Step, +v: Fl.Val, +t: T.Task, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +xs: S.Tasks()) -> Type:
  {xs == Nil{} : S.Tasks()} & {t == T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Call.done{v}}, Nil{}} : T.Task} & {T.All.stop(T.All{S.Tasks.at(xs, t, ys), ss, ck}) == E.Alone(Ss.Call.done{v}) : T.All} &
    T.Comes(bs, s, Fl.Step.done{v}) & Is(Fl.Val.is_term(v)) & (@+n: Nat -> @+w: Fl.Val -> {Fl.State.run(n, bs, s) == Fl.Step.done{w} : Fl.Step} -> {w == v : Fl.Val})

def ended(+bs: T.Blocks(), +s: Fl.Step, +v: Fl.Val, +h: T.Hand, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +xs: S.Tasks(), a: {h == T.Hand.runs{0n} : T.Hand}, b: {es == Nil{} : List<&2, T.Entry>}, c: {xs == Nil{} : S.Tasks()},
  d: T.Comes(bs, s, Fl.Step.done{v}), t: Is(Fl.Val.is_term(v))) -> Ended(bs, s, v, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs):
  (+m, +q) = d
  %Equal.sym(T.Hand, h, T.Hand.runs{0n}, a) : Ended(bs, s, v, T.Task{None{}, _, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs)
  %Equal.sym(List<&2, T.Entry>, es, Nil{}, b) : Ended(bs, s, v, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Call.done{v}}, _}, ys, ss, ck, xs)
  %Equal.sym(S.Tasks(), xs, Nil{}, c) : Ended(bs, s, v, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Call.done{v}}, Nil{}}, ys, ss, ck, _)
  ({==}, ({==}, ({==}, ((m, q), (t, +n => +w => e => one.value(n, m, bs, s, w, v, e, q))))))

def lead.at(xs: S.Tasks(), +t: T.Task, +ys: S.Tasks(), c: {xs == Nil{} : S.Tasks()}, a: T.Tasks.lead(S.Tasks.at(xs, t, ys))) -> T.Tasks.lead(Con{t, ys}):
  %c : T.Tasks.lead(S.Tasks.at(_, t, ys))
  a

# the hand is that of the first lane, and the value is that of a term
def hand.both(h: T.Hand, +v: Fl.Val, +es: List<&2, T.Entry>, +ys: S.Tasks(), +bs: T.Blocks(), b: T.Point.suits(bs, T.Point.call{Ss.Call.done{v}}, h), a: T.Tasks.lead(Con{T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys})) ->
  Gc.And({h == T.Hand.runs{0n} : T.Hand}, Is(Fl.Val.is_term(v))):
  match h:
    case T.Hand.runs{+l}:
      (Equal.cong(Nat, T.Hand, z => T.Hand.runs{z}, l, 0n, a), K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), K.p2.fst({Ss.Call.is_good(Ss.Call.done{v}) == True{} : Bool}, Unit, b)))
    case T.Hand.parks{}:
      Empty.absurd(Gc.And({T.Hand.parks{} == T.Hand.runs{0n} : T.Hand}, Is(Fl.Val.is_term(v))), b)
    case T.Hand.leaves{+l}:
      Empty.absurd(Gc.And({T.Hand.leaves{l} == T.Hand.runs{0n} : T.Hand}, Is(Fl.Val.is_term(v))), b)
    case T.Hand.left{}:
      Empty.absurd(Gc.And({T.Hand.left{} == T.Hand.runs{0n} : T.Hand}, Is(Fl.Val.is_term(v))), b)

def task.lead(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +h: T.Hand, +v: Fl.Val, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, w: T.Comes(bs, s, Fl.Step.done{v}),
  g: Gc.And({h == T.Hand.runs{0n} : T.Hand}, Is(Fl.Val.is_term(v))), z: {xs == Nil{} : S.Tasks()}, e: {es == Nil{} : List<&2, T.Entry>}) -> Ended(bs, s, v, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs):
  (a, t) = g
  ended(bs, s, v, h, es, ys, ss, ck, xs, a, e, z, w, t)

def task.none(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +h: T.Hand, +v: Fl.Val, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>,
  a: T.Task.fine(bs, s, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}), b: T.Tasks.lead(S.Tasks.at(xs, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys)), c: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys)))) ->
  Ended(bs, s, v, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs):
  (w, (u, k)) = a
  +z = first(xs, h, T.Point.call{Ss.Call.done{v}}, es, ys, c)
  task.lead(bs, s, xs, h, v, es, ys, ss, ck, w, hand.both(h, v, es, ys, bs, u, lead.at(xs, T.Task{None{}, h, T.Point.call{Ss.Call.done{v}}, es}, ys, z, b)), z, entries.none(es, bs, s, v, 0n, k))

def task.end(own: Maybe<&2, T.Own>, +bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +h: T.Hand, +v: Fl.Val, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>,
  a: T.Task.fine(bs, s, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}), b: T.Tasks.lead(S.Tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys)), c: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys)))) ->
  Ended(bs, s, v, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs):
  match own:
    case None{}:
      task.none(bs, s, xs, h, v, es, ys, ss, ck, a, b, c)
    case Some{T.Own{+id, +o, +fs}}:
      (w, _) = a
      own.not(Ended(bs, s, v, T.Task{Some{T.Own{id, o, fs}}, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs), bs, s, id, o, fs, v, w)

def end.of(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +own: Maybe<&2, T.Own>, +h: T.Hand, +v: Fl.Val, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>,
  a: T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys), ss, ck})) -> Ended(bs, s, v, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys, ss, ck, xs):
  (f, (_, ((l, (p, _)), _))) = a
  task.end(own, bs, s, xs, h, v, es, ys, ss, ck, tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys, bs, s, f), l, p)

def end() -> E.End.fine():
  +bs => +s => +xs => +own => +h => +v => +es => +ys => +ss => +ck => a => end.of(bs, s, xs, own, h, v, es, ys, ss, ck, a)

def start() -> E.Start.fine():
  +bs => +c => +g => ((((0n, {==}), (g, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{}))))

# An end without a value
# ----------------------

def not.over(-G: Type, +t: Fl.State, +e: Fl.Step, h: {Fl.Step.next{t} == e : Fl.Step}, o: {E.Step.is_over(e) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, E.Step.is_over(e), True{}, Equal.cong(Fl.Step, Bool, z => E.Step.is_over(z), Fl.Step.next{t}, e, h), o))

def one.end(n: Nat, m: Nat, +bs: T.Blocks(), s: Fl.Step, +a: Fl.Step, +b: Fl.Step, h: {Fl.State.run(n, bs, s) == a : Fl.Step}, g: {Fl.State.run(m, bs, s) == b : Fl.Step}, p: {E.Step.is_over(a) == True{} : Bool}, q: {E.Step.is_over(b) == True{} : Bool}) -> {a == b : Fl.Step}:
  match n m s:
    case 1n+(+k) 1n+(+j) Fl.Step.next{+t}:
      one.end(k, j, bs, Fl.State.step(bs, t), a, b, h, g, p, q)
    case 0n +j Fl.Step.next{+t}:
      not.over({a == b : Fl.Step}, t, a, h, p)
    case 1n+(+k) 0n Fl.Step.next{+t}:
      not.over({a == b : Fl.Step}, t, b, g, q)
    case 0n 0n Fl.Step.done{+x}:
      Equal.trans(Fl.Step, a, Fl.Step.done{x}, b, Equal.sym(Fl.Step, Fl.Step.done{x}, a, h), g)
    case 0n 1n+(+l) Fl.Step.done{+x}:
      Equal.trans(Fl.Step, a, Fl.Step.done{x}, b, Equal.sym(Fl.Step, Fl.Step.done{x}, a, h), g)
    case 1n+(+k) 0n Fl.Step.done{+x}:
      Equal.trans(Fl.Step, a, Fl.Step.done{x}, b, Equal.sym(Fl.Step, Fl.Step.done{x}, a, h), g)
    case 1n+(+k) 1n+(+l) Fl.Step.done{+x}:
      Equal.trans(Fl.Step, a, Fl.Step.done{x}, b, Equal.sym(Fl.Step, Fl.Step.done{x}, a, h), g)
    case 0n 0n Fl.Step.stuck{}:
      Equal.trans(Fl.Step, a, Fl.Step.stuck{}, b, Equal.sym(Fl.Step, Fl.Step.stuck{}, a, h), g)
    case 0n 1n+(+l) Fl.Step.stuck{}:
      Equal.trans(Fl.Step, a, Fl.Step.stuck{}, b, Equal.sym(Fl.Step, Fl.Step.stuck{}, a, h), g)
    case 1n+(+k) 0n Fl.Step.stuck{}:
      Equal.trans(Fl.Step, a, Fl.Step.stuck{}, b, Equal.sym(Fl.Step, Fl.Step.stuck{}, a, h), g)
    case 1n+(+k) 1n+(+l) Fl.Step.stuck{}:
      Equal.trans(Fl.Step, a, Fl.Step.stuck{}, b, Equal.sym(Fl.Step, Fl.Step.stuck{}, a, h), g)
    case 0n 0n Fl.Step.wrong{}:
      Equal.trans(Fl.Step, a, Fl.Step.wrong{}, b, Equal.sym(Fl.Step, Fl.Step.wrong{}, a, h), g)
    case 0n 1n+(+l) Fl.Step.wrong{}:
      Equal.trans(Fl.Step, a, Fl.Step.wrong{}, b, Equal.sym(Fl.Step, Fl.Step.wrong{}, a, h), g)
    case 1n+(+k) 0n Fl.Step.wrong{}:
      Equal.trans(Fl.Step, a, Fl.Step.wrong{}, b, Equal.sym(Fl.Step, Fl.Step.wrong{}, a, h), g)
    case 1n+(+k) 1n+(+l) Fl.Step.wrong{}:
      Equal.trans(Fl.Step, a, Fl.Step.wrong{}, b, Equal.sym(Fl.Step, Fl.Step.wrong{}, a, h), g)

def over.of(+bs: T.Blocks(), +s: Fl.Step, +e: Fl.Step, h: T.Comes(bs, s, e), +q: {E.Step.is_over(e) == True{} : Bool}) ->
  T.Comes(bs, s, e) & (@+n: Nat -> @+a: Fl.Step -> {Fl.State.run(n, bs, s) == a : Fl.Step} -> {E.Step.is_over(a) == True{} : Bool} -> {a == e : Fl.Step}):
  (+m, +g) = h
  ((m, g), +n => +a => k => p => one.end(n, m, bs, s, a, e, k, g, p, q))

def task.comes(+bs: T.Blocks(), +s: Fl.Step, +h: T.Hand, +c: Ss.Call, +es: List<&2, T.Entry>, a: T.Task.fine(bs, s, T.Task{None{}, h, T.Point.call{c}, es})) -> T.Comes(bs, s, Ss.Call.step(bs, c)):
  (w, _) = a
  w

def all.comes(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +h: T.Hand, +c: Ss.Call, +es: List<&2, T.Entry>, +ys: S.Tasks(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>,
  a: T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{None{}, h, T.Point.call{c}, es}, ys), ss, ck})) -> T.Comes(bs, s, Ss.Call.step(bs, c)):
  (f, _) = a
  task.comes(bs, s, h, c, es, tasks.at(xs, T.Task{None{}, h, T.Point.call{c}, es}, ys, bs, s, f))

def over() -> E.Over.fine():
  +bs => +s => +xs => +h => +c => +es => +ys => +ss => +ck => +i => +u => a => +g => +q =>
    over.of(bs, s, Fl.State.step(bs, u), Cc.chain(bs, s, Ss.Call.step(bs, c), Fl.State.step(bs, u), all.comes(bs, s, xs, h, c, es, ys, ss, ck, a),
      B.above.comes(bs, Ss.Call.step(bs, c), Fl.State.step(bs, u), Ss.Step.frames(Ss.Call.step(bs, c)), B.goes.above(i, bs, Ss.Call.step(bs, c), u, Fl.State.step(bs, u), Ss.Step.frames(Ss.Call.step(bs, c)), g, (Nil{}, {==}), {==}))), q)
