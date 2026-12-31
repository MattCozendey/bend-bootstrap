# A jump that gets no value for a watched frame
# =============================================
#
# Runs.past of lanes_jump_tasks.bend, from the words of the state (Task.words of lanes_now.bend). Before a jump the lane compares the word of the frames of the call c with the last word
# that it watches. When they differ, each entry stays, and it waits below the frame that may get a value. When they are the same, the lane forgets its last entry, and those before it
# wait below that one.
#
# Up: a frame that the lane noted is above the last entry and above those noted before. Noted.fine of lanes_now.bend does not say it, and without it Runs.past is false (Low, at the end).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/order.bend as O
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Co
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ./lanes_state.bend as T
import ./lanes_words.bend as Lw
import ./lanes_tasks.bend as S
import ./lanes_tasks_entries.bend as E
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J
import ./lanes_jumps.bend as Ju
import ./lanes_tasks_steps.bend as Gt
import ./lanes_all.bend as A
import ./lanes_far.bend as Fr
import ./lanes_jump_fine.bend as F

def Words() -> Data:
  List<&2, Nt.Wd>

def Lists() -> Data:
  List<&2, P.Fs()>

# The last word
# -------------

# the last of the words from a on that point to xs is not w
def Apart(xs: Lists(), +m: Words(), +a: Nat, +w: Nt.Wd) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{_, Nil{}}:
      {Nt.Mem.get(m, a) == w : Nt.Wd} -> Empty
    case Con{_, Con{ys, rest}}:
      Apart(Con{ys, rest}, m, 1n+a, w)

# how many frames wait at the last one of xs; k: when there is none
def Last(xs: Lists(), k: Nat) -> Nat:
  match xs:
    case Nil{}:
      k
    case Con{fs, rest}:
      Last(rest, E.Len(fs))

def some(xs: Lists()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def le.not(k: Nat, n: Nat, q: {Nat.is_eq(k, n) == False{} : Bool}, l: Gc.Le(k, n)) -> Gc.Le(1n+k, n):
  match k n:
    case 0n 0n:
      K.ft(Gc.Le(1n, 0n), q)
    case 0n 1n+(+b):
      K.le.of_zero(b)
    case 1n+(+a) 0n:
      K.ff(Gc.Le(2n+a, 0n), l)
    case 1n+(+a) 1n+(+b):
      le.not(a, b, q, l)

def less.if(b: Bool, +k: Nat, +n: Nat, +q: {Nat.is_eq(k, n) == b : Bool}, l: Gc.Le(k, n), no: {k == n : Nat} -> Empty) -> Gc.Le(1n+k, n):
  match b:
    case True{}:
      Empty.absurd(Gc.Le(1n+k, n), no(K.eq.nat(k, n, q)))
    case False{}:
      le.not(k, n, q, l)

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

# the word of all n frames is w itself
def down.all(+m: Words(), +a: Nat, +w: Nt.Wd, +k: Nat, +n: Nat, +e: {Nt.Mem.get(m, a) == N.Frame.down(Nat.sub(n, k), m, w) : Nt.Wd}, +q: {k == n : Nat}) -> {Nt.Mem.get(m, a) == w : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(Nat.sub(n, k), m, w), w, e,
    (%Equal.sym(Nat, k, n, q) : {N.Frame.down(Nat.sub(n, _), m, w) == w : Nt.Wd}; %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.same(n)) : {N.Frame.down(_, m, w) == w : Nt.Wd}; {==}))

# the last watched frame is below the first one of the call
def last.less(xs: Lists(), +x: P.Fs(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, +k: Nat, h: N.Watched.at(Con{x, xs}, m, y, shown, a, w, n), no: Apart(Con{x, xs}, m, a, w)) -> Gc.Le(1n+Last(Con{x, xs}, k), n):
  match xs:
    case Nil{}:
      ((_, (l, +e)), _) = h
      less.if(Nat.is_eq(E.Len(x), n), E.Len(x), n, {==}, l, q => no(down.all(m, a, w, E.Len(x), n, e, q)))
    case Con{+z, +rest}:
      (_, g) = h
      last.less(rest, z, m, y, shown, 1n+a, w, n, E.Len(x), g, no)

# and it is one of them
def last.le(xs: Lists(), +x: P.Fs(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, +k: Nat, h: N.Watched.at(Con{x, xs}, m, y, shown, a, w, n)) -> Gc.Le(Last(Con{x, xs}, k), n):
  match xs:
    case Nil{}:
      ((_, (l, _)), _) = h
      l
    case Con{+z, +rest}:
      (_, g) = h
      last.le(rest, z, m, y, shown, 1n+a, w, n, E.Len(x), g)

# What the lane watches
# ---------------------

# each noted frame is above those before it, of which the last one has k frames with its own
def Up(xs: List<&2, T.Noted>, +k: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{T.Noted{_, +fs}, rest}:
      Gc.And(Gc.Le(k, E.Len(fs)), Up(rest, 1n+E.Len(fs)))

def Watched(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>) -> Lists():
  T.Watched.own(own, False{}, T.Watched.entries(es, T.Watched.noted(xs)))

def last.entries(es: J.Entries(), +rest: Lists(), +k: Nat) -> {Last(T.Watched.entries(es, rest), k) == Last(rest, J.Entries.deep(es, k)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +more}:
      %Equal.sym(Nat, E.Len(T.Entry.watch(e)), T.Entry.depth(e), F.watch.len(e)) : {Last(T.Watched.entries(more, rest), _) == Last(rest, J.Entries.deep(more, T.Entry.depth(e))) : Nat}
      last.entries(more, rest, T.Entry.depth(e))

def last.own(own: Maybe<&2, T.Own>, +rest: Lists()) -> {Last(T.Watched.own(own, False{}, rest), 0n) == Last(rest, T.Own.depth(own)) : Nat}:
  match own:
    case None{}:
      {==}
    case Some{T.Own{+i, T.Offer{+f, +b}, +fs}}:
      {==}

def last.all(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>) -> {Last(Watched(own, es, xs), 0n) == Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))) : Nat}:
  Equal.trans(Nat, Last(Watched(own, es, xs), 0n), Last(T.Watched.entries(es, T.Watched.noted(xs)), T.Own.depth(own)), Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))),
    last.own(own, T.Watched.entries(es, T.Watched.noted(xs))), last.entries(es, T.Watched.noted(xs), T.Own.depth(own)))

def noted.above(xs: List<&2, T.Noted>, +k: Nat, up: Up(xs, k)) -> Gc.Le(k, Last(T.Watched.noted(xs), k)):
  match xs:
    case Nil{}:
      K.le.refl(k)
    case Con{T.Noted{+f, +fs}, +rest}:
      (+a, b) = up
      K.le.trans(k, 1n+E.Len(fs), Last(T.Watched.noted(rest), 1n+E.Len(fs)), K.le.trans(k, E.Len(fs), 1n+E.Len(fs), a, K.le.succ(E.Len(fs), E.Len(fs), K.le.refl(E.Len(fs)))), noted.above(rest, 1n+E.Len(fs), b))

# no entry is deeper than the last watched frame
def deep.last(+own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>, up: Up(xs, J.Entries.deep(es, T.Own.depth(own)))) -> Gc.Le(J.Entries.deep(es, T.Own.depth(own)), Last(Watched(own, es, xs), 0n)):
  %Equal.sym(Nat, Last(Watched(own, es, xs), 0n), Last(T.Watched.noted(xs), J.Entries.deep(es, T.Own.depth(own))), last.all(own, es, xs)) : Gc.Le(J.Entries.deep(es, T.Own.depth(own)), _)
  noted.above(xs, J.Entries.deep(es, T.Own.depth(own)), up)

# Runs.past
# ---------

def below(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +more: J.Entries(), l: Gc.Le(1n+J.Entries.deep(es, T.Own.depth(own)), J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, more):
  Inr{Inl{l}}

def none.past(js: P.Fs(), +ws: P.Fs(), +k: Nat, +z: {k == 0n : Nat}) -> Gc.Alt(Gc.Le(J.Len(js), J.Len(ws)), Gc.Le(1n+k, J.Len(js))):
  match js:
    case Nil{}:
      Inl{K.le.of_zero(J.Len(ws))}
    case Con{+f, +fs}:
      Inr{(%Equal.sym(Nat, k, 0n, z) : Gc.Le(1n+_, 1n+J.Len(fs)); K.le.of_zero(J.Len(fs)))}

def none.of(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), h: Gc.Alt(Gc.Le(J.Len(T.Call.frames(c)), J.Len(S.Call.rest(bs, c))), Gc.Le(1n+J.Entries.deep(es, T.Own.depth(own)), J.Len(T.Call.frames(c))))) -> J.Runs.past(bs, own, c, es, Nil{}):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{Inl{l}}

def le.zero(k: Nat, l: Gc.Le(k, 0n)) -> {k == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      K.ff({1n+p == 0n : Nat}, l)

def stays.of(ws: Lists(), +bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +d: Gc.Le(J.Entries.deep(es, T.Own.depth(own)), Last(ws, 0n)),
  h: N.Watched.at(ws, m, y, shown, a, w, J.Len(T.Call.frames(c))), no: Apart(ws, m, a, w)) -> J.Runs.past(bs, own, c, es, Nil{}):
  match ws:
    case Nil{}:
      none.of(bs, own, c, es, none.past(T.Call.frames(c), S.Call.rest(bs, c), J.Entries.deep(es, T.Own.depth(own)), le.zero(J.Entries.deep(es, T.Own.depth(own)), d)))
    case Con{+x, +rest}:
      below(bs, own, c, es, Nil{}, K.le.trans(1n+J.Entries.deep(es, T.Own.depth(own)), 1n+Last(Con{x, rest}, 0n), J.Len(T.Call.frames(c)), d, last.less(rest, x, m, y, shown, a, w, J.Len(T.Call.frames(c)), 0n, h, no)))

# FACT: the last watched word is not the word w of the frames of c. Then each entry stays
def stays(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +xs: List<&2, T.Noted>, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, up: Up(xs, J.Entries.deep(es, T.Own.depth(own))),
  h: N.Watched.at(Watched(own, es, xs), m, y, shown, a, w, J.Len(T.Call.frames(c))), no: Apart(Watched(own, es, xs), m, a, w)) -> J.Runs.past(bs, own, c, es, Nil{}):
  stays.of(Watched(own, es, xs), bs, own, c, es, m, y, shown, a, w, deep.last(own, es, xs, up), h, no)

# The last entry goes away
# ------------------------

def noted.less(+xs: List<&2, T.Noted>, +z: T.Noted, +k: Nat, up: Up(Con{z, xs}, k)) -> Gc.Le(1n+k, Last(T.Watched.noted(Con{z, xs}), k)):
  match z:
    case T.Noted{+f, +fs}:
      (+a, b) = up
      K.le.trans(1n+k, 1n+E.Len(fs), Last(T.Watched.noted(xs), 1n+E.Len(fs)), a, noted.above(xs, 1n+E.Len(fs), b))

def some.le(ws: Lists(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(ws, m, y, shown, a, w, n)) -> Gc.Le(Last(ws, 0n), n):
  match ws:
    case Nil{}:
      K.le.of_zero(n)
    case Con{+x, +rest}:
      last.le(rest, x, m, y, shown, a, w, n, 0n, h)

# FACT: the lane forgets a frame that it noted: each entry stays
def forgets(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +z: T.Noted, +xs: List<&2, T.Noted>, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, up: Up(Con{z, xs}, J.Entries.deep(es, T.Own.depth(own))),
  h: N.Watched.at(Watched(own, es, Con{z, xs}), m, y, shown, a, w, J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, Nil{}):
  +k = J.Entries.deep(es, T.Own.depth(own))
  below(bs, own, c, es, Nil{}, K.le.trans(1n+k, Last(T.Watched.noted(Con{z, xs}), k), J.Len(T.Call.frames(c)), noted.less(xs, z, k, up),
    (%last.all(own, es, Con{z, xs}) : Gc.Le(_, J.Len(T.Call.frames(c))); some.le(Watched(own, es, Con{z, xs}), m, y, shown, a, w, J.Len(T.Call.frames(c)), h))))

def deep.snoc(es: J.Entries(), +e: T.Entry, +k: Nat) -> {J.Entries.deep(List.append(&2, T.Entry, es, [e]), k) == T.Entry.depth(e) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      deep.snoc(rest, e, T.Entry.depth(x))

def under.snoc(es: J.Entries(), +e: T.Entry, +k: Nat, +js: P.Fs(), h: F.Nest(List.append(&2, T.Entry, es, [e]), k, js)) -> Gc.Le(1n+J.Entries.deep(es, k), T.Entry.depth(e)):
  match es:
    case Nil{}:
      (+a, _) = h
      K.le.trans(1n+k, 1n+E.Len(T.Entry.under(e)), T.Entry.depth(e), a, E.under.depth(e))
    case Con{+x, +rest}:
      (_, (_, b)) = h
      under.snoc(rest, e, T.Entry.depth(x), js, b)

# FACT: the lane forgets its last entry e: those before it stay. Nest is from Entries.fine (nested of lanes_jump_fine.bend)
def pops(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +e: T.Entry, +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, nest: F.Nest(List.append(&2, T.Entry, es, [e]), T.Own.depth(own), T.Call.frames(c)),
  h: N.Watched.at(Watched(own, List.append(&2, T.Entry, es, [e]), Nil{}), m, y, shown, a, w, J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, [e]):
  +k = T.Own.depth(own)
  +all = {List.append(&2, T.Entry, es, [e]) : J.Entries()}
  below(bs, own, c, es, [e], K.le.trans(1n+J.Entries.deep(es, k), T.Entry.depth(e), J.Len(T.Call.frames(c)), under.snoc(es, e, k, T.Call.frames(c), nest),
    (%deep.snoc(es, e, k) : Gc.Le(_, J.Len(T.Call.frames(c))); %last.all(own, all, Nil{}) : Gc.Le(_, J.Len(T.Call.frames(c))); some.le(Watched(own, all, Nil{}), m, y, shown, a, w, J.Len(T.Call.frames(c)), h))))

# A call that takes no frame
# --------------------------

# all of js wait in the step t, or t gives a good value to them
def Keep(+bs: P.Bls(), +js: P.Fs(), +t: Fl.Step) -> Data:
  Gc.Alt(P.Over(Ss.Step.frames(t), js), Hp.Ex(Fl.Val, v => Gc.And({t == Fl.Step.ret(bs, v, js) : Fl.Step}, {Ss.Call.is_good(Ss.Give.call(v, js)) == True{} : Bool})))

def keep.start(+bs: P.Bls(), ok: Bool, +c: Fl.Code, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: F.Next(Fl.Step.start(ok, c, vs, fs)), h: P.Over(fs, js)) -> Keep(bs, js, Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      Inl{h}
    case False{}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)

def keep.enter(+bs: P.Bls(), b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: F.Next(Fl.Step.enter(b, w, vs, fs)), h: P.Over(fs, js)) -> Keep(bs, js, Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{_, +w2, +m, +c}}:
      keep.start(bs, Fl.Way.is_eq(w2, w) && Nat.is_eq(m, Fl.Val.length(vs)), c, vs, js, fs, n, h)
    case None{}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)

def keep.app.if(+bs: P.Bls(), same: Bool, +ok: Bool, +c: Fl.Code, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: F.Next(Fl.Step.app.if(same, ok, c, vs, fs)), h: P.Over(fs, js)) -> Keep(bs, js, Fl.Step.app.if(same, ok, c, vs, fs)):
  match same:
    case True{}:
      keep.start(bs, ok, c, vs, js, fs, n, h)
    case False{}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)

def keep.fun(+bs: P.Bls(), b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: F.Next(Fl.Step.app.enter(b, d, vs, fs)), h: P.Over(fs, js)) -> Keep(bs, js, Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{_, Fl.Way.fun{+d2}, +m, +c}}:
      keep.app.if(bs, Nt.Bool.is_eq(d, d2), Nat.is_eq(m, Fl.Val.length(vs)), c, vs, js, fs, n, h)
    case Some{Fl.Block{_, Fl.Way.run{}, +m, +c}}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)
    case Some{Fl.Block{_, Fl.Way.exp{}, +m, +c}}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)
    case Some{Fl.Block{_, Fl.Way.frame{}, +m, +c}}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)
    case None{}:
      K.ff(Keep(bs, js, Fl.Step.wrong{}), n)

def keep.app(f: Fl.Val, +bs: P.Bls(), +d: Bool, +x: Fl.Val, +js: P.Fs(), +fs: P.Fs(), n: F.Next(Fl.Step.app(bs, d, f, x, fs)), h: P.Over(fs, js)) -> Keep(bs, js, Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.fun{+g, +vs}:
      keep.fun(bs, Fl.Block.find(bs, g), d, Fl.Val.con{x, vs}, js, fs, n, h)
    case Fl.Val.lab{+z0}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.rfl{}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.opq{}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.tup{+z0, +z1, +z2}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.ctor{+z0, +z1}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.nat{+z0}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.u32{+z0}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.word{+z0, +z1}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.odd{+z0}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.exp{+z0, +z1}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.nil{}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)
    case Fl.Val.con{+z0, +z1}:
      K.ff(Keep(bs, js, Fl.Step.stuck{}), n)

def keep.ret(+bs: P.Bls(), +v: Fl.Val, fs: P.Fs(), n: F.Next(Fl.Step.ret(bs, v, fs)), +a: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +g: Gt.Good(fs)) -> Keep(bs, fs, Fl.Step.ret(bs, v, fs)):
  match fs:
    case Nil{}:
      K.ff(Keep(bs, Nil{}, Fl.Step.done{v}), n)
    case Con{+f, +rest}:
      Inr{(v, ({==}, Gt.give.good(v, f, rest, a, g)))}

def keep.if(dead: Bool, t: Bool, +bs: P.Bls(), +f: Fl.Val, +x: Fl.Val, +js: P.Fs(), +ws: P.Fs(), n: F.Next(Fl.Step.apply.if(dead, t, bs, f, x, ws)), +o: P.Over(ws, js)) -> Keep(bs, js, Fl.Step.apply.if(dead, t, bs, f, x, ws)):
  match dead t:
    case True{} True{}:
      keep.app(f, bs, True{}, x, js, ws, n, o)
    case True{} False{}:
      keep.app(f, bs, True{}, x, js, ws, n, o)
    case False{} False{}:
      keep.app(f, bs, False{}, x, js, ws, n, o)
    case False{} True{}:
      Inl{F.over.one(Fl.Frame{Fl.Rt.app(), Fl.Val.con{f, Fl.Val.nil{}}}, ws, js, o)}

def keep.apply(+bs: P.Bls(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: P.Fs(), n: F.Next(Fl.Step.apply(bs, t, f, xs, fs)), +a: {Re.Val.is_good(f, Re.Place.value{}) == True{} : Bool}, +g: Gt.Good(fs)) -> Keep(bs, fs, Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      keep.ret(bs, f, fs, n, a, g)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      keep.if(Sd.Name.is_eq(q, Co.Name.quan(True{})), t, bs, f, x, fs, Fl.Step.apply.rest(t, rest, fs), n, F.over.rest(t, rest, fs))
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.lab{+z0}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.rfl{}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.opq{}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.tup{+z0, +z1, +z2}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.ctor{+z0, +z1}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.nat{+z0}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.u32{+z0}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.word{+z0, +z1}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.odd{+z0}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.fun{+z0, +z1}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.exp{+z0, +z1}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.nil{}}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.rfl{}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.opq{}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.tup{+z0, +z1, +z2}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.ctor{+z0, +z1}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.nat{+z0}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.u32{+z0}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.word{+z0, +z1}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.odd{+z0}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.fun{+z0, +z1}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.exp{+z0, +z1}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.nil{}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.con{Fl.Val.con{+z0, +z1}, +x}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.lab{+z0}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.rfl{}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.opq{}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.tup{+z0, +z1, +z2}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.ctor{+z0, +z1}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.nat{+z0}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.u32{+z0}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.word{+z0, +z1}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.odd{+z0}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.fun{+z0, +z1}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)
    case Fl.Val.exp{+z0, +z1}:
      K.ff(Keep(bs, fs, Fl.Step.wrong{}), n)

def keep.pair(+bs: P.Bls(), dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: P.Fs()) -> Keep(bs, fs, Fl.Step.eval.pair(dead, q, a, b, fs)):
  match dead:
    case True{}:
      Inl{([Fl.Frame{Fl.Rt.pair_b(q), Fl.Val.con{a, Fl.Val.nil{}}}], {==})}
    case False{}:
      Inl{([Fl.Frame{Fl.Rt.pair_a(q), Fl.Val.con{b, Fl.Val.nil{}}}], {==})}

def keep.two(+bs: P.Bls(), t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: P.Fs(), n: F.Next(Fl.Step.eval.two(bs, t, v, fs)), +a: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +g: Gt.Good(fs)) -> Keep(bs, fs, Fl.Step.eval.two(bs, t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      keep.pair(bs, Co.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      keep.ret(bs, v, fs, n, a, g)

def keep.eval(data: Bool, +bs: P.Bls(), v: Fl.Val, +fs: P.Fs(), n: F.Next(Fl.Step.eval.if(data, bs, v, fs)), +a: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +g: Gt.Good(fs)) -> Keep(bs, fs, Fl.Step.eval.if(data, bs, v, fs)):
  match data v:
    case True{} +v0:
      keep.ret(bs, v0, fs, n, a, g)
    case False{} Fl.Val.exp{+f, +vs}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs, fs, n, (Nil{}, {==}))
    case False{} Fl.Val.lab{+z0}:
      keep.two(bs, Fl.Val.two(Fl.Val.lab{z0}), Fl.Val.lab{z0}, fs, n, a, g)
    case False{} Fl.Val.rfl{}:
      keep.two(bs, Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs, n, a, g)
    case False{} Fl.Val.opq{}:
      keep.two(bs, Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs, n, a, g)
    case False{} Fl.Val.tup{+z0, +z1, +z2}:
      keep.two(bs, Fl.Val.two(Fl.Val.tup{z0, z1, z2}), Fl.Val.tup{z0, z1, z2}, fs, n, a, g)
    case False{} Fl.Val.ctor{+z0, +z1}:
      keep.two(bs, Fl.Val.two(Fl.Val.ctor{z0, z1}), Fl.Val.ctor{z0, z1}, fs, n, a, g)
    case False{} Fl.Val.nat{+z0}:
      keep.two(bs, Fl.Val.two(Fl.Val.nat{z0}), Fl.Val.nat{z0}, fs, n, a, g)
    case False{} Fl.Val.u32{+z0}:
      keep.two(bs, Fl.Val.two(Fl.Val.u32{z0}), Fl.Val.u32{z0}, fs, n, a, g)
    case False{} Fl.Val.word{+z0, +z1}:
      keep.two(bs, Fl.Val.two(Fl.Val.word{z0, z1}), Fl.Val.word{z0, z1}, fs, n, a, g)
    case False{} Fl.Val.odd{+z0}:
      keep.two(bs, Fl.Val.two(Fl.Val.odd{z0}), Fl.Val.odd{z0}, fs, n, a, g)
    case False{} Fl.Val.fun{+z0, +z1}:
      keep.two(bs, Fl.Val.two(Fl.Val.fun{z0, z1}), Fl.Val.fun{z0, z1}, fs, n, a, g)
    case False{} Fl.Val.nil{}:
      keep.two(bs, Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs, n, a, g)
    case False{} Fl.Val.con{+z0, +z1}:
      keep.two(bs, Fl.Val.two(Fl.Val.con{z0, z1}), Fl.Val.con{z0, z1}, fs, n, a, g)

def keep.block(w: Fl.Way, vs: Fl.Val, +bs: P.Bls(), +f: Nt.Fn, +fs: P.Fs(), n: F.Next(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs})), no: {J.Call.gives(Ss.Call.block{f, w, vs, fs}) == False{} : Bool}) -> Keep(bs, T.Call.frames(Ss.Call.block{f, w, vs, fs}), Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs})):
  match w vs:
    case Fl.Way.run{} +v0:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.run{}, v0, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.exp{} +v0:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.exp{}, v0, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.fun{+d} +v0:
      keep.fun(bs, Fl.Block.find(bs, f), d, v0, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.con{+a, +b}:
      K.ft(Keep(bs, Con{Fl.Frame{f, b}, fs}, Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{a, b}, fs})), no)
    case Fl.Way.frame{} Fl.Val.lab{+z0}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.lab{z0}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.rfl{}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.rfl{}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.opq{}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.opq{}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.tup{+z0, +z1, +z2}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.tup{z0, z1, z2}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.ctor{+z0, +z1}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.ctor{z0, z1}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.nat{+z0}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nat{z0}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.u32{+z0}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.u32{z0}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.word{+z0, +z1}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.word{z0, z1}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.odd{+z0}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.odd{z0}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.fun{+z0, +z1}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.fun{z0, z1}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.exp{+z0, +z1}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.exp{z0, z1}, fs, fs, n, (Nil{}, {==}))
    case Fl.Way.frame{} Fl.Val.nil{}:
      keep.enter(bs, Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.nil{}, fs, fs, n, (Nil{}, {==}))

# FACT: a call that gives no value to a frame keeps its frames, or its step gives a value v to them: this is the jump Jump.values
def keep(c: Ss.Call, +bs: P.Bls(), n: F.Next(Ss.Call.step(bs, c)), no: {J.Call.gives(c) == False{} : Bool}, +ok: {Ss.Call.is_good(c) == True{} : Bool}) -> Keep(bs, T.Call.frames(c), Ss.Call.step(bs, c)):
  match c:
    case Ss.Call.done{+v}:
      K.ff(Keep(bs, Nil{}, Fl.Step.done{v}), n)
    case Ss.Call.block{+f, +w, +vs, +fs}:
      keep.block(w, vs, bs, f, fs, n, no)
    case Ss.Call.eval{+v, +fs}:
      keep.eval(Fl.Val.is_data(v), bs, v, fs, n, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), K.and.l(Bool.and(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{})), Re.Frames.are_good(fs), ok)), K.and.r(Bool.and(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{})), Re.Frames.are_good(fs), ok))
    case Ss.Call.apply{+t, +f, +p, +fs}:
      keep.apply(bs, t, f, p, fs, n, K.and.r(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{}), K.and.l(Bool.and(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{})), Re.Val.is_good(p, Re.Place.value{}), K.and.l(Bool.and(Bool.and(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{})), Re.Val.is_good(p, Re.Place.value{})), Re.Frames.are_good(fs), ok))), K.and.r(Bool.and(Bool.and(Fl.Val.is_term(f), Re.Val.is_good(f, Re.Place.value{})), Re.Val.is_good(p, Re.Place.value{})), Re.Frames.are_good(fs), ok))
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      keep.if(Sd.Name.is_eq(q, Co.Name.quan(True{})), t, bs, f, x, fs, fs, n, (Nil{}, {==}))

def past.keep(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +more: J.Entries(), h: Keep(bs, T.Call.frames(c), Ss.Call.step(bs, c))) ->
  Gc.Alt(J.Runs.past(bs, own, c, es, more), Hp.Ex(Fl.Val, v => Gc.And({Ss.Call.step(bs, c) == Fl.Step.ret(bs, v, T.Call.frames(c)) : Fl.Step}, {Ss.Call.is_good(Ss.Give.call(v, T.Call.frames(c))) == True{} : Bool}))):
  match h:
    case Inl{o}:
      Inl{Inl{E.over.len(S.Call.rest(bs, c), T.Call.frames(c), o)}}
    case Inr{w}:
      Inr{w}

# FACT: so its entries stay, or it is Jump.values
def frees(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), n: F.Next(Ss.Call.step(bs, c)), no: {J.Call.gives(c) == False{} : Bool}, ok: {Ss.Call.is_good(c) == True{} : Bool}) ->
  Gc.Alt(J.Runs.past(bs, own, c, es, Nil{}), Hp.Ex(Fl.Val, v => Gc.And({Ss.Call.step(bs, c) == Fl.Step.ret(bs, v, T.Call.frames(c)) : Fl.Step}, {Ss.Call.is_good(Ss.Give.call(v, T.Call.frames(c))) == True{} : Bool}))):
  past.keep(bs, own, c, es, Nil{}, keep(c, bs, n, no, ok))

# From the state
# --------------

# what the state says of the watched words
def At(+own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, cs: T.Cells, +s: T.Space) -> Data:
  match cs:
    case T.Cells{+m, +shown, _, _}:
      N.Watched.at(Watched(own, es, xs), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c)))

# FACT: for a call that does not enter the frame of the own work
def at(+own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: T.Cells, +s: T.Space, +no: {T.Call.is_own(own, c) == False{} : Bool}, h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, s)) -> At(own, c, w, es, xs, cs, s):
  match cs:
    case T.Cells{+m, +shown, +p, +q}:
      (_, (_, (_, (_, (_, (_, a)))))) = h
      %no : N.Watched.at(T.Watched.own(own, _, T.Watched.entries(es, T.Watched.noted(xs))), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c)))
      a

# The words of the machine
# ------------------------
#
# The lane compares the low halves only. Two words whose low halves differ are two words

def low.ptr(+n: Lr.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +w: Nt.Wd, +lo: U32, +hi: U32, +p: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +h: Lr.Is(n, w, lo, hi)) -> {lo == Lr.Lo(n, Cd.Wd.ref(Nt.Wd.ptr{t, d, a, o})) : U32}:
  Lr.whole.lo(n, Nt.Wd.ptr{t, d, a, o}, lo, hi, (%p : Lr.Is(n, _, lo, hi); h))

def same.word(+l: U32) -> {U32.is_eq(l, l) == True{} : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(l, l), EQ{}, O.u32.refl(l))

# FACT: w points to a cell, as the word of frames does
def low.apart(+n: Lr.Nums, +t: Nt.Cell, +d: Bool, +x: Nat, +o: Bool, +u: Nt.Wd, +w: Nt.Wd, +lo: U32, +hi: U32, +l: U32, +h: U32, +p: {w == Nt.Wd.ptr{t, d, x, o} : Nt.Wd}, +a: Lr.Is(n, u, lo, hi), +b: Lr.Is(n, w, l, h), +no: {U32.is_eq(l, lo) == False{} : Bool}, +q: {u == w : Nt.Wd}) -> Empty:
  +z = Lr.Lo(n, Cd.Wd.ref(Nt.Wd.ptr{t, d, x, o}))
  +e = {Equal.trans(U32, l, z, lo, low.ptr(n, t, d, x, o, w, l, h, p, b), Equal.sym(U32, lo, z, low.ptr(n, t, d, x, o, w, lo, hi, p, (%q : Lr.Is(n, _, lo, hi); a)))) : {l == lo : U32}}
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(l, lo), False{}, (%e : {True{} == U32.is_eq(l, _) : Bool}; Equal.sym(Bool, U32.is_eq(l, l), True{}, same.word(l))), no))

# What Back does
# --------------
#
# Back compares KL, the low half of the word of the frame that gets the value, with Watch, the low half of the last watched word.

def is.raw(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{_}:
      True{}
    case _:
      False{}

def not.raw(+t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, -G: Type, e: {Nt.Wd.raw{Nil{}} == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> G:
  K.ft(G, Equal.cong(Nt.Wd, Bool, z => is.raw(z), Nt.Wd.raw{Nil{}}, Nt.Wd.ptr{t, d, a, o}, e))

# the word k of the memory is a pointer: then the buffer has it
def has(ws: Words(), k: Nat, +i: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, h: Lw.Words(ws, n, ms, v, 1, i), +e: {Nt.Mem.get(ws, k) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Lw.Has(n, ms, Nt.Wd.ptr{t, d, a, o}, v, 1, Nat.add(k, i)):
  match ws k:
    case Nil{} 0n:
      not.raw(t, d, a, o, Lw.Has(n, ms, Nt.Wd.ptr{t, d, a, o}, v, 1, i), e)
    case Nil{} 1n+(+p):
      not.raw(t, d, a, o, Lw.Has(n, ms, Nt.Wd.ptr{t, d, a, o}, v, 1, 1n+Nat.add(p, i)), e)
    case Con{+x, +rest} 0n:
      (b, _) = h
      %e : Lw.Has(n, ms, _, v, 1, i)
      b
    case Con{+x, +rest} 1n+(+p):
      (_, r) = h
      %K.add.succ(p, i) : Lw.Has(n, ms, Nt.Wd.ptr{t, d, a, o}, v, 1, _)
      has(rest, p, 1n+i, t, d, a, o, n, ms, v, r, e)

def read.one(+x: Maybe<&2, U32>, +a: U32, +b: U32, +p: {x == Some{a} : Maybe<&2, U32>}, +q: {x == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, x, Some{b}, Equal.sym(Maybe<&2, U32>, x, Some{a}, p), q))

def word.no(+k: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +l: U32, +h: U32, +x: U32, +b: Lr.Is(n, Nt.Wd.ptr{t, d, a, o}, l, h),
  +r: {Me.Read(v, 1, Ls.At(Nat.add(k, 0n))) == Some{x} : Maybe<&2, U32>}, +no: {U32.is_eq(l, x) == False{} : Bool}, c: Lw.Has(n, ms, Nt.Wd.ptr{t, d, a, o}, v, 1, Nat.add(k, 0n))) -> Empty:
  (+lo, (+hi, (+i, (+g, _)))) = c
  low.apart(n, t, d, a, o, Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, a, o}, lo, hi, l, h, {==}, i, b, (%read.one(Me.Read(v, 1, Ls.At(Nat.add(k, 0n))), x, lo, r, g) : {U32.is_eq(l, _) == False{} : Bool}; no), {==})

# the word k is not w, when its low half in the buffer is not l
def word.not(+m: Words(), +k: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +l: U32, +h: U32, +x: U32, ws: Lw.Words(m, n, ms, v, 1, 0n), +b: Lr.Is(n, Nt.Wd.ptr{t, d, a, o}, l, h),
  +r: {Me.Read(v, 1, Ls.At(Nat.add(k, 0n))) == Some{x} : Maybe<&2, U32>}, +no: {U32.is_eq(l, x) == False{} : Bool}, +q: {Nt.Mem.get(m, k) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Empty:
  word.no(k, t, d, a, o, n, ms, v, l, h, x, b, r, no, has(m, k, 0n, t, d, a, o, n, ms, v, ws, q))

# the last one of 1+p words from a on is the word a + p
def apart.last(xs: Lists(), p: Nat, +x: P.Fs(), +m: Words(), +a: Nat, +w: Nt.Wd, +e: {List.length(&2, P.Fs(), xs) == p : Nat}, no: {Nt.Mem.get(m, Nat.add(p, a)) == w : Nt.Wd} -> Empty) -> Apart(Con{x, xs}, m, a, w):
  match xs p:
    case Nil{} 0n:
      no
    case Nil{} 1n+(+q):
      K.zero.succ(Apart([x], m, a, w), q, e)
    case Con{+z, +rest} 0n:
      K.zero.succ(Apart(Con{x, Con{z, rest}}, m, a, w), List.length(&2, P.Fs(), rest), Equal.sym(Nat, 1n+List.length(&2, P.Fs(), rest), 0n, e))
    case Con{+z, +rest} 1n+(+q):
      apart.last(rest, q, z, m, 1n+a, w, K.succ.inj(List.length(&2, P.Fs(), rest), q, e), k => no((%K.add.succ(q, a) : {Nt.Mem.get(m, _) == w : Nt.Wd}; k)))

def len.noted(xs: List<&2, T.Noted>) -> {List.length(&2, P.Fs(), T.Watched.noted(xs)) == List.length(&2, T.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{T.Noted{+f, +fs}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, P.Fs(), T.Watched.noted(rest)), List.length(&2, T.Noted, rest), len.noted(rest))

def len.entries(es: J.Entries(), +ws: Lists()) -> {List.length(&2, P.Fs(), T.Watched.entries(es, ws)) == Nat.add(List.length(&2, T.Entry, es), List.length(&2, P.Fs(), ws)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, P.Fs(), T.Watched.entries(rest, ws)), Nat.add(List.length(&2, T.Entry, rest), List.length(&2, P.Fs(), ws)), len.entries(rest, ws))

# the lane watches as many frames as it counts
def len.all(own: Maybe<&2, T.Own>, +es: J.Entries(), +xs: List<&2, T.Noted>) -> {List.length(&2, P.Fs(), Watched(own, es, xs)) == Ju.Count(own, es, xs) : Nat}:
  match own:
    case None{}:
      %len.noted(xs) : {List.length(&2, P.Fs(), T.Watched.entries(es, T.Watched.noted(xs))) == Nat.add(List.length(&2, T.Entry, es), _) : Nat}
      len.entries(es, T.Watched.noted(xs))
    case Some{T.Own{+i, T.Offer{+f, +b}, +fs}}:
      %len.noted(xs) : {1n+List.length(&2, P.Fs(), T.Watched.entries(es, T.Watched.noted(xs))) == 1n+Nat.add(List.length(&2, T.Entry, es), _) : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, P.Fs(), T.Watched.entries(es, T.Watched.noted(xs))), Nat.add(List.length(&2, T.Entry, es), List.length(&2, P.Fs(), T.Watched.noted(xs))), len.entries(es, T.Watched.noted(xs)))

# where the last watched word is
def place(+p: Nat, s: T.Space) -> {Nat.add(Nat.add(p, T.Space.watch(s, 0n)), 0n) == T.Space.watch(s, p) : Nat}:
  match s:
    case T.Space{+a, +b, +base, +old, +r, +y}:
      +q = Nat.sub(base, 959n)
      Equal.trans(Nat, Nat.add(Nat.add(p, Nat.add(q, 0n)), 0n), Nat.add(p, Nat.add(q, 0n)), Nat.add(q, p), K.add.zero(Nat.add(p, Nat.add(q, 0n))),
        Equal.trans(Nat, Nat.add(p, Nat.add(q, 0n)), Nat.add(p, q), Nat.add(q, p), Equal.cong(Nat, Nat, z => Nat.add(p, z), Nat.add(q, 0n), q, K.add.zero(q)), K.add.comm(p, q)))

# the lane says which word it watches last, and this one is not the word that the value goes to
def last.apart(ws: Lists(), c: Nat, +k: Nat, +m: Words(), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: T.Space, +l: U32, +h: U32, +x: U32, +e: {List.length(&2, P.Fs(), ws) == c : Nat},
  la: Ju.Last(c, k, vs, v, two, s), hw: T.Vars.has(vs, G.Watch(), x), +mw: Lw.Words(m, n, ms, v, 1, 0n), +b: Lr.Is(n, Nt.Wd.ptr{t, d, a, o}, l, h), +no: {U32.is_eq(l, x) == False{} : Bool}) -> Apart(ws, m, T.Space.watch(s, 0n), Nt.Wd.ptr{t, d, a, o}):
  match ws c:
    case Nil{} +c0:
      Unit{}
    case Con{+y, +rest} 0n:
      K.zero.succ(Apart(Con{y, rest}, m, T.Space.watch(s, 0n), Nt.Wd.ptr{t, d, a, o}), List.length(&2, P.Fs(), rest), Equal.sym(Nat, 1n+List.length(&2, P.Fs(), rest), 0n, e))
    case Con{+y, +rest} 1n+(+p):
      (+u, (+r, (+g, _))) = la
      +ux = {read.one(Me.At(U32, vs, G.Watch(), 0), u, x, g, hw) : {u == x : U32}}
      +rd = {(%Equal.sym(Nat, Nat.add(Nat.add(p, T.Space.watch(s, 0n)), 0n), T.Space.watch(s, p), place(p, s)) : {Me.Read(v, 1, Ls.At(_)) == Some{x} : Maybe<&2, U32>}; %ux : {Me.Read(v, 1, Ls.At(T.Space.watch(s, p))) == Some{_} : Maybe<&2, U32>}; r) :
        {Me.Read(v, 1, Ls.At(Nat.add(Nat.add(p, T.Space.watch(s, 0n)), 0n))) == Some{x} : Maybe<&2, U32>}}
      apart.last(rest, p, y, m, T.Space.watch(s, 0n), Nt.Wd.ptr{t, d, a, o}, K.succ.inj(List.length(&2, P.Fs(), rest), p, e), q => word.not(m, Nat.add(p, T.Space.watch(s, 0n)), t, d, a, o, n, ms, v, l, h, x, mw, b, rd, no, q))

# FACT: Back finds another frame than the last one that the lane watches (Back.past of lanes_jumps.bend), so it changes nothing, and each entry stays.
# x: Watch; l, h: the halves of the word of the frames of c, which is a pointer
def back.stays(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +xs: List<&2, T.Noted>, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, cs: T.Cells, +s: T.Space,
  +l: U32, +h: U32, +x: U32, up: Up(xs, J.Entries.deep(es, T.Own.depth(own))), g: At(own, c, Nt.Wd.ptr{t, d, a, o}, es, xs, cs, s), la: Ju.Last(Ju.Count(own, es, xs), k, vs, v, two, s), hw: T.Vars.has(vs, G.Watch(), x), mw: Lw.Words(T.Cells.mem(cs), n, ms, v, 1, 0n),
  b: Lr.Is(n, Nt.Wd.ptr{t, d, a, o}, l, h), no: {U32.is_eq(l, x) == False{} : Bool}) -> J.Runs.past(bs, own, c, es, Nil{}):
  match cs:
    case T.Cells{+m, +shown, +notes, +ss}:
      stays(bs, own, c, es, xs, m, T.Space.lay(s), shown, T.Space.watch(s, 0n), Nt.Wd.ptr{t, d, a, o}, up, g,
        last.apart(Watched(own, es, xs), Ju.Count(own, es, xs), k, m, t, d, a, o, n, ms, vs, v, two, s, l, h, x, len.all(own, es, xs), la, hw, mw, b, no))

# After Pop the lane has the entries as, and more went away
def Left(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +as: J.Entries()) -> Data:
  Hp.Ex(J.Entries(), more => Gc.And({es == List.append(&2, T.Entry, as, more) : J.Entries()}, J.Runs.past(bs, own, c, as, more)))

def app.nil(es: J.Entries()) -> {es == List.append(&2, T.Entry, es, Nil{}) : J.Entries()}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(J.Entries(), J.Entries(), z => Con{e, z}, rest, List.append(&2, T.Entry, rest, Nil{}), app.nil(rest))

def is.none(xs: List<&2, T.Noted>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def snoc.some(ys: List<&2, T.Noted>, +z: T.Noted) -> {False{} == is.none(List.append(&2, T.Noted, ys, [z])) : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def left.noted(xs: List<&2, T.Noted>, +ys: List<&2, T.Noted>, +z: T.Noted, +bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: J.Entries(), +m: Words(), +y: T.Lay, +shown: List<&2, Gc.Spot>, +a: Nat, +w: Nt.Wd, +e: {xs == List.append(&2, T.Noted, ys, [z]) : List<&2, T.Noted>},
  up: Up(xs, J.Entries.deep(es, T.Own.depth(own))), h: N.Watched.at(Watched(own, es, xs), m, y, shown, a, w, J.Len(T.Call.frames(c)))) -> J.Runs.past(bs, own, c, es, Nil{}):
  match xs:
    case Nil{}:
      K.ff(J.Runs.past(bs, own, c, es, Nil{}), Equal.trans(Bool, False{}, is.none(List.append(&2, T.Noted, ys, [z])), True{}, snoc.some(ys, z), Equal.sym(Bool, True{}, is.none(List.append(&2, T.Noted, ys, [z])), Equal.cong(List<&2, T.Noted>, Bool, q => is.none(q), Nil{}, List.append(&2, T.Noted, ys, [z]), e))))
    case Con{+x, +rest}:
      forgets(bs, own, c, es, x, rest, m, y, shown, a, w, up, h)

# FACT: Back finds the last frame that the lane watches, and the lane forgets it (Pops of lanes_jumps.bend, for Back.pops)
def back.pops(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, +as: J.Entries(), +ys: List<&2, T.Noted>, cs: T.Cells, +s: T.Space, +nest: F.Nest(es, T.Own.depth(own), T.Call.frames(c)), +up: Up(xs, J.Entries.deep(es, T.Own.depth(own))), +g: At(own, c, w, es, xs, cs, s),
  p: Ju.Popped(es, xs, as, ys)) -> Left(bs, own, c, es, as):
  match cs p:
    case T.Cells{+m, +shown, +notes, +ss} Inl{Tuple{+e, Tuple{+z, +q}}}:
      %Equal.sym(J.Entries(), as, es, e) : Left(bs, own, c, es, _)
      (Nil{}, (app.nil(es), left.noted(xs, ys, z, bs, own, c, es, m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, q, up, g)))
    case T.Cells{+m, +shown, +notes, +ss} Inr{Tuple{Tuple{+q, _}, Tuple{+e, +r}}}:
      ([e], (r, pops(bs, own, c, as, e, m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, (%r : F.Nest(_, T.Own.depth(own), T.Call.frames(c)); nest),
        (%r : N.Watched.at(Watched(own, _, Nil{}), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c))); %q : N.Watched.at(Watched(own, es, _), m, T.Space.lay(s), shown, T.Space.watch(s, 0n), w, J.Len(T.Call.frames(c))); g))))

# The jump of the task, in one
# ----------------------------

# What the code did at the end of the call c with the word w of its frames. as, ys: the entries and the notes that the lane has then.
#   c gives no value to a frame, so there was no Back; or Back found another frame than the last watched one; or the lane forgot this one
def Did(+own: Maybe<&2, T.Own>, +c: Ss.Call, +w: Nt.Wd, +es: J.Entries(), +xs: List<&2, T.Noted>, +as: J.Entries(), +ys: List<&2, T.Noted>, +n: Lr.Nums, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: T.Space) -> Data:
  Gc.Alt(Gc.And({as == es : J.Entries()}, {J.Call.gives(c) == False{} : Bool}), Gc.Alt(Gc.And({as == es : J.Entries()}, Hp.Ex(Nat, k => Hp.Ex(U32, l => Hp.Ex(U32, h => Hp.Ex(U32, x =>
    Gc.And(Ju.Last(Ju.Count(own, es, xs), k, vs, v, two, s), Gc.And(T.Vars.has(vs, G.Watch(), x), Gc.And(Lr.Is(n, w, l, h), {U32.is_eq(l, x) == False{} : Bool})))))))), Ju.Popped(es, xs, as, ys)))

# the jump k of the task: it goes on to d with the entries as, or c gives a value to its frames
def Which(+k: J.Jump, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +as: J.Entries()) -> Data:
  Gc.Alt(Hp.Ex(J.Entries(), more => {k == J.Jump.runs{own, l, c, d, i, u, as, more} : J.Jump}), Hp.Ex(Fl.Val, v => {k == J.Jump.values{own, l, c, v, es} : J.Jump}))

# J.Jump.asks for these two jumps: it says nothing of the other tasks
def Asks(k: J.Jump, +bs: T.Blocks()) -> Data:
  J.Jump.asks(k, bs, Nil{}, Nil{})

def Made(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +as: J.Entries()) -> Data:
  Hp.Ex(J.Jump, k => Gc.And({J.Jump.task(k) == T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es} : T.Task}, Gc.And(Which(k, own, l, c, d, i, u, es, as), Asks(k, bs))))

def made.runs(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +as: J.Entries(), +more: J.Entries(), +e: {es == List.append(&2, T.Entry, as, more) : J.Entries()},
  +far: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +gd: {Ss.Call.is_good(d) == True{} : Bool}, +p: J.Runs.past(bs, own, c, as, more)) -> Made(bs, own, l, c, d, i, u, es, as):
  (J.Jump.runs{own, l, c, d, i, u, as, more}, (Equal.cong(J.Entries(), T.Task, z => T.Task{own, T.Hand.runs{l}, T.Point.call{c}, z}, List.append(&2, T.Entry, as, more), es, Equal.sym(J.Entries(), es, List.append(&2, T.Entry, as, more), e)),
    (Inl{(more, {==})}, (far, (gd, p)))))

def made.left(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +as: J.Entries(), +far: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +gd: {Ss.Call.is_good(d) == True{} : Bool}, h: Left(bs, own, c, es, as)) -> Made(bs, own, l, c, d, i, u, es, as):
  (+more, (+e, +p)) = h
  made.runs(bs, own, l, c, d, i, u, es, as, more, e, far, gd, p)

def made.frees(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +far: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +gd: {Ss.Call.is_good(d) == True{} : Bool}, +no: {J.Call.gives(c) == False{} : Bool},
  h: Gc.Alt(J.Runs.past(bs, own, c, es, Nil{}), Hp.Ex(Fl.Val, v => Gc.And({Ss.Call.step(bs, c) == Fl.Step.ret(bs, v, T.Call.frames(c)) : Fl.Step}, {Ss.Call.is_good(Ss.Give.call(v, T.Call.frames(c))) == True{} : Bool})))) -> Made(bs, own, l, c, d, i, u, es, es):
  match h:
    case Inl{+p}:
      made.runs(bs, own, l, c, d, i, u, es, es, Nil{}, app.nil(es), far, gd, p)
    case Inr{Tuple{+v, Tuple{+e, +g}}}:
      (J.Jump.values{own, l, c, v, es}, ({==}, (Inr{(v, {==})}, (e, (no, g)))))

def made.at(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +xs: List<&2, T.Noted>, +as: J.Entries(), +ys: List<&2, T.Noted>, +t: Nt.Cell, +dd: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers,
  +two: Nat, +cs: T.Cells, +s: T.Space, +nest: F.Nest(es, T.Own.depth(own), T.Call.frames(c)), +up: Up(xs, J.Entries.deep(es, T.Own.depth(own))), +g: At(own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, cs, s), +mw: Lw.Words(T.Cells.mem(cs), n, ms, v, 1, 0n), +ok: {Ss.Call.is_good(c) == True{} : Bool},
  +far: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +gd: {Ss.Call.is_good(d) == True{} : Bool}, h: Did(own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, as, ys, n, vs, v, two, s)) -> Made(bs, own, l, c, d, i, u, es, as):
  match h:
    case Inl{Tuple{+e, +no}}:
      %Equal.sym(J.Entries(), as, es, e) : Made(bs, own, l, c, d, i, u, es, _)
      made.frees(bs, own, l, c, d, i, u, es, far, gd, no, frees(bs, own, c, es, F.far.next(bs, i, u, Ss.Call.step(bs, c), d, far), no, ok))
    case Inr{Inl{Tuple{+e, Tuple{+k, Tuple{+lo, Tuple{+hi, Tuple{+x, Tuple{+la, Tuple{+hw, Tuple{+b, +no}}}}}}}}}}:
      %Equal.sym(J.Entries(), as, es, e) : Made(bs, own, l, c, d, i, u, es, _)
      made.runs(bs, own, l, c, d, i, u, es, es, Nil{}, app.nil(es), far, gd, back.stays(bs, own, c, es, xs, t, dd, a, o, k, n, ms, vs, v, two, cs, s, lo, hi, x, up, g, la, hw, mw, b, no))
    case Inr{Inr{+p}}:
      made.left(bs, own, l, c, d, i, u, es, as, far, gd, back.pops(bs, own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, as, ys, cs, s, nest, up, g, p))

# FACT: from the words of the state at the call c and from what the code did, the jump of this task with all that J.Jump.asks wants, Runs.past with it. nest: the frames of the entries
# (F.nested gives it from Entries.fine). c does not enter the frame of the own work: that is Jump.enters
def jump(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +xs: List<&2, T.Noted>, +as: J.Entries(), +ys: List<&2, T.Noted>, +hs: N.Halfs(), +t: Nt.Cell, +dd: Bool, +a: Nat, +o: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>,
  +v0: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +cs: T.Cells, +s: T.Space, words: N.Task.words(own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, hs, v0, two, cs, s), +hole: {T.Call.is_own(own, c) == False{} : Bool}, +nest: F.Nest(es, T.Own.depth(own), T.Call.frames(c)), +up: Up(xs, J.Entries.deep(es, T.Own.depth(own))),
  +mw: Lw.Words(T.Cells.mem(cs), n, ms, v, 1, 0n), +ok: {Ss.Call.is_good(c) == True{} : Bool}, +far: Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), +gd: {Ss.Call.is_good(d) == True{} : Bool}, h: Did(own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, as, ys, n, vs, v, two, s)) -> Made(bs, own, l, c, d, i, u, es, as):
  made.at(bs, own, l, c, d, i, u, es, xs, as, ys, t, dd, a, o, n, ms, vs, v, two, cs, s, nest, up, at(own, c, Nt.Wd.ptr{t, dd, a, o}, es, xs, hs, v0, two, cs, s, hole, words), mw, ok, far, gd, h)

# the other tasks and values do not count
def asks.all(+k: J.Jump, +bs: T.Blocks(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +i: Nat, +u: Fl.State, +es: J.Entries(), +as: J.Entries(), +ts: A.Tasks(), +ss: J.Saids(), w: Which(k, own, l, c, d, i, u, es, as), h: Asks(k, bs)) -> J.Jump.asks(k, bs, ts, ss):
  match w:
    case Inl{Tuple{+more, +e}}:
      %Equal.sym(J.Jump, k, J.Jump.runs{own, l, c, d, i, u, as, more}, e) : J.Jump.asks(_, bs, ts, ss)
      (%e : Asks(_, bs); h)
    case Inr{Tuple{+v, +e}}:
      %Equal.sym(J.Jump, k, J.Jump.values{own, l, c, v, es}, e) : J.Jump.asks(_, bs, ts, ss)
      (%e : Asks(_, bs); h)

# Why Up is there
# ---------------
#
# The call gives a value to the frame F, which is on G. An entry is at F, and the lane noted G after it. Both are frames of the call, so Entries.fine and Noted.fine hold. The last watched
# frame is not the one of the call, so the lane forgets nothing, and the entry stays: but its frame goes away now.

def Low.f() -> Fl.Frame:
  Fl.Frame{Nt.Fn.rt{0n}, Fl.Val.nil{}}

def Low.call() -> Ss.Call:
  Ss.Call.block{Nt.Fn.rt{0n}, Fl.Way.frame{}, Fl.Val.con{Fl.Val.nil{}, Fl.Val.nil{}}, [Low.f()]}

def Low.blocks() -> T.Blocks():
  [Fl.Block{Nt.Fn.rt{0n}, Fl.Way.frame{}, 1n, Fl.Code.stuck{}}]

def Low.entry() -> T.Entry:
  T.Entry.closed{Low.f(), [Low.f()]}

def low.noted() -> N.Noted.fine([T.Noted{Low.f(), Nil{}}], Low.call()):
  (([Low.f()], {==}), Unit{})

def low.nest() -> F.Nest([Low.entry()], 0n, T.Call.frames(Low.call())):
  ({==}, ((Nil{}, {==}), Unit{}))

def low.up(up: Up([T.Noted{Low.f(), Nil{}}], J.Entries.deep([Low.entry()], 0n))) -> Empty:
  (a, _) = up
  K.ff(Empty, a)

def low.past(h: J.Runs.past(Low.blocks(), None{}, Low.call(), [Low.entry()], Nil{})) -> Empty:
  match h:
    case Inl{a}:
      K.ff(Empty, a)
    case Inr{Inl{a}}:
      K.ff(Empty, a)
    case Inr{Inr{a}}:
      a
