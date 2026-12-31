# roles: the notes of a helper's message are right
# ================================================
#
# The message has one note for each call that is done. FACT walk: the notes are right one after the other, and after them the talk is the one without these calls.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./talk_held.bend as Th
import ./role_fine.bend as Rf
import ./never.bend as Nv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./work_chain.bend as Ch
import ./work_real.bend as Re
import ./work_lists.bend as Li
import ./work_pull.bend as Pu
import ./work_one.bend as On
import ./work_report.bend as Rp
import ./work_gives.bend as Gi
import ./queue_facts.bend as Qf
import ./queue_calls.bend as Qa
import ./queue_ends.bend as Qe

# Which calls are left
# --------------------

# the order of the tickets does not matter
def miss.move(ds: Rp.Calls(), +k: U32, +ts: Qa.Us(), +x: U32, +ne: {U32.is_eq(k, x) == False{} : Bool}, h: Qa.Miss(Th.Calls.names(ds, ts), x)) -> Qa.Miss(Th.Calls.names(ds, Con{k, ts}), x):
  match ds h:
    case Nil{} h1:
      %Equal.sym(Bool, U32.is_eq(k, x), False{}, ne) : {Bool.not(_) && Th.Names.miss(ts, x) == True{} : Bool}
      h1
    case Con{Th.Call{+t, _}, +rest} +h1:
      +n = {Bool.not(U32.is_eq(t, x)) : Bool}
      +m = {Th.Names.miss(Th.Calls.names(rest, ts), x) : Bool}
      K.and.i(n, Th.Names.miss(Th.Calls.names(rest, Con{k, ts}), x), K.and.l(n, m, h1), miss.move(rest, k, ts, x, ne, K.and.r(n, m, h1)))

def differ.move(ds: Rp.Calls(), +k: U32, +ts: Qa.Us(), +h: Qa.Miss(Th.Calls.names(ds, ts), k), g: Qa.Differ(Th.Calls.names(ds, ts))) -> Qa.Differ(Th.Calls.names(ds, Con{k, ts})):
  match ds h g:
    case Nil{} +h1 g1: K.and.i(Th.Names.miss(ts, k), Th.Names.differ(ts), h1, g1)
    case Con{Th.Call{+t, _}, +rest} +h1 +g1:
      +ns = {Th.Calls.names(rest, ts) : Qa.Us()}
      +n = {Bool.not(U32.is_eq(t, k)) : Bool}
      K.and.i(Th.Names.miss(Th.Calls.names(rest, Con{k, ts}), t), Th.Names.differ(Th.Calls.names(rest, Con{k, ts})),
        miss.move(rest, k, ts, t, Np.eq.sym(t, k, False{}, K.not.t(U32.is_eq(t, k), K.and.l(n, Th.Names.miss(ns, k), h1))), K.and.l(Th.Names.miss(ns, t), Th.Names.differ(ns), g1)),
        differ.move(rest, k, ts, K.and.r(n, Th.Names.miss(ns, k), h1), K.and.r(Th.Names.miss(ns, t), Th.Names.differ(ns), g1)))

def differ.back(ds: Rp.Calls(), +es: Rp.Calls(), +ts: Qa.Us(), h: Qa.Differ(Th.Calls.names(ds, Th.Calls.names(es, ts)))) -> Qa.Differ(Th.Calls.names(List.reverse.go(&2, Th.Call, ds, es), ts)):
  match ds h:
    case Nil{} h1: h1
    case Con{Th.Call{+t, +o}, +rest} +h1:
      +ns = {Th.Calls.names(rest, Th.Calls.names(es, ts)) : Qa.Us()}
      differ.back(rest, Con{Th.Call{t, o}, es}, ts, differ.move(rest, t, Th.Calls.names(es, ts), K.and.l(Th.Names.miss(ns, t), Th.Names.differ(ns), h1), K.and.r(Th.Names.miss(ns, t), Th.Names.differ(ns), h1)))

def seen.back(ds: Rp.Calls(), +es: Rp.Calls(), +work: Li.Tab(), h: Th.Calls.seen(ds, work), g: Th.Calls.seen(es, work)) -> Th.Calls.seen(List.reverse.go(&2, Th.Call, ds, es), work):
  match ds h:
    case Nil{} _: g
    case Con{Th.Call{+t, +o}, +rest} Tuple{a, b}: seen.back(rest, Con{Th.Call{t, o}, es}, work, b, (a, g))

# without the call k the others stay
def seen.del(ds: Rp.Calls(), +k: U32, +ts: Qa.Us(), +work: Li.Tab(), h: Qa.Miss(Th.Calls.names(ds, ts), k), g: Th.Calls.seen(ds, work)) -> Th.Calls.seen(ds, Li.Del(work, k)):
  match ds h g:
    case Nil{} _ _: Unit{}
    case Con{Th.Call{+t, +o}, +rest} +h1 Tuple{+a, b}:
      +n = {Bool.not(U32.is_eq(t, k)) : Bool}
      +m = {Th.Names.miss(Th.Calls.names(rest, ts), k) : Bool}
      (Equal.trans(Maybe<&2, Pa.Offer>, Li.Get(Li.Del(work, k), t), Li.Get(work, t), Some{o}, Qf.work.other(None{}, work, k, t, Np.eq.sym(t, k, False{}, K.not.t(U32.is_eq(t, k), K.and.l(n, m, h1)))), a), seen.del(rest, k, ts, work, K.and.r(n, m, h1), b))

# The laws, many times
# --------------------

# n copies of the laws for one list, each for a step with q rounds
def Copies(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, n: Nat, +q: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Gi.Laws(~memory, ~limits, ~steps, ~enter, q) & Copies(~memory, ~limits, ~steps, ~enter, m, q)

def copies.con(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, -n: Nat, -m: Nat, -q: Nat, a: Gi.Laws(~memory, ~limits, ~steps, ~enter, q), h: Copies(~memory, ~limits, ~steps, ~enter, n, q) & Copies(~memory, ~limits, ~steps, ~enter, m, q)) -> Copies(~memory, ~limits, ~steps, ~enter, 1n+n, q) & Copies(~memory, ~limits, ~steps, ~enter, m, q):
  (b, c) = h
  ((a, b), c)

def copies.split(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, n: Nat, +m: Nat, +q: Nat, h: Copies(~memory, ~limits, ~steps, ~enter, Nat.add(n, m), q)) -> Copies(~memory, ~limits, ~steps, ~enter, n, q) & Copies(~memory, ~limits, ~steps, ~enter, m, q):
  match n h:
    case 0n h1: (Unit{}, h1)
    case 1n+p Tuple{a, h1}:
      copies.con(~memory, ~limits, ~steps, ~enter, p, m, q, a, copies.split(~memory, ~limits, ~steps, ~enter, p, m, q, h1))

# One note
# --------

# all notes of ns are notes of all
def Subs(ns: List<&2, Ro.Note>, +all: List<&2, Ro.Note>) -> Data:
  match ns:
    case Nil{}: Unit
    case Con{+n, rest}: Gc.And(Gi.In(n, all), Subs(rest, all))

def subs.con(ns: List<&2, Ro.Note>, +all: List<&2, Ro.Note>, +n: Ro.Note, h: Subs(ns, all)) -> Subs(ns, Con{n, all}):
  match ns h:
    case Nil{} _: Unit{}
    case Con{+m, +rest} Tuple{a, b}: (Inr{a}, subs.con(rest, all, n, b))

def subs.all(ns: List<&2, Ro.Note>) -> Subs(ns, ns):
  match ns:
    case Nil{}: Unit{}
    case Con{+n, +rest}: (Inl{{==}}, subs.con(rest, rest, n, subs.all(rest)))

def After(+run: Ro.Run, +more: List<&2, Ro.Note>, next: Ro.Talk -> Type) -> Ro.Talk -> Type:
  w => Ro.Notes.are_right(more, run, False{}, w, next)

# what the message is
def Message(~memory: Rt.Layout, ~limits: Cfg.Limits, +c: Gi.Step, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State) -> Data:
  Gc.And(Gi.Fine(~memory, ~limits, c), Gi.Told(~memory, c, es, ns, s, z))

def message.gives(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, m: Message(~memory, ~limits, c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Gi.Ready(c, ns, s, j, at, o, w)) -> Ro.Offer.gives(Gi.Step.run(c), o, w):
  match m:
    case Tuple{+h, +told}: Gi.gives(~memory, ~limits, ~steps, ~enter, c, laws, h, es, ns, s, z, told, j, at, o, w, rd)

def is.some(+m: Maybe<&2, Pa.Offer>, +o: Pa.Offer, e: {m == Some{o} : Maybe<&2, Pa.Offer>}) -> {Maybe.is_some(&2, Pa.Offer, m) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Pa.Offer>, m, Some{o}, e) : {Maybe.is_some(&2, Pa.Offer, _) == True{} : Bool}
  {==}

def ready.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +m: Message(~memory, ~limits, c, es, all, s, z), +k: U32, +at: U32, +o: Pa.Offer, +x: Fl.Val, +more: List<&2, Ro.Note>, -next: Ro.Talk -> Type, v: Ro.Talk,
  +e: {Ro.Talk.sent(v) == s : Ro.Sent}, +i: Gi.In(Ro.Note.ready{k, at}, all), +gu: {Li.Get(Sa.Talk.work(Gi.Step.u(c)), k) == Some{o} : Maybe<&2, Pa.Offer>}, +gv: {Li.Get(Sa.Talk.work(v), k) == Some{o} : Maybe<&2, Pa.Offer>}, +w: Fl.Val, +it: Gi.Item(s, at, w), +tm: Ss.T(Fl.Val.is_term(w)), go: After(Gi.Step.run(c), more, next)(Sp.Talk.ended(v, k))) -> Ro.Note.is_right(Ro.Note.ready{k, at}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)):
  match v e gv go:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +e1 +gv1 go1:
      (o, (w, (gv1, ((%Equal.sym(Ro.Sent, Ro.Sent{sent, lent}, s, e1) : Gi.Item(_, at, w); it), (message.gives(~memory, ~limits, ~steps, ~enter, c, laws, es, all, s, z, m, k, at, o, w, (i, (gu, (it, tm)))), go1)))))

def none.right(+run: Ro.Run, +k: U32, +o: Pa.Offer, +more: List<&2, Ro.Note>, -next: Ro.Talk -> Type, v: Ro.Talk, +gv: {Li.Get(Sa.Talk.work(v), k) == Some{o} : Maybe<&2, Pa.Offer>}, go: After(run, more, next)(Sp.Talk.ended(v, k))) -> Ro.Note.is_right(Ro.Note.none{k}, run, False{}, v, After(run, more, next)):
  match v gv go:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +gv1 go1: (is.some(Li.Get(work, k), o, gv1), go1)

def note.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, n: Ro.Note, x: Maybe<&2, Fl.Val>, s: Ro.Sent, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +all: List<&2, Ro.Note>, +z: Nt.State, +m: Message(~memory, ~limits, c, es, all, s, z), +k: U32, +o: Pa.Offer, +more: List<&2, Ro.Note>, -next: Ro.Talk -> Type, +v: Ro.Talk,
  +e: {Ro.Talk.sent(v) == s : Ro.Sent}, +i: Gi.In(n, all), +gu: {Li.Get(Sa.Talk.work(Gi.Step.u(c)), k) == Some{o} : Maybe<&2, Pa.Offer>}, +gv: {Li.Get(Sa.Talk.work(v), k) == Some{o} : Maybe<&2, Pa.Offer>}, h: Sp.Note.tells(n, k, x, s), go: After(Gi.Step.run(c), more, next)(Sp.Talk.ended(v, k))) -> Ro.Note.is_right(n, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)):
  match n x s m e i h:
    case Ro.Note.ready{+j, +at} Some{+u} Ro.Sent{+sent, +lent} +m1 +e1 +i1 Tuple{+q, Tuple{+w, Tuple{+it, Tuple{+tm, _}}}}:
      %Equal.sym(U32, j, k, q) : Ro.Note.is_right(Ro.Note.ready{_, at}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next))
      ready.right(~memory, ~limits, ~steps, ~enter, c, laws, es, all, Ro.Sent{sent, lent}, z, m1, k, at, o, u, more, next, v, e1, (%q : Gi.In(Ro.Note.ready{_, at}, all); i1), gu, gv, w, it, tm, go)
    case Ro.Note.none{+j} _ _ _ _ _ +q:
      %Equal.sym(U32, j, k, q) : Ro.Note.is_right(Ro.Note.none{_}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next))
      none.right(Gi.Step.run(c), k, o, more, next, v, gv, go)
    case Ro.Note.ready{+j, +at} None{} Ro.Sent{+sent, +lent} _ _ _ h1: Empty.absurd(Ro.Note.is_right(Ro.Note.ready{j, at}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)), h1)
    case Ro.Note.fork{+p, +t, +at} _ _ _ _ _ h1: Empty.absurd(Ro.Note.is_right(Ro.Note.fork{p, t, at}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)), h1)
    case Ro.Note.drop{+t} _ _ _ _ _ h1: Empty.absurd(Ro.Note.is_right(Ro.Note.drop{t}, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)), h1)

# All notes
# ---------

def ended.sent(v: Ro.Talk, +k: U32) -> {Ro.Talk.sent(Sp.Talk.ended(v, k)) == Ro.Talk.sent(v) : Ro.Sent}:
  match v:
    case Ro.Talk{_, _, _, _, _, _, _, _}: {==}

def ended.work(v: Ro.Talk, +k: U32) -> {Sa.Talk.work(Sp.Talk.ended(v, k)) == Li.Del(Sa.Talk.work(v), k) : Li.Tab()}:
  match v:
    case Ro.Talk{_, _, _, _, _, _, _, _}: {==}

# the calls xs are left, with the notes ns; ts: other tickets
def Left(+c: Gi.Step, +xs: Rp.Calls(), +ts: Qa.Us(), +ns: List<&2, Ro.Note>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +v: Ro.Talk) -> Data:
  Gc.And(Subs(ns, all), Gc.And({Ro.Talk.sent(v) == s : Ro.Sent}, Gc.And(Th.Calls.seen(xs, Sa.Talk.work(Gi.Step.u(c))), Gc.And(Th.Calls.seen(xs, Sa.Talk.work(v)), Qa.Differ(Th.Calls.names(xs, ts))))))

def left.next(+c: Gi.Step, +k: U32, +o: Pa.Offer, +xs: Rp.Calls(), +ts: Qa.Us(), +n: Ro.Note, +ns: List<&2, Ro.Note>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +v: Ro.Talk, h: Left(c, Con{Th.Call{k, o}, xs}, ts, Con{n, ns}, all, s, v)) -> Left(c, xs, ts, ns, all, s, Sp.Talk.ended(v, k)):
  ((_, a), (+e, ((_, b), ((_, d), +f)))) = h
  +ms = {Th.Calls.names(xs, ts) : Qa.Us()}
  (a, (Equal.trans(Ro.Sent, Ro.Talk.sent(Sp.Talk.ended(v, k)), Ro.Talk.sent(v), s, ended.sent(v, k), e), (b, ((%Equal.sym(Li.Tab(), Sa.Talk.work(Sp.Talk.ended(v, k)), Li.Del(Sa.Talk.work(v), k), ended.work(v, k)) : Th.Calls.seen(xs, _); seen.del(xs, k, ts, Sa.Talk.work(v), K.and.l(Th.Names.miss(ms, k), Th.Names.differ(ms), f), d)), K.and.r(Th.Names.miss(ms, k), Th.Names.differ(ms), f)))))

def walk.one(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +n: Ro.Note, +x: Maybe<&2, Fl.Val>, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +m: Message(~memory, ~limits, c, es, all, s, z), +ts: Qa.Us(), +k: U32, +o: Pa.Offer, +xs: Rp.Calls(), +more: List<&2, Ro.Note>, -next: Ro.Talk -> Type, +v: Ro.Talk,
  l: Left(c, Con{Th.Call{k, o}, xs}, ts, Con{n, more}, all, s, v), h: Sp.Note.tells(n, k, x, s), go: After(Gi.Step.run(c), more, next)(Sp.Talk.ended(v, k))) -> Ro.Note.is_right(n, Gi.Step.run(c), False{}, v, After(Gi.Step.run(c), more, next)):
  match l:
    case Tuple{Tuple{+i, _}, Tuple{+e, Tuple{Tuple{+a, _}, Tuple{Tuple{+b, _}, _}}}}: note.right(~memory, ~limits, ~steps, ~enter, n, x, s, c, laws, es, all, z, m, k, o, more, next, v, e, i, a, b, h, go)

# FACT: the notes are right, when the talk without the calls is right
def walk(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, ns: List<&2, Ro.Note>, xs: Rp.Calls(), vs: Rp.Vals(), +c: Gi.Step, laws: Copies(~memory, ~limits, ~steps, ~enter, List.length(&2, Ro.Note, ns), Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +m: Message(~memory, ~limits, c, es, all, s, z), +ts: Qa.Us(), -next: Ro.Talk -> Type, +v: Ro.Talk,
  +l: Left(c, xs, ts, ns, all, s, v), h: Sp.Notes.tell(ns, xs, vs, s), last: next(Sp.Talk.ends(Sp.Calls.tickets(xs), v))) -> Ro.Notes.are_right(ns, Gi.Step.run(c), False{}, v, next):
  match ns xs vs laws l h last:
    case Nil{} Nil{} Nil{} _ _ _ last1: last1
    case Con{+n, +more} Con{Th.Call{+k, +o}, +rest} Con{+x, +us} Tuple{lw, laws1} +l1 Tuple{a, b} last1:
      walk.one(~memory, ~limits, ~steps, ~enter, n, x, c, lw, es, all, s, z, m, ts, k, o, rest, more, next, v, l1, a, walk(~memory, ~limits, ~steps, ~enter, more, rest, us, c, laws1, es, all, s, z, m, ts, next, Sp.Talk.ended(v, k), left.next(c, k, o, rest, ts, n, more, all, s, v, l1), b, last1))
    case Nil{} Nil{} Con{+x, +us} _ _ h1 _: Empty.absurd(Ro.Notes.are_right(Nil{}, Gi.Step.run(c), False{}, v, next), h1)
    case Nil{} Con{+d, +rest} +vs1 _ _ h1 _: Empty.absurd(Ro.Notes.are_right(Nil{}, Gi.Step.run(c), False{}, v, next), h1)
    case Con{+n, +more} Nil{} +vs1 _ _ h1 _: Empty.absurd(Ro.Notes.are_right(Con{n, more}, Gi.Step.run(c), False{}, v, next), h1)
    case Con{+n, +more} Con{Th.Call{+k, +o}, +rest} Nil{} _ _ h1 _: Empty.absurd(Ro.Notes.are_right(Con{n, more}, Gi.Step.run(c), False{}, v, next), h1)

# In the memory of the WASM target
# --------------------------------

def Wasm.walk(+ns: List<&2, Ro.Note>, +xs: Rp.Calls(), +vs: Rp.Vals(), +c: Gi.Step, laws: Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, List.length(&2, Ro.Note, ns), Gi.Rounds(c)), +es: List<&2, Ro.Entry>, +all: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +m: Message(~Tune.layout(), ~Tune.limits(), c, es, all, s, z), +ts: Qa.Us(), -next: Ro.Talk -> Type, +v: Ro.Talk,
  +l: Left(c, xs, ts, ns, all, s, v), h: Sp.Notes.tell(ns, xs, vs, s), last: next(Sp.Talk.ends(Sp.Calls.tickets(xs), v))) -> Ro.Notes.are_right(ns, Gi.Step.run(c), False{}, v, next):
  walk(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, ns, xs, vs, c, laws, es, all, s, z, m, ts, next, v, l, h, last)

def Wasm.split(+n: Nat, +m: Nat, +q: Nat, h: Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, Nat.add(n, m), q)) -> Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, n, q) & Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, m, q):
  copies.split(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, n, m, q, h)
