# What the state says of a lane when it has saved its words
# =========================================================
#
# For Own.law of ./lanes_joins_law.bend. A lane without a task, and one that leaves its task, have words that no lane with the phase 1 has (Worded of ./lanes_own_vars.bend). So such a lane has a task that is at a call, with an offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_sees.bend as Se
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_end_lead.bend as Le
import ./lanes_end_few.bend as F
import ./lanes_end_other.bend as Ot
import ./lanes_end_root.bend as Ro
import ./lanes_end_shown.bend as Sh
import ./lanes_end_tasks.bend as Ta
import ./lanes_still_lane.bend as L0

def Ts() -> Data:
  List<&2, S.Task>

# The words
# ---------

# the words 44, 20 and 65 of a lane that does not go on with a call, or has no offer
def Quit(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(S.Link.is(v, two, 44, 0), Gc.Alt(Hp.Ex(Nat, j => Gc.And(Gc.Le(1n+j, 8n), Gc.And(S.Link.is(v, two, 20, Gr.U(1n+j)), S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(j))), 5)))), Gc.And(S.Link.is(v, two, 44, 1), S.Link.is(v, two, 65, 3))))

# the lane l has a task of ts, that is at the call c, with an offer
def Runs(+ts: Ts(), +l: Nat) -> Data:
  Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(Le.Es(), es => Hp.Ex(S.Entry, z => {ts == List.append(&2, S.Task, xs, Con{S.Task{own, S.Hand.runs{l}, S.Point.call{c}, List.append(&2, S.Entry, es, [z])}, ys}) : Ts()}))))))

def Has(+two: Nat, +v: Mm.Buffers, p: Data) -> Data:
  Gc.And(F.Low(two, v), Gc.Alt(Quit(two, v), p))

def Seen(+l: Nat, +two: Nat, +yb: Mm.Buffers, p: Data) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, l, two, v), Has(two, v, p)))

def lift.has(+two: Nat, +v: Mm.Buffers, -p: Data, -q: Data, f: p -> q, h: Has(two, v, p)) -> Has(two, v, q):
  match h:
    case (a, Inl{b}):
      (a, Inl{b})
    case (a, Inr{b}):
      (a, Inr{f(b)})

def lift(+l: Nat, +two: Nat, +yb: Mm.Buffers, -p: Data, -q: Data, f: p -> q, h: Seen(l, two, yb, p)) -> Seen(l, two, yb, q):
  match h:
    case (+v, (a, b)):
      (v, (a, lift.has(two, v, p, q, f, b)))

def off(+two: Nat, +v: Mm.Buffers, -p: Data, +h: S.Link.is(v, two, 44, 0)) -> Has(two, v, p):
  ((0, (h, {==})), Inl{Inl{h}})

# A lane with a task
# ------------------

def split.on(+e: S.Entry, +es: Le.Es(), h: Hp.Ex(Le.Es(), ds => Hp.Ex(S.Entry, z => {es == List.append(&2, S.Entry, ds, [z]) : Le.Es()}))) -> Hp.Ex(Le.Es(), ds => Hp.Ex(S.Entry, z => {Con{e, es} == List.append(&2, S.Entry, ds, [z]) : Le.Es()})):
  match h:
    case (+ds, (+z, h)):
      (Con{e, ds}, (z, Equal.cong(Le.Es(), Le.Es(), x => Con{e, x}, es, List.append(&2, S.Entry, ds, [z]), h)))

def split(es: Le.Es(), +e: S.Entry) -> Hp.Ex(Le.Es(), ds => Hp.Ex(S.Entry, z => {Con{e, es} == List.append(&2, S.Entry, ds, [z]) : Le.Es()})):
  match es:
    case Nil{}:
      (Nil{}, (e, {==}))
    case Con{+b, +rest}:
      split.on(e, Con{b, rest}, split(rest, b))

def Calls(+own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Le.Es(), +rest: Ts()) -> Data:
  Runs(Con{S.Task{own, S.Hand.runs{l}, S.Point.call{c}, es}, rest}, l)

def calls(+own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Le.Es(), +rest: Ts(), h: Hp.Ex(Le.Es(), ds => Hp.Ex(S.Entry, z => {es == List.append(&2, S.Entry, ds, [z]) : Le.Es()}))) -> Calls(own, l, c, es, rest):
  match h:
    case (+ds, (+z, e)):
      (Nil{}, (rest, (own, (c, (ds, (z, Equal.cong(Le.Es(), Ts(), x => Con{S.Task{own, S.Hand.runs{l}, S.Point.call{c}, x}, rest}, es, List.append(&2, S.Entry, ds, [z]), e)))))))

# with no offer the lane has its own work at most, whose phase is 3
def Is.nil(xs: Le.Es()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def bare.at(ds: Le.Es(), +os: Le.Es(), own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, -p: Data, e: {Nil{} == List.append(&2, S.Entry, ds, os) : Le.Es()}, h: S.Link.is(v, two, 44, Gr.U(Nat.add(S.Own.count(own), L0.Len(ds)))), w: S.Own.at(own, v, two)) -> Gc.Alt(Quit(two, v), p):
  match ds own e h w:
    case Nil{} None{} _ h _:
      Inl{Inl{h}}
    case Nil{} Some{S.Own{_, _, _}} _ h Tuple{_, Tuple{a, _}}:
      Inl{Inr{Inr{(h, a)}}}
    case Con{+d, +rest} +own1 e _ _:
      K.ff(Gc.Alt(Quit(two, v), p), Equal.cong(Le.Es(), Bool, x => Is.nil(x), Con{d, List.append(&2, S.Entry, rest, os)}, Nil{}, Equal.sym(Le.Es(), Nil{}, Con{d, List.append(&2, S.Entry, rest, os)}, e)))

def bare(+own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, -p: Data, h: N.Entries.count(v, two, S.Own.count(own), Nil{}), w: S.Own.at(own, v, two)) -> Gc.Alt(Quit(two, v), p):
  match h:
    case (+ds, (+os, (e, (_, (_, (_, (a, _))))))):
      bare.at(ds, os, own, two, v, p, e, a, w)

def one(+own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, es: Le.Es(), +rest: Ts(), +two: Nat, +v: Mm.Buffers, h: Gc.And(N.Entries.count(v, two, S.Own.count(own), es), S.Own.at(own, v, two))) -> Has(two, v, Calls(own, l, c, es, rest)):
  match es h:
    case Nil{} Tuple{+a, w}:
      (F.count(two, v, S.Own.count(own), Nil{}, a), bare(own, two, v, Calls(own, l, c, Nil{}, rest), a, w))
    case Con{+e, +more} Tuple{+a, _}:
      (F.count(two, v, S.Own.count(own), Con{e, more}, a), Inr{calls(own, l, c, Con{e, more}, rest, split(more, e))})

def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Na.Wd, +es: Le.Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, s)) -> Gc.And(N.Entries.count(v, two, S.Own.count(own), es), S.Own.at(own, v, two)):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{_, Tuple{b, _}}}:
      (a, b)

def goes.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, v, N.Prog.two(g))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)

def comes.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, v, N.Prog.two(g))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), Unit)
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), Unit)
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), Unit)
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)

def gathers.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, v, N.Prog.two(g))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Own.at(_, v, two))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)

def either.words(+ix: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes.far(ix, g, l, own, c, es, cs, p, v), Gc.Alt(N.Lane.comes.far(ix, g, l, own, c, es, cs, p, v), N.Lane.gathers.far(ix, g, l, own, c, es, cs, p, v)))) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, v, N.Prog.two(g))):
  match h:
    case Inl{a}:
      goes.words(ix, g, l, own, c, es, cs, p, v, a)
    case Inr{Inl{a}}:
      comes.words(ix, g, l, own, c, es, cs, p, v, a)
    case Inr{Inr{a}}:
      gathers.words(ix, g, l, own, c, es, cs, p, v, a)

def At(+l: Nat, +two: Nat, +yb: Mm.Buffers, +ts: Ts()) -> Data:
  Seen(l, two, yb, Runs(ts, l))

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.goes.far(ix, g, e, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}):
  match pt h:
    case S.Point.call{+c} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, w}}}}}}}:
      (v, (vw, one(own, l, c, es, rest, N.Prog.two(g), v, either.words(ix, g, l, own, c, es, cs, p, v, w))))
    case S.Point.waits{+a1, +a2, +a3, +a4} a:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.runs{l}, S.Point.waits{a1, a2, a3, a4}, es}, rest}), a)

def runs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}):
  match own h:
    case +own Inl{a}:
      goes(ix, g, e, l, own, pt, es, rest, said, cs, yb, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}), a)
    case Some{S.Own{+i, +f, +fs}} Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      Ta.not.due(At(l, N.Prog.two(g), yb, Con{S.Task{Some{S.Own{i, f, fs}}, S.Hand.runs{l}, pt, es}, rest}), l, a)
    case +o1 Inr{Inr{Inl{a}}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case +o1 Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case +o1 Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}), a)
    case Some{+o1} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(At(l, N.Prog.two(g), yb, Con{S.Task{Some{o1}, S.Hand.runs{l}, pt, es}, rest}), a)

# who leaves has the phase 5 at the last entry
def waits(own: Maybe<&2, S.Own>, +n: Nat, +two: Nat, +v: Mm.Buffers, -p: Data, a: S.Link.is(v, two, 20, Gr.U(Nat.add(S.Own.count(own), 1n+n))), b: S.Link.is(v, two, 44, Gr.U(Nat.add(S.Own.count(own), 1n+n))), le: Gc.Le(1n+Nat.add(S.Own.count(own), n), 8n), d: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(S.Own.count(own), n)))), 5)) -> Has(two, v, p):
  match own a b le d:
    case None{} a b +le d:
      ((Gr.U(1n+n), (b, F.small(1n+n, le))), Inl{Inr{Inl{(n, (le, (a, d)))}}})
    case Some{_} a b +le d:
      ((Gr.U(2n+n), (b, F.small(2n+n, le))), Inl{Inr{Inl{(1n+n, (le, (a, d)))}}})

def leaves.words(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Le.Es(), +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, -o: Data, h: N.Lane.leaves(g, l, own, es, r, fs, id, cs, p, v)) -> Has(N.Prog.two(g), v, o):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, ((a, (b, _)), (((le, _), (_, (_, (_, d)))), _)))))))))))):
      waits(own, L0.Len(es), N.Prog.two(g), v, o, a, b, le, d)

def leaves.at(+g: N.Prog, +b: U32, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, -o: Data, h: N.Task.leaves(g, b, e, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Seen(l, N.Prog.two(g), yb, o):
  match pt h:
    case S.Point.waits{+id, +f, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, w}}}}}}}}:
      (v, (vw, leaves.words(g, l, own, es, r, fs, id, cs, p, v, o, w)))
    case S.Point.call{+c} x:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), x)

def leaves(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, -o: Data, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> Seen(l, N.Prog.two(g), yb, o):
  match own h:
    case _ Inl{a}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)
    case +own Inr{Inr{Inl{a}}}:
      leaves.at(g, r, e, l, own, pt, es, said, cs, yb, o, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      leaves.at(g, N.Other(r), e, l, own, pt, es, said, cs, yb, o, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Seen(l, N.Prog.two(g), yb, o), a)

# The list
# --------

def more(+t: S.Task, +rest: Ts(), +l: Nat, h: Runs(rest, l)) -> Runs(Con{t, rest}, l):
  match h:
    case (+xs, (+ys, (+own, (+c, (+es, (+z, e)))))):
      +u = {Con{S.Task{own, S.Hand.runs{l}, S.Point.call{c}, List.append(&2, S.Entry, es, [z])}, ys} : Ts()}
      (Con{t, xs}, (ys, (own, (c, (es, (z, Equal.cong(Ts(), Ts(), x => Con{t, x}, rest, List.append(&2, S.Task, xs, u), e)))))))

def next(+t: S.Task, +rest: Ts(), +l: Nat, +two: Nat, +yb: Mm.Buffers, h: At(l, two, yb, rest)) -> At(l, two, yb, Con{t, rest}):
  lift(l, two, yb, Runs(rest, l), Runs(Con{t, rest}, l), x => more(t, rest, l, x), h)

def runs.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, more: F.Had(rest, l) -> At(l, N.Prog.two(g), yb, rest)) ->
  At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.runs{k}, pt, es}, rest}):
  match b:
    case True{}:
      %K.eq.nat(l, k, eb) : At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.runs{_}, pt, es}, rest})
      runs(ix, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{_}, pt, es}); a))
    case False{}:
      next(S.Task{own, S.Hand.runs{k}, pt, es}, rest, l, N.Prog.two(g), yb, more(h))

def leaves.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, more: F.Had(rest, l) -> At(l, N.Prog.two(g), yb, rest)) ->
  At(l, N.Prog.two(g), yb, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}):
  match b:
    case True{}:
      leaves(ix, g, q, s, r, e, w, l, own, pt, es, said, cs, yb, Runs(Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}, l), (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{_}, pt, es}); a))
    case False{}:
      next(S.Task{own, S.Hand.leaves{k}, pt, es}, rest, l, N.Prog.two(g), yb, more(h))

def tasks(+ix: Maybe<&2, N.Far>, ts: Ts(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, a: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb), h: F.Had(ts, l)) -> At(l, N.Prog.two(g), yb, ts):
  match ts a h:
    case Nil{} _ h:
      K.ff(At(l, N.Prog.two(g), yb, Nil{}), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      runs.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, b, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      leaves.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, b, h))
    case Con{S.Task{+own, S.Hand.parks{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(S.Task{own, S.Hand.parks{}, pt, es}, rest, l, N.Prog.two(g), yb, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, b, h))
    case Con{S.Task{+own, S.Hand.left{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(S.Task{own, S.Hand.left{}, pt, es}, rest, l, N.Prog.two(g), yb, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, b, h))

# A lane from 1 on
# ----------------

def gone(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +owns: Le.Ids(), +wants: Le.Ids(), +said: Le.Ids(), -p: Data, h: N.Lane.gone(two, v, bs, ns, owns, wants, said)) -> Has(two, v, p):
  match h:
    case (_, ((+x, (_, (a, (_, (_, b))))), (_, (+j, (le, (d, (_, (_, (_, (_, (_, (_, (_, ((_, i), _)))))))))))))):
      ((x, (a, b)), Inl{Inr{Inl{(j, (le, (d, i)))}}})

def free(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +owns: Le.Ids(), +wants: Le.Ids(), +said: Le.Ids(), -p: Data, h: N.Lane.free(two, v, bs, ns, owns, wants, said)) -> Has(two, v, p):
  match h:
    case Inl{Tuple{_, Tuple{+a, _}}}:
      off(two, v, p, a)
    case Inr{a}:
      gone(two, v, bs, ns, owns, wants, said, p, a)

def lane(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, -q: Data, more: F.Had(ts, 1n+i) -> Seen(1n+i, N.Prog.two(g), yb, q), h: Ot.Now(t, g, e, o, ts, said, cs, yb, p, k, c, i)) -> Seen(1n+i, N.Prog.two(g), yb, q):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{a}, _}}}}}}:
      more(a)
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{a}, _}}}}}}:
      (v, (vw, free(N.Prog.two(g), v, yb, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said, q, a)))

def lanes(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, -q: Data, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), more: F.Had(ts, 1n+i) -> Seen(1n+i, N.Prog.two(g), yb, q), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), la: N.Lanes.now(63n, t, g, e, o, ts, said, cs, yb, p, k, c)) -> Seen(1n+i, N.Prog.two(g), yb, q):
  lane(t, g, e, o, ts, said, cs, yb, p, k, c, i, q, more, Ot.now.of(t, g, e, o, ts, said, cs, yb, p, k, c, i, sm, Ot.at(63n, i, t, g, e, o, ts, said, cs, yb, p, k, c, K.le.lt(i, 63n, hi), la), ep))

def on.other(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 2n+i, a, N.All.tasks(a), cs, yb, p, k, c)) -> At(1n+i, N.Prog.two(g), yb, N.All.tasks(a)):
  match h:
    case (_, (+ta, (_, (_, (_, la))))):
      lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, Runs(N.All.tasks(a), 1n+i), hi, sm, x => tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, ta, x), ep, la)

def whole(ts: Ts(), +l: Nat, h: Runs(S.Tasks.rest(ts), l)) -> Runs(ts, l):
  match ts h:
    case Nil{} h:
      h
    case Con{+t, +rest} h:
      more(t, rest, l, h)

def off.other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now.far(None{}, N.Turn{g, q, s, r, e, w}, 2n+i, a, S.Tasks.rest(N.All.tasks(a)), cs, yb, p, k, c)) -> At(1n+i, N.Prog.two(g), yb, N.All.tasks(a)):
  match h:
    case ((_, (_, +on)), (+ta, (_, (_, (_, la))))):
      +ts = {N.All.tasks(a) : Ts()}
      +two = {N.Prog.two(g) : Nat}
      lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, ts, S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, Runs(ts, 1n+i), hi, sm, x => lift(1n+i, two, yb, Runs(S.Tasks.rest(ts), 1n+i), Runs(ts, 1n+i), y => whole(ts, 1n+i, y),
        tasks(None{}, S.Tasks.rest(ts), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, ta, F.behind(ts, i, F.once.lead(a, on), x))), ep, la)

# LEMMA. The first lane may have begun an epoch
def other(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), h: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, 1n+i, w0, a, yb)) -> At(1n+i, N.Prog.two(g), yb, N.All.tasks(a)):
  match h:
    case Tuple{Tuple{Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{x, _}, _}}}}}}}, _}, Tuple{+ep, _}}:
      on.other(ix, g, q, s, r, e, w, i, a, cs, yb, p, k, c, hi, sm, ep, x)
    case Tuple{Tuple{Inr{Inl{Tuple{+cs, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, _}}}}}}}, _}, Tuple{+ep, _}}:
      off.other(g, q, s, r, e, w, i, a, cs, yb, p, k, c, hi, sm, ep, x)
    case Tuple{Tuple{Inr{Inr{Tuple{_, Tuple{la, _}}}}, _}, Tuple{+ep, _}}:
      lanes(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, yb, 0, 0, 0, i, Runs(N.All.tasks(a), 1n+i), hi, sm, x => K.ff(At(1n+i, N.Prog.two(g), yb, N.All.tasks(a)), x), ep, la)

# The first lane
# --------------

def root(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), vs: Ro.View(N.Prog.two(g), yb), i: N.Root.idle(g, N.All.tasks(a), cs, yb), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, a, N.All.tasks(a), cs, yb, p, k, c)) -> At(0n, N.Prog.two(g), yb, N.All.tasks(a)):
  match vs i h:
    case _ Inl{x} Tuple{_, Tuple{ta, _}}:
      tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 0n, S.Said.ids(N.All.said(a)), cs, yb, ta, x)
    case Tuple{+v, +vw} Inr{Tuple{Tuple{_, Tuple{no, _}}, _}} _:
      (v, (vw, off(N.Prog.two(g), v, Runs(N.All.tasks(a), 0n), Ro.link.in(yb, N.Prog.two(g), v, 44n, 0, sm, {==}, vw, no))))

def halted(ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +yb: Mm.Buffers, -o: Data, h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, 0n, N.Prog.two(g), v), N.Halts.at.far(ix, g, q, c, ck, v)))) -> Seen(0n, N.Prog.two(g), yb, o):
  match ix h:
    case None{} Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, _}, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}, _}}}}}}}}}}}}:
      (v, (vw, off(N.Prog.two(g), v, o, a)))
    case Some{_} Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, _}, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}, _}}}}}}}}}}}}}:
      (v, (vw, off(N.Prog.two(g), v, o, a)))

# the first lane is where it was: at its own epoch, or it began one
def First(+ix: Maybe<&2, N.Far>, +t: N.Turn, +w0: Nat, +a: S.All, +yb: Mm.Buffers) -> Data:
  Seen(0n, N.Turn.two(t), yb, Gc.And(Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, t, 0n, w0, a, yb)))

def first.on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vs: Ro.View(N.Prog.two(g), yb), +on: L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb), h: L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)) -> First(ix, N.Turn{g, q, s, r, e, w}, w0, a, yb):
  match h:
    case (+cs, (_, (+p, (+k, (+c, ((x, (_, (_, (_, ((_, (i, _)), _))))), _)))))):
      lift(0n, N.Prog.two(g), yb, Runs(N.All.tasks(a), 0n), Gc.And(Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)), y => (y, on), root(ix, g, q, s, r, e, w, a, cs, yb, p, k, c, sm, vs, i, x))

# LEMMA
def first(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vs: Ro.View(N.Prog.two(g), yb), h: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)) -> Gc.Alt(Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), First(ix, N.Turn{g, q, s, r, e, w}, w0, a, yb)):
  match h:
    case Tuple{Tuple{Inl{+on}, _}, _}:
      Inr{first.on(ix, g, q, s, r, e, w, w0, a, yb, sm, vs, on, on)}
    case Tuple{Tuple{Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{x, _}, Tuple{_, Tuple{y, _}}}}}}}}}}}}, _}, _}:
      Inl{(x, y)}
    case Tuple{Tuple{Inr{Inr{Tuple{Tuple{+c, Tuple{+ck, Tuple{_, x}}}, _}}}, _}, _}:
      Inr{halted(ix, g, q, c, ck, yb, Gc.And(Runs(N.All.tasks(a), 0n), L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)), x)}
