import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_fresh_code.bend as Fc
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as Ls
import ./lanes_all_proof.bend as P
import ./lanes_say.bend as Sy
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_boots_act.bend as Ac
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_task.bend as Ft
import ./lanes_fewer_state.bend as Fs

# A lane gives its work back: the state after it
# ==============================================
#
# The work Work(id, o, fs, l, p, es) of the lane l goes. t: the program; xs and ys: the other tasks. LEMMA quits: when the turn kept all that is not of the lane (Fs.But), and the lane left its slice so (Slot), then the state holds
# without that work. It is said of any turn that gives a work back: by a failure, by a record that nobody needs, or by an offer that is not there.

def Tasks() -> Data:
  Re.Tasks()

def Nats() -> Data:
  Re.Nats()

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Work(+id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  Ft.Work(id, o, fs, l, p, es)

def Bef(+t: S.Task, +xs: Tasks(), +w: S.Task, +ys: Tasks()) -> Tasks():
  Gu.Before(t, xs, w, ys)

def Aft(+t: S.Task, +xs: Tasks(), +ys: Tasks()) -> Tasks():
  Gu.Now(t, xs, ys)

# The lists
# ---------

def done.same(t: S.Task, +xs: Tasks(), +ys: Tasks(), +m: U32, h: N.Done.mode(Con{t, xs}, m)) -> N.Done.mode(Con{t, ys}, m):
  h

# LEMMA
def less(+t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: U32, dm: N.Done.mode(Bef(t, xs, Work(id, o, fs, l, p, es), ys), m), on: S.All.once(S.All{Aft(t, xs, ys), ss, ck})) ->
  Fs.Less(Bef(t, xs, Work(id, o, fs, l, p, es), ys), Aft(t, xs, ys), ss, ck, l, m):
  +w = {Work(id, o, fs, l, p, es) : S.Task}
  +zs = {Con{t, xs} : Tasks()}
  ((Ft.buts(zs, id, o, fs, l, p, es, ys), Ft.few(zs, w, ys)), (Ft.numbers(zs, w, ys, ss, ck), (Ft.lefts(zs, id, o, fs, l, p, es, ys), (done.same(t, Al.Tasks.at(xs, w, ys), List.append(&2, S.Task, xs, ys), m, dm), on))))

# The lane has no other task
# --------------------------

def no.lane(+zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +k: Ls.Once(S.Tasks.lanes(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys)))) -> No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), l)):
  +w = {Work(id, o, fs, l, p, es) : S.Task}
  +k1 = {(%P.lanes.at(zs, w, ys) : Ls.Once(_); k) : Ls.Once(Ls.On(S.Tasks.lanes(zs), Con{l, S.Tasks.lanes(ys)}))}
  %Equal.sym(Nats(), S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), Ls.On(S.Tasks.lanes(zs), S.Tasks.lanes(ys)), P.lanes.app(zs, ys)) : No(S.Nats.has(_, l))
  Ls.none.has(Ls.On(S.Tasks.lanes(zs), S.Tasks.lanes(ys)), l, Ls.rest.none(S.Tasks.lanes(zs), l, S.Tasks.lanes(ys), k1))

def or.two(a: Bool, b: Bool, h: No(Bool.or(a, b))) -> K.P2(No(a), No(b)):
  match a b h:
    case False{} False{} _:
      ({==}, {==})
    case True{} _ h:
      K.ft(K.P2(No(True{}), No(b)), h)
    case False{} True{} h:
      K.ft(K.P2(No(False{}), No(True{})), h)

def not.it(a: Bool, h: No(a)) -> S.Yes(Bool.not(Bool.or(a, False{}))):
  match a h:
    case False{} _:
      {==}
    case True{} h:
      K.ft(S.Yes(False{}), h)

# LEMMA: so nothing is asked of its tasks
def none.own(zs: Tasks(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, he: S.Tasks.help(zs), +n: No(S.Nats.has(S.Tasks.lanes(zs), l))) -> Fs.Tasks.own(zs, i, l, t, said, cs, bs):
  match zs he:
    case Nil{} _:
      Unit{}
    case Con{S.Task{Some{+own}, S.Hand.runs{+k}, +p, +es}, +rest} he:
      +x = or.two(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(rest), l), n)
      (Inl{not.it(Nat.is_eq(l, k), K.p2.fst(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(rest), l)), x))}, none.own(rest, i, l, t, said, cs, bs, he, K.p2.snd(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(rest), l)), x)))
    case Con{S.Task{Some{+own}, S.Hand.leaves{+k}, +p, +es}, +rest} he:
      +x = or.two(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(rest), l), n)
      (Inl{not.it(Nat.is_eq(l, k), K.p2.fst(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(rest), l)), x))}, none.own(rest, i, l, t, said, cs, bs, he, K.p2.snd(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(rest), l)), x)))
    case Con{S.Task{Some{+own}, S.Hand.left{}, +p, +es}, +rest} he:
      (Inl{{==}}, none.own(rest, i, l, t, said, cs, bs, he, n))
    case Con{S.Task{Some{+own}, S.Hand.parks{}, +p, +es}, +rest} he:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{Some{own}, S.Hand.parks{}, p, es}, rest}, i, l, t, said, cs, bs), he)
    case Con{S.Task{None{}, +h, +p, +es}, +rest} he:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{None{}, h, p, es}, rest}, i, l, t, said, cs, bs), he)

# the place of the program, which the first lane had parked
def Parked(l: Nat, +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task) -> Data:
  match l:
    case 0n:
      N.Task.now.far(i, t, 1n, said, cs, bs, u)
    case 1n+_:
      Unit

# LEMMA: the first task is the program
def own.tasks(t0: S.Task, l: Nat, +more: Tasks(), +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, le: S.Tasks.lead(Con{t0, more}), he: S.Tasks.help(more), +n: No(S.Nats.has(S.Tasks.lanes(Con{t0, more}), l)), pk: Parked(l, i, t, said, cs, bs, t0)) -> Fs.Tasks.own(Con{t0, more}, i, l, t, said, cs, bs):
  match t0 l le he n pk:
    case S.Task{None{}, S.Hand.parks{}, +p, +es} 0n _ he +n pk:
      (Inr{pk}, none.own(more, i, 0n, t, said, cs, bs, he, n))
    case S.Task{None{}, S.Hand.parks{}, +p, +es} 1n++j _ he +n _:
      (Inl{{==}}, none.own(more, i, 1n+j, t, said, cs, bs, he, n))
    case S.Task{None{}, S.Hand.runs{+k}, +p, +es} +l _ he +n _:
      +x = or.two(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(more), l), n)
      (Inl{not.it(Nat.is_eq(l, k), K.p2.fst(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(more), l)), x))}, none.own(more, i, l, t, said, cs, bs, he, K.p2.snd(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(more), l)), x)))
    case S.Task{None{}, S.Hand.leaves{+k}, +p, +es} +l le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{None{}, S.Hand.leaves{k}, p, es}, more}, i, l, t, said, cs, bs), le)
    case S.Task{None{}, S.Hand.left{}, +p, +es} +l le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{None{}, S.Hand.left{}, p, es}, more}, i, l, t, said, cs, bs), le)
    case S.Task{Some{+w}, +h, +p, +es} +l le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{Some{w}, h, p, es}, more}, i, l, t, said, cs, bs), le)

# The slot of the lane
# --------------------

# what the lane still says, and that it has no work and no entry: u is its view
def Says(+u: Mm.Buffers, +two: Nat, +id: Nat, +b: U32) -> Data:
  Gc.And(Gc.And(S.Link.is(u, two, G.At.echo(), Sy.Back(id, b)), S.Link.is(u, two, U32.inc(G.At.echo()), 3)), Gc.And(S.Link.is(u, two, 17, 0), Gc.And(S.Link.is(u, two, 44, 0), S.Link.is(u, two, 45, 0))))

# how the lane l leaves its slice, in the epoch e
def Slot(l: Nat, +g: N.Prog, +e: U32, +b: U32, +id: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  match l:
    case 0n:
      Gc.And(Says(bs, N.Prog.two(g), id, b), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Room.rests(N.Prog.nums(g), cs, bs, s))))
    case 1n++j:
      Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+j, N.Prog.two(g), v), Gc.And(N.Status.right(v), Fc.Blank(N.Prog.nums(g), v, Nt.Wd.raw{Nil{}}))), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e),
        Gc.And(N.Full.right(N.Prog.two(g), v), Gc.And(Says(v, N.Prog.two(g), id, b), N.Piece.now(g, e, j, cs, bs, v, p, k, c, False{}))))))

def echo(+x: N.Turn, +n: Nat, +zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +vs: Nats(), +bs: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +notes: Re.Spots(), +b: U32, +k: Ls.Once(Ls.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys)), vs)),
  +hb: {Bool.or(U32.is_eq(b, 0), U32.is_eq(b, 1)) == True{} : Bool}, +e1: S.Link.is(u, two, G.At.echo(), Sy.Back(id, b)), +e2: S.Link.is(u, two, U32.inc(G.At.echo()), 3), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, b)), 3), +nt: Gc.Spots.has(notes, id, S.Record.words()),
  +op: N.Opens.now(N.Tasks.open(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys)), x, n, Ls.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys)), vs), bs)) -> N.Echo.now(x, n, two, u, bs, notes, List.append(&2, S.Task, zs, ys), vs):
  Inr{(id, (U32.add(2, b), (3, (e1, (e2, ((Gu.bank.if(U32.is_eq(b, 0), U32.is_eq(b, 1), b, {==}, {==}, hb), nh), (nt, (Gu.no.owner(zs, id, o, fs, S.Hand.runs{l}, p, es, ys, vs, k),
    Inl{(({==}, Gu.no.said(zs, id, o, fs, S.Hand.runs{l}, p, es, ys, vs, k)), Gu.open.now(S.Nats.has(N.Tasks.open(List.append(&2, S.Task, zs, ys)), id), zs, ys, id, o, fs, S.Hand.runs{l}, p, es, vs, x, n, bs, {==}, op))}))))))))}

def piece.busy(b: Bool, +g: N.Prog, +e: U32, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +y: No(b), h: N.Piece.now(g, e, l, cs, bs, v, p, k, c, False{})) -> N.Piece.now(g, e, l, cs, bs, v, p, k, c, b):
  %Equal.sym(Bool, b, False{}, y) : N.Piece.now(g, e, l, cs, bs, v, p, k, c, _)
  h

# LEMMA
def slot(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +on: Ls.Once(Ls.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, l, pt, es), ys)), S.Said.ids(ss))), +hb: {Bool.or(U32.is_eq(N.Other(r), 0), U32.is_eq(N.Other(r), 1)) == True{} : Bool}, +nl: No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), l)), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), +nt: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()),
  +op: N.Opens.now(N.Tasks.open(Al.Tasks.at(zs, Work(id, o, fs, l, pt, es), ys)), N.Turn{g, q, s, r, e, wd}, 1n+l, Ls.On(S.Tasks.owns(Al.Tasks.at(zs, Work(id, o, fs, l, pt, es), ys)), S.Said.ids(ss)), bs), h: Slot(l, g, e, N.Other(r), id, cs, bs, p, k, c)) ->
  Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{List.append(&2, S.Task, zs, ys), ss, ck}, cs, bs, p, k, c):
  match l on nl op h:
    case 0n +on _ +op Tuple{Tuple{Tuple{+e1, +e2}, Tuple{a, Tuple{b, d}}}, ro}:
      (echo(N.Turn{g, q, s, r, e, wd}, 1n, zs, ys, id, o, fs, 0n, pt, es, S.Said.ids(ss), bs, bs, N.Prog.two(g), N.Cells.notes(cs), N.Other(r), on, hb, e1, e2, nh, nt, op), (Inr{((a, (b, d)), ro)}, Inr{(id, e1)}))
    case 1n++j +on +nl +op Tuple{+v, Tuple{vw, Tuple{ep, Tuple{fu, Tuple{Tuple{Tuple{+e1, +e2}, Tuple{a, Tuple{b, d}}}, pc}}}}}:
      (v, (vw, Inr{(ep, (fu, (echo(N.Turn{g, q, s, r, e, wd}, 2n+j, zs, ys, id, o, fs, 1n+j, pt, es, S.Said.ids(ss), bs, v, N.Prog.two(g), N.Cells.notes(cs), N.Other(r), on, hb, e1, e2, nh, nt, op), (Inr{Inl{(a, (b, d))}},
        piece.busy(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), 1n+j), g, e, j, cs, bs, v, p, k, c, nl, pc)))))}))

# The state
# ---------

def once.owns(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(a)), S.Said.ids(N.All.said(a))))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      x

def once.lanes(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.lanes(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def once.tops(+t: S.Task, +more: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{Con{t, more}, ss, ck})) -> Gc.And(S.Tasks.lead(Con{t, more}), S.Tasks.help(more)):
  match h:
    case Tuple{a, Tuple{b, _}}:
      (a, b)

# the clause of the open offers, and that the own record is a note
def Facts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Opens.now(N.Tasks.open(ts), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(ts), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cs)))

def facts(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, m, p, k, c)) ->
  Facts(g, q, s, r, e, wd, l, ts, ss, ck, cs, bs):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, n}, Tuple{o, _}}}, _}}}:
      (o, n)

def noted(+zs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +notes: Re.Spots(), n: N.Noted(N.Numbers(S.All{Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys), ss, ck}), notes)) -> Gc.Spots.has(notes, id, S.Record.words()):
  +w = {Work(id, o, fs, l, p, es) : S.Task}
  Fw.noted.at(N.Numbers(S.All{Al.Tasks.at(zs, w, ys), ss, ck}), notes, id, n, Gu.owned(zs, id, o, fs, S.Hand.runs{l}, p, es, ys, List.append(&2, Nat, S.Tasks.wants(Al.Tasks.at(zs, w, ys)), S.Said.ids(ss))))

def bank(b: U32, h: S.Yes(U32.is_lt(b, 2))) -> {Bool.or(U32.is_eq(N.Other(b), 0), U32.is_eq(N.Other(b), 1)) == True{} : Bool}:
  Ac.bit(b, q => {Bool.or(U32.is_eq(N.Other(q), 0), U32.is_eq(N.Other(q), 1)) == True{} : Bool}, h, {==}, {==})

def own.of(+t0: S.Task, +l: Nat, +more: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: Gc.And(S.Tasks.lead(Con{t0, more}), S.Tasks.help(more)), +n: No(S.Nats.has(S.Tasks.lanes(Con{t0, more}), l)), pk: Parked(l, i, t, said, cs, bs, t0)) ->
  Fs.Tasks.own(Con{t0, more}, i, l, t, said, cs, bs):
  match h:
    case Tuple{a, b}:
      own.tasks(t0, l, more, i, t, said, cs, bs, a, b, n, pk)

# LEMMA
def quits.with(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Bef(t, xs, Work(id, o, fs, l, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Aft(t, xs, ys), ss, ck}), dm: N.Done.mode(Bef(t, xs, Work(id, o, fs, l, pt, es), ys), G.Mode.many()), hb: S.Yes(U32.is_lt(r, 2)),
  pk: Parked(l, i, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, t), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Slot(l, g, e, N.Other(r), id, cs, bs, p, k, c), +h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Bef(t, xs, Work(id, o, fs, l, pt, es), ys), ss, ck}, cs, bs, G.Mode.many(), p, k, c)) ->
  Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Aft(t, xs, ys), ss, ck}, bs, cs):
  +w = {Work(id, o, fs, l, pt, es) : S.Task}
  +zs = {Con{t, xs} : Tasks()}
  +us = {Aft(t, xs, ys) : Tasks()}
  +more = {List.append(&2, S.Task, xs, ys) : Tasks()}
  +fa = facts(i, g, q, s, r, e, wd, l, w0, Bef(t, xs, w, ys), ss, ck, cs, bs, G.Mode.many(), p, k, c, h)
  +op = Lo.fst(N.Opens.now(N.Tasks.open(Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +no = Lo.snd(N.Opens.now(N.Tasks.open(Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +nl = no.lane(zs, ys, id, o, fs, l, pt, es, once.lanes(S.All{Bef(t, xs, w, ys), ss, ck}, oa))
  Fs.fewer.with(i, g, q, s, r, e, wd, l, w0, Bef(t, xs, w, ys), us, ss, ck, cs, bs, p, k, c, less(t, xs, ys, id, o, fs, l, pt, es, ss, ck, G.Mode.many(), dm, ob),
    own.of(t, l, more, ss, ck, i, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, once.tops(t, more, ss, ck, ob), nl, pk),
    slot(l, g, q, s, r, e, wd, zs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, once.owns(S.All{Bef(t, xs, w, ys), ss, ck}, oa), bank(r, hb), nl, nh, noted(zs, ys, id, o, fs, l, pt, es, ss, ck, N.Cells.notes(cs), no), op, so), h)

def quits(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Bef(t, xs, Work(id, o, fs, l, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Aft(t, xs, ys), ss, ck}), dm: N.Done.mode(Bef(t, xs, Work(id, o, fs, l, pt, es), ys), G.Mode.many()), hb: S.Yes(U32.is_lt(r, 2)),
  pk: Parked(l, i, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, t), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Slot(l, g, e, N.Other(r), id, cs, bs, p, k, c), +h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Bef(t, xs, Work(id, o, fs, l, pt, es), ys), ss, ck}, cs, bs, G.Mode.many(), p, k, c)) ->
  L.Open.on.far(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Aft(t, xs, ys), ss, ck}, bs):
  (cs, quits.with(i, g, q, s, r, e, wd, l, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, oa, ob, dm, hb, pk, nh, so, h))

# When the first lane has begun an epoch
# --------------------------------------

def facts.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, p, k, c)) ->
  Facts(g, q, s, r, e, wd, l, ts, ss, ck, cs, bs):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, n}, Tuple{o, _}}}, _}}}:
      (o, n)

def done.zero(t: S.Task, +more: Tasks()) -> N.Done.mode(Con{t, more}, G.Mode.none()):
  match t:
    case S.Task{_, _, S.Point.call{Ss.Call.done{_}}, _}:
      Inl{{==}}
    case S.Task{_, _, S.Point.call{Ss.Call.block{_, _, _, _}}, _}:
      Unit{}
    case S.Task{_, _, S.Point.call{Ss.Call.eval{_, _}}, _}:
      Unit{}
    case S.Task{_, _, S.Point.call{Ss.Call.apply{_, _, _, _}}, _}:
      Unit{}
    case S.Task{_, _, S.Point.call{Ss.Call.call{_, _, _, _, _}}, _}:
      Unit{}
    case S.Task{_, _, S.Point.waits{_, _, _, _}, _}:
      Unit{}

def less.off(+t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, on: S.All.once(S.All{Aft(t, xs, ys), ss, ck})) -> Fs.Less(Bef(t, xs, Work(id, o, fs, l, p, es), ys), Aft(t, xs, ys), ss, ck, l, G.Mode.none()):
  +w = {Work(id, o, fs, l, p, es) : S.Task}
  +zs = {Con{t, xs} : Tasks()}
  ((Ft.buts(zs, id, o, fs, l, p, es, ys), Ft.few(zs, w, ys)), (Ft.numbers(zs, w, ys, ss, ck), (Ft.lefts(zs, id, o, fs, l, p, es, ys), (done.zero(t, List.append(&2, S.Task, xs, ys)), on))))

def rest.once(+l: Nat, +t: S.Task, +more: Tasks(), n: No(S.Nats.has(S.Tasks.lanes(Con{t, more}), l))) -> No(S.Nats.has(S.Tasks.lanes(more), l)):
  match t n:
    case S.Task{_, S.Hand.runs{+k}, _, _} n:
      K.p2.snd(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(more), l)), or.two(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(more), l), n))
    case S.Task{_, S.Hand.leaves{+k}, _, _} n:
      K.p2.snd(No(Nat.is_eq(l, k)), No(S.Nats.has(S.Tasks.lanes(more), l)), or.two(Nat.is_eq(l, k), S.Nats.has(S.Tasks.lanes(more), l), n))
    case S.Task{_, S.Hand.parks{}, _, _} n:
      n
    case S.Task{_, S.Hand.left{}, _, _} n:
      n

# LEMMA: for another lane than the first one
def quits.off.with(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Bef(t, xs, Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Aft(t, xs, ys), ss, ck}), hb: S.Yes(U32.is_lt(r, 2)), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Slot(1n+j, g, e, N.Other(r), id, cs, bs, p, k, c),
  +h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Bef(t, xs, Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Aft(t, xs, ys), ss, ck}, bs, cs):
  +l = {1n+j : Nat}
  +w = {Work(id, o, fs, 1n+j, pt, es) : S.Task}
  +zs = {Con{t, xs} : Tasks()}
  +more = {List.append(&2, S.Task, xs, ys) : Tasks()}
  +fa = facts.off(i, g, q, s, r, e, wd, 1n+j, w0, Bef(t, xs, w, ys), ss, ck, cs, bs, p, k, c, h)
  +op = Lo.fst(N.Opens.now(N.Tasks.open(Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +no = Lo.snd(N.Opens.now(N.Tasks.open(Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +nl = no.lane(zs, ys, id, o, fs, 1n+j, pt, es, once.lanes(S.All{Bef(t, xs, w, ys), ss, ck}, oa))
  Fs.fewer.off.with(i, g, q, s, r, e, wd, j, w0, t, Al.Tasks.at(xs, w, ys), more, ss, ck, cs, bs, p, k, c, less.off(t, xs, ys, id, o, fs, 1n+j, pt, es, ss, ck, ob), Ft.buts(xs, id, o, fs, 1n+j, pt, es, ys),
    none.own(more, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, Lo.snd(S.Tasks.lead(Con{t, more}), S.Tasks.help(more), once.tops(t, more, ss, ck, ob)), rest.once(1n+j, t, more, nl)),
    slot(1n+j, g, q, s, r, e, wd, zs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, once.owns(S.All{Bef(t, xs, w, ys), ss, ck}, oa), bank(r, hb), nl, nh, noted(zs, ys, id, o, fs, 1n+j, pt, es, ss, ck, N.Cells.notes(cs), no), op, so), h)

def quits.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Bef(t, xs, Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Aft(t, xs, ys), ss, ck}), hb: S.Yes(U32.is_lt(r, 2)), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Slot(1n+j, g, e, N.Other(r), id, cs, bs, p, k, c),
  +h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Bef(t, xs, Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}, cs, bs, p, k, c)) -> L.Open.off.far(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Aft(t, xs, ys), ss, ck}, bs):
  (cs, quits.off.with(i, g, q, s, r, e, wd, j, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, oa, ob, hb, nh, so, h))
