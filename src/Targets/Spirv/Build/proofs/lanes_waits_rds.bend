import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_counted_proof.bend as Cp
import ./lanes_heard.bend as He
import ./lanes_left_found.bend as Lf
import ./lanes_left_records.bend as Rc
import ./lanes_left_state.bend as Lt
import ./lanes_left_which.bend as Lh
import ./lanes_lists.bend as Ls
import ./lanes_make_numbers.bend as Mn
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_rest.bend as Re
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_ready.bend as Wr

# The new results of a lane that waits on
# =======================================
#
# The lane waits for an offer that has no result. Its pass sets the word of its results as Readies of ../../Machine/proofs/decide_text.bend. LEMMA rds: this word is right for each task that the lane leaves (Rds of ./lanes_ready_moved.bend).

def Ids() -> Data:
  List<&2, Nat>

def Es() -> Data:
  List<&2, S.Entry>

# The entries of a task are wanted
# --------------------------------

def subs.right(xs: Ids(), +ps: Ids(), +ys: Ids(), h: Cp.Subs(xs, ys)) -> Cp.Subs(xs, List.append(&2, Nat, ps, ys)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, b}:
      (Tb.has.right(ps, ys, x, a), subs.right(rest, ps, ys, b))

def subs.left(xs: Ids(), +ys: Ids(), +zs: Ids(), h: Cp.Subs(xs, ys)) -> Cp.Subs(xs, List.append(&2, Nat, ys, zs)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, b}:
      (Tb.has.left(ys, zs, x, a), subs.left(rest, ys, zs, b))

def wants(ts: Re.Tasks(), +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: Es(), i: N.Task.in(ts, S.Task{own, h, p, es})) -> Cp.Subs(S.Entries.ids(es), S.Tasks.wants(ts)):
  match ts i:
    case Nil{} i:
      Empty.absurd(Cp.Subs(S.Entries.ids(es), Nil{}), i)
    case Con{+t, +rest} Inl{+e}:
      %Equal.sym(S.Task, t, S.Task{own, h, p, es}, e) : Cp.Subs(S.Entries.ids(es), S.Tasks.wants(Con{_, rest}))
      subs.right(S.Entries.ids(es), S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), subs.left(S.Entries.ids(es), S.Entries.ids(es), S.Tasks.wants(rest), Cp.subs(S.Entries.ids(es))))
    case Con{S.Task{+ow, +hd, +q, +ens}, +rest} Inr{+a}:
      subs.right(S.Entries.ids(es), S.Point.ids(q), List.append(&2, Nat, S.Entries.ids(ens), S.Tasks.wants(rest)), subs.right(S.Entries.ids(es), S.Entries.ids(ens), S.Tasks.wants(rest), wants(rest, own, h, p, es, a)))

# The offer that it waits for
# ---------------------------

# the words of the lane: it has 1 + j entries, and the last one is the offer id, without a result
def Place(+bs: Mm.Buffers, +two: Nat, +l: Nat, +j: Nat, +id: Nat) -> Data:
  Gc.And(Bt.Slot.is(bs, two, l, 20n, Gr.U(1n+j)), Gc.And(Bt.Slot.is(bs, two, l, Mk.Rec(j), S.Bytes(id)), Gc.Le(1n+j, 8n)))

def place(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +notes: List<&2, Gc.Spot>, +j: Nat, +id: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: Lf.Left(bs, v, two, notes, j, id)) -> Place(bs, two, l, j, id):
  match h:
    case Tuple{Tuple{+h8, _}, Tuple{Tuple{+a20, _}, Tuple{+hi, _}}}:
      (Mk.link.of(bs, l, two, v, 20n, 20, Gr.U(1n+j), sm, vw, {==}, a20), (Mk.link.of(bs, l, two, v, Mk.Rec(j), Gr.U(Mk.Rec(j)), S.Bytes(id), sm, vw, {==}, hi), h8))

def far(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Gc.Le(1n+j, U32.to_nat(65535)):
  K.le.trans(1n+j, 8n, U32.to_nat(65535), h, {==})

def same.at(+j: Nat, +m: Nat, +hj: Gc.Le(1n+j, 8n), +hm: Gc.Le(1n+m, 8n), +e: {Gr.U(1n+j) == Gr.U(1n+m) : U32}) -> {j == m : Nat}:
  K.succ.inj(j, m, Equal.trans(Nat, 1n+j, U32.to_nat(Gr.U(1n+j)), 1n+m, Equal.sym(Nat, U32.to_nat(Gr.U(1n+j)), 1n+j, Mn.small.to(1n+j, far(j, hj))), Equal.trans(Nat, U32.to_nat(Gr.U(1n+j)), U32.to_nat(Gr.U(1n+m)), 1n+m, Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(1n+j), Gr.U(1n+m), e), Mn.small.to(1n+m, far(m, hm)))))

# two lists of words at one place
def same(+bs: Mm.Buffers, +two: Nat, +l: Nat, +j: Nat, +id: Nat, +m: Nat, +d: Nat, h: Place(bs, two, l, j, id), g: Place(bs, two, l, m, d)) -> Gc.And({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32}):
  match h g:
    case Tuple{+a, Tuple{+b, +c}} Tuple{+x, Tuple{+y, +z}}:
      +e = {same.at(j, m, c, z, Wr.one(bs, two, l, 20n, Gr.U(1n+j), Gr.U(1n+m), a, x)) : {j == m : Nat}}
      (e, Wr.one(bs, two, l, Mk.Rec(m), S.Bytes(id), S.Bytes(d), (%e : Bt.Slot.is(bs, two, l, Mk.Rec(_), S.Bytes(id)); b), y))

def silent(b: Bool, +bs: Mm.Buffers, +id: Nat, h: S.Note.is(bs, id, U32.add(2, Me.Bit(b)), 0)) -> Wr.Silent(b, bs, id):
  match b h:
    case False{} h:
      %Sn.note(id, 2n) : {Me.Read(bs, 1, _) == Some{0} : Maybe<&2, U32>}
      h
    case True{} h:
      %Sn.note(id, 3n) : {Me.Read(bs, 1, _) == Some{0} : Maybe<&2, U32>}
      h

def silent.at(+b: Bool, +bs: Mm.Buffers, +id: Nat, +d: Nat, +e: {S.Bytes(id) == S.Bytes(d) : U32}, +n: Mn.Near(id), +m: Mn.Near(d), +h: Wr.Silent(b, bs, id)) -> Wr.Silent(b, bs, d):
  +w = {Equal.trans(U32, Gr.U(Sn.At(id, Sn.Told.at(b))), U32.add(O.Right(S.Bytes(id), 2n), U32.add(2, Me.Bit(b))), Gr.U(Sn.At(d, Sn.Told.at(b))), Equal.sym(U32, U32.add(O.Right(S.Bytes(id), 2n), U32.add(2, Me.Bit(b))), Gr.U(Sn.At(id, Sn.Told.at(b))), Sn.told(b, id, n)),
    (%Equal.sym(U32, S.Bytes(id), S.Bytes(d), e) : {U32.add(O.Right(_, 2n), U32.add(2, Me.Bit(b))) == Gr.U(Sn.At(d, Sn.Told.at(b))) : U32}; Sn.told(b, d, m))) : {Gr.U(Sn.At(id, Sn.Told.at(b))) == Gr.U(Sn.At(d, Sn.Told.at(b))) : U32}}
  %w : {Me.Read(bs, 1, _) == Some{0} : Maybe<&2, U32>}
  h

# a note is near
def near(cs: S.Cells, +y: Rt.Layout, +a: S.All, +bs: Mm.Buffers, +id: Nat, h: Cp.Notes(a, cs, y, bs), +i: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words())) -> Mn.Near(id):
  match cs h i:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{Tuple{_, Tuple{+n, Tuple{+e, w}}}, Tuple{+m, Tuple{+f, wh}}}} +i:
      Cp.less.near(id, Cp.near.size(id, n, m, bs, notes, e, f, wh, Cp.middle(shown, notes, S.Spaces.spans(ss, y), U32.to_nat(U32.shrn(n, 1n)), Ls.within.app(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), 0n, U32.to_nat(U32.shrn(n, 1n)), w)), i))

# The word of one task
# --------------------

# what the lane found. v: its slice, id: the offer, rd: the results before the pass
def Found(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Data:
  Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, l, two, v)), Gc.And(Place(bs, two, l, j, id), Gc.And(Gc.And(Mn.Near(id), Wr.Silent(b, bs, id)), Wr.Tolds(v, two, bs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))

def Results(+two: Nat, +j: Nat, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> U32:
  D.Readies(8n, 0n, Wr.Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(1n+j), Tk.Val(v, two, G.At.ready()))

# m: the number of the entries of the task, and its own work
def word(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +es: Es(), +d: Nat, +vs: Ids(), +rs: U32, +nd: Mn.Near(d), +g: Place(bs, two, l, 1n+He.Len(es), d), +ho: Bt.Slot.is(bs, two, l, 65n, 3), +hs: Mk.Held(es, 1n, bs, two, l), +kn: Sn.Knowns(es, bs, vs), +lk: Bt.Slot.is(bs, two, l, 103n, rs), +rn: N.Ready.now(rs, 1n, es, vs), h: Found(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7)) -> N.Ready.now(Results(two, j, v, v0, v1, v2, v3, v4, v5, v6, v7), 1n, es, vs):
  match g h:
    case Tuple{+g0, Tuple{+g1, +g2}} Tuple{Tuple{+sm, +vw}, Tuple{+p, Tuple{Tuple{+ni, +si}, +t}}}:
      +m = {1n+He.Len(es) : Nat}
      +q = {same(bs, two, l, j, id, m, d, p, (g0, (g1, g2))) : Gc.And({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32})}
      +ej = K.p2.fst({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32}, q)
      +ei = K.p2.snd({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32}, q)
      +er = {Wr.one(bs, two, l, 103n, rs, Tk.Val(v, two, G.At.ready()), lk, Wr.slot(bs, two, l, v, 103n, {==}, sm, vw)) : {rs == Tk.Val(v, two, G.At.ready()) : U32}}
      %Equal.sym(Nat, j, m, ej) : N.Ready.now(Results(two, _, v, v0, v1, v2, v3, v4, v5, v6, v7), 1n, es, vs)
      Wr.now(es, m, d, bs, two, l, v, b, vs, Tk.Val(v, two, G.At.ready()), v0, v1, v2, v3, v4, v5, v6, v7, Equal.trans(Nat, Nat.add(He.Len(es), 1n), 1n+Nat.add(He.Len(es), 0n), m, K.add.succ(He.Len(es), 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(He.Len(es), 0n), He.Len(es), K.add.zero(He.Len(es)))), g2, sm, vw,
        (g1, (nd, silent.at(b, bs, id, d, ei, ni, nd, si))), ho, hs, kn, (%ej : Wr.Tolds(v, two, bs, b, Gr.U(1n+_), v0, v1, v2, v3, v4, v5, v6, v7); t), (%er : N.Ready.now(_, 1n, es, vs); rn))

# what the state says of all tasks
def State(+a: S.All, +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(Cp.Notes(a, cs, N.Prog.layout(g), bs), N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), bs))

# the words of the task in the slice u
def Places(+bs: Mm.Buffers, +two: Nat, +l: Nat, +es: Es(), +d: Nat) -> Data:
  Gc.And(Place(bs, two, l, 1n+He.Len(es), d), Gc.And(Bt.Slot.is(bs, two, l, 65n, 3), Mk.Held(es, 1n, bs, two, l)))

def own.phase(+bs: Mm.Buffers, +two: Nat, +l: Nat, +es: Es(), +d: Nat, h: Places(bs, two, l, es, d)) -> Bt.Slot.is(bs, two, l, 65n, 3):
  (_, (a, _)) = h
  a

def held(+bs: Mm.Buffers, +two: Nat, +l: Nat, +es: Es(), +d: Nat, h: Places(bs, two, l, es, d)) -> Mk.Held(es, 1n, bs, two, l):
  (_, (_, a)) = h
  a

def places(+bs: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, w: S.Own, +es: Es(), +d: Nat, +sm: Sw.Small(two), +uw: S.View.of(bs, l, two, u),
  h: Gc.And(S.Link.is(u, two, 17, 4), Gc.And(Gc.And(S.Link.is(u, two, 20, Gr.U(2n+List.length(&2, S.Entry, es))), S.Link.is(u, two, 44, Gr.U(2n+List.length(&2, S.Entry, es)))), N.Waits.at(u, two, Some{w}, es, d)))) -> Places(bs, two, l, es, d):
  match w h:
    case S.Own{_, _, _} Tuple{_, Tuple{Tuple{+a20, _}, Tuple{Tuple{+h8, _}, Tuple{Tuple{_, Tuple{+w65, _}}, Tuple{+of, Tuple{+hi, _}}}}}}:
      ((Mk.link.of(bs, l, two, u, 20n, 20, Gr.U(2n+He.Len(es)), sm, uw, {==}, a20), (Mk.link.of(bs, l, two, u, Mk.Rec(1n+He.Len(es)), Gr.U(Mk.Rec(1n+He.Len(es))), S.Bytes(d), sm, uw, {==}, hi), h8)),
        (Mk.link.of(bs, l, two, u, 65n, 65, 3, sm, uw, {==}, w65), Mk.held.of(es, 1n, 66, bs, l, two, u, sm, uw, {==}, of)))

def leaves(+g: N.Prog, +b1: Bool, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, own: Maybe<&2, S.Own>, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +d: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(),
  +st: State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es}), h: N.Task.leaves(g, Me.Bit(b1), e, S.Said.ids(N.All.said(a)), cs, bs, S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es})) ->
    N.Ready.now(Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Own.count(own), es, S.Said.ids(N.All.said(a))):
  match own st fo i h:
    case None{} _ _ _ Tuple{_, Tuple{_, Tuple{+u, Tuple{_, Tuple{_, Tuple{Tuple{+la, _}, _}}}}}}:
      Empty.absurd(N.Ready.now(Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), 0n, es, S.Said.ids(N.All.said(a))), Lt.no.own(cs, u, Me.Bit(b1), l, d, o, r, fs, es, la))
    case Some{S.Own{+i1, +o1, +f1}} Tuple{+nt, +qu} Tuple{Tuple{+sm, +vw}, +fr} +i Tuple{Tuple{+re, +ne}, Tuple{+rr, Tuple{+u, Tuple{+uw, Tuple{Tuple{_, Tuple{+rs, Tuple{+lk, +rn}}}, Tuple{_, Tuple{+s, Tuple{_, +ll}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +w = {S.Own{i1, o1, f1} : S.Own}
      +pa = {places(bs, two, l, u, w, es, d, sm, uw, Lt.lane(g, l, w, es, r, fs, d, cs, s, u, ll)) : Places(bs, two, l, es, d)}
      +hw = Rc.wants(N.All.tasks(a), Some{w}, S.Hand.leaves{l}, d, o, r, fs, es, i)
      word(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7, es, d, S.Said.ids(N.All.said(a)), rs, Cp.less.near(d, Cp.near(a, cs, N.Prog.layout(g), bs, d, nt, Cp.number.wants(a, d, hw))),
        K.p2.fst(Place(bs, two, l, 1n+He.Len(es), d), Gc.And(Bt.Slot.is(bs, two, l, 65n, 3), Mk.Held(es, 1n, bs, two, l)), pa), own.phase(bs, two, l, es, d, pa), held(bs, two, l, es, d, pa),
        Sn.knowns(es, a, cs, N.Prog.layout(g), bs, S.Said.ids(N.All.said(a)), nt, qu, wants(N.All.tasks(a), Some{w}, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es, i)),
        Mk.link.of(bs, l, two, u, 103n, G.At.ready(), rs, sm, uw, {==}, lk), rn, ((sm, vw), fr))

def one(+g: N.Prog, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +t: S.Task, +st: State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), t), h: Lh.Leaving(t, g, e, S.Said.ids(N.All.said(a)), cs, bs, l)) -> Mv.Rd(t, Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a))):
  match h:
    case Tuple{+b1, Tuple{+own, Tuple{+d, Tuple{+o, Tuple{+r, Tuple{+fs, Tuple{+es, Tuple{+ez, +x}}}}}}}}:
      +z = {S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es} : S.Task}
      %Equal.sym(S.Task, t, z, ez) : Mv.Rd(_, Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)))
      leaves(g, b1, e, a, cs, bs, own, l, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, d, o, r, fs, es, st, fo, (%ez : N.Task.in(N.All.tasks(a), _); i), x)

# Each task
# ---------

def All.in(us: Re.Tasks(), +ts: Re.Tasks()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(N.Task.in(ts, u), All.in(rest, ts))

def in.more(us: Re.Tasks(), +t: S.Task, +ts: Re.Tasks(), h: All.in(us, ts)) -> All.in(us, Con{t, ts}):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{a, b}:
      (Inr{a}, in.more(rest, t, ts, b))

def in.self(ts: Re.Tasks()) -> All.in(ts, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      (Inl{{==}}, in.more(rest, t, rest, in.self(rest)))

def in.rest(ts: Re.Tasks()) -> All.in(S.Tasks.rest(ts), ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      in.more(rest, t, rest, in.self(rest))

def in.part(+us: Re.Tasks(), +ts: Re.Tasks(), h: Lh.Part(us, ts)) -> All.in(us, ts):
  match h:
    case Inl{+e}:
      %e : All.in(us, _)
      in.self(us)
    case Inr{Tuple{+e, _}}:
      %Equal.sym(Re.Tasks(), us, S.Tasks.rest(ts), e) : All.in(_, ts)
      in.rest(ts)

def small(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, h: Found(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7)) -> Sw.Small(two):
  ((a, _), _) = h
  a

def at(z: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +t: S.Task, +sa: Lh.Says(bs, N.Prog.two(g), l), +st: State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), t),
  +ez: {S.Nats.has(S.Tasks.lanes([t]), l) == z : Bool}, h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, w}, n, S.Said.ids(N.All.said(a)), cs, bs, t)) -> Gc.Alt({S.Nats.has(S.Tasks.lanes([t]), l) == False{} : Bool}, Mv.Rd(t, Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)))):
  match z:
    case False{}:
      Inl{ez}
    case True{}:
      Inr{one(g, e, a, cs, bs, l, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, t, st, fo, i, Lh.task(ix, g, q, s, c, e, w, n, S.Said.ids(N.All.said(a)), cs, bs, l, small(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7, fo), sa, t, ez, h))}

# whose hand it is
def hand(h: S.Hand, +own: Maybe<&2, S.Own>, +p: S.Point, +es: Es(), +k: Nat, +rs: U32, +vs: Ids(), a: Gc.Alt({S.Nats.has(S.Tasks.lanes([S.Task{own, h, p, es}]), 1n+k) == False{} : Bool}, Mv.Rd(S.Task{own, h, p, es}, rs, vs))) -> Gc.Alt(S.Yes(Re.Hand.not(Re.Hand.lanes(h), 1n+k)), Mv.Rd(S.Task{own, h, p, es}, rs, vs)):
  match h a:
    case S.Hand.runs{+i} Inl{+e}:
      Inl{Mv.not.of(S.Nats.has([i], 1n+k), e)}
    case S.Hand.leaves{+i} Inl{+e}:
      Inl{Mv.not.of(S.Nats.has([i], 1n+k), e)}
    case S.Hand.left{} Inl{_}:
      Inl{{==}}
    case S.Hand.parks{} Inl{+e}:
      Inl{{==}}
    case _ Inr{+x}:
      Inr{x}

# LEMMA. 1 + k: the lane
def rds(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +k: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +st: State(a, g, cs, bs), +fo: Found(N.Prog.two(g), 1n+k, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), i: All.in(ts, N.All.tasks(a)),
  h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(c), e, w}, n, S.Said.ids(N.All.said(a)), cs, bs)) -> Mv.Rds(ts, 1n+k, Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a))):
  match ts i h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{+i1, i2} Tuple{x, more}:
      +t = {S.Task{own, hd, p, es} : S.Task}
      (hand(hd, own, p, es, k, Results(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)), at(S.Nats.has(S.Tasks.lanes([t]), 1n+k), ix, g, q, s, c, e, w, n, a, cs, bs, 1n+k, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, t, sa, st, fo, i1, {==}, x)), rds(rest, ix, g, q, s, c, e, w, n, a, cs, bs, k, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, sa, st, fo, i2, more))
