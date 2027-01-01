# What the boards take from a lane whose work nobody needs
# =======================================================
#
# LEMMA takes: at most the offers that are open (Le), and where they lie (Rows of ./lanes_works_board.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boards.bend as Bs
import ./lanes_counted.bend as Cn
import ./lanes_ended_after.bend as Af
import ./lanes_inside_find.bend as If
import ./lanes_left_boards.bend as Lbo
import ./lanes_left_case.bend as Ca
import ./lanes_left_shared.bend as Sh
import ./lanes_lists.bend as Ls
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_open.bend as Of
import ./lanes_quits_state.bend as Q
import ./lanes_rest.bend as Re
import ./lanes_room_task.bend as Rt
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_works_board.bend as Wb

def Xs() -> Data:
  List<&2, U32>

def Ts() -> Data:
  Re.Tasks()

def Es() -> Data:
  List<&2, S.Entry>

def Ns() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The offers of the lane are those of its task
# --------------------------------------------

def nil.r(xs: Ns()) -> {List.append(&2, Nat, xs, Nil{}) == xs : Ns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Ns(), Ns(), z => Con{x, z}, List.append(&2, Nat, rest, Nil{}), rest, nil.r(rest))

def one(u: S.Task, +rest: Ts(), +l: Nat, h: No(S.Nats.has(S.Tasks.lanes(Con{u, rest}), l))) -> Gc.And({S.Task.offers(u, l) == Nil{} : Ns()}, No(S.Nats.has(S.Tasks.lanes(rest), l))):
  match u h:
    case S.Task{+own, S.Hand.runs{+m}, +p, +es} h:
      +q = {Af.split(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h) : Gc.And(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)))}
      (Bs.offers.runs(m, l, es, Lo.fst(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), q)), Lo.snd(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), q))
    case S.Task{+own, S.Hand.parks{}, +p, +es} h:
      ({==}, h)
    case S.Task{+own, S.Hand.leaves{+m}, +p, +es} h:
      ({==}, Lo.snd(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), Af.split(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h)))
    case S.Task{+own, S.Hand.left{}, +p, +es} h:
      ({==}, h)

def both(+a: Ns(), +a2: Ns(), +b: Ns(), +b2: Ns(), +e: {a == a2 : Ns()}, +f: {b == b2 : Ns()}) -> {List.append(&2, Nat, a, b) == List.append(&2, Nat, a2, b2) : Ns()}:
  %e : {List.append(&2, Nat, a, b) == List.append(&2, Nat, _, b2) : Ns()}
  %f : {List.append(&2, Nat, a, b) == List.append(&2, Nat, a, _) : Ns()}
  {==}

def at(xs: Ts(), +ys: Ts(), +l: Nat, +own: S.Own, +cx: Ss.Call, +es: Es(), h: No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, xs, ys)), l))) -> {S.Tasks.offers(List.append(&2, S.Task, xs, Con{Rt.Work(own, l, cx, es), ys}), l) == S.Entries.open(es) : Ns()}:
  match xs h:
    case Nil{} +h:
      Equal.trans(Ns(), List.append(&2, Nat, Bool.pick(Ns(), Nat.is_eq(l, l), S.Entries.open(es), Nil{}), S.Tasks.offers(ys, l)), List.append(&2, Nat, S.Entries.open(es), Nil{}), S.Entries.open(es),
        both(Bool.pick(Ns(), Nat.is_eq(l, l), S.Entries.open(es), Nil{}), S.Entries.open(es), S.Tasks.offers(ys, l), Nil{}, Equal.cong(Bool, Ns(), z => Bool.pick(Ns(), z, S.Entries.open(es), Nil{}), Nat.is_eq(l, l), True{}, K.eq.refl(l)), Bs.offers.none(ys, l, h)), nil.r(S.Entries.open(es)))
    case Con{+u, +rest} +h:
      +q = {one(u, List.append(&2, S.Task, rest, ys), l, h) : Gc.And({S.Task.offers(u, l) == Nil{} : Ns()}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), l)))}
      both(S.Task.offers(u, l), Nil{}, S.Tasks.offers(List.append(&2, S.Task, rest, Con{Rt.Work(own, l, cx, es), ys}), l), S.Entries.open(es), Lo.fst({S.Task.offers(u, l) == Nil{} : Ns()}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), l)), q),
        at(rest, ys, l, own, cx, es, Lo.snd({S.Task.offers(u, l) == Nil{} : Ns()}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), l)), q)))

# LEMMA. a: the state
def offers(a: S.All, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es(), +on: S.All.once(a), +e: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}) -> {S.Tasks.offers(N.All.tasks(a), 1n+k) == S.Entries.open(es) : Ns()}:
  match a on e:
    case S.All{+ts, +ss, +ck} +on +e:
      +o1 = {(%e : {S.Nats.once(S.Tasks.lanes(_)) == True{} : Bool}; Q.once.lanes(S.All{ts, ss, ck}, on)) : {S.Nats.once(S.Tasks.lanes(Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys))) == True{} : Bool}}
      %Equal.sym(Ts(), ts, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), e) : {S.Tasks.offers(_, 1n+k) == S.Entries.open(es) : Ns()}
      at(Con{t, xs}, ys, 1n+k, S.Own{id, o, fs}, cx, es, Q.no.lane(Con{t, xs}, ys, id, o, fs, 1n+k, S.Point.call{cx}, es, o1))

# How many the boards take
# ------------------------

def there(+x: U32, +e: U32, +ts: Ts(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +h: Lbo.At(bs, two, b, e, l, x), g: Bs.Lane(l, e, ts, bs, two, b)) -> Gc.Le(As.Open(x), List.length(&2, Nat, S.Tasks.offers(ts, l))):
  match g:
    case Tuple{+y, Tuple{+a, +s}}:
      %Lbo.at.one(bs, two, b, e, l, y, x, a, h) : Gc.Le(As.Open(_), List.length(&2, Nat, S.Tasks.offers(ts, l)))
      Wb.less.of(y, e, ts, bs, two, l, b, s)

def open.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: Ts(), +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Gc.Le(As.Open(Gr.Nth(l, xs)), List.length(&2, Nat, S.Tasks.offers(ts, l))):
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      there(Gr.Nth(l, xs), e, ts, bs, two, l, b, (%K.add.zero(l) : Lbo.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lbo.nth(xs, l, 0n, bs, two, b, e, sh, lt)), Bs.lane(l, e, ts, bs, two, b, f, Bs.at(w0, l, bs, two, Me.Bit(b), e, ts, bo, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lbo.past(xs, l, eq)) : Gc.Le(As.Open(_), List.length(&2, Nat, S.Tasks.offers(ts, l)))
      K.le.of_zero(List.length(&2, Nat, S.Tasks.offers(ts, l)))

def open(+xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: Ts(), sm: Sw.Small(two), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Gc.Le(As.Gives(xs, l), List.length(&2, Nat, S.Tasks.offers(ts, l))):
  match sm:
    case Tuple{+f, _}:
      K.le.trans(As.Gives(xs, l), As.Open(Gr.Nth(l, xs)), List.length(&2, Nat, S.Tasks.offers(ts, l)), Of.min.l(As.Open(Gr.Nth(l, xs)), Nat.sub(As.Frees(xs), As.Opens(As.First(l, xs)))), open.if(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, w0, bs, two, b, e, ts, {==}, f, le, bo, sh))

def min.r(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

# what the boards take: gv offers of the lane l with the entries es. u: what the lane sees
def In(+two: Nat, +b: Bool, +es: Es(), +gv: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.Le(gv, List.length(&2, Nat, S.Entries.open(es))), Wb.Rows(gv, u, two, b))

def Taken(+two: Nat, +l: Nat, +b: Bool, +cs: Mm.Buffers, +es: Es(), +gv: Nat) -> Data:
  Gc.And(Gc.Le(gv, List.length(&2, Nat, S.Entries.open(es))), Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Wb.Rows(gv, u, two, b))))

def bit(c: Bool) -> {U32.is_eq(N.Other(Me.Bit(c)), 1) == Bool.not(c) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def turn(c: Bool) -> {N.Other(Me.Bit(c)) == Me.Bit(Bool.not(c)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def from.read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +ts: Ts(), +cs: Mm.Buffers, +es: Es(), +xv: Xs(), +hw: Gc.Le(2n+k, wd), +sm: Sw.Small(N.Prog.two(g)), +u: Mm.Buffers, +uw: S.View.of(cs, 1n+k, N.Prog.two(g), u), +eo: {S.Tasks.offers(ts, 1n+k) == S.Entries.open(es) : Ns()}, +n: Nat, +en: {Nat.sub(wd, 1n+k) == 1n+n : Nat}, xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), h: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, ts, cs)) -> In(N.Prog.two(g), Bool.not(c), es, As.Gives(xv, 1n+k), u):
  match xb h:
    case Tuple{+sh, +ln} Tuple{+li, Tuple{_, Tuple{+ts0, Tuple{+bo, +of}}}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +b = Bool.not(c)
      +s1 = {(%bit(c) : Bt.Shown(xv, 0n, cs, two, _, e); sh) : Bt.Shown(xv, 0n, cs, two, Bool.not(c), e)}
      +l1 = {(%turn(c) : N.Lines(Nat.sub(w0, 1n+k), 1n+k, cs, two, _, e); li) : N.Lines(Nat.sub(w0, 1n+k), 1n+k, cs, two, Me.Bit(Bool.not(c)), e)}
      +b1 = {(%turn(c) : N.Boards.now(w0, cs, two, _, e, ts0); bo) : N.Boards.now(w0, cs, two, Me.Bit(Bool.not(c)), e, ts0)}
      +le = {(%Equal.sym(Nat, Ls.Len(xv), Nat.min(wd, w0), ln) : Gc.Le(_, w0); min.r(wd, w0)) : Gc.Le(List.length(&2, U32, xv), w0)}
      +eq = {Equal.trans(Ns(), S.Tasks.offers(ts0, l), S.Tasks.offers(ts, l), S.Entries.open(es), Sh.same.first(n, k, wd, ts0, ts, en, of), eo) : {S.Tasks.offers(ts0, l) == S.Entries.open(es) : Ns()}}
      ((%eq : Gc.Le(As.Gives(xv, 1n+k), List.length(&2, Nat, _)); open(xv, l, w0, cs, two, Bool.not(c), e, ts0, sm, le, b1, s1)), Wb.rows(xv, l, w0, cs, two, Bool.not(c), e, u, sm, uw, le, s1, l1))

def room.of(k: Nat, wd: Nat, h: Gc.Le(1n+k, wd)) -> Hp.Ex(Nat, n => {Nat.sub(wd, k) == 1n+n : Nat}):
  match k wd h:
    case 0n 0n h:
      K.ff(Hp.Ex(Nat, n => {Nat.sub(0n, 0n) == 1n+n : Nat}), h)
    case 0n 1n+(+p) _:
      (p, {==})
    case 1n+(+k) 0n h:
      K.ff(Hp.Ex(Nat, n => {Nat.sub(0n, 1n+k) == 1n+n : Nat}), h)
    case 1n+(+k) 1n+(+p) h:
      room.of(k, p, h)

def reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, N.All.tasks(a), cs):
  match b h:
    case True{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+r, _}, _}}}}}}:
      r
    case False{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+r, _}, _}}}}}:
      r

def wide(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Gc.Le(2n+k, wd):
  match h:
    case Tuple{Tuple{+a1, _}, _}:
      a1

def sized(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +hw: Gc.Le(2n+k, wd), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +sm: Sw.Small(N.Prog.two(g)), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +u: Mm.Buffers, +uw: S.View.of(cs, 1n+k, N.Prog.two(g), u), h: Hp.Ex(Nat, n => {Nat.sub(wd, 1n+k) == 1n+n : Nat})) -> In(N.Prog.two(g), Bool.not(c), es, As.Gives(xv, 1n+k), u):
  match h:
    case Tuple{+n, +en}:
      from.read(g, q, s, c, e, wd, k, w0, N.All.tasks(a), cs, es, xv, hw, sm, u, uw, offers(a, k, t, xs, ys, id, o, fs, cx, es, Af.once(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo), et), n, en, xb, reads(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo))

# LEMMA
def takes.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +sm: Sw.Small(N.Prog.two(g)), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +u: Mm.Buffers, +uw: S.View.of(cs, 1n+k, N.Prog.two(g), u)) -> In(N.Prog.two(g), Bool.not(c), es, As.Gives(xv, 1n+k), u):
  +hw = {wide(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, ho) : Gc.Le(2n+k, wd)}
  sized(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, hw, mo, sm, et, xb, u, uw, room.of(1n+k, wd, hw))

def out(+two: Nat, +l: Nat, +b: Bool, +cs: Mm.Buffers, +es: Es(), +gv: Nat, +u: Mm.Buffers, +uw: S.View.of(cs, l, two, u), h: In(two, b, es, gv, u)) -> Taken(two, l, b, cs, es, gv):
  match h:
    case Tuple{+a, +r}:
      (a, (u, (uw, r)))

# LEMMA
def takes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +sm: Sw.Small(N.Prog.two(g)), +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}, +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), wk: If.Works(1n+k, N.Prog.two(g), cs)) -> Taken(N.Prog.two(g), 1n+k, Bool.not(c), cs, es, As.Gives(xv, 1n+k)):
  match wk:
    case Tuple{+u, Tuple{+uw, _}}:
      out(N.Prog.two(g), 1n+k, Bool.not(c), cs, es, As.Gives(xv, 1n+k), u, uw, takes.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, ho, mo, sm, et, xb, u, uw))
