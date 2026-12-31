# X2: the memory of a free driver
# ===============================
#
# With the memory that the law asks for there is a limit that the session of the joined program stays in (LAW limit). From Me.book.need for the program of the book, with the answers that the session uses, and says of
# ../../../../Compiler/Select/proofs/join_turns.bend for the joined one. For who uses it: `at` gives the limits of the turn at hand, `state` those of each step in it. LAW fits: an input that starts a turn has fewer than 2^32 bytes.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Se3
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Naive/proofs/sessions.bend as Se
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/proofs/answers.bend as An
import ../../../../Compiler/proofs/core.bend as Co
import ../../../../Compiler/proofs/memory.bend as Me
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/better.bend as Be
import ../../../../Compiler/Select/proofs/join_ok.bend as Jo
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_turns.bend as Jt
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Select/proofs/spec.bend as Sl
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Link/spec.bend as Ls
import ../../Link/proofs/decode_prog.bend as Dp
import ../../proofs/layout_proof.bend as Lyt
import ../../proofs/modules.bend as Mo
import ../../spec.bend as Sp
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_four.bend as R
import ./lanes_x2.bend as X
import ./lanes_x2_one.bend as O

# The session with the answers that it uses
# -----------------------------------------

def Next(+rs: X.Bs(), +y: Fs.Turn, +p: Nat, +bs: S.Blocks(), +tr: Se3.Session.Trace, +l: Nat, +m: Nat) -> Data:
  Gc.And({Fs.Flow.turns(rs, y, p, bs) == Nu.Trace.end(tr) : Nt.End}, X.Live.next(rs, y, p, bs, l, m))

def le.l(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(Nat.max(a, b), c)) -> Gc.Le(a, c):
  Jo.le.trans(a, Nat.max(a, b), c, Jo.max.l(a, b), h)

def le.r(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(Nat.max(a, b), c)) -> Gc.Le(b, c):
  Jo.le.trans(b, Nat.max(a, b), c, Jo.max.r(a, b), h)

# what the next turns give, for the trace u after the request q
def Rest(+rest: X.Bs(), +y: Fs.Turn, +qs: X.Bs(), +p: Nat, +bs: S.Blocks(), +l: Nat, +m: Nat) -> Type:
  @+u: Se3.Session.Trace -> {qs == An.reqs(u) : X.Bs()} -> {Fs.Flow.turns(An.used(rest, qs), y, p, bs) == Nu.Trace.end(u) : Nt.End} -> Next(rest, y, p, bs, u, l, m)

def next.after(+q: T.Bytes(), +f: Fl.Val, +x: T.Bytes(), +rest: X.Bs(), +p: Nat, +bs: S.Blocks(), +u: Se3.Session.Trace, +tr: Se3.Session.Trace, +l: Nat, +m: Nat, +c: {Se3.Session.trace.cons(q, Some{u}) == Some{tr} : Maybe<&2, Se3.Session.Trace>}, +a: X.Live.turn(p, bs, Some{f}, x, l, m),
  h: Next(rest, F.Turn(p, bs, Some{f}, x), p, bs, u, l, m)) -> Next(Con{x, rest}, Fs.Turn.ask{q, f}, p, bs, tr, l, m):
  match h:
    case Tuple{+e, +b}:
      Tuple{(%Equal.sym(Nt.End, Fs.Flow.turns(rest, F.Turn(p, bs, Some{f}, x), p, bs), Nu.Trace.end(u), e) : {Nt.End.after(q, _) == Nu.Trace.end(tr) : Nt.End}; Se.tr.end.of(u, tr, q, c)), Tuple{a, b}}

def next.con(+q: T.Bytes(), +f: Fl.Val, +x: T.Bytes(), +rest: X.Bs(), +q0: T.Bytes(), +qs: X.Bs(), +p: Nat, +bs: S.Blocks(), +tr: Se3.Session.Trace, +l: Nat, +m: Nat, +n: {Con{q0, qs} == An.reqs(tr) : X.Bs()}, +a: X.Live.turn(p, bs, Some{f}, x, l, m),
  h: An.End.cons(q, Fs.Flow.turns(An.used(rest, qs), F.Turn(p, bs, Some{f}, x), p, bs), tr), ih: Rest(rest, F.Turn(p, bs, Some{f}, x), qs, p, bs, l, m)) -> Next(Con{x, rest}, Fs.Turn.ask{q, f}, p, bs, tr, l, m):
  match h:
    case Tuple{+u, Tuple{+k, +c}}:
      next.after(q, f, x, rest, p, bs, u, tr, l, m, c, a, ih(u)(An.reqs.tail(q, u, tr, c, q0, qs, n))(k))

# LEMMA: a session that says tr with the answers that it uses says it with all of them, and it stays in the same limits
def next(rs: X.Bs(), qs: X.Bs(), y: Fs.Turn, +p: Nat, +bs: S.Blocks(), +tr: Se3.Session.Trace, +l: Nat, +m: Nat, +n: {qs == An.reqs(tr) : X.Bs()}, +h: {Fs.Flow.turns(An.used(rs, qs), y, p, bs) == Nu.Trace.end(tr) : Nt.End}, +w: Gc.Le(Fs.Flow.turns.words(An.used(rs, qs), y, p, bs), l), +r: Gc.Le(Fs.Inputs.room(An.used(rs, qs)), m)) ->
  Next(rs, y, p, bs, tr, l, m):
  match rs qs y:
    case Nil{} _ Fs.Turn.halt{_}:
      Tuple{h, Unit{}}
    case Nil{} _ Fs.Turn.ask{_, _}:
      Tuple{h, Unit{}}
    case Nil{} _ Fs.Turn.none{}:
      Tuple{h, Unit{}}
    case Nil{} _ Fs.Turn.wrong{}:
      Tuple{h, Unit{}}
    case Nil{} _ Fs.Turn.more{}:
      Tuple{h, Unit{}}
    case Con{_, _} Nil{} Fs.Turn.halt{_}:
      Tuple{h, Unit{}}
    case Con{_, _} Nil{} Fs.Turn.none{}:
      Tuple{h, Unit{}}
    case Con{_, _} Nil{} Fs.Turn.wrong{}:
      Tuple{h, Unit{}}
    case Con{_, _} Nil{} Fs.Turn.more{}:
      Tuple{h, Unit{}}
    case Con{+x, +rest} Nil{} Fs.Turn.ask{+q, +f}:
      An.no.nil(Next(Con{x, rest}, Fs.Turn.ask{q, f}, p, bs, tr, l, m), q, Nil{}, Equal.trans(X.Bs(), Nil{}, An.reqs(tr), [q], n, Equal.sym(X.Bs(), [q], An.reqs(tr), An.asked(q, tr, h))))
    case Con{_, _} Con{_, _} Fs.Turn.halt{_}:
      Tuple{h, Unit{}}
    case Con{_, _} Con{_, _} Fs.Turn.none{}:
      Tuple{h, Unit{}}
    case Con{_, _} Con{_, _} Fs.Turn.wrong{}:
      Tuple{h, Unit{}}
    case Con{_, _} Con{_, _} Fs.Turn.more{}:
      Tuple{h, Unit{}}
    case Con{+x, +rest} Con{+q0, +qs2} Fs.Turn.ask{+q, +f}:
      +y2 = {F.Turn(p, bs, Some{f}, x) : Fs.Turn}
      +us = {An.used(rest, qs2) : X.Bs()}
      next.con(q, f, x, rest, q0, qs2, p, bs, tr, l, m, n, Tuple{le.l(Fs.Turn.words(p, bs, Some{f}, x), Fs.Flow.turns.words(us, y2, p, bs), l, w), le.l(Fs.Input.room(x), Fs.Inputs.room(us), m, r)}, An.end.cons(Fs.Flow.turns(us, y2, p, bs), q, tr, h),
        +u => +g => +k => next(rest, qs2, y2, p, bs, u, l, m, g, k, le.r(Fs.Turn.words(p, bs, Some{f}, x), Fs.Flow.turns.words(us, y2, p, bs), l, w), le.r(Fs.Input.room(x), Fs.Inputs.room(us), m, r)))

def lives.of(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +p: Nat, +tr: Se3.Session.Trace, +l: Nat, +m: Nat, +e: {Fs.Flow.run(p, q, i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}, +w: Gc.Le(Fs.Flow.words(p, q, i, An.used(rs, An.reqs(tr))), l), +r: Gc.Le(Fs.Prog.room(q, i, An.used(rs, An.reqs(tr))), m),
  h: Next(rs, F.Turn(p, Fs.Prog.blocks(q), None{}, i), p, Fs.Prog.blocks(q), tr, l, m)) -> X.Lives(q, i, rs, l, m):
  match h:
    case Tuple{+g, +n}:
      +us = {An.used(rs, An.reqs(tr)) : X.Bs()}
      +bs = {Fs.Prog.blocks(q) : S.Blocks()}
      Tuple{le.l(Fs.Blocks.room(bs), Fs.Inputs.room(Con{i, us}), m, r), Tuple{p, Tuple{tr, Tuple{g, Tuple{Tuple{le.l(Fs.Turn.words(p, bs, None{}, i), Fs.Flow.turns.words(us, F.Turn(p, bs, None{}, i), p, bs), l, w),
        le.l(Fs.Input.room(i), Fs.Inputs.room(us), m, le.r(Fs.Blocks.room(bs), Fs.Inputs.room(Con{i, us}), m, r))}, n}}}}}

def lives(+q: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), +p: Nat, +tr: Se3.Session.Trace, +l: Nat, +m: Nat, +e: {Fs.Flow.run(p, q, i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}, +w: Gc.Le(Fs.Flow.words(p, q, i, An.used(rs, An.reqs(tr))), l), +r: Gc.Le(Fs.Prog.room(q, i, An.used(rs, An.reqs(tr))), m)) -> X.Lives(q, i, rs, l, m):
  +us = {An.used(rs, An.reqs(tr)) : X.Bs()}
  +bs = {Fs.Prog.blocks(q) : S.Blocks()}
  lives.of(q, i, rs, p, tr, l, m, e, w, r, next(rs, An.reqs(tr), F.Turn(p, bs, None{}, i), p, bs, tr, l, m, {==}, e, le.r(Fs.Turn.words(p, bs, None{}, i), Fs.Flow.turns.words(us, F.Turn(p, bs, None{}, i), p, bs), l, w),
    le.r(Fs.Input.room(i), Fs.Inputs.room(us), m, le.r(Fs.Blocks.room(bs), Fs.Inputs.room(Con{i, us}), m, r))))

# The limit of a book
# -------------------

def Limits(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n)) -> Data:
  Hp.Ex(Gc.Lim, lim => X.Limited(True{}, lim, X.Joined(n, ds, hs), i, rs, pages))

def limit.join(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +tr: Se3.Session.Trace, +k: Nat, +e: {Fs.Flow.run(k, R.Prog(n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End},
  +big: Li.Le(Sl.Need.words(Fs.Flow.words(k, R.Prog(n, ds, hs), i, An.used(rs, An.reqs(tr))), Nat.max(Fs.Prog.room(R.Prog(n, ds, hs), i, An.used(rs, An.reqs(tr))), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(Ls.Pages(pages), Nt.Page.words())),
  h: Jt.Says(~Tune.limits(), R.Prog(n, ds, hs), i, An.used(rs, An.reqs(tr)), k)) -> Limits(n, ds, hs, i, rs, pages):
  match h:
    case Tuple{+b, Tuple{+g, +w}}:
      +p = {R.Prog(n, ds, hs) : Fs.Prog}
      +us = {An.used(rs, An.reqs(tr)) : X.Bs()}
      +l = {Fs.Flow.words(k, p, i, us) : Nat}
      +m = {Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)) : Nat}
      Tuple{Rm.Bounds(l, m), Tuple{l, Tuple{m, Tuple{{==}, Tuple{(%Equal.sym(Nat, U32.to_nat(Sv.Spirv.most(pages)), Ls.Pages(pages), Dp.most.to_nat(pages)) : Gc.Lim.grants(Tune.layout(), Rm.Bounds(l, m), _, Nil{}); Rm.grants(~Lyt.memory, l, m, Ls.Pages(pages), big)),
        lives(X.Joined(n, ds, hs), i, rs, b, tr, l, m, Equal.trans(Nt.End, Fs.Flow.run(b, X.Joined(n, ds, hs), i, us), Fs.Flow.run(k, p, i, us), Nu.Trace.end(tr), g, e), w, Be.room(~Tune.limits(), p, i, us))}}}}}

def limit.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +ns: List<&2, Nat>, +tr: Se3.Session.Trace,
  +g: {Se3.Session.gives.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == Some{tr} : Maybe<&2, Se3.Session.Trace>}, +L: Nat, +e: {Se3.Session.largest.of(Some{ds}, ns, i, An.used(rs, An.reqs(tr))) == L : Nat}, +hi: An.Few(Con{i, An.used(rs, An.reqs(tr))}, L),
  +big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nms.n16777216()), Nat.mul(Nms.n65536(), Ls.Pages(pages))), h: &k: Nat -> {Fs.Flow.run(k, R.Prog(n, ds, hs), i, An.used(rs, An.reqs(tr))) == Nu.Trace.end(tr) : Nt.End}) -> Limits(n, ds, hs, i, rs, pages):
  match h:
    case Tuple{+k, +r}:
      +us = {An.used(rs, An.reqs(tr)) : X.Bs()}
      limit.join(n, ds, hs, i, rs, pages, tr, k, r, Me.book.need(~Tune.limits(), n, ds, hs, hk, i, us, ns, tr, g, L, e, hi, k, Ls.Pages(pages), big, Pr.prog.words(~Tune.limits(), n, ds, hs, hk, i, us, k)),
        Jt.says(~Tune.limits(), R.Prog(n, ds, hs), ok, i, us, k, (%Equal.sym(Nt.End, Fs.Flow.run(k, R.Prog(n, ds, hs), i, us), Nu.Trace.end(tr), r) : {Sl.End.is_said(_) == True{} : Bool}; Co.said(tr))))

def limit.used(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), +ns: List<&2, Nat>, +tr: Se3.Session.Trace,
  +big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), Se3.Session.largest.of(Some{ds}, ns, i, rs))), Nms.n16777216()), Nat.mul(Nms.n65536(), Ls.Pages(pages))), h: An.Used(ds, ns, i, rs, An.used(rs, An.reqs(tr)), tr)) -> Limits(n, ds, hs, i, rs, pages):
  match h:
    case Tuple{+g, Tuple{+e, +hi}}:
      limit.at(n, ds, hs, hk, ok, i, rs, pages, ns, tr, g, Se3.Session.largest.of(Some{ds}, ns, i, rs), e, hi, big, Co.eval.flow(~Tune.limits(), n, ds, hs, hk, i, An.used(rs, An.reqs(tr)), ns, tr, g))

# LAW: with the memory of the law there is a limit that the program stays in
def limit(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hk: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +ok: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +pages: Word(64n), h: X.Ample(ds, i, rs, pages)) -> Limits(n, ds, hs, i, rs, pages):
  match h:
    case Tuple{+p, Tuple{+ns, Tuple{+tr, Tuple{+rd, Tuple{+g, +big}}}}}:
      limit.used(n, ds, hs, hk, ok, i, rs, pages, ns, tr, Mo.big.drop(Pg.Form.size.defs(ds), Se3.Session.largest.of(Some{ds}, ns, i, rs), Nms.n16777216(), Ls.Pages(pages), O.big.of(ds, p, i, rs, ns, pages, rd, big)),
        An.eval.used(ds, ns, i, rs, tr, (%rd : {Se3.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Se3.Session.Trace>}; g)))
