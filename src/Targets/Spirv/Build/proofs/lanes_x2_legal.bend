# X2: M.Right at the start of each turn of the run
# ================================================
#
# LAW right: Right.law of lanes_x2_laws.bend, from spirv.right of lanes_right_turn.bend. That one speaks of a session of the program of the book, and a run of the lanes is one of this program with joined blocks. raw: a turn
# of the joined session is a turn of the other one, or this one goes wrong, which it never does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/join_turns.bend as Jt
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_live.bend as V
import ./lanes_right_turn.bend as Rt
import ./lanes_four.bend as R
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_start.bend as Sa

# The session of the book's program
# ---------------------------------

def Wrong(+A: S.Blocks(), +k: F.Fn(), +i: T.Bytes(), +rs: X.Bs()) -> Data:
  Hp.Ex(Nat, m => {Fs.Flow.turns(rs, F.Turn(m, A, k, i), m, A) == Nt.End.wrong{} : Nt.End})

def Raw(+A: S.Blocks(), +t: Nat, +k0: F.Fn(), +i0: T.Bytes(), +rs: X.Bs(), +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes()) -> Data:
  Gc.Alt(Wrong(A, k0, i0, rs), Hp.Ex(Nat, n => F.At(t, n, A, k0, i0, rs, us, asked, k, j)))

# the first turn asks for a, in n1 steps, and the rest is from r on
def raw.ask(+A: S.Blocks(), +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: X.Bs(), +us: X.Bs(), +a: T.Bytes(), +more: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +f: Fl.Val, +v: Fl.Val, +n1: Nat, +e: {Js.Goes(n1, A, k0, i0) == Fl.Step.done{v} : Fl.Step}, +ev: {Fs.Val.turn(v) == Fs.Turn.ask{a, f} : Fs.Turn},
  h: Raw(A, m, Some{f}, r, rest, us, more, k, j)) -> Raw(A, 1n+m, k0, i0, Con{r, rest}, us, Con{a, more}, k, j):
  match h:
    case Inl{Tuple{+m2, +w}}:
      Inl{Tuple{Nat.add(n1, m2), Jt.sum(A, k0, i0, Con{r, rest}, Fl.Step.done{v}, Nt.End.wrong{}, n1, m2, {==}, {==}, e,
        (%Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{a, f}, ev) : {Fs.Flow.turns(Con{r, rest}, _, m2, A) == Nt.End.wrong{} : Nt.End}; Equal.cong(Nt.End, Nt.End, x => Nt.End.after(a, x), Fs.Flow.turns(rest, F.Turn(m2, A, Some{f}, r), m2, A), Nt.End.wrong{}, w)))}}
    case Inr{Tuple{+n2, +at}}:
      +e1 = {Equal.trans(Fs.Turn, F.Turn(n1, A, k0, i0), Fs.Val.turn(v), Fs.Turn.ask{a, f}, Equal.cong(Fl.Step, Fs.Turn, x => Fs.Step.turn(x), Js.Goes(n1, A, k0, i0), Fl.Step.done{v}, e), ev) : {F.Turn(n1, A, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}}
      Inr{Tuple{Nat.add(n1, n2), Tuple{f, Tuple{F.ask.stays(n1, n2, A, k0, i0, Fs.Turn.ask{a, f}, {==}, e1), (%K.add.comm(n2, n1) : F.At(m, _, A, Some{f}, r, rest, us, more, k, j); F.raise(m, n2, n1, A, Some{f}, r, rest, us, more, k, j, at))}}}}

def raw.one(+A: S.Blocks(), +B: S.Blocks(), +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: X.Bs(), +us: X.Bs(), +a: T.Bytes(), +more: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +f: Fl.Val, +v: Fl.Val, +w: Nat, +ev: {Fs.Val.turn(v) == Fs.Turn.ask{a, f} : Fs.Turn},
  o: Jt.One(A, B, k0, i0, Fl.Step.done{v}, w), h: Raw(A, m, Some{f}, r, rest, us, more, k, j)) -> Raw(A, 1n+m, k0, i0, Con{r, rest}, us, Con{a, more}, k, j):
  match o:
    case Inl{Tuple{+m1, +e}}:
      Inl{Tuple{m1, Jt.goes.wrong(A, k0, i0, Con{r, rest}, m1, e)}}
    case Inr{Tuple{+n1, Tuple{_, Tuple{+e, _}}}}:
      raw.ask(A, m, k0, i0, r, rest, us, a, more, k, j, f, v, n1, e, ev, h)

def raw.step(+p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +n: Nat, +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: X.Bs(), +us: X.Bs(), +a: T.Bytes(), +more: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +f: Fl.Val, d: Sa.Done.of(Js.Goes(n, Js.New(~Tune.limits(), p), k0, i0), Fs.Turn.ask{a, f}),
  h: Raw(Fs.Prog.blocks(p), m, Some{f}, r, rest, us, more, k, j)) -> Raw(Fs.Prog.blocks(p), 1n+m, k0, i0, Con{r, rest}, us, Con{a, more}, k, j):
  match d:
    case Tuple{+v, Tuple{+e, +ev}}:
      raw.one(Fs.Prog.blocks(p), Js.New(~Tune.limits(), p), m, k0, i0, r, rest, us, a, more, k, j, f, v, Fs.Turn.words(n, Js.New(~Tune.limits(), p), k0, i0), ev,
        (%e : Jt.One(Fs.Prog.blocks(p), Js.New(~Tune.limits(), p), k0, i0, _, Fs.Turn.words(n, Js.New(~Tune.limits(), p), k0, i0)); Jt.bwd.one(~Tune.limits(), p, ok, k0, i0, n, (%Equal.sym(Fl.Step, Js.Goes(n, Js.New(~Tune.limits(), p), k0, i0), Fl.Step.done{v}, e) : {Rf.is_next(_) == False{} : Bool}; {==}))), h)

def raw(t: Nat, +p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}, +n: Nat, +k0: F.Fn(), +i0: T.Bytes(), rs: X.Bs(), +us: X.Bs(), asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), h: F.At(t, n, Js.New(~Tune.limits(), p), k0, i0, rs, us, asked, k, j)) -> Raw(Fs.Prog.blocks(p), t, k0, i0, rs, us, asked, k, j):
  match t rs asked h:
    case 0n +rs0 Nil{} h0:
      Inr{Tuple{n, h0}}
    case 0n +rs0 Con{+b, +more} h0:
      Empty.absurd(Raw(Fs.Prog.blocks(p), 0n, k0, i0, rs0, us, Con{b, more}, k, j), h0)
    case 1n+(+m) Nil{} +asked0 h0:
      Empty.absurd(Raw(Fs.Prog.blocks(p), 1n+m, k0, i0, Nil{}, us, asked0, k, j), h0)
    case 1n+(+m) Con{+r, +rest} Nil{} h0:
      Empty.absurd(Raw(Fs.Prog.blocks(p), 1n+m, k0, i0, Con{r, rest}, us, Nil{}, k, j), h0)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{+e, g}}:
      raw.step(p, ok, n, m, k0, i0, r, rest, us, a, more, k, j, f, Sa.done.of(Js.Goes(n, Js.New(~Tune.limits(), p), k0, i0), Fs.Turn.ask{a, f}, e, {==}), raw(m, p, ok, n, Some{f}, r, rest, us, more, k, j, g))

# M.Right
# -------

def no.wrong(+p: Fs.Prog, +i: T.Bytes(), +rs: X.Bs(), safe: Fs.Safe(p, i, rs), h: Wrong(Fs.Prog.blocks(p), None{}, i, rs)) -> Empty:
  match h:
    case Tuple{+m, +w}:
      safe(m, w)

def right.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +t: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(),
  h: Raw(Fs.Prog.blocks(R.Prog(n, ds, hs)), t, None{}, i, rs, us, asked, k, j)) -> V.Right(Fs.Prog.blocks(X.Joined(n, ds, hs)), X.Start(k, j)):
  match h:
    case Inl{w}:
      Empty.absurd(V.Right(Fs.Prog.blocks(X.Joined(n, ds, hs)), X.Start(k, j)), no.wrong(R.Prog(n, ds, hs), i, rs, Pr.prog.safe(~Tune.limits(), n, ds, hs, ok, i, rs), w))
    case Inr{Tuple{+m, +at}}:
      Rt.spirv.right(n, ds, hs, ok, small, i, rs, t, m, us, asked, k, j, at)

def right.runs(z: X.Fixed, +s: Fl.Step, l: L.Legal(z, s)) -> V.Right(N.Prog.blocks(X.Fixed.g(z)), s):
  match z l:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +groups, +lim} Tuple{Tuple{Tuple{+eb, _}, Tuple{_, Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+ok, Tuple{+small, Tuple{+eq, _}}}}}}}}, Tuple{+t, Tuple{+n1, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, Tuple{+at, +es}}}}}}}}:
      %Equal.sym(Fl.Step, s, X.Start(k, j), es) : V.Right(N.Prog.blocks(X.Made.g(m)), _)
      +e2 = {(%eq : {Fs.Prog.blocks(_) == N.Prog.blocks(X.Made.g(m)) : S.Blocks()}; eb) : {Fs.Prog.blocks(X.Joined(n, ds, hs)) == N.Prog.blocks(X.Made.g(m)) : S.Blocks()}}
      %e2 : V.Right(_, X.Start(k, j))
      right.at(n, ds, hs, ok, small, i, rs, t, us, asked, k, j, raw(t, R.Prog(n, ds, hs), small, n1, None{}, i, rs, us, asked, k, j, (%Equal.sym(S.Blocks(), Fs.Prog.blocks(X.Joined(n, ds, hs)), N.Prog.blocks(X.Made.g(m)), e2) : F.At(t, n1, _, None{}, i, rs, us, asked, k, j); at)))

def knows.at(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +small: {Fs.Prog.is_ok(R.Prog(n, ds, hs)) == True{} : Bool}, +i: T.Bytes(), +rs: X.Bs(), +t: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(),
  h: Raw(Fs.Prog.blocks(R.Prog(n, ds, hs)), t, None{}, i, rs, us, asked, k, j)) -> V.Knows(Fs.Prog.blocks(X.Joined(n, ds, hs)), X.Start(k, j)):
  match h:
    case Inl{w}:
      Empty.absurd(V.Knows(Fs.Prog.blocks(X.Joined(n, ds, hs)), X.Start(k, j)), no.wrong(R.Prog(n, ds, hs), i, rs, Pr.prog.safe(~Tune.limits(), n, ds, hs, ok, i, rs), w))
    case Inr{Tuple{+m, +at}}:
      Rt.spirv.knows(n, ds, hs, ok, small, i, rs, t, m, us, asked, k, j, at)

def knows.runs(z: X.Fixed, +s: Fl.Step, l: L.Legal(z, s)) -> V.Knows(N.Prog.blocks(X.Fixed.g(z)), s):
  match z l:
    case X.Fixed{R.Run{+q, +i, +rs, +free}, +m, +pages, +groups, +lim} Tuple{Tuple{Tuple{+eb, _}, Tuple{_, Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{+ok, Tuple{+small, Tuple{+eq, _}}}}}}}}, Tuple{+t, Tuple{+n1, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, Tuple{+at, +es}}}}}}}}:
      %Equal.sym(Fl.Step, s, X.Start(k, j), es) : V.Knows(N.Prog.blocks(X.Made.g(m)), _)
      +e2 = {(%eq : {Fs.Prog.blocks(_) == N.Prog.blocks(X.Made.g(m)) : S.Blocks()}; eb) : {Fs.Prog.blocks(X.Joined(n, ds, hs)) == N.Prog.blocks(X.Made.g(m)) : S.Blocks()}}
      %e2 : V.Knows(_, X.Start(k, j))
      knows.at(n, ds, hs, ok, small, i, rs, t, us, asked, k, j, raw(t, R.Prog(n, ds, hs), small, n1, None{}, i, rs, us, asked, k, j, (%Equal.sym(S.Blocks(), Fs.Prog.blocks(X.Joined(n, ds, hs)), N.Prog.blocks(X.Made.g(m)), e2) : F.At(t, n1, _, None{}, i, rs, us, asked, k, j); at)))

# LAW: Right.law of lanes_x2_laws.bend
def right(b: L.Bound.law(), +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: L.Legal(z, s)) -> M.Right(X.Turn.of(z, s, r, e, w)):
  (right.runs(z, s, l), (b(z)(s)(l), knows.runs(z, s, l)))

def proven(b: L.Bound.law()) -> L.Right.law():
  +z => +s => +r => +e => +w => +l => right(b, z, s, r, e, w, l)
