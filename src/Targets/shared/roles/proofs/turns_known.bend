# Each turn of a session is one of the plain code
# ===============================================
#
# The program q of a book ds, compiled, and K, which runs the plain code of ds (../../../../Compiler/Naive). FACT known: when the turn of the function k on the input j
# comes in a session of q (Turns.at of state.bend), then some function u of K waits for the same input, and k and u are the same (B.Waiting). So what is proven of
# one turn from this premise holds for all turns of all sessions.

import Base
import ../../target.bend as T
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Drive/proofs/den.bend as D
import ../../../../Compiler/Drive/proofs/run_book.bend as B
import ../../../../Compiler/Drive/proofs/run_session.bend as Rs
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Shared/proofs/kit.bend as K
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./state.bend as Sa

def Bs() -> Data:
  List<&2, T.Bytes()>

def F() -> Data:
  Maybe<&2, Fl.Val>

def U() -> Data:
  Maybe<&2, Cd.Val>

# a function of K waits for the same input as k. js: the inputs before it
def Known(+ds: List<&2, Bk.Def>, +q: Fs.Prog, +E: D.Env, +k: F()) -> Data:
  A.Ex(Bs(), js => A.Ex(U(), u => K.P2(Nu.Waits(js, u, ds), B.Waiting(k, u, E, q))))

# the turn of k0 asks, and f gets the answer
def asked.known(+ds: List<&2, Bk.Def>, +q: Fs.Prog, +E: D.Env, +js: Bs(), +u: U(), +i: T.Bytes(), +w: Nu.Waits(js, u, ds), +a: T.Bytes(), +f: Fl.Val, h: Rs.Asks(a, f, ds, q, E, u, i)) -> Known(ds, q, E, Some{f}):
  (+j, (+g, (e, s))) = h
  (Con{i, js}, (Some{g}, (Rs.waits.next(js, u, ds, i, j, a, g, w, e), s)))

def step.known(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +q: Fs.Prog, +E: D.Env, +o: Rs.Of(~limits, ds, q, E), +n: Nat, +k0: F(), +i0: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, +e: {Fs.Flow.turn(n, Fs.Prog.blocks(q), k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, h: Known(ds, q, E, k0)) ->
  Known(ds, q, E, Some{f}):
  (+js, (+u, (+w, s))) = h
  asked.known(ds, q, E, js, u, i0, w, a, f, Rs.asks.of(a, f, ds, q, E, u, i0, Rs.known.of(~limits, Fs.Turn.ask{a, f}, ds, q, E, o, js, k0, u, w, s, i0, n, e)))

# LEMMA: from a turn that K knows the session comes only to such turns
def from(~limits: Cfg.Limits, t: Nat, +ds: List<&2, Bk.Def>, +q: Fs.Prog, +E: D.Env, +o: Rs.Of(~limits, ds, q, E), +n: Nat, +k0: F(), +i0: T.Bytes(), rs: Bs(), +us: Bs(), asked: Bs(), +k: F(), +j: T.Bytes(), +s: Known(ds, q, E, k0),
  h: Sa.Turns.at(t, n, Fs.Prog.blocks(q), k0, i0, rs, us, asked, k, j)) -> Known(ds, q, E, k):
  match t rs asked h:
    case 0n +vs Nil{} Tuple{+e, _}:
      %e : Known(ds, q, E, _)
      s
    case 0n +vs Con{_, _} h:
      Empty.absurd(Known(ds, q, E, k), h)
    case 1n+_ Nil{} _ h:
      Empty.absurd(Known(ds, q, E, k), h)
    case 1n+_ Con{_, _} Nil{} h:
      Empty.absurd(Known(ds, q, E, k), h)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{+e, g}}:
      from(~limits, m, ds, q, E, o, n, Some{f}, r, rest, us, more, k, j, step.known(~limits, ds, q, E, o, n, k0, i0, a, f, e, s), g)

# FACT
def known(~limits: Cfg.Limits, +n0: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n0, ds, hs), +t: Nat, +n: Nat, +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: F(), +j: T.Bytes(),
  h: Sa.Turns.at(t, n, Fs.Prog.blocks(Pr.Book.prog(~limits, n0, ds, hs)), None{}, i, rs, us, asked, k, j)) -> Known(ds, Pr.Book.prog(~limits, n0, ds, hs), B.Book.env(~limits, n0, ds, hs), k):
  from(~limits, t, ds, Pr.Book.prog(~limits, n0, ds, hs), B.Book.env(~limits, n0, ds, hs), (n0, (hs, ({==}, ({==}, ok)))), n, None{}, i, rs, us, asked, k, j, (Nil{}, (None{}, ({==}, Unit{}))), h)

def known.wasm(+n0: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tune.limits(), n0, ds, hs), +t: Nat, +n: Nat, +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: F(), +j: T.Bytes(),
  h: Sa.Turns.at(t, n, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n0, ds, hs)), None{}, i, rs, us, asked, k, j)) -> Known(ds, Pr.Book.prog(~Tune.limits(), n0, ds, hs), B.Book.env(~Tune.limits(), n0, ds, hs), k):
  known(~Tune.limits(), n0, ds, hs, ok, t, n, i, rs, us, asked, k, j, h)

def known.spirv(+n0: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~Tus.limits(), n0, ds, hs), +t: Nat, +n: Nat, +i: T.Bytes(), +rs: Bs(), +us: Bs(), +asked: Bs(), +k: F(), +j: T.Bytes(),
  h: Sa.Turns.at(t, n, Fs.Prog.blocks(Pr.Book.prog(~Tus.limits(), n0, ds, hs)), None{}, i, rs, us, asked, k, j)) -> Known(ds, Pr.Book.prog(~Tus.limits(), n0, ds, hs), B.Book.env(~Tus.limits(), n0, ds, hs), k):
  known(~Tus.limits(), n0, ds, hs, ok, t, n, i, rs, us, asked, k, j, h)
