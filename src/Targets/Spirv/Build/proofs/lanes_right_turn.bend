# Each turn of a compiled program gives what the law of a lane asks for
# =====================================================================
#
# The three parts together: each turn of the program of a book is Live (lanes_live_turn.bend), it is so after the join, which makes the blocks that the lanes run (lanes_joined.bend), and
# a turn that is Live is Right (lanes_live_proof.bend). Nothing is asked of how a turn ends.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/join_end.bend as Je
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../shared/target.bend as Tg
import ../../../shared/roles/proofs/state.bend as Sa
import ../../../shared/roles/proofs/turns_known.bend as Tk
import ../../tuning.bend as Tus
import ./lanes_joined.bend as Jd
import ./lanes_live.bend as V
import ./lanes_live_proof.bend as Lp
import ./lanes_live_turn.bend as Lt

# a session of the program of the book ds, with the inputs i and then rs, comes to a turn that starts with k and j
def At(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes()) -> Data:
  Sa.Turns.at(t, m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j)

def live(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~limits, n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~limits, n, ds, hs, i, rs, t, m, us, asked, k, j), +d: Nat) -> V.Live(d, Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  Jd.live.at(~limits, d, Pr.Book.prog(~limits, n, ds, hs), ok, Fl.Step.next{Fs.Turn.start(k, j)}, Lt.turn(~limits, n, ds, hs, home, i, rs, t, m, us, asked, k, j, at, d))

# LEMMA
def right(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~limits, n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~limits, n, ds, hs, i, rs, t, m, us, asked, k, j)) -> V.Right(Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  Lp.live.right()(Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)))(Fl.Step.next{Fs.Turn.start(k, j)})(+d => live(~limits, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at, d))(+d => live(~limits, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at, d))(+d => live(~limits, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at, d))

def lives(~limits: Cfg.Limits, q: Nat, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~limits, n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~limits, n, ds, hs, i, rs, t, m, us, asked, k, j)) -> V.Lives(q, Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  match q:
    case 0n:
      Unit{}
    case 1n+p:
      (+d => live(~limits, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at, d), lives(~limits, p, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at))

# LEMMA
def knows(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~limits, n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~limits, n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~limits, n, ds, hs, i, rs, t, m, us, asked, k, j)) -> V.Knows(Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  Lp.live.knows()(Js.New(~limits, Pr.Book.prog(~limits, n, ds, hs)))(Fl.Step.next{Fs.Turn.start(k, j)})(+q => lives(~limits, q, n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at))

# with the limits of the target, so that the solver sees it
def spirv.right(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~Tus.limits(), n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~Tus.limits(), n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~Tus.limits(), n, ds, hs, i, rs, t, m, us, asked, k, j)) -> V.Right(Js.New(~Tus.limits(), Pr.Book.prog(~Tus.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  right(~Tus.limits(), n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at)

def spirv.knows(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +home: Pr.Homes.are_ok(~Tus.limits(), n, ds, hs), +ok: Je.Ok(Pr.Book.prog(~Tus.limits(), n, ds, hs)), +i: Tg.Bytes(), +rs: Tk.Bs(), +t: Nat, +m: Nat, +us: Tk.Bs(), +asked: Tk.Bs(), +k: Maybe<&2, Fl.Val>, +j: Tg.Bytes(),
  +at: At(~Tus.limits(), n, ds, hs, i, rs, t, m, us, asked, k, j)) -> V.Knows(Js.New(~Tus.limits(), Pr.Book.prog(~Tus.limits(), n, ds, hs)), Fl.Step.next{Fs.Turn.start(k, j)}):
  knows(~Tus.limits(), n, ds, hs, home, ok, i, rs, t, m, us, asked, k, j, at)
