# X2: where the session is, from one turn to the next
# ====================================================
#
# after: F.At of turns_flow.bend for the turn after one that asks, when a response is there. legal: the step of a place of the run is the start of a turn of the session (L.Legal).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L


def Bls() -> Data:
  S.Blocks()

# One turn more
# -------------

def snoc(t: Nat, +n: Nat, +bs: Bls(), +k0: F.Fn(), +i0: T.Bytes(), rs: X.Bs(), +i: T.Bytes(), +us: X.Bs(), asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, +e: {F.Turn(n, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}, h: F.At(t, n, bs, k0, i0, rs, Con{i, us}, asked, k, j)) ->
  F.At(1n+t, n, bs, k0, i0, rs, us, F.app(asked, [a]), Some{f}, i):
  match t rs asked h:
    case 0n +rs0 Nil{} Tuple{+ek, Tuple{+ei, +er}}:
      %Equal.sym(X.Bs(), rs0, Con{i, us}, er) : F.At(1n, n, bs, k0, i0, _, us, [a], Some{f}, i)
      Tuple{f, Tuple{(%Equal.sym(F.Fn(), k0, k, ek) : {F.Turn(n, bs, _, i0) == Fs.Turn.ask{a, f} : Fs.Turn}; %Equal.sym(T.Bytes(), i0, j, ei) : {F.Turn(n, bs, k, _) == Fs.Turn.ask{a, f} : Fs.Turn}; e), Tuple{{==}, Tuple{{==}, {==}}}}}
    case 0n +rs0 Con{+b, +more} h0:
      Empty.absurd(F.At(1n, n, bs, k0, i0, rs0, us, F.app(Con{b, more}, [a]), Some{f}, i), h0)
    case 1n+(+m) Nil{} +asked0 h0:
      Empty.absurd(F.At(2n+m, n, bs, k0, i0, Nil{}, us, F.app(asked0, [a]), Some{f}, i), h0)
    case 1n+(+m) Con{+r, +rest} Nil{} h0:
      Empty.absurd(F.At(2n+m, n, bs, k0, i0, Con{r, rest}, us, [a], Some{f}, i), h0)
    case 1n+(+m) Con{+r, +rest} Con{+b, +more} Tuple{+g, Tuple{+eg, h0}}:
      Tuple{g, Tuple{eg, snoc(m, n, bs, Some{g}, r, rest, i, us, more, k, j, a, f, e, h0)}}

# LEMMA: the turn at hand asks, in m steps, and i is the next response
def after(+t: Nat, +n: Nat, +m: Nat, +bs: Bls(), +k0: F.Fn(), +i0: T.Bytes(), +rs: X.Bs(), +i: T.Bytes(), +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val, +e: {F.Turn(m, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}, h: F.At(t, n, bs, k0, i0, rs, Con{i, us}, asked, k, j)) ->
  F.At(1n+t, Nat.add(n, m), bs, k0, i0, rs, us, F.app(asked, [a]), Some{f}, i):
  snoc(t, Nat.add(n, m), bs, k0, i0, rs, i, us, asked, k, j, a, f, (%K.add.comm(m, n) : {F.Turn(_, bs, k, j) == Fs.Turn.ask{a, f} : Fs.Turn}; F.ask.stays(m, n, bs, k, j, Fs.Turn.ask{a, f}, {==}, e)), F.raise(t, n, m, bs, k0, i0, rs, Con{i, us}, asked, k, j, h))

# The start of a turn
# -------------------

def Starts(+z: X.Fixed, +s: Fl.Step) -> Data:
  Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), us => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j =>
    Gc.And(F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j), {s == X.Start(k, j) : Fl.Step})))))))

def starts.goes(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), h: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs)) -> Starts(z, s):
  match h:
    case Tuple{+at, Tuple{+es, _}}:
      Tuple{t, Tuple{n, Tuple{us, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}

def next.nil(y: Fs.Turn, +s: Fl.Step) -> {Br.Start.next(y, Nil{}, s) == s : Fl.Step}:
  match y:
    case Fs.Turn.ask{_, _}:
      {==}
    case Fs.Turn.halt{_}:
      {==}
    case Fs.Turn.none{}:
      {==}
    case Fs.Turn.wrong{}:
      {==}
    case Fs.Turn.more{}:
      {==}

# after the turn y
def starts.ended(+z: X.Fixed, +t: Nat, +n: Nat, us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, y: Fs.Turn, h: X.Ended(z, t, n, us, asked, k, j, y), +es: {s == Br.Start.next(y, us, X.Start(k, j)) : Fl.Step}) -> Starts(z, s):
  match us y h:
    case Con{+i, +us0} Fs.Turn.ask{+a, +f} Tuple{+at, Tuple{+m, +e}}:
      Tuple{1n+t, Tuple{Nat.add(n, m), Tuple{us0, Tuple{F.app(asked, [a]), Tuple{Some{f}, Tuple{i, Tuple{after(t, n, m, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), i, us0, asked, k, j, a, f, e, at), es}}}}}}}
    case Con{+i, +us0} Fs.Turn.halt{_} Tuple{+at, _}:
      Tuple{t, Tuple{n, Tuple{Con{i, us0}, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}
    case Con{+i, +us0} Fs.Turn.none{} Tuple{+at, _}:
      Tuple{t, Tuple{n, Tuple{Con{i, us0}, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}
    case Con{+i, +us0} Fs.Turn.wrong{} Tuple{+at, _}:
      Tuple{t, Tuple{n, Tuple{Con{i, us0}, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}
    case Con{+i, +us0} Fs.Turn.more{} Tuple{+at, _}:
      Tuple{t, Tuple{n, Tuple{Con{i, us0}, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, es}}}}}}}
    case Nil{} +y0 Tuple{+at, _}:
      Tuple{t, Tuple{n, Tuple{Nil{}, Tuple{asked, Tuple{k, Tuple{j, Tuple{at, Equal.trans(Fl.Step, s, Br.Start.next(y0, Nil{}, X.Start(k, j)), X.Start(k, j), es, next.nil(y0, X.Start(k, j)))}}}}}}}

def starts.says(o: Br.Says, +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), h: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs)) -> Starts(z, s):
  match o h:
    case Br.Says.gives{+y} Tuple{+en, Tuple{+es, _}}:
      starts.ended(z, t, n, us, asked, k, j, s, y, en, es)
    case Br.Says.wants{} Inl{Tuple{_, Tuple{_, +es}}}:
      Tuple{0n, Tuple{0n, Tuple{X.Run.rs(X.Fixed.run(z)), Tuple{Nil{}, Tuple{None{}, Tuple{X.Run.i(X.Fixed.run(z)), Tuple{Tuple{{==}, Tuple{{==}, {==}}}, es}}}}}}}
    case Br.Says.wants{} Inr{Tuple{+a, Tuple{+f, Tuple{+ps, Tuple{+en, Tuple{+es, _}}}}}}:
      starts.ended(z, t, n, us, asked, k, j, s, Fs.Turn.ask{a, f}, en, es)
    case Br.Says.has{} +g:
      starts.goes(z, t, n, us, asked, k, j, s, xs, qs, g)

def starts(+z: X.Fixed, w: X.Pos, h: X.Where(z, w)) -> Starts(z, X.Pos.s(w)):
  match w:
    case X.Pos{at, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, _, _, _, _}:
      match at:
        case X.Place.first{+o, _, _}:
          starts.says(o, z, t, n, us, asked, k, j, s, xs, qs, h)
        case X.Place.boots{+o, _}:
          starts.says(o, z, t, n, us, asked, k, j, s, xs, qs, h)
        case X.Place.works{_}:
          starts.goes(z, t, n, us, asked, k, j, s, xs, qs, h)

# LAW: Legal.law of lanes_x2_boots.bend
def legal(+z: X.Fixed, +w: X.Pos, +f: X.Fixed.fine(z), h: X.Where(z, w)) -> L.Legal(z, X.Pos.s(w)):
  Tuple{f, starts(z, w, h)}
