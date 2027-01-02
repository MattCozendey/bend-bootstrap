import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ./model.bend as M
import ./settle.bend as Se
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Spirv/shared/proofs/alone.bend as Alo
import ../../../../../Spirv/shared/lane.bend as Lan
import ../../../Link/proofs/terms.bend as Te

# What the host does after a dispatch is what the model says
# ==========================================================

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

# the model is where nothing is defined, or the host x and the model c end the same way, or both start a dispatch
def Rel(+h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +c: M.Cfg) -> Data:
  Either<&2, &2, {c == M.Cfg.bad{} : M.Cfg}, Either<&2, &2, Sigma<&2, &2, Sv.Spirv.Outcome, +o => K.P2({x == Sv.Spirv.Next.end{o} : Sv.Spirv.Next}, {c == M.Cfg.end{o} : M.Cfg})>, (Sigma<&2, &2, Mm.Buffers, +ds => Sigma<&2, &2, Grows(), +gs => Sigma<&2, &2, M.Bytes(), +xs => Sigma<&2, &2, M.Bytes(), +qs => K.P2({x == Sv.Spirv.dispatch(h, ds, order, ts, gs, xs, qs) : Sv.Spirv.Next}, {c == M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}) : M.Cfg})>>>>)>>

def next(m: Maybe<&2, Mm.Buffers>, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, cs => Sv.Spirv.dispatch(h, cs, order, ts, gs, xs, qs), m)), M.Next.if(Se.Still(m), M.Rest{ts, gs, xs, qs})):
  match m:
    case None{}:
      Inl{{==}}
    case Some{+ds}:
      Inr{Inr{(ds, (gs, (xs, (qs, ({==}, {==})))))}}

def halt(out: Maybe<&2, List<&2, Word(8n)>>, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Sv.Spirv.Next, out => Sv.Spirv.Next.end{Sv.Spirv.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}}, out)),
    M.Halt(out, M.Rest{ts, gs, xs, qs})):
  match out:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Inl{(Sv.Spirv.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), y}, ({==}, {==}))}}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +h: Sv.Spirv.Host, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Sv.Spirv.Next, q => Sv.Spirv.dispatch(h, ds, order, ts, gs, xs, Con{q, qs}), q)), M.Ask(q, Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs})):
  match q:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Inr{(ds, (gs, (xs, (Con{y, qs}, ({==}, {==})))))}}

# A status that the host does not know
# ------------------------------------

def Zero(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n+p WCon{True{}, _}:
      False{}
    case 1n+p WCon{False{}, r}:
      Zero(p, r)

def zero.is(n: Nat, w: Word(n), h: K.Yes(Zero(n, w))) -> {w == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, _}:
      K.ff({w == Word.zero(1n+p) : Word(1n+p)}, h)
    case 1n++p WCon{False{}, +r}:
      %zero.is(p, r, h) : {WCon{False{}, r} == WCon{False{}, _} : Word(1n+p)}
      {==}

# what holds for each word that is not 0, by its lowest bit
def lowest(-P: @-w: Word(29n) -> Data, w: Word(29n), z: K.No(Zero(29n, w)),
  p0: @-r: Word(28n) -> P(WCon{True{}, r}),
  p1: @-r: Word(27n) -> P(WCon{False{}, WCon{True{}, r}}),
  p2: @-r: Word(26n) -> P(WCon{False{}, WCon{False{}, WCon{True{}, r}}}),
  p3: @-r: Word(25n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}),
  p4: @-r: Word(24n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}),
  p5: @-r: Word(23n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}),
  p6: @-r: Word(22n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}),
  p7: @-r: Word(21n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}),
  p8: @-r: Word(20n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}),
  p9: @-r: Word(19n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}),
  p10: @-r: Word(18n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}),
  p11: @-r: Word(17n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}),
  p12: @-r: Word(16n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}),
  p13: @-r: Word(15n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}),
  p14: @-r: Word(14n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}),
  p15: @-r: Word(13n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}),
  p16: @-r: Word(12n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}),
  p17: @-r: Word(11n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}),
  p18: @-r: Word(10n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}),
  p19: @-r: Word(9n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}),
  p20: @-r: Word(8n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}),
  p21: @-r: Word(7n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}),
  p22: @-r: Word(6n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}),
  p23: @-r: Word(5n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}),
  p24: @-r: Word(4n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}),
  p25: @-r: Word(3n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}),
  p26: @-r: Word(2n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}),
  p27: @-r: Word(1n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}),
  p28: @-r: Word(0n) -> P(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}})) -> P(w):
  match w:
    case WCon{True{}, r}:
      p0(r)
    case WCon{False{}, WCon{True{}, r}}:
      p1(r)
    case WCon{False{}, WCon{False{}, WCon{True{}, r}}}:
      p2(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}:
      p3(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}:
      p4(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}:
      p5(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}:
      p6(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}:
      p7(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}:
      p8(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}:
      p9(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}:
      p10(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}:
      p11(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}:
      p12(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}:
      p13(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}:
      p14(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}:
      p15(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}:
      p16(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}:
      p17(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}:
      p18(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}:
      p19(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}:
      p20(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}:
      p21(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}:
      p22(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}:
      p23(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}:
      p24(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}:
      p25(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      p26(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      p27(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, r}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      p28(r)
    case WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      K.ft(P(Word.zero(29n)), z)

def high(b0: Bool, b1: Bool, b2: Bool, w: Word(29n), +m: Mm.Buffers, +a: U32, +n: U32, +r: M.Rest, +most: U32, z: K.No(Zero(29n, w))) ->
  {M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}:
  match b0 b1 b2:
    case False{} False{} False{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b0, WCon{b0, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} False{} False{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b1, WCon{b1, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} True{} False{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b1, WCon{b0, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} True{} False{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b0, WCon{b2, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} False{} True{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b0, WCon{b2, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} False{} True{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b1, WCon{b0, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} True{} True{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b1, WCon{b1, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} True{} True{}:
      lowest(w => {M.Serve(U32{WCon{b0, WCon{b0, WCon{b0, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})

# LAW: the two are the same for each status
def serve(s: U32, +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.serve(s, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(s, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      +t9 = Mm.Buffers.at(ds, a)
      +t8 = Sv.Spirv.said(ds, a, n)
      +t7 = Sv.Spirv.Host.most(h)
      +t1 = Mm.Buffers.settle(ds)
      By.bool.of(Zero(29n, w), z => Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, t1, a, n, M.Rest{ts, gs, xs, qs}, t7)), e => (%Equal.sym(Word(29n), w, Word.zero(29n), zero.is(29n, w, e)) : Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, t1, a, n, M.Rest{ts, gs, xs, qs}, t7)); {\{False: \{False: \{False: xs3 => Inr{Inr{(ds, (gs, (xs3, (qs, ({==}, {==})))))}}; \{True: +xs3 => (+x = Sv.Spirv.answer(gs); +most = t7; +t5 = Sv.Spirv.grow(ds, a, n, x, most); -t4 = Se.Grow(ds, a, n, x, most, t9); %Equal.sym(Maybe<&2, Mm.Buffers>, Sv.Spirv.grow(t1, a, n, x, most), Se.Still(t5), (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t1, a), Alo.Settled(t9), Alo.settle.at(ds, a)) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3), Se.Grow(t1, a, n, x, most, _), None{}) == Se.Still(t5) : Maybe<&2, Mm.Buffers>}; %Equal.sym(Maybe<&2, Mm.Buffers>, Se.Grow(t1, a, n, x, most, Alo.Settled(t9)), Se.Still(t4), {\{None: {==}; \{Some: \{Mm.Buffer: s => ws => cs => (+b : Mm.Buffer = Mm.Buffer{s, ws, cs}; +k = Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most); Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, y => Some{y}, Sv.Spirv.with_pages(t1, a, Mm.Buffer.settle(b), k), Mm.Buffers.settle(Sv.Spirv.with_pages(ds, a, b, k)), {\{Mm.Buffer: _ => ws2 => cs2 => (+d : Mm.Buffer = Mm.Buffer{U32.mul(k, 16384), ws2, cs2}; %Alo.settle.with(ds, a, d) : {Sv.Spirv.with_control(_, 4, k) == Mm.Buffers.settle(Sv.Spirv.with_control(Mm.Buffers.with(ds, a, d), 4, k)) : Mm.Buffers}; Se.with_control(Mm.Buffers.with(ds, a, d), 4, k)); \{}} : @b2: Mm.Buffer -> {Sv.Spirv.with_pages(t1, a, Mm.Buffer.settle(b2), k) == Mm.Buffers.settle(Sv.Spirv.with_pages(ds, a, b2, k)) : Mm.Buffers}}(b))); \{}}; \{}}} : @m2: Maybe<&2, Mm.Buffer> -> {Se.Grow(t1, a, n, x, most, Alo.Settled(m2)) == Se.Still(Se.Grow(ds, a, n, x, most, m2)) : Maybe<&2, Mm.Buffers>}}(t9)) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3), _, None{}) == Se.Still(t5) : Maybe<&2, Mm.Buffers>}; By.bool(U32.is_lt(a, 3), p => {Bool.pick(Maybe<&2, Mm.Buffers>, p, Se.Still(t4), None{}) == Se.Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, t4, None{})) : Maybe<&2, Mm.Buffers>}, {==}, {==}))) : Rel(h, order, ts, Sv.Spirv.serve(4, h, ds, a, n, order, ts, gs, xs3, qs), M.Next.if(_, M.Rest{ts, Te.rest.of2(gs), xs3, qs})); next(t5, h, order, ts, Te.rest.of2(gs), xs3, qs)); \{}}}; \{True: \{False: +xs3 => (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(t1, a, n), t8, Se.said(ds, a, n)) : Rel(h, order, ts, Sv.Spirv.serve(2, h, ds, a, n, order, ts, gs, xs3, qs), M.Halt(_, M.Rest{ts, gs, xs3, qs})); halt(t8, h, order, ts, gs, xs3, qs)); \{True: xs3 => Inr{Inl{(Sv.Spirv.Outcome.no_result{}, ({==}, {==}))}}; \{}}}; \{}}}; \{True: \{False: \{False: \{Nil: Inr{Inl{(Sv.Spirv.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}, ({==}, {==}))}}; \{Con: +x2 => +rest => (-t3 = Se.Still(Sv.Spirv.put(ds, a, n, x2)); By.bool(Te.fits.of4(x2), ok => Rel(h, order, ts, Sv.Spirv.input.if(ok, x2, rest, h, ds, a, n, order, ts, gs, qs), M.Input.if(ok, t1, a, n, x2, rest, ts, gs, qs)), (+xs2 = Bool.pick(M.Bytes(), Sv.Spirv.is_short(x2, n), Con{x2, rest}, rest); %Equal.sym(Maybe<&2, Mm.Buffers>, Sv.Spirv.put(t1, a, n, x2), t3, (+k = U32.from_nat(List.length(&2, Word(8n), x2)); +m = U32.and(U32.add(k, 3), 4294967292); +cs = Sv.Spirv.with_control(ds, 4, k); +t6 = Mm.Buffers.at(cs, 1); -t10 = Se.Put(cs, a, m, x2, t6); -t2 = Mm.Buffers.settle(cs); %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(t1, 4, k), t2, Se.with_control(ds, 4, k)) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{_}, Se.Put(_, a, m, x2, Mm.Buffers.at(_, 1))) == t3 : Maybe<&2, Mm.Buffers>}; %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t2, 1), Alo.Settled(t6), Alo.settle.at(cs, 1)) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{t2}, Se.Put(t2, a, m, x2, _)) == t3 : Maybe<&2, Mm.Buffers>}; %Equal.sym(Maybe<&2, Mm.Buffers>, Se.Put(t2, a, m, x2, Alo.Settled(t6)), Se.Still(t10), By.maybe(Mm.Buffer, t6, b => {Se.Put(t2, a, m, x2, Alo.Settled(b)) == Se.Still(Se.Put(cs, a, m, x2, b)) : Maybe<&2, Mm.Buffers>}, {==}, +d => (+at = Lan.U32.div4(a); -t11 = Sv.Spirv.write(x2, at, Mm.Buffer.settle(d)); %Equal.sym(U32, Mm.Buffer.size(Mm.Buffer.settle(d)), Mm.Buffer.size(d), Alo.size.settle(d)) : {Bool.pick(Maybe<&2, Mm.Buffers>, Bool.and(Bool.and(Lan.U32.fits(a, 3), Bool.not(U32.is_lt(_, Lan.U32.div4(a)))), Bool.not(U32.is_lt(U32.mul(U32.sub(_, Lan.U32.div4(a)), 4), m))), Some{Mm.Buffers.with(t2, 1, t11)}, None{}) == Se.Still(Se.Put(cs, a, m, x2, Some{d})) : Maybe<&2, Mm.Buffers>}; %Equal.sym(Mm.Buffer, t11, Mm.Buffer.settle(Sv.Spirv.write(x2, at, d)), Se.write(x2, at, d)) : {Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(d, a, m), Some{Mm.Buffers.with(t2, 1, _)}, None{}) == Se.Still(Se.Put(cs, a, m, x2, Some{d})) : Maybe<&2, Mm.Buffers>}; Se.put.pick(Sv.Spirv.has(d, a, m), cs, Sv.Spirv.write(x2, at, d))))) : {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{t2}, _) == t3 : Maybe<&2, Mm.Buffers>}; By.bool(U32.is_lt(n, k), p => {Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{t2}, Se.Still(t10)) == Se.Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{cs}, t10)) : Maybe<&2, Mm.Buffers>}, {==}, {==}))) : Rel(h, order, ts, Sv.Spirv.input.if(True{}, x2, rest, h, ds, a, n, order, ts, gs, qs), M.Next.if(_, M.Rest{ts, gs, xs2, qs})); next(Sv.Spirv.put(ds, a, n, x2), h, order, ts, gs, xs2, qs)), Inr{Inl{(Te.out_of_memory.of2(), ({==}, {==}))}})); \{}}}; \{True: xs3 => Inr{Inl{(Te.out_of_memory.of2(), ({==}, {==}))}}; \{}}}; \{True: \{False: +xs3 => (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(t1, a, n), t8, Se.said(ds, a, n)) : Rel(h, order, ts, Sv.Spirv.serve(3, h, ds, a, n, order, ts, gs, xs3, qs), M.Ask(_, t1, M.Rest{ts, gs, xs3, qs})); ask(t8, h, ds, order, ts, gs, xs3, qs)); \{True: xs3 => Inl{{==}}; \{}}}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @b22: Bool -> @+xs3: M.Bytes() -> Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b02, WCon{b12, WCon{b22, Word.zero(29n)}}}}, h, ds, a, n, order, ts, gs, xs3, qs), M.Serve(U32{WCon{b02, WCon{b12, WCon{b22, Word.zero(29n)}}}}, t1, a, n, M.Rest{ts, gs, xs3, qs}, t7))}(b0, b1, b2, xs)), e => Inl{high(b0, b1, b2, w, t1, a, n, M.Rest{ts, gs, xs, qs}, t7, e)})
