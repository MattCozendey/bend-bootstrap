import Base
import ../../../../../Shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ./model.bend as M
import ./settle.bend as Se

# What the host does after a dispatch is what the model says
# ==========================================================

def Grows() -> Data:
  List<&2, Maybe<&2, Nat>>

# both start a dispatch, with the same buffers but for the marks
def Starts(+h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +c: M.Cfg) -> Data:
  Sigma<&2, &2, Mm.Buffers, +ds => Sigma<&2, &2, Grows(), +gs => Sigma<&2, &2, M.Bytes(), +xs => Sigma<&2, &2, M.Bytes(), +qs =>
    K.P2({x == Sv.Spirv.dispatch(h, ds, order, ts, gs, xs, qs) : Sv.Spirv.Next}, {c == M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}) : M.Cfg})>>>>

# the model is where nothing is defined, or the host x and the model c end the same way, or both start a dispatch
def Rel(+h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +c: M.Cfg) -> Data:
  Either<&2, &2, {c == M.Cfg.bad{} : M.Cfg}, Either<&2, &2, Sigma<&2, &2, Oc.Outcome, +o => K.P2({x == Sv.Spirv.Next.end{o} : Sv.Spirv.Next}, {c == M.Cfg.end{o} : M.Cfg})>, Starts(h, order, ts, x, c)>>

def next(m: Maybe<&2, Mm.Buffers>, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.or_bad(Maybe.map(&2, Mm.Buffers, Sv.Spirv.Next, cs => Sv.Spirv.dispatch(h, cs, order, ts, gs, xs, qs), m)), M.Next.if(Se.Still(m), M.Rest{ts, gs, xs, qs})):
  match m:
    case None{}:
      Inl{{==}}
    case Some{+ds}:
      Inr{Inr{(ds, (gs, (xs, (qs, ({==}, {==})))))}}

def input.if(ok: Bool, +x: List<&2, Word(8n)>, +rest: M.Bytes(), +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.input.if(ok, x, rest, h, ds, a, n, order, ts, gs, qs), M.Input.if(ok, Mm.Buffers.settle(ds), a, n, x, rest, ts, gs, qs)):
  match ok:
    case True{}:
      +xs = Bool.pick(M.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest)
      %Equal.sym(Maybe<&2, Mm.Buffers>, Sv.Spirv.put(Mm.Buffers.settle(ds), a, n, x), Se.Still(Sv.Spirv.put(ds, a, n, x)), Se.put(ds, a, n, x)) :
        Rel(h, order, ts, Sv.Spirv.input.if(True{}, x, rest, h, ds, a, n, order, ts, gs, qs), M.Next.if(_, M.Rest{ts, gs, xs, qs}))
      next(Sv.Spirv.put(ds, a, n, x), h, order, ts, gs, xs, qs)
    case False{}:
      Inr{Inl{(Oc.Outcome.out_of_memory{}, ({==}, {==}))}}

def input(ins: M.Bytes(), +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.input(ins, h, ds, a, n, order, ts, gs, qs), M.Input(Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, ins, qs})):
  match ins:
    case Nil{}:
      Inr{Inl{(Oc.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}, ({==}, {==}))}}
    case Con{+x, +rest}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), x, rest, h, ds, a, n, order, ts, gs, qs)

def halt(out: Maybe<&2, List<&2, Word(8n)>>, +h: Sv.Spirv.Host, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.or_bad(Maybe.map(&2, List<&2, Word(8n)>, Sv.Spirv.Next, out => Sv.Spirv.Next.end{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}}, out)),
    M.Halt(out, M.Rest{ts, gs, xs, qs})):
  match out:
    case None{}:
      Inl{{==}}
    case Some{+y}:
      Inr{Inl{(Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), y}, ({==}, {==}))}}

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
    case 1n+p WCon{True{}, r}:
      False{}
    case 1n+p WCon{False{}, r}:
      Zero(p, r)

def zero.is(n: Nat, w: Word(n), h: {Zero(n, w) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +r}:
      K.ff({WCon{True{}, r} == Word.zero(1n+p) : Word(1n+p)}, h)
    case 1n++p WCon{False{}, +r}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, r, Word.zero(p), zero.is(p, r, h))

# what holds for each word that is not 0, by its lowest bit
def lowest(-P: @-w: Word(29n) -> Data, w: Word(29n), z: {Zero(29n, w) == False{} : Bool},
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

def high(b0: Bool, b1: Bool, b2: Bool, w: Word(29n), +m: Mm.Buffers, +a: U32, +n: U32, +r: M.Rest, +most: U32, z: {Zero(29n, w) == False{} : Bool}) ->
  {M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}:
  match b0 b1 b2:
    case False{} False{} False{}:
      lowest(w => {M.Serve(U32{WCon{False{}, WCon{False{}, WCon{False{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} False{} False{}:
      lowest(w => {M.Serve(U32{WCon{True{}, WCon{False{}, WCon{False{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} True{} False{}:
      lowest(w => {M.Serve(U32{WCon{False{}, WCon{True{}, WCon{False{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} True{} False{}:
      lowest(w => {M.Serve(U32{WCon{True{}, WCon{True{}, WCon{False{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} False{} True{}:
      lowest(w => {M.Serve(U32{WCon{False{}, WCon{False{}, WCon{True{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} False{} True{}:
      lowest(w => {M.Serve(U32{WCon{True{}, WCon{False{}, WCon{True{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case False{} True{} True{}:
      lowest(w => {M.Serve(U32{WCon{False{}, WCon{True{}, WCon{True{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})
    case True{} True{} True{}:
      lowest(w => {M.Serve(U32{WCon{True{}, WCon{True{}, WCon{True{}, w}}}}, m, a, n, r, most) == M.Cfg.bad{} : M.Cfg}, w, z, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==}, r => {==})

# The others
# ----------

def low(b0: Bool, b1: Bool, b2: Bool, +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}}, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match b0 b1 b2:
    case False{} False{} False{}:
      Inr{Inr{(ds, (gs, (xs, (qs, ({==}, {==})))))}}
    case True{} False{} False{}:
      input(xs, h, ds, a, n, order, ts, gs, qs)
    case False{} True{} False{}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(Mm.Buffers.settle(ds), a, n), Sv.Spirv.said(ds, a, n), Se.said(ds, a, n)) :
        Rel(h, order, ts, Sv.Spirv.serve(2, h, ds, a, n, order, ts, gs, xs, qs), M.Halt(_, M.Rest{ts, gs, xs, qs}))
      halt(Sv.Spirv.said(ds, a, n), h, order, ts, gs, xs, qs)
    case True{} True{} False{}:
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.said(Mm.Buffers.settle(ds), a, n), Sv.Spirv.said(ds, a, n), Se.said(ds, a, n)) :
        Rel(h, order, ts, Sv.Spirv.serve(3, h, ds, a, n, order, ts, gs, xs, qs), M.Ask(_, Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}))
      ask(Sv.Spirv.said(ds, a, n), h, ds, order, ts, gs, xs, qs)
    case False{} False{} True{}:
      +x = Sv.Spirv.answer(gs)
      +most = Sv.Spirv.Host.most(h)
      %Equal.sym(Maybe<&2, Mm.Buffers>, Sv.Spirv.grow(Mm.Buffers.settle(ds), a, n, x, most), Se.Still(Sv.Spirv.grow(ds, a, n, x, most)), Se.grow(ds, a, n, x, most)) :
        Rel(h, order, ts, Sv.Spirv.serve(4, h, ds, a, n, order, ts, gs, xs, qs), M.Next.if(_, M.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}))
      next(Sv.Spirv.grow(ds, a, n, x, most), h, order, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs)
    case True{} False{} True{}:
      Inr{Inl{(Oc.Outcome.out_of_memory{}, ({==}, {==}))}}
    case False{} True{} True{}:
      Inr{Inl{(Oc.Outcome.no_result{}, ({==}, {==}))}}
    case True{} True{} True{}:
      Inl{{==}}

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(29n), +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes(), e: {Zero(29n, w) == z : Bool}) ->
  Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match z:
    case True{}:
      %Equal.sym(Word(29n), w, Word.zero(29n), zero.is(29n, w, e)) :
        Rel(h, order, ts, Sv.Spirv.serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      low(b0, b1, b2, h, ds, a, n, order, ts, gs, xs, qs)
    case False{}:
      Inl{high(b0, b1, b2, w, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h), e)}

# LAW: the two are the same for each status
def serve(s: U32, +h: Sv.Spirv.Host, +ds: Mm.Buffers, +a: U32, +n: U32, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Grows(), +xs: M.Bytes(), +qs: M.Bytes()) ->
  Rel(h, order, ts, Sv.Spirv.serve(s, h, ds, a, n, order, ts, gs, xs, qs), M.Serve(s, Mm.Buffers.settle(ds), a, n, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by(Zero(29n, w), b0, b1, b2, w, h, ds, a, n, order, ts, gs, xs, qs, {==})
