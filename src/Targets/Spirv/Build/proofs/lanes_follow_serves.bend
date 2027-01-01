import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/sure.bend as Su
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_follow.bend as F
import ./lanes_follow_gift.bend as Fg

# The requests that no lane goes on behind
# ========================================
#
# For the steps behind a way (Tail.law of ./lanes_follow_way.bend). LEMMA serves: when the machine of the model ends a dispatch and asks for something else than nothing (0), a request (3) or pages (4), and the first input is longer than any input may be, the run
# of the model ends there, or the machine asked for nothing that there is.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Long(+x: List<&2, Word(8n)>) -> Data:
  {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == False{} : Bool}

# the step c for the status s
def Then(+s: U32, +c: Md.Cfg) -> Data:
  Either<&2, &2, Either<&2, &2, {s == 0 : U32}, {s == 4 : U32}>, Either<&2, &2, {s == 3 : U32}, Either<&2, &2, Yes(F.Is.end(c)), Yes(Tu.is_bad(c))>>>

def Bits(+b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29())) -> U32:
  U32{WCon{b0, WCon{b1, WCon{b2, w}}}}

def after.high(b0: Bool, b1: Bool, b2: Bool, +w: Word(Nu.n29()), +a: U32, +most: U32, +z: {Sr.Zero(Nu.n29(), w) == False{} : Bool}) -> {Su.After(Bits(b0, b1, b2, w), a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}:
  match b0 b1 b2:
    case False{} False{} False{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{False{}, WCon{False{}, WCon{False{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case True{} False{} False{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{True{}, WCon{False{}, WCon{False{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case False{} True{} False{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{False{}, WCon{True{}, WCon{False{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case True{} True{} False{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{True{}, WCon{True{}, WCon{False{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case False{} False{} True{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{False{}, WCon{False{}, WCon{True{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case True{} False{} True{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{True{}, WCon{False{}, WCon{True{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case False{} True{} True{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{False{}, WCon{True{}, WCon{True{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))
    case True{} True{} True{}:
      Sr.lowest(Nu.n29(), w => {Su.After(U32{WCon{True{}, WCon{True{}, WCon{True{}, w}}}}, a, Md.Cfg.bad{}, most) == Md.Cfg.bad{} : Md.Cfg}, w, z, Sr.constant(Nu.n29(), Md.Cfg.bad{}))

def halt(o: Maybe<&2, List<&2, Word(8n)>>, r: Md.Rest) -> Either<&2, &2, Yes(F.Is.end(Md.Halt(o, r))), Yes(Tu.is_bad(Md.Halt(o, r)))>:
  match o r:
    case Some{_} Md.Rest{_, _, _, _}:
      Inl{{==}}
    case None{} _:
      Inr{{==}}

def input(+m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +lg: Long(x)) -> Yes(F.Is.end(Md.Input(m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}))):
  %Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), False{}, lg) : Yes(F.Is.end(Md.Input.if(_, m, a, n, x, xs, ts, gs, qs)))
  {==}

def Step(+s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +r: Md.Rest, +most: U32) -> Md.Cfg:
  Su.After(s, a, Md.Serve(s, m, a, n, r, most), most)

def low(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +lg: Long(x)) -> Then(Bits(b0, b1, b2, Word.zero(Nu.n29())), Step(Bits(b0, b1, b2, Word.zero(Nu.n29())), m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most)):
  match b0 b1 b2:
    case False{} False{} False{}:
      Inl{Inl{{==}}}
    case True{} False{} False{}:
      Inr{Inr{Inl{input(m, a, n, ts, gs, x, xs, qs, lg)}}}
    case False{} True{} False{}:
      Inr{Inr{halt(Sv.Spirv.said(m, a, n), Md.Rest{ts, gs, Con{x, xs}, qs})}}
    case True{} True{} False{}:
      Inr{Inl{{==}}}
    case False{} False{} True{}:
      Inl{Inr{{==}}}
    case True{} False{} True{}:
      Inr{Inr{Inl{{==}}}}
    case False{} True{} True{}:
      Inr{Inr{Inl{{==}}}}
    case True{} True{} True{}:
      Inr{Inr{Inr{{==}}}}

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +lg: Long(x), +e: {Sr.Zero(Nu.n29(), w) == z : Bool}) -> Then(Bits(b0, b1, b2, w), Step(Bits(b0, b1, b2, w), m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most)):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) : Then(Bits(b0, b1, b2, _), Step(Bits(b0, b1, b2, _), m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most))
      low(b0, b1, b2, m, a, n, ts, gs, x, xs, qs, most, lg)
    case False{}:
      Inr{Inr{Inr{
        (%Equal.sym(Md.Cfg, Md.Serve(Bits(b0, b1, b2, w), m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most), Md.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most, e)) : Yes(Tu.is_bad(Su.After(Bits(b0, b1, b2, w), a, _, most)));
          (%Equal.sym(Md.Cfg, Su.After(Bits(b0, b1, b2, w), a, Md.Cfg.bad{}, most), Md.Cfg.bad{}, after.high(b0, b1, b2, w, a, most, e)) : Yes(Tu.is_bad(_)); {==}))}}}

# LEMMA
def serves(s: U32, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +lg: Long(x)) -> Then(s, Step(s, m, a, n, Md.Rest{ts, gs, Con{x, xs}, qs}, most)):
  match s:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}}:
      by(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, ts, gs, x, xs, qs, most, lg, {==})

# An input that is longer than any may be
# ---------------------------------------
def many(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Word.zero(8n), many(p)}

def many.size(n: Nat) -> {List.length(&2, Word(8n), many(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), many(p)), p, many.size(p))

def over.all() -> {U32.from_nat(1n+U32.to_nat(4294967295)) == 0 : U32}:
  +n = {U32.to_nat(4294967295) : Nat}
  Equal.trans(U32, U32.from_nat(1n+n), Gr.U(1n+n), 0, Nm.u32.from(1n+n), Equal.trans(U32, Gr.U(1n+n), U32.add(Gr.U(1n), Gr.U(n)), 0, Gr.nat(1n, n), (%Equal.sym(U32, Gr.U(n), 4294967295, Fg.back(4294967295)) : {U32.add(Gr.U(1n), _) == 0 : U32}; {==})))

def Much() -> List<&2, Word(8n)>:
  many(1n+U32.to_nat(4294967295))

# LEMMA
def much() -> Long(Much()):
  %Equal.sym(Nat, List.length(&2, Word(8n), Much()), 1n+U32.to_nat(4294967295), many.size(1n+U32.to_nat(4294967295))) : {Sv.Spirv.input.fits(_) == False{} : Bool}
  %Equal.sym(U32, U32.from_nat(1n+U32.to_nat(4294967295)), 0, over.all()) : {Nat.is_eq(U32.to_nat(_), 1n+U32.to_nat(4294967295)) == False{} : Bool}
  {==}
