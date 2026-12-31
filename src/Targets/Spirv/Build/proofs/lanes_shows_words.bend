# lanes: the words that a turn that shows leaves
# ==============================================
#
# As buffers before and after the turn: the words behind the registers and before the links (./lanes_shows_stay.bend), and the registers that it does not write.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_show_code.bend as Sc
import ./lanes_shows_run.bend as Sr
import ./lanes_show_space.bend as Ss
import ./lanes_shows_stay.bend as Sy

# One word
# --------

# the word i is the same before and after
def Same(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(u, 0, i) == Me.Read(v, 0, i) : Maybe<&2, U32>}

def read(+ds: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +t0: St.There(cs, bs), +t1: St.There(ds, bs), +e: {St.Get(ds, bs, 0, i) == St.Get(cs, bs, 0, i) : Maybe<&2, U32>}) -> Same(St.After(ds, bs), St.After(cs, bs), i):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, i), St.Get(ds, bs, 0, i), Me.Read(St.After(cs, bs), 0, i), St.get(ds, bs, 0, i, t1),
    Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, i), St.Get(cs, bs, 0, i), Me.Read(St.After(cs, bs), 0, i), e, Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, i), St.Get(cs, bs, 0, i), St.get(cs, bs, 0, i, t0))))

# Registers
# ---------

# Show leaves the word, and it is not the register of the free memory
def Low(+i: U32) -> Data:
  K.P2(Ss.Free(i), {U32.is_eq(16, i) == False{} : Bool})

def low.records(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +j: U32, +l: {U32.is_le(64, j) == False{} : Bool}, +ne: {U32.is_eq(16, j) == False{} : Bool}, s: Rs.Slots(es, i, rel, bs, a, sz)) ->
  {St.Get(Rs.All(es, rel, i, a, cs), bs, 0, j) == St.Get(cs, bs, 0, j) : Maybe<&2, U32>}:
  match es s:
    case Nil{} _:
      {==}
    case Con{+e, +rest} Tuple{Tuple{+o, _}, t}:
      +ps = Rs.One.recs(e, rel, i, a)
      Equal.trans(Maybe<&2, U32>, St.Get(Rs.All(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs)), bs, 0, j), St.Get(Kn.Over(ps, cs), bs, 0, j), St.Get(cs, bs, 0, j),
        low.records(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(ps, cs), bs, sz, j, l, ne, t), Kn.not.over(ps, cs, bs, 0, j, Sr.one.reg(e, rel, i, a, j, o, l, ne)))

def low(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +j: U32, +by: Sc.Beyond(rel), +lo: Low(j), +sl: Rs.Slots(es, 0, rel, bs, a, sz)) ->
  {St.Get(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs, 0, j) == St.Get(cs, bs, 0, j) : Maybe<&2, U32>}:
  (+fr, +ne) = lo
  (_, (_, +l)) = fr
  +c1 = Rs.All(es, rel, 0, a, cs)
  Equal.trans(Maybe<&2, U32>, St.Get(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs, 0, j), St.Get(c1, bs, 0, j), St.Get(cs, bs, 0, j),
    Ss.shown.keeps(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, c1, bs, j, fr, by), low.records(es, rel, 0, a, cs, bs, sz, j, l, ne, sl))

# these registers
def Lows(js: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(Low(j), Lows(rest))

def Sames(js: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(Same(u, v, j), Sames(rest, u, v))

def lows(js: List<&2, U32>, +es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +sz: Nat, +by: Sc.Beyond(rel), +sl: Rs.Slots(es, 0, rel, bs, a, sz),
  +t0: St.There(cs, bs), +t1: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs), h: Lows(js)) -> Sames(js, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs), St.After(cs, bs)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, rest} Tuple{+lo, more}:
      (read(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), cs, bs, j, t0, t1, low(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs, bs, sz, j, by, lo, sl)),
        lows(rest, es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs, bs, sz, by, sl, t0, t1, more))

# those that a state speaks of: the three of a question, the high halves, and the pages that there are
def Regs() -> List<&2, U32>:
  [0, 1, 5, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 51, 54, 55, 57]

def regs.low() -> Lows(Regs()):
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  (((({==}, {==}), ({==}, {==})), {==}),
  Unit{})))))))))))))))))))))))))

# The words behind them
# ---------------------

def Slots(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(n, u, 0, 64n, v, 0, 64n)

# LEMMA
def slots(n: Nat, +es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(lk), +l: Gc.Le(Rl.Count(es), 8n), +le: Gc.Le(Nat.add(64n, n), lk),
  +t0: St.There(cs, bs), +t1: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs)) -> Slots(n, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), St.After(cs, bs)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +i = Nat.add(64n, p)
      +le1 = K.le.trans(Nat.add(64n, p), Nat.add(64n, 1n+p), lk, Li.le([p], [], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), le)
      +s = {(K.le.add(64n, p), K.le.trans(1n+i, Nat.add(64n, 1n+p), lk, Li.le([p], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), le)) : Sy.Slot(lk, i)}
      (read(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), cs, bs, Gr.U(i), t0, t1, Sy.slot(es, b, q, g, t, m, b3, b0, lk, a, tp, st, lm, nb, cs, bs, i, k, l, s)),
        slots(p, es, b, q, g, t, m, b3, b0, lk, a, tp, st, lm, nb, cs, bs, k, l, le1, t0, t1))
