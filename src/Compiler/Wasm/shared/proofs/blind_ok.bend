# Facts about Wasm: a run by blind steps is a run of the model
# ============================================================
#
# Near: the run of the model, for some bits of the engine, is where the run by the steps
# of blind.bend is, or as many steps behind as nops come first there.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Shared/num/float.bend as Fl
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/numop.bend as Q
import ./blind.bend as Bl
import ../flo.bend as Fo
import ./canon.bend as Cn
import ./bits_kept.bend as Bk
import ./run.bend as R
import ./model.bend as Ml
import ./found.bend as Fd

def Values() -> Data:
  List<&2, Sx.Wasm.Value>

def On(k: Fd.Code(), lb: List<&2, Ex.Wasm.Label>, rn: Nat, st: Values(), ls: Values(), fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> R.Cfg:
  R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}

def Put(ls: Values(), t: U32, v: Sx.Wasm.Value) -> Values():
  Ex.Wasm.put(Sx.Wasm.Value, ls, t, v)

# Locals
# ------

def at.if(z: Bool, +x: Sx.Wasm.Value, +y: Sx.Wasm.Value, +r: Values(), +t: U32, +old: Sx.Wasm.Value, +ez: {U32.is_zero(t) == z : Bool}, h: {Ex.Wasm.at.if(Sx.Wasm.Value, z, x, u => Ex.Wasm.at(Sx.Wasm.Value, r, U32.sub(t, 1))) == Some{old} : Maybe<&2, Sx.Wasm.Value>},
  ih: @g: {Ex.Wasm.at(Sx.Wasm.Value, r, U32.sub(t, 1)) == Some{old} : Maybe<&2, Sx.Wasm.Value>} -> {Ex.Wasm.at(Sx.Wasm.Value, Put(r, U32.sub(t, 1), y), U32.sub(t, 1)) == Some{y} : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, z, x, y, r, u => Put(r, U32.sub(t, 1), y)), t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(t), True{}, ez) : {Ex.Wasm.at.if(Sx.Wasm.Value, _, y, u => Ex.Wasm.at(Sx.Wasm.Value, r, U32.sub(t, 1))) == Some{y} : Maybe<&2, Sx.Wasm.Value>}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(t), False{}, ez) : {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, Put(r, U32.sub(t, 1), y), U32.sub(t, 1))) == Some{y} : Maybe<&2, Sx.Wasm.Value>}
      ih(h)

def at.put(ls: Values(), +t: U32, +y: Sx.Wasm.Value, +old: Sx.Wasm.Value, h: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{old} : Maybe<&2, Sx.Wasm.Value>}) -> {Ex.Wasm.at(Sx.Wasm.Value, Put(ls, t, y), t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}:
  match ls:
    case Nil{}:
      K.none.some(Sx.Wasm.Value, {Ex.Wasm.at(Sx.Wasm.Value, Nil{}, t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}, old, h)
    case Con{+x, +r}:
      at.if(U32.is_zero(t), x, y, r, t, old, {==}, h, g => at.put(r, U32.sub(t, 1), y, old, g))

def put.if(z: Bool, +x: Sx.Wasm.Value, +y: Sx.Wasm.Value, +w: Sx.Wasm.Value, +r: Values(), +t: U32, +ez: {U32.is_zero(t) == z : Bool}, ih: {Put(Put(r, U32.sub(t, 1), y), U32.sub(t, 1), w) == Put(r, U32.sub(t, 1), w) : Values()}) ->
  {Put(Ex.Wasm.put.if(Sx.Wasm.Value, z, x, y, r, u => Put(r, U32.sub(t, 1), y)), t, w) == Ex.Wasm.put.if(Sx.Wasm.Value, z, x, w, r, u => Put(r, U32.sub(t, 1), w)) : Values()}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(t), True{}, ez) : {Ex.Wasm.put.if(Sx.Wasm.Value, _, y, w, r, u => Put(r, U32.sub(t, 1), w)) == Con{w, r} : Values()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(t), False{}, ez) : {Ex.Wasm.put.if(Sx.Wasm.Value, _, x, w, Put(r, U32.sub(t, 1), y), u => Put(Put(r, U32.sub(t, 1), y), U32.sub(t, 1), w)) == Con{x, Put(r, U32.sub(t, 1), w)} : Values()}
      Equal.cong(Values(), Values(), q => Con{x, q}, Put(Put(r, U32.sub(t, 1), y), U32.sub(t, 1), w), Put(r, U32.sub(t, 1), w), ih)

def put.put(ls: Values(), +t: U32, +y: Sx.Wasm.Value, +w: Sx.Wasm.Value) -> {Put(Put(ls, t, y), t, w) == Put(ls, t, w) : Values()}:
  match ls:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      put.if(U32.is_zero(t), x, y, w, r, t, {==}, put.put(r, U32.sub(t, 1), y, w))

# The code Canon
# --------------

def Trail(j: Nat) -> List<&2, Fo.Is>:
  List.drop(&2, Fo.Is, Fo.Canon(), j)

def Wide(w: Word(32n)) -> Word(64n):
  Sd.Word.extend(32n, 32n, False{}, w)

def Number(x: Word(64n)) -> Bool:
  Ex.Wasm.irelop(64n, Sx.Wasm.Relop.lt{False{}}, Word.and(64n, x, H.W64(0, 2147483647)), H.W64(0, 2139095041))

def Pick(b: Bool, +x: Word(64n)) -> Sx.Wasm.Value:
  Bool.pick(Sx.Wasm.Value, U32.is_zero(Bool.to_u32(b)), Sx.Wasm.Value.i64{H.W64(0, 2143289344)}, Sx.Wasm.Value.i64{x})

def seg.one(+fx: Ex.Wasm.Fixed, +t: U32, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), -fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, -cs: List<&2, Nat>, -w: Word(32n)) ->
  {Ml.Real.steps(4n, fx, On(Bl.Is.code(Fo.Canon(), t, k), lb, rn, Con{Sx.Wasm.Value.f32{w}, st}, ls, fs, s, cs)) ==
    On(Bl.Is.code(Trail(4n), t, k), lb, rn, Con{Sx.Wasm.Value.i64{H.W64(0, 2143289344)}, Con{Sx.Wasm.Value.i64{Wide(w)}, st}}, Put(ls, t, Sx.Wasm.Value.i64{Wide(w)}), fs, s, cs) : R.Cfg}:
  match s:
    case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}:
      {==}

def seg.get(+fx: Ex.Wasm.Fixed, +t: U32, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +v: Sx.Wasm.Value,
  h: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ml.Real.steps(1n, fx, On(Bl.Is.code(Trail(4n), t, k), lb, rn, st, ls, fs, s, cs)) == On(Bl.Is.code(Trail(5n), t, k), lb, rn, Con{v, st}, ls, fs, s, cs) : R.Cfg}:
  Equal.cong(Maybe<&2, Sx.Wasm.Value>, R.Cfg, m => On(Bl.Is.code(Trail(5n), t, k), lb, rn, Con{Maybe.default(&2, Sx.Wasm.Value, m, Sx.Wasm.Value.i32{0}), st}, ls, fs, s, cs), Ex.Wasm.at(Sx.Wasm.Value, ls, t), Some{v}, h)

def seg.test(+fx: Ex.Wasm.Fixed, +t: U32, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), -fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, -cs: List<&2, Nat>, -x: Word(64n)) ->
  {Ml.Real.steps(6n, fx, On(Bl.Is.code(Trail(5n), t, k), lb, rn, Con{Sx.Wasm.Value.i64{x}, Con{Sx.Wasm.Value.i64{H.W64(0, 2143289344)}, Con{Sx.Wasm.Value.i64{x}, st}}}, ls, fs, s, cs)) ==
    On(k, lb, rn, Con{Pick(Number(x), x), st}, Put(ls, t, Pick(Number(x), x)), fs, s, cs) : R.Cfg}:
  match s:
    case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}:
      {==}

def pick.if(b: Bool, +w: Word(32n)) -> {Pick(b, H.W64(0, U32{w})) == Bl.Canon.value(F32.Float32.canon.if(w, b)) : Sx.Wasm.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def number(+w: Word(32n)) -> {Number(H.W64(0, U32{w})) == Cn.Is.number(w) : Bool}:
  %Equal.sym(Word(64n), Word.and(64n, H.W64(0, U32{w}), H.W64(0, 2147483647)), H.W64(U32.and(0, 0), U32.and(U32{w}, 2147483647)), H.and(0, U32{w}, 0, 2147483647)) :
    {Ex.Wasm.irelop(64n, Sx.Wasm.Relop.lt{False{}}, _, H.W64(0, 2139095041)) == Cn.Is.number(w) : Bool}
  H.is_lt(0, U32.and(U32{w}, 2147483647), 0, 2139095041)

def picked(+w: Word(32n)) -> {Pick(Number(Wide(w)), Wide(w)) == Bl.Canon.value(F32.Float32.canon(w)) : Sx.Wasm.Value}:
  %Equal.sym(Word(64n), Wide(w), H.W64(0, U32{w}), H.extend_u(U32{w})) : {Pick(Number(_), _) == Bl.Canon.value(F32.Float32.canon(w)) : Sx.Wasm.Value}
  %Equal.sym(Bool, Number(H.W64(0, U32{w})), Cn.Is.number(w), number(w)) : {Pick(_, H.W64(0, U32{w})) == Bl.Canon.value(F32.Float32.canon(w)) : Sx.Wasm.Value}
  pick.if(Cn.Is.number(w), w)

def canon(+fx: Ex.Wasm.Fixed, +t: U32, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +w: Word(32n), +old: Sx.Wasm.Value,
  h: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{old} : Maybe<&2, Sx.Wasm.Value>}) ->
  {Ml.Real.steps(11n, fx, On(Bl.Is.code(Fo.Canon(), t, k), lb, rn, Con{Sx.Wasm.Value.f32{w}, st}, ls, fs, s, cs)) ==
    On(k, lb, rn, Con{Bl.Canon.value(F32.Float32.canon(w)), st}, Put(ls, t, Bl.Canon.value(F32.Float32.canon(w))), fs, s, cs) : R.Cfg}:
  +x = {Sx.Wasm.Value.i64{Wide(w)} : Sx.Wasm.Value}
  +n = {Sx.Wasm.Value.i64{H.W64(0, 2143289344)} : Sx.Wasm.Value}
  +l2 = Put(ls, t, x)
  +end = {On(k, lb, rn, Con{Bl.Canon.value(F32.Float32.canon(w)), st}, Put(ls, t, Bl.Canon.value(F32.Float32.canon(w))), fs, s, cs) : R.Cfg}
  %Equal.sym(R.Cfg, Ml.Real.steps(4n, fx, On(Bl.Is.code(Fo.Canon(), t, k), lb, rn, Con{Sx.Wasm.Value.f32{w}, st}, ls, fs, s, cs)), On(Bl.Is.code(Trail(4n), t, k), lb, rn, Con{n, Con{x, st}}, l2, fs, s, cs), seg.one(fx, t, k, lb, rn, st, ls, fs, s, cs, w)) :
    {Ml.Real.steps(7n, fx, _) == end : R.Cfg}
  %Equal.sym(R.Cfg, Ml.Real.steps(1n, fx, On(Bl.Is.code(Trail(4n), t, k), lb, rn, Con{n, Con{x, st}}, l2, fs, s, cs)), On(Bl.Is.code(Trail(5n), t, k), lb, rn, Con{x, Con{n, Con{x, st}}}, l2, fs, s, cs),
    seg.get(fx, t, k, lb, rn, Con{n, Con{x, st}}, l2, fs, s, cs, x, at.put(ls, t, x, old, h))) :
    {Ml.Real.steps(6n, fx, _) == end : R.Cfg}
  %Equal.sym(R.Cfg, Ml.Real.steps(6n, fx, On(Bl.Is.code(Trail(5n), t, k), lb, rn, Con{x, Con{n, Con{x, st}}}, l2, fs, s, cs)), On(k, lb, rn, Con{Pick(Number(Wide(w)), Wide(w)), st}, Put(l2, t, Pick(Number(Wide(w)), Wide(w))), fs, s, cs),
    seg.test(fx, t, k, lb, rn, st, l2, fs, s, cs, Wide(w))) : {_ == end : R.Cfg}
  %Equal.sym(Sx.Wasm.Value, Pick(Number(Wide(w)), Wide(w)), Bl.Canon.value(F32.Float32.canon(w)), picked(w)) : {On(k, lb, rn, Con{_, st}, Put(l2, t, _), fs, s, cs) == end : R.Cfg}
  %Equal.sym(Values(), Put(l2, t, Bl.Canon.value(F32.Float32.canon(w))), Put(ls, t, Bl.Canon.value(F32.Float32.canon(w))), put.put(ls, t, x, Bl.Canon.value(F32.Float32.canon(w)))) :
    {On(k, lb, rn, Con{Bl.Canon.value(F32.Float32.canon(w)), st}, _, fs, s, cs) == end : R.Cfg}
  {==}

# The step of an instruction on floats
# ------------------------------------

def With(s: Ex.Wasm.Store, b: Cn.Bits()) -> Ex.Wasm.Store:
  Bk.With(s, b)

# x gives a float w1, that Canon makes w
def Floats(-fx: Ex.Wasm.Fixed, -x: Sx.Wasm.Instr, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), -s: Ex.Wasm.Store, -b: Cn.Bits(), -w: Word(32n), -st2: Values()) -> Data:
  Sigma<&2, &2, Word(32n), w1 => Sigma<&2, &2, Cn.Bits(), b1 => K.P2(
    {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls}, With(s, b1)} : Ex.Wasm.Step},
    {F32.Float32.canon(w1) == w : Word(32n)})>>

def How.word(h: Bl.How, w: Word(32n)) -> Word(32n):
  match h:
    case Bl.How.float{v, _}:
      v
    case _:
      w

def How.rest(h: Bl.How, st: Values()) -> Values():
  match h:
    case Bl.How.float{_, r}:
      r
    case _:
      st

def How.is_float(h: Bl.How) -> Bool:
  match h:
    case Bl.How.float{_, _}:
      True{}
    case _:
      False{}

def not_float(-G: Type, -h: Bl.How, -w: Word(32n), -r: Values(), e: {h == Bl.How.float{w, r} : Bl.How}, f: {How.is_float(h) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, How.is_float(h), True{}, Equal.sym(Bool, How.is_float(h), False{}, f), Equal.cong(Bl.How, Bool, x => How.is_float(x), h, Bl.How.float{w, r}, e)))

def bits.with(s: Ex.Wasm.Store, -b: Cn.Bits()) -> {Ex.Wasm.Store.bits(With(s, b)) == b : Cn.Bits()}:
  match s:
    case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}:
      {==}

def given.kept(-k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -ls: Values(), s: Ex.Wasm.Store, -b: Cn.Bits(), -w1: Word(32n), -b1: Cn.Bits(), -r: Values()) ->
  {Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32((w1, b1)), r, With(s, b)), k, lb, rn, ls) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s, b1)} : Ex.Wasm.Step}:
  match s:
    case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}:
      {==}

def given.step(-fx: Ex.Wasm.Fixed, -x: Sx.Wasm.Instr, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), s: Ex.Wasm.Store, -b: Cn.Bits(), -w1: Word(32n), -b1: Cn.Bits(), -st2: Values(), -r: Values(), -o: Fl.Float.Out<32n>,
  e1: {Ex.Wasm.out(22n, 8n, o, b) == (w1, b1) : Word(32n) & Cn.Bits()}, er: {r == st2 : Values()},
  e: {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, o, b)), r, With(s, b)), k, lb, rn, ls) : Ex.Wasm.Step}) ->
  {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls}, With(s, b1)} : Ex.Wasm.Step}:
  %er : {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, _}, ls}, With(s, b1)} : Ex.Wasm.Step}
  %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)), Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, o, b)), r, With(s, b)), k, lb, rn, ls), e) :
    {_ == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s, b1)} : Ex.Wasm.Step}
  %Equal.sym(Word(32n) & Cn.Bits(), Ex.Wasm.out(22n, 8n, o, b), (w1, b1), e1) :
    {Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(_), r, With(s, b)), k, lb, rn, ls) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s, b1)} : Ex.Wasm.Step}
  given.kept(k, lb, rn, ls, s, b, w1, b1, r)

# the engine chose the bits of what o is
def given(-fx: Ex.Wasm.Fixed, -x: Sx.Wasm.Instr, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), s: Ex.Wasm.Store, -b: Cn.Bits(), -w: Word(32n), -st2: Values(), -r: Values(), -o: Fl.Float.Out<32n>,
  +h: {Bl.How.float{F32.Float32.out(o), r} == Bl.How.float{w, st2} : Bl.How},
  e: {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, o, b)), r, With(s, b)), k, lb, rn, ls) : Ex.Wasm.Step}, c: Cn.Chosen(o, b)) -> Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2):
  (+w1, c1) = c
  (+b1, c2) = c1
  (e1, e2) = c2
  (w1, (b1, (given.step(fx, x, k, lb, rn, st, ls, s, b, w1, b1, st2, r, o, e1, Equal.cong(Bl.How, Values(), q => How.rest(q, r), Bl.How.float{F32.Float32.out(o), r}, Bl.How.float{w, st2}, h), e),
    Equal.trans(Word(32n), F32.Float32.canon(w1), F32.Float32.out(o), w, e2, Equal.cong(Bl.How, Word(32n), q => How.word(q, w), Bl.How.float{F32.Float32.out(o), r}, Bl.How.float{w, st2}, h)))))

def floats.unop(+fx: Ex.Wasm.Fixed, +t: Sx.Wasm.Numtype, +o: Sx.Wasm.Unop, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +s: Ex.Wasm.Store, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), h: {Bl.How.unop(o, st) == Bl.How.float{w, st2} : Bl.How}) -> Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2):
  match st:
    case Nil{}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Nil{}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, r}, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, r}, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, +r}:
      given(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, r}, ls, s, b, w, st2, r, Ex.Wasm.funop(23n, 8n, o, a), h,
        Equal.cong(Cn.Bits(), Ex.Wasm.Step, q => Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, Ex.Wasm.funop(23n, 8n, o, a), q)), r, With(s, b)), k, lb, rn, ls), Ex.Wasm.Store.bits(With(s, b)), b, bits.with(s, b)), Cn.chosen(Ex.Wasm.funop(23n, 8n, o, a), b))
    case Con{Sx.Wasm.Value.f64{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, +r}:
      not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, r}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})

def nil_one(-G: Type, a: Sx.Wasm.Value, -o: Sx.Wasm.Binop, -w: Word(32n), -st2: Values(), h: {Bl.How.binop(o, Con{a, Nil{}}) == Bl.How.float{w, st2} : Bl.How}) -> G:
  match a:
    case Sx.Wasm.Value.i32{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.i64{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.f32{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.f64{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.v128{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.null{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.func{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.exn{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.extern{z}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})

def floats.binop(+fx: Ex.Wasm.Fixed, +t: Sx.Wasm.Numtype, +o: Sx.Wasm.Binop, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +s: Ex.Wasm.Store, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), h: {Bl.How.binop(o, st) == Bl.How.float{w, st2} : Bl.How}) -> Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2):
  match st:
    case Nil{}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Nil{}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{+a, Nil{}}:
      nil_one(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{a, Nil{}}, ls, s, b, w, st2), a, o, w, st2, h)
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i32{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.i64{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      given(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2, r, Ex.Wasm.fbinop(23n, 8n, o, c, a), h,
        Equal.cong(Cn.Bits(), Ex.Wasm.Step, q => Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, Ex.Wasm.fbinop(23n, 8n, o, c, a), q)), r, With(s, b)), k, lb, rn, ls), Ex.Wasm.Store.bits(With(s, b)), b, bits.with(s, b)), Cn.chosen(Ex.Wasm.fbinop(23n, 8n, o, c, a), b))
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f32{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.f64{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.v128{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.null{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.func{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.exn{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.i32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.i64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.f32{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.f64{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.v128{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.null{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.func{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.exn{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, Con{Sx.Wasm.Value.extern{a}, Con{Sx.Wasm.Value.extern{c}, r}}, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})

def floats(+fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +s: Ex.Wasm.Store, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), h: {Bl.How.of(x, st) == Bl.How.float{w, st2} : Bl.How}) -> Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2):
  match x:
    case Sx.Wasm.Instr.const{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.const{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.unop{+t, +o}:
      floats.unop(fx, t, o, k, lb, rn, st, ls, s, b, w, st2, h)
    case Sx.Wasm.Instr.binop{+t, +o}:
      floats.binop(fx, t, o, k, lb, rn, st, ls, s, b, w, st2, h)
    case Sx.Wasm.Instr.eqz{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.eqz{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.relop{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.relop{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.extend{g}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.extend{g}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.wrap{}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.wrap{}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.convert{g}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.convert{g}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.reinterpret{}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.reinterpret{}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.trunc{g}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.trunc{g}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.trunc_sat{g}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.trunc_sat{g}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.promote{}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.promote{}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.demote{}, u}:
      not_float(Floats(fx, Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.demote{}, u}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vec{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.vec{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_null{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.ref_null{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_is_null{}:
      not_float(Floats(fx, Sx.Wasm.Instr.ref_is_null{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_as_non_null{}:
      not_float(Floats(fx, Sx.Wasm.Instr.ref_as_non_null{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_func{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.ref_func{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.nop{}:
      not_float(Floats(fx, Sx.Wasm.Instr.nop{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.unreachable{}:
      not_float(Floats(fx, Sx.Wasm.Instr.unreachable{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.drop{}:
      not_float(Floats(fx, Sx.Wasm.Instr.drop{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.select{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.select{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_get{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.local_get{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_set{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.local_set{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_tee{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.local_tee{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.global_get{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.global_get{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.global_set{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.global_set{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_get{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_get{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_set{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_set{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_size{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_size{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_grow{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_grow{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_fill{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_fill{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_copy{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_copy{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_init{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.table_init{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.elem_drop{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.elem_drop{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.load{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.load{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.store{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.store{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vload{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.vload{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vload_lane{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.vload_lane{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vstore{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.vstore{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vstore_lane{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.vstore_lane{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_size{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.memory_size{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_grow{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.memory_grow{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_fill{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.memory_fill{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_copy{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.memory_copy{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_init{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.memory_init{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.data_drop{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.data_drop{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.block{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.block{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.loop{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.loop{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.if{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.if{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.try_table{x0, x1, x2}:
      not_float(Floats(fx, Sx.Wasm.Instr.try_table{x0, x1, x2}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.br{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_if{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.br_if{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_table{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.br_table{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_on_null{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.br_on_null{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_on_non_null{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.br_on_non_null{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return{}:
      not_float(Floats(fx, Sx.Wasm.Instr.return{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.call{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call_ref{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.call_ref{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call_indirect{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.call_indirect{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.return_call{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call_ref{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.return_call_ref{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call_indirect{x0, x1}:
      not_float(Floats(fx, Sx.Wasm.Instr.return_call_indirect{x0, x1}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.throw{x0}:
      not_float(Floats(fx, Sx.Wasm.Instr.throw{x0}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.throw_ref{}:
      not_float(Floats(fx, Sx.Wasm.Instr.throw_ref{}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})

# The relation
# ------------

# the run with the bits b of the engine
def Cfg.with(c: R.Cfg, b: Cn.Bits()) -> R.Cfg:
  match c:
    case R.Cfg.on{fs, s, cs}:
      R.Cfg.on{fs, With(s, b), cs}
    case R.Cfg.off{e, s, cs}:
      R.Cfg.off{e, With(s, b), cs}

# with j nops first
def Pad(j: Nat, c: R.Cfg) -> R.Cfg:
  match c:
    case R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}:
      R.Cfg.on{Con{Ex.Wasm.Frame{Bl.Nops(j, k), lb, rn, st, ls}, fs}, s, cs}
    case d:
      d

def Zero(j: Nat) -> Bool:
  match j:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Full(c: R.Cfg) -> Bool:
  match c:
    case R.Cfg.on{Con{_, _}, _, _}:
      True{}
    case _:
      False{}

def End.ours(e: R.End) -> Bool:
  match e:
    case R.End.other{}:
      False{}
    case _:
      True{}

# the run is on, or ended, in our code
def Ours(c: R.Cfg) -> Bool:
  match c:
    case R.Cfg.on{_, _, _}:
      True{}
    case R.Cfg.off{e, _, _}:
      End.ours(e)

# r, by steps of the model, and c, by blind ones
def Near(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -r: R.Cfg) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, R.Cfg, d => Sigma<&2, &2, Cn.Bits(), b =>
    K.P2({c == Pad(j, d) : R.Cfg}, K.P2({Ml.Real.steps(j, fx, r) == Cfg.with(d, b) : R.Cfg}, {Bool.or(Zero(j), Full(d)) == True{} : Bool}))>>>

def Nearly(-fx: Ex.Wasm.Fixed, -c: R.Cfg, -r: R.Cfg) -> Data:
  Either<&2, &2, {Ours(c) == False{} : Bool}, Near(fx, c, r)>

def pad.none(c: R.Cfg) -> {c == Pad(0n, c) : R.Cfg}:
  match c:
    case R.Cfg.on{Nil{}, s, cs}:
      {==}
    case R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}:
      {==}
    case R.Cfg.off{e, s, cs}:
      {==}

def at_once(-fx: Ex.Wasm.Fixed, +c: R.Cfg, -r: R.Cfg, +b: Cn.Bits(), e: {r == Cfg.with(c, b) : R.Cfg}) -> Near(fx, c, r):
  (0n, (c, (b, (pad.none(c), (e, {==})))))

# Steps
# -----

def called.with(ok: Bool, -fs: List<&2, Ex.Wasm.Frame>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, -b: Cn.Bits()) -> {R.Cfg.called(ok, fs, With(s, b), cs) == Cfg.with(R.Cfg.called(ok, fs, s, cs), b) : R.Cfg}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def returned.with(-rs: Values(), fs: List<&2, Ex.Wasm.Frame>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, -b: Cn.Bits()) -> {R.Cfg.returned(rs, fs, With(s, b), cs) == Cfg.with(R.Cfg.returned(rs, fs, s, cs), b) : R.Cfg}:
  match fs:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Frame{_, _, _, _, _}, _}:
      {==}

def thrown.with(-a: U32, fs: List<&2, Ex.Wasm.Frame>, -s: Ex.Wasm.Store, -cs: List<&2, Nat>, -b: Cn.Bits()) -> {R.Cfg.thrown(a, fs, With(s, b), cs) == Cfg.with(R.Cfg.thrown(a, fs, s, cs), b) : R.Cfg}:
  match fs:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Frame{_, _, _, _, _}, _}:
      {==}

def stepped.with(t: Ex.Wasm.Step, +fs: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, -b: Cn.Bits()) -> {R.Cfg.stepped(Bk.Step.with(t, b), fs, cs) == Cfg.with(R.Cfg.stepped(t, fs, cs), b) : R.Cfg}:
  match t:
    case Ex.Wasm.Step.next{f, s}:
      {==}
    case Ex.Wasm.Step.call{f, g, s}:
      called.with(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), Con{f, Con{g, fs}}, s, List.drop(&2, Nat, cs, 1n), b)
    case Ex.Wasm.Step.tail{f, s}:
      {==}
    case Ex.Wasm.Step.done{rs, s}:
      returned.with(rs, fs, s, cs, b)
    case Ex.Wasm.Step.trap{s}:
      {==}
    case Ex.Wasm.Step.throw{a, s}:
      thrown.with(a, fs, s, cs, b)

def step.eq(+t: Ex.Wasm.Step, -u: Ex.Wasm.Step, +fs: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, -b: Cn.Bits(), e: {u == Bk.Step.with(t, b) : Ex.Wasm.Step}) -> {R.Cfg.stepped(u, fs, cs) == Cfg.with(R.Cfg.stepped(t, fs, cs), b) : R.Cfg}:
  %Equal.sym(Ex.Wasm.Step, u, Bk.Step.with(t, b), e) : {R.Cfg.stepped(_, fs, cs) == Cfg.with(R.Cfg.stepped(t, fs, cs), b) : R.Cfg}
  stepped.with(t, fs, cs, b)

def float.run(+fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +t: U32, +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), +r: Fd.Code(), +old: Sx.Wasm.Value, +w1: Word(32n), +b1: Cn.Bits(),
  em: {k == Bl.Is.code(Fo.Canon(), t, r) : Fd.Code()}, eo: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{old} : Maybe<&2, Sx.Wasm.Value>},
  e1: {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls}, With(s, b1)} : Ex.Wasm.Step}, e2: {F32.Float32.canon(w1) == w : Word(32n)}) ->
  {Ml.Real.steps(11n, fx, Ml.Real.step(fx, On(Con{x, k}, lb, rn, st, ls, fs, With(s, b), cs))) == On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, t, Bl.Canon.value(w)), fs, With(s, b1), cs) : R.Cfg}:
  %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)), Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls}, With(s, b1)}, e1) :
    {Ml.Real.steps(11n, fx, R.Cfg.stepped(_, fs, cs)) == On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, t, Bl.Canon.value(w)), fs, With(s, b1), cs) : R.Cfg}
  %Equal.sym(Fd.Code(), k, Bl.Is.code(Fo.Canon(), t, r), em) :
    {Ml.Real.steps(11n, fx, On(_, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, With(s, b1), cs)) == On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, t, Bl.Canon.value(w)), fs, With(s, b1), cs) : R.Cfg}
  %e2 : {Ml.Real.steps(11n, fx, On(Bl.Is.code(Fo.Canon(), t, r), lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, With(s, b1), cs)) == On(r, lb, rn, Con{Bl.Canon.value(_), st2}, Put(ls, t, Bl.Canon.value(_)), fs, With(s, b1), cs) : R.Cfg}
  canon(fx, t, r, lb, rn, st2, ls, fs, With(s, b1), cs, w1, old, eo)

def float.near(+fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +t: U32, +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), +r: Fd.Code(), +old: Sx.Wasm.Value,
  em: {k == Bl.Is.code(Fo.Canon(), t, r) : Fd.Code()}, eo: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{old} : Maybe<&2, Sx.Wasm.Value>}, f: Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2)) ->
  Near(fx, On(Bl.Nops(11n, r), lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, t, Bl.Canon.value(w)), fs, s, cs), Ml.Real.step(fx, On(Con{x, k}, lb, rn, st, ls, fs, With(s, b), cs))):
  (+w1, f1) = f
  (+b1, f2) = f1
  (e1, e2) = f2
  (11n, (On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, t, Bl.Canon.value(w)), fs, s, cs), (b1, ({==}, (float.run(fx, x, k, t, lb, rn, st, ls, fs, s, cs, b, w, st2, r, old, w1, b1, em, eo, e1, e2), {==})))))

# a float, then Canon
def near.float(m: Maybe<&2, Fd.Code()>, o: Maybe<&2, Sx.Wasm.Value>, +fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +t: U32, +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits(), +w: Word(32n), +st2: Values(),
  em: {Bl.After(Fo.Canon(), t, k) == m : Maybe<&2, Fd.Code()>}, eo: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == o : Maybe<&2, Sx.Wasm.Value>}, f: Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2)) ->
  Nearly(fx, R.Cfg.blind(Bl.Blind.float(m, o, t, w, lb, rn, st2, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k}, lb, rn, st, ls, fs, With(s, b), cs))):
  match m o:
    case Some{+r} Some{+old}:
      Inr{float.near(fx, x, k, t, lb, rn, st, ls, fs, s, cs, b, w, st2, r, old, Fd.after(Fo.Canon(), t, k, r, em), eo, f)}
    case Some{r} None{}:
      Inl{{==}}
    case None{} _:
      Inl{{==}}

def near.instr(d: Bl.How, +fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits(), h: {Bl.How.of(x, st) == d : Bl.How}) ->
  Nearly(fx, R.Cfg.blind(Bl.Blind.instr(d, fx, x, k, lb, rn, st, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k}, lb, rn, st, ls, fs, With(s, b), cs))):
  match d:
    case Bl.How.plain{}:
      Inr{at_once(fx, R.Cfg.stepped(Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, s), fs, cs), Ml.Real.step(fx, On(Con{x, k}, lb, rn, st, ls, fs, With(s, b), cs)), b,
        step.eq(Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, s), Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)), fs, cs, b, Bk.instr(fx, x, k, lb, rn, st, ls, h, s, b)))}
    case Bl.How.float{+w, +st2}:
      near.float(Bl.After(Fo.Canon(), Bl.Canon.local(k), k), Ex.Wasm.at(Sx.Wasm.Value, ls, Bl.Canon.local(k)), fx, x, k, Bl.Canon.local(k), lb, rn, st, ls, fs, s, cs, b, w, st2, {==}, {==}, floats(fx, x, k, lb, rn, st, ls, s, b, w, st2, h))
    case Bl.How.other{}:
      Inl{{==}}

def near.first(k: Fd.Code(), +fx: Ex.Wasm.Fixed, +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +fs: List<&2, Ex.Wasm.Frame>, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits()) ->
  Nearly(fx, R.Cfg.step(fx, On(k, lb, rn, st, ls, fs, s, cs)), Ml.Real.step(fx, On(k, lb, rn, st, ls, fs, With(s, b), cs))):
  match k:
    case Nil{}:
      Inr{at_once(fx, R.Cfg.stepped(Ex.Wasm.step.end(lb, rn, st, ls, s), fs, cs), Ml.Real.step(fx, On(Nil{}, lb, rn, st, ls, fs, With(s, b), cs)), b,
        step.eq(Ex.Wasm.step.end(lb, rn, st, ls, s), Ex.Wasm.step.end(lb, rn, st, ls, With(s, b)), fs, cs, b, Bk.end(lb, rn, st, ls, s, b)))}
    case Con{+x, +k2}:
      near.instr(Bl.How.of(x, st), fx, x, k2, lb, rn, st, ls, fs, s, cs, b, {==})

def near.zero(d: R.Cfg, +fx: Ex.Wasm.Fixed, +b: Cn.Bits()) -> Nearly(fx, R.Cfg.step(fx, Pad(0n, d)), Ml.Real.step(fx, Cfg.with(d, b))):
  match d:
    case R.Cfg.on{Nil{}, +s, +cs}:
      Inr{at_once(fx, R.Cfg.off{R.End.trap{}, s, cs}, Ml.Real.step(fx, R.Cfg.on{Nil{}, With(s, b), cs}), b, {==})}
    case R.Cfg.on{Con{Ex.Wasm.Frame{+k, +lb, +rn, +st, +ls}, +fs}, +s, +cs}:
      near.first(k, fx, lb, rn, st, ls, fs, s, cs, b)
    case R.Cfg.off{+e, +s, +cs}:
      Inr{at_once(fx, R.Cfg.off{e, s, cs}, Ml.Real.step(fx, R.Cfg.off{e, With(s, b), cs}), b, {==})}

# a nop
def near.nop(d: R.Cfg, +i: Nat, +fx: Ex.Wasm.Fixed, +b: Cn.Bits(), +r: R.Cfg, e: {Ml.Real.steps(1n+i, fx, r) == Cfg.with(d, b) : R.Cfg}, h: {Full(d) == True{} : Bool}) -> Nearly(fx, R.Cfg.step(fx, Pad(1n+i, d)), Ml.Real.step(fx, r)):
  match d:
    case R.Cfg.on{Nil{}, +s, +cs}:
      K.ff(Nearly(fx, R.Cfg.step(fx, Pad(1n+i, R.Cfg.on{Nil{}, s, cs})), Ml.Real.step(fx, r)), h)
    case R.Cfg.on{Con{Ex.Wasm.Frame{+k, +lb, +rn, +st, +ls}, +fs}, +s, +cs}:
      Inr{(i, (R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}, (b, ({==}, (e, K.or.t(Zero(i)))))))}
    case R.Cfg.off{+x, +s, +cs}:
      K.ff(Nearly(fx, R.Cfg.step(fx, Pad(1n+i, R.Cfg.off{x, s, cs})), Ml.Real.step(fx, r)), h)

def near.of(j: Nat, +d: R.Cfg, +fx: Ex.Wasm.Fixed, +b: Cn.Bits(), +r: R.Cfg, e: {Ml.Real.steps(j, fx, r) == Cfg.with(d, b) : R.Cfg}, h: {Bool.or(Zero(j), Full(d)) == True{} : Bool}) -> Nearly(fx, R.Cfg.step(fx, Pad(j, d)), Ml.Real.step(fx, r)):
  match j:
    case 0n:
      %Equal.sym(R.Cfg, r, Cfg.with(d, b), e) : Nearly(fx, R.Cfg.step(fx, Pad(0n, d)), Ml.Real.step(fx, _))
      near.zero(d, fx, b)
    case 1n++i:
      near.nop(d, i, fx, b, r, e, h)

def near.step(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Near(fx, c, r)) -> Nearly(fx, R.Cfg.step(fx, c), Ml.Real.step(fx, r)):
  (+j, n1) = n
  (+d, n2) = n1
  (+b, n3) = n2
  (e, n4) = n3
  (g, h) = n4
  %Equal.sym(R.Cfg, c, Pad(j, d), e) : Nearly(fx, R.Cfg.step(fx, _), Ml.Real.step(fx, r))
  near.of(j, d, fx, b, r, g, h)

def ours.step(+fx: Ex.Wasm.Fixed, c: R.Cfg, h: {Ours(c) == False{} : Bool}) -> {Ours(R.Cfg.step(fx, c)) == False{} : Bool}:
  match c:
    case R.Cfg.on{+fs, +s, +cs}:
      K.ft({Ours(R.Cfg.step(fx, R.Cfg.on{fs, s, cs})) == False{} : Bool}, h)
    case R.Cfg.off{e, s, cs}:
      h

def nearly.step(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Nearly(fx, c, r)) -> Nearly(fx, R.Cfg.step(fx, c), Ml.Real.step(fx, r)):
  match n:
    case Inl{h}:
      Inl{ours.step(fx, c, h)}
    case Inr{x}:
      near.step(fx, c, r, x)

def nearly.steps(k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Nearly(fx, c, r)) -> Nearly(fx, R.Cfg.steps(k, fx, c), Ml.Real.steps(k, fx, r)):
  match k:
    case 0n:
      n
    case 1n+p:
      nearly.steps(p, fx, R.Cfg.step(fx, c), Ml.Real.step(fx, r), nearly.step(fx, c, r, n))

# What the model's run does
# -------------------------

def with.same(c: R.Cfg) -> Sigma<&2, &2, Cn.Bits(), b => {c == Cfg.with(c, b) : R.Cfg}>:
  match c:
    case R.Cfg.on{fs, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, +bs}, cs}:
      (bs, {==})
    case R.Cfg.off{e, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, +bs}, cs}:
      (bs, {==})

def start.of(-fx: Ex.Wasm.Fixed, +c: R.Cfg, h: Sigma<&2, &2, Cn.Bits(), b => {c == Cfg.with(c, b) : R.Cfg}>) -> Nearly(fx, c, c):
  (+b, e) = h
  Inr{at_once(fx, c, c, b, e)}

def pad.on(-j: Nat, d: R.Cfg) -> {R.Cfg.is_on(Pad(j, d)) == R.Cfg.is_on(d) : Bool}:
  match d:
    case R.Cfg.on{Nil{}, s, cs}:
      {==}
    case R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}:
      {==}
    case R.Cfg.off{e, s, cs}:
      {==}

def with.on(d: R.Cfg, -b: Cn.Bits()) -> {R.Cfg.is_on(Cfg.with(d, b)) == R.Cfg.is_on(d) : Bool}:
  match d:
    case R.Cfg.on{fs, s, cs}:
      {==}
    case R.Cfg.off{e, s, cs}:
      {==}

def near.on(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Near(fx, c, r), h: {R.Cfg.is_on(c) == True{} : Bool}) -> {R.Cfg.is_on(r) == True{} : Bool}:
  (+j, n1) = n
  (+d, n2) = n1
  (+b, n3) = n2
  (e, n4) = n3
  (g, _) = n4
  Ml.off.short(j, fx, r,
    (%Equal.sym(R.Cfg, Ml.Real.steps(j, fx, r), Cfg.with(d, b), g) : {R.Cfg.is_on(_) == True{} : Bool};
     %Equal.sym(Bool, R.Cfg.is_on(Cfg.with(d, b)), R.Cfg.is_on(d), with.on(d, b)) : {_ == True{} : Bool};
     %pad.on(j, d) : {_ == True{} : Bool};
     %e : {R.Cfg.is_on(_) == True{} : Bool};
     h
     : {R.Cfg.is_on(Ml.Real.steps(j, fx, r)) == True{} : Bool}))

def on.ours(c: R.Cfg, h: {R.Cfg.is_on(c) == True{} : Bool}, g: {Ours(c) == False{} : Bool}) -> {R.Cfg.is_on(c) == False{} : Bool}:
  match c:
    case R.Cfg.on{fs, s, cs}:
      g
    case R.Cfg.off{e, s, cs}:
      {==}

def nearly.on(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Nearly(fx, c, r), +h: {R.Cfg.is_on(c) == True{} : Bool}) -> {R.Cfg.is_on(r) == True{} : Bool}:
  match n:
    case Inl{x}:
      K.ft({R.Cfg.is_on(r) == True{} : Bool}, Equal.trans(Bool, True{}, R.Cfg.is_on(c), False{}, Equal.sym(Bool, R.Cfg.is_on(c), True{}, h), on.ours(c, h, x)))
    case Inr{x}:
      near.on(fx, c, r, x, h)

# it goes on as long
def long(+n: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, h: R.Long(n, fx, c)) -> Ml.Long(n, fx, c):
  nearly.on(fx, R.Cfg.steps(n, fx, c), Ml.Real.steps(n, fx, c), nearly.steps(n, fx, c, c, start.of(fx, c, with.same(c))), h)

def Off(-r: R.Cfg, -e: R.End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) -> Data:
  Sigma<&2, &2, Cn.Bits(), b => {r == R.Cfg.off{e, With(s, b), cs} : R.Cfg}>

def near.off.zero(j: Nat, -fx: Ex.Wasm.Fixed, -r: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +b: Cn.Bits(), g: {Ml.Real.steps(j, fx, r) == R.Cfg.off{e, With(s, b), cs} : R.Cfg}, h: {Bool.or(Zero(j), False{}) == True{} : Bool}) -> Off(r, e, s, cs):
  match j:
    case 0n:
      (b, g)
    case 1n+i:
      K.ff(Off(r, e, s, cs), h)

def near.off.of(d: R.Cfg, +j: Nat, -fx: Ex.Wasm.Fixed, +r: R.Cfg, +b: Cn.Bits(), +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, p: {R.Cfg.off{e, s, cs} == Pad(j, d) : R.Cfg}, g: {Ml.Real.steps(j, fx, r) == Cfg.with(d, b) : R.Cfg}, h: {Bool.or(Zero(j), Full(d)) == True{} : Bool}) -> Off(r, e, s, cs):
  match d:
    case R.Cfg.on{Nil{}, s2, cs2}:
      K.ft(Off(r, e, s, cs), Equal.sym(Bool, False{}, True{}, Equal.cong(R.Cfg, Bool, x => R.Cfg.is_on(x), R.Cfg.off{e, s, cs}, R.Cfg.on{Nil{}, s2, cs2}, p)))
    case R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s2, cs2}:
      K.ft(Off(r, e, s, cs), Equal.sym(Bool, False{}, True{}, Equal.cong(R.Cfg, Bool, x => R.Cfg.is_on(x), R.Cfg.off{e, s, cs}, Pad(j, R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s2, cs2}), p)))
    case R.Cfg.off{+e2, +s2, +cs2}:
      near.off.zero(j, fx, r, e, s, cs, b, (%Equal.sym(R.Cfg, R.Cfg.off{e, s, cs}, R.Cfg.off{e2, s2, cs2}, p) : {Ml.Real.steps(j, fx, r) == Cfg.with(_, b) : R.Cfg}; g : {Ml.Real.steps(j, fx, r) == Cfg.with(R.Cfg.off{e, s, cs}, b) : R.Cfg}), h)

def nearly.off(+fx: Ex.Wasm.Fixed, +r: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, h: {End.ours(e) == True{} : Bool}, n: Nearly(fx, R.Cfg.off{e, s, cs}, r)) -> Off(r, e, s, cs):
  match n:
    case Inl{x}:
      K.ft(Off(r, e, s, cs), Equal.trans(Bool, True{}, End.ours(e), False{}, Equal.sym(Bool, End.ours(e), True{}, h), x))
    case Inr{x}:
      (+j, n1) = x
      (+d, n2) = n1
      (+b, n3) = n2
      (p, n4) = n3
      (g, f) = n4
      near.off.of(d, j, fx, r, b, e, s, cs, p, g, f)

# it ends so, but for the engine's bits
def ends(+n: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +ho: {End.ours(e) == True{} : Bool}, h: {R.Cfg.steps(n, fx, c) == R.Cfg.off{e, s, cs} : R.Cfg}) -> Off(Ml.Real.steps(n, fx, c), e, s, cs):
  nearly.off(fx, Ml.Real.steps(n, fx, c), e, s, cs, ho,
    (%h : Nearly(fx, _, Ml.Real.steps(n, fx, c)); nearly.steps(n, fx, c, c, start.of(fx, c, with.same(c))) : Nearly(fx, R.Cfg.off{e, s, cs}, Ml.Real.steps(n, fx, c))))
