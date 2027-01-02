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
import ../../../../Shared/proofs/split.bend as By

def Values() -> Data:
  List<&2, Sx.Wasm.Value>

def On(k: Fd.Code(), lb: List<&2, Ex.Wasm.Label>, rn: Nat, st: Values(), ls: Values(), fs: List<&2, Ex.Wasm.Frame>, s: Ex.Wasm.Store, cs: List<&2, Nat>) -> R.Cfg:
  R.Cfg.on{Con{Ex.Wasm.Frame{k, lb, rn, st, ls}, fs}, s, cs}

def Put(ls: Values(), t: U32, v: Sx.Wasm.Value) -> Values():
  Ex.Wasm.put(Sx.Wasm.Value, ls, t, v)

def at.put(ls: Values(), +t: U32, +y: Sx.Wasm.Value, +old: Sx.Wasm.Value, h: {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{old} : Maybe<&2, Sx.Wasm.Value>}) -> {Ex.Wasm.at(Sx.Wasm.Value, Put(ls, t, y), t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}:
  match ls:
    case Nil{}:
      K.none.some(Sx.Wasm.Value, {Ex.Wasm.at(Sx.Wasm.Value, ls, t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}, old, h)
    case Con{+x, +r}:
      By.bool.of(U32.is_zero(t), z => @h2: {Ex.Wasm.at.if(Sx.Wasm.Value, z, x, u => Ex.Wasm.at(Sx.Wasm.Value, r, U32.sub(t, 1))) == Some{old} : Maybe<&2, Sx.Wasm.Value>} -> {Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.put.if(Sx.Wasm.Value, z, x, y, r, u => Put(r, U32.sub(t, 1), y)), t) == Some{y} : Maybe<&2, Sx.Wasm.Value>}, +ez => h2 => (%Equal.sym(Bool, U32.is_zero(t), True{}, ez) : {Ex.Wasm.at.if(Sx.Wasm.Value, _, y, u => Ex.Wasm.at(Sx.Wasm.Value, r, U32.sub(t, 1))) == Some{y} : Maybe<&2, Sx.Wasm.Value>}; {==}), +ez => h2 => (%Equal.sym(Bool, U32.is_zero(t), False{}, ez) : {Ex.Wasm.at.if(Sx.Wasm.Value, _, x, u => Ex.Wasm.at(Sx.Wasm.Value, Put(r, U32.sub(t, 1), y), U32.sub(t, 1))) == Some{y} : Maybe<&2, Sx.Wasm.Value>}; at.put(r, U32.sub(t, 1), y, old, h2)))(h)

def put.put(ls: Values(), +t: U32, +y: Sx.Wasm.Value, +w: Sx.Wasm.Value) -> {Put(Put(ls, t, y), t, w) == Put(ls, t, w) : Values()}:
  match ls:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      By.bool.of(U32.is_zero(t), z => {Put(Ex.Wasm.put.if(Sx.Wasm.Value, z, x, y, r, u => Put(r, U32.sub(t, 1), y)), t, w) == Ex.Wasm.put.if(Sx.Wasm.Value, z, x, w, r, u => Put(r, U32.sub(t, 1), w)) : Values()}, +ez => (%Equal.sym(Bool, U32.is_zero(t), True{}, ez) : {Ex.Wasm.put.if(Sx.Wasm.Value, _, y, w, r, u => Put(r, U32.sub(t, 1), w)) == Con{w, r} : Values()}; {==}), +ez => (%Equal.sym(Bool, U32.is_zero(t), False{}, ez) : {Ex.Wasm.put.if(Sx.Wasm.Value, _, x, w, Put(r, U32.sub(t, 1), y), u => Put(Put(r, U32.sub(t, 1), y), U32.sub(t, 1), w)) == Con{x, Put(r, U32.sub(t, 1), w)} : Values()}; Equal.cong(Values(), Values(), q => Con{x, q}, Put(Put(r, U32.sub(t, 1), y), U32.sub(t, 1), w), Put(r, U32.sub(t, 1), w), put.put(r, U32.sub(t, 1), y, w))))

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
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

# the engine chose the bits of what o is
def given(-fx: Ex.Wasm.Fixed, -x: Sx.Wasm.Instr, -k: Fd.Code(), -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: Values(), -ls: Values(), s: Ex.Wasm.Store, -b: Cn.Bits(), -w: Word(32n), -st2: Values(), -r: Values(), -o: Fl.Float.Out<32n>,
  +h: {Bl.How.float{F32.Float32.out(o), r} == Bl.How.float{w, st2} : Bl.How},
  e: {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, o, b)), r, With(s, b)), k, lb, rn, ls) : Ex.Wasm.Step}, c: Cn.Chosen(o, b)) -> Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2):
  (+w1, c1) = c
  (+b1, c2) = c1
  (e1, e2) = c2
  (w1, (b1, ((%Equal.cong(Bl.How, Values(), q => How.rest(q, r), Bl.How.float{F32.Float32.out(o), r}, Bl.How.float{w, st2}, h) : {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, _}, ls}, With(s, b1)} : Ex.Wasm.Step}; %Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)), Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, o, b)), r, With(s, b)), k, lb, rn, ls), e) : {_ == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s, b1)} : Ex.Wasm.Step}; %Equal.sym(Word(32n) & Cn.Bits(), Ex.Wasm.out(22n, 8n, o, b), (w1, b1), e1) : {Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(_), r, With(s, b)), k, lb, rn, ls) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s, b1)} : Ex.Wasm.Step}; {\{Ex.Wasm.Store: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @s2: Ex.Wasm.Store -> {Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32((w1, b1)), r, With(s2, b)), k, lb, rn, ls) == Ex.Wasm.Step.next{Ex.Wasm.Frame{k, lb, rn, Con{Sx.Wasm.Value.f32{w1}, r}, ls}, With(s2, b1)} : Ex.Wasm.Step}}(s)),
    Equal.trans(Word(32n), F32.Float32.canon(w1), F32.Float32.out(o), w, e2, Equal.cong(Bl.How, Word(32n), q => How.word(q, w), Bl.How.float{F32.Float32.out(o), r}, Bl.How.float{w, st2}, h)))))

def nil_one(-G: Type, a: Sx.Wasm.Value, -o: Sx.Wasm.Binop, -w: Word(32n), -st2: Values(), h: {Bl.How.binop(o, Con{a, Nil{}}) == Bl.How.float{w, st2} : Bl.How}) -> G:
  match a:
    case Sx.Wasm.Value.i32{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.i64{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.f32{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.f64{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.v128{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.null{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.func{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.exn{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Value.extern{_}:
      not_float(G, Bl.How.other{}, w, st2, h, {==})

def floats.binop(+fx: Ex.Wasm.Fixed, +t: Sx.Wasm.Numtype, +o: Sx.Wasm.Binop, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +s: Ex.Wasm.Store, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), h: {Bl.How.binop(o, st) == Bl.How.float{w, st2} : Bl.How}) -> Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2):
  match st:
    case Nil{}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{+a, Nil{}}:
      nil_one(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), a, o, w, st2, h)
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i32{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.i64{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      given(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2, r, Ex.Wasm.fbinop(23n, 8n, o, c, a), h,
        Equal.cong(Cn.Bits(), Ex.Wasm.Step, q => Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, Ex.Wasm.fbinop(23n, 8n, o, c, a), q)), r, With(s, b)), k, lb, rn, ls), Ex.Wasm.Store.bits(With(s, b)), b, bits.with(s, b)), Cn.chosen(Ex.Wasm.fbinop(23n, 8n, o, c, a), b))
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f32{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.f64{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.v128{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.null{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.func{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.exn{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.i32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.i64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.f32{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.f64{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.v128{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.null{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.func{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.exn{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Con{Sx.Wasm.Value.extern{+a}, Con{Sx.Wasm.Value.extern{+c}, +r}}:
      not_float(Floats(fx, Sx.Wasm.Instr.binop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})

def floats(+fx: Ex.Wasm.Fixed, +x: Sx.Wasm.Instr, +k: Fd.Code(), +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: Values(), +ls: Values(), +s: Ex.Wasm.Store, +b: Cn.Bits(), +w: Word(32n), +st2: Values(), h: {Bl.How.of(x, st) == Bl.How.float{w, st2} : Bl.How}) -> Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2):
  match x:
    case Sx.Wasm.Instr.const{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.unop{+t, +o}:
      match st:
        case Nil{}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.i32{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.i64{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.f32{+a}, +r}:
          given(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2, r, Ex.Wasm.funop(23n, 8n, o, a), h,
            Equal.cong(Cn.Bits(), Ex.Wasm.Step, q => Ex.Wasm.step.plain(Ex.Wasm.pushed(Ex.Wasm.got.f32(Ex.Wasm.out(22n, 8n, Ex.Wasm.funop(23n, 8n, o, a), q)), r, With(s, b)), k, lb, rn, ls), Ex.Wasm.Store.bits(With(s, b)), b, bits.with(s, b)), Cn.chosen(Ex.Wasm.funop(23n, 8n, o, a), b))
        case Con{Sx.Wasm.Value.f64{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.v128{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.null{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.func{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.exn{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
        case Con{Sx.Wasm.Value.extern{+a}, +r}:
          not_float(Floats(fx, Sx.Wasm.Instr.unop{t, o}, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.binop{+t, +o}:
      floats.binop(fx, t, o, k, lb, rn, st, ls, s, b, w, st2, h)
    case Sx.Wasm.Instr.eqz{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.relop{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.extend{_}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.wrap{}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.convert{_}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.reinterpret{}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc{_}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.trunc_sat{_}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.promote{}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.cvtop{_, Sx.Wasm.Cvtop.demote{}, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vec{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_null{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_is_null{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_as_non_null{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.ref_func{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.nop{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.unreachable{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.drop{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.select{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_get{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_set{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.local_tee{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.global_get{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.global_set{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_get{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_set{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_size{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_grow{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_fill{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_copy{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.table_init{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.elem_drop{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.load{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.store{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vload{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vload_lane{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vstore{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.vstore_lane{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_size{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_grow{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_fill{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_copy{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.memory_init{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.data_drop{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.block{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.loop{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.if{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.try_table{_, _, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_if{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_table{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_on_null{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.br_on_non_null{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call_ref{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.call_indirect{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call_ref{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.plain{}, w, st2, h, {==})
    case Sx.Wasm.Instr.throw{_}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})
    case Sx.Wasm.Instr.throw_ref{}:
      not_float(Floats(fx, x, k, lb, rn, st, ls, s, b, w, st2), Bl.How.other{}, w, st2, h, {==})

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

def at_once(-fx: Ex.Wasm.Fixed, +c: R.Cfg, -r: R.Cfg, +b: Cn.Bits(), e: {r == Cfg.with(c, b) : R.Cfg}) -> Near(fx, c, r):
  (0n, (c, (b, ({\{R.Cfg.on: \{Nil: _ => _ => {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{R.Cfg.off: _ => _ => _ => {==}; \{}}} : @c2: R.Cfg -> {c2 == Pad(0n, c2) : R.Cfg}}(c), (e, {==})))))

def step.eq(+t: Ex.Wasm.Step, -u: Ex.Wasm.Step, +fs: List<&2, Ex.Wasm.Frame>, +cs: List<&2, Nat>, -b: Cn.Bits(), e: {u == Bk.Step.with(t, b) : Ex.Wasm.Step}) -> {R.Cfg.stepped(u, fs, cs) == Cfg.with(R.Cfg.stepped(t, fs, cs), b) : R.Cfg}:
  %Equal.sym(Ex.Wasm.Step, u, Bk.Step.with(t, b), e) : {R.Cfg.stepped(_, fs, cs) == Cfg.with(R.Cfg.stepped(t, fs, cs), b) : R.Cfg}
  {\{Ex.Wasm.Step.next: _ => _ => +fs2 => {==}; \{Ex.Wasm.Step.call: +f => +g => +s => +fs2 => By.bool(Wm.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs2)), ok => {R.Cfg.called(ok, Con{f, Con{g, fs2}}, With(s, b), List.drop(&2, Nat, cs, 1n)) == Cfg.with(R.Cfg.called(ok, Con{f, Con{g, fs2}}, s, List.drop(&2, Nat, cs, 1n)), b) : R.Cfg}, {==}, {==}); \{Ex.Wasm.Step.tail: _ => _ => +fs2 => {==}; \{Ex.Wasm.Step.done: rs => +s => \{Nil: {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{Ex.Wasm.Step.trap: _ => +fs2 => {==}; \{Ex.Wasm.Step.throw: a => +s => \{Nil: {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}}}}}}} : @t2: Ex.Wasm.Step -> @+fs2: List<&2, Ex.Wasm.Frame> -> {R.Cfg.stepped(Bk.Step.with(t2, b), fs2, cs) == Cfg.with(R.Cfg.stepped(t2, fs2, cs), b) : R.Cfg}}(t, fs)

def near.zero(d: R.Cfg, +fx: Ex.Wasm.Fixed, +b: Cn.Bits()) -> Nearly(fx, R.Cfg.step(fx, Pad(0n, d)), Ml.Real.step(fx, Cfg.with(d, b))):
  match d:
    case R.Cfg.on{Nil{}, +s, +cs}:
      Inr{at_once(fx, R.Cfg.off{R.End.trap{}, s, cs}, Ml.Real.step(fx, R.Cfg.on{Nil{}, With(s, b), cs}), b, {==})}
    case R.Cfg.on{Con{Ex.Wasm.Frame{+k, +lb, +rn, +st, +ls}, +fs}, +s, +cs}:
      match k:
        case Nil{}:
          Inr{at_once(fx, R.Cfg.stepped(Ex.Wasm.step.end(lb, rn, st, ls, s), fs, cs), Ml.Real.step(fx, On(k, lb, rn, st, ls, fs, With(s, b), cs)), b,
            step.eq(Ex.Wasm.step.end(lb, rn, st, ls, s), Ex.Wasm.step.end(lb, rn, st, ls, With(s, b)), fs, cs, b, Bk.end(lb, rn, st, ls, s, b)))}
        case Con{+x, +k2}:
          {\{Bl.How.plain: h2 => Inr{at_once(fx, R.Cfg.stepped(Ex.Wasm.step.instr(fx, x, k2, lb, rn, st, ls, s), fs, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs)), b, step.eq(Ex.Wasm.step.instr(fx, x, k2, lb, rn, st, ls, s), Ex.Wasm.step.instr(fx, x, k2, lb, rn, st, ls, With(s, b)), fs, cs, b, Bk.instr(fx, x, k2, lb, rn, st, ls, h2, s, b)))}; \{Bl.How.float: +w => +st2 => h2 => By.maybe.of(Fd.Code(), Bl.After(Fo.Canon(), Bl.Canon.local(k2), k2), m => Nearly(fx, R.Cfg.blind(Bl.Blind.float(m, Ex.Wasm.at(Sx.Wasm.Value, ls, Bl.Canon.local(k2)), Bl.Canon.local(k2), w, lb, rn, st2, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs))), em => By.maybe.of(Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, ls, Bl.Canon.local(k2)), o => Nearly(fx, R.Cfg.blind(Bl.Blind.float(None{}, o, Bl.Canon.local(k2), w, lb, rn, st2, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs))), eo => Inl{{==}}, _ => eo => Inl{{==}}), +r => em => By.maybe.of(Sx.Wasm.Value, Ex.Wasm.at(Sx.Wasm.Value, ls, Bl.Canon.local(k2)), o => Nearly(fx, R.Cfg.blind(Bl.Blind.float(Some{r}, o, Bl.Canon.local(k2), w, lb, rn, st2, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs))), eo => Inl{{==}}, +old => eo => Inr{{\{Tuple: +w1 => \{Tuple: +b1 => \{Tuple: e1 => e2 => (11n, (On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(w)), fs, s, cs), (b1, ({==}, ((%Equal.sym(Ex.Wasm.Step, Ex.Wasm.step.instr(fx, x, k2, lb, rn, st, ls, With(s, b)), Ex.Wasm.Step.next{Ex.Wasm.Frame{k2, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls}, With(s, b1)}, e1) : {Ml.Real.steps(11n, fx, R.Cfg.stepped(_, fs, cs)) == On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(w)), fs, With(s, b1), cs) : R.Cfg}; %Equal.sym(Fd.Code(), k2, Bl.Is.code(Fo.Canon(), Bl.Canon.local(k2), r), Fd.after(Fo.Canon(), Bl.Canon.local(k2), k2, r, em)) : {Ml.Real.steps(11n, fx, On(_, lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, With(s, b1), cs)) == On(r, lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(w)), fs, With(s, b1), cs) : R.Cfg}; %e2 : {Ml.Real.steps(11n, fx, On(Bl.Is.code(Fo.Canon(), Bl.Canon.local(k2), r), lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, With(s, b1), cs)) == On(r, lb, rn, Con{Bl.Canon.value(_), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(_)), fs, With(s, b1), cs) : R.Cfg}; +x2 = {Sx.Wasm.Value.i64{Wide(w1)} : Sx.Wasm.Value}; +n = {Sx.Wasm.Value.i64{H.W64(0, 2143289344)} : Sx.Wasm.Value}; +l2 = Put(ls, Bl.Canon.local(k2), x2); +end = {On(r, lb, rn, Con{Bl.Canon.value(F32.Float32.canon(w1)), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(F32.Float32.canon(w1))), fs, With(s, b1), cs) : R.Cfg}; %Equal.sym(R.Cfg, Ml.Real.steps(4n, fx, On(Bl.Is.code(Fo.Canon(), Bl.Canon.local(k2), r), lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, With(s, b1), cs)), On(Bl.Is.code(Trail(4n), Bl.Canon.local(k2), r), lb, rn, Con{n, Con{x2, st2}}, l2, fs, With(s, b1), cs), {\{Ex.Wasm.Store: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @s2: Ex.Wasm.Store -> {Ml.Real.steps(4n, fx, On(Bl.Is.code(Fo.Canon(), Bl.Canon.local(k2), r), lb, rn, Con{Sx.Wasm.Value.f32{w1}, st2}, ls, fs, s2, cs)) == On(Bl.Is.code(Trail(4n), Bl.Canon.local(k2), r), lb, rn, Con{Sx.Wasm.Value.i64{H.W64(0, 2143289344)}, Con{Sx.Wasm.Value.i64{Wide(w1)}, st2}}, Put(ls, Bl.Canon.local(k2), Sx.Wasm.Value.i64{Wide(w1)}), fs, s2, cs) : R.Cfg}}(With(s, b1))) : {Ml.Real.steps(7n, fx, _) == end : R.Cfg}; %Equal.sym(R.Cfg, Ml.Real.steps(1n, fx, On(Bl.Is.code(Trail(4n), Bl.Canon.local(k2), r), lb, rn, Con{n, Con{x2, st2}}, l2, fs, With(s, b1), cs)), On(Bl.Is.code(Trail(5n), Bl.Canon.local(k2), r), lb, rn, Con{x2, Con{n, Con{x2, st2}}}, l2, fs, With(s, b1), cs), Equal.cong(Maybe<&2, Sx.Wasm.Value>, R.Cfg, m2 => On(Bl.Is.code(Trail(5n), Bl.Canon.local(k2), r), lb, rn, Con{Maybe.default(&2, Sx.Wasm.Value, m2, Sx.Wasm.Value.i32{0}), Con{n, Con{x2, st2}}}, l2, fs, With(s, b1), cs), Ex.Wasm.at(Sx.Wasm.Value, l2, Bl.Canon.local(k2)), Some{x2}, at.put(ls, Bl.Canon.local(k2), x2, old, eo))) : {Ml.Real.steps(6n, fx, _) == end : R.Cfg}; %Equal.sym(R.Cfg, Ml.Real.steps(6n, fx, On(Bl.Is.code(Trail(5n), Bl.Canon.local(k2), r), lb, rn, Con{x2, Con{n, Con{x2, st2}}}, l2, fs, With(s, b1), cs)), On(r, lb, rn, Con{Pick(Number(Wide(w1)), Wide(w1)), st2}, Put(l2, Bl.Canon.local(k2), Pick(Number(Wide(w1)), Wide(w1))), fs, With(s, b1), cs), {\{Ex.Wasm.Store: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @s3: Ex.Wasm.Store -> {Ml.Real.steps(6n, fx, On(Bl.Is.code(Trail(5n), Bl.Canon.local(k2), r), lb, rn, Con{Sx.Wasm.Value.i64{Wide(w1)}, Con{Sx.Wasm.Value.i64{H.W64(0, 2143289344)}, Con{Sx.Wasm.Value.i64{Wide(w1)}, st2}}}, l2, fs, s3, cs)) == On(r, lb, rn, Con{Pick(Number(Wide(w1)), Wide(w1)), st2}, Put(l2, Bl.Canon.local(k2), Pick(Number(Wide(w1)), Wide(w1))), fs, s3, cs) : R.Cfg}}(With(s, b1))) : {_ == end : R.Cfg}; %Equal.sym(Sx.Wasm.Value, Pick(Number(Wide(w1)), Wide(w1)), Bl.Canon.value(F32.Float32.canon(w1)), (%Equal.sym(Word(64n), Wide(w1), H.W64(0, U32{w1}), H.extend_u(U32{w1})) : {Pick(Number(_), _) == Bl.Canon.value(F32.Float32.canon(w1)) : Sx.Wasm.Value}; %Equal.sym(Bool, Number(H.W64(0, U32{w1})), Cn.Is.number(w1), (%Equal.sym(Word(64n), Word.and(64n, H.W64(0, U32{w1}), H.W64(0, 2147483647)), H.W64(U32.and(0, 0), U32.and(U32{w1}, 2147483647)), H.and(0, U32{w1}, 0, 2147483647)) : {Ex.Wasm.irelop(64n, Sx.Wasm.Relop.lt{False{}}, _, H.W64(0, 2139095041)) == Cn.Is.number(w1) : Bool}; H.is_lt(0, U32.and(U32{w1}, 2147483647), 0, 2139095041))) : {Pick(_, H.W64(0, U32{w1})) == Bl.Canon.value(F32.Float32.canon(w1)) : Sx.Wasm.Value}; By.bool(Cn.Is.number(w1), b2 => {Pick(b2, H.W64(0, U32{w1})) == Bl.Canon.value(F32.Float32.canon.if(w1, b2)) : Sx.Wasm.Value}, {==}, {==}))) : {On(r, lb, rn, Con{_, st2}, Put(l2, Bl.Canon.local(k2), _), fs, With(s, b1), cs) == end : R.Cfg}; %Equal.sym(Values(), Put(l2, Bl.Canon.local(k2), Bl.Canon.value(F32.Float32.canon(w1))), Put(ls, Bl.Canon.local(k2), Bl.Canon.value(F32.Float32.canon(w1))), put.put(ls, Bl.Canon.local(k2), x2, Bl.Canon.value(F32.Float32.canon(w1)))) : {On(r, lb, rn, Con{Bl.Canon.value(F32.Float32.canon(w1)), st2}, _, fs, With(s, b1), cs) == end : R.Cfg}; {==}), {==}))))); \{}}; \{}}; \{}} : @f3: Floats(fx, x, k2, lb, rn, st, ls, s, b, w, st2) -> Near(fx, On(Bl.Nops(11n, r), lb, rn, Con{Bl.Canon.value(w), st2}, Put(ls, Bl.Canon.local(k2), Bl.Canon.value(w)), fs, s, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs)))}(floats(fx, x, k2, lb, rn, st, ls, s, b, w, st2, h2))})); \{Bl.How.other: h2 => Inl{{==}}; \{}}}} : @d2: Bl.How -> @h2: {Bl.How.of(x, st) == d2 : Bl.How} -> Nearly(fx, R.Cfg.blind(Bl.Blind.instr(d2, fx, x, k2, lb, rn, st, ls, s), s, fs, cs), Ml.Real.step(fx, On(Con{x, k2}, lb, rn, st, ls, fs, With(s, b), cs)))}(Bl.How.of(x, st), {==})
    case R.Cfg.off{+e, +s, +cs}:
      Inr{at_once(fx, d, Ml.Real.step(fx, R.Cfg.off{e, With(s, b), cs}), b, {==})}

# a nop
def near.nop(d: R.Cfg, +i: Nat, +fx: Ex.Wasm.Fixed, +b: Cn.Bits(), +r: R.Cfg, e: {Ml.Real.steps(1n+i, fx, r) == Cfg.with(d, b) : R.Cfg}, h: {Full(d) == True{} : Bool}) -> Nearly(fx, R.Cfg.step(fx, Pad(1n+i, d)), Ml.Real.step(fx, r)):
  match d:
    case R.Cfg.on{Nil{}, _, _}:
      K.ff(Nearly(fx, R.Cfg.step(fx, Pad(1n+i, d)), Ml.Real.step(fx, r)), h)
    case R.Cfg.on{Con{Ex.Wasm.Frame{+k, +lb, +rn, +st, +ls}, +fs}, +s, +cs}:
      Inr{(i, (d, (b, ({==}, (e, K.or.t(Zero(i)))))))}
    case R.Cfg.off{_, _, _}:
      K.ff(Nearly(fx, R.Cfg.step(fx, Pad(1n+i, d)), Ml.Real.step(fx, r)), h)

def nearly.steps(k: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Nearly(fx, c, r)) -> Nearly(fx, R.Cfg.steps(k, fx, c), Ml.Real.steps(k, fx, r)):
  match k:
    case 0n:
      n
    case 1n+p:
      nearly.steps(p, fx, R.Cfg.step(fx, c), Ml.Real.step(fx, r), {\{Inl: h => Inl{{\{R.Cfg.on: +w861 => +w862 => +w863 => h4 => K.ft({Ours(R.Cfg.step(fx, R.Cfg.on{w861, w862, w863})) == False{} : Bool}, h4); \{R.Cfg.off: _ => _ => _ => h4 => h4; \{}}} : @c2: R.Cfg -> @h4: {Ours(c2) == False{} : Bool} -> {Ours(R.Cfg.step(fx, c2)) == False{} : Bool}}(c, h)}; \{Inr: \{Tuple: +j => \{Tuple: +d => \{Tuple: +b => \{Tuple: e => \{Tuple: g => h3 => (%Equal.sym(R.Cfg, c, Pad(j, d), e) : Nearly(fx, R.Cfg.step(fx, _), Ml.Real.step(fx, r)); By.nat(j, j2 => @e2: {Ml.Real.steps(j2, fx, r) == Cfg.with(d, b) : R.Cfg} -> @h2: {Bool.or(Zero(j2), Full(d)) == True{} : Bool} -> Nearly(fx, R.Cfg.step(fx, Pad(j2, d)), Ml.Real.step(fx, r)), e2 => h2 => (%Equal.sym(R.Cfg, r, Cfg.with(d, b), e2) : Nearly(fx, R.Cfg.step(fx, Pad(0n, d)), Ml.Real.step(fx, _)); near.zero(d, fx, b)), +i => e2 => h2 => near.nop(d, i, fx, b, r, e2, h2))(g)(h3)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @n5: Nearly(fx, c, r) -> Nearly(fx, R.Cfg.step(fx, c), Ml.Real.step(fx, r))}(n))

# What the model's run does
# -------------------------

def with.same(c: R.Cfg) -> Sigma<&2, &2, Cn.Bits(), b => {c == Cfg.with(c, b) : R.Cfg}>:
  match c:
    case R.Cfg.on{_, Ex.Wasm.Store{_, _, _, _, _, _, _, +bs}, _}:
      (bs, {==})
    case R.Cfg.off{_, Ex.Wasm.Store{_, _, _, _, _, _, _, +bs}, _}:
      (bs, {==})

def start.of(-fx: Ex.Wasm.Fixed, +c: R.Cfg, h: Sigma<&2, &2, Cn.Bits(), b => {c == Cfg.with(c, b) : R.Cfg}>) -> Nearly(fx, c, c):
  (+b, e) = h
  Inr{at_once(fx, c, c, b, e)}

def on.ours(c: R.Cfg, h: {R.Cfg.is_on(c) == True{} : Bool}, g: {Ours(c) == False{} : Bool}) -> {R.Cfg.is_on(c) == False{} : Bool}:
  match c:
    case R.Cfg.on{_, _, _}:
      g
    case R.Cfg.off{_, _, _}:
      {==}

def nearly.on(+fx: Ex.Wasm.Fixed, +c: R.Cfg, +r: R.Cfg, n: Nearly(fx, c, r), +h: {R.Cfg.is_on(c) == True{} : Bool}) -> {R.Cfg.is_on(r) == True{} : Bool}:
  match n:
    case Inl{x}:
      K.ft({R.Cfg.is_on(r) == True{} : Bool}, Equal.trans(Bool, True{}, R.Cfg.is_on(c), False{}, Equal.sym(Bool, R.Cfg.is_on(c), True{}, h), on.ours(c, h, x)))
    case Inr{x}:
      (+j, n1) = x
      (+d, n2) = n1
      (+b, n3) = n2
      (e, n4) = n3
      (g, _) = n4
      Ml.off.short(j, fx, r, (%Equal.sym(R.Cfg, Ml.Real.steps(j, fx, r), Cfg.with(d, b), g) : {R.Cfg.is_on(_) == True{} : Bool}; %Equal.sym(Bool, R.Cfg.is_on(Cfg.with(d, b)), R.Cfg.is_on(d), {\{R.Cfg.on: _ => _ => _ => {==}; \{R.Cfg.off: _ => _ => _ => {==}; \{}}} : @d3: R.Cfg -> {R.Cfg.is_on(Cfg.with(d3, b)) == R.Cfg.is_on(d3) : Bool}}(d)) : {_ == True{} : Bool}; %{\{R.Cfg.on: \{Nil: _ => _ => {==}; \{Con: \{Ex.Wasm.Frame: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{R.Cfg.off: _ => _ => _ => {==}; \{}}} : @d2: R.Cfg -> {R.Cfg.is_on(Pad(j, d2)) == R.Cfg.is_on(d2) : Bool}}(d) : {_ == True{} : Bool}; %e : {R.Cfg.is_on(_) == True{} : Bool}; h : {R.Cfg.is_on(Ml.Real.steps(j, fx, r)) == True{} : Bool}))

# it goes on as long
def long(+n: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, h: R.Long(n, fx, c)) -> Ml.Long(n, fx, c):
  nearly.on(fx, R.Cfg.steps(n, fx, c), Ml.Real.steps(n, fx, c), nearly.steps(n, fx, c, c, start.of(fx, c, with.same(c))), h)

def Off(-r: R.Cfg, -e: R.End, -s: Ex.Wasm.Store, -cs: List<&2, Nat>) -> Data:
  Sigma<&2, &2, Cn.Bits(), b => {r == R.Cfg.off{e, With(s, b), cs} : R.Cfg}>

def near.off.of(d: R.Cfg, +j: Nat, -fx: Ex.Wasm.Fixed, +r: R.Cfg, +b: Cn.Bits(), +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, p: {R.Cfg.off{e, s, cs} == Pad(j, d) : R.Cfg}, g: {Ml.Real.steps(j, fx, r) == Cfg.with(d, b) : R.Cfg}, h: {Bool.or(Zero(j), Full(d)) == True{} : Bool}) -> Off(r, e, s, cs):
  match d:
    case R.Cfg.on{Nil{}, _, _}:
      K.ft(Off(r, e, s, cs), Equal.sym(Bool, False{}, True{}, Equal.cong(R.Cfg, Bool, x => R.Cfg.is_on(x), R.Cfg.off{e, s, cs}, d, p)))
    case R.Cfg.on{Con{Ex.Wasm.Frame{_, _, _, _, _}, _}, _, _}:
      K.ft(Off(r, e, s, cs), Equal.sym(Bool, False{}, True{}, Equal.cong(R.Cfg, Bool, x => R.Cfg.is_on(x), R.Cfg.off{e, s, cs}, Pad(j, d), p)))
    case R.Cfg.off{+e2, +s2, +cs2}:
      By.nat(j, j2 => @g2: {Ml.Real.steps(j2, fx, r) == R.Cfg.off{e, With(s, b), cs} : R.Cfg} -> @h2: {Bool.or(Zero(j2), False{}) == True{} : Bool} -> Off(r, e, s, cs), g2 => h2 => (b, g2), i => g2 => h2 => K.ff(Off(r, e, s, cs), h2))((%Equal.sym(R.Cfg, R.Cfg.off{e, s, cs}, d, p) : {Ml.Real.steps(j, fx, r) == Cfg.with(_, b) : R.Cfg}; g : {Ml.Real.steps(j, fx, r) == Cfg.with(R.Cfg.off{e, s, cs}, b) : R.Cfg}))(h)

# it ends so, but for the engine's bits
def ends(+n: Nat, +fx: Ex.Wasm.Fixed, +c: R.Cfg, +e: R.End, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +ho: {End.ours(e) == True{} : Bool}, h: {R.Cfg.steps(n, fx, c) == R.Cfg.off{e, s, cs} : R.Cfg}) -> Off(Ml.Real.steps(n, fx, c), e, s, cs):
  {\{Inl: x => K.ft(Off(Ml.Real.steps(n, fx, c), e, s, cs), Equal.trans(Bool, True{}, End.ours(e), False{}, Equal.sym(Bool, End.ours(e), True{}, ho), x)); \{Inr: \{Tuple: +j => \{Tuple: +d => \{Tuple: +b => \{Tuple: p => \{Tuple: g => f => near.off.of(d, j, fx, Ml.Real.steps(n, fx, c), b, e, s, cs, p, g, f); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @n5: Nearly(fx, R.Cfg.off{e, s, cs}, Ml.Real.steps(n, fx, c)) -> Off(Ml.Real.steps(n, fx, c), e, s, cs)}((%h : Nearly(fx, _, Ml.Real.steps(n, fx, c)); nearly.steps(n, fx, c, c, start.of(fx, c, with.same(c))) : Nearly(fx, R.Cfg.off{e, s, cs}, Ml.Real.steps(n, fx, c))))
