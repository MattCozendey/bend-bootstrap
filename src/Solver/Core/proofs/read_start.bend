import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D
import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./conv_sucs.bend as Cu
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./read_named.bend as Rd
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./subst_terms.bend as Tms
import ./store_two.bend as Tw
import ./store_loose.bend as Lo
import ./store_bits.bend as B
import ./read_token.bend as Rt
import ./read_tokname.bend as Tn
import ./store_fill.bend as Fi
import ./read_tokmore.bend as Tm
import ./read_tokdef.bend as Td
import ./top_bytes.bend as By
import ./read_step.bend as Rp
import ./read_first.bend as Rf
import ./read_new.bend as Nw
import ./top_ask.bend as As
import ./read_on.bend as Ro

# A new book
# ==========

# The bodies of the known defs
# ----------------------------

def body_add(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.add()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.add()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_double(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.double()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.double()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_cmp(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.cmp()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.cmp()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_sub(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.sub()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.sub()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_mul(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.mul()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.mul()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_nat(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.nat()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.nat()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_inc(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.inc()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.inc()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_word(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.word()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.step()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_zero(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.zero()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def tk_as(-X: Maybe<List<&2, Bk.Item>>, -Y: Maybe<List<&2, Bk.Item>>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, e: {X == Y : Maybe<List<&2, Bk.Item>>}, t: Rt.Tk<X, r, d, dn, kp>) -> Rt.Tk<Y, r, d, dn, kp>:
  %e : Rt.Tk<_, r, d, dn, kp>
  t

def sums(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Nil{}}, r, d, dn, None{}>) -> Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}, Kn.Reader.sums(r), d, dn, None{}>:
  tk_as(By.Items(Rp.TokBytes(Kn.Known.mul()), Some{Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}, Kn.Reader.tokens(Kn.Known.mul(), Kn.Reader.tokens(Kn.Known.sub(), Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r))))), d, dn, None{}, body_mul(Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}),
    Rp.tokens(Kn.Known.mul(), Some{Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}, Kn.Reader.tokens(Kn.Known.sub(), Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r)))), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.sub()), Some{Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}), Some{Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}, Kn.Reader.tokens(Kn.Known.sub(), Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r)))), d, dn, None{}, body_sub(Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}),
    Rp.tokens(Kn.Known.sub(), Some{Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}, Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r))), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.cmp()), Some{Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}), Some{Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}, Kn.Reader.tokens(Kn.Known.cmp(), Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r))), d, dn, None{}, body_cmp(Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}),
    Rp.tokens(Kn.Known.cmp(), Some{Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}, Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r)), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.double()), Some{Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}), Some{Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}, Kn.Reader.tokens(Kn.Known.double(), Kn.Reader.tokens(Kn.Known.add(), r)), d, dn, None{}, body_double(Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}),
    Rp.tokens(Kn.Known.double(), Some{Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}, Kn.Reader.tokens(Kn.Known.add(), r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.add()), Some{Nil{}}), Some{Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}, Kn.Reader.tokens(Kn.Known.add(), r), d, dn, None{}, body_add(Nil{}),
    Rp.tokens(Kn.Known.add(), Some{Nil{}}, r, d, dn, None{}, t))))))))))

def bodies(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}, r, d, dn, None{}>) -> Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.zero(), Kn.Reader.tokens(Kn.Known.word(), Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r)))), d, dn, None{}>:
  tk_as(By.Items(Rp.TokBytes(Kn.Known.zero()), Some{Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.zero(), Kn.Reader.tokens(Kn.Known.word(), Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r)))), d, dn, None{}, body_zero(Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}),
    Rp.tokens(Kn.Known.zero(), Some{Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.word(), Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r))), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.word()), Some{Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.word(), Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r))), d, dn, None{}, body_word(Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}),
    Rp.tokens(Kn.Known.word(), Some{Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}, Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r)), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.inc()), Some{Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}, Kn.Reader.tokens(Kn.Known.inc(), Kn.Reader.tokens(Kn.Known.nat(), r)), d, dn, None{}, body_inc(Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}),
    Rp.tokens(Kn.Known.inc(), Some{Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}, Kn.Reader.tokens(Kn.Known.nat(), r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.nat()), Some{Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}, Kn.Reader.tokens(Kn.Known.nat(), r), d, dn, None{}, body_nat(Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}),
    Rp.tokens(Kn.Known.nat(), Some{Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}, r, d, dn, None{}, t))))))))

def body_wzero(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.wzero()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.wzero()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_wnat(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.wnat()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.wnat()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

# the bodies of Word.zero and Word.from_nat of Shared, after those of U32.from_nat
def wbodies(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}, r, d, dn, None{}>) -> Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.wnat(), Kn.Reader.tokens(Kn.Known.wzero(), r)), d, dn, None{}>:
  tk_as(By.Items(Rp.TokBytes(Kn.Known.wnat()), Some{Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.wnat(), Kn.Reader.tokens(Kn.Known.wzero(), r)), d, dn, None{}, body_wnat(Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}),
    Rp.tokens(Kn.Known.wnat(), Some{Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.wzero(), r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.wzero()), Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.wzero(), r), d, dn, None{}, body_wzero(Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}),
    Rp.tokens(Kn.Known.wzero(), Some{Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}, r, d, dn, None{}, t))))

def body_go(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.go()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.divgo()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

def body_dm(-its: List<&2, Bk.Item>) -> {By.Items(Rp.TokBytes(Kn.Known.dm()), Some{its}) == Some{Con{Bk.Item.term{Kt.Kt.divmod()}, its}} : Maybe<List<&2, Bk.Item>>}:
  {==}

# the bodies of Nat.divmod.go and Nat.divmod, after those of Word.from_nat
def dbodies(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}, r, d, dn, None{}>) -> Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.dm(), Kn.Reader.tokens(Kn.Known.go(), r)), d, dn, None{}>:
  tk_as(By.Items(Rp.TokBytes(Kn.Known.dm()), Some{Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.dm(), Kn.Reader.tokens(Kn.Known.go(), r)), d, dn, None{}, body_dm(Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}),
    Rp.tokens(Kn.Known.dm(), Some{Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.go(), r), d, dn, None{}, tk_as(By.Items(Rp.TokBytes(Kn.Known.go()), Some{Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}), Some{Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}, Kn.Reader.tokens(Kn.Known.go(), r), d, dn, None{}, body_go(Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}),
    Rp.tokens(Kn.Known.go(), Some{Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}, r, d, dn, None{}, t))))

type Begun<-r: Kn.Start, -d: Nat, -dn: Nat> is Data:
  Begun.over{-r2: R.Reader, known: Kn.Known, o: Ov.Over<r2>, e: {r == Kn.Start{r2, known} : Kn.Start}}
  Begun.on{-r2: R.Reader, known: Kn.Known, o: Rt.On<Nil{}, r2, d, dn, Some{known}>, e: {r == Kn.Start{r2, known} : Kn.Start}}

def of_over(st: List<&2, U32>, +m: St.M, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32, +bad: Bool, -d: Nat, -dn: Nat, f: @+b: Bool -> Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, Bool.or(b, bad)}>) ->
  Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}), d, dn>:
  match st:
    case Nil{}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Nil{}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Nil{}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}
    case Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Con{+x7, Con{+x8, Con{+x9, Con{+x10, Con{+x11, Con{+x12, Con{+x13, Nil{}}}}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Kn.Known{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1}, f(False{}), {==}}
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}}}}}}}}:
      Begun.over{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, f(True{}), {==}}

def over_bad(b: Bool, +m: St.M, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32) -> Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, Bool.or(b, True{})}>:
  match b:
    case True{}:
      Ov.Over.bad{m, n, Nil{}, order, count, {==}}
    case False{}:
      Ov.Over.bad{m, n, Nil{}, order, count, {==}}

def of_over.any(-r: R.Reader, -d: Nat, -dn: Nat, o: Ov.Over<r>) -> Begun<Kn.Start.of(r), d, dn>:
  match o:
    case Ov.Over.bad{+m, +n, st, +order, +count, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, True{}}, e) : Begun<Kn.Start.of(_), d, dn>
      of_over(st, m, n, order, count, True{}, d, dn, b => over_bad(b, m, n, order, count))
    case Ov.Over.out{+m, +n, st, +order, +count, +bad, +o, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : Begun<Kn.Start.of(_), d, dn>
      of_over(st, m, n, order, count, bad, d, dn, b => Ov.Over.out{m, n, Nil{}, order, count, Bool.or(b, bad), o, {==}})

def env_known(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, -known: Kn.Known, k: Rr.KnownOk<N, w, known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>) -> Rt.Env<N, ds, w, m, n, l, count, d, dn, Some{known}>:
  match en:
    case Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, k}

def of_thirteen(-r: R.Reader, -d: Nat, -dn: Nat, h: Rt.On<Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}, r, d, dn, None{}>) -> Begun<Kn.Start.of(r), d, dn>:
  match h:
    case Rt.On{N, ds, w, +m, +n, l, st, +order, +count, e, en, Ss.Top{+x1, +r1, e1, Ss.Tm{p1, o1}, Ss.Top{+x2, +r2, e2, Ss.Tm{p2, o2}, Ss.Top{+x3, +r3, e3, Ss.Tm{p3, o3}, Ss.Top{+x4, +r4, e4, Ss.Tm{p4, o4}, Ss.Top{+x5, +r5, e5, Ss.Tm{p5, o5}, Ss.Top{+x6, +r6, e6, Ss.Tm{p6, o6}, Ss.Top{+x7, +r7, e7, Ss.Tm{p7, o7}, Ss.Top{+x8, +r8, e8, Ss.Tm{p8, o8}, Ss.Top{+x9, +r9, e9, Ss.Tm{p9, o9}, Ss.Top{+x10, +r10, e10, Ss.Tm{p10, o10}, Ss.Top{+x11, +r11, e11, Ss.Tm{p11, o11}, Ss.Top{+x12, +r12, e12, Ss.Tm{p12, o12}, Ss.Top{+x13, +r13, e13, Ss.Tm{p13, o13}, Ar.Both{e14, ed}}}}}}}}}}}}}}}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : Begun<Kn.Start.of(_), d, dn>
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), _, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, _}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, _}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r3, Con{x4, r4}, e4) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, _}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r4, Con{x5, r5}, e5) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, _}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r5, Con{x6, r6}, e6) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, _}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r6, Con{x7, r7}, e7) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, _}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r7, Con{x8, r8}, e8) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, _}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r8, Con{x9, r9}, e9) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, _}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r9, Con{x10, r10}, e10) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, _}}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r10, Con{x11, r11}, e11) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, _}}}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r11, Con{x12, r12}, e12) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, _}}}}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r12, Con{x13, r13}, e13) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, _}}}}}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      %Equal.sym(List<&2, U32>, r13, Nil{}, e14) : Begun<Kn.Start.of(R.Reader{St.st(m), Da.na(n), Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Con{x9, Con{x10, Con{x11, Con{x12, Con{x13, _}}}}}}}}}}}}}, Ar.arr(U32, order), count, False{}}), d, dn>
      +known : Kn.Known = Kn.Known{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1}
      Begun.on{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, False{}}, known,
        Rt.On{N, ds, w, m, n, l, Nil{}, order, count, {==}, env_known(N, ds, w, m, n, l, count, d, dn, None{}, known, Rr.KnownOk{x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, {==}, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1}, en), Ar.Both{{==}, ed}}, {==}}

def of_on(its: List<&2, Bk.Item>, -r: R.Reader, -d: Nat, -dn: Nat, e9: {its == Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}} : List<&2, Bk.Item>}, h: Rt.On<its, r, d, dn, None{}>) -> Begun<Kn.Start.of(r), d, dn>:
  of_thirteen(r, d, dn, (%e9 : Rt.On<_, r, d, dn, None{}>; h))

def get_items(x: Maybe<List<&2, Bk.Item>>) -> List<&2, Bk.Item>:
  match x:
    case None{}:
      Nil{}
    case Some{its}:
      its

def is_some(x: Maybe<List<&2, Bk.Item>>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def start_of(-r: R.Reader, -d: Nat, -dn: Nat, t: Rt.Tk<Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, r, d, dn, None{}>) -> Begun<Kn.Start.of(r), d, dn>:
  match t:
    case Rt.Tk.lost{e}:
      Empty.absurd(Begun<Kn.Start.of(r), d, dn>, (%e : is_some(_); Unit{}))
    case Rt.Tk.over{o}:
      of_over.any(r, d, dn, o)
    case Rt.Tk.on{its, e, h}:
      of_on(its, r, d, dn, Equal.sym(List<&2, Bk.Item>, Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}, its, Equal.cong(Maybe<List<&2, Bk.Item>>, List<&2, Bk.Item>, z => get_items(z), Some{Con{Bk.Item.term{Kt.Kt.divmod()}, Con{Bk.Item.term{Kt.Kt.divgo()}, Con{Bk.Item.term{Kt.Kt.wnat()}, Con{Bk.Item.term{Kt.Kt.wzero()}, Con{Bk.Item.term{Kt.Kt.u32(0n)}, Con{Bk.Item.term{Kt.Kt.step()}, Con{Bk.Item.term{Kt.Kt.inc()}, Con{Bk.Item.term{Kt.Kt.nat()}, Con{Bk.Item.term{Kt.Kt.mul()}, Con{Bk.Item.term{Kt.Kt.sub()}, Con{Bk.Item.term{Kt.Kt.cmp()}, Con{Bk.Item.term{Kt.Kt.double()}, Con{Bk.Item.term{Kt.Kt.add()}, Nil{}}}}}}}}}}}}}}}, Some{its}, e)), h)

# The state before the first token
# --------------------------------

def five(names: Nat, h: {Nat.is_le(26n, P.Pow(names)) == True{} : Bool}) -> {Nat.is_le(5n, names) == True{} : Bool}:
  match names:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n+p:
      K.le.of_zero(p)

def five_tb(+names: Nat, -n: Da.NM, -l: Se.Lts, t: Rn.Tb<n, l, Con{Nil{}, Kt.Kt.names()}, names>) -> {Nat.is_le(5n, names) == True{} : Bool}:
  match t:
    case Rn.Tb{rows, heads, dense, d, v, el, en, hd, he, fr, fh, fd, ok, lk, hv, de, cv, bl, ls, l1, m1, ms}:
      five(names, ms)

def first_no(+rows: Nat, +book: Nat, +names: Nat, +n: Da.NM, z: {Ov.NM.room(n) == 0 : U32}, p: Da.PairOf<C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))>) -> Ov.Over<C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), Da.na(n), names)>:
  match p:
    case Da.PairOf{+m, x, e}:
      %Equal.sym(S.St & U32, C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), (St.st(m), x), e) : Ov.Over<C.Reader.new(_, Da.na(n), names)>
      %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Nw.array_new(U32, names, 0)) : Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}>
      Ov.Over.out{m, n, Nil{}, Ar.Fill(U32, names, 0), 0, False{}, Ov.Out.room{Tn.no_room(n, z)}, {==}}

def first_on(-r: S.St & U32, +rows: Nat, +names: Nat, +n: Da.NM, +l: Se.Lts, tb: Rn.Tb<n, l, Con{Nil{}, Kt.Kt.names()}, names>, b: Rr.Begun<rows, names, r>) -> Rt.Tk<Some{Nil{}}, C.Reader.new(r, Da.na(n), names), rows, names, None{}>:
  match b:
    case Rr.Begun{w, +m, t, e, ok, St.May.dead{el}, pl, fd}:
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(_, Da.na(n), names), rows, names, None{}>
      %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Nw.array_new(U32, names, 0)) : Rt.Tk<Some{Nil{}}, R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}, rows, names, None{}>
      Rt.Tk.over{Ov.Over.out{m, n, Nil{}, Ar.Fill(U32, names, 0), 0, False{}, Ov.Out.steps{el}, {==}}}
    case Rr.Begun{w, +m, t, e, ok, St.May.yes{fi}, pl, fd}:
      %Equal.sym(S.St & U32, r, (St.st(m), t), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(_, Da.na(n), names), rows, names, None{}>
      %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Nw.array_new(U32, names, 0)) : Rt.Tk<Some{Nil{}}, R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}, rows, names, None{}>
      Rt.Tk.on{Nil{}, {==}, Rt.On{Rr.N0(), Nil{}, w, m, n, l, Nil{}, Ar.Fill(U32, names, 0), 0, {==}, Rt.Env{ok, tb, fd, pl, {==}, {==}, fi, {==}, Unit{}}, Ar.Both{{==}, {==}}}}

def first_tk(+rows: Nat, +book: Nat, +names: Nat, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool}, hn: {Nat.is_le(names, 24n) == True{} : Bool},
  -ns: R.Names, f: Rf.First<names, ns>) -> Rt.Tk<Some{Nil{}}, C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), ns, names), rows, names, None{}>:
  match f:
    case Rf.First.no{+n, e, z}:
      %Equal.sym(R.Names, ns, Da.na(n), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), _, names), rows, names, None{}>
      Rt.Tk.over{first_no(rows, book, names, n, z, Da.pair_of(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1)))))}
    case Rf.First.on{+n, +l, e, +tb}:
      %Equal.sym(R.Names, ns, Da.na(n), e) : Rt.Tk<Some{Nil{}}, C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), _, names), rows, names, None{}>
      first_on(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), rows, names, n, l, tb, Rk.begin(rows, book, names, hr, hb, hs, hn, five_tb(names, n, l, tb)))

def core_of(-s: Kn.Start, +rows: Nat, +names: Nat, b: Begun<s, rows, names>) -> Ro.Read<Nil{}, C.Core.start(s, U32.shln(1, rows), rows)>:
  match b:
    case Begun.over{r2, +known, o, e}:
      +us = Ar.Fill(U32, C.Places.near(rows, 18n), 0)
      %Equal.sym(Kn.Start, s, Kn.Start{r2, known}, e) : Ro.Read<Nil{}, C.Core.start(_, U32.shln(1, rows), rows)>
      %Equal.sym(Array<U32>, Array.new(U32, C.Places.near(rows, 18n), 0), Ar.arr(U32, us), Nw.array_new(U32, C.Places.near(rows, 18n), 0)) : Ro.Read<Nil{}, C.Core{r2, _, U32.shln(1, rows), known, False{}, 0, 0, 0}>
      Ro.Read.shut{Sh.shut_of(r2, us, U32.shln(1, rows), known, o)}
    case Begun.on{r2, +known, o, e}:
      +us = Ar.Fill(U32, C.Places.near(rows, 18n), 0)
      %Equal.sym(Kn.Start, s, Kn.Start{r2, known}, e) : Ro.Read<Nil{}, C.Core.start(_, U32.shln(1, rows), rows)>
      %Equal.sym(Array<U32>, Array.new(U32, C.Places.near(rows, 18n), 0), Ar.arr(U32, us), Nw.array_new(U32, C.Places.near(rows, 18n), 0)) : Ro.Read<Nil{}, C.Core{r2, _, U32.shln(1, rows), known, False{}, 0, 0, 0}>
      Ro.Read.on{Ro.Reading{Nil{}, {==}, {==}, Nil{}, {==}, rows, names, r2, known, us, U32.shln(1, rows), o, Nw.shln_u(rows), P.Uses{C.Places.near(rows, 18n), K.le.trans(C.Places.near(rows, 18n), 18n, 24n, Cu.nmin_r(rows, 18n), {==}), Nw.fill_full(U32, C.Places.near(rows, 18n), 0)}, {==}}}

def start_new(-r: R.Reader, +d: Nat, +dn: Nat, t: Rt.Tk<Some{Nil{}}, r, d, dn, None{}>) -> Begun<Kn.Start.new(r), d, dn>:
  start_of(Kn.Reader.tokens(Kn.Known.dm(), Kn.Reader.tokens(Kn.Known.go(), Kn.Reader.tokens(Kn.Known.wnat(), Kn.Reader.tokens(Kn.Known.wzero(), Kn.Reader.nats(r))))), d, dn,
    dbodies(Kn.Reader.tokens(Kn.Known.wnat(), Kn.Reader.tokens(Kn.Known.wzero(), Kn.Reader.nats(r))), d, dn, wbodies(Kn.Reader.nats(r), d, dn, bodies(Kn.Reader.sums(r), d, dn, sums(r, d, dn, t)))))

def start_ns(+rows: Nat, +book: Nat, +names: Nat, +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool}, +hn: {Nat.is_le(names, 24n) == True{} : Bool}, -ns: R.Names, f: Rf.First<names, ns>) ->
  Ro.Read<Nil{}, C.Core.start(Kn.Start.new(C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), ns, names)), U32.shln(1, rows), rows)>:
  core_of(Kn.Start.new(C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), ns, names)), rows, names, start_new(C.Reader.new(C.St.first(C.St.new(rows, book, names, U32.sub(U32.shln(1, rows), 1))), ns, names), rows, names, first_tk(rows, book, names, hr, hb, hs, hn, ns, f)))

# a new book. The sizes are 2^24 at most, and the finder of the book is not the small one
def start(+rows: Nat, +book: Nat, +names: Nat, +letters: Nat,
  +hr: {Nat.is_le(rows, 24n) == True{} : Bool}, hb: {Nat.is_le(book, 24n) == True{} : Bool}, hs: {Nat.is_eq(book, 12n) == False{} : Bool},
  +hn: {Nat.is_le(names, 24n) == True{} : Bool}, hl: {Nat.is_le(letters, 24n) == True{} : Bool}
) -> Ro.Read<Nil{}, C.Core.new(rows, book, names, letters)>:
  start_ns(rows, book, names, hr, hb, hs, hn, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names)), Rf.first(letters, names, hl, hn))
