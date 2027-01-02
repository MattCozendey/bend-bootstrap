import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../impl.bend as C
import ../laws.bend as La
import ../solver.bend as V
import ../../../Shared/proofs/word.bend as W
import ./top_ask.bend as As
import ./top_four.bend as Fo
import ./top_law.bend as Tl
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The core gives a letter for each def that is asked
# ==================================================

def Bytes() -> Data:
  List<&2, Word(8n)>

def Defs() -> Data:
  List<&2, Bk.Def>

type Long<-bs: Bytes(), -r: C.Reply, -m: Nat> is Data:
  Long{l: Bytes(), -c: C.Core, e: {r == C.Reply{l, c} : C.Reply}, k: As.Asking<bs, c>, el: {List.length(&2, Word(8n), l) == m : Nat}}

def long_all(n: Nat, -bs: Bytes(), +i: U32, +l: Bytes(), -c: C.Core, k: As.Asking<bs, c>) -> Long<bs, C.Core.check(n, i, C.Reply{l, c}), Nat.add(n, List.length(&2, Word(8n), l))>:
  match n:
    case 0n:
      Long{l, c, {==}, k, {==}}
    case 1n++p:
      -t2 = List.length(&2, Word(8n), l)
      -t1 = C.Core.one(c, U32.add(i, U.U(p)))
      %K.add.succ(p, t2) : Long<bs, C.Core.check(1n+p, i, C.Reply{l, c}), _>
      {\{As.Asked: +b2 => c3 => e => k3 => _ => (%Equal.sym(C.Tell, t1, C.Tell{b2, c3}, e) : Long<bs, C.Core.check(p, i, C.Reply.put(_, l)), Nat.add(p, 1n+t2)>; long_all(p, bs, i, Con{Sd.Byte.from_u32(b2), l}, c3, k3)); \{}} : @a2: As.Asked<bs, t1, U32.add(i, U.U(p))> -> Long<bs, C.Core.check(p, i, C.Reply.put(t1, l)), Nat.add(p, 1n+t2)>}(As.ask_one(bs, c, k, U32.add(i, U.U(p))))

def long_end(-bs: Bytes(), -r: C.Reply, -m: Nat, a: Long<bs, r, m>) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(r)))) == m : Nat}:
  match a:
    case Long{+l, c, e, k, el}:
      -t1 = V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, c)))
      %Equal.sym(C.Reply, r, C.Reply{l, c}, e) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(_)))) == m : Nat}
      %Equal.sym(Bytes(), t1, l, {\{As.Shape: r2 => us => room => known => whole => steps => most => reads => e2 => (%Equal.sym(C.Core, c, C.Core{r2, us, room, known, whole, steps, most, reads}, e2) : {V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, _))) == l : Bytes()}; {==}); \{}} : @h2: As.Shape<c> -> {t1 == l : Bytes()}}(As.shape(bs, c, k))) : {List.length(&2, Word(8n), _) == m : Nat}
      el

# the reply to the question for n defs from the index from on
def Said(from: U32, +n: U32, c: C.Core) -> C.Reply:
  C.Reply.end(C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c))}))

def ask_is(+from: U32, +n: U32, -c: C.Core) -> {C.Core.run(La.Command.ask(from, n), c) == Said(from, n, c) : C.Reply}:
  -t1 = C.Bytes.four(n, Nil{})
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(from, t1)), C.Num{from, t1}, Fo.next_four(from, t1)) : {C.Core.ask(c, _) == Said(from, n, c) : C.Reply}
  %Equal.sym(C.Num, C.Num.next(t1), C.Num{n, Nil{}}, Fo.next_four(n, Nil{})) : {C.Core.ask.count(c, from, _) == Said(from, n, c) : C.Reply}
  {==}

# the core after the commands, whatever they are, gives n letters when it is asked for n defs
def ask_letters(+cs: List<&2, Bytes()>, +n: U32) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Core.run(La.Command.ask(0, n), Te.after.first(cs))))) == U32.to_nat(n) : Nat}:
  -t2 = La.Commands.book(cs, Nil{})
  -t1 = Te.after.first(cs)
  -t3 = C.Core.era(U32.is_eq(n, 1), C.Core.freeze(t1))
  %Equal.sym(C.Reply, C.Core.run(La.Command.ask(0, n), t1), Said(0, n, t1), ask_is(0, n, t1)) :
    {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(_))) == U32.to_nat(n) : Nat}
  %K.add.zero(U32.to_nat(n)) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(Said(0, n, t1)))) == _ : Nat}
  long_end(t2, C.Core.check(U32.to_nat(n), 0, C.Reply{Nil{}, t3}), Nat.add(U32.to_nat(n), 0n),
    long_all(U32.to_nat(n), t2, 0, Nil{}, t3,
      Tl.ask_era(t2, U32.is_eq(n, 1), C.Core.freeze(t1),
        Tl.freeze(t2, t1, Tl.after(cs, Nil{}, C.Core.first(), Tl.first())))))

# A letter 1
# ----------

def is_49(+b: Word(8n), h: K.Yes(V.Byte.is_one(b))) -> K.Yes(U32.is_eq(Sd.Byte.to_u32(b), 49)):
  %Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), W.byte_same(b, Sd.Byte.from_u32(49), h)) : K.Yes(U32.is_eq(Sd.Byte.to_u32(_), 49))
  {==}

# What is heard of a part
# -----------------------

def add_none(x: U32) -> {U32.add(0, x) == x : U32}:
  match x:
    case U32{w}:
      %N.zero.add(32n, w) : {U32{Word.adc(32n, Word.zero(32n), w, False{}, False{})} == U32{_} : U32}
      {==}
def index_fits(+i: Nat, h: K.Yes(N.fits(32n, i))) -> K.Yes(V.Index.fits(i)):
  %Equal.sym(U32, U32.add(0, U32.from_nat(i)), U32.from_nat(i), add_none(U32.from_nat(i))) : K.Yes(Nat.is_eq(i, U32.to_nat(_)))
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, h)) : K.Yes(Nat.is_eq(i, _))
  K.eq.refl(i)

# there is a letter for each def, and its index fits
def Sure(x: V.Heard) -> Bool:
  match x:
    case V.Heard{_, sure}:
      sure

def sure_heard(ds: Defs(), bs: Bytes(), +from: Nat, +why: List<&2, V.Why>, +sure: Bool, +el: {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, ds) : Nat},
  +hf: K.Yes(N.fits(32n, Nat.add(from, List.length(&2, Bk.Def, ds)))), h: K.Yes(sure)) -> K.Yes(Sure(V.Heard.of(ds, bs, from, why, sure))):
  match ds bs:
    case Nil{} _:
      h
    case Con{_, rest} Nil{}:
      K.ft(K.Yes(False{}), Equal.cong(Nat, Bool, n => By.nat(n, n3 => Bool, True{}, _ => False{}), 0n, 1n+List.length(&2, Bk.Def, rest), el))
    case Con{+d, +rest} Con{+b, +more}:
      sure_heard(rest, more, 1n+from, V.Why.put(Te.and.is_one(from, b), La.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)),
        (%el : {By.nat(1n+List.length(&2, Word(8n), more), n2 => Nat, 0n, p => p) == By.nat(_, n2 => Nat, 0n, p => p) : Nat}; {==}),
        (%K.add.succ(from, List.length(&2, Bk.Def, rest)) : K.Yes(N.fits(32n, _)); hf),
        K.and.i(sure, V.Index.fits(from), h, index_fits(from, N.fits.add(32n, from, 1n+List.length(&2, Bk.Def, rest), hf))))
