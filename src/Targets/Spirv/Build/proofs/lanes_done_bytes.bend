import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/shared.bend as Sd
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/spots_far.bend as Fa
import ../../Link/proofs/may_slots.bend as Ms
import ./lanes_boots.bend as B
import ./lanes_host.bend as H
import ./lanes_now.bend as N
import ./lanes_done_near.bend as Ne
import ./lanes_done_turn.bend as Du

# The bytes of the host in two memories
# =====================================
#
# For Done.law. m: the buffers of the way, u: the real ones. They have the same words, and the host writes the same bytes in both. LEMMA write.same: then they have the same words again. LEMMA write.out: a word before the bytes stays. LEMMA reads: each word is the same in both

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Bs() -> Data:
  List<&2, Word(8n)>

# The same words
# --------------

def reads.some(+m: Mm.Buffers, +i: U32, +z: Mu(), +ex: {Me.Read(m, 1, i) == None{} : Mu()}, h: Sigma<&2, &2, U32, x => {Me.Read(m, 1, i) == Some{x} : Mu()}>) -> {None{} == z : Mu()}:
  (+x, +e) = h
  K.none.some(U32, {None{} == z : Mu()}, x, Equal.trans(Mu(), None{}, Me.Read(m, 1, i), Some{x}, Equal.sym(Mu(), Me.Read(m, 1, i), None{}, ex), e))

def reads.none(z: Mu(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +ez: {Me.Read(u, 1, i) == z : Mu()}, +ex: {Me.Read(m, 1, i) == None{} : Mu()}, +s: B.Same.size(m, u, 1)) -> {None{} == z : Mu()}:
  match z:
    case None{}:
      {==}
    case Some{+y}:
      +a = {Du.in.move(m, u, 1, i, s, K.p2.snd({Sa.Raw(u, 1, i) == Some{y} : Mu()}, W.In(u, 1, i), Sa.raw.read(u, 1, i, y, ez))) : W.In(m, 1, i)}
      reads.some(m, i, Some{y}, ex, Sa.in.some(m, 1, i, a))

def reads.of(x: Mu(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +ex: {Me.Read(m, 1, i) == x : Mu()}, w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1)) -> {Me.Read(m, 1, i) == Me.Read(u, 1, i) : Mu()}:
  match x:
    case None{}:
      %Equal.sym(Mu(), Me.Read(m, 1, i), None{}, ex) : {_ == Me.Read(u, 1, i) : Mu()}
      reads.none(Me.Read(u, 1, i), m, u, i, {==}, ex, s)
    case Some{+y}:
      Ne.longer.at(m, u, i, w, K.p2.snd({Sa.Raw(m, 1, i) == Some{y} : Mu()}, W.In(m, 1, i), Sa.raw.read(m, 1, i, y, ex)))

# LEMMA
def reads(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, w: N.Longer(m, u, 1), +s: B.Same.size(m, u, 1)) -> {Me.Read(m, 1, i) == Me.Read(u, 1, i) : Mu()}:
  reads.of(Me.Read(m, 1, i), m, u, i, {==}, w, s)

# One word more
# -------------

def At(+b: Mm.Buffer, +j: U32) -> Mu():
  Me.Read.of(b, j)

def has.of(p: Bool, q: Bool, -x: U32, -y: U32, e: {Bool.pick(Mu(), p, Some{x}, None{}) == Bool.pick(Mu(), q, Some{y}, None{}) : Mu()}) -> {p == q : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.none.some(U32, {True{} == False{} : Bool}, x, Equal.sym(Mu(), Some{x}, None{}, e))
    case False{} True{}:
      K.none.some(U32, {False{} == True{} : Bool}, y, e)

def has.no(+d: Mm.Buffer, +j: U32, +e: {Me.Has(d, j) == False{} : Bool}) -> {At(d, j) == None{} : Mu()}:
  %Equal.sym(Bool, Me.Has(d, j), False{}, e) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, j)}}, None{}) == None{} : Mu()}
  {==}

def there(h: Bool, +b: Mm.Buffer, +c: Mm.Buffer, +i: U32, +x: U32, +eh: {Me.Has(b, i) == h : Bool}, +ec: {Me.Has(c, i) == h : Bool}) -> {At(Sv.Spirv.with_word(b, i, x), i) == At(Sv.Spirv.with_word(c, i, x), i) : Mu()}:
  match h:
    case True{}:
      Equal.trans(Mu(), At(Sv.Spirv.with_word(b, i, x), i), Some{x}, At(Sv.Spirv.with_word(c, i, x), i), H.worded.same(b, i, x, eh), Equal.sym(Mu(), At(Sv.Spirv.with_word(c, i, x), i), Some{x}, H.worded.same(c, i, x, ec)))
    case False{}:
      +nb = {has.no(Sv.Spirv.with_word(b, i, x), i, Equal.trans(Bool, Me.Has(Sv.Spirv.with_word(b, i, x), i), Me.Has(b, i), False{}, H.worded.has(b, i, x, i), eh)) : {At(Sv.Spirv.with_word(b, i, x), i) == None{} : Mu()}}
      +nc = {has.no(Sv.Spirv.with_word(c, i, x), i, Equal.trans(Bool, Me.Has(Sv.Spirv.with_word(c, i, x), i), Me.Has(c, i), False{}, H.worded.has(c, i, x, i), ec)) : {At(Sv.Spirv.with_word(c, i, x), i) == None{} : Mu()}}
      Equal.trans(Mu(), At(Sv.Spirv.with_word(b, i, x), i), None{}, At(Sv.Spirv.with_word(c, i, x), i), nb, Equal.sym(Mu(), At(Sv.Spirv.with_word(c, i, x), i), None{}, nc))

def other(+b: Mm.Buffer, +i: U32, +x: U32, +j: U32, +h: {U32.is_eq(j, i) == False{} : Bool}) -> {At(Sv.Spirv.with_word(b, i, x), j) == At(b, j) : Mu()}:
  H.worded.other(Some{b}, i, x, j, h)

def one.if(q: Bool, +b: Mm.Buffer, +c: Mm.Buffer, +i: U32, +x: U32, +j: U32, +eq: {U32.is_eq(j, i) == q : Bool}, +e: {At(b, j) == At(c, j) : Mu()}) -> {At(Sv.Spirv.with_word(b, i, x), j) == At(Sv.Spirv.with_word(c, i, x), j) : Mu()}:
  match q:
    case True{}:
      +ji = {Q.eq.of(j, i, eq) : {j == i : U32}}
      %Equal.sym(U32, j, i, ji) : {At(Sv.Spirv.with_word(b, i, x), _) == At(Sv.Spirv.with_word(c, i, x), _) : Mu()}
      +ei = {(%ji : {At(b, _) == At(c, _) : Mu()}; e) : {At(b, i) == At(c, i) : Mu()}}
      there(Me.Has(b, i), b, c, i, x, {==}, Equal.sym(Bool, Me.Has(b, i), Me.Has(c, i), has.of(Me.Has(b, i), Me.Has(c, i), U32{Mm.Buffer.word(b, i)}, U32{Mm.Buffer.word(c, i)}, ei)))
    case False{}:
      Equal.trans(Mu(), At(Sv.Spirv.with_word(b, i, x), j), At(b, j), At(Sv.Spirv.with_word(c, i, x), j), other(b, i, x, j, eq), Equal.trans(Mu(), At(b, j), At(c, j), At(Sv.Spirv.with_word(c, i, x), j), e, Equal.sym(Mu(), At(Sv.Spirv.with_word(c, i, x), j), At(c, j), other(c, i, x, j, eq))))

def one(+b: Mm.Buffer, +c: Mm.Buffer, +i: U32, +x: U32, +j: U32, +e: {At(b, j) == At(c, j) : Mu()}) -> {At(Sv.Spirv.with_word(b, i, x), j) == At(Sv.Spirv.with_word(c, i, x), j) : Mu()}:
  one.if(U32.is_eq(j, i), b, c, i, x, j, {==}, e)

# The bytes
# ---------

def Four(+x: Word(8n), +y: Word(8n), +z: Word(8n), +t: Word(8n)) -> U32:
  U32{Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t)))}

# LEMMA
def write.same(xs: Bs(), +at: U32, +b: Mm.Buffer, +c: Mm.Buffer, +j: U32, +e: {At(b, j) == At(c, j) : Mu()}) -> {At(Sv.Spirv.write(xs, at, b), j) == At(Sv.Spirv.write(xs, at, c), j) : Mu()}:
  match xs:
    case Nil{}:
      e
    case Con{+x, Nil{}}:
      one(b, c, at, U32{Sd.Word.pad(8n, 24n, x)}, j, e)
    case Con{+x, Con{+y, Nil{}}}:
      one(b, c, at, U32{Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, x, y))}, j, e)
    case Con{+x, Con{+y, Con{+z, Nil{}}}}:
      one(b, c, at, U32{Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, x, Sd.Word.cat(8n, 8n, y, z)))}, j, e)
    case Con{+x, Con{+y, Con{+z, Con{+t, rest}}}}:
      write.same(rest, U32.inc(at), Sv.Spirv.with_word(b, at, Four(x, y, z, t)), Sv.Spirv.with_word(c, at, Four(x, y, z, t)), j, one(b, c, at, Four(x, y, z, t), j, e))

def no(+j: U32, +p: Nat, +h: Yes(Nat.is_lt(U32.to_nat(j), p)), +f: Yes(Nu.fits(Nm.n32(), p))) -> {U32.is_eq(j, Gr.U(p)) == False{} : Bool}:
  %Ar.as.nat(j) : {U32.is_eq(_, Gr.U(p)) == False{} : Bool}
  Ms.below(U32.to_nat(j), p, Na.to.fits(j), f, K.lt.le(U32.to_nat(j), p, h))

def less(+p: Nat, +n: Nat, +f: Yes(Nu.fits(Nm.n32(), Nat.add(p, n)))) -> Yes(Nu.fits(Nm.n32(), p)):
  Nu.fits.le(Nm.n32(), p, Nat.add(p, n), K.le.add(p, n), f)

# LEMMA
def write.out(xs: Bs(), +p: Nat, +b: Mm.Buffer, +j: U32, +h: Yes(Nat.is_lt(U32.to_nat(j), p)), +f: Yes(Nu.fits(Nm.n32(), Nat.add(p, Up.Cells(xs))))) -> {At(Sv.Spirv.write(xs, Gr.U(p), b), j) == At(b, j) : Mu()}:
  match xs f:
    case Nil{} _:
      {==}
    case Con{+x, Nil{}} +f0:
      other(b, Gr.U(p), U32{Sd.Word.pad(8n, 24n, x)}, j, no(j, p, h, less(p, 1n, f0)))
    case Con{+x, Con{+y, Nil{}}} +f0:
      other(b, Gr.U(p), U32{Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, x, y))}, j, no(j, p, h, less(p, 1n, f0)))
    case Con{+x, Con{+y, Con{+z, Nil{}}}} +f0:
      other(b, Gr.U(p), U32{Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, x, Sd.Word.cat(8n, 8n, y, z)))}, j, no(j, p, h, less(p, 1n, f0)))
    case Con{+x, Con{+y, Con{+z, Con{+t, +rest}}}} +f0:
      +d = Sv.Spirv.with_word(b, Gr.U(p), Four(x, y, z, t))
      +f1 = {(%K.add.succ(p, Up.Cells(rest)) : Yes(Nu.fits(Nm.n32(), _)); f0) : Yes(Nu.fits(Nm.n32(), Nat.add(1n+p, Up.Cells(rest))))}
      %Equal.sym(U32, U32.inc(Gr.U(p)), Gr.U(1n+p), Fa.next(p)) : {At(Sv.Spirv.write(rest, _, d), j) == At(b, j) : Mu()}
      Equal.trans(Mu(), At(Sv.Spirv.write(rest, Gr.U(1n+p), d), j), At(d, j), At(b, j), write.out(rest, 1n+p, d, j, K.lt.le.lt(U32.to_nat(j), p, 1n+p, h, K.le.succ(p, p, K.le.refl(p))), f1), other(b, Gr.U(p), Four(x, y, z, t), j, no(j, p, h, less(p, 1n+Up.Cells(rest), f0))))
