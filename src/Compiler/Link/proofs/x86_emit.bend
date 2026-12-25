# Link: direct x86-64 byte emitter & equivalence to Object's Out buffer
# =====================================================================
#
# Proves that Object/impl.bend's 4-byte-packing Out buffer (with O(1)-concat Seq
# and table-indexed relocations) emits the exact bytes of a direct x86-64 emitter
# (Code.bytes / Body.bytes / Piece.bytes) that resolves labels and function numbers
# directly via Nu.Nums, and proves Ob.Depth.ps < 2^31 implies N.fits(31n, Ad.Sets(xs)).

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/bytes.bend as By
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/pack.bend as Pk
import ../../shared/wasm/parts.bend as P
import ../../shared/x86/elf_num.bend as EN
import ./nums.bend as Nu
import ./table.bend as Tb
import ./out.bend as Ot
import ./object.bend as Oj
import ./adds.bend as Ad

def Bs() -> Data:
  List<&2, Word(8n)>

# Output bytes & lengths
# ----------------------

def Out.bytes(o: Ob.Out, +t: Ob.Rows, r: Bs()) -> Bs():
  Ob.Parts.bytes(Ot.parts(o), t, r)

def Part.bytes(p: Ob.Part, +t: Ob.Rows, r: Bs()) -> Bs():
  match p:
    case Ob.Part.byte{b}:
      By.Put(b, r)
    case Ob.Part.four{w}:
      Ob.Four(w, r)
    case Ob.Part.fn{s, q, u}:
      Ob.Four(Ob.Rows.fn(s, q, u, t), r)
    case Ob.Part.kind{q}:
      Ob.Four(Ob.Rows.kind(q, t), r)
    case Ob.Part.ctor{q, flags, lo}:
      Ob.Four(lo, Ob.Four(Em.Hi(Ob.Rows.kind(q, t), flags), r))

def part.len(p: Ob.Part, +t: Ob.Rows, +r: Bs()) ->
  {List.length(&2, Word(8n), Part.bytes(p, t, r)) == Nat.add(Ob.Part.size(p), List.length(&2, Word(8n), r)) : Nat}:
  match p:
    case Ob.Part.byte{_}:
      {==}
    case Ob.Part.four{_}:
      {==}
    case Ob.Part.fn{_, _, _}:
      {==}
    case Ob.Part.kind{_}:
      {==}
    case Ob.Part.ctor{_, _, _}:
      {==}

def parts.con(p: Ob.Part, -ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Con{p, ps}, t, r) == Ob.Parts.bytes(ps, t, Part.bytes(p, t, r)) : Bs()}:
  match p:
    case Ob.Part.byte{_}:
      {==}
    case Ob.Part.four{_}:
      {==}
    case Ob.Part.fn{_, _, _}:
      {==}
    case Ob.Part.kind{_}:
      {==}
    case Ob.Part.ctor{_, _, _}:
      {==}

def parts.len(ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {List.length(&2, Word(8n), Ob.Parts.bytes(ps, t, r)) == Nat.add(Ot.Parts.size(ps), List.length(&2, Word(8n), r)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %Equal.sym(Bs(), Ob.Parts.bytes(Con{p, rest}, t, r), Ob.Parts.bytes(rest, t, Part.bytes(p, t, r)), parts.con(p, rest, t, r)) :
        {List.length(&2, Word(8n), _) == Nat.add(Nat.add(Ob.Part.size(p), Ot.Parts.size(rest)), List.length(&2, Word(8n), r)) : Nat}
      Equal.trans(Nat,
        List.length(&2, Word(8n), Ob.Parts.bytes(rest, t, Part.bytes(p, t, r))),
        Nat.add(Ot.Parts.size(rest), List.length(&2, Word(8n), Part.bytes(p, t, r))),
        Nat.add(Nat.add(Ob.Part.size(p), Ot.Parts.size(rest)), List.length(&2, Word(8n), r)),
        parts.len(rest, t, Part.bytes(p, t, r)),
        Equal.trans(Nat,
          Nat.add(Ot.Parts.size(rest), List.length(&2, Word(8n), Part.bytes(p, t, r))),
          Nat.add(Ot.Parts.size(rest), Nat.add(Ob.Part.size(p), List.length(&2, Word(8n), r))),
          Nat.add(Nat.add(Ob.Part.size(p), Ot.Parts.size(rest)), List.length(&2, Word(8n), r)),
          Equal.cong(Nat, Nat, x => Nat.add(Ot.Parts.size(rest), x),
            List.length(&2, Word(8n), Part.bytes(p, t, r)),
            Nat.add(Ob.Part.size(p), List.length(&2, Word(8n), r)),
            part.len(p, t, r)),
          Equal.trans(Nat,
            Nat.add(Ot.Parts.size(rest), Nat.add(Ob.Part.size(p), List.length(&2, Word(8n), r))),
            Nat.add(Ob.Part.size(p), Nat.add(Ot.Parts.size(rest), List.length(&2, Word(8n), r))),
            Nat.add(Nat.add(Ob.Part.size(p), Ot.Parts.size(rest)), List.length(&2, Word(8n), r)),
            K.add.swap(Ob.Part.size(p), Ot.Parts.size(rest), List.length(&2, Word(8n), r)),
            Equal.sym(Nat,
              Nat.add(Nat.add(Ob.Part.size(p), Ot.Parts.size(rest)), List.length(&2, Word(8n), r)),
              Nat.add(Ob.Part.size(p), Nat.add(Ot.Parts.size(rest), List.length(&2, Word(8n), r))),
              K.add.assoc(Ob.Part.size(p), Ot.Parts.size(rest), List.length(&2, Word(8n), r))))))

def out.len(+o: Ob.Out, +t: Ob.Rows, +r: Bs(), h: Ot.Ok(o)) ->
  {List.length(&2, Word(8n), Out.bytes(o, t, r)) == Nat.add(Ot.size(o), List.length(&2, Word(8n), r)) : Nat}:
  Equal.trans(Nat,
    List.length(&2, Word(8n), Ob.Parts.bytes(Ot.parts(o), t, r)),
    Nat.add(Ot.Parts.size(Ot.parts(o)), List.length(&2, Word(8n), r)),
    Nat.add(Ot.size(o), List.length(&2, Word(8n), r)),
    parts.len(Ot.parts(o), t, r),
    Equal.cong(Nat, Nat, x => Nat.add(x, List.length(&2, Word(8n), r)), Ot.Parts.size(Ot.parts(o)), Ot.size(o), Ot.ok.parts(o, h)))

def out.len.nil(+o: Ob.Out, +t: Ob.Rows, h: Ot.Ok(o)) ->
  {List.length(&2, Word(8n), Out.bytes(o, t, Nil{})) == Ot.size(o) : Nat}:
  Equal.trans(Nat,
    List.length(&2, Word(8n), Out.bytes(o, t, Nil{})),
    Nat.add(Ot.size(o), 0n),
    Ot.size(o),
    out.len(o, t, Nil{}, h),
    K.add.zero(Ot.size(o)))

def seq.flat.bytes(s: Ob.Seq, +acc: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Ob.Seq.flat(s, acc), t, r) == Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Ob.Seq.flat(s, Nil{}), t, r)) : Bs()}:
  match s:
    case Ob.Seq.nil{}:
      {==}
    case Ob.Seq.snoc{+a, +p}:
      Equal.trans(Bs(),
        Ob.Parts.bytes(Con{p, Ob.Seq.flat(a, acc)}, t, r),
        Ob.Parts.bytes(Ob.Seq.flat(a, acc), t, Part.bytes(p, t, r)),
        Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Con{p, Ob.Seq.flat(a, Nil{})}, t, r)),
        parts.con(p, Ob.Seq.flat(a, acc), t, r),
        Equal.trans(Bs(),
          Ob.Parts.bytes(Ob.Seq.flat(a, acc), t, Part.bytes(p, t, r)),
          Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Part.bytes(p, t, r))),
          Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Con{p, Ob.Seq.flat(a, Nil{})}, t, r)),
          seq.flat.bytes(a, acc, t, Part.bytes(p, t, r)),
          Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(acc, t, x),
            Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Part.bytes(p, t, r)),
            Ob.Parts.bytes(Con{p, Ob.Seq.flat(a, Nil{})}, t, r),
            Equal.sym(Bs(), Ob.Parts.bytes(Con{p, Ob.Seq.flat(a, Nil{})}, t, r), Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Part.bytes(p, t, r)),
              parts.con(p, Ob.Seq.flat(a, Nil{}), t, r)))))
    case Ob.Seq.cat{+a, +b}:
      +eb = seq.flat.bytes(b, Ob.Seq.flat(a, acc), t, r)
      +ea = seq.flat.bytes(a, acc, t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r))
      +ec = seq.flat.bytes(b, Ob.Seq.flat(a, Nil{}), t, r)
      Equal.trans(Bs(),
        Ob.Parts.bytes(Ob.Seq.flat(b, Ob.Seq.flat(a, acc)), t, r),
        Ob.Parts.bytes(Ob.Seq.flat(a, acc), t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r)),
        Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Ob.Seq.flat(b, Ob.Seq.flat(a, Nil{})), t, r)),
        eb,
        Equal.trans(Bs(),
          Ob.Parts.bytes(Ob.Seq.flat(a, acc), t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r)),
          Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r))),
          Ob.Parts.bytes(acc, t, Ob.Parts.bytes(Ob.Seq.flat(b, Ob.Seq.flat(a, Nil{})), t, r)),
          ea,
          Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(acc, t, x),
            Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r)),
            Ob.Parts.bytes(Ob.Seq.flat(b, Ob.Seq.flat(a, Nil{})), t, r),
            Equal.sym(Bs(), Ob.Parts.bytes(Ob.Seq.flat(b, Ob.Seq.flat(a, Nil{})), t, r),
              Ob.Parts.bytes(Ob.Seq.flat(a, Nil{}), t, Ob.Parts.bytes(Ob.Seq.flat(b, Nil{}), t, r)), ec))))

def out.cat.bytes(a: Ob.Out, b: Ob.Out, +t: Ob.Rows, +r: Bs()) ->
  {Out.bytes(Ob.Out.cat(a, b), t, r) == Out.bytes(a, t, Out.bytes(b, t, r)) : Bs()}:
  match a b:
    case Ob.Out{+na, +wa, +psa, _, _} Ob.Out{+nb, +wb, +psb, _, _}:
      seq.flat.bytes(Ob.Wait.seq(nb, wb, psb), Ob.Seq.flat(Ob.Wait.seq(na, wa, psa), Nil{}), t, r)

# Byte packing invariant (Clean / Wait.ok)
# ----------------------------------------

def Clean(n: Nat, w: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n:
      {w == Pk.Of(Pk.B0(w), Pk.Z(), Pk.Z(), Pk.Z()) : U32}
    case 2n:
      {w == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.Z(), Pk.Z()) : U32}
    case 3n:
      {w == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.Z()) : U32}
    case _:
      Empty

def Wait.ok(o: Ob.Out) -> Data:
  match o:
    case Ob.Out{n, w, _, _, _}:
      Clean(n, w)

def low1.of(+b: U32) -> {U32.and(b, 255) == Pk.Of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z()) : U32}:
  %Pk.cut(b) : {U32.and(_, 255) == Pk.Of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z()) : U32}
  Pk.low1(Pk.B0(b), Pk.B1(b), Pk.B2(b), Pk.B3(b))

def b0.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Pk.B0(Pk.Of(a, b, c, d)) == a : Word(8n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def b1.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Pk.B1(Pk.Of(a, b, c, d)) == b : Word(8n)}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def b2.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {Pk.B2(Pk.Of(a, b, c, d)) == c : Word(8n)}:
  match a b c:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def pack1.eq(+w: U32, +b: U32, h: {w == Pk.Of(Pk.B0(w), Pk.Z(), Pk.Z(), Pk.Z()) : U32}) ->
  {U32.or(w, U32.shln(U32.and(b, 255), 8n)) == Pk.Of(Pk.B0(w), Pk.B0(b), Pk.Z(), Pk.Z()) : U32}:
  +a = Pk.B0(w)
  +e = Pk.B0(b)
  %Equal.sym(U32, w, Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()), h) : {U32.or(_, U32.shln(U32.and(b, 255), 8n)) == Pk.Of(a, e, Pk.Z(), Pk.Z()) : U32}
  %Equal.sym(U32, U32.and(b, 255), Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), low1.of(b)) : {U32.or(Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()), U32.shln(_, 8n)) == Pk.Of(a, e, Pk.Z(), Pk.Z()) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), 8n), Pk.Of(Pk.Z(), e, Pk.Z(), Pk.Z()), Pk.up8(e, Pk.Z(), Pk.Z(), Pk.Z())) :
    {U32.or(Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()), _) == Pk.Of(a, e, Pk.Z(), Pk.Z()) : U32}
  Equal.trans(U32,
    U32.or(Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(Pk.Z(), e, Pk.Z(), Pk.Z())),
    Pk.Of(Word.or(8n, a, Pk.Z()), Word.or(8n, Pk.Z(), e), Word.or(8n, Pk.Z(), Pk.Z()), Word.or(8n, Pk.Z(), Pk.Z())),
    Pk.Of(a, e, Pk.Z(), Pk.Z()),
    Pk.or.of(a, Pk.Z(), Pk.Z(), Pk.Z(), Pk.Z(), e, Pk.Z(), Pk.Z()),
    Pk.of.eq(Word.or(8n, a, Pk.Z()), Word.or(8n, Pk.Z(), e), Word.or(8n, Pk.Z(), Pk.Z()), Word.or(8n, Pk.Z(), Pk.Z()), a, e, Pk.Z(), Pk.Z(),
      W.or.zero(8n, a), W.zero.or(8n, e), {==}, {==}))

def pack2.eq(+w: U32, +b: U32, h: {w == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.Z(), Pk.Z()) : U32}) ->
  {U32.or(w, U32.shln(U32.and(b, 255), 16n)) == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B0(b), Pk.Z()) : U32}:
  +a = Pk.B0(w)
  +c = Pk.B1(w)
  +e = Pk.B0(b)
  %Equal.sym(U32, w, Pk.Of(a, c, Pk.Z(), Pk.Z()), h) : {U32.or(_, U32.shln(U32.and(b, 255), 16n)) == Pk.Of(a, c, e, Pk.Z()) : U32}
  %Equal.sym(U32, U32.and(b, 255), Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), low1.of(b)) : {U32.or(Pk.Of(a, c, Pk.Z(), Pk.Z()), U32.shln(_, 16n)) == Pk.Of(a, c, e, Pk.Z()) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), 16n), Pk.Of(Pk.Z(), Pk.Z(), e, Pk.Z()), Pk.up16(e, Pk.Z(), Pk.Z(), Pk.Z())) :
    {U32.or(Pk.Of(a, c, Pk.Z(), Pk.Z()), _) == Pk.Of(a, c, e, Pk.Z()) : U32}
  Equal.trans(U32,
    U32.or(Pk.Of(a, c, Pk.Z(), Pk.Z()), Pk.Of(Pk.Z(), Pk.Z(), e, Pk.Z())),
    Pk.Of(Word.or(8n, a, Pk.Z()), Word.or(8n, c, Pk.Z()), Word.or(8n, Pk.Z(), e), Word.or(8n, Pk.Z(), Pk.Z())),
    Pk.Of(a, c, e, Pk.Z()),
    Pk.or.of(a, c, Pk.Z(), Pk.Z(), Pk.Z(), Pk.Z(), e, Pk.Z()),
    Pk.of.eq(Word.or(8n, a, Pk.Z()), Word.or(8n, c, Pk.Z()), Word.or(8n, Pk.Z(), e), Word.or(8n, Pk.Z(), Pk.Z()), a, c, e, Pk.Z(),
      W.or.zero(8n, a), W.or.zero(8n, c), W.zero.or(8n, e), {==}))

def pack3.eq(+w: U32, +b: U32, h: {w == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.Z()) : U32}) ->
  {U32.or(w, U32.shln(U32.and(b, 255), 24n)) == Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b)) : U32}:
  +a = Pk.B0(w)
  +c = Pk.B1(w)
  +d = Pk.B2(w)
  +e = Pk.B0(b)
  %Equal.sym(U32, w, Pk.Of(a, c, d, Pk.Z()), h) : {U32.or(_, U32.shln(U32.and(b, 255), 24n)) == Pk.Of(a, c, d, e) : U32}
  %Equal.sym(U32, U32.and(b, 255), Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), low1.of(b)) : {U32.or(Pk.Of(a, c, d, Pk.Z()), U32.shln(_, 24n)) == Pk.Of(a, c, d, e) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), 24n), Pk.Of(Pk.Z(), Pk.Z(), Pk.Z(), e), Pk.up24(e, Pk.Z(), Pk.Z(), Pk.Z())) :
    {U32.or(Pk.Of(a, c, d, Pk.Z()), _) == Pk.Of(a, c, d, e) : U32}
  Equal.trans(U32,
    U32.or(Pk.Of(a, c, d, Pk.Z()), Pk.Of(Pk.Z(), Pk.Z(), Pk.Z(), e)),
    Pk.Of(Word.or(8n, a, Pk.Z()), Word.or(8n, c, Pk.Z()), Word.or(8n, d, Pk.Z()), Word.or(8n, Pk.Z(), e)),
    Pk.Of(a, c, d, e),
    Pk.or.of(a, c, d, Pk.Z(), Pk.Z(), Pk.Z(), Pk.Z(), e),
    Pk.of.eq(Word.or(8n, a, Pk.Z()), Word.or(8n, c, Pk.Z()), Word.or(8n, d, Pk.Z()), Word.or(8n, Pk.Z(), e), a, c, d, e,
      W.or.zero(8n, a), W.or.zero(8n, c), W.or.zero(8n, d), W.zero.or(8n, e)))

def clean1.of(+x: U32, +a: Word(8n), e: {x == Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()) : U32}) -> Clean(1n, x):
  %Equal.sym(U32, x, Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()), e) : {_ == Pk.Of(Pk.B0(_), Pk.Z(), Pk.Z(), Pk.Z()) : U32}
  Equal.sym(U32, Pk.Of(Pk.B0(Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z())), Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()),
    Equal.cong(Word(8n), U32, y => Pk.Of(y, Pk.Z(), Pk.Z(), Pk.Z()), Pk.B0(Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z())), a, b0.of(a, Pk.Z(), Pk.Z(), Pk.Z())))

def clean2.of(+x: U32, +a: Word(8n), +c: Word(8n), e: {x == Pk.Of(a, c, Pk.Z(), Pk.Z()) : U32}) -> Clean(2n, x):
  %Equal.sym(U32, x, Pk.Of(a, c, Pk.Z(), Pk.Z()), e) : {_ == Pk.Of(Pk.B0(_), Pk.B1(_), Pk.Z(), Pk.Z()) : U32}
  Equal.sym(U32, Pk.Of(Pk.B0(Pk.Of(a, c, Pk.Z(), Pk.Z())), Pk.B1(Pk.Of(a, c, Pk.Z(), Pk.Z())), Pk.Z(), Pk.Z()), Pk.Of(a, c, Pk.Z(), Pk.Z()),
    Pk.of.eq(Pk.B0(Pk.Of(a, c, Pk.Z(), Pk.Z())), Pk.B1(Pk.Of(a, c, Pk.Z(), Pk.Z())), Pk.Z(), Pk.Z(), a, c, Pk.Z(), Pk.Z(),
      b0.of(a, c, Pk.Z(), Pk.Z()), b1.of(a, c, Pk.Z(), Pk.Z()), {==}, {==}))

def clean3.of(+x: U32, +a: Word(8n), +c: Word(8n), +d: Word(8n), e: {x == Pk.Of(a, c, d, Pk.Z()) : U32}) -> Clean(3n, x):
  %Equal.sym(U32, x, Pk.Of(a, c, d, Pk.Z()), e) : {_ == Pk.Of(Pk.B0(_), Pk.B1(_), Pk.B2(_), Pk.Z()) : U32}
  Equal.sym(U32, Pk.Of(Pk.B0(Pk.Of(a, c, d, Pk.Z())), Pk.B1(Pk.Of(a, c, d, Pk.Z())), Pk.B2(Pk.Of(a, c, d, Pk.Z())), Pk.Z()), Pk.Of(a, c, d, Pk.Z()),
    Pk.of.eq(Pk.B0(Pk.Of(a, c, d, Pk.Z())), Pk.B1(Pk.Of(a, c, d, Pk.Z())), Pk.B2(Pk.Of(a, c, d, Pk.Z())), Pk.Z(), a, c, d, Pk.Z(),
      b0.of(a, c, d, Pk.Z()), b1.of(a, c, d, Pk.Z()), b2.of(a, c, d, Pk.Z()), {==}))

def out.byte.ok(+b: U32, o: Ob.Out, ok: Wait.ok(o)) -> Wait.ok(Ob.Out.byte(b, o)):
  match o:
    case Ob.Out{0n, _, _, _, _}:
      clean1.of(U32.and(b, 255), Pk.B0(b), low1.of(b))
    case Ob.Out{1n, +w, _, _, _}:
      clean2.of(U32.or(w, U32.shln(U32.and(b, 255), 8n)), Pk.B0(w), Pk.B0(b), pack1.eq(w, b, ok))
    case Ob.Out{2n, +w, _, _, _}:
      clean3.of(U32.or(w, U32.shln(U32.and(b, 255), 16n)), Pk.B0(w), Pk.B1(w), Pk.B0(b), pack2.eq(w, b, ok))
    case Ob.Out{3n, _, _, _, _}:
      Unit{}
    case Ob.Out{4n+_, _, _, _, _}:
      match ok:

def put.and255(+b: U32, +r: Bs()) -> {By.Put(U32.and(b, 255), r) == By.Put(b, r) : Bs()}:
  %Equal.sym(U32, U32.and(b, 255), Pk.Of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z()), low1.of(b)) : {By.Put(_, r) == By.Put(b, r) : Bs()}
  Equal.cong(Word(8n), Bs(), x => Con{x, r}, Sd.Byte.from_u32(Pk.Of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z())), Sd.Byte.from_u32(b),
    Equal.trans(Word(8n), Sd.Byte.from_u32(Pk.Of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z())), Pk.B0(b), Sd.Byte.from_u32(b),
      Pk.byte.of(Pk.B0(b), Pk.Z(), Pk.Z(), Pk.Z()), Pk.byte(b)))

def put2.of(+a: Word(8n), +e: Word(8n), +r: Bs()) ->
  {By.Put(Pk.Of(a, e, Pk.Z(), Pk.Z()), By.Put(U32.shrn(Pk.Of(a, e, Pk.Z(), Pk.Z()), 8n), r)) == Con{a, Con{e, r}} : Bs()}:
  +u = Pk.Of(a, e, Pk.Z(), Pk.Z())
  %Equal.sym(U32, U32.shrn(u, 8n), Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), Pk.down8(a, e, Pk.Z(), Pk.Z())) :
    {Con{Sd.Byte.from_u32(u), Con{Sd.Byte.from_u32(_), r}} == Con{a, Con{e, r}} : Bs()}
  Pk.con2.eq(Sd.Byte.from_u32(u), Sd.Byte.from_u32(Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z())), a, e, r,
    Pk.byte.of(a, e, Pk.Z(), Pk.Z()), Pk.byte.of(e, Pk.Z(), Pk.Z(), Pk.Z()))

def con3.eq(+a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +r: Bs(),
  e1: {a1 == b1 : Word(8n)}, e2: {a2 == b2 : Word(8n)}, e3: {a3 == b3 : Word(8n)}) ->
  {Con{a1, Con{a2, Con{a3, r}}} == Con{b1, Con{b2, Con{b3, r}}} : Bs()}:
  %Equal.sym(Word(8n), a1, b1, e1) : {Con{_, Con{a2, Con{a3, r}}} == Con{b1, Con{b2, Con{b3, r}}} : Bs()}
  Equal.cong(Bs(), Bs(), x => Con{b1, x}, Con{a2, Con{a3, r}}, Con{b2, Con{b3, r}}, Pk.con2.eq(a2, a3, b2, b3, r, e2, e3))

def put3.of(+a: Word(8n), +c: Word(8n), +e: Word(8n), +r: Bs()) ->
  {By.Put(Pk.Of(a, c, e, Pk.Z()), By.Put(U32.shrn(Pk.Of(a, c, e, Pk.Z()), 8n), By.Put(U32.shrn(Pk.Of(a, c, e, Pk.Z()), 16n), r))) == Con{a, Con{c, Con{e, r}}} : Bs()}:
  +u = Pk.Of(a, c, e, Pk.Z())
  %Equal.sym(U32, U32.shrn(u, 8n), Pk.Of(c, e, Pk.Z(), Pk.Z()), Pk.down8(a, c, e, Pk.Z())) :
    {Con{Sd.Byte.from_u32(u), Con{Sd.Byte.from_u32(_), Con{Sd.Byte.from_u32(U32.shrn(u, 16n)), r}}} == Con{a, Con{c, Con{e, r}}} : Bs()}
  %Equal.sym(U32, U32.shrn(u, 16n), Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z()), Pk.down16(a, c, e, Pk.Z())) :
    {Con{Sd.Byte.from_u32(u), Con{Sd.Byte.from_u32(Pk.Of(c, e, Pk.Z(), Pk.Z())), Con{Sd.Byte.from_u32(_), r}}} == Con{a, Con{c, Con{e, r}}} : Bs()}
  con3.eq(Sd.Byte.from_u32(u), Sd.Byte.from_u32(Pk.Of(c, e, Pk.Z(), Pk.Z())), Sd.Byte.from_u32(Pk.Of(e, Pk.Z(), Pk.Z(), Pk.Z())), a, c, e, r,
    Pk.byte.of(a, c, e, Pk.Z()), Pk.byte.of(c, e, Pk.Z(), Pk.Z()), Pk.byte.of(e, Pk.Z(), Pk.Z(), Pk.Z()))

def out.byte.bytes(+b: U32, o: Ob.Out, +t: Ob.Rows, +r: Bs(), ok: Wait.ok(o)) ->
  {Out.bytes(Ob.Out.byte(b, o), t, r) == Out.bytes(o, t, By.Put(b, r)) : Bs()}:
  match o:
    case Ob.Out{0n, _, +ps, _, _}:
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(ps, Nil{}), t, x), By.Put(U32.and(b, 255), r), By.Put(b, r), put.and255(b, r))
    case Ob.Out{1n, +w, +ps, _, _}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 8n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B0(b), Pk.Z(), Pk.Z()), pack1.eq(w, b, ok)) :
          {By.Put(_, By.Put(U32.shrn(_, 8n), r)) == Con{Pk.B0(w), Con{Pk.B0(b), r}} : Bs()};
        put2.of(Pk.B0(w), Pk.B0(b), r)) :
        {By.Put(u, By.Put(U32.shrn(u, 8n), r)) == Con{Pk.B0(w), Con{Pk.B0(b), r}} : Bs()}}
      +e2 = Pk.con2.eq(Pk.B0(w), Pk.B0(b), Sd.Byte.from_u32(w), Sd.Byte.from_u32(b), r, Pk.byte(w), Pk.byte(b))
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(ps, Nil{}), t, x),
        By.Put(u, By.Put(U32.shrn(u, 8n), r)), By.Put(w, By.Put(b, r)),
        Equal.trans(Bs(), By.Put(u, By.Put(U32.shrn(u, 8n), r)), Con{Pk.B0(w), Con{Pk.B0(b), r}}, By.Put(w, By.Put(b, r)), e1, e2))
    case Ob.Out{2n, +w, +ps, _, _}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 16n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B0(b), Pk.Z()), pack2.eq(w, b, ok)) :
          {By.Put(_, By.Put(U32.shrn(_, 8n), By.Put(U32.shrn(_, 16n), r))) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), r}}} : Bs()};
        put3.of(Pk.B0(w), Pk.B1(w), Pk.B0(b), r)) :
        {By.Put(u, By.Put(U32.shrn(u, 8n), By.Put(U32.shrn(u, 16n), r))) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), r}}} : Bs()}}
      +e2 = con3.eq(Pk.B0(w), Pk.B1(w), Pk.B0(b), Sd.Byte.from_u32(w), Sd.Byte.from_u32(U32.shrn(w, 8n)), Sd.Byte.from_u32(b), r,
        Pk.byte(w), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 8n)), Pk.B1(w), Pk.at8(w)), Pk.byte(b))
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(ps, Nil{}), t, x),
        By.Put(u, By.Put(U32.shrn(u, 8n), By.Put(U32.shrn(u, 16n), r))),
        By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(b, r))),
        Equal.trans(Bs(), By.Put(u, By.Put(U32.shrn(u, 8n), By.Put(U32.shrn(u, 16n), r))),
          Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), r}}}, By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(b, r))), e1, e2))
    case Ob.Out{3n, +w, +ps, _, _}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 24n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b)), pack3.eq(w, b, ok)) :
          {Ob.Four(_, r) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), r}}}} : Bs()};
        Pk.four.of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b), r)) :
        {Ob.Four(u, r) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), r}}}} : Bs()}}
      +e2 = Pk.bytes.eq(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b),
        Sd.Byte.from_u32(w), Sd.Byte.from_u32(U32.shrn(w, 8n)), Sd.Byte.from_u32(U32.shrn(w, 16n)), Sd.Byte.from_u32(b), r,
        Pk.byte(w), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 8n)), Pk.B1(w), Pk.at8(w)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 16n)), Pk.B2(w), Pk.at16(w)), Pk.byte(b))
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(ps, Nil{}), t, x),
        Ob.Four(u, r), By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(b, r)))),
        Equal.trans(Bs(), Ob.Four(u, r), Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), r}}}},
          By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(b, r)))), e1, e2))
    case Ob.Out{4n+_, _, _, _, _}:
      match ok:

# Pure byte writers (Data-backed Step & Pure.at)
# ----------------------------------------------

def No.tabs() -> Ob.Tables:
  Ob.Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

def Out.empty() -> Ob.Out:
  Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, No.tabs()}

def No.rows() -> Ob.Rows:
  Ob.Rows{Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}}

def Pure.bytes(f: Ob.Out -> Ob.Out, r: Bs()) -> Bs():
  Out.bytes(f(Out.empty()), No.rows(), r)

def Tail(o: Ob.Out) -> List<&2, Ob.Part>:
  match o:
    case Ob.Out{_, _, ps, _, _}:
      Ob.Seq.flat(ps, Nil{})

def Wait.bytes(m: Nat, +w: U32, r: Bs()) -> Bs():
  match m:
    case 0n:
      r
    case 1n:
      By.Put(w, r)
    case 2n:
      By.Put(w, By.Put(U32.shrn(w, 8n), r))
    case 3n+_:
      By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), r)))

def Head.bytes(o: Ob.Out, r: Bs()) -> Bs():
  match o:
    case Ob.Out{m, w, _, _, _}:
      Wait.bytes(m, w, r)

def out.bytes.split(o: Ob.Out, +t: Ob.Rows, +r: Bs()) ->
  {Out.bytes(o, t, r) == Ob.Parts.bytes(Tail(o), t, Head.bytes(o, r)) : Bs()}:
  match o:
    case Ob.Out{0n, _, _, _, _}:
      {==}
    case Ob.Out{1n, _, _, _, _}:
      {==}
    case Ob.Out{2n, _, _, _, _}:
      {==}
    case Ob.Out{3n+_, _, _, _, _}:
      {==}

def head.bytes.app(o: Ob.Out, +r: Bs()) ->
  {Head.bytes(o, r) == K.app(Word(8n), Head.bytes(o, Nil{}), r) : Bs()}:
  match o:
    case Ob.Out{0n, _, _, _, _}:
      {==}
    case Ob.Out{1n, _, _, _, _}:
      {==}
    case Ob.Out{2n, _, _, _, _}:
      {==}
    case Ob.Out{3n+_, _, _, _, _}:
      {==}

def parts.bytes.app(qs: List<&2, Ob.Part>, +t: Ob.Rows, +s: Bs(), +r: Bs()) ->
  {Ob.Parts.bytes(qs, t, K.app(Word(8n), s, r)) == K.app(Word(8n), Ob.Parts.bytes(qs, t, s), r) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      parts.bytes.app(rest, t, By.Put(b, s), r)
    case Con{Ob.Part.four{+w}, +rest}:
      parts.bytes.app(rest, t, Ob.Four(w, s), r)
    case Con{Ob.Part.fn{+h, +p, +u}, +rest}:
      parts.bytes.app(rest, t, Ob.Four(Ob.Rows.fn(h, p, u, t), s), r)
    case Con{Ob.Part.kind{+p}, +rest}:
      parts.bytes.app(rest, t, Ob.Four(Ob.Rows.kind(p, t), s), r)
    case Con{Ob.Part.ctor{+p, +flags, +lo}, +rest}:
      parts.bytes.app(rest, t, Ob.Four(lo, Ob.Four(Em.Hi(Ob.Rows.kind(p, t), flags), s)), r)

def out.bytes.app(+o: Ob.Out, +t: Ob.Rows, +r: Bs()) -> {Out.bytes(o, t, r) == K.app(Word(8n), Out.bytes(o, t, Nil{}), r) : Bs()}:
  Equal.trans(Bs(), Out.bytes(o, t, r), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, r)), K.app(Word(8n), Out.bytes(o, t, Nil{}), r),
    out.bytes.split(o, t, r),
    Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, r)), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Head.bytes(o, Nil{}), r)), K.app(Word(8n), Out.bytes(o, t, Nil{}), r),
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, x), Head.bytes(o, r), K.app(Word(8n), Head.bytes(o, Nil{}), r), head.bytes.app(o, r)),
      Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Head.bytes(o, Nil{}), r)), K.app(Word(8n), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, Nil{})), r), K.app(Word(8n), Out.bytes(o, t, Nil{}), r),
        parts.bytes.app(Tail(o), t, Head.bytes(o, Nil{}), r),
        Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, Nil{})), Out.bytes(o, t, Nil{}),
          Equal.sym(Bs(), Out.bytes(o, t, Nil{}), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, Nil{})), out.bytes.split(o, t, Nil{}))))))

def parts.app.l(qs: List<&2, Ob.Part>, +ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(K.app(Ob.Part, qs, ps), t, r) == Ob.Parts.bytes(ps, t, Ob.Parts.bytes(qs, t, r)) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Bs(),
        Ob.Parts.bytes(Con{p, K.app(Ob.Part, rest, ps)}, t, r),
        Ob.Parts.bytes(K.app(Ob.Part, rest, ps), t, Part.bytes(p, t, r)),
        Ob.Parts.bytes(ps, t, Ob.Parts.bytes(Con{p, rest}, t, r)),
        parts.con(p, K.app(Ob.Part, rest, ps), t, r),
        Equal.trans(Bs(),
          Ob.Parts.bytes(K.app(Ob.Part, rest, ps), t, Part.bytes(p, t, r)),
          Ob.Parts.bytes(ps, t, Ob.Parts.bytes(rest, t, Part.bytes(p, t, r))),
          Ob.Parts.bytes(ps, t, Ob.Parts.bytes(Con{p, rest}, t, r)),
          parts.app.l(rest, ps, t, Part.bytes(p, t, r)),
          Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, t, x),
            Ob.Parts.bytes(rest, t, Part.bytes(p, t, r)), Ob.Parts.bytes(Con{p, rest}, t, r),
            Equal.sym(Bs(), Ob.Parts.bytes(Con{p, rest}, t, r), Ob.Parts.bytes(rest, t, Part.bytes(p, t, r)), parts.con(p, rest, t, r)))))

def Only.raw(qs: List<&2, Ob.Part>) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{Ob.Part.byte{_}, rest}:
      Only.raw(rest)
    case Con{Ob.Part.four{_}, rest}:
      Only.raw(rest)
    case Con{_, _}:
      False{}

def raw.app(qs: List<&2, Ob.Part>, +ps: List<&2, Ob.Part>, hq: {Only.raw(qs) == True{} : Bool}, hp: {Only.raw(ps) == True{} : Bool}) ->
  {Only.raw(K.app(Ob.Part, qs, ps)) == True{} : Bool}:
  match qs:
    case Nil{}:
      hp
    case Con{Ob.Part.byte{_}, +rest}:
      raw.app(rest, ps, hq, hp)
    case Con{Ob.Part.four{_}, +rest}:
      raw.app(rest, ps, hq, hp)
    case Con{Ob.Part.fn{_, _, _}, _}:
      K.ff({False{} == True{} : Bool}, hq)
    case Con{Ob.Part.kind{_}, _}:
      K.ff({False{} == True{} : Bool}, hq)
    case Con{Ob.Part.ctor{_, _, _}, _}:
      K.ff({False{} == True{} : Bool}, hq)

def raw.rows(qs: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs(), h: {Only.raw(qs) == True{} : Bool}) ->
  {Ob.Parts.bytes(qs, t, r) == Ob.Parts.bytes(qs, No.rows(), r) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      raw.rows(rest, t, By.Put(b, r), h)
    case Con{Ob.Part.four{+w}, +rest}:
      raw.rows(rest, t, Ob.Four(w, r), h)
    case Con{Ob.Part.fn{+s, +p, +u}, +rest}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.fn{s, p, u}, rest}, t, r) == Ob.Parts.bytes(Con{Ob.Part.fn{s, p, u}, rest}, No.rows(), r) : Bs()}, h)
    case Con{Ob.Part.kind{+p}, +rest}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.kind{p}, rest}, t, r) == Ob.Parts.bytes(Con{Ob.Part.kind{p}, rest}, No.rows(), r) : Bs()}, h)
    case Con{Ob.Part.ctor{+p, +fl, +lo}, +rest}:
      K.ff({Ob.Parts.bytes(Con{Ob.Part.ctor{p, fl, lo}, rest}, t, r) == Ob.Parts.bytes(Con{Ob.Part.ctor{p, fl, lo}, rest}, No.rows(), r) : Bs()}, h)

def Step.raw(+o: Ob.Out, +o2: Ob.Out, +bs: Bs(), +qs: List<&2, Ob.Part>) -> Data:
  K.P2({Ot.tabs(o2) == Ot.tabs(o) : Ob.Tables},
    K.P2(Wait.ok(o2),
      K.P2({Only.raw(qs) == True{} : Bool},
        K.P2({Tail(o2) == K.app(Ob.Part, qs, Tail(o)) : List<&2, Ob.Part>},
          {Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, Nil{})) == K.app(Word(8n), Head.bytes(o, Nil{}), bs) : Bs()}))))

def Step(+o: Ob.Out, +o2: Ob.Out, +bs: Bs()) -> Data:
  Sigma<&2, &2, List<&2, Ob.Part>, qs => Step.raw(o, o2, bs, qs)>

def step.tabs(+o: Ob.Out, +o2: Ob.Out, +bs: Bs(), s: Step(o, o2, bs)) -> {Ot.tabs(o2) == Ot.tabs(o) : Ob.Tables}:
  (_, (et, _)) = s
  et

def step.wait_ok(+o: Ob.Out, +o2: Ob.Out, +bs: Bs(), s: Step(o, o2, bs)) -> Wait.ok(o2):
  (_, (_, (ok, _))) = s
  ok

def step.raw.bytes(+o: Ob.Out, +o2: Ob.Out, +bs: Bs(), +qs: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs(), sr: Step.raw(o, o2, bs, qs)) ->
  {Out.bytes(o2, t, r) == Out.bytes(o, t, K.app(Word(8n), bs, r)) : Bs()}:
  (_, r1) = sr
  (_, r2) = r1
  (hraw, r3) = r2
  (etail, eb) = r3
  +s1 = out.bytes.split(o2, t, r)
  +s2 = Equal.cong(List<&2, Ob.Part>, Bs(), x => Ob.Parts.bytes(x, t, Head.bytes(o2, r)), Tail(o2), K.app(Ob.Part, qs, Tail(o)), etail)
  +s3 = parts.app.l(qs, Tail(o), t, Head.bytes(o2, r))
  +s4 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, x),
    Ob.Parts.bytes(qs, t, Head.bytes(o2, r)),
    Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, r)),
    raw.rows(qs, t, Head.bytes(o2, r), hraw))
  +s5 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, No.rows(), x)),
    Head.bytes(o2, r), K.app(Word(8n), Head.bytes(o2, Nil{}), r), head.bytes.app(o2, r))
  +s6 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, x),
    Ob.Parts.bytes(qs, No.rows(), K.app(Word(8n), Head.bytes(o2, Nil{}), r)),
    K.app(Word(8n), Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, Nil{})), r),
    parts.bytes.app(qs, No.rows(), Head.bytes(o2, Nil{}), r))
  +s7 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), x, r)),
    Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, Nil{})), K.app(Word(8n), Head.bytes(o, Nil{}), bs), eb)
  +s8 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, x),
    K.app(Word(8n), K.app(Word(8n), Head.bytes(o, Nil{}), bs), r),
    K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs, r)),
    K.app.assoc(Word(8n), Head.bytes(o, Nil{}), bs, r))
  +s9 = Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Tail(o), t, x),
    K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs, r)),
    Head.bytes(o, K.app(Word(8n), bs, r)),
    Equal.sym(Bs(), Head.bytes(o, K.app(Word(8n), bs, r)), K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs, r)), head.bytes.app(o, K.app(Word(8n), bs, r))))
  +s10 = Equal.sym(Bs(), Out.bytes(o, t, K.app(Word(8n), bs, r)), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, K.app(Word(8n), bs, r))), out.bytes.split(o, t, K.app(Word(8n), bs, r)))
  Equal.trans(Bs(), Out.bytes(o2, t, r), Ob.Parts.bytes(Tail(o2), t, Head.bytes(o2, r)), Out.bytes(o, t, K.app(Word(8n), bs, r)), s1,
    Equal.trans(Bs(), Ob.Parts.bytes(Tail(o2), t, Head.bytes(o2, r)), Ob.Parts.bytes(K.app(Ob.Part, qs, Tail(o)), t, Head.bytes(o2, r)), Out.bytes(o, t, K.app(Word(8n), bs, r)), s2,
      Equal.trans(Bs(), Ob.Parts.bytes(K.app(Ob.Part, qs, Tail(o)), t, Head.bytes(o2, r)), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, t, Head.bytes(o2, r))), Out.bytes(o, t, K.app(Word(8n), bs, r)), s3,
        Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, t, Head.bytes(o2, r))), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, r))), Out.bytes(o, t, K.app(Word(8n), bs, r)), s4,
          Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, r))), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, No.rows(), K.app(Word(8n), Head.bytes(o2, Nil{}), r))), Out.bytes(o, t, K.app(Word(8n), bs, r)), s5,
            Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, Ob.Parts.bytes(qs, No.rows(), K.app(Word(8n), Head.bytes(o2, Nil{}), r))), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, Nil{})), r)), Out.bytes(o, t, K.app(Word(8n), bs, r)), s6,
              Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Ob.Parts.bytes(qs, No.rows(), Head.bytes(o2, Nil{})), r)), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), K.app(Word(8n), Head.bytes(o, Nil{}), bs), r)), Out.bytes(o, t, K.app(Word(8n), bs, r)), s7,
                Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), K.app(Word(8n), Head.bytes(o, Nil{}), bs), r)), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs, r))), Out.bytes(o, t, K.app(Word(8n), bs, r)), s8,
                  Equal.trans(Bs(), Ob.Parts.bytes(Tail(o), t, K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs, r))), Ob.Parts.bytes(Tail(o), t, Head.bytes(o, K.app(Word(8n), bs, r))), Out.bytes(o, t, K.app(Word(8n), bs, r)), s9, s10)))))))))

def step.bytes(+o: Ob.Out, +o2: Ob.Out, +bs: Bs(), +t: Ob.Rows, +r: Bs(), s: Step(o, o2, bs)) ->
  {Out.bytes(o2, t, r) == Out.bytes(o, t, K.app(Word(8n), bs, r)) : Bs()}:
  (+qs, sr) = s
  step.raw.bytes(o, o2, bs, qs, t, r, sr)

def step.id(+o: Ob.Out, +ok: Wait.ok(o)) -> Step(o, o, Nil{}):
  (Nil{}, ({==}, (ok, ({==}, ({==}, Equal.sym(Bs(), K.app(Word(8n), Head.bytes(o, Nil{}), Nil{}), Head.bytes(o, Nil{}), K.app.nil(Word(8n), Head.bytes(o, Nil{}))))))))

def step.byte(+b: U32, o: Ob.Out, +ok: Wait.ok(o)) -> Step(o, Ob.Out.byte(b, o), [Sd.Byte.from_u32(b)]):
  match o:
    case Ob.Out{0n, +w0, +ps, +z, +t}:
      (Nil{}, ({==}, (out.byte.ok(b, Ob.Out{0n, w0, ps, z, t}, ok), ({==}, ({==}, put.and255(b, Nil{}))))))
    case Ob.Out{1n, +w, +ps, +z, +t}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 8n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B0(b), Pk.Z(), Pk.Z()), pack1.eq(w, b, ok)) :
          {By.Put(_, By.Put(U32.shrn(_, 8n), Nil{})) == Con{Pk.B0(w), Con{Pk.B0(b), Nil{}}} : Bs()};
        put2.of(Pk.B0(w), Pk.B0(b), Nil{})) :
        {By.Put(u, By.Put(U32.shrn(u, 8n), Nil{})) == Con{Pk.B0(w), Con{Pk.B0(b), Nil{}}} : Bs()}}
      +e2 = Pk.con2.eq(Pk.B0(w), Pk.B0(b), Sd.Byte.from_u32(w), Sd.Byte.from_u32(b), Nil{}, Pk.byte(w), Pk.byte(b))
      (Nil{}, ({==}, (out.byte.ok(b, Ob.Out{1n, w, ps, z, t}, ok), ({==}, ({==},
        Equal.trans(Bs(), By.Put(u, By.Put(U32.shrn(u, 8n), Nil{})), Con{Pk.B0(w), Con{Pk.B0(b), Nil{}}}, By.Put(w, By.Put(b, Nil{})), e1, e2))))))
    case Ob.Out{2n, +w, +ps, +z, +t}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 16n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B0(b), Pk.Z()), pack2.eq(w, b, ok)) :
          {By.Put(_, By.Put(U32.shrn(_, 8n), By.Put(U32.shrn(_, 16n), Nil{}))) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), Nil{}}}} : Bs()};
        put3.of(Pk.B0(w), Pk.B1(w), Pk.B0(b), Nil{})) :
        {By.Put(u, By.Put(U32.shrn(u, 8n), By.Put(U32.shrn(u, 16n), Nil{}))) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), Nil{}}}} : Bs()}}
      +e2 = con3.eq(Pk.B0(w), Pk.B1(w), Pk.B0(b), Sd.Byte.from_u32(w), Sd.Byte.from_u32(U32.shrn(w, 8n)), Sd.Byte.from_u32(b), Nil{},
        Pk.byte(w), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 8n)), Pk.B1(w), Pk.at8(w)), Pk.byte(b))
      (Nil{}, ({==}, (out.byte.ok(b, Ob.Out{2n, w, ps, z, t}, ok), ({==}, ({==},
        Equal.trans(Bs(), By.Put(u, By.Put(U32.shrn(u, 8n), By.Put(U32.shrn(u, 16n), Nil{}))),
          Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B0(b), Nil{}}}}, By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(b, Nil{}))), e1, e2))))))
    case Ob.Out{3n, +w, +ps, _, +t}:
      +u = U32.or(w, U32.shln(U32.and(b, 255), 24n))
      +e1 = {(%Equal.sym(U32, u, Pk.Of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b)), pack3.eq(w, b, ok)) :
          {Ob.Four(_, Nil{}) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), Nil{}}}}} : Bs()};
        Pk.four.of(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b), Nil{})) :
        {Ob.Four(u, Nil{}) == Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), Nil{}}}}} : Bs()}}
      +e2 = Pk.bytes.eq(Pk.B0(w), Pk.B1(w), Pk.B2(w), Pk.B0(b),
        Sd.Byte.from_u32(w), Sd.Byte.from_u32(U32.shrn(w, 8n)), Sd.Byte.from_u32(U32.shrn(w, 16n)), Sd.Byte.from_u32(b), Nil{},
        Pk.byte(w), Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 8n)), Pk.B1(w), Pk.at8(w)),
        Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(w, 16n)), Pk.B2(w), Pk.at16(w)), Pk.byte(b))
      ([Ob.Part.four{u}], ({==}, (Unit{}, ({==}, ({==},
        Equal.trans(Bs(), Ob.Four(u, Nil{}), Con{Pk.B0(w), Con{Pk.B1(w), Con{Pk.B2(w), Con{Pk.B0(b), Nil{}}}}},
          By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(b, Nil{})))), e1, e2))))))
    case Ob.Out{4n+_, _, _, _, _}:
      match ok:

def step.raw.then(+o: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, +bs1: Bs(), +bs2: Bs(), +qs1: List<&2, Ob.Part>, +qs2: List<&2, Ob.Part>,
  sr1: Step.raw(o, o1, bs1, qs1), sr2: Step.raw(o1, o2, bs2, qs2)) ->
  Step.raw(o, o2, K.app(Word(8n), bs1, bs2), K.app(Ob.Part, qs2, qs1)):
  (et1, a1) = sr1
  (_, a2) = a1
  (hr1, a3) = a2
  (etl1, eb1) = a3
  (et2, b1) = sr2
  (ok2, b2) = b1
  (hr2, b3) = b2
  (etl2, eb2) = b3
  (Equal.trans(Ob.Tables, Ot.tabs(o2), Ot.tabs(o1), Ot.tabs(o), et2, et1),
    (ok2,
      (raw.app(qs2, qs1, hr2, hr1),
        (Equal.trans(List<&2, Ob.Part>, Tail(o2), K.app(Ob.Part, qs2, Tail(o1)), K.app(Ob.Part, K.app(Ob.Part, qs2, qs1), Tail(o)), etl2,
           Equal.trans(List<&2, Ob.Part>, K.app(Ob.Part, qs2, Tail(o1)), K.app(Ob.Part, qs2, K.app(Ob.Part, qs1, Tail(o))), K.app(Ob.Part, K.app(Ob.Part, qs2, qs1), Tail(o)),
             Equal.cong(List<&2, Ob.Part>, List<&2, Ob.Part>, x => K.app(Ob.Part, qs2, x), Tail(o1), K.app(Ob.Part, qs1, Tail(o)), etl1),
             Equal.sym(List<&2, Ob.Part>, K.app(Ob.Part, K.app(Ob.Part, qs2, qs1), Tail(o)), K.app(Ob.Part, qs2, K.app(Ob.Part, qs1, Tail(o))), K.app.assoc(Ob.Part, qs2, qs1, Tail(o))))),
         Equal.trans(Bs(), Ob.Parts.bytes(K.app(Ob.Part, qs2, qs1), No.rows(), Head.bytes(o2, Nil{})),
           Ob.Parts.bytes(qs1, No.rows(), Ob.Parts.bytes(qs2, No.rows(), Head.bytes(o2, Nil{}))),
           K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs1, bs2)),
           parts.app.l(qs2, qs1, No.rows(), Head.bytes(o2, Nil{})),
           Equal.trans(Bs(), Ob.Parts.bytes(qs1, No.rows(), Ob.Parts.bytes(qs2, No.rows(), Head.bytes(o2, Nil{}))),
             Ob.Parts.bytes(qs1, No.rows(), K.app(Word(8n), Head.bytes(o1, Nil{}), bs2)),
             K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs1, bs2)),
             Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(qs1, No.rows(), x), Ob.Parts.bytes(qs2, No.rows(), Head.bytes(o2, Nil{})), K.app(Word(8n), Head.bytes(o1, Nil{}), bs2), eb2),
             Equal.trans(Bs(), Ob.Parts.bytes(qs1, No.rows(), K.app(Word(8n), Head.bytes(o1, Nil{}), bs2)),
               K.app(Word(8n), Ob.Parts.bytes(qs1, No.rows(), Head.bytes(o1, Nil{})), bs2),
               K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs1, bs2)),
               parts.bytes.app(qs1, No.rows(), Head.bytes(o1, Nil{}), bs2),
               Equal.trans(Bs(), K.app(Word(8n), Ob.Parts.bytes(qs1, No.rows(), Head.bytes(o1, Nil{})), bs2),
                 K.app(Word(8n), K.app(Word(8n), Head.bytes(o, Nil{}), bs1), bs2),
                 K.app(Word(8n), Head.bytes(o, Nil{}), K.app(Word(8n), bs1, bs2)),
                 Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, bs2), Ob.Parts.bytes(qs1, No.rows(), Head.bytes(o1, Nil{})), K.app(Word(8n), Head.bytes(o, Nil{}), bs1), eb1),
                 K.app.assoc(Word(8n), Head.bytes(o, Nil{}), bs1, bs2)))))))))

def step.then(+o: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, +bs1: Bs(), +bs2: Bs(), s1: Step(o, o1, bs1), s2: Step(o1, o2, bs2)) ->
  Step(o, o2, K.app(Word(8n), bs1, bs2)):
  (+qs1, sr1) = s1
  (+qs2, sr2) = s2
  (K.app(Ob.Part, qs2, qs1), step.raw.then(o, o1, o2, bs1, bs2, qs1, qs2, sr1, sr2))

def Pure.at(+o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out) -> Data:
  Sigma<&2, &2, Bs(), bs => K.P2(Step(o, o2, bs), Step(Out.empty(), e2, bs))>

def pure_at.tabs(+o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out, p: Pure.at(o, o2, e2)) -> {Ot.tabs(o2) == Ot.tabs(o) : Ob.Tables}:
  (+bs, (+so, _)) = p
  step.tabs(o, o2, bs, so)

def pure_at.wait_ok(+o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out, p: Pure.at(o, o2, e2)) -> Wait.ok(o2):
  (+bs, (+so, _)) = p
  step.wait_ok(o, o2, bs, so)

def pure_at.bytes(+o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out, +t: Ob.Rows, +r: Bs(), p: Pure.at(o, o2, e2)) ->
  {Out.bytes(o2, t, r) == Out.bytes(o, t, Out.bytes(e2, No.rows(), r)) : Bs()}:
  (+bs, (+so, +se)) = p
  Equal.trans(Bs(), Out.bytes(o2, t, r), Out.bytes(o, t, K.app(Word(8n), bs, r)), Out.bytes(o, t, Out.bytes(e2, No.rows(), r)),
    step.bytes(o, o2, bs, t, r, so),
    Equal.cong(Bs(), Bs(), x => Out.bytes(o, t, x), K.app(Word(8n), bs, r), Out.bytes(e2, No.rows(), r),
      Equal.sym(Bs(), Out.bytes(e2, No.rows(), r), K.app(Word(8n), bs, r), step.bytes(Out.empty(), e2, bs, No.rows(), r, se))))

def Pure(f: Ob.Out -> Ob.Out) -> Type:
  Sigma<&2, &1, Bs(), bs => @+o: Ob.Out -> @+ok: Wait.ok(o) -> Step(o, f(o), bs)>

def pure.bs(-f: Ob.Out -> Ob.Out, pf: Pure(f)) -> Bs():
  (bs, _) = pf
  bs

def pure.at(-f: Ob.Out -> Ob.Out, pf1: Pure(f), pf2: Pure(f), +o: Ob.Out, +ok: Wait.ok(o), eq: {pure.bs(f, pf1) == pure.bs(f, pf2) : Bs()}) ->
  Pure.at(o, f(o), f(Out.empty())):
  (+bs1, hf1) = pf1
  (+bs2, hf2) = pf2
  +s1 = hf1(o, ok)
  +s2 = hf2(Out.empty(), Unit{})
  (bs2, ((%eq : Step(o, f(o), _); s1), s2))

def pure.id() -> Pure(o => o):
  (Nil{}, +o => +ok => step.id(o, ok))

def pure.byte(+b: U32) -> Pure(o => Ob.Out.byte(b, o)):
  ([Sd.Byte.from_u32(b)], +o => +ok => step.byte(b, o, ok))

def pure.bytes.byte(+b: U32, +r: Bs()) -> {Pure.bytes(o => Ob.Out.byte(b, o), r) == By.Put(b, r) : Bs()}:
  put.and255(b, r)

def t2.fst(-A: Type, -B: Type, x: Ot.T2(A, B)) -> A:
  (a, _) = x
  a

def t2.snd(-A: Type, -B: Type, x: Ot.T2(A, B)) -> B:
  (_, b) = x
  b

def pure.then(f: Ob.Out -> Ob.Out, g: Ob.Out -> Ob.Out, pf: Pure(f), pg: Pure(g)) -> Pure(o => g(f(o))):
  (+bs1, hf) = pf
  (+bs2, hg) = pg
  (K.app(Word(8n), bs1, bs2), +o => +ok =>
    +o1 = f(o)
    +o2 = g(o1)
    +s1 = hf(o, ok)
    +s2 = hg(o1, step.wait_ok(o, o1, bs1, s1))
    step.then(o, o1, o2, bs1, bs2, s1, s2))

def pure.if(c: Bool, -a: Ob.Out -> Ob.Out, -b: Ob.Out -> Ob.Out, pa: Pure(a), pb: Pure(b)) -> Pure(o => Ob.If.out(c, a, b, o)):
  match c:
    case True{}:
      pa
    case False{}:
      pb

def pure.u32(+x: U32) -> Pure(o => Ob.Out.u32(x, o)):
  pure.then(o => Ob.Out.byte(x, o), o => Ob.Out.byte(U32.shrn(x, 24n), Ob.Out.byte(U32.shrn(x, 16n), Ob.Out.byte(U32.shrn(x, 8n), o))),
    pure.byte(x),
    pure.then(o => Ob.Out.byte(U32.shrn(x, 8n), o), o => Ob.Out.byte(U32.shrn(x, 24n), Ob.Out.byte(U32.shrn(x, 16n), o)),
      pure.byte(U32.shrn(x, 8n)),
      pure.then(o => Ob.Out.byte(U32.shrn(x, 16n), o), o => Ob.Out.byte(U32.shrn(x, 24n), o),
        pure.byte(U32.shrn(x, 16n)), pure.byte(U32.shrn(x, 24n)))))

def pure.bytes.of(f: Ob.Out -> Ob.Out, pf: Pure(f), +r: Bs()) -> {Pure.bytes(f, r) == K.app(Word(8n), pure.bs(f, pf), r) : Bs()}:
  (+bs, hf) = pf
  step.bytes(Out.empty(), f(Out.empty()), bs, No.rows(), r, hf(Out.empty(), Unit{}))

def pure.bytes.u32(+x: U32, +r: Bs()) -> {Pure.bytes(o => Ob.Out.u32(x, o), r) == Ob.Four(x, r) : Bs()}:
  pure.bytes.of(o => Ob.Out.u32(x, o), pure.u32(x), r)

def pure.u64(+lo: U32, +hi: U32) -> Pure(o => Ob.Out.u64(lo, hi, o)):
  pure.then(o => Ob.Out.u32(lo, o), o => Ob.Out.u32(hi, o), pure.u32(lo), pure.u32(hi))

def pure.bytes(bs: List<&2, U32>) -> Pure(o => Ob.Out.bytes(bs, o)):
  match bs:
    case Nil{}:
      pure.id()
    case Con{+b, +rest}:
      pure.then(o => Ob.Out.byte(b, o), o => Ob.Out.bytes(rest, o), pure.byte(b), pure.bytes(rest))

def pure.bs.then(-f: Ob.Out -> Ob.Out, -g: Ob.Out -> Ob.Out, pf: Pure(f), pg: Pure(g)) ->
  {pure.bs(o => g(f(o)), pure.then(f, g, pf, pg)) == K.app(Word(8n), pure.bs(f, pf), pure.bs(g, pg)) : Bs()}:
  (+bs1, _) = pf
  (+bs2, _) = pg
  {==}

def pure.bytes.bs(bs: List<&2, U32>) -> {pure.bs(o => Ob.Out.bytes(bs, o), pure.bytes(bs)) == By.Puts(bs, Nil{}) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Bs(),
        pure.bs(o => Ob.Out.bytes(Con{b, rest}, o), pure.then(o => Ob.Out.byte(b, o), o => Ob.Out.bytes(rest, o), pure.byte(b), pure.bytes(rest))),
        K.app(Word(8n), [Sd.Byte.from_u32(b)], pure.bs(o => Ob.Out.bytes(rest, o), pure.bytes(rest))),
        Con{Sd.Byte.from_u32(b), By.Puts(rest, Nil{})},
        pure.bs.then(o => Ob.Out.byte(b, o), o => Ob.Out.bytes(rest, o), pure.byte(b), pure.bytes(rest)),
        Equal.cong(Bs(), Bs(), x => Con{Sd.Byte.from_u32(b), x}, pure.bs(o => Ob.Out.bytes(rest, o), pure.bytes(rest)), By.Puts(rest, Nil{}), pure.bytes.bs(rest)))

def puts.app(bs: List<&2, U32>, +r: Bs()) -> {K.app(Word(8n), By.Puts(bs, Nil{}), r) == By.Puts(bs, r) : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Bs(), Bs(), x => Con{Sd.Byte.from_u32(b), x}, K.app(Word(8n), By.Puts(rest, Nil{}), r), By.Puts(rest, r), puts.app(rest, r))

def pure.bytes.puts(+bs: List<&2, U32>, +r: Bs()) -> {Pure.bytes(o => Ob.Out.bytes(bs, o), r) == By.Puts(bs, r) : Bs()}:
  Equal.trans(Bs(),
    Pure.bytes(o => Ob.Out.bytes(bs, o), r),
    K.app(Word(8n), pure.bs(o => Ob.Out.bytes(bs, o), pure.bytes(bs)), r),
    By.Puts(bs, r),
    pure.bytes.of(o => Ob.Out.bytes(bs, o), pure.bytes(bs), r),
    Equal.trans(Bs(),
      K.app(Word(8n), pure.bs(o => Ob.Out.bytes(bs, o), pure.bytes(bs)), r),
      K.app(Word(8n), By.Puts(bs, Nil{}), r),
      By.Puts(bs, r),
      Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), pure.bs(o => Ob.Out.bytes(bs, o), pure.bytes(bs)), By.Puts(bs, Nil{}), pure.bytes.bs(bs)),
      puts.app(bs, r)))

# Pure proofs for Object/impl.bend x86-64 emitters
# ------------------------------------------------

def pure.rex_opt(+r: U32, +x: U32, +b: U32) -> Pure(o => Ob.Rex.opt(r, x, b, o)):
  +v = Ob.Rex(0, r, x, b)
  pure.if(U32.is_eq(v, 64), o1 => o1, o1 => Ob.Out.byte(v, o1), pure.id(), pure.byte(v))

def pure.rr64(+op: U32, +dst: U32, +src: U32) -> Pure(o => Ob.X.rr64(op, dst, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)), o),
    o => Ob.Out.byte(Ob.ModRM(3, src, dst), Ob.Out.byte(op, o)),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(dst))),
    pure.then(o => Ob.Out.byte(op, o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), o), pure.byte(op), pure.byte(Ob.ModRM(3, src, dst))))

def pure.rr32(+op: U32, +dst: U32, +src: U32) -> Pure(o => Ob.X.rr32(op, dst, src, o)):
  pure.then(o => Ob.Rex.opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst), o),
    o => Ob.Out.byte(Ob.ModRM(3, src, dst), Ob.Out.byte(op, o)),
    pure.rex_opt(Ob.Reg.hi(src), 0, Ob.Reg.hi(dst)),
    pure.then(o => Ob.Out.byte(op, o), o => Ob.Out.byte(Ob.ModRM(3, src, dst), o), pure.byte(op), pure.byte(Ob.ModRM(3, src, dst))))

def pure.mov64(+dst: U32, +src: U32) -> Pure(o => Ob.X.mov64(dst, src, o)):
  pure.if(U32.is_eq(dst, src), o1 => o1, o1 => Ob.X.rr64(137, dst, src, o1), pure.id(), pure.rr64(137, dst, src))

def pure.mov32(+dst: U32, +src: U32) -> Pure(o => Ob.X.mov32(dst, src, o)):
  pure.rr32(137, dst, src)

def pure.movsxd(+dst: U32, +src: U32) -> Pure(o => Ob.X.movsxd(dst, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(99, o)),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
    pure.then(o => Ob.Out.byte(99, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), pure.byte(99), pure.byte(Ob.ModRM(3, dst, src))))

def pure.imul64(+dst: U32, +src: U32) -> Pure(o => Ob.X.imul64(dst, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, Ob.Out.byte(15, o))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
    pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, o)),
      pure.byte(15), pure.then(o => Ob.Out.byte(175, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), pure.byte(175), pure.byte(Ob.ModRM(3, dst, src)))))

def pure.imul32(+dst: U32, +src: U32) -> Pure(o => Ob.X.imul32(dst, src, o)):
  pure.then(o => Ob.Rex.opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src), o),
    o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, Ob.Out.byte(15, o))),
    pure.rex_opt(Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)),
    pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(175, o)),
      pure.byte(15), pure.then(o => Ob.Out.byte(175, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), pure.byte(175), pure.byte(Ob.ModRM(3, dst, src)))))

def pure.cmove(+dst: U32, +src: U32) -> Pure(o => Ob.X.cmove(dst, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src)), o),
    o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(68, Ob.Out.byte(15, o))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(src))),
    pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), Ob.Out.byte(68, o)),
      pure.byte(15), pure.then(o => Ob.Out.byte(68, o), o => Ob.Out.byte(Ob.ModRM(3, dst, src), o), pure.byte(68), pure.byte(Ob.ModRM(3, dst, src)))))

def pure.setcc(+cc: U32, +dst: U32) -> Pure(o => Ob.X.setcc(cc, dst, o)):
  pure.then(o => Ob.Out.byte(195, Ob.Out.byte(cc, Ob.Out.byte(15, Ob.Out.byte(65, o)))),
    o => Ob.Out.byte(Ob.ModRM(3, dst, 3), Ob.Out.byte(182, Ob.Out.byte(15, Ob.Out.byte(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1), o)))),
    pure.then(o => Ob.Out.byte(65, o), o => Ob.Out.byte(195, Ob.Out.byte(cc, Ob.Out.byte(15, o))),
      pure.byte(65), pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(195, Ob.Out.byte(cc, o)),
        pure.byte(15), pure.then(o => Ob.Out.byte(cc, o), o => Ob.Out.byte(195, o), pure.byte(cc), pure.byte(195)))),
    pure.then(o => Ob.Out.byte(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1), o), o => Ob.Out.byte(Ob.ModRM(3, dst, 3), Ob.Out.byte(182, Ob.Out.byte(15, o))),
      pure.byte(Ob.Rex(0, Ob.Reg.hi(dst), 0, 1)), pure.then(o => Ob.Out.byte(15, o), o => Ob.Out.byte(Ob.ModRM(3, dst, 3), Ob.Out.byte(182, o)),
        pure.byte(15), pure.then(o => Ob.Out.byte(182, o), o => Ob.Out.byte(Ob.ModRM(3, dst, 3), o), pure.byte(182), pure.byte(Ob.ModRM(3, dst, 3))))))

def pure.div64(+src: U32) -> Pure(o => Ob.X.div64(src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(src)), o),
    o => Ob.Out.byte(Ob.ModRM(3, 6, src), Ob.Out.byte(247, o)),
    pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(src))),
    pure.then(o => Ob.Out.byte(247, o), o => Ob.Out.byte(Ob.ModRM(3, 6, src), o), pure.byte(247), pure.byte(Ob.ModRM(3, 6, src))))

def pure.shift64(+ext: U32, +dst: U32) -> Pure(o => Ob.X.shift64(ext, dst, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o),
    o => Ob.Out.byte(Ob.ModRM(3, ext, dst), Ob.Out.byte(211, o)),
    pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst))),
    pure.then(o => Ob.Out.byte(211, o), o => Ob.Out.byte(Ob.ModRM(3, ext, dst), o), pure.byte(211), pure.byte(Ob.ModRM(3, ext, dst))))

def pure.shift32(+ext: U32, +dst: U32) -> Pure(o => Ob.X.shift32(ext, dst, o)):
  pure.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o),
    o => Ob.Out.byte(Ob.ModRM(3, ext, dst), Ob.Out.byte(211, o)),
    pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
    pure.then(o => Ob.Out.byte(211, o), o => Ob.Out.byte(Ob.ModRM(3, ext, dst), o), pure.byte(211), pure.byte(Ob.ModRM(3, ext, dst))))

def pure.shift_sz(is64: Bool, +ext: U32, +dst: U32) -> Pure(o => Ob.X.shift.sz(is64, ext, dst, o)):
  pure.if(is64, o1 => Ob.X.shift64(ext, dst, o1), o1 => Ob.X.shift32(ext, dst, o1), pure.shift64(ext, dst), pure.shift32(ext, dst))

def pure.imm32(+dst: U32, +lo: U32) -> Pure(o => Ob.X.imm32(dst, lo, o)):
  pure.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(dst), o),
    o => Ob.Out.u32(lo, Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o)),
    pure.rex_opt(0, 0, Ob.Reg.hi(dst)),
    pure.then(o => Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o), o => Ob.Out.u32(lo, o), pure.byte(U32.add(184, Ob.Reg.lo(dst))), pure.u32(lo)))

def pure.imm64(+dst: U32, +lo: U32, +hi: U32) -> Pure(o => Ob.X.imm64(dst, lo, hi, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst)), o),
    o => Ob.Out.u64(lo, hi, Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o)),
    pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(dst))),
    pure.then(o => Ob.Out.byte(U32.add(184, Ob.Reg.lo(dst)), o), o => Ob.Out.u64(lo, hi, o), pure.byte(U32.add(184, Ob.Reg.lo(dst))), pure.u64(lo, hi)))

def pure.imm(+dst: U32, +hi: U32, +lo: U32) -> Pure(o => Ob.X.imm(dst, hi, lo, o)):
  pure.if(U32.is_zero(hi), o1 => Ob.X.imm32(dst, lo, o1), o1 => Ob.X.imm64(dst, lo, hi, o1), pure.imm32(dst, lo), pure.imm64(dst, lo, hi))

def pure.load_base(+dst: U32, +base: U32, +disp: U32) -> Pure(o => Ob.X.load_base(dst, base, disp, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(base)), o),
    o => Ob.Out.u32(disp, Ob.Out.byte(Ob.ModRM(2, dst, base), Ob.Out.byte(139, o))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), 0, Ob.Reg.hi(base))),
    pure.then(o => Ob.Out.byte(139, o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.ModRM(2, dst, base), o)),
      pure.byte(139), pure.then(o => Ob.Out.byte(Ob.ModRM(2, dst, base), o), o => Ob.Out.u32(disp, o), pure.byte(Ob.ModRM(2, dst, base)), pure.u32(disp))))

def pure.store_base(+base: U32, +disp: U32, +src: U32) -> Pure(o => Ob.X.store_base(base, disp, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(base)), o),
    o => Ob.Out.u32(disp, Ob.Out.byte(Ob.ModRM(2, src, base), Ob.Out.byte(137, o))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(src), 0, Ob.Reg.hi(base))),
    pure.then(o => Ob.Out.byte(137, o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.ModRM(2, src, base), o)),
      pure.byte(137), pure.then(o => Ob.Out.byte(Ob.ModRM(2, src, base), o), o => Ob.Out.u32(disp, o), pure.byte(Ob.ModRM(2, src, base)), pure.u32(disp))))

def pure.load_idx(+dst: U32, +base: U32, +idx: U32, +disp: U32) -> Pure(o => Ob.X.load_idx(dst, base, idx, disp, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o),
    o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), Ob.Out.byte(Ob.ModRM(2, dst, 4), Ob.Out.byte(139, o)))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(idx), Ob.Reg.hi(base))),
    pure.then(o => Ob.Out.byte(139, o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), Ob.Out.byte(Ob.ModRM(2, dst, 4), o))),
      pure.byte(139), pure.then(o => Ob.Out.byte(Ob.ModRM(2, dst, 4), o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), o)),
        pure.byte(Ob.ModRM(2, dst, 4)), pure.then(o => Ob.Out.byte(Ob.Sib(0, idx, base), o), o => Ob.Out.u32(disp, o), pure.byte(Ob.Sib(0, idx, base)), pure.u32(disp)))))

def pure.store_idx(+base: U32, +idx: U32, +disp: U32, +src: U32) -> Pure(o => Ob.X.store_idx(base, idx, disp, src, o)):
  pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(idx), Ob.Reg.hi(base)), o),
    o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), Ob.Out.byte(Ob.ModRM(2, src, 4), Ob.Out.byte(137, o)))),
    pure.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(idx), Ob.Reg.hi(base))),
    pure.then(o => Ob.Out.byte(137, o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), Ob.Out.byte(Ob.ModRM(2, src, 4), o))),
      pure.byte(137), pure.then(o => Ob.Out.byte(Ob.ModRM(2, src, 4), o), o => Ob.Out.u32(disp, Ob.Out.byte(Ob.Sib(0, idx, base), o)),
        pure.byte(Ob.ModRM(2, src, 4)), pure.then(o => Ob.Out.byte(Ob.Sib(0, idx, base), o), o => Ob.Out.u32(disp, o), pure.byte(Ob.Sib(0, idx, base)), pure.u32(disp)))))

def pure.push(+r: U32) -> Pure(o => Ob.X.push(r, o)):
  pure.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(80, Ob.Reg.lo(r)), o), pure.rex_opt(0, 0, Ob.Reg.hi(r)), pure.byte(U32.add(80, Ob.Reg.lo(r))))

def pure.pop(+r: U32) -> Pure(o => Ob.X.pop(r, o)):
  pure.then(o => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o), o => Ob.Out.byte(U32.add(88, Ob.Reg.lo(r)), o), pure.rex_opt(0, 0, Ob.Reg.hi(r)), pure.byte(U32.add(88, Ob.Reg.lo(r))))

def pure.epilogue() -> Pure(o => Ob.X.epilogue(o)):
  pure.bytes([72, 137, 236, 93, 195])

def pure.ud2() -> Pure(o => Ob.X.ud2(o)):
  pure.bytes([15, 11])

def pure.load_rbp_far(+dst: U32, +slot: U32) -> Pure(o => Ob.X.load_rbp_far(dst, slot, o)):
  pure.then(o => Ob.X.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
    o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, dst, 5), Ob.Out.byte(Ob.ModRM(1, dst, 4), Ob.Out.byte(139, Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0), o))))),
    pure.imm64(dst, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot)),
    pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0), o),
      o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, dst, 5), Ob.Out.byte(Ob.ModRM(1, dst, 4), Ob.Out.byte(139, o)))),
      pure.byte(Ob.Rex(1, Ob.Reg.hi(dst), Ob.Reg.hi(dst), 0)),
      pure.then(o => Ob.Out.byte(139, o), o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, dst, 5), Ob.Out.byte(Ob.ModRM(1, dst, 4), o))),
        pure.byte(139), pure.then(o => Ob.Out.byte(Ob.ModRM(1, dst, 4), o), o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, dst, 5), o)),
          pure.byte(Ob.ModRM(1, dst, 4)), pure.then(o => Ob.Out.byte(Ob.Sib(0, dst, 5), o), o => Ob.Out.byte(0, o), pure.byte(Ob.Sib(0, dst, 5)), pure.byte(0))))))

def pure.load_rbp(+dst: U32, +slot: U32) -> Pure(o => Ob.X.load_rbp(dst, slot, o)):
  pure.if(U32.is_lt(slot, 268435456), o1 => Ob.X.load_base(dst, Ob.R.rbp(), Ob.Neg8.lo(slot), o1), o1 => Ob.X.load_rbp_far(dst, slot, o1),
    pure.load_base(dst, Ob.R.rbp(), Ob.Neg8.lo(slot)), pure.load_rbp_far(dst, slot))

def pure.store_rbp_far(+src: U32, +tmp: U32, +slot: U32) -> Pure(o => Ob.X.store_rbp_far(src, tmp, slot, o)):
  pure.then(o => Ob.X.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
    o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, tmp, 5), Ob.Out.byte(Ob.ModRM(1, src, 4), Ob.Out.byte(137, Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0), o))))),
    pure.imm64(tmp, Ob.Neg8.lo(slot), Ob.Neg8.hi(slot)),
    pure.then(o => Ob.Out.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0), o),
      o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, tmp, 5), Ob.Out.byte(Ob.ModRM(1, src, 4), Ob.Out.byte(137, o)))),
      pure.byte(Ob.Rex(1, Ob.Reg.hi(src), Ob.Reg.hi(tmp), 0)),
      pure.then(o => Ob.Out.byte(137, o), o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, tmp, 5), Ob.Out.byte(Ob.ModRM(1, src, 4), o))),
        pure.byte(137), pure.then(o => Ob.Out.byte(Ob.ModRM(1, src, 4), o), o => Ob.Out.byte(0, Ob.Out.byte(Ob.Sib(0, tmp, 5), o)),
          pure.byte(Ob.ModRM(1, src, 4)), pure.then(o => Ob.Out.byte(Ob.Sib(0, tmp, 5), o), o => Ob.Out.byte(0, o), pure.byte(Ob.Sib(0, tmp, 5)), pure.byte(0))))))

def pure.store_rbp(+src: U32, +slot: U32) -> Pure(o => Ob.X.store_rbp(src, slot, o)):
  +tmp = Ob.If.u32(U32.is_eq(src, 11), u => Ob.R.rbx(), u => Ob.R.r11())
  pure.if(U32.is_lt(slot, 268435456), o1 => Ob.X.store_base(Ob.R.rbp(), Ob.Neg8.lo(slot), src, o1), o1 => Ob.X.store_rbp_far(src, tmp, slot, o1),
    pure.store_base(Ob.R.rbp(), Ob.Neg8.lo(slot), src), pure.store_rbp_far(src, tmp, slot))

def pure.load_slot(+ctx: Ob.Ctx, +d: U32, +dst: U32) -> Pure(o => Ob.Load.slot(ctx, d, dst, o)):
  pure.if(U32.is_lt(d, 8), o1 => Ob.X.mov64(dst, Ob.Slot.reg(d), o1), o1 => Ob.X.load_rbp(dst, Ob.Spill.slot(ctx, d), o1),
    pure.mov64(dst, Ob.Slot.reg(d)), pure.load_rbp(dst, Ob.Spill.slot(ctx, d)))

def pure.store_slot(+ctx: Ob.Ctx, +d: U32, +src: U32) -> Pure(o => Ob.Store.slot(ctx, d, src, o)):
  pure.if(U32.is_lt(d, 8), o1 => Ob.X.mov64(Ob.Slot.reg(d), src, o1), o1 => Ob.X.store_rbp(src, Ob.Spill.slot(ctx, d), o1),
    pure.mov64(Ob.Slot.reg(d), src), pure.store_rbp(src, Ob.Spill.slot(ctx, d)))

def pure.push_with.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, pf: @+r: U32 -> Pure(f(r))) -> Pure(o => Ob.Push.with.if(in_reg, ctx, d, f, o)):
  match in_reg:
    case True{}:
      pf(Ob.Slot.reg(d))
    case False{}:
      pure.then(f(Ob.R.r11()), o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), pf(Ob.R.r11()), pure.store_slot(ctx, d, Ob.R.r11()))

def pure.push_with(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, pf: @+r: U32 -> Pure(f(r))) -> Pure(o => Ob.Push.with(ctx, d, f, o)):
  pure.push_with.if(U32.is_lt(d, 8), ctx, d, f, pf)

def pure.store_local(+ctx: Ob.Ctx, +a: U32, +i: U32) -> Pure(o => Ob.Store.local(ctx, a, i, o)):
  pure.if(U32.is_lt(a, 8),
    o1 => Ob.X.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i), o1),
    o1 => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
    pure.store_rbp(Ob.Slot.reg(a), Ob.Local.slot(i)),
    pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_rbp(Ob.R.r11(), Ob.Local.slot(i), o),
      pure.load_slot(ctx, a, Ob.R.r11()), pure.store_rbp(Ob.R.r11(), Ob.Local.slot(i))))

def pure.store_reg(+ctx: Ob.Ctx, +a: U32, +i: U32) -> Pure(o => Ob.Store.reg(ctx, a, i, o)):
  pure.if(U32.is_lt(a, 8),
    o1 => Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.Slot.reg(a), o1),
    o1 => Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1)),
    pure.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.Slot.reg(a)),
    pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.X.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11(), o),
      pure.load_slot(ctx, a, Ob.R.r11()), pure.store_base(Ob.R.r15(), U32.shln(i, 3n), Ob.R.r11())))

def pure.bin64(+op: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.bin64(op, ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_lt(b, 8),
    o1 => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o1),
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1),
    pure.rr64(op, Ob.Slot.reg(a), Ob.Slot.reg(b)),
    pure.if(U32.is_lt(a, 8),
      o2 => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.X.rr64(op, Ob.Slot.reg(a), Ob.R.r11(), o), pure.load_slot(ctx, b, Ob.R.r11()), pure.rr64(op, Ob.Slot.reg(a), Ob.R.r11())),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        pure.load_slot(ctx, b, Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), o)),
          pure.load_slot(ctx, a, Ob.R.rbx()),
          pure.then(o => Ob.X.rr64(op, Ob.R.rbx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
            pure.rr64(op, Ob.R.rbx(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.rbx()))))))

def pure.bin32(+op: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.bin32(op, ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_lt(b, 8),
    o1 => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b), o1),
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1),
    pure.rr32(op, Ob.Slot.reg(a), Ob.Slot.reg(b)),
    pure.if(U32.is_lt(a, 8),
      o2 => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.X.rr32(op, Ob.Slot.reg(a), Ob.R.r11(), o), pure.load_slot(ctx, b, Ob.R.r11()), pure.rr32(op, Ob.Slot.reg(a), Ob.R.r11())),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        pure.load_slot(ctx, b, Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), o)),
          pure.load_slot(ctx, a, Ob.R.rbx()),
          pure.then(o => Ob.X.rr32(op, Ob.R.rbx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
            pure.rr32(op, Ob.R.rbx(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.rbx()))))))

def pure.mul64(+ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.mul64(ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_lt(b, 8),
    o1 => Ob.X.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b), o1),
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1),
    pure.imul64(Ob.Slot.reg(a), Ob.Slot.reg(b)),
    pure.if(U32.is_lt(a, 8),
      o2 => Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.X.imul64(Ob.Slot.reg(a), Ob.R.r11(), o), pure.load_slot(ctx, b, Ob.R.r11()), pure.imul64(Ob.Slot.reg(a), Ob.R.r11())),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        pure.load_slot(ctx, b, Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), o)),
          pure.load_slot(ctx, a, Ob.R.rbx()),
          pure.then(o => Ob.X.imul64(Ob.R.rbx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
            pure.imul64(Ob.R.rbx(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.rbx()))))))

def pure.mul32(+ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.mul32(ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_lt(b, 8),
    o1 => Ob.X.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b), o1),
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))), o1),
    pure.imul32(Ob.Slot.reg(a), Ob.Slot.reg(b)),
    pure.if(U32.is_lt(a, 8),
      o2 => Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2)))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.X.imul32(Ob.Slot.reg(a), Ob.R.r11(), o), pure.load_slot(ctx, b, Ob.R.r11()), pure.imul32(Ob.Slot.reg(a), Ob.R.r11())),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        pure.load_slot(ctx, b, Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), o)),
          pure.load_slot(ctx, a, Ob.R.rbx()),
          pure.then(o => Ob.X.imul32(Ob.R.rbx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
            pure.imul32(Ob.R.rbx(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.rbx()))))))

def pure.cmp(+cc: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.cmp(cc, ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_lt(b, 8),
    o1 => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o1)),
    o1 => Ob.If.out(U32.is_lt(a, 8),
      o2 => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2))),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2))))), o1),
    pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b), o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o),
      pure.rr64(57, Ob.Slot.reg(a), Ob.Slot.reg(b)), pure.setcc(cc, Ob.Slot.reg(a))),
    pure.if(U32.is_lt(a, 8),
      o2 => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2))),
      o2 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o2))))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), o)),
        pure.load_slot(ctx, b, Ob.R.r11()), pure.then(o => Ob.X.rr64(57, Ob.Slot.reg(a), Ob.R.r11(), o), o => Ob.X.setcc(cc, Ob.Slot.reg(a), o),
          pure.rr64(57, Ob.Slot.reg(a), Ob.R.r11()), pure.setcc(cc, Ob.Slot.reg(a)))),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))),
        pure.load_slot(ctx, b, Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), o))),
          pure.load_slot(ctx, a, Ob.R.rbx()),
          pure.then(o => Ob.X.rr64(57, Ob.R.rbx(), Ob.R.r11(), o),
            o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(cc, Ob.R.rbx(), o)),
            pure.rr64(57, Ob.R.rbx(), Ob.R.r11()),
            pure.then(o => Ob.X.setcc(cc, Ob.R.rbx(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o), pure.setcc(cc, Ob.R.rbx()), pure.store_slot(ctx, a, Ob.R.rbx())))))))

def pure.shift(+is64: Bool, +ext: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.shift(is64, ext, ctx, d, o)):
  +a = U32.sub(d, 2)
  +b = U32.sub(d, 1)
  pure.if(U32.is_eq(d, 2),
    o1 => Ob.X.shift.sz(is64, ext, Ob.R.rax(), o1),
    o1 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(),
      Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), o1)))))),
    pure.shift_sz(is64, ext, Ob.R.rax()),
    pure.then(o => Ob.X.mov64(Ob.R.r11(), Ob.R.rcx(), o),
      o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o))))),
      pure.mov64(Ob.R.r11(), Ob.R.rcx()),
      pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
        o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rcx(), o)))),
        pure.load_slot(ctx, a, Ob.R.rbx()),
        pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rcx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), Ob.X.shift.sz(is64, ext, Ob.R.rbx(), o))),
          pure.load_slot(ctx, b, Ob.R.rcx()),
          pure.then(o => Ob.X.shift.sz(is64, ext, Ob.R.rbx(), o),
            o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), o)),
            pure.shift_sz(is64, ext, Ob.R.rbx()),
            pure.then(o => Ob.X.mov64(Ob.R.rcx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
              pure.mov64(Ob.R.rcx(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.rbx())))))))

def pure.div.fast(+is_rem: Bool) -> Pure(o => Ob.Emit.div.fast(is_rem, o)):
  pure.then(
    o => Ob.X.div64(Ob.R.rcx(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.Out.bytes([117, 2, 15, 11], Ob.X.rr64(133, Ob.R.rcx(), Ob.R.rcx(), o)))),
    o => Ob.If.out(is_rem, o1 => Ob.X.mov64(Ob.R.rax(), Ob.R.rdx(), o1), o1 => o1, o),
    pure.then(o => Ob.X.rr64(133, Ob.R.rcx(), Ob.R.rcx(), o),
      o => Ob.X.div64(Ob.R.rcx(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.Out.bytes([117, 2, 15, 11], o))),
      pure.rr64(133, Ob.R.rcx(), Ob.R.rcx()),
      pure.then(o => Ob.Out.bytes([117, 2, 15, 11], o), o => Ob.X.div64(Ob.R.rcx(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o)),
        pure.bytes([117, 2, 15, 11]), pure.then(o => Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o), o => Ob.X.div64(Ob.R.rcx(), o),
          pure.rr32(49, Ob.R.rdx(), Ob.R.rdx()), pure.div64(Ob.R.rcx())))),
    pure.if(is_rem, o1 => Ob.X.mov64(Ob.R.rax(), Ob.R.rdx(), o1), o1 => o1, pure.mov64(Ob.R.rax(), Ob.R.rdx()), pure.id()))

def pure.div.slow(+is_rem: Bool, +ctx: Ob.Ctx, +a: U32, +b: U32) -> Pure(o => Ob.Emit.div.slow(is_rem, ctx, a, b, o)):
  p1 = pure.then(o => Ob.X.push(Ob.R.rax(), o), o => Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), Ob.X.push(Ob.R.rdx(), o))),
    pure.push(Ob.R.rax()), pure.then(o => Ob.X.push(Ob.R.rdx(), o), o => Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), o)),
      pure.push(Ob.R.rdx()), pure.then(o => Ob.Load.slot(ctx, b, Ob.R.r11(), o), o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
        pure.load_slot(ctx, b, Ob.R.r11()), pure.load_slot(ctx, a, Ob.R.rbx()))))
  p2 = pure.then(o => Ob.X.rr64(133, Ob.R.r11(), Ob.R.r11(), o),
    o => Ob.X.div64(Ob.R.r11(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), Ob.Out.bytes([117, 2, 15, 11], o)))),
    pure.rr64(133, Ob.R.r11(), Ob.R.r11()),
    pure.then(o => Ob.Out.bytes([117, 2, 15, 11], o),
      o => Ob.X.div64(Ob.R.r11(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), o))),
      pure.bytes([117, 2, 15, 11]),
      pure.then(o => Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), o),
        o => Ob.X.div64(Ob.R.r11(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o)),
        pure.mov64(Ob.R.rax(), Ob.R.rbx()),
        pure.then(o => Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), o), o => Ob.X.div64(Ob.R.r11(), o),
          pure.rr32(49, Ob.R.rdx(), Ob.R.rdx()), pure.div64(Ob.R.r11())))))
  p3 = pure.then(o => Ob.If.out(is_rem, o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), o3), o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o3), o),
    o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.pop(Ob.R.rax(), Ob.X.pop(Ob.R.rdx(), o))),
    pure.if(is_rem, o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), o3), o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o3),
      pure.mov64(Ob.R.rbx(), Ob.R.rdx()), pure.mov64(Ob.R.rbx(), Ob.R.rax())),
    pure.then(o => Ob.X.pop(Ob.R.rdx(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.pop(Ob.R.rax(), o)),
      pure.pop(Ob.R.rdx()), pure.then(o => Ob.X.pop(Ob.R.rax(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
        pure.pop(Ob.R.rax()), pure.store_slot(ctx, a, Ob.R.rbx()))))
  pure.then(
    o => Ob.Load.slot(ctx, a, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.r11(), Ob.X.push(Ob.R.rdx(), Ob.X.push(Ob.R.rax(), o)))),
    o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.pop(Ob.R.rax(), Ob.X.pop(Ob.R.rdx(), Ob.If.out(is_rem, o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), o3), o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o3), Ob.X.div64(Ob.R.r11(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), Ob.Out.bytes([117, 2, 15, 11], Ob.X.rr64(133, Ob.R.r11(), Ob.R.r11(), o))))))))),
    p1,
    pure.then(
      o => Ob.X.div64(Ob.R.r11(), Ob.X.rr32(49, Ob.R.rdx(), Ob.R.rdx(), Ob.X.mov64(Ob.R.rax(), Ob.R.rbx(), Ob.Out.bytes([117, 2, 15, 11], Ob.X.rr64(133, Ob.R.r11(), Ob.R.r11(), o))))),
      o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.pop(Ob.R.rax(), Ob.X.pop(Ob.R.rdx(), Ob.If.out(is_rem, o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rdx(), o3), o3 => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o3), o)))),
      p2, p3))

def pure.div(+is_rem: Bool, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.div(is_rem, ctx, d, o)):
  pure.if(U32.is_eq(d, 2), o1 => Ob.Emit.div.fast(is_rem, o1), o1 => Ob.Emit.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1), o1),
    pure.div.fast(is_rem), pure.div.slow(is_rem, ctx, U32.sub(d, 2), U32.sub(d, 1)))

def pure.select(+ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.select(ctx, d, o)):
  +x = U32.sub(d, 3)
  +y = U32.sub(d, 2)
  +c = U32.sub(d, 1)
  pure.if(U32.is_lt(c, 8),
    o1 => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o1)),
    o1 => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, x, Ob.R.rbx(), Ob.Load.slot(ctx, y, Ob.R.r11(),
      Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, c, Ob.R.r11(), o1)))))),
    pure.then(o => Ob.X.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c), o), o => Ob.X.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y), o),
      pure.rr32(133, Ob.Slot.reg(c), Ob.Slot.reg(c)), pure.cmove(Ob.Slot.reg(x), Ob.Slot.reg(y))),
    pure.then(o => Ob.Load.slot(ctx, c, Ob.R.r11(), o),
      o => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, x, Ob.R.rbx(), Ob.Load.slot(ctx, y, Ob.R.r11(), Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), o))))),
      pure.load_slot(ctx, c, Ob.R.r11()),
      pure.then(o => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), o),
        o => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, x, Ob.R.rbx(), Ob.Load.slot(ctx, y, Ob.R.r11(), o)))),
        pure.rr32(133, Ob.R.r11(), Ob.R.r11()),
        pure.then(o => Ob.Load.slot(ctx, y, Ob.R.r11(), o),
          o => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), Ob.Load.slot(ctx, x, Ob.R.rbx(), o))),
          pure.load_slot(ctx, y, Ob.R.r11()),
          pure.then(o => Ob.Load.slot(ctx, x, Ob.R.rbx(), o),
            o => Ob.Store.slot(ctx, x, Ob.R.rbx(), Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), o)),
            pure.load_slot(ctx, x, Ob.R.rbx()),
            pure.then(o => Ob.X.cmove(Ob.R.rbx(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, x, Ob.R.rbx(), o),
              pure.cmove(Ob.R.rbx(), Ob.R.r11()), pure.store_slot(ctx, x, Ob.R.rbx())))))))

def pure.test_sz(is64: Bool, +r: U32) -> Pure(o => Ob.X.test.sz(is64, r, o)):
  pure.if(is64, o1 => Ob.X.rr64(133, r, r, o1), o1 => Ob.X.rr32(133, r, r, o1), pure.rr64(133, r, r), pure.rr32(133, r, r))

def pure.eqz(+is64: Bool, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.eqz(is64, ctx, d, o)):
  +a = U32.sub(d, 1)
  pure.if(U32.is_lt(a, 8),
    o1 => Ob.X.setcc(148, Ob.Slot.reg(a), Ob.X.test.sz(is64, Ob.Slot.reg(a), o1)),
    o1 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(148, Ob.R.rbx(), Ob.X.test.sz(is64, Ob.R.rbx(), Ob.Load.slot(ctx, a, Ob.R.rbx(), o1)))),
    pure.then(o => Ob.X.test.sz(is64, Ob.Slot.reg(a), o), o => Ob.X.setcc(148, Ob.Slot.reg(a), o), pure.test_sz(is64, Ob.Slot.reg(a)), pure.setcc(148, Ob.Slot.reg(a))),
    pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(148, Ob.R.rbx(), Ob.X.test.sz(is64, Ob.R.rbx(), o))),
      pure.load_slot(ctx, a, Ob.R.rbx()),
      pure.then(o => Ob.X.test.sz(is64, Ob.R.rbx(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.X.setcc(148, Ob.R.rbx(), o)),
        pure.test_sz(is64, Ob.R.rbx()),
        pure.then(o => Ob.X.setcc(148, Ob.R.rbx(), o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o), pure.setcc(148, Ob.R.rbx()), pure.store_slot(ctx, a, Ob.R.rbx())))))

def pure.wrap(+ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.wrap(ctx, d, o)):
  +a = U32.sub(d, 1)
  pure.if(U32.is_lt(a, 8),
    o1 => Ob.X.mov32(Ob.Slot.reg(a), Ob.Slot.reg(a), o1),
    o1 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1))),
    pure.mov32(Ob.Slot.reg(a), Ob.Slot.reg(a)),
    pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o)),
      pure.load_slot(ctx, a, Ob.R.r11()), pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
        pure.mov32(Ob.R.r11(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.r11()))))

def pure.extend_s(+ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.extend_s(ctx, d, o)):
  +a = U32.sub(d, 1)
  pure.if(U32.is_lt(a, 8),
    o1 => Ob.X.movsxd(Ob.Slot.reg(a), Ob.Slot.reg(a), o1),
    o1 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.movsxd(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o1))),
    pure.movsxd(Ob.Slot.reg(a), Ob.Slot.reg(a)),
    pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.movsxd(Ob.R.r11(), Ob.R.r11(), o)),
      pure.load_slot(ctx, a, Ob.R.r11()), pure.then(o => Ob.X.movsxd(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
        pure.movsxd(Ob.R.r11(), Ob.R.r11()), pure.store_slot(ctx, a, Ob.R.r11()))))

def pure.mask(m: Em.Mask, +dst: U32) -> Pure(o => Ob.Emit.mask(m, dst, o)):
  match m:
    case Em.Mask.none{}:
      pure.imm64(dst, 4294967295, 4294967295)
    case Em.Mask.aligned{}:
      pure.imm64(dst, 4294967288, 4294967295)
    case Em.Mask.high{}:
      pure.imm64(dst, 0, 4294967295)
    case Em.Mask.no_data{}:
      pure.imm64(dst, 0, 4294967279)

def pure.op(op: Em.Opcode, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.op(op, ctx, d, o)):
  match op:
    case Em.Opcode.unreachable{}:
      pure.ud2()
    case Em.Opcode.return{}:
      pure.then(o => Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.rax(), o), o => Ob.X.epilogue(o),
        pure.load_slot(ctx, U32.sub(d, 1), Ob.R.rax()), pure.epilogue())
    case Em.Opcode.select{}:
      pure.select(ctx, d)
    case Em.Opcode.add{}:
      pure.bin64(1, ctx, d)
    case Em.Opcode.sub{}:
      pure.bin64(41, ctx, d)
    case Em.Opcode.mul{}:
      pure.mul64(ctx, d)
    case Em.Opcode.div{}:
      pure.div(False{}, ctx, d)
    case Em.Opcode.rem{}:
      pure.div(True{}, ctx, d)
    case Em.Opcode.and{}:
      pure.bin64(33, ctx, d)
    case Em.Opcode.or{}:
      pure.bin64(9, ctx, d)
    case Em.Opcode.xor{}:
      pure.bin64(49, ctx, d)
    case Em.Opcode.shl{}:
      pure.shift(True{}, 4, ctx, d)
    case Em.Opcode.shr{}:
      pure.shift(True{}, 5, ctx, d)
    case Em.Opcode.eq{}:
      pure.cmp(148, ctx, d)
    case Em.Opcode.lt{}:
      pure.cmp(146, ctx, d)
    case Em.Opcode.ge{}:
      pure.cmp(147, ctx, d)
    case Em.Opcode.ge_s{}:
      pure.cmp(157, ctx, d)
    case Em.Opcode.eqz{}:
      pure.eqz(True{}, ctx, d)
    case Em.Opcode.add32{}:
      pure.bin32(1, ctx, d)
    case Em.Opcode.sub32{}:
      pure.bin32(41, ctx, d)
    case Em.Opcode.mul32{}:
      pure.mul32(ctx, d)
    case Em.Opcode.and32{}:
      pure.bin32(33, ctx, d)
    case Em.Opcode.or32{}:
      pure.bin32(9, ctx, d)
    case Em.Opcode.shl32{}:
      pure.shift(False{}, 4, ctx, d)
    case Em.Opcode.shr32{}:
      pure.shift(False{}, 5, ctx, d)
    case Em.Opcode.eqz32{}:
      pure.eqz(False{}, ctx, d)
    case Em.Opcode.wrap{}:
      pure.wrap(ctx, d)
    case Em.Opcode.extend{}:
      pure.wrap(ctx, d)
    case Em.Opcode.extend_s{}:
      pure.extend_s(ctx, d)

def pure.lea_rbp_rcx(+slot: U32) -> Pure(o => Ob.Lea.rbp.rcx(slot, o)):
  pure.if(U32.is_lt(slot, 268435456),
    o1 => Ob.Out.u32(Ob.Neg8.lo(slot), Ob.Out.bytes([72, 141, 141], o1)),
    o1 => Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), Ob.X.mov64(Ob.R.rcx(), Ob.R.rbp(), Ob.X.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o1))),
    pure.then(o => Ob.Out.bytes([72, 141, 141], o), o => Ob.Out.u32(Ob.Neg8.lo(slot), o), pure.bytes([72, 141, 141]), pure.u32(Ob.Neg8.lo(slot))),
    pure.then(o => Ob.X.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot), o),
      o => Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), Ob.X.mov64(Ob.R.rcx(), Ob.R.rbp(), o)),
      pure.imm64(Ob.R.r11(), Ob.Neg8.lo(slot), Ob.Neg8.hi(slot)),
      pure.then(o => Ob.X.mov64(Ob.R.rcx(), Ob.R.rbp(), o), o => Ob.X.rr64(1, Ob.R.rcx(), Ob.R.r11(), o),
        pure.mov64(Ob.R.rcx(), Ob.R.rbp()), pure.rr64(1, Ob.R.rcx(), Ob.R.r11()))))

def pure.copy_args_over(+k: U32, +base: U32, +ctx: Ob.Ctx) -> Pure(o => Ob.Copy.args.over(k, base, ctx, o)):
  pure.if(U32.is_lt(8, k),
    o1 => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
      Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187],
        Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), Ob.Out.bytes([81, 82], o1))))),
    o1 => o1,
    pure.then(o => Ob.Out.bytes([81, 82], o),
      o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
        Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o)))),
      pure.bytes([81, 82]),
      pure.then(o => Ob.Lea.rbp.rcx(Ob.Spill.slot(ctx, U32.add(base, 8)), o),
        o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89],
          Ob.Out.u32(U32.sub(k, 8), Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o))),
        pure.lea_rbp_rcx(Ob.Spill.slot(ctx, U32.add(base, 8))),
        pure.then(o => Ob.Out.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187], o),
          o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], Ob.Out.u32(U32.sub(k, 8), o)),
          pure.bytes([73, 141, 151, 128, 0, 0, 0, 65, 187]),
          pure.then(o => Ob.Out.u32(U32.sub(k, 8), o), o => Ob.Out.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89], o),
            pure.u32(U32.sub(k, 8)), pure.bytes([72, 139, 25, 72, 137, 26, 72, 131, 233, 8, 72, 131, 194, 8, 73, 131, 235, 1, 117, 236, 90, 89]))))),
    pure.id())

def pure.shift_args(n: Nat, +i: U32, +base: U32, +ctx: Ob.Ctx) -> Pure(o => Ob.Shift.args(n, i, base, ctx, o)):
  match n:
    case 0n:
      pure.id()
    case 1n++p:
      pure.then(o => Ob.Load.slot(ctx, U32.add(base, i), Ob.Slot.reg(i), o), o => Ob.Shift.args(p, U32.inc(i), base, ctx, o),
        pure.load_slot(ctx, U32.add(base, i), Ob.Slot.reg(i)), pure.shift_args(p, U32.inc(i), base, ctx))

def pure.shift_if(+base: U32, +k: U32, +ctx: Ob.Ctx) -> Pure(o => Ob.Shift.if(base, k, ctx, o)):
  pure.if(U32.is_zero(base), o1 => o1, o1 => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o1),
    pure.id(), pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx))

def pure.save_regs(n: Nat, +i: U32) -> Pure(o => Ob.Save.regs(n, i, o)):
  match n:
    case 0n:
      pure.id()
    case 1n++p:
      pure.then(o => Ob.X.push(Ob.Slot.reg(i), o), o => Ob.Save.regs(p, U32.inc(i), o), pure.push(Ob.Slot.reg(i)), pure.save_regs(p, U32.inc(i)))

def pure.restore_regs(n: Nat, +i: U32) -> Pure(o => Ob.Restore.regs(n, i, o)):
  match n:
    case 0n:
      pure.id()
    case 1n++p:
      +j = U32.sub(i, 1)
      pure.then(o => Ob.X.pop(Ob.Slot.reg(j), o), o => Ob.Restore.regs(p, j, o), pure.pop(Ob.Slot.reg(j)), pure.restore_regs(p, j))

def pure.pad_push(odd: Bool) -> Pure(o => Ob.Pad.push(odd, o)):
  pure.if(odd, o1 => Ob.Out.bytes([72, 131, 236, 8], o1), o1 => o1, pure.bytes([72, 131, 236, 8]), pure.id())

def pure.pad_pop(odd: Bool) -> Pure(o => Ob.Pad.pop(odd, o)):
  pure.if(odd, o1 => Ob.Out.bytes([72, 131, 196, 8], o1), o1 => o1, pure.bytes([72, 131, 196, 8]), pure.id())

def pure.call.slow(+u: U32, +k: U32, +base: U32, +ctx: Ob.Ctx) -> Pure(o => Ob.Emit.call.slow(u, k, base, ctx, o)):
  +save_n = U32.min(base, 8)
  +odd = U32.is_eq(U32.and(save_n, 1), 1)
  pure.then(o => Ob.Save.regs(U32.to_nat(save_n), 0, o),
    o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(),
      Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u,
        Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, Ob.Pad.push(odd, o))))))))),
    pure.save_regs(U32.to_nat(save_n), 0),
    pure.then(o => Ob.Pad.push(odd, o),
      o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(),
        Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u,
          Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, Ob.Copy.args.over(k, base, ctx, o)))))))),
      pure.pad_push(odd),
      pure.then(o => Ob.Copy.args.over(k, base, ctx, o),
        o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(),
          Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o))))))),
        pure.copy_args_over(k, base, ctx),
        pure.then(o => Ob.Shift.args(U32.to_nat(U32.min(k, 8)), 0, base, ctx, o),
          o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(),
            Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)))))),
          pure.shift_args(U32.to_nat(U32.min(k, 8)), 0, base, ctx),
          pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o),
            o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(),
              Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o))))),
            pure.imm32(Ob.R.r11(), u),
            pure.then(o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
              o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o)))),
              pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]),
              pure.then(o => Ob.X.mov64(Ob.R.rbx(), Ob.R.rax(), o),
                o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, Ob.Pad.pop(odd, o))),
                pure.mov64(Ob.R.rbx(), Ob.R.rax()),
                pure.then(o => Ob.Pad.pop(odd, o),
                  o => Ob.Store.slot(ctx, base, Ob.R.rbx(), Ob.Restore.regs(U32.to_nat(save_n), save_n, o)),
                  pure.pad_pop(odd),
                  pure.then(o => Ob.Restore.regs(U32.to_nat(save_n), save_n, o), o => Ob.Store.slot(ctx, base, Ob.R.rbx(), o),
                    pure.restore_regs(U32.to_nat(save_n), save_n), pure.store_slot(ctx, base, Ob.R.rbx()))))))))))

def pure.call(+u: U32, +k: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.call(u, k, ctx, d, o)):
  +base = U32.sub(d, k)
  pure.if(U32.is_zero(base),
    o1 => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, Ob.Copy.args.over(k, 0, ctx, o1))),
    o1 => Ob.Emit.call.slow(u, k, base, ctx, o1),
    pure.then(o => Ob.Copy.args.over(k, 0, ctx, o),
      o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], Ob.X.imm32(Ob.R.r11(), u, o)),
      pure.copy_args_over(k, 0, ctx),
      pure.then(o => Ob.X.imm32(Ob.R.r11(), u, o), o => Ob.Out.bytes([73, 193, 227, 4, 67, 255, 20, 30], o),
        pure.imm32(Ob.R.r11(), u), pure.bytes([73, 193, 227, 4, 67, 255, 20, 30]))),
    pure.call.slow(u, k, base, ctx))

def pure.goto(+t: U32, +ctx: Ob.Ctx, +d: U32) -> Pure(o => Ob.Emit.goto(t, ctx, d, o)):
  +k = U32.sub(t, 2)
  +base = U32.sub(U32.sub(d, 1), k)
  pure.then(o => Ob.Copy.args.over(k, base, ctx, o),
    o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
      Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
        Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.r11(), o)))))),
    pure.copy_args_over(k, base, ctx),
    pure.then(o => Ob.Load.slot(ctx, U32.sub(d, 1), Ob.R.r11(), o),
      o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
        Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
          Ob.Shift.if(base, k, ctx, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))),
      pure.load_slot(ctx, U32.sub(d, 1), Ob.R.r11()),
      pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o),
        o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
          Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8],
            Ob.Shift.if(base, k, ctx, o)))),
        pure.mov32(Ob.R.r11(), Ob.R.r11()),
        pure.then(o => Ob.Shift.if(base, k, ctx, o),
          o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30],
            Ob.Out.u32(t, Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o))),
          pure.shift_if(base, k, ctx),
          pure.then(o => Ob.Out.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8], o),
            o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Out.u32(t, o)),
            pure.bytes([77, 59, 95, 80, 114, 2, 15, 11, 73, 193, 227, 4, 75, 129, 124, 30, 8]),
            pure.then(o => Ob.Out.u32(t, o), o => Ob.Out.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30], o),
              pure.u32(t), pure.bytes([116, 2, 15, 11, 72, 137, 236, 93, 67, 255, 36, 30])))))))

def pure.prologue_regs(n: Nat, +i: U32) -> Pure(o => Ob.Prologue.regs(n, i, o)):
  match n:
    case 0n:
      pure.id()
    case 1n++q:
      pure.then(o => Ob.X.store_base(Ob.R.rbp(), Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i), o), o => Ob.Prologue.regs(q, U32.inc(i), o),
        pure.store_base(Ob.R.rbp(), Ob.Neg8.lo(Ob.Local.slot(i)), Ob.Slot.reg(i)), pure.prologue_regs(q, U32.inc(i)))

def pure.prologue_over(+p: U32) -> Pure(o => Ob.Prologue.over(p, o)):
  pure.if(U32.is_lt(8, p),
    o1 => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236],
      Ob.Out.u32(U32.sub(p, 8), Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o1))),
    o1 => o1,
    pure.then(o => Ob.Out.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187], o),
      o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], Ob.Out.u32(U32.sub(p, 8), o)),
      pure.bytes([77, 141, 151, 128, 0, 0, 0, 76, 141, 77, 184, 65, 187]),
      pure.then(o => Ob.Out.u32(U32.sub(p, 8), o), o => Ob.Out.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236], o),
        pure.u32(U32.sub(p, 8)), pure.bytes([73, 139, 26, 73, 137, 25, 73, 131, 194, 8, 73, 131, 233, 8, 73, 131, 235, 1, 117, 236]))),
    pure.id())

def pure.frame_sub(+slots: U32) -> Pure(o => Ob.Frame.sub(slots, o)):
  pure.if(U32.is_lt(slots, 268435456),
    o1 => Ob.Out.u32(U32.shln(slots, 3n), Ob.Out.bytes([72, 129, 236], o1)),
    o1 => Ob.Out.bytes([76, 41, 220], Ob.X.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o1)),
    pure.then(o => Ob.Out.bytes([72, 129, 236], o), o => Ob.Out.u32(U32.shln(slots, 3n), o), pure.bytes([72, 129, 236]), pure.u32(U32.shln(slots, 3n))),
    pure.then(o => Ob.X.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n), o), o => Ob.Out.bytes([76, 41, 220], o),
      pure.imm64(Ob.R.r11(), U32.shln(slots, 3n), U32.shrn(slots, 29n)), pure.bytes([76, 41, 220])))

def pure.prologue(+p: U32, +ctx: Ob.Ctx) -> Pure(o => Ob.Out.prologue(p, ctx, o)):
  pure.then(o => Ob.Out.bytes([85, 72, 137, 229], o),
    o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, Ob.Frame.sub(Ob.Frame.slots(ctx), o))),
    pure.bytes([85, 72, 137, 229]),
    pure.then(o => Ob.Frame.sub(Ob.Frame.slots(ctx), o),
      o => Ob.Prologue.over(p, Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o)),
      pure.frame_sub(Ob.Frame.slots(ctx)),
      pure.then(o => Ob.Prologue.regs(U32.to_nat(U32.min(p, 8)), 0, o), o => Ob.Prologue.over(p, o),
        pure.prologue_regs(U32.to_nat(U32.min(p, 8)), 0), pure.prologue_over(p))))

def pure.jmp(+off: Nat) -> Pure(o => Ob.Out.jmp(off, o)):
  pure.if(Ob.Jmp.short(off),
    o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.byte(233, o1)),
    o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o1))),
    pure.then(o => Ob.Out.byte(233, o), o => Ob.Out.u32(U32.from_nat(off), o), pure.byte(233), pure.u32(U32.from_nat(off))),
    pure.then(o => Ob.Out.bytes([76, 141, 29, 16, 0, 0, 0], o),
      o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
      pure.bytes([76, 141, 29, 16, 0, 0, 0]),
      pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
        pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), pure.bytes([73, 1, 219, 65, 255, 227]))))

def pure.je(+off: Nat) -> Pure(o => Ob.Out.je(off, o)):
  pure.if(Ob.Jmp.short(off),
    o1 => Ob.Out.u32(U32.from_nat(off), Ob.Out.bytes([15, 132], o1)),
    o1 => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o1))),
    pure.then(o => Ob.Out.bytes([15, 132], o), o => Ob.Out.u32(U32.from_nat(off), o), pure.bytes([15, 132]), pure.u32(U32.from_nat(off))),
    pure.then(o => Ob.Out.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0], o),
      o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o)),
      pure.bytes([117, 23, 76, 141, 29, 16, 0, 0, 0]),
      pure.then(o => Ob.X.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off), o), o => Ob.Out.bytes([73, 1, 219, 65, 255, 227], o),
        pure.imm64(Ob.R.rbx(), U32.from_nat(off), Ob.Nat.hi32(off)), pure.bytes([73, 1, 219, 65, 255, 227]))))

def pure.load.lt(+off: U32, +ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
        pure.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off), pure.store_slot(ctx, a, Ob.R.r11()))))

def pure.load.ge(+off: U32, +ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o),
      o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, o)))),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.X.imm32(Ob.R.rbx(), off, o),
        o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o))),
        pure.imm32(Ob.R.rbx(), off),
        pure.then(o => Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o),
          o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, o)),
          pure.rr64(1, Ob.R.r11(), Ob.R.rbx()),
          pure.then(o => Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
            pure.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0), pure.store_slot(ctx, a, Ob.R.r11()))))))

def pure.load(+off: U32, +ctx: Ob.Ctx, +a: U32) -> Pure(o => Ob.Emit.load(off, ctx, a, o)):
  pure.if(U32.is_lt(off, 2147483648),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), 0, Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))))),
    pure.load.lt(off, ctx, a), pure.load.ge(off, ctx, a))

def pure.store.lt(+off: U32, +ctx: Ob.Ctx, +a: U32, +b: U32) ->
  Pure(o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rbx(), o), o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), o),
        pure.load_slot(ctx, b, Ob.R.rbx()), pure.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx()))))

def pure.store.ge(+off: U32, +ctx: Ob.Ctx, +a: U32, +b: U32) ->
  Pure(o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o),
      o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, o)))),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.X.imm32(Ob.R.rbx(), off, o),
        o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o))),
        pure.imm32(Ob.R.rbx(), off),
        pure.then(o => Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), o),
          o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), o)),
          pure.rr64(1, Ob.R.r11(), Ob.R.rbx()),
          pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rbx(), o), o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), o),
            pure.load_slot(ctx, b, Ob.R.rbx()), pure.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx()))))))

def pure.store(+off: U32, +ctx: Ob.Ctx, +a: U32, +b: U32) -> Pure(o => Ob.Emit.store(off, ctx, a, b, o)):
  pure.if(U32.is_lt(off, 2147483648),
    o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
    o => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.rr64(1, Ob.R.r11(), Ob.R.rbx(), Ob.X.imm32(Ob.R.rbx(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))))),
    pure.store.lt(off, ctx, a, b), pure.store.ge(off, ctx, a, b))

def pure.load8(+ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.X.load8_r11(o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
        pure.bytes([79, 15, 182, 28, 28]), pure.store_slot(ctx, a, Ob.R.r11()))))

def pure.store8(+ctx: Ob.Ctx, +a: U32, +b: U32) ->
  Pure(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rbx(), o), o => Ob.X.store8_r11_bl(o),
        pure.load_slot(ctx, b, Ob.R.rbx()), pure.bytes([67, 136, 28, 28]))))

def pure.grow(+ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o)),
    pure.load_slot(ctx, a, Ob.R.rbx()),
    pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
      pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96]), pure.store_slot(ctx, a, Ob.R.rbx())))

def pure.flat_load(+ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, o), o => Ob.Store.slot(ctx, a, Ob.R.r11(), o),
        pure.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0), pure.store_slot(ctx, a, Ob.R.r11()))))

def pure.flat_store(+ctx: Ob.Ctx, +a: U32, +b: U32) ->
  Pure(o => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.r11(), o),
    o => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o))),
    pure.load_slot(ctx, a, Ob.R.r11()),
    pure.then(o => Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), o), o => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), o)),
      pure.mov32(Ob.R.r11(), Ob.R.r11()),
      pure.then(o => Ob.Load.slot(ctx, b, Ob.R.rbx(), o), o => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), o),
        pure.load_slot(ctx, b, Ob.R.rbx()), pure.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx()))))

def pure.flat_grow(+ctx: Ob.Ctx, +a: U32) ->
  Pure(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))):
  pure.then(o => Ob.Load.slot(ctx, a, Ob.R.rbx(), o),
    o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o)),
    pure.load_slot(ctx, a, Ob.R.rbx()),
    pure.then(o => Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], o), o => Ob.Store.slot(ctx, a, Ob.R.rbx(), o),
      pure.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104]), pure.store_slot(ctx, a, Ob.R.rbx())))

def pure.if_test(+ctx: Ob.Ctx, +d0: U32) ->
  Pure(o => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))):
  pure.then(o => Ob.Load.slot(ctx, d0, Ob.R.r11(), o), o => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), o),
    pure.load_slot(ctx, d0, Ob.R.r11()), pure.rr32(133, Ob.R.r11(), Ob.R.r11()))

# Direct x86-64 emitter (resolved via Nu.Nums)
# --------------------------------------------

def Push.bytes.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Bs() -> Bs(), r: Bs()) -> Bs():
  match in_reg:
    case True{}:
      f(Ob.Slot.reg(d), r)
    case False{}:
      f(Ob.R.r11(), Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), r))

def Push.bytes(+ctx: Ob.Ctx, +d: U32, f: U32 -> Bs() -> Bs(), r: Bs()) -> Bs():
  Push.bytes.if(U32.is_lt(d, 8), ctx, d, f, r)

def Jump.fn.bytes(f: Nt.Fn, +n: Nu.Nums, r: Bs()) -> Bs():
  match f:
    case Nt.Fn.rt{u}:
      Pure.bytes(o => Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o), r)
    case Nt.Fn.def{s, k, u}:
      By.Put(65, By.Put(187, Ob.Four(Nu.Fun(n, s, k, u), r)))

def Code.bytes(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +n: Nu.Nums, r: Bs()) -> Bs():
  match xs:
    case Nil{}:
      r
    case Con{Em.Instr.op{+op}, rest}:
      Pure.bytes(o => Ob.Emit.op(op, ctx, d, o), Code.bytes(rest, ctx, Ob.Op.next_d(op, d), n, r))
    case Con{Em.Instr.i64{hi, lo}, rest}:
      Pure.bytes(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), o), Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.mask{m}, rest}:
      Pure.bytes(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), o), Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.i32{x}, rest}:
      Pure.bytes(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), o), Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.ctor{k, flags, lo}, rest}:
      Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.kind{k}, rest}:
      Push.bytes(ctx, d, +r0 => s => Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), s))),
        Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.lab{k}, rest}:
      Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(Em.Hi(Em.Kind.lab(), Em.Flag.data()), s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.ref{hi, s0, k, u}, rest}:
      Push.bytes(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.get{i}, rest}:
      Pure.bytes(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), o), Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.set{i}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.local(ctx, a, i, o), Code.bytes(rest, ctx, a, n, r))
    case Con{Em.Instr.tee{i}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.local(ctx, a, i, o), Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.reg{i}, rest}:
      Pure.bytes(o => Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), o), Code.bytes(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.reg_set{i}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.reg(ctx, a, i, o), Code.bytes(rest, ctx, a, n, r))
    case Con{Em.Instr.load{off}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Emit.load(off, ctx, a, o), Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.store{off}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Pure.bytes(o => Ob.Emit.store(off, ctx, a, b, o), Code.bytes(rest, ctx, a, n, r))
    case Con{Em.Instr.load8{}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
        Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.store8{}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Pure.bytes(o => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
        Code.bytes(rest, ctx, a, n, r))
    case Con{Em.Instr.grow{}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.flat_load{}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
        Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.flat_store{}, rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      Pure.bytes(o => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o)))),
        Code.bytes(rest, ctx, a, n, r))
    case Con{Em.Instr.flat_grow{}, rest}:
      +a = U32.sub(d, 1)
      Pure.bytes(o => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o))),
        Code.bytes(rest, ctx, d, n, r))
    case Con{Em.Instr.call{u, +k}, rest}:
      Pure.bytes(o => Ob.Emit.call(u, k, ctx, d, o), Code.bytes(rest, ctx, U32.inc(U32.sub(d, k)), n, r))
    case Con{Em.Instr.jump{f, +k}, rest}:
      +base = U32.sub(d, k)
      Pure.bytes(o => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o)),
        Jump.fn.bytes(f, n, Pure.bytes(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o),
          Code.bytes(rest, ctx, 0, n, r))))
    case Con{Em.Instr.goto{t}, rest}:
      Pure.bytes(o => Ob.Emit.goto(t, ctx, d, o), Code.bytes(rest, ctx, 0, n, r))
    case Con{Em.Instr.if{+a, +b}, rest}:
      +d0 = U32.sub(d, 1)
      +sa = List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{}))
      +sb = List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{}))
      Pure.bytes(o => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o)),
        Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o),
          Code.bytes(a, ctx, d0, n, Pure.bytes(o => Ob.Out.jmp(sb, o), Code.bytes(b, ctx, d0, n, Code.bytes(rest, ctx, d, n, r))))))
    case Con{Em.Instr.when{+a}, rest}:
      +d0 = U32.sub(d, 1)
      +sa = List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{}))
      Pure.bytes(o => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o)),
        Pure.bytes(o => Ob.Out.je(sa, o), Code.bytes(a, ctx, d0, n, Code.bytes(rest, ctx, d0, n, r))))

def Body.t_out(b: Em.Body) -> U32:
  match b:
    case Em.Body{+t, _, +xs}:
      +st = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
      Ob.If.u32(U32.is_lt(Ob.Depth.ps(st), 2147483648), u => t, u => 4294967295)

def Body.bytes(b: Em.Body, +n: Nu.Nums, r: Bs()) -> Bs():
  match b:
    case Em.Body{+t, ls, +xs}:
      +p = Ob.Body.arity(t)
      +m = Ob.Locals.total(p, ls)
      +st = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
      +ctx = {Ob.Ctx{m, Ob.Spills.of(Ob.Depth.peak(st))} : Ob.Ctx}
      Pure.bytes(o => Ob.Out.prologue(p, ctx, o), Code.bytes(xs, ctx, 0, n, Pure.bytes(o => Ob.X.epilogue(o), r)))

def Piece.bytes(+b: Em.Body, +n: Nu.Nums, r: Bs()) -> Bs():
  +size = List.length(&2, Word(8n), Body.bytes(b, n, Nil{}))
  Ob.Four(U32.from_nat(size), Ob.Four(Ob.Nat.hi32(size), Ob.Four(Body.t_out(b), Ob.Four(0, Body.bytes(b, n, r)))))

# Tables monotonicity & resolution (self-contained, no WASM deps)
# ---------------------------------------------------------------

def Owns(t: Ob.Tables) -> Data:
  match t:
    case Ob.Tables{ls, cs, vs, ts}:
      K.P2(Tb.Fine(ls), K.P2(Tb.Fine(cs), K.P2(Tb.Fine(vs), Tb.Fine(ts))))

def Subs(t: Ob.Tables, u: Ob.Tables) -> Data:
  match t u:
    case Ob.Tables{ls, cs, vs, ts} Ob.Tables{ls2, cs2, vs2, ts2}:
      K.P2(Tb.Sub(ls, ls2), K.P2(Tb.Sub(cs, cs2), K.P2(Tb.Sub(vs, vs2), Tb.Sub(ts, ts2))))

def subs.refl(t: Ob.Tables) -> Subs(t, t):
  match t:
    case Ob.Tables{ls, cs, vs, ts}:
      (Tb.sub.refl(ls), (Tb.sub.refl(cs), (Tb.sub.refl(vs), Tb.sub.refl(ts))))

def subs.trans(t: Ob.Tables, u: Ob.Tables, v: Ob.Tables, p: Subs(t, u), q: Subs(u, v)) -> Subs(t, v):
  match t u v:
    case Ob.Tables{l1, c1, v1, t1} Ob.Tables{l2, c2, v2, t2} Ob.Tables{l3, c3, v3, t3}:
      (pl, pr) = p
      (pc, ps) = pr
      (pv, pt) = ps
      (ql, qr) = q
      (qc, qs) = qr
      (qv, qt) = qs
      (Tb.sub.trans(l1, l2, l3, pl, ql), (Tb.sub.trans(c1, c2, c3, pc, qc), (Tb.sub.trans(v1, v2, v3, pv, qv), Tb.sub.trans(t1, t2, t3, pt, qt))))

def Fwd(-a: Ob.Out, -b: Ob.Out) -> Data:
  K.P2(Owns(Ot.tabs(b)), Subs(Ot.tabs(a), Ot.tabs(b)))

def fwd.refl(+o: Ob.Out, w: Owns(Ot.tabs(o))) -> Fwd(o, o):
  (w, subs.refl(Ot.tabs(o)))

def fwd.trans(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, p: Fwd(a, b), q: Fwd(b, c)) -> Fwd(a, c):
  (_, s1) = p
  (w, s2) = q
  (w, subs.trans(Ot.tabs(a), Ot.tabs(b), Ot.tabs(c), s1, s2))

def fwd.pure(+o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out, pa: Pure.at(o, o2, e2), w: Owns(Ot.tabs(o))) -> Fwd(o, o2):
  +et = pure_at.tabs(o, o2, e2, pa)
  %Equal.sym(Ob.Tables, Ot.tabs(o2), Ot.tabs(o), et) : K.P2(Owns(_), Subs(Ot.tabs(o), _))
  (w, subs.refl(Ot.tabs(o)))

def label.fwd(a: Ob.Added, -t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: Ob.Seq, -z: Nat, o1: Tb.Fine(cs), o2: Tb.Fine(vs), o3: Tb.Fine(ts), h: Tb.Added(t0, k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{t0, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, f0), m, w, ps, z)):
  match a:
    case Ob.Added{_, _}:
      (f, r) = h
      (s, _) = r
      ((f, (o1, (o2, o3))), (s, (Tb.sub.refl(cs), (Tb.sub.refl(vs), Tb.sub.refl(ts)))))

def Tables.set(s: Nt.Side, x: Tb.Tab(), ls: Tb.Tab(), cs: Tb.Tab(), vs: Tb.Tab(), ts: Tb.Tab()) -> Ob.Tables:
  match s:
    case Nt.Side.call{}:
      Ob.Tables{ls, x, vs, ts}
    case Nt.Side.value{}:
      Ob.Tables{ls, cs, x, ts}
    case Nt.Side.tree{}:
      Ob.Tables{ls, cs, vs, x}

def side.fwd(s: Nt.Side, a: Ob.Added, +ls: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: Ob.Seq, -z: Nat,
  o: Owns(Ob.Tables{ls, cs, vs, ts}), h: Tb.Added(Nu.Tables.side(s, Ob.Tables{ls, cs, vs, ts}), k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Tables.set(s, x, ls, cs, vs, ts), f0), m, w, ps, z)):
  match s a:
    case Nt.Side.call{} Ob.Added{_, _}:
      (o0, (_, (o2, o3))) = o
      (f, (sb, _)) = h
      ((o0, (f, (o2, o3))), (Tb.sub.refl(ls), (sb, (Tb.sub.refl(vs), Tb.sub.refl(ts)))))
    case Nt.Side.value{} Ob.Added{_, _}:
      (o0, (o1, (_, o3))) = o
      (f, (sb, _)) = h
      ((o0, (o1, (f, o3))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (sb, Tb.sub.refl(ts)))))
    case Nt.Side.tree{} Ob.Added{_, _}:
      (o0, (o1, (o2, _))) = o
      (f, (sb, _)) = h
      ((o0, (o1, (o2, f))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (Tb.sub.refl(vs), sb))))

def label.num(+p: Ob.Place, +u: Tb.Tab(), -cs: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), +k: Tb.Key(), +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(),
  a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>}, g: Subs(Ob.Tables{u, cs, vs, ts}, Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  {Ob.Rows.kind(p, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Lab(n, k) : U32}:
  (x, _) = g
  (d, _) = o
  Nu.kind(p, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tl, p, k, x, a))

def side.num(s: Nt.Side, +p: Ob.Place, +u: Tb.Tab(), -ls: Tb.Tab(), -cs: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(),
  a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>},
  g: Subs(Tables.set(s, u, ls, cs, vs, ts), Ob.Tables{tl, tc, tv, tt}),
  o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  {Ob.Rows.fn(s, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Fun(n, s, k, y) : U32}:
  match s:
    case Nt.Side.call{}:
      (_, (x, _)) = g
      (_, (d, _)) = o
      Nu.fn(Nt.Side.call{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tc, p, k, x, a))
    case Nt.Side.value{}:
      (_, (_, (x, _))) = g
      (_, (_, (d, _))) = o
      Nu.fn(Nt.Side.value{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tv, p, k, x, a))
    case Nt.Side.tree{}:
      (_, (_, (_, x))) = g
      (_, (_, (_, d))) = o
      Nu.fn(Nt.Side.tree{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tt, p, k, x, a))

# Equivalence of Out.code and Code.bytes
# --------------------------------------

def added.wait_ok(a: Ob.Added, -g: Tb.Tab() -> Ob.Tables, -f: Ob.Place -> Ob.Part, -m: Nat, -w0: U32, -ps: Ob.Seq, -z: Nat) ->
  Wait.ok(Ob.Out.part(Ob.Added.named(a, g, f), m, w0, ps, z)):
  match a:
    case Ob.Added{_, _}:
      Unit{}

def cat.wait_ok(a: Ob.Out, b: Ob.Out) -> Wait.ok(Ob.Out.cat(a, b)):
  match a b:
    case Ob.Out{_, _, _, _, _} Ob.Out{_, _, _, _, _}:
      Unit{}

def out.label.fwd(+k: Tb.Key(), f: Ob.Place -> Ob.Part, o: Ob.Out, w: Owns(Ot.tabs(o))) ->
  K.P2(Wait.ok(Ob.Out.label(k, f, o)), Fwd(o, Ob.Out.label(k, f, o))):
  match o:
    case Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (o0, (o1, (o2, o3))) = w
      +ha = Tb.add(ls, k, o0)
      +a = Ob.Table.add(k, ls)
      (added.wait_ok(a, x => Ob.Tables{x, cs, vs, ts}, f, m, w0, ps, z),
       label.fwd(a, ls, cs, vs, ts, k, f, m, w0, ps, z, o1, o2, o3, ha))

def out.def.fwd(s: Nt.Side, +k: Tb.Key(), f: Ob.Place -> Ob.Part, o: Ob.Out, +w: Owns(Ot.tabs(o))) ->
  K.P2(Wait.ok(Ob.Out.def(s, k, f, o)), Fwd(o, Ob.Out.def(s, k, f, o))):
  match s o:
    case Nt.Side.call{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (+o1, _)) = w
      +ha = Tb.add(cs, k, o1)
      +a = Ob.Table.add(k, cs)
      (added.wait_ok(a, x => Ob.Tables{ls, x, vs, ts}, f, m, w0, ps, z),
       side.fwd(Nt.Side.call{}, a, ls, cs, vs, ts, k, f, m, w0, ps, z, w, ha))
    case Nt.Side.value{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (_, (+o2, _))) = w
      +ha = Tb.add(vs, k, o2)
      +a = Ob.Table.add(k, vs)
      (added.wait_ok(a, x => Ob.Tables{ls, cs, x, ts}, f, m, w0, ps, z),
       side.fwd(Nt.Side.value{}, a, ls, cs, vs, ts, k, f, m, w0, ps, z, w, ha))
    case Nt.Side.tree{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (_, (_, +o3))) = w
      +ha = Tb.add(ts, k, o3)
      +a = Ob.Table.add(k, ts)
      (added.wait_ok(a, x => Ob.Tables{ls, cs, vs, x}, f, m, w0, ps, z),
       side.fwd(Nt.Side.tree{}, a, ls, cs, vs, ts, k, f, m, w0, ps, z, w, ha))

def part.label.bytes(a: Ob.Added, +t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), f: Ob.Place -> Ob.Part,
  +m: Nat, +w0: U32, +ps: Ob.Seq, +z: Nat, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), +s: Bs(),
  ha: Tb.Added(t0, k, a),
  sub: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, f), m, w0, ps, z)), t),
  ow: Owns(t),
  ef: @+p: Ob.Place -> ({Ob.Rows.kind(p, Nu.Rows(n, t)) == Nu.Lab(n, k) : U32} -> {Part.bytes(f(p), Nu.Rows(n, t), r) == s : Bs()})) ->
  {Out.bytes(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, f), m, w0, ps, z), Nu.Rows(n, t), r) == Out.bytes(Ob.Out{m, w0, ps, z, Ob.Tables{t0, cs, vs, ts}}, Nu.Rows(n, t), s) : Bs()}:
  match a t:
    case Ob.Added{+u, +p} Ob.Tables{+tl, +tc, +tv, +tt}:
      (_, (_, at)) = ha
      +eqk = label.num(p, u, cs, vs, ts, k, n, tl, tc, tv, tt, at, sub, ow)
      +ep = ef(p, eqk)
      Equal.trans(Bs(),
        Ob.Parts.bytes(Con{f(p), Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{})}, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), r),
        Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), Part.bytes(f(p), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), r)),
        Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), s),
        parts.con(f(p), Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), r),
        Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), x),
          Part.bytes(f(p), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), r), s, ep))

def out.label.bytes(+k: Tb.Key(), f: Ob.Place -> Ob.Part, o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), +s: Bs(),
  w: Owns(Ot.tabs(o)), sub: Subs(Ot.tabs(Ob.Out.label(k, f, o)), t), ow: Owns(t),
  ef: @+p: Ob.Place -> ({Ob.Rows.kind(p, Nu.Rows(n, t)) == Nu.Lab(n, k) : U32} -> {Part.bytes(f(p), Nu.Rows(n, t), r) == s : Bs()})) ->
  {Out.bytes(Ob.Out.label(k, f, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), s) : Bs()}:
  match o:
    case Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (o0, _) = w
      part.label.bytes(Ob.Table.add(k, ls), ls, cs, vs, ts, k, f, m, w0, ps, z, n, t, r, s, Tb.add(ls, k, o0), sub, ow, ef)

def part.def.bytes(side: Nt.Side, a: Ob.Added, +ls: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +y: Nat,
  +m: Nat, +w0: U32, +ps: Ob.Seq, +z: Nat, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(),
  ha: Tb.Added(Nu.Tables.side(side, Ob.Tables{ls, cs, vs, ts}), k, a),
  sub: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Tables.set(side, x, ls, cs, vs, ts), p => Ob.Part.fn{side, p, y}), m, w0, ps, z)), t),
  ow: Owns(t)) ->
  {Out.bytes(Ob.Out.part(Ob.Added.named(a, x => Tables.set(side, x, ls, cs, vs, ts), p => Ob.Part.fn{side, p, y}), m, w0, ps, z), Nu.Rows(n, t), r) ==
   Out.bytes(Ob.Out{m, w0, ps, z, Ob.Tables{ls, cs, vs, ts}}, Nu.Rows(n, t), Ob.Four(Nu.Fun(n, side, k, y), r)) : Bs()}:
  match side a t:
    case Nt.Side.call{} Ob.Added{+u, +p} Ob.Tables{+tl, +tc, +tv, +tt}:
      (_, (_, at)) = ha
      +eqf = side.num(Nt.Side.call{}, p, u, ls, cs, vs, ts, k, y, n, tl, tc, tv, tt, at, sub, ow)
      Equal.cong(U32, Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), Ob.Four(x, r)),
        Ob.Rows.fn(Nt.Side.call{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.call{}, k, y), eqf)
    case Nt.Side.value{} Ob.Added{+u, +p} Ob.Tables{+tl, +tc, +tv, +tt}:
      (_, (_, at)) = ha
      +eqf = side.num(Nt.Side.value{}, p, u, ls, cs, vs, ts, k, y, n, tl, tc, tv, tt, at, sub, ow)
      Equal.cong(U32, Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), Ob.Four(x, r)),
        Ob.Rows.fn(Nt.Side.value{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.value{}, k, y), eqf)
    case Nt.Side.tree{} Ob.Added{+u, +p} Ob.Tables{+tl, +tc, +tv, +tt}:
      (_, (_, at)) = ha
      +eqf = side.num(Nt.Side.tree{}, p, u, ls, cs, vs, ts, k, y, n, tl, tc, tv, tt, at, sub, ow)
      Equal.cong(U32, Bs(), x => Ob.Parts.bytes(Ob.Seq.flat(Ob.Wait.seq(m, w0, ps), Nil{}), Nu.Rows(n, Ob.Tables{tl, tc, tv, tt}), Ob.Four(x, r)),
        Ob.Rows.fn(Nt.Side.tree{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.tree{}, k, y), eqf)

def out.def.bytes(side: Nt.Side, +k: Tb.Key(), +y: Nat, o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(),
  w: Owns(Ot.tabs(o)), sub: Subs(Ot.tabs(Ob.Out.def(side, k, p => Ob.Part.fn{side, p, y}, o)), t), ow: Owns(t)) ->
  {Out.bytes(Ob.Out.def(side, k, p => Ob.Part.fn{side, p, y}, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Ob.Four(Nu.Fun(n, side, k, y), r)) : Bs()}:
  match side o:
    case Nt.Side.call{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (o1, _)) = w
      part.def.bytes(Nt.Side.call{}, Ob.Table.add(k, cs), ls, cs, vs, ts, k, y, m, w0, ps, z, n, t, r, Tb.add(cs, k, o1), sub, ow)
    case Nt.Side.value{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (_, (o2, _))) = w
      part.def.bytes(Nt.Side.value{}, Ob.Table.add(k, vs), ls, cs, vs, ts, k, y, m, w0, ps, z, n, t, r, Tb.add(vs, k, o2), sub, ow)
    case Nt.Side.tree{} Ob.Out{+m, +w0, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (_, (_, (_, o3))) = w
      part.def.bytes(Nt.Side.tree{}, Ob.Table.add(k, ts), ls, cs, vs, ts, k, y, m, w0, ps, z, n, t, r, Tb.add(ts, k, o3), sub, ow)

# Push.with combinator for named emitters
def push_with.fwd.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out,
  hf: @+r: U32 -> K.P2(Wait.ok(f(r, o)), Fwd(o, f(r, o)))) ->
  K.P2(Wait.ok(Ob.Push.with.if(in_reg, ctx, d, f, o)), Fwd(o, Ob.Push.with.if(in_reg, ctx, d, f, o))):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      +h1 = hf(Ob.R.r11())
      +ok1 = K.p2.fst(Wait.ok(o1), Fwd(o, o1), h1)
      +fw1 = K.p2.snd(Wait.ok(o1), Fwd(o, o1), h1)
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
      +ps = pure.at(o2 => Ob.Store.slot(ctx, d, Ob.R.r11(), o2), pure.store_slot(ctx, d, Ob.R.r11()), pure.store_slot(ctx, d, Ob.R.r11()), o1, ok1, {==})
      +ok2 = pure_at.wait_ok(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Ob.Store.slot(ctx, d, Ob.R.r11(), Out.empty()), ps)
      (ok2, fwd.trans(o, o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), fw1, fwd.pure(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Ob.Store.slot(ctx, d, Ob.R.r11(), Out.empty()), ps, w1)))

def push_with.fwd(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out,
  hf: @+r: U32 -> K.P2(Wait.ok(f(r, o)), Fwd(o, f(r, o)))) ->
  K.P2(Wait.ok(Ob.Push.with(ctx, d, f, o)), Fwd(o, Ob.Push.with(ctx, d, f, o))):
  push_with.fwd.if(U32.is_lt(d, 8), ctx, d, f, o, hf)

def push_with.bytes.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, g: U32 -> Bs() -> Bs(), +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(),
  hf: @+reg: U32 -> @+s: Bs() -> (Subs(Ot.tabs(f(reg, o)), t) -> {Out.bytes(f(reg, o), Nu.Rows(n, t), s) == Out.bytes(o, Nu.Rows(n, t), g(reg, s)) : Bs()}),
  okf: @+reg: U32 -> Wait.ok(f(reg, o)),
  sub: Subs(Ot.tabs(Ob.Push.with.if(in_reg, ctx, d, f, o)), t)) ->
  {Out.bytes(Ob.Push.with.if(in_reg, ctx, d, f, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Push.bytes.if(in_reg, ctx, d, g, r)) : Bs()}:
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d), r, sub)
    case False{}:
      +o1 = f(Ob.R.r11(), o)
      +ps = pure.at(o2 => Ob.Store.slot(ctx, d, Ob.R.r11(), o2), pure.store_slot(ctx, d, Ob.R.r11()), pure.store_slot(ctx, d, Ob.R.r11()), o1, okf(Ob.R.r11()), {==})
      +et = pure_at.tabs(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Ob.Store.slot(ctx, d, Ob.R.r11(), Out.empty()), ps)
      +es = pure_at.bytes(o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Ob.Store.slot(ctx, d, Ob.R.r11(), Out.empty()), Nu.Rows(n, t), r, ps)
      +sub1 = {(%et : Subs(_, t); sub) : Subs(Ot.tabs(o1), t)}
      Equal.trans(Bs(),
        Out.bytes(Ob.Store.slot(ctx, d, Ob.R.r11(), o1), Nu.Rows(n, t), r),
        Out.bytes(o1, Nu.Rows(n, t), Pure.bytes(o2 => Ob.Store.slot(ctx, d, Ob.R.r11(), o2), r)),
        Out.bytes(o, Nu.Rows(n, t), g(Ob.R.r11(), Pure.bytes(o2 => Ob.Store.slot(ctx, d, Ob.R.r11(), o2), r))),
        es, hf(Ob.R.r11(), Pure.bytes(o2 => Ob.Store.slot(ctx, d, Ob.R.r11(), o2), r), sub1))

def push_with.bytes(+ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, g: U32 -> Bs() -> Bs(), +o: Ob.Out, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(),
  hf: @+reg: U32 -> @+s: Bs() -> (Subs(Ot.tabs(f(reg, o)), t) -> {Out.bytes(f(reg, o), Nu.Rows(n, t), s) == Out.bytes(o, Nu.Rows(n, t), g(reg, s)) : Bs()}),
  okf: @+reg: U32 -> Wait.ok(f(reg, o)),
  sub: Subs(Ot.tabs(Ob.Push.with(ctx, d, f, o)), t)) ->
  {Out.bytes(Ob.Push.with(ctx, d, f, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Push.bytes(ctx, d, g, r)) : Bs()}:
  push_with.bytes.if(U32.is_lt(d, 8), ctx, d, f, g, o, n, t, r, hf, okf, sub)

# Joint invariant for Out.code: Wait.ok + Fwd + bytes resolution
def Code.ok(+xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Type:
  Ot.T2(Wait.ok(Ob.Out.code(xs, ctx, d, o)),
    Ot.T2(Fwd(o, Ob.Out.code(xs, ctx, d, o)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.code(xs, ctx, d, o)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.code(xs, ctx, d, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Code.bytes(xs, ctx, d, n, r)) : Bs()})))

def step.pure(+o1: Ob.Out, +e1: Ob.Out, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32, +o: Ob.Out,
  +pa: Pure.at(o, o1, e1),
  w: Owns(Ot.tabs(o)),
  hrest: Code.ok(rest, ctx, d2, o1)) ->
  Ot.T2(Wait.ok(Ob.Out.code(rest, ctx, d2, o1)),
    Ot.T2(Fwd(o, Ob.Out.code(rest, ctx, d2, o1)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.code(rest, ctx, d2, o1)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.code(rest, ctx, d2, o1), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Out.bytes(e1, No.rows(), Code.bytes(rest, ctx, d2, n, r))) : Bs()}))):
  (ok2, (fw2, hb2)) = hrest
  (ok2, (fwd.trans(o, o1, Ob.Out.code(rest, ctx, d2, o1), fwd.pure(o, o1, e1, pa, w), fw2),
    +n => +t => +r => sub => ow =>
      +ef = pure_at.bytes(o, o1, e1, Nu.Rows(n, t), Code.bytes(rest, ctx, d2, n, r), pa)
      Equal.trans(Bs(),
        Out.bytes(Ob.Out.code(rest, ctx, d2, o1), Nu.Rows(n, t), r),
        Out.bytes(o1, Nu.Rows(n, t), Code.bytes(rest, ctx, d2, n, r)),
        Out.bytes(o, Nu.Rows(n, t), Out.bytes(e1, No.rows(), Code.bytes(rest, ctx, d2, n, r))),
        hb2(n, t, r, sub, ow), ef)))

def jump.fn.ok(f: Nt.Fn, +o: Ob.Out, +ok: Wait.ok(o), w: Owns(Ot.tabs(o))) ->
  Ot.T2(Wait.ok(Ob.Emit.jump.fn(f, o)),
    Ot.T2(Fwd(o, Ob.Emit.jump.fn(f, o)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Emit.jump.fn(f, o)), t) -> Owns(t) ->
        {Out.bytes(Ob.Emit.jump.fn(f, o), Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), Jump.fn.bytes(f, n, r)) : Bs()}))):
  match f:
    case Nt.Fn.rt{+u}:
      +p = pure.at(o1 => Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o1), pure.imm32(Ob.R.r11(), U32.from_nat(u)), pure.imm32(Ob.R.r11(), U32.from_nat(u)), o, ok, {==})
      +o1 = Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o)
      +e1 = Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), Out.empty())
      +ok1 = pure_at.wait_ok(o, o1, e1, p)
      (ok1, (fwd.pure(o, o1, e1, p, w),
        +n => +t => +r => sub => ow =>
          pure_at.bytes(o, o1, e1, Nu.Rows(n, t), r, p)))
    case Nt.Fn.def{+s, +k, +u}:
      +pb = pure.at(o0 => Ob.Out.bytes([65, 187], o0), pure.bytes([65, 187]), pure.bytes([65, 187]), o, ok, {==})
      +o1 = Ob.Out.bytes([65, 187], o)
      +e1_out = Ob.Out.bytes([65, 187], Out.empty())
      +fw1 = fwd.pure(o, o1, e1_out, pb, w)
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
      +hd = out.def.fwd(s, k, p => Ob.Part.fn{s, p, u}, o1, w1)
      +ok2 = K.p2.fst(Wait.ok(Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1)), Fwd(o1, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1)), hd)
      +fw2 = K.p2.snd(Wait.ok(Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1)), Fwd(o1, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1)), hd)
      (ok2, (fwd.trans(o, o1, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1), fw1, fw2),
        +n => +t => +r => sub => ow =>
          +e2 = out.def.bytes(s, k, u, o1, n, t, r, w1, sub, ow)
          +e1 = pure_at.bytes(o, o1, e1_out, Nu.Rows(n, t), Ob.Four(Nu.Fun(n, s, k, u), r), pb)
          +ep = pure.bytes.puts([65, 187], Ob.Four(Nu.Fun(n, s, k, u), r))
          Equal.trans(Bs(),
            Out.bytes(Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, o1), Nu.Rows(n, t), r),
            Out.bytes(o1, Nu.Rows(n, t), Ob.Four(Nu.Fun(n, s, k, u), r)),
            Out.bytes(o, Nu.Rows(n, t), By.Put(65, By.Put(187, Ob.Four(Nu.Fun(n, s, k, u), r)))),
            e2,
            Equal.trans(Bs(),
              Out.bytes(o1, Nu.Rows(n, t), Ob.Four(Nu.Fun(n, s, k, u), r)),
              Out.bytes(o, Nu.Rows(n, t), Pure.bytes(o0 => Ob.Out.bytes([65, 187], o0), Ob.Four(Nu.Fun(n, s, k, u), r))),
              Out.bytes(o, Nu.Rows(n, t), By.Put(65, By.Put(187, Ob.Four(Nu.Fun(n, s, k, u), r)))),
              e1, Equal.cong(Bs(), Bs(), x => Out.bytes(o, Nu.Rows(n, t), x),
                Pure.bytes(o0 => Ob.Out.bytes([65, 187], o0), Ob.Four(Nu.Fun(n, s, k, u), r)),
                By.Put(65, By.Put(187, Ob.Four(Nu.Fun(n, s, k, u), r))), ep)))))

def out.tables.eq(o: Ob.Out) -> {Ob.Out.tables(o) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def app.pure(+e: Ob.Out, +s0: Bs(), +s1: Bs(), +r: Bs(), hs: {s1 == K.app(Word(8n), s0, r) : Bs()}) ->
  {Out.bytes(e, No.rows(), s1) == K.app(Word(8n), Out.bytes(e, No.rows(), s0), r) : Bs()}:
  +e0 = Out.bytes(e, No.rows(), Nil{})
  Equal.trans(Bs(), Out.bytes(e, No.rows(), s1), Out.bytes(e, No.rows(), K.app(Word(8n), s0, r)), K.app(Word(8n), Out.bytes(e, No.rows(), s0), r),
    Equal.cong(Bs(), Bs(), x => Out.bytes(e, No.rows(), x), s1, K.app(Word(8n), s0, r), hs),
    Equal.trans(Bs(), Out.bytes(e, No.rows(), K.app(Word(8n), s0, r)), K.app(Word(8n), e0, K.app(Word(8n), s0, r)), K.app(Word(8n), Out.bytes(e, No.rows(), s0), r),
      out.bytes.app(e, No.rows(), K.app(Word(8n), s0, r)),
      Equal.trans(Bs(), K.app(Word(8n), e0, K.app(Word(8n), s0, r)), K.app(Word(8n), K.app(Word(8n), e0, s0), r), K.app(Word(8n), Out.bytes(e, No.rows(), s0), r),
        Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), e0, s0), r), K.app(Word(8n), e0, K.app(Word(8n), s0, r)), K.app.assoc(Word(8n), e0, s0, r)),
        Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), e0, s0), Out.bytes(e, No.rows(), s0),
          Equal.sym(Bs(), Out.bytes(e, No.rows(), s0), K.app(Word(8n), e0, s0), out.bytes.app(e, No.rows(), s0))))))

def app.push.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, -g: U32 -> Bs() -> Bs(), +s0: Bs(), +s1: Bs(), +r: Bs(),
  hg: @+reg: U32 -> @+a0: Bs() -> @+a1: Bs() -> ({a1 == K.app(Word(8n), a0, r) : Bs()} -> {g(reg, a1) == K.app(Word(8n), g(reg, a0), r) : Bs()}),
  hs: {s1 == K.app(Word(8n), s0, r) : Bs()}) ->
  {Push.bytes.if(in_reg, ctx, d, g, s1) == K.app(Word(8n), Push.bytes.if(in_reg, ctx, d, g, s0), r) : Bs()}:
  match in_reg:
    case True{}:
      hg(Ob.Slot.reg(d), s0, s1, hs)
    case False{}:
      hg(Ob.R.r11(), Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), s0), Pure.bytes(o => Ob.Store.slot(ctx, d, Ob.R.r11(), o), s1),
        app.pure(Ob.Store.slot(ctx, d, Ob.R.r11(), Out.empty()), s0, s1, r, hs))

def app.push(+ctx: Ob.Ctx, +d: U32, -g: U32 -> Bs() -> Bs(), +s0: Bs(), +s1: Bs(), +r: Bs(),
  hg: @+reg: U32 -> @+a0: Bs() -> @+a1: Bs() -> ({a1 == K.app(Word(8n), a0, r) : Bs()} -> {g(reg, a1) == K.app(Word(8n), g(reg, a0), r) : Bs()}),
  hs: {s1 == K.app(Word(8n), s0, r) : Bs()}) ->
  {Push.bytes(ctx, d, g, s1) == K.app(Word(8n), Push.bytes(ctx, d, g, s0), r) : Bs()}:
  app.push.if(U32.is_lt(d, 8), ctx, d, g, s0, s1, r, hg, hs)

def app.jump_fn(f: Nt.Fn, +n: Nu.Nums, +s0: Bs(), +s1: Bs(), +r: Bs(), hs: {s1 == K.app(Word(8n), s0, r) : Bs()}) ->
  {Jump.fn.bytes(f, n, s1) == K.app(Word(8n), Jump.fn.bytes(f, n, s0), r) : Bs()}:
  match f:
    case Nt.Fn.rt{+u}:
      app.pure(Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), Out.empty()), s0, s1, r, hs)
    case Nt.Fn.def{+s, +k, +u}:
      Equal.cong(Bs(), Bs(), x => By.Put(65, By.Put(187, Ob.Four(Nu.Fun(n, s, k, u), x))), s1, K.app(Word(8n), s0, r), hs)

def code.bytes.app(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +n: Nu.Nums, +r: Bs()) ->
  {Code.bytes(xs, ctx, d, n, r) == K.app(Word(8n), Code.bytes(xs, ctx, d, n, Nil{}), r) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Em.Instr.op{+op}, +rest}:
      app.pure(Ob.Emit.op(op, ctx, d, Out.empty()), Code.bytes(rest, ctx, Ob.Op.next_d(op, d), n, Nil{}), Code.bytes(rest, ctx, Ob.Op.next_d(op, d), n, r), r,
        code.bytes.app(rest, ctx, Ob.Op.next_d(op, d), n, r))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      app.pure(Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm(r0, hi, lo, o1), Out.empty()), Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.mask{+m}, +rest}:
      app.pure(Ob.Push.with(ctx, d, r0 => o1 => Ob.Emit.mask(m, r0, o1), Out.empty()), Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.i32{+x}, +rest}:
      app.pure(Ob.Push.with(ctx, d, r0 => o1 => Ob.X.imm32(r0, x, o1), Out.empty()), Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      app.push(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        +r0 => +a0 => +a1 => ha => Equal.cong(Bs(), Bs(), x => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), x)))), a1, K.app(Word(8n), a0, r), ha),
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.kind{+k}, +rest}:
      app.push(ctx, d, +r0 => s => Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), s))),
        Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        +r0 => +a0 => +a1 => ha => app.pure(Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), Out.empty()), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), a0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), a1)), r,
          Equal.cong(Bs(), Bs(), x => By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), x)), a1, K.app(Word(8n), a0, r), ha)),
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.lab{+k}, +rest}:
      app.push(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(Em.Hi(Em.Kind.lab(), Em.Flag.data()), s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        +r0 => +a0 => +a1 => ha => Equal.cong(Bs(), Bs(), x => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(Em.Hi(Em.Kind.lab(), Em.Flag.data()), x)))), a1, K.app(Word(8n), a0, r), ha),
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.ref{+hi, +s0, +k, +u}, +rest}:
      app.push(ctx, d, +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, s)))),
        Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        +r0 => +a0 => +a1 => ha => Equal.cong(Bs(), Bs(), x => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, x)))), a1, K.app(Word(8n), a0, r), ha),
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.get{+i}, +rest}:
      app.pure(Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o1), Out.empty()), Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.local(ctx, a, i, Out.empty()), Code.bytes(rest, ctx, a, n, Nil{}), Code.bytes(rest, ctx, a, n, r), r, code.bytes.app(rest, ctx, a, n, r))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.local(ctx, a, i, Out.empty()), Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.reg{+i}, +rest}:
      app.pure(Ob.Push.with(ctx, d, r0 => o1 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o1), Out.empty()), Code.bytes(rest, ctx, U32.inc(d), n, Nil{}), Code.bytes(rest, ctx, U32.inc(d), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(d), n, r))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.reg(ctx, a, i, Out.empty()), Code.bytes(rest, ctx, a, n, Nil{}), Code.bytes(rest, ctx, a, n, r), r, code.bytes.app(rest, ctx, a, n, r))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Emit.load(off, ctx, a, Out.empty()),
        Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      app.pure(Ob.Emit.store(off, ctx, a, b, Out.empty()),
        Code.bytes(rest, ctx, a, n, Nil{}), Code.bytes(rest, ctx, a, n, r), r, code.bytes.app(rest, ctx, a, n, r))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty())))),
        Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      app.pure(Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty())))),
        Code.bytes(rest, ctx, a, n, Nil{}), Code.bytes(rest, ctx, a, n, r), r, code.bytes.app(rest, ctx, a, n, r))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), Out.empty()))),
        Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty())))),
        Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      app.pure(Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty())))),
        Code.bytes(rest, ctx, a, n, Nil{}), Code.bytes(rest, ctx, a, n, r), r, code.bytes.app(rest, ctx, a, n, r))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      app.pure(Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), Out.empty()))),
        Code.bytes(rest, ctx, d, n, Nil{}), Code.bytes(rest, ctx, d, n, r), r, code.bytes.app(rest, ctx, d, n, r))
    case Con{Em.Instr.call{+u, +k}, +rest}:
      app.pure(Ob.Emit.call(u, k, ctx, d, Out.empty()), Code.bytes(rest, ctx, U32.inc(U32.sub(d, k)), n, Nil{}), Code.bytes(rest, ctx, U32.inc(U32.sub(d, k)), n, r), r,
        code.bytes.app(rest, ctx, U32.inc(U32.sub(d, k)), n, r))
    case Con{Em.Instr.jump{+f, +k}, +rest}:
      +base = U32.sub(d, k)
      +s0 = Pure.bytes(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o), Code.bytes(rest, ctx, 0, n, Nil{}))
      +s1 = Pure.bytes(o => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o), Code.bytes(rest, ctx, 0, n, r))
      +h1 = app.pure(Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], Out.empty()), Code.bytes(rest, ctx, 0, n, Nil{}), Code.bytes(rest, ctx, 0, n, r), r,
        code.bytes.app(rest, ctx, 0, n, r))
      app.pure(Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, Out.empty())), Jump.fn.bytes(f, n, s0), Jump.fn.bytes(f, n, s1), r,
        app.jump_fn(f, n, s0, s1, r, h1))
    case Con{Em.Instr.goto{+t}, +rest}:
      app.pure(Ob.Emit.goto(t, ctx, d, Out.empty()), Code.bytes(rest, ctx, 0, n, Nil{}), Code.bytes(rest, ctx, 0, n, r), r, code.bytes.app(rest, ctx, 0, n, r))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +sa = List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{}))
      +sb = List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{}))
      +r0 = Code.bytes(rest, ctx, d, n, Nil{})
      +r1 = Code.bytes(rest, ctx, d, n, r)
      +b0 = Code.bytes(b, ctx, d0, n, r0)
      +b1 = Code.bytes(b, ctx, d0, n, r1)
      +eb = Equal.trans(Bs(), b1, K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r1), K.app(Word(8n), b0, r),
        code.bytes.app(b, ctx, d0, n, r1),
        Equal.trans(Bs(), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r1), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app(Word(8n), b0, r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), x), r1, K.app(Word(8n), r0, r), code.bytes.app(rest, ctx, d, n, r)),
          Equal.trans(Bs(), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app(Word(8n), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r0), r), K.app(Word(8n), b0, r),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r0), r), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app.assoc(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r0, r)),
            Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r0), b0, Equal.sym(Bs(), b0, K.app(Word(8n), Code.bytes(b, ctx, d0, n, Nil{}), r0), code.bytes.app(b, ctx, d0, n, r0))))))
      +j0 = Pure.bytes(o => Ob.Out.jmp(sb, o), b0)
      +j1 = Pure.bytes(o => Ob.Out.jmp(sb, o), b1)
      +ej = app.pure(Ob.Out.jmp(sb, Out.empty()), b0, b1, r, eb)
      +a0 = Code.bytes(a, ctx, d0, n, j0)
      +a1 = Code.bytes(a, ctx, d0, n, j1)
      +ea = Equal.trans(Bs(), a1, K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j1), K.app(Word(8n), a0, r),
        code.bytes.app(a, ctx, d0, n, j1),
        Equal.trans(Bs(), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j1), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), j0, r)), K.app(Word(8n), a0, r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), x), j1, K.app(Word(8n), j0, r), ej),
          Equal.trans(Bs(), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), j0, r)), K.app(Word(8n), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j0), r), K.app(Word(8n), a0, r),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j0), r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), j0, r)), K.app.assoc(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j0, r)),
            Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j0), a0, Equal.sym(Bs(), a0, K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), j0), code.bytes.app(a, ctx, d0, n, j0))))))
      +eje = app.pure(Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), Out.empty()), a0, a1, r, ea)
      app.pure(Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), Out.empty())),
        Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), a0),
        Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), a1), r, eje)
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +sa = List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{}))
      +r0 = Code.bytes(rest, ctx, d0, n, Nil{})
      +r1 = Code.bytes(rest, ctx, d0, n, r)
      +a0 = Code.bytes(a, ctx, d0, n, r0)
      +a1 = Code.bytes(a, ctx, d0, n, r1)
      +ea = Equal.trans(Bs(), a1, K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r1), K.app(Word(8n), a0, r),
        code.bytes.app(a, ctx, d0, n, r1),
        Equal.trans(Bs(), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r1), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app(Word(8n), a0, r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), x), r1, K.app(Word(8n), r0, r), code.bytes.app(rest, ctx, d0, n, r)),
          Equal.trans(Bs(), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app(Word(8n), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r0), r), K.app(Word(8n), a0, r),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r0), r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), K.app(Word(8n), r0, r)), K.app.assoc(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r0, r)),
            Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r0), a0, Equal.sym(Bs(), a0, K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r0), code.bytes.app(a, ctx, d0, n, r0))))))
      +eje = app.pure(Ob.Out.je(sa, Out.empty()), a0, a1, r, ea)
      app.pure(Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), Out.empty())),
        Pure.bytes(o => Ob.Out.je(sa, o), a0), Pure.bytes(o => Ob.Out.je(sa, o), a1), r, eje)

def out.eq.r(+oa: Ob.Out, +a: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d0: U32, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(),
  e0: {Out.bytes(oa, Nu.Rows(n, t), Nil{}) == Code.bytes(a, ctx, d0, n, Nil{}) : Bs()}) ->
  {Out.bytes(oa, Nu.Rows(n, t), r) == Code.bytes(a, ctx, d0, n, r) : Bs()}:
  Equal.trans(Bs(), Out.bytes(oa, Nu.Rows(n, t), r), K.app(Word(8n), Out.bytes(oa, Nu.Rows(n, t), Nil{}), r), Code.bytes(a, ctx, d0, n, r),
    out.bytes.app(oa, Nu.Rows(n, t), r),
    Equal.trans(Bs(), K.app(Word(8n), Out.bytes(oa, Nu.Rows(n, t), Nil{}), r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r), Code.bytes(a, ctx, d0, n, r),
      Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), Out.bytes(oa, Nu.Rows(n, t), Nil{}), Code.bytes(a, ctx, d0, n, Nil{}), e0),
      Equal.sym(Bs(), Code.bytes(a, ctx, d0, n, r), K.app(Word(8n), Code.bytes(a, ctx, d0, n, Nil{}), r), code.bytes.app(a, ctx, d0, n, r))))

def if_join.ok(+o_t: Ob.Out, oa: Ob.Out, ob: Ob.Out,
  +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>,
  oka: Ot.Ok(oa), okb: Ot.Ok(ob),
  +ok_t: Wait.ok(o_t),
  fwa: Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, oa),
  fwb: Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}, ob),
  ha: @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(oa), t) -> Owns(t) ->
    {Out.bytes(oa, Nu.Rows(n, t), r) == Code.bytes(a, ctx, d0, n, r) : Bs()}),
  hb: @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(ob), t) -> Owns(t) ->
    {Out.bytes(ob, Nu.Rows(n, t), r) == Code.bytes(b, ctx, d0, n, r) : Bs()})) ->
  Ot.T2(Wait.ok(Ob.Out.if.join(o_t, oa, ob)),
    Ot.T2(Fwd(o_t, Ob.Out.if.join(o_t, oa, ob)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.if.join(o_t, oa, ob)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.if.join(o_t, oa, ob), Nu.Rows(n, t), r) ==
         Out.bytes(o_t, Nu.Rows(n, t),
           Pure.bytes(o => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o),
             Code.bytes(a, ctx, d0, n, Pure.bytes(o => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o),
               Code.bytes(b, ctx, d0, n, r))))) : Bs()}))):
  match oa ob:
    case Ob.Out{+na, +wa, +psa, +sa, +ta} Ob.Out{+nb, +wb, +psb, +sb, +tb}:
      +oa0 = {Ob.Out{na, wa, psa, sa, ta} : Ob.Out}
      +ob0 = {Ob.Out{nb, wb, psb, sb, tb} : Ob.Out}
      +o1 = Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t)
      +o2 = Ob.Out.cat(o1, oa0)
      +o3 = Ob.Out.jmp(sb, o2)
      +et_fin = Ot.cat.tabs(o3, ob0)
      +fwa0 = {(%out.tables.eq(o_t) : Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, _}, oa0); fwa) : K.P2(Owns(ta), Subs(Ot.tabs(o_t), ta))}
      +fwb0 = {fwb : K.P2(Owns(tb), Subs(ta, tb))}
      +s_ab = K.p2.snd(Owns(tb), Subs(ta, tb), fwb0)
      +wtb = K.p2.fst(Owns(tb), Subs(ta, tb), fwb0)
      +s_ta = K.p2.snd(Owns(ta), Subs(Ot.tabs(o_t), ta), fwa0)
      +fw_tb = {(wtb, subs.trans(Ot.tabs(o_t), ta, tb, s_ta, s_ab)) : K.P2(Owns(tb), Subs(Ot.tabs(o_t), tb))}
      +fw_tot = {(%Equal.sym(Ob.Tables, Ot.tabs(Ob.Out.cat(o3, ob0)), tb, et_fin) : K.P2(Owns(_), Subs(Ot.tabs(o_t), _)); fw_tb) : Fwd(o_t, Ob.Out.cat(o3, ob0))}
      +pjmp = pure.at(o => Ob.Out.jmp(sb, o), pure.jmp(sb), pure.jmp(sb), o2, cat.wait_ok(o1, oa0), {==})
      +pje = pure.at(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), pure.je(Nat.add(sa, Ob.Jmp.len(sb))), pure.je(Nat.add(sa, Ob.Jmp.len(sb))), o_t, ok_t, {==})
      (cat.wait_ok(o3, ob0), (fw_tot,
        +n => +t => +r => sub => +ow =>
          +sub_b = {(%et_fin : Subs(_, t); sub) : Subs(tb, t)}
          +sub_a = subs.trans(ta, tb, t, s_ab, sub_b)
          +ha0 = ha(n, t, Nil{}, sub_a, ow)
          +hb0 = hb(n, t, Nil{}, sub_b, ow)
          +esa = Equal.trans(Nat, sa, List.length(&2, Word(8n), Out.bytes(oa0, Nu.Rows(n, t), Nil{})),
            List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})),
            Equal.sym(Nat, List.length(&2, Word(8n), Out.bytes(oa0, Nu.Rows(n, t), Nil{})), sa, out.len.nil(oa0, Nu.Rows(n, t), oka)),
            Equal.cong(Bs(), Nat, x => List.length(&2, Word(8n), x), Out.bytes(oa0, Nu.Rows(n, t), Nil{}), Code.bytes(a, ctx, d0, n, Nil{}), ha0))
          +esb = Equal.trans(Nat, sb, List.length(&2, Word(8n), Out.bytes(ob0, Nu.Rows(n, t), Nil{})),
            List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})),
            Equal.sym(Nat, List.length(&2, Word(8n), Out.bytes(ob0, Nu.Rows(n, t), Nil{})), sb, out.len.nil(ob0, Nu.Rows(n, t), okb)),
            Equal.cong(Bs(), Nat, x => List.length(&2, Word(8n), x), Out.bytes(ob0, Nu.Rows(n, t), Nil{}), Code.bytes(b, ctx, d0, n, Nil{}), hb0))
          +r_b = Code.bytes(b, ctx, d0, n, r)
          +r_j = Pure.bytes(o => Ob.Out.jmp(sb, o), r_b)
          +r_a = Code.bytes(a, ctx, d0, n, r_j)
          +e_cat2 = out.cat.bytes(o3, ob0, Nu.Rows(n, t), r)
          +e_b = Equal.cong(Bs(), Bs(), x => Out.bytes(o3, Nu.Rows(n, t), x), Out.bytes(ob0, Nu.Rows(n, t), r), r_b, out.eq.r(ob0, b, ctx, d0, n, t, r, hb0))
          +e_jmp = pure_at.bytes(o2, o3, Ob.Out.jmp(sb, Out.empty()), Nu.Rows(n, t), r_b, pjmp)
          +e_cat1 = out.cat.bytes(o1, oa0, Nu.Rows(n, t), r_j)
          +e_a = Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Out.bytes(oa0, Nu.Rows(n, t), r_j), r_a, out.eq.r(oa0, a, ctx, d0, n, t, r_j, ha0))
          +e_je = pure_at.bytes(o_t, o1, Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), Out.empty()), Nu.Rows(n, t), r_a, pje)
          +e_tot = Equal.trans(Bs(), Out.bytes(Ob.Out.cat(o3, ob0), Nu.Rows(n, t), r), Out.bytes(o3, Nu.Rows(n, t), Out.bytes(ob0, Nu.Rows(n, t), r)),
            Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), r_a)),
            e_cat2,
            Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t), Out.bytes(ob0, Nu.Rows(n, t), r)), Out.bytes(o3, Nu.Rows(n, t), r_b),
              Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), r_a)),
              e_b,
              Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t), r_b), Out.bytes(o2, Nu.Rows(n, t), r_j),
                Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), r_a)),
                e_jmp,
                Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), r_j), Out.bytes(o1, Nu.Rows(n, t), Out.bytes(oa0, Nu.Rows(n, t), r_j)),
                  Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), r_a)),
                  e_cat1,
                  Equal.trans(Bs(), Out.bytes(o1, Nu.Rows(n, t), Out.bytes(oa0, Nu.Rows(n, t), r_j)), Out.bytes(o1, Nu.Rows(n, t), r_a),
                    Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o), r_a)),
                    e_a, e_je)))))
          %esa :
            {Out.bytes(Ob.Out.cat(o3, ob0), Nu.Rows(n, t), r) == Out.bytes(o_t, Nu.Rows(n, t),
              Pure.bytes(o => Ob.Out.je(Nat.add(_, Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o),
                Code.bytes(a, ctx, d0, n, Pure.bytes(o => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o), r_b)))) : Bs()}
          %esb :
            {Out.bytes(Ob.Out.cat(o3, ob0), Nu.Rows(n, t), r) == Out.bytes(o_t, Nu.Rows(n, t),
              Pure.bytes(o => Ob.Out.je(Nat.add(sa, Ob.Jmp.len(_)), o),
                Code.bytes(a, ctx, d0, n, Pure.bytes(o => Ob.Out.jmp(_, o), r_b)))) : Bs()}
          e_tot))

def when_join.ok(+o_t: Ob.Out, oa: Ob.Out,
  +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>,
  oka: Ot.Ok(oa), +ok_t: Wait.ok(o_t),
  fwa: Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, oa),
  ha: @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(oa), t) -> Owns(t) ->
    {Out.bytes(oa, Nu.Rows(n, t), r) == Code.bytes(a, ctx, d0, n, r) : Bs()})) ->
  Ot.T2(Wait.ok(Ob.Out.when.join(o_t, oa)),
    Ot.T2(Fwd(o_t, Ob.Out.when.join(o_t, oa)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.when.join(o_t, oa)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.when.join(o_t, oa), Nu.Rows(n, t), r) ==
         Out.bytes(o_t, Nu.Rows(n, t),
           Pure.bytes(o => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o),
             Code.bytes(a, ctx, d0, n, r))) : Bs()}))):
  match oa:
    case Ob.Out{+na, +wa, +psa, +sa, +ta}:
      +oa0 = {Ob.Out{na, wa, psa, sa, ta} : Ob.Out}
      +o1 = Ob.Out.je(sa, o_t)
      +et_fin = Ot.cat.tabs(o1, oa0)
      +fwa_ta = {(%out.tables.eq(o_t) : Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, _}, oa0); fwa) : K.P2(Owns(ta), Subs(Ot.tabs(o_t), ta))}
      +fwa0 = {(%Equal.sym(Ob.Tables, Ot.tabs(Ob.Out.cat(o1, oa0)), ta, et_fin) : K.P2(Owns(_), Subs(Ot.tabs(o_t), _)); fwa_ta) : Fwd(o_t, Ob.Out.cat(o1, oa0))}
      +pje = pure.at(o => Ob.Out.je(sa, o), pure.je(sa), pure.je(sa), o_t, ok_t, {==})
      (cat.wait_ok(o1, oa0), (fwa0,
        +n => +t => +r => sub => +ow =>
          +sub_a = {(%et_fin : Subs(_, t); sub) : Subs(ta, t)}
          +ha0 = ha(n, t, Nil{}, sub_a, ow)
          +esa = Equal.trans(Nat, sa, List.length(&2, Word(8n), Out.bytes(oa0, Nu.Rows(n, t), Nil{})),
            List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})),
            Equal.sym(Nat, List.length(&2, Word(8n), Out.bytes(oa0, Nu.Rows(n, t), Nil{})), sa, out.len.nil(oa0, Nu.Rows(n, t), oka)),
            Equal.cong(Bs(), Nat, x => List.length(&2, Word(8n), x), Out.bytes(oa0, Nu.Rows(n, t), Nil{}), Code.bytes(a, ctx, d0, n, Nil{}), ha0))
          +r_a = Code.bytes(a, ctx, d0, n, r)
          +e_cat = out.cat.bytes(o1, oa0, Nu.Rows(n, t), r)
          +e_a = Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Out.bytes(oa0, Nu.Rows(n, t), r), r_a, out.eq.r(oa0, a, ctx, d0, n, t, r, ha0))
          +e_je = pure_at.bytes(o_t, o1, Ob.Out.je(sa, Out.empty()), Nu.Rows(n, t), r_a, pje)
          +e_tot = Equal.trans(Bs(), Out.bytes(Ob.Out.cat(o1, oa0), Nu.Rows(n, t), r), Out.bytes(o1, Nu.Rows(n, t), Out.bytes(oa0, Nu.Rows(n, t), r)),
            Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(sa, o), r_a)),
            e_cat, Equal.trans(Bs(), Out.bytes(o1, Nu.Rows(n, t), Out.bytes(oa0, Nu.Rows(n, t), r)), Out.bytes(o1, Nu.Rows(n, t), r_a),
              Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(sa, o), r_a)), e_a, e_je))
          %esa :
            {Out.bytes(Ob.Out.cat(o1, oa0), Nu.Rows(n, t), r) == Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o => Ob.Out.je(_, o), r_a)) : Bs()}
          e_tot))

# Ob.Depth.ps < 2^31 -> N.fits(31n, Ad.Sets(xs))
# ----------------------------------------------

def full.ones(n: Nat, w: Word(n), h: {N.full(n, w) == True{} : Bool}) -> {w == W.ones(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      K.ff({WCon{False{}, t} == WCon{True{}, W.ones(p)} : Word(1n+p)}, h)
    case 1n++p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, t, W.ones(p), full.ones(p, t, h))

def u32.inc.nat.b(b: Bool, +w: Word(32n), eb: {N.full(32n, w) == b : Bool}, h: {U32.is_lt(U32{w}, 2147483648) == True{} : Bool}) ->
  {Word.to_nat(32n, Word.inc(32n, w)) == 1n+Word.to_nat(32n, w) : Nat}:
  match b:
    case False{}:
      %eb : {Word.to_nat(32n, Word.inc(32n, w)) == N.bump(_, Word.to_nat(32n, w)) : Nat}
      N.inc.nat(32n, w)
    case True{}:
      +ew = full.ones(32n, w, eb)
      +hc = {(%ew : {U32.is_lt(U32{_}, 2147483648) == True{} : Bool}; h) : {False{} == True{} : Bool}}
      K.ff({Word.to_nat(32n, Word.inc(32n, w)) == 1n+Word.to_nat(32n, w) : Nat}, hc)

def u32.inc.nat(a: U32, h: {U32.is_lt(a, 2147483648) == True{} : Bool}) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      u32.inc.nat.b(N.full(32n, w), w, {==}, h)

def ps.inc.mono.if(c: Bool, +a: U32, +b: U32, ea: {U32.is_lt(a, 2147483648) == c : Bool},
  h: {U32.is_lt(Ob.If.u32(c, u => U32.inc(a), u => a), 2147483648) == True{} : Bool},
  e: {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) ->
  {Nat.is_le(1n+U32.to_nat(b), U32.to_nat(Ob.If.u32(c, u => U32.inc(a), u => a))) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), u32.inc.nat(a, ea)) : {Nat.is_le(1n+U32.to_nat(b), _) == True{} : Bool}
      e
    case False{}:
      K.ft({Nat.is_le(1n+U32.to_nat(b), U32.to_nat(a)) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_lt(a, 2147483648), False{}, Equal.sym(Bool, U32.is_lt(a, 2147483648), True{}, h), ea))

def ps.inc.mono(+a: U32, +b: U32, h: {U32.is_lt(Ob.Ps.inc(a), 2147483648) == True{} : Bool}, e: {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) ->
  {Nat.is_le(1n+U32.to_nat(b), U32.to_nat(Ob.Ps.inc(a))) == True{} : Bool}:
  ps.inc.mono.if(U32.is_lt(a, 2147483648), a, b, {==}, h, e)

def ps.inc.ge.if(c: Bool, +a: U32, ea: {U32.is_lt(a, 2147483648) == c : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(Ob.If.u32(c, u => U32.inc(a), u => a))) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), u32.inc.nat(a, ea)) : {Nat.is_le(U32.to_nat(a), _) == True{} : Bool}
      K.le.succ(U32.to_nat(a), U32.to_nat(a), K.le.refl(U32.to_nat(a)))
    case False{}:
      K.le.refl(U32.to_nat(a))

def ps.inc.ge(+a: U32) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(Ob.Ps.inc(a))) == True{} : Bool}:
  ps.inc.ge.if(U32.is_lt(a, 2147483648), a, {==})

def ps.inc.ge.lt(+a: U32, h: {U32.is_lt(Ob.Ps.inc(a), 2147483648) == True{} : Bool}) ->
  {Nat.is_le(1n+U32.to_nat(a), U32.to_nat(Ob.Ps.inc(a))) == True{} : Bool}:
  ps.inc.mono(a, a, h, K.le.refl(U32.to_nat(a)))

def depth.op.ps(op: Em.Opcode, +d: U32, +p: U32, +ps: U32) -> {Ob.Depth.ps(Ob.Opcode.depth(op, d, p, ps)) == ps : U32}:
  match op:
    case Em.Opcode.unreachable{}:
      {==}
    case Em.Opcode.return{}:
      {==}
    case Em.Opcode.select{}:
      {==}
    case Em.Opcode.add{}:
      {==}
    case Em.Opcode.sub{}:
      {==}
    case Em.Opcode.mul{}:
      {==}
    case Em.Opcode.div{}:
      {==}
    case Em.Opcode.rem{}:
      {==}
    case Em.Opcode.and{}:
      {==}
    case Em.Opcode.or{}:
      {==}
    case Em.Opcode.xor{}:
      {==}
    case Em.Opcode.shl{}:
      {==}
    case Em.Opcode.shr{}:
      {==}
    case Em.Opcode.eq{}:
      {==}
    case Em.Opcode.lt{}:
      {==}
    case Em.Opcode.ge{}:
      {==}
    case Em.Opcode.ge_s{}:
      {==}
    case Em.Opcode.eqz{}:
      {==}
    case Em.Opcode.add32{}:
      {==}
    case Em.Opcode.sub32{}:
      {==}
    case Em.Opcode.mul32{}:
      {==}
    case Em.Opcode.and32{}:
      {==}
    case Em.Opcode.or32{}:
      {==}
    case Em.Opcode.shl32{}:
      {==}
    case Em.Opcode.shr32{}:
      {==}
    case Em.Opcode.eqz32{}:
      {==}
    case Em.Opcode.wrap{}:
      {==}
    case Em.Opcode.extend{}:
      {==}
    case Em.Opcode.extend_s{}:
      {==}

def depth.ps.mono(xs: List<&2, Em.Instr>, st: Ob.Depth) ->
  {Nat.is_le(U32.to_nat(Ob.Depth.ps(st)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, st)))) == True{} : Bool}:
  match xs st:
    case Nil{} Ob.Depth{_, _, +ps}:
      K.le.refl(U32.to_nat(ps))
    case Con{Em.Instr.op{+op}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      %depth.op.ps(op, d, p, ps) : {Nat.is_le(U32.to_nat(_), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1)))) == True{} : Bool}
      depth.ps.mono(rest, s1)
    case Con{Em.Instr.i64{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.mask{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.ctor{_, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.kind{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.lab{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.ref{_, _, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.i32{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.get{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)}))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)}))
    case Con{Em.Instr.tee{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.reg{_}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.reg_set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{U32.sub(d, 1), p, ps})
    case Con{Em.Instr.load{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.load8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.store8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_load{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.flat_store{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{U32.sub(d, 2), p, ps})
    case Con{Em.Instr.flat_grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{d, p, ps})
    case Con{Em.Instr.call{_, +k}, +rest} Ob.Depth{+d, +p, +ps}:
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))))),
        ps.inc.ge(ps), depth.ps.mono(rest, Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))))
    case Con{Em.Instr.jump{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.goto{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.ps.mono(rest, Ob.Depth{0, p, ps})
    case Con{Em.Instr.if{+a, +b}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Code.depth(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2)))
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(Ob.Depth.ps(s3)),
        depth.ps.mono(a, Ob.Depth{d0, p, ps}),
        K.le.trans(U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(Ob.Depth.ps(s2)), U32.to_nat(Ob.Depth.ps(s3)),
          depth.ps.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}),
          depth.ps.mono(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2)))))
    case Con{Em.Instr.when{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      K.le.trans(U32.to_nat(ps), U32.to_nat(Ob.Depth.ps(s1)), U32.to_nat(Ob.Depth.ps(s2)),
        depth.ps.mono(a, Ob.Depth{d0, p, ps}),
        depth.ps.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}))

def lt.u32.of_le.c(a: U32, +b: U32, c: U32, hle: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}, hlt: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  match a c:
    case U32{+wa} U32{+wc}:
      +lt_nat = K.le.lt(Word.to_nat(32n, wa), Word.to_nat(32n, wc), K.le.trans(1n+Word.to_nat(32n, wa), 1n+U32.to_nat(b), Word.to_nat(32n, wc), hle, K.lt.le(U32.to_nat(b), Word.to_nat(32n, wc), Q.lt.nat(b, U32{wc}, hlt))))
      %Equal.sym(Cmp, Word.cmp(32n, wa, wc), Nat.cmp(Word.to_nat(32n, wa), Word.to_nat(32n, wc)), Q.cmp.to(32n, wa, wc)) :
        {Cmp.is_lt(_) == True{} : Bool}
      lt_nat

def lt.u32.of_le(+a: U32, +b: U32, hle: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}, hlt: {U32.is_lt(b, 2147483648) == True{} : Bool}) ->
  {U32.is_lt(a, 2147483648) == True{} : Bool}:
  lt.u32.of_le.c(a, b, 2147483648, hle, hlt)

def depth.sets.le(xs: List<&2, Em.Instr>, st: Ob.Depth, +hlt: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, st)), 2147483648) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(U32.to_nat(Ob.Depth.ps(st)), Ad.Sets(xs)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(xs, st)))) == True{} : Bool}:
  match xs st:
    case Nil{} Ob.Depth{_, _, +ps}:
      %Equal.sym(Nat, Nat.add(U32.to_nat(ps), 0n), U32.to_nat(ps), K.add.zero(U32.to_nat(ps))) : {Nat.is_le(_, U32.to_nat(ps)) == True{} : Bool}
      K.le.refl(U32.to_nat(ps))
    case Con{Em.Instr.op{+op}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Opcode.depth(op, d, p, ps)
      %depth.op.ps(op, d, p, ps) : {Nat.is_le(Nat.add(U32.to_nat(_), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1)))) == True{} : Bool}
      depth.sets.le(rest, s1, hlt)
    case Con{Em.Instr.i64{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.mask{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.ctor{_, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.kind{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.lab{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.ref{_, _, _, _}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.i32{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.get{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = {Ob.Depth{U32.sub(d, 1), p, Ob.Ps.inc(ps)} : Ob.Depth}
      +hlt1 = lt.u32.of_le(Ob.Ps.inc(ps), Ob.Depth.ps(Ob.Code.depth(rest, s1)), depth.ps.mono(rest, s1), hlt)
      %Equal.sym(Nat, Nat.add(U32.to_nat(ps), 1n+Ad.Sets(rest)), 1n+Nat.add(U32.to_nat(ps), Ad.Sets(rest)), K.add.succ(U32.to_nat(ps), Ad.Sets(rest))) : {Nat.is_le(_, U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1)))) == True{} : Bool}
      K.le.trans(1n+Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(1n+U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge.lt(ps, hlt1)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.tee{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.reg{_}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(d), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.reg_set{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{U32.sub(d, 1), p, ps}, hlt)
    case Con{Em.Instr.load{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.store{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{U32.sub(d, 2), p, ps}, hlt)
    case Con{Em.Instr.load8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.store8{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{U32.sub(d, 2), p, ps}, hlt)
    case Con{Em.Instr.grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.flat_load{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.flat_store{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{U32.sub(d, 2), p, ps}, hlt)
    case Con{Em.Instr.flat_grow{}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{d, p, ps}, hlt)
    case Con{Em.Instr.call{_, +k}, +rest} Ob.Depth{+d, +p, +ps}:
      +s1 = Ob.Depth.set(U32.inc(U32.sub(d, k)), p, Ob.Ps.inc(ps))
      K.le.trans(Nat.add(U32.to_nat(ps), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(Ob.Code.depth(rest, s1))),
        Ot.le.mono.l(U32.to_nat(ps), U32.to_nat(Ob.Ps.inc(ps)), Ad.Sets(rest), ps.inc.ge(ps)), depth.sets.le(rest, s1, hlt))
    case Con{Em.Instr.jump{_, _}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{0, p, ps}, hlt)
    case Con{Em.Instr.goto{_}, +rest} Ob.Depth{+d, +p, +ps}:
      depth.sets.le(rest, Ob.Depth{0, p, ps}, hlt)
    case Con{Em.Instr.if{+a, +b}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +s3 = Ob.Code.depth(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2)))
      +hlt2 = lt.u32.of_le(Ob.Depth.ps(s2), Ob.Depth.ps(s3), depth.ps.mono(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2))), hlt)
      +hlt1 = lt.u32.of_le(Ob.Depth.ps(s1), Ob.Depth.ps(s2), depth.ps.mono(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hlt2)
      +ha = depth.sets.le(a, Ob.Depth{d0, p, ps}, hlt1)
      +hb = depth.sets.le(b, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}, hlt2)
      +hr = depth.sets.le(rest, Ob.Depth.set(d, Ob.Depth.peak(s2), Ob.Depth.ps(s2)), hlt)
      +h12 = K.le.trans(Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(b)), Nat.add(U32.to_nat(Ob.Depth.ps(s1)), Ad.Sets(b)), U32.to_nat(Ob.Depth.ps(s2)),
        Ot.le.mono.l(Nat.add(U32.to_nat(ps), Ad.Sets(a)), U32.to_nat(Ob.Depth.ps(s1)), Ad.Sets(b), ha), hb)
      +h123 = K.le.trans(Nat.add(Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(b)), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Depth.ps(s2)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(s3)),
        Ot.le.mono.l(Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(b)), U32.to_nat(Ob.Depth.ps(s2)), Ad.Sets(rest), h12), hr)
      +e_tot = Equal.trans(Nat,
        Nat.add(Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(b)), Ad.Sets(rest)),
        Nat.add(Nat.add(U32.to_nat(ps), Nat.add(Ad.Sets(a), Ad.Sets(b))), Ad.Sets(rest)),
        Nat.add(U32.to_nat(ps), Nat.add(Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest))),
        Equal.cong(Nat, Nat, x => Nat.add(x, Ad.Sets(rest)),
          Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(b)),
          Nat.add(U32.to_nat(ps), Nat.add(Ad.Sets(a), Ad.Sets(b))),
          K.add.assoc(U32.to_nat(ps), Ad.Sets(a), Ad.Sets(b))),
        K.add.assoc(U32.to_nat(ps), Nat.add(Ad.Sets(a), Ad.Sets(b)), Ad.Sets(rest)))
      %e_tot : {Nat.is_le(_, U32.to_nat(Ob.Depth.ps(s3))) == True{} : Bool}
      h123
    case Con{Em.Instr.when{+a}, +rest} Ob.Depth{+d, +p, +ps}:
      +d0 = U32.sub(d, 1)
      +s1 = Ob.Code.depth(a, Ob.Depth{d0, p, ps})
      +s2 = Ob.Code.depth(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)})
      +hlt1 = lt.u32.of_le(Ob.Depth.ps(s1), Ob.Depth.ps(s2), depth.ps.mono(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}), hlt)
      +ha = depth.sets.le(a, Ob.Depth{d0, p, ps}, hlt1)
      +hr = depth.sets.le(rest, Ob.Depth{d0, Ob.Depth.peak(s1), Ob.Depth.ps(s1)}, hlt)
      +h12 = K.le.trans(Nat.add(Nat.add(U32.to_nat(ps), Ad.Sets(a)), Ad.Sets(rest)), Nat.add(U32.to_nat(Ob.Depth.ps(s1)), Ad.Sets(rest)), U32.to_nat(Ob.Depth.ps(s2)),
        Ot.le.mono.l(Nat.add(U32.to_nat(ps), Ad.Sets(a)), U32.to_nat(Ob.Depth.ps(s1)), Ad.Sets(rest), ha), hr)
      %K.add.assoc(U32.to_nat(ps), Ad.Sets(a), Ad.Sets(rest)) : {Nat.is_le(_, U32.to_nat(Ob.Depth.ps(s2))) == True{} : Bool}
      h12

def lt.ge.absurd(A: Type, c: Cmp, h1: {Cmp.is_lt(c) == True{} : Bool}, h2: {Cmp.is_ge(c) == True{} : Bool}) -> A:
  match c:
    case LT{}:
      K.ff(A, h2)
    case EQ{}:
      K.ff(A, h1)
    case GT{}:
      K.ff(A, h1)

def ps.fits31.cat(+lo: Word(31n), hi: Word(1n),
  h: {Cmp.is_lt(Word.cmp(32n, W.cat(31n, 1n, lo, hi), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}}))) == True{} : Bool}) ->
  {N.fits(31n, Word.to_nat(32n, W.cat(31n, 1n, lo, hi))) == True{} : Bool}:
  match hi:
    case WCon{False{}, WNil{}}:
      +e1 = EN.to_nat.cat(31n, 1n, lo, WCon{False{}, WNil{}})
      +e2 = Equal.trans(Nat, Word.to_nat(32n, W.cat(31n, 1n, lo, WCon{False{}, WNil{}})),
        Nat.add(Word.to_nat(31n, lo), 0n), Word.to_nat(31n, lo), e1, K.add.zero(Word.to_nat(31n, lo)))
      %Equal.sym(Nat, Word.to_nat(32n, W.cat(31n, 1n, lo, WCon{False{}, WNil{}})), Word.to_nat(31n, lo), e2) :
        {N.fits(31n, _) == True{} : Bool}
      N.eq.fits(31n, Word.to_nat(31n, lo), Equal.cong(Word(31n), Nat, x => Word.to_nat(31n, x), N.from(31n, Word.to_nat(31n, lo)), lo, Q.inc.to(31n, lo)))
    case WCon{True{}, WNil{}}:
      +ec = W.cmp.cat(31n, 1n, lo, Word.zero(31n), WCon{True{}, WNil{}}, WCon{True{}, WNil{}})
      +hlt = {(%ec : {Cmp.is_lt(_) == True{} : Bool}; h) : {Cmp.is_lt(Word.cmp(31n, lo, Word.zero(31n))) == True{} : Bool}}
      lt.ge.absurd({N.fits(31n, Word.to_nat(32n, W.cat(31n, 1n, lo, WCon{True{}, WNil{}}))) == True{} : Bool},
        Word.cmp(31n, lo, Word.zero(31n)), hlt, EN.cmp.ge.zero(31n, lo))

def ps.fits31(a: U32, h: {U32.is_lt(a, 2147483648) == True{} : Bool}) -> {N.fits(31n, U32.to_nat(a)) == True{} : Bool}:
  match a:
    case U32{+w}:
      +lo = Sd.Word.low(31n, 1n, w)
      +hi = Sd.Word.high(31n, 1n, w)
      +ew = W.cat.eta(31n, 1n, w)
      +h1 = {(%Equal.sym(Word(32n), W.cat(31n, 1n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}}))) == True{} : Bool}; h) :
        {Cmp.is_lt(Word.cmp(32n, W.cat(31n, 1n, lo, hi), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}}))) == True{} : Bool}}
      %ew : {N.fits(31n, Word.to_nat(32n, _)) == True{} : Bool}
      ps.fits31.cat(lo, hi, h1)

def ps.sets(+xs: List<&2, Em.Instr>, +h: {U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648) == True{} : Bool}) ->
  {N.fits(31n, Ad.Sets(xs)) == True{} : Bool}:
  +ps = Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0}))
  N.fits.le(31n, Ad.Sets(xs), U32.to_nat(ps), depth.sets.le(xs, Ob.Depth{0, 0, 0}, h), ps.fits31(ps, h))

# Main code.ok, body.ok, and object theorems
# ------------------------------------------

def Step1.ok(+o: Ob.Out, +o1: Ob.Out, -g: Nu.Nums -> Bs() -> Bs()) -> Type:
  Ot.T2(Wait.ok(o1),
    Ot.T2(Fwd(o, o1),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(o1), t) -> Owns(t) ->
        {Out.bytes(o1, Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), g(n, r)) : Bs()})))

def Ctor.f(+k: Tb.Key(), +flags: U32, +lo: U32, +r0: U32, o1: Ob.Out) -> Ob.Out:
  Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), o1)))

def Ctor.hf(+k: Tb.Key(), +flags: U32, +lo: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o)), +r0: U32) ->
  K.P2(Wait.ok(Ctor.f(k, flags, lo, r0, o)), Fwd(o, Ctor.f(k, flags, lo, r0, o))):
  +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
  +b1 = U32.add(184, Ob.Reg.lo(r0))
  +o1 = Ob.Out.byte(b0, o)
  +o2 = Ob.Out.byte(b1, o1)
  +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
  +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
  +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
  +fw1 = fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w)
  +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
  +fw2 = fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fw2)
  +hl = out.label.fwd(k, p => Ob.Part.ctor{p, flags, lo}, o2, w2)
  +ok3 = K.p2.fst(Wait.ok(Ctor.f(k, flags, lo, r0, o)), Fwd(o2, Ctor.f(k, flags, lo, r0, o)), hl)
  +fw3 = K.p2.snd(Wait.ok(Ctor.f(k, flags, lo, r0, o)), Fwd(o2, Ctor.f(k, flags, lo, r0, o)), hl)
  (ok3, fwd.trans(o, o1, Ctor.f(k, flags, lo, r0, o), fw1, fwd.trans(o1, o2, Ctor.f(k, flags, lo, r0, o), fw2, fw3)))

def step.ctor.ok(+k: Tb.Key(), +flags: U32, +lo: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o))) ->
  Step1.ok(o, Ob.Push.with(ctx, d, r0 => o1 => Ctor.f(k, flags, lo, r0, o1), o),
    +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s1)))), s)):
  +hpw = push_with.fwd(ctx, d, r0 => o1 => Ctor.f(k, flags, lo, r0, o1), o, +r0 => Ctor.hf(k, flags, lo, o, ok, w, r0))
  +o_out = Ob.Push.with(ctx, d, r0 => o1 => Ctor.f(k, flags, lo, r0, o1), o)
  +ok_out = K.p2.fst(Wait.ok(o_out), Fwd(o, o_out), hpw)
  +fw_out = K.p2.snd(Wait.ok(o_out), Fwd(o, o_out), hpw)
  (ok_out, (fw_out,
    +n => +t => +r => sub => ow =>
      push_with.bytes(ctx, d, r0 => o1 => Ctor.f(k, flags, lo, r0, o1),
        +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s)))),
        o, n, t, r,
        +r0 => +s => sub0 =>
          +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
          +b1 = U32.add(184, Ob.Reg.lo(r0))
          +o1 = Ob.Out.byte(b0, o)
          +o2 = Ob.Out.byte(b1, o1)
          +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
          +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
          +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
          +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w))
          +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1))
          +s_c = Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s))
          +el = out.label.bytes(k, p => Ob.Part.ctor{p, flags, lo}, o2, n, t, s, s_c, w2, sub0, ow,
            +p => eqk => Equal.cong(U32, Bs(), x => Ob.Four(lo, Ob.Four(Em.Hi(x, flags), s)), Ob.Rows.kind(p, Nu.Rows(n, t)), Nu.Lab(n, k), eqk))
          +e1 = Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_c), Out.bytes(o1, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b1, x), s_c)), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_c)),
            pure_at.bytes(o1, o2, Ob.Out.byte(b1, Out.empty()), Nu.Rows(n, t), s_c, p1),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b1, x), s_c), By.Put(b1, s_c), pure.bytes.byte(b1, s_c)))
          +e0 = Equal.trans(Bs(), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_c)), Out.bytes(o, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_c))), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_c))),
            pure_at.bytes(o, o1, Ob.Out.byte(b0, Out.empty()), Nu.Rows(n, t), By.Put(b1, s_c), p0),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_c)), By.Put(b0, By.Put(b1, s_c)), pure.bytes.byte(b0, By.Put(b1, s_c))))
          Equal.trans(Bs(), Out.bytes(Ctor.f(k, flags, lo, r0, o), Nu.Rows(n, t), s), Out.bytes(o2, Nu.Rows(n, t), s_c), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_c))), el,
            Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_c), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_c)), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_c))), e1, e0)),
        +r0 => K.p2.fst(Wait.ok(Ctor.f(k, flags, lo, r0, o)), Fwd(o, Ctor.f(k, flags, lo, r0, o)), Ctor.hf(k, flags, lo, o, ok, w, r0)),
        sub)))

def Kind.f(+k: Tb.Key(), +r0: U32, o1: Ob.Out) -> Ob.Out:
  Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1)))

def Kind.hf(+k: Tb.Key(), +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o)), +r0: U32) ->
  K.P2(Wait.ok(Kind.f(k, r0, o)), Fwd(o, Kind.f(k, r0, o))):
  +b1 = U32.add(184, Ob.Reg.lo(r0))
  +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o)
  +e1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), Out.empty())
  +o2 = Ob.Out.byte(b1, o1)
  +p0 = pure.at(x => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), x), pure.rex_opt(0, 0, Ob.Reg.hi(r0)), pure.rex_opt(0, 0, Ob.Reg.hi(r0)), o, ok, {==})
  +ok1 = pure_at.wait_ok(o, o1, e1, p0)
  +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
  +fw1 = fwd.pure(o, o1, e1, p0, w)
  +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
  +fw2 = fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fw2)
  +hl = out.label.fwd(k, p => Ob.Part.kind{p}, o2, w2)
  +ok3 = K.p2.fst(Wait.ok(Kind.f(k, r0, o)), Fwd(o2, Kind.f(k, r0, o)), hl)
  +fw3 = K.p2.snd(Wait.ok(Kind.f(k, r0, o)), Fwd(o2, Kind.f(k, r0, o)), hl)
  (ok3, fwd.trans(o, o1, Kind.f(k, r0, o), fw1, fwd.trans(o1, o2, Kind.f(k, r0, o), fw2, fw3)))

def step.kind.ok(+k: Tb.Key(), +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o))) ->
  Step1.ok(o, Ob.Push.with(ctx, d, r0 => o1 => Kind.f(k, r0, o1), o),
    +n => s => Push.bytes(ctx, d, +r0 => s1 => Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), s1))), s)):
  +hpw = push_with.fwd(ctx, d, r0 => o1 => Kind.f(k, r0, o1), o, +r0 => Kind.hf(k, o, ok, w, r0))
  +o_out = Ob.Push.with(ctx, d, r0 => o1 => Kind.f(k, r0, o1), o)
  +ok_out = K.p2.fst(Wait.ok(o_out), Fwd(o, o_out), hpw)
  +fw_out = K.p2.snd(Wait.ok(o_out), Fwd(o, o_out), hpw)
  (ok_out, (fw_out,
    +n => +t => +r => sub => ow =>
      push_with.bytes(ctx, d, r0 => o1 => Kind.f(k, r0, o1),
        +r0 => s => Pure.bytes(o1 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o1), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), s))),
        o, n, t, r,
        +r0 => +s => sub0 =>
          +b1 = U32.add(184, Ob.Reg.lo(r0))
          +o1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o)
          +e1 = Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), Out.empty())
          +o2 = Ob.Out.byte(b1, o1)
          +p0 = pure.at(x => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), x), pure.rex_opt(0, 0, Ob.Reg.hi(r0)), pure.rex_opt(0, 0, Ob.Reg.hi(r0)), o, ok, {==})
          +ok1 = pure_at.wait_ok(o, o1, e1, p0)
          +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
          +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, p0, w))
          +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1))
          +s_k = Ob.Four(Nu.Lab(n, k), s)
          +el = out.label.bytes(k, p => Ob.Part.kind{p}, o2, n, t, s, s_k, w2, sub0, ow,
            +p => eqk => Equal.cong(U32, Bs(), x => Ob.Four(x, s), Ob.Rows.kind(p, Nu.Rows(n, t)), Nu.Lab(n, k), eqk))
          +e1_b = Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o1, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b1, x), s_k)), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_k)),
            pure_at.bytes(o1, o2, Ob.Out.byte(b1, Out.empty()), Nu.Rows(n, t), s_k, p1),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b1, x), s_k), By.Put(b1, s_k), pure.bytes.byte(b1, s_k)))
          +e0 = pure_at.bytes(o, o1, e1, Nu.Rows(n, t), By.Put(b1, s_k), p0)
          Equal.trans(Bs(), Out.bytes(Kind.f(k, r0, o), Nu.Rows(n, t), s), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o, Nu.Rows(n, t), Pure.bytes(x => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), x), By.Put(b1, s_k))), el,
            Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_k)), Out.bytes(o, Nu.Rows(n, t), Pure.bytes(x => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), x), By.Put(b1, s_k))), e1_b, e0)),
        +r0 => K.p2.fst(Wait.ok(Kind.f(k, r0, o)), Fwd(o, Kind.f(k, r0, o)), Kind.hf(k, o, ok, w, r0)),
        sub)))

def Lab.f(+k: Tb.Key(), +r0: U32, o1: Ob.Out) -> Ob.Out:
  Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), o1))))

def Lab.hf(+k: Tb.Key(), +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o)), +r0: U32) ->
  K.P2(Wait.ok(Lab.f(k, r0, o)), Fwd(o, Lab.f(k, r0, o))):
  +hi = Em.Hi(Em.Kind.lab(), Em.Flag.data())
  +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
  +b1 = U32.add(184, Ob.Reg.lo(r0))
  +o1 = Ob.Out.byte(b0, o)
  +o2 = Ob.Out.byte(b1, o1)
  +o3 = Ob.Out.label(k, p => Ob.Part.kind{p}, o2)
  +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
  +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
  +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
  +fw1 = fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w)
  +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
  +fw2 = fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fw2)
  +hl = out.label.fwd(k, p => Ob.Part.kind{p}, o2, w2)
  +ok3 = K.p2.fst(Wait.ok(o3), Fwd(o2, o3), hl)
  +fw3 = K.p2.snd(Wait.ok(o3), Fwd(o2, o3), hl)
  +w3 = K.p2.fst(Owns(Ot.tabs(o3)), Subs(Ot.tabs(o2), Ot.tabs(o3)), fw3)
  +p3 = pure.at(x => Ob.Out.u32(hi, x), pure.u32(hi), pure.u32(hi), o3, ok3, {==})
  +ok4 = pure_at.wait_ok(o3, Lab.f(k, r0, o), Ob.Out.u32(hi, Out.empty()), p3)
  +fw4 = fwd.pure(o3, Lab.f(k, r0, o), Ob.Out.u32(hi, Out.empty()), p3, w3)
  (ok4, fwd.trans(o, o1, Lab.f(k, r0, o), fw1, fwd.trans(o1, o2, Lab.f(k, r0, o), fw2, fwd.trans(o2, o3, Lab.f(k, r0, o), fw3, fw4))))

def step.lab.ok(+k: Tb.Key(), +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o))) ->
  Step1.ok(o, Ob.Push.with(ctx, d, r0 => o1 => Lab.f(k, r0, o1), o),
    +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(Em.Hi(Em.Kind.lab(), Em.Flag.data()), s1)))), s)):
  +hi = Em.Hi(Em.Kind.lab(), Em.Flag.data())
  +hpw = push_with.fwd(ctx, d, r0 => o1 => Lab.f(k, r0, o1), o, +r0 => Lab.hf(k, o, ok, w, r0))
  +o_out = Ob.Push.with(ctx, d, r0 => o1 => Lab.f(k, r0, o1), o)
  +ok_out = K.p2.fst(Wait.ok(o_out), Fwd(o, o_out), hpw)
  +fw_out = K.p2.snd(Wait.ok(o_out), Fwd(o, o_out), hpw)
  (ok_out, (fw_out,
    +n => +t => +r => sub => ow =>
      push_with.bytes(ctx, d, r0 => o1 => Lab.f(k, r0, o1),
        +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(hi, s)))),
        o, n, t, r,
        +r0 => +s => sub0 =>
          +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
          +b1 = U32.add(184, Ob.Reg.lo(r0))
          +o1 = Ob.Out.byte(b0, o)
          +o2 = Ob.Out.byte(b1, o1)
          +o3 = Ob.Out.label(k, p => Ob.Part.kind{p}, o2)
          +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
          +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
          +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
          +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w))
          +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1))
          +hl = out.label.fwd(k, p => Ob.Part.kind{p}, o2, w2)
          +ok3 = K.p2.fst(Wait.ok(o3), Fwd(o2, o3), hl)
          +p3 = pure.at(x => Ob.Out.u32(hi, x), pure.u32(hi), pure.u32(hi), o3, ok3, {==})
          +et3 = pure_at.tabs(o3, Lab.f(k, r0, o), Ob.Out.u32(hi, Out.empty()), p3)
          +sub3 = {(%et3 : Subs(_, t); sub0) : Subs(Ot.tabs(o3), t)}
          +s_hi = Ob.Four(hi, s)
          +s_k = Ob.Four(Nu.Lab(n, k), s_hi)
          +e3 = Equal.trans(Bs(), Out.bytes(Lab.f(k, r0, o), Nu.Rows(n, t), s), Out.bytes(o3, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.u32(hi, x), s)), Out.bytes(o3, Nu.Rows(n, t), s_hi),
            pure_at.bytes(o3, Lab.f(k, r0, o), Ob.Out.u32(hi, Out.empty()), Nu.Rows(n, t), s, p3),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o3, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.u32(hi, x), s), s_hi, pure.bytes.u32(hi, s)))
          +el = out.label.bytes(k, p => Ob.Part.kind{p}, o2, n, t, s_hi, s_k, w2, sub3, ow,
            +p => eqk => Equal.cong(U32, Bs(), x => Ob.Four(x, s_hi), Ob.Rows.kind(p, Nu.Rows(n, t)), Nu.Lab(n, k), eqk))
          +e1 = Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o1, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b1, x), s_k)), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_k)),
            pure_at.bytes(o1, o2, Ob.Out.byte(b1, Out.empty()), Nu.Rows(n, t), s_k, p1),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b1, x), s_k), By.Put(b1, s_k), pure.bytes.byte(b1, s_k)))
          +e0 = Equal.trans(Bs(), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_k)), Out.bytes(o, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_k))), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_k))),
            pure_at.bytes(o, o1, Ob.Out.byte(b0, Out.empty()), Nu.Rows(n, t), By.Put(b1, s_k), p0),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_k)), By.Put(b0, By.Put(b1, s_k)), pure.bytes.byte(b0, By.Put(b1, s_k))))
          Equal.trans(Bs(), Out.bytes(Lab.f(k, r0, o), Nu.Rows(n, t), s), Out.bytes(o3, Nu.Rows(n, t), s_hi), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_k))), e3,
            Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t), s_hi), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_k))), el,
              Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_k), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_k)), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_k))), e1, e0))),
        +r0 => K.p2.fst(Wait.ok(Lab.f(k, r0, o)), Fwd(o, Lab.f(k, r0, o)), Lab.hf(k, o, ok, w, r0)),
        sub)))

def Ref.f(+hi: U32, +s0: Nt.Side, +k: Tb.Key(), +u: Nat, +r0: U32, o1: Ob.Out) -> Ob.Out:
  Ob.Out.u32(hi, Ob.Out.def(s0, k, p => Ob.Part.fn{s0, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r0)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), o1))))

def Ref.hf(+hi: U32, +s0: Nt.Side, +k: Tb.Key(), +u: Nat, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o)), +r0: U32) ->
  K.P2(Wait.ok(Ref.f(hi, s0, k, u, r0, o)), Fwd(o, Ref.f(hi, s0, k, u, r0, o))):
  +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
  +b1 = U32.add(184, Ob.Reg.lo(r0))
  +o1 = Ob.Out.byte(b0, o)
  +o2 = Ob.Out.byte(b1, o1)
  +o3 = Ob.Out.def(s0, k, p => Ob.Part.fn{s0, p, u}, o2)
  +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
  +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
  +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
  +fw1 = fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w)
  +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
  +fw2 = fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fw2)
  +hd = out.def.fwd(s0, k, p => Ob.Part.fn{s0, p, u}, o2, w2)
  +ok3 = K.p2.fst(Wait.ok(o3), Fwd(o2, o3), hd)
  +fw3 = K.p2.snd(Wait.ok(o3), Fwd(o2, o3), hd)
  +w3 = K.p2.fst(Owns(Ot.tabs(o3)), Subs(Ot.tabs(o2), Ot.tabs(o3)), fw3)
  +p3 = pure.at(x => Ob.Out.u32(hi, x), pure.u32(hi), pure.u32(hi), o3, ok3, {==})
  +ok4 = pure_at.wait_ok(o3, Ref.f(hi, s0, k, u, r0, o), Ob.Out.u32(hi, Out.empty()), p3)
  +fw4 = fwd.pure(o3, Ref.f(hi, s0, k, u, r0, o), Ob.Out.u32(hi, Out.empty()), p3, w3)
  (ok4, fwd.trans(o, o1, Ref.f(hi, s0, k, u, r0, o), fw1, fwd.trans(o1, o2, Ref.f(hi, s0, k, u, r0, o), fw2, fwd.trans(o2, o3, Ref.f(hi, s0, k, u, r0, o), fw3, fw4))))

def step.ref.ok(+hi: U32, +s0: Nt.Side, +k: Tb.Key(), +u: Nat, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o))) ->
  Step1.ok(o, Ob.Push.with(ctx, d, r0 => o1 => Ref.f(hi, s0, k, u, r0, o1), o),
    +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, s1)))), s)):
  +hpw = push_with.fwd(ctx, d, r0 => o1 => Ref.f(hi, s0, k, u, r0, o1), o, +r0 => Ref.hf(hi, s0, k, u, o, ok, w, r0))
  +o_out = Ob.Push.with(ctx, d, r0 => o1 => Ref.f(hi, s0, k, u, r0, o1), o)
  +ok_out = K.p2.fst(Wait.ok(o_out), Fwd(o, o_out), hpw)
  +fw_out = K.p2.snd(Wait.ok(o_out), Fwd(o, o_out), hpw)
  (ok_out, (fw_out,
    +n => +t => +r => sub => ow =>
      push_with.bytes(ctx, d, r0 => o1 => Ref.f(hi, s0, k, u, r0, o1),
        +r0 => s => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, s)))),
        o, n, t, r,
        +r0 => +s => sub0 =>
          +b0 = Ob.Rex(1, 0, 0, Ob.Reg.hi(r0))
          +b1 = U32.add(184, Ob.Reg.lo(r0))
          +o1 = Ob.Out.byte(b0, o)
          +o2 = Ob.Out.byte(b1, o1)
          +o3 = Ob.Out.def(s0, k, p => Ob.Part.fn{s0, p, u}, o2)
          +p0 = pure.at(x => Ob.Out.byte(b0, x), pure.byte(b0), pure.byte(b0), o, ok, {==})
          +ok1 = pure_at.wait_ok(o, o1, Ob.Out.byte(b0, Out.empty()), p0)
          +p1 = pure.at(x => Ob.Out.byte(b1, x), pure.byte(b1), pure.byte(b1), o1, ok1, {==})
          +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, Ob.Out.byte(b0, Out.empty()), p0, w))
          +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fwd.pure(o1, o2, Ob.Out.byte(b1, Out.empty()), p1, w1))
          +hd = out.def.fwd(s0, k, p => Ob.Part.fn{s0, p, u}, o2, w2)
          +ok3 = K.p2.fst(Wait.ok(o3), Fwd(o2, o3), hd)
          +p3 = pure.at(x => Ob.Out.u32(hi, x), pure.u32(hi), pure.u32(hi), o3, ok3, {==})
          +et3 = pure_at.tabs(o3, Ref.f(hi, s0, k, u, r0, o), Ob.Out.u32(hi, Out.empty()), p3)
          +sub3 = {(%et3 : Subs(_, t); sub0) : Subs(Ot.tabs(o3), t)}
          +s_hi = Ob.Four(hi, s)
          +s_f = Ob.Four(Nu.Fun(n, s0, k, u), s_hi)
          +e3 = Equal.trans(Bs(), Out.bytes(Ref.f(hi, s0, k, u, r0, o), Nu.Rows(n, t), s), Out.bytes(o3, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.u32(hi, x), s)), Out.bytes(o3, Nu.Rows(n, t), s_hi),
            pure_at.bytes(o3, Ref.f(hi, s0, k, u, r0, o), Ob.Out.u32(hi, Out.empty()), Nu.Rows(n, t), s, p3),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o3, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.u32(hi, x), s), s_hi, pure.bytes.u32(hi, s)))
          +ed = out.def.bytes(s0, k, u, o2, n, t, s_hi, w2, sub3, ow)
          +e1 = Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_f), Out.bytes(o1, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b1, x), s_f)), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_f)),
            pure_at.bytes(o1, o2, Ob.Out.byte(b1, Out.empty()), Nu.Rows(n, t), s_f, p1),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o1, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b1, x), s_f), By.Put(b1, s_f), pure.bytes.byte(b1, s_f)))
          +e0 = Equal.trans(Bs(), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_f)), Out.bytes(o, Nu.Rows(n, t), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_f))), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_f))),
            pure_at.bytes(o, o1, Ob.Out.byte(b0, Out.empty()), Nu.Rows(n, t), By.Put(b1, s_f), p0),
            Equal.cong(Bs(), Bs(), x => Out.bytes(o, Nu.Rows(n, t), x), Pure.bytes(x => Ob.Out.byte(b0, x), By.Put(b1, s_f)), By.Put(b0, By.Put(b1, s_f)), pure.bytes.byte(b0, By.Put(b1, s_f))))
          Equal.trans(Bs(), Out.bytes(Ref.f(hi, s0, k, u, r0, o), Nu.Rows(n, t), s), Out.bytes(o3, Nu.Rows(n, t), s_hi), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_f))), e3,
            Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t), s_hi), Out.bytes(o2, Nu.Rows(n, t), s_f), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_f))), ed,
              Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t), s_f), Out.bytes(o1, Nu.Rows(n, t), By.Put(b1, s_f)), Out.bytes(o, Nu.Rows(n, t), By.Put(b0, By.Put(b1, s_f))), e1, e0))),
        +r0 => K.p2.fst(Wait.ok(Ref.f(hi, s0, k, u, r0, o)), Fwd(o, Ref.f(hi, s0, k, u, r0, o)), Ref.hf(hi, s0, k, u, o, ok, w, r0)),
        sub)))

def step.jump.tail(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +o2: Ob.Out, +e2: Ob.Out,
  +p12: Pure.at(o, o2, e2), +fw12: Fwd(o, o2),
  h3: Step1.ok(o2, Ob.Emit.jump.fn(f, o2), +n => s => Jump.fn.bytes(f, n, s))) ->
  Step1.ok(o, Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], Ob.Emit.jump.fn(f, o2)),
    +n => s => Out.bytes(e2, No.rows(), Jump.fn.bytes(f, n, Pure.bytes(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0), s)))):
  (ok3, (+fw3, hb3)) = h3
  +o3 = Ob.Emit.jump.fn(f, o2)
  +w3 = K.p2.fst(Owns(Ot.tabs(o3)), Subs(Ot.tabs(o2), Ot.tabs(o3)), fw3)
  +o4 = Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o3)
  +e4 = Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], Out.empty())
  +p4 = pure.at(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0),
    pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30]),
    pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30]), o3, ok3, {==})
  +ok4 = pure_at.wait_ok(o3, o4, e4, p4)
  +fw4 = fwd.pure(o3, o4, e4, p4, w3)
  (ok4, (fwd.trans(o, o2, o4, fw12, fwd.trans(o2, o3, o4, fw3, fw4)),
    +n => +t => +r => sub => ow =>
      +et4 = pure_at.tabs(o3, o4, e4, p4)
      +sub3 = {(%et4 : Subs(_, t); sub) : Subs(Ot.tabs(o3), t)}
      +s_tail = Pure.bytes(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0), r)
      +s_fn = Jump.fn.bytes(f, n, s_tail)
      Equal.trans(Bs(), Out.bytes(o4, Nu.Rows(n, t), r), Out.bytes(o3, Nu.Rows(n, t), s_tail), Out.bytes(o, Nu.Rows(n, t), Out.bytes(e2, No.rows(), s_fn)),
        pure_at.bytes(o3, o4, e4, Nu.Rows(n, t), r, p4),
        Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t), s_tail), Out.bytes(o2, Nu.Rows(n, t), s_fn), Out.bytes(o, Nu.Rows(n, t), Out.bytes(e2, No.rows(), s_fn)),
          hb3(n, t, s_tail, sub3, ow), pure_at.bytes(o, o2, e2, Nu.Rows(n, t), s_fn, p12)))))

def step.jump.ok(+f: Nt.Fn, +k0: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), w: Owns(Ot.tabs(o))) ->
  Step1.ok(o, Ob.Emit.jump(f, k0, ctx, d, o),
    +n => s => Pure.bytes(o0 => Ob.Shift.if(U32.sub(d, k0), k0, ctx, Ob.Copy.args.over(k0, U32.sub(d, k0), ctx, o0)),
      Jump.fn.bytes(f, n, Pure.bytes(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0), s)))):
  +base = U32.sub(d, k0)
  +o2 = Ob.Shift.if(base, k0, ctx, Ob.Copy.args.over(k0, base, ctx, o))
  +e2 = Ob.Shift.if(base, k0, ctx, Ob.Copy.args.over(k0, base, ctx, Out.empty()))
  +p12 = pure.at(o0 => Ob.Shift.if(base, k0, ctx, Ob.Copy.args.over(k0, base, ctx, o0)),
    pure.then(o0 => Ob.Copy.args.over(k0, base, ctx, o0), o0 => Ob.Shift.if(base, k0, ctx, o0), pure.copy_args_over(k0, base, ctx), pure.shift_if(base, k0, ctx)),
    pure.then(o0 => Ob.Copy.args.over(k0, base, ctx, o0), o0 => Ob.Shift.if(base, k0, ctx, o0), pure.copy_args_over(k0, base, ctx), pure.shift_if(base, k0, ctx)),
    o, ok, {==})
  +ok2 = pure_at.wait_ok(o, o2, e2, p12)
  +fw12 = fwd.pure(o, o2, e2, p12, w)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o), Ot.tabs(o2)), fw12)
  step.jump.tail(f, k0, ctx, d, o, o2, e2, p12, fw12, jump.fn.ok(f, o2, ok2, w2))

def step.compose.rest(+o: Ob.Out, +o1: Ob.Out, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  -g: Nu.Nums -> Bs() -> Bs(),
  +fw1: Fwd(o, o1),
  hb1: @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(o1), t) -> Owns(t) -> {Out.bytes(o1, Nu.Rows(n, t), r) == Out.bytes(o, Nu.Rows(n, t), g(n, r)) : Bs()}),
  hrest: Code.ok(rest, ctx, d2, o1)) ->
  Step1.ok(o, Ob.Out.code(rest, ctx, d2, o1), +n => s => g(n, Code.bytes(rest, ctx, d2, n, s))):
  (ok2, (+fw2, hb2)) = hrest
  +s12 = K.p2.snd(Owns(Ot.tabs(Ob.Out.code(rest, ctx, d2, o1))), Subs(Ot.tabs(o1), Ot.tabs(Ob.Out.code(rest, ctx, d2, o1))), fw2)
  (ok2, (fwd.trans(o, o1, Ob.Out.code(rest, ctx, d2, o1), fw1, fw2),
    +n => +t => +r => +sub => +ow =>
      +sub1 = subs.trans(Ot.tabs(o1), Ot.tabs(Ob.Out.code(rest, ctx, d2, o1)), t, s12, sub)
      Equal.trans(Bs(), Out.bytes(Ob.Out.code(rest, ctx, d2, o1), Nu.Rows(n, t), r), Out.bytes(o1, Nu.Rows(n, t), Code.bytes(rest, ctx, d2, n, r)), Out.bytes(o, Nu.Rows(n, t), g(n, Code.bytes(rest, ctx, d2, n, r))),
        hb2(n, t, r, sub, ow), hb1(n, t, Code.bytes(rest, ctx, d2, n, r), sub1, ow))))

def step.compose(+o: Ob.Out, +o1: Ob.Out, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  -g: Nu.Nums -> Bs() -> Bs(),
  h1: Step1.ok(o, o1, g),
  hrest: @+ok1: Wait.ok(o1) -> @+w1: Owns(Ot.tabs(o1)) -> Code.ok(rest, ctx, d2, o1)) ->
  Step1.ok(o, Ob.Out.code(rest, ctx, d2, o1), +n => s => g(n, Code.bytes(rest, ctx, d2, n, s))):
  (+ok1, (+fw1, hb1)) = h1
  +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fw1)
  step.compose.rest(o, o1, rest, ctx, d2, g, fw1, hb1, hrest(ok1, w1))

def step.if.j(+o: Ob.Out, +o_t: Ob.Out, +e_t: Ob.Out, +oa: Ob.Out, +ob: Ob.Out, +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>,
  +pt: Pure.at(o, o_t, e_t), +fw_t: Fwd(o, o_t),
  hj: Ot.T2(Wait.ok(Ob.Out.if.join(o_t, oa, ob)),
    Ot.T2(Fwd(o_t, Ob.Out.if.join(o_t, oa, ob)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.if.join(o_t, oa, ob)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.if.join(o_t, oa, ob), Nu.Rows(n, t), r) ==
         Out.bytes(o_t, Nu.Rows(n, t),
           Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
             Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0),
               Code.bytes(b, ctx, d0, n, r))))) : Bs()})))) ->
  Step1.ok(o, Ob.Out.if.join(o_t, oa, ob),
    +n => s => Out.bytes(e_t, No.rows(),
      Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
        Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0), Code.bytes(b, ctx, d0, n, s)))))):
  (okj, (+fwj, hbj)) = hj
  (okj, (fwd.trans(o, o_t, Ob.Out.if.join(o_t, oa, ob), fw_t, fwj),
    +n => +t => +r => sub => ow =>
      +s_j = Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
        Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0), Code.bytes(b, ctx, d0, n, r))))
      Equal.trans(Bs(), Out.bytes(Ob.Out.if.join(o_t, oa, ob), Nu.Rows(n, t), r), Out.bytes(o_t, Nu.Rows(n, t), s_j),
        Out.bytes(o, Nu.Rows(n, t), Out.bytes(e_t, No.rows(), s_j)),
        hbj(n, t, r, sub, ow), pure_at.bytes(o, o_t, e_t, Nu.Rows(n, t), s_j, pt))))

def step.if.b(+o: Ob.Out, +o_t: Ob.Out, +e_t: Ob.Out, +oa: Ob.Out, +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>,
  +pt: Pure.at(o, o_t, e_t), +ok_t: Wait.ok(o_t), +fw_t: Fwd(o, o_t),
  oka: Ot.Ok(oa), fwa: Fwd(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, oa),
  hba: @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(oa), t) -> Owns(t) -> {Out.bytes(oa, Nu.Rows(n, t), r) == Code.bytes(a, ctx, d0, n, r) : Bs()}),
  hb_all: Code.ok(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)})) ->
  Step1.ok(o, Ob.Out.if.join(o_t, oa, Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)})),
    +n => s => Out.bytes(e_t, No.rows(),
      Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
        Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0), Code.bytes(b, ctx, d0, n, s)))))):
  (_, (fwb, hbb)) = hb_all
  +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
  +ob = Ob.Out.code(b, ctx, d0, ob0)
  step.if.j(o, o_t, e_t, oa, ob, ctx, d0, a, b, pt, fw_t,
    if_join.ok(o_t, oa, ob, ctx, d0, a, b, oka, Oj.code.ok(b, ctx, d0, ob0, {==}), ok_t, fwa, fwb, hba, hbb))

def step.if.a(+o: Ob.Out, +o_t: Ob.Out, +e_t: Ob.Out, +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>,
  +pt: Pure.at(o, o_t, e_t), +ok_t: Wait.ok(o_t), +fw_t: Fwd(o, o_t),
  ha_all: Code.ok(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}),
  mk_b: @+w_b0: Owns(Ot.tabs(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}))})) ->
    Code.ok(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}))})) ->
  Step1.ok(o, Ob.Out.if.join(o_t, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}))})),
    +n => s => Out.bytes(e_t, No.rows(),
      Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
        Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0), Code.bytes(b, ctx, d0, n, s)))))):
  (_, (+fwa, hba)) = ha_all
  +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
  +oa = Ob.Out.code(a, ctx, d0, oa0)
  +w_a = K.p2.fst(Owns(Ot.tabs(oa)), Subs(Ot.tabs(oa0), Ot.tabs(oa)), fwa)
  +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
  +w_b0 = {(%Equal.sym(Ob.Tables, Ob.Out.tables(oa), Ot.tabs(oa), out.tables.eq(oa)) : Owns(_); w_a) : Owns(Ot.tabs(ob0))}
  step.if.b(o, o_t, e_t, oa, ctx, d0, a, b, pt, ok_t, fw_t, Oj.code.ok(a, ctx, d0, oa0, {==}), fwa, hba, mk_b(w_b0))

def step.when.j(+o: Ob.Out, +o_t: Ob.Out, +e_t: Ob.Out, +oa: Ob.Out, +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>,
  +pt: Pure.at(o, o_t, e_t), +fw_t: Fwd(o, o_t),
  hj: Ot.T2(Wait.ok(Ob.Out.when.join(o_t, oa)),
    Ot.T2(Fwd(o_t, Ob.Out.when.join(o_t, oa)),
      @+n: Nu.Nums -> @+t: Ob.Tables -> @+r: Bs() -> (Subs(Ot.tabs(Ob.Out.when.join(o_t, oa)), t) -> Owns(t) ->
        {Out.bytes(Ob.Out.when.join(o_t, oa), Nu.Rows(n, t), r) ==
         Out.bytes(o_t, Nu.Rows(n, t), Pure.bytes(o0 => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o0), Code.bytes(a, ctx, d0, n, r))) : Bs()})))) ->
  Step1.ok(o, Ob.Out.when.join(o_t, oa),
    +n => s => Out.bytes(e_t, No.rows(), Pure.bytes(o0 => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o0), Code.bytes(a, ctx, d0, n, s)))):
  (okj, (+fwj, hbj)) = hj
  (okj, (fwd.trans(o, o_t, Ob.Out.when.join(o_t, oa), fw_t, fwj),
    +n => +t => +r => sub => ow =>
      +s_j = Pure.bytes(o0 => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o0), Code.bytes(a, ctx, d0, n, r))
      Equal.trans(Bs(), Out.bytes(Ob.Out.when.join(o_t, oa), Nu.Rows(n, t), r), Out.bytes(o_t, Nu.Rows(n, t), s_j),
        Out.bytes(o, Nu.Rows(n, t), Out.bytes(e_t, No.rows(), s_j)),
        hbj(n, t, r, sub, ow), pure_at.bytes(o, o_t, e_t, Nu.Rows(n, t), s_j, pt))))

def step.when.a(+o: Ob.Out, +o_t: Ob.Out, +e_t: Ob.Out, +ctx: Ob.Ctx, +d0: U32, +a: List<&2, Em.Instr>,
  +pt: Pure.at(o, o_t, e_t), +ok_t: Wait.ok(o_t), +fw_t: Fwd(o, o_t),
  ha_all: Code.ok(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)})) ->
  Step1.ok(o, Ob.Out.when.join(o_t, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)})),
    +n => s => Out.bytes(e_t, No.rows(), Pure.bytes(o0 => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o0), Code.bytes(a, ctx, d0, n, s)))):
  (_, (fwa, hba)) = ha_all
  +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
  +oa = Ob.Out.code(a, ctx, d0, oa0)
  step.when.j(o, o_t, e_t, oa, ctx, d0, a, pt, fw_t,
    when_join.ok(o_t, oa, ctx, d0, a, Oj.code.ok(a, ctx, d0, oa0, {==}), ok_t, fwa, hba))

def code.ok(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Wait.ok(o), +w: Owns(Ot.tabs(o))) -> Code.ok(xs, ctx, d, o):
  match xs:
    case Nil{}:
      (ok, (fwd.refl(o, w), +n => +t => +r => sub => ow => {==}))
    case Con{Em.Instr.op{+op}, +rest}:
      +d2 = Ob.Op.next_d(op, d)
      +o1 = Ob.Emit.op(op, ctx, d, o)
      +e1 = Ob.Emit.op(op, ctx, d, Out.empty())
      +pa = pure.at(o0 => Ob.Emit.op(op, ctx, d, o0), pure.op(op, ctx, d), pure.op(op, ctx, d), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      +d2 = U32.inc(d)
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.imm(r0, hi, lo, o0), o)
      +e1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.imm(r0, hi, lo, o0), Out.empty())
      +pa = pure.at(o0 => Ob.Push.with(ctx, d, r0 => o2 => Ob.X.imm(r0, hi, lo, o2), o0),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.imm(r0, hi, lo, o2), +r0 => pure.imm(r0, hi, lo)),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.imm(r0, hi, lo, o2), +r0 => pure.imm(r0, hi, lo)), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.mask{+m}, +rest}:
      +d2 = U32.inc(d)
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.Emit.mask(m, r0, o0), o)
      +e1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.Emit.mask(m, r0, o0), Out.empty())
      +pa = pure.at(o0 => Ob.Push.with(ctx, d, r0 => o2 => Ob.Emit.mask(m, r0, o2), o0),
        pure.push_with(ctx, d, r0 => o2 => Ob.Emit.mask(m, r0, o2), +r0 => pure.mask(m, r0)),
        pure.push_with(ctx, d, r0 => o2 => Ob.Emit.mask(m, r0, o2), +r0 => pure.mask(m, r0)), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.i32{+x}, +rest}:
      +d2 = U32.inc(d)
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.imm32(r0, x, o0), o)
      +e1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.imm32(r0, x, o0), Out.empty())
      +pa = pure.at(o0 => Ob.Push.with(ctx, d, r0 => o2 => Ob.X.imm32(r0, x, o2), o0),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.imm32(r0, x, o2), +r0 => pure.imm32(r0, x)),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.imm32(r0, x, o2), +r0 => pure.imm32(r0, x)), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ctor.f(k, flags, lo, r0, o0), o)
      step.compose(o, o1, rest, ctx, U32.inc(d),
        +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(lo, Ob.Four(Em.Hi(Nu.Lab(n, k), flags), s1)))), s),
        step.ctor.ok(k, flags, lo, ctx, d, o, ok, w),
        +ok1 => +w1 => code.ok(rest, ctx, U32.inc(d), o1, ok1, w1))
    case Con{Em.Instr.kind{+k}, +rest}:
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Kind.f(k, r0, o0), o)
      step.compose(o, o1, rest, ctx, U32.inc(d),
        +n => s => Push.bytes(ctx, d, +r0 => s1 => Pure.bytes(o0 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r0), o0), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), s1))), s),
        step.kind.ok(k, ctx, d, o, ok, w),
        +ok1 => +w1 => code.ok(rest, ctx, U32.inc(d), o1, ok1, w1))
    case Con{Em.Instr.lab{+k}, +rest}:
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Lab.f(k, r0, o0), o)
      step.compose(o, o1, rest, ctx, U32.inc(d),
        +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Lab(n, k), Ob.Four(Em.Hi(Em.Kind.lab(), Em.Flag.data()), s1)))), s),
        step.lab.ok(k, ctx, d, o, ok, w),
        +ok1 => +w1 => code.ok(rest, ctx, U32.inc(d), o1, ok1, w1))
    case Con{Em.Instr.ref{+hi, +s0, +k, +u}, +rest}:
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ref.f(hi, s0, k, u, r0, o0), o)
      step.compose(o, o1, rest, ctx, U32.inc(d),
        +n => s => Push.bytes(ctx, d, +r0 => s1 => By.Put(Ob.Rex(1, 0, 0, Ob.Reg.hi(r0)), By.Put(U32.add(184, Ob.Reg.lo(r0)), Ob.Four(Nu.Fun(n, s0, k, u), Ob.Four(hi, s1)))), s),
        step.ref.ok(hi, s0, k, u, ctx, d, o, ok, w),
        +ok1 => +w1 => code.ok(rest, ctx, U32.inc(d), o1, ok1, w1))
    case Con{Em.Instr.get{+i}, +rest}:
      +d2 = U32.inc(d)
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o0), o)
      +e1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o0), Out.empty())
      +pa = pure.at(o0 => Ob.Push.with(ctx, d, r0 => o2 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o2), o0),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o2), +r0 => pure.load_rbp(r0, Ob.Local.slot(i))),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.load_rbp(r0, Ob.Local.slot(i), o2), +r0 => pure.load_rbp(r0, Ob.Local.slot(i))), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.local(ctx, a, i, o)
      +e1 = Ob.Store.local(ctx, a, i, Out.empty())
      +pa = pure.at(o0 => Ob.Store.local(ctx, a, i, o0), pure.store_local(ctx, a, i), pure.store_local(ctx, a, i), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, a, o, pa, w, code.ok(rest, ctx, a, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.local(ctx, a, i, o)
      +e1 = Ob.Store.local(ctx, a, i, Out.empty())
      +pa = pure.at(o0 => Ob.Store.local(ctx, a, i, o0), pure.store_local(ctx, a, i), pure.store_local(ctx, a, i), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.reg{+i}, +rest}:
      +d2 = U32.inc(d)
      +o1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o0), o)
      +e1 = Ob.Push.with(ctx, d, r0 => o0 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o0), Out.empty())
      +pa = pure.at(o0 => Ob.Push.with(ctx, d, r0 => o2 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o2), o0),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o2), +r0 => pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n))),
        pure.push_with(ctx, d, r0 => o2 => Ob.X.load_base(r0, Ob.R.r15(), U32.shln(i, 3n), o2), +r0 => pure.load_base(r0, Ob.R.r15(), U32.shln(i, 3n))), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.reg(ctx, a, i, o)
      +e1 = Ob.Store.reg(ctx, a, i, Out.empty())
      +pa = pure.at(o0 => Ob.Store.reg(ctx, a, i, o0), pure.store_reg(ctx, a, i), pure.store_reg(ctx, a, i), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, a, o, pa, w, code.ok(rest, ctx, a, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Emit.load(off, ctx, a, o)
      +e1 = Ob.Emit.load(off, ctx, a, Out.empty())
      +pa = pure.at(o0 => Ob.Emit.load(off, ctx, a, o0), pure.load(off, ctx, a), pure.load(off, ctx, a), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.Emit.store(off, ctx, a, b, o)
      +e1 = Ob.Emit.store(off, ctx, a, b, Out.empty())
      +pa = pure.at(o0 => Ob.Emit.store(off, ctx, a, b, o0), pure.store(off, ctx, a, b), pure.store(off, ctx, a, b), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, a, o, pa, w, code.ok(rest, ctx, a, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      +e1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty()))))
      +pa = pure.at(o0 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))),
        pure.load8(ctx, a), pure.load8(ctx, a), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      +e1 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty()))))
      +pa = pure.at(o0 => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))),
        pure.store8(ctx, a, b), pure.store8(ctx, a, b), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, a, o, pa, w, code.ok(rest, ctx, a, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      +e1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), Out.empty())))
      +pa = pure.at(o0 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o0))),
        pure.grow(ctx, a), pure.grow(ctx, a), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      +e1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty()))))
      +pa = pure.at(o0 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))),
        pure.flat_load(ctx, a), pure.flat_load(ctx, a), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      +e1 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), Out.empty()))))
      +pa = pure.at(o0 => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))),
        pure.flat_store(ctx, a, b), pure.flat_store(ctx, a, b), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, a, o, pa, w, code.ok(rest, ctx, a, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      +e1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), Out.empty())))
      +pa = pure.at(o0 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o0))),
        pure.flat_grow(ctx, a), pure.flat_grow(ctx, a), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d, o, pa, w, code.ok(rest, ctx, d, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.call{+u, +k}, +rest}:
      +d2 = U32.inc(U32.sub(d, k))
      +o1 = Ob.Emit.call(u, k, ctx, d, o)
      +e1 = Ob.Emit.call(u, k, ctx, d, Out.empty())
      +pa = pure.at(o0 => Ob.Emit.call(u, k, ctx, d, o0), pure.call(u, k, ctx, d), pure.call(u, k, ctx, d), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, d2, o, pa, w, code.ok(rest, ctx, d2, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.jump{+f, +k0}, +rest}:
      +o1 = Ob.Emit.jump(f, k0, ctx, d, o)
      +base = U32.sub(d, k0)
      step.compose(o, o1, rest, ctx, 0,
        +n => s => Pure.bytes(o0 => Ob.Shift.if(base, k0, ctx, Ob.Copy.args.over(k0, base, ctx, o0)), Jump.fn.bytes(f, n, Pure.bytes(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0), s))),
        step.jump.ok(f, k0, ctx, d, o, ok, w),
        +ok1 => +w1 => code.ok(rest, ctx, 0, o1, ok1, w1))
    case Con{Em.Instr.goto{+t0}, +rest}:
      +o1 = Ob.Emit.goto(t0, ctx, d, o)
      +e1 = Ob.Emit.goto(t0, ctx, d, Out.empty())
      +pa = pure.at(o0 => Ob.Emit.goto(t0, ctx, d, o0), pure.goto(t0, ctx, d), pure.goto(t0, ctx, d), o, ok, {==})
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o), Ot.tabs(o1)), fwd.pure(o, o1, e1, pa, w))
      step.pure(o1, e1, rest, ctx, 0, o, pa, w, code.ok(rest, ctx, 0, o1, pure_at.wait_ok(o, o1, e1, pa), w1))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +e_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), Out.empty()))
      +pt = pure.at(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)), pure.if_test(ctx, d0), pure.if_test(ctx, d0), o, ok, {==})
      +ok_t = pure_at.wait_ok(o, o_t, e_t, pt)
      +fw_t = fwd.pure(o, o_t, e_t, pt, w)
      +w_t = K.p2.fst(Owns(Ot.tabs(o_t)), Subs(Ot.tabs(o), Ot.tabs(o_t)), fw_t)
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +w_a0 = {(%Equal.sym(Ob.Tables, Ob.Out.tables(o_t), Ot.tabs(o_t), out.tables.eq(o_t)) : Owns(_); w_t) : Owns(Ot.tabs(oa0))}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +ob0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)} : Ob.Out}
      +ob = Ob.Out.code(b, ctx, d0, ob0)
      +oj = Ob.Out.if.join(o_t, oa, ob)
      step.compose(o, oj, rest, ctx, d,
        +n => s => Pure.bytes(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)),
          Pure.bytes(o0 => Ob.Out.je(Nat.add(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), Ob.Jmp.len(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})))), o0),
            Code.bytes(a, ctx, d0, n, Pure.bytes(o0 => Ob.Out.jmp(List.length(&2, Word(8n), Code.bytes(b, ctx, d0, n, Nil{})), o0), Code.bytes(b, ctx, d0, n, s))))),
        step.if.a(o, o_t, e_t, ctx, d0, a, b, pt, ok_t, fw_t, code.ok(a, ctx, d0, oa0, Unit{}, w_a0), +w_b0 => code.ok(b, ctx, d0, ob0, Unit{}, w_b0)),
        +okj => +wj => code.ok(rest, ctx, d, oj, okj, wj))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +e_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), Out.empty()))
      +pt = pure.at(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)), pure.if_test(ctx, d0), pure.if_test(ctx, d0), o, ok, {==})
      +ok_t = pure_at.wait_ok(o, o_t, e_t, pt)
      +fw_t = fwd.pure(o, o_t, e_t, pt, w)
      +w_t = K.p2.fst(Owns(Ot.tabs(o_t)), Subs(Ot.tabs(o), Ot.tabs(o_t)), fw_t)
      +oa0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)} : Ob.Out}
      +w_a0 = {(%Equal.sym(Ob.Tables, Ob.Out.tables(o_t), Ot.tabs(o_t), out.tables.eq(o_t)) : Owns(_); w_t) : Owns(Ot.tabs(oa0))}
      +oa = Ob.Out.code(a, ctx, d0, oa0)
      +oj = Ob.Out.when.join(o_t, oa)
      step.compose(o, oj, rest, ctx, d0,
        +n => s => Pure.bytes(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)),
          Pure.bytes(o0 => Ob.Out.je(List.length(&2, Word(8n), Code.bytes(a, ctx, d0, n, Nil{})), o0), Code.bytes(a, ctx, d0, n, s))),
        step.when.a(o, o_t, e_t, ctx, d0, a, pt, ok_t, fw_t, code.ok(a, ctx, d0, oa0, Unit{}, w_a0)),
        +okj => +wj => code.ok(rest, ctx, d0, oj, okj, wj))

def body.bytes.app(b: Em.Body, +n: Nu.Nums, +r: Bs()) -> {Body.bytes(b, n, r) == K.app(Word(8n), Body.bytes(b, n, Nil{}), r) : Bs()}:
  match b:
    case Em.Body{+ty, +ls, +xs}:
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +st = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
      +ctx = {Ob.Ctx{m, Ob.Spills.of(Ob.Depth.peak(st))} : Ob.Ctx}
      +e0 = Pure.bytes(o => Ob.X.epilogue(o), Nil{})
      +e1 = Pure.bytes(o => Ob.X.epilogue(o), r)
      +he = out.bytes.app(Ob.X.epilogue(Out.empty()), No.rows(), r)
      +c0 = Code.bytes(xs, ctx, 0, n, e0)
      +c1 = Code.bytes(xs, ctx, 0, n, e1)
      +hc = Equal.trans(Bs(), c1, K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e1), K.app(Word(8n), c0, r),
        code.bytes.app(xs, ctx, 0, n, e1),
        Equal.trans(Bs(), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e1), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), K.app(Word(8n), e0, r)), K.app(Word(8n), c0, r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), x), e1, K.app(Word(8n), e0, r), he),
          Equal.trans(Bs(), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), K.app(Word(8n), e0, r)), K.app(Word(8n), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e0), r), K.app(Word(8n), c0, r),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e0), r), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), K.app(Word(8n), e0, r)), K.app.assoc(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e0, r)),
            Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e0), c0,
              Equal.sym(Bs(), c0, K.app(Word(8n), Code.bytes(xs, ctx, 0, n, Nil{}), e0), code.bytes.app(xs, ctx, 0, n, e0))))))
      app.pure(Ob.Out.prologue(p, ctx, Out.empty()), c0, c1, r, hc)

def Body.ok.ty(+b: Em.Body, +t: Ob.Tables) -> Type:
  Ot.T2(Fwd(Oj.Start(t), Oj.Body.out(b, t)),
    @+n: Nu.Nums -> @+t2: Ob.Tables -> (Subs(Ot.tabs(Oj.Body.out(b, t)), t2) -> Owns(t2) ->
      K.P2({Out.bytes(Oj.Body.out(b, t), Nu.Rows(n, t2), Nil{}) == Body.bytes(b, n, Nil{}) : Bs()},
           {Ot.size(Oj.Body.out(b, t)) == List.length(&2, Word(8n), Body.bytes(b, n, Nil{})) : Nat})))

def body.ok.after(+ty: U32, +ls: Maybe<&2, U32>, +xs: List<&2, Em.Instr>, +t: Ob.Tables, +p: U32, +ctx: Ob.Ctx,
  +o1: Ob.Out, +e1: Ob.Out, +p1: Pure.at(Oj.Start(t), o1, e1), +fw1: Fwd(Oj.Start(t), o1),
  h2: Code.ok(xs, ctx, 0, o1),
  h_ok: Ot.Ok(Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, o1)))) ->
  Ot.T2(Fwd(Oj.Start(t), Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, o1))),
    @+n: Nu.Nums -> @+t2: Ob.Tables -> (Subs(Ot.tabs(Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, o1))), t2) -> Owns(t2) ->
      K.P2({Out.bytes(Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, o1)), Nu.Rows(n, t2), Nil{}) == Out.bytes(e1, No.rows(), Code.bytes(xs, ctx, 0, n, Pure.bytes(o => Ob.X.epilogue(o), Nil{}))) : Bs()},
           {Ot.size(Ob.X.epilogue(Ob.Out.code(xs, ctx, 0, o1))) == List.length(&2, Word(8n), Out.bytes(e1, No.rows(), Code.bytes(xs, ctx, 0, n, Pure.bytes(o => Ob.X.epilogue(o), Nil{})))) : Nat}))):
  (ok2, (+fw2, hb2)) = h2
  +o0 = Oj.Start(t)
  +o2 = Ob.Out.code(xs, ctx, 0, o1)
  +w2 = K.p2.fst(Owns(Ot.tabs(o2)), Subs(Ot.tabs(o1), Ot.tabs(o2)), fw2)
  +o3 = Ob.X.epilogue(o2)
  +e3 = Ob.X.epilogue(Out.empty())
  +p3 = pure.at(o => Ob.X.epilogue(o), pure.epilogue(), pure.epilogue(), o2, ok2, {==})
  +fw3 = fwd.pure(o2, o3, e3, p3, w2)
  +et3 = pure_at.tabs(o2, o3, e3, p3)
  (fwd.trans(o0, o1, o3, fw1, fwd.trans(o1, o2, o3, fw2, fw3)),
    +n => +t2 => sub => ow =>
      +sub2 = {(%et3 : Subs(_, t2); sub) : Subs(Ot.tabs(o2), t2)}
      +s_ep = Pure.bytes(o => Ob.X.epilogue(o), Nil{})
      +s_cd = Code.bytes(xs, ctx, 0, n, s_ep)
      +eb = Equal.trans(Bs(), Out.bytes(o3, Nu.Rows(n, t2), Nil{}), Out.bytes(o2, Nu.Rows(n, t2), s_ep), Out.bytes(e1, No.rows(), s_cd),
        pure_at.bytes(o2, o3, e3, Nu.Rows(n, t2), Nil{}, p3),
        Equal.trans(Bs(), Out.bytes(o2, Nu.Rows(n, t2), s_ep), Out.bytes(o1, Nu.Rows(n, t2), s_cd), Out.bytes(e1, No.rows(), s_cd),
          hb2(n, t2, s_ep, sub2, ow), pure_at.bytes(o0, o1, e1, Nu.Rows(n, t2), s_cd, p1)))
      +es = Equal.trans(Nat, Ot.size(o3), List.length(&2, Word(8n), Out.bytes(o3, Nu.Rows(n, t2), Nil{})), List.length(&2, Word(8n), Out.bytes(e1, No.rows(), s_cd)),
        Equal.sym(Nat, List.length(&2, Word(8n), Out.bytes(o3, Nu.Rows(n, t2), Nil{})), Ot.size(o3), out.len.nil(o3, Nu.Rows(n, t2), h_ok)),
        Equal.cong(Bs(), Nat, x => List.length(&2, Word(8n), x), Out.bytes(o3, Nu.Rows(n, t2), Nil{}), Out.bytes(e1, No.rows(), s_cd), eb))
      (eb, es))

def body.ok(b: Em.Body, +t: Ob.Tables, +w: Owns(t)) -> Body.ok.ty(b, t):
  match b:
    case Em.Body{+ty, +ls, +xs}:
      +p = Ob.Body.arity(ty)
      +m = Ob.Locals.total(p, ls)
      +st = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
      +ctx = {Ob.Ctx{m, Ob.Spills.of(Ob.Depth.peak(st))} : Ob.Ctx}
      +o0 = Oj.Start(t)
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +e1 = Ob.Out.prologue(p, ctx, Out.empty())
      +p1 = pure.at(o => Ob.Out.prologue(p, ctx, o), pure.prologue(p, ctx), pure.prologue(p, ctx), o0, Unit{}, {==})
      +ok1 = pure_at.wait_ok(o0, o1, e1, p1)
      +fw1 = fwd.pure(o0, o1, e1, p1, w)
      +w1 = K.p2.fst(Owns(Ot.tabs(o1)), Subs(Ot.tabs(o0), Ot.tabs(o1)), fw1)
      body.ok.after(ty, ls, xs, t, p, ctx, o1, e1, p1, fw1, code.ok(xs, ctx, 0, o1, ok1, w1), Oj.body.ok(Em.Body{ty, ls, xs}, t))

# Object body invariants (Data-level, matching homes.bend & laid_bytes.bend)
# --------------------------------------------------------------------------

def One(+b: Ob.Body, +em: Em.Body, +n: Nu.Nums, +t: Ob.Tables) -> Data:
  K.P2({Oj.Body.t(b) == Body.t_out(em) : U32},
    K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, t), Nil{}) == Body.bytes(em, n, Nil{}) : Bs()},
      {Oj.Body.size(b) == List.length(&2, Word(8n), Body.bytes(em, n, Nil{})) : Nat}))

def All(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables) -> Data:
  match bs fs:
    case Nil{} Nil{}:
      Unit
    case Con{b, rest} Con{f, more}:
      K.P2(One(b, f, n, t), All(rest, more, n, t))
    case _ _:
      {True{} == False{} : Bool}

def one.bytes(b: Ob.Body, +em: Em.Body, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), h: One(b, em, n, t)) ->
  {Ob.Body.bytes(b, Nu.Rows(n, t), r) == Piece.bytes(em, n, r) : Bs()}:
  match b:
    case Ob.Body{+ty, +sz, +ps}:
      (et, r1) = h
      (eb0, es) = r1
      +eb = Equal.trans(Bs(), Ob.Parts.bytes(ps, Nu.Rows(n, t), r), K.app(Word(8n), Ob.Parts.bytes(ps, Nu.Rows(n, t), Nil{}), r), Body.bytes(em, n, r),
        parts.bytes.app(ps, Nu.Rows(n, t), Nil{}, r),
        Equal.trans(Bs(), K.app(Word(8n), Ob.Parts.bytes(ps, Nu.Rows(n, t), Nil{}), r), K.app(Word(8n), Body.bytes(em, n, Nil{}), r), Body.bytes(em, n, r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), Ob.Parts.bytes(ps, Nu.Rows(n, t), Nil{}), Body.bytes(em, n, Nil{}), eb0),
          Equal.sym(Bs(), Body.bytes(em, n, r), K.app(Word(8n), Body.bytes(em, n, Nil{}), r), body.bytes.app(em, n, r))))
      %Equal.sym(Nat, sz, List.length(&2, Word(8n), Body.bytes(em, n, Nil{})), es) :
        {Ob.Four(U32.from_nat(_), Ob.Four(Ob.Nat.hi32(_), Ob.Four(ty, Ob.Four(0, Ob.Parts.bytes(ps, Nu.Rows(n, t), r))))) == Piece.bytes(em, n, r) : Bs()}
      %Equal.sym(U32, ty, Body.t_out(em), et) :
        {Ob.Four(U32.from_nat(List.length(&2, Word(8n), Body.bytes(em, n, Nil{}))), Ob.Four(Ob.Nat.hi32(List.length(&2, Word(8n), Body.bytes(em, n, Nil{}))), Ob.Four(_, Ob.Four(0, Ob.Parts.bytes(ps, Nu.Rows(n, t), r))))) == Piece.bytes(em, n, r) : Bs()}
      Equal.cong(Bs(), Bs(), x => Ob.Four(U32.from_nat(List.length(&2, Word(8n), Body.bytes(em, n, Nil{}))), Ob.Four(Ob.Nat.hi32(List.length(&2, Word(8n), Body.bytes(em, n, Nil{}))), Ob.Four(Body.t_out(em), Ob.Four(0, x)))),
        Ob.Parts.bytes(ps, Nu.Rows(n, t), r), Body.bytes(em, n, r), eb)

def one.room(b: Ob.Body, +em: Em.Body, +n: Nu.Nums, +t: Ob.Tables, h: One(b, em, n, t)) ->
  {Ob.Body.room(b) == List.length(&2, Word(8n), Piece.bytes(em, n, Nil{})) : Nat}:
  match b:
    case Ob.Body{+ty, +sz, +ps}:
      (_, r1) = h
      (_, es) = r1
      Equal.cong(Nat, Nat, x => Nat.add(16n, x), sz, List.length(&2, Word(8n), Body.bytes(em, n, Nil{})), es)

def piece.bytes.app(+em: Em.Body, +n: Nu.Nums, +r: Bs()) -> {Piece.bytes(em, n, r) == K.app(Word(8n), Piece.bytes(em, n, Nil{}), r) : Bs()}:
  +sz = List.length(&2, Word(8n), Body.bytes(em, n, Nil{}))
  Equal.cong(Bs(), Bs(), x => Ob.Four(U32.from_nat(sz), Ob.Four(Ob.Nat.hi32(sz), Ob.Four(Body.t_out(em), Ob.Four(0, x)))),
    Body.bytes(em, n, r), K.app(Word(8n), Body.bytes(em, n, Nil{}), r), body.bytes.app(em, n, r))

def Filler.piece(r: Bs()) -> Bs():
  Ob.Four(2, Ob.Four(0, Ob.Four(0, Ob.Four(0, By.Put(15, By.Put(11, r))))))

def filler.bytes(+t: Ob.Rows, +r: Bs()) -> {Ob.Body.bytes(Ob.Body.filler(), t, r) == Filler.piece(r) : Bs()}:
  {==}

def filler.room() -> {Ob.Body.room(Ob.Body.filler()) == List.length(&2, Word(8n), Filler.piece(Nil{})) : Nat}:
  {==}

def filler.piece.app(+r: Bs()) -> {Filler.piece(r) == K.app(Word(8n), Filler.piece(Nil{}), r) : Bs()}:
  {==}

def no.tabs() -> Owns(Oj.Obj.tabs(Ob.Obj.empty())):
  (Unit{}, (Unit{}, (Unit{}, Unit{})))

def Obj.fwd(-a: Ob.Obj, -b: Ob.Obj) -> Data:
  K.P2(Owns(Oj.Obj.tabs(b)), Subs(Oj.Obj.tabs(a), Oj.Obj.tabs(b)))

def obj.fwd.own(-a: Ob.Obj, -b: Ob.Obj, h: Obj.fwd(a, b)) -> Owns(Oj.Obj.tabs(b)):
  (w, _) = h
  w

def with.fwd(o: Ob.Out, -ty: U32, -k: Nat, -z: Nat, -bs: List<&2, Ob.Body>, -t0: Ob.Tables, h: Fwd(Oj.Start(t0), o)) ->
  K.P2(Owns(Oj.Obj.tabs(Ob.Obj.with(o, ty, k, z, bs))), Subs(t0, Oj.Obj.tabs(Ob.Obj.with(o, ty, k, z, bs)))):
  match o:
    case Ob.Out{_, _, _, _, _}:
      h

def add.fwd.go(+em: Em.Body, +tb: Ob.Tables, -k: Nat, -z: Nat, -bs: List<&2, Ob.Body>, h: Body.ok.ty(em, tb)) ->
  K.P2(Owns(Oj.Obj.tabs(Ob.Obj.with(Oj.Body.out(em, tb), Body.t_out(em), k, z, bs))), Subs(tb, Oj.Obj.tabs(Ob.Obj.with(Oj.Body.out(em, tb), Body.t_out(em), k, z, bs)))):
  (fw, _) = h
  with.fwd(Oj.Body.out(em, tb), Body.t_out(em), k, z, bs, tb, fw)

def add.fwd(b: Em.Body, o: Ob.Obj, w: Owns(Oj.Obj.tabs(o))) -> Obj.fwd(o, Ob.Obj.add(b, o)):
  match b o:
    case Em.Body{+ty, +ls, +xs} Ob.Obj{+k, +z, +bs, +tb}:
      +em = {Em.Body{ty, ls, xs} : Em.Body}
      add.fwd.go(em, tb, k, z, bs, body.ok(em, tb, w))

def adds.fwd(fs: List<&2, Em.Body>, +o: Ob.Obj, +w: Owns(Oj.Obj.tabs(o))) -> Obj.fwd(o, Oj.adds(fs, o)):
  match fs:
    case Nil{}:
      (w, subs.refl(Oj.Obj.tabs(o)))
    case Con{+f, +rest}:
      +h1 = add.fwd(f, o, w)
      +w1 = obj.fwd.own(o, Ob.Obj.add(f, o), h1)
      +s1 = K.p2.snd(Owns(Oj.Obj.tabs(Ob.Obj.add(f, o))), Subs(Oj.Obj.tabs(o), Oj.Obj.tabs(Ob.Obj.add(f, o))), h1)
      +h2 = adds.fwd(rest, Ob.Obj.add(f, o), w1)
      +w2 = K.p2.fst(Owns(Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o)))), Subs(Oj.Obj.tabs(Ob.Obj.add(f, o)), Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o)))), h2)
      +s2 = K.p2.snd(Owns(Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o)))), Subs(Oj.Obj.tabs(Ob.Obj.add(f, o)), Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o)))), h2)
      (w2, subs.trans(Oj.Obj.tabs(o), Oj.Obj.tabs(Ob.Obj.add(f, o)), Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o))), s1, s2))

def with.one(o: Ob.Out, +ty: U32, +em: Em.Body, +n: Nu.Nums, +t: Ob.Tables, +k: Nat, +z: Nat, +bs: List<&2, Ob.Body>,
  +fs: List<&2, Em.Body>,
  ety: {ty == Body.t_out(em) : U32},
  eb: {Out.bytes(o, Nu.Rows(n, t), Nil{}) == Body.bytes(em, n, Nil{}) : Bs()},
  es: {Ot.size(o) == List.length(&2, Word(8n), Body.bytes(em, n, Nil{})) : Nat},
  rest: All(bs, fs, n, t)) ->
  All(Oj.Obj.bs(Ob.Obj.with(o, ty, k, z, bs)), Con{em, fs}, n, t):
  match o:
    case Ob.Out{_, _, _, _, _}:
      ((ety, (eb, es)), rest)

def add.all.with(+out: Ob.Out, +em: Em.Body, +n: Nu.Nums, +t: Ob.Tables, +k: Nat, +z: Nat, +bs: List<&2, Ob.Body>, +fs: List<&2, Em.Body>,
  p: K.P2({Out.bytes(out, Nu.Rows(n, t), Nil{}) == Body.bytes(em, n, Nil{}) : Bs()}, {Ot.size(out) == List.length(&2, Word(8n), Body.bytes(em, n, Nil{})) : Nat}),
  rest: All(bs, fs, n, t)) ->
  All(Oj.Obj.bs(Ob.Obj.with(out, Body.t_out(em), k, z, bs)), Con{em, fs}, n, t):
  (eb, es) = p
  with.one(out, Body.t_out(em), em, n, t, k, z, bs, fs, {==}, eb, es, rest)

def add.all.go(+em: Em.Body, +tb: Ob.Tables, +n: Nu.Nums, +t: Ob.Tables, +k: Nat, +z: Nat, +bs: List<&2, Ob.Body>, +fs: List<&2, Em.Body>,
  ow: Owns(t), sub: Subs(Oj.Obj.tabs(Ob.Obj.with(Oj.Body.out(em, tb), Body.t_out(em), k, z, bs)), t),
  h: Body.ok.ty(em, tb),
  rest: All(bs, fs, n, t)) ->
  All(Oj.Obj.bs(Ob.Obj.with(Oj.Body.out(em, tb), Body.t_out(em), k, z, bs)), Con{em, fs}, n, t):
  (_, hb) = h
  +out = Oj.Body.out(em, tb)
  +sub_o = {(%Oj.with.tabs(out, Body.t_out(em), k, z, bs) : Subs(_, t); sub) : Subs(Ot.tabs(out), t)}
  add.all.with(out, em, n, t, k, z, bs, fs, hb(n, t, sub_o, ow), rest)

def add.all(f: Em.Body, o: Ob.Obj, +fs: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables,
  +w: Owns(Oj.Obj.tabs(o)), ow: Owns(t), sub: Subs(Oj.Obj.tabs(Ob.Obj.add(f, o)), t),
  rest: All(Oj.Obj.bs(o), fs, n, t)) ->
  All(Oj.Obj.bs(Ob.Obj.add(f, o)), Con{f, fs}, n, t):
  match f o:
    case Em.Body{+ty, +ls, +xs} Ob.Obj{+k, +z, +bs, +tb}:
      +em = {Em.Body{ty, ls, xs} : Em.Body}
      add.all.go(em, tb, n, t, k, z, bs, fs, ow, sub, body.ok(em, tb, w), rest)

def adds.all(fs: List<&2, Em.Body>, +o: Ob.Obj, +gs: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables,
  +w: Owns(Oj.Obj.tabs(o)), +ow: Owns(t), +sub: Subs(Oj.Obj.tabs(Oj.adds(fs, o)), t),
  acc: All(Oj.Obj.bs(o), gs, n, t)) ->
  All(Oj.Obj.bs(Oj.adds(fs, o)), K.rev(Em.Body, fs, gs), n, t):
  match fs:
    case Nil{}:
      acc
    case Con{+f, +rest}:
      +o1 = Ob.Obj.add(f, o)
      +h1 = add.fwd(f, o, w)
      +w1 = obj.fwd.own(o, o1, h1)
      +h2 = adds.fwd(rest, o1, w1)
      +s12 = K.p2.snd(Owns(Oj.Obj.tabs(Oj.adds(rest, o1))), Subs(Oj.Obj.tabs(o1), Oj.Obj.tabs(Oj.adds(rest, o1))), h2)
      +sub1 = subs.trans(Oj.Obj.tabs(o1), Oj.Obj.tabs(Oj.adds(rest, o1)), t, s12, sub)
      adds.all(rest, o1, Con{f, gs}, n, t, w1, ow, sub, add.all(f, o, gs, n, t, w, ow, sub1, acc))
