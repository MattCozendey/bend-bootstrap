import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ./down.bend as Down
import ./facts.bend as F
import ./leb.bend as L
import ./arith.bend as A
import ./decode_shrink.bend as S
import ./decode_parts.bend as P
import ./decode_instrs.bend as I
import ./decode_code.bend as C

# Decoding: modules
# =================
#
# On every list of bytes w that the old decoder (Wasm/i32/impl.bend) reads as a module
# o, the decoder (decode.bend) reads a module that Down turns into o
# (decode, at the end). The sections are the same, but for their ids: the
# old decoder's are U32, the decoder's Nat (secs).

# Sections
# --------

# the decoder's section of an old one
def sec(s: Old.Wasm.Section) -> Dc.Wasm.Section:
  match s:
    case Old.Wasm.Section{id, c}:
      Dc.Wasm.Section{U32.to_nat(id), c}

def secs(ss: List<&2, Old.Wasm.Section>) -> List<&2, Dc.Wasm.Section>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{sec(s), secs(rest)}

def sconv(m: Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Section>>) -> Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>:
  match m:
    case None{}:
      None{}
    case Some{Old.Wasm.Decoded{s, r}}:
      Some{Dc.Wasm.Decoded{sec(s), r}}

def to_nat.zero(m: Nat) -> {Word.to_nat(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Word.to_nat(p, Word.zero(p)), 0n, to_nat.zero(p)) : {Nat.double(_) == 0n : Nat}
      {==}

def to_nat.pad(n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      to_nat.zero(m)
    case 1n+(+p):
      match w:
        case WCon{+h, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+Nat.add(p, m), WCon{h, Sd.Word.pad(p, m, t)}), A.tn(h, Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t))), A.tn.eq(Nat.add(p, m), h, Sd.Word.pad(p, m, t))) :
            {_ == Word.to_nat(1n+p, WCon{h, t}) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{h, t}), A.tn(h, Word.to_nat(p, t)), A.tn.eq(p, h, t)) :
            {A.tn(h, Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t))) == _ : Nat}
          %Equal.sym(Nat, Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t), to_nat.pad(p, m, t)) : {A.tn(h, _) == A.tn(h, Word.to_nat(p, t)) : Nat}
          {==}

def sec.take(+b: Word(8n), m: Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>) ->
  {sconv(Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Section, m, c => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Section{Sd.Byte.to_u32(b), c}, r2}})) ==
    Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, c => Dc.Wasm.Section{Word.to_nat(8n, b), c}, F.conv(List<&2, Word(8n)>, m)) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{+c, +r2}}:
      %Equal.sym(Nat, Word.to_nat(Nat.add(8n, 24n), Sd.Word.pad(8n, 24n, b)), Word.to_nat(8n, b), to_nat.pad(8n, 24n, b)) : {Some{Dc.Wasm.Decoded{Dc.Wasm.Section{_, c}, r2}} == Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, b), c}, r2}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
      {==}

def sec.count(+b: Word(8n), m: Maybe<&2, Old.Wasm.Decoded<Nat>>) ->
  {sconv(Old.Wasm.decode.bind(Nat, Old.Wasm.Section, m, n => r =>
    Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Section, Old.Wasm.decode.take(n, r), c => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Section{Sd.Byte.to_u32(b), c}, r2}}))) ==
    Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, F.conv(Nat, m), n => r =>
      Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, c => Dc.Wasm.Section{Word.to_nat(8n, b), c}, Dc.Wasm.decode.take(n, r))) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{+n, +r}}:
      %F.take(n, r) : {sconv(Old.Wasm.decode.bind(List<&2, Word(8n)>, Old.Wasm.Section, Old.Wasm.decode.take(n, r), c => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Section{Sd.Byte.to_u32(b), c}, r2}})) ==
        Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, c => Dc.Wasm.Section{Word.to_nat(8n, b), c}, _) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
      sec.take(b, Old.Wasm.decode.take(n, r))

# a section (spec 5.5.2)
def section(bs: List<&2, Word(8n)>) -> {sconv(Old.Wasm.decode.section(bs)) == Dc.Wasm.decode.section(bs) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %P.count(rest) : {sconv(Old.Wasm.decode.section(Con{b, rest})) == Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, _, n => r =>
        Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, c => Dc.Wasm.Section{Word.to_nat(8n, b), c}, Dc.Wasm.decode.take(n, r))) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
      sec.count(b, Old.Wasm.decode.count(rest))

def MS() -> Type:
  Maybe<&2, List<&2, Dc.Wasm.Section>>

def secs.map(m: Maybe<&2, List<&2, Old.Wasm.Section>>) -> MS():
  Maybe.map(&2, List<&2, Old.Wasm.Section>, List<&2, Dc.Wasm.Section>, l => secs(l), m)

def secs.cons(+s: Old.Wasm.Section, m: Maybe<&2, List<&2, Old.Wasm.Section>>) ->
  {secs.map(Old.Wasm.decode.sections.cons(s, m)) == Dc.Wasm.decode.sections.cons(sec(s), secs.map(m)) : MS()}:
  match m:
    case None{}:
      {==}
    case Some{l}:
      {==}

def secs.got(+f: Nat, m: Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Section>>,
  ih: @r:List<&2, Word(8n)> -> {secs.map(Old.Wasm.decode.sections(f, r)) == Dc.Wasm.decode.sections(f, r) : MS()}
) -> {secs.map(Old.Wasm.decode.sections.got(m, r => Old.Wasm.decode.sections(f, r))) == Dc.Wasm.decode.sections.got(sconv(m), r => Dc.Wasm.decode.sections(f, r)) : MS()}:
  match m:
    case None{}:
      {==}
    case Some{Old.Wasm.Decoded{+s, +r}}:
      %ih(r) : {secs.map(Old.Wasm.decode.sections.cons(s, Old.Wasm.decode.sections(f, r))) == Dc.Wasm.decode.sections.cons(sec(s), _) : MS()}
      secs.cons(s, Old.Wasm.decode.sections(f, r))

# the sections of a module (spec 5.5.17)
def sections(fuel: Nat, bs: List<&2, Word(8n)>) -> {secs.map(Old.Wasm.decode.sections(fuel, bs)) == Dc.Wasm.decode.sections(fuel, bs) : MS()}:
  match fuel bs:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+(+f) Con{+b, +rest}:
      %section(Con{b, rest}) : {secs.map(Old.Wasm.decode.sections(1n+f, Con{b, rest})) == Dc.Wasm.decode.sections.got(_, r => Dc.Wasm.decode.sections(f, r)) : MS()}
      secs.got(f, Old.Wasm.decode.section(Con{b, rest}), r => sections(f, r))

# Section ids
# -----------

def kc(-G: Type, e1: Bool, e3: Bool, e5: Bool, e7: Bool, e10: Bool, e11: Bool,
  h: {Bool.or(Bool.or(Bool.or(Bool.or(Bool.or(e1, e3), e5), e7), e10), e11) == True{} : Bool},
  k1: {e1 == True{} : Bool} -> G, k3: {e3 == True{} : Bool} -> G, k5: {e5 == True{} : Bool} -> G,
  k7: {e7 == True{} : Bool} -> G, k10: {e10 == True{} : Bool} -> G, k11: {e11 == True{} : Bool} -> G
) -> G:
  match e1:
    case True{}:
      k1({==})
    case False{}:
      match e3:
        case True{}:
          k3({==})
        case False{}:
          match e5:
            case True{}:
              k5({==})
            case False{}:
              match e7:
                case True{}:
                  k7({==})
                case False{}:
                  match e10:
                    case True{}:
                      k10({==})
                    case False{}:
                      match e11:
                        case True{}:
                          k11({==})
                        case False{}:
                          F.ft(G, h)

# a section id of the old subset is one of 1, 3, 5, 7, 10 and 11
def known.cases(-G: Type, +id: U32, h: {Old.Wasm.section.is_known(id) == True{} : Bool},
  k1: {1 == id : U32} -> G, k3: {3 == id : U32} -> G, k5: {5 == id : U32} -> G, k7: {7 == id : U32} -> G, k10: {10 == id : U32} -> G, k11: {11 == id : U32} -> G
) -> G:
  kc(G, U32.is_eq(id, 1), U32.is_eq(id, 3), U32.is_eq(id, 5), U32.is_eq(id, 7), U32.is_eq(id, 10), U32.is_eq(id, 11), h,
    +e => k1(Equal.sym(U32, id, 1, F.u32.eq(id, 1, e))), +e => k3(Equal.sym(U32, id, 3, F.u32.eq(id, 3, e))), +e => k5(Equal.sym(U32, id, 5, F.u32.eq(id, 5, e))), +e => k7(Equal.sym(U32, id, 7, F.u32.eq(id, 7, e))), +e => k10(Equal.sym(U32, id, 10, F.u32.eq(id, 10, e))), +e => k11(Equal.sym(U32, id, 11, F.u32.eq(id, 11, e))))

# the last id before a section: none, 0, or an id of the old subset
def LK(+last: U32) -> Bool:
  Bool.or(U32.is_eq(last, 0), Old.Wasm.section.is_known(last))

def lc.z(-G: Type, z: Bool, +last: U32, ez: {U32.is_eq(last, 0) == z : Bool}, hl: {Bool.or(z, Old.Wasm.section.is_known(last)) == True{} : Bool},
  k0: {0 == last : U32} -> G, k1: {1 == last : U32} -> G, k3: {3 == last : U32} -> G, k5: {5 == last : U32} -> G, k7: {7 == last : U32} -> G, k10: {10 == last : U32} -> G, k11: {11 == last : U32} -> G
) -> G:
  match z:
    case True{}:
      k0(Equal.sym(U32, last, 0, F.u32.eq(last, 0, ez)))
    case False{}:
      known.cases(G, last, hl, k1, k3, k5, k7, k10, k11)

def lcases(-G: Type, +last: U32, hl: {LK(last) == True{} : Bool},
  k0: {0 == last : U32} -> G, k1: {1 == last : U32} -> G, k3: {3 == last : U32} -> G, k5: {5 == last : U32} -> G, k7: {7 == last : U32} -> G, k10: {10 == last : U32} -> G, k11: {11 == last : U32} -> G
) -> G:
  lc.z(G, U32.is_eq(last, 0), last, {==}, hl, k0, k1, k3, k5, k7, k10, k11)

def rk.v1(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(1, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 1), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 1, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 3), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 3, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 5), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 5, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 7), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 7, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 10), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 10, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(1)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(1, 11), U32.is_gt(1, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(1, x), 11, last, e), hg)))

def rk.v3(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(3, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(3, 3), U32.is_gt(3, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(3, x), 3, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(3, 5), U32.is_gt(3, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(3, x), 5, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(3, 7), U32.is_gt(3, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(3, x), 7, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(3, 10), U32.is_gt(3, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(3, x), 10, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(3)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(3, 11), U32.is_gt(3, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(3, x), 11, last, e), hg)))

def rk.v5(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(5, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(5, 5), U32.is_gt(5, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(5, x), 5, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(5, 7), U32.is_gt(5, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(5, x), 7, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(5, 10), U32.is_gt(5, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(5, x), 10, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(5)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(5, 11), U32.is_gt(5, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(5, x), 11, last, e), hg)))

def rk.v7(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(7, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(7, 7), U32.is_gt(7, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(7, x), 7, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(7, 10), U32.is_gt(7, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(7, x), 10, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(7)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(7, 11), U32.is_gt(7, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(7, x), 11, last, e), hg)))

def rk.v10(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(10, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(10, 10), U32.is_gt(10, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(10, x), 10, last, e), hg)),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(10)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(10, 11), U32.is_gt(10, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(10, x), 11, last, e), hg)))

def rk.v11(+last: U32, hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(11, last) == True{} : Bool}) -> {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  lcases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, last, hl,
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => (%e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(_))) == True{} : Bool}
      {==}),
    +e => F.ft({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(11)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, Equal.trans(Bool, U32.is_gt(11, 11), U32.is_gt(11, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(11, x), 11, last, e), hg)))

def lk.z(z: Bool, +id: U32, h: {Old.Wasm.section.is_known(id) == True{} : Bool}) -> {Bool.or(z, Old.Wasm.section.is_known(id)) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      h

def lk.of(+id: U32, h: {Old.Wasm.section.is_known(id) == True{} : Bool}) -> {LK(id) == True{} : Bool}:
  lk.z(U32.is_eq(id, 0), id, h)

# the ranks of the decoder grow with the old ids
def rk(+id: U32, +last: U32, hk: {Old.Wasm.section.is_known(id) == True{} : Bool}, +hl: {LK(last) == True{} : Bool}, +hg: {U32.is_gt(id, last) == True{} : Bool}) ->
  {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(id)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  known.cases({Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(id)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}, id, hk,
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v1(last, hl, Equal.trans(Bool, U32.is_gt(1, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 1, id, e), hg)),
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v3(last, hl, Equal.trans(Bool, U32.is_gt(3, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 3, id, e), hg)),
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v5(last, hl, Equal.trans(Bool, U32.is_gt(5, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 5, id, e), hg)),
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v7(last, hl, Equal.trans(Bool, U32.is_gt(7, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 7, id, e), hg)),
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v10(last, hl, Equal.trans(Bool, U32.is_gt(10, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 10, id, e), hg)),
    +e =>
      %e : {Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(_)), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}
      rk.v11(last, hl, Equal.trans(Bool, U32.is_gt(11, last), U32.is_gt(id, last), True{}, Equal.cong(U32, Bool, x => U32.is_gt(x, last), 11, id, e), hg)))

def and.i(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

# the old sections in order are the decoder's in order
def ord(ks: List<&2, Old.Wasm.Section>, +last: U32, +hl: {LK(last) == True{} : Bool},
  +h: {Old.Wasm.sections.is_ordered(ks, last) == True{} : Bool}
) -> {Dc.Wasm.sections.is_ordered(secs(ks), Dc.Wasm.section.rank(U32.to_nat(last))) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Old.Wasm.Section{+id, +c}, +rest}:
      +a = Bool.and(Old.Wasm.section.is_known(id), U32.is_gt(id, last))
      +ha = F.and.l(a, Old.Wasm.sections.is_ordered(rest, id), h)
      +hk = F.and.l(Old.Wasm.section.is_known(id), U32.is_gt(id, last), ha)
      and.i(Nat.is_gt(Dc.Wasm.section.rank(U32.to_nat(id)), Dc.Wasm.section.rank(U32.to_nat(last))),
        Dc.Wasm.sections.is_ordered(secs(rest), Dc.Wasm.section.rank(U32.to_nat(id))),
        rk(id, last, hk, hl, F.and.r(Old.Wasm.section.is_known(id), U32.is_gt(id, last), ha)),
        ord(rest, id, lk.of(id, hk), F.and.r(a, Old.Wasm.sections.is_ordered(rest, id), h)))

# U32 are equal as their numbers
def eq.nat(+a: U32, +b: U32) -> {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == U32.is_eq(a, b) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Word.to_nat(32n, x), Word.to_nat(32n, y)), Word.cmp(32n, x, y), A.cmp.nat(32n, x, y))

def find.z(z: Bool, +c: List<&2, Word(8n)>, -m: Maybe<&2, List<&2, Word(8n)>>, -n: Maybe<&2, List<&2, Word(8n)>>, ih: {m == n : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Dc.Wasm.sections.find.if(z, c, u => m) == Old.Wasm.sections.find.if(z, c, u => n) : Maybe<&2, List<&2, Word(8n)>>}:
  match z:
    case True{}:
      {==}
    case False{}:
      ih

# the content of the section of an id
def find.eq(ks: List<&2, Old.Wasm.Section>, +k: U32) -> {Dc.Wasm.sections.find(secs(ks), U32.to_nat(k)) == Old.Wasm.sections.find(ks, k) : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Old.Wasm.Section{+id, +c}, +rest}:
      %Equal.sym(Bool, Nat.is_eq(U32.to_nat(id), U32.to_nat(k)), U32.is_eq(id, k), eq.nat(id, k)) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), U32.to_nat(k))) == Old.Wasm.sections.find(Con{Old.Wasm.Section{id, c}, rest}, k) : Maybe<&2, List<&2, Word(8n)>>}
      find.z(U32.is_eq(id, k), c, Dc.Wasm.sections.find(secs(rest), U32.to_nat(k)), Old.Wasm.sections.find(rest, k), find.eq(rest, k))

# no section has an id that the old subset lacks: k, which is none of its ids
def find.none(+k: Nat, ks: List<&2, Old.Wasm.Section>, +last: U32, +h1: {Nat.is_eq(1n, k) == False{} : Bool}, +h3: {Nat.is_eq(3n, k) == False{} : Bool}, +h5: {Nat.is_eq(5n, k) == False{} : Bool}, +h7: {Nat.is_eq(7n, k) == False{} : Bool}, +h10: {Nat.is_eq(10n, k) == False{} : Bool}, +h11: {Nat.is_eq(11n, k) == False{} : Bool},
  +h: {Old.Wasm.sections.is_ordered(ks, last) == True{} : Bool}
) -> {Dc.Wasm.sections.find(secs(ks), k) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Old.Wasm.Section{+id, +c}, +rest}:
      +a = Bool.and(Old.Wasm.section.is_known(id), U32.is_gt(id, last))
      +ha = F.and.l(a, Old.Wasm.sections.is_ordered(rest, id), h)
      +hk = F.and.l(Old.Wasm.section.is_known(id), U32.is_gt(id, last), ha)
      +ih = find.none(k, rest, id, h1, h3, h5, h7, h10, h11, F.and.r(a, Old.Wasm.sections.is_ordered(rest, id), h))
      known.cases({Dc.Wasm.sections.find(secs(Con{Old.Wasm.Section{id, c}, rest}), k) == None{} : Maybe<&2, List<&2, Word(8n)>>}, id, hk,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(1n, k), False{}, h1) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(3n, k), False{}, h3) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(5n, k), False{}, h5) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(7n, k), False{}, h7) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(10n, k), False{}, h10) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih,
        +e =>
          %e : {Dc.Wasm.sections.find.if(Nat.is_eq(U32.to_nat(_), k), c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          %Equal.sym(Bool, Nat.is_eq(11n, k), False{}, h11) : {Dc.Wasm.sections.find.if(_, c, u => Dc.Wasm.sections.find(secs(rest), k)) == None{} : Maybe<&2, List<&2, Word(8n)>>}
          ih)

def find.none2(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 2n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(2n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none4(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 4n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(4n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none13(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 13n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(13n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none6(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 6n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(6n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none8(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 8n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(8n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none9(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 9n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(9n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

def find.none12(ks: List<&2, Old.Wasm.Section>, h: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool}) ->
  {Dc.Wasm.sections.find(secs(ks), 12n) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  find.none(12n, ks, 0, {==}, {==}, {==}, {==}, {==}, {==}, h)

# Custom sections
# ---------------

def DIH(rest: List<&2, Old.Wasm.Section>) -> Type:
  @l2:U32 -> {Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(rest), l2) == True{} : Bool} ->
    {Dc.Wasm.sections.drop_custom(secs(rest)) == secs(Old.Wasm.sections.drop_custom(rest)) : List<&2, Dc.Wasm.Section>}

def dc.name(w: Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, +id: U32, +c: List<&2, Word(8n)>, +rest: List<&2, Old.Wasm.Section>, +last: U32,
  ew: {Old.Wasm.decode.name(c) == w : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}, eid: {id == 0 : U32},
  h: {Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Old.Wasm.Decoded<List<&2, Word(8n)>>, w), Old.Wasm.Section{id, c},
    Old.Wasm.sections.drop_custom(rest)), last) == True{} : Bool},
  ih: DIH(rest)
) -> {Dc.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.decode.name(c)), Dc.Wasm.Section{U32.to_nat(id), c}, Dc.Wasm.sections.drop_custom(secs(rest))) ==
    secs(Old.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Old.Wasm.Decoded<List<&2, Word(8n)>>, w), Old.Wasm.Section{id, c}, Old.Wasm.sections.drop_custom(rest))) : List<&2, Dc.Wasm.Section>}:
  match w:
    case Some{Old.Wasm.Decoded{+xs, +r}}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.name(c), Some{Dc.Wasm.Decoded{xs, r}}, P.name(c, xs, r, ew)) :
        {Dc.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, _), Dc.Wasm.Section{U32.to_nat(id), c}, Dc.Wasm.sections.drop_custom(secs(rest))) ==
          secs(Old.Wasm.sections.drop_custom(rest)) : List<&2, Dc.Wasm.Section>}
      ih(last, h)
    case None{}:
      +a = Bool.and(Old.Wasm.section.is_known(id), U32.is_gt(id, last))
      +hk = F.and.l(Old.Wasm.section.is_known(id), U32.is_gt(id, last), F.and.l(a, Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(rest), id), h))
      F.ft({Dc.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.decode.name(c)), Dc.Wasm.Section{U32.to_nat(id), c}, Dc.Wasm.sections.drop_custom(secs(rest))) ==
          secs(Old.Wasm.sections.drop_custom.if(False{}, Old.Wasm.Section{id, c}, Old.Wasm.sections.drop_custom(rest))) : List<&2, Dc.Wasm.Section>},
        Equal.trans(Bool, Old.Wasm.section.is_known(0), Old.Wasm.section.is_known(id), True{},
          Equal.cong(U32, Bool, x => Old.Wasm.section.is_known(x), 0, id, Equal.sym(U32, id, 0, eid)), hk))

def dc.z(z: Bool, +id: U32, +c: List<&2, Word(8n)>, +rest: List<&2, Old.Wasm.Section>, +last: U32,
  ez: {U32.is_eq(id, 0) == z : Bool},
  h: {Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom.if(Old.Wasm.section.is_custom.if(z, c), Old.Wasm.Section{id, c},
    Old.Wasm.sections.drop_custom(rest)), last) == True{} : Bool},
  ih: DIH(rest)
) -> {Dc.Wasm.sections.drop_custom.if(Dc.Wasm.section.is_custom.if(z, c), Dc.Wasm.Section{U32.to_nat(id), c}, Dc.Wasm.sections.drop_custom(secs(rest))) ==
    secs(Old.Wasm.sections.drop_custom.if(Old.Wasm.section.is_custom.if(z, c), Old.Wasm.Section{id, c}, Old.Wasm.sections.drop_custom(rest))) : List<&2, Dc.Wasm.Section>}:
  match z:
    case True{}:
      dc.name(Old.Wasm.decode.name(c), id, c, rest, last, {==}, F.u32.eq(id, 0, ez), h, ih)
    case False{}:
      +a = Bool.and(Old.Wasm.section.is_known(id), U32.is_gt(id, last))
      +ho = F.and.r(a, Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(rest), id), h)
      %Equal.sym(List<&2, Dc.Wasm.Section>, Dc.Wasm.sections.drop_custom(secs(rest)), secs(Old.Wasm.sections.drop_custom(rest)), ih(id, ho)) :
        {Con{Dc.Wasm.Section{U32.to_nat(id), c}, _} == secs(Con{Old.Wasm.Section{id, c}, Old.Wasm.sections.drop_custom(rest)}) : List<&2, Dc.Wasm.Section>}
      {==}

# the sections without the custom ones: an old custom section is the
# decoder's, as its name is ASCII; one that is not, the old decoder refuses
def dc(ss: List<&2, Old.Wasm.Section>, +last: U32,
  h: {Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(ss), last) == True{} : Bool}
) -> {Dc.Wasm.sections.drop_custom(secs(ss)) == secs(Old.Wasm.sections.drop_custom(ss)) : List<&2, Dc.Wasm.Section>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Old.Wasm.Section{+id, +c}, +rest}:
      %Equal.sym(Bool, Nat.is_eq(U32.to_nat(id), U32.to_nat(0)), U32.is_eq(id, 0), eq.nat(id, 0)) :
        {Dc.Wasm.sections.drop_custom.if(Dc.Wasm.section.is_custom.if(_, c), Dc.Wasm.Section{U32.to_nat(id), c}, Dc.Wasm.sections.drop_custom(secs(rest))) ==
          secs(Old.Wasm.sections.drop_custom(Con{Old.Wasm.Section{id, c}, rest})) : List<&2, Dc.Wasm.Section>}
      dc.z(U32.is_eq(id, 0), id, c, rest, last, {==}, h, +l2 => hh => dc(rest, l2, hh))

# Module parts
# ------------

# the decoder's module of its parts (Dc.Wasm.decode.module.parts)
def dparts(
  p1: Maybe<&2, List<&2, Sx.Wasm.Functype>>, p2: Maybe<&2, List<&2, Unit>>, p3: Maybe<&2, List<&2, U32>>, p4: Maybe<&2, List<&2, Sx.Wasm.Table>>,
  p5: Maybe<&2, List<&2, Sx.Wasm.Memtype>>, p13: Maybe<&2, List<&2, U32>>, p6: Maybe<&2, List<&2, Sx.Wasm.Global>>, p7: Maybe<&2, List<&2, Sx.Wasm.Export>>,
  p8: Maybe<&2, Maybe<&2, U32>>, p9: Maybe<&2, List<&2, Sx.Wasm.Elem>>, p12: Maybe<&2, Maybe<&2, U32>>, p10: Maybe<&2, List<&2, Dc.Wasm.Code>>,
  p11: Maybe<&2, List<&2, Sx.Wasm.Data>>
) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module,
    p1, ts =>
  Maybe.bind(&2, List<&2, Unit>, Sx.Wasm.Module,
    p2, ims =>
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
    p3, idx =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module,
    p4, tabs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
    p5, mems =>
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
    p13, tags =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
    p6, gs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
    p7, es =>
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module,
    p8, start =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
    p9, els =>
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module,
    p12, n =>
  Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
    p10, cs =>
  Maybe.bind(&2, List<&2, Sx.Wasm.Data>, Sx.Wasm.Module,
    p11, ds =>
  Dc.Wasm.module.of(ts, idx, tabs, mems, tags, gs, es, start, els, n, cs, ds))))))))))))))


# the old decoder's module of its parts (Old.Wasm.decode.module.parts)
def oparts(
  q1: Maybe<&2, List<&2, Old.Wasm.Type>>, q3: Maybe<&2, List<&2, U32>>, q5: Maybe<&2, Maybe<&2, Old.Wasm.Limits>>,
  q7: Maybe<&2, List<&2, Old.Wasm.Export>>, q10: Maybe<&2, List<&2, Old.Wasm.Code>>, q11: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>
) -> Maybe<&2, Old.Wasm.Module>:
  Maybe.bind(&2, List<&2, Old.Wasm.Type>, Old.Wasm.Module, q1, ts =>
    Maybe.bind(&2, List<&2, U32>, Old.Wasm.Module, q3, idx =>
      Maybe.bind(&2, Maybe<&2, Old.Wasm.Limits>, Old.Wasm.Module,
        q5, mem =>
        Maybe.bind(&2, List<&2, Old.Wasm.Export>, Old.Wasm.Module, q7, es =>
          Maybe.bind(&2, List<&2, Old.Wasm.Code>, Old.Wasm.Module, q10, cs =>
            Maybe.bind(&2, Maybe<&2, Old.Wasm.Segment>, Old.Wasm.Module,
              q11, seg =>
              Maybe.bind(&2, List<&2, Old.Wasm.Func>, Old.Wasm.Module, Old.Wasm.funcs.of(idx, cs), fs =>
                Some{Old.Wasm.Module{ts, fs, mem, es, seg}})))))))


def oparts.inv(-G: Type, q1: Maybe<&2, List<&2, Old.Wasm.Type>>, q3: Maybe<&2, List<&2, U32>>, q5: Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, q7: Maybe<&2, List<&2, Old.Wasm.Export>>, q10: Maybe<&2, List<&2, Old.Wasm.Code>>, q11: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, +o: Old.Wasm.Module,
  h: {oparts(q1, q3, q5, q7, q10, q11) == Some{o} : Maybe<&2, Old.Wasm.Module>},
  k: @ts:List<&2, Old.Wasm.Type> -> @idx:List<&2, U32> -> @mem:Maybe<&2, Old.Wasm.Limits> -> @es:List<&2, Old.Wasm.Export> -> @cs:List<&2, Old.Wasm.Code> -> @seg:Maybe<&2, Old.Wasm.Segment> -> @fs:List<&2, Old.Wasm.Func> ->
    {q1 == Some{ts} : Maybe<&2, List<&2, Old.Wasm.Type>>} -> {q3 == Some{idx} : Maybe<&2, List<&2, U32>>} -> {q5 == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>} -> {q7 == Some{es} : Maybe<&2, List<&2, Old.Wasm.Export>>} -> {q10 == Some{cs} : Maybe<&2, List<&2, Old.Wasm.Code>>} -> {q11 == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>} ->
    {Old.Wasm.funcs.of(idx, cs) == Some{fs} : Maybe<&2, List<&2, Old.Wasm.Func>>} -> {Old.Wasm.Module{ts, fs, mem, es, seg} == o : Old.Wasm.Module} -> G
) -> G:
  match q1 q3 q5 q7 q10 q11:
    case Some{+ts} Some{+idx} Some{+mem} Some{+es} Some{+cs} Some{+seg}:
      F.mbind.inv(List<&2, Old.Wasm.Func>, Old.Wasm.Module, G, Old.Wasm.funcs.of(idx, cs), fs => Some{Old.Wasm.Module{ts, fs, mem, es, seg}}, o, h, +fs => +ef => +hm =>
        k(ts, idx, mem, es, cs, seg, fs, {==}, {==}, {==}, {==}, {==}, {==}, ef,
          Equal.cong(Maybe<&2, Old.Wasm.Module>, Old.Wasm.Module, z => Maybe.default(&2, Old.Wasm.Module, z, o), Some{Old.Wasm.Module{ts, fs, mem, es, seg}}, Some{o}, hm)))
    case None{} _ _ _ _ _:
      F.none.some(Old.Wasm.Module, G, o, h)
    case Some{ts} None{} _ _ _ _:
      F.none.some(Old.Wasm.Module, G, o, h)
    case Some{ts} Some{idx} None{} _ _ _:
      F.none.some(Old.Wasm.Module, G, o, h)
    case Some{ts} Some{idx} Some{mem} None{} _ _:
      F.none.some(Old.Wasm.Module, G, o, h)
    case Some{ts} Some{idx} Some{mem} Some{es} None{} _:
      F.none.some(Old.Wasm.Module, G, o, h)
    case Some{ts} Some{idx} Some{mem} Some{es} Some{cs} None{}:
      F.none.some(Old.Wasm.Module, G, o, h)

# Parts of one item at most
# -------------------------

def oone.inv(-A: Data, -G: Type, m: Maybe<&2, List<&2, A>>, -mo: Maybe<&2, A>,
  h: {Old.Wasm.decode.one(A, m) == Some{mo} : Maybe<&2, Maybe<&2, A>>},
  k: @ls:List<&2, A> -> {m == Some{ls} : Maybe<&2, List<&2, A>>} -> {Old.Wasm.decode.one(A, Some{ls}) == Some{mo} : Maybe<&2, Maybe<&2, A>>} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(Maybe<&2, A>, G, mo, h)
    case Some{+ls}:
      k(ls, {==}, h)

def lim.eq(u: Maybe<&2, Word(32n)>, -l1: Old.Wasm.Limits,
  e: {Maybe.map(&2, U32, Old.Wasm.Limits, x => Old.Wasm.Limits{x}, Maybe.map(&2, Word(32n), U32, v => U32{v}, u)) == Some{l1} : Maybe<&2, Old.Wasm.Limits>}
) -> {Down.limits(u) == Some{Some{l1}} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}:
  match u:
    case None{}:
      F.none.some(Old.Wasm.Limits, {Down.limits(None{}) == Some{Some{l1}} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, l1, e)
    case Some{+v}:
      Equal.cong(Maybe<&2, Old.Wasm.Limits>, Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, z => Some{z}, Some{Old.Wasm.Limits{U32{v}}}, Some{l1}, e)

def mt.eq(mt: Sx.Wasm.Memtype, -l1: Old.Wasm.Limits, e: {P.memtype.down(mt) == Some{l1} : Maybe<&2, Old.Wasm.Limits>}) ->
  {Down.memory([mt]) == Some{Some{l1}} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}:
  match mt:
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{+min, None{}}}:
      lim.eq(Dc.Wasm.word.fit(32n, 64n, min), l1, e)
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}:
      F.none.some(Old.Wasm.Limits, {Down.memory([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}]) == Some{Some{l1}} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, l1, e)
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, lim}:
      F.none.some(Old.Wasm.Limits, {Down.memory([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, lim}]) == Some{Some{l1}} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, l1, e)

def EachM(ms: List<&2, Sx.Wasm.Memtype>) -> Maybe<&2, List<&2, Old.Wasm.Limits>>:
  Down.each(~Sx.Wasm.Memtype, ~Old.Wasm.Limits, ~P.memtype.down, ms)

def mem.one.rest(rest: List<&2, Sx.Wasm.Memtype>, +mt: Sx.Wasm.Memtype, +l1: Old.Wasm.Limits, +ls2: List<&2, Old.Wasm.Limits>, +ls: List<&2, Old.Wasm.Limits>,
  +mo: Maybe<&2, Old.Wasm.Limits>, e1: {P.memtype.down(mt) == Some{l1} : Maybe<&2, Old.Wasm.Limits>}, e2: {EachM(rest) == Some{ls2} : Maybe<&2, List<&2, Old.Wasm.Limits>>},
  +ho2: {Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, ls2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}
) -> {Down.memory(Con{mt, rest}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}:
  match rest:
    case Nil{}:
      Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, Down.memory([mt]), Some{Some{l1}}, Some{mo}, mt.eq(mt, l1, e1),
        Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, Some{Some{l1}}, Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, ls2}}), Some{mo},
          Equal.cong(List<&2, Old.Wasm.Limits>, Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, l => Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, l}}), Nil{}, ls2,
            F.od.inj.list(Old.Wasm.Limits, ls2, e2)), ho2))
    case Con{+mt2, +rest2}:
      I.dcons.inv(Old.Wasm.Limits, {Down.memory(Con{mt, Con{mt2, rest2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, P.memtype.down(mt2), EachM(rest2), ls2, e2,
        +l2 => +ls3 => +f1 => +f2 => +els2 =>
          F.none.some(Maybe<&2, Old.Wasm.Limits>, {Down.memory(Con{mt, Con{mt2, rest2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, mo,
            Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, None{}, Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, ls2}}), Some{mo},
              Equal.cong(List<&2, Old.Wasm.Limits>, Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, l => Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, l}}), Con{l2, ls3}, ls2, els2), ho2)))

# the memories: none, or one
def mem.one(ms: List<&2, Sx.Wasm.Memtype>, +ls: List<&2, Old.Wasm.Limits>, +mo: Maybe<&2, Old.Wasm.Limits>,
  he: {EachM(ms) == Some{ls} : Maybe<&2, List<&2, Old.Wasm.Limits>>},
  ho: {Old.Wasm.decode.one(Old.Wasm.Limits, Some{ls}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}
) -> {Down.memory(ms) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}:
  match ms:
    case Nil{}:
      Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, Some{None{}}, Old.Wasm.decode.one(Old.Wasm.Limits, Some{ls}), Some{mo},
        Equal.cong(List<&2, Old.Wasm.Limits>, Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, l => Old.Wasm.decode.one(Old.Wasm.Limits, Some{l}), Nil{}, ls,
          F.od.inj.list(Old.Wasm.Limits, ls, he)), ho)
    case Con{+mt, +rest}:
      I.dcons.inv(Old.Wasm.Limits, {Down.memory(Con{mt, rest}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, P.memtype.down(mt), EachM(rest), ls, he,
        +l1 => +ls2 => +e1 => +e2 => +els =>
          mem.one.rest(rest, mt, l1, ls2, ls, mo, e1, e2,
            Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, Old.Wasm.decode.one(Old.Wasm.Limits, Some{Con{l1, ls2}}), Old.Wasm.decode.one(Old.Wasm.Limits, Some{ls}), Some{mo},
              Equal.cong(List<&2, Old.Wasm.Limits>, Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, l => Old.Wasm.decode.one(Old.Wasm.Limits, Some{l}), Con{l1, ls2}, ls, els), ho)))

def flat.inv(m: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, -s: Old.Wasm.Segment, e: {C.seg.flat(m) == Some{s} : Maybe<&2, Old.Wasm.Segment>}) ->
  {m == Some{Some{s}} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}:
  match m:
    case None{}:
      F.none.some(Old.Wasm.Segment, {None{} == Some{Some{s}} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}, s, e)
    case Some{None{}}:
      F.none.some(Old.Wasm.Segment, {Some{None{}} == Some{Some{s}} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}, s, e)
    case Some{Some{+s2}}:
      Equal.cong(Maybe<&2, Old.Wasm.Segment>, Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, z => Some{z}, Some{s2}, Some{s}, e)

def dt.eq(d: Sx.Wasm.Data, -s1: Old.Wasm.Segment, e: {C.seg.down(d) == Some{s1} : Maybe<&2, Old.Wasm.Segment>}) ->
  {Down.data([d]) == Some{Some{s1}} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}:
  flat.inv(Down.data([d]), s1, e)

def EachD(ms: List<&2, Sx.Wasm.Data>) -> Maybe<&2, List<&2, Old.Wasm.Segment>>:
  Down.each(~Sx.Wasm.Data, ~Old.Wasm.Segment, ~C.seg.down, ms)

def data.one.rest(rest: List<&2, Sx.Wasm.Data>, +mt: Sx.Wasm.Data, +l1: Old.Wasm.Segment, +ls2: List<&2, Old.Wasm.Segment>, +ls: List<&2, Old.Wasm.Segment>,
  +mo: Maybe<&2, Old.Wasm.Segment>, e1: {C.seg.down(mt) == Some{l1} : Maybe<&2, Old.Wasm.Segment>}, e2: {EachD(rest) == Some{ls2} : Maybe<&2, List<&2, Old.Wasm.Segment>>},
  +ho2: {Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, ls2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}
) -> {Down.data(Con{mt, rest}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}:
  match rest:
    case Nil{}:
      Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, Down.data([mt]), Some{Some{l1}}, Some{mo}, dt.eq(mt, l1, e1),
        Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, Some{Some{l1}}, Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, ls2}}), Some{mo},
          Equal.cong(List<&2, Old.Wasm.Segment>, Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, l => Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, l}}), Nil{}, ls2,
            F.od.inj.list(Old.Wasm.Segment, ls2, e2)), ho2))
    case Con{+d2, +rest2}:
      I.dcons.inv(Old.Wasm.Segment, {Down.data(Con{mt, Con{d2, rest2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}, C.seg.down(d2), EachD(rest2), ls2, e2,
        +l2 => +ls3 => +f1 => +f2 => +els2 =>
          F.none.some(Maybe<&2, Old.Wasm.Segment>, {Down.data(Con{mt, Con{d2, rest2}}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}, mo,
            Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, None{}, Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, ls2}}), Some{mo},
              Equal.cong(List<&2, Old.Wasm.Segment>, Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, l => Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, l}}), Con{l2, ls3}, ls2, els2), ho2)))

# the data segments: none, or one
def data.one(ms: List<&2, Sx.Wasm.Data>, +ls: List<&2, Old.Wasm.Segment>, +mo: Maybe<&2, Old.Wasm.Segment>,
  he: {EachD(ms) == Some{ls} : Maybe<&2, List<&2, Old.Wasm.Segment>>},
  ho: {Old.Wasm.decode.one(Old.Wasm.Segment, Some{ls}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}
) -> {Down.data(ms) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}:
  match ms:
    case Nil{}:
      Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, Some{None{}}, Old.Wasm.decode.one(Old.Wasm.Segment, Some{ls}), Some{mo},
        Equal.cong(List<&2, Old.Wasm.Segment>, Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, l => Old.Wasm.decode.one(Old.Wasm.Segment, Some{l}), Nil{}, ls,
          F.od.inj.list(Old.Wasm.Segment, ls, he)), ho)
    case Con{+mt, +rest}:
      I.dcons.inv(Old.Wasm.Segment, {Down.data(Con{mt, rest}) == Some{mo} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>}, C.seg.down(mt), EachD(rest), ls, he,
        +l1 => +ls2 => +e1 => +e2 => +els =>
          data.one.rest(rest, mt, l1, ls2, ls, mo, e1, e2,
            Equal.trans(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, Old.Wasm.decode.one(Old.Wasm.Segment, Some{Con{l1, ls2}}), Old.Wasm.decode.one(Old.Wasm.Segment, Some{ls}), Some{mo},
              Equal.cong(List<&2, Old.Wasm.Segment>, Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, l => Old.Wasm.decode.one(Old.Wasm.Segment, Some{l}), Con{l1, ls2}, ls, els), ho)))

# The function section
# --------------------

def EachU(l: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  Down.each(~U32, ~U32, ~(x => Some{x}), l)

def each.id(l: List<&2, U32>, +idx: List<&2, U32>, h: {EachU(l) == Some{idx} : Maybe<&2, List<&2, U32>>}) -> {l == idx : List<&2, U32>}:
  match l:
    case Nil{}:
      F.od.inj.list(U32, idx, h)
    case Con{+x, +rest}:
      I.dcons.inv(U32, {Con{x, rest} == idx : List<&2, U32>}, Some{x}, EachU(rest), idx, h, +a => +as => +e1 => +e2 => +eas =>
        Equal.trans(List<&2, U32>, Con{x, rest}, Con{a, as}, idx,
          Equal.trans(List<&2, U32>, Con{x, rest}, Con{a, rest}, Con{a, as},
            Equal.cong(U32, List<&2, U32>, z => Con{z, rest}, x, a, Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, x), Some{x}, Some{a}, e1)),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{a, z}, rest, as, each.id(rest, as, e2))), eas))

def u32.got(+bs: List<&2, Word(8n)>, +o: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.u32(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> F.Got(U32, U32, x => Some{x}, Dc.Wasm.decode.u32(bs), o, r):
  (o, (F.conv.some(U32, Old.Wasm.decode.u32(bs), Dc.Wasm.decode.u32(bs), o, r, L.u32(bs), h), {==}))

# the item proofs that P.part takes, as defs (see P.functype.hd)
def u32.hd(f: Nat, bs: List<&2, Word(8n)>, o: U32, r: List<&2, Word(8n)>, hf: {Nat.is_lt(F.len(bs), f) == True{} : Bool},
  h: {Old.Wasm.decode.u32(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> F.Got(U32, U32, x => Some{x}, Dc.Wasm.decode.u32(bs), o, r):
  u32.got(bs, o, r, h)

def u32.hs(bs: List<&2, Word(8n)>, o: U32, r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.u32(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  S.u32(bs, o, r, h)

# the function section's type indices (spec 5.5.6)
def funcidx(c: Maybe<&2, List<&2, Word(8n)>>, +idx: List<&2, U32>,
  h: {Old.Wasm.decode.part(~U32, ~Old.Wasm.decode.u32, c) == Some{idx} : Maybe<&2, List<&2, U32>>}
) -> {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), c) == Some{idx} : Maybe<&2, List<&2, U32>>}:
  F.mgot.use(List<&2, U32>, List<&2, U32>, {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), c) == Some{idx} : Maybe<&2, List<&2, U32>>},
    l => EachU(l), Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), c), idx,
    P.part(~U32, ~U32, ~(x => Some{x}), ~Old.Wasm.decode.u32, ~(f => b => Dc.Wasm.decode.u32(b)),
      ~u32.hd, ~u32.hs, c, idx, h),
    +l => +g1 => +g2 =>
      %each.id(l, idx, g2) : {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), c) == Some{_} : Maybe<&2, List<&2, U32>>}
      g1)

# the decoder's parts, once each is known
def dparts.some(p1: Maybe<&2, List<&2, Sx.Wasm.Functype>>, p2: Maybe<&2, List<&2, Unit>>, p3: Maybe<&2, List<&2, U32>>, p4: Maybe<&2, List<&2, Sx.Wasm.Table>>, p5: Maybe<&2, List<&2, Sx.Wasm.Memtype>>, p13: Maybe<&2, List<&2, U32>>, p6: Maybe<&2, List<&2, Sx.Wasm.Global>>, p7: Maybe<&2, List<&2, Sx.Wasm.Export>>, p8: Maybe<&2, Maybe<&2, U32>>, p9: Maybe<&2, List<&2, Sx.Wasm.Elem>>, p12: Maybe<&2, Maybe<&2, U32>>, p10: Maybe<&2, List<&2, Dc.Wasm.Code>>, p11: Maybe<&2, List<&2, Sx.Wasm.Data>>,
  -tsn: List<&2, Sx.Wasm.Functype>, -idx: List<&2, U32>, -msn: List<&2, Sx.Wasm.Memtype>, -esn: List<&2, Sx.Wasm.Export>, -csn: List<&2, Dc.Wasm.Code>, -dsn: List<&2, Sx.Wasm.Data>,
  e1: {p1 == Some{tsn} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}, e2: {p2 == Some{Nil{}} : Maybe<&2, List<&2, Unit>>}, e3: {p3 == Some{idx} : Maybe<&2, List<&2, U32>>}, e4: {p4 == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Table>>}, e5: {p5 == Some{msn} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>}, e13: {p13 == Some{Nil{}} : Maybe<&2, List<&2, U32>>}, e6: {p6 == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Global>>}, e7: {p7 == Some{esn} : Maybe<&2, List<&2, Sx.Wasm.Export>>}, e8: {p8 == Some{None{}} : Maybe<&2, Maybe<&2, U32>>}, e9: {p9 == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}, e12: {p12 == Some{None{}} : Maybe<&2, Maybe<&2, U32>>}, e10: {p10 == Some{csn} : Maybe<&2, List<&2, Dc.Wasm.Code>>}, e11: {p11 == Some{dsn} : Maybe<&2, List<&2, Sx.Wasm.Data>>}
) -> {dparts(p1, p2, p3, p4, p5, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Functype>>, p1, Some{tsn}, e1) : {dparts(_, p2, p3, p4, p5, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Unit>>, p2, Some{Nil{}}, e2) : {dparts(Some{tsn}, _, p3, p4, p5, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, p3, Some{idx}, e3) : {dparts(Some{tsn}, Some{Nil{}}, _, p4, p5, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Table>>, p4, Some{Nil{}}, e4) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, _, p5, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Memtype>>, p5, Some{msn}, e5) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, _, p13, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, p13, Some{Nil{}}, e13) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, _, p6, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Global>>, p6, Some{Nil{}}, e6) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, _, p7, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Export>>, p7, Some{esn}, e7) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, _, p8, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, Maybe<&2, U32>>, p8, Some{None{}}, e8) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, Some{esn}, _, p9, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Elem>>, p9, Some{Nil{}}, e9) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, Some{esn}, Some{None{}}, _, p12, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, Maybe<&2, U32>>, p12, Some{None{}}, e12) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, Some{esn}, Some{None{}}, Some{Nil{}}, _, p10, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Code>>, p10, Some{csn}, e10) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, Some{esn}, Some{None{}}, Some{Nil{}}, Some{None{}}, _, p11) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Data>>, p11, Some{dsn}, e11) : {dparts(Some{tsn}, Some{Nil{}}, Some{idx}, Some{Nil{}}, Some{msn}, Some{Nil{}}, Some{Nil{}}, Some{esn}, Some{None{}}, Some{Nil{}}, Some{None{}}, Some{csn}, _) == Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) : Maybe<&2, Sx.Wasm.Module>}
  {==}

def module.of.some(-tsn: List<&2, Sx.Wasm.Functype>, +idx: List<&2, U32>, +csn: List<&2, Dc.Wasm.Code>, -msn: List<&2, Sx.Wasm.Memtype>,
  -esn: List<&2, Sx.Wasm.Export>, -dsn: List<&2, Sx.Wasm.Data>, -fsn: List<&2, Sx.Wasm.Func>,
  gf: {Dc.Wasm.funcs.of(idx, csn) == Some{fsn} : Maybe<&2, List<&2, Sx.Wasm.Func>>}, nd: {Dc.Wasm.funcs.has_data(fsn) == False{} : Bool}
) -> {Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn) == Some{Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}} : Maybe<&2, Sx.Wasm.Module>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>, Dc.Wasm.funcs.of(idx, csn), Some{fsn}, gf) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, _, +fs => Dc.Wasm.keep(Sx.Wasm.Module, Dc.Wasm.datacount.is_ok(None{}, dsn, fs),
      Sx.Wasm.Module{tsn, fs, [], msn, [], [], [], dsn, None{}, esn})) == Some{Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Bool, Dc.Wasm.funcs.has_data(fsn), False{}, nd) :
    {Dc.Wasm.keep(Sx.Wasm.Module, Bool.not(_), Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}) == Some{Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}} : Maybe<&2, Sx.Wasm.Module>}
  {==}

def down.eq(-tsn: List<&2, Sx.Wasm.Functype>, -fsn: List<&2, Sx.Wasm.Func>, -msn: List<&2, Sx.Wasm.Memtype>, -esn: List<&2, Sx.Wasm.Export>, -dsn: List<&2, Sx.Wasm.Data>,
  -ts: List<&2, Old.Wasm.Type>, -fs: List<&2, Old.Wasm.Func>, -mem: Maybe<&2, Old.Wasm.Limits>, -es: List<&2, Old.Wasm.Export>, -seg: Maybe<&2, Old.Wasm.Segment>, -o: Old.Wasm.Module,
  g2: {Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, tsn) == Some{ts} : Maybe<&2, List<&2, Old.Wasm.Type>>},
  gf2: {C.EachF(fsn) == Some{fs} : Maybe<&2, List<&2, Old.Wasm.Func>>},
  gm: {Down.memory(msn) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>},
  g7: {Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, esn) == Some{es} : Maybe<&2, List<&2, Old.Wasm.Export>>},
  gd: {Down.data(dsn) == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>},
  eo: {Old.Wasm.Module{ts, fs, mem, es, seg} == o : Old.Wasm.Module}
) -> {Down.module(Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}) == Some{o} : Maybe<&2, Old.Wasm.Module>}:
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Type>>, Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, tsn), Some{ts}, g2) :
    {Down.module.of(_, C.EachF(fsn), Down.memory(msn), Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, esn), Down.data(dsn)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Func>>, C.EachF(fsn), Some{fs}, gf2) :
    {Down.module.of(Some{ts}, _, Down.memory(msn), Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, esn), Down.data(dsn)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
  %Equal.sym(Maybe<&2, Maybe<&2, Old.Wasm.Limits>>, Down.memory(msn), Some{mem}, gm) :
    {Down.module.of(Some{ts}, Some{fs}, _, Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, esn), Down.data(dsn)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Old.Wasm.Export>>, Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, esn), Some{es}, g7) :
    {Down.module.of(Some{ts}, Some{fs}, Some{mem}, _, Down.data(dsn)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
  %Equal.sym(Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, Down.data(dsn), Some{seg}, gd) :
    {Down.module.of(Some{ts}, Some{fs}, Some{mem}, Some{es}, _) == Some{o} : Maybe<&2, Old.Wasm.Module>}
  Equal.cong(Old.Wasm.Module, Maybe<&2, Old.Wasm.Module>, z => Some{z}, Old.Wasm.Module{ts, fs, mem, es, seg}, o, eo)


# the module of the sections of the old subset, in order
def parts(+ks: List<&2, Old.Wasm.Section>, +o: Old.Wasm.Module, +hord: {Old.Wasm.sections.is_ordered(ks, 0) == True{} : Bool},
  h: {Old.Wasm.decode.module.parts(ks) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o):
  oparts.inv(F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), Old.Wasm.decode.part(~Old.Wasm.Type, ~Old.Wasm.decode.functype, Old.Wasm.sections.find(ks, 1)), Old.Wasm.decode.part(~U32, ~Old.Wasm.decode.u32, Old.Wasm.sections.find(ks, 3)), Old.Wasm.decode.one(Old.Wasm.Limits, Old.Wasm.decode.part(~Old.Wasm.Limits, ~Old.Wasm.decode.limits, Old.Wasm.sections.find(ks, 5))), Old.Wasm.decode.part(~Old.Wasm.Export, ~Old.Wasm.decode.export, Old.Wasm.sections.find(ks, 7)), Old.Wasm.decode.part(~Old.Wasm.Code, ~Old.Wasm.decode.code, Old.Wasm.sections.find(ks, 10)), Old.Wasm.decode.one(Old.Wasm.Segment, Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, Old.Wasm.sections.find(ks, 11))), o, h,
    +ts => +idx => +mem => +es => +cs => +seg => +fs => +e1 => +e3 => +e5 => +e7 => +e10 => +e11 => +ef => +eo =>
      F.mgot.use(List<&2, Sx.Wasm.Functype>, List<&2, Old.Wasm.Type>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, l),
        Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Old.Wasm.sections.find(ks, 1)), ts, P.types(Old.Wasm.sections.find(ks, 1), ts, e1),
        +tsn => +g1 => +g2 =>
      oone.inv(Old.Wasm.Limits, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), Old.Wasm.decode.part(~Old.Wasm.Limits, ~Old.Wasm.decode.limits, Old.Wasm.sections.find(ks, 5)), mem, e5, +ls => +e5a => +e5b =>
      F.mgot.use(List<&2, Sx.Wasm.Memtype>, List<&2, Old.Wasm.Limits>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => EachM(l),
        Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Old.Wasm.sections.find(ks, 5)), ls, P.mems(Old.Wasm.sections.find(ks, 5), ls, e5a),
        +msn => +g5a => +g5b =>
      F.mgot.use(List<&2, Sx.Wasm.Export>, List<&2, Old.Wasm.Export>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, l),
        Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Old.Wasm.sections.find(ks, 7)), es, P.exports(Old.Wasm.sections.find(ks, 7), es, e7),
        +esn => +g7a => +g7b =>
      F.mgot.use(List<&2, Dc.Wasm.Code>, List<&2, Old.Wasm.Code>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => C.EachC(l),
        Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Old.Wasm.sections.find(ks, 10)), cs, C.codes(Old.Wasm.sections.find(ks, 10), cs, e10),
        +csn => +g10a => +g10b =>
      oone.inv(Old.Wasm.Segment, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), Old.Wasm.decode.part(~Old.Wasm.Segment, ~Old.Wasm.decode.data, Old.Wasm.sections.find(ks, 11)), seg, e11, +ss => +e11a => +e11b =>
      F.mgot.use(List<&2, Sx.Wasm.Data>, List<&2, Old.Wasm.Segment>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => EachD(l),
        Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, Old.Wasm.sections.find(ks, 11)), ss, C.datas(Old.Wasm.sections.find(ks, 11), ss, e11a),
        +dsn => +g11a => +g11b =>
      F.mgot.use(List<&2, Sx.Wasm.Func>, List<&2, Old.Wasm.Func>, F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, Dc.Wasm.decode.module.parts(secs(ks)), o), l => C.EachF(l), Dc.Wasm.funcs.of(idx, csn), fs, C.funcs.of(idx, csn, cs, fs, g10b, ef),
        +fsn => +gf1 => +gf2 =>
          (Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn},
            (Equal.trans(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module.parts(secs(ks)), Dc.Wasm.module.of(tsn, idx, [], msn, [], [], esn, None{}, [], None{}, csn, dsn), Some{Sx.Wasm.Module{tsn, fsn, [], msn, [], [], [], dsn, None{}, esn}},
              dparts.some(Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Dc.Wasm.sections.find(secs(ks), 1n)), Dc.Wasm.decode.part(~Unit, ~(f => b => Dc.Wasm.decode.import(b)), Dc.Wasm.sections.find(secs(ks), 2n)), Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Dc.Wasm.sections.find(secs(ks), 3n)), Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Dc.Wasm.sections.find(secs(ks), 4n)), Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Dc.Wasm.sections.find(secs(ks), 5n)), Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.tagtype(b)), Dc.Wasm.sections.find(secs(ks), 13n)), Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Dc.Wasm.sections.find(secs(ks), 6n)), Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Dc.Wasm.sections.find(secs(ks), 7n)), Dc.Wasm.decode.single(Dc.Wasm.sections.find(secs(ks), 8n)), Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Dc.Wasm.sections.find(secs(ks), 9n)), Dc.Wasm.decode.single(Dc.Wasm.sections.find(secs(ks), 12n)), Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Dc.Wasm.sections.find(secs(ks), 10n)), Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, Dc.Wasm.sections.find(secs(ks), 11n)), tsn, idx, msn, esn, csn, dsn,
                Equal.trans(Maybe<&2, List<&2, Sx.Wasm.Functype>>, Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Dc.Wasm.sections.find(secs(ks), 1n)), Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Old.Wasm.sections.find(ks, 1)), Some{tsn}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Functype>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), c), Dc.Wasm.sections.find(secs(ks), 1n), Old.Wasm.sections.find(ks, 1), find.eq(ks, 1)), g1),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Unit>>, c => Dc.Wasm.decode.part(~Unit, ~(f => b => Dc.Wasm.decode.import(b)), c), Dc.Wasm.sections.find(secs(ks), 2n), None{}, find.none2(ks, hord)),
                Equal.trans(Maybe<&2, List<&2, U32>>, Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Dc.Wasm.sections.find(secs(ks), 3n)), Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Old.Wasm.sections.find(ks, 3)), Some{idx}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, U32>>, c => Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), c), Dc.Wasm.sections.find(secs(ks), 3n), Old.Wasm.sections.find(ks, 3), find.eq(ks, 3)), funcidx(Old.Wasm.sections.find(ks, 3), idx, e3)),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Table>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, c), Dc.Wasm.sections.find(secs(ks), 4n), None{}, find.none4(ks, hord)),
                Equal.trans(Maybe<&2, List<&2, Sx.Wasm.Memtype>>, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Dc.Wasm.sections.find(secs(ks), 5n)), Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Old.Wasm.sections.find(ks, 5)), Some{msn}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Memtype>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), c), Dc.Wasm.sections.find(secs(ks), 5n), Old.Wasm.sections.find(ks, 5), find.eq(ks, 5)), g5a),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, U32>>, c => Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.tagtype(b)), c), Dc.Wasm.sections.find(secs(ks), 13n), None{}, find.none13(ks, hord)),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Global>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, c), Dc.Wasm.sections.find(secs(ks), 6n), None{}, find.none6(ks, hord)),
                Equal.trans(Maybe<&2, List<&2, Sx.Wasm.Export>>, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Dc.Wasm.sections.find(secs(ks), 7n)), Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Old.Wasm.sections.find(ks, 7)), Some{esn}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Export>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), c), Dc.Wasm.sections.find(secs(ks), 7n), Old.Wasm.sections.find(ks, 7), find.eq(ks, 7)), g7a),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Maybe<&2, U32>>, c => Dc.Wasm.decode.single(c), Dc.Wasm.sections.find(secs(ks), 8n), None{}, find.none8(ks, hord)),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Elem>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, c), Dc.Wasm.sections.find(secs(ks), 9n), None{}, find.none9(ks, hord)),
                Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, Maybe<&2, U32>>, c => Dc.Wasm.decode.single(c), Dc.Wasm.sections.find(secs(ks), 12n), None{}, find.none12(ks, hord)),
                Equal.trans(Maybe<&2, List<&2, Dc.Wasm.Code>>, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Dc.Wasm.sections.find(secs(ks), 10n)), Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Old.Wasm.sections.find(ks, 10)), Some{csn}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Dc.Wasm.Code>>, c => Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, c), Dc.Wasm.sections.find(secs(ks), 10n), Old.Wasm.sections.find(ks, 10), find.eq(ks, 10)), g10a),
                Equal.trans(Maybe<&2, List<&2, Sx.Wasm.Data>>, Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, Dc.Wasm.sections.find(secs(ks), 11n)), Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, Old.Wasm.sections.find(ks, 11)), Some{dsn}, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<&2, List<&2, Sx.Wasm.Data>>, c => Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, c), Dc.Wasm.sections.find(secs(ks), 11n), Old.Wasm.sections.find(ks, 11), find.eq(ks, 11)), g11a)),
              module.of.some(tsn, idx, csn, msn, esn, dsn, fsn, gf1, C.funcs.no_data(fsn, fs, gf2))),
             down.eq(tsn, fsn, msn, esn, dsn, ts, fs, mem, es, seg, o, g2, gf2, mem.one(msn, ls, mem, g5b, e5b), g7b, data.one(dsn, ss, seg, g11b, e11b), eo))))))))))))


# Modules
# -------

def GotMod(m: Maybe<&2, Sx.Wasm.Module>, o: Old.Wasm.Module) -> Type:
  F.MGot(Sx.Wasm.Module, Old.Wasm.Module, Down.module, m, o)

def dec.ord(ok: Bool, +ss: List<&2, Old.Wasm.Section>, +o: Old.Wasm.Module,
  +eok: {Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(ss), 0) == ok : Bool},
  h: {Old.Wasm.decode.module.if(ok, Old.Wasm.sections.drop_custom(ss)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> GotMod(Dc.Wasm.decode.module.if(Dc.Wasm.sections.is_ordered(Dc.Wasm.sections.drop_custom(secs(ss)), 0n), Dc.Wasm.sections.drop_custom(secs(ss))), o):
  match ok:
    case False{}:
      F.none.some(Old.Wasm.Module, GotMod(Dc.Wasm.decode.module.if(Dc.Wasm.sections.is_ordered(Dc.Wasm.sections.drop_custom(secs(ss)), 0n), Dc.Wasm.sections.drop_custom(secs(ss))), o), o, h)
    case True{}:
      +ks = Old.Wasm.sections.drop_custom(ss)
      %Equal.sym(List<&2, Dc.Wasm.Section>, Dc.Wasm.sections.drop_custom(secs(ss)), secs(ks), dc(ss, 0, eok)) :
        GotMod(Dc.Wasm.decode.module.if(Dc.Wasm.sections.is_ordered(_, 0n), _), o)
      %Equal.sym(Bool, Dc.Wasm.sections.is_ordered(secs(ks), 0n), True{}, ord(ks, 0, {==}, eok)) :
        GotMod(Dc.Wasm.decode.module.if(_, secs(ks)), o)
      parts(ks, o, eok, h)

def dec.secs(m: Maybe<&2, List<&2, Old.Wasm.Section>>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.sections(m) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> GotMod(Dc.Wasm.decode.module.sections(secs.map(m)), o):
  match m:
    case None{}:
      F.none.some(Old.Wasm.Module, GotMod(None{}, o), o, h)
    case Some{+ss}:
      dec.ord(Old.Wasm.sections.is_ordered(Old.Wasm.sections.drop_custom(ss), 0), ss, o, {==}, h)

def dec.if(z: Bool, +rest: List<&2, Word(8n)>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.sections(Old.Wasm.decode.sections.if(z, rest)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> GotMod(Dc.Wasm.decode.module.sections(Dc.Wasm.decode.sections.if(z, rest)), o):
  match z:
    case False{}:
      F.none.some(Old.Wasm.Module, GotMod(None{}, o), o, h)
    case True{}:
      %sections(F.len(rest), rest) : GotMod(Dc.Wasm.decode.module.sections(_), o)
      dec.secs(Old.Wasm.decode.sections(F.len(rest), rest), o, h)

def dec.header(m: Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module.header(m) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> GotMod(Dc.Wasm.decode.module.header(F.conv(List<&2, Word(8n)>, m)), o):
  match m:
    case None{}:
      F.none.some(Old.Wasm.Module, GotMod(None{}, o), o, h)
    case Some{Old.Wasm.Decoded{+hd, +rest}}:
      dec.if(Sd.Name.is_eq(hd, Old.Wasm.header()), rest, o, h)

# the module that the decoder reads of w, and that Down turns into o
def decode.got(+w: List<&2, Word(8n)>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module(w) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> GotMod(Dc.Wasm.decode.module(w), o):
  %F.take(8n, w) : GotMod(Dc.Wasm.decode.module.header(_), o)
  dec.header(Old.Wasm.decode.take(8n, w), o, h)

# CLAIM (D): a module that the old decoder reads, the decoder reads too, as
# a module that Down turns into the old one
def decode(+w: List<&2, Word(8n)>, +o: Old.Wasm.Module,
  h: {Old.Wasm.decode.module(w) == Some{o} : Maybe<&2, Old.Wasm.Module>}
) -> {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, Dc.Wasm.decode.module(w), m => Down.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>}:
  F.mgot.use(Sx.Wasm.Module, Old.Wasm.Module, {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, Dc.Wasm.decode.module(w), m => Down.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>},
    Down.module, Dc.Wasm.decode.module(w), o, decode.got(w, o, h), +n => +e1 => +e2 =>
      %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{n}, e1) :
        {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, _, m => Down.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
      e2)
