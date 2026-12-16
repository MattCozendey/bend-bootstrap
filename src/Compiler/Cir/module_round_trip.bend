# compiler: the round trip of the compiler's modules
# ==================================================
#
# Wasm.decode.module reads back the module of Cir.module that Wasm.encode
# writes (module.round, at the end). The bytes are the header and six
# sections whose contents stay variables (secs.six reads them back, with fuel
# of the form g + |rest|); the parts are then decoded one by one: the memory's
# limits (part.mem), the two codes (part.code, with I.instrs.round on each
# body) and the data segment (part.data). The sizes that must fit a U32 come from the premises
# with the limits kept as variables (round.sized), so that the checker never
# expands 2^26, 2^32 - 1 or 50000.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ./leb_round_trip.bend as L
import ./instrs_round_trip.bend as I
import ../need_big.bend as N
import ../img_small.bend as G

# Lists
# -----

def app.nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, t, []), t, app.nil(A, t))

def app.assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l},
        List.append(&2, A, List.append(&2, A, t, ys), zs), List.append(&2, A, t, List.append(&2, A, ys, zs)), app.assoc(A, t, ys, zs))

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, List.append(&2, A, t, ys)),
        Nat.add(List.length(&2, A, t), List.length(&2, A, ys)), len.app(A, t, ys))

def add.assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.add(b, c)), Nat.add(Nat.add(p, b), c), add.assoc(p, b, c))

# the bytes xs, then ys: |xs| of them are xs
def take.app(xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.take(List.length(&2, Word(8n), xs), List.append(&2, Word(8n), xs, ys)) == Some{Wa.Wasm.Decoded{xs, ys}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.take(List.length(&2, Word(8n), t), List.append(&2, Word(8n), t, ys)),
        Some{Wa.Wasm.Decoded{t, ys}}, take.app(t, ys)) :
        {Wa.Wasm.decode.cons(Word(8n), x, _) == Some{Wa.Wasm.Decoded{Con{x, t}, ys}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
      {==}

# every list holds 0 bytes
def has0(xs: List<&2, Word(8n)>) -> {Wa.Wasm.has(xs, 0) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# Lengths that fit a U32
# ----------------------

# 1 + a fits a word: a + 1 is not 0
def nz.go(b: Bool, +w: Word(32n), e: {U32.is_zero(U32{Word.inc(32n, w)}) == b : Bool},
  l: N.Le(1n, Word.to_nat(32n, Word.inc(32n, w)))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +z = L.Word.eq_zero(32n, Word.inc(32n, w), e)
      Empty.absurd({True{} == False{} : Bool},
        N.le_rw_r(1n, Word.to_nat(32n, Word.inc(32n, w)), Word.to_nat(32n, Word.zero(32n)),
          Equal.cong(Word(32n), Nat, x => Word.to_nat(32n, x), Word.inc(32n, w), Word.zero(32n), z), l))

def nz.of(a: U32, l: N.Le(1n, U32.to_nat(U32.inc(a)))) -> {U32.is_zero(U32.inc(a)) == False{} : Bool}:
  match a:
    case U32{+w}:
      nz.go(U32.is_zero(U32{Word.inc(32n, w)}), w, {==}, l)

def nz(+a: U32, +M: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(M))) -> {U32.is_zero(U32.inc(a)) == False{} : Bool}:
  nz.of(a, N.le_trans(1n, 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)), N.le_zero(U32.to_nat(a)), G.U32.inc_ge(a, M, h)))

# each suffix of the bytes bs has a length, plus one, that is not 0 in a U32
def fits.bytes(bs: List<&2, Word(8n)>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{_, +rest}:
      Bool.and(Bool.not(U32.is_zero(U32.inc(Cr.Wasm.encode.len(Word(8n), rest)))), fits.bytes(rest))

# the number of the bytes bs, as a Nat
def bytes.nat(bs: List<&2, Word(8n)>, +h: {fits.bytes(bs) == True{} : Bool}) ->
  {List.length(&2, Word(8n), bs) == U32.to_nat(Cr.Wasm.encode.len(Word(8n), bs)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{b, +rest}:
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(Word(8n), rest)))
      +ih = bytes.nat(rest, I.and.r(Bool.not(z), fits.bytes(rest), h))
      +e = I.U32.inc_nat(Cr.Wasm.encode.len(Word(8n), rest), I.not.t(z, I.and.l(Bool.not(z), fits.bytes(rest), h)))
      +lc = Equal.cong(U32, Nat, v => U32.to_nat(v), Cr.Wasm.encode.len(Word(8n), Con{b, rest}),
        U32.inc(Cr.Wasm.encode.len(Word(8n), rest)), L.len.cons(Word(8n), b, rest))
      Equal.trans(Nat, 1n+List.length(&2, Word(8n), rest), 1n+U32.to_nat(Cr.Wasm.encode.len(Word(8n), rest)),
        U32.to_nat(Cr.Wasm.encode.len(Word(8n), Con{b, rest})),
        Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Word(8n), rest), U32.to_nat(Cr.Wasm.encode.len(Word(8n), rest)), ih),
        Equal.trans(Nat, 1n+U32.to_nat(Cr.Wasm.encode.len(Word(8n), rest)), U32.to_nat(U32.inc(Cr.Wasm.encode.len(Word(8n), rest))),
          U32.to_nat(Cr.Wasm.encode.len(Word(8n), Con{b, rest})),
          Equal.sym(Nat, U32.to_nat(U32.inc(Cr.Wasm.encode.len(Word(8n), rest))), 1n+U32.to_nat(Cr.Wasm.encode.len(Word(8n), rest)), e),
          Equal.sym(Nat, U32.to_nat(Cr.Wasm.encode.len(Word(8n), Con{b, rest})), U32.to_nat(U32.inc(Cr.Wasm.encode.len(Word(8n), rest))), lc)))

# a list of at most M bytes: each suffix's length, plus one, is not 0
def fits.of_le(xs: List<&2, Word(8n)>, +M: U32, +h: N.Le(List.length(&2, Word(8n), xs), U32.to_nat(M))) -> {fits.bytes(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +t}:
      +ih = fits.of_le(t, M, N.weaken(List.length(&2, Word(8n), t), U32.to_nat(M), h))
      +n = bytes.nat(t, ih)
      +h2 = N.le_rw_l(1n+List.length(&2, Word(8n), t), 1n+U32.to_nat(Cr.Wasm.encode.len(Word(8n), t)), U32.to_nat(M),
        Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Word(8n), t), U32.to_nat(Cr.Wasm.encode.len(Word(8n), t)), n), h)
      +z = nz(Cr.Wasm.encode.len(Word(8n), t), M, h2)
      %Equal.sym(Bool, U32.is_zero(U32.inc(Cr.Wasm.encode.len(Word(8n), t))), False{}, z) : {Bool.and(Bool.not(_), fits.bytes(t)) == True{} : Bool}
      ih

# xs, then A, hold as many bytes as xs has
def has.app(xs: List<&2, Word(8n)>, +A: List<&2, Word(8n)>, +h: {fits.bytes(xs) == True{} : Bool}) ->
  {Wa.Wasm.has(List.append(&2, Word(8n), xs, A), Cr.Wasm.encode.len(Word(8n), xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      has0(A)
    case Con{+y, +t}:
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(Word(8n), t)))
      %Equal.sym(U32, Cr.Wasm.encode.len(Word(8n), Con{y, t}), U32.inc(Cr.Wasm.encode.len(Word(8n), t)), L.len.cons(Word(8n), y, t)) :
        {Wa.Wasm.has(Con{y, List.append(&2, Word(8n), t, A)}, _) == True{} : Bool}
      I.has.inc(y, [], List.append(&2, Word(8n), t, A), Cr.Wasm.encode.len(Word(8n), t),
        I.not.t(z, I.and.l(Bool.not(z), fits.bytes(t), h)),
        has.app(t, A, I.and.r(Bool.not(z), fits.bytes(t), h)))

# generic list length fitting a U32
def fits.list(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, +rest}:
      Bool.and(Bool.not(U32.is_zero(U32.inc(Cr.Wasm.encode.len(A, rest)))), fits.list(A, rest))

def list.nat(-A: Data, xs: List<&2, A>, +h: {fits.list(A, xs) == True{} : Bool}) ->
  {List.length(&2, A, xs) == U32.to_nat(Cr.Wasm.encode.len(A, xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(A, rest)))
      +ih = list.nat(A, rest, I.and.r(Bool.not(z), fits.list(A, rest), h))
      +e = I.U32.inc_nat(Cr.Wasm.encode.len(A, rest), I.not.t(z, I.and.l(Bool.not(z), fits.list(A, rest), h)))
      +lc = Equal.cong(U32, Nat, v => U32.to_nat(v), Cr.Wasm.encode.len(A, Con{x, rest}),
        U32.inc(Cr.Wasm.encode.len(A, rest)), L.len.cons(A, x, rest))
      Equal.trans(Nat, 1n+List.length(&2, A, rest), 1n+U32.to_nat(Cr.Wasm.encode.len(A, rest)),
        U32.to_nat(Cr.Wasm.encode.len(A, Con{x, rest})),
        Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, rest), U32.to_nat(Cr.Wasm.encode.len(A, rest)), ih),
        Equal.trans(Nat, 1n+U32.to_nat(Cr.Wasm.encode.len(A, rest)), U32.to_nat(U32.inc(Cr.Wasm.encode.len(A, rest))),
          U32.to_nat(Cr.Wasm.encode.len(A, Con{x, rest})),
          Equal.sym(Nat, U32.to_nat(U32.inc(Cr.Wasm.encode.len(A, rest))), 1n+U32.to_nat(Cr.Wasm.encode.len(A, rest)), e),
          Equal.sym(Nat, U32.to_nat(Cr.Wasm.encode.len(A, Con{x, rest})), U32.to_nat(U32.inc(Cr.Wasm.encode.len(A, rest))), lc)))

def fits.list.of_le(-A: Data, xs: List<&2, A>, +M: U32, +h: N.Le(List.length(&2, A, xs), U32.to_nat(M))) ->
  {fits.list(A, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +t}:
      +ih = fits.list.of_le(A, t, M, N.weaken(List.length(&2, A, t), U32.to_nat(M), h))
      +n = list.nat(A, t, ih)
      +h2 = N.le_rw_l(1n+List.length(&2, A, t), 1n+U32.to_nat(Cr.Wasm.encode.len(A, t)), U32.to_nat(M),
        Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, A, t), U32.to_nat(Cr.Wasm.encode.len(A, t)), n), h)
      +z = nz(Cr.Wasm.encode.len(A, t), M, h2)
      %Equal.sym(Bool, U32.is_zero(U32.inc(Cr.Wasm.encode.len(A, t))), False{}, z) : {Bool.and(Bool.not(_), fits.list(A, t)) == True{} : Bool}
      ih

def fits.u32s.of_le(ls: List<&2, U32>, +M: U32, +h: N.Le(List.length(&2, U32, ls), U32.to_nat(M))) ->
  {I.fits.u32s(ls) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, +t}:
      +ih = fits.u32s.of_le(t, M, N.weaken(List.length(&2, U32, t), U32.to_nat(M), h))
      +n = I.u32s.nat(t, ih)
      +h2 = N.le_rw_l(1n+List.length(&2, U32, t), 1n+U32.to_nat(Cr.Wasm.encode.len(U32, t)), U32.to_nat(M),
        Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, t), U32.to_nat(Cr.Wasm.encode.len(U32, t)), n), h)
      +z = nz(Cr.Wasm.encode.len(U32, t), M, h2)
      %Equal.sym(Bool, U32.is_zero(U32.inc(Cr.Wasm.encode.len(U32, t))), False{}, z) : {Bool.and(Bool.not(_), I.fits.u32s(t)) == True{} : Bool}
      ih

# Vectors and sections
# --------------------

# the number of the bytes c, then c and acc: |c|
def count.sized(+c: List<&2, Word(8n)>, +acc: List<&2, Word(8n)>, +h: {fits.bytes(c) == True{} : Bool}) ->
  {Wa.Wasm.decode.count(List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c)), List.append(&2, Word(8n), c, acc))) ==
    Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), c), List.append(&2, Word(8n), c, acc)}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  +X = List.append(&2, Word(8n), c, acc)
  +v = Cr.Wasm.encode.len(Word(8n), c)
  %I.uleb.back(v, X) : {Wa.Wasm.decode.bind(U32, Nat, _, +n => +r => Wa.Wasm.decode.count.if(Wa.Wasm.has(r, n), n, r)) ==
    Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), c), X}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  %Equal.sym(Bool, Wa.Wasm.has(X, v), True{}, has.app(c, acc, h)) : {Wa.Wasm.decode.count.if(_, v, X) ==
    Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), c), X}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  %bytes.nat(c, h) : {Some{Wa.Wasm.Decoded{_, X}} == Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), c), X}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  {==}

# a section of the content c, then acc
def sec.round(+id: U32, +c: List<&2, Word(8n)>, +acc: List<&2, Word(8n)>, +h: {fits.bytes(c) == True{} : Bool}) ->
  {Wa.Wasm.decode.section(Cr.Wasm.encode.section(id, c, acc)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, acc}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}:
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c))
  +X = List.append(&2, Word(8n), c, acc)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, c), acc), List.append(&2, Word(8n), u, X), app.assoc(Word(8n), u, c, acc)) :
    {Wa.Wasm.decode.section(Con{Sd.Byte.from_u32(id), _}) == Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, acc}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.count(List.append(&2, Word(8n), u, X)), Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), c), X}}, count.sized(c, acc, h)) :
    {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Section, _, n => r =>
      Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, Wa.Wasm.decode.take(n, r), c2 => r2 =>
        Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c2}, r2}})) == Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, acc}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.take(List.length(&2, Word(8n), c), X), Some{Wa.Wasm.Decoded{c, acc}}, take.app(c, acc)) :
    {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Section, _, c2 => r2 =>
        Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c2}, r2}}) == Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, acc}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>}
  {==}

# the fuel g + |the section|: 1 more than g, its size, and the bytes after it
def fuel.sec(+g: Nat, +id: U32, +c: List<&2, Word(8n)>, +acc: List<&2, Word(8n)>) ->
  {Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.section(id, c, acc))) ==
    1n+Nat.add(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c))), List.length(&2, Word(8n), acc)) : Nat}:
  +s = Cr.Wasm.encode.sized(c)
  +ls = List.length(&2, Word(8n), s)
  +la = List.length(&2, Word(8n), acc)
  +lx = List.length(&2, Word(8n), List.append(&2, Word(8n), s, acc))
  Equal.trans(Nat, Nat.add(g, 1n+lx), 1n+Nat.add(g, lx), 1n+Nat.add(Nat.add(g, ls), la),
    I.add.succ(g, lx),
    Equal.cong(Nat, Nat, n => 1n+n, Nat.add(g, lx), Nat.add(Nat.add(g, ls), la),
      Equal.trans(Nat, Nat.add(g, lx), Nat.add(g, Nat.add(ls, la)), Nat.add(Nat.add(g, ls), la),
        Equal.cong(Nat, Nat, n => Nat.add(g, n), lx, Nat.add(ls, la), len.app(Word(8n), s, acc)),
        add.assoc(g, ls, la))))

# the sections, from one of the content c
def secs.step(+g: Nat, +id: U32, +c: List<&2, Word(8n)>, +acc: List<&2, Word(8n)>, -ss: List<&2, Wa.Wasm.Section>,
  +h: {fits.bytes(c) == True{} : Bool},
  rest: {Wa.Wasm.decode.sections(Nat.add(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c))), List.length(&2, Word(8n), acc)), acc) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.section(id, c, acc))), Cr.Wasm.encode.section(id, c, acc)) ==
    Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  +S = Cr.Wasm.encode.section(id, c, acc)
  +F = Nat.add(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c))), List.length(&2, Word(8n), acc))
  %Equal.sym(Nat, Nat.add(g, List.length(&2, Word(8n), S)), 1n+F, fuel.sec(g, id, c, acc)) :
    {Wa.Wasm.decode.sections(_, S) == Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Section>>, Wa.Wasm.decode.section(S), Some{Wa.Wasm.Decoded{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, acc}}, sec.round(id, c, acc, h)) :
    {Wa.Wasm.decode.sections.got(_, r => Wa.Wasm.decode.sections(F, r)) == Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
  %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Section>>, Wa.Wasm.decode.sections(F, acc), Some{ss}, rest) :
    {Wa.Wasm.decode.sections.cons(Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, _) == Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(id)), c}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
  {==}

def secs.nil(f: Nat) -> {Wa.Wasm.decode.sections(f, []) == Some{[]} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the bytes after the header of a module of the subset with a memory of
# the minimum P and one data segment, of the offset o and the bytes bs, as
# Wasm.encode writes them; the contents c1 (types), c3 (functions), c7
# (exports) and c10 (codes) stay variables
def secs.bytes(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +P: U32, +c7: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +o: U32, +bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Cr.Wasm.encode.section(1, c1, Cr.Wasm.encode.section(3, c3, Cr.Wasm.encode.memory(Some{Wa.Wasm.Limits{P}},
    Cr.Wasm.encode.section(7, c7, Cr.Wasm.encode.section(10, c10, Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}}))))))

# the memory section, as Wasm.encode.memory writes it
def secs.step.mem(+g: Nat, +P: U32, +acc: List<&2, Word(8n)>, -ss: List<&2, Wa.Wasm.Section>, +h: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}) == True{} : Bool},
  rest: {Wa.Wasm.decode.sections(Nat.add(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.sized(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}))), List.length(&2, Word(8n), acc)), acc) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.memory(Some{Wa.Wasm.Limits{P}}, acc))), Cr.Wasm.encode.memory(Some{Wa.Wasm.Limits{P}}, acc)) ==
    Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(5)), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  secs.step(g, 5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}, acc, ss, h, rest)

# the data section, as Wasm.encode.data writes it
def secs.step.data(+g: Nat, +o: U32, +bs: List<&2, Word(8n)>, -ss: List<&2, Wa.Wasm.Section>, +h: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}) == True{} : Bool},
  rest: {Wa.Wasm.decode.sections(Nat.add(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.sized(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}))), List.length(&2, Word(8n), [])), []) == Some{ss} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
) -> {Wa.Wasm.decode.sections(Nat.add(g, List.length(&2, Word(8n), Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}}))), Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}})) ==
    Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(11)), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  +c11 = {Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}} : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}}), Cr.Wasm.encode.section(11, c11, []), L.data.eq(o, bs)) :
    {Wa.Wasm.decode.sections(Nat.add(g, List.length(&2, Word(8n), _)), _) == Some{Con{Wa.Wasm.Section{Sd.Byte.to_u32(Sd.Byte.from_u32(11)), c11}, ss}} : Maybe<&2, List<&2, Wa.Wasm.Section>>}
  secs.step(g, 11, c11, [], ss, h, rest)

def secs.six(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +P: U32, +c7: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +o: U32, +bs: List<&2, Word(8n)>,
  +h1: {fits.bytes(c1) == True{} : Bool}, +h3: {fits.bytes(c3) == True{} : Bool}, +h5: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}) == True{} : Bool}, +h7: {fits.bytes(c7) == True{} : Bool}, +h10: {fits.bytes(c10) == True{} : Bool}, +h11: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}) == True{} : Bool}
) -> {Wa.Wasm.decode.sections(List.length(&2, Word(8n), secs.bytes(c1, c3, P, c7, c10, o, bs)), secs.bytes(c1, c3, P, c7, c10, o, bs)) ==
    Some{[Wa.Wasm.Section{1, c1}, Wa.Wasm.Section{3, c3}, Wa.Wasm.Section{5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}, Wa.Wasm.Section{7, c7}, Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}]} : Maybe<&2, List<&2, Wa.Wasm.Section>>}:
  +S11 = Cr.Wasm.encode.data(Some{Wa.Wasm.Segment{o, bs}})
  +S10 = Cr.Wasm.encode.section(10, c10, S11)
  +S7 = Cr.Wasm.encode.section(7, c7, S10)
  +S5 = Cr.Wasm.encode.memory(Some{Wa.Wasm.Limits{P}}, S7)
  +S3 = Cr.Wasm.encode.section(3, c3, S5)
  +g1 = Nat.add(0n, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c1)))
  +g3 = Nat.add(g1, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c3)))
  +g5 = Nat.add(g3, List.length(&2, Word(8n), Cr.Wasm.encode.sized(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}})))
  +g7 = Nat.add(g5, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c7)))
  +g10 = Nat.add(g7, List.length(&2, Word(8n), Cr.Wasm.encode.sized(c10)))
  +g11 = Nat.add(g10, List.length(&2, Word(8n), Cr.Wasm.encode.sized(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}})))
  secs.step(0n, 1, c1, S3, [Wa.Wasm.Section{3, c3}, Wa.Wasm.Section{5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}, Wa.Wasm.Section{7, c7}, Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}], h1,
    secs.step(g1, 3, c3, S5, [Wa.Wasm.Section{5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}, Wa.Wasm.Section{7, c7}, Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}], h3,
      secs.step.mem(g3, P, S7, [Wa.Wasm.Section{7, c7}, Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}], h5,
        secs.step(g5, 7, c7, S10, [Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}], h7,
          secs.step(g7, 10, c10, S11, [Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}], h10,
            secs.step.data(g10, o, bs, [], h11, secs.nil(Nat.add(g11, 0n))))))))

# Modules
# -------

# Wasm.decode.module.parts, from the decoded items of its sections
def parts(
  ts: Maybe<&2, List<&2, Wa.Wasm.Type>>, idx: Maybe<&2, List<&2, U32>>, mem: Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>,
  es: Maybe<&2, List<&2, Wa.Wasm.Export>>, cs: Maybe<&2, List<&2, Wa.Wasm.Code>>, seg: Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>
) -> Maybe<&2, Wa.Wasm.Module>:
  Maybe.bind(&2, List<&2, Wa.Wasm.Type>, Wa.Wasm.Module, ts, ts2 =>
    Maybe.bind(&2, List<&2, U32>, Wa.Wasm.Module, idx, idx2 =>
      Maybe.bind(&2, Maybe<&2, Wa.Wasm.Limits>, Wa.Wasm.Module, mem, mem2 =>
        Maybe.bind(&2, List<&2, Wa.Wasm.Export>, Wa.Wasm.Module, es, es2 =>
          Maybe.bind(&2, List<&2, Wa.Wasm.Code>, Wa.Wasm.Module, cs, cs2 =>
            Maybe.bind(&2, Maybe<&2, Wa.Wasm.Segment>, Wa.Wasm.Module, seg, seg2 =>
              Maybe.bind(&2, List<&2, Wa.Wasm.Func>, Wa.Wasm.Module, Wa.Wasm.funcs.of(idx2, cs2), fs =>
                Some{Wa.Wasm.Module{ts2, fs, mem2, es2, seg2}})))))))

# the header, then the six sections, decode to the items of their contents
def mod.of(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +P: U32, +c7: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +o: U32, +bs: List<&2, Word(8n)>,
  +h1: {fits.bytes(c1) == True{} : Bool}, +h3: {fits.bytes(c3) == True{} : Bool}, +h5: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}) == True{} : Bool}, +h7: {fits.bytes(c7) == True{} : Bool}, +h10: {fits.bytes(c10) == True{} : Bool}, +h11: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}) == True{} : Bool}
) -> {Wa.Wasm.decode.module(Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(97), Con{Sd.Byte.from_u32(115), Con{Sd.Byte.from_u32(109), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), secs.bytes(c1, c3, P, c7, c10, o, bs)}}}}}}}}) ==
    parts(Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{c1}),
      Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{c3}),
      Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}})),
      Wa.Wasm.decode.part(~Wa.Wasm.Export, ~Wa.Wasm.decode.export, Some{c7}),
      Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{c10}),
      Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}))) : Maybe<&2, Wa.Wasm.Module>}:
  +B = secs.bytes(c1, c3, P, c7, c10, o, bs)
  %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Section>>, Wa.Wasm.decode.sections(List.length(&2, Word(8n), B), B), Some{[Wa.Wasm.Section{1, c1}, Wa.Wasm.Section{3, c3}, Wa.Wasm.Section{5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}, Wa.Wasm.Section{7, c7}, Wa.Wasm.Section{10, c10}, Wa.Wasm.Section{11, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}]},
    secs.six(c1, c3, P, c7, c10, o, bs, h1, h3, h5, h7, h10, h11)) :
    {Wa.Wasm.decode.module.sections(_) ==
    parts(Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{c1}),
      Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{c3}),
      Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}})),
      Wa.Wasm.decode.part(~Wa.Wasm.Export, ~Wa.Wasm.decode.export, Some{c7}),
      Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{c10}),
      Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}))) : Maybe<&2, Wa.Wasm.Module>}
  {==}

# Wasm.encode of a module of the subset with a memory and one data segment:
# the header, then its sections as secs.bytes spells them
def enc.form(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +P: U32, +es: List<&2, Wa.Wasm.Export>, +o: U32, +bs: List<&2, Word(8n)>) ->
  {Cr.Wasm.encode(Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, es, Some{Wa.Wasm.Segment{o, bs}}}) ==
    Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(97), Con{Sd.Byte.from_u32(115), Con{Sd.Byte.from_u32(109), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), secs.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs)), P, Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs)), o, bs)}}}}}}}} : List<&2, Word(8n)>}:
  {==}

# such a module decodes to the items of its sections' contents
def mod.enc(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +P: U32, +es: List<&2, Wa.Wasm.Export>, +o: U32, +bs: List<&2, Word(8n)>,
  +h1: {fits.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))) == True{} : Bool}, +h3: {fits.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))) == True{} : Bool}, +h5: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}) == True{} : Bool}, +h7: {fits.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es))) == True{} : Bool}, +h10: {fits.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))) == True{} : Bool}, +h11: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}) == True{} : Bool}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, es, Some{Wa.Wasm.Segment{o, bs}}})) ==
    parts(Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))}),
      Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))}),
      Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}})),
      Wa.Wasm.decode.part(~Wa.Wasm.Export, ~Wa.Wasm.decode.export, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es))}),
      Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))}),
      Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}))) : Maybe<&2, Wa.Wasm.Module>}:
  %Equal.sym(List<&2, Word(8n)>, Cr.Wasm.encode(Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, es, Some{Wa.Wasm.Segment{o, bs}}}),
    Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(97), Con{Sd.Byte.from_u32(115), Con{Sd.Byte.from_u32(109), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(0), secs.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs)), P, Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs)), o, bs)}}}}}}}}, enc.form(ts, fs, P, es, o, bs)) :
    {Wa.Wasm.decode.module(_) == parts(Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))}),
      Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))}),
      Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}})),
      Wa.Wasm.decode.part(~Wa.Wasm.Export, ~Wa.Wasm.decode.export, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es))}),
      Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))}),
      Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(o), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(bs)})}}}}))) : Maybe<&2, Wa.Wasm.Module>}
  mod.of(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs)), P, Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es)), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs)), o, bs, h1, h3, h5, h7, h10, h11)

# The memory section
# ------------------

# a vector of one item, then the byte y
def count1(+y: Word(8n), +U: List<&2, Word(8n)>) -> {Wa.Wasm.decode.count(Con{Sd.Byte.from_u32(1), Con{y, U}}) == Some{Wa.Wasm.Decoded{1n, Con{y, U}}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  %Equal.sym(Bool, Wa.Wasm.has(Con{y, U}, 1), True{}, has0(U)) :
    {Wa.Wasm.decode.count.if(_, 1, Con{y, U}) == Some{Wa.Wasm.Decoded{1n, Con{y, U}}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  {==}

def lim(+P: U32) -> {Wa.Wasm.decode.limits(Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}) == Some{Wa.Wasm.Decoded{Wa.Wasm.Limits{P}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Limits>>}:
  +U = Cr.Wasm.encode.uleb(P)
  %app.nil(Word(8n), U) : {Wa.Wasm.decode.limits(Con{Sd.Byte.from_u32(0), _}) == Some{Wa.Wasm.Decoded{Wa.Wasm.Limits{P}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Limits>>}
  %I.uleb.back(P, []) : {Wa.Wasm.decode.bind(U32, Wa.Wasm.Limits, _, n => r => Some{Wa.Wasm.Decoded{Wa.Wasm.Limits{n}, r}}) ==
    Some{Wa.Wasm.Decoded{Wa.Wasm.Limits{P}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Limits>>}
  {==}

# the memory section's content decodes to its limits
def part.mem(+P: U32) ->
  {Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}})) ==
    Some{Some{Wa.Wasm.Limits{P}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>}:
  +U = Cr.Wasm.encode.uleb(P)
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.count(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), U}}), Some{Wa.Wasm.Decoded{1n, Con{Sd.Byte.from_u32(0), U}}}, count1(Sd.Byte.from_u32(0), U)) :
    {Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.done(List<&2, Wa.Wasm.Limits>,
      Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Limits>, _, n => r => Wa.Wasm.decode.items(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, n, r)))) ==
      Some{Some{Wa.Wasm.Limits{P}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Limits>>, Wa.Wasm.decode.limits(Con{Sd.Byte.from_u32(0), U}), Some{Wa.Wasm.Decoded{Wa.Wasm.Limits{P}, []}}, lim(P)) :
    {Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.done(List<&2, Wa.Wasm.Limits>,
      Wa.Wasm.decode.bind(Wa.Wasm.Limits, List<&2, Wa.Wasm.Limits>, _, x => r =>
        Wa.Wasm.decode.cons(Wa.Wasm.Limits, x, Wa.Wasm.decode.items(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, 0n, r))))) ==
      Some{Some{Wa.Wasm.Limits{P}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>}
  {==}

# The data section
# ----------------

def dbytes.app(+B: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, +h: {fits.bytes(B) == True{} : Bool}) ->
  {Wa.Wasm.decode.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.sized(B), rest)) == Some{Wa.Wasm.Decoded{B, rest}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}:
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), B))
  +X = List.append(&2, Word(8n), B, rest)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, B), rest), List.append(&2, Word(8n), u, X), app.assoc(Word(8n), u, B, rest)) :
    {Wa.Wasm.decode.bytes(_) == Some{Wa.Wasm.Decoded{B, rest}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.count(List.append(&2, Word(8n), u, X)),
    Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), B), X}}, count.sized(B, rest, h)) :
    {Wa.Wasm.decode.bind(Nat, List<&2, Word(8n)>, _, n => r => Wa.Wasm.decode.take(n, r)) == Some{Wa.Wasm.Decoded{B, rest}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
  take.app(B, rest)

def dbytes(+B: List<&2, Word(8n)>, +h: {fits.bytes(B) == True{} : Bool}) ->
  {Wa.Wasm.decode.bytes(Cr.Wasm.encode.sized(B)) == Some{Wa.Wasm.Decoded{B, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}:
  %app.nil(Word(8n), Cr.Wasm.encode.sized(B)) : {Wa.Wasm.decode.bytes(_) == Some{Wa.Wasm.Decoded{B, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>}
  dbytes.app(B, [], h)

def ddata(+B: List<&2, Word(8n)>, +h: {fits.bytes(B) == True{} : Bool}) ->
  {Wa.Wasm.decode.data(Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})}}) ==
    Some{Wa.Wasm.Decoded{Wa.Wasm.Segment{16, B}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Segment>>}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.bytes(Cr.Wasm.encode.sized(B)), Some{Wa.Wasm.Decoded{B, []}}, dbytes(B, h)) :
    {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Segment, _, b => r4 => Some{Wa.Wasm.Decoded{Wa.Wasm.Segment{16, b}, r4}}) ==
      Some{Wa.Wasm.Decoded{Wa.Wasm.Segment{16, B}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Segment>>}
  {==}

# the data section's content decodes to its segment
def part.data(+B: List<&2, Word(8n)>, +h: {fits.bytes(B) == True{} : Bool}) ->
  {Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data,
    Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})}}}})) ==
    Some{Some{Wa.Wasm.Segment{16, B}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>}:
  +U = {Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})} : List<&2, Word(8n)>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.count(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), U}}), Some{Wa.Wasm.Decoded{1n, Con{Sd.Byte.from_u32(0), U}}}, count1(Sd.Byte.from_u32(0), U)) :
    {Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.done(List<&2, Wa.Wasm.Segment>,
      Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Segment>, _, n => r => Wa.Wasm.decode.items(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, n, r)))) ==
      Some{Some{Wa.Wasm.Segment{16, B}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Segment>>, Wa.Wasm.decode.data(Con{Sd.Byte.from_u32(0), U}), Some{Wa.Wasm.Decoded{Wa.Wasm.Segment{16, B}, []}}, ddata(B, h)) :
    {Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.done(List<&2, Wa.Wasm.Segment>,
      Wa.Wasm.decode.bind(Wa.Wasm.Segment, List<&2, Wa.Wasm.Segment>, _, x => r =>
        Wa.Wasm.decode.cons(Wa.Wasm.Segment, x, Wa.Wasm.decode.items(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, 0n, r))))) ==
      Some{Some{Wa.Wasm.Segment{16, B}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>}
  {==}

# The types, indices, and code sections (for any list of types/functions)
# -----------------------------------------------------------------------

def i32s.len(n: Nat) -> {List.length(&2, Word(8n), Cr.Wasm.encode.i32s(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Word(8n), Cr.Wasm.encode.i32s(p)), p, i32s.len(p))

def i32s.ok(n: Nat) -> {Wa.Wasm.is_i32s(Cr.Wasm.encode.i32s(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      i32s.ok(p)

def i32s.round(+n: Nat, +rest: List<&2, Word(8n)>, +h: {fits.bytes(Cr.Wasm.encode.i32s(n)) == True{} : Bool}) ->
  {Wa.Wasm.decode.i32s(List.append(&2, Word(8n), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(n)), rest)) ==
    Some{Wa.Wasm.Decoded{n, rest}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}:
  +B = Cr.Wasm.encode.i32s(n)
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.sized(B), rest)),
    Some{Wa.Wasm.Decoded{B, rest}}, dbytes.app(B, rest, h)) :
    {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Nat, _, +xs => r => Wa.Wasm.decode.keep(Nat, Wa.Wasm.is_i32s(xs), List.length(&2, Word(8n), xs), r)) ==
      Some{Wa.Wasm.Decoded{n, rest}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  %Equal.sym(Bool, Wa.Wasm.is_i32s(B), True{}, i32s.ok(n)) :
    {Wa.Wasm.decode.keep(Nat, _, List.length(&2, Word(8n), B), rest) == Some{Wa.Wasm.Decoded{n, rest}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  %Equal.sym(Nat, List.length(&2, Word(8n), B), n, i32s.len(n)) :
    {Some{Wa.Wasm.Decoded{_, rest}} == Some{Wa.Wasm.Decoded{n, rest}} : Maybe<&2, Wa.Wasm.Decoded<Nat>>}
  {==}

def fits.type(t: Wa.Wasm.Type) -> Bool:
  match t:
    case Wa.Wasm.Type{p, q}:
      Bool.and(fits.bytes(Cr.Wasm.encode.i32s(p)), fits.bytes(Cr.Wasm.encode.i32s(q)))

def fits.types(ts: List<&2, Wa.Wasm.Type>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Bool.and(fits.type(t), fits.types(rest))

def functype.round(t: Wa.Wasm.Type, +rest: List<&2, Word(8n)>, +ht: {fits.type(t) == True{} : Bool}) ->
  {Wa.Wasm.decode.functype(List.append(&2, Word(8n), Cr.Wasm.encode.functype(t), rest)) ==
    Some{Wa.Wasm.Decoded{t, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Type>>}:
  match t:
    case Wa.Wasm.Type{+p, +q}:
      +sp = Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(p))
      +sq = Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(q))
      +hp = I.and.l(fits.bytes(Cr.Wasm.encode.i32s(p)), fits.bytes(Cr.Wasm.encode.i32s(q)), ht)
      +hq = I.and.r(fits.bytes(Cr.Wasm.encode.i32s(p)), fits.bytes(Cr.Wasm.encode.i32s(q)), ht)
      +R = List.append(&2, Word(8n), sq, rest)
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), sp, sq), rest), List.append(&2, Word(8n), sp, R),
        app.assoc(Word(8n), sp, sq, rest)) :
        {Wa.Wasm.decode.functype(Con{Sd.Byte.from_u32(96), _}) == Some{Wa.Wasm.Decoded{Wa.Wasm.Type{p, q}, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Type>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.i32s(List.append(&2, Word(8n), sp, R)), Some{Wa.Wasm.Decoded{p, R}}, i32s.round(p, R, hp)) :
        {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Type, _, p2 => r2 => Wa.Wasm.decode.bind(Nat, Wa.Wasm.Type, Wa.Wasm.decode.i32s(r2), q2 => r3 =>
          Some{Wa.Wasm.Decoded{Wa.Wasm.Type{p2, q2}, r3}})) == Some{Wa.Wasm.Decoded{Wa.Wasm.Type{p, q}, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Type>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.i32s(R), Some{Wa.Wasm.Decoded{q, rest}}, i32s.round(q, rest, hq)) :
        {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Type, _, q2 => r3 => Some{Wa.Wasm.Decoded{Wa.Wasm.Type{p, q2}, r3}}) ==
          Some{Wa.Wasm.Decoded{Wa.Wasm.Type{p, q}, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Type>>}
      {==}

def has.functypes(ts: List<&2, Wa.Wasm.Type>, +h: {fits.list(Wa.Wasm.Type, ts) == True{} : Bool}) ->
  {Wa.Wasm.has(Cr.Wasm.encode.functypes(ts), Cr.Wasm.encode.len(Wa.Wasm.Type, ts)) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Type{+p, +q}, +rest}:
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Type, rest)))
      %Equal.sym(U32, Cr.Wasm.encode.len(Wa.Wasm.Type, Con{Wa.Wasm.Type{p, q}, rest}), U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Type, rest)),
        L.len.cons(Wa.Wasm.Type, Wa.Wasm.Type{p, q}, rest)) :
        {Wa.Wasm.has(List.append(&2, Word(8n), Cr.Wasm.encode.functype(Wa.Wasm.Type{p, q}), Cr.Wasm.encode.functypes(rest)), _) == True{} : Bool}
      I.has.inc(Sd.Byte.from_u32(96), List.append(&2, Word(8n), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(p)), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(q))),
        Cr.Wasm.encode.functypes(rest), Cr.Wasm.encode.len(Wa.Wasm.Type, rest),
        I.not.t(z, I.and.l(Bool.not(z), fits.list(Wa.Wasm.Type, rest), h)),
        has.functypes(rest, I.and.r(Bool.not(z), fits.list(Wa.Wasm.Type, rest), h)))

def items.functypes(ts: List<&2, Wa.Wasm.Type>, +ht: {fits.types(ts) == True{} : Bool}) ->
  {Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, List.length(&2, Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts)) ==
    Some{Wa.Wasm.Decoded{ts, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Type>>>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +h1 = I.and.l(fits.type(t), fits.types(rest), ht)
      +h2 = I.and.r(fits.type(t), fits.types(rest), ht)
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Type>>, Wa.Wasm.decode.functype(List.append(&2, Word(8n), Cr.Wasm.encode.functype(t), Cr.Wasm.encode.functypes(rest))),
        Some{Wa.Wasm.Decoded{t, Cr.Wasm.encode.functypes(rest)}}, functype.round(t, Cr.Wasm.encode.functypes(rest), h1)) :
        {Wa.Wasm.decode.bind(Wa.Wasm.Type, List<&2, Wa.Wasm.Type>, _, x => r => Wa.Wasm.decode.cons(Wa.Wasm.Type, x,
          Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, List.length(&2, Wa.Wasm.Type, rest), r))) ==
          Some{Wa.Wasm.Decoded{Con{t, rest}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Type>>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Type>>>,
        Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, List.length(&2, Wa.Wasm.Type, rest), Cr.Wasm.encode.functypes(rest)),
        Some{Wa.Wasm.Decoded{rest, []}}, items.functypes(rest, h2)) :
        {Wa.Wasm.decode.cons(Wa.Wasm.Type, t, _) == Some{Wa.Wasm.Decoded{Con{t, rest}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Type>>>}
      {==}

def part.types(+ts: List<&2, Wa.Wasm.Type>, +hl: {fits.list(Wa.Wasm.Type, ts) == True{} : Bool}, +ht: {fits.types(ts) == True{} : Bool}) ->
  {Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))}) ==
    Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}:
  +n = Cr.Wasm.encode.len(Wa.Wasm.Type, ts)
  +B = Cr.Wasm.encode.functypes(ts)
  %I.uleb.back(n, B) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Type>, Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Type>,
      Wa.Wasm.decode.bind(U32, Nat, _, +m => +r => Wa.Wasm.decode.count.if(Wa.Wasm.has(r, m), m, r)),
      k => r => Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, k, r))) == Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}
  %Equal.sym(Bool, Wa.Wasm.has(B, n), True{}, has.functypes(ts, hl)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Type>, Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Type>,
      Wa.Wasm.decode.count.if(_, n, B), k => r => Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, k, r))) == Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}
  %list.nat(Wa.Wasm.Type, ts, hl) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Type>, Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, _, B)) == Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Type>>>,
    Wa.Wasm.decode.items(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, List.length(&2, Wa.Wasm.Type, ts), B),
    Some{Wa.Wasm.Decoded{ts, []}}, items.functypes(ts, ht)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Type>, _) == Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}
  {==}

def func.tids(fs: List<&2, Wa.Wasm.Func>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Wa.Wasm.Func{x, _, _}, rest}:
      Con{x, func.tids(rest)}

def func.codes(fs: List<&2, Wa.Wasm.Func>) -> List<&2, Wa.Wasm.Code>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Wa.Wasm.Func{_, n, body}, rest}:
      Con{Wa.Wasm.Code{n, body}, func.codes(rest)}

def funcs.of.round(fs: List<&2, Wa.Wasm.Func>) -> {Wa.Wasm.funcs.of(func.tids(fs), func.codes(fs)) == Some{fs} : Maybe<&2, List<&2, Wa.Wasm.Func>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Func{+x, +n, +body}, +rest}:
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Func>>, Wa.Wasm.funcs.of(func.tids(rest), func.codes(rest)), Some{rest}, funcs.of.round(rest)) :
        {Wa.Wasm.funcs.cons(Wa.Wasm.Func{x, n, body}, _) == Some{Con{Wa.Wasm.Func{x, n, body}, rest}} : Maybe<&2, List<&2, Wa.Wasm.Func>>}
      {==}

def has.indices(fs: List<&2, Wa.Wasm.Func>, +h: {fits.list(Wa.Wasm.Func, fs) == True{} : Bool}) ->
  {Wa.Wasm.has(Cr.Wasm.encode.indices(fs), Cr.Wasm.encode.len(Wa.Wasm.Func, fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Func{+x, n, b}, +rest}:
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Func, rest)))
      %Equal.sym(U32, Cr.Wasm.encode.len(Wa.Wasm.Func, Con{Wa.Wasm.Func{x, n, b}, rest}), U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Func, rest)),
        L.len.cons(Wa.Wasm.Func, Wa.Wasm.Func{x, n, b}, rest)) :
        {Wa.Wasm.has(List.append(&2, Word(8n), Cr.Wasm.encode.uleb(x), Cr.Wasm.encode.indices(rest)), _) == True{} : Bool}
      I.has.uleb(x, Cr.Wasm.encode.indices(rest), Cr.Wasm.encode.len(Wa.Wasm.Func, rest),
        I.not.t(z, I.and.l(Bool.not(z), fits.list(Wa.Wasm.Func, rest), h)),
        has.indices(rest, I.and.r(Bool.not(z), fits.list(Wa.Wasm.Func, rest), h)))

def items.indices(fs: List<&2, Wa.Wasm.Func>) ->
  {Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, List.length(&2, Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs)) ==
    Some{Wa.Wasm.Decoded{func.tids(fs), []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, U32>>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Func{+x, _, _}, +rest}:
      %I.uleb.back(x, Cr.Wasm.encode.indices(rest)) :
        {Wa.Wasm.decode.bind(U32, List<&2, U32>, _, v => r => Wa.Wasm.decode.cons(U32, v,
          Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, List.length(&2, Wa.Wasm.Func, rest), r))) ==
          Some{Wa.Wasm.Decoded{Con{x, func.tids(rest)}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, U32>>>,
        Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, List.length(&2, Wa.Wasm.Func, rest), Cr.Wasm.encode.indices(rest)),
        Some{Wa.Wasm.Decoded{func.tids(rest), []}}, items.indices(rest)) :
        {Wa.Wasm.decode.cons(U32, x, _) == Some{Wa.Wasm.Decoded{Con{x, func.tids(rest)}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, U32>>>}
      {==}

def part.indices(+fs: List<&2, Wa.Wasm.Func>, +hl: {fits.list(Wa.Wasm.Func, fs) == True{} : Bool}) ->
  {Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))}) ==
    Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}:
  +n = Cr.Wasm.encode.len(Wa.Wasm.Func, fs)
  +B = Cr.Wasm.encode.indices(fs)
  %I.uleb.back(n, B) :
    {Wa.Wasm.decode.done(List<&2, U32>, Wa.Wasm.decode.bind(Nat, List<&2, U32>,
      Wa.Wasm.decode.bind(U32, Nat, _, +m => +r => Wa.Wasm.decode.count.if(Wa.Wasm.has(r, m), m, r)),
      k => r => Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, k, r))) == Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Bool, Wa.Wasm.has(B, n), True{}, has.indices(fs, hl)) :
    {Wa.Wasm.decode.done(List<&2, U32>, Wa.Wasm.decode.bind(Nat, List<&2, U32>,
      Wa.Wasm.decode.count.if(_, n, B), k => r => Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, k, r))) == Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}
  %list.nat(Wa.Wasm.Func, fs, hl) :
    {Wa.Wasm.decode.done(List<&2, U32>, Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, _, B)) == Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, U32>>>,
    Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.u32, List.length(&2, Wa.Wasm.Func, fs), B),
    Some{Wa.Wasm.Decoded{func.tids(fs), []}}, items.indices(fs)) :
    {Wa.Wasm.decode.done(List<&2, U32>, _) == Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}
  {==}

# The code section
# ----------------

# an entry of the code section, whose code X decodes to Cd
def code.round(+X: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, -Cd: Wa.Wasm.Code, +hF: {fits.bytes(X) == True{} : Bool},
  d: {Wa.Wasm.decode.func(X) == Some{Wa.Wasm.Decoded{Cd, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}) ->
  {Wa.Wasm.decode.code(List.append(&2, Word(8n), Cr.Wasm.encode.sized(X), rest)) == Some{Wa.Wasm.Decoded{Cd, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), X))
  +Y = List.append(&2, Word(8n), X, rest)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), rest), List.append(&2, Word(8n), u, Y), app.assoc(Word(8n), u, X, rest)) :
    {Wa.Wasm.decode.code(_) == Some{Wa.Wasm.Decoded{Cd, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Nat>>, Wa.Wasm.decode.count(List.append(&2, Word(8n), u, Y)), Some{Wa.Wasm.Decoded{List.length(&2, Word(8n), X), Y}}, count.sized(X, rest, hF)) :
    {Wa.Wasm.decode.bind(Nat, Wa.Wasm.Code, _, n => r =>
      Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Code, Wa.Wasm.decode.take(n, r), c => r2 =>
        Wa.Wasm.decode.whole(Wa.Wasm.Code, Wa.Wasm.decode.func(c), r2))) == Some{Wa.Wasm.Decoded{Cd, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Word(8n)>>>, Wa.Wasm.decode.take(List.length(&2, Word(8n), X), Y), Some{Wa.Wasm.Decoded{X, rest}}, take.app(X, rest)) :
    {Wa.Wasm.decode.bind(List<&2, Word(8n)>, Wa.Wasm.Code, _, c => r2 =>
        Wa.Wasm.decode.whole(Wa.Wasm.Code, Wa.Wasm.decode.func(c), r2)) == Some{Wa.Wasm.Decoded{Cd, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>, Wa.Wasm.decode.func(X), Some{Wa.Wasm.Decoded{Cd, []}}, d) :
    {Wa.Wasm.decode.whole(Wa.Wasm.Code, _, rest) == Some{Wa.Wasm.Decoded{Cd, rest}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  {==}

# two entries hold 2 bytes
def has.two(+X: List<&2, Word(8n)>, +Z: List<&2, Word(8n)>) ->
  {Wa.Wasm.has(List.append(&2, Word(8n), Cr.Wasm.encode.sized(X), List.append(&2, Word(8n), Cr.Wasm.encode.sized(Z), [])), 2) == True{} : Bool}:
  +ux = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), X))
  +uz = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), Z))
  +ZR = List.append(&2, Word(8n), Cr.Wasm.encode.sized(Z), [])
  +hz = {(%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), uz, Z), []), List.append(&2, Word(8n), uz, List.append(&2, Word(8n), Z, [])),
      app.assoc(Word(8n), uz, Z, [])) : {Wa.Wasm.has(_, 1) == True{} : Bool};
    I.has.uleb(Cr.Wasm.encode.len(Word(8n), Z), List.append(&2, Word(8n), Z, []), 0, {==}, has0(List.append(&2, Word(8n), Z, [])))) :
    {Wa.Wasm.has(ZR, 1) == True{} : Bool}}
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), ux, X), ZR), List.append(&2, Word(8n), ux, List.append(&2, Word(8n), X, ZR)),
    app.assoc(Word(8n), ux, X, ZR)) : {Wa.Wasm.has(_, 2) == True{} : Bool}
  I.has.uleb(Cr.Wasm.encode.len(Word(8n), X), List.append(&2, Word(8n), X, ZR), 1, {==}, I.has.append(X, ZR, 1, hz))

# the code section's content, of two functions, decodes to their codes
def part.code.of(+xa: U32, +na: Nat, +ba: List<&2, Wa.Wasm.Instr>, +xr: U32, +nr: Nat, +br: List<&2, Wa.Wasm.Instr>,
  +hA: {fits.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))) == True{} : Bool}, +hR: {fits.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))) == True{} : Bool},
  dA: {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{na, ba}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>},
  dR: {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{nr, br}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}) ->
  {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Con{Sd.Byte.from_u32(2), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))), []))}}) ==
    Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}:
  +ZR = List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))), [])
  +Y = List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))), ZR)
  %Equal.sym(Bool, Wa.Wasm.has(Y, 2), True{}, has.two(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)])), List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)])))) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.count.if(_, 2, Y), n => r =>
      Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, n, r))) == Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>, Wa.Wasm.decode.code(Y), Some{Wa.Wasm.Decoded{Wa.Wasm.Code{na, ba}, ZR}}, code.round(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)])), ZR, Wa.Wasm.Code{na, ba}, hA, dA)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.bind(Wa.Wasm.Code, List<&2, Wa.Wasm.Code>, _, x => r =>
      Wa.Wasm.decode.cons(Wa.Wasm.Code, x, Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, 1n, r)))) == Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>, Wa.Wasm.decode.code(ZR), Some{Wa.Wasm.Decoded{Wa.Wasm.Code{nr, br}, []}}, code.round(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)])), [], Wa.Wasm.Code{nr, br}, hR, dR)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.cons(Wa.Wasm.Code, Wa.Wasm.Code{na, ba}, Wa.Wasm.decode.bind(Wa.Wasm.Code, List<&2, Wa.Wasm.Code>, _, x => r =>
      Wa.Wasm.decode.cons(Wa.Wasm.Code, x, Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, 0n, r))))) == Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  {==}

# the codes of two functions: a vector of 2, then the code of each
def codes.two(+xa: U32, +na: Nat, +ba: List<&2, Wa.Wasm.Instr>, +xr: U32, +nr: Nat, +br: List<&2, Wa.Wasm.Instr>) ->
  {Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, [Wa.Wasm.Func{xa, na, ba}, Wa.Wasm.Func{xr, nr, br}]), Cr.Wasm.encode.codes([Wa.Wasm.Func{xa, na, ba}, Wa.Wasm.Func{xr, nr, br}])) == Con{Sd.Byte.from_u32(2), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))), []))} : List<&2, Word(8n)>}:
  {==}

# the code section's content of the functions FA and FR, of the locals na
# and nr and the bodies ba and br, decodes to their codes
def part.code(+FA: Wa.Wasm.Func, +FR: Wa.Wasm.Func, +xa: U32, +na: Nat, +ba: List<&2, Wa.Wasm.Instr>, +xr: U32, +nr: Nat, +br: List<&2, Wa.Wasm.Instr>,
  eA: {FA == Wa.Wasm.Func{xa, na, ba} : Wa.Wasm.Func}, eR: {FR == Wa.Wasm.Func{xr, nr, br} : Wa.Wasm.Func},
  +hA: {fits.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))) == True{} : Bool}, +hR: {fits.bytes(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))) == True{} : Bool},
  dA: {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{na, ba}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>},
  dR: {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{nr, br}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}) ->
  {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, [FA, FR]), Cr.Wasm.encode.codes([FA, FR]))}) ==
    Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}:
  %Equal.sym(Wa.Wasm.Func, FA, Wa.Wasm.Func{xa, na, ba}, eA) :
    {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, [_, FR]), Cr.Wasm.encode.codes([_, FR]))}) ==
      Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(Wa.Wasm.Func, FR, Wa.Wasm.Func{xr, nr, br}, eR) :
    {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, [Wa.Wasm.Func{xa, na, ba}, _]), Cr.Wasm.encode.codes([Wa.Wasm.Func{xa, na, ba}, _]))}) ==
      Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(List<&2, Word(8n)>, Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, [Wa.Wasm.Func{xa, na, ba}, Wa.Wasm.Func{xr, nr, br}]), Cr.Wasm.encode.codes([Wa.Wasm.Func{xa, na, ba}, Wa.Wasm.Func{xr, nr, br}])), Con{Sd.Byte.from_u32(2), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(na), Cr.Wasm.encode.instrs(ba, [Sd.Byte.from_u32(11)]))), List.append(&2, Word(8n), Cr.Wasm.encode.sized(List.append(&2, Word(8n), Cr.Wasm.encode.locals(nr), Cr.Wasm.encode.instrs(br, [Sd.Byte.from_u32(11)]))), []))},
    codes.two(xa, na, ba, xr, nr, br)) :
    {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{_}) == Some{[Wa.Wasm.Code{na, ba}, Wa.Wasm.Code{nr, br}]} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  part.code.of(xa, na, ba, xr, nr, br, hA, hR, dA, dR)

# 0 + w = w
def Word.add0(n: Nat, w: Word(n)) -> {Word.adc(n, Word.zero(n), w, False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, Word.add0(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, Word.add0(p, t))

def U32.add0(x: U32) -> {U32.add(0, x) == x : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(32n), U32, y => U32{y}, Word.adc(32n, Word.zero(32n), w, False{}, False{}), w, Word.add0(32n, w))

# a function's code of 3 locals, whose body decodes to b
def func.three(+bs: List<&2, Word(8n)>, -b: List<&2, Wa.Wasm.Instr>,
  h: {Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), bs), bs) == Some{Wa.Wasm.Decoded{b, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>}) ->
  {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(3n), bs)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{3n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>, Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), bs), bs),
    Some{Wa.Wasm.Decoded{b, []}}, h) :
    {Wa.Wasm.decode.bind(List<&2, Wa.Wasm.Instr>, Wa.Wasm.Code, _, x => r => Some{Wa.Wasm.Decoded{Wa.Wasm.Code{U32.to_nat(3), x}, r}}) ==
      Some{Wa.Wasm.Decoded{Wa.Wasm.Code{3n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  {==}

# one group of N locals, then the bytes IR
def has.locals(+N: U32, +IR: List<&2, Word(8n)>) ->
  {Wa.Wasm.has(List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(N), [Sd.Byte.from_u32(127)]), IR), 1) == True{} : Bool}:
  +u = Cr.Wasm.encode.uleb(N)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, [Sd.Byte.from_u32(127)]), IR), List.append(&2, Word(8n), u, Con{Sd.Byte.from_u32(127), IR}), app.assoc(Word(8n), u, [Sd.Byte.from_u32(127)], IR)) :
    {Wa.Wasm.has(_, 1) == True{} : Bool}
  I.has.uleb(N, Con{Sd.Byte.from_u32(127), IR}, 0, {==}, has0(Con{Sd.Byte.from_u32(127), IR}))

def local.round(+N: U32, +IR: List<&2, Word(8n)>) ->
  {Wa.Wasm.decode.local(List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(N), [Sd.Byte.from_u32(127)]), IR)) == Some{Wa.Wasm.Decoded{N, IR}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}:
  +u = Cr.Wasm.encode.uleb(N)
  %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, [Sd.Byte.from_u32(127)]), IR), List.append(&2, Word(8n), u, Con{Sd.Byte.from_u32(127), IR}), app.assoc(Word(8n), u, [Sd.Byte.from_u32(127)], IR)) :
    {Wa.Wasm.decode.local(_) == Some{Wa.Wasm.Decoded{N, IR}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  %I.uleb.back(N, Con{Sd.Byte.from_u32(127), IR}) :
    {Wa.Wasm.decode.bind(U32, U32, _, n => r => Wa.Wasm.decode.bind(U32, U32, Wa.Wasm.decode.byte(127, r), t => r2 => Some{Wa.Wasm.Decoded{n, r2}})) ==
      Some{Wa.Wasm.Decoded{N, IR}} : Maybe<&2, Wa.Wasm.Decoded<U32>>}
  {==}

def locals.one(+N: U32, +hN: {U32.is_le(N, 50000) == True{} : Bool}) -> {Wa.Wasm.locals.sum([N], 0) == Some{N} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(0, N), N, U32.add0(N)) : {Wa.Wasm.locals.if(Bool.and(U32.is_le(N, 50000), U32.is_le(_, 50000)), u => Wa.Wasm.locals.sum([], _)) == Some{N} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_le(N, 50000), True{}, hN) : {Wa.Wasm.locals.if(Bool.and(_, _), u => Wa.Wasm.locals.sum([], N)) == Some{N} : Maybe<&2, U32>}
  {==}

# a function's code of one group of N locals, whose body decodes to b
def func.many.of(+N: U32, -n: Nat, +IR: List<&2, Word(8n)>, -b: List<&2, Wa.Wasm.Instr>,
  +hN: {U32.is_le(N, 50000) == True{} : Bool}, eN: {U32.to_nat(N) == n : Nat},
  h: {Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR) == Some{Wa.Wasm.Decoded{b, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>}) ->
  {Wa.Wasm.decode.func(Con{Sd.Byte.from_u32(1), List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(N), [Sd.Byte.from_u32(127)]), IR)}) ==
    Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  +W = List.append(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(N), [Sd.Byte.from_u32(127)]), IR)
  %Equal.sym(Bool, Wa.Wasm.has(W, 1), True{}, has.locals(N, IR)) :
    {Wa.Wasm.decode.bind(List<&2, U32>, Wa.Wasm.Code,
      Wa.Wasm.decode.bind(Nat, List<&2, U32>, Wa.Wasm.decode.count.if(_, 1, W), n => r => Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.local, n, r)),
      ns => r => Wa.Wasm.decode.func.body(Wa.Wasm.locals.sum(ns, 0), r)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<U32>>, Wa.Wasm.decode.local(W), Some{Wa.Wasm.Decoded{N, IR}}, local.round(N, IR)) :
    {Wa.Wasm.decode.bind(List<&2, U32>, Wa.Wasm.Code,
      Wa.Wasm.decode.bind(U32, List<&2, U32>, _, x => r => Wa.Wasm.decode.cons(U32, x, Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.local, 0n, r))),
      ns => r => Wa.Wasm.decode.func.body(Wa.Wasm.locals.sum(ns, 0), r)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, U32>, Wa.Wasm.locals.sum([N], 0), Some{N}, locals.one(N, hN)) :
    {Wa.Wasm.decode.func.body(_, IR) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>, Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR),
    Some{Wa.Wasm.Decoded{b, []}}, h) :
    {Wa.Wasm.decode.bind(List<&2, Wa.Wasm.Instr>, Wa.Wasm.Code, _, x => r => Some{Wa.Wasm.Decoded{Wa.Wasm.Code{U32.to_nat(N), x}, r}}) ==
      Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Nat, U32.to_nat(N), n, eN) : {Some{Wa.Wasm.Decoded{Wa.Wasm.Code{_, b}, []}} == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  {==}

# a function's code of 0 locals, whose body decodes to b
def func.zero(+IR: List<&2, Word(8n)>, -b: List<&2, Wa.Wasm.Instr>,
  h: {Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR) == Some{Wa.Wasm.Decoded{b, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>}) ->
  {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(0n), IR)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{0n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  %Equal.sym(Bool, Wa.Wasm.has(IR, 0), True{}, has0(IR)) :
    {Wa.Wasm.decode.bind(List<&2, U32>, Wa.Wasm.Code,
      Wa.Wasm.decode.bind(Nat, List<&2, U32>, Wa.Wasm.decode.count.if(_, 0, IR), n => r => Wa.Wasm.decode.items(~U32, ~Wa.Wasm.decode.local, n, r)),
      ns => r => Wa.Wasm.decode.func.body(Wa.Wasm.locals.sum(ns, 0), r)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{0n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>, Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR),
    Some{Wa.Wasm.Decoded{b, []}}, h) :
    {Wa.Wasm.decode.bind(List<&2, Wa.Wasm.Instr>, Wa.Wasm.Code, _, x => r => Some{Wa.Wasm.Decoded{Wa.Wasm.Code{0n, x}, r}}) ==
      Some{Wa.Wasm.Decoded{Wa.Wasm.Code{0n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}
  {==}

# a function's code of 1 + m locals, whose body decodes to b
def func.many(+m: Nat, +IR: List<&2, Word(8n)>, -b: List<&2, Wa.Wasm.Instr>,
  +hN: {U32.is_le(U32.from_nat(1n+m), 50000) == True{} : Bool}, eN: {U32.to_nat(U32.from_nat(1n+m)) == 1n+m : Nat},
  h: {Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR) == Some{Wa.Wasm.Decoded{b, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>}) ->
  {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(1n+m), IR)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{1n+m, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  func.many.of(U32.from_nat(1n+m), 1n+m, IR, b, hN, eN, h)

# a function's code of n locals (0 or 1+m), whose body decodes to b
def func.dec(n: Nat, +IR: List<&2, Word(8n)>, -b: List<&2, Wa.Wasm.Instr>,
  +hN: {U32.is_le(U32.from_nat(n), 50000) == True{} : Bool}, eN: {U32.to_nat(U32.from_nat(n)) == n : Nat},
  h: {Wa.Wasm.decode.instrs(1n+List.length(&2, Word(8n), IR), IR) == Some{Wa.Wasm.Decoded{b, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Instr>>>}) ->
  {Wa.Wasm.decode.func(List.append(&2, Word(8n), Cr.Wasm.encode.locals(n), IR)) == Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, []}} : Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>}:
  match n:
    case 0n:
      func.zero(IR, b, h)
    case 1n+m:
      func.many(m, IR, b, hN, eN, h)

# Sizes helpers needed for generic sections
# -----------------------------------------

# the number of n, as a U32, is n, when n <= M
def tofrom(+n: Nat, +M: U32, +h: N.Le(n, U32.to_nat(M))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +x = U32.from_nat(p)
      +ih = tofrom(p, M, N.weaken(p, U32.to_nat(M), h))
      +h2 = N.le_rw_l(1n+p, 1n+U32.to_nat(x), U32.to_nat(M), Equal.cong(Nat, Nat, q => 1n+q, p, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), p, ih)), h)
      +e = I.U32.inc_nat(x, Equal.sym(Bool, U32.is_zero(U32.inc(x)), False{}, nz(x, M, h2)))
      Equal.trans(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), 1n+p, e, Equal.cong(Nat, Nat, q => 1n+q, U32.to_nat(x), p, ih))

# x <= y makes the comparison at most EQ
def le_true(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

# X sits inside u, X, then Z
def le.mid(+u: List<&2, Word(8n)>, +X: List<&2, Word(8n)>, +Z: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, Word(8n), X), List.length(&2, Word(8n), List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), Z))):
  +lu = List.length(&2, Word(8n), u)
  +lx = List.length(&2, Word(8n), X)
  +ux = List.append(&2, Word(8n), u, X)
  +lux = List.length(&2, Word(8n), ux)
  N.le_trans(lx, lux, List.length(&2, Word(8n), List.append(&2, Word(8n), ux, Z)),
    N.le_rw_r(lx, Nat.add(lu, lx), lux, Equal.sym(Nat, lux, Nat.add(lu, lx), len.app(Word(8n), u, X)), N.le_add_l(lu, lx)),
    N.le_rw_r(lux, Nat.add(lux, List.length(&2, Word(8n), Z)), List.length(&2, Word(8n), List.append(&2, Word(8n), ux, Z)),
      Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), ux, Z)), Nat.add(lux, List.length(&2, Word(8n), Z)), len.app(Word(8n), ux, Z)),
      N.le_add_r(lux, List.length(&2, Word(8n), Z))))

# X sits at the head of X, Z
def le.head(+X: List<&2, Word(8n)>, +Z: List<&2, Word(8n)>) -> N.Le(List.length(&2, Word(8n), X), List.length(&2, Word(8n), List.append(&2, Word(8n), X, Z))):
  +lx = List.length(&2, Word(8n), X)
  +lz = List.length(&2, Word(8n), Z)
  N.le_rw_r(lx, Nat.add(lx, lz), List.length(&2, Word(8n), List.append(&2, Word(8n), X, Z)),
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), X, Z)), Nat.add(lx, lz), len.app(Word(8n), X, Z)), N.le_add_r(lx, lz))

# X sits at the end of P, X
def le.tail(+P: List<&2, Word(8n)>, +X: List<&2, Word(8n)>) -> N.Le(List.length(&2, Word(8n), X), List.length(&2, Word(8n), List.append(&2, Word(8n), P, X))):
  +lp = List.length(&2, Word(8n), P)
  +lx = List.length(&2, Word(8n), X)
  N.le_rw_r(lx, Nat.add(lp, lx), List.length(&2, Word(8n), List.append(&2, Word(8n), P, X)),
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), P, X)), Nat.add(lp, lx), len.app(Word(8n), P, X)), N.le_add_l(lp, lx))

# every uleb is at least 1 byte
def leb.ge1(c: Bool, +b: U32, more: Unit -> List<&2, Word(8n)>) ->
  N.Le(1n, List.length(&2, Word(8n), Cr.Wasm.encode.leb.if(c, b, more))):
  match c:
    case True{}:
      Unit{}
    case False{}:
      N.le_zero(List.length(&2, Word(8n), more(Unit{})))

def uleb.ge1(+v: U32) -> N.Le(1n, List.length(&2, Word(8n), Cr.Wasm.encode.uleb(v))):
  leb.ge1(U32.is_zero(U32.shrn(v, 7n)), U32.and(v, 127), u => Cr.Wasm.encode.uleb.go(4n, U32.shrn(v, 7n)))

def ulebs.ge(ls: List<&2, U32>, +acc: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, U32, ls), List.length(&2, Word(8n), Cr.Wasm.encode.ulebs(ls, acc))):
  match ls:
    case Nil{}:
      N.le_zero(List.length(&2, Word(8n), acc))
    case Con{+l, +rest}:
      +u = Cr.Wasm.encode.uleb(l)
      +R = Cr.Wasm.encode.ulebs(rest, acc)
      N.le_rw_r(1n+List.length(&2, U32, rest), Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), R)),
        List.length(&2, Word(8n), List.append(&2, Word(8n), u, R)),
        Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, R)), Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), R)), len.app(Word(8n), u, R)),
        N.add_mono(1n, List.length(&2, Word(8n), u), List.length(&2, U32, rest), List.length(&2, Word(8n), R), uleb.ge1(l), ulebs.ge(rest, acc)))

def instrs.tail.le(xs: List<&2, Wa.Wasm.Instr>, +acc: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), Cr.Wasm.encode.instrs(xs, acc))):
  match xs:
    case Nil{}:
      N.le_refl(List.length(&2, Word(8n), acc))
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+n}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(65, Cr.Wasm.encode.sleb(n), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(n), R)), le.tail(Cr.Wasm.encode.sleb(n), R)))
        case Wa.Wasm.Instr.local_get{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(32, Cr.Wasm.encode.uleb(i), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), le.tail(Cr.Wasm.encode.uleb(i), R)))
        case Wa.Wasm.Instr.local_set{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(33, Cr.Wasm.encode.uleb(i), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), le.tail(Cr.Wasm.encode.uleb(i), R)))
        case Wa.Wasm.Instr.local_tee{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(34, Cr.Wasm.encode.uleb(i), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), le.tail(Cr.Wasm.encode.uleb(i), R)))
        case Wa.Wasm.Instr.op{o}:
          N.le_succ(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), instrs.tail.le(rest, acc))
        case Wa.Wasm.Instr.eqz{}:
          N.le_succ(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), instrs.tail.le(rest, acc))
        case Wa.Wasm.Instr.load{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(40, I, R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), le.tail(I, R)))
        case Wa.Wasm.Instr.load8_u{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(45, I, R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), le.tail(I, R)))
        case Wa.Wasm.Instr.store{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(54, I, R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), le.tail(I, R)))
        case Wa.Wasm.Instr.store8{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(58, I, R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), le.tail(I, R)))
        case Wa.Wasm.Instr.memory_size{}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_succ(List.length(&2, Word(8n), acc), 1n+List.length(&2, Word(8n), R), N.le_succ(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), instrs.tail.le(rest, acc)))
        case Wa.Wasm.Instr.memory_grow{}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_succ(List.length(&2, Word(8n), acc), 1n+List.length(&2, Word(8n), R), N.le_succ(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), instrs.tail.le(rest, acc)))
        case Wa.Wasm.Instr.block{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          +B = Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})
          +hb = N.le_trans(List.length(&2, Word(8n), R), 1n+List.length(&2, Word(8n), R), List.length(&2, Word(8n), B),
            N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), R), N.le_refl(List.length(&2, Word(8n), R))),
            instrs.tail.le(body, Con{Sd.Byte.from_u32(11), R}))
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), B), List.length(&2, Word(8n), Cr.Wasm.encode.with(2, T, B)),
            N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), B), instrs.tail.le(rest, acc), hb),
            N.le_succ(List.length(&2, Word(8n), B), List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), le.tail(T, B)))
        case Wa.Wasm.Instr.loop{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          +B = Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})
          +hb = N.le_trans(List.length(&2, Word(8n), R), 1n+List.length(&2, Word(8n), R), List.length(&2, Word(8n), B),
            N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), R), N.le_refl(List.length(&2, Word(8n), R))),
            instrs.tail.le(body, Con{Sd.Byte.from_u32(11), R}))
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), B), List.length(&2, Word(8n), Cr.Wasm.encode.with(3, T, B)),
            N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), B), instrs.tail.le(rest, acc), hb),
            N.le_succ(List.length(&2, Word(8n), B), List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), le.tail(T, B)))
        case Wa.Wasm.Instr.br{+l}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(12, Cr.Wasm.encode.uleb(l), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), le.tail(Cr.Wasm.encode.uleb(l), R)))
        case Wa.Wasm.Instr.br_if{+l}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(13, Cr.Wasm.encode.uleb(l), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), le.tail(Cr.Wasm.encode.uleb(l), R)))
        case Wa.Wasm.Instr.br_table{+ls, +d}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = List.append(&2, Word(8n), Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(U32, ls)), Cr.Wasm.encode.ulebs(ls, Cr.Wasm.encode.uleb(d)))
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(14, I, R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), le.tail(I, R)))
        case Wa.Wasm.Instr.call{+idx}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          N.le_trans(List.length(&2, Word(8n), acc), List.length(&2, Word(8n), R), List.length(&2, Word(8n), Cr.Wasm.encode.with(16, Cr.Wasm.encode.uleb(idx), R)),
            instrs.tail.le(rest, acc), N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(idx), R)), le.tail(Cr.Wasm.encode.uleb(idx), R)))

def and.both(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def fits.instrs.of_le(xs: List<&2, Wa.Wasm.Instr>, +acc: List<&2, Word(8n)>, +M: U32,
  +h: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.instrs(xs, acc)), U32.to_nat(M))) -> {I.fits.instrs(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+n}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(n), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.sleb(n), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(n), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.local_get{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(i), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.local_set{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(i), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.local_tee{+i}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(i), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(i), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.op{o}:
          fits.instrs.of_le(rest, acc, M, N.weaken(List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), U32.to_nat(M), h))
        case Wa.Wasm.Instr.eqz{}:
          fits.instrs.of_le(rest, acc, M, N.weaken(List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), U32.to_nat(M), h))
        case Wa.Wasm.Instr.load{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M),
            le.tail(I, R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.load8_u{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M),
            le.tail(I, R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.store{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M),
            le.tail(I, R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.store8{+o}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +I = {Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)} : List<&2, Word(8n)>}
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M),
            le.tail(I, R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.memory_size{}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          fits.instrs.of_le(rest, acc, M, N.weaken(List.length(&2, Word(8n), R), U32.to_nat(M), N.weaken(1n+List.length(&2, Word(8n), R), U32.to_nat(M), h)))
        case Wa.Wasm.Instr.memory_grow{}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          fits.instrs.of_le(rest, acc, M, N.weaken(List.length(&2, Word(8n), R), U32.to_nat(M), N.weaken(1n+List.length(&2, Word(8n), R), U32.to_nat(M), h)))
        case Wa.Wasm.Instr.block{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          +B = Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})
          +hB = N.le_trans(List.length(&2, Word(8n), B), List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), U32.to_nat(M),
            le.tail(T, B), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), U32.to_nat(M), h))
          +hR = N.le_trans(List.length(&2, Word(8n), R), 1n+List.length(&2, Word(8n), R), U32.to_nat(M),
            N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), R), N.le_refl(List.length(&2, Word(8n), R))),
            N.le_trans(1n+List.length(&2, Word(8n), R), List.length(&2, Word(8n), B), U32.to_nat(M), instrs.tail.le(body, Con{Sd.Byte.from_u32(11), R}), hB))
          and.both(I.fits.instrs(body), I.fits.instrs(rest),
            fits.instrs.of_le(body, Con{Sd.Byte.from_u32(11), R}, M, hB), fits.instrs.of_le(rest, acc, M, hR))
        case Wa.Wasm.Instr.loop{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          +B = Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})
          +hB = N.le_trans(List.length(&2, Word(8n), B), List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), U32.to_nat(M),
            le.tail(T, B), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), T, B)), U32.to_nat(M), h))
          +hR = N.le_trans(List.length(&2, Word(8n), R), 1n+List.length(&2, Word(8n), R), U32.to_nat(M),
            N.le_succ(List.length(&2, Word(8n), R), List.length(&2, Word(8n), R), N.le_refl(List.length(&2, Word(8n), R))),
            N.le_trans(1n+List.length(&2, Word(8n), R), List.length(&2, Word(8n), B), U32.to_nat(M), instrs.tail.le(body, Con{Sd.Byte.from_u32(11), R}), hB))
          and.both(I.fits.instrs(body), I.fits.instrs(rest),
            fits.instrs.of_le(body, Con{Sd.Byte.from_u32(11), R}, M, hB), fits.instrs.of_le(rest, acc, M, hR))
        case Wa.Wasm.Instr.br{+l}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(l), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.br_if{+l}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(l), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(l), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)
        case Wa.Wasm.Instr.br_table{+ls, +d}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(U32, ls))
          +us = Cr.Wasm.encode.ulebs(ls, Cr.Wasm.encode.uleb(d))
          +I = List.append(&2, Word(8n), u, us)
          +hIR = N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), h)
          +hR = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), le.tail(I, R), hIR)
          +hUs = N.le_trans(List.length(&2, Word(8n), us), List.length(&2, Word(8n), List.append(&2, Word(8n), I, R)), U32.to_nat(M), le.mid(u, us, R), hIR)
          +hLs = N.le_trans(List.length(&2, U32, ls), List.length(&2, Word(8n), us), U32.to_nat(M), ulebs.ge(ls, Cr.Wasm.encode.uleb(d)), hUs)
          and.both(I.fits.u32s(ls), I.fits.instrs(rest), fits.u32s.of_le(ls, M, hLs), fits.instrs.of_le(rest, acc, M, hR))
        case Wa.Wasm.Instr.call{+idx}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +hr = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(idx), R)), U32.to_nat(M),
            le.tail(Cr.Wasm.encode.uleb(idx), R), N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), Cr.Wasm.encode.uleb(idx), R)), U32.to_nat(M), h))
          fits.instrs.of_le(rest, acc, M, hr)

# generic types and codes bounds from encoded lengths
def types.ge(ts: List<&2, Wa.Wasm.Type>) -> N.Le(List.length(&2, Wa.Wasm.Type, ts), List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts))):
  match ts:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Type{+p, +q}, +rest}:
      +T = List.append(&2, Word(8n), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(p)), Cr.Wasm.encode.sized(Cr.Wasm.encode.i32s(q)))
      +R = Cr.Wasm.encode.functypes(rest)
      N.le_trans(List.length(&2, Wa.Wasm.Type, rest), List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), T, R)),
        types.ge(rest), le.tail(T, R))

def fits.types.of_le(ts: List<&2, Wa.Wasm.Type>, +M: U32,
  +h: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), U32.to_nat(M))) -> {fits.types(ts) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Type{+p, +q}, +rest}:
      +P = Cr.Wasm.encode.i32s(p)
      +Q = Cr.Wasm.encode.i32s(q)
      +sP = Cr.Wasm.encode.sized(P)
      +sQ = Cr.Wasm.encode.sized(Q)
      +PQ = List.append(&2, Word(8n), sP, sQ)
      +R = Cr.Wasm.encode.functypes(rest)
      +hPQR = N.weaken(List.length(&2, Word(8n), List.append(&2, Word(8n), PQ, R)), U32.to_nat(M), h)
      +hPQ = N.le_trans(List.length(&2, Word(8n), PQ), List.length(&2, Word(8n), List.append(&2, Word(8n), PQ, R)), U32.to_nat(M), le.head(PQ, R), hPQR)
      +hP = N.le_trans(List.length(&2, Word(8n), P), List.length(&2, Word(8n), PQ), U32.to_nat(M), le.mid(Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), P)), P, sQ), hPQ)
      +hQ = N.le_trans(List.length(&2, Word(8n), Q), List.length(&2, Word(8n), sQ), U32.to_nat(M), le.tail(Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), Q)), Q),
        N.le_trans(List.length(&2, Word(8n), sQ), List.length(&2, Word(8n), PQ), U32.to_nat(M), le.tail(sP, sQ), hPQ))
      +hR = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), PQ, R)), U32.to_nat(M), le.tail(PQ, R), hPQR)
      and.both(fits.type(Wa.Wasm.Type{p, q}), fits.types(rest),
        and.both(fits.bytes(P), fits.bytes(Q), fits.of_le(P, M, hP), fits.of_le(Q, M, hQ)),
        fits.types.of_le(rest, M, hR))

def codes.ge(fs: List<&2, Wa.Wasm.Func>) -> N.Le(List.length(&2, Wa.Wasm.Func, fs), List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs))):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Wa.Wasm.Func{_, +n, +b}, +rest}:
      +X = List.append(&2, Word(8n), Cr.Wasm.encode.locals(n), Cr.Wasm.encode.instrs(b, [Sd.Byte.from_u32(11)]))
      +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), X))
      +C = List.append(&2, Word(8n), u, X)
      +R = Cr.Wasm.encode.codes(rest)
      +h1 = N.le_trans(1n, List.length(&2, Word(8n), u), List.length(&2, Word(8n), C), uleb.ge1(Cr.Wasm.encode.len(Word(8n), X)), le.head(u, X))
      N.le_rw_r(1n+List.length(&2, Wa.Wasm.Func, rest), Nat.add(List.length(&2, Word(8n), C), List.length(&2, Word(8n), R)),
        List.length(&2, Word(8n), List.append(&2, Word(8n), C, R)),
        Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), C, R)), Nat.add(List.length(&2, Word(8n), C), List.length(&2, Word(8n), R)), len.app(Word(8n), C, R)),
        N.add_mono(1n, List.length(&2, Word(8n), C), List.length(&2, Wa.Wasm.Func, rest), List.length(&2, Word(8n), R), h1, codes.ge(rest)))

def has.codes(fs: List<&2, Wa.Wasm.Func>, +h: {fits.list(Wa.Wasm.Func, fs) == True{} : Bool}) ->
  {Wa.Wasm.has(Cr.Wasm.encode.codes(fs), Cr.Wasm.encode.len(Wa.Wasm.Func, fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Func{+x, +n, +b}, +rest}:
      +X = List.append(&2, Word(8n), Cr.Wasm.encode.locals(n), Cr.Wasm.encode.instrs(b, [Sd.Byte.from_u32(11)]))
      +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), X))
      +R = Cr.Wasm.encode.codes(rest)
      +z = U32.is_zero(U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Func, rest)))
      %Equal.sym(U32, Cr.Wasm.encode.len(Wa.Wasm.Func, Con{Wa.Wasm.Func{x, n, b}, rest}), U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Func, rest)),
        L.len.cons(Wa.Wasm.Func, Wa.Wasm.Func{x, n, b}, rest)) :
        {Wa.Wasm.has(List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), R), _) == True{} : Bool}
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), R), List.append(&2, Word(8n), u, List.append(&2, Word(8n), X, R)),
        app.assoc(Word(8n), u, X, R)) :
        {Wa.Wasm.has(_, U32.inc(Cr.Wasm.encode.len(Wa.Wasm.Func, rest))) == True{} : Bool}
      I.has.uleb(Cr.Wasm.encode.len(Word(8n), X), List.append(&2, Word(8n), X, R), Cr.Wasm.encode.len(Wa.Wasm.Func, rest),
        I.not.t(z, I.and.l(Bool.not(z), fits.list(Wa.Wasm.Func, rest), h)),
        I.has.append(X, R, Cr.Wasm.encode.len(Wa.Wasm.Func, rest), has.codes(rest, I.and.r(Bool.not(z), fits.list(Wa.Wasm.Func, rest), h))))

# every function in fs has at most W locals
def all.locals(fs: List<&2, Wa.Wasm.Func>, +W: U32) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Wa.Wasm.Func{_, n, _}, rest}:
      Sigma<&2, &2, N.Le(n, U32.to_nat(W)), _ => all.locals(rest, W)>

def items.codes(fs: List<&2, Wa.Wasm.Func>, +M: U32, +W: U32, +eW: {W == 50000 : U32},
  hl: all.locals(fs, W), +hs: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs)), U32.to_nat(M))) ->
  {Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, List.length(&2, Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs)) ==
    Some{Wa.Wasm.Decoded{func.codes(fs), []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Code>>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Func{_, +n, +b}, +rest}:
      match hl:
        case (+hn, hl_rest):
          +lo = Cr.Wasm.encode.locals(n)
          +bs = Cr.Wasm.encode.instrs(b, [Sd.Byte.from_u32(11)])
          +X = List.append(&2, Word(8n), lo, bs)
          +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), X))
          +R = Cr.Wasm.encode.codes(rest)
          +hX = N.le_trans(List.length(&2, Word(8n), X), List.length(&2, Word(8n), List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), R)), U32.to_nat(M), le.mid(u, X, R), hs)
          +hbs = N.le_trans(List.length(&2, Word(8n), bs), List.length(&2, Word(8n), X), U32.to_nat(M), le.tail(lo, bs), hX)
          +hR = N.le_trans(List.length(&2, Word(8n), R), List.length(&2, Word(8n), List.append(&2, Word(8n), List.append(&2, Word(8n), u, X), R)), U32.to_nat(M), le.tail(List.append(&2, Word(8n), u, X), R), hs)
          +eN = tofrom(n, W, hn)
          +hNW = le_true(U32.cmp(U32.from_nat(n), W), U32.to_nat(U32.from_nat(n)), U32.to_nat(W), N.U32.rel(U32.from_nat(n), W),
            N.le_rw_l(n, U32.to_nat(U32.from_nat(n)), U32.to_nat(W), Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, eN), hn))
          +hN = {(%eW : {U32.is_le(U32.from_nat(n), _) == True{} : Bool}; hNW) : {U32.is_le(U32.from_nat(n), 50000) == True{} : Bool}}
          +df = func.dec(n, bs, b, hN, eN, I.instrs.round(b, fits.instrs.of_le(b, [Sd.Byte.from_u32(11)], M, hbs)))
          +dc = code.round(X, R, Wa.Wasm.Code{n, b}, fits.of_le(X, M, hX), df)
          %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<Wa.Wasm.Code>>, Wa.Wasm.decode.code(List.append(&2, Word(8n), Cr.Wasm.encode.sized(X), R)),
            Some{Wa.Wasm.Decoded{Wa.Wasm.Code{n, b}, R}}, dc) :
            {Wa.Wasm.decode.bind(Wa.Wasm.Code, List<&2, Wa.Wasm.Code>, _, c => r => Wa.Wasm.decode.cons(Wa.Wasm.Code, c,
              Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, List.length(&2, Wa.Wasm.Func, rest), r))) ==
              Some{Wa.Wasm.Decoded{Con{Wa.Wasm.Code{n, b}, func.codes(rest)}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Code>>>}
          %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Code>>>,
            Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, List.length(&2, Wa.Wasm.Func, rest), R),
            Some{Wa.Wasm.Decoded{func.codes(rest), []}}, items.codes(rest, M, W, eW, hl_rest, hR)) :
            {Wa.Wasm.decode.cons(Wa.Wasm.Code, Wa.Wasm.Code{n, b}, _) == Some{Wa.Wasm.Decoded{Con{Wa.Wasm.Code{n, b}, func.codes(rest)}, []}} : Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Code>>>}
          {==}

def part.codes(+fs: List<&2, Wa.Wasm.Func>, +M: U32, +W: U32, +eW: {W == 50000 : U32},
  hl: all.locals(fs, W), +hs: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs)), U32.to_nat(M))) ->
  {Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))}) ==
    Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}:
  +n = Cr.Wasm.encode.len(Wa.Wasm.Func, fs)
  +B = Cr.Wasm.encode.codes(fs)
  +hfl = fits.list.of_le(Wa.Wasm.Func, fs, M, N.le_trans(List.length(&2, Wa.Wasm.Func, fs), List.length(&2, Word(8n), B), U32.to_nat(M), codes.ge(fs), hs))
  %I.uleb.back(n, B) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Code>,
      Wa.Wasm.decode.bind(U32, Nat, _, +m => +r => Wa.Wasm.decode.count.if(Wa.Wasm.has(r, m), m, r)),
      k => r => Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, k, r))) == Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(Bool, Wa.Wasm.has(B, n), True{}, has.codes(fs, hfl)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.bind(Nat, List<&2, Wa.Wasm.Code>,
      Wa.Wasm.decode.count.if(_, n, B), k => r => Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, k, r))) == Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %list.nat(Wa.Wasm.Func, fs, hfl) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, _, B)) == Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Wa.Wasm.Decoded<List<&2, Wa.Wasm.Code>>>,
    Wa.Wasm.decode.items(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, List.length(&2, Wa.Wasm.Func, fs), B),
    Some{Wa.Wasm.Decoded{func.codes(fs), []}}, items.codes(fs, M, W, eW, hl, hs)) :
    {Wa.Wasm.decode.done(List<&2, Wa.Wasm.Code>, _) == Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  {==}

# The module
# ----------

def body(f: Wa.Wasm.Func) -> List<&2, Wa.Wasm.Instr>:
  match f:
    case Wa.Wasm.Func{_, _, b}:
      b

def fits.c7() -> {fits.bytes(Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, [Wa.Wasm.Export.memory{Wa.Wasm.name.memory()}, Wa.Wasm.Export.func{Wa.Wasm.name.alloc(), 0}, Wa.Wasm.Export.func{Wa.Wasm.name.run(), 1}]), Cr.Wasm.encode.exports([Wa.Wasm.Export.memory{Wa.Wasm.name.memory()}, Wa.Wasm.Export.func{Wa.Wasm.name.alloc(), 0}, Wa.Wasm.Export.func{Wa.Wasm.name.run(), 1}]))) == True{} : Bool}:
  {==}

# Sizes
# -----

def ulen.if(c: Bool, +b: U32, +f: Nat, +r: U32, ih: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.uleb.go(f, r)), f)) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.leb.if(c, b, u => Cr.Wasm.encode.uleb.go(f, r))), 1n+f):
  match c:
    case True{}:
      N.le_zero(f)
    case False{}:
      ih

# the unsigned LEB128 bytes of k rounds are at most k
def ulen(+k: Nat, +v: U32) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.uleb.go(k, v)), k):
  match k:
    case 0n:
      Unit{}
    case 1n+f:
      +r = U32.shrn(v, 7n)
      ulen.if(U32.is_zero(r), U32.and(v, 127), f, r, ulen(f, r))

# a < b as a <= b
def lt_le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      L.ft(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      L.ft(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      lt_le(p, q, h)

# a <= b gives 2^k a <= 2^k b
def D_mono(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+q:
      N.double_mono(N.D(q, a), N.D(q, b), D_mono(q, a, b, h))

# 1 <= y gives 1 + y <= 2y
def lt_double(+y: Nat, h: N.Le(1n, y)) -> N.Le(1n+y, Nat.double(y)):
  match y:
    case 0n:
      Empty.absurd(N.Le(1n, 0n), h)
    case 1n+p:
      G.le_double(p)

def rev.len(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +rest}:
      Equal.trans(Nat, List.length(&2, A, List.reverse.go(&2, A, rest, Con{x, acc})),
        Nat.add(List.length(&2, A, rest), 1n+List.length(&2, A, acc)),
        1n+Nat.add(List.length(&2, A, rest), List.length(&2, A, acc)),
        rev.len(A, rest, Con{x, acc}),
        I.add.succ(List.length(&2, A, rest), List.length(&2, A, acc)))

def add.comm16(+a: Nat, +b: Nat) -> {Nat.add(a, 16n+b) == 16n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 16n+b), 16n+Nat.add(p, b), add.comm16(p, b))

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add.zero(p))

def bytes.go.le(cs: List<&2, Cr.Cir.Cell>, +acc: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, Word(8n), Cr.Cir.bytes.go(cs, acc)), Nat.add(N.D(5n, List.length(&2, Cr.Cir.Cell, cs)), List.length(&2, Word(8n), acc))):
  match cs:
    case Nil{}:
      N.le_refl(List.length(&2, Word(8n), acc))
    case Con{Cr.Cir.Cell{a, b, c, d}, +rest}:
      +acc2 = Cr.Cir.word.bytes(a, Cr.Cir.word.bytes(b, Cr.Cir.word.bytes(c, Cr.Cir.word.bytes(d, acc))))
      +r = N.D(5n, List.length(&2, Cr.Cir.Cell, rest))
      +la = List.length(&2, Word(8n), acc)
      +h1 = bytes.go.le(rest, acc2)
      +h2 = N.le_rw_r(List.length(&2, Word(8n), Cr.Cir.bytes.go(rest, acc2)), Nat.add(r, 16n+la), 16n+Nat.add(r, la), add.comm16(r, la), h1)
      N.le_trans(List.length(&2, Word(8n), Cr.Cir.bytes.go(rest, acc2)), 16n+Nat.add(r, la), 32n+Nat.add(r, la), h2,
        N.add_mono(16n, 32n, Nat.add(r, la), Nat.add(r, la), Unit{}, N.le_refl(Nat.add(r, la))))

# the bytes of the cells: at most 32 for each (16 each, <= 32)
def bytes.le(+cs: List<&2, Cr.Cir.Cell>) -> N.Le(List.length(&2, Word(8n), Cr.Cir.bytes(cs)), N.D(5n, List.length(&2, Cr.Cir.Cell, cs))):
  +rev = List.reverse.go(&2, Cr.Cir.Cell, cs, Nil{})
  +er = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, rev), Nat.add(List.length(&2, Cr.Cir.Cell, cs), 0n), List.length(&2, Cr.Cir.Cell, cs),
    rev.len(Cr.Cir.Cell, cs, Nil{}), add.zero(List.length(&2, Cr.Cir.Cell, cs)))
  +h1 = bytes.go.le(rev, Nil{})
  +h2 = N.le_rw_r(List.length(&2, Word(8n), Cr.Cir.bytes(cs)), Nat.add(N.D(5n, List.length(&2, Cr.Cir.Cell, rev)), 0n),
    N.D(5n, List.length(&2, Cr.Cir.Cell, rev)), add.zero(N.D(5n, List.length(&2, Cr.Cir.Cell, rev))), h1)
  N.le_rw_r(List.length(&2, Word(8n), Cr.Cir.bytes(cs)), N.D(5n, List.length(&2, Cr.Cir.Cell, rev)), N.D(5n, List.length(&2, Cr.Cir.Cell, cs)),
    Equal.cong(Nat, Nat, k => N.D(5n, k), List.length(&2, Cr.Cir.Cell, rev), List.length(&2, Cr.Cir.Cell, cs), er), h2)

# the memory section's content: at most 7 bytes
def fits.c5(+k: U32) -> {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(Cr.Cir.pages(Cr.Cir.input.at(k)))}}) == True{} : Bool}:
  +P = Cr.Cir.pages(Cr.Cir.input.at(k))
  +x = List.length(&2, Word(8n), Cr.Wasm.encode.uleb(P))
  fits.of_le(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(Cr.Cir.pages(Cr.Cir.input.at(k)))}}, 255, N.le_trans(2n+x, 7n, U32.to_nat(255), ulen(5n, P), Unit{}))

# 4294967295 is the word of 32 set bits
def lit_MAX() -> {4294967295 == U32{N.ones(32n, 32n)} : U32}:
  {==}

# 1 + 4294967295 = 2^32
def val_MAX() -> {1n+U32.to_nat(4294967295) == N.D(32n, 1n) : Nat}:
  %Equal.sym(U32, 4294967295, U32{N.ones(32n, 32n)}, lit_MAX()) : {1n+U32.to_nat(_) == N.D(32n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.ones(32n, 32n)}), Word.to_nat(32n, N.ones(32n, 32n)), N.u32_to_nat(N.ones(32n, 32n))) : {1n+_ == N.D(32n, 1n) : Nat}
  N.ones_val(32n, 32n, Unit{})

def step32(+a: Nat, +b: Nat, h: N.Le(a, 5n+b)) -> N.Le(5n+a, 32n+b):
  N.le_trans(a, 5n+b, 27n+b, h, N.le_add_l(22n, b))

# y <= M, when 1 + M = 2y and 1 <= y
def le.half(+y: Nat, +m: Nat, vm: {1n+m == Nat.double(y) : Nat}, hy: N.Le(1n, y)) -> N.Le(y, m):
  N.le_rw_r(1n+y, Nat.double(y), 1n+m, Equal.sym(Nat, 1n+m, Nat.double(y), vm), lt_double(y, hy))

# 2^q <= M, when 1 + M = 2^(1 + q)
def le.pow(+q: Nat, +m: Nat, vm: {1n+m == N.D(1n+q, 1n) : Nat}) -> N.Le(N.D(q, 1n), m):
  le.half(N.D(q, 1n), m, vm, G.D_ge(q, 1n))

# the data section's content, of fewer than h26 cells (to_nat(K) = h26), has
# at most y31 = 2^5 h26 <= M bytes
def le.c11(+cells: List<&2, Cr.Cir.Cell>, +K: U32, +M: U32, +h26: Nat, +y31: Nat,
  vK: {U32.to_nat(K) == h26 : Nat}, e31: {N.D(5n, h26) == y31 : Nat}, l31: N.Le(y31, U32.to_nat(M)),
  hL: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K))) -> N.Le(List.length(&2, Word(8n), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(Cr.Cir.bytes(cells))})}}}), U32.to_nat(M)):
  +B = Cr.Cir.bytes(cells)
  +l = List.length(&2, Cr.Cir.Cell, cells)
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), B))
  +x = List.length(&2, Word(8n), u)
  +y = List.length(&2, Word(8n), B)
  +d5 = N.D(5n, l)
  +a = List.length(&2, Word(8n), List.append(&2, Word(8n), u, B))
  +s3 = N.add_mono(x, 5n, y, d5, ulen(5n, Cr.Wasm.encode.len(Word(8n), B)), bytes.le(cells))
  +s4 = N.le_rw_l(Nat.add(x, y), a, Nat.add(5n, d5), Equal.sym(Nat, a, Nat.add(x, y), len.app(Word(8n), u, B)), s3)
  +s45 = {step32(a, d5, s4) : N.Le(5n+a, N.D(5n, 1n+l))}
  +s5 = D_mono(5n, 1n+l, h26, N.le_rw_r(1n+l, U32.to_nat(K), h26, vK, hL))
  +s6 = N.le_rw_r(5n+a, N.D(5n, h26), y31, e31, N.le_trans(5n+a, N.D(5n, 1n+l), N.D(5n, h26), s45, s5))
  N.le_trans(5n+a, y31, U32.to_nat(M), s6, l31)

def fits.B(+cells: List<&2, Cr.Cir.Cell>, +M: U32, +h: N.Le(List.length(&2, Word(8n), Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(Cr.Cir.bytes(cells))})}}}), U32.to_nat(M))) ->
  {fits.bytes(Cr.Cir.bytes(cells)) == True{} : Bool}:
  +B = Cr.Cir.bytes(cells)
  +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), B))
  +a = List.length(&2, Word(8n), List.append(&2, Word(8n), u, B))
  fits.of_le(B, M, N.le_trans(List.length(&2, Word(8n), B), a, U32.to_nat(M), le.tail(u, B),
    N.le_trans(a, 5n+a, U32.to_nat(M), N.le_add_l(5n, a), h)))

# generic round trip for any Cir.module.with(prog, regs, funcs, cells)
def mod.with.ts(+funcs: List<&2, Cr.Cir.Func>) -> List<&2, Wa.Wasm.Type>:
  List.append(&2, Wa.Wasm.Type,
    [Wa.Wasm.Type{1n, 1n}, Wa.Wasm.Type{2n, 1n}, Wa.Wasm.Type{0n, 1n}, Wa.Wasm.Type{4n, 1n}, Wa.Wasm.Type{1n, 0n}],
    List.append(&2, Wa.Wasm.Type, Cr.Cir.func.types(funcs), Cr.Cir.func.block_types(funcs)))

def mod.with.fs(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32) -> List<&2, Wa.Wasm.Func>:
  +nf = Cr.Wasm.encode.len(Cr.Cir.Func, funcs)
  Con{Cr.Cir.alloc(k), Con{Cr.Cir.run(prog, regs, k), Con{Cr.Cir.fn.alloc(), Con{Cr.Cir.fn.make(), Con{Cr.Cir.fn.release(),
    Cr.Cir.func.all(funcs, 5, U32.add(5, nf))}}}}}

def mod.exports() -> List<&2, Wa.Wasm.Export>:
  [Wa.Wasm.Export.memory{Wa.Wasm.name.memory()}, Wa.Wasm.Export.func{Wa.Wasm.name.alloc(), 0}, Wa.Wasm.Export.func{Wa.Wasm.name.run(), 1}]

def round.with.of(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +P: U32, +B: List<&2, Word(8n)>, +M: U32, +W: U32, +eW: {W == 50000 : U32},
  +ht: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))), U32.to_nat(M)),
  +h3: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))), U32.to_nat(M)),
  +h5: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}) == True{} : Bool},
  +h10: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))), U32.to_nat(M)),
  +h11: {fits.bytes(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})}}}) == True{} : Bool},
  +hB: {fits.bytes(B) == True{} : Bool},
  hl: all.locals(fs, W)
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, mod.exports(), Some{Wa.Wasm.Segment{16, B}}})) ==
    Some{Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, mod.exports(), Some{Wa.Wasm.Segment{16, B}}}} : Maybe<&2, Wa.Wasm.Module>}:
  +es = mod.exports()
  +c1 = Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, ts), Cr.Wasm.encode.functypes(ts))
  +c3 = Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.indices(fs))
  +c10 = Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, fs), Cr.Wasm.encode.codes(fs))
  +hFT = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), List.length(&2, Word(8n), c1), U32.to_nat(M),
    le.tail(Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Wa.Wasm.Type, ts)), Cr.Wasm.encode.functypes(ts)), ht)
  +hTS = fits.list.of_le(Wa.Wasm.Type, ts, M, N.le_trans(List.length(&2, Wa.Wasm.Type, ts), List.length(&2, Word(8n), Cr.Wasm.encode.functypes(ts)), U32.to_nat(M), types.ge(ts), hFT))
  +hCS = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs)), List.length(&2, Word(8n), c10), U32.to_nat(M),
    le.tail(Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Wa.Wasm.Func, fs)), Cr.Wasm.encode.codes(fs)), h10)
  +hFS = fits.list.of_le(Wa.Wasm.Func, fs, M, N.le_trans(List.length(&2, Wa.Wasm.Func, fs), List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs)), U32.to_nat(M), codes.ge(fs), hCS))
  +p1 = part.types(ts, hTS, fits.types.of_le(ts, M, hFT))
  +p3 = part.indices(fs, hFS)
  +p5 = part.mem(P)
  +p10 = part.codes(fs, M, W, eW, hl, hCS)
  +p11 = part.data(B, hB)
  +q1 = Wa.Wasm.decode.part(~Wa.Wasm.Type, ~Wa.Wasm.decode.functype, Some{c1})
  +q3 = Wa.Wasm.decode.part(~U32, ~Wa.Wasm.decode.u32, Some{c3})
  +q5 = Wa.Wasm.decode.one(Wa.Wasm.Limits, Wa.Wasm.decode.part(~Wa.Wasm.Limits, ~Wa.Wasm.decode.limits, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(P)}}}))
  +q7 = Wa.Wasm.decode.part(~Wa.Wasm.Export, ~Wa.Wasm.decode.export, Some{Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Export, es), Cr.Wasm.encode.exports(es))})
  +q10 = Wa.Wasm.decode.part(~Wa.Wasm.Code, ~Wa.Wasm.decode.code, Some{c10})
  +q11 = Wa.Wasm.decode.one(Wa.Wasm.Segment, Wa.Wasm.decode.part(~Wa.Wasm.Segment, ~Wa.Wasm.decode.data, Some{Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})}}}}))
  +MM = {Wa.Wasm.Module{ts, fs, Some{Wa.Wasm.Limits{P}}, es, Some{Wa.Wasm.Segment{16, B}}} : Wa.Wasm.Module}
  +m = mod.enc(ts, fs, P, es, 16, B, fits.of_le(c1, M, ht), fits.of_le(c3, M, h3), h5, fits.c7(), fits.of_le(c10, M, h10), h11)
  +L1 = {Some{ts} : Maybe<&2, List<&2, Wa.Wasm.Type>>}
  +L3 = {Some{func.tids(fs)} : Maybe<&2, List<&2, U32>>}
  +L5 = {Some{Some{Wa.Wasm.Limits{P}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>}
  +L10 = {Some{func.codes(fs)} : Maybe<&2, List<&2, Wa.Wasm.Code>>}
  +L11 = {Some{Some{Wa.Wasm.Segment{16, B}}} : Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>}
  +rest = {(
    %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Type>>, q1, L1, p1) : {parts(_, q3, q5, q7, q10, q11) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    %Equal.sym(Maybe<&2, List<&2, U32>>, q3, L3, p3) : {parts(L1, _, q5, q7, q10, q11) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    %Equal.sym(Maybe<&2, Maybe<&2, Wa.Wasm.Limits>>, q5, L5, p5) : {parts(L1, L3, _, q7, q10, q11) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Code>>, q10, L10, p10) : {parts(L1, L3, L5, q7, _, q11) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    %Equal.sym(Maybe<&2, Maybe<&2, Wa.Wasm.Segment>>, q11, L11, p11) : {parts(L1, L3, L5, q7, L10, _) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Func>>, Wa.Wasm.funcs.of(func.tids(fs), func.codes(fs)), Some{fs}, funcs.of.round(fs)) :
      {Maybe.bind(&2, List<&2, Wa.Wasm.Func>, Wa.Wasm.Module, _, fs2 => Some{Wa.Wasm.Module{ts, fs2, Some{Wa.Wasm.Limits{P}}, es, Some{Wa.Wasm.Segment{16, B}}}}) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}
    {==}) : {parts(q1, q3, q5, q7, q10, q11) == Some{MM} : Maybe<&2, Wa.Wasm.Module>}}
  Equal.trans(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(Cr.Wasm.encode(MM)), parts(q1, q3, q5, q7, q10, q11), Some{MM}, m, rest)

def round.with.sized(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +K: U32, +M: U32, +W: U32,
  vK: {U32.to_nat(K) == N.D(26n, 1n) : Nat}, vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat}, +eW: {W == 50000 : U32},
  hc: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K)),
  hl: all.locals(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), W),
  +ht: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, mod.with.ts(funcs)), Cr.Wasm.encode.functypes(mod.with.ts(funcs)))), U32.to_nat(M)),
  +h3: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Cr.Wasm.encode.indices(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))), U32.to_nat(M)),
  +h10: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))), U32.to_nat(M))
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = mod.with.ts(funcs)
  +fs = mod.with.fs(prog, regs, funcs, k)
  +P = Cr.Cir.pages(Cr.Cir.input.at(k))
  +B = Cr.Cir.bytes(cells)
  +l31 = le.pow(31n, U32.to_nat(M), vM)
  +h11 = le.c11(cells, K, M, N.D(26n, 1n), N.D(31n, 1n), vK, N.D_add(5n, 26n, 31n, 1n, {==}), l31, hc)
  round.with.of(ts, fs, P, B, M, W, eW, ht, h3, fits.c5(k), h10,
    fits.of_le(Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65), List.append(&2, Word(8n), Cr.Wasm.encode.sleb(16), Con{Sd.Byte.from_u32(11), Cr.Wasm.encode.sized(B)})}}}, M, h11),
    fits.B(cells, M, h11), hl)

def module.with.round(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  hc: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  hl: all.locals(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), 50000),
  ht: {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, mod.with.ts(funcs)), Cr.Wasm.encode.functypes(mod.with.ts(funcs)))), U32.to_nat(4294967295)) == True{} : Bool},
  h3: {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Cr.Wasm.encode.indices(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))), U32.to_nat(4294967295)) == True{} : Bool},
  h10: {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))), U32.to_nat(4294967295)) == True{} : Bool}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>}:
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  round.with.sized(prog, regs, funcs, cells, 67108864, 4294967295, 50000, G.val_M2(), val_MAX(), {==},
    lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864), hc), hl,
    N.toLe(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, mod.with.ts(funcs)), Cr.Wasm.encode.functypes(mod.with.ts(funcs)))), U32.to_nat(4294967295), ht),
    N.toLe(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, k)), Cr.Wasm.encode.indices(mod.with.fs(prog, regs, funcs, k)))), U32.to_nat(4294967295), h3),
    N.toLe(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, funcs, k)), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, funcs, k)))), U32.to_nat(4294967295), h10))

# small bound helper for Cir.module (funcs = []): 256 <= M when 1 + M = 2^32
def le.p256(+M: U32, vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat}) -> N.Le(256n, U32.to_nat(M)):
  N.le_trans(256n, N.D(31n, 1n), U32.to_nat(M),
    N.le_rw_r(N.D(8n, 1n), N.D(8n, N.D(23n, 1n)), N.D(31n, 1n), N.D_add(8n, 23n, 31n, 1n, {==}),
      D_mono(8n, 1n, N.D(23n, 1n), G.D_ge(23n, 1n))),
    le.pow(31n, U32.to_nat(M), vM))

def le.n3.W(+W: U32, +eW: {W == 50000 : U32}) -> N.Le(3n, U32.to_nat(W)):
  %Equal.sym(U32, W, 50000, eW) : N.Le(3n, U32.to_nat(_))
  Unit{}

def le.n2.W(+W: U32, +eW: {W == 50000 : U32}) -> N.Le(2n, U32.to_nat(W)):
  %Equal.sym(U32, W, 50000, eW) : N.Le(2n, U32.to_nat(_))
  Unit{}

def le.n1.W(+W: U32, +eW: {W == 50000 : U32}) -> N.Le(1n, U32.to_nat(W)):
  %Equal.sym(U32, W, 50000, eW) : N.Le(1n, U32.to_nat(_))
  Unit{}

# the round trip for Cir.module (funcs = []), with the limits as variables
def round.sized(+prog: Cr.Cir.Stmt, +regs: Nat, +cells: List<&2, Cr.Cir.Cell>, +K: U32, +M: U32, +W: U32,
  vK: {U32.to_nat(K) == N.D(26n, 1n) : Nat}, +vM: {1n+U32.to_nat(M) == N.D(32n, 1n) : Nat}, +eW: {W == 50000 : U32},
  hc: N.Le(1n+List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(K)),
  +hr: N.Le(6n+regs, U32.to_nat(W)),
  +hs: N.Le(1n+List.length(&2, Word(8n), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))), U32.to_nat(M))
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module(prog, regs, cells))) == Some{Cr.Cir.module(prog, regs, cells)} : Maybe<&2, Wa.Wasm.Module>}:
  +hl : all.locals(mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), W) =
    (le.n3.W(W, eW), (hr, (le.n3.W(W, eW), (le.n2.W(W, eW), (le.n1.W(W, eW), Unit{})))))
  +h256 = le.p256(M, vM)
  +ht = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Type, mod.with.ts([])), Cr.Wasm.encode.functypes(mod.with.ts([])))), 256n, U32.to_nat(M), Unit{}, h256)
  +h3 = N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.vec(Cr.Wasm.encode.len(Wa.Wasm.Func, mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Cr.Wasm.encode.indices(mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells))))), 256n, U32.to_nat(M), Unit{}, h256)
  round.with.sized(prog, regs, [], cells, K, M, W, vK, vM, eW, hc, hl, ht, h3, hs)

# The round trip for Cir.module (funcs = [])
def module.round(+prog: Cr.Cir.Stmt, +regs: Nat, +cells: List<&2, Cr.Cir.Cell>,
  hc: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +hr: {Nat.is_le(6n+regs, U32.to_nat(50000)) == True{} : Bool},
  hs: {Nat.is_lt(List.length(&2, Word(8n), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))), U32.to_nat(4294967295)) == True{} : Bool}
) -> {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module(prog, regs, cells))) == Some{Cr.Cir.module(prog, regs, cells)} : Maybe<&2, Wa.Wasm.Module>}:
  round.sized(prog, regs, cells, 67108864, 4294967295, 50000, G.val_M2(), val_MAX(), {==},
    lt_le(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864), hc),
    N.toLe(6n+regs, U32.to_nat(50000), hr),
    lt_le(List.length(&2, Word(8n), Cr.Wasm.encode.codes(mod.with.fs(prog, regs, [], Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))), U32.to_nat(4294967295), hs))

# Sizes of code
# -------------
#
# The bytes of the code of a function, bounded by ib, about 7 for each
# instruction: they fit a U32 when ib does (simulation_code_size.bend).

def sleb.le0(p: Nat) -> {Nat.is_le(0n, p) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def sleb.len.if(c: Bool, +b: U32, +p: Nat, +r: U32,
  ih: {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.sleb.go(p, r)), p) == True{} : Bool}) ->
  {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.leb.if(c, b, u => Cr.Wasm.encode.sleb.go(p, r))), 1n+p) == True{} : Bool}:
  match c:
    case True{}:
      sleb.le0(p)
    case False{}:
      ih

# the signed LEB128 bytes of k rounds are at most k
def sleb.len(+k: Nat, +v: U32) -> {Nat.is_le(List.length(&2, Word(8n), Cr.Wasm.encode.sleb.go(k, v)), k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +b = U32.and(v, 127)
      +r = L.sleb.next(v)
      +low = U32.is_zero(U32.and(b, 64))
      sleb.len.if((U32.is_zero(r) && low) || (U32.is_eq(r, 4294967295) && Bool.not(low)), b, p, r, sleb.len(p, r))

def len.u(+v: U32) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(v)), 5n):
  ulen(5n, v)

def len.s(+v: U32) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.sleb(v)), 5n):
  N.toLe(List.length(&2, Word(8n), Cr.Wasm.encode.sleb(v)), 5n, sleb.len(5n, v))

# a bound on the bytes of the instructions xs: 7 for each, 11 + 8*|ls| for
# br_table, and for a block or a loop 2 more than its body and its block type
def ib(xs: List<&2, Wa.Wasm.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.block{bt, body}:
          Nat.add(2n+List.length(&2, Word(8n), Cr.Wasm.encode.blocktype(bt)), Nat.add(ib(body), ib(rest)))
        case Wa.Wasm.Instr.loop{bt, body}:
          Nat.add(2n+List.length(&2, Word(8n), Cr.Wasm.encode.blocktype(bt)), Nat.add(ib(body), ib(rest)))
        case Wa.Wasm.Instr.br_table{ls, _}:
          Nat.add(11n+N.D(3n, List.length(&2, U32, ls)), ib(rest))
        case _:
          7n+ib(rest)

def ulebs.len(ls: List<&2, U32>, +acc: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.ulebs(ls, acc)), Nat.add(N.D(3n, List.length(&2, U32, ls)), List.length(&2, Word(8n), acc))):
  match ls:
    case Nil{}:
      N.le_refl(List.length(&2, Word(8n), acc))
    case Con{+l, +rest}:
      +u = Cr.Wasm.encode.uleb(l)
      +R = Cr.Wasm.encode.ulebs(rest, acc)
      +d = N.D(3n, List.length(&2, U32, rest))
      +la = List.length(&2, Word(8n), acc)
      N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), R)), List.length(&2, Word(8n), List.append(&2, Word(8n), u, R)),
        8n+Nat.add(d, la), Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, R)), Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), R)), len.app(Word(8n), u, R)),
        N.add_mono(List.length(&2, Word(8n), u), 8n, List.length(&2, Word(8n), R), Nat.add(d, la),
          N.le_trans(List.length(&2, Word(8n), u), 5n, 8n, len.u(l), Unit{}), ulebs.len(rest, acc)))

def add.comm5(+a: Nat, +b: Nat) -> {Nat.add(a, 5n+b) == 5n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 5n+b), 5n+Nat.add(p, b), add.comm5(p, b))

# an opcode, an immediate of at most 6 bytes, then R
def with.len(+op: U32, +imm: List<&2, Word(8n)>, +R: List<&2, Word(8n)>, +X: Nat, h: N.Le(List.length(&2, Word(8n), imm), 6n),
  ih: N.Le(List.length(&2, Word(8n), R), X)) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.with(op, imm, R)), 7n+X):
  N.le_rw_l(Nat.add(List.length(&2, Word(8n), imm), List.length(&2, Word(8n), R)), List.length(&2, Word(8n), List.append(&2, Word(8n), imm, R)), 6n+X,
    Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), imm, R)), Nat.add(List.length(&2, Word(8n), imm), List.length(&2, Word(8n), R)), len.app(Word(8n), imm, R)),
    N.add_mono(List.length(&2, Word(8n), imm), 6n, List.length(&2, Word(8n), R), X, h, ih))

# a block or a loop of the block type's bytes T and the body b, then R: 2
# more than T and the body's bound
def blk.len(+op: U32, +T: List<&2, Word(8n)>, +body: List<&2, Wa.Wasm.Instr>, +R: List<&2, Word(8n)>, +X: Nat, ih: N.Le(List.length(&2, Word(8n), R), X),
  hb: N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})), Nat.add(ib(body), 1n+List.length(&2, Word(8n), R)))) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.with(op, T, Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R}))), Nat.add(2n+List.length(&2, Word(8n), T), Nat.add(ib(body), X))):
  +Y = Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R})
  +lt = List.length(&2, Word(8n), T)
  +ly = List.length(&2, Word(8n), Y)
  +h1 = N.le_trans(ly, Nat.add(ib(body), 1n+List.length(&2, Word(8n), R)), Nat.add(ib(body), 1n+X), hb,
    N.add_mono(ib(body), ib(body), 1n+List.length(&2, Word(8n), R), 1n+X, N.le_refl(ib(body)), ih))
  +h2 = N.add_mono(lt, lt, ly, Nat.add(ib(body), 1n+X), N.le_refl(lt), h1)
  +e1 = Equal.trans(Nat, Nat.add(lt, Nat.add(ib(body), 1n+X)), Nat.add(lt, 1n+Nat.add(ib(body), X)), 1n+Nat.add(lt, Nat.add(ib(body), X)),
    Equal.cong(Nat, Nat, z => Nat.add(lt, z), Nat.add(ib(body), 1n+X), 1n+Nat.add(ib(body), X), N.add_succ_r(ib(body), X)),
    N.add_succ_r(lt, Nat.add(ib(body), X)))
  +h3 = N.le_rw_r(Nat.add(lt, ly), Nat.add(lt, Nat.add(ib(body), 1n+X)), 1n+Nat.add(lt, Nat.add(ib(body), X)), e1, h2)
  N.le_rw_l(1n+Nat.add(lt, ly), List.length(&2, Word(8n), Cr.Wasm.encode.with(op, T, Y)), 2n+Nat.add(lt, Nat.add(ib(body), X)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(lt, ly), List.length(&2, Word(8n), List.append(&2, Word(8n), T, Y)),
      Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), T, Y)), Nat.add(lt, ly), len.app(Word(8n), T, Y))), h3)

# reassociate the bound of a block
def ib.assoc(+Y: Nat, +t: Nat, +a: Nat, +b: Nat, +c: Nat, h: N.Le(Y, Nat.add(2n+t, Nat.add(a, Nat.add(b, c))))) ->
  N.Le(Y, Nat.add(Nat.add(2n+t, Nat.add(a, b)), c)):
  N.le_rw_r(Y, Nat.add(2n+t, Nat.add(a, Nat.add(b, c))), Nat.add(Nat.add(2n+t, Nat.add(a, b)), c),
    Equal.trans(Nat, Nat.add(2n+t, Nat.add(a, Nat.add(b, c))), Nat.add(2n+t, Nat.add(Nat.add(a, b), c)), Nat.add(Nat.add(2n+t, Nat.add(a, b)), c),
      Equal.cong(Nat, Nat, z => Nat.add(2n+t, z), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), add.assoc(a, b, c)),
      add.assoc(2n+t, Nat.add(a, b), c)), h)

# the bytes of the instructions xs, then acc: at most ib(xs) + |acc|
def ib.len(xs: List<&2, Wa.Wasm.Instr>, +acc: List<&2, Word(8n)>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.instrs(xs, acc)), Nat.add(ib(xs), List.length(&2, Word(8n), acc))):
  match xs:
    case Nil{}:
      N.le_refl(List.length(&2, Word(8n), acc))
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+n}:
          with.len(65, Cr.Wasm.encode.sleb(n), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.sleb(n)), 5n, 6n, len.s(n), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.local_get{+i}:
          with.len(32, Cr.Wasm.encode.uleb(i), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(i)), 5n, 6n, len.u(i), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.local_set{+i}:
          with.len(33, Cr.Wasm.encode.uleb(i), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(i)), 5n, 6n, len.u(i), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.local_tee{+i}:
          with.len(34, Cr.Wasm.encode.uleb(i), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(i)), 5n, 6n, len.u(i), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.op{o}:
          +X = Nat.add(ib(rest), List.length(&2, Word(8n), acc))
          N.le_trans(1n+List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), 1n+X, 7n+X, ib.len(rest, acc), N.add_mono(1n, 7n, X, X, Unit{}, N.le_refl(X)))
        case Wa.Wasm.Instr.eqz{}:
          +X = Nat.add(ib(rest), List.length(&2, Word(8n), acc))
          N.le_trans(1n+List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), 1n+X, 7n+X, ib.len(rest, acc), N.add_mono(1n, 7n, X, X, Unit{}, N.le_refl(X)))
        case Wa.Wasm.Instr.load{+o}:
          with.len(40, Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)}, Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            len.u(o), ib.len(rest, acc))
        case Wa.Wasm.Instr.load8_u{+o}:
          with.len(45, Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)}, Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            len.u(o), ib.len(rest, acc))
        case Wa.Wasm.Instr.store{+o}:
          with.len(54, Con{Sd.Byte.from_u32(2), Cr.Wasm.encode.uleb(o)}, Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            len.u(o), ib.len(rest, acc))
        case Wa.Wasm.Instr.store8{+o}:
          with.len(58, Con{Sd.Byte.from_u32(0), Cr.Wasm.encode.uleb(o)}, Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            len.u(o), ib.len(rest, acc))
        case Wa.Wasm.Instr.memory_size{}:
          +X = Nat.add(ib(rest), List.length(&2, Word(8n), acc))
          N.le_trans(2n+List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), 2n+X, 7n+X, ib.len(rest, acc), N.add_mono(2n, 7n, X, X, Unit{}, N.le_refl(X)))
        case Wa.Wasm.Instr.memory_grow{}:
          +X = Nat.add(ib(rest), List.length(&2, Word(8n), acc))
          N.le_trans(2n+List.length(&2, Word(8n), Cr.Wasm.encode.instrs(rest, acc)), 2n+X, 7n+X, ib.len(rest, acc), N.add_mono(2n, 7n, X, X, Unit{}, N.le_refl(X)))
        case Wa.Wasm.Instr.block{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          ib.assoc(List.length(&2, Word(8n), Cr.Wasm.encode.with(2, T, Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R}))), List.length(&2, Word(8n), T), ib(body), ib(rest), List.length(&2, Word(8n), acc),
            blk.len(2, T, body, R, Nat.add(ib(rest), List.length(&2, Word(8n), acc)), ib.len(rest, acc), ib.len(body, Con{Sd.Byte.from_u32(11), R})))
        case Wa.Wasm.Instr.loop{+bt, +body}:
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +T = Cr.Wasm.encode.blocktype(bt)
          ib.assoc(List.length(&2, Word(8n), Cr.Wasm.encode.with(3, T, Cr.Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), R}))), List.length(&2, Word(8n), T), ib(body), ib(rest), List.length(&2, Word(8n), acc),
            blk.len(3, T, body, R, Nat.add(ib(rest), List.length(&2, Word(8n), acc)), ib.len(rest, acc), ib.len(body, Con{Sd.Byte.from_u32(11), R})))
        case Wa.Wasm.Instr.br{+l}:
          with.len(12, Cr.Wasm.encode.uleb(l), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(l)), 5n, 6n, len.u(l), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.br_if{+l}:
          with.len(13, Cr.Wasm.encode.uleb(l), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(l)), 5n, 6n, len.u(l), Unit{}), ib.len(rest, acc))
        case Wa.Wasm.Instr.br_table{+ls, +d}:
          +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(U32, ls))
          +ud = Cr.Wasm.encode.uleb(d)
          +us = Cr.Wasm.encode.ulebs(ls, ud)
          +imm = List.append(&2, Word(8n), u, us)
          +R = Cr.Wasm.encode.instrs(rest, acc)
          +dl = N.D(3n, List.length(&2, U32, ls))
          +X = Nat.add(ib(rest), List.length(&2, Word(8n), acc))
          +hus = N.le_trans(List.length(&2, Word(8n), us), Nat.add(dl, List.length(&2, Word(8n), ud)), 5n+dl,
            ulebs.len(ls, ud), N.le_rw_r(Nat.add(dl, List.length(&2, Word(8n), ud)), Nat.add(dl, 5n), 5n+dl,
              Equal.trans(Nat, Nat.add(dl, 5n), 5n+Nat.add(dl, 0n), 5n+dl, add.comm5(dl, 0n),
                Equal.cong(Nat, Nat, k => 5n+k, Nat.add(dl, 0n), dl, add.zero(dl))),
              N.add_mono(dl, dl, List.length(&2, Word(8n), ud), 5n, N.le_refl(dl), len.u(d))))
          +himm = N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), us)), List.length(&2, Word(8n), imm), 10n+dl,
            Equal.sym(Nat, List.length(&2, Word(8n), imm), Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), us)), len.app(Word(8n), u, us)),
            N.add_mono(List.length(&2, Word(8n), u), 5n, List.length(&2, Word(8n), us), 5n+dl, len.u(Cr.Wasm.encode.len(U32, ls)), hus))
          +h1 = N.le_rw_l(Nat.add(List.length(&2, Word(8n), imm), List.length(&2, Word(8n), R)), List.length(&2, Word(8n), List.append(&2, Word(8n), imm, R)),
            10n+Nat.add(dl, X), Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), imm, R)), Nat.add(List.length(&2, Word(8n), imm), List.length(&2, Word(8n), R)), len.app(Word(8n), imm, R)),
            N.add_mono(List.length(&2, Word(8n), imm), 10n+dl, List.length(&2, Word(8n), R), X, himm, ib.len(rest, acc)))
          N.le_rw_r(List.length(&2, Word(8n), List.append(&2, Word(8n), imm, R)), 10n+Nat.add(dl, X), 10n+Nat.add(Nat.add(dl, ib(rest)), List.length(&2, Word(8n), acc)),
            Equal.cong(Nat, Nat, k => 10n+k, Nat.add(dl, X), Nat.add(Nat.add(dl, ib(rest)), List.length(&2, Word(8n), acc)), add.assoc(dl, ib(rest), List.length(&2, Word(8n), acc))), h1)
        case Wa.Wasm.Instr.call{+idx}:
          with.len(16, Cr.Wasm.encode.uleb(idx), Cr.Wasm.encode.instrs(rest, acc), Nat.add(ib(rest), List.length(&2, Word(8n), acc)),
            N.le_trans(List.length(&2, Word(8n), Cr.Wasm.encode.uleb(idx)), 5n, 6n, len.u(idx), Unit{}), ib.len(rest, acc))

# the locals of a function: at most 7 bytes
def loc.len(+n: Nat) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.locals(n)), 7n):
  match n:
    case 0n:
      Unit{}
    case 1n+q:
      +u = Cr.Wasm.encode.uleb(U32.from_nat(1n+q))
      N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), 1n), List.length(&2, Word(8n), List.append(&2, Word(8n), u, [Sd.Byte.from_u32(127)])), 6n,
        Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, [Sd.Byte.from_u32(127)])), Nat.add(List.length(&2, Word(8n), u), 1n), len.app(Word(8n), u, [Sd.Byte.from_u32(127)])),
        N.add_mono(List.length(&2, Word(8n), u), 5n, 1n, 1n, len.u(U32.from_nat(1n+q)), N.le_refl(1n)))

# a function's code: at most 13 bytes more than the bound of its body
def code.len(f: Wa.Wasm.Func) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.code(f)), 12n+Nat.add(ib(body(f)), 1n)):
  match f:
    case Wa.Wasm.Func{+x, +n, +b}:
      +lo = Cr.Wasm.encode.locals(n)
      +bs = Cr.Wasm.encode.instrs(b, [Sd.Byte.from_u32(11)])
      +c = List.append(&2, Word(8n), lo, bs)
      +u = Cr.Wasm.encode.uleb(Cr.Wasm.encode.len(Word(8n), c))
      +hc = N.le_rw_l(Nat.add(List.length(&2, Word(8n), lo), List.length(&2, Word(8n), bs)), List.length(&2, Word(8n), c), 7n+Nat.add(ib(b), 1n),
        Equal.sym(Nat, List.length(&2, Word(8n), c), Nat.add(List.length(&2, Word(8n), lo), List.length(&2, Word(8n), bs)), len.app(Word(8n), lo, bs)),
        N.add_mono(List.length(&2, Word(8n), lo), 7n, List.length(&2, Word(8n), bs), Nat.add(ib(b), 1n), loc.len(n), ib.len(b, [Sd.Byte.from_u32(11)])))
      N.le_rw_l(Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), c)), List.length(&2, Word(8n), List.append(&2, Word(8n), u, c)), 12n+Nat.add(ib(b), 1n),
        Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, c)), Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), c)), len.app(Word(8n), u, c)),
        N.add_mono(List.length(&2, Word(8n), u), 5n, List.length(&2, Word(8n), c), 7n+Nat.add(ib(b), 1n), len.u(Cr.Wasm.encode.len(Word(8n), c)), hc))

# bound on codes of any list of functions
def codes.bound(fs: List<&2, Wa.Wasm.Func>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(12n+Nat.add(ib(body(f)), 1n), codes.bound(rest))

def codes.list.len(fs: List<&2, Wa.Wasm.Func>) ->
  N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.codes(fs)), codes.bound(fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      +c = Cr.Wasm.encode.code(f)
      +R = Cr.Wasm.encode.codes(rest)
      +bf = {12n+Nat.add(ib(body(f)), 1n) : Nat}
      N.le_rw_l(Nat.add(List.length(&2, Word(8n), c), List.length(&2, Word(8n), R)), List.length(&2, Word(8n), List.append(&2, Word(8n), c, R)),
        Nat.add(bf, codes.bound(rest)),
        Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), c, R)), Nat.add(List.length(&2, Word(8n), c), List.length(&2, Word(8n), R)), len.app(Word(8n), c, R)),
        N.add_mono(List.length(&2, Word(8n), c), bf, List.length(&2, Word(8n), R), codes.bound(rest), code.len(f), codes.list.len(rest)))

# the codes of two functions
def codes.len(+f1: Wa.Wasm.Func, +f2: Wa.Wasm.Func) -> N.Le(List.length(&2, Word(8n), Cr.Wasm.encode.codes([f1, f2])),
  Nat.add(12n+Nat.add(ib(body(f1)), 1n), Nat.add(12n+Nat.add(ib(body(f2)), 1n), 0n))):
  codes.list.len([f1, f2])
