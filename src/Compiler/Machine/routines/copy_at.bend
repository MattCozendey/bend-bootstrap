# copy_at: a read at any number of levels g is the read at the state's levels
# (Hp.V.at), under Room. Kept small: it imports no copy routine.

import Base
import ../../../Book/impl.bend as Bk
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../heap/spec.bend as Hp
import ../heap/view.bend as HpV
import ./nth.bend as RN

# Basic helpers
# -------------

def ca.or_r_of(a: Bool, -b: Bool, +h: {Bool.or(a, b) == True{} : Bool}, +ha: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == True{} : Bool}, ha)
    case False{}:
      h

def ca.word_and_zero_l(n: Nat, x: Word(n)) -> {Word.and(n, K.word.zero(n), x) == K.word.zero(n) : Word(n)}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, r}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, K.word.zero(p), r), K.word.zero(p), ca.word_and_zero_l(p, r))

def ca.u32_and_zero_l(w: U32) -> {U32.and(0, w) == 0 : U32}:
  match w:
    case U32{ww}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, K.word.zero(32n), ww), K.word.zero(32n), ca.word_and_zero_l(32n, ww))

def ca.u32_and_zero_r(w: U32) -> {U32.and(w, 0) == 0 : U32}:
  match w:
    case U32{ww}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, ww, Word.zero(32n)), Word.zero(32n), HpV.view.word.and_zero(32n, ww))

def ca.pair_case(-A: Data, -B: Data, -G: Type, p: A & B, f: @+a: A -> @+b: B -> G) -> G:
  match p:
    case (+a, +b):
      f(a, b)

def ca.dupf(a: Bool, +h: {a == False{} : Bool}) -> {a == False{} : Bool} & {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool} & {True{} == False{} : Bool}, h)
    case False{}:
      ({==}, {==})

# a cell of tag 0 has no counted field
def ca.mask0(+m: Cr.Cir.Cells, +c: U32, +etg: {Hp.Tg(m, c) == 0 : U32}) -> {Hp.V.mask(m, c) == 0 : U32}:
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.mask(m, c) == 0 : U32},
    ht =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, ht) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), 0, etg) : {U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))) == 0 : U32}
      ca.u32_and_zero_l(U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    hf =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hf) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), 0, etg) : {Hs.Tbl.mask(_) == 0 : U32}
      {==})

# The rc structure
# ----------------

# a counted field of a cell of a nonzero tag is read by V.rc one level less
def ca.rc_kid(k: Nat, +f: Nat, +m: Cr.Cir.Cells, +c: U32, +e: Nat,
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hb: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+f, m, c, e) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(0n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == True{} : Bool},
        (%ca.u32_and_zero_r(Hp.V.mask(m, c)) : {U32.is_zero(_) == False{} : Bool}; hb))
    case 1n:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(1n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == True{} : Bool},
        (%ca.u32_and_zero_r(Hp.V.mask(m, c)) : {U32.is_zero(_) == False{} : Bool}; hb))
    case 2n:
      +r2 = Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +r3 = Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +hk = {(%hnz :
        {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), e), r2 && r3) == True{} : Bool}; hrc) :
        {r2 && r3 == True{} : Bool}}
      ca.or_r_of(U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
        K.bool.and_l(r2, r3, hk), hb)
    case 3n:
      +r2 = Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +r3 = Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +hk = {(%hnz :
        {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), e), r2 && r3) == True{} : Bool}; hrc) :
        {r2 && r3 == True{} : Bool}}
      ca.or_r_of(U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
        K.bool.and_r(r2, r3, hk), hb)
    case 4n+p:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(4n+p, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 4n+p))) == True{} : Bool},
        (%ca.u32_and_zero_r(Hp.V.mask(m, c)) : {U32.is_zero(_) == False{} : Bool}; hb))

def ca.app_cong(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  hxy: {U32.is_zero(b) == False{} : Bool} -> {xs == ys : List<&2, U32>},
  +hr: {r1 == r2 : List<&2, U32>}) -> {Hp.V.app(b, xs, r1) == Hp.V.app(b, ys, r2) : List<&2, U32>}:
  %hr : {Hp.V.app(b, xs, r1) == Hp.V.app(b, ys, _) : List<&2, U32>}
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs, r1) == Hp.V.app(b, ys, r1) : List<&2, U32>},
    hz => (%Equal.sym(Bool, U32.is_zero(b), True{}, hz) :
      {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs, r1)) == Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, ys, r1)) : List<&2, U32>}; {==}),
    hnz => (%hxy(hnz) : {Hp.V.app(b, xs, r1) == Hp.V.app(b, _, r1) : List<&2, U32>}; {==}))

# two level counts that both pass V.rc read the same cells
def ca.cells_eq(+a: Nat, +b: Nat, +m: Cr.Cir.Cells, +c: U32, +e1: Nat, +e2: Nat,
  +h1: {Hp.V.rc(a, m, c, e1) == True{} : Bool},
  +h2: {Hp.V.rc(b, m, c, e2) == True{} : Bool}) ->
  {Hp.V.cells(a, m, c) == Hp.V.cells(b, m, c) : List<&2, U32>}:
  match a b:
    case 0n _:
      K.bool.ff({Hp.V.cells(0n, m, c) == Hp.V.cells(b, m, c) : List<&2, U32>}, h1)
    case 1n+a2 0n:
      K.bool.ff({Hp.V.cells(1n+a2, m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, h2)
    case 1n+a2 1n+b2:
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.cells(1n+a2, m, c) == Hp.V.cells(1n+b2, m, c) : List<&2, U32>},
        hz => (
          +emk = ca.mask0(m, c, K.u32.is_zero_t(Hp.Tg(m, c), hz))
          %Equal.sym(U32, Hp.V.mask(m, c), 0, emk) :
            {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(a2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(a2, m, Hp.Fd(3n, m, c)), []))} ==
             Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(b2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(b2, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
          {==}),
        hnz => Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
          Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(a2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(a2, m, Hp.Fd(3n, m, c)), [])),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(b2, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(b2, m, Hp.Fd(3n, m, c)), [])),
          ca.app_cong(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(a2, m, Hp.Fd(2n, m, c)), Hp.V.cells(b2, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(a2, m, Hp.Fd(3n, m, c)), []),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(b2, m, Hp.Fd(3n, m, c)), []),
            hb0 => ca.pair_case({U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool}, {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool},
              {Hp.V.cells(a2, m, Hp.Fd(2n, m, c)) == Hp.V.cells(b2, m, Hp.Fd(2n, m, c)) : List<&2, U32>}, ca.dupf(U32.is_zero(U32.and(Hp.V.mask(m, c), 1)), hb0),
              hb => hb2 => ca.cells_eq(a2, b2, m, Hp.Fd(2n, m, c), Nat.add(e1, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), Nat.add(e2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)),
              ca.rc_kid(2n, a2, m, c, e1, hnz, hb, h1), ca.rc_kid(2n, b2, m, c, e2, hnz, hb2, h2))),
            ca.app_cong(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(a2, m, Hp.Fd(3n, m, c)), Hp.V.cells(b2, m, Hp.Fd(3n, m, c)), [], [],
              hb0 => ca.pair_case({U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool}, {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool},
              {Hp.V.cells(a2, m, Hp.Fd(3n, m, c)) == Hp.V.cells(b2, m, Hp.Fd(3n, m, c)) : List<&2, U32>}, ca.dupf(U32.is_zero(U32.and(Hp.V.mask(m, c), 2)), hb0),
              hb => hb2 => ca.cells_eq(a2, b2, m, Hp.Fd(3n, m, c), Nat.add(e1, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), Nat.add(e2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)),
                ca.rc_kid(3n, a2, m, c, e1, hnz, hb, h1), ca.rc_kid(3n, b2, m, c, e2, hnz, hb2, h2))),
              {==}))))

# Lists
# -----

def ca.or_case(-A: Type, -B: Type, -G: Type, o: Or(A, B), fa: A -> G, fb: B -> G) -> G:
  match o:
    case Inl{a}:
      fa(a)
    case Inr{b}:
      fb(b)

def ca.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def ca.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def ca.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def ca.sub(xs: List<&2, U32>, +S: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+a, rest}:
      K.Mem(S, a) && ca.sub(rest, S)

def ca.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+q:
      q

def ca.mem_nonempty(+S: List<&2, U32>, +c: U32, +hm: {K.Mem(S, c) == True{} : Bool},
  +elen: {List.length(&2, U32, S) == 0n : Nat}) -> Empty:
  match S:
    case Nil{}:
      K.bool.ff(Empty, hm)
    case Con{+a, +r}:
      N.false_ne_true(Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+List.length(&2, U32, r), 0n, elen))

def ca.rem(cs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match cs:
    case Nil{}:
      []
    case Con{+a, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, ca.rem(rest, c)})

def ca.rem_mem_other(cs: List<&2, U32>, +c: U32, +v: U32, +hm: {K.Mem(cs, v) == True{} : Bool},
  +hne: {U32.is_eq(v, c) == False{} : Bool}) -> {K.Mem(ca.rem(cs, c), v) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({K.Mem([], v) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, ca.rem(rest, c)}), v) == True{} : Bool},
        hac => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)}), v) == True{} : Bool}
          +ea = HpV.agree.u32.cmp.eq(a, c, hac)
          ca.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {K.Mem(rest, v) == True{} : Bool}, hm,
            hav => (
              +ev = Equal.trans(U32, v, a, c, Equal.sym(U32, a, v, HpV.agree.u32.cmp.eq(a, v, hav)), ea)
              K.bool.tf2({K.Mem(rest, v) == True{} : Bool}, U32.is_eq(v, c),
                (%Equal.sym(U32, v, c, ev) : {U32.is_eq(_, c) == True{} : Bool}; HpV.agree.u32.eq.refl(c)), hne)),
            hr => hr)),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)}), v) == True{} : Bool}
          ca.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {U32.is_eq(a, v) || K.Mem(ca.rem(rest, c), v) == True{} : Bool}, hm,
            hav => K.bool.or_l(U32.is_eq(a, v), K.Mem(ca.rem(rest, c), v), hav),
            hr => K.bool.or_r(U32.is_eq(a, v), K.Mem(ca.rem(rest, c), v), ca.rem_mem_other(rest, c, v, hr, hne)))))

def ca.rem_mem_sub(cs: List<&2, U32>, +c: U32, +v: U32, +hm: {K.Mem(ca.rem(cs, c), v) == True{} : Bool}) ->
  {K.Mem(cs, v) == True{} : Bool}:
  match cs:
    case Nil{}:
      hm
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool},
        hac => K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v),
          (%hac : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)}), v) == True{} : Bool}; hm)),
        hnac => (
          +h2 = {(%hnac : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)}), v) == True{} : Bool}; hm) :
            {U32.is_eq(a, v) || K.Mem(ca.rem(rest, c), v) == True{} : Bool}}
          ca.or_elim(U32.is_eq(a, v), K.Mem(ca.rem(rest, c), v), {U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, h2,
            hav => K.bool.or_l(U32.is_eq(a, v), K.Mem(rest, v), hav),
            hr => K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v), ca.rem_mem_sub(rest, c, v, hr)))))

def ca.rem_nodup(cs: List<&2, U32>, +c: U32, +hd: {Hp.V.nodup(cs) == True{} : Bool}) -> {Hp.V.nodup(ca.rem(cs, c)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hnm = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hd))
      +hdr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hd)
      K.bool.case(U32.is_eq(a, c), {Hp.V.nodup(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, ca.rem(rest, c)})) == True{} : Bool},
        hac => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) : {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)})) == True{} : Bool}; hdr),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) : {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)})) == True{} : Bool}
          +hna = K.bool.case(K.Mem(ca.rem(rest, c), a), {Bool.not(K.Mem(ca.rem(rest, c), a)) == True{} : Bool},
            ht => K.bool.tf2({Bool.not(K.Mem(ca.rem(rest, c), a)) == True{} : Bool}, K.Mem(rest, a), ca.rem_mem_sub(rest, c, a, ht), hnm),
            hf => K.bool.not_f(K.Mem(ca.rem(rest, c), a), hf))
          K.bool.and_i(Bool.not(K.Mem(ca.rem(rest, c), a)), Hp.V.nodup(ca.rem(rest, c)), hna, ca.rem_nodup(rest, c, hdr))))

def ca.rem_len(cs: List<&2, U32>, +c: U32, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {1n+List.length(&2, U32, ca.rem(cs, c)) == List.length(&2, U32, cs) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, ca.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat},
        hac => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, hac) :
          {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}; {==}),
        hnac => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hnac) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, ca.rem(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          +hmr = {(%hnac : {Bool.or(_, K.Mem(rest, c)) == True{} : Bool}; hm) : {K.Mem(rest, c) == True{} : Bool}}
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, ca.rem(rest, c)), List.length(&2, U32, rest), ca.rem_len(rest, c, hmr))))

def ca.sub_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32, +hs: {ca.sub(xs, ys) == True{} : Bool},
  +hm: {K.Mem(xs, v) == True{} : Bool}) -> {K.Mem(ys, v) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, v) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(ys, a), ca.sub(rest, ys), hs)
      +hr = K.bool.and_r(K.Mem(ys, a), ca.sub(rest, ys), hs)
      ca.or_elim(U32.is_eq(a, v), K.Mem(rest, v), {K.Mem(ys, v) == True{} : Bool}, hm,
        hev => (%HpV.agree.u32.cmp.eq(a, v, hev) : {K.Mem(ys, _) == True{} : Bool}; ha),
        hmr => ca.sub_mem(rest, ys, v, hr, hmr))

def ca.sub_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {ca.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {ca.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(zs, a), ca.sub(rest, zs),
        K.bool.and_l(K.Mem(zs, a), ca.sub(List.append(&2, U32, rest, ys), zs), h),
        ca.sub_app_l(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), ca.sub(List.append(&2, U32, rest, ys), zs), h)))

def ca.sub_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {ca.sub(List.append(&2, U32, xs, ys), zs) == True{} : Bool}) -> {ca.sub(ys, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      ca.sub_app_r(rest, ys, zs, K.bool.and_r(K.Mem(zs, a), ca.sub(List.append(&2, U32, rest, ys), zs), h))

def ca.sub_vapp_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {ca.sub(Hp.V.app(b, xs, ys), zs) == True{} : Bool}) ->
  {ca.sub(xs, zs) == True{} : Bool}:
  ca.sub_app_l(xs, ys, zs, (%hb : {ca.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h))

def ca.sub_vapp_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h: {ca.sub(Hp.V.app(b, xs, ys), zs) == True{} : Bool}) -> {ca.sub(ys, zs) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {ca.sub(ys, zs) == True{} : Bool},
    ht => (%ht : {ca.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h),
    hf => ca.sub_app_r(xs, ys, zs, (%hf : {ca.sub(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), zs) == True{} : Bool}; h)))

def ca.sub_rem(xs: List<&2, U32>, +S: List<&2, U32>, +c: U32,
  +hs: {ca.sub(xs, S) == True{} : Bool},
  +hn: {K.Mem(xs, c) == False{} : Bool}) -> {ca.sub(xs, ca.rem(S, c)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(S, a), ca.sub(rest, S), hs)
      +hr = K.bool.and_r(K.Mem(S, a), ca.sub(rest, S), hs)
      +hne = ca.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hn)
      +hnr = ca.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hn)
      K.bool.and_i(K.Mem(ca.rem(S, c), a), ca.sub(rest, ca.rem(S, c)),
        ca.rem_mem_other(S, c, a, ha, hne), ca.sub_rem(rest, S, c, hr, hnr))

def ca.mem_app_elim(xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), v) == True{} : Bool}) ->
  Or({K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}):
  match xs:
    case Nil{}:
      Inr{h}
    case Con{+a, +rest}:
      ca.or_elim(U32.is_eq(a, v), K.Mem(List.append(&2, U32, rest, ys), v),
        Or({U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}), h,
        ha => Inl{K.bool.or_l(U32.is_eq(a, v), K.Mem(rest, v), ha)},
        hr => ca.or_case({K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool},
          Or({U32.is_eq(a, v) || K.Mem(rest, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
          ca.mem_app_elim(rest, ys, v, hr),
          hrx => Inl{K.bool.or_r(U32.is_eq(a, v), K.Mem(rest, v), hrx)},
          hy => Inr{hy}))

def ca.mem_vapp_elim(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +v: U32,
  +h: {K.Mem(Hp.V.app(b, xs, ys), v) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
    hz => Inr{(%hz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), v) == True{} : Bool}; h)},
    hnz => ca.or_case({K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool},
      Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, v) == True{} : Bool}, {K.Mem(ys, v) == True{} : Bool}),
      ca.mem_app_elim(xs, ys, v, (%hnz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), v) == True{} : Bool}; h)),
      hx => Inl{(hnz, hx)}, hy => Inr{hy}))


# Acyclicity of the rc structure
# ------------------------------

def ca.R_elim(+G: Nat, +m: Cr.Cir.Cells, +w: U32, -P: Type, r: (&gg:Nat -> &ee:Nat -> N.Le(gg, G) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
  f: @+g2: Nat -> @+e2: Nat -> @+hl: N.Le(g2, G) -> @+h: {Hp.V.rc(g2, m, w, e2) == True{} : Bool} -> P) -> P:
  match r:
    case (+g2, r1):
      match r1:
        case (+e2, r2):
          match r2:
            case (+hl, +h):
              f(g2, e2, hl, h)

# a cell met in the cells of v passes V.rc at no more levels than v
def ca.reach(+F: Nat, +G: Nat, +m: Cr.Cir.Cells, +v: U32, +w: U32, +e: Nat,
  +hm: {K.Mem(Hp.V.cells(F, m, v), w) == True{} : Bool},
  +hrc: {Hp.V.rc(G, m, v, e) == True{} : Bool}) -> (&gg:Nat -> &ee:Nat -> N.Le(gg, G) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}):
  match F:
    case 0n:
      K.bool.ff((&gg:Nat -> &ee:Nat -> N.Le(gg, G) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), hm)
    case 1n+F2:
      match G:
        case 0n:
          K.bool.ff((&gg:Nat -> &ee:Nat -> N.Le(gg, 0n) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), hrc)
        case 1n+G2:
          +mk = Hp.V.mask(m, v)
          +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(F2, m, Hp.Fd(3n, m, v)), [])
          +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(F2, m, Hp.Fd(2n, m, v)), s3)
          ca.or_elim(U32.is_eq(v, w), K.Mem(s2, w), (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), hm,
            he => (1n+G2, (e, (N.le_refl(1n+G2), (%HpV.agree.u32.cmp.eq(v, w, he) : {Hp.V.rc(1n+G2, m, _, e) == True{} : Bool}; hrc)))),
            hr => K.bool.case(U32.is_zero(Hp.Tg(m, v)), (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
              hz => K.bool.ff((&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), {(%ca.mask0(m, v, K.u32.is_zero_t(Hp.Tg(m, v), hz)) :
                {K.Mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(F2, m, Hp.Fd(2n, m, v)), Hp.V.app(U32.and(_, 2), Hp.V.cells(F2, m, Hp.Fd(3n, m, v)), [])), w) == True{} : Bool}; hr) :
                {False{} == True{} : Bool}}),
              hnz => ca.or_case(
                {U32.is_zero(U32.and(mk, 1)) == False{} : Bool} & {K.Mem(Hp.V.cells(F2, m, Hp.Fd(2n, m, v)), w) == True{} : Bool},
                {K.Mem(s3, w) == True{} : Bool}, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
                ca.mem_vapp_elim(U32.and(mk, 1), Hp.V.cells(F2, m, Hp.Fd(2n, m, v)), s3, w, hr),
                p => ca.pair_case({U32.is_zero(U32.and(mk, 1)) == False{} : Bool}, {K.Mem(Hp.V.cells(F2, m, Hp.Fd(2n, m, v)), w) == True{} : Bool}, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), p,
                  hb => hm2 => ca.R_elim(G2, m, w, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
                    ca.reach(F2, G2, m, Hp.Fd(2n, m, v), w, Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, v), 2n)), hm2, ca.rc_kid(2n, G2, m, v, e, hnz, hb, hrc)),
                    g3 => e3 => hl => h => (g3, (e3, (N.le_succ(g3, G2, hl), h))))),
                hr3 => ca.or_case(
                  {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} & {K.Mem(Hp.V.cells(F2, m, Hp.Fd(3n, m, v)), w) == True{} : Bool},
                  {K.Mem([], w) == True{} : Bool}, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
                  ca.mem_vapp_elim(U32.and(mk, 2), Hp.V.cells(F2, m, Hp.Fd(3n, m, v)), [], w, hr3),
                  p => ca.pair_case({U32.is_zero(U32.and(mk, 2)) == False{} : Bool}, {K.Mem(Hp.V.cells(F2, m, Hp.Fd(3n, m, v)), w) == True{} : Bool}, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), p,
                  hb => hm2 => ca.R_elim(G2, m, w, (&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}),
                    ca.reach(F2, G2, m, Hp.Fd(3n, m, v), w, Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, v), 3n)), hm2, ca.rc_kid(3n, G2, m, v, e, hnz, hb, hrc)),
                    g3 => e3 => hl => h => (g3, (e3, (N.le_succ(g3, G2, hl), h))))),
                  hr4 => K.bool.ff((&gg:Nat -> &ee:Nat -> N.Le(gg, 1n+G2) & {Hp.V.rc(gg, m, w, ee) == True{} : Bool}), hr4)))))

# a cell that passes V.rc is in no read of its own counted fields
def ca.no_cycle(+bound: Nat, +G: Nat, +F: Nat, +m: Cr.Cir.Cells, +c: U32, +e: Nat, +k: Nat,
  +hle: N.Le(G, bound),
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hb: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hm: {K.Mem(Hp.V.cells(F, m, Hp.Fd(k, m, c)), c) == True{} : Bool},
  +hrc: {Hp.V.rc(G, m, c, e) == True{} : Bool}) -> Empty:
  match bound G:
    case _ 0n:
      K.bool.ff(Empty, hrc)
    case 0n 1n+f:
      hle
    case 1n+b 1n+f:
      ca.R_elim(f, m, c, Empty,
        ca.reach(F, f, m, Hp.Fd(k, m, c), c, Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), k)), hm, ca.rc_kid(k, f, m, c, e, hnz, hb, hrc)),
        g2 => e2 => hl => h => ca.no_cycle(b, g2, F, m, c, e2, k, N.le_trans(g2, f, b, hl, hle), hnz, hb, hm, h))

def ca.not_in_kid(+k: Nat, +f: Nat, +m: Cr.Cir.Cells, +c: U32, +e: Nat,
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hb: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+f, m, c, e) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c), {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
    ht => Empty.absurd({K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), c) == False{} : Bool},
      ca.no_cycle(1n+f, 1n+f, f, m, c, e, k, N.le_refl(1n+f), hnz, hb, ht, hrc)),
    hf => hf)

# Pigeonhole: V.rc needs no more levels than a list without repeats that
# holds every cell of the read
def ca.rc_nodup(+n: Nat, +S: List<&2, U32>, +g: Nat, +m: Cr.Cir.Cells, +c: U32, +e: Nat,
  +elen: {List.length(&2, U32, S) == n : Nat},
  +hnd: {Hp.V.nodup(S) == True{} : Bool},
  +hsub: {ca.sub(Hp.V.cells(g, m, c), S) == True{} : Bool},
  +hrc: {Hp.V.rc(g, m, c, e) == True{} : Bool}) ->
  {Hp.V.rc(n, m, c, e) == True{} : Bool}:
  match n g:
    case _ 0n:
      K.bool.ff({Hp.V.rc(n, m, c, e) == True{} : Bool}, hrc)
    case 0n 1n+f:
      +mk = Hp.V.mask(m, c)
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      Empty.absurd({Hp.V.rc(0n, m, c, e) == True{} : Bool},
        ca.mem_nonempty(S, c, K.bool.and_l(K.Mem(S, c), ca.sub(s2, S), hsub), elen))
    case 1n+np 1n+f:
      +mk = Hp.V.mask(m, c)
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3)
      +hcS = K.bool.and_l(K.Mem(S, c), ca.sub(s2, S), hsub)
      +hrS = K.bool.and_r(K.Mem(S, c), ca.sub(s2, S), hsub)
      +Sp = ca.rem(S, c)
      +elSp = Equal.cong(Nat, Nat, ca.nat_pred, 1n+List.length(&2, U32, Sp), 1n+np,
        Equal.trans(Nat, 1n+List.length(&2, U32, Sp), List.length(&2, U32, S), 1n+np, ca.rem_len(S, c, hcS), elen))
      +hndp = ca.rem_nodup(S, c, hnd)
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+np, m, c, e) == True{} : Bool},
        hz => (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), e), Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) && Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool};
          (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), e), Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) && Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)),
        hnz => (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), e), Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) && Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool};
          K.bool.and_i(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))), Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            K.bool.case(U32.is_zero(U32.and(mk, 1)), {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool},
            hz2 => K.bool.or_l(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), hz2),
            hb => K.bool.or_r(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(np, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              ca.rc_nodup(np, Sp, f, m, Hp.Fd(2n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), elSp, hndp,
                ca.sub_rem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), S, c, ca.sub_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hb, hrS), ca.not_in_kid(2n, f, m, c, e, hnz, hb, hrc)),
                ca.rc_kid(2n, f, m, c, e, hnz, hb, hrc)))),
            K.bool.case(U32.is_zero(U32.and(mk, 2)), {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool},
            hz2 => K.bool.or_l(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), hz2),
            hb => K.bool.or_r(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(np, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              ca.rc_nodup(np, Sp, f, m, Hp.Fd(3n, m, c), Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), elSp, hndp,
                ca.sub_rem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), S, c, ca.sub_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], S, hb, ca.sub_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), s3, S, hrS)), ca.not_in_kid(3n, f, m, c, e, hnz, hb, hrc)),
                ca.rc_kid(3n, f, m, c, e, hnz, hb, hrc)))))))

# The read at fewer levels
# ------------------------

# V.build with other reads of the fields: each read that the tag uses is of a
# counted field (its mask bit is set, and the tag is not 0)
def ca.build.less(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  s2: Nat -> Maybe<&2, Bk.Term>, s3: Nat -> Maybe<&2, Bk.Term>,
  s3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  +et: {U32.to_nat(Hp.Tg(m, c)) == tag : Nat},
  h2: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} -> @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} -> @e: Nat -> @a: Bk.Term -> {r2(e) == Some{a} : Maybe<&2, Bk.Term>} -> {s2(e) == Some{a} : Maybe<&2, Bk.Term>},
  h3: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} -> @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} -> @e: Nat -> @a: Bk.Term -> {r3(e) == Some{a} : Maybe<&2, Bk.Term>} -> {s3(e) == Some{a} : Maybe<&2, Bk.Term>},
  h3p: @+hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} -> @+hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} -> @+tg: U32 ->
    @+hp1: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool} -> @+hp2: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == False{} : Bool} ->
    @+hpz: {U32.is_zero(tg) == False{} : Bool} -> @+d1: Nat -> @+d2: Nat -> @fn: (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+res: Bk.Term ->
    {r3p(tg, d1, d2, fn) == Some{res} : Maybe<&2, Bk.Term>} -> {s3p(tg, d1, d2, fn) == Some{res} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.build(tag, x, m, c, d, q, r2, r3, r3p) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m, c, d, q, s2, s3, s3p) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      eb
    case 1n:
      eb
    case 2n:
      HpV.view.mk2.mono(a => b => Bk.Term.Ann{a, b}, r2(d), r3(d), s2(d), s3(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 2, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 2, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 2, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 2, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 2, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 3n:
      HpV.view.mk2.mono(a => b => Bk.Term.Let{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 3, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 3, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 3, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 3, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 3, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), 1n+d), eb)
    case 4n:
      HpV.view.mk1.mono(a => Bk.Term.Typ{a}, r2(d), s2(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 4, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 4, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 4, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 5n:
      HpV.view.mk2.mono(a => b => Bk.Term.Min{a, b}, r2(d), r3(d), s2(d), s3(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 5, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 5, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 5, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 5, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 5, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 6n:
      HpV.view.mk2.mono(a => b => Bk.Term.All{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 6, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 6, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 6, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 6, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 6, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), 1n+d), eb)
    case 7n:
      HpV.view.mk1.mono(a => Bk.Term.Lam{q, a}, r2(1n+d), s2(1n+d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 7, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 7, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 7, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), 1n+d), eb)
    case 8n:
      HpV.view.mk2.mono(a => b => Bk.Term.App{q, a, b}, r2(d), r3(d), s2(d), s3(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 8, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 8, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 8, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 8, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 8, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 9n:
      HpV.view.mk2.mono(a => b => Bk.Term.Sig{q, a, b}, r2(d), r3(1n+d), s2(d), s3(1n+d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 9, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 9, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 9, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 9, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 9, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), 1n+d), eb)
    case 10n:
      HpV.view.mk2.mono(a => b => Bk.Term.Tup{q, a, b}, r2(d), r3(d), s2(d), s3(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 10, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 10, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 10, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 10, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 10, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 11n:
      HpV.view.mk1.mono(a => Bk.Term.Prj{a}, r2(d), s2(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 11, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 11, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 11, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 12n:
      eb
    case 13n:
      eb
    case 14n:
      h3p((%Equal.sym(U32, Hp.Tg(m, c), 14, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 14, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 14, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), Mc.T.pair(), {==}, {==}, {==}, d, d, h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}), t, eb)
    case 15n:
      eb
    case 16n:
      HpV.view.bind.mono(r2(d), s2(d),
        a => r3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => s3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 16, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 16, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), a => er => h3p((%Equal.sym(U32, Hp.Tg(m, c), 16, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 16, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 16, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), Mc.T.pair(), {==}, {==}, {==}, d, d, b => u => Some{Bk.Term.Eql{a, b, u}}, t, er), eb)
    case 17n:
      eb
    case 18n:
      HpV.view.bind.mono(r2(d), s2(d),
        e0 => r3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e0, P, f}}),
        e0 => s3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e0, P, f}}), t,
        h2((%Equal.sym(U32, Hp.Tg(m, c), 18, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 18, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), e0 => er => h3p((%Equal.sym(U32, Hp.Tg(m, c), 18, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 18, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 18, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), Mc.T.rwt_pf(), {==}, {==}, {==}, 2n+d, d, P => f => Some{Bk.Term.Rwt{e0, P, f}}, t, er), eb)
    case 19n:
      eb
    case 20n:
      eb
    case 21n:
      eb
    case 22n:
      HpV.view.mk2.mono(h => tl => Hp.V.con(h, tl), r2(d), r3(d), s2(d), s3(d), t, h2((%Equal.sym(U32, Hp.Tg(m, c), 22, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 22, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 22, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 22, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), h3((%Equal.sym(U32, Hp.Tg(m, c), 22, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 22, et)) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}), (%Equal.sym(U32, Hp.Tg(m, c), 22, HpV.view.u32.to_nat_inj(Hp.Tg(m, c), 22, et)) : {U32.is_zero(_) == False{} : Bool}; {==}), d), eb)
    case 23n+p:
      eb

# the auxiliary cell of a read at fewer levels
def ca.aux_less(+k2: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +tg: U32, +d1: Nat, +d2: Nat, +e3: Nat,
  fn: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +res: Bk.Term,
  +hp1: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool},
  +hp2: {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == False{} : Bool},
  +hpz: {U32.is_zero(tg) == False{} : Bool},
  +hrp: {Hp.V.rc(1n+k2, m, p, e3) == True{} : Bool},
  ih1: @a: Bk.Term -> @+e1: Nat -> {Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>} -> {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), e1) == True{} : Bool} -> {Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>},
  ih2: @a: Bk.Term -> @+e1: Nat -> {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2) == Some{a} : Maybe<&2, Bk.Term>} -> {Hp.V.rc(k2, m, Hp.Fd(3n, m, p), e1) == True{} : Bool} -> {Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2) == Some{a} : Maybe<&2, Bk.Term>},
  +er: {Hp.V.aux(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn) == Some{res} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m, p, tg, Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2), fn) == Some{res} : Maybe<&2, Bk.Term>}:
  HpV.view.aux.elim(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn, res, {Hp.V.aux(m, p, tg, Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2), fn) == Some{res} : Maybe<&2, Bk.Term>}, er,
    a => b => er1 => er2 => hcx => ek => (
      +etg = HpV.view.aux_chk.tg(m, p, tg, hcx)
      +emp = HpV.view.mask.no_build(m, p, HpV.view.aux_chk.build_f(m, p, tg, hcx))
      +hnzp = {(%Equal.sym(U32, Hp.Tg(m, p), tg, etg) : {U32.is_zero(_) == False{} : Bool}; hpz) : {U32.is_zero(Hp.Tg(m, p)) == False{} : Bool}}
      +hb1 = {(%Equal.sym(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), emp) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool};
        (%Equal.sym(U32, Hp.Tg(m, p), tg, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hp1)) : {U32.is_zero(U32.and(Hp.V.mask(m, p), 1)) == False{} : Bool}}
      +hb2 = {(%Equal.sym(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), emp) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool};
        (%Equal.sym(U32, Hp.Tg(m, p), tg, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hp2)) : {U32.is_zero(U32.and(Hp.V.mask(m, p), 2)) == False{} : Bool}}
      +hr1 = ca.rc_kid(2n, k2, m, p, e3, hnzp, hb1, hrp)
      +hr2 = ca.rc_kid(3n, k2, m, p, e3, hnzp, hb2, hrp)
      HpV.view.aux.mono(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2), fn, res,
        a2 => ea => ih1(a2, Nat.add(e3, Hs.Tbl.bind(Hp.Tg(m, p), 2n)), ea, hr1),
        b2 => eb => ih2(b2, Nat.add(e3, Hs.Tbl.bind(Hp.Tg(m, p), 3n)), eb, hr2), er)))

# a read that passes V.rc at k levels reads the same at k levels as at any g
def ca.tm_less(+k: Nat, +g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +e: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(k, m, c, e) == True{} : Bool}) ->
  {Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match k g:
    case 0n _:
      K.bool.ff({Hp.V.tm(0n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, hrc)
    case 1n+k1 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.tm(1n+k1, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, etm)
    case 1n 1n:
      etm
    case 1n 2n+g2:
      +p = Hp.Fd(3n, m, c)
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e2 => Hp.V.tm(1n+g2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+g2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn))
      +sb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{})
      +hz = HpV.view.keep.zero(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +eb = HpV.view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +hc = HpV.view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +emk = HpV.view.mask.no_build(m, c, HpV.view.chk.build_f(x, m, c, d, t, hc))
      +esb = ca.build.less(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(1n+g2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+g2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{}, t, {==},
        hk => hnz => e2 => a => er => K.bool.ff({None{} == Some{a} : Maybe<&2, Bk.Term>}, ca.rc_kid(2n, 0n, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hk), hrc)),
        hk => hnz => e2 => a => er => K.bool.ff({None{} == Some{a} : Maybe<&2, Bk.Term>}, ca.rc_kid(3n, 0n, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hk), hrc)),
        hk => hnz => tg => hp1 => hp2 => hpz => d1 => d2 => fn => res => er =>
          K.bool.ff({None{} == Some{res} : Maybe<&2, Bk.Term>}, ca.rc_kid(3n, 0n, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hk), hrc)),
        eb)
      HpV.view.keep.of(U32.is_zero(c), sb, x, m, c, d, t, hz, esb, hc)
    case 2n+k2 1n:
      Hp.view.more(1n, 1n+k2, x, m, c, d, t, etm)
    case 2n+k2 2n+g2:
      +p = Hp.Fd(3n, m, c)
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e2 => Hp.V.tm(1n+g2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+g2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn))
      +sb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e2 => Hp.V.tm(1n+k2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+k2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2), fn))
      +hz = HpV.view.keep.zero(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +eb = HpV.view.keep.build(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +hc = HpV.view.keep.chk(U32.is_zero(c), rb, x, m, c, d, t, etm)
      +emk = HpV.view.mask.no_build(m, c, HpV.view.chk.build_f(x, m, c, d, t, hc))
      +e3 = Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 3n))
      +esb = ca.build.less(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => Hp.V.tm(1n+g2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+g2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(g2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2), fn),
        e2 => Hp.V.tm(1n+k2, x, m, Hp.Fd(2n, m, c), e2), e3 => Hp.V.tm(1n+k2, x, m, p, e3), tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(k2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k2, x, m, Hp.Fd(3n, m, p), d2), fn), t, {==},
        hk => hnz => e2 => a => er => ca.tm_less(1n+k2, 1n+g2, x, m, Hp.Fd(2n, m, c), e2, Nat.add(e, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), a, er,
          ca.rc_kid(2n, 1n+k2, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hk), hrc)),
        hk => hnz => e2 => a => er => ca.tm_less(1n+k2, 1n+g2, x, m, p, e2, e3, a, er,
          ca.rc_kid(3n, 1n+k2, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hk), hrc)),
        hk => hnz => tg => hp1 => hp2 => hpz => d1 => d2 => fn => res => er =>
          ca.aux_less(k2, g2, x, m, p, tg, d1, d2, e3, fn, res, hp1, hp2, hpz,
            ca.rc_kid(3n, 1n+k2, m, c, e, hnz, (%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hk), hrc),
            a => e1 => er1 => hr1 => ca.tm_less(k2, g2, x, m, Hp.Fd(2n, m, p), d1, e1, a, er1, hr1),
            b => e1 => er2 => hr2 => ca.tm_less(k2, g2, x, m, Hp.Fd(3n, m, p), d2, e1, b, er2, hr2),
            er),
        eb)
      HpV.view.keep.of(U32.is_zero(c), sb, x, m, c, d, t, hz, esb, hc)

# Room
# ----

def ca.fix_le(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  +p9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)), (U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))), hf)
  +p8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p9)
  +p7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p8)
  +p6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p7)
  +p5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), p6)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p5)

def ca.fix_lt(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  +p9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)), (U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))), hf)
  +p8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), p9)
  +p7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) && Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), p8)
  +p6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), p7)
  +p5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), p6)
  +p4 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), p5)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), p4)

def ca.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        ca.all_own_app_l(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def ca.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +u: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, u) == True{} : Bool}) ->
  {Hp.V.own(x, st, u) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, u) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      ca.or_elim(U32.is_eq(a, u), K.Mem(rest, u), {Hp.V.own(x, st, u) == True{} : Bool}, hm,
        he => (%HpV.agree.u32.cmp.eq(a, u, he) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        hmr => ca.all_own_mem(rest, x, st, u, hr, hmr))

def ca.part_own(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.all.own(L, x, st) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      ca.all_own_app_l(L, F, x, st, K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12))

# a cell that a pointer may hold is below next
def ca.in_lt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +him: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x))),
  +hfi: N.Le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))),
  +ho: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, u) == True{} : Bool}) ->
  {Nat.is_lt(U32.to_nat(u), U32.to_nat(Lg.St.next(st))) == True{} : Bool}:
  ca.or_elim(K.Mem(L, u), Hp.V.img(x, Lg.St.cells(st), u), {Nat.is_lt(U32.to_nat(u), U32.to_nat(Lg.St.next(st))) == True{} : Bool}, hin,
    hm => RN.nth.lt_of_le_succ(U32.to_nat(u), U32.to_nat(Lg.St.next(st)), RN.nth.u32_lt_nat(u, Lg.St.next(st),
      K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), ca.all_own_mem(L, x, st, u, ho, hm)))),
    hg => (
      +h12 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), hg)
      +hle = K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12)
      +hlen = N.rel_le(U32.cmp(u, Hp.Cx.im(x)), U32.to_nat(u), U32.to_nat(Hp.Cx.im(x)), N.U32.rel(u, Hp.Cx.im(x)), N.toT(U32.is_le(u, Hp.Cx.im(x)), hle))
      RN.nth.lt_of_le_succ(U32.to_nat(u), U32.to_nat(Lg.St.next(st)),
        N.le_trans(1n+U32.to_nat(u), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), hlen,
          N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), him, hfi)))))

def ca.all_in_lt(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +him: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x))),
  +hfi: N.Le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))),
  +ho: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {RN.nth.all_lt(RN.nth.to_nats(cs), U32.to_nat(Lg.St.next(st))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      K.bool.and_i(Nat.is_lt(U32.to_nat(u), U32.to_nat(Lg.St.next(st))), RN.nth.all_lt(RN.nth.to_nats(rest), U32.to_nat(Lg.St.next(st))),
        ca.in_lt(x, st, L, u, him, hfi, ho, K.bool.and_l(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), hin)),
        ca.all_in_lt(rest, x, st, L, him, hfi, ho, K.bool.and_r(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), hin)))

# Dedup
# -----

def ca.dd(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+a, rest}:
      Con{a, ca.rem(ca.dd(rest), a)}

def ca.rem_not_mem(ys: List<&2, U32>, +a: U32, +hn: {Hp.V.nodup(ys) == True{} : Bool}) ->
  {K.Mem(ca.rem(ys, a), a) == False{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hbr = K.bool.not_t(K.Mem(r, b), K.bool.and_l(Bool.not(K.Mem(r, b)), Hp.V.nodup(r), hn))
      +hr = K.bool.and_r(Bool.not(K.Mem(r, b)), Hp.V.nodup(r), hn)
      K.bool.case(U32.is_eq(b, a), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(b, a), r, Con{b, ca.rem(r, a)}), a) == False{} : Bool},
        he => (%Equal.sym(Bool, U32.is_eq(b, a), True{}, he) : {K.Mem(Bool.pick(List<&2, U32>, _, r, Con{b, ca.rem(r, a)}), a) == False{} : Bool};
          (%HpV.agree.u32.cmp.eq(b, a, he) : {K.Mem(r, _) == False{} : Bool}; hbr)),
        hne => (%Equal.sym(Bool, U32.is_eq(b, a), False{}, hne) : {K.Mem(Bool.pick(List<&2, U32>, _, r, Con{b, ca.rem(r, a)}), a) == False{} : Bool};
          K.bool.or_f(U32.is_eq(b, a), K.Mem(ca.rem(r, a), a), hne, ca.rem_not_mem(r, a, hr))))

def ca.dd_nodup(xs: List<&2, U32>) -> {Hp.V.nodup(ca.dd(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ih = ca.dd_nodup(rest)
      K.bool.and_i(Bool.not(K.Mem(ca.rem(ca.dd(rest), a), a)), Hp.V.nodup(ca.rem(ca.dd(rest), a)),
        K.bool.not_f(K.Mem(ca.rem(ca.dd(rest), a), a), ca.rem_not_mem(ca.dd(rest), a, ih)),
        ca.rem_nodup(ca.dd(rest), a, ih))

def ca.sub_cons_rem(xs: List<&2, U32>, +ys: List<&2, U32>, +a: U32,
  +hs: {ca.sub(xs, ys) == True{} : Bool}) ->
  {ca.sub(xs, Con{a, ca.rem(ys, a)}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hm = K.bool.and_l(K.Mem(ys, u), ca.sub(rest, ys), hs)
      K.bool.and_i(K.Mem(Con{a, ca.rem(ys, a)}, u), ca.sub(rest, Con{a, ca.rem(ys, a)}),
        K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, ca.rem(ys, a)}, u) == True{} : Bool},
          he => K.bool.or_l(U32.is_eq(a, u), K.Mem(ca.rem(ys, a), u), he),
          hne => K.bool.or_r(U32.is_eq(a, u), K.Mem(ca.rem(ys, a), u),
            ca.rem_mem_other(ys, a, u, hm, HpV.agree.u32.eq.false_sym(a, u, hne)))),
        ca.sub_cons_rem(rest, ys, a, K.bool.and_r(K.Mem(ys, u), ca.sub(rest, ys), hs)))

def ca.dd_sub(xs: List<&2, U32>) -> {ca.sub(xs, ca.dd(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(Con{a, ca.rem(ca.dd(rest), a)}, a), ca.sub(rest, Con{a, ca.rem(ca.dd(rest), a)}),
        K.bool.or_l(U32.is_eq(a, a), K.Mem(ca.rem(ca.dd(rest), a), a), HpV.agree.u32.eq.refl(a)),
        ca.sub_cons_rem(rest, ca.dd(rest), a, ca.dd_sub(rest)))

def ca.rem_all_lt(ys: List<&2, U32>, +a: U32, +b: Nat, +h: {RN.nth.all_lt(RN.nth.to_nats(ys), b) == True{} : Bool}) ->
  {RN.nth.all_lt(RN.nth.to_nats(ca.rem(ys, a)), b) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hc = K.bool.and_l(Nat.is_lt(U32.to_nat(c), b), RN.nth.all_lt(RN.nth.to_nats(r), b), h)
      +hr = K.bool.and_r(Nat.is_lt(U32.to_nat(c), b), RN.nth.all_lt(RN.nth.to_nats(r), b), h)
      K.bool.case(U32.is_eq(c, a), {RN.nth.all_lt(RN.nth.to_nats(Bool.pick(List<&2, U32>, U32.is_eq(c, a), r, Con{c, ca.rem(r, a)})), b) == True{} : Bool},
        he => (%Equal.sym(Bool, U32.is_eq(c, a), True{}, he) : {RN.nth.all_lt(RN.nth.to_nats(Bool.pick(List<&2, U32>, _, r, Con{c, ca.rem(r, a)})), b) == True{} : Bool}; hr),
        hne => (%Equal.sym(Bool, U32.is_eq(c, a), False{}, hne) : {RN.nth.all_lt(RN.nth.to_nats(Bool.pick(List<&2, U32>, _, r, Con{c, ca.rem(r, a)})), b) == True{} : Bool};
          K.bool.and_i(Nat.is_lt(U32.to_nat(c), b), RN.nth.all_lt(RN.nth.to_nats(ca.rem(r, a)), b), hc, ca.rem_all_lt(r, a, b, hr))))

def ca.dd_all_lt(xs: List<&2, U32>, +b: Nat, +h: {RN.nth.all_lt(RN.nth.to_nats(xs), b) == True{} : Bool}) ->
  {RN.nth.all_lt(RN.nth.to_nats(ca.dd(xs)), b) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Nat.is_lt(U32.to_nat(a), b), RN.nth.all_lt(RN.nth.to_nats(rest), b), h)
      +hr = K.bool.and_r(Nat.is_lt(U32.to_nat(a), b), RN.nth.all_lt(RN.nth.to_nats(rest), b), h)
      K.bool.and_i(Nat.is_lt(U32.to_nat(a), b), RN.nth.all_lt(RN.nth.to_nats(ca.rem(ca.dd(rest), a)), b), ha,
        ca.rem_all_lt(ca.dd(rest), a, b, ca.dd_all_lt(rest, b, hr)))

# Levels
# ------

def ca.add_sub(+a: Nat, +b: Nat, +h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, ca.add_sub(p, q, h))

def ca.rc_up(+a: Nat, +b: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +hle: N.Le(a, b),
  +h: {Hp.V.rc(a, m, c, d) == True{} : Bool}) -> {Hp.V.rc(b, m, c, d) == True{} : Bool}:
  %ca.add_sub(a, b, hle) : {Hp.V.rc(_, m, c, d) == True{} : Bool}
  Hp.view.rc_more(a, Nat.sub(b, a), m, c, d, h)

# The lemma
# ---------

def ca.to_at_rc(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, d) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} &
  ({Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) == True{} : Bool} &
   {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}):
  +m = Lg.St.cells(st)
  +nxu = Lg.St.next(st)
  +nx = U32.to_nat(nxu)
  +cs = Hp.V.cells(g, m, c)
  +S = ca.dd(cs)
  +n = List.length(&2, U32, S)
  +hpt = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hfx = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hoL = ca.part_own(Hp.V.free(st), x, st, L, hpt)
  +him = RN.nth.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), ca.fix_lt(x, st, hfx))
  +hfi = N.rel_le(U32.cmp(Hp.Cx.fi(x), nxu), U32.to_nat(Hp.Cx.fi(x)), nx, N.U32.rel(Hp.Cx.fi(x), nxu),
    N.toT(U32.is_le(Hp.Cx.fi(x), nxu), ca.fix_le(x, st, hfx)))
  +hlt = ca.all_in_lt(cs, x, st, L, him, hfi, hoL, hin)
  +hndS = ca.dd_nodup(cs)
  +hle = N.le_rw_l(List.length(&2, Nat, RN.nth.to_nats(S)), n, nx, RN.nth.to_nats_len(S),
    RN.nth.pigeon(nx, RN.nth.to_nats(S), RN.nth.to_nats_nodup(S, hndS), ca.dd_all_lt(cs, nx, hlt)))
  +hrn = ca.rc_nodup(n, S, g, m, c, d, {==}, hndS, ca.dd_sub(cs), hrc)
  +hrx = ca.rc_up(n, nx, m, c, d, hle, hrn)
  +eat = ca.tm_less(nx, g, x, m, c, d, d, t, etm, hrx)
  +ecs = ca.cells_eq(nx, g, m, c, d, d, hrx, hrc)
  +eall = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nx, m, c), cs, ecs) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hin) :
    {Hp.V.all.in(Hp.V.cells(nx, m, c), x, st, L) == True{} : Bool}}
  (eat, (hrx, eall))
