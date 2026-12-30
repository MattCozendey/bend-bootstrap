import Base
import ../store.bend as S
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/list.bend as L
import ../../../Shared/proofs/word.bend as W
import ./meaning.bend as Mg
import ./store_bits.bend as B

# The places of rows, bit by bit
# ==============================

def WIdx(i: Word(24n), n: Bool) -> U32:
  U32{W.cat(24n, 8n, i, W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}}))}

def or_zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      B.u32_eq(Word.or(32n, w, Word.zero(32n)), w, W.or.zero(32n, w))

def widx_or(+i: Word(24n), +n: Bool) -> {U32.or(B.W24(i), B.WTop(n)) == WIdx(i, n) : U32}:
  %B.cat_assoc_w(24n, 7n, 1n, Word.zero(24n), Word.zero(7n), WCon{n, WNil{}}, W.cat(31n, 1n, Word.zero(31n), WCon{n, WNil{}}), W.cat(24n, 8n, Word.zero(24n), W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}})), {==}, {==}) : {U32.or(B.W24(i), U32{_}) == WIdx(i, n) : U32}
  B.u32_eq(Word.or(32n, W.cat(24n, 8n, i, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}}))), W.cat(24n, 8n, i, W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}})),
    B.or_disj_r(24n, 8n, i, W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}})))

def idx_cat(+i: Word(24n), +mid: Word(7n), +n: Bool) -> {Mg.Idx(U32{W.cat(24n, 8n, i, W.cat(7n, 1n, mid, WCon{n, WNil{}}))}) == WIdx(i, n) : U32}:
  B.u32_eq(
    Word.and(32n, W.cat(24n, 8n, i, W.cat(7n, 1n, mid, WCon{n, WNil{}})), W.cat(24n, 8n, W.ones(24n), W.cat(7n, 1n, Word.zero(7n), W.ones(1n)))),
    W.cat(24n, 8n, i, W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}})),
    B.u_and_cat(24n, 8n, i, W.ones(24n), W.cat(7n, 1n, mid, WCon{n, WNil{}}), W.cat(7n, 1n, Word.zero(7n), W.ones(1n)), i, W.cat(7n, 1n, Word.zero(7n), WCon{n, WNil{}}), W.and.ones(24n, i),
      B.u_and_cat(7n, 1n, mid, Word.zero(7n), WCon{n, WNil{}}, W.ones(1n), Word.zero(7n), WCon{n, WNil{}}, W.and.zero(7n, mid), W.and.ones(1n, WCon{n, WNil{}}))))

# Places of a row of 24 bits
# --------------------------

def at_c(-i: U32, s: B.Shape24<i>) -> {S.Ref.at(U32.or(i, 2147483648)) == i : U32}:
  match s:
    case B.Shape24{+iw, e}:
      %Equal.sym(U32, i, B.W24(iw), e) : {S.Ref.at(U32.or(_, 2147483648)) == _ : U32}
      %Equal.sym(U32, U32.or(B.W24(iw), B.WTop(True{})), WIdx(iw, True{}), widx_or(iw, True{})) : {S.Ref.at(_) == B.W24(iw) : U32}
      B.at_cat(iw, W.cat(7n, 1n, Word.zero(7n), WCon{True{}, WNil{}}))

def new_c(+i: U32, s: B.Shape24<i>) -> {Mg.Ref.is_new(U32.or(i, 2147483648)) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(i, 2147483648)), B.Top(U32.or(i, 2147483648)), B.is_top(U32.or(i, 2147483648))) : {_ == True{} : Bool}
  %Equal.sym(Bool, B.Top(U32.or(i, 2147483648)), Bool.or(B.Top(i), True{}), B.top_or(i, 2147483648)) : {_ == True{} : Bool}
  K.or.t(B.Top(i))

def new_b(-i: U32, s: B.Shape24<i>) -> {Mg.Ref.is_new(i) == False{} : Bool}:
  B.fits24_new.go(i, s)

def at_b(-i: U32, s: B.Shape24<i>) -> {S.Ref.at(i) == i : U32}:
  match s:
    case B.Shape24{+iw, e}:
      %Equal.sym(U32, i, B.W24(iw), e) : {S.Ref.at(_) == _ : U32}
      B.at_cat(iw, Word.zero(8n))

def idx_new(+t: U32) -> {Mg.Ref.is_new(Mg.Idx(t)) == Mg.Ref.is_new(t) : Bool}:
  %Equal.sym(U32, U32.and(Mg.Idx(t), 2147483648), U32.and(t, U32.and(2164260863, 2147483648)), Mg.u_and_assoc(t, 2164260863, 2147483648)) : {Bool.not(U32.is_zero(_)) == Mg.Ref.is_new(t) : Bool}
  {==}

def ref_split8(+k: Word(5n), +l: Word(2n), +n: Bool) ->
  {W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}})) == W.cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}}) : Word(8n)}:
  B.wlist_inj(8n, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}})), W.cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}}),
    (%Equal.sym(B.BL(), B.wlist(8n, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))), B.app(B.wlist(5n, k), B.wlist(3n, W.cat(2n, 1n, l, WCon{n, WNil{}}))), B.wlist_cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))) : {_ == B.wlist(8n, W.cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}})) : B.BL()};
     %Equal.sym(B.BL(), B.wlist(3n, W.cat(2n, 1n, l, WCon{n, WNil{}})), B.app(B.wlist(2n, l), Con{n, Nil{}}), B.wlist_cat(2n, 1n, l, WCon{n, WNil{}})) : {B.app(B.wlist(5n, k), _) == B.wlist(8n, W.cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}})) : B.BL()};
     %Equal.sym(B.BL(), B.wlist(8n, W.cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}})), B.app(B.wlist(7n, W.cat(5n, 2n, k, l)), Con{n, Nil{}}), B.wlist_cat(7n, 1n, W.cat(5n, 2n, k, l), WCon{n, WNil{}})) : {B.app(B.wlist(5n, k), B.app(B.wlist(2n, l), Con{n, Nil{}})) == _ : B.BL()};
     %Equal.sym(B.BL(), B.wlist(7n, W.cat(5n, 2n, k, l)), B.app(B.wlist(5n, k), B.wlist(2n, l)), B.wlist_cat(5n, 2n, k, l)) : {B.app(B.wlist(5n, k), B.app(B.wlist(2n, l), Con{n, Nil{}})) == B.app(_, Con{n, Nil{}}) : B.BL()};
     Equal.sym(B.BL(), B.app(B.app(B.wlist(5n, k), B.wlist(2n, l)), Con{n, Nil{}}), B.app(B.wlist(5n, k), B.app(B.wlist(2n, l), Con{n, Nil{}})), L.app.assoc(Bool, B.wlist(5n, k), B.wlist(2n, l), Con{n, Nil{}}))))

# the place and bit 31 of a number that a row is made with
def idx_raw(-k: U32, -i: U32, -l: U32, +n: Bool, sk: B.Shape5<k>, si: B.Shape24<i>, sl: B.Shape2<l>) -> {Mg.Idx(B.Ref.raw(k, i, l, B.New(n))) == U32.or(i, B.New(n)) : U32}:
  match sk si sl:
    case B.Shape5{+kw, ek} B.Shape24{+iw, ei} B.Shape2{+l0, +l1, el}:
      +lw: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      %Equal.sym(U32, k, B.W5w(kw), ek) : {Mg.Idx(B.Ref.raw(_, i, l, B.New(n))) == U32.or(i, B.New(n)) : U32}
      %Equal.sym(U32, i, B.W24(iw), ei) : {Mg.Idx(B.Ref.raw(B.W5w(kw), _, l, B.New(n))) == U32.or(_, B.New(n)) : U32}
      %Equal.sym(U32, l, B.W2w(lw), el) : {Mg.Idx(B.Ref.raw(B.W5w(kw), B.W24(iw), _, B.New(n))) == U32.or(B.W24(iw), B.New(n)) : U32}
      %Equal.sym(U32, B.New(n), B.WTop(n), B.new_shape(n)) : {Mg.Idx(B.Ref.raw(B.W5w(kw), B.W24(iw), B.W2w(lw), _)) == U32.or(B.W24(iw), _) : U32}
      %Equal.sym(U32, B.Ref.raw(B.W5w(kw), B.W24(iw), B.W2w(lw), B.WTop(n)), B.WRef(iw, kw, lw, n), B.of_cat(kw, iw, lw, n)) : {Mg.Idx(_) == U32.or(B.W24(iw), B.WTop(n)) : U32}
      %Equal.sym(Word(8n), W.cat(5n, 3n, kw, W.cat(2n, 1n, lw, WCon{n, WNil{}})), W.cat(7n, 1n, W.cat(5n, 2n, kw, lw), WCon{n, WNil{}}), ref_split8(kw, lw, n)) : {Mg.Idx(U32{W.cat(24n, 8n, iw, _)}) == U32.or(B.W24(iw), B.WTop(n)) : U32}
      %Equal.sym(U32, U32.or(B.W24(iw), B.WTop(n)), WIdx(iw, n), widx_or(iw, n)) : {Mg.Idx(U32{W.cat(24n, 8n, iw, W.cat(7n, 1n, W.cat(5n, 2n, kw, lw), WCon{n, WNil{}}))}) == _ : U32}
      idx_cat(iw, W.cat(5n, 2n, kw, lw), n)

def mask_w(+lo: Word(31n)) -> {U32.and(U32{W.cat(31n, 1n, lo, WCon{True{}, WNil{}})}, 2147483647) == U32{W.cat(31n, 1n, lo, Word.zero(1n))} : U32}:
  B.u32_eq(Word.and(32n, W.cat(31n, 1n, lo, WCon{True{}, WNil{}}), W.cat(31n, 1n, W.ones(31n), Word.zero(1n))), W.cat(31n, 1n, lo, Word.zero(1n)), W.mask.low(31n, 1n, lo, WCon{True{}, WNil{}}))

def ref_split31(+i: Word(24n), +k: Word(5n), +l: Word(2n), +n: Bool) ->
  {W.cat(31n, 1n, W.cat(29n, 2n, W.cat(24n, 5n, i, k), l), WCon{n, WNil{}}) == W.cat(24n, 8n, i, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))) : Word(32n)}:
  Equal.trans(Word(32n), W.cat(31n, 1n, W.cat(29n, 2n, W.cat(24n, 5n, i, k), l), WCon{n, WNil{}}),
    W.cat(29n, 3n, W.cat(24n, 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})),
    W.cat(24n, 8n, i, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))),
    B.cat_assoc_w(29n, 2n, 1n, W.cat(24n, 5n, i, k), l, WCon{n, WNil{}}, W.cat(31n, 1n, W.cat(29n, 2n, W.cat(24n, 5n, i, k), l), WCon{n, WNil{}}), W.cat(29n, 3n, W.cat(24n, 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})), {==}, {==}),
    B.cat_assoc_w(24n, 5n, 3n, i, k, W.cat(2n, 1n, l, WCon{n, WNil{}}), W.cat(29n, 3n, W.cat(24n, 5n, i, k), W.cat(2n, 1n, l, WCon{n, WNil{}})), W.cat(24n, 8n, i, W.cat(5n, 3n, k, W.cat(2n, 1n, l, WCon{n, WNil{}}))), {==}, {==}))

# a number of the arena: bit 31 of a new term is cleared
def mask_raw(-k: U32, -l: U32, sk: B.Shape5<k>, sl: B.Shape2<l>) -> {U32.and(B.Ref.raw(k, 0, l, 2147483648), 2147483647) == B.Ref.raw(k, 0, l, 0) : U32}:
  match sk sl:
    case B.Shape5{+kw, ek} B.Shape2{+l0, +l1, el}:
      +lw: Word(2n) = WCon{l0, WCon{l1, WNil{}}}
      %Equal.sym(U32, k, B.W5w(kw), ek) : {U32.and(B.Ref.raw(_, 0, l, 2147483648), 2147483647) == B.Ref.raw(_, 0, l, 0) : U32}
      %Equal.sym(U32, l, B.W2w(lw), el) : {U32.and(B.Ref.raw(B.W5w(kw), 0, _, 2147483648), 2147483647) == B.Ref.raw(B.W5w(kw), 0, _, 0) : U32}
      %Equal.sym(U32, B.Ref.raw(B.W5w(kw), B.W24(Word.zero(24n)), B.W2w(lw), B.WTop(True{})), B.WRef(Word.zero(24n), kw, lw, True{}), B.of_cat(kw, Word.zero(24n), lw, True{})) : {U32.and(_, 2147483647) == B.Ref.raw(B.W5w(kw), 0, B.W2w(lw), 0) : U32}
      %Equal.sym(U32, B.Ref.raw(B.W5w(kw), B.W24(Word.zero(24n)), B.W2w(lw), B.WTop(False{})), B.WRef(Word.zero(24n), kw, lw, False{}), B.of_cat(kw, Word.zero(24n), lw, False{})) : {U32.and(B.WRef(Word.zero(24n), kw, lw, True{}), 2147483647) == _ : U32}
      %ref_split31(Word.zero(24n), kw, lw, True{}) : {U32.and(U32{_}, 2147483647) == B.WRef(Word.zero(24n), kw, lw, False{}) : U32}
      %ref_split31(Word.zero(24n), kw, lw, False{}) : {U32.and(U32{W.cat(31n, 1n, W.cat(29n, 2n, W.cat(24n, 5n, Word.zero(24n), kw), lw), WCon{True{}, WNil{}})}, 2147483647) == U32{_} : U32}
      mask_w(W.cat(29n, 2n, W.cat(24n, 5n, Word.zero(24n), kw), lw))

def idx_split.w(+i: Word(24n), +mid: Word(7n), hi: Word(1n)) ->
  {Mg.Idx(U32{W.cat(24n, 8n, i, W.cat(7n, 1n, mid, hi))}) == U32.or(S.Ref.at(U32{W.cat(24n, 8n, i, W.cat(7n, 1n, mid, hi))}), B.New(Mg.Ref.is_new(U32{W.cat(24n, 8n, i, W.cat(7n, 1n, mid, hi))}))) : U32}:
  match hi:
    case WCon{+n, WNil{}}:
      +w: Word(32n) = W.cat(24n, 8n, i, W.cat(7n, 1n, mid, WCon{n, WNil{}}))
      %Equal.sym(U32, Mg.Idx(U32{w}), WIdx(i, n), idx_cat(i, mid, n)) : {_ == U32.or(S.Ref.at(U32{w}), B.New(Mg.Ref.is_new(U32{w}))) : U32}
      %Equal.sym(U32, S.Ref.at(U32{w}), B.W24(i), B.at_cat(i, W.cat(7n, 1n, mid, WCon{n, WNil{}}))) : {WIdx(i, n) == U32.or(_, B.New(Mg.Ref.is_new(U32{w}))) : U32}
      +en: {Mg.Ref.is_new(U32{w}) == n : Bool} =
        (%B.cat_assoc_w(24n, 7n, 1n, i, mid, WCon{n, WNil{}}, W.cat(31n, 1n, W.cat(24n, 7n, i, mid), WCon{n, WNil{}}), w, {==}, {==}) : {Mg.Ref.is_new(U32{_}) == n : Bool};
         Equal.trans(Bool, Mg.Ref.is_new(U32{W.cat(31n, 1n, W.cat(24n, 7n, i, mid), WCon{n, WNil{}})}), B.Top(U32{W.cat(31n, 1n, W.cat(24n, 7n, i, mid), WCon{n, WNil{}})}), n,
           B.is_top(U32{W.cat(31n, 1n, W.cat(24n, 7n, i, mid), WCon{n, WNil{}})}), B.top_cat(W.cat(24n, 7n, i, mid), n)))
      %Equal.sym(Bool, Mg.Ref.is_new(U32{w}), n, en) : {WIdx(i, n) == U32.or(B.W24(i), B.New(_)) : U32}
      %Equal.sym(U32, B.New(n), B.WTop(n), B.new_shape(n)) : {WIdx(i, n) == U32.or(B.W24(i), _) : U32}
      Equal.sym(U32, U32.or(B.W24(i), B.WTop(n)), WIdx(i, n), widx_or(i, n))

# a number with its place and bit 31 has the same Idx
def idx_split(x: U32) -> {Mg.Idx(x) == U32.or(S.Ref.at(x), B.New(Mg.Ref.is_new(x))) : U32}:
  match x:
    case U32{+w}:
      +hi: Word(8n) = Sd.Word.high(24n, 8n, w)
      %W.cat.eta(24n, 8n, w) : {Mg.Idx(U32{_}) == U32.or(S.Ref.at(U32{_}), B.New(Mg.Ref.is_new(U32{_}))) : U32}
      %W.cat.eta(7n, 1n, hi) : {Mg.Idx(U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, w), _)}) == U32.or(S.Ref.at(U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, w), _)}), B.New(Mg.Ref.is_new(U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, w), _)}))) : U32}
      idx_split.w(Sd.Word.low(24n, 8n, w), Sd.Word.low(7n, 1n, hi), Sd.Word.high(7n, 1n, hi))

def far_cat(+lo: Word(29n), +hi: Word(3n)) -> {U32.and(U32{W.cat(29n, 3n, lo, hi)}, 3758096384) == U32{W.cat(29n, 3n, Word.zero(29n), hi)} : U32}:
  B.u32_eq(Word.and(32n, W.cat(29n, 3n, lo, hi), W.cat(29n, 3n, Word.zero(29n), W.ones(3n))), W.cat(29n, 3n, Word.zero(29n), hi),
    B.u_and_cat(29n, 3n, lo, Word.zero(29n), hi, W.ones(3n), Word.zero(29n), hi, W.and.zero(29n, lo), W.and.ones(3n, hi)))

def far_top(b29: Bool, b30: Bool, b31: Bool, h: {U32.is_zero(U32{W.cat(29n, 3n, Word.zero(29n), WCon{b29, WCon{b30, WCon{b31, WNil{}}}})}) == True{} : Bool}) -> {b31 == False{} : Bool}:
  match b29 b30 b31:
    case True{} True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} False{} False{}:
      {==}

def far_new.w(+lo: Word(29n), hi: Word(3n), h: {U32.is_zero(U32.and(U32{W.cat(29n, 3n, lo, hi)}, 3758096384)) == True{} : Bool}) -> {Mg.Ref.is_new(U32{W.cat(29n, 3n, lo, hi)}) == False{} : Bool}:
  match hi:
    case WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}:
      +h3: Word(3n) = WCon{b29, WCon{b30, WCon{b31, WNil{}}}}
      +e31: {W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}}) == W.cat(29n, 3n, lo, h3) : Word(32n)} =
        B.cat_assoc_w(29n, 2n, 1n, lo, WCon{b29, WCon{b30, WNil{}}}, WCon{b31, WNil{}}, W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}}), W.cat(29n, 3n, lo, h3), {==}, {==})
      %e31 : {Mg.Ref.is_new(U32{_}) == False{} : Bool}
      Equal.trans(Bool, Mg.Ref.is_new(U32{W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}})}),
        b31, False{},
        Equal.trans(Bool, Mg.Ref.is_new(U32{W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}})}),
          B.Top(U32{W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}})}), b31,
          B.is_top(U32{W.cat(31n, 1n, W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), WCon{b31, WNil{}})}),
          B.top_cat(W.cat(29n, 2n, lo, WCon{b29, WCon{b30, WNil{}}}), b31)),
        far_top(b29, b30, b31, (%far_cat(lo, h3) : {U32.is_zero(_) == True{} : Bool}; h)))

# a number of the book or of its arena has no bit 31
def far_new(x: U32, h: {U32.is_zero(U32.and(x, 3758096384)) == True{} : Bool}) -> {Mg.Ref.is_new(x) == False{} : Bool}:
  match x:
    case U32{+w}:
      %W.cat.eta(29n, 3n, w) : {Mg.Ref.is_new(U32{_}) == False{} : Bool}
      far_new.w(Sd.Word.low(29n, 3n, w), Sd.Word.high(29n, 3n, w), (%Equal.sym(Word(32n), W.cat(29n, 3n, Sd.Word.low(29n, 3n, w), Sd.Word.high(29n, 3n, w)), w, W.cat.eta(29n, 3n, w)) : {U32.is_zero(U32.and(U32{_}, 3758096384)) == True{} : Bool}; h))
