# compiler: layer B2, the proofs of header/spec.bend
# ==================================================
#
# One def per law of header/spec.bend. A def whose body is ?TODO is still
# open. The route: each mask law by its 32 bits (Word facts by induction on
# the width, then the U32 ones); hd.*_of from the mask laws and Hd.fits.

import Base
import ../shared.bend as K
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ./spec.bend as Hd

# Word/U32 bit helpers for mask.* and hd.*_of

def mask.whead(+p: Nat, w: Word(1n+p)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def mask.wtail(+p: Nat, w: Word(1n+p)) -> Word(p):
  match w:
    case WCon{_, t}:
      t

def mask.wshl.tail(+p: Nat, w: Word(1n+p)) -> Word(p):
  match w:
    case WCon{b, t}:
      Word.shl.put(p, b, t)

def mask.wshl.put_step(+q: Nat, +x: Bool, +w: Word(1n+q)) ->
  {Word.shl.put(1n+q, x, w) == WCon{x, mask.wshl.tail(q, w)} : Word(1n+q)}:
  match w:
    case WCon{h, t}:
      {==}

def mask.and_shl.put(+p: Nat, +ab: Bool, +at: Word(p), +mt: Word(p)) ->
  {Word.and(p, Word.shl.put(p, ab, at), mt) ==
    mask.wshl.tail(p, Word.and(1n+p, WCon{ab, at}, Word.shr.pad(p, mt))) : Word(p)}:
  match p:
    case 0n:
      match at mt:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match at mt:
        case WCon{a2, at2} WCon{m1, mt2}:
          +w = Word.and(1n+q, WCon{a2, at2}, Word.shr.pad(q, mt2))
          +e1 = mask.wshl.put_step(q, Bool.and(ab, m1), w)
          +ih = mask.and_shl.put(q, a2, at2, mt2)
          %Equal.sym(Word(1n+q), Word.shl.put(1n+q, Bool.and(ab, m1), w), WCon{Bool.and(ab, m1), mask.wshl.tail(q, w)}, e1) :
            {WCon{Bool.and(ab, m1), Word.and(q, Word.shl.put(q, a2, at2), mt2)} == _ : Word(1n+q)}
          Equal.cong(Word(q), Word(1n+q), t => WCon{Bool.and(ab, m1), t},
            Word.and(q, Word.shl.put(q, a2, at2), mt2), mask.wshl.tail(q, w), ih)

def mask.and_shl.w1.rhs(+p: Nat, +w: Word(1n+p)) ->
  {WCon{False{}, mask.wshl.tail(p, w)} == Word.shl(1n+p, w) : Word(1n+p)}:
  match w:
    case WCon{h, t}:
      {==}

def mask.and_shl.w1(+n: Nat, +aw: Word(n), +mw: Word(n)) ->
  {Word.and(n, Word.shl(n, aw), mw) == Word.shl(n, Word.and(n, aw, Word.shr(n, mw))) : Word(n)}:
  match n:
    case 0n:
      match aw mw:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match aw mw:
        case WCon{ab, at} WCon{mb, mt}:
          +w = Word.and(1n+p, WCon{ab, at}, Word.shr.pad(p, mt))
          +ih = mask.and_shl.put(p, ab, at, mt)
          %mask.and_shl.w1.rhs(p, w) :
            {WCon{False{}, Word.and(p, Word.shl.put(p, ab, at), mt)} == _ : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t},
            Word.and(p, Word.shl.put(p, ab, at), mt), mask.wshl.tail(p, w), ih)

def mask.and_shl.u1(+a: U32, +m: U32) ->
  {U32.and(U32.shl(a), m) == U32.shl(U32.and(a, U32.shr(m))) : U32}:
  match a m:
    case U32{aw} U32{mw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, Word.shl(32n, aw), mw),
        Word.shl(32n, Word.and(32n, aw, Word.shr(32n, mw))),
        mask.and_shl.w1(32n, aw, mw))

def mask.shrn_shr(+m: U32, +n: Nat) ->
  {U32.shrn(U32.shr(m), n) == U32.shr(U32.shrn(m, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, x => U32.shr(x),
        U32.shrn(U32.shr(m), p), U32.shr(U32.shrn(m, p)), mask.shrn_shr(m, p))

def mask.shln_shl(+a: U32, +n: Nat) ->
  {U32.shln(U32.shl(a), n) == U32.shl(U32.shln(a, n)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, x => U32.shl(x),
        U32.shln(U32.shl(a), p), U32.shl(U32.shln(a, p)), mask.shln_shl(a, p))

# gen2 --ind: a helper lemma (proven)
def mask.and_or.i1(+n: Nat, +aw: Word(n), +bw: Word(n), +mw: Word(n)) ->
  {Word.and(n, Word.or(n, aw, bw), mw) == Word.or(n, Word.and(n, aw, mw), Word.and(n, bw, mw)) : Word(n)}:
  match n:
    case 0n:
      match aw bw mw:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match aw bw mw:
        case WCon{False{}, awt} WCon{False{}, bwt} WCon{False{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{False{}, _} == WCon{False{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{False{}, bwt} WCon{True{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{False{}, _} == WCon{False{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{True{}, bwt} WCon{False{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{False{}, _} == WCon{False{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{True{}, bwt} WCon{True{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{True{}, _} == WCon{True{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{False{}, bwt} WCon{False{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{False{}, _} == WCon{False{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{False{}, bwt} WCon{True{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{True{}, _} == WCon{True{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{True{}, bwt} WCon{False{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{False{}, _} == WCon{False{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{True{}, bwt} WCon{True{}, mwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.or(p, awt, bwt), mwt), Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt)), mask.and_or.i1(p, awt, bwt, mwt)) : {WCon{True{}, _} == WCon{True{}, Word.or(p, Word.and(p, awt, mwt), Word.and(p, bwt, mwt))} : Word(1n+p)}; {==})

def Hd.mask.and_or(a, b, m):
  match a b m:
    case U32{aw} U32{bw} U32{mw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.or(32n, aw, bw), mw), Word.or(32n, Word.and(32n, aw, mw), Word.and(32n, bw, mw)), mask.and_or.i1(32n, aw, bw, mw))

# gen2 --ind: a helper lemma (proven)
def mask.and_and.i1(+n: Nat, +aw: Word(n), +bw: Word(n), +cw: Word(n)) ->
  {Word.and(n, Word.and(n, aw, bw), cw) == Word.and(n, aw, Word.and(n, bw, cw)) : Word(n)}:
  match n:
    case 0n:
      match aw bw cw:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match aw bw cw:
        case WCon{False{}, awt} WCon{False{}, bwt} WCon{False{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{False{}, bwt} WCon{True{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{True{}, bwt} WCon{False{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{False{}, awt} WCon{True{}, bwt} WCon{True{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{False{}, bwt} WCon{False{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{False{}, bwt} WCon{True{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{True{}, bwt} WCon{False{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{False{}, _} == WCon{False{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})
        case WCon{True{}, awt} WCon{True{}, bwt} WCon{True{}, cwt}:
          (%Equal.sym(Word(p), Word.and(p, Word.and(p, awt, bwt), cwt), Word.and(p, awt, Word.and(p, bwt, cwt)), mask.and_and.i1(p, awt, bwt, cwt)) : {WCon{True{}, _} == WCon{True{}, Word.and(p, awt, Word.and(p, bwt, cwt))} : Word(1n+p)}; {==})

def Hd.mask.and_and(a, b, c):
  match a b c:
    case U32{aw} U32{bw} U32{cw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, aw, bw), cw), Word.and(32n, aw, Word.and(32n, bw, cw)), mask.and_and.i1(32n, aw, bw, cw))

def Hd.mask.and_shl(a, n, m):
  match n:
    case 0n:
      {==}
    case 1n+p:
      +e1 = mask.and_shl.u1(U32.shln(a, p), m)
      +e2 = Equal.cong(U32, U32, x => U32.shl(x),
        U32.and(U32.shln(a, p), U32.shr(m)),
        U32.shln(U32.and(a, U32.shrn(U32.shr(m), p)), p),
        Hd.mask.and_shl(a, p, U32.shr(m)))
      +e3 = Equal.cong(U32, U32, x => U32.shl(U32.shln(U32.and(a, x), p)),
        U32.shrn(U32.shr(m), p), U32.shr(U32.shrn(m, p)), mask.shrn_shr(m, p))
      Equal.trans(U32,
        U32.and(U32.shl(U32.shln(a, p)), m),
        U32.shl(U32.and(U32.shln(a, p), U32.shr(m))),
        U32.shl(U32.shln(U32.and(a, U32.shr(U32.shrn(m, p))), p)),
        e1,
        Equal.trans(U32,
          U32.shl(U32.and(U32.shln(a, p), U32.shr(m))),
          U32.shl(U32.shln(U32.and(a, U32.shrn(U32.shr(m), p)), p)),
          U32.shl(U32.shln(U32.and(a, U32.shr(U32.shrn(m, p))), p)),
          e2, e3))

# gen2 --ind: a helper lemma (proven)
def mask.shr_or.i4(+p: Nat, +gwt: Word(p), +g1wt: Word(p)) ->
  {Word.shr.pad(p, Word.or(p, gwt, g1wt)) == Word.or(1n+p, Word.shr.pad(p, gwt), Word.shr.pad(p, g1wt)) : Word(1n+p)}:
  match p:
    case 0n:
      {==}
    case 1n+pp:
      match gwt:
        case WCon{head, tail}:
          match g1wt:
            case WCon{head1, tail1}:
              %Equal.sym(Word(1n+pp), Word.shr.pad(pp, Word.or(pp, tail, tail1)), Word.or(1n+pp, Word.shr.pad(pp, tail), Word.shr.pad(pp, tail1)), mask.shr_or.i4(pp, tail, tail1)) :
                {WCon{Bool.or(head, head1), _} == WCon{Bool.or(head, head1), Word.or(1n+pp, Word.shr.pad(pp, tail), Word.shr.pad(pp, tail1))} : Word(2n+pp)}
              {==}

# gen2 --ind: a helper lemma (proven)
def mask.shr_or.i3(+n: Nat, +gw: Word(n), +g1w: Word(n)) ->
  {Word.shr(n, Word.or(n, gw, g1w)) == Word.or(n, Word.shr(n, gw), Word.shr(n, g1w)) : Word(n)}:
  match n:
    case 0n:
      match gw g1w:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match gw g1w:
        case WCon{False{}, gwt} WCon{False{}, g1wt}:
          mask.shr_or.i4(p, gwt, g1wt)
        case WCon{False{}, gwt} WCon{True{}, g1wt}:
          mask.shr_or.i4(p, gwt, g1wt)
        case WCon{True{}, gwt} WCon{False{}, g1wt}:
          mask.shr_or.i4(p, gwt, g1wt)
        case WCon{True{}, gwt} WCon{True{}, g1wt}:
          mask.shr_or.i4(p, gwt, g1wt)

# gen2 --ind: a helper lemma (proven)
def mask.shr_or.i2(+g: U32, +g1: U32) ->
  {U32.shr(U32.or(g, g1)) == U32.or(U32.shr(g), U32.shr(g1)) : U32}:
  match g g1:
    case U32{gw} U32{g1w}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.shr(32n, Word.or(32n, gw, g1w)), Word.or(32n, Word.shr(32n, gw), Word.shr(32n, g1w)), mask.shr_or.i3(32n, gw, g1w))

def Hd.mask.shr_or(a, b, n):
  match n:
    case 0n:
      {==}
    case 1n+np:
      (%Equal.sym(U32, U32.shrn(U32.or(a, b), np), U32.or(U32.shrn(a, np), U32.shrn(b, np)), Hd.mask.shr_or(a, b, np)) : {U32.shr(_) == U32.or(U32.shr(U32.shrn(a, np)), U32.shr(U32.shrn(b, np))) : U32}; mask.shr_or.i2(U32.shrn(a, np), U32.shrn(b, np)))

# gen2 --ind: a helper lemma (proven)
def mask.shr_and.i4(+p: Nat, +gwt: Word(p), +g1wt: Word(p)) ->
  {Word.shr.pad(p, Word.and(p, gwt, g1wt)) == Word.and(1n+p, Word.shr.pad(p, gwt), Word.shr.pad(p, g1wt)) : Word(1n+p)}:
  match p:
    case 0n:
      {==}
    case 1n+pp:
      match gwt:
        case WCon{head, tail}:
          match g1wt:
            case WCon{head1, tail1}:
              %Equal.sym(Word(1n+pp), Word.shr.pad(pp, Word.and(pp, tail, tail1)), Word.and(1n+pp, Word.shr.pad(pp, tail), Word.shr.pad(pp, tail1)), mask.shr_and.i4(pp, tail, tail1)) :
                {WCon{Bool.and(head, head1), _} == WCon{Bool.and(head, head1), Word.and(1n+pp, Word.shr.pad(pp, tail), Word.shr.pad(pp, tail1))} : Word(2n+pp)}
              {==}

# gen2 --ind: a helper lemma (proven)
def mask.shr_and.i3(+n: Nat, +gw: Word(n), +g1w: Word(n)) ->
  {Word.shr(n, Word.and(n, gw, g1w)) == Word.and(n, Word.shr(n, gw), Word.shr(n, g1w)) : Word(n)}:
  match n:
    case 0n:
      match gw g1w:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match gw g1w:
        case WCon{False{}, gwt} WCon{False{}, g1wt}:
          mask.shr_and.i4(p, gwt, g1wt)
        case WCon{False{}, gwt} WCon{True{}, g1wt}:
          mask.shr_and.i4(p, gwt, g1wt)
        case WCon{True{}, gwt} WCon{False{}, g1wt}:
          mask.shr_and.i4(p, gwt, g1wt)
        case WCon{True{}, gwt} WCon{True{}, g1wt}:
          mask.shr_and.i4(p, gwt, g1wt)

# gen2 --ind: a helper lemma (proven)
def mask.shr_and.i2(+g: U32, +g1: U32) ->
  {U32.shr(U32.and(g, g1)) == U32.and(U32.shr(g), U32.shr(g1)) : U32}:
  match g g1:
    case U32{gw} U32{g1w}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.shr(32n, Word.and(32n, gw, g1w)), Word.and(32n, Word.shr(32n, gw), Word.shr(32n, g1w)), mask.shr_and.i3(32n, gw, g1w))

def Hd.mask.shr_and(a, m, n):
  match n:
    case 0n:
      {==}
    case 1n+np:
      (%Equal.sym(U32, U32.shrn(U32.and(a, m), np), U32.and(U32.shrn(a, np), U32.shrn(m, np)), Hd.mask.shr_and(a, m, np)) : {U32.shr(_) == U32.and(U32.shr(U32.shrn(a, np)), U32.shr(U32.shrn(m, np))) : U32}; mask.shr_and.i2(U32.shrn(a, np), U32.shrn(m, np)))

def mask.wones(+n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, mask.wones(p)}

def mask.and_ones.w(+n: Nat, +aw: Word(n)) ->
  {Word.and(n, aw, mask.wones(n)) == aw : Word(n)}:
  match n:
    case 0n:
      match aw:
        case WNil{}:
          {==}
    case 1n+p:
      match aw:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.and(p, t, mask.wones(p)), t, mask.and_ones.w(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.and(p, t, mask.wones(p)), t, mask.and_ones.w(p, t))

def mask.and_all(+a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{aw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, aw, mask.wones(32n)), aw, mask.and_ones.w(32n, aw))

def mask.shr_shl.pad(+p: Nat, +b: Bool, +t: Word(p)) ->
  {Word.shr.pad(p, Word.shl.put(p, b, t)) ==
    Word.and(1n+p, WCon{b, t}, Word.shr.pad(p, mask.wones(p))) : Word(1n+p)}:
  match p:
    case 0n:
      match b t:
        case False{} WNil{}:
          {==}
        case True{} WNil{}:
          {==}
    case 1n+q:
      match b t:
        case False{} WCon{b2, t2}:
          Equal.cong(Word(1n+q), Word(2n+q), w => WCon{False{}, w},
            Word.shr.pad(q, Word.shl.put(q, b2, t2)),
            Word.and(1n+q, WCon{b2, t2}, Word.shr.pad(q, mask.wones(q))),
            mask.shr_shl.pad(q, b2, t2))
        case True{} WCon{b2, t2}:
          Equal.cong(Word(1n+q), Word(2n+q), w => WCon{True{}, w},
            Word.shr.pad(q, Word.shl.put(q, b2, t2)),
            Word.and(1n+q, WCon{b2, t2}, Word.shr.pad(q, mask.wones(q))),
            mask.shr_shl.pad(q, b2, t2))

def mask.shr_shl.u1(+a: U32) ->
  {U32.shr(U32.shl(a)) == U32.and(a, U32.shr(4294967295)) : U32}:
  match a:
    case U32{aw}:
      match aw:
        case WCon{b, t}:
          Equal.cong(Word(32n), U32, w => U32{w},
            Word.shr.pad(31n, Word.shl.put(31n, b, t)),
            Word.and(32n, WCon{b, t}, Word.shr.pad(31n, mask.wones(31n))),
            mask.shr_shl.pad(31n, b, t))

def mask.shr_shl.ones(+p: Nat) ->
  {U32.and(U32.shrn(4294967295, p), U32.shr(U32.shrn(4294967295, p))) == U32.shr(U32.shrn(4294967295, p)) : U32}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      +x = U32.shrn(4294967295, q)
      +e1 = Equal.sym(U32, U32.shr(U32.and(x, U32.shr(x))), U32.and(U32.shr(x), U32.shr(U32.shr(x))), mask.shr_and.i2(x, U32.shr(x)))
      +e2 = Equal.cong(U32, U32, y => U32.shr(y), U32.and(x, U32.shr(x)), U32.shr(x), mask.shr_shl.ones(q))
      Equal.trans(U32, U32.and(U32.shr(x), U32.shr(U32.shr(x))), U32.shr(U32.and(x, U32.shr(x))), U32.shr(U32.shr(x)), e1, e2)

def Hd.mask.shr_shl(a, n):
  match n:
    case 0n:
      Equal.sym(U32, U32.and(a, 4294967295), a, mask.and_all(a))
    case 1n+p:
      +ap = U32.shln(a, p)
      +e0 = Equal.sym(U32, U32.shrn(U32.shr(U32.shl(ap)), p), U32.shr(U32.shrn(U32.shl(ap), p)), mask.shrn_shr(U32.shl(ap), p))
      +e1 = Equal.cong(U32, U32, x => U32.shrn(x, p),
        U32.shr(U32.shl(ap)), U32.and(ap, U32.shr(4294967295)), mask.shr_shl.u1(ap))
      +e2 = Hd.mask.shr_and(ap, U32.shr(4294967295), p)
      +e3 = Equal.cong(U32, U32, x => U32.and(x, U32.shrn(U32.shr(4294967295), p)),
        U32.shrn(ap, p), U32.and(a, U32.shrn(4294967295, p)), Hd.mask.shr_shl(a, p))
      +e4 = Equal.cong(U32, U32, x => U32.and(U32.and(a, U32.shrn(4294967295, p)), x),
        U32.shrn(U32.shr(4294967295), p), U32.shr(U32.shrn(4294967295, p)), mask.shrn_shr(4294967295, p))
      +e5 = Hd.mask.and_and(a, U32.shrn(4294967295, p), U32.shr(U32.shrn(4294967295, p)))
      +e6 = Equal.cong(U32, U32, x => U32.and(a, x),
        U32.and(U32.shrn(4294967295, p), U32.shr(U32.shrn(4294967295, p))),
        U32.shr(U32.shrn(4294967295, p)), mask.shr_shl.ones(p))
      +t56 = Equal.trans(U32,
        U32.and(U32.and(a, U32.shrn(4294967295, p)), U32.shr(U32.shrn(4294967295, p))),
        U32.and(a, U32.and(U32.shrn(4294967295, p), U32.shr(U32.shrn(4294967295, p)))),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e5, e6)
      +t46 = Equal.trans(U32,
        U32.and(U32.and(a, U32.shrn(4294967295, p)), U32.shrn(U32.shr(4294967295), p)),
        U32.and(U32.and(a, U32.shrn(4294967295, p)), U32.shr(U32.shrn(4294967295, p))),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e4, t56)
      +t36 = Equal.trans(U32,
        U32.and(U32.shrn(ap, p), U32.shrn(U32.shr(4294967295), p)),
        U32.and(U32.and(a, U32.shrn(4294967295, p)), U32.shrn(U32.shr(4294967295), p)),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e3, t46)
      +t26 = Equal.trans(U32,
        U32.shrn(U32.and(ap, U32.shr(4294967295)), p),
        U32.and(U32.shrn(ap, p), U32.shrn(U32.shr(4294967295), p)),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e2, t36)
      +t16 = Equal.trans(U32,
        U32.shrn(U32.shr(U32.shl(ap)), p),
        U32.shrn(U32.and(ap, U32.shr(4294967295)), p),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e1, t26)
      Equal.trans(U32,
        U32.shr(U32.shrn(U32.shl(ap), p)),
        U32.shrn(U32.shr(U32.shl(ap)), p),
        U32.and(a, U32.shr(U32.shrn(4294967295, p))), e0, t16)

# gen2 --ind: a helper lemma (proven)
def mask.or_zero.i1(+n: Nat, +aw: Word(n)) ->
  {Word.or(n, aw, Word.zero(n)) == aw : Word(n)}:
  match n:
    case 0n:
      match aw:
        case WNil{}:
          {==}
    case 1n+p:
      match aw:
        case WCon{False{}, awt}:
          (%Equal.sym(Word(p), Word.or(p, awt, Word.zero(p)), awt, mask.or_zero.i1(p, awt)) : {WCon{False{}, _} == WCon{False{}, awt} : Word(1n+p)}; {==})
        case WCon{True{}, awt}:
          (%Equal.sym(Word(p), Word.or(p, awt, Word.zero(p)), awt, mask.or_zero.i1(p, awt)) : {WCon{True{}, _} == WCon{True{}, awt} : Word(1n+p)}; {==})

def Hd.mask.or_zero(a):
  match a:
    case U32{aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, aw, Word.zero(32n)), aw, mask.or_zero.i1(32n, aw))

# gen2 --ind: a helper lemma (proven)
def mask.zero_or.i1(+n: Nat, +aw: Word(n)) ->
  {Word.or(n, Word.zero(n), aw) == aw : Word(n)}:
  match n:
    case 0n:
      match aw:
        case WNil{}:
          {==}
    case 1n+p:
      match aw:
        case WCon{False{}, awt}:
          (%Equal.sym(Word(p), Word.or(p, Word.zero(p), awt), awt, mask.zero_or.i1(p, awt)) : {WCon{False{}, _} == WCon{False{}, awt} : Word(1n+p)}; {==})
        case WCon{True{}, awt}:
          (%Equal.sym(Word(p), Word.or(p, Word.zero(p), awt), awt, mask.zero_or.i1(p, awt)) : {WCon{True{}, _} == WCon{True{}, awt} : Word(1n+p)}; {==})

def Hd.mask.zero_or(a):
  match a:
    case U32{aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Word.zero(32n), aw), aw, mask.zero_or.i1(32n, aw))

# gen2 --ind: a helper lemma (proven)
def mask.and_zero.i1(+n: Nat, +aw: Word(n)) ->
  {Word.and(n, aw, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match aw:
        case WCon{head, tail}:
          match head:
            case False{}:
              %Equal.sym(Word(np), Word.and(np, tail, Word.zero(np)), Word.zero(np), mask.and_zero.i1(np, tail)) :
                {WCon{False{}, _} == WCon{False{}, Word.zero(np)} : Word(1n+np)}
              {==}
            case True{}:
              %Equal.sym(Word(np), Word.and(np, tail, Word.zero(np)), Word.zero(np), mask.and_zero.i1(np, tail)) :
                {WCon{False{}, _} == WCon{False{}, Word.zero(np)} : Word(1n+np)}
              {==}

def Hd.mask.and_zero(a):
  match a:
    case U32{aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, aw, Word.zero(32n)), Word.zero(32n), mask.and_zero.i1(32n, aw))

# gen2 --ind: a helper lemma (proven)
def mask.zero_and.i1(+n: Nat, +aw: Word(n)) ->
  {Word.and(n, Word.zero(n), aw) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match aw:
        case WCon{head, tail}:
          %Equal.sym(Word(np), Word.and(np, Word.zero(np), tail), Word.zero(np), mask.zero_and.i1(np, tail)) :
            {WCon{False{}, _} == WCon{False{}, Word.zero(np)} : Word(1n+np)}
          {==}

def Hd.mask.zero_and(a):
  match a:
    case U32{aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.zero(32n), aw), Word.zero(32n), mask.zero_and.i1(32n, aw))

# Word-level helpers for and_low, shr_low, sub_bit

def mask.wone(+n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, Word.zero(p)}

def mask.wshln(+n: Nat, +w: Word(n), +k: Nat) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+kp:
      Word.shl(n, mask.wshln(n, w, kp))

def mask.wshrn(+n: Nat, +w: Word(n), +k: Nat) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+kp:
      Word.shr(n, mask.wshrn(n, w, kp))

def mask.wshln.u32(+k: Nat) -> {U32.shln(1, k) == U32{mask.wshln(32n, mask.wone(32n), k)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(U32, U32, x => U32.shl(x),
        U32.shln(1, kp), U32{mask.wshln(32n, mask.wone(32n), kp)}, mask.wshln.u32(kp))

def mask.wshrn.u32(+aw: Word(32n), +k: Nat) -> {U32.shrn(U32{aw}, k) == U32{mask.wshrn(32n, aw, k)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(U32, U32, x => U32.shr(x),
        U32.shrn(U32{aw}, kp), U32{mask.wshrn(32n, aw, kp)}, mask.wshrn.u32(aw, kp))

def mask.shl_put_zero(+p: Nat) -> {Word.shl.put(p, False{}, Word.zero(p)) == Word.zero(p) : Word(p)}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Word(q), Word(1n+q), w => WCon{False{}, w},
        Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), mask.shl_put_zero(q))

def mask.shl_put_true_zero(+p: Nat) -> {Word.shl.put(p, True{}, Word.zero(p)) == mask.wone(p) : Word(p)}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Word(q), Word(1n+q), w => WCon{True{}, w},
        Word.shl.put(q, False{}, Word.zero(q)), Word.zero(q), mask.shl_put_zero(q))

def mask.shl_put_false(+p: Nat, +w: Word(p)) -> {Word.shl.put(p, False{}, w) == Word.shl(p, w) : Word(p)}:
  match p:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+q:
      match w:
        case WCon{b, t}:
          {==}

def mask.wpow2_step(+p: Nat, +k: Nat) ->
  {mask.wshln(1n+p, mask.wone(1n+p), 1n+k) == WCon{False{}, mask.wshln(p, mask.wone(p), k)} : Word(1n+p)}:
  match k:
    case 0n:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
        Word.shl.put(p, True{}, Word.zero(p)), mask.wone(p), mask.shl_put_true_zero(p))
    case 1n+kp:
      +e1 = Equal.cong(Word(1n+p), Word(1n+p), w => Word.shl(1n+p, w),
        mask.wshln(1n+p, mask.wone(1n+p), 1n+kp),
        WCon{False{}, mask.wshln(p, mask.wone(p), kp)},
        mask.wpow2_step(p, kp))
      +e2 = Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
        Word.shl.put(p, False{}, mask.wshln(p, mask.wone(p), kp)),
        Word.shl(p, mask.wshln(p, mask.wone(p), kp)),
        mask.shl_put_false(p, mask.wshln(p, mask.wone(p), kp)))
      Equal.trans(Word(1n+p),
        Word.shl(1n+p, mask.wshln(1n+p, mask.wone(1n+p), 1n+kp)),
        Word.shl(1n+p, WCon{False{}, mask.wshln(p, mask.wone(p), kp)}),
        WCon{False{}, Word.shl(p, mask.wshln(p, mask.wone(p), kp))},
        e1, e2)

def mask.cmp_eq_ne_lt(-G: Type, +e: {EQ{} == LT{} : Cmp}) -> G:
  K.bool.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, e))

def mask.cmp_gt_ne_lt(-G: Type, +e: {GT{} == LT{} : Cmp}) -> G:
  K.bool.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, e))

def mask.cmp_lt_ne_eq(-G: Type, +e: {LT{} == EQ{} : Cmp}) -> G:
  K.bool.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, e))

def mask.cmp_gt_ne_eq(-G: Type, +e: {GT{} == EQ{} : Cmp}) -> G:
  K.bool.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, e))

def mask.cmp_zero_not_lt.step(+r: Cmp, +ab: Bool, +ih: {Cmp.is_lt(r) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(ab, False{}, r)) == False{} : Bool}:
  match r:
    case LT{}:
      K.bool.tf({Cmp.is_lt(Word.cmp.fin(ab, False{}, LT{})) == False{} : Bool}, ih)
    case EQ{}:
      match ab:
        case False{}:
          {==}
        case True{}:
          {==}
    case GT{}:
      {==}

def mask.cmp_zero_not_lt(+n: Nat, +a: Word(n)) -> {Cmp.is_lt(Word.cmp(n, a, Word.zero(n))) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a:
        case WCon{ab, at}:
          mask.cmp_zero_not_lt.step(Word.cmp(p, at, Word.zero(p)), ab, mask.cmp_zero_not_lt(p, at))

def mask.cmp_zero_eq.ab(+r: Cmp, +ab: Bool, +e: {Word.cmp.fin(ab, False{}, r) == EQ{} : Cmp}) -> {ab == False{} : Bool}:
  match r:
    case LT{}:
      mask.cmp_lt_ne_eq({ab == False{} : Bool}, e)
    case EQ{}:
      match ab:
        case False{}:
          {==}
        case True{}:
          mask.cmp_gt_ne_eq({True{} == False{} : Bool}, e)
    case GT{}:
      mask.cmp_gt_ne_eq({ab == False{} : Bool}, e)

def mask.cmp_zero_eq.r(+r: Cmp, +ab: Bool, +e: {Word.cmp.fin(ab, False{}, r) == EQ{} : Cmp}) -> {r == EQ{} : Cmp}:
  match r:
    case LT{}:
      mask.cmp_lt_ne_eq({LT{} == EQ{} : Cmp}, e)
    case EQ{}:
      {==}
    case GT{}:
      mask.cmp_gt_ne_eq({GT{} == EQ{} : Cmp}, e)

def mask.cmp_zero_eq(+n: Nat, +a: Word(n), +e: {Word.cmp(n, a, Word.zero(n)) == EQ{} : Cmp}) -> {a == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{ab, at}:
          +eab = mask.cmp_zero_eq.ab(Word.cmp(p, at, Word.zero(p)), ab, e)
          +er = mask.cmp_zero_eq.r(Word.cmp(p, at, Word.zero(p)), ab, e)
          +eat = mask.cmp_zero_eq(p, at, er)
          %Equal.sym(Bool, ab, False{}, eab) : {WCon{_, at} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, at, Word.zero(p), eat)

def mask.cmp_one_lt.ab(+r: Cmp, +ab: Bool, +hn: {Cmp.is_lt(r) == False{} : Bool}, +e: {Word.cmp.fin(ab, True{}, r) == LT{} : Cmp}) ->
  {ab == False{} : Bool}:
  match r:
    case LT{}:
      K.bool.tf({ab == False{} : Bool}, hn)
    case EQ{}:
      match ab:
        case False{}:
          {==}
        case True{}:
          mask.cmp_eq_ne_lt({True{} == False{} : Bool}, e)
    case GT{}:
      mask.cmp_gt_ne_lt({ab == False{} : Bool}, e)

def mask.cmp_one_lt.r(+r: Cmp, +ab: Bool, +hn: {Cmp.is_lt(r) == False{} : Bool}, +e: {Word.cmp.fin(ab, True{}, r) == LT{} : Cmp}) ->
  {r == EQ{} : Cmp}:
  match r:
    case LT{}:
      K.bool.tf({LT{} == EQ{} : Cmp}, hn)
    case EQ{}:
      {==}
    case GT{}:
      mask.cmp_gt_ne_lt({GT{} == EQ{} : Cmp}, e)

def mask.cmp_one_lt(+p: Nat, +ab: Bool, +at: Word(p), +e: {Word.cmp(1n+p, WCon{ab, at}, mask.wone(1n+p)) == LT{} : Cmp}) ->
  {WCon{ab, at} == Word.zero(1n+p) : Word(1n+p)}:
  +hn = mask.cmp_zero_not_lt(p, at)
  +eab = mask.cmp_one_lt.ab(Word.cmp(p, at, Word.zero(p)), ab, hn, e)
  +er = mask.cmp_one_lt.r(Word.cmp(p, at, Word.zero(p)), ab, hn, e)
  +eat = mask.cmp_zero_eq(p, at, er)
  %Equal.sym(Bool, ab, False{}, eab) : {WCon{_, at} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
  Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, at, Word.zero(p), eat)

def mask.cmp_fin_false_lt(+r: Cmp, +ab: Bool, +e: {Word.cmp.fin(ab, False{}, r) == LT{} : Cmp}) -> {r == LT{} : Cmp}:
  match r:
    case LT{}:
      {==}
    case EQ{}:
      match ab:
        case False{}:
          mask.cmp_eq_ne_lt({EQ{} == LT{} : Cmp}, e)
        case True{}:
          mask.cmp_gt_ne_lt({EQ{} == LT{} : Cmp}, e)
    case GT{}:
      mask.cmp_gt_ne_lt({GT{} == LT{} : Cmp}, e)

def mask.cmp_is_lt_eq(+c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.bool.ff({GT{} == LT{} : Cmp}, h)

def mask.wsub_one(+p: Nat, +b: Word(p)) ->
  {Word.sub(1n+p, WCon{False{}, b}, mask.wone(1n+p)) == WCon{True{}, Word.sub(p, b, mask.wone(p))} : Word(1n+p)}:
  match p:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+q:
      match b:
        case WCon{False{}, bt}:
          {==}
        case WCon{True{}, bt}:
          {==}

def mask.and_true_r(+b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def mask.and_low.w(+n: Nat, +a: Word(n), +k: Nat, +h: {Word.cmp(n, a, mask.wshln(n, mask.wone(n), k)) == LT{} : Cmp}) ->
  {Word.and(n, a, Word.sub(n, mask.wshln(n, mask.wone(n), k), mask.wone(n))) == a : Word(n)}:
  match n:
    case 0n:
      mask.cmp_eq_ne_lt({Word.and(0n, a, Word.sub(0n, mask.wshln(0n, mask.wone(0n), k), mask.wone(0n))) == a : Word(0n)}, h)
    case 1n+p:
      match a k:
        case WCon{ab, at} 0n:
          +az = mask.cmp_one_lt(p, ab, at, h)
          %Equal.sym(Word(1n+p), WCon{ab, at}, Word.zero(1n+p), az) :
            {Word.and(1n+p, _, Word.sub(1n+p, mask.wone(1n+p), mask.wone(1n+p))) == _ : Word(1n+p)}
          mask.zero_and.i1(1n+p, Word.sub(1n+p, mask.wone(1n+p), mask.wone(1n+p)))
        case WCon{ab, at} 1n+kp:
          +pw = mask.wpow2_step(p, kp)
          +b = mask.wshln(p, mask.wone(p), kp)
          %Equal.sym(Word(1n+p), mask.wshln(1n+p, mask.wone(1n+p), 1n+kp), WCon{False{}, b}, pw) :
            {Word.and(1n+p, WCon{ab, at}, Word.sub(1n+p, _, mask.wone(1n+p))) == WCon{ab, at} : Word(1n+p)}
          +h1 = Equal.trans(Cmp,
            Word.cmp(1n+p, WCon{ab, at}, WCon{False{}, b}),
            Word.cmp(1n+p, WCon{ab, at}, mask.wshln(1n+p, mask.wone(1n+p), 1n+kp)),
            LT{},
            Equal.cong(Word(1n+p), Cmp, w => Word.cmp(1n+p, WCon{ab, at}, w),
              WCon{False{}, b}, mask.wshln(1n+p, mask.wone(1n+p), 1n+kp),
              Equal.sym(Word(1n+p), mask.wshln(1n+p, mask.wone(1n+p), 1n+kp), WCon{False{}, b}, pw)),
            h)
          +ht = mask.cmp_fin_false_lt(Word.cmp(p, at, b), ab, h1)
          +ih = mask.and_low.w(p, at, kp, ht)
          %Equal.sym(Word(1n+p), Word.sub(1n+p, WCon{False{}, b}, mask.wone(1n+p)), WCon{True{}, Word.sub(p, b, mask.wone(p))}, mask.wsub_one(p, b)) :
            {Word.and(1n+p, WCon{ab, at}, _) == WCon{ab, at} : Word(1n+p)}
          %Equal.sym(Bool, Bool.and(ab, True{}), ab, mask.and_true_r(ab)) :
            {WCon{_, Word.and(p, at, Word.sub(p, b, mask.wone(p)))} == WCon{ab, at} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{ab, w},
            Word.and(p, at, Word.sub(p, b, mask.wone(p))), at, ih)

def Hd.mask.and_low(a, k, h):
  match a:
    case U32{aw}:
      +pk = mask.wshln.u32(k)
      +h1 = mask.cmp_is_lt_eq(U32.cmp(U32{aw}, U32.shln(1, k)), h)
      +h2 = Equal.trans(Cmp,
        Word.cmp(32n, aw, mask.wshln(32n, mask.wone(32n), k)),
        U32.cmp(U32{aw}, U32.shln(1, k)),
        LT{},
        Equal.cong(U32, Cmp, x => U32.cmp(U32{aw}, x),
          U32{mask.wshln(32n, mask.wone(32n), k)}, U32.shln(1, k),
          Equal.sym(U32, U32.shln(1, k), U32{mask.wshln(32n, mask.wone(32n), k)}, pk)),
        h1)
      %Equal.sym(U32, U32.shln(1, k), U32{mask.wshln(32n, mask.wone(32n), k)}, pk) :
        {U32.and(U32{aw}, U32.sub(_, 1)) == U32{aw} : U32}
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, aw, Word.sub(32n, mask.wshln(32n, mask.wone(32n), k), mask.wone(32n))),
        aw, mask.and_low.w(32n, aw, k, h2))

def mask.shr_pad_zero(+p: Nat) -> {Word.shr.pad(p, Word.zero(p)) == Word.zero(1n+p) : Word(1n+p)}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Word(1n+q), Word(2n+q), w => WCon{False{}, w},
        Word.shr.pad(q, Word.zero(q)), Word.zero(1n+q), mask.shr_pad_zero(q))

def mask.shr_pad_shr(+p: Nat, +w: Word(p)) ->
  {Word.shr(1n+p, Word.shr.pad(p, w)) == Word.shr.pad(p, Word.shr(p, w)) : Word(1n+p)}:
  match p:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+q:
      match w:
        case WCon{b, t}:
          {==}

def mask.wshrn_pad(+p: Nat, +w: Word(p), +k: Nat) ->
  {mask.wshrn(1n+p, Word.shr.pad(p, w), k) == Word.shr.pad(p, mask.wshrn(p, w, k)) : Word(1n+p)}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      +e1 = Equal.cong(Word(1n+p), Word(1n+p), x => Word.shr(1n+p, x),
        mask.wshrn(1n+p, Word.shr.pad(p, w), kp),
        Word.shr.pad(p, mask.wshrn(p, w, kp)),
        mask.wshrn_pad(p, w, kp))
      Equal.trans(Word(1n+p),
        Word.shr(1n+p, mask.wshrn(1n+p, Word.shr.pad(p, w), kp)),
        Word.shr(1n+p, Word.shr.pad(p, mask.wshrn(p, w, kp))),
        Word.shr.pad(p, Word.shr(p, mask.wshrn(p, w, kp))),
        e1, mask.shr_pad_shr(p, mask.wshrn(p, w, kp)))

def mask.wshrn_shr(+n: Nat, +w: Word(n), +k: Nat) ->
  {mask.wshrn(n, Word.shr(n, w), k) == Word.shr(n, mask.wshrn(n, w, k)) : Word(n)}:
  match k:
    case 0n:
      {==}
    case 1n+kp:
      Equal.cong(Word(n), Word(n), x => Word.shr(n, x),
        mask.wshrn(n, Word.shr(n, w), kp), Word.shr(n, mask.wshrn(n, w, kp)), mask.wshrn_shr(n, w, kp))

def mask.shr_low.w(+n: Nat, +a: Word(n), +k: Nat, +h: {Word.cmp(n, a, mask.wshln(n, mask.wone(n), k)) == LT{} : Cmp}) ->
  {mask.wshrn(n, a, k) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      mask.cmp_eq_ne_lt({mask.wshrn(0n, a, k) == Word.zero(0n) : Word(0n)}, h)
    case 1n+p:
      match a k:
        case WCon{ab, at} 0n:
          mask.cmp_one_lt(p, ab, at, h)
        case WCon{ab, at} 1n+kp:
          +pw = mask.wpow2_step(p, kp)
          +b = mask.wshln(p, mask.wone(p), kp)
          +h1 = Equal.trans(Cmp,
            Word.cmp(1n+p, WCon{ab, at}, WCon{False{}, b}),
            Word.cmp(1n+p, WCon{ab, at}, mask.wshln(1n+p, mask.wone(1n+p), 1n+kp)),
            LT{},
            Equal.cong(Word(1n+p), Cmp, w => Word.cmp(1n+p, WCon{ab, at}, w),
              WCon{False{}, b}, mask.wshln(1n+p, mask.wone(1n+p), 1n+kp),
              Equal.sym(Word(1n+p), mask.wshln(1n+p, mask.wone(1n+p), 1n+kp), WCon{False{}, b}, pw)),
            h)
          +ht = mask.cmp_fin_false_lt(Word.cmp(p, at, b), ab, h1)
          +ih = mask.shr_low.w(p, at, kp, ht)
          +e1 = Equal.sym(Word(1n+p), mask.wshrn(1n+p, Word.shr.pad(p, at), kp), Word.shr(1n+p, mask.wshrn(1n+p, WCon{ab, at}, kp)), mask.wshrn_shr(1n+p, WCon{ab, at}, kp))
          +e2 = mask.wshrn_pad(p, at, kp)
          +e3 = Equal.cong(Word(p), Word(1n+p), w => Word.shr.pad(p, w), mask.wshrn(p, at, kp), Word.zero(p), ih)
          +e4 = mask.shr_pad_zero(p)
          Equal.trans(Word(1n+p),
            Word.shr(1n+p, mask.wshrn(1n+p, WCon{ab, at}, kp)),
            mask.wshrn(1n+p, Word.shr.pad(p, at), kp),
            Word.zero(1n+p),
            e1,
            Equal.trans(Word(1n+p),
              mask.wshrn(1n+p, Word.shr.pad(p, at), kp),
              Word.shr.pad(p, mask.wshrn(p, at, kp)),
              Word.zero(1n+p),
              e2,
              Equal.trans(Word(1n+p),
                Word.shr.pad(p, mask.wshrn(p, at, kp)),
                Word.shr.pad(p, Word.zero(p)),
                Word.zero(1n+p),
                e3, e4)))

def Hd.mask.shr_low(a, k, h):
  match a:
    case U32{aw}:
      +pk = mask.wshln.u32(k)
      +h1 = mask.cmp_is_lt_eq(U32.cmp(U32{aw}, U32.shln(1, k)), h)
      +h2 = Equal.trans(Cmp,
        Word.cmp(32n, aw, mask.wshln(32n, mask.wone(32n), k)),
        U32.cmp(U32{aw}, U32.shln(1, k)),
        LT{},
        Equal.cong(U32, Cmp, x => U32.cmp(U32{aw}, x),
          U32{mask.wshln(32n, mask.wone(32n), k)}, U32.shln(1, k),
          Equal.sym(U32, U32.shln(1, k), U32{mask.wshln(32n, mask.wone(32n), k)}, pk)),
        h1)
      Equal.trans(U32,
        U32.shrn(U32{aw}, k),
        U32{mask.wshrn(32n, aw, k)},
        0,
        mask.wshrn.u32(aw, k),
        Equal.cong(Word(32n), U32, w => U32{w},
          mask.wshrn(32n, aw, k), Word.zero(32n), mask.shr_low.w(32n, aw, k, h2)))

def mask.u32_data(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def mask.sub_bit.w(+n: Nat, +hw: Word(n), +bw: Word(n), +e: {Word.and(n, hw, bw) == bw : Word(n)}) ->
  {Word.adc(n, hw, bw, True{}, True{}) == Word.and(n, hw, Word.not(n, bw)) : Word(n)}:
  match n:
    case 0n:
      match hw bw:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match hw bw:
        case WCon{False{}, ht} WCon{False{}, bt}:
          +et = Equal.cong(Word(1n+p), Word(p), w => mask.wtail(p, w),
            WCon{False{}, Word.and(p, ht, bt)}, WCon{False{}, bt}, e)
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ht, bt, True{}, True{}), Word.and(p, ht, Word.not(p, bt)), mask.sub_bit.w(p, ht, bt, et))
        case WCon{False{}, ht} WCon{True{}, bt}:
          +eb = Equal.cong(Word(1n+p), Bool, w => mask.whead(p, w),
            WCon{False{}, Word.and(p, ht, bt)}, WCon{True{}, bt}, e)
          K.bool.ff({Word.adc(1n+p, WCon{False{}, ht}, WCon{True{}, bt}, True{}, True{}) ==
            Word.and(1n+p, WCon{False{}, ht}, Word.not(1n+p, WCon{True{}, bt})) : Word(1n+p)}, eb)
        case WCon{True{}, ht} WCon{False{}, bt}:
          +et = Equal.cong(Word(1n+p), Word(p), w => mask.wtail(p, w),
            WCon{False{}, Word.and(p, ht, bt)}, WCon{False{}, bt}, e)
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w},
            Word.adc(p, ht, bt, True{}, True{}), Word.and(p, ht, Word.not(p, bt)), mask.sub_bit.w(p, ht, bt, et))
        case WCon{True{}, ht} WCon{True{}, bt}:
          +et = Equal.cong(Word(1n+p), Word(p), w => mask.wtail(p, w),
            WCon{True{}, Word.and(p, ht, bt)}, WCon{True{}, bt}, e)
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w},
            Word.adc(p, ht, bt, True{}, True{}), Word.and(p, ht, Word.not(p, bt)), mask.sub_bit.w(p, ht, bt, et))

def Hd.mask.sub_bit(h, b, e):
  match h b:
    case U32{hw} U32{bw}:
      +ew = Equal.cong(U32, Word(32n), x => mask.u32_data(x), U32.and(U32{hw}, U32{bw}), U32{bw}, e)
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.adc(32n, hw, bw, True{}, True{}), Word.and(32n, hw, Word.not(32n, bw)),
        mask.sub_bit.w(32n, hw, bw, ew))

# Proofs of hd.*_of from the mask laws

def hd.shln_zero(+n: Nat) -> {U32.shln(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, x => U32.shl(x), U32.shln(0, p), 0, hd.shln_zero(p))

def hd.and_shl_zero(+a: U32, +n: Nat, +m: U32, +ez: {U32.shrn(m, n) == 0 : U32}) ->
  {U32.and(U32.shln(a, n), m) == 0 : U32}:
  +e1 = Hd.mask.and_shl(a, n, m)
  +e2 = Equal.cong(U32, U32, x => U32.shln(U32.and(a, x), n), U32.shrn(m, n), 0, ez)
  +e3 = Equal.cong(U32, U32, x => U32.shln(x, n), U32.and(a, 0), 0, Hd.mask.and_zero(a))
  +e4 = hd.shln_zero(n)
  Equal.trans(U32, U32.and(U32.shln(a, n), m), U32.shln(U32.and(a, U32.shrn(m, n)), n), 0,
    e1,
    Equal.trans(U32, U32.shln(U32.and(a, U32.shrn(m, n)), n), U32.shln(U32.and(a, 0), n), 0,
      e2, Equal.trans(U32, U32.shln(U32.and(a, 0), n), U32.shln(0, n), 0, e3, e4)))

def hd.shrn_zero(+n: Nat) -> {U32.shrn(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(0, p), 0, hd.shrn_zero(p))

def hd.and_sub_zero(+fl: U32, +m: U32, +hfl: {U32.and(fl, 4294959359) == 0 : U32}, +hm: {U32.and(4294959359, m) == m : U32}) ->
  {U32.and(fl, m) == 0 : U32}:
  %hm : {U32.and(fl, _) == 0 : U32}
  %Hd.mask.and_and(fl, 4294959359, m) : {_ == 0 : U32}
  %Equal.sym(U32, U32.and(fl, 4294959359), 0, hfl) : {U32.and(_, m) == 0 : U32}
  Hd.mask.zero_and(m)

def hd.and_header(+t: U32, +q: U32, +fl: U32, +fv: U32, +m: U32) ->
  {U32.and(Mc.Img.header(t, q, fl, fv), m) ==
    U32.or(U32.or(U32.or(U32.and(t, m), U32.and(U32.shln(q, 6n), m)), U32.and(fl, m)), U32.and(U32.shln(fv, 13n), m)) : U32}:
  +e1 = Hd.mask.and_or(U32.or(U32.or(t, U32.shln(q, 6n)), fl), U32.shln(fv, 13n), m)
  +e2 = Equal.cong(U32, U32, x => U32.or(x, U32.and(U32.shln(fv, 13n), m)),
    U32.and(U32.or(U32.or(t, U32.shln(q, 6n)), fl), m),
    U32.or(U32.and(U32.or(t, U32.shln(q, 6n)), m), U32.and(fl, m)),
    Hd.mask.and_or(U32.or(t, U32.shln(q, 6n)), fl, m))
  +e3 = Equal.cong(U32, U32, x => U32.or(U32.or(x, U32.and(fl, m)), U32.and(U32.shln(fv, 13n), m)),
    U32.and(U32.or(t, U32.shln(q, 6n)), m),
    U32.or(U32.and(t, m), U32.and(U32.shln(q, 6n), m)),
    Hd.mask.and_or(t, U32.shln(q, 6n), m))
  Equal.trans(U32,
    U32.and(Mc.Img.header(t, q, fl, fv), m),
    U32.or(U32.and(U32.or(U32.or(t, U32.shln(q, 6n)), fl), m), U32.and(U32.shln(fv, 13n), m)),
    U32.or(U32.or(U32.or(U32.and(t, m), U32.and(U32.shln(q, 6n), m)), U32.and(fl, m)), U32.and(U32.shln(fv, 13n), m)),
    e1,
    Equal.trans(U32,
      U32.or(U32.and(U32.or(U32.or(t, U32.shln(q, 6n)), fl), m), U32.and(U32.shln(fv, 13n), m)),
      U32.or(U32.or(U32.and(U32.or(t, U32.shln(q, 6n)), m), U32.and(fl, m)), U32.and(U32.shln(fv, 13n), m)),
      U32.or(U32.or(U32.or(U32.and(t, m), U32.and(U32.shln(q, 6n), m)), U32.and(fl, m)), U32.and(U32.shln(fv, 13n), m)),
      e2, e3))

def hd.shrn_header(+t: U32, +q: U32, +fl: U32, +fv: U32, +n: Nat) ->
  {U32.shrn(Mc.Img.header(t, q, fl, fv), n) ==
    U32.or(U32.or(U32.or(U32.shrn(t, n), U32.shrn(U32.shln(q, 6n), n)), U32.shrn(fl, n)), U32.shrn(U32.shln(fv, 13n), n)) : U32}:
  +e1 = Hd.mask.shr_or(U32.or(U32.or(t, U32.shln(q, 6n)), fl), U32.shln(fv, 13n), n)
  +e2 = Equal.cong(U32, U32, x => U32.or(x, U32.shrn(U32.shln(fv, 13n), n)),
    U32.shrn(U32.or(U32.or(t, U32.shln(q, 6n)), fl), n),
    U32.or(U32.shrn(U32.or(t, U32.shln(q, 6n)), n), U32.shrn(fl, n)),
    Hd.mask.shr_or(U32.or(t, U32.shln(q, 6n)), fl, n))
  +e3 = Equal.cong(U32, U32, x => U32.or(U32.or(x, U32.shrn(fl, n)), U32.shrn(U32.shln(fv, 13n), n)),
    U32.shrn(U32.or(t, U32.shln(q, 6n)), n),
    U32.or(U32.shrn(t, n), U32.shrn(U32.shln(q, 6n), n)),
    Hd.mask.shr_or(t, U32.shln(q, 6n), n))
  Equal.trans(U32,
    U32.shrn(Mc.Img.header(t, q, fl, fv), n),
    U32.or(U32.shrn(U32.or(U32.or(t, U32.shln(q, 6n)), fl), n), U32.shrn(U32.shln(fv, 13n), n)),
    U32.or(U32.or(U32.or(U32.shrn(t, n), U32.shrn(U32.shln(q, 6n), n)), U32.shrn(fl, n)), U32.shrn(U32.shln(fv, 13n), n)),
    e1,
    Equal.trans(U32,
      U32.or(U32.shrn(U32.or(U32.or(t, U32.shln(q, 6n)), fl), n), U32.shrn(U32.shln(fv, 13n), n)),
      U32.or(U32.or(U32.shrn(U32.or(t, U32.shln(q, 6n)), n), U32.shrn(fl, n)), U32.shrn(U32.shln(fv, 13n), n)),
      U32.or(U32.or(U32.or(U32.shrn(t, n), U32.shrn(U32.shln(q, 6n), n)), U32.shrn(fl, n)), U32.shrn(U32.shln(fv, 13n), n)),
      e2, e3))

def hd.shrn_and_mask(+a: U32, +n: Nat) ->
  {U32.and(U32.shrn(a, n), U32.shrn(4294967295, n)) == U32.shrn(a, n) : U32}:
  %Hd.mask.shr_and(a, 4294967295, n) : {_ == U32.shrn(a, n) : U32}
  Equal.cong(U32, U32, x => U32.shrn(x, n), U32.and(a, 4294967295), a, mask.and_all(a))

def hd.nat_add_zero(+m: Nat) -> {Nat.add(m, 0n) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, hd.nat_add_zero(p))

def hd.nat_add_succ(+m: Nat, +n: Nat) -> {Nat.add(m, 1n+n) == 1n+Nat.add(m, n) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+n), 1n+Nat.add(p, n), hd.nat_add_succ(p, n))

def hd.shrn_add(+a: U32, +m: Nat, +n: Nat) ->
  {U32.shrn(U32.shrn(a, m), n) == U32.shrn(a, Nat.add(m, n)) : U32}:
  match n:
    case 0n:
      Equal.cong(Nat, U32, k => U32.shrn(a, k), m, Nat.add(m, 0n), Equal.sym(Nat, Nat.add(m, 0n), m, hd.nat_add_zero(m)))
    case 1n+p:
      +e1 = Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32.shrn(a, m), p), U32.shrn(a, Nat.add(m, p)), hd.shrn_add(a, m, p))
      +e2 = Equal.cong(Nat, U32, k => U32.shrn(a, k), 1n+Nat.add(m, p), Nat.add(m, 1n+p), Equal.sym(Nat, Nat.add(m, 1n+p), 1n+Nat.add(m, p), hd.nat_add_succ(m, p)))
      Equal.trans(U32, U32.shr(U32.shrn(U32.shrn(a, m), p)), U32.shr(U32.shrn(a, Nat.add(m, p))), U32.shrn(a, Nat.add(m, 1n+p)), e1, e2)

def hd.cmp_is_eq(+c: Cmp, +h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.bool.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.bool.ff({GT{} == EQ{} : Cmp}, h)

def hd.cmp_fin_eq.b(+r: Cmp, +ab: Bool, +bb: Bool, +e: {Word.cmp.fin(ab, bb, r) == EQ{} : Cmp}) -> {ab == bb : Bool}:
  match r:
    case LT{}:
      mask.cmp_lt_ne_eq({ab == bb : Bool}, e)
    case EQ{}:
      match ab bb:
        case False{} False{}:
          {==}
        case False{} True{}:
          mask.cmp_lt_ne_eq({False{} == True{} : Bool}, e)
        case True{} False{}:
          mask.cmp_gt_ne_eq({True{} == False{} : Bool}, e)
        case True{} True{}:
          {==}
    case GT{}:
      mask.cmp_gt_ne_eq({ab == bb : Bool}, e)

def hd.cmp_fin_eq.r(+r: Cmp, +ab: Bool, +bb: Bool, +e: {Word.cmp.fin(ab, bb, r) == EQ{} : Cmp}) -> {r == EQ{} : Cmp}:
  match r:
    case LT{}:
      mask.cmp_lt_ne_eq({LT{} == EQ{} : Cmp}, e)
    case EQ{}:
      {==}
    case GT{}:
      mask.cmp_gt_ne_eq({GT{} == EQ{} : Cmp}, e)

def hd.word_cmp_eq(+n: Nat, +a: Word(n), +b: Word(n), +e: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          +eb = hd.cmp_fin_eq.b(Word.cmp(p, at, bt), ab, bb, e)
          +er = hd.cmp_fin_eq.r(Word.cmp(p, at, bt), ab, bb, e)
          +et = hd.word_cmp_eq(p, at, bt, er)
          %Equal.sym(Bool, ab, bb, eb) : {WCon{_, at} == WCon{bb, bt} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{bb, w}, at, bt, et)

def hd.u32_is_eq_true(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, hd.word_cmp_eq(32n, aw, bw, hd.cmp_is_eq(Word.cmp(32n, aw, bw), h)))

def hd.and_l(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, h)

def hd.and_r(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, h)

def hd.fits_t(+t: U32, +q: U32, +fl: U32, +fv: U32, +h: {Hd.Hd.fits(t, q, fl, fv) == True{} : Bool}) ->
  {U32.is_lt(t, 64) == True{} : Bool}:
  hd.and_l(U32.is_lt(t, 64), U32.is_lt(q, 4),
    hd.and_l(U32.is_lt(t, 64) && U32.is_lt(q, 4), U32.is_eq(U32.and(fl, 4294959359), 0),
      hd.and_l(U32.is_lt(t, 64) && U32.is_lt(q, 4) && U32.is_eq(U32.and(fl, 4294959359), 0), U32.is_lt(fv, 524288), h)))

def hd.fits_q(+t: U32, +q: U32, +fl: U32, +fv: U32, +h: {Hd.Hd.fits(t, q, fl, fv) == True{} : Bool}) ->
  {U32.is_lt(q, 4) == True{} : Bool}:
  hd.and_r(U32.is_lt(t, 64), U32.is_lt(q, 4),
    hd.and_l(U32.is_lt(t, 64) && U32.is_lt(q, 4), U32.is_eq(U32.and(fl, 4294959359), 0),
      hd.and_l(U32.is_lt(t, 64) && U32.is_lt(q, 4) && U32.is_eq(U32.and(fl, 4294959359), 0), U32.is_lt(fv, 524288), h)))

def hd.fits_fl(+t: U32, +q: U32, +fl: U32, +fv: U32, +h: {Hd.Hd.fits(t, q, fl, fv) == True{} : Bool}) ->
  {U32.and(fl, 4294959359) == 0 : U32}:
  hd.u32_is_eq_true(U32.and(fl, 4294959359), 0,
    hd.and_r(U32.is_lt(t, 64) && U32.is_lt(q, 4), U32.is_eq(U32.and(fl, 4294959359), 0),
      hd.and_l(U32.is_lt(t, 64) && U32.is_lt(q, 4) && U32.is_eq(U32.and(fl, 4294959359), 0), U32.is_lt(fv, 524288), h)))

def hd.fits_fv(+t: U32, +q: U32, +fl: U32, +fv: U32, +h: {Hd.Hd.fits(t, q, fl, fv) == True{} : Bool}) ->
  {U32.is_lt(fv, 524288) == True{} : Bool}:
  hd.and_r(U32.is_lt(t, 64) && U32.is_lt(q, 4) && U32.is_eq(U32.and(fl, 4294959359), 0), U32.is_lt(fv, 524288), h)

def Hd.hd.tag_of(t, q, fl, fv, h):
  +ht = hd.fits_t(t, q, fl, fv, h)
  +hfl = hd.fits_fl(t, q, fl, fv, h)
  %Equal.sym(U32, U32.and(Mc.Img.header(t, q, fl, fv), 63),
    U32.or(U32.or(U32.or(U32.and(t, 63), U32.and(U32.shln(q, 6n), 63)), U32.and(fl, 63)), U32.and(U32.shln(fv, 13n), 63)),
    hd.and_header(t, q, fl, fv, 63)) : {_ == t : U32}
  %Equal.sym(U32, U32.and(t, 63), t, Hd.mask.and_low(t, 6n, ht)) :
    {U32.or(U32.or(U32.or(_, U32.and(U32.shln(q, 6n), 63)), U32.and(fl, 63)), U32.and(U32.shln(fv, 13n), 63)) == t : U32}
  %Equal.sym(U32, U32.and(U32.shln(q, 6n), 63), 0, hd.and_shl_zero(q, 6n, 63, {==})) :
    {U32.or(U32.or(U32.or(t, _), U32.and(fl, 63)), U32.and(U32.shln(fv, 13n), 63)) == t : U32}
  %Equal.sym(U32, U32.and(fl, 63), 0, hd.and_sub_zero(fl, 63, hfl, {==})) :
    {U32.or(U32.or(U32.or(t, 0), _), U32.and(U32.shln(fv, 13n), 63)) == t : U32}
  %Equal.sym(U32, U32.and(U32.shln(fv, 13n), 63), 0, hd.and_shl_zero(fv, 13n, 63, {==})) :
    {U32.or(U32.or(U32.or(t, 0), 0), _) == t : U32}
  %Equal.sym(U32, U32.or(t, 0), t, Hd.mask.or_zero(t)) : {U32.or(U32.or(_, 0), 0) == t : U32}
  %Equal.sym(U32, U32.or(t, 0), t, Hd.mask.or_zero(t)) : {U32.or(_, 0) == t : U32}
  Hd.mask.or_zero(t)

def Hd.hd.q_of(t, q, fl, fv, h):
  +ht = hd.fits_t(t, q, fl, fv, h)
  +hq = hd.fits_q(t, q, fl, fv, h)
  +hfl = hd.fits_fl(t, q, fl, fv, h)
  +et = Hd.mask.shr_low(t, 6n, ht)
  +eq1 = Hd.mask.shr_shl(q, 6n)
  +eq2 = Equal.trans(U32, U32.and(U32.and(q, 67108863), 3), U32.and(q, 3), q,
    Hd.mask.and_and(q, 67108863, 3), Hd.mask.and_low(q, 2n, hq))
  +efl = Equal.trans(U32, U32.and(U32.shrn(fl, 6n), 3), U32.shrn(U32.and(fl, 192), 6n), 0,
    Equal.sym(U32, U32.shrn(U32.and(fl, 192), 6n), U32.and(U32.shrn(fl, 6n), 3), Hd.mask.shr_and(fl, 192, 6n)),
    Equal.trans(U32, U32.shrn(U32.and(fl, 192), 6n), U32.shrn(0, 6n), 0,
      Equal.cong(U32, U32, x => U32.shrn(x, 6n), U32.and(fl, 192), 0, hd.and_sub_zero(fl, 192, hfl, {==})),
      {==}))
  +efv = Equal.trans(U32, U32.and(U32.shrn(U32.shln(fv, 13n), 6n), 3), U32.shrn(U32.and(U32.shln(fv, 13n), 192), 6n), 0,
    Equal.sym(U32, U32.shrn(U32.and(U32.shln(fv, 13n), 192), 6n), U32.and(U32.shrn(U32.shln(fv, 13n), 6n), 3),
      Hd.mask.shr_and(U32.shln(fv, 13n), 192, 6n)),
    Equal.trans(U32, U32.shrn(U32.and(U32.shln(fv, 13n), 192), 6n), U32.shrn(0, 6n), 0,
      Equal.cong(U32, U32, x => U32.shrn(x, 6n), U32.and(U32.shln(fv, 13n), 192), 0, hd.and_shl_zero(fv, 13n, 192, {==})),
      {==}))
  %Equal.sym(U32, U32.shrn(Mc.Img.header(t, q, fl, fv), 6n),
    U32.or(U32.or(U32.or(U32.shrn(t, 6n), U32.shrn(U32.shln(q, 6n), 6n)), U32.shrn(fl, 6n)), U32.shrn(U32.shln(fv, 13n), 6n)),
    hd.shrn_header(t, q, fl, fv, 6n)) : {U32.and(_, 3) == q : U32}
  %Equal.sym(U32, U32.shrn(t, 6n), 0, et) :
    {U32.and(U32.or(U32.or(U32.or(_, U32.shrn(U32.shln(q, 6n), 6n)), U32.shrn(fl, 6n)), U32.shrn(U32.shln(fv, 13n), 6n)), 3) == q : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(U32.shln(q, 6n), 6n)), U32.shrn(U32.shln(q, 6n), 6n), Hd.mask.zero_or(U32.shrn(U32.shln(q, 6n), 6n))) :
    {U32.and(U32.or(U32.or(_, U32.shrn(fl, 6n)), U32.shrn(U32.shln(fv, 13n), 6n)), 3) == q : U32}
  %Equal.sym(U32, U32.and(U32.or(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), U32.shrn(U32.shln(fv, 13n), 6n)), 3),
    U32.or(U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3), U32.and(U32.shrn(U32.shln(fv, 13n), 6n), 3)),
    Hd.mask.and_or(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), U32.shrn(U32.shln(fv, 13n), 6n), 3)) : {_ == q : U32}
  %Equal.sym(U32, U32.and(U32.shrn(U32.shln(fv, 13n), 6n), 3), 0, efv) :
    {U32.or(U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3), _) == q : U32}
  %Equal.sym(U32, U32.or(U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3), 0),
    U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3),
    Hd.mask.or_zero(U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3))) : {_ == q : U32}
  %Equal.sym(U32, U32.and(U32.or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n)), 3),
    U32.or(U32.and(U32.shrn(U32.shln(q, 6n), 6n), 3), U32.and(U32.shrn(fl, 6n), 3)),
    Hd.mask.and_or(U32.shrn(U32.shln(q, 6n), 6n), U32.shrn(fl, 6n), 3)) : {_ == q : U32}
  %Equal.sym(U32, U32.and(U32.shrn(fl, 6n), 3), 0, efl) :
    {U32.or(U32.and(U32.shrn(U32.shln(q, 6n), 6n), 3), _) == q : U32}
  %Equal.sym(U32, U32.or(U32.and(U32.shrn(U32.shln(q, 6n), 6n), 3), 0), U32.and(U32.shrn(U32.shln(q, 6n), 6n), 3),
    Hd.mask.or_zero(U32.and(U32.shrn(U32.shln(q, 6n), 6n), 3))) : {_ == q : U32}
  %Equal.sym(U32, U32.shrn(U32.shln(q, 6n), 6n), U32.and(q, 67108863), eq1) : {U32.and(_, 3) == q : U32}
  eq2

def Hd.hd.fv_of(t, q, fl, fv, h):
  +ht = hd.fits_t(t, q, fl, fv, h)
  +hq = hd.fits_q(t, q, fl, fv, h)
  +hfl = hd.fits_fl(t, q, fl, fv, h)
  +hfv = hd.fits_fv(t, q, fl, fv, h)
  +et = Equal.trans(U32, U32.shrn(t, 13n), U32.shrn(U32.shrn(t, 6n), 7n), 0,
    Equal.sym(U32, U32.shrn(U32.shrn(t, 6n), 7n), U32.shrn(t, 13n), hd.shrn_add(t, 6n, 7n)),
    Equal.trans(U32, U32.shrn(U32.shrn(t, 6n), 7n), U32.shrn(0, 7n), 0,
      Equal.cong(U32, U32, x => U32.shrn(x, 7n), U32.shrn(t, 6n), 0, Hd.mask.shr_low(t, 6n, ht)),
      {==}))
  +eq = Equal.trans(U32, U32.shrn(U32.shln(q, 6n), 13n), U32.shrn(U32.shrn(U32.shln(q, 6n), 6n), 7n), 0,
    Equal.sym(U32, U32.shrn(U32.shrn(U32.shln(q, 6n), 6n), 7n), U32.shrn(U32.shln(q, 6n), 13n), hd.shrn_add(U32.shln(q, 6n), 6n, 7n)),
    Equal.trans(U32, U32.shrn(U32.shrn(U32.shln(q, 6n), 6n), 7n), U32.shrn(U32.and(q, 67108863), 7n), 0,
      Equal.cong(U32, U32, x => U32.shrn(x, 7n), U32.shrn(U32.shln(q, 6n), 6n), U32.and(q, 67108863), Hd.mask.shr_shl(q, 6n)),
      Equal.trans(U32, U32.shrn(U32.and(q, 67108863), 7n), U32.and(U32.shrn(q, 7n), U32.shrn(67108863, 7n)), 0,
        Hd.mask.shr_and(q, 67108863, 7n),
        Equal.trans(U32, U32.and(U32.shrn(q, 7n), U32.shrn(67108863, 7n)), U32.and(0, U32.shrn(67108863, 7n)), 0,
          Equal.cong(U32, U32, x => U32.and(x, U32.shrn(67108863, 7n)), U32.shrn(q, 7n), 0,
            Equal.trans(U32, U32.shrn(q, 7n), U32.shrn(U32.shrn(q, 2n), 5n), 0,
              Equal.sym(U32, U32.shrn(U32.shrn(q, 2n), 5n), U32.shrn(q, 7n), hd.shrn_add(q, 2n, 5n)),
              Equal.trans(U32, U32.shrn(U32.shrn(q, 2n), 5n), U32.shrn(0, 5n), 0,
                Equal.cong(U32, U32, x => U32.shrn(x, 5n), U32.shrn(q, 2n), 0, Hd.mask.shr_low(q, 2n, hq)),
                {==}))),
          Hd.mask.zero_and(U32.shrn(67108863, 7n))))))
  +efl = Equal.trans(U32, U32.shrn(fl, 13n), U32.and(U32.shrn(fl, 13n), 524287), 0,
    Equal.sym(U32, U32.and(U32.shrn(fl, 13n), 524287), U32.shrn(fl, 13n), hd.shrn_and_mask(fl, 13n)),
    Equal.trans(U32, U32.and(U32.shrn(fl, 13n), 524287), U32.shrn(U32.and(fl, 4294959359), 13n), 0,
      Equal.sym(U32, U32.shrn(U32.and(fl, 4294959359), 13n), U32.and(U32.shrn(fl, 13n), 524287), Hd.mask.shr_and(fl, 4294959359, 13n)),
      Equal.trans(U32, U32.shrn(U32.and(fl, 4294959359), 13n), U32.shrn(0, 13n), 0,
        Equal.cong(U32, U32, x => U32.shrn(x, 13n), U32.and(fl, 4294959359), 0, hfl),
        {==})))
  +efv = Equal.trans(U32, U32.shrn(U32.shln(fv, 13n), 13n), U32.and(fv, 524287), fv,
    Hd.mask.shr_shl(fv, 13n), Hd.mask.and_low(fv, 19n, hfv))
  %Equal.sym(U32, U32.shrn(Mc.Img.header(t, q, fl, fv), 13n),
    U32.or(U32.or(U32.or(U32.shrn(t, 13n), U32.shrn(U32.shln(q, 6n), 13n)), U32.shrn(fl, 13n)), U32.shrn(U32.shln(fv, 13n), 13n)),
    hd.shrn_header(t, q, fl, fv, 13n)) : {_ == fv : U32}
  %Equal.sym(U32, U32.shrn(t, 13n), 0, et) :
    {U32.or(U32.or(U32.or(_, U32.shrn(U32.shln(q, 6n), 13n)), U32.shrn(fl, 13n)), U32.shrn(U32.shln(fv, 13n), 13n)) == fv : U32}
  %Equal.sym(U32, U32.shrn(U32.shln(q, 6n), 13n), 0, eq) :
    {U32.or(U32.or(U32.or(0, _), U32.shrn(fl, 13n)), U32.shrn(U32.shln(fv, 13n), 13n)) == fv : U32}
  %Equal.sym(U32, U32.shrn(fl, 13n), 0, efl) :
    {U32.or(U32.or(U32.or(0, 0), _), U32.shrn(U32.shln(fv, 13n), 13n)) == fv : U32}
  %Equal.sym(U32, U32.shrn(U32.shln(fv, 13n), 13n), fv, efv) :
    {U32.or(0, _) == fv : U32}
  Hd.mask.zero_or(fv)

def hd.has_of.bit(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +ht: {U32.is_lt(t, 64) == True{} : Bool},
  +hq: {U32.is_lt(q, 4) == True{} : Bool},
  +eb1: {U32.and(63, bit) == 0 : U32},
  +eb2: {U32.and(3, U32.shrn(bit, 6n)) == 0 : U32},
  +eb3: {U32.shrn(bit, 13n) == 0 : U32}) ->
  {U32.and(Mc.Img.header(t, q, fl, fv), bit) == U32.and(fl, bit) : U32}:
  +et = Equal.trans(U32, U32.and(t, bit), U32.and(U32.and(t, 63), bit), 0,
    Equal.cong(U32, U32, x => U32.and(x, bit), t, U32.and(t, 63), Equal.sym(U32, U32.and(t, 63), t, Hd.mask.and_low(t, 6n, ht))),
    Equal.trans(U32, U32.and(U32.and(t, 63), bit), U32.and(t, U32.and(63, bit)), 0,
      Hd.mask.and_and(t, 63, bit),
      Equal.trans(U32, U32.and(t, U32.and(63, bit)), U32.and(t, 0), 0,
        Equal.cong(U32, U32, x => U32.and(t, x), U32.and(63, bit), 0, eb1), Hd.mask.and_zero(t))))
  +eq = Equal.trans(U32, U32.and(U32.shln(q, 6n), bit), U32.shln(U32.and(q, U32.shrn(bit, 6n)), 6n), 0,
    Hd.mask.and_shl(q, 6n, bit),
    Equal.trans(U32, U32.shln(U32.and(q, U32.shrn(bit, 6n)), 6n), U32.shln(0, 6n), 0,
      Equal.cong(U32, U32, x => U32.shln(x, 6n), U32.and(q, U32.shrn(bit, 6n)), 0,
        Equal.trans(U32, U32.and(q, U32.shrn(bit, 6n)), U32.and(U32.and(q, 3), U32.shrn(bit, 6n)), 0,
          Equal.cong(U32, U32, x => U32.and(x, U32.shrn(bit, 6n)), q, U32.and(q, 3), Equal.sym(U32, U32.and(q, 3), q, Hd.mask.and_low(q, 2n, hq))),
          Equal.trans(U32, U32.and(U32.and(q, 3), U32.shrn(bit, 6n)), U32.and(q, U32.and(3, U32.shrn(bit, 6n))), 0,
            Hd.mask.and_and(q, 3, U32.shrn(bit, 6n)),
            Equal.trans(U32, U32.and(q, U32.and(3, U32.shrn(bit, 6n))), U32.and(q, 0), 0,
              Equal.cong(U32, U32, x => U32.and(q, x), U32.and(3, U32.shrn(bit, 6n)), 0, eb2), Hd.mask.and_zero(q))))),
      {==}))
  +efv = hd.and_shl_zero(fv, 13n, bit, eb3)
  %Equal.sym(U32, U32.and(Mc.Img.header(t, q, fl, fv), bit),
    U32.or(U32.or(U32.or(U32.and(t, bit), U32.and(U32.shln(q, 6n), bit)), U32.and(fl, bit)), U32.and(U32.shln(fv, 13n), bit)),
    hd.and_header(t, q, fl, fv, bit)) : {_ == U32.and(fl, bit) : U32}
  %Equal.sym(U32, U32.and(t, bit), 0, et) :
    {U32.or(U32.or(U32.or(_, U32.and(U32.shln(q, 6n), bit)), U32.and(fl, bit)), U32.and(U32.shln(fv, 13n), bit)) == U32.and(fl, bit) : U32}
  %Equal.sym(U32, U32.and(U32.shln(q, 6n), bit), 0, eq) :
    {U32.or(U32.or(U32.or(0, _), U32.and(fl, bit)), U32.and(U32.shln(fv, 13n), bit)) == U32.and(fl, bit) : U32}
  %Equal.sym(U32, U32.and(U32.shln(fv, 13n), bit), 0, efv) :
    {U32.or(U32.or(0, U32.and(fl, bit)), _) == U32.and(fl, bit) : U32}
  %Equal.sym(U32, U32.or(0, U32.and(fl, bit)), U32.and(fl, bit), Hd.mask.zero_or(U32.and(fl, bit))) :
    {U32.or(_, 0) == U32.and(fl, bit) : U32}
  Hd.mask.or_zero(U32.and(fl, bit))

def hd.flag_or(+a: Bool, +b: Bool, +h: {Bool.or(a, b) == True{} : Bool}) -> {a == True{} : Bool} | {b == True{} : Bool}:
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

def hd.has_of.use(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +e: {U32.and(Mc.Img.header(t, q, fl, fv), bit) == U32.and(fl, bit) : U32}) ->
  {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), bit) == Hd.Hd.has(fl, bit) : Bool}:
  Equal.cong(U32, Bool, x => U32.is_ne(x, 0), U32.and(Mc.Img.header(t, q, fl, fv), bit), U32.and(fl, bit), e)

def hd.has_of.c4(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +ht: {U32.is_lt(t, 64) == True{} : Bool}, +hq: {U32.is_lt(q, 4) == True{} : Bool},
  s: {U32.is_eq(bit, 256) == True{} : Bool} | {U32.is_eq(bit, 512) == True{} : Bool}) ->
  {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), bit) == Hd.Hd.has(fl, bit) : Bool}:
  match s:
    case Inl{+e1}:
      +eb = hd.u32_is_eq_true(bit, 256, e1)
      %Equal.sym(U32, bit, 256, eb) : {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), _) == Hd.Hd.has(fl, _) : Bool}
      hd.has_of.use(t, q, fl, fv, 256, hd.has_of.bit(t, q, fl, fv, 256, ht, hq, {==}, {==}, {==}))
    case Inr{+e2}:
      +eb = hd.u32_is_eq_true(bit, 512, e2)
      %Equal.sym(U32, bit, 512, eb) : {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), _) == Hd.Hd.has(fl, _) : Bool}
      hd.has_of.use(t, q, fl, fv, 512, hd.has_of.bit(t, q, fl, fv, 512, ht, hq, {==}, {==}, {==}))

def hd.has_of.c3(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +ht: {U32.is_lt(t, 64) == True{} : Bool}, +hq: {U32.is_lt(q, 4) == True{} : Bool},
  s: {U32.is_eq(bit, 256) || U32.is_eq(bit, 512) == True{} : Bool} | {U32.is_eq(bit, 1024) == True{} : Bool}) ->
  {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), bit) == Hd.Hd.has(fl, bit) : Bool}:
  match s:
    case Inl{+l2}:
      hd.has_of.c4(t, q, fl, fv, bit, ht, hq, hd.flag_or(U32.is_eq(bit, 256), U32.is_eq(bit, 512), l2))
    case Inr{+e3}:
      +eb = hd.u32_is_eq_true(bit, 1024, e3)
      %Equal.sym(U32, bit, 1024, eb) : {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), _) == Hd.Hd.has(fl, _) : Bool}
      hd.has_of.use(t, q, fl, fv, 1024, hd.has_of.bit(t, q, fl, fv, 1024, ht, hq, {==}, {==}, {==}))

def hd.has_of.c2(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +ht: {U32.is_lt(t, 64) == True{} : Bool}, +hq: {U32.is_lt(q, 4) == True{} : Bool},
  s: {U32.is_eq(bit, 256) || U32.is_eq(bit, 512) || U32.is_eq(bit, 1024) == True{} : Bool} | {U32.is_eq(bit, 2048) == True{} : Bool}) ->
  {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), bit) == Hd.Hd.has(fl, bit) : Bool}:
  match s:
    case Inl{+l3}:
      hd.has_of.c3(t, q, fl, fv, bit, ht, hq, hd.flag_or(U32.is_eq(bit, 256) || U32.is_eq(bit, 512), U32.is_eq(bit, 1024), l3))
    case Inr{+e4}:
      +eb = hd.u32_is_eq_true(bit, 2048, e4)
      %Equal.sym(U32, bit, 2048, eb) : {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), _) == Hd.Hd.has(fl, _) : Bool}
      hd.has_of.use(t, q, fl, fv, 2048, hd.has_of.bit(t, q, fl, fv, 2048, ht, hq, {==}, {==}, {==}))

def hd.has_of.c1(+t: U32, +q: U32, +fl: U32, +fv: U32, +bit: U32,
  +ht: {U32.is_lt(t, 64) == True{} : Bool}, +hq: {U32.is_lt(q, 4) == True{} : Bool},
  s: {U32.is_eq(bit, 256) || U32.is_eq(bit, 512) || U32.is_eq(bit, 1024) || U32.is_eq(bit, 2048) == True{} : Bool} | {U32.is_eq(bit, 4096) == True{} : Bool}) ->
  {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), bit) == Hd.Hd.has(fl, bit) : Bool}:
  match s:
    case Inl{+l4}:
      hd.has_of.c2(t, q, fl, fv, bit, ht, hq, hd.flag_or(U32.is_eq(bit, 256) || U32.is_eq(bit, 512) || U32.is_eq(bit, 1024), U32.is_eq(bit, 2048), l4))
    case Inr{+e5}:
      +eb = hd.u32_is_eq_true(bit, 4096, e5)
      %Equal.sym(U32, bit, 4096, eb) : {Hd.Hd.has(Mc.Img.header(t, q, fl, fv), _) == Hd.Hd.has(fl, _) : Bool}
      hd.has_of.use(t, q, fl, fv, 4096, hd.has_of.bit(t, q, fl, fv, 4096, ht, hq, {==}, {==}, {==}))

def Hd.hd.has_of(t, q, fl, fv, bit, h, hb):
  +ht = hd.fits_t(t, q, fl, fv, h)
  +hq = hd.fits_q(t, q, fl, fv, h)
  hd.has_of.c1(t, q, fl, fv, bit, ht, hq,
    hd.flag_or(U32.is_eq(bit, 256) || U32.is_eq(bit, 512) || U32.is_eq(bit, 1024) || U32.is_eq(bit, 2048), U32.is_eq(bit, 4096), hb))

def Hd.hd.todo_of(t, q, fl, fv, h):
  +ht = hd.fits_t(t, q, fl, fv, h)
  +hq = hd.fits_q(t, q, fl, fv, h)
  +hfl = hd.fits_fl(t, q, fl, fv, h)
  +et = Equal.trans(U32, U32.and(t, 57344), U32.and(U32.and(t, 63), 57344), 0,
    Equal.cong(U32, U32, x => U32.and(x, 57344), t, U32.and(t, 63), Equal.sym(U32, U32.and(t, 63), t, Hd.mask.and_low(t, 6n, ht))),
    Equal.trans(U32, U32.and(U32.and(t, 63), 57344), U32.and(t, 0), 0,
      Hd.mask.and_and(t, 63, 57344), Hd.mask.and_zero(t)))
  +eq = Equal.trans(U32, U32.and(U32.shln(q, 6n), 57344), U32.shln(U32.and(q, 896), 6n), 0,
    Hd.mask.and_shl(q, 6n, 57344),
    Equal.trans(U32, U32.shln(U32.and(q, 896), 6n), U32.shln(0, 6n), 0,
      Equal.cong(U32, U32, x => U32.shln(x, 6n), U32.and(q, 896), 0,
        Equal.trans(U32, U32.and(q, 896), U32.and(U32.and(q, 3), 896), 0,
          Equal.cong(U32, U32, x => U32.and(x, 896), q, U32.and(q, 3), Equal.sym(U32, U32.and(q, 3), q, Hd.mask.and_low(q, 2n, hq))),
          Equal.trans(U32, U32.and(U32.and(q, 3), 896), U32.and(q, 0), 0,
            Hd.mask.and_and(q, 3, 896), Hd.mask.and_zero(q)))),
      {==}))
  +efl = hd.and_sub_zero(fl, 57344, hfl, {==})
  +efv = Hd.mask.and_shl(fv, 13n, 57344)
  %Equal.sym(U32, U32.and(Mc.Img.header(t, q, fl, fv), 57344),
    U32.or(U32.or(U32.or(U32.and(t, 57344), U32.and(U32.shln(q, 6n), 57344)), U32.and(fl, 57344)), U32.and(U32.shln(fv, 13n), 57344)),
    hd.and_header(t, q, fl, fv, 57344)) : {_ == U32.shln(U32.and(fv, 7), 13n) : U32}
  %Equal.sym(U32, U32.and(t, 57344), 0, et) :
    {U32.or(U32.or(U32.or(_, U32.and(U32.shln(q, 6n), 57344)), U32.and(fl, 57344)), U32.and(U32.shln(fv, 13n), 57344)) == U32.shln(U32.and(fv, 7), 13n) : U32}
  %Equal.sym(U32, U32.and(U32.shln(q, 6n), 57344), 0, eq) :
    {U32.or(U32.or(U32.or(0, _), U32.and(fl, 57344)), U32.and(U32.shln(fv, 13n), 57344)) == U32.shln(U32.and(fv, 7), 13n) : U32}
  %Equal.sym(U32, U32.and(fl, 57344), 0, efl) :
    {U32.or(U32.or(0, _), U32.and(U32.shln(fv, 13n), 57344)) == U32.shln(U32.and(fv, 7), 13n) : U32}
  %Equal.sym(U32, U32.and(U32.shln(fv, 13n), 57344), U32.shln(U32.and(fv, 7), 13n), efv) :
    {U32.or(0, _) == U32.shln(U32.and(fv, 7), 13n) : U32}
  Hd.mask.zero_or(U32.shln(U32.and(fv, 7), 13n))

