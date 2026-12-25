# Link: X86 VMA layout, linear memory correspondence, and machine invariants
# ==========================================================================
#
# Pure bit-vector proofs (zero big-Nat normalization) of:
# - Exact correspondence between X86 Vmas.can on Vmas.of and Wasm.Mem.fits for
#   Heap (hi32=512) and Flat (hi32=514)
# - Stack and Data/BSS VMA coverage, ExecAt invariance, Vmas.resize for Heap/Flat
# - MemBytes 64-bit load/store correspondence (mem_bytes.load64, mem_bytes.store64)
# - GlobRel, FnTable, FrameRel, and RunInv for Stage 2B simulation.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as WmM
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/syntax.bend as XS
import ../../../X86/shared/memory.bend as XM
import ../../../X86/shared/exec.bend as XE
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as Su
import ../../shared/x86/word.bend as X
import ../../shared/x86/mem.bend as Xm
import ../../shared/x86/decode.bend as Dc
import ../../shared/x86/elf_num.bend as EN
import ../../shared/x86/elf.bend as El
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./laid_bytes.bend as Lb
import ./x86_emit.bend as Xe
import ./x86_state.bend as St

def Bs() -> Data:
  List<&2, Word(8n)>

# Pure bit-vector comparison & carry helpers
# ------------------------------------------

def cmp.flip(c: Cmp) -> Cmp:
  match c:
    case LT{}: GT{}
    case EQ{}: EQ{}
    case GT{}: LT{}

def cmp.fin.flip(x: Bool, y: Bool, c: Cmp) ->
  {Word.cmp.fin(x, y, cmp.flip(c)) == cmp.flip(Word.cmp.fin(y, x, c)) : Cmp}:
  match x y c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def cmp.swap(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(n, a, b) == cmp.flip(Word.cmp(n, b, a)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb}:
      Equal.trans(Cmp,
        Word.cmp.fin(x, y, Word.cmp(p, ta, tb)),
        Word.cmp.fin(x, y, cmp.flip(Word.cmp(p, tb, ta))),
        cmp.flip(Word.cmp.fin(y, x, Word.cmp(p, tb, ta))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c), Word.cmp(p, ta, tb), cmp.flip(Word.cmp(p, tb, ta)), cmp.swap(p, ta, tb)),
        cmp.fin.flip(x, y, Word.cmp(p, tb, ta)))

def cmp.is_ge.flip(c: Cmp) -> {Cmp.is_ge(cmp.flip(c)) == Cmp.is_le(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp.is_le.flip(c: Cmp) -> {Cmp.is_le(cmp.flip(c)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def cmp.is_lt.eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}: K.ff({GT{} == LT{} : Cmp}, h)

def cmp.is_gt.eq(c: Cmp, h: {Cmp.is_gt(c) == True{} : Bool}) -> {c == GT{} : Cmp}:
  match c:
    case GT{}: {==}
    case EQ{}: K.ff({EQ{} == GT{} : Cmp}, h)
    case LT{}: K.ff({LT{} == GT{} : Cmp}, h)

def u32.lt.cmp(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.cmp(a, b) == LT{} : Cmp}:
  match a b:
    case U32{+x} U32{+y}: cmp.is_lt.eq(Word.cmp(32n, x, y), h)

def u32.gt.cmp(a: U32, b: U32, h: {U32.is_lt(b, a) == True{} : Bool}) -> {U32.cmp(a, b) == GT{} : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      +hlt = cmp.is_lt.eq(Word.cmp(32n, y, x), h)
      Equal.trans(Cmp, Word.cmp(32n, x, y), cmp.flip(Word.cmp(32n, y, x)), GT{}, cmp.swap(32n, x, y),
        Equal.cong(Cmp, Cmp, c => cmp.flip(c), Word.cmp(32n, y, x), LT{}, hlt))

def u32.cmp.same(a: U32) -> {U32.cmp(a, a) == EQ{} : Cmp}:
  match a:
    case U32{+w}: W.cmp.same(32n, w)

# Bit-vector transitivity: a <= b and b < c => a < c
def cmp.fin.lt(x: Bool, z: Bool) -> {Cmp.is_lt(Word.cmp.fin(x, z, LT{})) == True{} : Bool}:
  match x z:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def cmp.fin.gt_le_ff(x: Bool, y: Bool, h: {Cmp.is_le(Word.cmp.fin(x, y, GT{})) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match x y:
    case False{} False{}: h
    case False{} True{}: h
    case True{} False{}: h
    case True{} True{}: h

def cmp.fin.gt_lt_ff(y: Bool, z: Bool, h: {Cmp.is_lt(Word.cmp.fin(y, z, GT{})) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match y z:
    case False{} False{}: h
    case False{} True{}: h
    case True{} False{}: h
    case True{} True{}: h

def cmp.fin.eq_eq(x: Bool, y: Bool, z: Bool,
  h1: {Cmp.is_le(Word.cmp.fin(x, y, EQ{})) == True{} : Bool},
  h2: {Cmp.is_lt(Word.cmp.fin(y, z, EQ{})) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(x, z, EQ{})) == True{} : Bool}:
  match x y z:
    case False{} False{} False{}: h2
    case False{} False{} True{}: {==}
    case False{} True{} False{}: K.ff({False{} == True{} : Bool}, h2)
    case False{} True{} True{}: K.ff({True{} == True{} : Bool}, h2)
    case True{} False{} False{}: K.ff({False{} == True{} : Bool}, h1)
    case True{} False{} True{}: K.ff({False{} == True{} : Bool}, h1)
    case True{} True{} False{}: h2
    case True{} True{} True{}: h2

def cmp.trans.le_lt.step(+p: Nat, +x: Bool, +y: Bool, +z: Bool, +ta: Word(p), +tb: Word(p), +tc: Word(p),
  c1: Cmp, c2: Cmp, +e1: {Word.cmp(p, ta, tb) == c1 : Cmp}, +e2: {Word.cmp(p, tb, tc) == c2 : Cmp},
  h1: {Cmp.is_le(Word.cmp.fin(x, y, Word.cmp(p, ta, tb))) == True{} : Bool},
  h2: {Cmp.is_lt(Word.cmp.fin(y, z, Word.cmp(p, tb, tc))) == True{} : Bool},
  ih: {Cmp.is_le(Word.cmp(p, ta, tb)) == True{} : Bool} -> {Cmp.is_lt(Word.cmp(p, tb, tc)) == True{} : Bool} -> {Cmp.is_lt(Word.cmp(p, ta, tc)) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(x, z, Word.cmp(p, ta, tc))) == True{} : Bool}:
  match c1 c2:
    case GT{} _:
      +h1c = {(%e1 : {Cmp.is_le(Word.cmp.fin(x, y, _)) == True{} : Bool}; h1) : {Cmp.is_le(Word.cmp.fin(x, y, GT{})) == True{} : Bool}}
      K.ff({Cmp.is_lt(Word.cmp.fin(x, z, Word.cmp(p, ta, tc))) == True{} : Bool}, cmp.fin.gt_le_ff(x, y, h1c))
    case _ GT{}:
      +h2c = {(%e2 : {Cmp.is_lt(Word.cmp.fin(y, z, _)) == True{} : Bool}; h2) : {Cmp.is_lt(Word.cmp.fin(y, z, GT{})) == True{} : Bool}}
      K.ff({Cmp.is_lt(Word.cmp.fin(x, z, Word.cmp(p, ta, tc))) == True{} : Bool}, cmp.fin.gt_lt_ff(y, z, h2c))
    case LT{} LT{}:
      +hl = ih((%Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, e1) : {Cmp.is_le(_) == True{} : Bool}; {==}),
        (%Equal.sym(Cmp, Word.cmp(p, tb, tc), LT{}, e2) : {Cmp.is_lt(_) == True{} : Bool}; {==}))
      %Equal.sym(Cmp, Word.cmp(p, ta, tc), LT{}, cmp.is_lt.eq(Word.cmp(p, ta, tc), hl)) : {Cmp.is_lt(Word.cmp.fin(x, z, _)) == True{} : Bool}
      cmp.fin.lt(x, z)
    case LT{} EQ{}:
      +ebc = W.eq.word(p, tb, tc, e2)
      +hlt: {Word.cmp(p, ta, tc) == LT{} : Cmp} = (%ebc : {Word.cmp(p, ta, _) == LT{} : Cmp}; e1)
      %Equal.sym(Cmp, Word.cmp(p, ta, tc), LT{}, hlt) : {Cmp.is_lt(Word.cmp.fin(x, z, _)) == True{} : Bool}
      cmp.fin.lt(x, z)
    case EQ{} LT{}:
      +eab = W.eq.word(p, ta, tb, e1)
      +hlt: {Word.cmp(p, ta, tc) == LT{} : Cmp} = (%Equal.sym(Word(p), ta, tb, eab) : {Word.cmp(p, _, tc) == LT{} : Cmp}; e2)
      %Equal.sym(Cmp, Word.cmp(p, ta, tc), LT{}, hlt) : {Cmp.is_lt(Word.cmp.fin(x, z, _)) == True{} : Bool}
      cmp.fin.lt(x, z)
    case EQ{} EQ{}:
      +h1c = {(%e1 : {Cmp.is_le(Word.cmp.fin(x, y, _)) == True{} : Bool}; h1) : {Cmp.is_le(Word.cmp.fin(x, y, EQ{})) == True{} : Bool}}
      +h2c = {(%e2 : {Cmp.is_lt(Word.cmp.fin(y, z, _)) == True{} : Bool}; h2) : {Cmp.is_lt(Word.cmp.fin(y, z, EQ{})) == True{} : Bool}}
      +eab = W.eq.word(p, ta, tb, e1)
      +ebc = W.eq.word(p, tb, tc, e2)
      +eac = Equal.trans(Word(p), ta, tb, tc, eab, ebc)
      +heq: {Word.cmp(p, ta, tc) == EQ{} : Cmp} = (%Equal.sym(Word(p), ta, tc, eac) : {Word.cmp(p, _, tc) == EQ{} : Cmp}; W.cmp.same(p, tc))
      %Equal.sym(Cmp, Word.cmp(p, ta, tc), EQ{}, heq) : {Cmp.is_lt(Word.cmp.fin(x, z, _)) == True{} : Bool}
      cmp.fin.eq_eq(x, y, z, h1c, h2c)

def cmp.trans.le_lt(n: Nat, a: Word(n), b: Word(n), c: Word(n),
  h1: {Cmp.is_le(Word.cmp(n, a, b)) == True{} : Bool},
  h2: {Cmp.is_lt(Word.cmp(n, b, c)) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp(n, a, c)) == True{} : Bool}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      K.ff({False{} == True{} : Bool}, h2)
    case 1n++p WCon{+x, +ta} WCon{+y, +tb} WCon{+z, +tc}:
      cmp.trans.le_lt.step(p, x, y, z, ta, tb, tc, Word.cmp(p, ta, tb), Word.cmp(p, tb, tc), {==}, {==}, h1, h2,
        a1 => a2 => cmp.trans.le_lt(p, ta, tb, tc, a1, a2))

# If a < b then b <= a is False
def cmp.lt.not_le(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(n, b, a)) == False{} : Bool}:
  +hlt = cmp.is_lt.eq(Word.cmp(n, a, b), h)
  %Equal.sym(Cmp, Word.cmp(n, b, a), cmp.flip(Word.cmp(n, a, b)), cmp.swap(n, b, a)) : {Cmp.is_le(_) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(n, a, b), LT{}, hlt) : {Cmp.is_le(cmp.flip(_)) == False{} : Bool}
  {==}

def cmp.ge.of_le(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool}) ->
  {Cmp.is_ge(Word.cmp(n, a, b)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, a, b), cmp.flip(Word.cmp(n, b, a)), cmp.swap(n, a, b)) : {Cmp.is_ge(_) == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_ge(cmp.flip(Word.cmp(n, b, a))), Cmp.is_le(Word.cmp(n, b, a)), cmp.is_ge.flip(Word.cmp(n, b, a))) : {_ == True{} : Bool}
  h

# Pure bit-vector Word.inc ordering (zero Nat!)
def word.lt.inc(n: Nat, w: Word(n), h: {N.full(n, w) == False{} : Bool}) ->
  {Word.cmp(n, w, Word.inc(n, w)) == LT{} : Cmp}:
  match n w:
    case 0n WNil{}:
      K.ft({EQ{} == LT{} : Cmp}, h)
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, W.cmp.same(p, t)) : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
      {==}
    case 1n++p WCon{True{}, +t}:
      +ih = word.lt.inc(p, t, h)
      %Equal.sym(Cmp, Word.cmp(p, t, Word.inc(p, t)), LT{}, ih) : {Word.cmp.fin(True{}, False{}, _) == LT{} : Cmp}
      {==}

def word.lt.inc_lt.ff(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, ta, tb) == c : Cmp},
  h: {Word.cmp.fin(False{}, False{}, Word.cmp(p, ta, tb)) == LT{} : Cmp}) -> {Word.cmp(p, ta, tb) == LT{} : Cmp}:
  match c:
    case LT{}: ec
    case EQ{}:
      +hc = {(%ec : {Word.cmp.fin(False{}, False{}, _) == LT{} : Cmp}; h) : {EQ{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), EQ{}, LT{}, hc))
    case GT{}:
      +hc = {(%ec : {Word.cmp.fin(False{}, False{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))

def word.lt.inc_lt.tf_tail(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, ta, tb) == c : Cmp},
  h: {Word.cmp.fin(True{}, False{}, Word.cmp(p, ta, tb)) == LT{} : Cmp}) -> {Word.cmp(p, ta, tb) == LT{} : Cmp}:
  match c:
    case LT{}: ec
    case EQ{}:
      +hc = {(%ec : {Word.cmp.fin(True{}, False{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))
    case GT{}:
      +hc = {(%ec : {Word.cmp.fin(True{}, False{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))

def word.lt.inc_lt.tt_tail(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, ta, tb) == c : Cmp},
  h: {Word.cmp.fin(True{}, True{}, Word.cmp(p, ta, tb)) == LT{} : Cmp}) -> {Word.cmp(p, ta, tb) == LT{} : Cmp}:
  match c:
    case LT{}: ec
    case EQ{}:
      +hc = {(%ec : {Word.cmp.fin(True{}, True{}, _) == LT{} : Cmp}; h) : {EQ{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), EQ{}, LT{}, hc))
    case GT{}:
      +hc = {(%ec : {Word.cmp.fin(True{}, True{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Word.cmp(p, ta, tb) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))

def word.lt.inc_lt.ft(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, ta, tb) == c : Cmp},
  h: {Word.cmp.fin(False{}, True{}, Word.cmp(p, ta, tb)) == LT{} : Cmp}, hb: {N.full(p, tb) == False{} : Bool}) ->
  {Word.cmp.fin(True{}, False{}, Word.cmp(p, ta, Word.inc(p, tb))) == LT{} : Cmp}:
  match c:
    case LT{}:
      +hl = cmp.trans.le_lt(p, ta, tb, Word.inc(p, tb), (%Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec) : {Cmp.is_le(_) == True{} : Bool}; {==}),
        (%Equal.sym(Cmp, Word.cmp(p, tb, Word.inc(p, tb)), LT{}, word.lt.inc(p, tb, hb)) : {Cmp.is_lt(_) == True{} : Bool}; {==}))
      %Equal.sym(Cmp, Word.cmp(p, ta, Word.inc(p, tb)), LT{}, cmp.is_lt.eq(Word.cmp(p, ta, Word.inc(p, tb)), hl)) : {Word.cmp.fin(True{}, False{}, _) == LT{} : Cmp}
      {==}
    case EQ{}:
      +eab = W.eq.word(p, ta, tb, ec)
      %Equal.sym(Word(p), ta, tb, eab) : {Word.cmp.fin(True{}, False{}, Word.cmp(p, _, Word.inc(p, tb))) == LT{} : Cmp}
      %Equal.sym(Cmp, Word.cmp(p, tb, Word.inc(p, tb)), LT{}, word.lt.inc(p, tb, hb)) : {Word.cmp.fin(True{}, False{}, _) == LT{} : Cmp}
      {==}
    case GT{}:
      +hc = {(%ec : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Word.cmp.fin(True{}, False{}, Word.cmp(p, ta, Word.inc(p, tb))) == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))

def word.lt.inc_lt.tf.ft(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, ta, tb) == c : Cmp},
  h: {Word.cmp.fin(False{}, True{}, Word.cmp(p, ta, tb)) == LT{} : Cmp}) ->
  {Cmp.is_le(Word.cmp.fin(True{}, True{}, Word.cmp(p, ta, tb))) == True{} : Bool}:
  match c:
    case LT{}:
      %Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ec) : {Cmp.is_le(Word.cmp.fin(True{}, True{}, _)) == True{} : Bool}
      {==}
    case EQ{}:
      %Equal.sym(Cmp, Word.cmp(p, ta, tb), EQ{}, ec) : {Cmp.is_le(Word.cmp.fin(True{}, True{}, _)) == True{} : Bool}
      {==}
    case GT{}:
      +hc = {(%ec : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.ff({Cmp.is_le(Word.cmp.fin(True{}, True{}, Word.cmp(p, ta, tb))) == True{} : Bool}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, hc))

def word.lt.inc_lt.tf.le.go(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, Word.inc(p, ta), tb) == c : Cmp},
  h: {Cmp.is_le(Word.cmp(p, Word.inc(p, ta), tb)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.inc(p, ta), tb))) == True{} : Bool}:
  match c:
    case LT{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), LT{}, ec) : {Cmp.is_le(Word.cmp.fin(False{}, False{}, _)) == True{} : Bool}
      {==}
    case EQ{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), EQ{}, ec) : {Cmp.is_le(Word.cmp.fin(False{}, False{}, _)) == True{} : Bool}
      {==}
    case GT{}:
      +hc = {(%ec : {Cmp.is_le(_) == True{} : Bool}; h) : {False{} == True{} : Bool}}
      K.ff({Cmp.is_le(Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.inc(p, ta), tb))) == True{} : Bool}, hc)

def word.lt.inc_lt.tf.le.go2(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, Word.inc(p, ta), tb) == c : Cmp},
  h: {Cmp.is_le(Word.cmp(p, Word.inc(p, ta), tb)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.inc(p, ta), tb))) == True{} : Bool}:
  match c:
    case LT{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), LT{}, ec) : {Cmp.is_le(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}
      {==}
    case EQ{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), EQ{}, ec) : {Cmp.is_le(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}
      {==}
    case GT{}:
      +hc = {(%ec : {Cmp.is_le(_) == True{} : Bool}; h) : {False{} == True{} : Bool}}
      K.ff({Cmp.is_le(Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.inc(p, ta), tb))) == True{} : Bool}, hc)

def word.lt.inc_lt.tf.le(n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == LT{} : Cmp}) ->
  {Cmp.is_le(Word.cmp(n, Word.inc(n, a), b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb}:
      +ih = word.lt.inc_lt.ff(p, ta, tb, Word.cmp(p, ta, tb), {==}, h)
      %Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ih) : {Cmp.is_le(Word.cmp.fin(True{}, False{}, _)) == True{} : Bool}
      {==}
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb}:
      word.lt.inc_lt.tf.ft(p, ta, tb, Word.cmp(p, ta, tb), {==}, h)
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb}:
      +ih = word.lt.inc_lt.tf_tail(p, ta, tb, Word.cmp(p, ta, tb), {==}, h)
      word.lt.inc_lt.tf.le.go(p, ta, tb, Word.cmp(p, Word.inc(p, ta), tb), {==}, word.lt.inc_lt.tf.le(p, ta, tb, ih))
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb}:
      +ih = word.lt.inc_lt.tt_tail(p, ta, tb, Word.cmp(p, ta, tb), {==}, h)
      word.lt.inc_lt.tf.le.go2(p, ta, tb, Word.cmp(p, Word.inc(p, ta), tb), {==}, word.lt.inc_lt.tf.le(p, ta, tb, ih))

def word.lt.inc_lt.tf.go(+p: Nat, +ta: Word(p), +tb: Word(p), c: Cmp, ec: {Word.cmp(p, Word.inc(p, ta), tb) == c : Cmp},
  h: {Cmp.is_le(Word.cmp(p, Word.inc(p, ta), tb)) == True{} : Bool}) ->
  {Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.inc(p, ta), tb)) == LT{} : Cmp}:
  match c:
    case LT{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), LT{}, ec) : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
      {==}
    case EQ{}:
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), tb), EQ{}, ec) : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
      {==}
    case GT{}:
      +hc = {(%ec : {Cmp.is_le(_) == True{} : Bool}; h) : {False{} == True{} : Bool}}
      K.ff({Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.inc(p, ta), tb)) == LT{} : Cmp}, hc)

def word.lt.inc_lt.tf(+p: Nat, +ta: Word(p), +tb: Word(p), ih: {Word.cmp(p, ta, tb) == LT{} : Cmp}) ->
  {Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.inc(p, ta), tb)) == LT{} : Cmp}:
  +hle = word.lt.inc_lt.tf.le(p, ta, tb, ih)
  word.lt.inc_lt.tf.go(p, ta, tb, Word.cmp(p, Word.inc(p, ta), tb), {==}, hle)

def word.lt.inc_lt(n: Nat, a: Word(n), b: Word(n),
  hab: {Word.cmp(n, a, b) == LT{} : Cmp}, hb: {N.full(n, b) == False{} : Bool}) ->
  {Word.cmp(n, Word.inc(n, a), Word.inc(n, b)) == LT{} : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: hab
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb}:
      +ih: {Word.cmp(p, ta, tb) == LT{} : Cmp} =
        word.lt.inc_lt.ff(p, ta, tb, Word.cmp(p, ta, tb), {==}, hab)
      %Equal.sym(Cmp, Word.cmp(p, ta, tb), LT{}, ih) : {Word.cmp.fin(True{}, True{}, _) == LT{} : Cmp}
      {==}
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb}:
      word.lt.inc_lt.ft(p, ta, tb, Word.cmp(p, ta, tb), {==}, hab, hb)
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb}:
      +ih: {Word.cmp(p, ta, tb) == LT{} : Cmp} =
        word.lt.inc_lt.tf_tail(p, ta, tb, Word.cmp(p, ta, tb), {==}, hab)
      word.lt.inc_lt.tf(p, ta, tb, ih)
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb}:
      +ih: {Word.cmp(p, ta, tb) == LT{} : Cmp} =
        word.lt.inc_lt.tt_tail(p, ta, tb, Word.cmp(p, ta, tb), {==}, hab)
      +h2 = word.lt.inc_lt(p, ta, tb, ih, hb)
      %Equal.sym(Cmp, Word.cmp(p, Word.inc(p, ta), Word.inc(p, tb)), LT{}, h2) : {Word.cmp.fin(False{}, False{}, _) == LT{} : Cmp}
      {==}

def not.true.false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: K.ff({True{} == False{} : Bool}, h)

def word.lt_ones.not_full(+n: Nat, +w: Word(n), h: {Cmp.is_lt(Word.cmp(n, w, W.ones(n))) == True{} : Bool}) ->
  {N.full(n, w) == False{} : Bool}:
  +h1: {Bool.not(N.full(n, w)) == True{} : Bool} =
    Equal.trans(Bool, Bool.not(N.full(n, w)), Cmp.is_lt(Bool.pick(Cmp, N.full(n, w), EQ{}, LT{})), True{},
      Equal.sym(Bool, Cmp.is_lt(Bool.pick(Cmp, N.full(n, w), EQ{}, LT{})), Bool.not(N.full(n, w)), Q.full.not(N.full(n, w))),
      (%Q.lt.ones(n, w) : {Cmp.is_lt(_) == True{} : Bool}; h))
  not.true.false(N.full(n, w), h1)

def u32.lt.inc(+a: U32, h: {U32.is_lt(a, 4294967295) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  match a:
    case U32{+w}:
      +hnf = word.lt_ones.not_full(32n, w, h)
      %Equal.sym(Cmp, Word.cmp(32n, w, Word.inc(32n, w)), LT{}, word.lt.inc(32n, w, hnf)) : {Cmp.is_lt(_) == True{} : Bool}
      {==}

def u32.lt.inc_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}, hb: {U32.is_lt(b, 4294967295) == True{} : Bool}) ->
  {U32.is_lt(U32.inc(a), U32.inc(b)) == True{} : Bool}:
  match a b:
    case U32{+w1} U32{+w2}:
      +hnf = word.lt_ones.not_full(32n, w2, hb)
      +hlt = cmp.is_lt.eq(Word.cmp(32n, w1, w2), h)
      %Equal.sym(Cmp, Word.cmp(32n, Word.inc(32n, w1), Word.inc(32n, w2)), LT{}, word.lt.inc_lt(32n, w1, w2, hlt, hnf)) : {Cmp.is_lt(_) == True{} : Bool}
      {==}

# Addition / carry helpers (pure bit-vector)
# ------------------------------------------

def u32.add.comm(a: U32, b: U32) -> {U32.add(a, b) == U32.add(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, x, y, False{}, False{}), Word.adc(32n, y, x, False{}, False{}), St.adc.comm(32n, x, y, False{}))

def carry.comm.go(n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {W.out(n, a, b, False{}, c) == W.out(n, b, a, False{}, c) : Bool}:
  match n a b c:
    case 0n WNil{} WNil{} False{}: {==}
    case 0n WNil{} WNil{} True{}: {==}
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb} False{}: carry.comm.go(p, ta, tb, False{})
    case 1n++p WCon{False{}, +ta} WCon{False{}, +tb} True{}: carry.comm.go(p, ta, tb, False{})
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb} False{}: carry.comm.go(p, ta, tb, False{})
    case 1n++p WCon{False{}, +ta} WCon{True{}, +tb} True{}: carry.comm.go(p, ta, tb, True{})
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb} False{}: carry.comm.go(p, ta, tb, False{})
    case 1n++p WCon{True{}, +ta} WCon{False{}, +tb} True{}: carry.comm.go(p, ta, tb, True{})
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb} False{}: carry.comm.go(p, ta, tb, True{})
    case 1n++p WCon{True{}, +ta} WCon{True{}, +tb} True{}: carry.comm.go(p, ta, tb, True{})

def carry.comm(a: U32, b: U32) -> {H.carry(a, b) == H.carry(b, a) : Bool}:
  match a b:
    case U32{+x} U32{+y}: carry.comm.go(32n, x, y, False{})

def u32.add.ge_l(+a: U32, +b: U32, h: {H.carry(a, b) == False{} : Bool}) ->
  {U32.is_ge(U32.add(a, b), a) == True{} : Bool}:
  %Equal.sym(U32, U32.add(a, b), U32.add(b, a), u32.add.comm(a, b)) : {U32.is_ge(_, a) == True{} : Bool}
  Equal.trans(Bool, U32.is_ge(U32.add(b, a), a), Bool.not(H.carry(b, a)), True{}, Su.over(b, a),
    Equal.cong(Bool, Bool, x => Bool.not(x), H.carry(b, a), False{},
      Equal.trans(Bool, H.carry(b, a), H.carry(a, b), False{}, carry.comm(b, a), h)))

def u32.add.zero.l(a: U32) -> {U32.add(0, a) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.zero(32n), w, False{}, False{}), w,
        Equal.trans(Word(32n), Word.adc(32n, Word.zero(32n), w, False{}, False{}), Word.adc(32n, w, Word.zero(32n), False{}, False{}), w,
          St.adc.comm(32n, Word.zero(32n), w, False{}), W.adc.zero(32n, w)))

def carry.zero.l(+a: U32) -> {H.carry(0, a) == False{} : Bool}:
  Equal.trans(Bool, H.carry(0, a), H.carry(a, 0), False{}, carry.comm(0, a), H.carry.zero(a))

def adc.inc.go(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, W.adc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), adc.inc.go(p, t))

def plus.zero.t(a: U32) -> {H.plus(a, 0, True{}) == U32.inc(a) : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, Word.zero(32n), False{}, True{}), Word.inc(32n, w), adc.inc.go(32n, w))

# 64-bit unsigned comparison via 32-bit halves
# --------------------------------------------

def w64.cmp.hi(+a: Word(64n), +b: Word(64n)) ->
  {Word.cmp(64n, a, b) == W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))) : Cmp}:
  %H.eta(a) : {Word.cmp(64n, _, b) == W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))) : Cmp}
  %H.eta(b) : {Word.cmp(64n, H.W64(St.Hi(a), St.Lo(a)), _) == W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))) : Cmp}
  H.cmp(St.Hi(a), St.Lo(a), St.Hi(b), St.Lo(b))

def u64.ge.of_hi_lt(+a: Word(64n), +b: Word(64n), h: {U32.is_lt(St.Hi(a), St.Hi(b)) == True{} : Bool}) ->
  {XW.U64.ge_u(a, b) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, b), W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))), w64.cmp.hi(a, b)) :
    {Cmp.is_ge(_) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(St.Hi(a), St.Hi(b)), LT{}, u32.lt.cmp(St.Hi(a), St.Hi(b), h)) :
    {Cmp.is_ge(W.seq(_, U32.cmp(St.Lo(a), St.Lo(b)))) == False{} : Bool}
  {==}

def u64.le.of_hi_gt(+a: Word(64n), +b: Word(64n), h: {U32.is_lt(St.Hi(b), St.Hi(a)) == True{} : Bool}) ->
  {XW.U64.le_u(a, b) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, b), W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))), w64.cmp.hi(a, b)) :
    {Cmp.is_le(_) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(St.Hi(a), St.Hi(b)), GT{}, u32.gt.cmp(St.Hi(a), St.Hi(b), h)) :
    {Cmp.is_le(W.seq(_, U32.cmp(St.Lo(a), St.Lo(b)))) == False{} : Bool}
  {==}

def u64.le.of_hi_lt(+a: Word(64n), +b: Word(64n), h: {U32.is_lt(St.Hi(a), St.Hi(b)) == True{} : Bool}) ->
  {XW.U64.le_u(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, b), W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))), w64.cmp.hi(a, b)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(St.Hi(a), St.Hi(b)), LT{}, u32.lt.cmp(St.Hi(a), St.Hi(b), h)) :
    {Cmp.is_le(W.seq(_, U32.cmp(St.Lo(a), St.Lo(b)))) == True{} : Bool}
  {==}

def u64.ge.of_hi_gt(+a: Word(64n), +b: Word(64n), h: {U32.is_lt(St.Hi(b), St.Hi(a)) == True{} : Bool}) ->
  {XW.U64.ge_u(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, a, b), W.seq(U32.cmp(St.Hi(a), St.Hi(b)), U32.cmp(St.Lo(a), St.Lo(b))), w64.cmp.hi(a, b)) :
    {Cmp.is_ge(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(St.Hi(a), St.Hi(b)), GT{}, u32.gt.cmp(St.Hi(a), St.Hi(b), h)) :
    {Cmp.is_ge(W.seq(_, U32.cmp(St.Lo(a), St.Lo(b)))) == True{} : Bool}
  {==}

def u64.ge.same_hi(+h: U32, +l1: U32, +l2: U32, hl: {U32.is_ge(l1, l2) == True{} : Bool}) ->
  {XW.U64.ge_u(H.W64(h, l1), H.W64(h, l2)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(h, l1), H.W64(h, l2)), W.seq(U32.cmp(h, h), U32.cmp(l1, l2)), H.cmp(h, l1, h, l2)) :
    {Cmp.is_ge(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(h, h), EQ{}, u32.cmp.same(h)) : {Cmp.is_ge(W.seq(_, U32.cmp(l1, l2))) == True{} : Bool}
  hl

def u64.le.same_hi(+h: U32, +l1: U32, +l2: U32, hl: {U32.is_le(l1, l2) == True{} : Bool}) ->
  {XW.U64.le_u(H.W64(h, l1), H.W64(h, l2)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(h, l1), H.W64(h, l2)), W.seq(U32.cmp(h, h), U32.cmp(l1, l2)), H.cmp(h, l1, h, l2)) :
    {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(h, h), EQ{}, u32.cmp.same(h)) : {Cmp.is_le(W.seq(_, U32.cmp(l1, l2))) == True{} : Bool}
  hl

def u64.ge.hi(+h: U32, +l: U32, +k: U32, hk: {U32.is_ge(h, k) == True{} : Bool}) ->
  {XW.U64.ge_u(H.W64(h, l), H.W64(k, 0)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(64n, H.W64(h, l), H.W64(k, 0)), W.seq(U32.cmp(h, k), U32.cmp(l, 0)), H.cmp(h, l, k, 0)) :
    {Cmp.is_ge(_) == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_ge(W.seq(U32.cmp(h, k), U32.cmp(l, 0))), Cmp.is_ge(U32.cmp(h, k)),
    H.ge.hi.of(U32.cmp(h, k), U32.cmp(l, 0), H.ge.zero(l))) : {_ == True{} : Bool}
  hk

def u64.ge.of_le(+a: Word(64n), +b: Word(64n), h: {XW.U64.le_u(b, a) == True{} : Bool}) ->
  {XW.U64.ge_u(a, b) == True{} : Bool}:
  cmp.ge.of_le(64n, a, b, h)

# Exact VMA list during execution
# -------------------------------

def Shl16(p: Word(64n)) -> Word(64n):
  Sd.Word.shl_by(64n, 16n, p)

def PagesOk(p: Word(64n)) -> Data:
  {XW.U64.le_u(p, XW.U64.of_u32(65536)) == True{} : Bool}

def Vmas.base(p0: Word(64n), p1: Word(64n), bss: U32, lo: U32, hi: U32) -> List<&2, XM.Vma>:
  [
    XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}},
    XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}},
    El.Stack.vma(),
    El.Data.vma(bss),
    El.Code.vma(lo, hi)
  ]

def Vmas.of(batch: Maybe<&2, Word(64n)>, p0: Word(64n), p1: Word(64n), bss: U32, lo: U32, hi: U32) -> List<&2, XM.Vma>:
  match batch:
    case None{}: Vmas.base(p0, p1, bss, lo, hi)
    case Some{cap}: Con{XM.Vma{St.Batch.va(), cap, True{}, True{}, False{}}, Vmas.base(p0, p1, bss, lo, hi)}

def vmas.can.exec(batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32, +rip: Word(64n)) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi), rip, XW.U64.one(), False{}, False{}, True{}) ==
   XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}) : Bool}:
  match batch:
    case None{}: Dc.or.false.r(XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}))
    case Some{_}: Dc.or.false.r(XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}))

def vmas.exec_at.same(n: Nat, +b1: Maybe<&2, Word(64n)>, +b2: Maybe<&2, Word(64n)>,
  +p0a: Word(64n), +p0b: Word(64n), +p1a: Word(64n), +p1b: Word(64n),
  +bss1: U32, +bss2: U32, +lo: U32, +hi: U32, +rip: Word(64n),
  h: Dc.ExecAt(n, Vmas.of(b1, p0a, p1a, bss1, lo, hi), rip)) ->
  Dc.ExecAt(n, Vmas.of(b2, p0b, p1b, bss2, lo, hi), rip):
  match n:
    case 0n: Unit{}
    case 1n++p:
      (h0, rest) = h
      +e1 = vmas.can.exec(b1, p0a, p1a, bss1, lo, hi, rip)
      +e2 = vmas.can.exec(b2, p0b, p1b, bss2, lo, hi, rip)
      +h0b = Equal.trans(Bool,
        XM.Vmas.can(Vmas.of(b2, p0b, p1b, bss2, lo, hi), rip, XW.U64.one(), False{}, False{}, True{}),
        XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}),
        True{}, e2,
        Equal.trans(Bool,
          XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}),
          XM.Vmas.can(Vmas.of(b1, p0a, p1a, bss1, lo, hi), rip, XW.U64.one(), False{}, False{}, True{}),
          True{}, Equal.sym(Bool, XM.Vmas.can(Vmas.of(b1, p0a, p1a, bss1, lo, hi), rip, XW.U64.one(), False{}, False{}, True{}),
            XM.Vma.covers(El.Code.vma(lo, hi), rip, XW.U64.one(), False{}, False{}, True{}), e1), h0))
      (h0b, vmas.exec_at.same(p, b1, b2, p0a, p0b, p1a, p1b, bss1, bss2, lo, hi, Word.add(64n, rip, XW.U64.one()), rest))

def vmas.resize.heap(batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p0b: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32) ->
  {XM.Vmas.resize(Vmas.of(batch, p0, p1, bss, lo, hi), St.Heap.va(), Shl16(p0b)) ==
   Some{Vmas.of(batch, p0b, p1, bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>}:
  match batch:
    case None{}: {==}
    case Some{_}: {==}

def vmas.resize.flat(batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +p1b: Word(64n), +bss: U32, +lo: U32, +hi: U32) ->
  {XM.Vmas.resize(Vmas.of(batch, p0, p1, bss, lo, hi), St.Flat.va(), Shl16(p1b)) ==
   Some{Vmas.of(batch, p0, p1b, bss, lo, hi)} : Maybe<&2, List<&2, XM.Vma>>}:
  match batch:
    case None{}: {==}
    case Some{_}: {==}

# Stack & Data/BSS VMA coverage
# -----------------------------

def stack.end_eq(+a: Word(64n), +sz: U32) ->
  {Word.add(64n, a, H.W64(0, sz)) == H.W64(H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)) : Word(64n)}:
  %H.eta(a) : {Word.add(64n, _, H.W64(0, sz)) == H.W64(H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)) : Word(64n)}
  H.add(St.Hi(a), St.Lo(a), 0, sz)

def stack.ge_a.if(c: Bool, +a: Word(64n), +sz: U32,
  +ec: {H.carry(St.Lo(a), sz) == c : Bool}, +hhi: {U32.is_lt(St.Hi(a), 32767) == True{} : Bool}) ->
  K.P2({XW.U64.ge_u(Word.add(64n, a, H.W64(0, sz)), a) == True{} : Bool},
       {XW.U64.le_u(Word.add(64n, a, H.W64(0, sz)), H.W64(32768, 0)) == True{} : Bool}):
  match c:
    case False{}:
      +e_end = stack.end_eq(a, sz)
      +e_hi: {H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)) == St.Hi(a) : U32} =
        Equal.trans(U32, H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Hi(a), 0), St.Hi(a),
          (%Equal.sym(Bool, H.carry(St.Lo(a), sz), False{}, ec) : {H.plus(St.Hi(a), 0, _) == U32.add(St.Hi(a), 0) : U32}; H.plus.f(St.Hi(a), 0)),
          H.u32.add.zero(St.Hi(a)))
      +eq1: {Word.add(64n, a, H.W64(0, sz)) == H.W64(St.Hi(a), U32.add(St.Lo(a), sz)) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, a, H.W64(0, sz)),
          H.W64(H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)),
          H.W64(St.Hi(a), U32.add(St.Lo(a), sz)), e_end,
          Equal.cong(U32, Word(64n), x => H.W64(x, U32.add(St.Lo(a), sz)), H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), St.Hi(a), e_hi))
      +p1: {XW.U64.ge_u(Word.add(64n, a, H.W64(0, sz)), a) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, sz)), H.W64(St.Hi(a), U32.add(St.Lo(a), sz)), eq1) : {XW.U64.ge_u(_, a) == True{} : Bool};
         %H.eta(a) : {XW.U64.ge_u(H.W64(St.Hi(a), U32.add(St.Lo(a), sz)), _) == True{} : Bool};
         u64.ge.same_hi(St.Hi(a), U32.add(St.Lo(a), sz), St.Lo(a), u32.add.ge_l(St.Lo(a), sz, ec)))
      +p2: {XW.U64.le_u(Word.add(64n, a, H.W64(0, sz)), H.W64(32768, 0)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, sz)), H.W64(St.Hi(a), U32.add(St.Lo(a), sz)), eq1) : {XW.U64.le_u(_, H.W64(32768, 0)) == True{} : Bool};
         u64.le.of_hi_lt(H.W64(St.Hi(a), U32.add(St.Lo(a), sz)), H.W64(32768, 0),
           (%Equal.sym(U32, St.Hi(H.W64(St.Hi(a), U32.add(St.Lo(a), sz))), St.Hi(a), H.hi.of(St.Hi(a), U32.add(St.Lo(a), sz))) :
             {U32.is_lt(_, 32768) == True{} : Bool};
            Q.lt.trans(St.Hi(a), 32767, 32768, hhi, {==}))))
      (p1, p2)
    case True{}:
      +e_end = stack.end_eq(a, sz)
      +e_hi: {H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)) == U32.inc(St.Hi(a)) : U32} =
        (%Equal.sym(Bool, H.carry(St.Lo(a), sz), True{}, ec) : {H.plus(St.Hi(a), 0, _) == U32.inc(St.Hi(a)) : U32}; plus.zero.t(St.Hi(a)))
      +eq1: {Word.add(64n, a, H.W64(0, sz)) == H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)) : Word(64n)} =
        Equal.trans(Word(64n), Word.add(64n, a, H.W64(0, sz)),
          H.W64(H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.add(St.Lo(a), sz)),
          H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)), e_end,
          Equal.cong(U32, Word(64n), x => H.W64(x, U32.add(St.Lo(a), sz)), H.plus(St.Hi(a), 0, H.carry(St.Lo(a), sz)), U32.inc(St.Hi(a)), e_hi))
      +p1: {XW.U64.ge_u(Word.add(64n, a, H.W64(0, sz)), a) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, sz)), H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)), eq1) : {XW.U64.ge_u(_, a) == True{} : Bool};
         u64.ge.of_hi_gt(H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)), a,
           (%Equal.sym(U32, St.Hi(H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz))), U32.inc(St.Hi(a)), H.hi.of(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz))) :
             {U32.is_lt(St.Hi(a), _) == True{} : Bool};
            u32.lt.inc(St.Hi(a), Q.lt.trans(St.Hi(a), 32767, 4294967295, hhi, {==})))))
      +p2: {XW.U64.le_u(Word.add(64n, a, H.W64(0, sz)), H.W64(32768, 0)) == True{} : Bool} =
        (%Equal.sym(Word(64n), Word.add(64n, a, H.W64(0, sz)), H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)), eq1) : {XW.U64.le_u(_, H.W64(32768, 0)) == True{} : Bool};
         u64.le.of_hi_lt(H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz)), H.W64(32768, 0),
           (%Equal.sym(U32, St.Hi(H.W64(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz))), U32.inc(St.Hi(a)), H.hi.of(U32.inc(St.Hi(a)), U32.add(St.Lo(a), sz))) :
             {U32.is_lt(_, 32768) == True{} : Bool};
            u32.lt.inc_lt(St.Hi(a), 32767, hhi, {==}))))
      (p1, p2)

def perm_ok.rw(nr: Bool, nw: Bool) ->
  {XM.Vma.perm_ok(XM.Vma{Word.zero(64n), Word.zero(64n), True{}, True{}, False{}}, nr, nw, False{}) == True{} : Bool}:
  match nr nw:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def vmas.can.of_base(batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool,
  hb: {XM.Vmas.can(Vmas.base(p0, p1, bss, lo, hi), a, sz, nr, nw, False{}) == True{} : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi), a, sz, nr, nw, False{}) == True{} : Bool}:
  match batch:
    case None{}: hb
    case Some{+cap}: Xm.vmas.can.tail(XM.Vma{St.Batch.va(), cap, True{}, True{}, False{}}, Vmas.base(p0, p1, bss, lo, hi), a, sz, nr, nw, False{}, hb)

def vmas.can.stack(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: Word(64n), +sz: U32, +nr: Bool, +nw: Bool,
  hlo: {U32.is_ge(St.Hi(a), 28672) == True{} : Bool},
  hhi: {U32.is_lt(St.Hi(a), 32767) == True{} : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  +hs = stack.ge_a.if(H.carry(St.Lo(a), sz), a, sz, {==}, hhi)
  +h_ge_a = K.p2.fst({XW.U64.ge_u(Word.add(64n, a, H.W64(0, sz)), a) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, a, H.W64(0, sz)), H.W64(32768, 0)) == True{} : Bool}, hs)
  +h_le_vend = K.p2.snd({XW.U64.ge_u(Word.add(64n, a, H.W64(0, sz)), a) == True{} : Bool}, {XW.U64.le_u(Word.add(64n, a, H.W64(0, sz)), H.W64(32768, 0)) == True{} : Bool}, hs)
  +h_ge_base: {XW.U64.ge_u(a, H.W64(28672, 0)) == True{} : Bool} =
    (%H.eta(a) : {XW.U64.ge_u(_, H.W64(28672, 0)) == True{} : Bool}; u64.ge.hi(St.Hi(a), St.Lo(a), 28672, hlo))
  +end = Word.add(64n, a, H.W64(0, sz))
  +h_cov: {XM.Vma.covers(El.Stack.vma(), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, XM.Vma.perm_ok(El.Stack.vma(), nr, nw, False{}), True{}, perm_ok.rw(nr, nw)) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(end, a), Bool.and(XW.U64.ge_u(a, H.W64(28672, 0)), XW.U64.le_u(end, H.W64(32768, 0))))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(end, a), True{}, h_ge_a) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(a, H.W64(28672, 0)), XW.U64.le_u(end, H.W64(32768, 0)))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(a, H.W64(28672, 0)), True{}, h_ge_base) :
      {Bool.and(_, XW.U64.le_u(end, H.W64(32768, 0))) == True{} : Bool};
     h_le_vend)
  vmas.can.of_base(batch, p0, p1, bss, lo, hi, a, H.W64(0, sz), nr, nw,
    Xm.vmas.can.tail(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}},
      [XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
      Xm.vmas.can.tail(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}},
        [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
        Xm.vmas.can.head(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{}, h_cov))))

def vmas.can.data(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +off: U32, +sz: U32, +nr: Bool, +nw: Bool,
  +hnc: {H.carry(off, sz) == False{} : Bool},
  hle: {U32.is_le(U32.add(off, sz), bss) == True{} : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi), H.W64(256, off), H.W64(0, sz), nr, nw, False{}) == True{} : Bool}:
  +a = H.W64(256, off)
  +end = Word.add(64n, a, H.W64(0, sz))
  +vend = Word.add(64n, St.Data.va(), H.W64(0, bss))
  +e_end: {end == H.W64(256, U32.add(off, sz)) : Word(64n)} =
    Equal.trans(Word(64n), end, H.W64(H.plus(256, 0, H.carry(off, sz)), U32.add(off, sz)), H.W64(256, U32.add(off, sz)),
      H.add(256, off, 0, sz),
      (%Equal.sym(Bool, H.carry(off, sz), False{}, hnc) : {H.W64(H.plus(256, 0, _), U32.add(off, sz)) == H.W64(256, U32.add(off, sz)) : Word(64n)}; {==}))
  +e_vend: {vend == H.W64(256, bss) : Word(64n)} =
    Equal.trans(Word(64n), vend, H.W64(H.plus(256, 0, H.carry(0, bss)), U32.add(0, bss)), H.W64(256, bss),
      H.add(256, 0, 0, bss),
      (%Equal.sym(Bool, H.carry(0, bss), False{}, carry.zero.l(bss)) :
        {H.W64(H.plus(256, 0, _), U32.add(0, bss)) == H.W64(256, bss) : Word(64n)};
       Equal.cong(U32, Word(64n), x => H.W64(256, x), U32.add(0, bss), bss, u32.add.zero.l(bss))))
  +h_ge_a: {XW.U64.ge_u(end, a) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(256, U32.add(off, sz)), e_end) : {XW.U64.ge_u(_, a) == True{} : Bool};
     u64.ge.same_hi(256, U32.add(off, sz), off, u32.add.ge_l(off, sz, hnc)))
  +h_ge_base: {XW.U64.ge_u(a, St.Data.va()) == True{} : Bool} =
    u64.ge.same_hi(256, off, 0, H.ge.zero(off))
  +h_le_vend: {XW.U64.le_u(end, vend) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, H.W64(256, U32.add(off, sz)), e_end) : {XW.U64.le_u(_, vend) == True{} : Bool};
     %Equal.sym(Word(64n), vend, H.W64(256, bss), e_vend) : {XW.U64.le_u(H.W64(256, U32.add(off, sz)), _) == True{} : Bool};
     u64.le.same_hi(256, U32.add(off, sz), bss, hle))
  +h_cov: {XM.Vma.covers(El.Data.vma(bss), a, H.W64(0, sz), nr, nw, False{}) == True{} : Bool} =
    (%Equal.sym(Bool, XM.Vma.perm_ok(El.Data.vma(bss), nr, nw, False{}), True{}, perm_ok.rw(nr, nw)) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(end, a), Bool.and(XW.U64.ge_u(a, St.Data.va()), XW.U64.le_u(end, vend)))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(end, a), True{}, h_ge_a) :
      {Bool.and(_, Bool.and(XW.U64.ge_u(a, St.Data.va()), XW.U64.le_u(end, vend))) == True{} : Bool};
     %Equal.sym(Bool, XW.U64.ge_u(a, St.Data.va()), True{}, h_ge_base) :
      {Bool.and(_, XW.U64.le_u(end, vend)) == True{} : Bool};
     h_le_vend)
  vmas.can.of_base(batch, p0, p1, bss, lo, hi, a, H.W64(0, sz), nr, nw,
    Xm.vmas.can.tail(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}},
      [XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
      Xm.vmas.can.tail(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}},
        [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
        Xm.vmas.can.tail(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{},
          Xm.vmas.can.head(El.Data.vma(bss), [El.Code.vma(lo, hi)], a, H.W64(0, sz), nr, nw, False{}, h_cov)))))

# Pure bit-vector Shl16 and Wasm.Mem.fits <-> Vmas.can (Heap & Flat)
# ------------------------------------------------------------------

# If w <= cat(k, m, bound, zero(m)), then high(k, m, w) == zero(m)
def le_pad_zero.if(z: Bool, +k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), +bnd: Word(k),
  ez: {W.is_zero(m, Sd.Word.high(k, m, w)) == z : Bool},
  h: {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.cat(k, m, bnd, Word.zero(m)))) == True{} : Bool}) ->
  {Sd.Word.high(k, m, w) == Word.zero(m) : Word(m)}:
  match z:
    case True{}:
      W.zero.eq(m, Sd.Word.high(k, m, w), ez)
    case False{}:
      +hgt = cmp.is_gt.eq(Word.cmp(m, Sd.Word.high(k, m, w), Word.zero(m)), EN.zero.gt(m, Sd.Word.high(k, m, w), ez))
      +h1: {Cmp.is_le(W.seq(Word.cmp(m, Sd.Word.high(k, m, w), Word.zero(m)), Word.cmp(k, Sd.Word.low(k, m, w), bnd))) == True{} : Bool} =
        (%W.cmp.cat(k, m, Sd.Word.low(k, m, w), bnd, Sd.Word.high(k, m, w), Word.zero(m)) : {Cmp.is_le(_) == True{} : Bool};
         %Equal.sym(Word(Nat.add(k, m)), Sd.Word.cat(k, m, Sd.Word.low(k, m, w), Sd.Word.high(k, m, w)), w, W.cat.eta(k, m, w)) :
           {Cmp.is_le(Word.cmp(Nat.add(k, m), _, Sd.Word.cat(k, m, bnd, Word.zero(m)))) == True{} : Bool}; h)
      +h2: {False{} == True{} : Bool} =
        (%hgt : {Cmp.is_le(W.seq(_, Word.cmp(k, Sd.Word.low(k, m, w), bnd))) == True{} : Bool}; h1)
      K.ff({Sd.Word.high(k, m, w) == Word.zero(m) : Word(m)}, h2)

def le_pad_zero(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), +bnd: Word(k),
  h: {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.cat(k, m, bnd, Word.zero(m)))) == True{} : Bool}) ->
  {Sd.Word.high(k, m, w) == Word.zero(m) : Word(m)}:
  le_pad_zero.if(W.is_zero(m, Sd.Word.high(k, m, w)), k, m, w, bnd, {==}, h)

# Concrete cat associativity for 16n and 17n (1 single pattern match, O(1) checking)
def cat.assoc4(+b: Nat, +c: Nat, x: Word(4n), +y: Word(b), +z: Word(c)) ->
  {Sd.Word.cat(Nat.add(4n, b), c, Sd.Word.cat(4n, b, x, y), z) ==
   Sd.Word.cat(4n, Nat.add(b, c), x, Sd.Word.cat(b, c, y, z)) : Word(Nat.add(4n, Nat.add(b, c)))}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def cat.assoc16(+b: Nat, +c: Nat, x: Word(16n), +y: Word(b), +z: Word(c)) ->
  {Sd.Word.cat(Nat.add(16n, b), c, Sd.Word.cat(16n, b, x, y), z) ==
   Sd.Word.cat(16n, Nat.add(b, c), x, Sd.Word.cat(b, c, y, z)) : Word(Nat.add(16n, Nat.add(b, c)))}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}: {==}

def cat.assoc17(+b: Nat, +c: Nat, x: Word(17n), +y: Word(b), +z: Word(c)) ->
  {Sd.Word.cat(Nat.add(17n, b), c, Sd.Word.cat(17n, b, x, y), z) ==
   Sd.Word.cat(17n, Nat.add(b, c), x, Sd.Word.cat(b, c, y, z)) : Word(Nat.add(17n, Nat.add(b, c)))}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}: {==}

def shl.put.zero(m: Nat, +c: Bool) ->
  {Word.shl.put(1n+m, c, Word.zero(1n+m)) == WCon{c, Word.zero(m)} : Word(1n+m)}:
  match m:
    case 0n: {==}
    case 1n++p:
      W.con.eq(1n+p, c, Word.shl.put(1n+p, False{}, Word.zero(1n+p)), WCon{False{}, Word.zero(p)}, shl.put.zero(p, False{}))

def shl.put.zeros(i: Nat, +n: Nat, +b: Word(n), +r: Word(n), h: {Word.shl.put(n, False{}, b) == r : Word(n)}) ->
  {Word.shl.put(Nat.add(i, n), False{}, Sd.Word.cat(i, n, Word.zero(i), b)) == Sd.Word.cat(i, n, Word.zero(i), r) : Word(Nat.add(i, n))}:
  match i:
    case 0n: h
    case 1n++q:
      W.con.eq(Nat.add(q, n), False{}, Word.shl.put(Nat.add(q, n), False{}, Sd.Word.cat(q, n, Word.zero(q), b)),
        Sd.Word.cat(q, n, Word.zero(q), r), shl.put.zeros(q, n, b, r, h))

def shl.put.p17(+m: Nat, p17: Word(17n), +c: Bool) ->
  {Word.shl.put(Nat.add(17n, 1n+m), c, Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m))) ==
   WCon{c, Sd.Word.cat(17n, m, p17, Word.zero(m))} : Word(Nat.add(18n, m))}:
  match p17:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7,
         WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WNil{}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(1n+m), Word(Nat.add(18n, m)),
        t => WCon{c, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7,
             WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, t}}}}}}}}}}}}}}}}},
        Word.shl.put(1n+m, b16, Word.zero(1n+m)), WCon{b16, Word.zero(m)}, shl.put.zero(m, b16))

def shl.step_i(+i: Nat, +m: Nat, +p17: Word(17n)) ->
  {Word.shl(Nat.add(i, Nat.add(17n, 1n+m)), Sd.Word.cat(i, Nat.add(17n, 1n+m), Word.zero(i), Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m)))) ==
   Sd.Word.cat(i, Nat.add(18n, m), Word.zero(i), WCon{False{}, Sd.Word.cat(17n, m, p17, Word.zero(m))}) : Word(Nat.add(i, Nat.add(18n, m)))}:
  Equal.trans(Word(Nat.add(i, Nat.add(18n, m))),
    Word.shl(Nat.add(i, Nat.add(18n, m)), Sd.Word.cat(i, Nat.add(18n, m), Word.zero(i), Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m)))),
    Word.shl.put(Nat.add(i, Nat.add(18n, m)), False{}, Sd.Word.cat(i, Nat.add(18n, m), Word.zero(i), Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m)))),
    Sd.Word.cat(i, Nat.add(18n, m), Word.zero(i), WCon{False{}, Sd.Word.cat(17n, m, p17, Word.zero(m))}),
    Q.shl.put(Nat.add(i, Nat.add(18n, m)), Sd.Word.cat(i, Nat.add(18n, m), Word.zero(i), Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m)))),
    shl.put.zeros(i, Nat.add(18n, m), Sd.Word.cat(17n, 1n+m, p17, Word.zero(1n+m)), WCon{False{}, Sd.Word.cat(17n, m, p17, Word.zero(m))},
      shl.put.p17(m, p17, False{})))

def shl16.zero47(+p17: Word(17n)) ->
  {Shl16(Sd.Word.cat(17n, 47n, p17, Word.zero(47n))) ==
   Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))) : Word(64n)}:
  +w0 = Sd.Word.cat(0n, 64n, Word.zero(0n), Sd.Word.cat(17n, 47n, p17, Word.zero(47n)))
  +w1 = Sd.Word.cat(1n, 63n, Word.zero(1n), Sd.Word.cat(17n, 46n, p17, Word.zero(46n)))
  +w2 = Sd.Word.cat(2n, 62n, Word.zero(2n), Sd.Word.cat(17n, 45n, p17, Word.zero(45n)))
  +w3 = Sd.Word.cat(3n, 61n, Word.zero(3n), Sd.Word.cat(17n, 44n, p17, Word.zero(44n)))
  +w4 = Sd.Word.cat(4n, 60n, Word.zero(4n), Sd.Word.cat(17n, 43n, p17, Word.zero(43n)))
  +w5 = Sd.Word.cat(5n, 59n, Word.zero(5n), Sd.Word.cat(17n, 42n, p17, Word.zero(42n)))
  +w6 = Sd.Word.cat(6n, 58n, Word.zero(6n), Sd.Word.cat(17n, 41n, p17, Word.zero(41n)))
  +w7 = Sd.Word.cat(7n, 57n, Word.zero(7n), Sd.Word.cat(17n, 40n, p17, Word.zero(40n)))
  +w8 = Sd.Word.cat(8n, 56n, Word.zero(8n), Sd.Word.cat(17n, 39n, p17, Word.zero(39n)))
  +w9 = Sd.Word.cat(9n, 55n, Word.zero(9n), Sd.Word.cat(17n, 38n, p17, Word.zero(38n)))
  +w10 = Sd.Word.cat(10n, 54n, Word.zero(10n), Sd.Word.cat(17n, 37n, p17, Word.zero(37n)))
  +w11 = Sd.Word.cat(11n, 53n, Word.zero(11n), Sd.Word.cat(17n, 36n, p17, Word.zero(36n)))
  +w12 = Sd.Word.cat(12n, 52n, Word.zero(12n), Sd.Word.cat(17n, 35n, p17, Word.zero(35n)))
  +w13 = Sd.Word.cat(13n, 51n, Word.zero(13n), Sd.Word.cat(17n, 34n, p17, Word.zero(34n)))
  +w14 = Sd.Word.cat(14n, 50n, Word.zero(14n), Sd.Word.cat(17n, 33n, p17, Word.zero(33n)))
  +w15 = Sd.Word.cat(15n, 49n, Word.zero(15n), Sd.Word.cat(17n, 32n, p17, Word.zero(32n)))
  +w16 = Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n)))
  %Equal.sym(Word(64n), Word.shl(64n, w0), w1, shl.step_i(0n, 46n, p17)) : {Sd.Word.shl_by(64n, 15n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w1), w2, shl.step_i(1n, 45n, p17)) : {Sd.Word.shl_by(64n, 14n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w2), w3, shl.step_i(2n, 44n, p17)) : {Sd.Word.shl_by(64n, 13n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w3), w4, shl.step_i(3n, 43n, p17)) : {Sd.Word.shl_by(64n, 12n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w4), w5, shl.step_i(4n, 42n, p17)) : {Sd.Word.shl_by(64n, 11n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w5), w6, shl.step_i(5n, 41n, p17)) : {Sd.Word.shl_by(64n, 10n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w6), w7, shl.step_i(6n, 40n, p17)) : {Sd.Word.shl_by(64n, 9n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w7), w8, shl.step_i(7n, 39n, p17)) : {Sd.Word.shl_by(64n, 8n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w8), w9, shl.step_i(8n, 38n, p17)) : {Sd.Word.shl_by(64n, 7n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w9), w10, shl.step_i(9n, 37n, p17)) : {Sd.Word.shl_by(64n, 6n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w10), w11, shl.step_i(10n, 36n, p17)) : {Sd.Word.shl_by(64n, 5n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w11), w12, shl.step_i(11n, 35n, p17)) : {Sd.Word.shl_by(64n, 4n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w12), w13, shl.step_i(12n, 34n, p17)) : {Sd.Word.shl_by(64n, 3n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w13), w14, shl.step_i(13n, 33n, p17)) : {Sd.Word.shl_by(64n, 2n, _) == w16 : Word(64n)}
  %Equal.sym(Word(64n), Word.shl(64n, w14), w15, shl.step_i(14n, 32n, p17)) : {Sd.Word.shl_by(64n, 1n, _) == w16 : Word(64n)}
  shl.step_i(15n, 31n, p17)

def pages_ok.decomp(+p: Word(64n), hp: PagesOk(p)) ->
  {p == Sd.Word.cat(17n, 47n, Sd.Word.low(17n, 47n, p), Word.zero(47n)) : Word(64n)}:
  +bnd: Word(17n) = Sd.Word.cat(16n, 1n, Word.zero(16n), WCon{True{}, WNil{}})
  +hz = le_pad_zero(17n, 47n, p, bnd, hp)
  Equal.trans(Word(64n), p, Sd.Word.cat(17n, 47n, Sd.Word.low(17n, 47n, p), Sd.Word.high(17n, 47n, p)),
    Sd.Word.cat(17n, 47n, Sd.Word.low(17n, 47n, p), Word.zero(47n)),
    Equal.sym(Word(64n), Sd.Word.cat(17n, 47n, Sd.Word.low(17n, 47n, p), Sd.Word.high(17n, 47n, p)), p, W.cat.eta(17n, 47n, p)),
    Equal.cong(Word(47n), Word(64n), z => Sd.Word.cat(17n, 47n, Sd.Word.low(17n, 47n, p), z), Sd.Word.high(17n, 47n, p), Word.zero(47n), hz))

def pad16.shl16(+p: Word(64n), hp: PagesOk(p)) ->
  {Sd.Word.pad(64n, 16n, Shl16(p)) == WmM.Wasm.Mem.size_bytes(p) : Word(80n)}:
  +p17 = Sd.Word.low(17n, 47n, p)
  +ep = pages_ok.decomp(p, hp)
  %Equal.sym(Word(64n), p, Sd.Word.cat(17n, 47n, p17, Word.zero(47n)), ep) :
    {Sd.Word.pad(64n, 16n, Shl16(_)) == WmM.Wasm.Mem.size_bytes(_) : Word(80n)}
  %Equal.sym(Word(64n), Shl16(Sd.Word.cat(17n, 47n, p17, Word.zero(47n))),
    Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))), shl16.zero47(p17)) :
    {Sd.Word.pad(64n, 16n, _) == Sd.Word.cat(16n, 64n, Word.zero(16n), Sd.Word.cat(17n, 47n, p17, Word.zero(47n))) : Word(80n)}
  Equal.trans(Word(80n),
    Sd.Word.pad(64n, 16n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n)))),
    Sd.Word.cat(64n, 16n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))), Word.zero(16n)),
    Sd.Word.cat(16n, 64n, Word.zero(16n), Sd.Word.cat(17n, 47n, p17, Word.zero(47n))),
    W.pad.cat(64n, 16n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n)))),
    Equal.trans(Word(80n),
      Sd.Word.cat(64n, 16n, Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))), Word.zero(16n)),
      Sd.Word.cat(16n, 64n, Word.zero(16n), Sd.Word.cat(48n, 16n, Sd.Word.cat(17n, 31n, p17, Word.zero(31n)), Word.zero(16n))),
      Sd.Word.cat(16n, 64n, Word.zero(16n), Sd.Word.cat(17n, 47n, p17, Word.zero(47n))),
      cat.assoc16(48n, 16n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n)), Word.zero(16n)),
      Equal.cong(Word(64n), Word(80n), z => Sd.Word.cat(16n, 64n, Word.zero(16n), z),
        Sd.Word.cat(48n, 16n, Sd.Word.cat(17n, 31n, p17, Word.zero(31n)), Word.zero(16n)),
        Sd.Word.cat(17n, 47n, p17, Word.zero(47n)),
        Equal.trans(Word(64n),
          Sd.Word.cat(48n, 16n, Sd.Word.cat(17n, 31n, p17, Word.zero(31n)), Word.zero(16n)),
          Sd.Word.cat(17n, 47n, p17, Sd.Word.cat(31n, 16n, Word.zero(31n), Word.zero(16n))),
          Sd.Word.cat(17n, 47n, p17, Word.zero(47n)),
          cat.assoc17(31n, 16n, p17, Word.zero(31n), Word.zero(16n)),
          Equal.cong(Word(47n), Word(64n), z => Sd.Word.cat(17n, 47n, p17, z),
            Sd.Word.cat(31n, 16n, Word.zero(31n), Word.zero(16n)), Word.zero(47n), W.zero.cat(31n, 16n))))))

def hi.bit1(b32: Word(1n)) -> {U32.is_le(U32{Sd.Word.cat(1n, 31n, b32, Word.zero(31n))}, 1) == True{} : Bool}:
  match b32:
    case WCon{False{}, WNil{}}: {==}
    case WCon{True{}, WNil{}}: {==}

def shl16.hi_le1(+p: Word(64n), hp: PagesOk(p)) -> {U32.is_le(St.Hi(Shl16(p)), 1) == True{} : Bool}:
  +p17 = Sd.Word.low(17n, 47n, p)
  +ep = pages_ok.decomp(p, hp)
  %Equal.sym(Word(64n), p, Sd.Word.cat(17n, 47n, p17, Word.zero(47n)), ep) : {U32.is_le(St.Hi(Shl16(_)), 1) == True{} : Bool}
  %Equal.sym(Word(64n), Shl16(Sd.Word.cat(17n, 47n, p17, Word.zero(47n))),
    Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))), shl16.zero47(p17)) :
    {U32.is_le(St.Hi(_), 1) == True{} : Bool}
  +p16 = Sd.Word.low(16n, 1n, p17)
  +b16 = Sd.Word.high(16n, 1n, p17)
  +e17 = W.cat.eta(16n, 1n, p17)
  +ecat: {Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))) ==
          Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n))) : Word(64n)} =
    (%e17 : {Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, _, Word.zero(31n))) ==
             Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n))) : Word(64n)};
     Equal.trans(Word(64n),
       Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, Sd.Word.cat(16n, 1n, p16, b16), Word.zero(31n))),
       Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(16n, 32n, p16, Sd.Word.cat(1n, 31n, b16, Word.zero(31n)))),
       Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n))),
       Equal.cong(Word(48n), Word(64n), z => Sd.Word.cat(16n, 48n, Word.zero(16n), z),
         Sd.Word.cat(17n, 31n, Sd.Word.cat(16n, 1n, p16, b16), Word.zero(31n)),
         Sd.Word.cat(16n, 32n, p16, Sd.Word.cat(1n, 31n, b16, Word.zero(31n))),
         cat.assoc16(1n, 31n, p16, b16, Word.zero(31n))),
       Equal.sym(Word(64n),
         Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n))),
         Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(16n, 32n, p16, Sd.Word.cat(1n, 31n, b16, Word.zero(31n)))),
         cat.assoc16(16n, 32n, Word.zero(16n), p16, Sd.Word.cat(1n, 31n, b16, Word.zero(31n))))))
  %Equal.sym(Word(64n), Sd.Word.cat(16n, 48n, Word.zero(16n), Sd.Word.cat(17n, 31n, p17, Word.zero(31n))),
    Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n))), ecat) :
    {U32.is_le(St.Hi(_), 1) == True{} : Bool}
  %Equal.sym(Word(32n), Sd.Word.high(32n, 32n, Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n)))),
    Sd.Word.cat(1n, 31n, b16, Word.zero(31n)), W.high.cat(32n, 32n, Sd.Word.cat(16n, 16n, Word.zero(16n), p16), Sd.Word.cat(1n, 31n, b16, Word.zero(31n)))) :
    {U32.is_le(U32{_}, 1) == True{} : Bool}
  hi.bit1(b16)

# Eliminator for U32 <= 1 (either 0 or 1)
def bit1.elim.go(P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  h: {U32.is_le(Dc.Reg4(b0, b1, b2, b3), 1) == True{} : Bool}, f0: P(0), f1: P(1)) -> P(Dc.Reg4(b0, b1, b2, b3)):
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: f0
    case True{} False{} False{} False{}: f1
    case False{} True{} False{} False{}: K.ff(P(2), h)
    case True{} True{} False{} False{}: K.ff(P(3), h)
    case False{} False{} True{} False{}: K.ff(P(4), h)
    case True{} False{} True{} False{}: K.ff(P(5), h)
    case False{} True{} True{} False{}: K.ff(P(6), h)
    case True{} True{} True{} False{}: K.ff(P(7), h)
    case False{} False{} False{} True{}: K.ff(P(8), h)
    case True{} False{} False{} True{}: K.ff(P(9), h)
    case False{} True{} False{} True{}: K.ff(P(10), h)
    case True{} True{} False{} True{}: K.ff(P(11), h)
    case False{} False{} True{} True{}: K.ff(P(12), h)
    case True{} False{} True{} True{}: K.ff(P(13), h)
    case False{} True{} True{} True{}: K.ff(P(14), h)
    case True{} True{} True{} True{}: K.ff(P(15), h)

def bit1.elim(P: U32 -> Type, +u: U32, +hu: {U32.is_le(u, 1) == True{} : Bool}, f0: P(0), f1: P(1)) -> P(u):
  Dc.reg.elim(r => {U32.is_le(r, 1) == True{} : Bool} -> P(r), u, Q.le.lt.trans(u, 1, 16, hu, {==}),
    b0 => b1 => b2 => b3 => h => bit1.elim.go(P, b0, b1, b2, b3, h, f0, f1), hu)

def bit2.elim.go(P: U32 -> Type, b0: Bool, b1: Bool, b2: Bool, b3: Bool,
  h: {U32.is_le(Dc.Reg4(b0, b1, b2, b3), 2) == True{} : Bool}, f0: P(0), f1: P(1), f2: P(2)) -> P(Dc.Reg4(b0, b1, b2, b3)):
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: f0
    case True{} False{} False{} False{}: f1
    case False{} True{} False{} False{}: f2
    case True{} True{} False{} False{}: K.ff(P(3), h)
    case False{} False{} True{} False{}: K.ff(P(4), h)
    case True{} False{} True{} False{}: K.ff(P(5), h)
    case False{} True{} True{} False{}: K.ff(P(6), h)
    case True{} True{} True{} False{}: K.ff(P(7), h)
    case False{} False{} False{} True{}: K.ff(P(8), h)
    case True{} False{} False{} True{}: K.ff(P(9), h)
    case False{} True{} False{} True{}: K.ff(P(10), h)
    case True{} True{} False{} True{}: K.ff(P(11), h)
    case False{} False{} True{} True{}: K.ff(P(12), h)
    case True{} False{} True{} True{}: K.ff(P(13), h)
    case False{} True{} True{} True{}: K.ff(P(14), h)
    case True{} True{} True{} True{}: K.ff(P(15), h)

def bit2.elim(P: U32 -> Type, +u: U32, +hu: {U32.is_le(u, 2) == True{} : Bool}, f0: P(0), f1: P(1), f2: P(2)) -> P(u):
  Dc.reg.elim(r => {U32.is_le(r, 2) == True{} : Bool} -> P(r), u, Q.le.lt.trans(u, 2, 16, hu, {==}),
    b0 => b1 => b2 => b3 => h => bit2.elim.go(P, b0, b1, b2, b3, h, f0, f1, f2), hu)

# Pure bit-vector carry=False whenever both MSBs are False!
def out.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m), +k: Bool) ->
  {W.out(Nat.add(n, m), Sd.Word.cat(n, m, a, c), Sd.Word.cat(n, m, b, d), False{}, k) ==
   W.out(m, c, d, False{}, W.out(n, a, b, False{}, k)) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb}:
      out.cat(p, m, ta, tb, c, d, W.out.next(x, y, k))

def out.next.ff(c: Bool) -> {W.out.next(False{}, False{}, c) == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}: {==}

def out.msb_false(+n: Nat, +a: Word(n), +b: Word(n), +k: Bool) ->
  {W.out(Nat.add(n, 1n), Sd.Word.cat(n, 1n, a, WCon{False{}, WNil{}}), Sd.Word.cat(n, 1n, b, WCon{False{}, WNil{}}), False{}, k) == False{} : Bool}:
  Equal.trans(Bool,
    W.out(Nat.add(n, 1n), Sd.Word.cat(n, 1n, a, WCon{False{}, WNil{}}), Sd.Word.cat(n, 1n, b, WCon{False{}, WNil{}}), False{}, k),
    W.out(1n, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, False{}, W.out(n, a, b, False{}, k)),
    False{},
    out.cat(n, 1n, a, b, WCon{False{}, WNil{}}, WCon{False{}, WNil{}}, k),
    out.next.ff(W.out(n, a, b, False{}, k)))

def lt_pow31.go(+w: Word(32n), hi1: Word(1n), ehi: {Sd.Word.high(31n, 1n, w) == hi1 : Word(1n)},
  h: {Cmp.is_lt(Word.cmp(32n, w, H.bits(2147483648))) == True{} : Bool}) ->
  {Sd.Word.high(31n, 1n, w) == Word.zero(1n) : Word(1n)}:
  match hi1:
    case WCon{False{}, WNil{}}: ehi
    case WCon{True{}, WNil{}}:
      +h1: {Cmp.is_lt(Word.cmp(32n, Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, w), WCon{True{}, WNil{}}), Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}}))) == True{} : Bool} =
        (%ehi : {Cmp.is_lt(Word.cmp(32n, Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, w), _), H.bits(2147483648))) == True{} : Bool};
         %Equal.sym(Word(32n), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, w), Sd.Word.high(31n, 1n, w)), w, W.cat.eta(31n, 1n, w)) :
           {Cmp.is_lt(Word.cmp(32n, _, H.bits(2147483648))) == True{} : Bool}; h)
      +h2: {Cmp.is_lt(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n))) == True{} : Bool} =
        (%W.cmp.cat(31n, 1n, Sd.Word.low(31n, 1n, w), Word.zero(31n), WCon{True{}, WNil{}}, WCon{True{}, WNil{}}) : {Cmp.is_lt(_) == True{} : Bool}; h1)
      +hge = EN.cmp.ge.zero(31n, Sd.Word.low(31n, 1n, w))
      +hnot: {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, Bool.not(Cmp.is_ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n)))), True{},
          Equal.cong(Bool, Bool, b => Bool.not(b), True{}, Cmp.is_ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n))), Equal.sym(Bool, Cmp.is_ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n))), True{}, hge)),
          Equal.trans(Bool, Bool.not(Cmp.is_ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n)))), Cmp.is_lt(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n))), True{},
            Equal.sym(Bool, Cmp.is_lt(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n))), Bool.not(Cmp.is_ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n)))), H.lt.ge(Word.cmp(31n, Sd.Word.low(31n, 1n, w), Word.zero(31n)))), h2))
      K.ff({Sd.Word.high(31n, 1n, w) == Word.zero(1n) : Word(1n)}, hnot)

def lt_pow31.msb_false(+u: U32, h: {U32.is_lt(u, 2147483648) == True{} : Bool}) ->
  {Sd.Word.high(31n, 1n, H.bits(u)) == Word.zero(1n) : Word(1n)}:
  match u:
    case U32{+w}: lt_pow31.go(w, Sd.Word.high(31n, 1n, w), {==}, h)

def cmp.pick.le(b: Bool) -> {Cmp.is_le(Bool.pick(Cmp, b, EQ{}, LT{})) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def off_k.no_carry(+off: U32, +k: U32, ho: {U32.is_lt(off, 2147483648) == True{} : Bool}, hk: {U32.is_le(k, 8) == True{} : Bool}) ->
  {H.carry(off, k) == False{} : Bool}:
  +h1 = lt_pow31.msb_false(off, ho)
  +h2 = lt_pow31.msb_false(k, Q.le.lt.trans(k, 8, 2147483648, hk, {==}))
  +eo: {H.bits(off) == Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), WCon{False{}, WNil{}}) : Word(32n)} =
    Equal.trans(Word(32n), H.bits(off), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), Sd.Word.high(31n, 1n, H.bits(off))),
      Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), WCon{False{}, WNil{}}),
      Equal.sym(Word(32n), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), Sd.Word.high(31n, 1n, H.bits(off))), H.bits(off), W.cat.eta(31n, 1n, H.bits(off))),
      Equal.cong(Word(1n), Word(32n), z => Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), z), Sd.Word.high(31n, 1n, H.bits(off)), WCon{False{}, WNil{}}, h1))
  +ek: {H.bits(k) == Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), WCon{False{}, WNil{}}) : Word(32n)} =
    Equal.trans(Word(32n), H.bits(k), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), Sd.Word.high(31n, 1n, H.bits(k))),
      Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), WCon{False{}, WNil{}}),
      Equal.sym(Word(32n), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), Sd.Word.high(31n, 1n, H.bits(k))), H.bits(k), W.cat.eta(31n, 1n, H.bits(k))),
      Equal.cong(Word(1n), Word(32n), z => Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), z), Sd.Word.high(31n, 1n, H.bits(k)), WCon{False{}, WNil{}}, h2))
  %Equal.sym(Word(32n), H.bits(off), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), WCon{False{}, WNil{}}), eo) :
    {W.out(32n, _, H.bits(k), False{}, False{}) == False{} : Bool}
  %Equal.sym(Word(32n), H.bits(k), Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(k)), WCon{False{}, WNil{}}), ek) :
    {W.out(32n, Sd.Word.cat(31n, 1n, Sd.Word.low(31n, 1n, H.bits(off)), WCon{False{}, WNil{}}), _, False{}, False{}) == False{} : Bool}
  out.msb_false(31n, Sd.Word.low(31n, 1n, H.bits(off)), Sd.Word.low(31n, 1n, H.bits(k)), False{})

# 64-bit -> 80-bit pad addition when Hi(x) <= 1 and Hi(y) <= 1 (no 64-bit carry!)
def out32.bit1(+hx: U32, +hy: U32, hx1: {U32.is_le(hx, 1) == True{} : Bool}, +hy1: {U32.is_le(hy, 1) == True{} : Bool}, c: Bool) ->
  {W.out(32n, H.bits(hx), H.bits(hy), False{}, c) == False{} : Bool}:
  match c:
    case False{}:
      bit1.elim(x => {W.out(32n, H.bits(x), H.bits(hy), False{}, False{}) == False{} : Bool}, hx, hx1,
        bit1.elim(y => {W.out(32n, H.bits(0), H.bits(y), False{}, False{}) == False{} : Bool}, hy, hy1, {==}, {==}),
        bit1.elim(y => {W.out(32n, H.bits(1), H.bits(y), False{}, False{}) == False{} : Bool}, hy, hy1, {==}, {==}))
    case True{}:
      bit1.elim(x => {W.out(32n, H.bits(x), H.bits(hy), False{}, True{}) == False{} : Bool}, hx, hx1,
        bit1.elim(y => {W.out(32n, H.bits(0), H.bits(y), False{}, True{}) == False{} : Bool}, hy, hy1, {==}, {==}),
        bit1.elim(y => {W.out(32n, H.bits(1), H.bits(y), False{}, True{}) == False{} : Bool}, hy, hy1, {==}, {==}))

def out64.hi_le1(+x: Word(64n), +y: Word(64n),
  hx: {U32.is_le(St.Hi(x), 1) == True{} : Bool}, hy: {U32.is_le(St.Hi(y), 1) == True{} : Bool}) ->
  {W.out(64n, x, y, False{}, False{}) == False{} : Bool}:
  %H.eta(x) : {W.out(64n, _, y, False{}, False{}) == False{} : Bool}
  %H.eta(y) : {W.out(64n, H.W64(St.Hi(x), St.Lo(x)), _, False{}, False{}) == False{} : Bool}
  %Equal.sym(Bool, W.out(64n, H.W64(St.Hi(x), St.Lo(x)), H.W64(St.Hi(y), St.Lo(y)), False{}, False{}),
    W.out(32n, H.bits(St.Hi(x)), H.bits(St.Hi(y)), False{}, W.out(32n, H.bits(St.Lo(x)), H.bits(St.Lo(y)), False{}, False{})),
    out.cat(32n, 32n, H.bits(St.Lo(x)), H.bits(St.Lo(y)), H.bits(St.Hi(x)), H.bits(St.Hi(y)), False{})) : {_ == False{} : Bool}
  out32.bit1(St.Hi(x), St.Hi(y), hx, hy, W.out(32n, H.bits(St.Lo(x)), H.bits(St.Lo(y)), False{}, False{}))

def pad16.add(+x: Word(64n), +y: Word(64n),
  hx: {U32.is_le(St.Hi(x), 1) == True{} : Bool}, hy: {U32.is_le(St.Hi(y), 1) == True{} : Bool}) ->
  {Word.add(80n, Sd.Word.pad(64n, 16n, x), Sd.Word.pad(64n, 16n, y)) == Sd.Word.pad(64n, 16n, Word.add(64n, x, y)) : Word(80n)}:
  %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, x), Sd.Word.cat(64n, 16n, x, Word.zero(16n)), W.pad.cat(64n, 16n, x)) :
    {Word.add(80n, _, Sd.Word.pad(64n, 16n, y)) == Sd.Word.pad(64n, 16n, Word.add(64n, x, y)) : Word(80n)}
  %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, y), Sd.Word.cat(64n, 16n, y, Word.zero(16n)), W.pad.cat(64n, 16n, y)) :
    {Word.add(80n, Sd.Word.cat(64n, 16n, x, Word.zero(16n)), _) == Sd.Word.pad(64n, 16n, Word.add(64n, x, y)) : Word(80n)}
  %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, Word.add(64n, x, y)), Sd.Word.cat(64n, 16n, Word.add(64n, x, y), Word.zero(16n)), W.pad.cat(64n, 16n, Word.add(64n, x, y))) :
    {Word.add(80n, Sd.Word.cat(64n, 16n, x, Word.zero(16n)), Sd.Word.cat(64n, 16n, y, Word.zero(16n))) == _ : Word(80n)}
  Equal.trans(Word(80n),
    Word.adc(80n, Sd.Word.cat(64n, 16n, x, Word.zero(16n)), Sd.Word.cat(64n, 16n, y, Word.zero(16n)), False{}, False{}),
    Sd.Word.cat(64n, 16n, Word.add(64n, x, y), Word.adc(16n, Word.zero(16n), Word.zero(16n), False{}, W.out(64n, x, y, False{}, False{}))),
    Sd.Word.cat(64n, 16n, Word.add(64n, x, y), Word.zero(16n)),
    W.adc.cat(64n, 16n, x, y, Word.zero(16n), Word.zero(16n), False{}, False{}),
    (%Equal.sym(Bool, W.out(64n, x, y, False{}, False{}), False{}, out64.hi_le1(x, y, hx, hy)) :
      {Sd.Word.cat(64n, 16n, Word.add(64n, x, y), Word.adc(16n, Word.zero(16n), Word.zero(16n), False{}, _)) ==
       Sd.Word.cat(64n, 16n, Word.add(64n, x, y), Word.zero(16n)) : Word(80n)}; {==}))

# Base addition, comparison cancellation, and 64-bit add associativity
def add.base_zero(+hb: U32, +x: Word(64n)) ->
  {Word.add(64n, H.W64(hb, 0), x) == H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)) : Word(64n)}:
  %H.eta(x) : {Word.add(64n, H.W64(hb, 0), _) == H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)) : Word(64n)}
  Equal.trans(Word(64n), Word.add(64n, H.W64(hb, 0), H.W64(St.Hi(x), St.Lo(x))),
    H.W64(H.plus(hb, St.Hi(x), H.carry(0, St.Lo(x))), U32.add(0, St.Lo(x))),
    H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)),
    H.add(hb, 0, St.Hi(x), St.Lo(x)),
    (%Equal.sym(Bool, H.carry(0, St.Lo(x)), False{}, carry.zero.l(St.Lo(x))) :
      {H.W64(H.plus(hb, St.Hi(x), _), U32.add(0, St.Lo(x))) == H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)) : Word(64n)};
     %Equal.sym(U32, H.plus(hb, St.Hi(x), False{}), U32.add(hb, St.Hi(x)), H.plus.f(hb, St.Hi(x))) :
      {H.W64(_, U32.add(0, St.Lo(x))) == H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)) : Word(64n)};
     Equal.cong(U32, Word(64n), z => H.W64(U32.add(hb, St.Hi(x)), z), U32.add(0, St.Lo(x)), St.Lo(x), u32.add.zero.l(St.Lo(x)))))

def cmp.add_base.u32(+hb: U32, +hx: U32, +hy: U32,
  hhb: Either<&2, &2, {hb == 512 : U32}, {hb == 514 : U32}>,
  hx2: {U32.is_le(hx, 2) == True{} : Bool}, +hy2: {U32.is_le(hy, 2) == True{} : Bool}) ->
  {U32.cmp(U32.add(hb, hx), U32.add(hb, hy)) == U32.cmp(hx, hy) : Cmp}:
  match hhb:
    case Inl{e512}:
      %Equal.sym(U32, hb, 512, e512) : {U32.cmp(U32.add(_, hx), U32.add(_, hy)) == U32.cmp(hx, hy) : Cmp}
      bit2.elim(x => {U32.cmp(U32.add(512, x), U32.add(512, hy)) == U32.cmp(x, hy) : Cmp}, hx, hx2,
        bit2.elim(y => {U32.cmp(U32.add(512, 0), U32.add(512, y)) == U32.cmp(0, y) : Cmp}, hy, hy2, {==}, {==}, {==}),
        bit2.elim(y => {U32.cmp(U32.add(512, 1), U32.add(512, y)) == U32.cmp(1, y) : Cmp}, hy, hy2, {==}, {==}, {==}),
        bit2.elim(y => {U32.cmp(U32.add(512, 2), U32.add(512, y)) == U32.cmp(2, y) : Cmp}, hy, hy2, {==}, {==}, {==}))
    case Inr{e514}:
      %Equal.sym(U32, hb, 514, e514) : {U32.cmp(U32.add(_, hx), U32.add(_, hy)) == U32.cmp(hx, hy) : Cmp}
      bit2.elim(x => {U32.cmp(U32.add(514, x), U32.add(514, hy)) == U32.cmp(x, hy) : Cmp}, hx, hx2,
        bit2.elim(y => {U32.cmp(U32.add(514, 0), U32.add(514, y)) == U32.cmp(0, y) : Cmp}, hy, hy2, {==}, {==}, {==}),
        bit2.elim(y => {U32.cmp(U32.add(514, 1), U32.add(514, y)) == U32.cmp(1, y) : Cmp}, hy, hy2, {==}, {==}, {==}),
        bit2.elim(y => {U32.cmp(U32.add(514, 2), U32.add(514, y)) == U32.cmp(2, y) : Cmp}, hy, hy2, {==}, {==}, {==}))

def cmp.add_base(+hb: U32, +x: Word(64n), +y: Word(64n),
  hhb: Either<&2, &2, {hb == 512 : U32}, {hb == 514 : U32}>,
  hx2: {U32.is_le(St.Hi(x), 2) == True{} : Bool}, hy2: {U32.is_le(St.Hi(y), 2) == True{} : Bool}) ->
  {Word.cmp(64n, Word.add(64n, H.W64(hb, 0), x), Word.add(64n, H.W64(hb, 0), y)) == Word.cmp(64n, x, y) : Cmp}:
  %Equal.sym(Word(64n), Word.add(64n, H.W64(hb, 0), x), H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)), add.base_zero(hb, x)) :
    {Word.cmp(64n, _, Word.add(64n, H.W64(hb, 0), y)) == Word.cmp(64n, x, y) : Cmp}
  %Equal.sym(Word(64n), Word.add(64n, H.W64(hb, 0), y), H.W64(U32.add(hb, St.Hi(y)), St.Lo(y)), add.base_zero(hb, y)) :
    {Word.cmp(64n, H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)), _) == Word.cmp(64n, x, y) : Cmp}
  Equal.trans(Cmp,
    Word.cmp(64n, H.W64(U32.add(hb, St.Hi(x)), St.Lo(x)), H.W64(U32.add(hb, St.Hi(y)), St.Lo(y))),
    W.seq(U32.cmp(U32.add(hb, St.Hi(x)), U32.add(hb, St.Hi(y))), U32.cmp(St.Lo(x), St.Lo(y))),
    Word.cmp(64n, x, y),
    H.cmp(U32.add(hb, St.Hi(x)), St.Lo(x), U32.add(hb, St.Hi(y)), St.Lo(y)),
    Equal.trans(Cmp,
      W.seq(U32.cmp(U32.add(hb, St.Hi(x)), U32.add(hb, St.Hi(y))), U32.cmp(St.Lo(x), St.Lo(y))),
      W.seq(U32.cmp(St.Hi(x), St.Hi(y)), U32.cmp(St.Lo(x), St.Lo(y))),
      Word.cmp(64n, x, y),
      Equal.cong(Cmp, Cmp, c => W.seq(c, U32.cmp(St.Lo(x), St.Lo(y))),
        U32.cmp(U32.add(hb, St.Hi(x)), U32.add(hb, St.Hi(y))), U32.cmp(St.Hi(x), St.Hi(y)),
        cmp.add_base.u32(hb, St.Hi(x), St.Hi(y), hhb, hx2, hy2)),
      Equal.sym(Cmp, Word.cmp(64n, x, y), W.seq(U32.cmp(St.Hi(x), St.Hi(y)), U32.cmp(St.Lo(x), St.Lo(y))), w64.cmp.hi(x, y))))

def cmp.pad16(+x: Word(64n), +y: Word(64n)) ->
  {Word.cmp(80n, Sd.Word.pad(64n, 16n, x), Sd.Word.pad(64n, 16n, y)) == Word.cmp(64n, x, y) : Cmp}:
  %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, x), Sd.Word.cat(64n, 16n, x, Word.zero(16n)), W.pad.cat(64n, 16n, x)) :
    {Word.cmp(80n, _, Sd.Word.pad(64n, 16n, y)) == Word.cmp(64n, x, y) : Cmp}
  %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, y), Sd.Word.cat(64n, 16n, y, Word.zero(16n)), W.pad.cat(64n, 16n, y)) :
    {Word.cmp(80n, Sd.Word.cat(64n, 16n, x, Word.zero(16n)), _) == Word.cmp(64n, x, y) : Cmp}
  Equal.trans(Cmp,
    Word.cmp(80n, Sd.Word.cat(64n, 16n, x, Word.zero(16n)), Sd.Word.cat(64n, 16n, y, Word.zero(16n))),
    W.seq(Word.cmp(16n, Word.zero(16n), Word.zero(16n)), Word.cmp(64n, x, y)),
    Word.cmp(64n, x, y),
    W.cmp.cat(64n, 16n, x, y, Word.zero(16n), Word.zero(16n)),
    {==})

def add64.assoc(+a: Word(64n), +b: Word(64n), +c: Word(64n)) ->
  {Word.add(64n, Word.add(64n, a, b), c) == Word.add(64n, a, Word.add(64n, b, c)) : Word(64n)}:
  +na = N.to(64n, a)
  +nb = N.to(64n, b)
  +nc = N.to(64n, c)
  %Q.inc.to(64n, a) : {Word.add(64n, Word.add(64n, _, b), c) == Word.add(64n, _, Word.add(64n, b, c)) : Word(64n)}
  %Q.inc.to(64n, b) : {Word.add(64n, Word.add(64n, N.from(64n, na), _), c) == Word.add(64n, N.from(64n, na), Word.add(64n, _, c)) : Word(64n)}
  %Q.inc.to(64n, c) : {Word.add(64n, Word.add(64n, N.from(64n, na), N.from(64n, nb)), _) == Word.add(64n, N.from(64n, na), Word.add(64n, N.from(64n, nb), _)) : Word(64n)}
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, N.from(64n, na), N.from(64n, nb)), N.from(64n, nc)),
    N.from(64n, Nat.add(Nat.add(na, nb), nc)),
    Word.add(64n, N.from(64n, na), Word.add(64n, N.from(64n, nb), N.from(64n, nc))),
    Equal.trans(Word(64n),
      Word.add(64n, Word.add(64n, N.from(64n, na), N.from(64n, nb)), N.from(64n, nc)),
      Word.add(64n, N.from(64n, Nat.add(na, nb)), N.from(64n, nc)),
      N.from(64n, Nat.add(Nat.add(na, nb), nc)),
      Equal.cong(Word(64n), Word(64n), z => Word.add(64n, z, N.from(64n, nc)), Word.add(64n, N.from(64n, na), N.from(64n, nb)), N.from(64n, Nat.add(na, nb)), N.add(na, nb, 64n)),
      N.add(Nat.add(na, nb), nc, 64n)),
    Equal.trans(Word(64n),
      N.from(64n, Nat.add(Nat.add(na, nb), nc)),
      N.from(64n, Nat.add(na, Nat.add(nb, nc))),
      Word.add(64n, N.from(64n, na), Word.add(64n, N.from(64n, nb), N.from(64n, nc))),
      Equal.cong(Nat, Word(64n), z => N.from(64n, z), Nat.add(Nat.add(na, nb), nc), Nat.add(na, Nat.add(nb, nc)), K.add.assoc(na, nb, nc)),
      Equal.sym(Word(64n),
        Word.add(64n, N.from(64n, na), Word.add(64n, N.from(64n, nb), N.from(64n, nc))),
        N.from(64n, Nat.add(na, Nat.add(nb, nc))),
        Equal.trans(Word(64n),
          Word.add(64n, N.from(64n, na), Word.add(64n, N.from(64n, nb), N.from(64n, nc))),
          Word.add(64n, N.from(64n, na), N.from(64n, Nat.add(nb, nc))),
          N.from(64n, Nat.add(na, Nat.add(nb, nc))),
          Equal.cong(Word(64n), Word(64n), z => Word.add(64n, N.from(64n, na), z), Word.add(64n, N.from(64n, nb), N.from(64n, nc)), N.from(64n, Nat.add(nb, nc)), N.add(nb, nc, 64n)),
          N.add(na, Nat.add(nb, nc), 64n)))))

def bool.hi_le1(b: Bool) -> {U32.is_le(H.plus(0, 0, b), 1) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def sum2.hi_le1(+a: U32, +b: U32) -> {U32.is_le(St.Hi(Word.add(64n, H.W64(0, a), H.W64(0, b))), 1) == True{} : Bool}:
  %Equal.sym(Word(64n), Word.add(64n, H.W64(0, a), H.W64(0, b)), H.W64(H.plus(0, 0, H.carry(a, b)), U32.add(a, b)), H.add(0, a, 0, b)) :
    {U32.is_le(St.Hi(_), 1) == True{} : Bool}
  %Equal.sym(U32, St.Hi(H.W64(H.plus(0, 0, H.carry(a, b)), U32.add(a, b))), H.plus(0, 0, H.carry(a, b)), H.hi.of(H.plus(0, 0, H.carry(a, b)), U32.add(a, b))) :
    {U32.is_le(_, 1) == True{} : Bool}
  bool.hi_le1(H.carry(a, b))

def sum3.hi_le2.c(c: Bool, +h: U32, hh: {U32.is_le(h, 1) == True{} : Bool}) ->
  {U32.is_le(H.plus(h, 0, c), 2) == True{} : Bool}:
  match c:
    case False{}: bit1.elim(u => {U32.is_le(H.plus(u, 0, False{}), 2) == True{} : Bool}, h, hh, {==}, {==})
    case True{}: bit1.elim(u => {U32.is_le(H.plus(u, 0, True{}), 2) == True{} : Bool}, h, hh, {==}, {==})

def sum3.hi_le2(+a: U32, +off: U32, +k: U32) ->
  {U32.is_le(St.Hi(Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k))), 2) == True{} : Bool}:
  +s = Word.add(64n, H.W64(0, a), H.W64(0, off))
  +eh: {St.Hi(Word.add(64n, s, H.W64(0, k))) == H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)) : U32} =
    Equal.trans(U32, St.Hi(Word.add(64n, s, H.W64(0, k))),
      St.Hi(H.W64(H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)), U32.add(St.Lo(s), k))),
      H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), Word.add(64n, s, H.W64(0, k)),
        H.W64(H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)), U32.add(St.Lo(s), k)),
        (%H.eta(s) : {Word.add(64n, _, H.W64(0, k)) == H.W64(H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)), U32.add(St.Lo(s), k)) : Word(64n)}; H.add(St.Hi(s), St.Lo(s), 0, k))),
      H.hi.of(H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)), U32.add(St.Lo(s), k)))
  %Equal.sym(U32, St.Hi(Word.add(64n, s, H.W64(0, k))), H.plus(St.Hi(s), 0, H.carry(St.Lo(s), k)), eh) : {U32.is_le(_, 2) == True{} : Bool}
  sum3.hi_le2.c(H.carry(St.Lo(s), k), St.Hi(s), sum2.hi_le1(a, off))

def sum3.eq(+a: U32, +off: U32, +k: U32, hnc: {H.carry(off, k) == False{} : Bool}) ->
  {Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)) == Word.add(64n, H.W64(0, a), H.W64(0, U32.add(off, k))) : Word(64n)}:
  +eok: {Word.add(64n, H.W64(0, off), H.W64(0, k)) == H.W64(0, U32.add(off, k)) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, H.W64(0, off), H.W64(0, k)), H.W64(H.plus(0, 0, H.carry(off, k)), U32.add(off, k)), H.W64(0, U32.add(off, k)),
      H.add(0, off, 0, k),
      (%Equal.sym(Bool, H.carry(off, k), False{}, hnc) : {H.W64(H.plus(0, 0, _), U32.add(off, k)) == H.W64(0, U32.add(off, k)) : Word(64n)}; {==}))
  Equal.trans(Word(64n),
    Word.add(64n, Word.add(64n, H.W64(0, a), H.W64(0, off)), H.W64(0, k)),
    Word.add(64n, H.W64(0, a), Word.add(64n, H.W64(0, off), H.W64(0, k))),
    Word.add(64n, H.W64(0, a), H.W64(0, U32.add(off, k))),
    add64.assoc(H.W64(0, a), H.W64(0, off), H.W64(0, k)),
    Equal.cong(Word(64n), Word(64n), z => Word.add(64n, H.W64(0, a), z), Word.add(64n, H.W64(0, off), H.W64(0, k)), H.W64(0, U32.add(off, k)), eok))

def covers.false_ge(+base: Word(64n), +len: Word(64n), +r: Bool, +w: Bool, +x: Bool,
  +addr: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool,
  h: {XW.U64.ge_u(addr, base) == False{} : Bool}) ->
  {XM.Vma.covers(XM.Vma{base, len, r, w, x}, addr, sz, nr, nw, nx) == False{} : Bool}:
  %Equal.sym(Bool, XW.U64.ge_u(addr, base), False{}, h) :
    {Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx),
      Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr),
        Bool.and(_, XW.U64.le_u(Word.add(64n, addr, sz), Word.add(64n, base, len))))) == False{} : Bool}
  Equal.trans(Bool,
    Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx), Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr), False{})),
    Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx), False{}),
    False{},
    Equal.cong(Bool, Bool, b => Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx), b),
      Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr), False{}), False{}, Dc.and.false.r(XW.U64.ge_u(Word.add(64n, addr, sz), addr))),
    Dc.and.false.r(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx)))

def covers.false_le(+base: Word(64n), +len: Word(64n), +r: Bool, +w: Bool, +x: Bool,
  +addr: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool,
  h: {XW.U64.le_u(Word.add(64n, addr, sz), Word.add(64n, base, len)) == False{} : Bool}) ->
  {XM.Vma.covers(XM.Vma{base, len, r, w, x}, addr, sz, nr, nw, nx) == False{} : Bool}:
  %Equal.sym(Bool, XW.U64.le_u(Word.add(64n, addr, sz), Word.add(64n, base, len)), False{}, h) :
    {Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx),
      Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr),
        Bool.and(XW.U64.ge_u(addr, base), _))) == False{} : Bool}
  +b1 = Dc.and.false.r(XW.U64.ge_u(addr, base))
  %Equal.sym(Bool, Bool.and(XW.U64.ge_u(addr, base), False{}), False{}, b1) :
    {Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx),
      Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr), _)) == False{} : Bool}
  +b2 = Dc.and.false.r(XW.U64.ge_u(Word.add(64n, addr, sz), addr))
  %Equal.sym(Bool, Bool.and(XW.U64.ge_u(Word.add(64n, addr, sz), addr), False{}), False{}, b2) :
    {Bool.and(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx), _) == False{} : Bool}
  Dc.and.false.r(XM.Vma.perm_ok(XM.Vma{base, len, r, w, x}, nr, nw, nx))

def code_vma.le_data(+lo: U32, +hi: U32,
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Data.va()) == True{} : Bool},
  +end: Word(64n), hend: {U32.is_lt(256, St.Hi(end)) == True{} : Bool}) ->
  {XW.U64.le_u(end, Word.add(64n, St.Code.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Code.va()))) == False{} : Bool}:
  +end0 = XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo)))
  %Equal.sym(Word(64n), Word.add(64n, St.Code.va(), Word.sub(64n, end0, St.Code.va())), end0, El.add.sub.cancel(64n, St.Code.va(), end0)) :
    {XW.U64.le_u(end, _) == False{} : Bool}
  +hlt: {Cmp.is_lt(Word.cmp(64n, St.Data.va(), end)) == True{} : Bool} =
    (%Equal.sym(Cmp, Word.cmp(64n, St.Data.va(), end), W.seq(U32.cmp(256, St.Hi(end)), U32.cmp(0, St.Lo(end))), w64.cmp.hi(St.Data.va(), end)) :
       {Cmp.is_lt(_) == True{} : Bool};
     %Equal.sym(Cmp, U32.cmp(256, St.Hi(end)), LT{}, u32.lt.cmp(256, St.Hi(end), hend)) :
       {Cmp.is_lt(W.seq(_, U32.cmp(0, St.Lo(end)))) == True{} : Bool}; {==})
  +hgt = cmp.trans.le_lt(64n, end0, St.Data.va(), end, hcode, hlt)
  cmp.lt.not_le(64n, end0, end, hgt)

def vmas.can.skip_batch(batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +addr: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +res: Bool,
  hlt516: {U32.is_lt(St.Hi(addr), 516) == True{} : Bool},
  hbase: {XM.Vmas.can(Vmas.base(p0, p1, bss, lo, hi), addr, sz, nr, nw, False{}) == res : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi), addr, sz, nr, nw, False{}) == res : Bool}:
  match batch:
    case None{}: hbase
    case Some{+cap}:
      +h_bat = covers.false_ge(St.Batch.va(), cap, True{}, True{}, False{}, addr, sz, nr, nw, False{},
        u64.ge.of_hi_lt(addr, St.Batch.va(), hlt516))
      %Equal.sym(Bool, XM.Vma.covers(XM.Vma{St.Batch.va(), cap, True{}, True{}, False{}}, addr, sz, nr, nw, False{}), False{}, h_bat) :
        {Bool.or(_, XM.Vmas.can(Vmas.base(p0, p1, bss, lo, hi), addr, sz, nr, nw, False{})) == res : Bool}
      hbase

# Pure bit-vector proof that Heap/Flat VMA covers == Wasm.Mem.fits!
def vmas.can.heap_flat.core(+hb: U32, +p: Word(64n), +a: U32, +off: U32, +k: U32, +nr: Bool, +nw: Bool,
  +hhb: Either<&2, &2, {hb == 512 : U32}, {hb == 514 : U32}>,
  +hp: PagesOk(p)) ->
  {XM.Vma.covers(XM.Vma{H.W64(hb, 0), Shl16(p), True{}, True{}, False{}},
     Word.add(64n, H.W64(hb, 0), Word.add(64n, H.W64(0, a), H.W64(0, off))), H.W64(0, k), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}:
  +s = Word.add(64n, H.W64(0, a), H.W64(0, off))
  +e = Word.add(64n, s, H.W64(0, k))
  +base = H.W64(hb, 0)
  +addr = Word.add(64n, base, s)
  +end = Word.add(64n, addr, H.W64(0, k))
  +vend = Word.add(64n, base, Shl16(p))
  +hs1 = sum2.hi_le1(a, off)
  +hs2: {U32.is_le(St.Hi(s), 2) == True{} : Bool} =
    bit1.elim(x => {U32.is_le(x, 2) == True{} : Bool}, St.Hi(s), hs1, {==}, {==})
  +he2 = sum3.hi_le2(a, off, k)
  +hp1 = shl16.hi_le1(p, hp)
  +hp2: {U32.is_le(St.Hi(Shl16(p)), 2) == True{} : Bool} =
    bit1.elim(x => {U32.is_le(x, 2) == True{} : Bool}, St.Hi(Shl16(p)), hp1, {==}, {==})
  +e_end: {end == Word.add(64n, base, e) : Word(64n)} = add64.assoc(base, s, H.W64(0, k))
  +h_es_ge: {XW.U64.ge_u(e, s) == True{} : Bool} =
    K.p2.fst({XW.U64.ge_u(Word.add(64n, s, H.W64(0, k)), s) == True{} : Bool},
      {XW.U64.le_u(Word.add(64n, s, H.W64(0, k)), H.W64(32768, 0)) == True{} : Bool},
      stack.ge_a.if(H.carry(St.Lo(s), k), s, k, {==}, Q.le.lt.trans(St.Hi(s), 1, 32767, hs1, {==})))
  +h_ge_addr: {XW.U64.ge_u(end, addr) == True{} : Bool} =
    (%Equal.sym(Word(64n), end, Word.add(64n, base, e), e_end) : {XW.U64.ge_u(_, addr) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(64n, Word.add(64n, base, e), Word.add(64n, base, s)), Word.cmp(64n, e, s), cmp.add_base(hb, e, s, hhb, he2, hs2)) :
       {Cmp.is_ge(_) == True{} : Bool};
     h_es_ge)
  +h_ge_base: {XW.U64.ge_u(addr, base) == True{} : Bool} =
    (%X.adc.zero(64n, base) : {XW.U64.ge_u(addr, _) == True{} : Bool};
     %Equal.sym(Cmp, Word.cmp(64n, Word.add(64n, base, s), Word.add(64n, base, Word.zero(64n))), Word.cmp(64n, s, Word.zero(64n)),
       cmp.add_base(hb, s, Word.zero(64n), hhb, hs2, {==})) : {Cmp.is_ge(_) == True{} : Bool};
     EN.cmp.ge.zero(64n, s))
  +e1 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c),
    Word.cmp(64n, Word.add(64n, base, e), Word.add(64n, base, Shl16(p))), Word.cmp(64n, e, Shl16(p)),
    cmp.add_base(hb, e, Shl16(p), hhb, he2, hp2))
  +e2 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c),
    Word.cmp(64n, e, Shl16(p)), Word.cmp(80n, Sd.Word.pad(64n, 16n, e), Sd.Word.pad(64n, 16n, Shl16(p))),
    Equal.sym(Cmp, Word.cmp(80n, Sd.Word.pad(64n, 16n, e), Sd.Word.pad(64n, 16n, Shl16(p))), Word.cmp(64n, e, Shl16(p)), cmp.pad16(e, Shl16(p))))
  +ha0: {U32.is_le(St.Hi(H.W64(0, a)), 1) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(H.W64(0, a)), 0, H.hi.of(0, a)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +ho0: {U32.is_le(St.Hi(H.W64(0, off)), 1) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(H.W64(0, off)), 0, H.hi.of(0, off)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +hk0: {U32.is_le(St.Hi(H.W64(0, k)), 1) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(H.W64(0, k)), 0, H.hi.of(0, k)) : {U32.is_le(_, 1) == True{} : Bool}; {==})
  +epad_s = pad16.add(H.W64(0, a), H.W64(0, off), ha0, ho0)
  +epad_e = Equal.trans(Word(80n),
    Word.add(80n, Word.add(80n, Sd.Word.pad(64n, 16n, H.W64(0, a)), Sd.Word.pad(64n, 16n, H.W64(0, off))), Sd.Word.pad(64n, 16n, H.W64(0, k))),
    Word.add(80n, Sd.Word.pad(64n, 16n, s), Sd.Word.pad(64n, 16n, H.W64(0, k))),
    Sd.Word.pad(64n, 16n, e),
    Equal.cong(Word(80n), Word(80n), z => Word.add(80n, z, Sd.Word.pad(64n, 16n, H.W64(0, k))),
      Word.add(80n, Sd.Word.pad(64n, 16n, H.W64(0, a)), Sd.Word.pad(64n, 16n, H.W64(0, off))), Sd.Word.pad(64n, 16n, s), epad_s),
    pad16.add(s, H.W64(0, k), hs1, hk0))
  +e3: {Cmp.is_le(Word.cmp(80n, Sd.Word.pad(64n, 16n, e), Sd.Word.pad(64n, 16n, Shl16(p)))) ==
        WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool} =
    (%epad_e : {Cmp.is_le(Word.cmp(80n, _, Sd.Word.pad(64n, 16n, Shl16(p)))) ==
      WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool};
     %Equal.sym(Word(80n), Sd.Word.pad(64n, 16n, Shl16(p)), WmM.Wasm.Mem.size_bytes(p), pad16.shl16(p, hp)) :
      {Cmp.is_le(Word.cmp(80n, Word.add(80n, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), WmM.Wasm.Mem.wide(H.W64(0, k))), _)) ==
       WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool};
     {==})
  +e_le: {XW.U64.le_u(end, vend) == WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool} =
    (%Equal.sym(Word(64n), end, Word.add(64n, base, e), e_end) : {XW.U64.le_u(_, vend) == WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool};
     Equal.trans(Bool, XW.U64.le_u(Word.add(64n, base, e), vend), Cmp.is_le(Word.cmp(64n, e, Shl16(p))),
       WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)),
       e1, Equal.trans(Bool, Cmp.is_le(Word.cmp(64n, e, Shl16(p))), Cmp.is_le(Word.cmp(80n, Sd.Word.pad(64n, 16n, e), Sd.Word.pad(64n, 16n, Shl16(p)))),
         WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)), e2, e3)))
  %Equal.sym(Bool, XM.Vma.perm_ok(XM.Vma{base, Shl16(p), True{}, True{}, False{}}, nr, nw, False{}), True{}, perm_ok.rw(nr, nw)) :
    {Bool.and(_, Bool.and(XW.U64.ge_u(end, addr), Bool.and(XW.U64.ge_u(addr, base), XW.U64.le_u(end, vend)))) ==
     WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}
  %Equal.sym(Bool, XW.U64.ge_u(end, addr), True{}, h_ge_addr) :
    {Bool.and(_, Bool.and(XW.U64.ge_u(addr, base), XW.U64.le_u(end, vend))) ==
     WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}
  %Equal.sym(Bool, XW.U64.ge_u(addr, base), True{}, h_ge_base) :
    {Bool.and(_, XW.U64.le_u(end, vend)) ==
     WmM.Wasm.Mem.fits(p, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}
  e_le

def vmas.can.heap(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: U32, +off: U32, +k: U32, +nr: Bool, +nw: Bool,
  hp0: PagesOk(p0),
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Data.va()) == True{} : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi),
     Word.add(64n, St.Heap.va(), Word.add(64n, H.W64(0, a), H.W64(0, off))), H.W64(0, k), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool}:
  +s = Word.add(64n, H.W64(0, a), H.W64(0, off))
  +e = Word.add(64n, s, H.W64(0, k))
  +addr = Word.add(64n, St.Heap.va(), s)
  +end = Word.add(64n, addr, H.W64(0, k))
  +hs1 = sum2.hi_le1(a, off)
  +he2 = sum3.hi_le2(a, off, k)
  +e_addr = add.base_zero(512, s)
  +e_end = Equal.trans(Word(64n), end, Word.add(64n, St.Heap.va(), e), H.W64(U32.add(512, St.Hi(e)), St.Lo(e)),
    add64.assoc(St.Heap.va(), s, H.W64(0, k)), add.base_zero(512, e))
  +hi_addr: {St.Hi(addr) == U32.add(512, St.Hi(s)) : U32} =
    Equal.trans(U32, St.Hi(addr), St.Hi(H.W64(U32.add(512, St.Hi(s)), St.Lo(s))), U32.add(512, St.Hi(s)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), addr, H.W64(U32.add(512, St.Hi(s)), St.Lo(s)), e_addr),
      H.hi.of(U32.add(512, St.Hi(s)), St.Lo(s)))
  +hi_end: {St.Hi(end) == U32.add(512, St.Hi(e)) : U32} =
    Equal.trans(U32, St.Hi(end), St.Hi(H.W64(U32.add(512, St.Hi(e)), St.Lo(e))), U32.add(512, St.Hi(e)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), end, H.W64(U32.add(512, St.Hi(e)), St.Lo(e)), e_end),
      H.hi.of(U32.add(512, St.Hi(e)), St.Lo(e)))
  +h_lt_514: {U32.is_lt(St.Hi(addr), 514) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(addr), U32.add(512, St.Hi(s)), hi_addr) : {U32.is_lt(_, 514) == True{} : Bool};
     bit1.elim(x => {U32.is_lt(U32.add(512, x), 514) == True{} : Bool}, St.Hi(s), hs1, {==}, {==}))
  +h_gt_256: {U32.is_lt(256, St.Hi(end)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(end), U32.add(512, St.Hi(e)), hi_end) : {U32.is_lt(256, _) == True{} : Bool};
     bit2.elim(x => {U32.is_lt(256, U32.add(512, x)) == True{} : Bool}, St.Hi(e), he2, {==}, {==}, {==}))
  +h_flat = covers.false_ge(St.Flat.va(), Shl16(p1), True{}, True{}, False{}, addr, H.W64(0, k), nr, nw, False{},
    u64.ge.of_hi_lt(addr, St.Flat.va(), h_lt_514))
  +h_stack = covers.false_ge(H.W64(28672, 0), H.W64(4096, 0), True{}, True{}, False{}, addr, H.W64(0, k), nr, nw, False{},
    u64.ge.of_hi_lt(addr, H.W64(28672, 0), Q.lt.trans(St.Hi(addr), 514, 28672, h_lt_514, {==})))
  +e_dvend: {Word.add(64n, St.Data.va(), H.W64(0, bss)) == H.W64(256, bss) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, bss)), H.W64(U32.add(256, St.Hi(H.W64(0, bss))), St.Lo(H.W64(0, bss))), H.W64(256, bss),
      add.base_zero(256, H.W64(0, bss)),
      (%Equal.sym(U32, St.Hi(H.W64(0, bss)), 0, H.hi.of(0, bss)) : {H.W64(U32.add(256, _), St.Lo(H.W64(0, bss))) == H.W64(256, bss) : Word(64n)};
       %Equal.sym(U32, St.Lo(H.W64(0, bss)), bss, H.lo.of(0, bss)) : {H.W64(256, _) == H.W64(256, bss) : Word(64n)}; {==}))
  +h_data = covers.false_le(St.Data.va(), H.W64(0, bss), True{}, True{}, False{}, addr, H.W64(0, k), nr, nw, False{},
    (%Equal.sym(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, bss)), H.W64(256, bss), e_dvend) : {XW.U64.le_u(end, _) == False{} : Bool};
     u64.le.of_hi_gt(end, H.W64(256, bss), (%Equal.sym(U32, St.Hi(H.W64(256, bss)), 256, H.hi.of(256, bss)) : {U32.is_lt(_, St.Hi(end)) == True{} : Bool}; h_gt_256))))
  +h_code = covers.false_le(St.Code.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Code.va()), True{}, False{}, True{},
    addr, H.W64(0, k), nr, nw, False{}, code_vma.le_data(lo, hi, hcode, end, h_gt_256))
  +h_tail: {XM.Vmas.can([El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, k), nr, nw, False{}) == False{} : Bool} =
    Xm.vmas.can.false(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, k), nr, nw, False{}, h_stack,
      Xm.vmas.can.false(El.Data.vma(bss), [El.Code.vma(lo, hi)], addr, H.W64(0, k), nr, nw, False{}, h_data,
        Xm.vmas.can.false(El.Code.vma(lo, hi), Nil{}, addr, H.W64(0, k), nr, nw, False{}, h_code, {==})))
  +h_heap = vmas.can.heap_flat.core(512, p0, a, off, k, nr, nw, Inl{{==}}, hp0)
  +h_base: {XM.Vmas.can(Vmas.base(p0, p1, bss, lo, hi), addr, H.W64(0, k), nr, nw, False{}) ==
            WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool} =
    (%Equal.sym(Bool, XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{}), False{}, h_flat) :
      {Bool.or(_, Bool.or(XM.Vma.covers(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{}),
        XM.Vmas.can([El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, k), nr, nw, False{}))) ==
       WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool};
     %Equal.sym(Bool, XM.Vmas.can([El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, k), nr, nw, False{}), False{}, h_tail) :
      {Bool.or(XM.Vma.covers(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{}), _) ==
       WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)) : Bool};
     Equal.trans(Bool,
       Bool.or(XM.Vma.covers(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{}), False{}),
       XM.Vma.covers(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{}),
       WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)),
       Dc.or.false.r(XM.Vma.covers(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, addr, H.W64(0, k), nr, nw, False{})), h_heap))
  vmas.can.skip_batch(batch, p0, p1, bss, lo, hi, addr, H.W64(0, k), nr, nw,
    WmM.Wasm.Mem.fits(p0, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, off))), H.W64(0, k)),
    Q.lt.trans(St.Hi(addr), 514, 516, h_lt_514, {==}), h_base)

def vmas.can.flat(+batch: Maybe<&2, Word(64n)>, +p0: Word(64n), +p1: Word(64n), +bss: U32, +lo: U32, +hi: U32,
  +a: U32, +nr: Bool, +nw: Bool,
  hp0: PagesOk(p0), hp1: PagesOk(p1),
  hcode: {XW.U64.le_u(XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Data.va()) == True{} : Bool}) ->
  {XM.Vmas.can(Vmas.of(batch, p0, p1, bss, lo, hi),
     Word.add(64n, St.Flat.va(), H.W64(0, a)), H.W64(0, 8), nr, nw, False{}) ==
   WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool}:
  +s = Word.add(64n, H.W64(0, a), H.W64(0, 0))
  +es: {s == H.W64(0, a) : Word(64n)} = X.adc.zero(64n, H.W64(0, a))
  +e = Word.add(64n, H.W64(0, a), H.W64(0, 8))
  +addr = Word.add(64n, St.Flat.va(), H.W64(0, a))
  +end = Word.add(64n, addr, H.W64(0, 8))
  +he1 = sum2.hi_le1(a, 8)
  +hp01 = shl16.hi_le1(p0, hp0)
  +e_addr: {addr == H.W64(514, a) : Word(64n)} =
    Equal.trans(Word(64n), addr, H.W64(U32.add(514, St.Hi(H.W64(0, a))), St.Lo(H.W64(0, a))), H.W64(514, a),
      add.base_zero(514, H.W64(0, a)),
      (%Equal.sym(U32, St.Hi(H.W64(0, a)), 0, H.hi.of(0, a)) : {H.W64(U32.add(514, _), St.Lo(H.W64(0, a))) == H.W64(514, a) : Word(64n)};
       %Equal.sym(U32, St.Lo(H.W64(0, a)), a, H.lo.of(0, a)) : {H.W64(514, _) == H.W64(514, a) : Word(64n)}; {==}))
  +e_end = Equal.trans(Word(64n), end, Word.add(64n, St.Flat.va(), e), H.W64(U32.add(514, St.Hi(e)), St.Lo(e)),
    add64.assoc(St.Flat.va(), H.W64(0, a), H.W64(0, 8)), add.base_zero(514, e))
  +hi_addr: {St.Hi(addr) == 514 : U32} =
    Equal.trans(U32, St.Hi(addr), St.Hi(H.W64(514, a)), 514, Equal.cong(Word(64n), U32, z => St.Hi(z), addr, H.W64(514, a), e_addr), H.hi.of(514, a))
  +hi_end: {St.Hi(end) == U32.add(514, St.Hi(e)) : U32} =
    Equal.trans(U32, St.Hi(end), St.Hi(H.W64(U32.add(514, St.Hi(e)), St.Lo(e))), U32.add(514, St.Hi(e)),
      Equal.cong(Word(64n), U32, z => St.Hi(z), end, H.W64(U32.add(514, St.Hi(e)), St.Lo(e)), e_end),
      H.hi.of(U32.add(514, St.Hi(e)), St.Lo(e)))
  +h_gt_513: {U32.is_lt(513, St.Hi(end)) == True{} : Bool} =
    (%Equal.sym(U32, St.Hi(end), U32.add(514, St.Hi(e)), hi_end) : {U32.is_lt(513, _) == True{} : Bool};
     bit1.elim(x => {U32.is_lt(513, U32.add(514, x)) == True{} : Bool}, St.Hi(e), he1, {==}, {==}))
  +h_gt_256 = Q.lt.trans(256, 513, St.Hi(end), {==}, h_gt_513)
  +h_heap = covers.false_le(St.Heap.va(), Shl16(p0), True{}, True{}, False{}, addr, H.W64(0, 8), nr, nw, False{},
    (%Equal.sym(Word(64n), Word.add(64n, St.Heap.va(), Shl16(p0)), H.W64(U32.add(512, St.Hi(Shl16(p0))), St.Lo(Shl16(p0))), add.base_zero(512, Shl16(p0))) :
      {XW.U64.le_u(end, _) == False{} : Bool};
     u64.le.of_hi_gt(end, H.W64(U32.add(512, St.Hi(Shl16(p0))), St.Lo(Shl16(p0))),
       (%Equal.sym(U32, St.Hi(H.W64(U32.add(512, St.Hi(Shl16(p0))), St.Lo(Shl16(p0)))), U32.add(512, St.Hi(Shl16(p0))),
          H.hi.of(U32.add(512, St.Hi(Shl16(p0))), St.Lo(Shl16(p0)))) : {U32.is_lt(_, St.Hi(end)) == True{} : Bool};
        Q.le.lt.trans(U32.add(512, St.Hi(Shl16(p0))), 513, St.Hi(end),
          bit1.elim(x => {U32.is_le(U32.add(512, x), 513) == True{} : Bool}, St.Hi(Shl16(p0)), hp01, {==}, {==}), h_gt_513)))))
  +h_stack = covers.false_ge(H.W64(28672, 0), H.W64(4096, 0), True{}, True{}, False{}, addr, H.W64(0, 8), nr, nw, False{},
    u64.ge.of_hi_lt(addr, H.W64(28672, 0), (%Equal.sym(U32, St.Hi(addr), 514, hi_addr) : {U32.is_lt(_, 28672) == True{} : Bool}; {==})))
  +e_dvend: {Word.add(64n, St.Data.va(), H.W64(0, bss)) == H.W64(256, bss) : Word(64n)} =
    Equal.trans(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, bss)), H.W64(U32.add(256, St.Hi(H.W64(0, bss))), St.Lo(H.W64(0, bss))), H.W64(256, bss),
      add.base_zero(256, H.W64(0, bss)),
      (%Equal.sym(U32, St.Hi(H.W64(0, bss)), 0, H.hi.of(0, bss)) : {H.W64(U32.add(256, _), St.Lo(H.W64(0, bss))) == H.W64(256, bss) : Word(64n)};
       %Equal.sym(U32, St.Lo(H.W64(0, bss)), bss, H.lo.of(0, bss)) : {H.W64(256, _) == H.W64(256, bss) : Word(64n)}; {==}))
  +h_data = covers.false_le(St.Data.va(), H.W64(0, bss), True{}, True{}, False{}, addr, H.W64(0, 8), nr, nw, False{},
    (%Equal.sym(Word(64n), Word.add(64n, St.Data.va(), H.W64(0, bss)), H.W64(256, bss), e_dvend) : {XW.U64.le_u(end, _) == False{} : Bool};
     u64.le.of_hi_gt(end, H.W64(256, bss), (%Equal.sym(U32, St.Hi(H.W64(256, bss)), 256, H.hi.of(256, bss)) : {U32.is_lt(_, St.Hi(end)) == True{} : Bool}; h_gt_256))))
  +h_code = covers.false_le(St.Code.va(), Word.sub(64n, XM.Page.round4k(Word.add(64n, St.Code.va(), H.W64(hi, lo))), St.Code.va()), True{}, False{}, True{},
    addr, H.W64(0, 8), nr, nw, False{}, code_vma.le_data(lo, hi, hcode, end, h_gt_256))
  +h_tail: {XM.Vmas.can([XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, 8), nr, nw, False{}) == False{} : Bool} =
    Xm.vmas.can.false(XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, [El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, 8), nr, nw, False{}, h_heap,
      Xm.vmas.can.false(El.Stack.vma(), [El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, 8), nr, nw, False{}, h_stack,
        Xm.vmas.can.false(El.Data.vma(bss), [El.Code.vma(lo, hi)], addr, H.W64(0, 8), nr, nw, False{}, h_data,
          Xm.vmas.can.false(El.Code.vma(lo, hi), Nil{}, addr, H.W64(0, 8), nr, nw, False{}, h_code, {==}))))
  +h_flat0 = vmas.can.heap_flat.core(514, p1, a, 0, 8, nr, nw, Inr{{==}}, hp1)
  +h_flat: {XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, 8), nr, nw, False{}) ==
            WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool} =
    (%es : {XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, Word.add(64n, St.Flat.va(), _), H.W64(0, 8), nr, nw, False{}) ==
            WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool}; h_flat0)
  +h_base: {XM.Vmas.can(Vmas.base(p0, p1, bss, lo, hi), addr, H.W64(0, 8), nr, nw, False{}) ==
            WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool} =
    (%Equal.sym(Bool, XM.Vmas.can([XM.Vma{St.Heap.va(), Shl16(p0), True{}, True{}, False{}}, El.Stack.vma(), El.Data.vma(bss), El.Code.vma(lo, hi)], addr, H.W64(0, 8), nr, nw, False{}), False{}, h_tail) :
      {Bool.or(XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, 8), nr, nw, False{}), _) ==
       WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)) : Bool};
     Equal.trans(Bool,
       Bool.or(XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, 8), nr, nw, False{}), False{}),
       XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, 8), nr, nw, False{}),
       WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)),
       Dc.or.false.r(XM.Vma.covers(XM.Vma{St.Flat.va(), Shl16(p1), True{}, True{}, False{}}, addr, H.W64(0, 8), nr, nw, False{})), h_flat))
  vmas.can.skip_batch(batch, p0, p1, bss, lo, hi, addr, H.W64(0, 8), nr, nw,
    WmM.Wasm.Mem.fits(p1, Word.add(80n, WmM.Wasm.Mem.wide(H.W64(0, a)), WmM.Wasm.Mem.wide(H.W64(0, 0))), H.W64(0, 8)),
    (%Equal.sym(U32, St.Hi(addr), 514, hi_addr) : {U32.is_lt(_, 516) == True{} : Bool}; {==}), h_base)
