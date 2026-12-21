import Base
import ../../Shared/shared.bend as Sd
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ../spec.bend as WS
import ./run_lists.bend as Ls
import ./run_names.bend as Nm

# Run: facts of numbers
# =====================
#
# Words compare as their numbers, and the number of a word, as a U32, is its
# low 32 bits: the old engine's pages (spec.bend: Sim.pages) against the
# model's (exec.bend: Wasm.limit32).

# the number of a bit x and A more bits
def bn(x: Bool, A: Nat) -> Nat:
  match x:
    case True{}:
      1n+Nat.double(A)
    case False{}:
      Nat.double(A)

def n2(x: Bool, y: Bool, A: Nat, B: Nat) -> {Nat.cmp(bn(x, A), bn(y, B)) == Word.cmp.fin(x, y, Nat.cmp(A, B)) : Cmp}:
  match x y:
    case True{} True{}:
      match A B:
        case 0n 0n:
          {==}
        case 0n 1n+b:
          {==}
        case 1n+a 0n:
          {==}
        case 1n+a 1n+b:
          n2(True{}, True{}, a, b)
    case True{} False{}:
      match A B:
        case 0n 0n:
          {==}
        case 0n 1n+b:
          {==}
        case 1n+a 0n:
          {==}
        case 1n+a 1n+b:
          n2(True{}, False{}, a, b)
    case False{} True{}:
      match A B:
        case 0n 0n:
          {==}
        case 0n 1n+b:
          {==}
        case 1n+a 0n:
          {==}
        case 1n+a 1n+b:
          n2(False{}, True{}, a, b)
    case False{} False{}:
      match A B:
        case 0n 0n:
          {==}
        case 0n 1n+b:
          {==}
        case 1n+a 0n:
          {==}
        case 1n+a 1n+b:
          n2(False{}, False{}, a, b)

def cmp.nat.c(x: Bool, y: Bool, +p: Nat, +at: Word(p), +bt: Word(p),
  ih: {Word.cmp(p, at, bt) == Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)) : Cmp}) ->
  {Word.cmp(1n+p, WCon{x, at}, WCon{y, bt}) == Nat.cmp(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt})) : Cmp}:
  match x y:
    case True{} True{}:
      +A = Word.to_nat(p, at)
      +B = Word.to_nat(p, bt)
      %Equal.sym(Cmp, Word.cmp(p, at, bt), Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih) : {Word.cmp.fin(True{}, True{}, _) == Nat.cmp(bn(True{}, A), bn(True{}, B)) : Cmp}
      Equal.sym(Cmp, Nat.cmp(bn(True{}, A), bn(True{}, B)), Word.cmp.fin(True{}, True{}, Nat.cmp(A, B)), n2(True{}, True{}, A, B))
    case True{} False{}:
      +A = Word.to_nat(p, at)
      +B = Word.to_nat(p, bt)
      %Equal.sym(Cmp, Word.cmp(p, at, bt), Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih) : {Word.cmp.fin(True{}, False{}, _) == Nat.cmp(bn(True{}, A), bn(False{}, B)) : Cmp}
      Equal.sym(Cmp, Nat.cmp(bn(True{}, A), bn(False{}, B)), Word.cmp.fin(True{}, False{}, Nat.cmp(A, B)), n2(True{}, False{}, A, B))
    case False{} True{}:
      +A = Word.to_nat(p, at)
      +B = Word.to_nat(p, bt)
      %Equal.sym(Cmp, Word.cmp(p, at, bt), Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih) : {Word.cmp.fin(False{}, True{}, _) == Nat.cmp(bn(False{}, A), bn(True{}, B)) : Cmp}
      Equal.sym(Cmp, Nat.cmp(bn(False{}, A), bn(True{}, B)), Word.cmp.fin(False{}, True{}, Nat.cmp(A, B)), n2(False{}, True{}, A, B))
    case False{} False{}:
      +A = Word.to_nat(p, at)
      +B = Word.to_nat(p, bt)
      %Equal.sym(Cmp, Word.cmp(p, at, bt), Nat.cmp(Word.to_nat(p, at), Word.to_nat(p, bt)), ih) : {Word.cmp.fin(False{}, False{}, _) == Nat.cmp(bn(False{}, A), bn(False{}, B)) : Cmp}
      Equal.sym(Cmp, Nat.cmp(bn(False{}, A), bn(False{}, B)), Word.cmp.fin(False{}, False{}, Nat.cmp(A, B)), n2(False{}, False{}, A, B))

# words compare as their numbers
def cmp.nat(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(n, a, b) == Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{x, +at} WCon{y, +bt}:
          cmp.nat.c(x, y, p, at, bt, cmp.nat(p, at, bt))

# Numbers as words
# ----------------

# the word of k bits of the number n, mod 2^k
def fn(+k: Nat, n: Nat) -> Word(k):
  match n:
    case 0n:
      Word.zero(k)
    case 1n+m:
      Word.inc(k, fn(k, m))

def from.fn(n: Nat) -> {U32.from_nat(n) == U32{fn(32n, n)} : U32}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(U32, U32.from_nat(m), U32{fn(32n, m)}, from.fn(m)) : {U32.inc(_) == U32{Word.inc(32n, fn(32n, m))} : U32}
      {==}

def fn.double(+k: Nat, A: Nat) -> {fn(1n+k, Nat.double(A)) == WCon{False{}, fn(k, A)} : Word(1n+k)}:
  match A:
    case 0n:
      {==}
    case 1n+a:
      %Equal.sym(Word(1n+k), fn(1n+k, Nat.double(a)), WCon{False{}, fn(k, a)}, fn.double(k, a)) : {Word.inc(1n+k, Word.inc(1n+k, _)) == WCon{False{}, Word.inc(k, fn(k, a))} : Word(1n+k)}
      {==}

def fn0(n: Nat) -> {fn(0n, n) == WNil{} : Word(0n)}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      {==}

def fn.low.c(x: Bool, +q: Nat, +m: Nat, +t: Word(Nat.add(q, m)),
  ih: {fn(q, Word.to_nat(Nat.add(q, m), t)) == Sd.Word.low(q, m, t) : Word(q)}) ->
  {fn(1n+q, Word.to_nat(Nat.add(1n+q, m), WCon{x, t})) == Sd.Word.low(1n+q, m, WCon{x, t}) : Word(1n+q)}:
  match x:
    case True{}:
      %Equal.sym(Word(1n+q), fn(1n+q, Nat.double(Word.to_nat(Nat.add(q, m), t))), WCon{False{}, fn(q, Word.to_nat(Nat.add(q, m), t))},
        fn.double(q, Word.to_nat(Nat.add(q, m), t))) : {Word.inc(1n+q, _) == WCon{True{}, Sd.Word.low(q, m, t)} : Word(1n+q)}
      %ih : {WCon{True{}, fn(q, Word.to_nat(Nat.add(q, m), t))} == WCon{True{}, _} : Word(1n+q)}
      {==}
    case False{}:
      %Equal.sym(Word(1n+q), fn(1n+q, Nat.double(Word.to_nat(Nat.add(q, m), t))), WCon{False{}, fn(q, Word.to_nat(Nat.add(q, m), t))},
        fn.double(q, Word.to_nat(Nat.add(q, m), t))) : {_ == WCon{False{}, Sd.Word.low(q, m, t)} : Word(1n+q)}
      %ih : {WCon{False{}, fn(q, Word.to_nat(Nat.add(q, m), t))} == WCon{False{}, _} : Word(1n+q)}
      {==}

# the word of the number of a word is its low bits
def fn.low(k: Nat, +m: Nat, w: Word(Nat.add(k, m))) -> {fn(k, Word.to_nat(Nat.add(k, m), w)) == Sd.Word.low(k, m, w) : Word(k)}:
  match k:
    case 0n:
      fn0(Word.to_nat(m, w))
    case 1n+(+q):
      match w:
        case WCon{x, +t}:
          fn.low.c(x, q, m, t, fn.low(q, m, t))

# the U32 of the number of a word of 64 bits is its low 32 bits
def u32.from(+p: Word(64n)) -> {U32.from_nat(Word.to_nat(64n, p)) == Ex.Wasm.u32(p) : U32}:
  %Equal.sym(U32, U32.from_nat(Word.to_nat(64n, p)), U32{fn(32n, Word.to_nat(64n, p))}, from.fn(Word.to_nat(64n, p))) : {_ == U32{Sd.Word.low(32n, 32n, p)} : U32}
  %fn.low(32n, 32n, p) : {U32{fn(32n, Word.to_nat(64n, p))} == U32{_} : U32}
  {==}

# Compares with a padded word
# ---------------------------

def ge0.c(c: Cmp, x: Bool, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_ge(Word.cmp.fin(x, False{}, c)) == True{} : Bool}:
  match c:
    case LT{}:
      Ls.ft({Cmp.is_ge(Word.cmp.fin(x, False{}, LT{})) == True{} : Bool}, h)
    case EQ{}:
      match x:
        case True{}:
          {==}
        case False{}:
          {==}
    case GT{}:
      {==}

# a word is at least 0
def ge0(m: Nat, w: Word(m)) -> {Cmp.is_ge(Word.cmp(m, w, Word.zero(m))) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      match w:
        case WCon{x, +t}:
          ge0.c(Word.cmp(q, t, Word.zero(q)), x, ge0(q, t))

def cz.c(c: Cmp, x: Bool, hge: {Cmp.is_ge(c) == True{} : Bool}, h: {Cmp.is_le(Word.cmp.fin(x, False{}, c)) == True{} : Bool}) ->
  {Word.cmp.fin(x, False{}, c) == EQ{} : Cmp}:
  match c:
    case LT{}:
      Ls.ft({Word.cmp.fin(x, False{}, LT{}) == EQ{} : Cmp}, hge)
    case EQ{}:
      match x:
        case True{}:
          Ls.ft({Word.cmp.fin(True{}, False{}, EQ{}) == EQ{} : Cmp}, h)
        case False{}:
          {==}
    case GT{}:
      Ls.ft({Word.cmp.fin(x, False{}, GT{}) == EQ{} : Cmp}, h)

# a word at most 0 is 0
def cz(m: Nat, w: Word(m), h: {Cmp.is_le(Word.cmp(m, w, Word.zero(m))) == True{} : Bool}) -> {Word.cmp(m, w, Word.zero(m)) == EQ{} : Cmp}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      match w:
        case WCon{x, +t}:
          cz.c(Word.cmp(q, t, Word.zero(q)), x, ge0(q, t), h)

def fin.le(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Ls.ft({Cmp.is_le(GT{}) == True{} : Bool}, h)

# a word at most a padded word compares with it as its low bits
def le.pad(k: Nat, +m: Nat, w: Word(Nat.add(k, m)), c: Word(k),
  +h: {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.pad(k, m, c))) == True{} : Bool}) ->
  {Word.cmp(Nat.add(k, m), w, Sd.Word.pad(k, m, c)) == Word.cmp(k, Sd.Word.low(k, m, w), c) : Cmp}:
  match k:
    case 0n:
      match c:
        case WNil{}:
          cz(m, w, h)
    case 1n+(+q):
      match w c:
        case WCon{+x, +t} WCon{+y, +cr}:
          +C = Word.cmp(Nat.add(q, m), t, Sd.Word.pad(q, m, cr))
          %le.pad(q, m, t, cr, fin.le(x, y, C, h)) : {Word.cmp.fin(x, y, C) == Word.cmp.fin(x, y, _) : Cmp}
          {==}

# The page limits
# ---------------

def u32.bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def lim.b(b: Bool, +p: Word(64n), +eb: {Nat.is_le(Word.to_nat(64n, p), 65536n) == b : Bool}) ->
  {Old.Wasm.min(WS.Sim.pages.if(b, Word.to_nat(64n, p)), 65536) == Bool.pick(U32, b, Ex.Wasm.u32(p), 65536) : U32}:
  match b:
    case True{}:
      +n = Word.to_nat(64n, p)
      +h64 : {Cmp.is_le(Word.cmp(64n, p, Ex.Wasm.w64(65536))) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(64n, p, Ex.Wasm.w64(65536)), Nat.cmp(n, 65536n), cmp.nat(64n, p, Ex.Wasm.w64(65536))) :
           {Cmp.is_le(_) == True{} : Bool}
         eb)
      +hl = le.pad(32n, 32n, p, u32.bits(65536), h64)
      +hle : {U32.is_le(Ex.Wasm.u32(p), 65536) == True{} : Bool} =
        (%hl : {Cmp.is_le(_) == True{} : Bool}
         h64)
      %Equal.sym(U32, U32.from_nat(n), Ex.Wasm.u32(p), u32.from(p)) : {Old.Wasm.min(_, 65536) == Ex.Wasm.u32(p) : U32}
      %Equal.sym(Bool, U32.is_le(Ex.Wasm.u32(p), 65536), True{}, hle) : {Old.Wasm.min.if(_, Ex.Wasm.u32(p), 65536) == Ex.Wasm.u32(p) : U32}
      {==}
    case False{}:
      {==}

# the old memory's growth limit is the model's (In.mem.lim.T)
def mem.lim(+p: Word(64n)) -> {Old.Wasm.min(WS.Sim.pages(p), 65536) == Ex.Wasm.limit32(p, None{}) : U32}:
  +n = Word.to_nat(64n, p)
  %Equal.sym(Cmp, Word.cmp(64n, p, Ex.Wasm.w64(65536)), Nat.cmp(n, 65536n), cmp.nat(64n, p, Ex.Wasm.w64(65536))) :
    {Old.Wasm.min(WS.Sim.pages(p), 65536) == Bool.pick(U32, Cmp.is_le(_), Ex.Wasm.u32(p), 65536) : U32}
  lim.b(Nat.is_le(n, 65536n), p, {==})

# The memory's size
# -----------------

# padded words compare as the words
def cmp.pad(k: Nat, +m: Nat, a: Word(k), b: Word(k)) -> {Word.cmp(Nat.add(k, m), Sd.Word.pad(k, m, a), Sd.Word.pad(k, m, b)) == Word.cmp(k, a, b) : Cmp}:
  match k:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          Nm.word.refl(m, Word.zero(m))
    case 1n+(+q):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %cmp.pad(q, m, at, bt) : {Word.cmp.fin(x, y, Word.cmp(Nat.add(q, m), Sd.Word.pad(q, m, at), Sd.Word.pad(q, m, bt))) == Word.cmp.fin(x, y, _) : Cmp}
          {==}

# a word at most a padded word is its low bits, padded
def hz(k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), c: Word(k),
  +h: {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.pad(k, m, c))) == True{} : Bool}) ->
  {w == Sd.Word.pad(k, m, Sd.Word.low(k, m, w)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match c:
        case WNil{}:
          Nm.word.eq(m, w, Word.zero(m), (%Equal.sym(Cmp, Word.cmp(m, w, Word.zero(m)), EQ{}, cz(m, w, h)) : {Cmp.is_eq(_) == True{} : Bool}
            {==}))
    case 1n+(+q):
      match w c:
        case WCon{+x, +t} WCon{+y, +cr}:
          %Equal.sym(Word(Nat.add(q, m)), t, Sd.Word.pad(q, m, Sd.Word.low(q, m, t)), hz(q, m, t, cr, fin.le(x, y, Word.cmp(Nat.add(q, m), t, Sd.Word.pad(q, m, cr)), h))) :
            {WCon{x, _} == WCon{x, Sd.Word.pad(q, m, Sd.Word.low(q, m, t))} : Word(Nat.add(1n+q, m))}
          {==}

def tz(m: Nat) -> {Word.to_nat(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+q:
      %Equal.sym(Nat, Word.to_nat(q, Word.zero(q)), 0n, tz(q)) : {Nat.double(_) == 0n : Nat}
      {==}

def tn.pad.c(x: Bool, +q: Nat, +m: Nat, +a: Word(q), ih: {Word.to_nat(Nat.add(q, m), Sd.Word.pad(q, m, a)) == Word.to_nat(q, a) : Nat}) ->
  {Word.to_nat(Nat.add(1n+q, m), Sd.Word.pad(1n+q, m, WCon{x, a})) == Word.to_nat(1n+q, WCon{x, a}) : Nat}:
  match x:
    case True{}:
      %ih : {1n+Nat.double(Word.to_nat(Nat.add(q, m), Sd.Word.pad(q, m, a))) == 1n+Nat.double(_) : Nat}
      {==}
    case False{}:
      %ih : {Nat.double(Word.to_nat(Nat.add(q, m), Sd.Word.pad(q, m, a))) == Nat.double(_) : Nat}
      {==}

# a padded word is as much as the word
def tn.pad(k: Nat, +m: Nat, a: Word(k)) -> {Word.to_nat(Nat.add(k, m), Sd.Word.pad(k, m, a)) == Word.to_nat(k, a) : Nat}:
  match k:
    case 0n:
      match a:
        case WNil{}:
          tz(m)
    case 1n+(+q):
      match a:
        case WCon{x, +at}:
          tn.pad.c(x, q, m, at, tn.pad(q, m, at))

# a <= c < n gives a <= n
def le.lt(a: Nat, n: Nat, c: Nat, ha: {Nat.is_le(a, c) == True{} : Bool}, hn: {Nat.is_le(n, c) == False{} : Bool}) ->
  {Nat.is_le(a, n) == True{} : Bool}:
  match a n c:
    case 0n 0n _:
      {==}
    case 0n 1n+n2 _:
      {==}
    case 1n+a2 0n c:
      match c:
        case 0n:
          Ls.ft({Nat.is_le(1n+a2, 0n) == True{} : Bool}, ha)
        case 1n+c2:
          Ls.tf({Nat.is_le(1n+a2, 0n) == True{} : Bool}, hn)
    case 1n+a2 1n+n2 0n:
      Ls.ft({Nat.is_le(1n+a2, 1n+n2) == True{} : Bool}, ha)
    case 1n+a2 1n+n2 1n+c2:
      le.lt(a2, n2, c2, ha, hn)

def le.b(b: Bool, +min: Word(64n), +p: Word(64n), +eb: {Nat.is_le(Word.to_nat(64n, p), 65536n) == b : Bool},
  +h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool}) ->
  {U32.is_le(Ex.Wasm.u32(min), WS.Sim.pages.if(b, Word.to_nat(64n, p))) ==
    Cmp.is_le(Word.cmp(64n, Ex.Wasm.w64(Ex.Wasm.u32(min)), p)) : Bool}:
  match b:
    case True{}:
      +n = Word.to_nat(64n, p)
      +a = Sd.Word.low(32n, 32n, min)
      +h64 : {Cmp.is_le(Word.cmp(64n, p, Ex.Wasm.w64(65536))) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(64n, p, Ex.Wasm.w64(65536)), Nat.cmp(n, 65536n), cmp.nat(64n, p, Ex.Wasm.w64(65536))) :
           {Cmp.is_le(_) == True{} : Bool}
         eb)
      +ep = hz(32n, 32n, p, u32.bits(65536), h64)
      %Equal.sym(U32, U32.from_nat(n), Ex.Wasm.u32(p), u32.from(p)) :
        {U32.is_le(Ex.Wasm.u32(min), _) == Cmp.is_le(Word.cmp(64n, Sd.Word.pad(32n, 32n, a), p)) : Bool}
      %Equal.sym(Word(64n), p, Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, p)), ep) :
        {U32.is_le(Ex.Wasm.u32(min), Ex.Wasm.u32(p)) == Cmp.is_le(Word.cmp(64n, Sd.Word.pad(32n, 32n, a), _)) : Bool}
      %Equal.sym(Cmp, Word.cmp(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, Sd.Word.low(32n, 32n, p))), Word.cmp(32n, a, Sd.Word.low(32n, 32n, p)),
        cmp.pad(32n, 32n, a, Sd.Word.low(32n, 32n, p))) :
        {U32.is_le(Ex.Wasm.u32(min), Ex.Wasm.u32(p)) == Cmp.is_le(_) : Bool}
      {==}
    case False{}:
      +n = Word.to_nat(64n, p)
      +a = Sd.Word.low(32n, 32n, min)
      +A = Word.to_nat(32n, a)
      +hA : {Nat.is_le(A, 65536n) == True{} : Bool} =
        (%cmp.nat(32n, a, u32.bits(65536)) : {Cmp.is_le(_) == True{} : Bool}
         h2)
      %Equal.sym(Cmp, Word.cmp(64n, Sd.Word.pad(32n, 32n, a), p), Nat.cmp(Word.to_nat(64n, Sd.Word.pad(32n, 32n, a)), n),
        cmp.nat(64n, Sd.Word.pad(32n, 32n, a), p)) :
        {U32.is_le(Ex.Wasm.u32(min), 65536) == Cmp.is_le(_) : Bool}
      %Equal.sym(Nat, Word.to_nat(64n, Sd.Word.pad(32n, 32n, a)), A, tn.pad(32n, 32n, a)) :
        {U32.is_le(Ex.Wasm.u32(min), 65536) == Nat.is_le(_, n) : Bool}
      %Equal.sym(Bool, U32.is_le(Ex.Wasm.u32(min), 65536), True{}, h2) : {_ == Nat.is_le(A, n) : Bool}
      Equal.sym(Bool, Nat.is_le(A, n), True{}, le.lt(A, n, 65536n, hA, eb))

# a memory of min pages, a 32-bit number of at most 2^16, fits in the old
# engine's pages when it fits in the engine's (In.mem.le.T)
def mem.le(+min: Word(64n), +p: Word(64n), +h1: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)},
  +h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool}) ->
  {U32.is_le(Ex.Wasm.u32(min), WS.Sim.pages(p)) == Cmp.is_le(Word.cmp(64n, min, p)) : Bool}:
  %h1 : {U32.is_le(Ex.Wasm.u32(min), WS.Sim.pages(p)) == Cmp.is_le(Word.cmp(64n, _, p)) : Bool}
  le.b(Nat.is_le(Word.to_nat(64n, p), 65536n), min, p, {==}, h2)
