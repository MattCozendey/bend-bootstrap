# Facts about X86: byte-trie memory, VMA permissions, and disjointness
# ====================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../wasm/kit.bend as K
import ../wasm/word.bend as W
import ../wasm/num.bend as N
import ../wasm/numop.bend as Q
import ./word.bend as X

def Bs() -> Data:
  List<&2, Word(8n)>

# 64-bit byte trie laws
# ---------------------

def get.zero(d: Nat, w: Word(d)) -> {XM.Bytes.get.go(d, w, XM.Bytes.zero{}) == Word.zero(8n) : Word(8n)}:
  match d w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def get.set.eq(d: Nat, w: Word(d), m: XM.Bytes, +b: Word(8n)) ->
  {XM.Bytes.get.go(d, w, XM.Bytes.set.go(d, w, m, b)) == b : Word(8n)}:
  match d w m:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} XM.Bytes.node{+lo, _}:
      get.set.eq(p, t, lo, b)
    case 1n++p WCon{False{}, +t} XM.Bytes.zero{}:
      get.set.eq(p, t, XM.Bytes.zero{}, b)
    case 1n++p WCon{False{}, +t} XM.Bytes.byte{_}:
      get.set.eq(p, t, XM.Bytes.zero{}, b)
    case 1n++p WCon{True{}, +t} XM.Bytes.node{_, +hi}:
      get.set.eq(p, t, hi, b)
    case 1n++p WCon{True{}, +t} XM.Bytes.zero{}:
      get.set.eq(p, t, XM.Bytes.zero{}, b)
    case 1n++p WCon{True{}, +t} XM.Bytes.byte{_}:
      get.set.eq(p, t, XM.Bytes.zero{}, b)

def wcon.tail.ne(-p: Nat, -x: Bool, +t: Word(p), +u: Word(p), h: {WCon{x, t} != WCon{x, u} : Word(1n+p)}) -> {t != u : Word(p)}:
  e => h(W.con.eq(p, x, t, u, e))

def get.set.ne(d: Nat, w1: Word(d), w2: Word(d), m: XM.Bytes, +b: Word(8n), h: {w1 != w2 : Word(d)}) ->
  {XM.Bytes.get.go(d, w2, XM.Bytes.set.go(d, w1, m, b)) == XM.Bytes.get.go(d, w2, m) : Word(8n)}:
  match d w1 w2 m:
    case 0n WNil{} WNil{} _:
      Empty.absurd({b == XM.Bytes.get.go(0n, WNil{}, m) : Word(8n)}, h({==}))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} XM.Bytes.node{+lo, _}:
      get.set.ne(p, t, u, lo, b, wcon.tail.ne(p, False{}, t, u, h))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} XM.Bytes.zero{}:
      Equal.trans(Word(8n), XM.Bytes.get.go(p, u, XM.Bytes.set.go(p, t, XM.Bytes.zero{}, b)), XM.Bytes.get.go(p, u, XM.Bytes.zero{}), Word.zero(8n),
        get.set.ne(p, t, u, XM.Bytes.zero{}, b, wcon.tail.ne(p, False{}, t, u, h)), get.zero(p, u))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} XM.Bytes.byte{_}:
      Equal.trans(Word(8n), XM.Bytes.get.go(p, u, XM.Bytes.set.go(p, t, XM.Bytes.zero{}, b)), XM.Bytes.get.go(p, u, XM.Bytes.zero{}), Word.zero(8n),
        get.set.ne(p, t, u, XM.Bytes.zero{}, b, wcon.tail.ne(p, False{}, t, u, h)), get.zero(p, u))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} XM.Bytes.node{_, +hi}:
      get.set.ne(p, t, u, hi, b, wcon.tail.ne(p, True{}, t, u, h))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} XM.Bytes.zero{}:
      Equal.trans(Word(8n), XM.Bytes.get.go(p, u, XM.Bytes.set.go(p, t, XM.Bytes.zero{}, b)), XM.Bytes.get.go(p, u, XM.Bytes.zero{}), Word.zero(8n),
        get.set.ne(p, t, u, XM.Bytes.zero{}, b, wcon.tail.ne(p, True{}, t, u, h)), get.zero(p, u))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} XM.Bytes.byte{_}:
      Equal.trans(Word(8n), XM.Bytes.get.go(p, u, XM.Bytes.set.go(p, t, XM.Bytes.zero{}, b)), XM.Bytes.get.go(p, u, XM.Bytes.zero{}), Word.zero(8n),
        get.set.ne(p, t, u, XM.Bytes.zero{}, b, wcon.tail.ne(p, True{}, t, u, h)), get.zero(p, u))
    case 1n++p WCon{False{}, _} WCon{True{}, +u} XM.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{False{}, _} WCon{True{}, +u} XM.Bytes.zero{}:
      get.zero(p, u)
    case 1n++p WCon{False{}, _} WCon{True{}, +u} XM.Bytes.byte{_}:
      get.zero(p, u)
    case 1n++p WCon{True{}, _} WCon{False{}, +u} XM.Bytes.node{_, _}:
      {==}
    case 1n++p WCon{True{}, _} WCon{False{}, +u} XM.Bytes.zero{}:
      get.zero(p, u)
    case 1n++p WCon{True{}, _} WCon{False{}, +u} XM.Bytes.byte{_}:
      get.zero(p, u)

def bytes.get.zero(+a: Word(64n)) -> {XM.Bytes.get(XM.Bytes.zero{}, a) == Word.zero(8n) : Word(8n)}:
  get.zero(64n, a)

def bytes.get.set.eq(+m: XM.Bytes, +a: Word(64n), +b: Word(8n)) -> {XM.Bytes.get(XM.Bytes.set(m, a, b), a) == b : Word(8n)}:
  get.set.eq(64n, a, m, b)

def bytes.get.set.ne(+m: XM.Bytes, +a: Word(64n), +c: Word(64n), +b: Word(8n), h: {a != c : Word(64n)}) ->
  {XM.Bytes.get(XM.Bytes.set(m, a, b), c) == XM.Bytes.get(m, c) : Word(8n)}:
  get.set.ne(64n, a, c, m, b, h)

# Lists of bytes (write_list / read_list)
# ---------------------------------------

def add.nat(n: Nat, +a: Word(64n)) -> Word(64n):
  match n:
    case 0n:
      a
    case 1n+p:
      add.nat(p, Word.add(64n, a, XW.U64.one()))

def write_list.app(xs: Bs(), +ys: Bs(), +m: XM.Bytes, +a: Word(64n)) ->
  {XM.Bytes.write_list(List.append(&2, Word(8n), xs, ys), m, a) == XM.Bytes.write_list(ys, XM.Bytes.write_list(xs, m, a), add.nat(List.length(&2, Word(8n), xs), a)) : XM.Bytes}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      write_list.app(rest, ys, XM.Bytes.set(m, a, b), Word.add(64n, a, XW.U64.one()))

# Pointwise preservation across write_list when c is outside all written addresses
def Out(n: Nat, +a: Word(64n), +c: Word(64n)) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      ({a != c : Word(64n)}) & Out(p, Word.add(64n, a, XW.U64.one()), c)

def get.write_list.out(bs: Bs(), +m: XM.Bytes, +a: Word(64n), +c: Word(64n), h: Out(List.length(&2, Word(8n), bs), a, c)) ->
  {XM.Bytes.get(XM.Bytes.write_list(bs, m, a), c) == XM.Bytes.get(m, c) : Word(8n)}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (hne, rest_h) = h
      Equal.trans(Word(8n),
        XM.Bytes.get(XM.Bytes.write_list(rest, XM.Bytes.set(m, a, b), Word.add(64n, a, XW.U64.one())), c),
        XM.Bytes.get(XM.Bytes.set(m, a, b), c),
        XM.Bytes.get(m, c),
        get.write_list.out(rest, XM.Bytes.set(m, a, b), Word.add(64n, a, XW.U64.one()), c, rest_h),
        bytes.get.set.ne(m, a, c, b, hne))

# Reading back written bytes when consecutive addresses never collide
def Distinct(n: Nat, +a: Word(64n)) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Out(p, Word.add(64n, a, XW.U64.one()), a) & Distinct(p, Word.add(64n, a, XW.U64.one()))

def read_list.write_list(bs: Bs(), +m: XM.Bytes, +a: Word(64n), h: Distinct(List.length(&2, Word(8n), bs), a)) ->
  {XM.Bytes.read_list(List.length(&2, Word(8n), bs), XM.Bytes.write_list(bs, m, a), a) == bs : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (hout, hdist) = h
      +a1 = Word.add(64n, a, XW.U64.one())
      +m1 = XM.Bytes.set(m, a, b)
      +ehd = {Equal.trans(Word(8n),
        XM.Bytes.get(XM.Bytes.write_list(rest, m1, a1), a),
        XM.Bytes.get(m1, a),
        b,
        get.write_list.out(rest, m1, a1, a, hout),
        bytes.get.set.eq(m, a, b)) : {XM.Bytes.get(XM.Bytes.write_list(rest, m1, a1), a) == b : Word(8n)}}
      +etl = read_list.write_list(rest, m1, a1, hdist)
      %Equal.sym(Word(8n), XM.Bytes.get(XM.Bytes.write_list(rest, m1, a1), a), b, ehd) :
        {Con{_, XM.Bytes.read_list(List.length(&2, Word(8n), rest), XM.Bytes.write_list(rest, m1, a1), a1)} == Con{b, rest} : Bs()}
      Equal.cong(Bs(), Bs(), xs => Con{b, xs}, XM.Bytes.read_list(List.length(&2, Word(8n), rest), XM.Bytes.write_list(rest, m1, a1), a1), rest, etl)

# Extensionality for read_list and Mem.fetch
def Agree(n: Nat, +m1: XM.Bytes, +m2: XM.Bytes, +a: Word(64n)) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      ({XM.Bytes.get(m1, a) == XM.Bytes.get(m2, a) : Word(8n)}) & Agree(p, m1, m2, Word.add(64n, a, XW.U64.one()))

def read_list.ext(n: Nat, +m1: XM.Bytes, +m2: XM.Bytes, +a: Word(64n), h: Agree(n, m1, m2, a)) ->
  {XM.Bytes.read_list(n, m1, a) == XM.Bytes.read_list(n, m2, a) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      (e0, rest_h) = h
      +a1 = Word.add(64n, a, XW.U64.one())
      %Equal.sym(Word(8n), XM.Bytes.get(m1, a), XM.Bytes.get(m2, a), e0) :
        {Con{_, XM.Bytes.read_list(p, m1, a1)} == Con{XM.Bytes.get(m2, a), XM.Bytes.read_list(p, m2, a1)} : Bs()}
      Equal.cong(Bs(), Bs(), xs => Con{XM.Bytes.get(m2, a), xs}, XM.Bytes.read_list(p, m1, a1), XM.Bytes.read_list(p, m2, a1), read_list.ext(p, m1, m2, a1, rest_h))

def fetch.if.ext(ok: Bool, +b1: Word(8n), +b2: Word(8n), r1: Unit -> Bs(), r2: Unit -> Bs(), eb: {b1 == b2 : Word(8n)}, er: {r1(Unit{}) == r2(Unit{}) : Bs()}) ->
  {XM.Mem.fetch.if(ok, b1, r1) == XM.Mem.fetch.if(ok, b2, r2) : Bs()}:
  match ok:
    case True{}:
      %Equal.sym(Word(8n), b1, b2, eb) : {Con{_, r1(Unit{})} == Con{b2, r2(Unit{})} : Bs()}
      Equal.cong(Bs(), Bs(), xs => Con{b2, xs}, r1(Unit{}), r2(Unit{}), er)
    case False{}:
      {==}

def fetch.go.ext(n: Nat, +vs: List<&2, XM.Vma>, +m1: XM.Bytes, +m2: XM.Bytes, +rip: Word(64n), h: Agree(n, m1, m2, rip)) ->
  {XM.Mem.fetch.go(n, vs, m1, rip) == XM.Mem.fetch.go(n, vs, m2, rip) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      (e0, rest_h) = h
      +r1 = Word.add(64n, rip, XW.U64.one())
      fetch.if.ext(XM.Vmas.can(vs, rip, XW.U64.one(), False{}, False{}, True{}),
        XM.Bytes.get(m1, rip), XM.Bytes.get(m2, rip),
        u => XM.Mem.fetch.go(p, vs, m1, r1),
        u => XM.Mem.fetch.go(p, vs, m2, r1),
        e0, fetch.go.ext(p, vs, m1, m2, r1, rest_h))

def fetch.ext(+vs: List<&2, XM.Vma>, +m1: XM.Bytes, +m2: XM.Bytes, +rip: Word(64n), h: Agree(15n, m1, m2, rip)) ->
  {XM.Mem.fetch(XM.Mem{vs, m1, XW.U64.zero()}, rip) == XM.Mem.fetch(XM.Mem{vs, m2, XW.U64.zero()}, rip) : Bs()}:
  fetch.go.ext(15n, vs, m1, m2, rip, h)

# VMA permission helpers
# ----------------------

def vmas.can.head(+v: XM.Vma, +vs: List<&2, XM.Vma>, +a: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool, h: {XM.Vma.covers(v, a, sz, nr, nw, nx) == True{} : Bool}) ->
  {XM.Vmas.can(Con{v, vs}, a, sz, nr, nw, nx) == True{} : Bool}:
  %Equal.sym(Bool, XM.Vma.covers(v, a, sz, nr, nw, nx), True{}, h) : {Bool.or(_, XM.Vmas.can(vs, a, sz, nr, nw, nx)) == True{} : Bool}
  {==}

def or.true.r(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def vmas.can.tail(+v: XM.Vma, +vs: List<&2, XM.Vma>, +a: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool, h: {XM.Vmas.can(vs, a, sz, nr, nw, nx) == True{} : Bool}) ->
  {XM.Vmas.can(Con{v, vs}, a, sz, nr, nw, nx) == True{} : Bool}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, sz, nr, nw, nx), True{}, h) : {Bool.or(XM.Vma.covers(v, a, sz, nr, nw, nx), _) == True{} : Bool}
  or.true.r(XM.Vma.covers(v, a, sz, nr, nw, nx))

def vmas.can.false(+v: XM.Vma, +vs: List<&2, XM.Vma>, +a: Word(64n), +sz: Word(64n), +nr: Bool, +nw: Bool, +nx: Bool,
  h1: {XM.Vma.covers(v, a, sz, nr, nw, nx) == False{} : Bool}, h2: {XM.Vmas.can(vs, a, sz, nr, nw, nx) == False{} : Bool}) ->
  {XM.Vmas.can(Con{v, vs}, a, sz, nr, nw, nx) == False{} : Bool}:
  %Equal.sym(Bool, XM.Vma.covers(v, a, sz, nr, nw, nx), False{}, h1) : {Bool.or(_, XM.Vmas.can(vs, a, sz, nr, nw, nx)) == False{} : Bool}
  h2

# Checked load/store reduction when Vmas.can is known
# ---------------------------------------------------

def load_u8.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.one(), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.load_u8(XM.Mem{vs, bytes, next}, a) == Some{XM.Bytes.get(bytes, a)} : Maybe<&2, Word(8n)>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.one(), True{}, False{}, False{}), True{}, h) : {XM.Mem.load_u8.if(_, bytes, a) == Some{XM.Bytes.get(bytes, a)} : Maybe<&2, Word(8n)>}
  {==}

def load_u8.fail(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.one(), True{}, False{}, False{}) == False{} : Bool}) ->
  {XM.Mem.load_u8(XM.Mem{vs, bytes, next}, a) == None{} : Maybe<&2, Word(8n)>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.one(), True{}, False{}, False{}), False{}, h) : {XM.Mem.load_u8.if(_, bytes, a) == None{} : Maybe<&2, Word(8n)>}
  {==}

def load_u32.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(4n), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.load_u32(XM.Mem{vs, bytes, next}, a) == Some{XW.U64.of_bytes4(
    XM.Bytes.get(bytes, a),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.one())),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(2n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(3n))))} : Maybe<&2, Word(32n)>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(4n), True{}, False{}, False{}), True{}, h) :
    {XM.Mem.load_u32.if(_, bytes, a) == Some{XW.U64.of_bytes4(
      XM.Bytes.get(bytes, a),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.one())),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(2n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(3n))))} : Maybe<&2, Word(32n)>}
  {==}

def load_u64.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(8n), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.load_u64(XM.Mem{vs, bytes, next}, a) == Some{XW.U64.of_bytes8(
    XM.Bytes.get(bytes, a),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.one())),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(2n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(3n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(4n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(5n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(6n))),
    XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(7n))))} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(8n), True{}, False{}, False{}), True{}, h) :
    {XM.Mem.load_u64.if(_, bytes, a) == Some{XW.U64.of_bytes8(
      XM.Bytes.get(bytes, a),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.one())),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(2n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(3n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(4n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(5n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(6n))),
      XM.Bytes.get(bytes, Word.add(64n, a, XW.U64.from_nat(7n))))} : Maybe<&2, Word(64n)>}
  {==}

def load_u64.fail(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(8n), True{}, False{}, False{}) == False{} : Bool}) ->
  {XM.Mem.load_u64(XM.Mem{vs, bytes, next}, a) == None{} : Maybe<&2, Word(64n)>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(8n), True{}, False{}, False{}), False{}, h) : {XM.Mem.load_u64.if(_, bytes, a) == None{} : Maybe<&2, Word(64n)>}
  {==}

def store_u8.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +b: Word(8n), h: {XM.Vmas.can(vs, a, XW.U64.one(), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.store_u8(XM.Mem{vs, bytes, next}, a, b) == Some{XM.Mem{vs, XM.Bytes.set(bytes, a, b), next}} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.one(), False{}, True{}, False{}), True{}, h) : {XM.Mem.store_bytes.if(_, vs, bytes, next, a, [b]) == Some{XM.Mem{vs, XM.Bytes.set(bytes, a, b), next}} : Maybe<&2, XM.Mem>}
  {==}

def store_u8.fail(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +b: Word(8n), h: {XM.Vmas.can(vs, a, XW.U64.one(), False{}, True{}, False{}) == False{} : Bool}) ->
  {XM.Mem.store_u8(XM.Mem{vs, bytes, next}, a, b) == None{} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.one(), False{}, True{}, False{}), False{}, h) : {XM.Mem.store_bytes.if(_, vs, bytes, next, a, [b]) == None{} : Maybe<&2, XM.Mem>}
  {==}

def store_u32.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +w: Word(32n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(4n), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.store_u32(XM.Mem{vs, bytes, next}, a, w) == Some{XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes4(w), bytes, a), next}} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(4n), False{}, True{}, False{}), True{}, h) :
    {XM.Mem.store_bytes.if(_, vs, bytes, next, a, XW.U64.to_bytes4(w)) == Some{XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes4(w), bytes, a), next}} : Maybe<&2, XM.Mem>}
  {==}

def store_u64.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +w: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(8n), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.store_u64(XM.Mem{vs, bytes, next}, a, w) == Some{XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes8(w), bytes, a), next}} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(8n), False{}, True{}, False{}), True{}, h) :
    {XM.Mem.store_bytes.if(_, vs, bytes, next, a, XW.U64.to_bytes8(w)) == Some{XM.Mem{vs, XM.Bytes.write_list(XW.U64.to_bytes8(w), bytes, a), next}} : Maybe<&2, XM.Mem>}
  {==}

def store_u64.fail(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +w: Word(64n), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(8n), False{}, True{}, False{}) == False{} : Bool}) ->
  {XM.Mem.store_u64(XM.Mem{vs, bytes, next}, a, w) == None{} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(8n), False{}, True{}, False{}), False{}, h) :
    {XM.Mem.store_bytes.if(_, vs, bytes, next, a, XW.U64.to_bytes8(w)) == None{} : Maybe<&2, XM.Mem>}
  {==}

def read_bytes.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +n: Nat, h: {XM.Vmas.can(vs, a, XW.U64.from_nat(n), True{}, False{}, False{}) == True{} : Bool}) ->
  {XM.Mem.read_bytes(XM.Mem{vs, bytes, next}, a, n) == Some{XM.Bytes.read_list(n, bytes, a)} : Maybe<&2, Bs()>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(n), True{}, False{}, False{}), True{}, h) :
    {XM.Mem.read_bytes.if(_, n, bytes, a) == Some{XM.Bytes.read_list(n, bytes, a)} : Maybe<&2, Bs()>}
  {==}

def write_bytes.ok(+vs: List<&2, XM.Vma>, +bytes: XM.Bytes, +next: Word(64n), +a: Word(64n), +bs: Bs(), h: {XM.Vmas.can(vs, a, XW.U64.from_nat(List.length(&2, Word(8n), bs)), False{}, True{}, False{}) == True{} : Bool}) ->
  {XM.Mem.write_bytes(XM.Mem{vs, bytes, next}, a, bs) == Some{XM.Mem{vs, XM.Bytes.write_list(bs, bytes, a), next}} : Maybe<&2, XM.Mem>}:
  %Equal.sym(Bool, XM.Vmas.can(vs, a, XW.U64.from_nat(List.length(&2, Word(8n), bs)), False{}, True{}, False{}), True{}, h) :
    {XM.Mem.store_bytes.if(_, vs, bytes, next, a, bs) == Some{XM.Mem{vs, XM.Bytes.write_list(bs, bytes, a), next}} : Maybe<&2, XM.Mem>}
  {==}
