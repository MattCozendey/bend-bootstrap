# Facts about Wasm: sections
# ==========================
#
# The decoder on the sections of a module as the linker writes them: it cuts
# the bytes into sections, and reads the content of each one.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ./leb.bend as L
import ./code.bend as C
import ./read.bend as R
import ./parts.bend as P
import ./func.bend as F
import ./items.bend as It
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Sections
# --------

# a section: its number, and its content
type Sec is Data:
  Sec{id: U32, c: List<&2, Word(8n)>}

def Sec.value(s: Sec) -> Dc.Wasm.Section:
  match s:
    case Sec{id, c}:
      Dc.Wasm.Section{Word.to_nat(8n, Sd.Byte.from_u32(id)), c}

def Secs.bytes(ss: List<&2, Sec>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Sec{id, c}, rest}:
      U321.Put(id, F.Sized(c, Secs.bytes(rest, r)))

def Secs.values(ss: List<&2, Sec>) -> List<&2, Dc.Wasm.Section>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{Sec.value(s), Secs.values(rest)}

def section(+id: U32, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +h: {N.fits(Nu.n32(), F.len(c)) == True{} : Bool}) ->
  {Dc.Wasm.decode.section(U321.Put(id, F.Sized(c, r))) == L.Got(Dc.Wasm.Section, Sec.value(Sec{id, c}), r) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}:
  +v = Word.to_nat(8n, Sd.Byte.from_u32(id))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(F.Sized(c, r)), L.Got(Nat, F.len(c), P.app(c, r)), F.count(F.len(c), P.app(c, r), h, F.app.le(c, r))) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, _, n => s => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, d => Dc.Wasm.Section{v, d}, Dc.Wasm.decode.take(n, s))) ==
      L.Got(Dc.Wasm.Section, Dc.Wasm.Section{v, c}, r) : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>, m => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section, d => Dc.Wasm.Section{v, d}, m),
    Dc.Wasm.decode.take(F.len(c), P.app(c, r)), L.Got(List<&2, Word(8n)>, c, r), F.take(c, r))

# whether 32 bits hold the size of each section
def Secs.fit(ss: List<&2, Sec>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Sec{_, c}, rest}:
      N.fits(Nu.n32(), F.len(c)) && Secs.fit(rest)

def secs(ss: List<&2, Sec>, f: Nat, +h: {Secs.fit(ss) == True{} : Bool}, l: {Nat.is_le(F.len(Secs.bytes(ss, Nil{})), f) == True{} : Bool}) ->
  {Dc.Wasm.decode.sections(f, Secs.bytes(ss, Nil{})) == Some{Secs.values(ss)} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match ss f:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{Sec{+id, +c}, +rest} 0n:
      K.ff({Dc.Wasm.decode.sections(0n, Secs.bytes(Con{Sec{id, c}, rest}, Nil{})) == Some{Secs.values(Con{Sec{id, c}, rest})} : Maybe<&2, List<&2, Dc.Wasm.Section>>}, l)
    case Con{Sec{+id, +c}, +rest} 1n++e:
      +m = Secs.bytes(rest, Nil{})
      +s = F.Sized(c, m)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>, Dc.Wasm.decode.section(U321.Put(id, s)), L.Got(Dc.Wasm.Section, Sec.value(Sec{id, c}), m), section(id, c, m, K.and.l(N.fits(Nu.n32(), F.len(c)), Secs.fit(rest), h))) :
        {Dc.Wasm.decode.sections.got(_, r => Dc.Wasm.decode.sections(e, r)) == Some{Con{Sec.value(Sec{id, c}), Secs.values(rest)}} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, List<&2, Dc.Wasm.Section>>, u => Dc.Wasm.decode.sections.cons(Sec.value(Sec{id, c}), u),
        Dc.Wasm.decode.sections(e, m), Some{Secs.values(rest)},
        secs(rest, e, K.and.r(N.fits(Nu.n32(), F.len(c)), Secs.fit(rest), h), K.le.trans(F.len(m), F.len(s), e, F.sized.le.r(c, m), l)))

# Contents
# --------

# a list of n items with the bytes r
def List.of(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  L.Uleb(U32.from_nat(n), r)

def types(+ts: List<&2, It.Ty>, +h: {It.Tys.ok(ts) == True{} : Bool}, +e: {N.fits(Nu.n32(), List.length(&2, It.Ty, ts)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Some{List.of(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{}))}) == Some{It.Tys.types(ts)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}:
  +f: Nat = 1n+F.len(List.of(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{})))
  It.listed(Sx.Wasm.Functype, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), f, n, r), List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{}), It.Tys.types(ts),
    e, It.tys.le(ts, Nil{}), It.tys(ts, Nil{}, f, h))

def nums(+xs: List<&2, U32>, +e: {N.fits(Nu.n32(), List.length(&2, U32, xs)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{List.of(List.length(&2, U32, xs), It.Nums.bytes(xs, Nil{}))}) == Some{xs} : Maybe<&2, List<&2, U32>>}:
  +f: Nat = 1n+F.len(List.of(List.length(&2, U32, xs), It.Nums.bytes(xs, Nil{})))
  It.listed(U32, n => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), f, n, r), List.length(&2, U32, xs), It.Nums.bytes(xs, Nil{}), xs,
    e, It.nums.le(xs, Nil{}), It.nums(xs, Nil{}, f))

def globals(+gs: List<&2, List<&2, C.As>>, +h: {It.Gls.ok(gs) == True{} : Bool}, +e: {N.fits(Nu.n32(), List.length(&2, List<&2, C.As>, gs)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{List.of(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}))}) == Some{It.Gls.globals(gs)} : Maybe<&2, List<&2, Sx.Wasm.Global>>}:
  +c = List.of(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}))
  +f: Nat = 1n+F.len(c)
  It.listed(Sx.Wasm.Global, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, f, n, r), List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}), It.Gls.globals(gs),
    e, It.gls.le(gs, Nil{}), It.gls(gs, Nil{}, f, h, K.le.succ(F.len(It.Gls.bytes(gs, Nil{})), F.len(c), F.skips.le(c, It.Gls.bytes(gs, Nil{}), R.skip.uleb(U32.from_nat(List.length(&2, List<&2, C.As>, gs)), It.Gls.bytes(gs, Nil{}))))))

def exports(+xs: List<&2, It.Xp>, +h: {It.Xps.ok(xs) == True{} : Bool}, +e: {N.fits(Nu.n32(), List.length(&2, It.Xp, xs)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))}) == Some{It.Xps.exports(xs)} : Maybe<&2, List<&2, Sx.Wasm.Export>>}:
  +f: Nat = 1n+F.len(List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{})))
  It.listed(Sx.Wasm.Export, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), f, n, r), List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}), It.Xps.exports(xs),
    e, It.xps.le(xs, Nil{}), It.xps(xs, Nil{}, f, h))

# the code of the functions fs. lim: how many bytes their section has at most
def codes(+fs: List<&2, F.Fn>, +lim: Nat, +h: {F.Fns.ok(fs) == True{} : Bool}, +e: {N.fits(Nu.n32(), lim) == True{} : Bool},
  +g: {Nat.is_le(F.len(List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))), lim) == True{} : Bool}, +n: {Nat.is_le(List.length(&2, F.Fn, fs), F.len(F.Fns.bytes(fs, Nil{}))) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{List.of(List.length(&2, F.Fn, fs), F.Fns.bytes(fs, Nil{}))}) == Some{F.Fns.codes(fs)} : Maybe<&2, List<&2, Dc.Wasm.Code>>}:
  +b = F.Fns.bytes(fs, Nil{})
  +c = List.of(List.length(&2, F.Fn, fs), b)
  +f: Nat = 1n+F.len(c)
  +l = F.skips.le(c, b, R.skip.uleb(U32.from_nat(List.length(&2, F.Fn, fs)), b))
  It.listed(Dc.Wasm.Code, k => r => Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, f, k, r), List.length(&2, F.Fn, fs), b, F.Fns.codes(fs),
    N.fits.le(Nu.n32(), List.length(&2, F.Fn, fs), lim, K.le.trans(List.length(&2, F.Fn, fs), F.len(b), lim, n, K.le.trans(F.len(b), F.len(c), lim, l, g)), e), n,
    F.codes(fs, Nil{}, f, F.len(c), h, N.fits.le(Nu.n32(), F.len(c), lim, g, e), l, K.le.succ(F.len(c), F.len(c), K.le.refl(F.len(c)))))

# each function takes a byte or more
def body.skip(+f: F.Fn, +m: List<&2, Word(8n)>) -> R.Skips(F.Fn.body(f, m), m):
  %Equal.sym(List<&2, Word(8n)>, F.Fn.body(f, m), P.app(F.Fn.body(f, Nil{}), m), F.body.app(f, m)) : R.Skips(_, m)
  It.app.skip(F.Fn.body(f, Nil{}), m)

def fns.le(fs: List<&2, F.Fn>, +r: List<&2, Word(8n)>) -> {Nat.is_le(List.length(&2, F.Fn, fs), F.len(F.Fns.bytes(fs, r))) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.le.of_zero(F.len(r))
    case Con{+f, +rest}:
      +m = F.Fns.bytes(rest, r)
      +b = F.Fn.body(f, m)
      It.more.le(List.length(&2, F.Fn, rest), L.Uleb(U32.from_nat(F.len(F.Fn.body(f, Nil{}))), b), b, It.more.uleb(U32.from_nat(F.len(F.Fn.body(f, Nil{}))), b),
        K.le.trans(List.length(&2, F.Fn, rest), F.len(m), F.len(b), fns.le(rest, r), F.skips.le(b, m, body.skip(f, m))))

# One table, one memory, one element segment
# ------------------------------------------

# a table of n functions
def Table.bytes(n: U32) -> List<&2, Word(8n)>:
  U321.Put(1, U321.Put(112, U321.Put(0, L.Uleb(n, Nil{}))))

def Table.of(n: U32) -> Sx.Wasm.Table:
  Sx.Wasm.Table{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{H.W64(0, n), None{}}, True{}, Sx.Wasm.Heaptype.func{}}, [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.func{}}]}

def table(+n: U32) -> {Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{Table.bytes(n)}) == Some{[Table.of(n)]} : Maybe<&2, List<&2, Sx.Wasm.Table>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n64())>>, Dc.Wasm.decode.u64(L.Uleb(n, Nil{})), L.Got(Word(Nu.n64()), H.W64(0, n), Nil{}), L.u64(n, Nil{})) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Table>, Dc.Wasm.decode.bind(Sx.Wasm.Table, List<&2, Sx.Wasm.Table>,
      Dc.Wasm.decode.map(Sx.Wasm.Tabletype, Sx.Wasm.Table, tt => Dc.Wasm.table.null(tt),
        Dc.Wasm.decode.map(Sx.Wasm.Memtype, Sx.Wasm.Tabletype, mt => Dc.Wasm.tabletype.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.func{}}, mt),
          Dc.Wasm.decode.bind(Word(Nu.n64()), Sx.Wasm.Memtype, _, m => r => Dc.Wasm.decode.limits.max(False{}, Sx.Wasm.Addrtype.i32{}, m, r)))),
      x => r => Dc.Wasm.decode.cons(Sx.Wasm.Table, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) == Some{[Table.of(n)]} : Maybe<&2, List<&2, Sx.Wasm.Table>>}
  {==}

# a memory of p pages at first, and one of 1 page
def Mem.bytes(p: U32) -> List<&2, Word(8n)>:
  U321.Put(2, U321.Put(0, L.Uleb(p, U321.Put(0, U321.Put(1, Nil{})))))

def Mem.of(p: U32) -> Sx.Wasm.Memtype:
  Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{H.W64(0, p), None{}}}

def mem.item(+p: U32, +f: Nat) -> {Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), 1n+f, 2n, U321.Put(0, L.Uleb(p, U321.Put(0, U321.Put(1, Nil{}))))) == L.Got(List<&2, Sx.Wasm.Memtype>, [Mem.of(p), It.Far()], Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Memtype>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(Nu.n64())>>, Dc.Wasm.decode.u64(L.Uleb(p, U321.Put(0, U321.Put(1, Nil{})))), L.Got(Word(Nu.n64()), H.W64(0, p), U321.Put(0, U321.Put(1, Nil{}))), L.u64(p, U321.Put(0, U321.Put(1, Nil{})))) :
    {Dc.Wasm.decode.bind(Sx.Wasm.Memtype, List<&2, Sx.Wasm.Memtype>,
      Dc.Wasm.decode.bind(Word(Nu.n64()), Sx.Wasm.Memtype, _, m => r => Dc.Wasm.decode.limits.max(False{}, Sx.Wasm.Addrtype.i32{}, m, r)),
      x => r => Dc.Wasm.decode.cons(Sx.Wasm.Memtype, x, Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), f, 1n, r))) == L.Got(List<&2, Sx.Wasm.Memtype>, [Mem.of(p), It.Far()], Nil{}) : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Memtype>>>}
  {==}

def room(-n: Nat, h: Sigma<&2, &2, Nat, j => {n == Nat.add(2n, j) : Nat}>) -> {Nat.is_le(2n, 1n+n) == True{} : Bool}:
  (+j, e) = h
  %Equal.sym(Nat, n, 2n+j, e) : {Nat.is_le(2n, 1n+_) == True{} : Bool}
  {==}

def mem(+p: U32) -> {Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{Mem.bytes(p)}) == Some{[Mem.of(p), It.Far()]} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>}:
  +f: Nat = F.len(Mem.bytes(p))
  +e = {U321.Put(0, U321.Put(1, Nil{})) : List<&2, Word(8n)>}
  It.listed(Sx.Wasm.Memtype, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), 1n+f, n, r), 2n, U321.Put(0, L.Uleb(p, U321.Put(0, U321.Put(1, Nil{})))), [Mem.of(p), It.Far()],
    {==}, room(F.len(L.Uleb(p, e)), R.skip.uleb(p, e)), mem.item(p, f))

# the functions ys, from the start of table 0 on
def Elem.bytes(+ys: List<&2, U32>) -> List<&2, Word(8n)>:
  U321.Put(1, U321.Put(0, U321.Put(65, U321.Put(0, U321.Put(11, List.of(List.length(&2, U32, ys), It.Nums.bytes(ys, Nil{})))))))

def start() -> Sx.Wasm.Mode:
  Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}

def Elem.of(ys: List<&2, U32>) -> Sx.Wasm.Elem:
  Sx.Wasm.Elem{False{}, Sx.Wasm.Heaptype.func{}, Dc.Wasm.elem.funcs(ys), start()}

def u32s(+ys: List<&2, U32>, +r: List<&2, Word(8n)>, +e: {N.fits(Nu.n32(), List.length(&2, U32, ys)) == True{} : Bool}) ->
  {Dc.Wasm.decode.u32s(List.of(List.length(&2, U32, ys), It.Nums.bytes(ys, r))) == L.Got(List<&2, U32>, ys, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(List.of(List.length(&2, U32, ys), It.Nums.bytes(ys, r))), L.Got(Nat, List.length(&2, U32, ys), It.Nums.bytes(ys, r)),
    F.count(List.length(&2, U32, ys), It.Nums.bytes(ys, r), e, It.nums.le(ys, r))) :
    {Dc.Wasm.decode.bind(Nat, List<&2, U32>, _, n => s => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, s)) == L.Got(List<&2, U32>, ys, r) : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
  It.nums(ys, r, 0n)

def elem(+ys: List<&2, U32>, +e: {N.fits(Nu.n32(), List.length(&2, U32, ys)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{Elem.bytes(ys)}) == Some{[Elem.of(ys)]} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}:
  +c = List.of(List.length(&2, U32, ys), It.Nums.bytes(ys, Nil{}))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>, Dc.Wasm.decode.u32s(c), L.Got(List<&2, U32>, ys, Nil{}), u32s(ys, Nil{}, e)) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Elem>, Dc.Wasm.decode.bind(Sx.Wasm.Elem, List<&2, Sx.Wasm.Elem>,
      Dc.Wasm.decode.map(List<&2, U32>, Sx.Wasm.Elem, zs => Sx.Wasm.Elem{False{}, Sx.Wasm.Heaptype.func{}, Dc.Wasm.elem.funcs(zs), start()}, _),
      x => r => Dc.Wasm.decode.cons(Sx.Wasm.Elem, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) == Some{[Elem.of(ys)]} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}
  {==}
