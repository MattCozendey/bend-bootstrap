# The memories of a store that a module starts with
# =================================================
#
# LEMMA store.fine: each memory of the store that W.Wasm.instantiate.store gives has a size that it can have.
# The validation of the module bounds each minimum. The globals, tables and element segments leave the memories, and a data segment changes only bytes.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../shared/valid.bend as Vd
import ../impl.bend as W
import ./keep.bend as Kp
import ./still.bend as St

def MM() -> Data:
  Maybe<&2, Mm.Wasm.Mem>

def MO() -> Data:
  Maybe<&2, Ex.Wasm.Store>

# A list of memories
# ------------------

def All(ms: St.MS()) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{+m, rest}:
      K.P2(Kp.Mem.sized(m), All(rest))

def at.if(z: Bool, +x: Mm.Wasm.Mem, +rest: St.MS(), +i: U32, hx: Kp.Mem.sized(x), h: Kp.Sized(Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(i, 1)))) -> Kp.Sized(Ex.Wasm.at.if(Mm.Wasm.Mem, z, x, u => Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(i, 1)))):
  match z:
    case True{}:
      hx
    case False{}:
      h

def all.at(ms: St.MS(), +i: U32, +h: All(ms)) -> Kp.Sized(Ex.Wasm.at(Mm.Wasm.Mem, ms, i)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      at.if(U32.is_zero(i), x, rest, i, K.p2.fst(Kp.Mem.sized(x), All(rest), h), all.at(rest, U32.sub(i, 1), K.p2.snd(Kp.Mem.sized(x), All(rest), h)))

def put.if(z: Bool, +x: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +rest: St.MS(), +i: U32, +hx: Kp.Mem.sized(x), +hy: Kp.Mem.sized(y), +hr: All(rest), h: All(Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y))) ->
  All(Ex.Wasm.put.if(Mm.Wasm.Mem, z, x, y, rest, u => Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y))):
  match z:
    case True{}:
      (hy, hr)
    case False{}:
      (hx, h)

def all.put(ms: St.MS(), +i: U32, +y: Mm.Wasm.Mem, +h: All(ms), +hy: Kp.Mem.sized(y)) -> All(Ex.Wasm.put(Mm.Wasm.Mem, ms, i, y)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +hr = K.p2.snd(Kp.Mem.sized(x), All(rest), h)
      put.if(U32.is_zero(i), x, y, rest, i, K.p2.fst(Kp.Mem.sized(x), All(rest), h), hy, hr, all.put(rest, U32.sub(i, 1), y, hr, hy))

# The bound of the validation
# ---------------------------

# the word with the bit k is 2^k
def bit.to(n: Nat, k: Nat, h: {Nat.is_lt(k, n) == True{} : Bool}) -> {N.to(n, Vd.Wasm.valid.bit(n, k)) == Q.times2(k, 1n) : Nat}:
  match n k:
    case 0n +j:
      K.lt.zero({N.to(0n, Vd.Wasm.valid.bit(0n, j)) == Q.times2(j, 1n) : Nat}, j, h)
    case 1n++p 0n:
      %Equal.sym(Nat, N.to(p, Word.zero(p)), 0n, N.to.zero(p)) : {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n++p 1n++q:
      Equal.trans(Nat, Nat.double(N.to(p, Vd.Wasm.valid.bit(p, q))), Nat.double(Q.times2(q, 1n)), Q.times2(1n+q, 1n),
        Equal.cong(Nat, Nat, x => Nat.double(x), N.to(p, Vd.Wasm.valid.bit(p, q)), Q.times2(q, 1n), bit.to(p, q, h)), Q.times2.out(q, 1n))

def le.to(+a: Word(64n), +b: Word(64n), h: {Vd.Wasm.valid.is_le64(a, b) == True{} : Bool}) -> {Nat.is_le(N.to(64n, a), N.to(64n, b)) == True{} : Bool}:
  %Q.cmp.to(64n, a, b) : {Cmp.is_le(_) == True{} : Bool}
  h

# k is a variable that equals Bits(w): a checker that knows it counts to 2^48
def capped(+w: Bool, +k: Nat, +e: {k == Kp.Bits(w) : Nat}, +hk: {Nat.is_lt(k, 64n) == True{} : Bool}, +p: Word(64n), h: {Nat.is_le(N.to(64n, p), N.to(64n, Vd.Wasm.valid.bit(64n, k))) == True{} : Bool}) -> Kp.Capped(Kp.Bits(w), p):
  %e : Kp.Capped(_, p)
  %bit.to(64n, k, hk) : {Nat.is_le(N.to(64n, p), _) == True{} : Bool}
  h

def limits(l: Sx.Wasm.Limits, +w: Bool, +k: Nat, +e: {k == Kp.Bits(w) : Nat}, +hk: {Nat.is_lt(k, 64n) == True{} : Bool}, h: {Vd.Wasm.valid.is_limits(l, Vd.Wasm.valid.bit(64n, k)) == True{} : Bool}) -> Kp.Capped(Kp.Bits(w), Min(l)):
  match l:
    case Sx.Wasm.Limits{+min, None{}}:
      capped(w, k, e, hk, min, le.to(min, Vd.Wasm.valid.bit(64n, k), h))
    case Sx.Wasm.Limits{+min, Some{+max}}:
      +g = {h : {Bool.and(Vd.Wasm.valid.is_le64(min, max), Vd.Wasm.valid.is_le64(max, Vd.Wasm.valid.bit(64n, k))) == True{} : Bool}}
      capped(w, k, e, hk, min, K.le.trans(N.to(64n, min), N.to(64n, max), N.to(64n, Vd.Wasm.valid.bit(64n, k)),
        le.to(min, max, K.and.l(Vd.Wasm.valid.is_le64(min, max), Vd.Wasm.valid.is_le64(max, Vd.Wasm.valid.bit(64n, k)), g)),
        le.to(max, Vd.Wasm.valid.bit(64n, k), K.and.r(Vd.Wasm.valid.is_le64(min, max), Vd.Wasm.valid.is_le64(max, Vd.Wasm.valid.bit(64n, k)), g))))

def Min(l: Sx.Wasm.Limits) -> Word(64n):
  match l:
    case Sx.Wasm.Limits{min, _}:
      min

def memtype(a: Sx.Wasm.Addrtype, +l: Sx.Wasm.Limits, h: {Vd.Wasm.valid.is_mem(Sx.Wasm.Memtype{a, l}) == True{} : Bool}) -> Kp.Capped(Kp.Bits(W.Wasm.is64(a)), Min(l)):
  match a:
    case Sx.Wasm.Addrtype.i32{}:
      limits(l, False{}, 16n, {==}, {==}, h)
    case Sx.Wasm.Addrtype.i64{}:
      limits(l, True{}, 48n, {==}, {==}, h)

# The memories of a module
# ------------------------

def Mems(r: Maybe<&2, St.MS()>) -> Data:
  match r:
    case None{}:
      Unit
    case Some{ms}:
      All(ms)

def mems.con(r: Maybe<&2, St.MS()>, +m: Mm.Wasm.Mem, hm: Kp.Mem.sized(m), h: Mems(r)) -> Mems(W.Wasm.mems.con(m, r)):
  match r:
    case None{}:
      Unit{}
    case Some{+ms}:
      (hm, h)

def mems.if(ok: Bool, +m: Mm.Wasm.Mem, +ts: List<&2, Sx.Wasm.Memtype>, +pages: Word(64n), hm: Kp.Mem.sized(m), h: Mems(W.Wasm.mems(ts, pages))) -> Mems(W.Wasm.mems.if(ok, m, u => W.Wasm.mems(ts, pages))):
  match ok:
    case True{}:
      mems.con(W.Wasm.mems(ts, pages), m, hm, h)
    case False{}:
      Unit{}

def mems(ts: List<&2, Sx.Wasm.Memtype>, +pages: Word(64n), +h: {Vd.Wasm.valid.is_mems(ts) == True{} : Bool}) -> Mems(W.Wasm.mems(ts, pages)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{Sx.Wasm.Memtype{+a, Sx.Wasm.Limits{+min, +max}}, +rest}:
      +l = {Sx.Wasm.Limits{min, max} : Sx.Wasm.Limits}
      +g = {h : {Bool.and(Vd.Wasm.valid.is_mem(Sx.Wasm.Memtype{a, l}), Vd.Wasm.valid.is_mems(rest)) == True{} : Bool}}
      mems.if(Cmp.is_le(Word.cmp(64n, min, pages)), Mm.Wasm.Mem.alloc(W.Wasm.is64(a), min, max), rest, pages,
        memtype(a, l, K.and.l(Vd.Wasm.valid.is_mem(Sx.Wasm.Memtype{a, l}), Vd.Wasm.valid.is_mems(rest), g)),
        mems(rest, pages, K.and.r(Vd.Wasm.valid.is_mem(Sx.Wasm.Memtype{a, l}), Vd.Wasm.valid.is_mems(rest), g)))

# A store, if there is one
# ------------------------

def Good(s: Ex.Wasm.Store) -> Data:
  All(Ex.Wasm.Store.mems(s))

def Fine(r: MO()) -> Data:
  match r:
    case None{}:
      Unit
    case Some{s}:
      Good(s)

def good.same(+s: Ex.Wasm.Store, +t: Ex.Wasm.Store, e: {Ex.Wasm.Store.mems(t) == Ex.Wasm.Store.mems(s) : St.MS()}, h: Good(s)) -> Good(t):
  %Equal.sym(St.MS(), Ex.Wasm.Store.mems(t), Ex.Wasm.Store.mems(s), e) : All(_)
  h

def bind.any(-A: Data, m: Maybe<&2, A>, -f: A -> MO(), k: @+x: A -> Fine(f(x))) -> Fine(Maybe.bind(&2, A, Ex.Wasm.Store, m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)

def bind.store(m: MO(), -f: Ex.Wasm.Store -> MO(), h: Fine(m), k: @+x: Ex.Wasm.Store -> Good(x) -> Fine(f(x))) -> Fine(Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)(h)

def bind.mem(m: MM(), -f: Mm.Wasm.Mem -> MO(), h: Kp.Sized(m), k: @+x: Mm.Wasm.Mem -> Kp.Mem.sized(x) -> Fine(f(x))) -> Fine(Maybe.bind(&2, Mm.Wasm.Mem, Ex.Wasm.Store, m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)(h)

def map.store(m: MO(), -f: Ex.Wasm.Store -> Ex.Wasm.Store, h: Fine(m), k: @+x: Ex.Wasm.Store -> Good(x) -> Good(f(x))) -> Fine(Maybe.map(&2, Ex.Wasm.Store, Ex.Wasm.Store, f, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)(h)

def map.mem(m: MM(), -f: Mm.Wasm.Mem -> Ex.Wasm.Store, h: Kp.Sized(m), k: @+x: Mm.Wasm.Mem -> Kp.Mem.sized(x) -> Good(f(x))) -> Fine(Maybe.map(&2, Mm.Wasm.Mem, Ex.Wasm.Store, f, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)(h)

# The parts of the store
# ----------------------

def globals(gs: List<&2, Sx.Wasm.Global>, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.globals(gs, s)):
  match gs:
    case Nil{}:
      h
    case Con{Sx.Wasm.Global{_, +init}, +rest}:
      bind.any(Sx.Wasm.Value, W.Wasm.eval(init, s), v => W.Wasm.globals(rest, W.Wasm.with_global(s, v)),
        +v => globals(rest, W.Wasm.with_global(s, v), good.same(s, W.Wasm.with_global(s, v), St.Store.with_globals(s, List.append(&2, Sx.Wasm.Value, Ex.Wasm.Store.globals(s), [v])), h)))

def table.if(ok: Bool, +s: Ex.Wasm.Store, +x: U32, +t: Ex.Wasm.Tab, h: Good(s)) -> Fine(Bool.pick(MO(), ok, Some{Ex.Wasm.Store.with_table(s, x, t)}, None{})):
  match ok:
    case True{}:
      good.same(s, Ex.Wasm.Store.with_table(s, x, t), St.Store.with_table(s, x, t), h)
    case False{}:
      Unit{}

def table(t: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +a: Word(64n), +xs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, h: Good(s)) -> Fine(W.Wasm.init.table(t, x, a, xs, s)):
  match t:
    case None{}:
      Unit{}
    case Some{Ex.Wasm.Tab{+w, +size, +max, +refs}}:
      table.if(Ex.Wasm.fits64(size, a, Sd.Word.from_nat(64n, List.length(&2, Sx.Wasm.Value, xs))), s, x, Ex.Wasm.Tab{w, size, max, Ex.Wasm.Refs.write(xs, a, refs)}, h)

def drop.elem(+i: U32, +s: Ex.Wasm.Store, h: Good(s)) -> Good(W.Wasm.drop_elem(i, s)):
  good.same(s, W.Wasm.drop_elem(i, s), St.Store.with_elems(s, Ex.Wasm.put(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), i, Nil{})), h)

def drop.data(+i: U32, +s: Ex.Wasm.Store, h: Good(s)) -> Good(W.Wasm.drop_data(i, s)):
  good.same(s, W.Wasm.drop_data(i, s), St.Store.with_datas(s, Ex.Wasm.put(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), i, Nil{})), h)

def elem(m: Sx.Wasm.Mode, +i: U32, +xs: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.init.elem(m, i, xs, s)):
  match m:
    case Sx.Wasm.Mode.active{+x, +offset}:
      bind.any(Sx.Wasm.Value, W.Wasm.eval(offset, s),
        a => Maybe.map(&2, Ex.Wasm.Store, Ex.Wasm.Store, s2 => W.Wasm.drop_elem(i, s2), W.Wasm.init.table(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(a), xs, s)),
        +a => map.store(W.Wasm.init.table(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(a), xs, s), s2 => W.Wasm.drop_elem(i, s2),
          table(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(a), xs, s, h), +s2 => g => drop.elem(i, s2, g)))
    case Sx.Wasm.Mode.passive{}:
      h
    case Sx.Wasm.Mode.declarative{}:
      drop.elem(i, s, h)

def Refs(+s: Ex.Wasm.Store, +i: U32) -> List<&2, Sx.Wasm.Value>:
  Maybe.default(&2, List<&2, Sx.Wasm.Value>, Ex.Wasm.at(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), i), Nil{})

def elems(es: List<&2, Sx.Wasm.Elem>, +i: U32, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.init.elems(es, i, s)):
  match es:
    case Nil{}:
      h
    case Con{Sx.Wasm.Elem{_, _, _, +mode}, +rest}:
      bind.store(W.Wasm.init.elem(mode, i, Refs(s, i), s), s2 => W.Wasm.init.elems(rest, U32.inc(i), s2), elem(mode, i, Refs(s, i), s, h), +s2 => +g => elems(rest, U32.inc(i), s2, g))

def Bytes(+s: Ex.Wasm.Store, +i: U32) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Ex.Wasm.at(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), i), Nil{})

def write.done(r: Maybe<&2, Mm.Wasm.Bytes()>, +w: Bool, +p: Word(64n), +max: Maybe<&2, Word(64n)>, h: Kp.Capped(Kp.Bits(w), p)) -> Kp.Sized(Mm.Wasm.Mem.write.done(w, p, max, r)):
  match r:
    case None{}:
      Unit{}
    case Some{_}:
      h

def write(m: Mm.Wasm.Mem, +a: Word(64n), +xs: List<&2, Word(8n)>, h: Kp.Mem.sized(m)) -> Kp.Sized(Mm.Wasm.Mem.write(m, a, xs)):
  match m:
    case Mm.Wasm.Mem{+w, +p, +max, +b}:
      write.done(Mm.Wasm.Mem.write.go(xs, Mm.Wasm.Mem.write.room(Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p))), Mm.Wasm.Mem.size_bytes(p), Mm.Wasm.Mem.wide(a)), w, a, b), w, p, max, h)

def with.mem(+s: Ex.Wasm.Store, +x: U32, +y: Mm.Wasm.Mem, h: Good(s), hy: Kp.Mem.sized(y)) -> Good(Ex.Wasm.Store.with_mem(s, x, y)):
  match s:
    case Ex.Wasm.Store{_, +ms, _, _, _, _, _, _}:
      all.put(ms, x, y, h, hy)

def data(m: Sx.Wasm.Mode, +i: U32, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.init.data(m, i, s)):
  match m:
    case Sx.Wasm.Mode.active{+x, +offset}:
      bind.any(Sx.Wasm.Value, W.Wasm.eval(offset, s),
        a => Maybe.bind(&2, Mm.Wasm.Mem, Ex.Wasm.Store, Ex.Wasm.Store.mem(s, x), y => Maybe.map(&2, Mm.Wasm.Mem, Ex.Wasm.Store, z => W.Wasm.drop_data(i, Ex.Wasm.Store.with_mem(s, x, z)), Mm.Wasm.Mem.write(y, Ex.Wasm.addr(a), Bytes(s, i)))),
        +a => bind.mem(Ex.Wasm.Store.mem(s, x), y => Maybe.map(&2, Mm.Wasm.Mem, Ex.Wasm.Store, z => W.Wasm.drop_data(i, Ex.Wasm.Store.with_mem(s, x, z)), Mm.Wasm.Mem.write(y, Ex.Wasm.addr(a), Bytes(s, i))), all.at(Ex.Wasm.Store.mems(s), x, h),
          +y => hy => map.mem(Mm.Wasm.Mem.write(y, Ex.Wasm.addr(a), Bytes(s, i)), z => W.Wasm.drop_data(i, Ex.Wasm.Store.with_mem(s, x, z)), write(y, Ex.Wasm.addr(a), Bytes(s, i), hy),
            +z => hz => drop.data(i, Ex.Wasm.Store.with_mem(s, x, z), with.mem(s, x, z, h, hz)))))
    case Sx.Wasm.Mode.passive{}:
      h
    case Sx.Wasm.Mode.declarative{}:
      h

def datas(ds: List<&2, Sx.Wasm.Data>, +i: U32, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.init.datas(ds, i, s)):
  match ds:
    case Nil{}:
      h
    case Con{Sx.Wasm.Data{_, +mode}, +rest}:
      bind.store(W.Wasm.init.data(mode, i, s), s2 => W.Wasm.init.datas(rest, U32.inc(i), s2), data(mode, i, s, h), +s2 => +g => datas(rest, U32.inc(i), s2, g))

def Segs(+s: Ex.Wasm.Store, +vs: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, Sx.Wasm.Data>) -> Ex.Wasm.Store:
  Ex.Wasm.Store.with_datas(Ex.Wasm.Store.with_elems(s, vs), W.Wasm.datas(ds))

def segs(+s: Ex.Wasm.Store, +vs: List<&2, List<&2, Sx.Wasm.Value>>, +ds: List<&2, Sx.Wasm.Data>, h: Good(s)) -> Good(Segs(s, vs, ds)):
  good.same(Ex.Wasm.Store.with_elems(s, vs), Segs(s, vs, ds), St.Store.with_datas(Ex.Wasm.Store.with_elems(s, vs), W.Wasm.datas(ds)), good.same(s, Ex.Wasm.Store.with_elems(s, vs), St.Store.with_elems(s, vs), h))

def segments(+es: List<&2, Sx.Wasm.Elem>, +ds: List<&2, Sx.Wasm.Data>, +s: Ex.Wasm.Store, +h: Good(s)) -> Fine(W.Wasm.instantiate.segments(es, ds, s)):
  bind.any(List<&2, List<&2, Sx.Wasm.Value>>, W.Wasm.elems(es, s),
    vs => Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, W.Wasm.init.elems(es, 0, Segs(s, vs, ds)), s2 => W.Wasm.init.datas(ds, 0, s2)),
    +vs => bind.store(W.Wasm.init.elems(es, 0, Segs(s, vs, ds)), s2 => W.Wasm.init.datas(ds, 0, s2), elems(es, 0, Segs(s, vs, ds), segs(s, vs, ds, h)), +s2 => +g => datas(ds, 0, s2, g)))

# LEMMA
def store.fine(m: Sx.Wasm.Module, +ms: St.MS(), +grows: List<&2, Bool>, +bits: List<&2, Bool>, h: All(ms)) -> Fine(W.Wasm.instantiate.store(m, ms, grows, bits)):
  match m:
    case Sx.Wasm.Module{_, _, +tables, _, +gs, _, +es, +ds, _, _}:
      +s0 = {Ex.Wasm.Store{Nil{}, ms, Nil{}, Nil{}, Nil{}, Nil{}, grows, bits} : Ex.Wasm.Store}
      bind.store(W.Wasm.globals(gs, s0), s1 => Maybe.bind(&2, List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store, W.Wasm.tables(tables, s1), ts => W.Wasm.instantiate.segments(es, ds, Ex.Wasm.Store.with_tables(s1, ts))), globals(gs, s0, h),
        +s1 => +g => bind.any(List<&2, Ex.Wasm.Tab>, W.Wasm.tables(tables, s1), ts => W.Wasm.instantiate.segments(es, ds, Ex.Wasm.Store.with_tables(s1, ts)),
          +ts => segments(es, ds, Ex.Wasm.Store.with_tables(s1, ts), good.same(s1, Ex.Wasm.Store.with_tables(s1, ts), St.Store.with_tables(s1, ts), g))))
