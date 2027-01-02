# Facts about Wasm: a module
# ==========================
#
# Mod is what the linker makes a module of: function types, functions, the
# pages of the memory at first, globals, exports, and the content of the
# section of names, if any. Mod.bytes is what it writes, Mod.module the module
# that the decoder reads (read).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ./leb.bend as L
import ../../../../Shared/f32.bend as F32
import ../flo.bend as Fo
import ./blind.bend as Bl
import ./code.bend as C
import ./read.bend as R
import ./func.bend as F
import ./items.bend as It
import ./sections.bend as Sc
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/half.bend as Hal

# Modules
# -------

def has_data.code(xs: List<&2, C.As>) -> Bool:
  Dc.Wasm.instrs.has_data(C.As.code(xs, Nil{}))

type Mod is Data:
  Mod{ts: List<&2, It.Ty>, fs: List<&2, F.Fn>, pages: U32, gs: List<&2, List<&2, C.As>>, xs: List<&2, It.Xp>, names: Maybe<&2, List<&2, Word(8n)>>}

# n numbers from i on
def Upto(n: Nat, +i: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U32.from_nat(i), Upto(p, 1n+i)}

def bytes.Upto(gs: List<&2, F.Fn>) -> List<&2, Word(8n)>:
  Sc.Elem.bytes(Upto(List.length(&2, F.Fn, gs), 0n))


# the name of the section of names
def Name.names() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(110), Sd.Byte.from_u32(97), Sd.Byte.from_u32(109), Sd.Byte.from_u32(101)]

def names.secs(ns: Maybe<&2, List<&2, Word(8n)>>) -> List<&2, Sc.Sec>:
  match ns:
    case None{}:
      Nil{}
    case Some{c}:
      [Sc.Sec{0, F.Sized(Name.names(), c)}]

def Mod.secs(m: Mod) -> List<&2, Sc.Sec>:
  match m:
    case Mod{+ts, +fs, pages, +gs, +xs, ns}:
      +n = List.length(&2, F.Fn, fs)
      Con{Sc.Sec{1, Sc.List.of(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{}))},
      Con{Sc.Sec{3, Sc.List.of(n, It.bytes.types(fs))},
      Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))},
      Con{Sc.Sec{5, Sc.Mem.bytes(pages)},
      Con{Sc.Sec{6, Sc.List.of(C.length.of2(gs), It.Gls.bytes(gs, Nil{}))},
      Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))},
      Con{Sc.Sec{9, Sc.Elem.bytes(Upto(n, 0n))},
      Con{Sc.Sec{10, Sc.List.of(n, F.Fns.bytes(fs, Nil{}))}, names.secs(ns)}}}}}}}}

# the 8 bytes that begin a module, then r
def Header(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Sd.Byte.put(0, Sd.Byte.put(97, Sd.Byte.put(115, Sd.Byte.put(109, Sd.Byte.put(1, Sd.Byte.put(0, Sd.Byte.put(0, Sd.Byte.put(0, r))))))))

def Mod.bytes(m: Mod) -> List<&2, Word(8n)>:
  Header(Sc.Secs.bytes(Mod.secs(m), Nil{}))

def Mod.module(m: Mod) -> Sx.Wasm.Module:
  match m:
    case Mod{ts, +fs, pages, gs, xs, _}:
      +n = List.length(&2, F.Fn, fs)
      Sx.Wasm.Module{It.Tys.types(ts), F.Fns.funcs(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], It.Gls.globals(gs), Nil{}, [Sc.Elem.of(Upto(n, 0n))], Nil{}, None{}, It.Xps.exports(xs)}

# whether its numbers fit their forms
def Mod.ok(m: Mod) -> Bool:
  match m:
    case Mod{ts, fs, _, gs, xs, _}:
      It.Tys.ok(ts) && (F.Fns.ok(fs) && (It.Gls.ok(gs) && It.Xps.ok(xs)))

def flo.no_data(js: List<&2, Fo.Is>, +t: U32, +k: List<&2, Sx.Wasm.Instr>, h: K.No(Dc.Wasm.instrs.has_data(k))) -> K.No(Dc.Wasm.instrs.has_data(Bl.Is.code(js, t, k))):
  match js:
    case Nil{}:
      h
    case Con{Fo.Is.op{+o}, +rest}:
      %flo.no_data(rest, t, k, h) : {Dc.Wasm.instrs.has_data(Con{Bl.Flo.instr(o), Bl.Is.code(rest, t, k)}) == _ : Bool}
      {\{F32.Flo.add: {==}; \{F32.Flo.sub: {==}; \{F32.Flo.mul: {==}; \{F32.Flo.div: {==}; \{F32.Flo.sqrt: {==}; \{F32.Flo.floor: {==}; \{F32.Flo.ceil: {==}; \{F32.Flo.trunc: {==}; \{F32.Flo.convert: {==}; \{}}}}}}}}}} : @o2: F32.Flo -> {Dc.Wasm.instrs.has_data(Con{Bl.Flo.instr(o2), Bl.Is.code(rest, t, k)}) == Dc.Wasm.instrs.has_data(Bl.Is.code(rest, t, k)) : Bool}}(o)
    case Con{Fo.Is.wrap{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.from{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.bits{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.wide{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.set{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.tee{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.get{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.num{_, _}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.and{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.less{}, rest}:
      flo.no_data(rest, t, k, h)
    case Con{Fo.Is.pick{}, rest}:
      flo.no_data(rest, t, k, h)

def code.no_data(xs: List<&2, C.As>) -> K.No(has_data.code(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{C.As.op{+o}, +rest}:
      %code.no_data(rest) : {Dc.Wasm.instrs.has_data(Con{C.Op.instr(o), C.As.code(rest, Nil{})}) == _ : Bool}
      {\{C.Op.unreachable: {==}; \{C.Op.return: {==}; \{C.Op.drop: {==}; \{C.Op.select: {==}; \{C.Op.eqz: {==}; \{C.Op.un: _ => {==}; \{C.Op.bin: _ => {==}; \{C.Op.rel: _ => {==}; \{C.Op.eqz32: {==}; \{C.Op.bin32: _ => {==}; \{C.Op.rel32: _ => {==}; \{C.Op.wrap: {==}; \{C.Op.extend: _ => {==}; \{}}}}}}}}}}}}}} : @o2: C.Op -> {Dc.Wasm.instrs.has_data(Con{C.Op.instr(o2), C.As.code(rest, Nil{})}) == has_data.code(rest) : Bool}}(o)
    case Con{C.As.i32{_}, rest}:
      code.no_data(rest)
    case Con{C.As.i64{_, _}, rest}:
      code.no_data(rest)
    case Con{C.As.ten{_, _}, rest}:
      code.no_data(rest)
    case Con{C.As.low{_, _}, rest}:
      code.no_data(rest)
    case Con{C.As.four{_}, rest}:
      code.no_data(rest)
    case Con{C.As.mask{_}, rest}:
      code.no_data(rest)
    case Con{C.As.get{_}, rest}:
      code.no_data(rest)
    case Con{C.As.set{_}, rest}:
      code.no_data(rest)
    case Con{C.As.tee{_}, rest}:
      code.no_data(rest)
    case Con{C.As.reg{_}, rest}:
      code.no_data(rest)
    case Con{C.As.reg_set{_}, rest}:
      code.no_data(rest)
    case Con{C.As.load{_}, rest}:
      code.no_data(rest)
    case Con{C.As.store{_}, rest}:
      code.no_data(rest)
    case Con{C.As.load8{}, rest}:
      code.no_data(rest)
    case Con{C.As.store8{}, rest}:
      code.no_data(rest)
    case Con{C.As.grow{}, rest}:
      code.no_data(rest)
    case Con{C.As.far_load{}, rest}:
      code.no_data(rest)
    case Con{C.As.far_store{}, rest}:
      code.no_data(rest)
    case Con{C.As.far_grow{}, rest}:
      code.no_data(rest)
    case Con{C.As.call{_}, rest}:
      code.no_data(rest)
    case Con{C.As.tail{_, _}, rest}:
      code.no_data(rest)
    case Con{C.As.goto{_}, rest}:
      code.no_data(rest)
    case Con{C.As.flo{+o, +t}, rest}:
      flo.no_data(Fo.Flo.code(o), t, C.As.code(rest, Nil{}), code.no_data(rest))
    case Con{C.As.if{+a, +b}, +rest}:
      %Equal.sym(Bool, has_data.code(a), False{}, code.no_data(a)) :
        K.No(Bool.or(Bool.or(_, has_data.code(b)), has_data.code(rest)))
      %Equal.sym(Bool, has_data.code(b), False{}, code.no_data(b)) :
        K.No(Bool.or(_, has_data.code(rest)))
      code.no_data(rest)
    case Con{C.As.when{+a}, +rest}:
      %Equal.sym(Bool, has_data.code(a), False{}, code.no_data(a)) :
        K.No(Bool.or(Bool.or(_, False{}), has_data.code(rest)))
      code.no_data(rest)
    case Con{C.As.loop{+a}, +rest}:
      %Equal.sym(Bool, has_data.code(a), False{}, code.no_data(a)) :
        K.No(Bool.or(_, has_data.code(rest)))
      code.no_data(rest)
    case Con{C.As.br{_}, rest}:
      code.no_data(rest)

def fns.no_data(fs: List<&2, F.Fn>) -> K.No(Dc.Wasm.funcs.has_data(F.Fns.funcs(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{_, _, +xs}, +rest}:
      %Equal.sym(Bool, has_data.code(xs), False{}, code.no_data(xs)) :
        K.No(Bool.or(_, Dc.Wasm.funcs.has_data(F.Fns.funcs(rest))))
      fns.no_data(rest)

def fns.join(fs: List<&2, F.Fn>) -> {Dc.Wasm.funcs.of(F.Fns.types(fs), F.Fns.codes(fs)) == Some{F.Fns.funcs(fs)} : Maybe<&2, List<&2, Sx.Wasm.Func>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, +ls, +xs}, +rest}:
      Equal.cong(Maybe<&2, List<&2, Sx.Wasm.Func>>, Maybe<&2, List<&2, Sx.Wasm.Func>>, m => Dc.Wasm.funcs.cons(Sx.Wasm.Func{t, F.Locals.types(ls), C.As.code(xs, Nil{})}, m),
        Dc.Wasm.funcs.of(F.Fns.types(rest), F.Fns.codes(rest)), Some{F.Fns.funcs(rest)}, fns.join(rest))

# The parts of a module, one after another
# ----------------------------------------
#
# at.x is what the decoder does from the section x on, after the parts before
# it.

def at.datas(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>, start: Maybe<&2, U32>, els: List<&2, Sx.Wasm.Elem>, n: Maybe<&2, U32>, cs: List<&2, Dc.Wasm.Code>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Data>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Data, ~Dc.Wasm.decode.data, Dc.Wasm.sections.find(ss, 11n)), ds => Dc.Wasm.module.of(ts, idx, tabs, mems, tags, gs, es, start, els, n, cs, ds))

def at.count(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>, start: Maybe<&2, U32>, els: List<&2, Sx.Wasm.Elem>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.single(Dc.Wasm.sections.find(ss, 12n)), n => Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Dc.Wasm.sections.find(ss, 10n)), cs => at.datas(ss, ts, idx, tabs, mems, tags, gs, es, start, els, n, cs)))

def at.start(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.single(Dc.Wasm.sections.find(ss, 8n)), start => Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Dc.Wasm.sections.find(ss, 9n)), els => at.count(ss, ts, idx, tabs, mems, tags, gs, es, start, els)))

def at.exports(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Dc.Wasm.sections.find(ss, 7n)), es => at.start(ss, ts, idx, tabs, mems, tags, gs, es))

def at.tags(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.tagtype(b)), Dc.Wasm.sections.find(ss, 13n)), tags => Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Dc.Wasm.sections.find(ss, 6n)), gs => at.exports(ss, ts, idx, tabs, mems, tags, gs)))

def at.mems(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Dc.Wasm.sections.find(ss, 5n)), mems => at.tags(ss, ts, idx, tabs, mems))

def at.tables(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Dc.Wasm.sections.find(ss, 4n)), tabs => at.mems(ss, ts, idx, tabs))

# Reading a module
# ----------------

# a list has no more items than bytes
def list.fits(+n: Nat, +b: List<&2, Word(8n)>, +g: K.Yes(Nat.is_le(n, Sd.Name.len(b))), +h: K.Yes(N.fits(32n, Sd.Name.len(Sc.List.of(n, b))))) -> K.Yes(N.fits(32n, n)):
  +c = Sc.List.of(n, b)
  N.fits.le(32n, n, Sd.Name.len(c), K.le.trans(n, Sd.Name.len(b), Sd.Name.len(c), g, F.skips.le(c, b, R.skip.uleb(U32.from_nat(n), b))), h)

def upto.len(n: Nat, +i: Nat) -> {List.length(&2, U32, Upto(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %upto.len(p, 1n+i) : {1n+List.length(&2, U32, Upto(p, 1n+i)) == 1n+_ : Nat}
      {==}

def types.len(fs: List<&2, F.Fn>) -> {List.length(&2, U32, F.Fns.types(fs)) == List.length(&2, F.Fn, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %types.len(rest) : {1n+List.length(&2, U32, F.Fns.types(rest)) == 1n+_ : Nat}
      {==}

# the decoder reads the bytes of the module m, when 32 bits hold the size of each
# section
def read(+m: Mod, +h: K.Yes(Mod.ok(m)), +e: K.Yes(Sc.Secs.fit(Mod.secs(m)))) ->
  {Dc.Wasm.decode.module(Mod.bytes(m)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}:
  match m:
    case Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      +t14 = It.bytes.types(fs)
      -t13 = F.Fns.funcs(fs)
      +t12 = It.Xps.bytes(xs, Nil{})
      +t16 = Sc.List.of(List.length(&2, It.Xp, xs), t12)
      +t11 = It.Tys.bytes(ts, Nil{})
      +t15 = Sc.List.of(List.length(&2, It.Ty, ts), t11)
      -t9 = It.Xps.exports(xs)
      -t8 = Sc.Mem.of(pages)
      +t7 = It.Gls.bytes(gs, Nil{})
      -t6 = It.Gls.globals(gs)
      -t4 = It.Tys.types(ts)
      +t3 = F.Fns.types(fs)
      +n = List.length(&2, F.Fn, fs)
      -t17 = L.Got(List<&2, U32>, Upto(n, 0n), Nil{})
      +t10 = It.Nums.bytes(Upto(n, 0n), Nil{})
      -t5 = Sc.Elem.of(Upto(n, 0n))
      -t2 = Sc.Table.of(U32.from_nat(n))
      +c1 = t15
      +c3 = Sc.List.of(n, t14)
      +c4 = Sc.Table.bytes(U32.from_nat(n))
      +c5 = Sc.Mem.bytes(pages)
      +c6 = Sc.List.of(C.length.of2(gs), t7)
      +c7 = t16
      +c9 = Sc.Elem.bytes(Upto(n, 0n))
      +c10 = Sc.List.of(n, F.Fns.bytes(fs, Nil{}))
      -t1 = {Con{Sc.Sec.value(Sc.Sec{1, c1}), Con{Sc.Sec.value(Sc.Sec{3, c3}), Con{Sc.Sec.value(Sc.Sec{4, c4}), Con{Sc.Sec.value(Sc.Sec{5, c5}), Con{Sc.Sec.value(Sc.Sec{6, c6}), Con{Sc.Sec.value(Sc.Sec{7, c7}), Con{Sc.Sec.value(Sc.Sec{9, c9}), Con{Sc.Sec.value(Sc.Sec{10, c10}), Nil{}}}}}}}}} : List<&2, Dc.Wasm.Section>}
      +ss = Mod.secs(m)
      +b = Sc.Secs.bytes(ss, Nil{})
      +s9 = {Con{Sc.Sec{10, c10}, names.secs(ns)} : List<&2, Sc.Sec>}
      +s7 = {Con{Sc.Sec{9, c9}, s9} : List<&2, Sc.Sec>}
      +s6 = {Con{Sc.Sec{7, c7}, s7} : List<&2, Sc.Sec>}
      +s5 = {Con{Sc.Sec{6, c6}, s6} : List<&2, Sc.Sec>}
      +s4 = {Con{Sc.Sec{5, c5}, s5} : List<&2, Sc.Sec>}
      +s3 = {Con{Sc.Sec{4, c4}, s4} : List<&2, Sc.Sec>}
      +s1 = {Con{Sc.Sec{3, c3}, s3} : List<&2, Sc.Sec>}
      +l1 = K.and.r(N.fits(32n, Sd.Name.len(c1)), Sc.Secs.fit(s1), e)
      +l3 = K.and.r(N.fits(32n, Sd.Name.len(c3)), Sc.Secs.fit(s3), l1)
      +l4 = K.and.r(N.fits(32n, Sd.Name.len(c4)), Sc.Secs.fit(s4), l3)
      +l5 = K.and.r(N.fits(32n, Sd.Name.len(c5)), Sc.Secs.fit(s5), l4)
      +l6 = K.and.r(N.fits(32n, Sd.Name.len(c6)), Sc.Secs.fit(s6), l5)
      +l7 = K.and.r(N.fits(32n, Sd.Name.len(c7)), Sc.Secs.fit(s7), l6)
      +l9 = K.and.r(N.fits(32n, Sd.Name.len(c9)), Sc.Secs.fit(s9), l7)
      +k1 = K.and.l(N.fits(32n, Sd.Name.len(c1)), Sc.Secs.fit(s1), e)
      +k6 = K.and.l(N.fits(32n, Sd.Name.len(c6)), Sc.Secs.fit(s6), l5)
      +k7 = K.and.l(N.fits(32n, Sd.Name.len(c7)), Sc.Secs.fit(s7), l6)
      +k10 = K.and.l(N.fits(32n, Sd.Name.len(c10)), Sc.Secs.fit(names.secs(ns)), l9)
      +fn = list.fits(n, F.Fns.bytes(fs, Nil{}), Sc.fns.le(fs, Nil{}), k10)
      +h1 = K.and.l(It.Tys.ok(ts), F.Fns.ok(fs) && (It.Gls.ok(gs) && It.Xps.ok(xs)), h)
      +h2 = K.and.r(It.Tys.ok(ts), F.Fns.ok(fs) && (It.Gls.ok(gs) && It.Xps.ok(xs)), h)
      +hf = K.and.l(F.Fns.ok(fs), It.Gls.ok(gs) && It.Xps.ok(xs), h2)
      +h3 = K.and.r(F.Fns.ok(fs), It.Gls.ok(gs) && It.Xps.ok(xs), h2)
      +hg = K.and.l(It.Gls.ok(gs), It.Xps.ok(xs), h3)
      +hx = K.and.r(It.Gls.ok(gs), It.Xps.ok(xs), h3)
      Equal.trans(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(Header(b)), Dc.Wasm.decode.module.sections(Some{Sc.Secs.values(ss)}), Some{Mod.module(m)},
        (%Sc.secs(ss, Sd.Name.len(b), e, K.le.refl(Sd.Name.len(b))) : {Dc.Wasm.decode.module.sections(Dc.Wasm.decode.sections(Sd.Name.len(b), b)) == Dc.Wasm.decode.module.sections(_) : Maybe<&2, Sx.Wasm.Module>}; {==}),
        (%Equal.sym(List<&2, Dc.Wasm.Section>, Dc.Wasm.sections.drop_custom(Sc.Secs.values(names.secs(ns))), Nil{}, By.maybe(List<&2, Word(8n)>, ns, ns2 => {Dc.Wasm.sections.drop_custom(Sc.Secs.values(names.secs(ns2))) == Nil{} : List<&2, Dc.Wasm.Section>}, {==}, +c => (%Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.name(F.Sized(Name.names(), c)), L.Got(List<&2, Word(8n)>, Name.names(), c), It.name(Name.names(), c, {==}, {==})) : {Dc.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, _), Sc.Sec.value(Sc.Sec{0, F.Sized(Name.names(), c)}), Nil{}) == Nil{} : List<&2, Dc.Wasm.Section>}; {==}))) : {Dc.Wasm.decode.module.if(Dc.Wasm.sections.is_ordered(Con{Sc.Sec.value(Sc.Sec{1, c1}), Con{Sc.Sec.value(Sc.Sec{3, c3}), Con{Sc.Sec.value(Sc.Sec{4, c4}), Con{Sc.Sec.value(Sc.Sec{5, c5}), Con{Sc.Sec.value(Sc.Sec{6, c6}), Con{Sc.Sec.value(Sc.Sec{7, c7}), Con{Sc.Sec.value(Sc.Sec{9, c9}), Con{Sc.Sec.value(Sc.Sec{10, c10}), _}}}}}}}}, 0n), Con{Sc.Sec.value(Sc.Sec{1, c1}), Con{Sc.Sec.value(Sc.Sec{3, c3}), Con{Sc.Sec.value(Sc.Sec{4, c4}), Con{Sc.Sec.value(Sc.Sec{5, c5}), Con{Sc.Sec.value(Sc.Sec{6, c6}), Con{Sc.Sec.value(Sc.Sec{7, c7}), Con{Sc.Sec.value(Sc.Sec{9, c9}), Con{Sc.Sec.value(Sc.Sec{10, c10}), _}}}}}}}}) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; (%Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Functype>>, Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b4 => Dc.Wasm.decode.rectype(b4)), Some{c1}), Some{t4}, (+f: Nat = 1n+Sd.Name.len(t15); It.listed(Sx.Wasm.Functype, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), f, n, r), List.length(&2, It.Ty, ts), t11, t4, list.fits(List.length(&2, It.Ty, ts), t11, It.tys.le(ts, Nil{}), k1), It.tys.le(ts, Nil{}), It.tys(ts, Nil{}, f, h1)))) : {Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module, _, ts2 => Maybe.bind(&2, List<&2, Unit>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Unit, ~(f3 => b3 => Dc.Wasm.decode.import(b3)), Dc.Wasm.sections.find(t1, 2n)), ims => Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.part(~U32, ~(f2 => b2 => Dc.Wasm.decode.u32(b2)), Dc.Wasm.sections.find(t1, 3n)), idx2 => at.tables(t1, ts2, idx2)))) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, U32>>, Dc.Wasm.decode.part(~U32, ~(f => b4 => Dc.Wasm.decode.u32(b4)), Some{c3}), Some{t3}, (%types.len(fs) : {Dc.Wasm.decode.part(~U32, ~(f4 => b5 => Dc.Wasm.decode.u32(b5)), Some{Sc.List.of(_, t14)}) == Some{t3} : Maybe<&2, List<&2, U32>>}; (+f: Nat = 1n+Sd.Name.len(Sc.List.of(List.length(&2, U32, t3), t14)); It.listed(U32, n => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), f, n, r), List.length(&2, U32, t3), t14, t3, (%Equal.sym(Nat, List.length(&2, U32, t3), List.length(&2, F.Fn, fs), types.len(fs)) : K.Yes(N.fits(32n, _)); fn : K.Yes(N.fits(32n, List.length(&2, U32, t3)))), It.nums.le(t3, Nil{}), It.nums(t3, Nil{}, f))))) : {Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, _, idx3 => at.tables(t1, t4, idx3)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Table>>, Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{c4}), Some{[t2]}, (%Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>, Dc.Wasm.decode.u64(L.Uleb(U32.from_nat(n), Nil{})), L.Got(Word(64n), Hal.W64(0, U32.from_nat(n)), Nil{}), L.u64(U32.from_nat(n), Nil{})) : {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Table>, Dc.Wasm.decode.bind(Sx.Wasm.Table, List<&2, Sx.Wasm.Table>, Dc.Wasm.decode.map(Sx.Wasm.Tabletype, Sx.Wasm.Table, tt => Dc.Wasm.table.null(tt), Dc.Wasm.decode.map(Sx.Wasm.Memtype, Sx.Wasm.Tabletype, mt => Dc.Wasm.tabletype.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.func{}}, mt), Dc.Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, _, m => r => Dc.Wasm.decode.limits.max(False{}, Sx.Wasm.Addrtype.i32{}, m, r)))), x => r => Dc.Wasm.decode.cons(Sx.Wasm.Table, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) == Some{[t2]} : Maybe<&2, List<&2, Sx.Wasm.Table>>}; {==})) : {Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module, _, tabs2 => at.mems(t1, t4, t3, tabs2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Memtype>>, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b4 => Dc.Wasm.decode.memtype(b4)), Some{c5}), Some{[t8, It.Far()]}, (+f: Nat = Sd.Name.len(Sc.Mem.bytes(pages)); +e = {Sd.Byte.put(0, Sd.Byte.put(1, Nil{})) : List<&2, Word(8n)>}; It.listed(Sx.Wasm.Memtype, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), 1n+f, n, r), 2n, Sd.Byte.put(0, L.Uleb(pages, Sd.Byte.put(0, Sd.Byte.put(1, Nil{})))), [t8, It.Far()], {==}, Sc.room(Sd.Name.len(L.Uleb(pages, e)), R.skip.uleb(pages, e)), Sc.mem.item(pages, f)))) : {Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, _, mems2 => at.tags(t1, t4, t3, [t2], mems2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Global>>, Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{c6}), Some{t6}, (+c = Sc.List.of(C.length.of2(gs), t7); +f: Nat = 1n+Sd.Name.len(c); It.listed(Sx.Wasm.Global, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, f, n, r), C.length.of2(gs), t7, t6, list.fits(C.length.of2(gs), t7, It.gls.le(gs, Nil{}), k6), It.gls.le(gs, Nil{}), It.gls(gs, Nil{}, f, hg, K.le.succ(Sd.Name.len(t7), Sd.Name.len(c), F.skips.le(c, t7, R.skip.uleb(U32.from_nat(C.length.of2(gs)), t7))))))) : {Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, _, gs2 => at.exports(t1, t4, t3, [t2], [t8, It.Far()], Nil{}, gs2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Export>>, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b4 => Dc.Wasm.decode.export(b4)), Some{c7}), Some{t9}, (+f: Nat = 1n+Sd.Name.len(t16); It.listed(Sx.Wasm.Export, n => r => Dc.Wasm.decode.items(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), f, n, r), List.length(&2, It.Xp, xs), t12, t9, list.fits(List.length(&2, It.Xp, xs), t12, It.xps.le(xs, Nil{}), k7), It.xps.le(xs, Nil{}), It.xps(xs, Nil{}, f, hx)))) : {Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, _, es2 => at.start(t1, t4, t3, [t2], [t8, It.Far()], Nil{}, t6, es2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Elem>>, Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{c9}), Some{[t5]}, (+c = Sc.List.of(List.length(&2, U32, Upto(n, 0n)), t10); %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>, Dc.Wasm.decode.u32s(c), t17, (%Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Nat>>, Dc.Wasm.decode.count(Sc.List.of(List.length(&2, U32, Upto(n, 0n)), t10)), L.Got(Nat, List.length(&2, U32, Upto(n, 0n)), t10), F.count(List.length(&2, U32, Upto(n, 0n)), t10, (%Equal.sym(Nat, List.length(&2, U32, Upto(n, 0n)), n, upto.len(n, 0n)) : K.Yes(N.fits(32n, _)); fn), It.nums.le(Upto(n, 0n), Nil{}))) : {Dc.Wasm.decode.bind(Nat, List<&2, U32>, _, n2 => s => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n2, s)) == t17 : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}; It.nums(Upto(n, 0n), Nil{}, 0n))) : {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Elem>, Dc.Wasm.decode.bind(Sx.Wasm.Elem, List<&2, Sx.Wasm.Elem>, Dc.Wasm.decode.map(List<&2, U32>, Sx.Wasm.Elem, zs => Sx.Wasm.Elem{False{}, Sx.Wasm.Heaptype.func{}, Dc.Wasm.elem.funcs(zs), Sc.start()}, _), x => r => Dc.Wasm.decode.cons(Sx.Wasm.Elem, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) == Some{[t5]} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}; {==})) : {Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module, _, els2 => at.count(t1, t4, t3, [t2], [t8, It.Far()], Nil{}, t6, t9, None{}, els2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Code>>, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{c10}), Some{F.Fns.codes(fs)}, (+b = F.Fns.bytes(fs, Nil{}); +c = Sc.List.of(List.length(&2, F.Fn, fs), b); +f: Nat = 1n+Sd.Name.len(c); +l = F.skips.le(c, b, R.skip.uleb(U32.from_nat(List.length(&2, F.Fn, fs)), b)); It.listed(Dc.Wasm.Code, k => r => Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, f, k, r), List.length(&2, F.Fn, fs), b, F.Fns.codes(fs), N.fits.le(32n, List.length(&2, F.Fn, fs), Sd.Name.len(c10), K.le.trans(List.length(&2, F.Fn, fs), Sd.Name.len(b), Sd.Name.len(c10), Sc.fns.le(fs, Nil{}), K.le.trans(Sd.Name.len(b), Sd.Name.len(c), Sd.Name.len(c10), l, K.le.refl(Sd.Name.len(c10)))), k10), Sc.fns.le(fs, Nil{}), F.codes(fs, Nil{}, f, Sd.Name.len(c), hf, N.fits.le(32n, Sd.Name.len(c), Sd.Name.len(c10), K.le.refl(Sd.Name.len(c10)), k10), l, K.le.succ(Sd.Name.len(c), Sd.Name.len(c), K.le.refl(Sd.Name.len(c))))))) : {Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, _, cs2 => at.datas(t1, t4, t3, [t2], [t8, It.Far()], Nil{}, t6, t9, None{}, [t5], None{}, cs2)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}; (%Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>, Dc.Wasm.funcs.of(t3, F.Fns.codes(fs)), Some{t13}, fns.join(fs)) : {Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, _, hs => Dc.Wasm.keep(Sx.Wasm.Module, Dc.Wasm.datacount.is_ok(None{}, Nil{}, hs), Sx.Wasm.Module{t4, hs, [t2], [t8, It.Far()], t6, Nil{}, [t5], Nil{}, None{}, t9})) == Some{Sx.Wasm.Module{t4, t13, [t2], [t8, It.Far()], t6, Nil{}, [t5], Nil{}, None{}, t9}} : Maybe<&2, Sx.Wasm.Module>}; %Equal.sym(Bool, Dc.Wasm.funcs.has_data(t13), False{}, fns.no_data(fs)) : {Dc.Wasm.keep(Sx.Wasm.Module, Bool.not(_), Sx.Wasm.Module{t4, t13, [t2], [t8, It.Far()], t6, Nil{}, [t5], Nil{}, None{}, t9}) == Some{Sx.Wasm.Module{t4, t13, [t2], [t8, It.Far()], t6, Nil{}, [t5], Nil{}, None{}, t9}} : Maybe<&2, Sx.Wasm.Module>}; {==}))))
