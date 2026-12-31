# Facts about Wasm: a module
# ==========================
#
# Mod is what the linker makes a module of: function types, functions, the
# pages of the memory at first, globals, exports, and the content of the
# section of names, if any. Mod.bytes is what it writes, Mod.module the module
# that the decoder reads (read).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as Dc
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
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Modules
# -------

type Mod is Data:
  Mod{ts: List<&2, It.Ty>, fs: List<&2, F.Fn>, pages: U32, gs: List<&2, List<&2, C.As>>, xs: List<&2, It.Xp>, names: Maybe<&2, List<&2, Word(8n)>>}

# n numbers from i on
def Upto(n: Nat, +i: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U32.from_nat(i), Upto(p, 1n+i)}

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
      Con{Sc.Sec{3, Sc.List.of(n, It.Nums.bytes(F.Fns.types(fs), Nil{}))},
      Con{Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))},
      Con{Sc.Sec{5, Sc.Mem.bytes(pages)},
      Con{Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}))},
      Con{Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))},
      Con{Sc.Sec{9, Sc.Elem.bytes(Upto(n, 0n))},
      Con{Sc.Sec{10, Sc.List.of(n, F.Fns.bytes(fs, Nil{}))}, names.secs(ns)}}}}}}}}

# the 8 bytes that begin a module, then r
def Header(r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  U321.Put(0, U321.Put(97, U321.Put(115, U321.Put(109, U321.Put(1, U321.Put(0, U321.Put(0, U321.Put(0, r))))))))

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

# No code uses a data segment
# ---------------------------

def op.no_data(o: C.Op, -k: List<&2, Sx.Wasm.Instr>) -> {Dc.Wasm.instrs.has_data(Con{C.Op.instr(o), k}) == Dc.Wasm.instrs.has_data(k) : Bool}:
  match o:
    case C.Op.unreachable{}:
      {==}
    case C.Op.return{}:
      {==}
    case C.Op.drop{}:
      {==}
    case C.Op.select{}:
      {==}
    case C.Op.eqz{}:
      {==}
    case C.Op.un{_}:
      {==}
    case C.Op.bin{_}:
      {==}
    case C.Op.rel{_}:
      {==}
    case C.Op.eqz32{}:
      {==}
    case C.Op.bin32{_}:
      {==}
    case C.Op.rel32{_}:
      {==}
    case C.Op.wrap{}:
      {==}
    case C.Op.extend{_}:
      {==}

def flo.op(o: F32.Flo, -k: List<&2, Sx.Wasm.Instr>) -> {Dc.Wasm.instrs.has_data(Con{Bl.Flo.instr(o), k}) == Dc.Wasm.instrs.has_data(k) : Bool}:
  match o:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def flo.no_data(js: List<&2, Fo.Is>, +t: U32, +k: List<&2, Sx.Wasm.Instr>, h: {Dc.Wasm.instrs.has_data(k) == False{} : Bool}) -> {Dc.Wasm.instrs.has_data(Bl.Is.code(js, t, k)) == False{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{Fo.Is.op{+o}, +rest}:
      Equal.trans(Bool, Dc.Wasm.instrs.has_data(Con{Bl.Flo.instr(o), Bl.Is.code(rest, t, k)}), Dc.Wasm.instrs.has_data(Bl.Is.code(rest, t, k)), False{}, flo.op(o, Bl.Is.code(rest, t, k)), flo.no_data(rest, t, k, h))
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

def code.no_data(xs: List<&2, C.As>) -> {Dc.Wasm.instrs.has_data(C.As.code(xs, Nil{})) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{C.As.op{+o}, +rest}:
      Equal.trans(Bool, Dc.Wasm.instrs.has_data(Con{C.Op.instr(o), C.As.code(rest, Nil{})}), Dc.Wasm.instrs.has_data(C.As.code(rest, Nil{})), False{}, op.no_data(o, C.As.code(rest, Nil{})), code.no_data(rest))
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
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(C.As.code(a, Nil{})), False{}, code.no_data(a)) :
        {Bool.or(Bool.or(_, Dc.Wasm.instrs.has_data(C.As.code(b, Nil{}))), Dc.Wasm.instrs.has_data(C.As.code(rest, Nil{}))) == False{} : Bool}
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(C.As.code(b, Nil{})), False{}, code.no_data(b)) :
        {Bool.or(_, Dc.Wasm.instrs.has_data(C.As.code(rest, Nil{}))) == False{} : Bool}
      code.no_data(rest)
    case Con{C.As.when{+a}, +rest}:
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(C.As.code(a, Nil{})), False{}, code.no_data(a)) :
        {Bool.or(Bool.or(_, False{}), Dc.Wasm.instrs.has_data(C.As.code(rest, Nil{}))) == False{} : Bool}
      code.no_data(rest)
    case Con{C.As.loop{+a}, +rest}:
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(C.As.code(a, Nil{})), False{}, code.no_data(a)) :
        {Bool.or(_, Dc.Wasm.instrs.has_data(C.As.code(rest, Nil{}))) == False{} : Bool}
      code.no_data(rest)
    case Con{C.As.br{_}, rest}:
      code.no_data(rest)

def fns.no_data(fs: List<&2, F.Fn>) -> {Dc.Wasm.funcs.has_data(F.Fns.funcs(fs)) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{F.Fn{+t, +ls, +xs}, +rest}:
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(C.As.code(xs, Nil{})), False{}, code.no_data(xs)) :
        {Bool.or(_, Dc.Wasm.funcs.has_data(F.Fns.funcs(rest))) == False{} : Bool}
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

def at.codes(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>, start: Maybe<&2, U32>, els: List<&2, Sx.Wasm.Elem>, n: Maybe<&2, U32>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Dc.Wasm.sections.find(ss, 10n)), cs => at.datas(ss, ts, idx, tabs, mems, tags, gs, es, start, els, n, cs))

def at.count(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>, start: Maybe<&2, U32>, els: List<&2, Sx.Wasm.Elem>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.single(Dc.Wasm.sections.find(ss, 12n)), n => at.codes(ss, ts, idx, tabs, mems, tags, gs, es, start, els, n))

def at.elems(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>, start: Maybe<&2, U32>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Dc.Wasm.sections.find(ss, 9n)), els => at.count(ss, ts, idx, tabs, mems, tags, gs, es, start, els))

def at.start(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>, es: List<&2, Sx.Wasm.Export>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, Maybe<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.single(Dc.Wasm.sections.find(ss, 8n)), start => at.elems(ss, ts, idx, tabs, mems, tags, gs, es, start))

def at.exports(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>, gs: List<&2, Sx.Wasm.Global>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Dc.Wasm.sections.find(ss, 7n)), es => at.start(ss, ts, idx, tabs, mems, tags, gs, es))

def at.globals(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>, tags: List<&2, U32>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Dc.Wasm.sections.find(ss, 6n)), gs => at.exports(ss, ts, idx, tabs, mems, tags, gs))

def at.tags(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>, mems: List<&2, Sx.Wasm.Memtype>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.tagtype(b)), Dc.Wasm.sections.find(ss, 13n)), tags => at.globals(ss, ts, idx, tabs, mems, tags))

def at.mems(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>, tabs: List<&2, Sx.Wasm.Table>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Dc.Wasm.sections.find(ss, 5n)), mems => at.tags(ss, ts, idx, tabs, mems))

def at.tables(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>, idx: List<&2, U32>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Dc.Wasm.sections.find(ss, 4n)), tabs => at.mems(ss, ts, idx, tabs))

def at.funcs(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Dc.Wasm.sections.find(ss, 3n)), idx => at.tables(ss, ts, idx))

def at.imports(+ss: List<&2, Dc.Wasm.Section>, ts: List<&2, Sx.Wasm.Functype>) -> Maybe<&2, Sx.Wasm.Module>:
  Maybe.bind(&2, List<&2, Unit>, Sx.Wasm.Module, Dc.Wasm.decode.part(~Unit, ~(f => b => Dc.Wasm.decode.import(b)), Dc.Wasm.sections.find(ss, 2n)), ims => at.funcs(ss, ts))

def ordered(c1: List<&2, Word(8n)>, c3: List<&2, Word(8n)>, c4: List<&2, Word(8n)>, c5: List<&2, Word(8n)>, c6: List<&2, Word(8n)>, c7: List<&2, Word(8n)>, c9: List<&2, Word(8n)>, c10: List<&2, Word(8n)>) -> List<&2, Dc.Wasm.Section>:
  Con{Sc.Sec.value(Sc.Sec{1, c1}), Con{Sc.Sec.value(Sc.Sec{3, c3}), Con{Sc.Sec.value(Sc.Sec{4, c4}), Con{Sc.Sec.value(Sc.Sec{5, c5}), Con{Sc.Sec.value(Sc.Sec{6, c6}), Con{Sc.Sec.value(Sc.Sec{7, c7}), Con{Sc.Sec.value(Sc.Sec{9, c9}), Con{Sc.Sec.value(Sc.Sec{10, c10}), Nil{}}}}}}}}}

def parts(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +c4: List<&2, Word(8n)>, +c5: List<&2, Word(8n)>, +c6: List<&2, Word(8n)>, +c7: List<&2, Word(8n)>, +c9: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +ts: List<&2, Sx.Wasm.Functype>, +idx: List<&2, U32>, +tabs: List<&2, Sx.Wasm.Table>, +mems: List<&2, Sx.Wasm.Memtype>, +gs: List<&2, Sx.Wasm.Global>, +es: List<&2, Sx.Wasm.Export>, +els: List<&2, Sx.Wasm.Elem>, +cs: List<&2, Dc.Wasm.Code>, +m: Sx.Wasm.Module,
  +h1: {Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Some{c1}) == Some{ts} : Maybe<&2, List<&2, Sx.Wasm.Functype>>},
  +h3: {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{c3}) == Some{idx} : Maybe<&2, List<&2, U32>>},
  +h4: {Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{c4}) == Some{tabs} : Maybe<&2, List<&2, Sx.Wasm.Table>>},
  +h5: {Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{c5}) == Some{mems} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>},
  +h6: {Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{c6}) == Some{gs} : Maybe<&2, List<&2, Sx.Wasm.Global>>},
  +h7: {Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{c7}) == Some{es} : Maybe<&2, List<&2, Sx.Wasm.Export>>},
  +h9: {Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{c9}) == Some{els} : Maybe<&2, List<&2, Sx.Wasm.Elem>>},
  +h10: {Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{c10}) == Some{cs} : Maybe<&2, List<&2, Dc.Wasm.Code>>},
  e: {Dc.Wasm.module.of(ts, idx, tabs, mems, Nil{}, gs, es, None{}, els, None{}, cs, Nil{}) == Some{m} : Maybe<&2, Sx.Wasm.Module>}) ->
  {Dc.Wasm.decode.module.parts(ordered(c1, c3, c4, c5, c6, c7, c9, c10)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Functype>>, Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Some{c1}), Some{ts}, h1) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module, _, ts => at.imports(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{c3}), Some{idx}, h3) :
    {Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, _, idx => at.tables(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Table>>, Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{c4}), Some{tabs}, h4) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module, _, tabs => at.mems(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Memtype>>, Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{c5}), Some{mems}, h5) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, _, mems => at.tags(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs, mems)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Global>>, Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{c6}), Some{gs}, h6) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, _, gs => at.exports(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs, mems, Nil{}, gs)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Export>>, Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{c7}), Some{es}, h7) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, _, es => at.start(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs, mems, Nil{}, gs, es)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Elem>>, Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{c9}), Some{els}, h9) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module, _, els => at.count(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs, mems, Nil{}, gs, es, None{}, els)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Code>>, Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{c10}), Some{cs}, h10) :
    {Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, _, cs => at.datas(ordered(c1, c3, c4, c5, c6, c7, c9, c10), ts, idx, tabs, mems, Nil{}, gs, es, None{}, els, None{}, cs)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  e

# Reading a module
# ----------------

# a list has no more items than bytes
def list.fits(+n: Nat, +b: List<&2, Word(8n)>, +g: {Nat.is_le(n, F.len(b)) == True{} : Bool}, +h: {N.fits(Nu.n32(), F.len(Sc.List.of(n, b))) == True{} : Bool}) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  +c = Sc.List.of(n, b)
  N.fits.le(Nu.n32(), n, F.len(c), K.le.trans(n, F.len(b), F.len(c), g, F.skips.le(c, b, R.skip.uleb(U32.from_nat(n), b))), h)

def upto.len(n: Nat, +i: Nat) -> {List.length(&2, U32, Upto(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, Upto(p, 1n+i)), p, upto.len(p, 1n+i))

def types.len(fs: List<&2, F.Fn>) -> {List.length(&2, U32, F.Fns.types(fs)) == List.length(&2, F.Fn, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, F.Fns.types(rest)), List.length(&2, F.Fn, rest), types.len(rest))

# the decoder drops the section of names
def drop.names(ns: Maybe<&2, List<&2, Word(8n)>>) -> {Dc.Wasm.sections.drop_custom(Sc.Secs.values(names.secs(ns))) == Nil{} : List<&2, Dc.Wasm.Section>}:
  match ns:
    case None{}:
      {==}
    case Some{+c}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.name(F.Sized(Name.names(), c)), L.Got(List<&2, Word(8n)>, Name.names(), c), It.name(Name.names(), c, {==}, {==})) :
        {Dc.Wasm.sections.drop_custom.if(Maybe.is_some(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, _), Sc.Sec.value(Sc.Sec{0, F.Sized(Name.names(), c)}), Nil{}) == Nil{} : List<&2, Dc.Wasm.Section>}
      {==}

def header(+b: List<&2, Word(8n)>, -ss: List<&2, Dc.Wasm.Section>, e: {Dc.Wasm.decode.sections(F.len(b), b) == Some{ss} : Maybe<&2, List<&2, Dc.Wasm.Section>>}) ->
  {Dc.Wasm.decode.module(Header(b)) == Dc.Wasm.decode.module.sections(Some{ss}) : Maybe<&2, Sx.Wasm.Module>}:
  Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, Sx.Wasm.Module>, m => Dc.Wasm.decode.module.sections(m), Dc.Wasm.decode.sections(F.len(b), b), Some{ss}, e)

def dropped(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +c4: List<&2, Word(8n)>, +c5: List<&2, Word(8n)>, +c6: List<&2, Word(8n)>, +c7: List<&2, Word(8n)>, +c9: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +ns: Maybe<&2, List<&2, Word(8n)>>) ->
  {Dc.Wasm.sections.drop_custom(Sc.Secs.values(Con{Sc.Sec{1, c1}, Con{Sc.Sec{3, c3}, Con{Sc.Sec{4, c4}, Con{Sc.Sec{5, c5}, Con{Sc.Sec{6, c6}, Con{Sc.Sec{7, c7}, Con{Sc.Sec{9, c9}, Con{Sc.Sec{10, c10}, names.secs(ns)}}}}}}}})) == ordered(c1, c3, c4, c5, c6, c7, c9, c10) : List<&2, Dc.Wasm.Section>}:
  Equal.cong(List<&2, Dc.Wasm.Section>, List<&2, Dc.Wasm.Section>, t => Con{Sc.Sec.value(Sc.Sec{1, c1}), Con{Sc.Sec.value(Sc.Sec{3, c3}), Con{Sc.Sec.value(Sc.Sec{4, c4}), Con{Sc.Sec.value(Sc.Sec{5, c5}), Con{Sc.Sec.value(Sc.Sec{6, c6}), Con{Sc.Sec.value(Sc.Sec{7, c7}), Con{Sc.Sec.value(Sc.Sec{9, c9}), Con{Sc.Sec.value(Sc.Sec{10, c10}), t}}}}}}}},
    Dc.Wasm.sections.drop_custom(Sc.Secs.values(names.secs(ns))), Nil{}, drop.names(ns))

# the module's sections, then the names
def sorted(+c1: List<&2, Word(8n)>, +c3: List<&2, Word(8n)>, +c4: List<&2, Word(8n)>, +c5: List<&2, Word(8n)>, +c6: List<&2, Word(8n)>, +c7: List<&2, Word(8n)>, +c9: List<&2, Word(8n)>, +c10: List<&2, Word(8n)>, +ns: Maybe<&2, List<&2, Word(8n)>>, +m: Sx.Wasm.Module, e: {Dc.Wasm.decode.module.parts(ordered(c1, c3, c4, c5, c6, c7, c9, c10)) == Some{m} : Maybe<&2, Sx.Wasm.Module>}) ->
  {Dc.Wasm.decode.module.sections(Some{Sc.Secs.values(Con{Sc.Sec{1, c1}, Con{Sc.Sec{3, c3}, Con{Sc.Sec{4, c4}, Con{Sc.Sec{5, c5}, Con{Sc.Sec{6, c6}, Con{Sc.Sec{7, c7}, Con{Sc.Sec{9, c9}, Con{Sc.Sec{10, c10}, names.secs(ns)}}}}}}}})}) == Some{m} : Maybe<&2, Sx.Wasm.Module>}:
  %Equal.sym(List<&2, Dc.Wasm.Section>, Dc.Wasm.sections.drop_custom(Sc.Secs.values(Con{Sc.Sec{1, c1}, Con{Sc.Sec{3, c3}, Con{Sc.Sec{4, c4}, Con{Sc.Sec{5, c5}, Con{Sc.Sec{6, c6}, Con{Sc.Sec{7, c7}, Con{Sc.Sec{9, c9}, Con{Sc.Sec{10, c10}, names.secs(ns)}}}}}}}})), ordered(c1, c3, c4, c5, c6, c7, c9, c10), dropped(c1, c3, c4, c5, c6, c7, c9, c10, ns)) :
    {Dc.Wasm.decode.module.if(Dc.Wasm.sections.is_ordered(_, 0n), _) == Some{m} : Maybe<&2, Sx.Wasm.Module>}
  e

def funcs.nums(+fs: List<&2, F.Fn>, +e: {N.fits(Nu.n32(), List.length(&2, F.Fn, fs)) == True{} : Bool}) ->
  {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{Sc.List.of(List.length(&2, F.Fn, fs), It.Nums.bytes(F.Fns.types(fs), Nil{}))}) == Some{F.Fns.types(fs)} : Maybe<&2, List<&2, U32>>}:
  %types.len(fs) : {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{Sc.List.of(_, It.Nums.bytes(F.Fns.types(fs), Nil{}))}) == Some{F.Fns.types(fs)} : Maybe<&2, List<&2, U32>>}
  Sc.nums(F.Fns.types(fs), (%Equal.sym(Nat, List.length(&2, U32, F.Fns.types(fs)), List.length(&2, F.Fn, fs), types.len(fs)) : {N.fits(Nu.n32(), _) == True{} : Bool}; e : {N.fits(Nu.n32(), List.length(&2, U32, F.Fns.types(fs))) == True{} : Bool}))

def upto.fits(+n: Nat, +e: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {N.fits(Nu.n32(), List.length(&2, U32, Upto(n, 0n))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, Upto(n, 0n)), n, upto.len(n, 0n)) : {N.fits(Nu.n32(), _) == True{} : Bool}
  e

def joined(+fs: List<&2, F.Fn>, -ts: List<&2, Sx.Wasm.Functype>, -tabs: List<&2, Sx.Wasm.Table>, -mems: List<&2, Sx.Wasm.Memtype>, -gs: List<&2, Sx.Wasm.Global>, -es: List<&2, Sx.Wasm.Export>, -els: List<&2, Sx.Wasm.Elem>) ->
  {Dc.Wasm.module.of(ts, F.Fns.types(fs), tabs, mems, Nil{}, gs, es, None{}, els, None{}, F.Fns.codes(fs), Nil{}) ==
    Some{Sx.Wasm.Module{ts, F.Fns.funcs(fs), tabs, mems, gs, Nil{}, els, Nil{}, None{}, es}} : Maybe<&2, Sx.Wasm.Module>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>, Dc.Wasm.funcs.of(F.Fns.types(fs), F.Fns.codes(fs)), Some{F.Fns.funcs(fs)}, fns.join(fs)) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, _, hs => Dc.Wasm.keep(Sx.Wasm.Module, Dc.Wasm.datacount.is_ok(None{}, Nil{}, hs), Sx.Wasm.Module{ts, hs, tabs, mems, gs, Nil{}, els, Nil{}, None{}, es})) ==
      Some{Sx.Wasm.Module{ts, F.Fns.funcs(fs), tabs, mems, gs, Nil{}, els, Nil{}, None{}, es}} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Bool, Dc.Wasm.funcs.has_data(F.Fns.funcs(fs)), False{}, fns.no_data(fs)) :
    {Dc.Wasm.keep(Sx.Wasm.Module, Bool.not(_), Sx.Wasm.Module{ts, F.Fns.funcs(fs), tabs, mems, gs, Nil{}, els, Nil{}, None{}, es}) ==
      Some{Sx.Wasm.Module{ts, F.Fns.funcs(fs), tabs, mems, gs, Nil{}, els, Nil{}, None{}, es}} : Maybe<&2, Sx.Wasm.Module>}
  {==}

# the decoder reads the bytes of the module m, when 32 bits hold the size of each
# section
def read(m: Mod, +h: {Mod.ok(m) == True{} : Bool}, +e: {Sc.Secs.fit(Mod.secs(m)) == True{} : Bool}) ->
  {Dc.Wasm.decode.module(Mod.bytes(m)) == Some{Mod.module(m)} : Maybe<&2, Sx.Wasm.Module>}:
  match m:
    case Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      +n = List.length(&2, F.Fn, fs)
      +c1 = Sc.List.of(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{}))
      +c3 = Sc.List.of(n, It.Nums.bytes(F.Fns.types(fs), Nil{}))
      +c4 = Sc.Table.bytes(U32.from_nat(n))
      +c5 = Sc.Mem.bytes(pages)
      +c6 = Sc.List.of(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}))
      +c7 = Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))
      +c9 = Sc.Elem.bytes(Upto(n, 0n))
      +c10 = Sc.List.of(n, F.Fns.bytes(fs, Nil{}))
      +ss = Mod.secs(Mod{ts, fs, pages, gs, xs, ns})
      +b = Sc.Secs.bytes(ss, Nil{})
      +s9 = {Con{Sc.Sec{10, c10}, names.secs(ns)} : List<&2, Sc.Sec>}
      +s7 = {Con{Sc.Sec{9, c9}, s9} : List<&2, Sc.Sec>}
      +s6 = {Con{Sc.Sec{7, c7}, s7} : List<&2, Sc.Sec>}
      +s5 = {Con{Sc.Sec{6, c6}, s6} : List<&2, Sc.Sec>}
      +s4 = {Con{Sc.Sec{5, c5}, s5} : List<&2, Sc.Sec>}
      +s3 = {Con{Sc.Sec{4, c4}, s4} : List<&2, Sc.Sec>}
      +s1 = {Con{Sc.Sec{3, c3}, s3} : List<&2, Sc.Sec>}
      +l1 = K.and.r(N.fits(Nu.n32(), F.len(c1)), Sc.Secs.fit(s1), e)
      +l3 = K.and.r(N.fits(Nu.n32(), F.len(c3)), Sc.Secs.fit(s3), l1)
      +l4 = K.and.r(N.fits(Nu.n32(), F.len(c4)), Sc.Secs.fit(s4), l3)
      +l5 = K.and.r(N.fits(Nu.n32(), F.len(c5)), Sc.Secs.fit(s5), l4)
      +l6 = K.and.r(N.fits(Nu.n32(), F.len(c6)), Sc.Secs.fit(s6), l5)
      +l7 = K.and.r(N.fits(Nu.n32(), F.len(c7)), Sc.Secs.fit(s7), l6)
      +l9 = K.and.r(N.fits(Nu.n32(), F.len(c9)), Sc.Secs.fit(s9), l7)
      +k1 = K.and.l(N.fits(Nu.n32(), F.len(c1)), Sc.Secs.fit(s1), e)
      +k6 = K.and.l(N.fits(Nu.n32(), F.len(c6)), Sc.Secs.fit(s6), l5)
      +k7 = K.and.l(N.fits(Nu.n32(), F.len(c7)), Sc.Secs.fit(s7), l6)
      +k10 = K.and.l(N.fits(Nu.n32(), F.len(c10)), Sc.Secs.fit(names.secs(ns)), l9)
      +fn = list.fits(n, F.Fns.bytes(fs, Nil{}), Sc.fns.le(fs, Nil{}), k10)
      +h1 = K.and.l(It.Tys.ok(ts), F.Fns.ok(fs) && (It.Gls.ok(gs) && It.Xps.ok(xs)), h)
      +h2 = K.and.r(It.Tys.ok(ts), F.Fns.ok(fs) && (It.Gls.ok(gs) && It.Xps.ok(xs)), h)
      +hf = K.and.l(F.Fns.ok(fs), It.Gls.ok(gs) && It.Xps.ok(xs), h2)
      +h3 = K.and.r(F.Fns.ok(fs), It.Gls.ok(gs) && It.Xps.ok(xs), h2)
      +hg = K.and.l(It.Gls.ok(gs), It.Xps.ok(xs), h3)
      +hx = K.and.r(It.Gls.ok(gs), It.Xps.ok(xs), h3)
      Equal.trans(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(Header(b)), Dc.Wasm.decode.module.sections(Some{Sc.Secs.values(ss)}), Some{Mod.module(Mod{ts, fs, pages, gs, xs, ns})},
        header(b, Sc.Secs.values(ss), Sc.secs(ss, F.len(b), e, K.le.refl(F.len(b)))),
        sorted(c1, c3, c4, c5, c6, c7, c9, c10, ns, Mod.module(Mod{ts, fs, pages, gs, xs, ns}),
          parts(c1, c3, c4, c5, c6, c7, c9, c10, It.Tys.types(ts), F.Fns.types(fs), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], It.Gls.globals(gs), It.Xps.exports(xs), [Sc.Elem.of(Upto(n, 0n))], F.Fns.codes(fs),
            Mod.module(Mod{ts, fs, pages, gs, xs, ns}),
            Sc.types(ts, h1, list.fits(List.length(&2, It.Ty, ts), It.Tys.bytes(ts, Nil{}), It.tys.le(ts, Nil{}), k1)),
            funcs.nums(fs, fn),
            Sc.table(U32.from_nat(n)),
            Sc.mem(pages),
            Sc.globals(gs, hg, list.fits(List.length(&2, List<&2, C.As>, gs), It.Gls.bytes(gs, Nil{}), It.gls.le(gs, Nil{}), k6)),
            Sc.exports(xs, hx, list.fits(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}), It.xps.le(xs, Nil{}), k7)),
            Sc.elem(Upto(n, 0n), upto.fits(n, fn)),
            Sc.codes(fs, F.len(c10), hf, k10, K.le.refl(F.len(c10)), Sc.fns.le(fs, Nil{})),
            joined(fs, It.Tys.types(ts), [Sc.Table.of(U32.from_nat(n))], [Sc.Mem.of(pages), It.Far()], It.Gls.globals(gs), It.Xps.exports(xs), [Sc.Elem.of(Upto(n, 0n))]))))
