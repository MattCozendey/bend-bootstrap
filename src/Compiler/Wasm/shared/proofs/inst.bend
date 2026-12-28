# Facts about Wasm: an instance
# =============================
#
# What the host gets of the bytes of a module of ours (started): its store, with
# the memory at 0; and what a call of an export does (exported).

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/decode.bend as Dc
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./access.bend as A
import ./code.bend as C
import ./func.bend as F
import ./items.bend as It
import ./sections.bend as Sc
import ./module.bend as M
import ./modvalid.bend as Mv
import ./step.bend as S
import ./memstep.bend as Ms
import ./table.bend as Tb
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321

# Globals
# -------

# the word of a constant
def As.value(x: C.As) -> Word(64n):
  match x:
    case C.As.i64{hi, lo}:
      H.W64(hi, lo)
    case C.As.ten{hi, lo}:
      H.W64(hi, lo)
    case C.As.low{hi, lo}:
      H.W64(hi, lo)
    case C.As.four{y}:
      H.W64(0, y)
    case C.As.mask{m}:
      C.Mask.word(m)
    case _:
      Word.zero(64n)

# the words that the globals gs start with
def Gls.values(gs: List<&2, List<&2, C.As>>) -> List<&2, Sx.Wasm.Value>:
  match gs:
    case Con{Con{x, _}, rest}:
      Con{S.V(As.value(x)), Gls.values(rest)}
    case _:
      Nil{}

def eval.const(x: C.As, -s: Ex.Wasm.Store, h: {Mv.As.is_const(x) == True{} : Bool}) -> {Wm.Wasm.eval(C.As.code([x], Nil{}), s) == Some{S.V(As.value(x))} : Maybe<&2, Sx.Wasm.Value>}:
  match x:
    case C.As.op{+o}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.op{o}], Nil{}), s) == Some{S.V(As.value(C.As.op{o}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.i32{+x}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.i32{x}], Nil{}), s) == Some{S.V(As.value(C.As.i32{x}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.i64{_, _}:
      {==}
    case C.As.ten{_, _}:
      {==}
    case C.As.low{_, _}:
      {==}
    case C.As.four{_}:
      {==}
    case C.As.mask{_}:
      {==}
    case C.As.get{+i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.get{i}], Nil{}), s) == Some{S.V(As.value(C.As.get{i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.set{+i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.set{i}], Nil{}), s) == Some{S.V(As.value(C.As.set{i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.tee{+i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.tee{i}], Nil{}), s) == Some{S.V(As.value(C.As.tee{i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.flo{+o, +i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.flo{o, i}], Nil{}), s) == Some{S.V(As.value(C.As.flo{o, i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.reg{+i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.reg{i}], Nil{}), s) == Some{S.V(As.value(C.As.reg{i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.reg_set{+i}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.reg_set{i}], Nil{}), s) == Some{S.V(As.value(C.As.reg_set{i}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.load{+o}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.load{o}], Nil{}), s) == Some{S.V(As.value(C.As.load{o}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.store{+o}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.store{o}], Nil{}), s) == Some{S.V(As.value(C.As.store{o}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.load8{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.load8{}], Nil{}), s) == Some{S.V(As.value(C.As.load8{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.store8{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.store8{}], Nil{}), s) == Some{S.V(As.value(C.As.store8{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.grow{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.grow{}], Nil{}), s) == Some{S.V(As.value(C.As.grow{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.far_load{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.far_load{}], Nil{}), s) == Some{S.V(As.value(C.As.far_load{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.far_store{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.far_store{}], Nil{}), s) == Some{S.V(As.value(C.As.far_store{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.far_grow{}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.far_grow{}], Nil{}), s) == Some{S.V(As.value(C.As.far_grow{}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.call{+f}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.call{f}], Nil{}), s) == Some{S.V(As.value(C.As.call{f}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.tail{+y, +f}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.tail{y, f}], Nil{}), s) == Some{S.V(As.value(C.As.tail{y, f}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.goto{+t}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.goto{t}], Nil{}), s) == Some{S.V(As.value(C.As.goto{t}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.if{+a, +b}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.if{a, b}], Nil{}), s) == Some{S.V(As.value(C.As.if{a, b}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.when{+a}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.when{a}], Nil{}), s) == Some{S.V(As.value(C.As.when{a}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.loop{+a}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.loop{a}], Nil{}), s) == Some{S.V(As.value(C.As.loop{a}))} : Maybe<&2, Sx.Wasm.Value>}, h)
    case C.As.br{+d}:
      K.ff({Wm.Wasm.eval(C.As.code([C.As.br{d}], Nil{}), s) == Some{S.V(As.value(C.As.br{d}))} : Maybe<&2, Sx.Wasm.Value>}, h)

def with.twice(s: Ex.Wasm.Store, -a: List<&2, Sx.Wasm.Value>, -b: List<&2, Sx.Wasm.Value>) ->
  {Ex.Wasm.Store.with_globals(Ex.Wasm.Store.with_globals(s, a), b) == Ex.Wasm.Store.with_globals(s, b) : Ex.Wasm.Store}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def with.get(s: Ex.Wasm.Store, -a: List<&2, Sx.Wasm.Value>) -> {Ex.Wasm.Store.globals(Ex.Wasm.Store.with_globals(s, a)) == a : List<&2, Sx.Wasm.Value>}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def with.same(s: Ex.Wasm.Store) -> {Ex.Wasm.Store.with_globals(s, Ex.Wasm.Store.globals(s)) == s : Ex.Wasm.Store}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Vals() -> Data:
  List<&2, Sx.Wasm.Value>

def app(xs: Vals(), ys: Vals()) -> Vals():
  List.append(&2, Sx.Wasm.Value, xs, ys)

def globals(gs: List<&2, List<&2, C.As>>, +s: Ex.Wasm.Store, +h: {Mv.Gls.const(gs) == True{} : Bool}) ->
  {Wm.Wasm.globals(It.Gls.globals(gs), s) == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Gls.values(gs)))} : Maybe<&2, Ex.Wasm.Store>}:
  match gs:
    case Nil{}:
      %Equal.sym(Vals(), app(Ex.Wasm.Store.globals(s), Nil{}), Ex.Wasm.Store.globals(s), K.app.nil(Sx.Wasm.Value, Ex.Wasm.Store.globals(s))) : {Some{s} == Some{Ex.Wasm.Store.with_globals(s, _)} : Maybe<&2, Ex.Wasm.Store>}
      %Equal.sym(Ex.Wasm.Store, Ex.Wasm.Store.with_globals(s, Ex.Wasm.Store.globals(s)), s, with.same(s)) : {Some{s} == Some{_} : Maybe<&2, Ex.Wasm.Store>}
      {==}
    case Con{Con{+x, Nil{}}, +rest}:
      +v = S.V(As.value(x))
      +t = Wm.Wasm.with_global(s, v)
      %Equal.sym(Maybe<&2, Sx.Wasm.Value>, Wm.Wasm.eval(C.As.code([x], Nil{}), s), Some{v}, eval.const(x, s, K.and.l(Mv.As.is_const(x), Mv.Gls.const(rest), h))) :
        {Maybe.bind(&2, Sx.Wasm.Value, Ex.Wasm.Store, _, w => Wm.Wasm.globals(It.Gls.globals(rest), Wm.Wasm.with_global(s, w))) == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)}))} : Maybe<&2, Ex.Wasm.Store>}
      %Equal.sym(Maybe<&2, Ex.Wasm.Store>, Wm.Wasm.globals(It.Gls.globals(rest), t), Some{Ex.Wasm.Store.with_globals(t, app(Ex.Wasm.Store.globals(t), Gls.values(rest)))}, globals(rest, t, K.and.r(Mv.As.is_const(x), Mv.Gls.const(rest), h))) :
        {_ == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)}))} : Maybe<&2, Ex.Wasm.Store>}
      %Equal.sym(Vals(), Ex.Wasm.Store.globals(t), app(Ex.Wasm.Store.globals(s), [v]), with.get(s, app(Ex.Wasm.Store.globals(s), [v]))) :
        {Some{Ex.Wasm.Store.with_globals(t, app(_, Gls.values(rest)))} == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)}))} : Maybe<&2, Ex.Wasm.Store>}
      %Equal.sym(Vals(), app(app(Ex.Wasm.Store.globals(s), [v]), Gls.values(rest)), app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)}), K.app.assoc(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), [v], Gls.values(rest))) :
        {Some{Ex.Wasm.Store.with_globals(t, _)} == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)}))} : Maybe<&2, Ex.Wasm.Store>}
      Equal.cong(Ex.Wasm.Store, Maybe<&2, Ex.Wasm.Store>, u => Some{u}, Ex.Wasm.Store.with_globals(t, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)})), Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)})),
        with.twice(s, app(Ex.Wasm.Store.globals(s), [v]), app(Ex.Wasm.Store.globals(s), Con{v, Gls.values(rest)})))
    case Con{Nil{}, +rest}:
      K.ff({Wm.Wasm.globals(It.Gls.globals(Con{Nil{}, rest}), s) == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Gls.values(Con{Nil{}, rest})))} : Maybe<&2, Ex.Wasm.Store>}, h)
    case Con{Con{+x, Con{+y, +zs}}, +rest}:
      K.ff({Wm.Wasm.globals(It.Gls.globals(Con{Con{x, Con{y, zs}}, rest}), s) == Some{Ex.Wasm.Store.with_globals(s, app(Ex.Wasm.Store.globals(s), Gls.values(Con{Con{x, Con{y, zs}}, rest})))} : Maybe<&2, Ex.Wasm.Store>}, h)

# The element segment
# -------------------

def values(n: Nat, +i: Nat, +s: Ex.Wasm.Store) -> {Wm.Wasm.values(Dc.Wasm.elem.funcs(M.Upto(n, i)), s) == Some{Tb.Funcs(n, i)} : Maybe<&2, Vals()>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Maybe<&2, Vals()>, Maybe<&2, Vals()>, r => Wm.Wasm.values.con(Sx.Wasm.Value.func{U32.from_nat(i)}, r), Wm.Wasm.values(Dc.Wasm.elem.funcs(M.Upto(p, 1n+i)), s), Some{Tb.Funcs(p, 1n+i)}, values(p, 1n+i, s))

# a store before the segment comes: no table, no elements
def Early(ms: List<&2, Mm.Wasm.Mem>, gs: Vals(), gr: List<&2, Bool>, bits: List<&2, Bool>) -> Ex.Wasm.Store:
  Ex.Wasm.Store{Nil{}, ms, gs, Nil{}, Nil{}, Nil{}, gr, bits}

# and after it
def Late(+n: Nat, ms: List<&2, Mm.Wasm.Mem>, gs: Vals(), gr: List<&2, Bool>, bits: List<&2, Bool>) -> Ex.Wasm.Store:
  Ex.Wasm.Store{[Tb.Table(n)], ms, gs, [Nil{}], Nil{}, Nil{}, gr, bits}

def Refs0() -> Ex.Wasm.Refs:
  Ex.Wasm.Refs.all{Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}}

def room(+n: Nat, +hn: {N.fits(32n, n) == True{} : Bool}) -> {Ex.Wasm.fits64(H.W64(0, U32.from_nat(n)), N.from(64n, 0n), N.from(64n, Tb.Len(Tb.Funcs(n, 0n)))) == True{} : Bool}:
  %Equal.sym(Nat, Tb.Len(Tb.Funcs(n, 0n)), n, Tb.funcs.len(n, 0n)) : {Ex.Wasm.fits64(H.W64(0, U32.from_nat(n)), N.from(64n, 0n), N.from(64n, _)) == True{} : Bool}
  %Equal.sym(Word(64n), H.W64(0, U32.from_nat(n)), N.from(64n, n), Q.wide(n, hn)) : {Ex.Wasm.fits64(_, N.from(64n, 0n), N.from(64n, n)) == True{} : Bool}
  Tb.inside(n, 0n, n, Tb.small32(n, hn), K.le.refl(n))

def segments(+n: Nat, +ms: List<&2, Mm.Wasm.Mem>, +gs: Vals(), +gr: List<&2, Bool>, +bits: List<&2, Bool>, +hn: {N.fits(32n, n) == True{} : Bool}) ->
  {Wm.Wasm.instantiate.segments([Sc.Elem.of(M.Upto(n, 0n))], Nil{}, Ex.Wasm.Store.with_tables(Early(ms, gs, gr, bits), [Ex.Wasm.Tab{False{}, H.W64(0, U32.from_nat(n)), None{}, Refs0()}])) == Some{Late(n, ms, gs, gr, bits)} : Maybe<&2, Ex.Wasm.Store>}:
  +s = Ex.Wasm.Store.with_tables(Early(ms, gs, gr, bits), [Ex.Wasm.Tab{False{}, H.W64(0, U32.from_nat(n)), None{}, Refs0()}])
  +es = {[Sc.Elem.of(M.Upto(n, 0n))] : List<&2, Sx.Wasm.Elem>}
  %Equal.sym(Maybe<&2, Vals()>, Wm.Wasm.values(Dc.Wasm.elem.funcs(M.Upto(n, 0n)), s), Some{Tb.Funcs(n, 0n)}, values(n, 0n, s)) :
    {Maybe.bind(&2, List<&2, Vals()>, Ex.Wasm.Store, Maybe.bind(&2, Vals(), List<&2, Vals()>, _, vs => Wm.Wasm.elems.con(vs, Some{Nil{}})),
      vs => Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, Wm.Wasm.init.elems(es, 0, Ex.Wasm.Store.with_datas(Ex.Wasm.Store.with_elems(s, vs), Nil{})), s2 => Wm.Wasm.init.datas(Nil{}, 0, s2))) ==
      Some{Late(n, ms, gs, gr, bits)} : Maybe<&2, Ex.Wasm.Store>}
  %Equal.sym(Bool, Ex.Wasm.fits64(H.W64(0, U32.from_nat(n)), N.from(64n, 0n), N.from(64n, Tb.Len(Tb.Funcs(n, 0n)))), True{}, room(n, hn)) :
    {Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, Maybe.map(&2, Ex.Wasm.Store, Ex.Wasm.Store, s2 => Wm.Wasm.drop_elem(0, s2),
      Bool.pick(Maybe<&2, Ex.Wasm.Store>, _, Some{Ex.Wasm.Store{[Tb.Table(n)], ms, gs, [Tb.Funcs(n, 0n)], Nil{}, Nil{}, gr, bits}}, None{})), s2 => Wm.Wasm.init.elems(Nil{}, U32.inc(0), s2)), s2 => Wm.Wasm.init.datas(Nil{}, 0, s2)) ==
      Some{Late(n, ms, gs, gr, bits)} : Maybe<&2, Ex.Wasm.Store>}
  {==}

# Parts of a module
# -----------------

def Mod.gs(m: M.Mod) -> List<&2, List<&2, C.As>>:
  match m:
    case M.Mod{_, _, _, gs, _, _}:
      gs

# how many functions it has
def Mod.count(m: M.Mod) -> Nat:
  match m:
    case M.Mod{_, fs, _, _, _, _}:
      List.length(&2, F.Fn, fs)

def Mod.page(m: M.Mod) -> U32:
  match m:
    case M.Mod{_, _, p, _, _, _}:
      p

def Mod.pages(m: M.Mod) -> Nat:
  match m:
    case M.Mod{_, _, p, _, _, _}:
      U32.to_nat(p)

def no_start(m: M.Mod) -> {Wm.Wasm.module.start(M.Mod.module(m)) == None{} : Maybe<&2, U32>}:
  match m:
    case M.Mod{_, _, _, _, _, _}:
      {==}

def fs.fits(m: M.Mod, h: {N.fits(32n, Mod.count(m)) == True{} : Bool}) -> {N.fits(32n, List.length(&2, F.Fn, Mv.Mod.fs(m))) == True{} : Bool}:
  match m:
    case M.Mod{_, _, _, _, _, _}:
      h

def const.of(m: M.Mod, +h: {Mv.Mod.valid(m) == True{} : Bool}) -> {Mv.Gls.const(Mod.gs(m)) == True{} : Bool}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      +a = Mv.Fns.valid(fs, Mv.Mod.cn(M.Mod{ts, fs, p, gs, xs, ns}))
      +b = Mv.Gls.const(gs)
      +c = Bool.and(U32.is_le(p, 65536), Mv.Xps.valid(xs, List.length(&2, F.Fn, fs)))
      K.and.l(b, c, K.and.r(a, Bool.and(b, c), h))

def store(+m: M.Mod, +ms: List<&2, Mm.Wasm.Mem>, +gr: List<&2, Bool>, +bits: List<&2, Bool>, +hg: {Mv.Gls.const(Mod.gs(m)) == True{} : Bool}, +hn: {N.fits(32n, Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.instantiate.store(M.Mod.module(m), ms, gr, bits) == Some{Late(Mod.count(m), ms, Gls.values(Mod.gs(m)), gr, bits)} : Maybe<&2, Ex.Wasm.Store>}:
  match m:
    case M.Mod{+ts, +fs, +pages, +gs, +xs, +ns}:
      +n = List.length(&2, F.Fn, fs)
      %Equal.sym(Maybe<&2, Ex.Wasm.Store>, Wm.Wasm.globals(It.Gls.globals(gs), Early(ms, Nil{}, gr, bits)), Some{Early(ms, Gls.values(gs), gr, bits)}, globals(gs, Early(ms, Nil{}, gr, bits), hg)) :
        {Maybe.bind(&2, Ex.Wasm.Store, Ex.Wasm.Store, _, +s1 => Maybe.bind(&2, List<&2, Ex.Wasm.Tab>, Ex.Wasm.Store, Wm.Wasm.tables([Sc.Table.of(U32.from_nat(n))], s1),
          ts => Wm.Wasm.instantiate.segments([Sc.Elem.of(M.Upto(n, 0n))], Nil{}, Ex.Wasm.Store.with_tables(s1, ts)))) == Some{Late(n, ms, Gls.values(gs), gr, bits)} : Maybe<&2, Ex.Wasm.Store>}
      segments(n, ms, Gls.values(gs), gr, bits, hn)

# The instance
# ------------

def Rel(rb: Ex.Wasm.Relaxed & List<&2, Bool>) -> Ex.Wasm.Relaxed:
  (r, _) = rb
  r

def Rest(rb: Ex.Wasm.Relaxed & List<&2, Bool>) -> List<&2, Bool>:
  (_, bits) = rb
  bits

# the engine's bits: the first ones fix the relaxed parameters
def Bits(bits: List<&2, Bool>) -> Ex.Wasm.Relaxed & List<&2, Bool>:
  Wm.Wasm.relaxed(Ex.Wasm.bits(11n, bits))

# what stays the same through the runs of the module of m
def Fx(+m: M.Mod, lim: Word(64n), bits: List<&2, Bool>) -> Ex.Wasm.Fixed:
  Ex.Wasm.Fixed{M.Mod.module(m), Vd.Wasm.valid.canon(Wm.Wasm.module.types(M.Mod.module(m)), Wm.Wasm.module.types(M.Mod.module(m)), Nil{}, 0), lim, Rel(Bits(bits))}

# the parts of the store that never change
def Out(m: M.Mod, bits: List<&2, Bool>) -> Ms.Out:
  Ms.Out{[Tb.Table(Mod.count(m))], [Nil{}], Nil{}, Nil{}, Rest(Bits(bits))}

# the memory and the arrays' memory at the start
def Zero() -> Ms.Two:
  Ms.Two{Mm.Wasm.Bytes.zero{}, 1n, Mm.Wasm.Bytes.zero{}}

def Mems(m: M.Mod) -> List<&2, Mm.Wasm.Mem>:
  [A.Pages(Mod.pages(m), Mm.Wasm.Bytes.zero{}), A.Pages(1n, Mm.Wasm.Bytes.zero{})]

# the store at the start, on an engine with the answers gr to grows
def Start(+m: M.Mod, gr: List<&2, Bool>, bits: List<&2, Bool>) -> Ex.Wasm.Store:
  Ms.St(Out(m, bits), Gls.values(Mod.gs(m)), Mod.pages(m), Zero(), gr)

def pages(+u: U32) -> {[Mm.Wasm.Mem{False{}, H.W64(0, u), None{}, Mm.Wasm.Bytes.zero{}}, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero{}}] == [A.Pages(U32.to_nat(u), Mm.Wasm.Bytes.zero{}), A.Pages(1n, Mm.Wasm.Bytes.zero{})] : List<&2, Mm.Wasm.Mem>}:
  Equal.cong(Word(64n), List<&2, Mm.Wasm.Mem>, w => [Mm.Wasm.Mem{False{}, w, None{}, Mm.Wasm.Bytes.zero{}}, A.Pages(1n, Mm.Wasm.Bytes.zero{})], H.W64(0, u), N.from(64n, U32.to_nat(u)),
    (%U321.back(u) : {H.W64(0, _) == N.from(64n, U32.to_nat(u)) : Word(64n)}; Q.wide(U32.to_nat(u), Dou.fits.u32(u)) : {H.W64(0, u) == N.from(64n, U32.to_nat(u)) : Word(64n)}))

def relaxed(rb: Ex.Wasm.Relaxed & List<&2, Bool>, -fuel: Nat, +m: M.Mod, +lim: Word(64n), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +hg: {Mv.Gls.const(Mod.gs(m)) == True{} : Bool}, +hn: {N.fits(32n, Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.instantiate.relaxed(rb, fuel, M.Mod.module(m), Mems(m), lim, gr, cs) ==
    Wm.Wasm.Made.instance{Wm.Wasm.Instance{Ex.Wasm.Fixed{M.Mod.module(m), Vd.Wasm.valid.canon(Wm.Wasm.module.types(M.Mod.module(m)), Wm.Wasm.module.types(M.Mod.module(m)), Nil{}, 0), lim, Rel(rb)},
      Late(Mod.count(m), Mems(m), Gls.values(Mod.gs(m)), gr, Rest(rb)), cs}, 0n} : Wm.Wasm.Made}:
  (+r, +bits) = rb
  +ms = {Mems(m) : List<&2, Mm.Wasm.Mem>}
  +fx = {Ex.Wasm.Fixed{M.Mod.module(m), Vd.Wasm.valid.canon(Wm.Wasm.module.types(M.Mod.module(m)), Wm.Wasm.module.types(M.Mod.module(m)), Nil{}, 0), lim, r} : Ex.Wasm.Fixed}
  %Equal.sym(Maybe<&2, Ex.Wasm.Store>, Wm.Wasm.instantiate.store(M.Mod.module(m), ms, gr, bits), Some{Late(Mod.count(m), ms, Gls.values(Mod.gs(m)), gr, bits)}, store(m, ms, gr, bits, hg, hn)) :
    {Wm.Wasm.instantiate.stored(_, fuel, fx, Wm.Wasm.module.start(M.Mod.module(m)), cs) == Wm.Wasm.Made.instance{Wm.Wasm.Instance{fx, Late(Mod.count(m), ms, Gls.values(Mod.gs(m)), gr, bits), cs}, 0n} : Wm.Wasm.Made}
  %Equal.sym(Maybe<&2, U32>, Wm.Wasm.module.start(M.Mod.module(m)), None{}, no_start(m)) :
    {Wm.Wasm.instantiate.stored(Some{Late(Mod.count(m), ms, Gls.values(Mod.gs(m)), gr, bits)}, fuel, fx, _, cs) == Wm.Wasm.Made.instance{Wm.Wasm.Instance{fx, Late(Mod.count(m), ms, Gls.values(Mod.gs(m)), gr, bits), cs}, 0n} : Wm.Wasm.Made}
  {==}

# the engine lets the memories start with their pages
def Allows(+lim: Word(64n), m: M.Mod) -> Bool:
  Cmp.is_le(Word.cmp(64n, H.W64(0, Mod.page(m)), lim)) && Cmp.is_le(Word.cmp(64n, H.W64(0, 1), lim))

def accepted(-fuel: Nat, m: M.Mod, +lim: Word(64n), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +hl: {Allows(lim, m) == True{} : Bool}) ->
  {Wm.Wasm.instantiate.accepted(True{}, fuel, M.Mod.module(m), lim, gr, cs, bits) ==
    Wm.Wasm.instantiate.relaxed(Bits(bits), fuel, M.Mod.module(m), Mems(m), lim, gr, cs) : Wm.Wasm.Made}:
  match m:
    case M.Mod{+ts, +fs, +p, +gs, +xs, +ns}:
      +a = Cmp.is_le(Word.cmp(64n, H.W64(0, p), lim))
      +b = Cmp.is_le(Word.cmp(64n, H.W64(0, 1), lim))
      %Equal.sym(Bool, a, True{}, K.and.l(a, b, hl)) :
        {Wm.Wasm.instantiate.sized(Wm.Wasm.mems.if(_, Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero{}}, u => Wm.Wasm.mems([It.Far()], lim)), fuel, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), lim, gr, cs, Bits(bits)) ==
          Wm.Wasm.instantiate.relaxed(Bits(bits), fuel, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), Mems(M.Mod{ts, fs, p, gs, xs, ns}), lim, gr, cs) : Wm.Wasm.Made}
      %Equal.sym(Bool, b, True{}, K.and.r(a, b, hl)) :
        {Wm.Wasm.instantiate.sized(Wm.Wasm.mems.con(Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero{}}, Wm.Wasm.mems.if(_, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero{}}, u => Some{Nil{}})), fuel, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), lim, gr, cs, Bits(bits)) ==
          Wm.Wasm.instantiate.relaxed(Bits(bits), fuel, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), Mems(M.Mod{ts, fs, p, gs, xs, ns}), lim, gr, cs) : Wm.Wasm.Made}
      Equal.cong(List<&2, Mm.Wasm.Mem>, Wm.Wasm.Made, ms => Wm.Wasm.instantiate.relaxed(Bits(bits), fuel, M.Mod.module(M.Mod{ts, fs, p, gs, xs, ns}), ms, lim, gr, cs),
        [Mm.Wasm.Mem{False{}, H.W64(0, p), None{}, Mm.Wasm.Bytes.zero{}}, Mm.Wasm.Mem{False{}, H.W64(0, 1), None{}, Mm.Wasm.Bytes.zero{}}], [A.Pages(U32.to_nat(p), Mm.Wasm.Bytes.zero{}), A.Pages(1n, Mm.Wasm.Bytes.zero{})], pages(p))

# all that a module of ours must fulfil
def Mod.fine(+m: M.Mod) -> Bool:
  M.Mod.ok(m) && (Mv.Mod.valid(m) && Sc.Secs.fit(M.Mod.secs(m)))

# the instance that the host gets from the bytes of m
def started(+fuel: Nat, +m: M.Mod, +lim: Word(64n), +gr: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +h: {Mod.fine(m) == True{} : Bool}, +hn: {N.fits(32n, Mod.count(m)) == True{} : Bool}, +hl: {Allows(lim, m) == True{} : Bool}) ->
  {Wm.Wasm.instantiate(fuel, M.Mod.bytes(m), Wm.Wasm.Engine{lim, gr, True{}, cs, bits}) == Wm.Wasm.Made.instance{Wm.Wasm.Instance{Fx(m, lim, bits), Start(m, gr, bits), cs}, 0n} : Wm.Wasm.Made}:
  +ok = M.Mod.ok(m)
  +va = Mv.Mod.valid(m)
  +le = Sc.Secs.fit(M.Mod.secs(m))
  +h2 = K.and.r(ok, Bool.and(va, le), h)
  +hv = K.and.l(va, le, h2)
  %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(M.Mod.bytes(m)), Some{M.Mod.module(m)}, M.read(m, K.and.l(ok, Bool.and(va, le), h), K.and.r(va, le, h2))) :
    {Wm.Wasm.instantiate.decoded(fuel, _, Wm.Wasm.Engine{lim, gr, True{}, cs, bits}) == Wm.Wasm.Made.instance{Wm.Wasm.Instance{Fx(m, lim, bits), Start(m, gr, bits), cs}, 0n} : Wm.Wasm.Made}
  %Equal.sym(Bool, Vd.Wasm.valid.module(M.Mod.module(m)), True{}, Mv.valid(m, hv, fs.fits(m, hn))) :
    {Wm.Wasm.instantiate.valid(_, fuel, M.Mod.module(m), Wm.Wasm.Engine{lim, gr, True{}, cs, bits}) == Wm.Wasm.Made.instance{Wm.Wasm.Instance{Fx(m, lim, bits), Start(m, gr, bits), cs}, 0n} : Wm.Wasm.Made}
  Equal.trans(Wm.Wasm.Made, Wm.Wasm.instantiate.accepted(True{}, fuel, M.Mod.module(m), lim, gr, cs, bits),
    Wm.Wasm.instantiate.relaxed(Bits(bits), fuel, M.Mod.module(m), Mems(m), lim, gr, cs),
    Wm.Wasm.Made.instance{Wm.Wasm.Instance{Fx(m, lim, bits), Start(m, gr, bits), cs}, 0n},
    accepted(fuel, m, lim, gr, cs, bits, hl), relaxed(Bits(bits), fuel, m, lim, gr, cs, const.of(m, hv), hn))
