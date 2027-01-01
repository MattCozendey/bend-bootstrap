# Build: a module is a list of sections
# =====================================
#
# The module of the functions ss (Nu.Slots.module) has nine sections, and 32 bits hold the
# size of each one. The section of the codes is raw bytes here.

import Base
import ../../tuning.bend as Tune
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/parts.bend as Pt
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/sizes.bend as Sz
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

# The sections
# ------------

# those between the types of the functions and their codes: the table, the memory, the
# registers, the exports, and what is in the table. a, r: the numbers of alloc and run
def Mid(+n: Nat, a: Nat, r: Nat) -> List<&2, Sc.Sec>:
  +xs = Mp.Exports(a, r)
  +rg = Mp.Regs(Md.Regs.start(Tune.layout()))
  [Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, rg), It.Gls.bytes(rg, Nil{}))},
    Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}]

# the section of the codes c of n functions, and that of the names ns
def Ends(n: Nat, c: Bs(), +ns: Bs()) -> List<&2, Sc.Sec>:
  [Sc.Sec{10, Sc.List.of(n, c)}, Sc.Sec{0, F.Sized(M.Name.names(), Mp.Names(ns))}]

def Secs(+top: Nat, +n: Nat, ts: Bs(), a: Nat, r: Nat, c: Bs(), ns: Bs()) -> List<&2, Sc.Sec>:
  Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}}

# five sections with any contents. The kernel in Lean would compute the real ones, with the
# numbers of the registers, again for each byte: so they come in only as equal text
def five.bytes(+b: Bs(), +c: Bs(), +d: Bs(), +e: Bs(), +f: Bs(), +s: Bs()) -> {U321.Put(4, F.Sized(b, U321.Put(5, F.Sized(c, U321.Put(6, F.Sized(d, U321.Put(7, F.Sized(e, U321.Put(9, F.Sized(f, s)))))))))) == Sc.Secs.bytes([Sc.Sec{4, b}, Sc.Sec{5, c}, Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}], s) : Bs()}:
  {==}

def mid.text(+n: Nat, +a: Nat, +r: Nat) -> {[Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))},
  Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{}))},
  Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{}))}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}] == Mid(n, a, r) : List<&2, Sc.Sec>}:
  Kt.heads.eq(Sc.Sec, [Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{}))}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}], Mid(n, a, r), {==})

def mid.bytes(+n: Nat, +a: Nat, +r: Nat, +s: Bs()) -> {Mp.Tables(n, a, r, s) == Sc.Secs.bytes(Mid(n, a, r), s) : Bs()}:
  %mid.text(n, a, r) : {Mp.Tables(n, a, r, s) == Sc.Secs.bytes(_, s) : Bs()}
  %Mp.tables.is(n, a, r, s) : {_ == Sc.Secs.bytes([Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout())))}, Sc.Sec{6, Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{}))}, Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{}))}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}], s) : Bs()}
  five.bytes(Sc.Table.bytes(U32.from_nat(n)), Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{})),
    Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})), Sc.Elem.bytes(M.Upto(n, 0n)), s)

def secs.app(xs: List<&2, Sc.Sec>, +ys: List<&2, Sc.Sec>, +r: Bs()) -> {Sc.Secs.bytes(List.append(&2, Sc.Sec, xs, ys), r) == Sc.Secs.bytes(xs, Sc.Secs.bytes(ys, r)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Sc.Sec{+id, +c}, +rest}:
      Equal.cong(Bs(), Bs(), x => U321.Put(id, F.Sized(c, x)), Sc.Secs.bytes(List.append(&2, Sc.Sec, rest, ys), r), Sc.Secs.bytes(rest, Sc.Secs.bytes(ys, r)), secs.app(rest, ys, r))

# the section of n codes with the bytes c, before r
def codes.raw(+n: Nat, +c: Bs(), +r: Bs()) -> {By.Put(10, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), F.len(c)), By.Uleb.nat(n, Pt.app(c, r)))) == U321.Put(10, F.Sized(Sc.List.of(n, c), r)) : Bs()}:
  +s = Sc.List.of(n, c)
  %Equal.sym(Nat, Nat.add(Ob.Uleb.size(n), F.len(c)), F.len(s), Mp.uleb.len(n, c)) : {By.Put(10, By.Uleb.nat(_, By.Uleb.nat(n, Pt.app(c, r)))) == U321.Put(10, F.Sized(s, r)) : Bs()}
  Equal.cong(Bs(), Bs(), x => U321.Put(10, L.Uleb(U32.from_nat(F.len(s)), x)), L.Uleb(U32.from_nat(n), Pt.app(c, r)), Pt.app(s, r), Pt.uleb(U32.from_nat(n), c, r))

# Secs is opened once here. The rest rewrites with it, over any middle: Bend would evaluate
# the numbers of the registers each time to compare two forms of a module
def secs.is(+top: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +c: Bs(), +ns: Bs()) -> {Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}} == Secs(top, n, ts, a, r, c, ns) : List<&2, Sc.Sec>}:
  Kt.heads.eq(Sc.Sec, Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}}, Secs(top, n, ts, a, r, c, ns), {==})

def two.bytes(+b: Bs(), +c: Bs(), +m: List<&2, Sc.Sec>, +e: List<&2, Sc.Sec>) -> {U321.Put(1, F.Sized(b, U321.Put(3, F.Sized(c, Sc.Secs.bytes(List.append(&2, Sc.Sec, m, e), Nil{}))))) == Sc.Secs.bytes(Con{Sc.Sec{1, b}, Con{Sc.Sec{3, c}, List.append(&2, Sc.Sec, m, e)}}, Nil{}) : Bs()}:
  {==}

# the codes with their size m, then the names: code has both
def ends.bytes(+n: Nat, +m: Nat, +code: Bs(), +c: Bs(), +ns: Bs(), e: {code == Pt.app(c, Md.Names.section(ns)) : Bs()}, g: {m == F.len(c) : Nat}) -> {Md.Module.code(n, m, code) == Sc.Secs.bytes(Ends(n, c, ns), Nil{}) : Bs()}:
  +z = Sc.Secs.bytes([Sc.Sec{0, F.Sized(M.Name.names(), Mp.Names(ns))}], Nil{})
  %Equal.sym(Bs(), code, Pt.app(c, Md.Names.section(ns)), e) : {Md.Module.code(n, m, _) == Sc.Secs.bytes(Ends(n, c, ns), Nil{}) : Bs()}
  %Equal.sym(Nat, m, F.len(c), g) : {Md.Module.code(n, _, Pt.app(c, Md.Names.section(ns))) == Sc.Secs.bytes(Ends(n, c, ns), Nil{}) : Bs()}
  %Equal.sym(Bs(), Md.Names.section(ns), z, Mp.names(ns)) : {Md.Module.code(n, F.len(c), Pt.app(c, _)) == U321.Put(10, F.Sized(Sc.List.of(n, c), z)) : Bs()}
  codes.raw(n, c, z)

# what comes after the 8 bytes that begin a module
def start.bytes(+top: Nat, +n: Nat, +ts: Bs(), +x: Bs()) ->
  {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(top), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, x)))))) == M.Header(U321.Put(1, F.Sized(Md.Types.content(top), U321.Put(3, F.Sized(Sc.List.of(n, ts), x))))) : List<&2, Word(8n)>}:
  %Mp.funcs(n, ts, x) : {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, Md.Types.content(top), By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Md.Bytes.size(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, x)))))) == M.Header(U321.Put(1, F.Sized(Md.Types.content(top), _))) : List<&2, Word(8n)>}
  {==}

# FACT: the bytes of a module are those of its sections
def module.bytes(+top: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +m: Nat, +code: Bs(), +c: Bs(), +ns: Bs(), e: {code == Pt.app(c, Md.Names.section(ns)) : Bs()}, g: {m == F.len(c) : Nat}) ->
  {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(Sc.Secs.bytes(Secs(top, n, ts, a, r, c, ns), Nil{})) : List<&2, Word(8n)>}:
  +en = Sc.Secs.bytes(Ends(n, c, ns), Nil{})
  +hd = Md.Types.content(top)
  +tl = Sc.List.of(n, ts)
  %secs.is(top, n, ts, a, r, c, ns) : {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(Sc.Secs.bytes(_, Nil{})) : List<&2, Word(8n)>}
  %two.bytes(hd, tl, Mid(n, a, r), Ends(n, c, ns)) : {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(_) : List<&2, Word(8n)>}
  %Equal.sym(Bs(), Sc.Secs.bytes(List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns)), Nil{}), Sc.Secs.bytes(Mid(n, a, r), en), secs.app(Mid(n, a, r), Ends(n, c, ns), Nil{})) :
    {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(U321.Put(1, F.Sized(hd, U321.Put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %mid.bytes(n, a, r, en) : {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(U321.Put(1, F.Sized(hd, U321.Put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %Mp.tables(n, a, r, en) : {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(U321.Put(1, F.Sized(hd, U321.Put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %ends.bytes(n, m, code, c, ns, e, g) : {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(U321.Put(1, F.Sized(hd, U321.Put(3, F.Sized(tl, Md.Module.tables(n, a, r, _)))))) : List<&2, Word(8n)>}
  %Mp.module.is(top, n, ts, a, r, m, code) : {_ == M.Header(U321.Put(1, F.Sized(hd, U321.Put(3, F.Sized(tl, Md.Module.tables(n, a, r, Md.Module.code(n, m, code))))))) : List<&2, Word(8n)>}
  start.bytes(top, n, ts, Md.Module.tables(n, a, r, Md.Module.code(n, m, code)))

# Sizes
# -----

# the types of the functions ss
def Types(ss: List<&2, Nu.Slot>) -> List<&2, U32>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{Nu.Body.type(Nu.Slot.body(s)), Types(rest)}

def types.bytes(ss: List<&2, Nu.Slot>) -> {It.Nums.bytes(Types(ss), Nil{}) == Nu.Slots.types(ss) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(Bs(), Bs(), x => L.Uleb(Nu.Body.type(Nu.Slot.body(s)), x), It.Nums.bytes(Types(rest), Nil{}), Nu.Slots.types(rest), types.bytes(rest))

def types.len(ss: List<&2, Nu.Slot>) -> {List.length(&2, U32, Types(ss)) == List.length(&2, Nu.Slot, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, Types(rest)), List.length(&2, Nu.Slot, rest), types.len(rest))

# a type for each number of words up to top: less than 2^32 bytes when top < 2^15
def top.fits(top: Nat, h: {Nat.is_lt(top, Nt.Fun.limit()) == True{} : Bool}) -> {Nw.fits(Nms.n32(), F.len(Md.Types.content(top))) == True{} : Bool}:
  match top:
    case 0n:
      {==}
    case 1n+(+w):
      %Equal.sym(Bs(), Md.Types.content(1n+w), Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{})), Mp.types(w)) : {Nw.fits(Nms.n32(), F.len(_)) == True{} : Bool}
      Sz.types.fit(w, Kt.lt.weak(w, Nt.Fun.limit(), Kt.lt.pred(w, Nt.Fun.limit(), h)))

def ends.fit(+n: Nat, +c: Bs(), +ns: Bs(), hc: {Nw.fits(Nms.n32(), 5n+F.len(c)) == True{} : Bool}, hs: {Nw.fits(Nms.n32(), 11n+F.len(ns)) == True{} : Bool}) -> {Sc.Secs.fit(Ends(n, c, ns)) == True{} : Bool}:
  +c0 = F.Sized(M.Name.names(), Mp.Names(ns))
  Kt.and.i(Nw.fits(Nms.n32(), F.len(Sc.List.of(n, c))), Bool.and(Nw.fits(Nms.n32(), F.len(c0)), True{}), Sz.code.fit(n, c, hc), Kt.and.i(Nw.fits(Nms.n32(), F.len(c0)), True{}, Sz.names.fit(ns, hs), {==}))

def app.fit(xs: List<&2, Sc.Sec>, +ys: List<&2, Sc.Sec>, +h: {Sc.Secs.fit(xs) == True{} : Bool}, g: {Sc.Secs.fit(ys) == True{} : Bool}) -> {Sc.Secs.fit(List.append(&2, Sc.Sec, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case Con{Sc.Sec{+id, +c}, +rest}:
      Kt.and.i(Nw.fits(Nms.n32(), F.len(c)), Sc.Secs.fit(List.append(&2, Sc.Sec, rest, ys)), Kt.and.l(Nw.fits(Nms.n32(), F.len(c)), Sc.Secs.fit(rest), h), app.fit(rest, ys, Kt.and.r(Nw.fits(Nms.n32(), F.len(c)), Sc.Secs.fit(rest), h), g))

# for any contents: the kernel would evaluate the contents of each section to compare two forms of a module
def five.fit(+b: Bs(), +c: Bs(), +d: Bs(), +e: Bs(), +f: Bs(), h4: {Nw.fits(Nms.n32(), F.len(b)) == True{} : Bool}, h5: {Nw.fits(Nms.n32(), F.len(c)) == True{} : Bool}, h6: {Nw.fits(Nms.n32(), F.len(d)) == True{} : Bool}, h7: {Nw.fits(Nms.n32(), F.len(e)) == True{} : Bool}, h9: {Nw.fits(Nms.n32(), F.len(f)) == True{} : Bool}) ->
  {Sc.Secs.fit([Sc.Sec{4, b}, Sc.Sec{5, c}, Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}]) == True{} : Bool}:
  Kt.and.i(Nw.fits(Nms.n32(), F.len(b)), Sc.Secs.fit([Sc.Sec{5, c}, Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}]), h4,
    Kt.and.i(Nw.fits(Nms.n32(), F.len(c)), Sc.Secs.fit([Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}]), h5,
      Kt.and.i(Nw.fits(Nms.n32(), F.len(d)), Sc.Secs.fit([Sc.Sec{7, e}, Sc.Sec{9, f}]), h6,
        Kt.and.i(Nw.fits(Nms.n32(), F.len(e)), Sc.Secs.fit([Sc.Sec{9, f}]), h7, Kt.and.i(Nw.fits(Nms.n32(), F.len(f)), True{}, h9, {==})))))

# the memory is the same in each module
def mem.fit() -> {Nw.fits(Nms.n32(), F.len(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))))) == True{} : Bool}:
  {==}

def mid.fit(+n: Nat, +a: Nat, +r: Nat, +h: {Nw.fits(Nms.n27(), n) == True{} : Bool}) -> {Sc.Secs.fit(Mid(n, a, r)) == True{} : Bool}:
  %mid.text(n, a, r) : {Sc.Secs.fit(_) == True{} : Bool}
  five.fit(Sc.Table.bytes(U32.from_nat(n)), Sc.Mem.bytes(U32.from_nat(Rt.Start.pages(~Tune.layout()))), Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Tune.layout()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Tune.layout())), Nil{})),
    Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})), Sc.Elem.bytes(M.Upto(n, 0n)), Sz.table.fit(U32.from_nat(n)), mem.fit(), Sz.regs.fit(), Sz.exports.fit(a, r), Sz.elem.fit(n, h))

def two.fit(+b: Bs(), +c: Bs(), +rest: List<&2, Sc.Sec>, hb: {Nw.fits(Nms.n32(), F.len(b)) == True{} : Bool}, hc: {Nw.fits(Nms.n32(), F.len(c)) == True{} : Bool}, h: {Sc.Secs.fit(rest) == True{} : Bool}) -> {Sc.Secs.fit(Con{Sc.Sec{1, b}, Con{Sc.Sec{3, c}, rest}}) == True{} : Bool}:
  Kt.and.i(Nw.fits(Nms.n32(), F.len(b)), Sc.Secs.fit(Con{Sc.Sec{3, c}, rest}), hb, Kt.and.i(Nw.fits(Nms.n32(), F.len(c)), Sc.Secs.fit(rest), hc, h))

# FACT: 32 bits hold the size of each section
def secs.fit(+top: Nat, +ss: List<&2, Nu.Slot>, +a: Nat, +r: Nat, +c: Bs(), +ns: Bs(), ht: {Nat.is_lt(top, Nt.Fun.limit()) == True{} : Bool}, +hn: {Nw.fits(Nms.n27(), List.length(&2, Nu.Slot, ss)) == True{} : Bool},
  hc: {Nw.fits(Nms.n32(), 5n+F.len(c)) == True{} : Bool}, hs: {Nw.fits(Nms.n32(), 11n+F.len(ns)) == True{} : Bool}) -> {Sc.Secs.fit(Secs(top, List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), a, r, c, ns)) == True{} : Bool}:
  +n = List.length(&2, Nu.Slot, ss)
  %secs.is(top, n, Nu.Slots.types(ss), a, r, c, ns) : {Sc.Secs.fit(_) == True{} : Bool}
  two.fit(Md.Types.content(top), Sc.List.of(n, Nu.Slots.types(ss)), List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns)), top.fits(top, ht),
    (%types.bytes(ss) : {Nw.fits(Nms.n32(), F.len(Sc.List.of(n, _))) == True{} : Bool}; Sz.funcs.fit(n, Types(ss), types.len(ss), hn)),
    app.fit(Mid(n, a, r), Ends(n, c, ns), mid.fit(n, a, r, hn), ends.fit(n, c, ns, hc, hs)))
