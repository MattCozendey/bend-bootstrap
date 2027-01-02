# Build: a module is a list of sections
# =====================================
#
# The module of the functions ss (Nu.Slots.module) has nine sections, and 32 bits hold the
# size of each one. The section of the codes is raw bytes here.

import Base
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
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/sizes.bend as Sz
import ../../../Build/proofs/kit.bend as K
import ../../../../Shared/proofs/split.bend as Spl
import ../../../../Shared/shared.bend as Sd
import ../../../Spirv/Link/proofs/terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

# The sections
# ------------

# those between the types of the functions and their codes: the table, the memory, the
# registers, the exports, and what is in the table. a, r: the numbers of alloc and run
def Mid(+n: Nat, a: Nat, r: Nat) -> List<&2, Sc.Sec>:
  +xs = Mp.Exports(a, r)
  +rg = Mp.Regs.start()
  [Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.bytes.of3()}, Sc.Sec{6, Sc.List.of(C.length.of2(rg), It.Gls.bytes(rg, Nil{}))},
    Sc.Sec{7, Sc.List.of(List.length(&2, It.Xp, xs), It.Xps.bytes(xs, Nil{}))}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}]

# the section of the codes c of n functions, and that of the names ns
def Ends(n: Nat, c: Bs(), +ns: Bs()) -> List<&2, Sc.Sec>:
  [Sc.Sec{10, Sc.List.of(n, c)}, Sc.Sec{0, F.Sized(M.Name.names(), Mp.Names(ns))}]

def Secs(+top: Nat, +n: Nat, ts: Bs(), a: Nat, r: Nat, c: Bs(), ns: Bs()) -> List<&2, Sc.Sec>:
  Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}}

def mid.text(+n: Nat, +a: Nat, +r: Nat) -> {[Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.bytes.of3()},
  Sc.Sec{6, Mp.of.Regs()},
  Sc.Sec{7, Mp.of.Exports(a, r)}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}] == Mid(n, a, r) : List<&2, Sc.Sec>}:
  Kt.heads.eq(Sc.Sec, [Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.bytes.of3()}, Sc.Sec{6, Mp.of.Regs()}, Sc.Sec{7, Mp.of.Exports(a, r)}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}], Mid(n, a, r), {==})

def secs.app(xs: List<&2, Sc.Sec>, +ys: List<&2, Sc.Sec>, +r: Bs()) -> {Sc.Secs.bytes(List.append(&2, Sc.Sec, xs, ys), r) == Sc.Secs.bytes(xs, Sc.Secs.bytes(ys, r)) : Bs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Sc.Sec{+id, +c}, +rest}:
      %secs.app(rest, ys, r) : {Sd.Byte.put(id, F.Sized(c, Sc.Secs.bytes(List.append(&2, Sc.Sec, rest, ys), r))) == Sd.Byte.put(id, F.Sized(c, _)) : Bs()}
      {==}

# Secs is opened once here. The rest rewrites with it, over any middle: Bend would evaluate
# the numbers of the registers each time to compare two forms of a module
def secs.is(+top: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +c: Bs(), +ns: Bs()) -> {Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}} == Secs(top, n, ts, a, r, c, ns) : List<&2, Sc.Sec>}:
  Kt.heads.eq(Sc.Sec, Con{Sc.Sec{1, Md.Types.content(top)}, Con{Sc.Sec{3, Sc.List.of(n, ts)}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}}, Secs(top, n, ts, a, r, c, ns), {==})

# FACT: the bytes of a module are those of its sections
def module.bytes(+top: Nat, +n: Nat, +ts: Bs(), +a: Nat, +r: Nat, +m: Nat, +code: Bs(), +c: Bs(), +ns: Bs(), e: {code == Pt.app(c, Md.Names.section(ns)) : Bs()}, g: {m == Sd.Name.len(c) : Nat}) ->
  {Md.Module.bytes(top, n, ts, a, r, m, code) == M.Header(Sc.Secs.bytes(Secs(top, n, ts, a, r, c, ns), Nil{})) : List<&2, Word(8n)>}:
  +t5 = Md.Types.content(top)
  +t4 = Md.Module.tables(n, a, r, Md.Module.code(n, m, code))
  -t3 = List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))
  +t2 = Sc.Secs.bytes(Ends(n, c, ns), Nil{})
  -t1 = Md.Module.bytes(top, n, ts, a, r, m, code)
  +en = t2
  +hd = t5
  +tl = Sc.List.of(n, ts)
  %secs.is(top, n, ts, a, r, c, ns) : {t1 == M.Header(Sc.Secs.bytes(_, Nil{})) : List<&2, Word(8n)>}
  %{{==} : {Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, Sc.Secs.bytes(t3, Nil{}))))) == Sc.Secs.bytes(Con{Sc.Sec{1, hd}, Con{Sc.Sec{3, tl}, t3}}, Nil{}) : Bs()}} : {t1 == M.Header(_) : List<&2, Word(8n)>}
  %Equal.sym(Bs(), Sc.Secs.bytes(t3, Nil{}), Sc.Secs.bytes(Mid(n, a, r), en), secs.app(Mid(n, a, r), Ends(n, c, ns), Nil{})) :
    {t1 == M.Header(Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %{(%mid.text(n, a, r) : {Mp.Tables(n, a, r, en) == Sc.Secs.bytes(_, en) : Bs()}; %Mp.tables.is(n, a, r, en) : {_ == Sc.Secs.bytes([Sc.Sec{4, Sc.Table.bytes(U32.from_nat(n))}, Sc.Sec{5, Sc.bytes.of3()}, Sc.Sec{6, Mp.of.Regs()}, Sc.Sec{7, Mp.of.Exports(a, r)}, Sc.Sec{9, Sc.Elem.bytes(M.Upto(n, 0n))}], en) : Bs()}; {==}) : {Mp.Tables(n, a, r, en) == Sc.Secs.bytes(Mid(n, a, r), en) : Bs()}} : {t1 == M.Header(Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %Mp.tables(n, a, r, en) : {t1 == M.Header(Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, _))))) : List<&2, Word(8n)>}
  %{(+z = Sc.Secs.bytes([Sc.Sec{0, F.Sized(M.Name.names(), Mp.Names(ns))}], Nil{}); %Equal.sym(Bs(), code, Pt.app(c, Md.Names.section(ns)), e) : {Md.Module.code(n, m, _) == t2 : Bs()}; %Equal.sym(Nat, m, Sd.Name.len(c), g) : {Md.Module.code(n, _, Pt.app(c, Md.Names.section(ns))) == t2 : Bs()}; %Equal.sym(Bs(), Md.Names.section(ns), z, Mp.names(ns)) : {Md.Module.code(n, Sd.Name.len(c), Pt.app(c, _)) == Sd.Byte.put(10, F.Sized(Sc.List.of(n, c), z)) : Bs()}; +s = Sc.List.of(n, c); %Equal.sym(Nat, Nat.add(Ob.Uleb.size(n), Sd.Name.len(c)), Sd.Name.len(s), Mp.uleb.len(n, c)) : {By.Put(10, By.Uleb.nat(_, By.Uleb.nat(n, Pt.app(c, z)))) == Sd.Byte.put(10, F.Sized(s, z)) : Bs()}; Equal.cong(Bs(), Bs(), x => Sd.Byte.put(10, L.Uleb(U32.from_nat(Sd.Name.len(s)), x)), L.Uleb(U32.from_nat(n), Pt.app(c, z)), Pt.app(s, z), Pt.uleb(U32.from_nat(n), c, z))) : {Md.Module.code(n, m, code) == t2 : Bs()}} : {t1 == M.Header(Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, Md.Module.tables(n, a, r, _)))))) : List<&2, Word(8n)>}
  %Mp.module.is(top, n, ts, a, r, m, code) : {_ == M.Header(Sd.Byte.put(1, F.Sized(hd, Sd.Byte.put(3, F.Sized(tl, t4))))) : List<&2, Word(8n)>}
  %Mp.funcs(n, ts, t4) : {By.Puts([0, 97, 115, 109, 1, 0, 0, 0], Md.Section(1, t5, By.Put(3, By.Uleb.nat(Nat.add(Ob.Uleb.size(n), Sd.Name.len(ts)), By.Uleb.nat(n, List.append(&2, Word(8n), ts, t4)))))) == M.Header(Sd.Byte.put(1, F.Sized(t5, _))) : List<&2, Word(8n)>}
  {==}

# Sizes
# -----

# the types of the functions ss
def Types(ss: List<&2, Nu.Slot>) -> List<&2, U32>:
  match ss:
    case Nil{}:
      ss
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
      %types.len(rest) : {1n+List.length(&2, U32, Types(rest)) == 1n+_ : Nat}
      {==}

def app.fit(xs: List<&2, Sc.Sec>, +ys: List<&2, Sc.Sec>, +h: Kt.Yes(Sc.Secs.fit(xs)), g: Kt.Yes(Sc.Secs.fit(ys))) -> Kt.Yes(Sc.Secs.fit(List.append(&2, Sc.Sec, xs, ys))):
  match xs:
    case Nil{}:
      g
    case Con{Sc.Sec{_, +c}, +rest}:
      +t1 = Nw.fits(32n, Sd.Name.len(c))
      Kt.and.i(t1, Sc.Secs.fit(List.append(&2, Sc.Sec, rest, ys)), Kt.and.l(t1, Sc.Secs.fit(rest), h), app.fit(rest, ys, Kt.and.r(t1, Sc.Secs.fit(rest), h), g))

# for any contents: the kernel would evaluate the contents of each section to compare two forms of a module
def five.fit(+b: Bs(), +c: Bs(), +d: Bs(), +e: Bs(), +f: Bs(), h4: Kt.Yes(Nw.fits(32n, Sd.Name.len(b))), h5: Kt.Yes(Nw.fits(32n, Sd.Name.len(c))), h6: Kt.Yes(Nw.fits(32n, Sd.Name.len(d))), h7: Kt.Yes(Nw.fits(32n, Sd.Name.len(e))), h9: Kt.Yes(Nw.fits(32n, Sd.Name.len(f)))) ->
  Kt.Yes(Sc.Secs.fit([Sc.Sec{4, b}, Sc.Sec{5, c}, Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}])):
  Kt.and.i(Nw.fits(32n, Sd.Name.len(b)), Sc.Secs.fit([Sc.Sec{5, c}, Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}]), h4,
    Kt.and.i(Nw.fits(32n, Sd.Name.len(c)), Sc.Secs.fit([Sc.Sec{6, d}, Sc.Sec{7, e}, Sc.Sec{9, f}]), h5,
      Kt.and.i(Nw.fits(32n, Sd.Name.len(d)), Sc.Secs.fit([Sc.Sec{7, e}, Sc.Sec{9, f}]), h6,
        Kt.and.i(Nw.fits(32n, Sd.Name.len(e)), Sc.Secs.fit([Sc.Sec{9, f}]), h7, Kt.and.i(Nw.fits(32n, Sd.Name.len(f)), True{}, h9, {==})))))

# FACT: 32 bits hold the size of each section
def secs.fit(+top: Nat, +ss: List<&2, Nu.Slot>, +a: Nat, +r: Nat, +c: Bs(), +ns: Bs(), ht: Kt.Yes(Nat.is_lt(top, Nt.Fun.limit())), +hn: Kt.Yes(Nw.fits(27n, List.length(&2, Nu.Slot, ss))),
  hc: Kt.Yes(Nw.fits(32n, 5n+Sd.Name.len(c))), hs: Kt.Yes(Nw.fits(32n, 11n+Sd.Name.len(ns)))) -> Kt.Yes(Sc.Secs.fit(Secs(top, List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), a, r, c, ns))):
  +n = List.length(&2, Nu.Slot, ss)
  %secs.is(top, n, Nu.Slots.types(ss), a, r, c, ns) : Kt.Yes(Sc.Secs.fit(_))
  Kt.and.i(Nw.fits(32n, Sd.Name.len(Md.Types.content(top))), Sc.Secs.fit(Con{Sc.Sec{3, Sc.List.of(n, Nu.Slots.types(ss))}, List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))}), Spl.nat(top, top2 => @h: Kt.Yes(Nat.is_lt(top2, Nt.Fun.limit())) -> Kt.Yes(Nw.fits(32n, Sd.Name.len(Md.Types.content(top2)))), h => {==}, +w => h => (%Equal.sym(Bs(), Md.Types.content(1n+w), Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{})), Mp.types(w)) : Kt.Yes(Nw.fits(32n, Sd.Name.len(_))); Sz.types.fit(w, Kt.lt.weak(w, Nt.Fun.limit(), Kt.lt.pred(w, Nt.Fun.limit(), h)))))(ht), Kt.and.i(Nw.fits(32n, Sd.Name.len(Sc.List.of(n, Nu.Slots.types(ss)))), Sc.Secs.fit(List.append(&2, Sc.Sec, Mid(n, a, r), Ends(n, c, ns))), (%types.bytes(ss) : Kt.Yes(Nw.fits(32n, Sd.Name.len(Sc.List.of(n, _)))); Sz.funcs.fit(n, Types(ss), types.len(ss), hn)), app.fit(Mid(n, a, r), Ends(n, c, ns), (%mid.text(n, a, r) : Kt.Yes(Sc.Secs.fit(_)); five.fit(Sc.Table.bytes(U32.from_nat(n)), Sc.Mem.bytes(U32.from_nat(Rt.Start.pages())), Sc.List.of(List.length(&2, List<&2, C.As>, Mp.Regs(Md.Regs.start(Rt.Layout.main()))), It.Gls.bytes(Mp.Regs(Md.Regs.start(Rt.Layout.main())), Nil{})), Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})), Sc.Elem.bytes(M.Upto(n, 0n)), Sz.table.fit(U32.from_nat(n)), {==}, Sz.regs.fit(), Sz.exports.fit(a, r), Sz.elem.fit(n, hn))), (+c0 = F.Sized(M.Name.names(), Mp.Names(ns)); Kt.and.i(Nw.fits(32n, Sd.Name.len(Sc.List.of(n, c))), Bool.and(Nw.fits(32n, Sd.Name.len(c0)), True{}), Sz.code.fit(n, c, hc), Kt.and.i(Nw.fits(32n, Sd.Name.len(c0)), True{}, Sz.names.fit(ns, hs), {==}))))))
