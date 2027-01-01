# Build: the names of a module, and its functions
# ===============================================
#
# The custom section "name" has the number and the name of each function (Nu.Slots.names).
# The decoder gives them back, and with the codes they are the functions of the slots.

import Base
import ../../Model/shared/decode.bend as Dc
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/index.bend as Ix
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/parts.bend as Pt
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_label.bend as Lb
import ./walk_codes.bend as Cd
import ../../../../Shared/proofs/nums.bend as Nms

def Got.named() -> Data:
  Maybe<&2, Dc.Wasm.Decoded<List<&2, Sp.Named>>>

# The list of names
# -----------------

# the entries ns of a name map
def Nameds.bytes(ns: List<&2, Sp.Named>) -> List<&2, Word(8n)>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{Sp.Named{i, +k}, rest}:
      L.Uleb(i, F.Sized(k, Nameds.bytes(rest)))

def Len(ns: List<&2, Sp.Named>) -> Nat:
  List.length(&2, Sp.Named, ns)

def items(+f: Nat, n: Nat, bs: List<&2, Word(8n)>) -> Got.named():
  Dc.Wasm.decode.items(~Sp.Named, ~(g => b => Sp.Named.read(b)), f, n, bs)

def named.read(+i: U32, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +h: {Nw.fits(Nms.n32(), F.len(c)) == True{} : Bool}) -> {Sp.Named.read(L.Uleb(i, F.Sized(c, r))) == L.Got(Sp.Named, Sp.Named{i, c}, r) : Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(L.Uleb(i, F.Sized(c, r))), L.Got(U32, i, F.Sized(c, r)), L.u32(i, F.Sized(c, r))) :
    {Dc.Wasm.decode.bind(U32, Sp.Named, _, j => s => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sp.Named, k => Sp.Named{j, k}, Dc.Wasm.decode.bytes(s))) == L.Got(Sp.Named, Sp.Named{i, c}, r) : Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>}
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>, m => Dc.Wasm.decode.map(List<&2, Word(8n)>, Sp.Named, k => Sp.Named{i, k}, m), Dc.Wasm.decode.bytes(F.Sized(c, r)), L.Got(List<&2, Word(8n)>, c, r), It.bytes(c, r, h))

# each name takes a byte or more
def names.count(ns: List<&2, Sp.Named>) -> {Nat.is_le(Len(ns), F.len(Nameds.bytes(ns))) == True{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{Sp.Named{+i, +c}, +rest}:
      +m = Nameds.bytes(rest)
      It.more.le(Len(rest), L.Uleb(i, F.Sized(c, m)), F.Sized(c, m), It.more.uleb(i, F.Sized(c, m)), Kt.le.trans(Len(rest), F.len(m), F.len(F.Sized(c, m)), names.count(rest), F.sized.le.r(c, m)))

def uleb.le(+i: U32, +s: List<&2, Word(8n)>) -> {Nat.is_le(F.len(s), F.len(L.Uleb(i, s))) == True{} : Bool}:
  Kt.le.trans(F.len(s), 1n+F.len(s), F.len(L.Uleb(i, s)), Kt.le.succ(F.len(s), F.len(s), Kt.le.refl(F.len(s))), It.more.le(F.len(s), L.Uleb(i, s), s, It.more.uleb(i, s), Kt.le.refl(F.len(s))))

# lim: how many bytes the names have at most
def names.read(ns: List<&2, Sp.Named>, +f: Nat, +lim: Nat, +e: {Nw.fits(Nms.n32(), lim) == True{} : Bool}, +g: {Nat.is_le(F.len(Nameds.bytes(ns)), lim) == True{} : Bool}) ->
  {items(f, Len(ns), Nameds.bytes(ns)) == L.Got(List<&2, Sp.Named>, ns, Nil{}) : Got.named()}:
  match ns:
    case Nil{}:
      {==}
    case Con{Sp.Named{+i, +c}, +rest}:
      +m = Nameds.bytes(rest)
      +g2 = {Kt.le.trans(F.len(F.Sized(c, m)), F.len(L.Uleb(i, F.Sized(c, m))), lim, uleb.le(i, F.Sized(c, m)), g) : {Nat.is_le(F.len(F.Sized(c, m)), lim) == True{} : Bool}}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>, Sp.Named.read(L.Uleb(i, F.Sized(c, m))), L.Got(Sp.Named, Sp.Named{i, c}, m), named.read(i, c, m, Nw.fits.le(Nms.n32(), F.len(c), lim, Kt.le.trans(F.len(c), F.len(F.Sized(c, m)), lim, F.sized.le(c, m), g2), e))) :
        {Dc.Wasm.decode.bind(Sp.Named, List<&2, Sp.Named>, _, x => r => Dc.Wasm.decode.cons(Sp.Named, x, items(f, Len(rest), r))) == L.Got(List<&2, Sp.Named>, Con{Sp.Named{i, c}, rest}, Nil{}) : Got.named()}
      Equal.cong(Got.named(), Got.named(), x => Dc.Wasm.decode.cons(Sp.Named, Sp.Named{i, c}, x), items(f, Len(rest), m), L.Got(List<&2, Sp.Named>, rest, Nil{}),
        names.read(rest, f, lim, e, Kt.le.trans(F.len(m), F.len(F.Sized(c, m)), lim, F.sized.le.r(c, m), g2)))

# how many names there are, and the names
def Names.content(+ns: List<&2, Sp.Named>) -> List<&2, Word(8n)>:
  L.Uleb(U32.from_nat(Len(ns)), Nameds.bytes(ns))

def names.list(+ns: List<&2, Sp.Named>, +n: {Nw.fits(Nms.n32(), Len(ns)) == True{} : Bool}, +e: {Nw.fits(Nms.n32(), F.len(Nameds.bytes(ns))) == True{} : Bool}) ->
  {Dc.Wasm.decode.done(List<&2, Sp.Named>, Dc.Wasm.decode.list(~Sp.Named, ~(f => b => Sp.Named.read(b)), 0n, Names.content(ns))) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}:
  +c = Nameds.bytes(ns)
  It.listed(Sp.Named, k => r => items(0n, k, r), Len(ns), c, ns, n, names.count(ns), names.read(ns, 0n, F.len(c), e, Kt.le.refl(F.len(c))))

# Sections
# --------

def sections.read(+cs: List<&2, Sc.Sec>, +h: {Sc.Secs.fit(cs) == True{} : Bool}) -> {Sp.Bytes.sections(Sc.Secs.bytes(cs, Nil{})) == Some{Sc.Secs.values(cs)} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  Sc.secs(cs, F.len(Sc.Secs.bytes(cs, Nil{})), h, Kt.le.refl(F.len(Sc.Secs.bytes(cs, Nil{}))))

def Find(cs: List<&2, Sc.Sec>, +id: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  Dc.Wasm.sections.find(Sc.Secs.values(cs), id)

# the content of the section id among the sections cs
def section.read(+cs: List<&2, Sc.Sec>, +id: Nat, +h: {Sc.Secs.fit(cs) == True{} : Bool}) -> {Sp.Bytes.section(Sc.Secs.bytes(cs, Nil{}), id) == Dc.Wasm.sections.find(Sc.Secs.values(cs), id) : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, List<&2, Word(8n)>>, m => Maybe.bind(&2, List<&2, Dc.Wasm.Section>, List<&2, Word(8n)>, m, ss => Dc.Wasm.sections.find(ss, id)), Sp.Bytes.sections(Sc.Secs.bytes(cs, Nil{})), Some{Sc.Secs.values(cs)}, sections.read(cs, h))

def one.find(+c: List<&2, Word(8n)>) -> {Dc.Wasm.sections.find(Sc.Secs.values([Sc.Sec{1, c}]), 1n) == Some{c} : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# the names of functions are the part 1 of the section
def part.read(+c: List<&2, Word(8n)>, +h: {Nw.fits(Nms.n32(), F.len(c)) == True{} : Bool}) -> {Sp.Bytes.section(Mp.Names(c), 1n) == Some{c} : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(Mp.Names(c), 1n), Dc.Wasm.sections.find(Sc.Secs.values([Sc.Sec{1, c}]), 1n), Some{c}, section.read([Sc.Sec{1, c}], 1n, Kt.and.i(Nw.fits(Nms.n32(), F.len(c)), True{}, h, {==})), one.find(c))

# what the section "name" says, from the names c
def Names.read(m: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Sp.Named>>:
  Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Sp.Named>, m, c => Dc.Wasm.decode.done(List<&2, Sp.Named>, Dc.Wasm.decode.list(~Sp.Named, ~(f => b => Sp.Named.read(b)), 0n, c)))

def names.head(+c: List<&2, Word(8n)>) -> {Sp.Names.section.of(Dc.Wasm.Decoded{M.Name.names(), Mp.Names(c)}) == Names.read(Sp.Bytes.section(Mp.Names(c), 1n)) : Maybe<&2, List<&2, Sp.Named>>}:
  {==}

# FACT: the content of the section "name", read back
def names.section(+ns: List<&2, Sp.Named>, +n: {Nw.fits(Nms.n32(), Len(ns)) == True{} : Bool}, +e: {Nw.fits(Nms.n32(), F.len(Nameds.bytes(ns))) == True{} : Bool}, +g: {Nw.fits(Nms.n32(), F.len(Names.content(ns))) == True{} : Bool}) ->
  {Sp.Names.section(F.Sized(M.Name.names(), Mp.Names(Names.content(ns)))) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}:
  +c = Names.content(ns)
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, Dc.Wasm.decode.bytes(F.Sized(M.Name.names(), Mp.Names(c))), L.Got(List<&2, Word(8n)>, M.Name.names(), Mp.Names(c)), It.bytes(M.Name.names(), Mp.Names(c), {==})) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>, List<&2, Sp.Named>, _, r => Sp.Names.section.of(r)) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section.of(Dc.Wasm.Decoded{M.Name.names(), Mp.Names(c)}), Names.read(Sp.Bytes.section(Mp.Names(c), 1n)), names.head(c)) : {_ == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(Mp.Names(c), 1n), Some{c}, part.read(c, g)) : {Names.read(_) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}
  names.list(ns, n, e)

# The names of a program
# ----------------------

# the full names of the functions ss, from the number i on
def Fulls(ss: List<&2, Nu.Slot>, +i: U32) -> List<&2, Sp.Named>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Nu.Slot.fn{h, u, _}, rest}:
      Con{Sp.Named{i, Lb.Label(h, u)}, Fulls(rest, U32.inc(i))}
    case Con{Nu.Slot.empty{}, rest}:
      Fulls(rest, U32.inc(i))

# the short name of the function u of h in the program l
def Short(h: Nt.Home, u: Nat, l: Lk.Linked) -> List<&2, Word(8n)>:
  match h u:
    case Nt.Home.def{s, k} 1n+_:
      Lk.Digits.put(Nu.Digits.of(U32.to_nat(Nu.Num.fn(l, Nt.Home.def{s, k}, 0n))), Nil{})
    case i v:
      Lb.Label(i, v)

def Shorts(ss: List<&2, Nu.Slot>, +i: U32, +l: Lk.Linked) -> List<&2, Sp.Named>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Nu.Slot.fn{h, u, _}, rest}:
      Con{Sp.Named{i, Short(h, u, l)}, Shorts(rest, U32.inc(i), l)}
    case Con{Nu.Slot.empty{}, rest}:
      Shorts(rest, U32.inc(i), l)

def Named.if(full: Bool, ss: List<&2, Nu.Slot>, l: Lk.Linked) -> List<&2, Sp.Named>:
  match full:
    case True{}:
      Fulls(ss, 0)
    case False{}:
      Shorts(ss, 0, l)

# the names of the functions ss in the program l
def Named.of(ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> List<&2, Sp.Named>:
  Named.if(Lk.Linked.is_full(l), ss, l)

def full.bytes(ss: List<&2, Nu.Slot>, +i: U32) -> {Nu.Slots.names(ss, i) == Nameds.bytes(Fulls(ss, i)) : List<&2, Word(8n)>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, _}, +rest}:
      %full.bytes(rest, U32.inc(i)) : {L.Uleb(i, Nu.Name.bytes(h, Nu.Digits.of(u), Nu.Slots.names(rest, U32.inc(i)))) == L.Uleb(i, F.Sized(Lb.Label(h, u), _)) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => L.Uleb(i, x), Nu.Name.bytes(h, Nu.Digits.of(u), Nu.Slots.names(rest, U32.inc(i))), F.Sized(Lb.Label(h, u), Nu.Slots.names(rest, U32.inc(i))), Lb.name.sized(h, Nu.Digits.of(u), Nu.Slots.names(rest, U32.inc(i))))
    case Con{Nu.Slot.empty{}, +rest}:
      full.bytes(rest, U32.inc(i))

def digits.sized(+ds: List<&2, U32>, +r: List<&2, Word(8n)>) -> {By.Uleb.nat(List.length(&2, U32, ds), Lk.Digits.put(ds, r)) == F.Sized(Lk.Digits.put(ds, Nil{}), r) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Lk.Digits.put(ds, r), Pt.app(Lk.Digits.put(ds, Nil{}), r), Lb.digits.app(ds, Nil{}, r)) : {By.Uleb.nat(List.length(&2, U32, ds), _) == F.Sized(Lk.Digits.put(ds, Nil{}), r) : List<&2, Word(8n)>}
  %Equal.sym(Nat, F.len(Lk.Digits.put(ds, Nil{})), Nat.add(List.length(&2, U32, ds), 0n), Lb.digits.len(ds, Nil{})) : {L.Uleb(U32.from_nat(List.length(&2, U32, ds)), Pt.app(Lk.Digits.put(ds, Nil{}), r)) == L.Uleb(U32.from_nat(_), Pt.app(Lk.Digits.put(ds, Nil{}), r)) : List<&2, Word(8n)>}
  %Equal.sym(Nat, Nat.add(List.length(&2, U32, ds), 0n), List.length(&2, U32, ds), Kt.add.zero(List.length(&2, U32, ds))) : {L.Uleb(U32.from_nat(List.length(&2, U32, ds)), Pt.app(Lk.Digits.put(ds, Nil{}), r)) == L.Uleb(U32.from_nat(_), Pt.app(Lk.Digits.put(ds, Nil{}), r)) : List<&2, Word(8n)>}
  {==}

def short.sized(h: Nt.Home, u: Nat, +l: Lk.Linked, +r: List<&2, Word(8n)>) -> {Nu.Name.short(h, u, l, r) == F.Sized(Short(h, u, l), r) : List<&2, Word(8n)>}:
  match h u:
    case Nt.Home.def{+s, +k} 0n:
      Lb.name.sized(Nt.Home.def{s, k}, Nu.Digits.of(0n), r)
    case Nt.Home.def{+s, +k} 1n+_:
      digits.sized(Nu.Digits.of(U32.to_nat(Nu.Num.fn(l, Nt.Home.def{s, k}, 0n))), r)
    case Nt.Home.rt{} +v:
      Lb.name.sized(Nt.Home.rt{}, Nu.Digits.of(v), r)

def short.bytes(ss: List<&2, Nu.Slot>, +i: U32, +l: Lk.Linked) -> {Nu.Slots.short(ss, i, l) == Nameds.bytes(Shorts(ss, i, l)) : List<&2, Word(8n)>}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, _}, +rest}:
      %short.bytes(rest, U32.inc(i), l) : {L.Uleb(i, Nu.Name.short(h, u, l, Nu.Slots.short(rest, U32.inc(i), l))) == L.Uleb(i, F.Sized(Short(h, u, l), _)) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => L.Uleb(i, x), Nu.Name.short(h, u, l, Nu.Slots.short(rest, U32.inc(i), l)), F.Sized(Short(h, u, l), Nu.Slots.short(rest, U32.inc(i), l)), short.sized(h, u, l, Nu.Slots.short(rest, U32.inc(i), l)))
    case Con{Nu.Slot.empty{}, +rest}:
      short.bytes(rest, U32.inc(i), l)

def full.count(ss: List<&2, Nu.Slot>, +i: U32) -> {Nu.Slots.count(ss) == Len(Fulls(ss, i)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Nu.Slots.count(rest), Len(Fulls(rest, U32.inc(i))), full.count(rest, U32.inc(i)))
    case Con{Nu.Slot.empty{}, +rest}:
      full.count(rest, U32.inc(i))

def short.count(ss: List<&2, Nu.Slot>, +i: U32, +l: Lk.Linked) -> {Nu.Slots.count(ss) == Len(Shorts(ss, i, l)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Nu.Slots.count(rest), Len(Shorts(rest, U32.inc(i), l)), short.count(rest, U32.inc(i), l))
    case Con{Nu.Slot.empty{}, +rest}:
      short.count(rest, U32.inc(i), l)

def content.if(b: Bool, +ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> {By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named.if(b, ss, l)) == Names.content(Named.if(b, ss, l)) : List<&2, Word(8n)>}:
  match b:
    case True{}:
      %full.bytes(ss, 0) : {L.Uleb(U32.from_nat(Nu.Slots.count(ss)), Nu.Slots.names(ss, 0)) == L.Uleb(U32.from_nat(Len(Fulls(ss, 0))), _) : List<&2, Word(8n)>}
      Equal.cong(Nat, List<&2, Word(8n)>, n => L.Uleb(U32.from_nat(n), Nu.Slots.names(ss, 0)), Nu.Slots.count(ss), Len(Fulls(ss, 0)), full.count(ss, 0))
    case False{}:
      %short.bytes(ss, 0, l) : {L.Uleb(U32.from_nat(Nu.Slots.count(ss)), Nu.Slots.short(ss, 0, l)) == L.Uleb(U32.from_nat(Len(Shorts(ss, 0, l))), _) : List<&2, Word(8n)>}
      Equal.cong(Nat, List<&2, Word(8n)>, n => L.Uleb(U32.from_nat(n), Nu.Slots.short(ss, 0, l)), Nu.Slots.count(ss), Len(Shorts(ss, 0, l)), short.count(ss, 0, l))

# FACT: the names in the module are these
def named.content(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> {By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l)) == Names.content(Named.of(ss, l)) : List<&2, Word(8n)>}:
  content.if(Lk.Linked.is_full(l), ss, l)

def count.if(b: Bool, +ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> {Nu.Slots.count(ss) == Len(Named.if(b, ss, l)) : Nat}:
  match b:
    case True{}:
      full.count(ss, 0)
    case False{}:
      short.count(ss, 0, l)

def named.count(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> {Nu.Slots.count(ss) == Len(Named.of(ss, l)) : Nat}:
  count.if(Lk.Linked.is_full(l), ss, l)
