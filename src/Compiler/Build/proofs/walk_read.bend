# Build: the names of a module, and its functions
# ===============================================
#
# The custom section "name" has the number and the name of each function (Nu.Slots.names).
# The decoder gives them back, and with the codes they are the functions of the slots.

import Base
import ../../../Wasm/shared/decode.bend as Dc
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/num.bend as Nw
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/leb.bend as L
import ../../shared/wasm/parts.bend as Pt
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/items.bend as It
import ../../shared/wasm/sections.bend as Sc
import ../../shared/wasm/module.bend as M
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ./kit.bend as K
import ./walk_label.bend as Lb
import ./walk_codes.bend as Cd

def Bs() -> Data:
  List<&2, Word(8n)>

def Got.named() -> Data:
  Maybe<&2, Dc.Wasm.Decoded<List<&2, Sp.Named>>>

# The list of names
# -----------------

# the names of the functions ss, from the number i on
def Nameds(ss: List<&2, Nu.Slot>, +i: U32) -> List<&2, Sp.Named>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Nu.Slot.fn{h, u, _}, rest}:
      Con{Sp.Named{i, Lb.Label(h, u)}, Nameds(rest, U32.inc(i))}
    case Con{Nu.Slot.empty{}, rest}:
      Nameds(rest, U32.inc(i))

def items(+f: Nat, n: Nat, bs: Bs()) -> Got.named():
  Dc.Wasm.decode.items(~Sp.Named, ~(g => b => Sp.Named.read(b)), f, n, bs)

def named.read(+i: U32, +c: Bs(), +r: Bs(), +h: {Nw.fits(32n, F.len(c)) == True{} : Bool}) -> {Sp.Named.read(L.Uleb(i, F.Sized(c, r))) == L.Got(Sp.Named, Sp.Named{i, c}, r) : Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Dc.Wasm.decode.u32(L.Uleb(i, F.Sized(c, r))), L.Got(U32, i, F.Sized(c, r)), L.u32(i, F.Sized(c, r))) :
    {Dc.Wasm.decode.bind(U32, Sp.Named, _, j => s => Dc.Wasm.decode.map(Bs(), Sp.Named, k => Sp.Named{j, k}, Dc.Wasm.decode.bytes(s))) == L.Got(Sp.Named, Sp.Named{i, c}, r) : Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>}
  Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>, m => Dc.Wasm.decode.map(Bs(), Sp.Named, k => Sp.Named{i, k}, m), Dc.Wasm.decode.bytes(F.Sized(c, r)), L.Got(Bs(), c, r), It.bytes(c, r, h))

# one entry, as it is written
def entry(+i: U32, +h: Nt.Home, +u: Nat, +r: Bs()) -> {L.Uleb(i, Nu.Name.bytes(h, Nu.Digits.of(u), r)) == L.Uleb(i, F.Sized(Lb.Label(h, u), r)) : Bs()}:
  Equal.cong(Bs(), Bs(), x => L.Uleb(i, x), Nu.Name.bytes(h, Nu.Digits.of(u), r), F.Sized(Lb.Label(h, u), r), Lb.name.sized(h, Nu.Digits.of(u), r))

# each name takes a byte or more
def names.count(ss: List<&2, Nu.Slot>, +i: U32) -> {Nat.is_le(Nu.Slots.count(ss), F.len(Nu.Slots.names(ss, i))) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      +m = Nu.Slots.names(rest, U32.inc(i))
      +c = Lb.Label(h, u)
      %Equal.sym(Bs(), L.Uleb(i, Nu.Name.bytes(h, Nu.Digits.of(u), m)), L.Uleb(i, F.Sized(c, m)), entry(i, h, u, m)) : {Nat.is_le(1n+Nu.Slots.count(rest), F.len(_)) == True{} : Bool}
      It.more.le(Nu.Slots.count(rest), L.Uleb(i, F.Sized(c, m)), F.Sized(c, m), It.more.uleb(i, F.Sized(c, m)), Kt.le.trans(Nu.Slots.count(rest), F.len(m), F.len(F.Sized(c, m)), names.count(rest, U32.inc(i)), F.sized.le.r(c, m)))
    case Con{Nu.Slot.empty{}, +rest}:
      names.count(rest, U32.inc(i))

def uleb.le(+i: U32, +s: Bs()) -> {Nat.is_le(F.len(s), F.len(L.Uleb(i, s))) == True{} : Bool}:
  Kt.le.trans(F.len(s), 1n+F.len(s), F.len(L.Uleb(i, s)), Kt.le.succ(F.len(s), F.len(s), Kt.le.refl(F.len(s))), It.more.le(F.len(s), L.Uleb(i, s), s, It.more.uleb(i, s), Kt.le.refl(F.len(s))))

# lim: how many bytes the names have at most
def names.read(ss: List<&2, Nu.Slot>, +i: U32, +f: Nat, +lim: Nat, +e: {Nw.fits(32n, lim) == True{} : Bool}, +g: {Nat.is_le(F.len(Nu.Slots.names(ss, i)), lim) == True{} : Bool}) ->
  {items(f, Nu.Slots.count(ss), Nu.Slots.names(ss, i)) == L.Got(List<&2, Sp.Named>, Nameds(ss, i), Nil{}) : Got.named()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      +m = Nu.Slots.names(rest, U32.inc(i))
      +c = Lb.Label(h, u)
      +q = {entry(i, h, u, m) : {L.Uleb(i, Nu.Name.bytes(h, Nu.Digits.of(u), m)) == L.Uleb(i, F.Sized(c, m)) : Bs()}}
      +g1 = {(%q : {Nat.is_le(F.len(_), lim) == True{} : Bool}; g) : {Nat.is_le(F.len(L.Uleb(i, F.Sized(c, m))), lim) == True{} : Bool}}
      +g2 = {Kt.le.trans(F.len(F.Sized(c, m)), F.len(L.Uleb(i, F.Sized(c, m))), lim, uleb.le(i, F.Sized(c, m)), g1) : {Nat.is_le(F.len(F.Sized(c, m)), lim) == True{} : Bool}}
      %Equal.sym(Bs(), L.Uleb(i, Nu.Name.bytes(h, Nu.Digits.of(u), m)), L.Uleb(i, F.Sized(c, m)), q) : {items(f, 1n+Nu.Slots.count(rest), _) == L.Got(List<&2, Sp.Named>, Con{Sp.Named{i, c}, Nameds(rest, U32.inc(i))}, Nil{}) : Got.named()}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sp.Named>>, Sp.Named.read(L.Uleb(i, F.Sized(c, m))), L.Got(Sp.Named, Sp.Named{i, c}, m), named.read(i, c, m, Nw.fits.le(32n, F.len(c), lim, Kt.le.trans(F.len(c), F.len(F.Sized(c, m)), lim, F.sized.le(c, m), g2), e))) :
        {Dc.Wasm.decode.bind(Sp.Named, List<&2, Sp.Named>, _, x => r => Dc.Wasm.decode.cons(Sp.Named, x, items(f, Nu.Slots.count(rest), r))) == L.Got(List<&2, Sp.Named>, Con{Sp.Named{i, c}, Nameds(rest, U32.inc(i))}, Nil{}) : Got.named()}
      Equal.cong(Got.named(), Got.named(), x => Dc.Wasm.decode.cons(Sp.Named, Sp.Named{i, c}, x), items(f, Nu.Slots.count(rest), m), L.Got(List<&2, Sp.Named>, Nameds(rest, U32.inc(i)), Nil{}),
        names.read(rest, U32.inc(i), f, lim, e, Kt.le.trans(F.len(m), F.len(F.Sized(c, m)), lim, F.sized.le.r(c, m), g2)))
    case Con{Nu.Slot.empty{}, +rest}:
      names.read(rest, U32.inc(i), f, lim, e, g)

# how many names there are, and the names
def Names.content(+ss: List<&2, Nu.Slot>) -> Bs():
  L.Uleb(U32.from_nat(Nu.Slots.count(ss)), Nu.Slots.names(ss, 0))

def names.list(+ss: List<&2, Nu.Slot>, +n: {Nw.fits(32n, Nu.Slots.count(ss)) == True{} : Bool}, +e: {Nw.fits(32n, F.len(Nu.Slots.names(ss, 0))) == True{} : Bool}) ->
  {Dc.Wasm.decode.done(List<&2, Sp.Named>, Dc.Wasm.decode.list(~Sp.Named, ~(f => b => Sp.Named.read(b)), 0n, Names.content(ss))) == Some{Nameds(ss, 0)} : Maybe<&2, List<&2, Sp.Named>>}:
  +c = Nu.Slots.names(ss, 0)
  It.listed(Sp.Named, k => r => items(0n, k, r), Nu.Slots.count(ss), c, Nameds(ss, 0), n, names.count(ss, 0), names.read(ss, 0, 0n, F.len(c), e, Kt.le.refl(F.len(c))))

# Sections
# --------

def sections.read(+cs: List<&2, Sc.Sec>, +h: {Sc.Secs.fit(cs) == True{} : Bool}) -> {Sp.Bytes.sections(Sc.Secs.bytes(cs, Nil{})) == Some{Sc.Secs.values(cs)} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  Sc.secs(cs, F.len(Sc.Secs.bytes(cs, Nil{})), h, Kt.le.refl(F.len(Sc.Secs.bytes(cs, Nil{}))))

def Find(cs: List<&2, Sc.Sec>, +id: Nat) -> Maybe<&2, Bs()>:
  Dc.Wasm.sections.find(Sc.Secs.values(cs), id)

# the content of the section id among the sections cs
def section.read(+cs: List<&2, Sc.Sec>, +id: Nat, +h: {Sc.Secs.fit(cs) == True{} : Bool}) -> {Sp.Bytes.section(Sc.Secs.bytes(cs, Nil{}), id) == Dc.Wasm.sections.find(Sc.Secs.values(cs), id) : Maybe<&2, Bs()>}:
  Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, Bs()>, m => Maybe.bind(&2, List<&2, Dc.Wasm.Section>, Bs(), m, ss => Dc.Wasm.sections.find(ss, id)), Sp.Bytes.sections(Sc.Secs.bytes(cs, Nil{})), Some{Sc.Secs.values(cs)}, sections.read(cs, h))

def one.find(+c: Bs()) -> {Dc.Wasm.sections.find(Sc.Secs.values([Sc.Sec{1, c}]), 1n) == Some{c} : Maybe<&2, Bs()>}:
  {==}

# the names of functions are the part 1 of the section
def part.read(+c: Bs(), +h: {Nw.fits(32n, F.len(c)) == True{} : Bool}) -> {Sp.Bytes.section(Mp.Names(c), 1n) == Some{c} : Maybe<&2, Bs()>}:
  Equal.trans(Maybe<&2, Bs()>, Sp.Bytes.section(Mp.Names(c), 1n), Dc.Wasm.sections.find(Sc.Secs.values([Sc.Sec{1, c}]), 1n), Some{c}, section.read([Sc.Sec{1, c}], 1n, Kt.and.i(Nw.fits(32n, F.len(c)), True{}, h, {==})), one.find(c))

# what the section "name" says, from the names c
def Names.read(m: Maybe<&2, Bs()>) -> Maybe<&2, List<&2, Sp.Named>>:
  Maybe.bind(&2, Bs(), List<&2, Sp.Named>, m, c => Dc.Wasm.decode.done(List<&2, Sp.Named>, Dc.Wasm.decode.list(~Sp.Named, ~(f => b => Sp.Named.read(b)), 0n, c)))

def names.head(+c: Bs()) -> {Sp.Names.section.of(Dc.Wasm.Decoded{M.Name.names(), Mp.Names(c)}) == Names.read(Sp.Bytes.section(Mp.Names(c), 1n)) : Maybe<&2, List<&2, Sp.Named>>}:
  {==}

# FACT: the content of the section "name", read back
def names.section(+ss: List<&2, Nu.Slot>, +n: {Nw.fits(32n, Nu.Slots.count(ss)) == True{} : Bool}, +e: {Nw.fits(32n, F.len(Nu.Slots.names(ss, 0))) == True{} : Bool}, +g: {Nw.fits(32n, F.len(Names.content(ss))) == True{} : Bool}) ->
  {Sp.Names.section(F.Sized(M.Name.names(), Mp.Names(Names.content(ss)))) == Some{Nameds(ss, 0)} : Maybe<&2, List<&2, Sp.Named>>}:
  +c = Names.content(ss)
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Dc.Wasm.decode.bytes(F.Sized(M.Name.names(), Mp.Names(c))), L.Got(Bs(), M.Name.names(), Mp.Names(c)), It.bytes(M.Name.names(), Mp.Names(c), {==})) :
    {Maybe.bind(&2, Dc.Wasm.Decoded<Bs()>, List<&2, Sp.Named>, _, r => Sp.Names.section.of(r)) == Some{Nameds(ss, 0)} : Maybe<&2, List<&2, Sp.Named>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section.of(Dc.Wasm.Decoded{M.Name.names(), Mp.Names(c)}), Names.read(Sp.Bytes.section(Mp.Names(c), 1n)), names.head(c)) : {_ == Some{Nameds(ss, 0)} : Maybe<&2, List<&2, Sp.Named>>}
  %Equal.sym(Maybe<&2, Bs()>, Sp.Bytes.section(Mp.Names(c), 1n), Some{c}, part.read(c, g)) : {Names.read(_) == Some{Nameds(ss, 0)} : Maybe<&2, List<&2, Sp.Named>>}
  names.list(ss, n, e)
