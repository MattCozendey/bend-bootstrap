# Build: the functions of a module, read back
# ===========================================
#
# The reader of ../spec.bend (Module.functions) finds the names and the codes in a module of
# some slots, and gives these slots: each function with the home that it comes from.

import Base
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/num.bend as Nw
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/leb.bend as L
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/sections.bend as Sc
import ../../shared/wasm/module.bend as M
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ./kit.bend as K
import ./walk_codes.bend as Cd
import ./walk_read.bend as Rd
import ./walk_zip.bend as Zp
import ./walk_secs.bend as Se

def Bs() -> Data:
  List<&2, Word(8n)>

def Fs() -> Data:
  Maybe<&2, List<&2, Sp.Function>>

# The reader
# ----------

def header.read(+x: List<&2, Word(8n)>) -> {Sp.Module.functions(M.Header(x)) == Sp.Module.functions.of(x) : Maybe<&2, List<&2, Sp.Function>>}:
  Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Sp.Function>>, y => Sp.Module.functions.of(y), List.drop(&2, Word(8n), x, 0n), x, Kt.drop.zero(Word(8n), x))

# what the names n and the codes c of a module say
def Read(n: Maybe<&2, List<&2, Word(8n)>>, c: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Sp.Function>>:
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Sp.Named>, n, x => Sp.Names.section(x)), +ns =>
    Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Sp.Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, c, x => Sp.Codes.section(x)), cs => Sp.Functions.zip(cs, Sp.Names.full(ns, ns), 0)))

def read.of(+x: List<&2, Word(8n)>) -> {Sp.Module.functions.of(x) == Read(Sp.Bytes.section(x, 0n), Sp.Bytes.section(x, 10n)) : Maybe<&2, List<&2, Sp.Function>>}:
  {==}

def Pair.read(ns: Maybe<&2, List<&2, Sp.Named>>, cs: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, List<&2, Sp.Function>>:
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, ns, +n => Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Sp.Function>, cs, c => Sp.Functions.zip(c, Sp.Names.full(n, n), 0)))

def pair.of(+n: List<&2, Word(8n)>, +c: List<&2, Word(8n)>) -> {Read(Some{n}, Some{c}) == Pair.read(Sp.Names.section(n), Sp.Codes.section(c)) : Maybe<&2, List<&2, Sp.Function>>}:
  {==}

# Modules of slots
# ----------------

def count.le(ss: List<&2, Nu.Slot>) -> {Nat.is_le(Nu.Slots.count(ss), List.length(&2, Nu.Slot, ss)) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      count.le(rest)
    case Con{Nu.Slot.empty{}, +rest}:
      Kt.le.succ(Nu.Slots.count(rest), List.length(&2, Nu.Slot, rest), count.le(rest))

# the module of the functions ss as a list of sections. c: their codes; ns: their names
def Slots.secs(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> List<&2, Sc.Sec>:
  +a = Nat.sub(Lk.Obj.count(rt), 4n)
  Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), a, 1n+a, c, ns)

# the names of the functions ss in the program l, as the linker writes them
def Text(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> List<&2, Word(8n)>:
  By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))

# Three defs, each opened alone. Next to a whole module the kernel would evaluate the module to open one
def text.is(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> {Text(ss, l) == By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l)) : List<&2, Word(8n)>}:
  {==}

def secs.is(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> {Slots.secs(ss, rt, c, ns) == Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), c, ns) : List<&2, Sc.Sec>}:
  {==}

def module.is(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> {Nu.Slots.module(ss, rt, ps, l) ==
  Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))) : List<&2, Word(8n)>}:
  {==}

def slots.bytes(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: Cd.All.sized(ss)) -> {Nu.Slots.module(ss, rt, ps, l) == M.Header(Sc.Secs.bytes(Slots.secs(ss, rt, Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Nil{})) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Nu.Slots.module(ss, rt, ps, l), Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))), module.is(ss, rt, ps, l)) :
    {_ == M.Header(Sc.Secs.bytes(Slots.secs(ss, rt, Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Nil{})) : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Sc.Sec>, Slots.secs(ss, rt, Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), secs.is(ss, rt, Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l))) :
    {Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))) == M.Header(Sc.Secs.bytes(_, Nil{})) : List<&2, Word(8n)>}
  %text.is(ss, l) : {Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(_))) == M.Header(Sc.Secs.bytes(Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Nil{})) : List<&2, Word(8n)>}
  Se.module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(Text(ss, l))), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l),
    Cd.code.app(ss, rt, ps, l, Md.Names.section(Text(ss, l)), h), Cd.code.len(ss, rt, ps, l, h))

# what the law on sizes says of the slots ss
def Small(-ss: List<&2, Nu.Slot>, -l: Lk.Linked) -> Data:
  K.P2({Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, K.P2({Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool},
    K.P2({Nw.fits(32n, Nat.add(11n, F.len(Text(ss, l)))) == True{} : Bool}, {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool})))

def secs.ok(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +l: Lk.Linked, +c: List<&2, Word(8n)>, +hm: {Nu.Slots.size(ss) == F.len(c) : Nat}, s: Small(ss, l)) -> {Sc.Secs.fit(Slots.secs(ss, rt, c, Text(ss, l))) == True{} : Bool}:
  (hn, (hc, (hs, ht))) = s
  +a = Nat.sub(Lk.Obj.count(rt), 4n)
  %Equal.sym(List<&2, Sc.Sec>, Slots.secs(ss, rt, c, Text(ss, l)), Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), c, Text(ss, l)), secs.is(ss, rt, c, Text(ss, l))) : {Sc.Secs.fit(_) == True{} : Bool}
  Se.secs.fit(U32.to_nat(Nu.Slots.top(ss, 0)), ss, a, 1n+a, c, Text(ss, l), Q.lt.nat(Nu.Slots.top(ss, 0), 32768, ht), hn, (%hm : {Nw.fits(32n, Nat.add(5n, _)) == True{} : Bool}; hc), hs)

def mid.names(+s1: List<&2, Word(8n)>, +s3: List<&2, Word(8n)>, +n: Nat, +a: Nat, +r: Nat, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> {Rd.Find(Con{Sc.Sec{1, s1}, Con{Sc.Sec{3, s3}, List.append(&2, Sc.Sec, Se.Mid(n, a, r), [Sc.Sec{10, c}, Sc.Sec{0, ns}])}}, 0n) == Some{ns} : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def mid.codes(+s1: List<&2, Word(8n)>, +s3: List<&2, Word(8n)>, +n: Nat, +a: Nat, +r: Nat, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> {Rd.Find(Con{Sc.Sec{1, s1}, Con{Sc.Sec{3, s3}, List.append(&2, Sc.Sec, Se.Mid(n, a, r), [Sc.Sec{10, c}, Sc.Sec{0, ns}])}}, 10n) == Some{c} : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

# the section of the names, and that of the codes
def secs.names(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> {Rd.Find(Slots.secs(ss, rt, c, ns), 0n) == Some{F.Sized(M.Name.names(), Mp.Names(ns))} : Maybe<&2, List<&2, Word(8n)>>}:
  +n = List.length(&2, Nu.Slot, ss)
  +a = Nat.sub(Lk.Obj.count(rt), 4n)
  mid.names(Md.Types.content(U32.to_nat(Nu.Slots.top(ss, 0))), Sc.List.of(n, Nu.Slots.types(ss)), n, a, 1n+a, Sc.List.of(n, c), F.Sized(M.Name.names(), Mp.Names(ns)))

def secs.codes(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: List<&2, Word(8n)>, +ns: List<&2, Word(8n)>) -> {Rd.Find(Slots.secs(ss, rt, c, ns), 10n) == Some{Sc.List.of(List.length(&2, Nu.Slot, ss), c)} : Maybe<&2, List<&2, Word(8n)>>}:
  +n = List.length(&2, Nu.Slot, ss)
  +a = Nat.sub(Lk.Obj.count(rt), 4n)
  mid.codes(Md.Types.content(U32.to_nat(Nu.Slots.top(ss, 0))), Sc.List.of(n, Nu.Slots.types(ss)), n, a, 1n+a, Sc.List.of(n, c), F.Sized(M.Name.names(), Mp.Names(ns)))

# the names, read back
def text.read(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, +n: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, +g: {Nw.fits(32n, F.len(Text(ss, l))) == True{} : Bool}) ->
  {Sp.Names.section(F.Sized(M.Name.names(), Mp.Names(Text(ss, l)))) == Some{Rd.Named.of(ss, l)} : Maybe<&2, List<&2, Sp.Named>>}:
  +ns = Rd.Named.of(ss, l)
  +g2 = {(%Rd.named.content(ss, l) : {Nw.fits(32n, F.len(_)) == True{} : Bool}; g) : {Nw.fits(32n, F.len(Rd.Names.content(ns))) == True{} : Bool}}
  %Equal.sym(List<&2, Word(8n)>, Text(ss, l), Rd.Names.content(ns), Rd.named.content(ss, l)) : {Sp.Names.section(F.Sized(M.Name.names(), Mp.Names(_))) == Some{ns} : Maybe<&2, List<&2, Sp.Named>>}
  Rd.names.section(ns, Nw.fits.le(32n, Rd.Len(ns), List.length(&2, Nu.Slot, ss), (%Rd.named.count(ss, l) : {Nat.is_le(_, List.length(&2, Nu.Slot, ss)) == True{} : Bool}; count.le(ss)), n),
    Nw.fits.le(32n, F.len(Rd.Nameds.bytes(ns)), F.len(Rd.Names.content(ns)), Rd.uleb.le(U32.from_nat(Rd.Len(ns)), Rd.Nameds.bytes(ns)), g2), g2)

# Rd.section.read, in the words of Rd.Find. The sections are a variable, so that nothing opens them
def section.find(+cs: List<&2, Sc.Sec>, +n: Nat, ok: {Sc.Secs.fit(cs) == True{} : Bool}) -> {Sp.Bytes.section(Sc.Secs.bytes(cs, Nil{}), n) == Rd.Find(cs, n) : Maybe<&2, List<&2, Word(8n)>>}:
  Rd.section.read(cs, n, ok)

# FACT: the module of the slots ss, read back, is the functions of ss, when its names lead to
# their homes (walk_short.bend)
def slots.read(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: Cd.All.sized(ss), +s: Small(ss, l), r: Zp.Right(ss, Sp.Names.full(Rd.Named.of(ss, l), Rd.Named.of(ss, l)), 0)) ->
  {Sp.Module.functions(Nu.Slots.module(ss, rt, ps, l)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+hn, (+hc, (+hs, +ht))) = s
  +n = List.length(&2, Nu.Slot, ss)
  +c = Nu.Slots.code(ss, rt, ps, l, Nil{})
  +hm = Cd.code.len(ss, rt, ps, l, h)
  +tx = Text(ss, l)
  +ns = Rd.Named.of(ss, l)
  +cs = Slots.secs(ss, rt, c, tx)
  +x = Sc.Secs.bytes(cs, Nil{})
  +ok = {secs.ok(ss, rt, l, c, hm, s) : {Sc.Secs.fit(cs) == True{} : Bool}}
  +c0 = F.Sized(M.Name.names(), Mp.Names(tx))
  +c1 = Sc.List.of(n, c)
  +n32 = {Nw.fits.more(27n, 5n, n, hn) : {Nw.fits(32n, n) == True{} : Bool}}
  +fc = {Nw.fits.part(5n, 32n, F.len(c), (%hm : {Nw.fits(32n, Nat.add(5n, _)) == True{} : Bool}; hc)) : {Nw.fits(32n, F.len(c)) == True{} : Bool}}
  +fn = {Nw.fits.part(11n, 32n, F.len(tx), hs) : {Nw.fits(32n, F.len(tx)) == True{} : Bool}}
  %Equal.sym(List<&2, Word(8n)>, Nu.Slots.module(ss, rt, ps, l), M.Header(x), slots.bytes(ss, rt, ps, l, h)) : {Sp.Module.functions(_) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Sp.Module.functions(M.Header(x)), Sp.Module.functions.of(x), header.read(x)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Sp.Module.functions.of(x), Read(Sp.Bytes.section(x, 0n), Sp.Bytes.section(x, 10n)), read.of(x)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 0n), Some{c0}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 0n), Rd.Find(cs, 0n), Some{c0}, section.find(cs, 0n, ok), secs.names(ss, rt, c, tx))) : {Read(_, Sp.Bytes.section(x, 10n)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 10n), Some{c1}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 10n), Rd.Find(cs, 10n), Some{c1}, section.find(cs, 10n, ok), secs.codes(ss, rt, c, tx))) : {Read(Some{c0}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Read(Some{c0}, Some{c1}), Pair.read(Sp.Names.section(c0), Sp.Codes.section(c1)), pair.of(c0, c1)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section(c0), Some{ns}, text.read(ss, l, n32, fn)) : {Pair.read(_, Sp.Codes.section(c1)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Sp.Codes.section(c1), Some{Cd.Codes(ss, rt, ps, l)}, Cd.codes.section(ss, rt, ps, l, h, n32, fc)) : {Pair.read(Some{ns}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  Zp.zip.ok(ss, Sp.Names.full(ns, ns), rt, ps, l, 0n, n32, r)
