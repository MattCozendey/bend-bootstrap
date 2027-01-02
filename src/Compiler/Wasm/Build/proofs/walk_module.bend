# Build: the functions of a module, read back
# ===========================================
#
# The reader of ../spec.bend (Module.functions) finds the names and the codes in a module of
# some slots, and gives these slots: each function with the home that it comes from.

import Base
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../spec.bend as Sp
import ./walk_codes.bend as Cd
import ./walk_read.bend as Rd
import ./walk_zip.bend as Zp
import ./walk_secs.bend as Se
import ../../../../Shared/shared.bend as Sd
import ../../shared/proofs/items.bend as Ite
import ../../../../Wasm/shared/decode.bend as Dec
import ../../shared/proofs/leb.bend as Leb
import ../../../../Shared/proofs/split.bend as Spl
import ../../../Runtime/impl.bend as Imp
import ../../shared/proofs/code.bend as Cod
import ../../shared/proofs/parts.bend as Par
import ../../../Native/impl.bend as Imp2
import ../../Link/proofs/sizes.bend as Siz
import ../../../Spirv/Link/proofs/terms.bend as Te
import ../../Link/proofs/terms.bend as Te2

# The reader
# ----------

# what the names n and the codes c of a module say
def Read(n: Maybe<&2, List<&2, Word(8n)>>, c: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Sp.Function>>:
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, Sp.Named>, n, x => Sp.Names.section(x)), +ns =>
    Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Sp.Function>, Maybe.bind(&2, List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, c, x => Sp.Codes.section(x)), cs => Sp.Functions.zip(cs, Sp.Names.full(ns, ns), 0)))

def Pair.read(ns: Maybe<&2, List<&2, Sp.Named>>, cs: Maybe<&2, List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, List<&2, Sp.Function>>:
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, ns, +n => Maybe.bind(&2, List<&2, List<&2, Word(8n)>>, List<&2, Sp.Function>, cs, c => Sp.Functions.zip(c, Sp.Names.full(n, n), 0)))

# Modules of slots
# ----------------

def count.le(ss: List<&2, Nu.Slot>) -> Kt.Yes(Nat.is_le(Nu.Slots.count(ss), List.length(&2, Nu.Slot, ss))):
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{_, _, _}, +rest}:
      count.le(rest)
    case Con{Nu.Slot.empty{}, +rest}:
      Kt.le.succ(Nu.Slots.count(rest), List.length(&2, Nu.Slot, rest), count.le(rest))

# the names of the functions ss in the program l, as the linker writes them
def Text(+ss: List<&2, Nu.Slot>, +l: Lk.Linked) -> List<&2, Word(8n)>:
  Te2.nat.count(ss, l)

# what the law on sizes says of the slots ss
def Small(-ss: List<&2, Nu.Slot>, -l: Lk.Linked) -> Data:
  Kt.P2(Kt.Yes(Nw.fits(27n, List.length(&2, Nu.Slot, ss))), Kt.P2(Kt.Yes(Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss)))), Kt.P2(Kt.Yes(Nw.fits(32n, Nat.add(11n, Sd.Name.len(Text(ss, l))))), Kt.Yes(U32.is_lt(Nu.Slots.top(ss, 0), 32768)))))

# Rd.section.read, in the words of Rd.Find. The sections are a variable, so that nothing opens them
def section.find(+cs: List<&2, Sc.Sec>, +n: Nat, ok: Kt.Yes(Sc.Secs.fit(cs))) -> {Sp.Bytes.section(Sc.Secs.bytes(cs, Nil{}), n) == Rd.Find(cs, n) : Maybe<&2, List<&2, Word(8n)>>}:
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
  +cs = Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), c, tx)
  +x = Sc.Secs.bytes(cs, Nil{})
  +ok = {{\{Tuple: hn2 => \{Tuple: hc2 => \{Tuple: hs2 => ht2 => (+a = Nat.sub(Lk.Obj.count(rt), 4n); Se.secs.fit(U32.to_nat(Nu.Slots.top(ss, 0)), ss, a, 1n+a, c, Text(ss, l), Q.lt.nat(Nu.Slots.top(ss, 0), 32768, ht2), hn2, (%hm : Kt.Yes(Nw.fits(32n, Nat.add(5n, _))); hc2), hs2)); \{}}; \{}}; \{}} : @s2: Small(ss, l) -> Kt.Yes(Sc.Secs.fit(Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), c, Text(ss, l))))}(s) : Kt.Yes(Sc.Secs.fit(cs))}
  +c0 = F.Sized(M.Name.names(), Mp.Names(tx))
  +c1 = Sc.List.of(n, c)
  +n32 = {Nw.fits.more(27n, 5n, n, hn) : Kt.Yes(Nw.fits(32n, n))}
  +fc = {Nw.fits.part(5n, 32n, Sd.Name.len(c), (%hm : Kt.Yes(Nw.fits(32n, Nat.add(5n, _))); hc)) : Kt.Yes(Nw.fits(32n, Sd.Name.len(c)))}
  +fn = {Nw.fits.part(11n, 32n, Sd.Name.len(tx), hs) : Kt.Yes(Nw.fits(32n, Sd.Name.len(tx)))}
  %Equal.sym(List<&2, Word(8n)>, Nu.Slots.module(ss, rt, ps, l), M.Header(x), (%Equal.sym(List<&2, Word(8n)>, Nu.Slots.module(ss, rt, ps, l), Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))), Kt.heads.eq(Word(8n), Nu.Slots.module(ss, rt, ps, l), Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l))))), {==})) : {_ == M.Header(Sc.Secs.bytes(Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Nil{})) : List<&2, Word(8n)>}; %{{==} : {Text(ss, l) == By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.named(ss, l)) : List<&2, Word(8n)>}} : {Md.Module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(_))) == M.Header(Sc.Secs.bytes(Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l)), Nil{})) : List<&2, Word(8n)>}; Se.module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), Nat.sub(Lk.Obj.count(rt), 4n), 1n+Nat.sub(Lk.Obj.count(rt), 4n), Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(Text(ss, l))), Nu.Slots.code(ss, rt, ps, l, Nil{}), Text(ss, l), Cd.code.app(ss, rt, ps, l, Md.Names.section(Text(ss, l)), h), Cd.code.len(ss, rt, ps, l, h)))) : {Sp.Module.functions(_) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Sp.Module.functions(M.Header(x)), Sp.Module.functions.of(x), Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Sp.Function>>, y => Sp.Module.functions.of(y), List.drop(&2, Word(8n), x, 0n), x, Kt.drop.zero(Word(8n), x))) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Sp.Module.functions.of(x), Read(Sp.Bytes.section(x, 0n), Sp.Bytes.section(x, 10n)), {==}) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 0n), Some{c0}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 0n), Rd.Find(cs, 0n), Some{c0}, section.find(cs, 0n, ok), (+n2 = List.length(&2, Nu.Slot, ss); +a2 = Nat.sub(Lk.Obj.count(rt), 4n); {==}))) : {Read(_, Sp.Bytes.section(x, 10n)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 10n), Some{c1}, Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sp.Bytes.section(x, 10n), Rd.Find(cs, 10n), Some{c1}, section.find(cs, 10n, ok), (+n3 = List.length(&2, Nu.Slot, ss); +a3 = Nat.sub(Lk.Obj.count(rt), 4n); {==}))) : {Read(Some{c0}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Function>>, Read(Some{c0}, Some{c1}), Pair.read(Sp.Names.section(c0), Sp.Codes.section(c1)), {==}) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section(c0), Some{ns}, (+ns2 = Rd.Named.of(ss, l); +g2 = {(%Rd.named.content(ss, l) : Kt.Yes(Nw.fits(32n, Sd.Name.len(_))); fn) : Kt.Yes(Nw.fits(32n, Sd.Name.len(Rd.Names.content(ns2))))}; %Equal.sym(List<&2, Word(8n)>, Text(ss, l), Rd.Names.content(ns2), Rd.named.content(ss, l)) : {Sp.Names.section(F.Sized(M.Name.names(), Mp.Names(_))) == Some{ns2} : Maybe<&2, List<&2, Sp.Named>>}; Rd.names.section(ns2, Nw.fits.le(32n, Rd.Len(ns2), List.length(&2, Nu.Slot, ss), (%Rd.named.count(ss, l) : Kt.Yes(Nat.is_le(_, List.length(&2, Nu.Slot, ss))); count.le(ss)), n32), Nw.fits.le(32n, Sd.Name.len(Rd.Nameds.bytes(ns2)), Sd.Name.len(Rd.Names.content(ns2)), Rd.uleb.le(U32.from_nat(Rd.Len(ns2)), Rd.Nameds.bytes(ns2)), g2), g2))) : {Pair.read(_, Sp.Codes.section(c1)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Sp.Codes.section(c1), Some{Cd.Codes(ss, rt, ps, l)}, Cd.codes.section(ss, rt, ps, l, h, n32, fc)) : {Pair.read(Some{ns}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}
  Zp.zip.ok(ss, Sp.Names.full(ns, ns), rt, ps, l, 0n, n32, r)
