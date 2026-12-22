# Build: the functions of a module, read back
# ===========================================
#
# The reader of ../spec.bend (Module.functions) finds the names and the codes in a module of
# some slots, and gives these slots: each function with the home that it comes from.

import Base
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

def header.read(+x: Bs()) -> {Sp.Module.functions(M.Header(x)) == Sp.Module.functions.of(x) : Fs()}:
  Equal.cong(Bs(), Fs(), y => Sp.Module.functions.of(y), List.drop(&2, Word(8n), x, 0n), x, Kt.drop.zero(Word(8n), x))

# what the names n and the codes c of a module say
def Read(n: Maybe<&2, Bs()>, c: Maybe<&2, Bs()>) -> Fs():
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, Maybe.bind(&2, Bs(), List<&2, Sp.Named>, n, x => Sp.Names.section(x)), ns =>
    Maybe.bind(&2, List<&2, Bs()>, List<&2, Sp.Function>, Maybe.bind(&2, Bs(), List<&2, Bs()>, c, x => Sp.Codes.section(x)), cs => Sp.Functions.zip(cs, ns, 0)))

def read.of(+x: Bs()) -> {Sp.Module.functions.of(x) == Read(Sp.Bytes.section(x, 0n), Sp.Bytes.section(x, 10n)) : Fs()}:
  {==}

def Pair.read(ns: Maybe<&2, List<&2, Sp.Named>>, cs: Maybe<&2, List<&2, Bs()>>) -> Fs():
  Maybe.bind(&2, List<&2, Sp.Named>, List<&2, Sp.Function>, ns, n => Maybe.bind(&2, List<&2, Bs()>, List<&2, Sp.Function>, cs, c => Sp.Functions.zip(c, n, 0)))

def pair.of(+n: Bs(), +c: Bs()) -> {Read(Some{n}, Some{c}) == Pair.read(Sp.Names.section(n), Sp.Codes.section(c)) : Fs()}:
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

# the module of the functions ss as a list of sections. c: their codes
def Slots.secs(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: Bs()) -> List<&2, Sc.Sec>:
  +a = Nat.sub(Lk.Obj.count(rt), 2n)
  Se.Secs(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), a, 1n+a, c, Rd.Names.content(ss))

def slots.bytes(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: Cd.All.sized(ss)) -> {Nu.Slots.module(ss, rt, ps, l) == M.Header(Sc.Secs.bytes(Slots.secs(ss, rt, Nu.Slots.code(ss, rt, ps, l, Nil{})), Nil{})) : Bs()}:
  +a = Nat.sub(Lk.Obj.count(rt), 2n)
  +ns = Rd.Names.content(ss)
  Se.module.bytes(U32.to_nat(Nu.Slots.top(ss, 0)), List.length(&2, Nu.Slot, ss), Nu.Slots.types(ss), a, 1n+a, Nu.Slots.size(ss), Nu.Slots.code(ss, rt, ps, l, Md.Names.section(ns)), Nu.Slots.code(ss, rt, ps, l, Nil{}), ns,
    Cd.code.app(ss, rt, ps, l, Md.Names.section(ns), h), Cd.code.len(ss, rt, ps, l, h))

# what the law on sizes says of the slots ss
def Small(-ss: List<&2, Nu.Slot>) -> Data:
  K.P2({Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, K.P2({Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool},
    K.P2({Nw.fits(32n, Nat.add(11n, F.len(Rd.Names.content(ss)))) == True{} : Bool}, {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool})))

def secs.ok(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: Bs(), +hm: {Nu.Slots.size(ss) == F.len(c) : Nat}, s: Small(ss)) -> {Sc.Secs.fit(Slots.secs(ss, rt, c)) == True{} : Bool}:
  (hn, (hc, (hs, ht))) = s
  +a = Nat.sub(Lk.Obj.count(rt), 2n)
  Se.secs.fit(U32.to_nat(Nu.Slots.top(ss, 0)), ss, a, 1n+a, c, Rd.Names.content(ss), Q.lt.nat(Nu.Slots.top(ss, 0), 32768, ht), hn, (%hm : {Nw.fits(32n, Nat.add(5n, _)) == True{} : Bool}; hc), hs)

def mid.names(+s1: Bs(), +s3: Bs(), +n: Nat, +a: Nat, +r: Nat, +c: Bs(), +ns: Bs()) -> {Rd.Find(Con{Sc.Sec{1, s1}, Con{Sc.Sec{3, s3}, List.append(&2, Sc.Sec, Se.Mid(n, a, r), [Sc.Sec{10, c}, Sc.Sec{0, ns}])}}, 0n) == Some{ns} : Maybe<&2, Bs()>}:
  {==}

def mid.codes(+s1: Bs(), +s3: Bs(), +n: Nat, +a: Nat, +r: Nat, +c: Bs(), +ns: Bs()) -> {Rd.Find(Con{Sc.Sec{1, s1}, Con{Sc.Sec{3, s3}, List.append(&2, Sc.Sec, Se.Mid(n, a, r), [Sc.Sec{10, c}, Sc.Sec{0, ns}])}}, 10n) == Some{c} : Maybe<&2, Bs()>}:
  {==}

# the section of the names, and that of the codes
def secs.names(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: Bs()) -> {Rd.Find(Slots.secs(ss, rt, c), 0n) == Some{F.Sized(M.Name.names(), Mp.Names(Rd.Names.content(ss)))} : Maybe<&2, Bs()>}:
  +n = List.length(&2, Nu.Slot, ss)
  +a = Nat.sub(Lk.Obj.count(rt), 2n)
  mid.names(Md.Types.content(U32.to_nat(Nu.Slots.top(ss, 0))), Sc.List.of(n, Nu.Slots.types(ss)), n, a, 1n+a, Sc.List.of(n, c), F.Sized(M.Name.names(), Mp.Names(Rd.Names.content(ss))))

def secs.codes(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +c: Bs()) -> {Rd.Find(Slots.secs(ss, rt, c), 10n) == Some{Sc.List.of(List.length(&2, Nu.Slot, ss), c)} : Maybe<&2, Bs()>}:
  +n = List.length(&2, Nu.Slot, ss)
  +a = Nat.sub(Lk.Obj.count(rt), 2n)
  mid.codes(Md.Types.content(U32.to_nat(Nu.Slots.top(ss, 0))), Sc.List.of(n, Nu.Slots.types(ss)), n, a, 1n+a, Sc.List.of(n, c), F.Sized(M.Name.names(), Mp.Names(Rd.Names.content(ss))))

# FACT: the module of the slots ss, read back, is the functions of ss
def slots.read(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: Cd.All.sized(ss), +s: Small(ss)) -> {Sp.Module.functions(Nu.Slots.module(ss, rt, ps, l)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Maybe<&2, List<&2, Sp.Function>>}:
  (+hn, (+hc, (+hs, +ht))) = s
  +n = List.length(&2, Nu.Slot, ss)
  +c = Nu.Slots.code(ss, rt, ps, l, Nil{})
  +hm = Cd.code.len(ss, rt, ps, l, h)
  +ns = Rd.Names.content(ss)
  +cs = Slots.secs(ss, rt, c)
  +x = Sc.Secs.bytes(cs, Nil{})
  +ok = {secs.ok(ss, rt, c, hm, s) : {Sc.Secs.fit(cs) == True{} : Bool}}
  +c0 = F.Sized(M.Name.names(), Mp.Names(ns))
  +c1 = Sc.List.of(n, c)
  +n32 = {Nw.fits.more(27n, 5n, n, hn) : {Nw.fits(32n, n) == True{} : Bool}}
  +fc = {Nw.fits.part(5n, 32n, F.len(c), (%hm : {Nw.fits(32n, Nat.add(5n, _)) == True{} : Bool}; hc)) : {Nw.fits(32n, F.len(c)) == True{} : Bool}}
  +fn = {Nw.fits.part(11n, 32n, F.len(ns), hs) : {Nw.fits(32n, F.len(ns)) == True{} : Bool}}
  +fm = {Nw.fits.le(32n, F.len(Nu.Slots.names(ss, 0)), F.len(ns), Rd.uleb.le(U32.from_nat(Nu.Slots.count(ss)), Nu.Slots.names(ss, 0)), fn) : {Nw.fits(32n, F.len(Nu.Slots.names(ss, 0))) == True{} : Bool}}
  %Equal.sym(Bs(), Nu.Slots.module(ss, rt, ps, l), M.Header(x), slots.bytes(ss, rt, ps, l, h)) : {Sp.Module.functions(_) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Fs(), Sp.Module.functions(M.Header(x)), Sp.Module.functions.of(x), header.read(x)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Fs(), Sp.Module.functions.of(x), Read(Sp.Bytes.section(x, 0n), Sp.Bytes.section(x, 10n)), read.of(x)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, Bs()>, Sp.Bytes.section(x, 0n), Some{c0}, Equal.trans(Maybe<&2, Bs()>, Sp.Bytes.section(x, 0n), Rd.Find(cs, 0n), Some{c0}, Rd.section.read(cs, 0n, ok), secs.names(ss, rt, c))) : {Read(_, Sp.Bytes.section(x, 10n)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, Bs()>, Sp.Bytes.section(x, 10n), Some{c1}, Equal.trans(Maybe<&2, Bs()>, Sp.Bytes.section(x, 10n), Rd.Find(cs, 10n), Some{c1}, Rd.section.read(cs, 10n, ok), secs.codes(ss, rt, c))) : {Read(Some{c0}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Fs(), Read(Some{c0}, Some{c1}), Pair.read(Sp.Names.section(c0), Sp.Codes.section(c1)), pair.of(c0, c1)) : {_ == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, List<&2, Sp.Named>>, Sp.Names.section(c0), Some{Rd.Nameds(ss, 0)}, Rd.names.section(ss, Nw.fits.le(32n, Nu.Slots.count(ss), n, count.le(ss), n32), fm, fn)) : {Pair.read(_, Sp.Codes.section(c1)) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  %Equal.sym(Maybe<&2, List<&2, Bs()>>, Sp.Codes.section(c1), Some{Cd.Codes(ss, rt, ps, l)}, Cd.codes.section(ss, rt, ps, l, h, n32, fc)) : {Pair.read(Some{Rd.Nameds(ss, 0)}, _) == Some{Sp.Slots.functions(ss, rt, ps, l)} : Fs()}
  Zp.zip.ok(ss, rt, ps, l, 0n, n32)
