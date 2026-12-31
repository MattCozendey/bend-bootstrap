# roles: how long the message of a helper is
# ==========================================
#
# FACT kept: the bytes of the message and those of its blocks are at most Big. A message has at most Done.most blocks, and each one is in the memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Wasm/Link/proofs/turn_get.bend as Tg
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_near.bend as Ne
import ./work_lists.bend as Li
import ./work_report.bend as Rp

# Bytes and words
# ---------------

# the bytes of p pages
def Bytes.of(+p: Nat) -> Nat:
  Nat.mul(Nat.mul(p, Nt.Page.words()), 8n)

# HOW MANY BYTES THE OTHERS GET BY ONE MESSAGE of a helper with p pages
def Big(+p: Nat) -> Nat:
  Nat.mul(1n+Wo.Done.most(), Bytes.of(p))

def words.eight(n: Nat) -> Gc.Le(n, Nat.mul(Nt.Byte.words(n), 8n)):
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n+p: words.eight(p)

def bytes.up(+n: Nat, +w: Nat, +p: Nat, +most: Nat, +h: Gc.Le(n, Nat.mul(w, 8n)), +g: Gc.Le(w, Nat.mul(p, Nt.Page.words())), +l: Gc.Le(p, most)) -> Gc.Le(n, Bytes.of(most)):
  K.le.trans(n, Nat.mul(w, 8n), Bytes.of(most), h, Ne.mul.up(w, Nat.mul(most, Nt.Page.words()), 8n, K.le.trans(w, Nat.mul(p, Nt.Page.words()), Nat.mul(most, Nt.Page.words()), g, Ne.mul.up(p, most, Nt.Page.words(), l))))

# What a read says
# ----------------

def Mem() -> Data:
  List<&2, Nt.Wd>

def Res() -> Data:
  Maybe<&2, T.Bytes()>

def con.one(+w: Maybe<&2, Nt.Wd>, +m: Res(), +bs: T.Bytes(), +n: Nat, j: Tg.Joined(w, m, bs), more: @+cs: T.Bytes() -> {m == Some{cs} : Res()} -> {Ro.size(cs) == n : Nat}) -> {Ro.size(bs) == 1n+n : Nat}:
  (+b, (+cs, (_, (+em, +e)))) = j
  %e : {Ro.size(_) == 1n+n : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, Ro.size(cs), n, more(cs)(em))

def bytes.long(n: Nat, +x: Nat, +a: Nat, +m: Mem(), +pages: Nat, +bs: T.Bytes(), +e: {Nt.Mem.bytes(n, x, a, m, pages) == Some{bs} : Res()}) -> {Ro.size(bs) == n : Nat}:
  match n e:
    case 0n +e1:
      %K.some.inj(T.Bytes(), Nil{}, bs, e1) : {Ro.size(_) == 0n : Nat}
      {==}
    case 1n+(+p) +e1: con.one(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(p, 1n+x, a, m, pages), bs, p, Tg.joined(Nt.Mem.byte(m, pages, Nt.Place.of(x, a)), Nt.Mem.bytes(p, 1n+x, a, m, pages), bs, e1), +cs => +q => bytes.long(p, 1n+x, a, m, pages, cs, q))

def read.if(ok: Bool, +m: Res(), +bs: T.Bytes(), +e: {Nt.State.read.if(ok, m) == Some{bs} : Res()}) -> Gc.And({ok == True{} : Bool}, {m == Some{bs} : Res()}):
  match ok e:
    case True{} +e1: ({==}, e1)
    case False{} +e1: K.none.some(T.Bytes(), Gc.And({False{} == True{} : Bool}, {m == Some{bs} : Res()}), bs, e1)

def slot.long(+a: Nat, +n: Nat, +m: Mem(), +pages: Nat, +bs: T.Bytes(), +most: Nat, +l: Gc.Le(pages, most), h: Gc.And({Nt.Mem.has_bytes(a, n, pages) == True{} : Bool}, {Nt.Mem.bytes(n, 0n, a, m, pages) == Some{bs} : Res()})) -> Gc.Le(Ro.size(bs), Bytes.of(most)):
  (+f, +e) = h
  +le = {K.and.r(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(n), a), Nat.mul(pages, Nt.Page.words())), f) : Gc.Le(Nat.add(Nt.Byte.words(n), a), Nat.mul(pages, Nt.Page.words()))}
  %Equal.sym(Nat, Ro.size(bs), n, bytes.long(n, 0n, a, m, pages, bs, e)) : Gc.Le(_, Bytes.of(most))
  bytes.up(n, Nt.Byte.words(n), pages, most, words.eight(n), K.le.trans(Nt.Byte.words(n), Nat.add(Nt.Byte.words(n), a), Nat.mul(pages, Nt.Page.words()), K.le.add(Nt.Byte.words(n), a), le), l)

def word.long(w: Nt.Wd, +m: Mem(), +pages: Nat, +bs: T.Bytes(), +most: Nat, +l: Gc.Le(pages, most), +e: {Nt.Mem.read(m, pages, w) == Some{bs} : Res()}) -> Gc.Le(Ro.size(bs), Bytes.of(most)):
  match w e:
    case Nt.Wd.slot{+a, +n} +e1: slot.long(a, n, m, pages, bs, most, l, read.if(Nt.Mem.has_bytes(a, n, pages), Nt.Mem.bytes(n, 0n, a, m, pages), bs, e1))
    case Nt.Wd.ptr{_, _, _, _} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.ctor{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.odd{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.lab{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.rfl{} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.opq{} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.nil{} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.nat{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.word{_, _} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.u32{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.fun{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.exp{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.none{} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.hdr{_, _} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.fwd{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.adr{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.num{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.arr{_, _, _, _} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.flat{_, _} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)
    case Nt.Wd.raw{_} +e1: K.none.some(T.Bytes(), Gc.Le(Ro.size(bs), Bytes.of(most)), bs, e1)

def Pages(z: Nt.State) -> Nat:
  match z:
    case Nt.State{_, _, pages, _, _}: pages

# FACT: the bytes that the host reads
def read.long(z: Nt.State, +bs: T.Bytes(), +most: Nat, +l: Gc.Le(Pages(z), most), +e: {Nt.State.read(z) == Some{bs} : Res()}) -> Gc.Le(Ro.size(bs), Bytes.of(most)):
  match z l e:
    case Nt.State{+m, _, +pages, _, _} +l1 +e1: word.long(Nt.Mem.get(m, 0n), m, pages, bs, most, l1, e1)

# FACT: and those of a block
def cell.long(z: Nt.State, +p: Nt.Program, +a: Nat, +n: Nat, +bs: T.Bytes(), +most: Nat, +l: Gc.Le(Pages(z), most), +e: {Sa.Cell.read(Sa.Cell.at(z, p))(a)(n) == Some{bs} : Res()}) -> Gc.Le(n, Bytes.of(most)):
  match z l e:
    case Nt.State{+m, _, +pages, _, _} +l1 +e1:
      +k = {Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())) : Bool}
      K.le.trans(n, Nat.add(a, n), Bytes.of(most), L.le.up(a, n), bytes.up(Nat.add(a, n), Nt.Byte.words(Nat.add(a, n)), pages, most, words.eight(Nat.add(a, n)),
        K.p2.fst({k == True{} : Bool}, {Nt.Mem.bytes(n, a, 0n, m, pages) == Some{bs} : Res()}, read.if(k, Nt.Mem.bytes(n, a, 0n, m, pages), bs, e1)), l1))

# The blocks
# ----------

def Read(+es: List<&2, Ro.Entry>, +ns: B.Names, +x: Sa.Cell, +s: Maybe<&2, Ro.Sent>) -> Maybe<&2, Ro.Sent>:
  Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, ns, x, s)

def read.none(-G: Type, es: List<&2, Ro.Entry>, +ns: B.Names, +x: Sa.Cell, +s: Ro.Sent, +e: {Read(es, ns, x, None{}) == Some{s} : Maybe<&2, Ro.Sent>}) -> G:
  match es e:
    case Nil{} +e1: K.none.some(Ro.Sent, G, s, e1)
    case Con{Ro.Entry.block{Ro.Spot{_, _}, _, _}, _} +e1: K.none.some(Ro.Sent, G, s, e1)
    case Con{Ro.Entry.retire{_}, _} +e1: K.none.some(Ro.Sent, G, s, e1)

def exact.if(b: Bool, +cs: T.Bytes(), +bs: T.Bytes(), e: {Bool.pick(Res(), b, Some{cs}, None{}) == Some{bs} : Res()}) -> {Some{cs} == Some{bs} : Res()}:
  match b e:
    case True{} e1: e1
    case False{} e1: K.none.some(T.Bytes(), {Some{cs} == Some{bs} : Res()}, bs, e1)

# bytes of the exact length are bytes
def exact.read(m: Res(), +n: Nat, +bs: T.Bytes(), +e: {Ro.Bytes.exact(m, n) == Some{bs} : Res()}) -> {m == Some{bs} : Res()}:
  match m e:
    case Some{+cs} +e1: exact.if(Nat.is_eq(Ro.size(cs), n), cs, bs, e1)
    case None{} e1: e1

def There(+m: Res()) -> Data:
  Hp.Ex(T.Bytes(), bs => {m == Some{bs} : Res()})

def add.some(vs: Maybe<&2, List<&2, Fl.Val>>, m: Res(), +ns: B.Names, +b: Ro.Blocks(), +k: U32, +c: Ro.Blocks(),
  +e: {Maybe.map(&2, B.Item, Ro.Blocks(), x => Ro.Table.put(~B.Item, b, k, x), Maybe.bind(&2, List<&2, Fl.Val>, B.Item, vs, v => Maybe.bind(&2, T.Bytes(), B.Item, m, body => B.Body.is(ns, v, body)))) == Some{c} : Maybe<&2, Ro.Blocks()>}) -> There(m):
  match vs m e:
    case _ Some{+bs} _: (bs, {==})
    case Some{_} None{} +e1: K.none.some(Ro.Blocks(), There(None{}), c, e1)
    case None{} None{} +e1: K.none.some(Ro.Blocks(), There(None{}), c, e1)

def Fits(+es: List<&2, Ro.Entry>, +cap: Nat) -> Data:
  Gc.Le(Ro.Entries.size(es), Nat.mul(List.length(&2, Ro.Entry, es), cap))

def fits.block(+rest: List<&2, Ro.Entry>, +n: Nat, +cap: Nat, +l: Gc.Le(n, cap), +h: Fits(rest, cap)) -> Gc.Le(Nat.add(n, Ro.Entries.size(rest)), Nat.mul(1n+List.length(&2, Ro.Entry, rest), cap)):
  L.le.both(n, cap, Ro.Entries.size(rest), Nat.mul(List.length(&2, Ro.Entry, rest), cap), l, h)

def fits.skip(+rest: List<&2, Ro.Entry>, +cap: Nat, +h: Fits(rest, cap)) -> Gc.Le(Ro.Entries.size(rest), Nat.mul(1n+List.length(&2, Ro.Entry, rest), cap)):
  K.le.trans(Ro.Entries.size(rest), Nat.mul(List.length(&2, Ro.Entry, rest), cap), Nat.mul(1n+List.length(&2, Ro.Entry, rest), cap), h, L.le.up(cap, Nat.mul(List.length(&2, Ro.Entry, rest), cap)))

def there.long(+z: Nt.State, +p: Nt.Program, +a: Nat, +n: Nat, +most: Nat, +l: Gc.Le(Pages(z), most), h: There(Ro.Bytes.exact(Sa.Cell.read(Sa.Cell.at(z, p))(a)(n), n))) -> Gc.Le(n, Bytes.of(most)):
  (+bs, +e) = h
  cell.long(z, p, a, n, bs, most, l, exact.read(Sa.Cell.read(Sa.Cell.at(z, p))(a)(n), n, bs, e))

def block.fits(c: Maybe<&2, Ro.Blocks()>, +a: Nat, +n: Nat, +k: U32, +kids: List<&2, U32>, +rest: List<&2, Ro.Entry>, +ns: B.Names, +z: Nt.State, +p: Nt.Program, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +s: Ro.Sent, +most: Nat, +l: Gc.Le(Pages(z), most),
  +ec: {Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(Sa.Cell.read(Sa.Cell.at(z, p))(a)(n), n)) == c : Maybe<&2, Ro.Blocks()>}, +e: {Read(rest, ns, Sa.Cell.at(z, p), Ro.Sent.with(lent, c)) == Some{s} : Maybe<&2, Ro.Sent>},
  more: @+s0: Ro.Sent -> {Read(rest, ns, Sa.Cell.at(z, p), Some{s0}) == Some{s} : Maybe<&2, Ro.Sent>} -> Fits(rest, Bytes.of(most))) -> Gc.Le(Nat.add(n, Ro.Entries.size(rest)), Nat.mul(1n+List.length(&2, Ro.Entry, rest), Bytes.of(most))):
  match c ec e:
    case None{} _ +e1: read.none(Gc.Le(Nat.add(n, Ro.Entries.size(rest)), Nat.mul(1n+List.length(&2, Ro.Entry, rest), Bytes.of(most))), rest, ns, Sa.Cell.at(z, p), s, e1)
    case Some{+b} +ec1 +e1: fits.block(rest, n, Bytes.of(most), there.long(z, p, a, n, most, l, add.some(Ro.Blocks.values(sent, kids), Ro.Bytes.exact(Sa.Cell.read(Sa.Cell.at(z, p))(a)(n), n), ns, sent, k, b, ec1)), more(Ro.Sent{b, lent})(e1))

# FACT: all blocks of a message that can be read
def entries.fits(es: List<&2, Ro.Entry>, +ns: B.Names, +z: Nt.State, +p: Nt.Program, s0: Ro.Sent, +s: Ro.Sent, +most: Nat, +l: Gc.Le(Pages(z), most), +e: {Read(es, ns, Sa.Cell.at(z, p), Some{s0}) == Some{s} : Maybe<&2, Ro.Sent>}) -> Fits(es, Bytes.of(most)):
  match es s0 e:
    case Nil{} _ _: {==}
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +k, +kids}, +rest} Ro.Sent{+sent, +lent} +e1:
      block.fits(Ro.Blocks.add(ns, sent, k, kids, Ro.Bytes.exact(Sa.Cell.read(Sa.Cell.at(z, p))(a)(n), n)), a, n, k, kids, rest, ns, z, p, sent, Con{Ro.Spot{a, n}, lent}, s, most, l, {==}, e1, +s1 => +e2 => entries.fits(rest, ns, z, p, s1, s, most, l, e2))
    case Con{Ro.Entry.retire{+k}, +rest} Ro.Sent{+sent, +lent} +e1: fits.skip(rest, Bytes.of(most), entries.fits(rest, ns, z, p, Ro.Sent{Ro.Table.del(~B.Item, sent, k), lent}, s, most, l, e1))

# The pages of a helper
# ---------------------

def live.pages(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, h: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), max):
  match g h:
    case Hp.Eng{+p, +mx, +oks} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+le, _}}}}, Tuple{_, +e}}: (%e : Gc.Le(p, _); le)

def here.pages(x: Ss.Fix, h: Ss.Here, a: Ss.Here.live(x, h)) -> Gc.Le(Pages(Ss.Here.state(h)), Ss.Fix.max(x)):
  match x h a:
    case Ss.Fix{+y, +q, +max, _, _} Ss.Here{+m, +r, Hp.Eng{+p, +mx, +oks}, +new, +old} Tuple{a1, _}: live.pages(y, q, max, r, Hp.Eng{p, mx, oks}, new, old, a1)

# the pages of a role at most
def Max(+r: Sa.Role) -> Nat:
  Ss.Fix.max(Sa.Role.fix(r))

def rests.live(r: Sa.Role, +t: Ro.Talk, +us: Li.Tab(), +js: Rp.Calls(), +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, a: Sa.Work.rests(r, t, us, js, c, qs, h)) -> Gc.Le(Pages(Ss.Here.state(h)), Max(r)):
  match r a:
    case Sa.Role{+x, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{b, _}}}: here.pages(x, h, b)

# FACT: a helper has at most so many pages
def is.pages(+r: Sa.Role, +t: Ro.Talk, +z: Nt.State, +us: Li.Tab(), h: Sa.Work.is_at(r, t, z, us)) -> Gc.Le(Pages(z), Max(r)):
  (+js, (+c, (+qs, (+k, (+e, a))))) = h
  %Equal.sym(Nt.State, z, Ss.Here.state(k), e) : Gc.Le(Pages(_), Max(r))
  rests.live(r, t, us, js, c, qs, k, a)

# The message
# -----------

def sum.up(+x: Nat, +y: Nat, +n: Nat, +m: Nat, +cap: Nat, +hx: Gc.Le(x, cap), +hy: Gc.Le(y, Nat.mul(n, cap)), +hn: Gc.Le(n, m)) -> Gc.Le(Nat.add(x, y), Nat.mul(1n+m, cap)):
  K.le.trans(Nat.add(x, y), Nat.mul(1n+n, cap), Nat.mul(1n+m, cap), L.le.both(x, cap, y, Nat.mul(n, cap), hx, hy), Ne.mul.up(1n+n, 1n+m, cap, hn))

# FACT: the whole message
def kept(+es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +names: B.Names, +prog: Nt.Program, +u: Ro.Talk, +s: Ro.Sent, +z: Nt.State, +most: Nat, +l: Gc.Le(Pages(z), most), +rd: {Nt.State.read(z) == Some{Ro.Tell.bytes(Rp.Tell(es, ns))} : Res()}, +sm: Sp.Tell.is_small(Rp.Tell(es, ns)), +en: Rp.Reads(names, prog, u, es, s, z)) ->
  Gc.Le(Nat.add(Ro.size(Ro.Tell.bytes(Rp.Tell(es, ns))), Ro.Tell.size(Rp.Tell(es, ns))), Big(most)):
  sum.up(Ro.size(Ro.Tell.bytes(Rp.Tell(es, ns))), Ro.Entries.size(es), List.length(&2, Ro.Entry, es), Wo.Done.most(), Bytes.of(most), read.long(z, Ro.Tell.bytes(Rp.Tell(es, ns)), most, l, rd), entries.fits(es, names, z, prog, Ro.Talk.sent(u), s, most, l, en), sm)
