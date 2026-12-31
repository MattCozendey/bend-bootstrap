# roles: what holds between two calls of Fun.pack
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./block_spec.bend as S
import ./said_base.bend as Sb
import ./said_put.bend as Sp
import ./offer_levels.bend as Lv
import ./offer_sums.bend as Om
import ./pack_spec.bend as Ps
import ./pack_write.bend as Pw
import ./pack_words.bend as Pd
import ./pack_step.bend as Pp
import ./pack_end.bend as Pe

# c for each call
def Cost(ds: Ps.Calls(), +c: Nat) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.add(c, Cost(rest, c))

def Row(+ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>) -> Rb.Us():
  List.append(&2, U32, Mb.Notes.nums(ns), Mb.Entries.nums(es))

# q0: the end of all cells; from there on, the notes ns before mid, the entries es from mid to e, and from b0 to p the blocks, j words. ds: the calls that are left
def Inv(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +ds: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +w: Nt.Wd, +m: T.Mem(), +end: Nat, +g: Hp.Eng) -> Data:
  +q0 = Hp.Regs.free(y, r0)
  +n = Mf.len(Mb.Notes.nums(ns))
  +i = Mf.len(Mb.Entries.nums(es))
  Gc.And(Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old), Gc.And(Mf.Words(Row(ns, es), m, h), Gc.And(Gc.And({Nat.add(n, h) == mid : Nat}, {Nat.add(i, mid) == e : Nat}), Gc.And(Gc.And(Gc.Le(Nat.add(1n+Cost(ds, 3n), q0), h), Gc.Le(Nat.add(Cost(ds, 5n), e), b0)),
    Gc.And({Nat.add(j, b0) == p : Nat}, Gc.And(Mb.Entries.fits(es), Gc.And(Gc.And(Gc.Le(Nat.add(Cost(ds, 8n), 1n+Nat.add(n, i)), Pe.Fields()), Gc.Le(Nat.add(Cost(ds, 1n), k), 64n)), Gc.And(Gc.And(Gc.And(Gc.Le(p, end), Gc.Le(Gc.Regs.end(r0), end)), Sb.Space(y, l, max, Nat.add(Cost(ds, Pw.V()), Nat.add(Pw.Want(), p)))),
      Ps.Done(ds, m, new, old, q0, w)))))))))

# Sums
# ----

def space.less(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +a: Nat, +b: Nat, +le: Gc.Le(a, b), h: Sb.Space(y, l, max, b)) -> Sb.Space(y, l, max, a):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{s}:
      +g = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
      Inr{K.le.trans(Nat.add(g, a), Nat.add(g, b), Nat.mul(max, Nt.Page.words()), K.le.mono(g, a, b, le), s)}

def space.none(+c: Nat, +v: Nat, +wp: Nat) -> Gc.Le(Nat.add(c, wp), Nat.add(Nat.add(v, c), wp)):
  L.lin([c, v, wp], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, [], Unit{}, {==})

def space.ready(+c: Nat, +v: Nat, +want: Nat, +w: Nat, +p: Nat, +h: Gc.Le(w, v)) -> Gc.Le(Nat.add(c, Nat.add(want, Nat.add(w, p))), Nat.add(Nat.add(v, c), Nat.add(want, p))):
  L.lin([c, v, want, w, p], L.P{L.V{0n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}, L.P{L.P{L.V{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{4n}}}, [L.F{L.V{3n}, L.V{1n}}], (h, Unit{}), {==})

# Without a block
# ---------------

# LEMMA: the head starts at 3 + h, and the note goes to the two words before it. mb: the memory after the writer
def none.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old), +t: U32, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +w: Nt.Wd, +m: T.Mem(), +mb: T.Mem(), +end: Nat, +g: Hp.Eng,
  +live: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old), +sb: S.Same.below(p, m, mb), +kb: Ah.Keeps(m, new, old, mb, new, old), +ws: Mf.Words(Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat},
  +hh: Gc.Le(Nat.add(4n+Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fe: Mb.Entries.fits(es), +hc: Gc.Le(Nat.add(8n+Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Cost(rest, 1n), k), 64n),
  +up: Gc.Le(Gc.Regs.end(r0), end), +pe: Gc.Le(p, end), +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))), +done: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), w)) ->
  Gc.And(Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.none{t}, ns}, es, k, j, 1n+h, e, p, mid, w, Pp.None.mem(mb, 1n+h, t), end, g), Gc.And(Ps.Kept(j, b0, m, Pp.None.mem(mb, 1n+h, t)), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, Pp.None.mem(mb, 1n+h, t)))):
  +q0 = Hp.Regs.free(y, r0)
  +n = Mf.len(Mb.Notes.nums(ns))
  +i = Mf.len(Mb.Entries.nums(es))
  +c = Cost(rest, 3n)
  +nums = {[5, t] : Rb.Us()}
  +vs = Pd.Wds(nums)
  +m2 = Pp.None.mem(mb, 1n+h, t)
  +row = Row(ns, es)
  +sum = {Equal.trans(Nat, Nat.add(Mf.len(row), 3n+h), Nat.add(Nat.add(n, i), 3n+h), e, Equal.cong(Nat, Nat, x => Nat.add(x, 3n+h), Mf.len(row), Nat.add(n, i), Pd.app.len(Mb.Notes.nums(ns), Mb.Entries.nums(es))),
      (%eg : {Nat.add(Nat.add(n, i), 3n+h) == _ : Nat}; %eh : {Nat.add(Nat.add(n, i), 3n+h) == Nat.add(i, _) : Nat}; L.ring([n, i, h], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{2n}}}}, {==}, {==}))) : {Nat.add(Mf.len(row), 3n+h) == e : Nat}}
  +bp = {(%eb : Gc.Le(b0, _); L.le.up(j, b0)) : Gc.Le(b0, p)}
  +eb0 = {K.le.trans(e, Nat.add(5n+Cost(rest, 5n), e), b0, L.le.up(5n+Cost(rest, 5n), e), he) : Gc.Le(e, b0)}
  +ep = {K.le.trans(e, b0, p, eb0, bp) : Gc.Le(e, p)}
  +h3 = {(%sum : Gc.Le(3n+h, _); L.le.up(Mf.len(row), 3n+h)) : Gc.Le(3n+h, e)}
  +qh = {L.lin([c, q0, h], L.V{1n}, L.V{2n}, [L.F{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}], (hh, Unit{}), {==}) : Gc.Le(q0, h)}
  +q1 = {K.le.trans(q0, h, 1n+h, qh, L.le.up(1n, h)) : Gc.Le(q0, 1n+h)}
  +qp = {K.le.trans(q0, 3n+h, p, K.le.trans(q0, h, 3n+h, qh, L.le.up(3n, h)), K.le.trans(3n+h, e, p, h3, ep)) : Gc.Le(q0, p)}
  +kp = {Ah.keeps.trans(m, new, old, mb, new, old, m2, new, old, kb, Pd.put.keeps(y, fine, r0, new, old, fit, vs, mb, 1n+h, q1)) : Ah.Keeps(m, new, old, m2, new, old)}
  +sq = {Om.below.trans(q0, m, mb, m2, Om.below.less(q0, p, m, mb, qp, sb), Pd.put.below(vs, mb, 1n+h, q0, q1)) : S.Same.below(q0, m, m2)}
  +wb = {Pd.words.same(row, m, mb, 3n+h, Om.below.part(Mf.len(row), 3n+h, p, m, mb, (%Equal.sym(Nat, Nat.add(Mf.len(row), 3n+h), e, sum) : Gc.Le(_, p); ep), sb), ws) : Mf.Words(row, mb, 3n+h)}
  ((live, (Pd.words.front(nums, row, mb, 1n+h, 3n+h, {==}, wb), (((%eh : {Nat.add(2n+n, 1n+h) == _ : Nat}; L.ring([n, h], L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, {==}, {==})), eg),
      ((L.lin([c, q0, h], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}], (hh, Unit{}), {==}), K.le.trans(Nat.add(Cost(rest, 5n), e), Nat.add(5n+Cost(rest, 5n), e), b0, L.le.up(5n, Nat.add(Cost(rest, 5n), e)), he)), (eb, (fe,
        ((L.lin([Cost(rest, 8n), n, i, Pe.Fields()], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.P{L.C{2n}, L.V{1n}}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.P{L.C{8n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (hc, Unit{}), {==}), K.le.trans(Nat.add(Cost(rest, 1n), k), 1n+Nat.add(Cost(rest, 1n), k), 64n, L.le.up(1n, Nat.add(Cost(rest, 1n), k)), hk)),
          (((pe, up), space.less(y, l, max, Nat.add(Cost(rest, Pw.V()), Nat.add(Pw.Want(), p)), Nat.add(Nat.add(Pw.V(), Cost(rest, Pw.V())), Nat.add(Pw.Want(), p)), space.none(Cost(rest, Pw.V()), Pw.V(), Nat.add(Pw.Want(), p)), sp)), Ps.done.keep(rest, m, m2, new, old, q0, w, sq, kp, done))))))))),
    (Equal.trans(T.Mem(), Hp.Mem.words(j, m2, b0), Hp.Mem.words(j, mb, b0), Hp.Mem.words(j, m, b0), Me.put.high(vs, j, mb, 1n+h, b0, K.le.trans(3n+h, e, b0, h3, eb0)), Om.below.part(j, b0, p, m, mb, L.le.eq(Nat.add(j, b0), p, eb), sb)), (kp, sq)))

# With one
# --------

def sum.of(+n: Nat, +i: Nat, +h: Nat, +mid: Nat, +e: Nat, +row: Rb.Us(), +er: {Mf.len(row) == Nat.add(n, i) : Nat}, +eh: {Nat.add(n, h) == mid : Nat}, +eg: {Nat.add(i, mid) == e : Nat}) -> {Nat.add(Mf.len(row), h) == e : Nat}:
  %Equal.sym(Nat, Mf.len(row), Nat.add(n, i), er) : {Nat.add(_, h) == e : Nat}
  %eg : {Nat.add(Nat.add(n, i), h) == _ : Nat}
  %eh : {Nat.add(Nat.add(n, i), h) == Nat.add(i, _) : Nat}
  L.ring([n, i, h], L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, {==}, {==})

# the entry of a block, as the code stores it
def entry.nums(+p: Nat, +bs: Fs.Bytes(), +k: Nat, +hk: Gc.Le(k, 64n)) -> {Mb.Entry.nums(Ps.Entry(p, bs, k)) == Pp.Entry.nums(p, By.len(bs), k) : Rb.Us()}:
  %Equal.sym(Nat, By.len(Rb.Names([U32.from_nat(k), 0], Nil{})), 2n, Pd.key.two(k, hk)) : {[U32.from_nat(Nat.mul(8n, p)), U32.from_nat(By.len(bs)), U32.from_nat(_), U32.from_nat(k), 0] == Pp.Entry.nums(p, By.len(bs), k) : Rb.Us()}
  {==}

def entry.fits(+p: Nat, +bs: Fs.Bytes(), +k: Nat, +hk: Gc.Le(k, 64n), +f8: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(bs)) == True{} : Bool}) -> Mb.Entry.fits(Ps.Entry(p, bs, k)):
  ((Sp.fits.of(Nat.mul(8n, p), f8), (Sp.fits.of(By.len(bs), fl), (%Equal.sym(Nat, By.len(Rb.Names([U32.from_nat(k), 0], Nil{})), 2n, Pd.key.two(k, hk)) : Mb.Fits(_); {==}))), {==})

# the notes and the entries after one more of each
def Row.next(+ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +t: U32, +p: Nat, +bs: Fs.Bytes(), +k: Nat) -> Rb.Us():
  Row(Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))

def row.next(+ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +t: U32, +p: Nat, +bs: Fs.Bytes(), +k: Nat, +hk: Gc.Le(k, 64n)) -> {List.append(&2, U32, List.append(&2, U32, Pp.Ready.nums(t, k), Row(ns, es)), Pp.Entry.nums(p, By.len(bs), k)) == Row.next(ns, es, t, p, bs, k) : Rb.Us()}:
  +hs = {List.append(&2, U32, Pp.Ready.nums(t, k), Mb.Notes.nums(ns)) : Rb.Us()}
  +gs = Mb.Entries.nums(es)
  +ve = Pp.Entry.nums(p, By.len(bs), k)
  +e = Ps.Entry(p, bs, k)
  Equal.trans(Rb.Us(), List.append(&2, U32, List.append(&2, U32, hs, gs), ve), List.append(&2, U32, hs, List.append(&2, U32, gs, ve)), List.append(&2, U32, hs, Mb.Entries.nums(List.append(&2, Ro.Entry, es, [e]))), K.app.assoc(U32, hs, gs, ve),
    Equal.cong(Rb.Us(), Rb.Us(), xs => List.append(&2, U32, hs, xs), List.append(&2, U32, gs, ve), Mb.Entries.nums(List.append(&2, Ro.Entry, es, [e])),
      Equal.trans(Rb.Us(), List.append(&2, U32, gs, ve), List.append(&2, U32, gs, Mb.Entry.nums(e)), Mb.Entries.nums(List.append(&2, Ro.Entry, es, [e])), Equal.cong(Rb.Us(), Rb.Us(), xs => List.append(&2, U32, gs, xs), ve, Mb.Entry.nums(e), Equal.sym(Rb.Us(), Mb.Entry.nums(e), ve, entry.nums(p, bs, k, hk))),
        Equal.sym(Rb.Us(), Mb.Entries.nums(List.append(&2, Ro.Entry, es, [e])), List.append(&2, U32, gs, Mb.Entry.nums(e)), Pd.entries.app(es, e)))))

def entries.len(+es: List<&2, Ro.Entry>, +p: Nat, +bs: Fs.Bytes(), +k: Nat) -> {Mf.len(Mb.Entries.nums(List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))) == 5n+Mf.len(Mb.Entries.nums(es)) : Nat}:
  +gs = Mb.Entries.nums(es)
  +x = Mb.Entry.nums(Ps.Entry(p, bs, k))
  %Equal.sym(Rb.Us(), Mb.Entries.nums(List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)])), List.append(&2, U32, gs, x), Pd.entries.app(es, Ps.Entry(p, bs, k))) : {Mf.len(_) == 5n+Mf.len(gs) : Nat}
  Equal.trans(Nat, Mf.len(List.append(&2, U32, gs, x)), Nat.add(Mf.len(gs), 5n), 5n+Mf.len(gs), Pd.app.len(gs, x), K.add.comm(Mf.len(gs), 5n))

# LEMMA: the note goes to the three words before 3 + h, and the entry to the five from e on. c: how many words the block bs at p has
def ready.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +b0: Nat, +new: Lv.Spots(), +old: Lv.Spots(), +r0: Gc.Regs, +fit: Gc.Regs.fit(y, r0, new, old), +t: U32, +rest: Ps.Calls(), +ns: List<&2, Ro.Note>, +es: List<&2, Ro.Entry>, +k: Nat, +j: Nat, +h: Nat, +e: Nat, +p: Nat, +mid: Nat, +w: Nt.Wd, +m: T.Mem(), +mb: T.Mem(), +end: Nat, +g: Hp.Eng,
  +live: Hp.Live(y, l, max, Hp.Regs.ended(r0, end), g, new, old), +sb: S.Same.below(p, m, mb), +kb: Ah.Keeps(m, new, old, mb, new, old), +ws: Mf.Words(Row(ns, es), m, 3n+h), +eh: {Nat.add(Mf.len(Mb.Notes.nums(ns)), 3n+h) == mid : Nat}, +eg: {Nat.add(Mf.len(Mb.Entries.nums(es)), mid) == e : Nat},
  +hh: Gc.Le(Nat.add(4n+Cost(rest, 3n), Hp.Regs.free(y, r0)), 3n+h), +he: Gc.Le(Nat.add(5n+Cost(rest, 5n), e), b0), +eb: {Nat.add(j, b0) == p : Nat}, +fe: Mb.Entries.fits(es), +hc: Gc.Le(Nat.add(8n+Cost(rest, 8n), 1n+Nat.add(Mf.len(Mb.Notes.nums(ns)), Mf.len(Mb.Entries.nums(es)))), Pe.Fields()), +hk: Gc.Le(Nat.add(1n+Cost(rest, 1n), k), 64n),
  +sp: Sb.Space(y, l, max, Nat.add(Nat.add(Pw.V(), Cost(rest, Pw.V())), Nat.add(Pw.Want(), p))), +done: Ps.Done(rest, m, new, old, Hp.Regs.free(y, r0), w),
  +bs: Fs.Bytes(), +c: Nat, +ec: {Nt.Byte.words(By.len(bs)) == c : Nat}, +cv: Gc.Le(c, Pw.V()), +up: Gc.Le(Gc.Regs.end(r0), end), +pe: Gc.Le(Nat.add(c, p), end), +f8: {Nt.Nat.fits(Nat.mul(8n, p)) == True{} : Bool}, +fl: {Nt.Nat.fits(By.len(bs)) == True{} : Bool}, +wb: By.words(bs, mb, p)) ->
  Gc.And(Inv(y, l, max, b0, new, old, r0, rest, Con{Ro.Note.ready{t, U32.from_nat(k)}, ns}, List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]), 1n+k, Nat.add(c, j), h, 5n+e, Nat.add(c, p), mid, w, Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k), end, g),
    Gc.And(Gc.And(Ps.Kept(j, b0, m, Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k)), Ps.Stays(Hp.Regs.free(y, r0), m, new, old, Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k))), By.words(bs, Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k), p))):
  +q0 = Hp.Regs.free(y, r0)
  +hs = Mb.Notes.nums(ns)
  +gs = Mb.Entries.nums(es)
  +n = Mf.len(hs)
  +i = Mf.len(gs)
  +c3 = Cost(rest, 3n)
  +c5 = Cost(rest, 5n)
  +c8 = Cost(rest, 8n)
  +c1 = Cost(rest, 1n)
  +cw = Cost(rest, Pw.V())
  +na = Pp.Ready.nums(t, k)
  +nb = Pp.Entry.nums(p, By.len(bs), k)
  +va = Pd.Wds(na)
  +vb = Pd.Wds(nb)
  +mc = {Nt.Mem.put(va, mb, h) : T.Mem()}
  +m2 = Pp.Ready.mem(mb, h, e, t, p, By.len(bs), k)
  +row = Row(ns, es)
  +row2 = {List.append(&2, U32, na, row) : Rb.Us()}
  +sum = {sum.of(n, i, 3n+h, mid, e, row, Pd.app.len(hs, gs), eh, eg) : {Nat.add(Mf.len(row), 3n+h) == e : Nat}}
  +sum2 = {(%sum : {3n+Nat.add(Mf.len(row), h) == _ : Nat}; L.ring([Mf.len(row), h], L.P{L.C{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, {==}, {==})) : {Nat.add(Mf.len(row2), h) == e : Nat}}
  +bp = {(%eb : Gc.Le(b0, _); L.le.up(j, b0)) : Gc.Le(b0, p)}
  +e5 = {L.lin([c5, e, b0], L.P{L.C{5n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (he, Unit{}), {==}) : Gc.Le(5n+e, b0)}
  +eb0 = {K.le.trans(e, 5n+e, b0, L.le.up(5n, e), e5) : Gc.Le(e, b0)}
  +ep = {K.le.trans(e, b0, p, eb0, bp) : Gc.Le(e, p)}
  +h3 = {(%sum : Gc.Le(3n+h, _); L.le.up(Mf.len(row), 3n+h)) : Gc.Le(3n+h, e)}
  +qh = {L.lin([c3, q0, h], L.V{1n}, L.V{2n}, [L.F{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}], (hh, Unit{}), {==}) : Gc.Le(q0, h)}
  +qe = {K.le.trans(q0, 3n+h, e, K.le.trans(q0, h, 3n+h, qh, L.le.up(3n, h)), h3) : Gc.Le(q0, e)}
  +qp = {K.le.trans(q0, e, p, qe, ep) : Gc.Le(q0, p)}
  +hk1 = {K.le.trans(k, 1n+Nat.add(c1, k), 64n, L.le.up(1n+c1, k), hk) : Gc.Le(k, 64n)}
  +ka = {Pd.put.keeps(y, fine, r0, new, old, fit, va, mb, h, qh) : Ah.Keeps(mb, new, old, mc, new, old)}
  +kc = {Pd.put.keeps(y, fine, r0, new, old, fit, vb, mc, e, qe) : Ah.Keeps(mc, new, old, m2, new, old)}
  +kp = {Ah.keeps.trans(m, new, old, mc, new, old, m2, new, old, Ah.keeps.trans(m, new, old, mb, new, old, mc, new, old, kb, ka), kc) : Ah.Keeps(m, new, old, m2, new, old)}
  +sq = {Om.below.trans(q0, m, mc, m2, Om.below.trans(q0, m, mb, mc, Om.below.less(q0, p, m, mb, qp, sb), Pd.put.below(va, mb, h, q0, qh)), Pd.put.below(vb, mc, e, q0, qe)) : S.Same.below(q0, m, m2)}
  +w1 = {Pd.words.same(row, m, mb, 3n+h, Om.below.part(Mf.len(row), 3n+h, p, m, mb, (%Equal.sym(Nat, Nat.add(Mf.len(row), 3n+h), e, sum) : Gc.Le(_, p); ep), sb), ws) : Mf.Words(row, mb, 3n+h)}
  +w2 = {Pd.words.front(na, row, mb, h, 3n+h, {==}, w1) : Mf.Words(row2, mc, h)}
  +w3 = {(%row.next(ns, es, t, p, bs, k, hk1) : Mf.Words(_, m2, h); Pd.words.back(nb, row2, mc, e, h, sum2, w2)) : Mf.Words(Row.next(ns, es, t, p, bs, k), m2, h)}
  +z = Nt.Byte.words(By.len(bs))
  +el = entries.len(es, p, bs, k)
  ((live, (w3, (((%eh : {Nat.add(3n+n, h) == _ : Nat}; L.ring([n, h], L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, {==}, {==})),
        (%Equal.sym(Nat, Mf.len(Mb.Entries.nums(List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))), 5n+i, el) : {Nat.add(_, mid) == 5n+e : Nat}; %eg : {5n+Nat.add(i, mid) == 5n+_ : Nat}; {==})),
      ((L.lin([c3, q0, h], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.V{2n}}}], (hh, Unit{}), {==}), L.lin([c5, e, b0], L.P{L.V{0n}, L.P{L.C{5n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{5n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (he, Unit{}), {==})),
        ((%eb : {Nat.add(Nat.add(c, j), b0) == Nat.add(c, _) : Nat}; K.add.assoc(c, j, b0)), (Pd.fits.app(es, Ps.Entry(p, bs, k), fe, entry.fits(p, bs, k, hk1, f8, fl)),
          (((%Equal.sym(Nat, Mf.len(Mb.Entries.nums(List.append(&2, Ro.Entry, es, [Ps.Entry(p, bs, k)]))), 5n+i, el) : Gc.Le(Nat.add(c8, 1n+Nat.add(3n+n, _)), Pe.Fields());
                L.lin([c8, n, i, Pe.Fields()], L.P{L.V{0n}, L.P{L.C{1n}, L.P{L.P{L.C{3n}, L.V{1n}}, L.P{L.C{5n}, L.V{2n}}}}}, L.V{3n}, [L.F{L.P{L.P{L.C{8n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}}], (hc, Unit{}), {==})),
              L.lin([c1, k], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{64n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{64n}}], (hk, Unit{}), {==})),
            (((pe, up), space.less(y, l, max, Nat.add(cw, Nat.add(Pw.Want(), Nat.add(c, p))), Nat.add(Nat.add(Pw.V(), cw), Nat.add(Pw.Want(), p)), space.ready(cw, Pw.V(), Pw.Want(), c, p, cv), sp)), Ps.done.keep(rest, m, m2, new, old, q0, w, sq, kp, done))))))))),
    ((Equal.trans(T.Mem(), Hp.Mem.words(j, m2, b0), Hp.Mem.words(j, mc, b0), Hp.Mem.words(j, m, b0), Me.put.high(vb, j, mc, e, b0, e5),
        Equal.trans(T.Mem(), Hp.Mem.words(j, mc, b0), Hp.Mem.words(j, mb, b0), Hp.Mem.words(j, m, b0), Me.put.high(va, j, mb, h, b0, K.le.trans(3n+h, e, b0, h3, eb0)), Om.below.part(j, b0, p, m, mb, L.le.eq(Nat.add(j, b0), p, eb), sb))), (kp, sq)),
      Equal.trans(T.Mem(), Hp.Mem.words(z, m2, p), Hp.Mem.words(z, mc, p), Nt.Bytes.words(bs), Me.put.high(vb, z, mc, e, p, K.le.trans(5n+e, b0, p, e5, bp)),
        Equal.trans(T.Mem(), Hp.Mem.words(z, mc, p), Hp.Mem.words(z, mb, p), Nt.Bytes.words(bs), Me.put.high(va, z, mb, h, p, K.le.trans(3n+h, e, p, h3, ep)), wb))))
