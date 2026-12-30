# Link: the parts of a code that have a name
# ==========================================
#
# The tables of an object grow while Object writes a code (toks.fwd). With the tables
# of the whole object, the linker writes for each token of the code the bytes that they
# have with the numbers of the module (toks.bytes).

import Base
import ../../shared/bytes.bend as By
import ../../shared/leb.bend as Lb
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/func.bend as F
import ./table.bend as Tb
import ./nums.bend as Nu
import ./toks.bend as Tk
import ./out.bend as Ot
import ../../../../Shared/proofs/u32.bend as U321

def Bs() -> Data:
  List<&2, Word(8n)>

# Tables
# ------

def Owns(t: Ob.Tables) -> Data:
  match t:
    case Ob.Tables{ls, cs, vs, ts}:
      K.P2(Tb.Fine(ls), K.P2(Tb.Fine(cs), K.P2(Tb.Fine(vs), Tb.Fine(ts))))

def Subs(t: Ob.Tables, u: Ob.Tables) -> Data:
  match t u:
    case Ob.Tables{ls, cs, vs, ts} Ob.Tables{ls2, cs2, vs2, ts2}:
      K.P2(Tb.Sub(ls, ls2), K.P2(Tb.Sub(cs, cs2), K.P2(Tb.Sub(vs, vs2), Tb.Sub(ts, ts2))))

def subs.refl(t: Ob.Tables) -> Subs(t, t):
  match t:
    case Ob.Tables{ls, cs, vs, ts}:
      (Tb.sub.refl(ls), (Tb.sub.refl(cs), (Tb.sub.refl(vs), Tb.sub.refl(ts))))

def subs.trans(t: Ob.Tables, u: Ob.Tables, v: Ob.Tables, p: Subs(t, u), q: Subs(u, v)) -> Subs(t, v):
  match t u v:
    case Ob.Tables{l1, c1, v1, t1} Ob.Tables{l2, c2, v2, t2} Ob.Tables{l3, c3, v3, t3}:
      (pl, pr) = p; (pc, ps) = pr; (pv, pt) = ps
      (ql, qr) = q; (qc, qs) = qr; (qv, qt) = qs
      (Tb.sub.trans(l1, l2, l3, pl, ql), (Tb.sub.trans(c1, c2, c3, pc, qc), (Tb.sub.trans(v1, v2, v3, pv, qv), Tb.sub.trans(t1, t2, t3, pt, qt))))

# b comes from a, whose tables are fine
def Fwd(-a: Ob.Out, -b: Ob.Out) -> Data:
  K.P2(Owns(Ot.tabs(b)), Subs(Ot.tabs(a), Ot.tabs(b)))

# with the bytes that turn r into s
def Bck(-a: Ob.Out, -b: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs()) -> Data:
  K.P2({Ot.Bytes(b, n, t, r) == Ot.Bytes(a, n, t, s) : Bs()}, {Nat.add(Ot.size(b), F.len(r)) == Nat.add(Ot.size(a), F.len(s)) : Nat})

def fwd.wr(+a: Ob.Out, -b: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs(), w: Owns(Ot.tabs(a)), p: Ot.Wr(a, b, n, t, r, s)) -> Fwd(a, b):
  (e, _) = p
  %Equal.sym(Ob.Tables, Ot.tabs(b), Ot.tabs(a), e) : K.P2(Owns(_), Subs(Ot.tabs(a), _))
  (w, subs.refl(Ot.tabs(a)))

def bck.wr(-a: Ob.Out, -b: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs(), p: Ot.Wr(a, b, n, t, r, s)) -> Bck(a, b, n, t, r, s):
  (_, q) = p
  q

# Parts
# -----

# the bytes of the part p, then r
def Part.bytes(p: Ob.Part, +t: Ob.Rows, r: Bs()) -> Bs():
  match p:
    case Ob.Part.byte{b}: U321.Put(b, r)
    case Ob.Part.two{+w}: U321.Put(w, U321.Put(U32.shrn(w, 8n), r))
    case Ob.Part.three{+w}: U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, 16n), r)))
    case Ob.Part.half{a, b, c, d}: Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))
    case Ob.Part.pair{a, b}: Ob.Four(b, Ob.Four(a, r))
    case Ob.Part.four{w}: Ob.Four(w, r)
    case Ob.Part.eight{a, b, c, d, e, f, g, h}: Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))))))
    case Ob.Part.fn{s, q, u}: Fx.Four(Ob.Rows.fn(s, q, u, t), r)
    case Ob.Part.kind{q}: Fx.Four(Ob.Rows.kind(q, t), r)
    case Ob.Part.fn_low{s, q, u}: Fx.Low4(Ob.Rows.fn(s, q, u, t), r)
    case Ob.Part.kind_low{q}: Fx.Low4(Ob.Rows.kind(q, t), r)
    case Ob.Part.ctor{q, flags, lo}:
      +hi = Em.Hi(Ob.Rows.kind(q, t), flags)
      Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

def leb10(k: Nat, +hi: U32, +lo: U32, b: Bool, +r: Bs()) -> {Ob.Leb10(k, hi, lo, b, r) == Fx.Ten(k, hi, lo, b, r) : Bs()}:
  match k b:
    case 0n True{}: {==}
    case 0n False{}: {==}
    case 1n++p +c:
      Equal.cong(Bs(), Bs(), x => U321.Put(Lb.Leb.more(lo), x), Ob.Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r), Fx.Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r), leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r))

def link.con(p: Ob.Part, -ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) -> {Ob.Parts.bytes(Con{p, ps}, t, r) == Ob.Parts.bytes(ps, t, Part.bytes(p, t, r)) : Bs()}:
  match p:
    case Ob.Part.byte{_}: {==}
    case Ob.Part.four{_}: {==}
    case Ob.Part.eight{_, _, _, _, _, _, _, _}: {==}
    case Ob.Part.two{_}: {==}
    case Ob.Part.three{_}: {==}
    case Ob.Part.half{_, _, _, _}: {==}
    case Ob.Part.pair{_, _}: {==}
    case Ob.Part.fn{_, _, _}: {==}
    case Ob.Part.kind{_}: {==}
    case Ob.Part.fn_low{_, _, _}: {==}
    case Ob.Part.kind_low{_}: {==}
    case Ob.Part.ctor{+q, +flags, +lo}:
      +hi = Em.Hi(Ob.Rows.kind(q, t), flags)
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, t, x), Ob.Leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r), Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r), leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r))

# the parts that wait
def wait.con(m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +p: Ob.Part, +t: Ob.Rows, +r: Bs()) -> {Ob.Parts.bytes(Con{p, Ob.Wait.parts(m, w, ps)}, t, r) == Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), t, Part.bytes(p, t, r)) : Bs()}:
  link.con(p, Ob.Wait.parts(m, w, ps), t, r)

def swap(+c: Nat, +z: Nat, +m: Nat) -> {Nat.add(Nat.add(c, z), m) == Nat.add(z, Nat.add(c, m)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, z), m), Nat.add(c, Nat.add(z, m)), Nat.add(z, Nat.add(c, m)), K.add.assoc(c, z, m), K.add.swap(z, c, m))

# Unified 4-slot table helpers (labels + call/value/tree)
# -------------------------------------------------------

type Slot is Data:
  Slot.lab{}
  Slot.fn{s: Nt.Side}

def Slot.get(sl: Slot, tb: Ob.Tables) -> Tb.Tab():
  match sl tb:
    case Slot.lab{} Ob.Tables{ls, _, _, _}: ls
    case Slot.fn{Nt.Side.call{}} Ob.Tables{_, cs, _, _}: cs
    case Slot.fn{Nt.Side.value{}} Ob.Tables{_, _, vs, _}: vs
    case Slot.fn{Nt.Side.tree{}} Ob.Tables{_, _, _, ts}: ts

def Slot.set(sl: Slot, u: Tb.Tab(), tb: Ob.Tables) -> Ob.Tables:
  match sl tb:
    case Slot.lab{} Ob.Tables{_, cs, vs, ts}: Ob.Tables{u, cs, vs, ts}
    case Slot.fn{Nt.Side.call{}} Ob.Tables{ls, _, vs, ts}: Ob.Tables{ls, u, vs, ts}
    case Slot.fn{Nt.Side.value{}} Ob.Tables{ls, cs, _, ts}: Ob.Tables{ls, cs, u, ts}
    case Slot.fn{Nt.Side.tree{}} Ob.Tables{ls, cs, vs, _}: Ob.Tables{ls, cs, vs, u}

def Slot.out(sl: Slot, k: Tb.Key(), f0: Ob.Place -> Ob.Part, o: Ob.Out) -> Ob.Out:
  match sl:
    case Slot.lab{}: Ob.Out.label(k, f0, o)
    case Slot.fn{s}: Ob.Out.def(s, k, f0, o)

def Slot.owns(sl: Slot, tb: Ob.Tables, w: Owns(tb)) -> Tb.Fine(Slot.get(sl, tb)):
  match sl tb:
    case Slot.lab{} Ob.Tables{_, _, _, _}: (w0, _) = w; w0
    case Slot.fn{Nt.Side.call{}} Ob.Tables{_, _, _, _}: (_, w1) = w; (w2, _) = w1; w2
    case Slot.fn{Nt.Side.value{}} Ob.Tables{_, _, _, _}: (_, w1) = w; (_, w3) = w1; (w4, _) = w3; w4
    case Slot.fn{Nt.Side.tree{}} Ob.Tables{_, _, _, _}: (_, w1) = w; (_, w3) = w1; (_, w5) = w3; w5

def Slot.sub(sl: Slot, tb: Ob.Tables, tf: Ob.Tables, g: Subs(tb, tf)) -> Tb.Sub(Slot.get(sl, tb), Slot.get(sl, tf)):
  match sl tb tf:
    case Slot.lab{} Ob.Tables{_, _, _, _} Ob.Tables{_, _, _, _}: (g0, _) = g; g0
    case Slot.fn{Nt.Side.call{}} Ob.Tables{_, _, _, _} Ob.Tables{_, _, _, _}: (_, g1) = g; (g2, _) = g1; g2
    case Slot.fn{Nt.Side.value{}} Ob.Tables{_, _, _, _} Ob.Tables{_, _, _, _}: (_, g1) = g; (_, g3) = g1; (g4, _) = g3; g4
    case Slot.fn{Nt.Side.tree{}} Ob.Tables{_, _, _, _} Ob.Tables{_, _, _, _}: (_, g1) = g; (_, g3) = g1; (_, g5) = g3; g5

def Slot.fwd.of(sl: Slot, a: Ob.Added, tb: Ob.Tables, -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w9: U32, -ps: List<&2, Ob.Part>, -z: Nat, w: Owns(tb), h: Tb.Added(Slot.get(sl, tb), k, a)) ->
  Fwd(Ob.Out{m, w9, ps, z, tb}, Ob.Out.part(Ob.Added.named(a, x => Slot.set(sl, x, tb), f0), m, w9, ps, z)):
  match sl a tb:
    case Slot.lab{} Ob.Added{_, _} Ob.Tables{+ls, +cs, +vs, +ts}:
      (_, w1) = w; (w2, w3) = w1; (w4, w5) = w3; (f, r) = h; (s, _) = r
      ((f, (w2, (w4, w5))), (s, (Tb.sub.refl(cs), (Tb.sub.refl(vs), Tb.sub.refl(ts)))))
    case Slot.fn{Nt.Side.call{}} Ob.Added{_, _} Ob.Tables{+ls, +cs, +vs, +ts}:
      (w0, w1) = w; (_, w3) = w1; (w4, w5) = w3; (f, r) = h; (s, _) = r
      ((w0, (f, (w4, w5))), (Tb.sub.refl(ls), (s, (Tb.sub.refl(vs), Tb.sub.refl(ts)))))
    case Slot.fn{Nt.Side.value{}} Ob.Added{_, _} Ob.Tables{+ls, +cs, +vs, +ts}:
      (w0, w1) = w; (w2, w3) = w1; (_, w5) = w3; (f, r) = h; (s, _) = r
      ((w0, (w2, (f, w5))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (s, Tb.sub.refl(ts)))))
    case Slot.fn{Nt.Side.tree{}} Ob.Added{_, _} Ob.Tables{+ls, +cs, +vs, +ts}:
      (w0, w1) = w; (w2, w3) = w1; (w4, _) = w3; (f, r) = h; (s, _) = r
      ((w0, (w2, (w4, f))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (Tb.sub.refl(vs), s))))

def Slot.out.step(+sl: Slot, k: Tb.Key(), f0: Ob.Place -> Ob.Part, o: Ob.Out) -> Ob.Out:
  match o:
    case Ob.Out{m, w9, ps, z, +tb}:
      Ob.Out.part(Ob.Added.named(Ob.Table.add(k, Slot.get(sl, tb)), x => Slot.set(sl, x, tb), f0), m, w9, ps, z)

def slot.out.eq(sl: Slot, +k: Tb.Key(), -f0: Ob.Place -> Ob.Part, o: Ob.Out) -> {Slot.out(sl, k, f0, o) == Slot.out.step(sl, k, f0, o) : Ob.Out}:
  match sl o:
    case Slot.lab{} Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}
    case Slot.fn{Nt.Side.call{}} Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}
    case Slot.fn{Nt.Side.value{}} Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}
    case Slot.fn{Nt.Side.tree{}} Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}: {==}

def slot.fwd(+sl: Slot, +k: Tb.Key(), -f0: Ob.Place -> Ob.Part, o: Ob.Out, +w: Owns(Ot.tabs(o))) -> Fwd(o, Slot.out(sl, k, f0, o)):
  match o:
    case Ob.Out{+m, +w9, +ps, +z, +tb}:
      %Equal.sym(Ob.Out, Slot.out(sl, k, f0, Ob.Out{m, w9, ps, z, tb}), Slot.out.step(sl, k, f0, Ob.Out{m, w9, ps, z, tb}), slot.out.eq(sl, k, f0, Ob.Out{m, w9, ps, z, tb})) : Fwd(Ob.Out{m, w9, ps, z, tb}, _)
      Slot.fwd.of(sl, Ob.Table.add(k, Slot.get(sl, tb)), tb, k, f0, m, w9, ps, z, w, Tb.add(Slot.get(sl, tb), k, Slot.owns(sl, tb, w)))

# One part with a name
# --------------------

# after the parts that wait, the part q, which gives the bytes that turn r into s
def part.bck(+m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, -tb: Ob.Tables, -tb2: Ob.Tables, +q: Ob.Part, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), +s: Bs(), e: {Part.bytes(q, Nu.Rows(n, t), r) == s : Bs()}, f: {Nat.add(Ob.Part.size(q), F.len(r)) == F.len(s) : Nat}) ->
  Bck(Ob.Out{m, w, ps, z, tb}, Ob.Out{0n, 0, Con{q, Ob.Wait.parts(m, w, ps)}, Nat.add(Ob.Part.size(q), z), tb2}, n, t, r, s):
  (Equal.trans(Bs(), Ob.Parts.bytes(Con{q, Ob.Wait.parts(m, w, ps)}, Nu.Rows(n, t), r), Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), Part.bytes(q, Nu.Rows(n, t), r)), Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), s),
      wait.con(m, w, ps, q, Nu.Rows(n, t), r), Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), x), Part.bytes(q, Nu.Rows(n, t), r), s, e)),
    Equal.trans(Nat, Nat.add(Nat.add(Ob.Part.size(q), z), F.len(r)), Nat.add(z, Nat.add(Ob.Part.size(q), F.len(r))), Nat.add(z, F.len(s)), swap(Ob.Part.size(q), z, F.len(r)), Equal.cong(Nat, Nat, x => Nat.add(z, x), Nat.add(Ob.Part.size(q), F.len(r)), F.len(s), f)))

def Slot.val(sl: Slot, p: Ob.Place, y: Nat, n: Nu.Nums, tf: Ob.Tables) -> U32:
  match sl:
    case Slot.lab{}: Ob.Rows.kind(p, Nu.Rows(n, tf))
    case Slot.fn{s}: Ob.Rows.fn(s, p, y, Nu.Rows(n, tf))

def Slot.want(sl: Slot, k: Tb.Key(), y: Nat, n: Nu.Nums) -> U32:
  match sl:
    case Slot.lab{}: Nu.Lab(n, k)
    case Slot.fn{s}: Nu.Fun(n, s, k, y)

def Slot.num(sl: Slot, +p: Ob.Place, +u: Tb.Tab(), +tb: Ob.Tables, +k: Tb.Key(), +y: Nat, +n: Nu.Nums, +tf: Ob.Tables,
  a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>}, g: Subs(Slot.set(sl, u, tb), tf), o: Owns(tf)) -> {Slot.val(sl, p, y, n, tf) == Slot.want(sl, k, y, n) : U32}:
  match sl tb tf:
    case Slot.lab{} Ob.Tables{_, _, _, _} Ob.Tables{tl, tc, tv, tt}:
      Nu.kind(p, k, n, Ob.Tables{tl, tc, tv, tt}, Slot.owns(Slot.lab{}, Ob.Tables{tl, tc, tv, tt}, o), Tb.sub.at(u, tl, p, k, Slot.sub(Slot.lab{}, Slot.set(Slot.lab{}, u, tb), Ob.Tables{tl, tc, tv, tt}, g), a))
    case Slot.fn{Nt.Side.call{}} Ob.Tables{_, _, _, _} Ob.Tables{tl, tc, tv, tt}:
      Nu.fn(Nt.Side.call{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, Slot.owns(Slot.fn{Nt.Side.call{}}, Ob.Tables{tl, tc, tv, tt}, o), Tb.sub.at(u, tc, p, k, Slot.sub(Slot.fn{Nt.Side.call{}}, Slot.set(Slot.fn{Nt.Side.call{}}, u, tb), Ob.Tables{tl, tc, tv, tt}, g), a))
    case Slot.fn{Nt.Side.value{}} Ob.Tables{_, _, _, _} Ob.Tables{tl, tc, tv, tt}:
      Nu.fn(Nt.Side.value{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, Slot.owns(Slot.fn{Nt.Side.value{}}, Ob.Tables{tl, tc, tv, tt}, o), Tb.sub.at(u, tv, p, k, Slot.sub(Slot.fn{Nt.Side.value{}}, Slot.set(Slot.fn{Nt.Side.value{}}, u, tb), Ob.Tables{tl, tc, tv, tt}, g), a))
    case Slot.fn{Nt.Side.tree{}} Ob.Tables{_, _, _, _} Ob.Tables{tl, tc, tv, tt}:
      Nu.fn(Nt.Side.tree{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, Slot.owns(Slot.fn{Nt.Side.tree{}}, Ob.Tables{tl, tc, tv, tt}, o), Tb.sub.at(u, tt, p, k, Slot.sub(Slot.fn{Nt.Side.tree{}}, Slot.set(Slot.fn{Nt.Side.tree{}}, u, tb), Ob.Tables{tl, tc, tv, tt}, g), a))

def Slot.bck.of(+sl: Slot, a: Ob.Added, +tb: Ob.Tables, +k: Tb.Key(), +y: Nat, f0: Ob.Place -> Ob.Part, +m: Nat, +w9: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +s: Bs(),
  h: Tb.Added(Slot.get(sl, tb), k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Slot.set(sl, x, tb), f0), m, w9, ps, z)), tf), o: Owns(tf),
  mk_e: @+p: Ob.Place -> {Slot.val(sl, p, y, n, tf) == Slot.want(sl, k, y, n) : U32} -> {Part.bytes(f0(p), Nu.Rows(n, tf), r) == s : Bs()},
  mk_f: @+p: Ob.Place -> {Nat.add(Ob.Part.size(f0(p)), F.len(r)) == F.len(s) : Nat}) ->
  Bck(Ob.Out{m, w9, ps, z, tb}, Ob.Out.part(Ob.Added.named(a, x => Slot.set(sl, x, tb), f0), m, w9, ps, z), n, tf, r, s):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h; (_, ha) = h2
      part.bck(m, w9, ps, z, tb, Slot.set(sl, u, tb), f0(p), n, tf, r, s, mk_e(p, Slot.num(sl, p, u, tb, k, y, n, tf, ha, g, o)), mk_f(p))

def slot.bck(+sl: Slot, +k: Tb.Key(), +y: Nat, f0: Ob.Place -> Ob.Part, o: Ob.Out, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +s: Bs(),
  +w: Owns(Ot.tabs(o)), +h: Owns(tf), g: Subs(Ot.tabs(Slot.out(sl, k, f0, o)), tf),
  mk_e: @+p: Ob.Place -> {Slot.val(sl, p, y, n, tf) == Slot.want(sl, k, y, n) : U32} -> {Part.bytes(f0(p), Nu.Rows(n, tf), r) == s : Bs()},
  mk_f: @+p: Ob.Place -> {Nat.add(Ob.Part.size(f0(p)), F.len(r)) == F.len(s) : Nat}) -> Bck(o, Slot.out(sl, k, f0, o), n, tf, r, s):
  match o:
    case Ob.Out{+m, +w9, +ps, +z, +tb}:
      +eq = slot.out.eq(sl, k, f0, Ob.Out{m, w9, ps, z, tb})
      %Equal.sym(Ob.Out, Slot.out(sl, k, f0, Ob.Out{m, w9, ps, z, tb}), Slot.out.step(sl, k, f0, Ob.Out{m, w9, ps, z, tb}), eq) : Bck(Ob.Out{m, w9, ps, z, tb}, _, n, tf, r, s)
      Slot.bck.of(sl, Ob.Table.add(k, Slot.get(sl, tb)), tb, k, y, f0, m, w9, ps, z, n, tf, r, s, Tb.add(Slot.get(sl, tb), k, Slot.owns(sl, tb, w)), (%eq : Subs(Ot.tabs(_), tf); g : Subs(Ot.tabs(Slot.out.step(sl, k, f0, Ob.Out{m, w9, ps, z, tb})), tf)), h, mk_e, mk_f)

# Tokens
# ------

def tok.fwd(t: Tk.Tok, +o: Ob.Out, +w: Owns(Ot.tabs(o))) -> Fwd(o, Tk.Tok.out(t, o)):
  match t:
    case Tk.Tok.byte{+b}: fwd.wr(o, Ob.Out.byte(b, o), Nu.Nums.none(), Ot.tabs(o), Nil{}, U321.Put(b, Nil{}), w, Ot.byte(b, o, Nu.Nums.none(), Ot.tabs(o), Nil{}))
    case Tk.Tok.uleb{+x}: fwd.wr(o, Ob.Out.uleb(x, o), Nu.Nums.none(), Ot.tabs(o), Nil{}, L.Uleb(x, Nil{}), w, Ot.uleb.go(5n, x, o, Nu.Nums.none(), Ot.tabs(o), Nil{}))
    case Tk.Tok.sleb{+hi, +lo}: fwd.wr(o, Ob.Out.sleb(hi, lo, o), Nu.Nums.none(), Ot.tabs(o), Nil{}, L.Sleb(hi, lo, Nil{}), w, Ot.sleb.go(10n, hi, lo, o, Nu.Nums.none(), Ot.tabs(o), Nil{}))
    case Tk.Tok.high{+hi}: fwd.wr(o, Ob.Out.high(hi, o), Nu.Nums.none(), Ot.tabs(o), Nil{}, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Nil{})), w, Ot.high(hi, o, Nu.Nums.none(), Ot.tabs(o), Nil{}))
    case Tk.Tok.kind{+k}: slot.fwd(Slot.lab{}, k, p => Ob.Part.kind{p}, o, w)
    case Tk.Tok.kind_low{+k}: slot.fwd(Slot.lab{}, k, p => Ob.Part.kind_low{p}, o, w)
    case Tk.Tok.ctor{+k, +flags, +lo}: slot.fwd(Slot.lab{}, k, p => Ob.Part.ctor{p, flags, lo}, o, w)
    case Tk.Tok.fn{+sd, +k, +y}: slot.fwd(Slot.fn{sd}, k, p => Ob.Part.fn{sd, p, y}, o, w)
    case Tk.Tok.fn_low{+sd, +k, +y}: slot.fwd(Slot.fn{sd}, k, p => Ob.Part.fn_low{sd, p, y}, o, w)

def tok.bck(t: Tk.Tok, +o: Ob.Out, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +w: Owns(Ot.tabs(o)), +h: Owns(tf), +g: Subs(Ot.tabs(Tk.Tok.out(t, o)), tf)) -> Bck(o, Tk.Tok.out(t, o), n, tf, r, Tk.Tok.bytes(t, n, r)):
  match t:
    case Tk.Tok.byte{+b}: bck.wr(o, Ob.Out.byte(b, o), n, tf, r, U321.Put(b, r), Ot.byte(b, o, n, tf, r))
    case Tk.Tok.uleb{+x}: bck.wr(o, Ob.Out.uleb(x, o), n, tf, r, L.Uleb(x, r), Ot.uleb.go(5n, x, o, n, tf, r))
    case Tk.Tok.sleb{+hi, +lo}: bck.wr(o, Ob.Out.sleb(hi, lo, o), n, tf, r, L.Sleb(hi, lo, r), Ot.sleb.go(10n, hi, lo, o, n, tf, r))
    case Tk.Tok.high{+hi}: bck.wr(o, Ob.Out.high(hi, o), n, tf, r, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r)), Ot.high(hi, o, n, tf, r))
    case Tk.Tok.kind{+k}:
      slot.bck(Slot.lab{}, k, 0n, p => Ob.Part.kind{p}, o, n, tf, r, Fx.Four(Nu.Lab(n, k), r), w, h, g,
        +p => eq => Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.kind(p, Nu.Rows(n, tf)), Nu.Lab(n, k), eq), +_ => {==})
    case Tk.Tok.kind_low{+k}:
      slot.bck(Slot.lab{}, k, 0n, p => Ob.Part.kind_low{p}, o, n, tf, r, Fx.Low4(Nu.Lab(n, k), r), w, h, g,
        +p => eq => Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.kind(p, Nu.Rows(n, tf)), Nu.Lab(n, k), eq), +_ => {==})
    case Tk.Tok.ctor{+k, +flags, +lo}:
      slot.bck(Slot.lab{}, k, 0n, p => Ob.Part.ctor{p, flags, lo}, o, n, tf, r, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), r), w, h, g,
        +p => eq => Equal.cong(U32, Bs(), x => Fx.Ten(9n, Em.Hi(x, flags), lo, U32.is_ge(Em.Hi(x, flags), 2147483648), r), Ob.Rows.kind(p, Nu.Rows(n, tf)), Nu.Lab(n, k), eq), +_ => {==})
    case Tk.Tok.fn{+sd, +k, +y}:
      slot.bck(Slot.fn{sd}, k, y, p => Ob.Part.fn{sd, p, y}, o, n, tf, r, Fx.Four(Nu.Fun(n, sd, k, y), r), w, h, g,
        +p => eq => Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.fn(sd, p, y, Nu.Rows(n, tf)), Nu.Fun(n, sd, k, y), eq), +_ => {==})
    case Tk.Tok.fn_low{+sd, +k, +y}:
      slot.bck(Slot.fn{sd}, k, y, p => Ob.Part.fn_low{sd, p, y}, o, n, tf, r, Fx.Low4(Nu.Fun(n, sd, k, y), r), w, h, g,
        +p => eq => Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.fn(sd, p, y, Nu.Rows(n, tf)), Nu.Fun(n, sd, k, y), eq), +_ => {==})

# Lists of tokens
# ---------------

def fwd.trans(+a: Ob.Out, +b: Ob.Out, +c: Ob.Out, p: Fwd(a, b), q: Fwd(b, c)) -> Fwd(a, c):
  (_, s) = p
  (w, r) = q
  (w, subs.trans(Ot.tabs(a), Ot.tabs(b), Ot.tabs(c), s, r))

def bck.trans(-a: Ob.Out, -b: Ob.Out, -c: Ob.Out, -n: Nu.Nums, -t: Ob.Tables, -r: Bs(), -s: Bs(), -u: Bs(), p: Bck(b, c, n, t, r, s), q: Bck(a, b, n, t, s, u)) -> Bck(a, c, n, t, r, u):
  (e2, e3) = p
  (d2, d3) = q
  (Equal.trans(Bs(), Ot.Bytes(c, n, t, r), Ot.Bytes(b, n, t, s), Ot.Bytes(a, n, t, u), e2, d2), Equal.trans(Nat, Nat.add(Ot.size(c), F.len(r)), Nat.add(Ot.size(b), F.len(s)), Nat.add(Ot.size(a), F.len(u)), e3, d3))

def fwd.own(-a: Ob.Out, -b: Ob.Out, p: Fwd(a, b)) -> Owns(Ot.tabs(b)):
  (w, _) = p
  w

def fwd.sub(-a: Ob.Out, -b: Ob.Out, p: Fwd(a, b)) -> Subs(Ot.tabs(a), Ot.tabs(b)):
  (_, s) = p
  s

def toks.fwd(ts: List<&2, Tk.Tok>, +o: Ob.Out, +w: Owns(Ot.tabs(o))) -> Fwd(o, Tk.Toks.out(ts, o)):
  match ts:
    case Nil{}: (w, subs.refl(Ot.tabs(o)))
    case Con{+t, +rest}:
      +o1 = Tk.Tok.out(t, o)
      fwd.trans(o, o1, Tk.Toks.out(rest, o1), tok.fwd(t, o, w), toks.fwd(rest, o1, fwd.own(o, o1, tok.fwd(t, o, w))))

# tf: the tables of the whole object
def toks.bck(ts: List<&2, Tk.Tok>, +o: Ob.Out, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +w: Owns(Ot.tabs(o)), +h: Owns(tf), +g: Subs(Ot.tabs(Tk.Toks.out(ts, o)), tf)) -> Bck(o, Tk.Toks.out(ts, o), n, tf, r, Tk.Toks.bytes(ts, n, r)):
  match ts:
    case Nil{}: ({==}, {==})
    case Con{+t, +rest}:
      +o1 = Tk.Tok.out(t, o)
      +w1 = fwd.own(o, o1, tok.fwd(t, o, w))
      +s = Tk.Toks.bytes(rest, n, r)
      bck.trans(o, o1, Tk.Toks.out(rest, o1), n, tf, r, s, Tk.Tok.bytes(t, n, s), toks.bck(rest, o1, n, tf, r, w1, h, g),
        tok.bck(t, o, n, tf, s, w, h, subs.trans(Ot.tabs(o1), Ot.tabs(Tk.Toks.out(rest, o1)), tf, fwd.sub(o1, Tk.Toks.out(rest, o1), toks.fwd(rest, o1, w1)), g)))
