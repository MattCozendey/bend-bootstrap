# Link: the parts of a code that have a name
# ==========================================
#
# The tables of an object grow while Object writes a code (toks.fwd). With the tables
# of the whole object, the linker writes for the tokens of the code the bytes that they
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
      (pl, pr) = p
      (pc, ps) = pr
      (pv, pt) = ps
      (ql, qr) = q
      (qc, qs) = qr
      (qv, qt) = qs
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
    case Ob.Part.byte{b}:
      U321.Put(b, r)
    case Ob.Part.two{+w}:
      U321.Put(w, U321.Put(U32.shrn(w, 8n), r))
    case Ob.Part.three{+w}:
      U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, 16n), r)))
    case Ob.Part.half{a, b, c, d}:
      Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))
    case Ob.Part.pair{a, b}:
      Ob.Four(b, Ob.Four(a, r))
    case Ob.Part.four{w}:
      Ob.Four(w, r)
    case Ob.Part.eight{a, b, c, d, e, f, g, h}:
      Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))))))
    case Ob.Part.fn{s, q, u}:
      Fx.Four(Ob.Rows.fn(s, q, u, t), r)
    case Ob.Part.kind{q}:
      Fx.Four(Ob.Rows.kind(q, t), r)
    case Ob.Part.fn_low{s, q, u}:
      Fx.Low4(Ob.Rows.fn(s, q, u, t), r)
    case Ob.Part.kind_low{q}:
      Fx.Low4(Ob.Rows.kind(q, t), r)
    case Ob.Part.ctor{q, flags, lo}:
      +hi = Em.Hi(Ob.Rows.kind(q, t), flags)
      Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

def leb10(k: Nat, +hi: U32, +lo: U32, b: Bool, +r: Bs()) -> {Ob.Leb10(k, hi, lo, b, r) == Fx.Ten(k, hi, lo, b, r) : Bs()}:
  match k b:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n++p +c:
      Equal.cong(Bs(), Bs(), x => U321.Put(Lb.Leb.more(lo), x), Ob.Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r), Fx.Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r), leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), c, r))

def link.con(p: Ob.Part, -ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) -> {Ob.Parts.bytes(Con{p, ps}, t, r) == Ob.Parts.bytes(ps, t, Part.bytes(p, t, r)) : Bs()}:
  match p:
    case Ob.Part.byte{_}:
      {==}
    case Ob.Part.four{_}:
      {==}
    case Ob.Part.eight{_, _, _, _, _, _, _, _}:
      {==}
    case Ob.Part.two{_}:
      {==}
    case Ob.Part.three{_}:
      {==}
    case Ob.Part.half{_, _, _, _}:
      {==}
    case Ob.Part.pair{_, _}:
      {==}
    case Ob.Part.fn{_, _, _}:
      {==}
    case Ob.Part.kind{_}:
      {==}
    case Ob.Part.fn_low{_, _, _}:
      {==}
    case Ob.Part.kind_low{_}:
      {==}
    case Ob.Part.ctor{+q, +flags, +lo}:
      +hi = Em.Hi(Ob.Rows.kind(q, t), flags)
      Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(ps, t, x), Ob.Leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r), Fx.Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), r), leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r))

# the parts that wait
def wait.con(m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +p: Ob.Part, +t: Ob.Rows, +r: Bs()) -> {Ob.Parts.bytes(Con{p, Ob.Wait.parts(m, w, ps)}, t, r) == Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), t, Part.bytes(p, t, r)) : Bs()}:
  link.con(p, Ob.Wait.parts(m, w, ps), t, r)

def swap(+c: Nat, +z: Nat, +m: Nat) -> {Nat.add(Nat.add(c, z), m) == Nat.add(z, Nat.add(c, m)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, z), m), Nat.add(c, Nat.add(z, m)), Nat.add(z, Nat.add(c, m)), K.add.assoc(c, z, m), K.add.swap(z, c, m))

def label.fwd(a: Ob.Added, -t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, o1: Tb.Fine(cs), o2: Tb.Fine(vs), o3: Tb.Fine(ts), h: Tb.Added(t0, k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{t0, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, f0), m, w, ps, z)):
  match a:
    case Ob.Added{_, _}:
      (f, r) = h
      (s, _) = r
      ((f, (o1, (o2, o3))), (s, (Tb.sub.refl(cs), (Tb.sub.refl(vs), Tb.sub.refl(ts)))))

# the number of the name at its place
def label.num(+p: Ob.Place, +u: Tb.Tab(), -cs: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), +k: Tb.Key(), +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>},
  g: Subs(Ob.Tables{u, cs, vs, ts}, Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) -> {Ob.Rows.kind(p, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Lab(n, k) : U32}:
  (x, _) = g
  (d, _) = o
  Nu.kind(p, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tl, p, k, x, a))

def call.fwd(a: Ob.Added, -t0: Tb.Tab(), +ls: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, o0: Tb.Fine(ls), o2: Tb.Fine(vs), o3: Tb.Fine(ts), h: Tb.Added(t0, k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{ls, t0, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, f0), m, w, ps, z)):
  match a:
    case Ob.Added{_, _}:
      (f, r) = h
      (s, _) = r
      ((o0, (f, (o2, o3))), (Tb.sub.refl(ls), (s, (Tb.sub.refl(vs), Tb.sub.refl(ts)))))

# the number of the name at its place
def call.num(+p: Ob.Place, +u: Tb.Tab(), -ls: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>},
  g: Subs(Ob.Tables{ls, u, vs, ts}, Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) -> {Ob.Rows.fn(Nt.Side.call{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Fun(n, Nt.Side.call{}, k, y) : U32}:
  (_, g2) = g
  (x, _) = g2
  (_, d2) = o
  (d, _) = d2
  Nu.fn(Nt.Side.call{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tc, p, k, x, a))

def value.fwd(a: Ob.Added, -t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +ts: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, o0: Tb.Fine(ls), o1: Tb.Fine(cs), o3: Tb.Fine(ts), h: Tb.Added(t0, k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, t0, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, f0), m, w, ps, z)):
  match a:
    case Ob.Added{_, _}:
      (f, r) = h
      (s, _) = r
      ((o0, (o1, (f, o3))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (s, Tb.sub.refl(ts)))))

# the number of the name at its place
def value.num(+p: Ob.Place, +u: Tb.Tab(), -ls: Tb.Tab(), -cs: Tb.Tab(), -ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>},
  g: Subs(Ob.Tables{ls, cs, u, ts}, Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) -> {Ob.Rows.fn(Nt.Side.value{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Fun(n, Nt.Side.value{}, k, y) : U32}:
  (_, g2) = g
  (_, g3) = g2
  (x, _) = g3
  (_, d2) = o
  (_, d3) = d2
  (d, _) = d3
  Nu.fn(Nt.Side.value{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tv, p, k, x, a))

def tree.fwd(a: Ob.Added, -t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), -k: Tb.Key(), -f0: Ob.Place -> Ob.Part, -m: Nat, -w: U32, -ps: List<&2, Ob.Part>, -z: Nat, o0: Tb.Fine(ls), o1: Tb.Fine(cs), o2: Tb.Fine(vs), h: Tb.Added(t0, k, a)) ->
  Fwd(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, vs, t0}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, f0), m, w, ps, z)):
  match a:
    case Ob.Added{_, _}:
      (f, r) = h
      (s, _) = r
      ((o0, (o1, (o2, f))), (Tb.sub.refl(ls), (Tb.sub.refl(cs), (Tb.sub.refl(vs), s))))

# the number of the name at its place
def tree.num(+p: Ob.Place, +u: Tb.Tab(), -ls: Tb.Tab(), -cs: Tb.Tab(), -vs: Tb.Tab(), +k: Tb.Key(), +y: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), a: {Tb.at(u, p) == Some{k} : Maybe<&2, Tb.Key()>},
  g: Subs(Ob.Tables{ls, cs, vs, u}, Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) -> {Ob.Rows.fn(Nt.Side.tree{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})) == Nu.Fun(n, Nt.Side.tree{}, k, y) : U32}:
  (_, g2) = g
  (_, g3) = g2
  (_, x) = g3
  (_, d2) = o
  (_, d3) = d2
  (_, d) = d3
  Nu.fn(Nt.Side.tree{}, p, y, k, n, Ob.Tables{tl, tc, tv, tt}, d, Tb.sub.at(u, tt, p, k, x, a))

# One part with a name
# --------------------

# after the parts that wait, the part q, which gives the bytes that turn r into s
def part.bck(+m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, -tb: Ob.Tables, -tb2: Ob.Tables, +q: Ob.Part, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), +s: Bs(), e: {Part.bytes(q, Nu.Rows(n, t), r) == s : Bs()}, f: {Nat.add(Ob.Part.size(q), F.len(r)) == F.len(s) : Nat}) ->
  Bck(Ob.Out{m, w, ps, z, tb}, Ob.Out{0n, 0, Con{q, Ob.Wait.parts(m, w, ps)}, Nat.add(Ob.Part.size(q), z), tb2}, n, t, r, s):
  (Equal.trans(Bs(), Ob.Parts.bytes(Con{q, Ob.Wait.parts(m, w, ps)}, Nu.Rows(n, t), r), Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), Part.bytes(q, Nu.Rows(n, t), r)), Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), s),
      wait.con(m, w, ps, q, Nu.Rows(n, t), r), Equal.cong(Bs(), Bs(), x => Ob.Parts.bytes(Ob.Wait.parts(m, w, ps), Nu.Rows(n, t), x), Part.bytes(q, Nu.Rows(n, t), r), s, e)),
    Equal.trans(Nat, Nat.add(Nat.add(Ob.Part.size(q), z), F.len(r)), Nat.add(z, Nat.add(Ob.Part.size(q), F.len(r))), Nat.add(z, F.len(s)), swap(Ob.Part.size(q), z, F.len(r)), Equal.cong(Nat, Nat, x => Nat.add(z, x), Nat.add(Ob.Part.size(q), F.len(r)), F.len(s), f)))

def kind.bck(a: Ob.Added, +t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.kind{p}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{t0, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.kind{p}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Lab(n, k), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{t0, cs, vs, ts}, Ob.Tables{u, cs, vs, ts}, Ob.Part.kind{p}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Lab(n, k), r),
        Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.kind(p, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Lab(n, k), label.num(p, u, cs, vs, ts, k, n, tl, tc, tv, tt, ha, g, o)), {==})

def kind_low.bck(a: Ob.Added, +t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.kind_low{p}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{t0, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.kind_low{p}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Lab(n, k), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{t0, cs, vs, ts}, Ob.Tables{u, cs, vs, ts}, Ob.Part.kind_low{p}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Lab(n, k), r),
        Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.kind(p, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Lab(n, k), label.num(p, u, cs, vs, ts, k, n, tl, tc, tv, tt, ha, g, o)), {==})

def ctor.bck(a: Ob.Added, +t0: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +flags: U32, +lo: U32, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.ctor{p, flags, lo}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{t0, cs, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{x, cs, vs, ts}, p => Ob.Part.ctor{p, flags, lo}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{t0, cs, vs, ts}, Ob.Tables{u, cs, vs, ts}, Ob.Part.ctor{p, flags, lo}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Ten(9n, Em.Hi(Nu.Lab(n, k), flags), lo, U32.is_ge(Em.Hi(Nu.Lab(n, k), flags), 2147483648), r),
        Equal.cong(U32, Bs(), x => Fx.Ten(9n, Em.Hi(x, flags), lo, U32.is_ge(Em.Hi(x, flags), 2147483648), r), Ob.Rows.kind(p, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Lab(n, k), label.num(p, u, cs, vs, ts, k, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_call.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, p => Ob.Part.fn{Nt.Side.call{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, t0, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, p => Ob.Part.fn{Nt.Side.call{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.call{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, t0, vs, ts}, Ob.Tables{ls, u, vs, ts}, Ob.Part.fn{Nt.Side.call{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.call{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.fn(Nt.Side.call{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.call{}, k, y), call.num(p, u, ls, vs, ts, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_low_call.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +vs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, p => Ob.Part.fn_low{Nt.Side.call{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, t0, vs, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, x, vs, ts}, p => Ob.Part.fn_low{Nt.Side.call{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.call{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, t0, vs, ts}, Ob.Tables{ls, u, vs, ts}, Ob.Part.fn_low{Nt.Side.call{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.call{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.fn(Nt.Side.call{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.call{}, k, y), call.num(p, u, ls, vs, ts, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_value.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, p => Ob.Part.fn{Nt.Side.value{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, t0, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, p => Ob.Part.fn{Nt.Side.value{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.value{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, cs, t0, ts}, Ob.Tables{ls, cs, u, ts}, Ob.Part.fn{Nt.Side.value{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.value{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.fn(Nt.Side.value{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.value{}, k, y), value.num(p, u, ls, cs, ts, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_low_value.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +ts: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, p => Ob.Part.fn_low{Nt.Side.value{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, t0, ts}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, x, ts}, p => Ob.Part.fn_low{Nt.Side.value{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.value{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, cs, t0, ts}, Ob.Tables{ls, cs, u, ts}, Ob.Part.fn_low{Nt.Side.value{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.value{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.fn(Nt.Side.value{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.value{}, k, y), value.num(p, u, ls, cs, ts, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_tree.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, p => Ob.Part.fn{Nt.Side.tree{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, vs, t0}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, p => Ob.Part.fn{Nt.Side.tree{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.tree{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, cs, vs, t0}, Ob.Tables{ls, cs, vs, u}, Ob.Part.fn{Nt.Side.tree{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Four(Nu.Fun(n, Nt.Side.tree{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Four(x, r), Ob.Rows.fn(Nt.Side.tree{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.tree{}, k, y), tree.num(p, u, ls, cs, vs, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

def fn_low_tree.bck(a: Ob.Added, +t0: Tb.Tab(), +ls: Tb.Tab(), +cs: Tb.Tab(), +vs: Tb.Tab(), +k: Tb.Key(), +y: Nat, +m: Nat, +w: U32, +ps: List<&2, Ob.Part>, +z: Nat, +n: Nu.Nums, +tl: Tb.Tab(), +tc: Tb.Tab(), +tv: Tb.Tab(), +tt: Tb.Tab(), +r: Bs(), h: Tb.Added(t0, k, a),
  g: Subs(Ot.tabs(Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, p => Ob.Part.fn_low{Nt.Side.tree{}, p, y}), m, w, ps, z)), Ob.Tables{tl, tc, tv, tt}), o: Owns(Ob.Tables{tl, tc, tv, tt})) ->
  Bck(Ob.Out{m, w, ps, z, Ob.Tables{ls, cs, vs, t0}}, Ob.Out.part(Ob.Added.named(a, x => Ob.Tables{ls, cs, vs, x}, p => Ob.Part.fn_low{Nt.Side.tree{}, p, y}), m, w, ps, z), n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.tree{}, k, y), r)):
  match a:
    case Ob.Added{+u, +p}:
      (_, h2) = h
      (_, ha) = h2
      part.bck(m, w, ps, z, Ob.Tables{ls, cs, vs, t0}, Ob.Tables{ls, cs, vs, u}, Ob.Part.fn_low{Nt.Side.tree{}, p, y}, n, Ob.Tables{tl, tc, tv, tt}, r, Fx.Low4(Nu.Fun(n, Nt.Side.tree{}, k, y), r),
        Equal.cong(U32, Bs(), x => Fx.Low4(x, r), Ob.Rows.fn(Nt.Side.tree{}, p, y, Nu.Rows(n, Ob.Tables{tl, tc, tv, tt})), Nu.Fun(n, Nt.Side.tree{}, k, y), tree.num(p, u, ls, cs, vs, k, y, n, tl, tc, tv, tt, ha, g, o)), {==})

# Tokens
# ------

def tok.fwd(t: Tk.Tok, +o: Ob.Out, +w: Owns(Ot.tabs(o))) -> Fwd(o, Tk.Tok.out(t, o)):
  match t o:
    case Tk.Tok.byte{+b} +o0:
      fwd.wr(o0, Ob.Out.byte(b, o0), Nu.Nums.none(), Ot.tabs(o0), Nil{}, U321.Put(b, Nil{}), w, Ot.byte(b, o0, Nu.Nums.none(), Ot.tabs(o0), Nil{}))
    case Tk.Tok.uleb{+x} +o0:
      fwd.wr(o0, Ob.Out.uleb(x, o0), Nu.Nums.none(), Ot.tabs(o0), Nil{}, L.Uleb(x, Nil{}), w, Ot.uleb.go(5n, x, o0, Nu.Nums.none(), Ot.tabs(o0), Nil{}))
    case Tk.Tok.sleb{+hi, +lo} +o0:
      fwd.wr(o0, Ob.Out.sleb(hi, lo, o0), Nu.Nums.none(), Ot.tabs(o0), Nil{}, L.Sleb(hi, lo, Nil{}), w, Ot.sleb.go(10n, hi, lo, o0, Nu.Nums.none(), Ot.tabs(o0), Nil{}))
    case Tk.Tok.high{+hi} +o0:
      fwd.wr(o0, Ob.Out.high(hi, o0), Nu.Nums.none(), Ot.tabs(o0), Nil{}, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), Nil{})), w, Ot.high(hi, o0, Nu.Nums.none(), Ot.tabs(o0), Nil{}))
    case Tk.Tok.kind{+k} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      label.fwd(Ob.Table.add(k, ls), ls, cs, vs, ts, k, p => Ob.Part.kind{p}, m, w9, ps, z, w2, w4, w5, Tb.add(ls, k, w0))
    case Tk.Tok.kind_low{+k} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      label.fwd(Ob.Table.add(k, ls), ls, cs, vs, ts, k, p => Ob.Part.kind_low{p}, m, w9, ps, z, w2, w4, w5, Tb.add(ls, k, w0))
    case Tk.Tok.ctor{+k, +flags, +lo} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      label.fwd(Ob.Table.add(k, ls), ls, cs, vs, ts, k, p => Ob.Part.ctor{p, flags, lo}, m, w9, ps, z, w2, w4, w5, Tb.add(ls, k, w0))
    case Tk.Tok.fn{Nt.Side.call{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      call.fwd(Ob.Table.add(k, cs), cs, ls, vs, ts, k, p => Ob.Part.fn{Nt.Side.call{}, p, y}, m, w9, ps, z, w0, w4, w5, Tb.add(cs, k, w2))
    case Tk.Tok.fn_low{Nt.Side.call{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      call.fwd(Ob.Table.add(k, cs), cs, ls, vs, ts, k, p => Ob.Part.fn_low{Nt.Side.call{}, p, y}, m, w9, ps, z, w0, w4, w5, Tb.add(cs, k, w2))
    case Tk.Tok.fn{Nt.Side.value{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      value.fwd(Ob.Table.add(k, vs), vs, ls, cs, ts, k, p => Ob.Part.fn{Nt.Side.value{}, p, y}, m, w9, ps, z, w0, w2, w5, Tb.add(vs, k, w4))
    case Tk.Tok.fn_low{Nt.Side.value{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      value.fwd(Ob.Table.add(k, vs), vs, ls, cs, ts, k, p => Ob.Part.fn_low{Nt.Side.value{}, p, y}, m, w9, ps, z, w0, w2, w5, Tb.add(vs, k, w4))
    case Tk.Tok.fn{Nt.Side.tree{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      tree.fwd(Ob.Table.add(k, ts), ts, ls, cs, vs, k, p => Ob.Part.fn{Nt.Side.tree{}, p, y}, m, w9, ps, z, w0, w2, w4, Tb.add(ts, k, w5))
    case Tk.Tok.fn_low{Nt.Side.tree{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      tree.fwd(Ob.Table.add(k, ts), ts, ls, cs, vs, k, p => Ob.Part.fn_low{Nt.Side.tree{}, p, y}, m, w9, ps, z, w0, w2, w4, Tb.add(ts, k, w5))

def tok.bck(t: Tk.Tok, +o: Ob.Out, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +w: Owns(Ot.tabs(o)), +h: Owns(tf), +g: Subs(Ot.tabs(Tk.Tok.out(t, o)), tf)) -> Bck(o, Tk.Tok.out(t, o), n, tf, r, Tk.Tok.bytes(t, n, r)):
  match t o n tf:
    case Tk.Tok.byte{+b} +o0 +n0 +t0:
      bck.wr(o0, Ob.Out.byte(b, o0), n0, t0, r, U321.Put(b, r), Ot.byte(b, o0, n0, t0, r))
    case Tk.Tok.uleb{+x} +o0 +n0 +t0:
      bck.wr(o0, Ob.Out.uleb(x, o0), n0, t0, r, L.Uleb(x, r), Ot.uleb.go(5n, x, o0, n0, t0, r))
    case Tk.Tok.sleb{+hi, +lo} +o0 +n0 +t0:
      bck.wr(o0, Ob.Out.sleb(hi, lo, o0), n0, t0, r, L.Sleb(hi, lo, r), Ot.sleb.go(10n, hi, lo, o0, n0, t0, r))
    case Tk.Tok.high{+hi} +o0 +n0 +t0:
      bck.wr(o0, Ob.Out.high(hi, o0), n0, t0, r, U321.Put(128, Lb.Leb.signed.go(~Word(8n), ~By.Put, 5n, 0, U32.shrn(hi, 3n), r)), Ot.high(hi, o0, n0, t0, r))
    case Tk.Tok.kind{+k} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      kind.bck(Ob.Table.add(k, ls), ls, cs, vs, ts, k, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(ls, k, w0), g, h)
    case Tk.Tok.kind_low{+k} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      kind_low.bck(Ob.Table.add(k, ls), ls, cs, vs, ts, k, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(ls, k, w0), g, h)
    case Tk.Tok.ctor{+k, +flags, +lo} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      ctor.bck(Ob.Table.add(k, ls), ls, cs, vs, ts, k, flags, lo, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(ls, k, w0), g, h)
    case Tk.Tok.fn{Nt.Side.call{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_call.bck(Ob.Table.add(k, cs), cs, ls, vs, ts, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(cs, k, w2), g, h)
    case Tk.Tok.fn_low{Nt.Side.call{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_low_call.bck(Ob.Table.add(k, cs), cs, ls, vs, ts, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(cs, k, w2), g, h)
    case Tk.Tok.fn{Nt.Side.value{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_value.bck(Ob.Table.add(k, vs), vs, ls, cs, ts, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(vs, k, w4), g, h)
    case Tk.Tok.fn_low{Nt.Side.value{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_low_value.bck(Ob.Table.add(k, vs), vs, ls, cs, ts, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(vs, k, w4), g, h)
    case Tk.Tok.fn{Nt.Side.tree{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_tree.bck(Ob.Table.add(k, ts), ts, ls, cs, vs, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(ts, k, w5), g, h)
    case Tk.Tok.fn_low{Nt.Side.tree{}, +k, +y} Ob.Out{+m, +w9, +ps, +z, Ob.Tables{+ls, +cs, +vs, +ts}} +n0 Ob.Tables{+tl, +tc, +tv, +tt}:
      (w0, w1) = w
      (w2, w3) = w1
      (w4, w5) = w3
      fn_low_tree.bck(Ob.Table.add(k, ts), ts, ls, cs, vs, k, y, m, w9, ps, z, n0, tl, tc, tv, tt, r, Tb.add(ts, k, w5), g, h)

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
    case Nil{}:
      (w, subs.refl(Ot.tabs(o)))
    case Con{+t, +rest}:
      +o1 = Tk.Tok.out(t, o)
      fwd.trans(o, o1, Tk.Toks.out(rest, o1), tok.fwd(t, o, w), toks.fwd(rest, o1, fwd.own(o, o1, tok.fwd(t, o, w))))

# tf: the tables of the whole object
def toks.bck(ts: List<&2, Tk.Tok>, +o: Ob.Out, +n: Nu.Nums, +tf: Ob.Tables, +r: Bs(), +w: Owns(Ot.tabs(o)), +h: Owns(tf), +g: Subs(Ot.tabs(Tk.Toks.out(ts, o)), tf)) -> Bck(o, Tk.Toks.out(ts, o), n, tf, r, Tk.Toks.bytes(ts, n, r)):
  match ts:
    case Nil{}:
      ({==}, {==})
    case Con{+t, +rest}:
      +o1 = Tk.Tok.out(t, o)
      +w1 = fwd.own(o, o1, tok.fwd(t, o, w))
      +s = Tk.Toks.bytes(rest, n, r)
      bck.trans(o, o1, Tk.Toks.out(rest, o1), n, tf, r, s, Tk.Tok.bytes(t, n, s), toks.bck(rest, o1, n, tf, r, w1, h, g),
        tok.bck(t, o, n, tf, s, w, h, subs.trans(Ot.tabs(o1), Ot.tabs(Tk.Toks.out(rest, o1)), tf, fwd.sub(o1, Tk.Toks.out(rest, o1), toks.fwd(rest, o1, w1)), g)))
