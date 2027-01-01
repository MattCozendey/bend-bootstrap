# A stop in other buffers
# =======================
#
# What a stop says of the memory it says of each buffers u that have, as v has them: the registers of the machine, the links of the checkpoint, the arrays, the code, and as long a memory. ./lanes_halt_settle.bend asks for all of control: here the lane may have saved its words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_halt_settle.bend as Hz
import ./lanes_boots_host.bend as Bh
import ../../Code/impl.bend as Cd
import ../../Link/proofs/cells.bend as Ce

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Mu() -> Data:
  Maybe<&2, U32>

# The words of control
# --------------------

def Ctl(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  S.Words.both(48n, u, 0, 16n, v, 0, 16n)

def Near(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(Ctl(v, u), Gc.And(E.Links.same(Gt.Marks(), v, u, two), Gc.And(Sc.Buffer.same(u, v, 2), Gc.And(Sc.Buffer.same(u, v, 3), {W.Size(u, 1) == W.Size(v, 1) : Mu()}))))

def ctl(+v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +l: {Nat.is_lt(p, 48n) == True{} : Bool}, h: Ctl(v, u)) -> {Me.Read(u, 0, Gr.U(Nat.add(16n, p))) == Me.Read(v, 0, Gr.U(Nat.add(16n, p))) : Mu()}:
  Bh.both.at(48n, p, u, 0, 16n, v, l, h)

def has(+n: Lr.Nums, +w: Nt.Wd, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e1: {Me.Read(u, 0, Ls.At(i)) == Me.Read(v, 0, Ls.At(i)) : Mu()}, +e2: {Me.Read(u, 0, U32.add(Ls.At(i), 1)) == Me.Read(v, 0, U32.add(Ls.At(i), 1)) : Mu()}, h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, u, 0, i):
  (+lo, (+hi, (r, (a, c)))) = h
  (lo, (hi, (r, (Equal.trans(Mu(), Me.Read(u, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{lo}, e1, a), Equal.trans(Mu(), Me.Read(u, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, e2, c)))))

def holds(+i: Nat, +lo: U32, +hi: U32, +v: Mm.Buffers, +u: Mm.Buffers, +e1: {Me.Read(u, 0, Ls.At(i)) == Me.Read(v, 0, Ls.At(i)) : Mu()}, +e2: {Me.Read(u, 0, U32.add(Ls.At(i), 1)) == Me.Read(v, 0, U32.add(Ls.At(i), 1)) : Mu()}, h: W.Holds(v, 0, Ls.At(i), lo, hi)) -> W.Holds(u, 0, Ls.At(i), lo, hi):
  (a, c) = h
  (Equal.trans(Mu(), Me.Read(u, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{lo}, e1, a), Equal.trans(Mu(), Me.Read(u, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, e2, c))

def machine(+n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, +v: Mm.Buffers, +u: Mm.Buffers, +e: Ctl(v, u), h: N.Halted.regs(n, v, start, lim, base, o, z, gaps, r)) -> N.Halted.regs(n, u, start, lim, base, o, z, gaps, r):
  match r h:
    case Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next} Tuple{Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{b5, Tuple{b6, Tuple{b7, Tuple{b8, _}}}}}}}}, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      ((has(n, Nt.Wd.adr{hp}, 8n, v, u, ctl(v, u, 0n, {==}, e), ctl(v, u, 1n, {==}, e), b1), (has(n, Nt.Wd.adr{l}, 9n, v, u, ctl(v, u, 2n, {==}, e), ctl(v, u, 3n, {==}, e), b2), (has(n, from, 10n, v, u, ctl(v, u, 4n, {==}, e), ctl(v, u, 5n, {==}, e), b3), (has(n, to, 11n, v, u, ctl(v, u, 6n, {==}, e), ctl(v, u, 7n, {==}, e), b4), (has(n, Nt.Wd.adr{top}, 12n, v, u, ctl(v, u, 8n, {==}, e), ctl(v, u, 9n, {==}, e), b5), (has(n, Nt.Wd.adr{full}, 13n, v, u, ctl(v, u, 10n, {==}, e), ctl(v, u, 11n, {==}, e), b6), (has(n, Nt.Wd.adr{end}, 14n, v, u, ctl(v, u, 12n, {==}, e), ctl(v, u, 13n, {==}, e), b7), (has(n, next, 15n, v, u, ctl(v, u, 14n, {==}, e), ctl(v, u, 15n, {==}, e), b8), Unit{})))))))),
        (has(n, Nt.Wd.adr{start}, 20n, v, u, ctl(v, u, 24n, {==}, e), ctl(v, u, 25n, {==}, e), a2), (has(n, Nt.Wd.adr{o}, 21n, v, u, ctl(v, u, 26n, {==}, e), ctl(v, u, 27n, {==}, e), a3), (has(n, Nt.Wd.num{gaps}, 22n, v, u, ctl(v, u, 28n, {==}, e), ctl(v, u, 29n, {==}, e), a4), (has(n, Nt.Wd.adr{lim}, 25n, v, u, ctl(v, u, 34n, {==}, e), ctl(v, u, 35n, {==}, e), a5), (has(n, Nt.Wd.adr{base}, 27n, v, u, ctl(v, u, 38n, {==}, e), ctl(v, u, 39n, {==}, e), a6), has(n, Nt.Wd.adr{z}, 28n, v, u, ctl(v, u, 40n, {==}, e), ctl(v, u, 41n, {==}, e), a7)))))))

def counts(+w: Bool, +b: U32, +i: Nat, +p: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e1: {Me.Read(u, 0, Ls.At(i)) == Me.Read(v, 0, Ls.At(i)) : Mu()}, +e2: {Me.Read(u, 0, U32.add(Ls.At(i), 1)) == Me.Read(v, 0, U32.add(Ls.At(i), 1)) : Mu()}, +e3: {Me.Read(u, 0, Ls.At(1n+i)) == Me.Read(v, 0, Ls.At(1n+i)) : Mu()}, +e4: {Me.Read(u, 0, U32.add(Ls.At(1n+i), 1)) == Me.Read(v, 0, U32.add(Ls.At(1n+i), 1)) : Mu()}, +z: {W.Size(u, b) == W.Size(v, b) : Mu()}, h: Ls.Counts(w, v, b, i, p)) -> Ls.Counts(w, u, b, i, p):
  (+q, (a, (d, (s, (c1, c2))))) = h
  (q, (a, (d, (Equal.trans(Mu(), W.Size(u, b), W.Size(v, b), Some{U32.mul(U32.from_nat(q), 16384)}, z, s), (holds(i, Ls.Shown(w, p), 0, v, u, e1, e2, c1), holds(1n+i, Ls.Shown(w, q), 0, v, u, e3, e4, c2))))))

def arrays(+n: Lr.Nums, +m: Words(), s: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +e: Ctl(v, u), +e2: Sc.Buffer.same(u, v, 2), +es: {W.Size(u, 1) == W.Size(v, 1) : Mu()}, h: S.Arrays.at(0n, n, v, m, s)) -> S.Arrays.at(0n, n, u, m, s):
  match s h:
    case S.Space{_, _, _, _, +r, _} Tuple{Tuple{Tuple{a, c}, zo}, Tuple{+p, Tuple{d, k}}}:
      (((Hz.words(Nt.Flat.ws(Nt.Mem.get(m, 1n)), n, 2, 0n, v, u, e2, a), counts(Lr.Nums.has_host(n), 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(m, 1n)), v, u, ctl(v, u, 20n, {==}, e), ctl(v, u, 21n, {==}, e), ctl(v, u, 22n, {==}, e), ctl(v, u, 23n, {==}, e), Hz.size(2, v, u, e2), c)),
        (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), e2) : Ce.BufTreeZero(_, Nat.double(List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(m, 1n))))); zo)),
          (p, (d, counts(True{}, 1, 16n, p, v, u, ctl(v, u, 16n, {==}, e), ctl(v, u, 17n, {==}, e), ctl(v, u, 18n, {==}, e), ctl(v, u, 19n, {==}, e), es, k))))

# The checkpoint
# --------------

def ups(+v: Mm.Buffers, +u: Mm.Buffers, +e: Ctl(v, u)) -> E.Ends.up(v, u):
  +a => h => lw => (a, (holds(14n, Cd.Low8(a), 0, v, u, ctl(v, u, 12n, {==}, e), ctl(v, u, 13n, {==}, e), h), (lw, K.le.refl(a))))

def none(+a: Nat, +n: Nat) -> Hp.Spots.apart(Nil{}, a, n):
  Unit{}

def check(+g: N.Prog, +q: Ss.Fix, +m: Words(), +v: Mm.Buffers, +u: Mm.Buffers, +d: Ss.Call, +b: Nat, +e: Ctl(v, u), +lk: E.Links.same(Gt.Marks(), v, u, N.Prog.two(g)), h: N.Check.at(g, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, v, Some{d}, b)) -> N.Check.at(g, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, u, Some{d}, b):
  (_, (_, (_, +l))) = lk
  E.check(g, q, m, Nil{}, Nil{}, Nil{}, u, d, b, E.stays(g, q, m, m, v, u, d, b, Nil{}, l, ups(v, u, e), none(Rt.Layout.old(N.Prog.layout(g)), E.Below(N.Prog.layout(g), b)), none(Rt.Bottom.frame(), 2n), (Nil{}, ({==}, Unit{})), E.held(g, q, m, Nil{}, Nil{}, Nil{}, v, d, b, h)))

def room(+two: Nat, +d: Ss.Call, +v: Mm.Buffers, +u: Mm.Buffers, +b: Nat, +x: U32, +z: Nat, +l: {S.Link(u, two, G.At.class()) == S.Link(v, two, G.At.class()) : Mu()}, h: N.Halted.room(Some{d}, two, v, b, x, z)) -> N.Halted.room(Some{d}, two, u, b, x, z):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+c, Tuple{a, r}}}:
      Inr{(c, (E.link.move(v, u, two, G.At.class(), c, l, a), r))}

def mark.class(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, l: E.Links.same(Gt.Marks(), v, u, two)) -> {S.Link(u, two, G.At.class()) == S.Link(v, two, G.At.class()) : Mu()}:
  (a, _) = l
  a

def mark.last(+v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, l: E.Links.same(Gt.Marks(), v, u, two)) -> {S.Link(u, two, G.At.last()) == S.Link(v, two, G.At.last()) : Mu()}:
  (_, (_, (a, _))) = l
  a

# LEMMA
def memory(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +d: Ss.Call, +ws: Words(), +m: Words(), +v: Mm.Buffers, +u: Mm.Buffers, +ps: Spots(), +l: Near(v, u, N.Prog.two(g)), h: N.Halted.memory(g, q, c, Some{d}, ws, m, v, ps)) -> N.Halted.memory(g, q, c, Some{d}, ws, m, u, ps):
  match g l h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+ct, Tuple{+lk, Tuple{+e2, Tuple{_, +es}}}} Tuple{+shown, Tuple{+news, Tuple{+olds, Tuple{+r, Tuple{+start, Tuple{+lim, Tuple{+base, Tuple{+o, Tuple{+z, Tuple{+gaps, Tuple{+xs, Tuple{+b, Tuple{+x, Tuple{Tuple{a1, Tuple{a2, Tuple{a3, a4}}}, Tuple{t, Tuple{e1, Tuple{f2, Tuple{e3, Tuple{e4, Tuple{e5, Tuple{e6, e7}}}}}}}}}}}}}}}}}}}}}:
      (shown, (news, (olds, (r, (start, (lim, (base, (o, (z, (gaps, (xs, (b, (x, ((a1, (machine(n, start, lim, base, o, z, gaps, r, v, u, ct, a2), (arrays(n, m, S.Space{start, lim, base, o, r, S.Lay{news, olds}}, v, u, ct, e2, es, a3), a4))),
        (t, (check(N.Prog{bs, n, y, top, two, ms}, q, m, v, u, d, b, ct, lk, e1), (E.link.move(v, u, two, G.At.last(), x, mark.last(v, u, two, lk), f2), (e3, (e4, (e5, (room(two, d, v, u, b, x, z, mark.class(v, u, two, lk), e6), e7)))))))))))))))))))))
