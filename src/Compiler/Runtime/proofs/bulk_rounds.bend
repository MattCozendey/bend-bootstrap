# The rounds that a mark has left
# ===============================
#
# The mark of Rt.scan and Rt.slide can stop behind any round, and the plain code of the function can make some of them. So from each place on the way the heap is still right for the mark, and the mark ends at the same words.
#
# FACT right.mid: where a scan that comes to its end in k steps is, the test of the mark holds, in each memory with room for that end, and the mark leaves the same words.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./scan_steps.bend as S
import ./bulk_mark.bend as Bm
import ./bulk_mark_is.bend as Bi
import ./bulk_kept.bend as Bk

# A scan at its end stays there
# -----------------------------

def rest(j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +z: Bi.No(S.Pass.more(s))) -> {S.Pass.steps(j, s, lo, hi) == s : S.Pass}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Bool, S.Pass.more(s), False{}, z) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) == s : S.Pass}
      {==}

def rest.fine(j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +z: Bi.No(S.Pass.more(s))) -> S.Fine(j, s, lo, hi, end):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      %Equal.sym(Bool, S.Pass.more(s), False{}, z) : S.If(_, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end)))
      Unit{}

def sat.if(b: Bool, +p: Nat, +j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, h: Bi.No(S.Pass.more(Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s))),
  ih: Bi.No(S.Pass.more(S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi))) -> {S.Pass.steps(Nat.add(p, j), S.Pass.step(s, lo, hi), lo, hi) == S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi) : S.Pass}) ->
  {Bool.pick(S.Pass, b, S.Pass.steps(Nat.add(p, j), S.Pass.step(s, lo, hi), lo, hi), s) == Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) : S.Pass}:
  match b:
    case True{}:
      ih(h)
    case False{}:
      {==}

def sat.add(k: Nat, +j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, h: Bi.No(S.Pass.more(S.Pass.steps(k, s, lo, hi)))) -> {S.Pass.steps(Nat.add(k, j), s, lo, hi) == S.Pass.steps(k, s, lo, hi) : S.Pass}:
  match k:
    case 0n:
      rest(j, s, lo, hi, h)
    case 1n+(+p):
      sat.if(S.Pass.more(s), p, j, s, lo, hi, h, g => sat.add(p, j, S.Pass.step(s, lo, hi), lo, hi, g))

def sat.fine.if(b: Bool, +p: Nat, +j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Bi.No(S.Pass.more(Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s))), f: S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end))),
  ih: Bi.No(S.Pass.more(S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi))) -> S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end) -> S.Fine(Nat.add(p, j), S.Pass.step(s, lo, hi), lo, hi, end)) ->
  S.If(b, Sp.And(S.Pass.fine(s, lo, hi, end), S.Fine(Nat.add(p, j), S.Pass.step(s, lo, hi), lo, hi, end))):
  match b f:
    case True{} Tuple{f1, f2}:
      (f1, ih(h)(f2))
    case False{} _:
      Unit{}

def sat.fine(k: Nat, +j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Bi.No(S.Pass.more(S.Pass.steps(k, s, lo, hi))), f: S.Fine(k, s, lo, hi, end)) -> S.Fine(Nat.add(k, j), s, lo, hi, end):
  match k:
    case 0n:
      rest.fine(j, s, lo, hi, end, h)
    case 1n+(+p):
      sat.fine.if(S.Pass.more(s), p, j, s, lo, hi, end, h, f, g => f1 => sat.fine(p, j, S.Pass.step(s, lo, hi), lo, hi, end, g, f1))

# LEMMA: more steps change nothing
def sat(+k: Nat, +n: Nat, +le: Sp.Le(k, n), +s: S.Pass, +lo: Nat, +hi: Nat, h: Bi.No(S.Pass.more(S.Pass.steps(k, s, lo, hi)))) -> {S.Pass.steps(n, s, lo, hi) == S.Pass.steps(k, s, lo, hi) : S.Pass}:
  %K.le.sub(k, n, le) : {S.Pass.steps(_, s, lo, hi) == S.Pass.steps(k, s, lo, hi) : S.Pass}
  sat.add(k, Nat.sub(n, k), s, lo, hi, h)

# a scan that passes the test with fewer steps and less room
def ok(+k: Nat, +n: Nat, +le: Sp.Le(k, n), +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +cap: Nat, +h: Bi.No(S.Pass.more(S.Pass.steps(k, s, lo, hi))), +f: S.Fine(k, s, lo, hi, end), +l: Sp.Le(Bm.Pass.top(S.Pass.steps(k, s, lo, hi)), cap)) -> Bi.Yes(Bm.Steps.ok(n, s, lo, hi, cap)):
  +e = sat(k, n, le, s, lo, hi, h)
  +f2 = {(%K.le.sub(k, n, le) : S.Fine(_, s, lo, hi, cap); sat.fine(k, Nat.sub(n, k), s, lo, hi, cap, h, Bk.steps.cap(k, s, lo, hi, end, cap, f, l))) : S.Fine(n, s, lo, hi, cap)}
  Bi.steps.of(n, s, lo, hi, cap, f2, (%Equal.sym(S.Pass, S.Pass.steps(n, s, lo, hi), S.Pass.steps(k, s, lo, hi), e) : Bi.No(S.Pass.more(_)); h))

def many(+a: Nat, +b: Nat, +l: Sp.Le(a, b)) -> Sp.Le(Bm.Many(a), Bm.Many(b)):
  K.le.trans(Nat.add(a, a), Nat.add(a, b), Nat.add(b, b), K.le.mono(a, a, b, l), (%K.add.comm(b, a) : Sp.Le(_, Nat.add(b, b)); K.le.mono(b, a, b, l)))

# FACT
def right.mid(+m: S.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +k: Nat, +end: Nat, +e: S.Pass, +l2: Sp.Le(2n, lo), +lh: Sp.Le(lo, hi), +hx: Sp.Le(hi, x), +xt: Sp.Le(x, t), +te: Sp.Le(t, end), +le: Sp.Le(k, Bm.Many(end)), +cap: Nat, +es: {S.Pass.steps(k, S.Pass{m, t, x, False{}}, lo, hi) == e : S.Pass}, +z: Bi.No(S.Pass.more(e)), +f: S.Fine(k, S.Pass{m, t, x, False{}}, lo, hi, cap), +ce: Sp.Le(Bm.Pass.top(e), end)) ->
  Sp.And(Bi.Yes(Bm.Scan.right(m, lo, hi, x, t, end)), {S.Pass.steps(Bm.Many(end), S.Pass{m, t, x, False{}}, lo, hi) == e : S.Pass}):
  +s = {S.Pass{m, t, x, False{}} : S.Pass}
  +z2 = {(%Equal.sym(S.Pass, S.Pass.steps(k, s, lo, hi), e, es) : Bi.No(S.Pass.more(_)); z) : Bi.No(S.Pass.more(S.Pass.steps(k, s, lo, hi)))}
  +c2 = {(%Equal.sym(S.Pass, S.Pass.steps(k, s, lo, hi), e, es) : Sp.Le(Bm.Pass.top(_), end); ce) : Sp.Le(Bm.Pass.top(S.Pass.steps(k, s, lo, hi)), end)}
  +o = ok(k, Bm.Many(end), le, s, lo, hi, cap, end, z2, f, c2)
  (K.and.i(Nat.is_le(2n, lo) && Nat.is_le(lo, hi), (Nat.is_le(hi, x) && Nat.is_le(x, t)) && (Nat.is_le(t, end) && Bm.Steps.ok(Bm.Many(end), s, lo, hi, end)), K.and.i(Nat.is_le(2n, lo), Nat.is_le(lo, hi), l2, lh),
    K.and.i(Nat.is_le(hi, x) && Nat.is_le(x, t), Nat.is_le(t, end) && Bm.Steps.ok(Bm.Many(end), s, lo, hi, end), K.and.i(Nat.is_le(hi, x), Nat.is_le(x, t), hx, xt), K.and.i(Nat.is_le(t, end), Bm.Steps.ok(Bm.Many(end), s, lo, hi, end), te, o))),
   Equal.trans(S.Pass, S.Pass.steps(Bm.Many(end), s, lo, hi), S.Pass.steps(k, s, lo, hi), e, sat(k, Bm.Many(end), le, s, lo, hi, z2), es))
