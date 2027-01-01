# Roomy.law: the first lane shows, and the checkpoint stays
# =========================================================
# Memory.law of ./lanes_rest_memory.bend says this for a lane from 1 on, whose new places are in its old ones. The first lane may also get pages behind its memory. But its new nursery and its new old space start behind the places of the old ones (Later), and the checkpoint is before all of them.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_held.bend as He
import ./lanes_rest_past.bend as Pa
import ./lanes_rest_memory.bend as Rm
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_word.bend as Wo
import ./lanes_saved_memory.bend as Me2
import ./lanes_state.bend as S

def Lanes() -> Data:
  List<&2, S.Lane>

# the space s2 is not before s
def Later(s: S.Space, s2: S.Space) -> Data:
  match s s2:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _}:
      Gc.And(Gc.And(Gc.Alt(Gc.Le(start, start2), Gc.Le(old, start2)), Gc.Le(old, old2)), Gc.And(Gc.Le(lim, lim2), {base2 == base : Nat}))

def either(+c: Nat, +a: Nat, +o: Nat, +x: Nat, h: Gc.Alt(Gc.Le(a, x), Gc.Le(o, x)), +p: Gc.Le(c, a), +q: Gc.Le(c, o)) -> Gc.Le(c, x):
  match h:
    case Inl{l}:
      K.le.trans(c, a, x, p, l)
    case Inr{l}:
      K.le.trans(c, o, x, q, l)

def past(s: S.Space, s2: S.Space, +rest: Lanes(), +c: Nat, lt: Later(s, s2), h: N.Spaces.past(Con{S.Lane{0n, s}, rest}, c)) -> N.Spaces.past(Con{S.Lane{0n, s2}, rest}, c):
  match s s2 lt h:
    case S.Space{+start, _, _, +old, _, _} S.Space{+start2, _, _, +old2, _, _} Tuple{Tuple{a, o}, _} Tuple{Tuple{+p, +q}, r}:
      ((either(c, start, old, start2, a, p, q), K.le.trans(c, old, old2, q, o)), r)

def apart(s: S.Space, s2: S.Space, +rest: Lanes(), +y: Rt.Layout, +x: Nat, +j: Nat, lt: Later(s, s2), p: N.Spaces.past(Con{S.Lane{0n, s}, rest}, Nat.add(j, x)), h: Hp.Spots.apart(S.Spaces.spans(Con{S.Lane{0n, s}, rest}, y), x, j)) -> Hp.Spots.apart(S.Spaces.spans(Con{S.Lane{0n, s2}, rest}, y), x, j):
  match s s2 lt p h:
    case S.Space{+start, _, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, +r2, _} Tuple{Tuple{a, o}, Tuple{_, +e}} Tuple{Tuple{+p, +q}, _} Tuple{w, Tuple{_, Tuple{_, r}}}:
      %Equal.sym(Nat, base2, base, e) : Hp.Spots.apart(Con{Gc.Spot{Nat.sub(_, S.Watch.words()), S.Watch.words()}, Con{Gc.Spot{start2, Nat.sub(Nat.add(Rt.Layout.spare(y), lim2), start2)}, Con{Gc.Spot{old2, Nat.sub(Gc.Regs.end(r2), old2)}, S.Spaces.spans(rest, y)}}}, x, j)
      (w, (Inl{either(Nat.add(j, x), start, old, start2, a, p, q)}, (Inl{K.le.trans(Nat.add(j, x), old, old2, q, o)}, r)))

# LEMMA: what the checkpoint of the call c below the word b says of the cells and of the memory
def kept(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +s: S.Space, +s2: S.Space, +rest: Lanes(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +mo: U32, +lt: Later(s, s2),
  +f: Tu.Fine(N.Prog.layout(g), shown, ns, Con{S.Lane{0n, s}, rest}), +r: Re.Recs.now(Nil{}, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}, u, w), +h2: Re.Notes.step(ns, ns2, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, N.Prog.layout(g)), Nil{})), +nw: Re.Shown.new(js, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, N.Prog.layout(g)), Nil{})), +wr: S.Wrote(m, m2, Pa.Writes(N.Prog.layout(g), 0n, Con{S.Lane{0n, s}, rest}, Nil{}, Nil{})),
  +li: E.Links.same(E.Marks(), w, w, N.Prog.two(g)), +old: Gc.Le(Rt.Layout.old(N.Prog.layout(g)), b), kp: N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}), hd: E.Held(g, q, m, w, c, b)) ->
  Gc.And(N.Check.kept(N.Prog.layout(g), Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, Con{S.Lane{0n, s2}, rest}}), E.Held(g, q, m2, w, c, b)):
  ((+f1, +f2), (_, (+f4, +f5))) = f
  ((+p, +cr), (sd, (cl, (rl, +ot)))) = kp
  +y = N.Prog.layout(g)
  +ss = {Con{S.Lane{0n, s}, rest} : Lanes()}
  +np = {Tu.others.notes(y, b, m, shown, ns, ss, ot) : N.Notes.past(ns, b)}
  +x = Rt.Layout.old(y)
  +j = E.Below(y, b)
  +sp = S.Spaces.spans(ss, y)
  +cc = Ap.apart.app(ns, sp, x, j, cr)
  +cn = L.fst(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)
  +cs = L.snd(Hp.Spots.apart(ns, x, j), Hp.Spots.apart(sp, x, j), cc)
  +rf = K.le.refl(b)
  +pp = Pa.app.past(Re.Own.room(ss, 0n, y), Nil{}, b, Pa.room.past(ss, 0n, y, b, p), Unit{})
  +nn = Pa.news(js, Ap.app(Re.Own.room(ss, 0n, y), Nil{}), ss, b, nw, pp)
  +ng = Pa.notes(ns, ns2, Ap.app(Re.Own.room(ss, 0n, y), Nil{}), ss, b, h2, pp)
  +up = {E.span.le(x, b, old) : Gc.Le(Nat.add(j, x), b)}
  +hs = Pa.low.same(shown, y, 0n, m, m2, shown, ns, ss, Nil{}, Nil{}, u, w, b, r, Unit{}, wr, f1, f2)
  +low = Pa.writes(y, 0n, m, shown, ns, ss, Nil{}, Nil{}, u, w, Rt.Bottom.frame(), 2n, r, Unit{}, E.low.of(ns, f4), E.low.of(sp, f5))
  +lo = N.Shown.low(shown, b)
  (((past(s, s2, rest, b, lt, p), P.apart.join(ns2, S.Spaces.spans(Con{S.Lane{0n, s2}, rest}, y), x, j, Tu.notes.clear(ns2, ns, ss, b, x, j, cn, Tu.past.less(ss, Nat.add(j, x), b, up, p), up, ng), apart(s, s2, rest, y, x, j, lt, Tu.past.less(ss, Nat.add(j, x), b, up, p), cs))),
    (Tu.sides.app(js, shown, ss, b, b, p, rf, nn, sd), ((%Equal.sym(H.Spots(), N.Shown.low(Ap.app(js, shown), b), lo, Tu.low.app(js, shown, ss, b, b, p, rf, nn)) : Lh.Closed(_, _, m2);
      Lh.closed.stay(lo, lo, m, m2, (hs, Pl.wrote.words(m, m2, Pa.Writes(y, 0n, ss, Nil{}, Nil{}), Rt.Bottom.frame(), 2n, low, wr)), hs, cl)), (Tu.real.app(js, shown, ss, y, b, b, old, p, rf, nn, rl), Tu.past.join(ns2, S.Spaces.spans(rest, y), b, Tu.notes.past(ns2, ns, ss, b, b, p, rf, np, ng), Tu.past.right(ns, S.Spaces.spans(rest, y), b, ot)))))),
    E.stays(g, q, m, m2, w, w, c, b, Pa.Writes(y, 0n, ss, Nil{}, Nil{}), li, Pa.ends.refl(w), Pa.writes(y, 0n, m, shown, ns, ss, Nil{}, Nil{}, u, w, x, j, r, Unit{}, cn, cs), low, wr, hd))

# LEMMA: the hole stays empty
def hole(+v: Mm.Buffers, +two: Nat, +y: Rt.Layout, +b: Nat, +n: Nat, +mo: U32, +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +s: S.Space, +s2: S.Space, +rest: Lanes(), +lt: Later(s, s2), +h2: Re.Notes.step(ns, ns2, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, y), Nil{})), +nw: Re.Shown.new(js, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, y), Nil{})),
  h: Tu.Hole(v, two, b, n, mo, shown, ns, Con{S.Lane{0n, s}, rest})) -> Tu.Hole(v, two, b, n, mo, Ap.app(js, shown), ns2, Con{S.Lane{0n, s2}, rest}):
  match h:
    case Tuple{k, Inl{z}}:
      (k, Inl{z})
    case Tuple{k, Inr{Tuple{mm, Tuple{+p, +a}}}}:
      +ss = {Con{S.Lane{0n, s}, rest} : Lanes()}
      +r = Ap.apart.app(shown, ns, b, n, a)
      +cs = L.fst(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(ns, b, n), r)
      +cn = L.snd(Hp.Spots.apart(shown, b, n), Hp.Spots.apart(ns, b, n), r)
      +c = Nat.add(n, b)
      +pp = Pa.app.past(Re.Own.room(ss, 0n, y), Nil{}, c, Pa.room.past(ss, 0n, y, c, p), Unit{})
      +nn = Pa.news(js, Ap.app(Re.Own.room(ss, 0n, y), Nil{}), ss, c, nw, pp)
      (k, Inr{(mm, (past(s, s2, rest, c, lt, p), P.apart.join(Ap.app(js, shown), ns2, b, n, P.apart.join(js, shown, b, n, Tu.news.clear(js, ss, c, b, n, p, K.le.refl(c), nn), cs), Tu.notes.clear(ns2, ns, ss, c, b, n, cn, p, K.le.refl(c), Pa.notes(ns, ns2, Ap.app(Re.Own.room(ss, 0n, y), Nil{}), ss, c, h2, pp)))))})

# LEMMA: the room behind the checkpoint is no less
def room(s: S.Space, s2: S.Space, +rest: Lanes(), +c: Ss.Call, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +b: Nat, lt: Later(s, s2), h: N.Root.room(Some{c}, Con{S.Lane{0n, s}, rest}, y, two, v, b)) -> N.Root.room(Some{c}, Con{S.Lane{0n, s2}, rest}, y, two, v, b):
  match s s2 lt h:
    case S.Space{_, +lim, _, _, _, _} S.Space{_, +lim2, _, _, _, _} Tuple{_, Tuple{+l, _}} Tuple{+k, Tuple{i, +n}}:
      (k, (i, K.le.trans(Nat.add(N.Nursery.words(k), b), Nat.add(Rt.Layout.spare(y), lim), Nat.add(Rt.Layout.spare(y), lim2), n, K.le.mono(Rt.Layout.spare(y), lim, lim2, l))))

# LEMMA: the clause, for the buffers after the turn and the cells after it
def turned(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +s: S.Space, +s2: S.Space, +rest: Lanes(), +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +lt: Later(s, s2),
  +f: Tu.Fine(N.Prog.layout(g), shown, ns, Con{S.Lane{0n, s}, rest}), +r: Re.Recs.now(Nil{}, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}, u, w), +h2: Re.Notes.step(ns, ns2, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, N.Prog.layout(g)), Nil{})), +nw: Re.Shown.new(js, Ap.app(Re.Own.room(Con{S.Lane{0n, s}, rest}, 0n, N.Prog.layout(g)), Nil{})), +wr: S.Wrote(m, m2, Pa.Writes(N.Prog.layout(g), 0n, Con{S.Lane{0n, s}, rest}, Nil{}, Nil{})),
  h: N.Check.now(g, q, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}, w, G.Mode.many(), Some{c})) -> N.Check.now(g, q, S.Cells{m2, Ap.app(js, shown), ns2, Con{S.Lane{0n, s2}, rest}}, w, G.Mode.many(), Some{c}):
  match h:
    case Tuple{+b, Tuple{a, Tuple{+k, Tuple{Tuple{+n, ho}, Tuple{la, Tuple{_, Tuple{rm, to}}}}}}}:
      +y = N.Prog.layout(g)
      +two = N.Prog.two(g)
      +mo = {G.Mode.many() : U32}
      +ss = {Con{S.Lane{0n, s}, rest} : Lanes()}
      +ss2 = {Con{S.Lane{0n, s2}, rest} : Lanes()}
      +hd = E.held(g, q, m, shown, ns, ss, w, c, b, a)
      +z = {kept(g, q, m, m2, shown, js, ns, ns2, s, s2, rest, u, w, c, b, mo, lt, f, r, h2, nw, wr, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), Tu.held.old(g, q, m, w, c, b, hd), k, hd) : Gc.And(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b))}
      (b, (E.check(g, q, m2, Ap.app(js, shown), ns2, ss2, w, c, b, L.snd(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z)), (L.fst(N.Check.kept(y, Some{c}, b, mo, S.Cells{m2, Ap.app(js, shown), ns2, ss2}), E.Held(g, q, m2, w, c, b), z), ((n, hole(w, two, y, b, n, mo, shown, js, ns, ns2, s, s2, rest, lt, h2, nw, ho)),
        (la, (Inl{{==}}, (room(s, s2, rest, c, y, two, w, b, lt, rm),
          Tu.told.go(g, c, m, shown, ns, ss, m2, Ap.app(js, shown), ns2, ss2, w, w, mo, b, to, {==}, Rm.both.refl(Nat.double(E.Below(y, b)), w, 1, Nat.double(Rt.Layout.old(y))), Rm.words.same(y, 0n, m, m2, shown, ns, ss, Nil{}, Nil{}, u, w, c, b, mo, r, Unit{}, wr, k)))))))))

# LEMMA
def first.of(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +sh2: H.Spots(), +ns: H.Spots(), +ns2: H.Spots(), +s: S.Space, +s2: S.Space, +rest: Lanes(), +ls: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +lt: Later(s, s2),
  st: Re.Step(g, 0n, Nil{}, ls, Nil{}, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}, S.Cells{m2, sh2, ns2, Con{S.Lane{0n, s2}, rest}}, u, w),
  h: N.Check.now(g, q, S.Cells{m, shown, ns, Con{S.Lane{0n, s}, rest}}, w, G.Mode.many(), Some{c})) -> N.Check.now(g, q, S.Cells{m2, sh2, ns2, Con{S.Lane{0n, s2}, rest}}, w, G.Mode.many(), Some{c}):
  match st:
    case Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+f1, _}, Tuple{Tuple{Tuple{+js, Tuple{ej, nw}}, _}, Tuple{Tuple{Tuple{h2, _}, _}, Tuple{_, wr}}}}, Tuple{Tuple{_, r}, _}}}}:
      %Equal.sym(H.Spots(), sh2, Ap.app(js, shown), ej) : N.Check.now(g, q, S.Cells{m2, _, ns2, Con{S.Lane{0n, s2}, rest}}, w, G.Mode.many(), Some{c})
      turned(g, q, m, m2, shown, js, ns, ns2, s, s2, rest, u, w, c, lt, Tu.fine.of(N.Prog.layout(g), m, shown, ns, Con{S.Lane{0n, s}, rest}, f1), r, h2, nw, wr, h)
