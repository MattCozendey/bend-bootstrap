# The checkpoint of a turn, below the ground
# ==========================================
#
# E2 and E3 of the memory of many lanes. When the host refuses memory, the first lane goes back to the call that it kept (Back.go of ../../Machine/group.bend). That is right only when the
# memory of this call is as it was. Held is N.Check.at of lanes_now.bend for a call, in two parts: what the heap of the checkpoint is (Kept), and what makes it stay (Sure). Clear is the part of N.Check.kept that says
# that no place that a lane may write is in the checkpoint.
#
#   E2.law    what a lane writes in its own places leaves the checkpoint as it was
#   Back.law  the words that were kept hold the call in the memory of now, with the old space of the checkpoint and nothing else
#   E3.law    the first lane says that there is no memory only when there is no checkpoint

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_clean_code.bend as Cc

# The text
# --------

def Here.mem(h: Ss.Here) -> H.Mem():
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

def Here.regs(h: Ss.Here) -> Gc.Regs:
  match h:
    case Ss.Here{_, r, _, _, _}:
      r

def Here.old(h: Ss.Here) -> H.Spots():
  match h:
    case Ss.Here{_, _, _, _, old}:
      old

# the same heap, with the words of m
def Here.on(h: Ss.Here, m: H.Mem()) -> Ss.Here:
  match h:
    case Ss.Here{_, r, g, new, old}:
      Ss.Here{m, r, g, new, old}

# how many words the checkpoint has below the word b, from the start of the old space of one lane on
def Below(+y: Rt.Layout, +b: Nat) -> Nat:
  Nat.sub(b, Rt.Layout.old(y))

# what N.Check.at says of the heap h at the checkpoint, of the words ws of the call, which are at a, and of the function at the place fw
def Kept(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: H.Mem()) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, G.At.ground(), S.Bytes(b)), {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}),
    Gc.And(S.Link.is(v, two, G.At.back(), S.Bytes(a)), Gc.And(S.Link.is(v, two, U32.inc(G.At.back()), fw), Gc.And(Lr.Place.at(n, Ss.Call.fn(c), fw), Gc.And({ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>},
      Gc.And(Ss.Here.tight(q, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Gc.And(N.Call.goes(c), N.Check.regs(y, two, h, v, m, b)))))))))

# and what makes them stay: N.Check.sure
def Sure(+y: Rt.Layout, +m: H.Mem(), +b: Nat, +h: Ss.Here, +a: Nat, +ws: H.Mem()) -> Data:
  Gc.And(Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.And(Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), N.Regs.top(Here.regs(h))), Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b))),
    Gc.And({Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Hp.Mem.words(2n, Here.mem(h), Rt.Bottom.frame()) : List<&2, Nt.Wd>}, H.Flat.none(Here.mem(h))))

# the checkpoint of the call c below the word b, in the memory m of now
def Held(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat) -> Data:
  match g:
    case N.Prog{_, +n, +y, _, +two, _}:
      Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Hp.Ex(U32, fw => Hp.Ex(H.Mem(), ws => Gc.And(Kept(q, n, y, two, m, v, c, b, h, a, fw, ws), Sure(y, m, b, h, a, ws))))))

# no place that a lane may write is in the checkpoint
def Clear(+y: Rt.Layout, +b: Nat, +notes: H.Spots(), +ss: List<&2, S.Lane>) -> Data:
  Hp.Spots.apart(Ap.app(notes, S.Spaces.spans(ss, y)), Rt.Layout.old(y), Below(y, b))

# the words of the first lane that say where the checkpoint is
def Marks() -> List<&2, U32>:
  [G.At.ground(), G.At.back(), U32.inc(G.At.back()), U32.add(G.At.back(), 2), U32.add(G.At.back(), 3), U32.add(G.At.back(), 4), U32.add(G.At.back(), 5)]

def Links.same(js: List<&2, U32>, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}, Links.same(rest, v, w, two))

# LAW: it is what the state of the lanes says
def check(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +c: Ss.Call, +b: Nat, h: Held(g, q, m, v, c, b)) -> N.Check.at(g, q, S.Cells{m, shown, notes, ss}, v, Some{c}, b):
  match g h:
    case N.Prog{_, +n, +y, _, +two, _} Tuple{Ss.Here{+k, +r, +g0, +new, +old}, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{Tuple{t0, Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{t5, Tuple{t6, Tuple{t7, t8}}}}}}}}, s}}}}}:
      (Ss.Here{k, r, g0, new, old}, (a, (fw, (ws, (t0, (t1, (t2, (t3, (t4, (t5, (t6, (t7, (t8, s)))))))))))))

def held(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +c: Ss.Call, +b: Nat, h: N.Check.at(g, q, S.Cells{m, shown, notes, ss}, v, Some{c}, b)) -> Held(g, q, m, v, c, b):
  match g h:
    case N.Prog{_, +n, +y, _, +two, _} Tuple{Ss.Here{+k, +r, +g0, +new, +old}, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{t0, Tuple{t1, Tuple{t2, Tuple{t3, Tuple{t4, Tuple{t5, Tuple{t6, Tuple{t7, Tuple{t8, s}}}}}}}}}}}}}:
      (Ss.Here{k, r, g0, new, old}, (a, (fw, (ws, ((t0, (t1, (t2, (t3, (t4, (t5, (t6, (t7, t8)))))))), s)))))

# Words
# -----

# the memory of the first lane does not end before the word where it ended
def Ends.up(+v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+e: Nat -> Cc.Adr(v, 14n, e) -> Cc.Low(e) -> Hp.Ex(Nat, f => Gc.And(Cc.Adr(w, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f))))

def ends.of(+w: Mm.Buffers, +to: Nt.Wd, +full: Nat, +end: Nat, +e: Nat, +l: Gc.Le(end, e), more: Gc.And(Cc.Low(Gc.Wd.place(to)), Cc.Low(full)), h: Hp.Ex(Nat, f => Gc.And(Cc.Adr(w, 14n, f), Gc.And(Cc.Low(f), Gc.Le(e, f))))) -> N.Check.ends(w, to, full, end):
  (+f, (a, (i, k))) = h
  ((f, (a, (i, K.le.trans(end, e, f, l, k)))), more)

def ends.go(+v: Mm.Buffers, +w: Mm.Buffers, +to: Nt.Wd, +full: Nat, +end: Nat, up: Ends.up(v, w), h: N.Check.ends(v, to, full, end)) -> N.Check.ends(w, to, full, end):
  ((+e, (a, (i, +l))), more) = h
  ends.of(w, to, full, end, e, l, more, up(e)(a)(i))

def link.move(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, e: {S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}, h: S.Link.is(v, two, i, x)) -> S.Link.is(w, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(w, two, i), S.Link(v, two, i), Some{x}, e, h)

# the words from lo up to b, when lo is not behind b
def span.le(+lo: Nat, +b: Nat, h: Gc.Le(lo, b)) -> Gc.Le(Nat.add(Nat.sub(b, lo), lo), b):
  %K.add.comm(lo, Nat.sub(b, lo)) : Gc.Le(_, b)
  %Equal.sym(Nat, Nat.add(lo, Nat.sub(b, lo)), b, K.le.sub(lo, b, h)) : Gc.Le(_, b)
  K.le.refl(b)

def sub.over(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      sub.over(p, q, h)

# the words from lo up to top are not behind b either, whether there are some or none
def part.le(+lo: Nat, +top: Nat, +b: Nat, +t: Gc.Le(top, b), +l: Gc.Le(lo, b), o: Gc.Alt(Gc.Le(lo, top), Gc.Le(1n+top, lo))) -> Gc.Le(Nat.add(Nat.sub(top, lo), lo), b):
  match o:
    case Inl{h}:
      K.le.trans(Nat.add(Nat.sub(top, lo), lo), top, b, span.le(lo, top, h), t)
    case Inr{h}:
      %Equal.sym(Nat, Nat.sub(top, lo), 0n, sub.over(top, lo, K.le.trans(top, 1n+top, lo, K.le.succ(top, top, K.le.refl(top)), h))) : Gc.Le(Nat.add(_, lo), b)
      l

# one word of equal words
def point.of(+p: Nat, +m: H.Mem(), +k: H.Mem(), +lo: Nat, +x: Nat, +h: {Hp.Mem.words(1n+p, k, lo) == Hp.Mem.words(1n+p, m, lo) : List<&2, Nt.Wd>}, +l: Gc.Le(lo, x), o: Gc.Alt(Gc.Le(1n+lo, x), Gc.Le(1n+x, 1n+lo)),
  ih: Gc.Le(1n+lo, x) -> {Hp.Mem.words(p, k, 1n+lo) == Hp.Mem.words(p, m, 1n+lo) : List<&2, Nt.Wd>} -> {Nt.Mem.get(k, x) == Nt.Mem.get(m, x) : Nt.Wd}) -> {Nt.Mem.get(k, x) == Nt.Mem.get(m, x) : Nt.Wd}:
  match o:
    case Inl{c}:
      ih(c, Kp.words.rest(p, m, k, lo, h))
    case Inr{c}:
      %L.le.anti(lo, x, l, c) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
      Kp.words.first(1n+p, m, k, lo, K.le.of_zero(p), h)

def point(n: Nat, +m: H.Mem(), +k: H.Mem(), +lo: Nat, +x: Nat, +h: {Hp.Mem.words(n, k, lo) == Hp.Mem.words(n, m, lo) : List<&2, Nt.Wd>}, +l: Gc.Le(lo, x), +r: Gc.Le(1n+x, Nat.add(n, lo))) -> {Nt.Mem.get(k, x) == Nt.Mem.get(m, x) : Nt.Wd}:
  match n:
    case 0n:
      K.ff({Nt.Mem.get(k, x) == Nt.Mem.get(m, x) : Nt.Wd}, L.lin([lo, x], L.C{1n}, L.C{0n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (l, (r, Unit{})), {==}))
    case 1n+(+p):
      point.of(p, m, k, lo, x, h, l, M.le.or(1n+lo, x), c => e => point(p, m, k, 1n+lo, x, e, c, (%Equal.sym(Nat, Nat.add(p, 1n+lo), 1n+Nat.add(p, lo), K.add.succ(p, lo)) : Gc.Le(1n+x, _); r)))

# LAW: equal words have equal parts
def part(j: Nat, +n: Nat, +m: H.Mem(), +k: H.Mem(), +lo: Nat, +a: Nat, +h: {Hp.Mem.words(n, k, lo) == Hp.Mem.words(n, m, lo) : List<&2, Nt.Wd>}, +l: Gc.Le(lo, a), +r: Gc.Le(Nat.add(j, a), Nat.add(n, lo))) ->
  {Hp.Mem.words(j, k, a) == Hp.Mem.words(j, m, a) : List<&2, Nt.Wd>}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      M.words.eq(Nt.Mem.get(k, a), Nt.Mem.get(m, a), Hp.Mem.words(p, k, 1n+a), Hp.Mem.words(p, m, 1n+a),
        point(n, m, k, lo, a, h, l, K.le.trans(1n+a, 1n+Nat.add(p, a), Nat.add(n, lo), K.le.right(p, a), r)),
        part(p, n, m, k, lo, 1n+a, h, K.le.trans(lo, a, 1n+a, l, K.le.succ(a, a, K.le.refl(a))), (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nat.add(n, lo)); r)))

# The places of the lanes
# -----------------------

def in.spot(ls: H.Spots(), +lo: Nat, +k: Nat, +a: Nat, +n: Nat, h: Hp.Spots.apart(ls, lo, k), g: S.In(ls, a, n)) -> Gc.Alt(Gc.Le(Nat.add(k, lo), a), Gc.Le(Nat.add(n, a), lo)):
  match ls h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +j}, _} Tuple{Inl{+c}, _} Inl{Tuple{+l, _}}:
      Inl{K.le.trans(Nat.add(k, lo), x, a, c, l)}
    case Con{Gc.Spot{+x, +j}, _} Tuple{Inr{+c}, _} Inl{Tuple{_, +r}}:
      Inr{K.le.trans(Nat.add(n, a), Nat.add(j, x), lo, r, c)}
    case Con{Gc.Spot{+x, +j}, rest} Tuple{_, h1} Inr{g1}:
      in.spot(rest, lo, k, a, n, h1, g1)

# each of the places qs is in one of ls
def Inside(qs: H.Spots(), +ls: H.Spots()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(S.In(ls, a, n), Inside(rest, ls))

# LAW: a lane takes new places only out of its own: then the checkpoint stays clear
def clear.inside(qs: H.Spots(), +ls: H.Spots(), +lo: Nat, +k: Nat, +h: Hp.Spots.apart(ls, lo, k), g: Inside(qs, ls)) -> Hp.Spots.apart(qs, lo, k):
  match qs g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, t}:
      (in.spot(ls, lo, k, a, n, h, i), clear.inside(rest, ls, lo, k, h, t))

def apart.both(xs: H.Spots(), +ys: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(xs, a, n), g: Hp.Spots.apart(ys, a, n)) -> Hp.Spots.apart(Ap.app(xs, ys), a, n):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, apart.both(rest, ys, a, n, t, g))

# the notes are past the word b
def Notes.past(ps: H.Spots(), +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(b, a), Notes.past(rest, b))

# the watched frames of each lane are before the checkpoint, or past it
def Watches.past(ss: List<&2, S.Lane>, +lo: Nat, +b: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{_, _, +base, _, _, _}}, rest}:
      Gc.And(Gc.Alt(Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), lo), Gc.Le(b, Nat.sub(base, S.Watch.words()))), Watches.past(rest, lo, b))

def notes.clear(ps: H.Spots(), +lo: Nat, +b: Nat, +l: Gc.Le(lo, b), h: Notes.past(ps, b)) -> Hp.Spots.apart(ps, lo, Nat.sub(b, lo)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{c, t}:
      (Inl{K.le.trans(Nat.add(Nat.sub(b, lo), lo), b, a, span.le(lo, b, l), c)}, notes.clear(rest, lo, b, l, t))

def watch.clear(+lo: Nat, +b: Nat, +x: Nat, +l: Gc.Le(lo, b), h: Gc.Alt(Gc.Le(Nat.add(S.Watch.words(), x), lo), Gc.Le(b, x))) -> Gc.Alt(Gc.Le(Nat.add(Nat.sub(b, lo), lo), x), Gc.Le(Nat.add(S.Watch.words(), x), lo)):
  match h:
    case Inl{c}:
      Inr{c}
    case Inr{c}:
      Inl{K.le.trans(Nat.add(Nat.sub(b, lo), lo), b, x, span.le(lo, b, l), c)}

def spans.clear(ss: List<&2, S.Lane>, +y: Rt.Layout, +lo: Nat, +b: Nat, +l: Gc.Le(lo, b), h: N.Spaces.past(ss, b), g: Watches.past(ss, lo, b)) -> Hp.Spots.apart(S.Spaces.spans(ss, y), lo, Nat.sub(b, lo)):
  match ss h g:
    case Nil{} _ _:
      Unit{}
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, _}}, rest} Tuple{Tuple{+s, +o}, t} Tuple{+w, u}:
      +e = span.le(lo, b, l)
      (watch.clear(lo, b, Nat.sub(base, S.Watch.words()), l, w), (Inl{K.le.trans(Nat.add(Nat.sub(b, lo), lo), b, start, e, s)}, (Inl{K.le.trans(Nat.add(Nat.sub(b, lo), lo), b, old, e, o)}, spans.clear(rest, y, lo, b, l, t, u))))

# LAW: what the state says of the starts of the lanes (N.Check.kept) makes the checkpoint clear, with the notes and the watched frames
def clear.past(+y: Rt.Layout, +b: Nat, +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Gc.Le(Rt.Layout.old(y), b), p: Notes.past(notes, b), h: N.Spaces.past(ss, b), g: Watches.past(ss, Rt.Layout.old(y), b)) -> Clear(y, b, notes, ss):
  apart.both(notes, S.Spaces.spans(ss, y), Rt.Layout.old(y), Below(y, b), notes.clear(notes, Rt.Layout.old(y), b, l, p), spans.clear(ss, y, Rt.Layout.old(y), b, l, h, g))

# What a lane writes
# ------------------

# LAW: writes in places that are clear of the checkpoint leave it as it was
def stays.of(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: H.Mem(), +ls: H.Spots(),
  +l: Links.same(Marks(), v, w, two), up: Ends.up(v, w), +clear: Hp.Spots.apart(ls, Rt.Layout.old(y), Below(y, b)), +low: Hp.Spots.apart(ls, Rt.Bottom.frame(), 2n), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls), +e: {k == S.Puts.on(vs, m) : H.Mem()},
  t: Kept(q, n, y, two, m, v, c, b, h, a, fw, ws), s: Sure(y, m, b, h, a, ws)) -> Gc.And(Kept(q, n, y, two, k, w, c, b, h, a, fw, ws), Sure(y, k, b, h, a, ws)):
  match h l t s:
    case Ss.Here{+hm, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +hg, +new, +old} Tuple{+l0, Tuple{+l1, Tuple{+l2, Tuple{+l3, Tuple{+l4, Tuple{+l5, Tuple{+l6, _}}}}}}}
      Tuple{Tuple{+t0, +ne}, Tuple{+t1, Tuple{+t2, Tuple{+pl, Tuple{+wm, Tuple{+ti, Tuple{+al, Tuple{+go, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, Tuple{+was, en}}}}}}}}}}}}}}}}} Tuple{Tuple{+s1, Tuple{+s2, +s3}}, Tuple{+bot, +none}}:
      +lo = Rt.Layout.old(y)
      +ln = List.length(&2, Nt.Wd, ws)
      +sb = {K.le.trans(Nat.add(ln, a), top, b, s2, r4) : Gc.Le(Nat.add(ln, a), b)}
      +lb = K.le.trans(lo, a, b, s1, K.le.trans(a, Nat.add(ln, a), b, K.le.right(ln, a), sb))
      +far = {K.le.trans(b, Nat.add(lo, Nat.sub(b, lo)), Nat.add(Nat.sub(b, lo), lo), (%Equal.sym(Nat, Nat.add(lo, Nat.sub(b, lo)), b, K.le.sub(lo, b, lb)) : Gc.Le(b, _); K.le.refl(b)), (%K.add.comm(lo, Nat.sub(b, lo)) : Gc.Le(Nat.add(lo, Nat.sub(b, lo)), _); K.le.refl(Nat.add(lo, Nat.sub(b, lo))))) : Gc.Le(b, Nat.add(Below(y, b), lo))}
      +kw = {(%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {Hp.Mem.words(ln, _, a) == Hp.Mem.words(ln, m, a) : List<&2, Nt.Wd>}; Ap.puts.same(vs, m, ls, a, ln, Ap.one.within(lo, b, Below(y, b), a, ln, ls, s1, sb, far, clear), g)) : {Hp.Mem.words(ln, k, a) == Hp.Mem.words(ln, m, a) : List<&2, Nt.Wd>}}
      +n0 = Nat.sub(top, lo)
      +ko = {(%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {Hp.Mem.words(n0, _, lo) == Hp.Mem.words(n0, m, lo) : List<&2, Nt.Wd>}; Ap.puts.same(vs, m, ls, lo, n0, Ap.one.within(lo, b, Below(y, b), lo, n0, ls, K.le.refl(lo), part.le(lo, top, b, r4, lb, M.le.or(lo, top)), far, clear), g))
        : {Hp.Mem.words(n0, k, lo) == Hp.Mem.words(n0, m, lo) : List<&2, Nt.Wd>}}
      +kb = {(%Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {Hp.Mem.words(2n, _, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}; Ap.puts.same(vs, m, ls, Rt.Bottom.frame(), 2n, low, g))
        : {Hp.Mem.words(2n, k, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}}
      (((link.move(v, w, two, G.At.ground(), S.Bytes(b), l0, t0), ne), (link.move(v, w, two, G.At.back(), S.Bytes(a), l1, t1), (link.move(v, w, two, U32.inc(G.At.back()), fw, l2, t2), (pl,
          (Equal.trans(List<&2, Nt.Wd>, ws, Hp.Mem.words(ln, m, a), Hp.Mem.words(ln, k, a), wm, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(ln, k, a), Hp.Mem.words(ln, m, a), kw)), (ti, (al, (go, (r1, (r2, (r3, (r4,
            (link.move(v, w, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from)), l3, t3), (link.move(v, w, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to)), l4, t4), (link.move(v, w, two, U32.add(G.At.back(), 4), S.Bytes(top), l5, t5), (link.move(v, w, two, U32.add(G.At.back(), 5), S.Bytes(full), l6, t6),
              Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(n0, k, lo), Hp.Mem.words(n0, m, lo), Hp.Mem.words(n0, hm, lo), ko, was), ends.go(v, w, to, full, end, up, en))))))))))))))))),
        ((s1, (s2, s3)), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, k, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), Hp.Mem.words(2n, hm, Rt.Bottom.frame()), kb, bot), none)))

def stays(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +w: Mm.Buffers, +c: Ss.Call, +b: Nat, +ls: H.Spots(), +l: Links.same(Marks(), v, w, N.Prog.two(g)), up: Ends.up(v, w), +clear: Hp.Spots.apart(ls, Rt.Layout.old(N.Prog.layout(g)), Below(N.Prog.layout(g), b)),
  +low: Hp.Spots.apart(ls, Rt.Bottom.frame(), 2n), wr: S.Wrote(m, k, ls), h: Held(g, q, m, v, c, b)) -> Held(g, q, k, w, c, b):
  match g l clear wr h:
    case N.Prog{_, +n, +y, _, +two, _} +l0 +cl Tuple{+vs, Tuple{+e, +g0}} Tuple{+h0, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{t, s}}}}}:
      (h0, (a, (fw, (ws, stays.of(q, n, y, two, m, k, v, w, c, b, h0, a, fw, ws, ls, l0, up, cl, low, vs, g0, e, t, s)))))

# the places of the lane l are among those of all lanes
def of.clear(+ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +a: Nat, +n: Nat, e: Ap.Of(ss, l, s), h: Hp.Spots.apart(S.Spaces.spans(ss, y), a, n)) -> Hp.Spots.apart(S.Space.spans(y, s), a, n):
  L.fst(Hp.Spots.apart(S.Space.spans(y, s), a, n), Unit, Ap.spans.of(ss, y, l, s, [Gc.Spot{a, n}], e, (h, Unit{})))

# where the lane l writes: its own places and the notes
def Own(+y: Rt.Layout, +l: Nat, +s: S.Space, +notes: H.Spots()) -> H.Spots():
  Ap.app(S.Lane.spans(l, y, s), notes)

def lane.apart(l: Nat, +y: Rt.Layout, +s: S.Space, +a: Nat, +n: Nat, +far: Gc.Le(2n, a), h: Hp.Spots.apart(S.Space.spans(y, s), a, n)) -> Hp.Spots.apart(S.Lane.spans(l, y, s), a, n):
  match l:
    case 0n:
      (Inr{far}, h)
    case 1n+_:
      h

# E2, NO LANE WRITES BELOW THE GROUND: after what the lane l wrote in its places, from the state of the lanes on, the checkpoint is as it was
def E2.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+m: H.Mem() -> @+k: H.Mem() -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+c: Ss.Call -> @+b: Nat -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+l: Nat -> @+s: S.Space ->
    Gc.Layout.fine(N.Prog.layout(g)) -> S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}) -> Clear(N.Prog.layout(g), b, notes, ss) -> Ap.Of(ss, l, s) -> S.Wrote(m, k, Own(N.Prog.layout(g), l, s, notes)) ->
      Links.same(Marks(), v, w, N.Prog.two(g)) -> Ends.up(v, w) -> Held(g, q, m, v, c, b) -> Held(g, q, k, w, c, b)

def old.far(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(2n, Rt.Layout.old(y)):
  (+f, _) = fine
  K.le.trans(2n, Rt.Layout.start(y), Rt.Layout.old(y), K.le.trans(2n, Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y), {==}, f), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

def low.of(ps: H.Spots(), h: Hp.Spots.apart(ps, 0n, 4n)) -> Hp.Spots.apart(ps, Rt.Bottom.frame(), 2n):
  Ap.one.within(0n, 4n, 4n, 2n, 2n, ps, {==}, {==}, {==}, h)

def e2() -> E2.law():
  +g => +q => +m => +k => +v => +w => +c => +b => +shown => +notes => +ss => +l => +s => +fine => cells => clear => +of => wr => +li => up => h =>
    +y = N.Prog.layout(g)
    +sp = S.Spaces.spans(ss, y)
    +cl = Ap.apart.app(notes, sp, Rt.Layout.old(y), Below(y, b), clear)
    +p0 = Ap.apart.app(shown, Ap.app(notes, sp), 0n, 4n, Ap.places.low(y, m, shown, notes, ss, cells))
    +p1 = Ap.apart.app(notes, sp, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, sp), 0n, 4n), p0))
    +nc = L.fst(Hp.Spots.apart(notes, Rt.Layout.old(y), Below(y, b)), Hp.Spots.apart(sp, Rt.Layout.old(y), Below(y, b)), cl)
    +sc = L.snd(Hp.Spots.apart(notes, Rt.Layout.old(y), Below(y, b)), Hp.Spots.apart(sp, Rt.Layout.old(y), Below(y, b)), cl)
    +nl = L.fst(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n), p1)
    +sl = L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(sp, 0n, 4n), p1)
    stays(g, q, m, k, v, w, c, b, Own(y, l, s, notes), li, up,
      apart.both(S.Lane.spans(l, y, s), notes, Rt.Layout.old(y), Below(y, b), lane.apart(l, y, s, Rt.Layout.old(y), Below(y, b), old.far(y, fine), of.clear(ss, y, l, s, Rt.Layout.old(y), Below(y, b), of, sc)), nc),
      apart.both(S.Lane.spans(l, y, s), notes, Rt.Bottom.frame(), 2n, lane.apart(l, y, s, Rt.Bottom.frame(), 2n, {==}, of.clear(ss, y, l, s, Rt.Bottom.frame(), 2n, of, low.of(sp, sl))), low.of(notes, nl)), wr, h)

# The way back
# ------------

def Fix.layout(q: Ss.Fix) -> Rt.Layout:
  match q:
    case Ss.Fix{y, _, _, _, _}:
      y

# the same call is held in the memory of now: the words of the heap are those of m, and each word of the call holds its tree with the old space alone, as Root.back of lanes_now.bend takes it
def Backs(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat) -> Data:
  match g:
    case N.Prog{_, +n, +y, _, +two, _}:
      Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Hp.Ex(U32, fw => Hp.Ex(H.Mem(), ws => Gc.And(Kept(q, n, y, two, m, v, c, b, h, a, fw, ws), Gc.And({Here.mem(h) == m : H.Mem()}, S.Holds.all(m, S.Lay{Nil{}, Here.old(h)}, Nil{}, Ss.Call.trees(c), ws)))))))

def Back.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+m: H.Mem() -> @+v: Mm.Buffers -> @+c: Ss.Call -> @+b: Nat -> Gc.Layout.fine(N.Prog.layout(g)) -> {Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Ah.Flats(m, Ss.Fix.max(q)) -> Held(g, q, m, v, c, b) -> Backs(g, q, m, v, c, b)

def spots.same(ps: H.Spots(), +k: H.Mem(), +m: H.Mem(), +lo: Nat, +top: Nat, +was: {Hp.Mem.words(Nat.sub(top, lo), m, lo) == Hp.Mem.words(Nat.sub(top, lo), k, lo) : List<&2, Nt.Wd>}, h: Ap.Within(ps, lo, top)) -> Hp.Spots.same(ps, k, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{+l, +r}, t}:
      (part(n, Nat.sub(top, lo), k, m, lo, a, was, l, K.le.trans(Nat.add(n, a), top, Nat.add(Nat.sub(top, lo), lo), r, Ap.end.up(lo, top))), spots.same(rest, k, m, lo, top, was, t))

def old.within(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: H.Spots(), +old: H.Spots(), e: {Hp.Regs.lim(r) == Rt.Layout.lim(y) : Nat}, fit: Gc.Regs.fit(y, r, new, old)) -> Ap.Within(old, Rt.Layout.old(y), N.Regs.top(r)):
  match r e fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, +end, _} _ Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, aged}}, _}}}}}:
      Ap.aged.within(old, Rt.Layout.old(y), top, Gc.Wd.place(from), aged)
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} e0 Inr{g}:
      K.ff(Ap.Within(old, Rt.Layout.old(y), top), Equal.trans(Bool, False{}, Nat.is_eq(lim, Rt.Layout.lim(y)), True{}, Equal.sym(Bool, Nat.is_eq(lim, Rt.Layout.lim(y)), False{}, Gw.small.no(y, fine, Gc.Regs{hp, lim, from, to, top, full, end, next}, new, old, g)),
        (%Equal.sym(Nat, lim, Rt.Layout.lim(y), e0) : {Nat.is_eq(_, Rt.Layout.lim(y)) == True{} : Bool}; K.eq.refl(Rt.Layout.lim(y)))))

# without an array the words hold the trees themselves
def plain.all(+zs: Gc.Tree, +k: H.Mem(), +new: H.Spots(), +old: H.Spots(), +ws: H.Mem(), none: H.Flat.none(k), h: Ah.Holds.each(zs, k, new, old, ws)) -> Gc.Holds.all(zs, k, new, old, ws):
  match h:
    case Inl{p}:
      p
    case Inr{Tuple{+ds, Tuple{d, Tuple{+x, Tuple{r, p}}}}}:
      %Equal.sym(Gc.Tree, zs, x, H.plain.of(ds, zs, x, H.none.dir(k, ds, none, d), r)) : Gc.Holds.all(_, k, new, old, ws)
      p

# what one lane holds, it holds with no shown cell
def Kids(+xs: Gc.Tree, +m: H.Mem()) -> Type:
  @+new: H.Spots() -> @+old: H.Spots() -> @+a: Nat -> Gc.Holds.list(xs, m, new, old, a) -> S.Holds.at(xs, m, new, old, Nil{}, Gc.At.list{a})

def up.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, old, a)))), ih: Kids(xs, m)) ->
  S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, Nil{}, Gc.At.word{w}):
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, Nil{}, Gc.At.word{_})
      H.cell.out(t, d, xs, m, new, old, Nil{}, a, o, (size, (some, Inl{(has, ih(new, old, a, kids))})))
    case Inr{Inl{(+has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, Nil{}, Gc.At.word{_})
      H.cell.out(t, d, xs, m, new, old, Nil{}, a, o, (size, (some, Inr{Inl{(has, ih(Nil{}, Gc.Spots.gen(old, a), a, kids))}})))
    case Inr{Inr{f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, Nil{}, Gc.At.word{_})
      H.cell.out(t, d, xs, m, new, old, Nil{}, a, o, (size, (some, Inr{Inr{Inr{f}}})))

def up(x: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), p: Gc.At, h: Gc.Holds.at(x, m, new, old, p)) -> S.Holds.at(x, m, new, old, Nil{}, p):
  match x p:
    case Gc.Tree.leaf{_} Gc.At.word{_}:
      h
    case Gc.Tree.leaf{_} Gc.At.list{_}:
      match h:
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w}:
      up.cell(t, d, xs, m, new, old, w, Kp.cell.inv(t, d, xs, m, new, old, w, h), +new0 => +old0 => +a => h0 => up(xs, m, new0, old0, Gc.At.list{a}, h0))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.word{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      match h:
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a}:
      (hz, ht) = h
      (up(z, m, new, old, Gc.At.word{Nt.Mem.get(m, a)}, hz), up(xs, m, new, old, Gc.At.list{1n+a}, ht))

def up.all(zs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), ws: H.Mem(), h: Gc.Holds.all(zs, m, new, old, ws)) -> S.Holds.all(m, S.Lay{new, old}, Nil{}, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (Inl{up(x, m, new, old, Gc.At.word{w}, a)}, up.all(rest, m, new, old, more, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

# the heap of the checkpoint, on the words of now
def tight.on(q: Ss.Fix, +y: Rt.Layout, h: Ss.Here, +m: H.Mem(), f: Ah.Flats(m, Ss.Fix.max(q)), t: Ss.Here.tight(q, h)) -> Ss.Here.tight(q, Here.on(h, m)):
  match q h f t:
    case Ss.Fix{_, _, _, _, _} Ss.Here{_, _, _, _, _} f0 Tuple{Tuple{l, _}, r}:
      ((l, f0), r)

def fit.of(q: Ss.Fix, +y: Rt.Layout, +k: H.Mem(), r: Gc.Regs, g: Hp.Eng, +new: H.Spots(), +old: H.Spots(), e: {Fix.layout(q) == y : Rt.Layout}, t: Ss.Here.tight(q, Ss.Here{k, r, g, new, old})) -> Gc.Regs.fit(y, r, new, old):
  match q g e t:
    case Ss.Fix{+y0, _, _, _, _} Hp.Eng{_, _, _} e0 Tuple{Tuple{Tuple{Tuple{_, Tuple{+f, _}}, _}, _}, _}:
      %e0 : Gc.Regs.fit(_, r, new, old)
      f

def regs.on(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +m: H.Mem(), +b: Nat, x: N.Check.regs(y, two, h, v, m, b)) -> N.Check.regs(y, two, Here.on(h, m), v, m, b):
  match h x:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _} Tuple{r1, Tuple{r2, Tuple{r3, Tuple{r4, Tuple{t3, Tuple{t4, Tuple{t5, Tuple{t6, Tuple{_, en}}}}}}}}}:
      (r1, (r2, (r3, (r4, (t3, (t4, (t5, (t6, ({==}, en)))))))))

# what the state says of the registers
def regs.facts(+y: Rt.Layout, +two: Nat, +k: H.Mem(), r: Gc.Regs, +g: Hp.Eng, +new: H.Spots(), +old: H.Spots(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, x: N.Check.regs(y, two, Ss.Here{k, r, g, new, old}, v, m, b)) ->
  Gc.And({Hp.Regs.lim(r) == Rt.Layout.lim(y) : Nat}, Gc.And({new == Nil{} : H.Spots()}, {Hp.Mem.words(Nat.sub(N.Regs.top(r), Rt.Layout.old(y)), m, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(N.Regs.top(r), Rt.Layout.old(y)), k, Rt.Layout.old(y)) : List<&2, Nt.Wd>})):
  match r x:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{r2, Tuple{r3, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{w, _}}}}}}}}}:
      (r2, (r3, w))

# all that the old space holds
def held.on(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +zs: Gc.Tree, +m: H.Mem(), +k: H.Mem(), +r: Gc.Regs, +new: H.Spots(), +old: H.Spots(), +ws: H.Mem(), fit: Gc.Regs.fit(y, r, new, old), none: H.Flat.none(k), bot: {Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Hp.Mem.words(2n, k, Rt.Bottom.frame()) : List<&2, Nt.Wd>},
  x: Gc.And({Hp.Regs.lim(r) == Rt.Layout.lim(y) : Nat}, Gc.And({new == Nil{} : H.Spots()}, {Hp.Mem.words(Nat.sub(N.Regs.top(r), Rt.Layout.old(y)), m, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(N.Regs.top(r), Rt.Layout.old(y)), k, Rt.Layout.old(y)) : List<&2, Nt.Wd>})),
  al: Ah.Holds.all(zs, k, new, old, ws)) -> Gc.And({new == Nil{} : H.Spots()}, Gc.Holds.all(zs, m, new, old, ws)):
  (e1, (+e2, +was)) = x
  (e2, Hp.keep.all(zs, k, new, old, m, new, old, ((%Equal.sym(H.Spots(), new, Nil{}, e2) : Hp.Spots.same(_, k, m); Unit{}), (spots.same(old, k, m, Rt.Layout.old(y), N.Regs.top(r), was, old.within(y, fine, r, new, old, e1, fit)), (Kp.more.refl(new), (Kp.more.refl(old), bot)))),
    ws, plain.all(zs, k, new, old, ws, none, Ah.all.each(zs, k, new, old, ws, al))))

def back.of(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, +k: H.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: H.Spots(), +old: H.Spots(), +a: Nat, +fw: U32, +ws: H.Mem(), +fine: Gc.Layout.fine(y), +ey: {Fix.layout(q) == y : Rt.Layout},
  +f: Ah.Flats(m, Ss.Fix.max(q)), t: Kept(q, n, y, two, m, v, c, b, Ss.Here{k, r, g, new, old}, a, fw, ws), s: Sure(y, m, b, Ss.Here{k, r, g, new, old}, a, ws)) ->
  Gc.And(Kept(q, n, y, two, m, v, c, b, Ss.Here{m, r, g, new, old}, a, fw, ws), Gc.And({m == m : H.Mem()}, S.Holds.all(m, S.Lay{Nil{}, old}, Nil{}, Ss.Call.trees(c), ws))):
  (gr, (t1, (t2, (pl, (wm, (+ti, (al, (go, +re)))))))) = t
  (_, (bot, none)) = s
  +zs = Ss.Call.trees(c)
  +pr = held.on(y, fine, zs, m, k, r, new, old, ws, fit.of(q, y, k, r, g, new, old, ey, ti), none, bot, regs.facts(y, two, k, r, g, new, old, v, m, b, re), al)
  +nil = L.fst({new == Nil{} : H.Spots()}, Gc.Holds.all(zs, m, new, old, ws), pr)
  +all = L.snd({new == Nil{} : H.Spots()}, Gc.Holds.all(zs, m, new, old, ws), pr)
  ((gr, (t1, (t2, (pl, (wm, (tight.on(q, y, Ss.Here{k, r, g, new, old}, m, f, ti), (Ah.all.of(zs, m, new, old, ws, all), (go, regs.on(y, two, Ss.Here{k, r, g, new, old}, v, m, b, re))))))))),
    ({==}, (%nil : S.Holds.all(m, S.Lay{_, old}, Nil{}, zs, ws); up.all(zs, m, new, old, ws, all))))

def back.go(g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +v: Mm.Buffers, +c: Ss.Call, +b: Nat, +fine: Gc.Layout.fine(N.Prog.layout(g)), +ey: {Fix.layout(q) == N.Prog.layout(g) : Rt.Layout}, +f: Ah.Flats(m, Ss.Fix.max(q)), h: Held(g, q, m, v, c, b)) -> Backs(g, q, m, v, c, b):
  match g fine ey h:
    case N.Prog{_, +n, +y, _, +two, _} +fi +e Tuple{Ss.Here{+k, +r, +g0, +new, +old}, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{t, s}}}}}:
      (Ss.Here{m, r, g0, new, old}, (a, (fw, (ws, back.of(q, n, y, two, m, v, c, b, k, r, g0, new, old, a, fw, ws, fi, e, f, t, s)))))

def back() -> Back.law():
  +g => +q => +m => +v => +c => +b => fine => ey => f => h => back.go(g, q, m, v, c, b, fine, ey, f, h)

# No memory
# ---------

def if.run(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, h: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Code.run(Sh.Code.if{t, a, e, d}, n, 0, 0, vs, bs) == Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)), ws => cs => Me.Code.run(d, n, 0, 0, ws, cs)) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, bs), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, _, z => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(z, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)), ws => cs => Me.Code.run(d, n, 0, 0, ws, cs)))
    == Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)), ws => cs => Me.Code.run(d, n, 0, 0, ws, cs)) : Maybe<&2, Me.St>}
  {==}

def then.end(r: Maybe<&2, Me.St>, +n: U32) -> {Me.St.then(r, ws => cs => Me.Code.run(Ma.End(), n, 0, 0, ws, cs)) == r : Maybe<&2, Me.St>}:
  match r:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# E3, NO MEMORY ONLY WITHOUT A CHECKPOINT: the first lane comes to an operation of the host with the number 5, no memory. With a ground x it goes back, whatever the operation is, and the host does not hear of it
def E3.law() -> Type:
  @+c: Sh.Code -> @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+x: U32 -> {Me.At(U32, vs, G.Me(), 0) == Some{0} : Maybe<&2, U32>} -> {Me.At(U32, vs, Ma.PD(), 0) == Some{5} : Maybe<&2, U32>} -> {Me.Exp.eval(G.M(G.K(G.At.ground())), n, vs, bs) == Some{x} : Maybe<&2, U32>} ->
    {U32.is_ne(x, 0) == True{} : Bool} -> {Me.Code.run(G.Asked(c), n, 0, 0, vs, bs) == Me.Code.run(G.Back.go(), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}

# a helper never says it: its work has no result then
def E3.helper() -> Type:
  @+c: Sh.Code -> @+n: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+x: U32 -> {Me.At(U32, vs, G.Me(), 0) == Some{x} : Maybe<&2, U32>} -> {U32.is_ne(x, 0) == True{} : Bool} -> {Me.At(U32, vs, Ma.PD(), 0) == Some{5} : Maybe<&2, U32>} ->
    {Me.Code.run(G.Asked(c), n, 0, 0, vs, bs) == Me.Code.run(G.GiveUp(), n, 0, 0, vs, bs) : Maybe<&2, Me.St>}

# the part of a test that holds, or that does not
def if.part(b: Bool, +t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, h: {Me.Exp.eval(t, n, vs, bs) == Some{x} : Maybe<&2, U32>}, is_b: {U32.is_ne(x, 0) == b : Bool}) ->
  {Me.Code.run(Sh.Code.if{t, a, e, Ma.End()}, n, 0, 0, vs, bs) == Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)) : Maybe<&2, Me.St>}:
  %is_b : {Me.Code.run(Sh.Code.if{t, a, e, Ma.End()}, n, 0, 0, vs, bs) == Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)) : Maybe<&2, Me.St>}
  +r = {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, 0, 0, vs, bs), Me.Code.run(e, n, 0, 0, vs, bs)) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{t, a, e, Ma.End()}, n, 0, 0, vs, bs), Me.St.then(r, ws => cs => Me.Code.run(Ma.End(), n, 0, 0, ws, cs)), r, if.run(t, a, e, Ma.End(), n, vs, bs, x, h), then.end(r, n))

def Test() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))

def test.yes(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, p: {Me.At(U32, vs, Ma.PD(), 0) == Some{5} : Maybe<&2, U32>}, g: {Me.Exp.eval(G.M(G.K(G.At.ground())), n, vs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == True{} : Bool}) ->
  {Me.Exp.eval(Test(), n, vs, bs) == Some{1} : Maybe<&2, U32>}:
  +rest = {Maybe.bind(&2, U32, U32, Me.Exp.eval(G.M(G.K(G.At.ground())), n, vs, bs), a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.ne{}, a, b))) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.PD(), 0), Some{5}, p) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 5)), a => Maybe.bind(&2, U32, U32, rest, b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(G.M(G.K(G.At.ground())), n, vs, bs), Some{x}, g) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.ne{}, a, 0)), b => Me.Bin.eval(Sh.Bin.and{}, 1, b)) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, y) : {Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, b => Me.Bin.eval(Sh.Bin.and{}, 1, b)) == Some{1} : Maybe<&2, U32>}
  {==}

def Tail(+c: Sh.Code) -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.V(Ma.PD()), G.K(4)), G.Hold(G.K(G.At.asks()), Ma.X(), Ma.End())), c)

def Give() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(Ma.PD()), G.K(4)), Ma.Put(0, G.K(4), G.K(0), Ma.Put(0, G.K(5), G.K(0), Ma.End())), G.GiveUp(), Ma.End()}

def e3() -> E3.law():
  +c => +n => +vs => +bs => +x => me => p => g => y =>
    +inner = {Sh.Code.if{Test(), G.Back.go(), Tail(c), Ma.End()} : Sh.Code}
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Asked(c), n, 0, 0, vs, bs), Me.Code.run(inner, n, 0, 0, vs, bs), Me.Code.run(G.Back.go(), n, 0, 0, vs, bs),
      if.part(False{}, G.V(G.Me()), Give(), inner, n, vs, bs, 0, me, {==}), if.part(True{}, Test(), G.Back.go(), Tail(c), n, vs, bs, 1, test.yes(n, vs, bs, x, p, g, y), {==}))

def e3.helper() -> E3.helper():
  +c => +n => +vs => +bs => +x => me => y => +p =>
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Asked(c), n, 0, 0, vs, bs), Me.Code.run(Give(), n, 0, 0, vs, bs), Me.Code.run(G.GiveUp(), n, 0, 0, vs, bs),
      if.part(True{}, G.V(G.Me()), Give(), Sh.Code.if{Test(), G.Back.go(), Tail(c), Ma.End()}, n, vs, bs, x, me, y),
      if.part(False{}, Ma.Eq(G.V(Ma.PD()), G.K(4)), Ma.Put(0, G.K(4), G.K(0), Ma.Put(0, G.K(5), G.K(0), Ma.End())), G.GiveUp(), n, vs, bs, 0,
        (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.PD(), 0), Some{5}, p) : {Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 4)) == Some{0} : Maybe<&2, U32>}; {==}), {==}))
