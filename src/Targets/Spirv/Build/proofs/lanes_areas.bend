import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/finish_text.bend as F
import ../../Machine/proofs/leave_text.bend as Y
import ../../Machine/proofs/adopt_text.bend as X
import ../../Link/proofs/frames.bend as Fr
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_links.bend as Ln
import ./lanes_leave.bend as Lv

# The areas of the lanes' codes do not overlap
# ============================================
#
# Each law of words takes Ar.Areas.fine of its areas as a premise. Here it follows from the places of the state: S.Cells.fine, N.Spaces.order and N.Cells.real. A record is a note of 6 words of 64 bits, the place that
# a lane left one of 24, the watched frames of a lane are 960 before its nursery, and a frame of a call is shown.

# Places
# ------

def in.of(ls: List<&2, Gc.Spot>, +x: Nat, +k: Nat, +b: Nat, +m: Nat, h: Hp.Spots.apart(ls, x, k), g: S.In(ls, b, m)) -> Gc.Alt(Gc.Le(Nat.add(k, x), b), Gc.Le(Nat.add(m, b), x)):
  match ls h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+y, +j}, _} Tuple{Inl{+c}, _} Inl{Tuple{+l, _}}:
      Inl{K.le.trans(Nat.add(k, x), y, b, c, l)}
    case Con{Gc.Spot{+y, +j}, _} Tuple{Inr{+c}, _} Inl{Tuple{_, +r}}:
      Inr{K.le.trans(Nat.add(m, b), Nat.add(j, y), x, r, c)}
    case Con{Gc.Spot{+y, +j}, rest} Tuple{_, h1} Inr{g1}:
      in.of(rest, x, k, b, m, h1, g1)

def in.less(+a: Nat, +n: Nat, +b: Nat, +m: Nat, +x: Nat, +k: Nat, +l: Gc.Le(x, a), +r: Gc.Le(Nat.add(n, a), Nat.add(k, x)), h: Gc.Alt(Gc.Le(Nat.add(k, x), b), Gc.Le(Nat.add(m, b), x))) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  match h:
    case Inl{+c}:
      Inl{K.le.trans(Nat.add(n, a), Nat.add(k, x), b, r, c)}
    case Inr{+c}:
      Inr{K.le.trans(Nat.add(m, b), x, a, c, l)}

# the n words from a on are in a place of ps, and the m words from b on in one of ls
def in.both(ps: List<&2, Gc.Spot>, +ls: List<&2, Gc.Spot>, +a: Nat, +n: Nat, +b: Nat, +m: Nat, h: Ap.Apart(ps, ls), g: S.In(ps, a, n), +i: S.In(ls, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{c, _} Inl{Tuple{+l, +r}}:
      in.less(a, n, b, m, x, k, l, r, in.of(ls, x, k, b, m, c, i))
    case Con{Gc.Spot{+x, +k}, rest} Tuple{_, t} Inr{g1}:
      in.both(rest, ls, a, n, b, m, t, g1, i)

def has.in(ps: List<&2, Gc.Spot>, +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n)) -> S.In(ps, a, n):
  match ps h:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+e, +f}}:
      Inl{((%e : Gc.Le(x, _); K.le.refl(x)), (%e : Gc.Le(Nat.add(n, _), Nat.add(k, x)); %f : Gc.Le(Nat.add(_, x), Nat.add(k, x)); K.le.refl(Nat.add(k, x))))}
    case Con{Gc.Spot{+x, +k}, rest} Inr{g}:
      Inr{has.in(rest, a, n, g)}

def head.apart(+rest: List<&2, Gc.Spot>, +x: Nat, +k: Nat, +a: Nat, +n: Nat, +b: Nat, +m: Nat, +e: {x == a : Nat}, +f: {k == n : Nat}, +h: S.Yes(S.Spots.miss(rest, Gc.Spot{x, k})), g: Gc.Spots.has(rest, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  %e : Gc.Alt(Gc.Le(Nat.add(n, _), b), Gc.Le(Nat.add(m, b), _))
  %f : Gc.Alt(Gc.Le(Nat.add(_, x), b), Gc.Le(Nat.add(m, b), x))
  in.of(rest, x, k, b, m, Ap.miss.apart(rest, x, k, h), has.in(rest, b, m, g))

# two notes of another size are two notes
def has.two(ps: List<&2, Gc.Spot>, +a: Nat, +n: Nat, +b: Nat, +m: Nat, +ne: {Nat.is_eq(n, m) == False{} : Bool}, +h: S.Yes(S.Spots.are_apart(ps)), g: Gc.Spots.has(ps, a, n), i: Gc.Spots.has(ps, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  match ps g i:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inl{Tuple{_, +f2}}:
      K.ft((Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a))), Equal.trans(Bool, True{}, Nat.is_eq(n, m), False{}, Equal.sym(Bool, Nat.is_eq(n, m), True{}, (%f : {Nat.is_eq(_, m) == True{} : Bool}; %f2 : {Nat.is_eq(k, _) == True{} : Bool}; K.eq.refl(k))), ne))
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inr{i1}:
      head.apart(rest, x, k, a, n, b, m, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), i1)
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inl{Tuple{+e, +f}}:
      Ap.swap(Gc.Le(Nat.add(m, b), a), Gc.Le(Nat.add(n, a), b), head.apart(rest, x, k, b, m, a, n, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1))
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inr{i1}:
      has.two(rest, a, n, b, m, ne, K.and.r(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1, i1)

# where they are
def below.in(ps: List<&2, Gc.Spot>, +t: Nat, +a: Nat, +n: Nat, h: S.Spots.below(ps, t), g: S.In(ps, a, n)) -> Gc.Le(Nat.add(n, a), t):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{+c, _} Inl{Tuple{_, +r}}:
      K.le.trans(Nat.add(n, a), Nat.add(k, x), t, r, (%K.add.comm(x, k) : Gc.Le(_, t); c))
    case Con{Gc.Spot{+x, +k}, rest} Tuple{_, h1} Inr{g1}:
      below.in(rest, t, a, n, h1, g1)

def real.in(ps: List<&2, Gc.Spot>, +a: Nat, +n: Nat, h: N.Places.real(ps), g: S.In(ps, a, n)) -> Gc.Le(4n, a):
  match ps h g:
    case Nil{} _ e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Tuple{Tuple{+c, _}, _} Inl{Tuple{+l, _}}:
      K.le.trans(4n, x, a, c, l)
    case Con{Gc.Spot{+x, +k}, rest} Tuple{_, h1} Inr{g1}:
      real.in(rest, a, n, h1, g1)

def real.more(+rest: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, +x: Nat, +k: Nat, c: Gc.And(Gc.Le(4n, x), Gc.Le(1n, k)), h: Gc.And(N.Places.real(rest), N.Places.real(qs))) -> Gc.And(N.Places.real(Con{Gc.Spot{x, k}, rest}), N.Places.real(qs)):
  match h:
    case (a, b):
      ((c, a), b)

def real.app(ps: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, h: N.Places.real(Ap.app(ps, qs))) -> Gc.And(N.Places.real(ps), N.Places.real(qs)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{c, t}:
      real.more(rest, qs, x, k, c, real.app(rest, qs, t))

# Areas
# -----

# 32 bits hold the addresses of the bytes up to the word t
def Fits(+t: Nat) -> Data:
  Sc.Yes(Nu.fits(Nm.n32(), Nat.mul(8n, t)))

def two.le(+n: Nat, +q: Nat, +h: Li.Le(q, Nat.double(n))) -> Li.Le(q, Nat.mul(2n, n)):
  %Equal.trans(Nat, Nat.double(n), Li.ev(Li.E.ex(Li.E.d{Li.E.v{0n}}), [n]), Nat.mul(2n, n), Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.d{Li.E.v{0n}}), [n]), Nat.double(n), Li.ev.ex(Li.E.d{Li.E.v{0n}}, [n])), Li.lineq([n], Li.E.ex(Li.E.d{Li.E.v{0n}}), Li.Ex.mul{2n, Li.Ex.v{0n}}, {==})) : Li.Le(q, _)
  h

# n words of 64 bits from a on hold the area
def mem.fits(+a: Nat, +n: Nat, +p: U32, +t: Nat, +hp: Li.Le(U32.to_nat(p), Nat.double(n)), +hb: Gc.Le(Nat.add(n, a), t), +h4: Gc.Le(4n, a), +ft: Fits(t)) -> Ar.Area.fits(Ar.Area{False{}, a, p}):
  +q = U32.to_nat(p)
  +le = {(%Li.ev.ex(Li.E.d{Li.E.d{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}}, [a, q, n, t]) : Li.Le(_, Nat.mul(8n, t));
    Li.lin([a, q, n, t], [Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{8n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}], Li.E.ex(Li.E.d{Li.E.d{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}}), Li.Ex.mul{8n, Li.Ex.v{3n}}, {==}, (two.le(n, q, hp), (hb, {==})))) : Li.Le(Nat.double(Nat.double(Nat.add(Nat.double(a), q))), Nat.mul(8n, t))}
  (Nu.fits.le(Nm.n32(), Nat.double(Nat.double(Ar.End(a, p))), Nat.mul(8n, t), le, ft), K.le.trans(1n, 4n, a, {==}, h4))

def mem.end(+a: Nat, +n: Nat, +p: U32, +b: Nat, +hp: Li.Le(U32.to_nat(p), Nat.double(n)), +h: Gc.Le(Nat.add(n, a), b)) -> {Nat.is_le(Ar.End(a, p), Nat.double(b)) == True{} : Bool}:
  +q = U32.to_nat(p)
  %Li.ev.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, [a, q, n, b]) : Li.Le(_, Nat.double(b))
  %Li.ev.ex(Li.E.d{Li.E.v{3n}}, [a, q, n, b]) : Li.Le(Li.ev(Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}), [a, q, n, b]), _)
  Li.lin([a, q, n, b], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{2n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}], Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}), Li.E.ex(Li.E.d{Li.E.v{3n}}), {==}, (two.le(n, q, hp), (h, {==})))

def mem.apart(+a: Nat, +n: Nat, +p: U32, +b: Nat, +m: Nat, +q: U32, +hp: Li.Le(U32.to_nat(p), Nat.double(n)), +hq: Li.Le(U32.to_nat(q), Nat.double(m)), h: Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a))) -> {Ar.Area.apart(Ar.Area{False{}, a, p}, Ar.Area{False{}, b, q}) == True{} : Bool}:
  match h:
    case Inl{+c}:
      %Equal.sym(Bool, Nat.is_le(Ar.End(a, p), Nat.double(b)), True{}, mem.end(a, n, p, b, hp, c)) : {_ || Nat.is_le(Ar.End(b, q), Nat.double(a)) == True{} : Bool}
      {==}
    case Inr{+c}:
      %Equal.sym(Bool, Nat.is_le(Ar.End(b, q), Nat.double(a)), True{}, mem.end(b, m, q, a, hq, c)) : {Nat.is_le(Ar.End(a, p), Nat.double(b)) || _ == True{} : Bool}
      K.or.t(Nat.is_le(Ar.End(a, p), Nat.double(b)))

# The places of the state
# -----------------------

# where the old space of the first lane starts: all other places are before it
def Top(ss: List<&2, S.Lane>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{S.Lane{_, S.Space{_, _, _, old, _, _}}, _}:
      old

# the parts of N.Others.now that this needs, and that the addresses have 32 bits
def Stands(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), Gc.And(N.Spaces.order(ss, y), Fits(Top(ss)))))

def stands(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +bs: Mm.Buffers, f: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), r: N.Cells.real(y, bs, S.Cells{m0, shown, notes, ss}), od: N.Spaces.order(ss, y), ft: Fits(Top(ss))) -> Stands(y, m0, shown, notes, ss):
  match r:
    case (re, _):
      (f, (re, (od, ft)))

# the watched frames of a lane, and its nursery with the spare words
def Front(+y: Rt.Layout, s: S.Space) -> List<&2, Gc.Spot>:
  match s:
    case S.Space{+start, +lim, +base, _, _, _}:
      [Gc.Spot{Nat.sub(base, 960n), 960n}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}]

def front.in(+y: Rt.Layout, s: S.Space, +a: Nat, +n: Nat, h: S.In(Front(y, s), a, n)) -> S.In(S.Space.spans(y, s), a, n):
  match s h:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Inl{e}:
      Inl{e}
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Inr{Inl{e}}:
      Inr{Inl{e}}
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Inr{Inr{e}}:
      match e:

def sub.le(a: Nat, b: Nat, h: Gc.Le(1n, Nat.sub(a, b))) -> Gc.Le(Nat.add(Nat.sub(a, b), b), a):
  match a b h:
    case 0n 0n h:
      K.ff((Gc.Le(Nat.add(Nat.sub(0n, 0n), 0n), 0n)), h)
    case 0n 1n+(+q) h:
      K.ff((Gc.Le(Nat.add(Nat.sub(0n, 1n+q), 1n+q), 0n)), h)
    case 1n+(+p) 0n h:
      (%K.add.comm(0n, 1n+p) : Gc.Le(_, 1n+p); K.le.refl(1n+p))
    case 1n+(+p) 1n+(+q) h:
      (%K.add.comm(1n+q, Nat.sub(p, q)) : Gc.Le(_, 1n+p); %K.add.comm(Nat.sub(p, q), q) : Gc.Le(_, p); sub.le(p, q, h))

def sub.back(a: Nat, b: Nat, h: Gc.Le(b, a)) -> Gc.Le(Nat.add(b, Nat.sub(a, b)), a):
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+(+q) h:
      K.ff((Gc.Le(Nat.add(1n+q, Nat.sub(0n, 1n+q)), 0n)), h)
    case 1n+(+p) 0n _:
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q) h:
      sub.back(p, q, h)

# a lane of the list has what each lane of it has
def order.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, e: Ap.Next(rest, l, s0, s, b), +a: N.Spaces.order([S.Lane{l, s0}], y), ih: Ap.Of(rest, l, s) -> N.Spaces.order([S.Lane{l, s}], y)) -> N.Spaces.order([S.Lane{l, s}], y):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : N.Spaces.order([S.Lane{l, _}], y)
      a
    case False{}:
      ih(e)

def order.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: N.Spaces.order(ss, y)) -> N.Spaces.order([S.Lane{l, s}], y):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, N.Spaces.order([S.Lane{l, s}], y), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +rr, +yy}}, +rest} Tuple{+a, +t}:
      order.pick(Nat.is_eq(k, l), rest, y, l, S.Space{start, lim, base, old, rr, yy}, s, e, (a, Unit{}), e0 => order.of(rest, y, l, s, e0, t))

def real.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, e: Ap.Next(rest, l, s0, s, b), +a: N.Places.real(S.Space.spans(y, s0)), ih: Ap.Of(rest, l, s) -> N.Places.real(S.Space.spans(y, s))) -> N.Places.real(S.Space.spans(y, s)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : N.Places.real(S.Space.spans(y, _))
      a
    case False{}:
      ih(e)

def real.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), h: N.Places.real(S.Spaces.spans(ss, y))) -> N.Places.real(S.Space.spans(y, s)):
  match ss:
    case Nil{}:
      K.none.some(S.Space, N.Places.real(S.Space.spans(y, s)), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = real.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), h)
      real.pick(Nat.is_eq(k, l), rest, y, l, s0, s, e, K.p2.fst(N.Places.real(S.Space.spans(y, s0)), N.Places.real(S.Spaces.spans(rest, y)), r), e0 => real.of(rest, y, l, s, e0, K.p2.snd(N.Places.real(S.Space.spans(y, s0)), N.Places.real(S.Spaces.spans(rest, y)), r)))

def below.more(+rest: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, +x: Nat, +k: Nat, +t: Nat, c: Gc.Le(Nat.add(x, k), t), h: Gc.And(S.Spots.below(rest, t), S.Spots.below(qs, t))) -> Gc.And(S.Spots.below(Con{Gc.Spot{x, k}, rest}, t), S.Spots.below(qs, t)):
  match h:
    case (a, b):
      ((c, a), b)

def below.app(ps: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, +t: Nat, h: S.Spots.below(Ap.app(ps, qs), t)) -> Gc.And(S.Spots.below(ps, t), S.Spots.below(qs, t)):
  match ps h:
    case Nil{} g:
      (Unit{}, g)
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{c, u}:
      below.more(rest, qs, x, k, t, c, below.app(rest, qs, t, u))

def below.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +t: Nat, e: Ap.Next(rest, l, s0, s, b), +a: S.Spots.below(S.Space.spans(y, s0), t), ih: Ap.Of(rest, l, s) -> S.Spots.below(S.Space.spans(y, s), t)) -> S.Spots.below(S.Space.spans(y, s), t):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : S.Spots.below(S.Space.spans(y, _), t)
      a
    case False{}:
      ih(e)

def below.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +t: Nat, e: Ap.Of(ss, l, s), h: S.Spots.below(S.Spaces.spans(ss, y), t)) -> S.Spots.below(S.Space.spans(y, s), t):
  match ss:
    case Nil{}:
      K.none.some(S.Space, S.Spots.below(S.Space.spans(y, s), t), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = below.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), t, h)
      below.pick(Nat.is_eq(k, l), rest, y, l, s0, s, t, e, K.p2.fst(S.Spots.below(S.Space.spans(y, s0), t), S.Spots.below(S.Spaces.spans(rest, y), t), r), e0 => below.of(rest, y, l, s, t, e0, K.p2.snd(S.Spots.below(S.Space.spans(y, s0), t), S.Spots.below(S.Spaces.spans(rest, y), t), r)))

# the nursery starts before it ends
def near(+y: Rt.Layout, s: S.Space, h: S.Space.fit(y, s)) -> Gc.Le(Ap.Space.start(s), Ap.Space.near(y, s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inl{(_, (+f, (+g, _)))}}:
      K.le.trans(start, hp, Nat.add(Rt.Layout.spare(y), lim), Ap.fit.le(new, start, hp, f), g)
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Inr{(_, (+f, _))}}:
      f

def front.some(+y: Rt.Layout, s: S.Space, +t: Nat, h: S.Spots.below(S.Space.spans(y, s), t)) -> S.Spots.below(Front(y, s), t):
  match s h:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{a, (b, _)}:
      (a, (b, Unit{}))

def front.own(+y: Rt.Layout, s: S.Space, +l: Nat, +f: Gc.Le(Ap.Space.start(s), Ap.Space.near(y, s)), o: N.Spaces.order([S.Lane{l, s}], y), r: N.Places.real(S.Space.spans(y, s))) -> S.Spots.below(Front(y, s), Ap.Space.old(s)):
  match s f o r:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} +f Tuple{Tuple{+bs, +le}, _} Tuple{Tuple{+c, _}, _}:
      +n = Nat.add(Rt.Layout.spare(y), lim)
      +up = {K.le.trans(start, n, old, f, le) : Gc.Le(start, old)}
      (K.le.trans(Nat.add(Nat.sub(base, 960n), 960n), base, old, sub.le(base, 960n, K.le.trans(1n, 4n, Nat.sub(base, 960n), {==}, c)), K.le.trans(base, start, old, bs, up)), (K.le.trans(Nat.add(start, Nat.sub(n, start)), n, old, sub.back(n, start, f), le), Unit{}))

def front.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +t: Nat, e: Ap.Next(rest, l, s0, s, b), +a: S.Spots.below(Front(y, s0), t), ih: Ap.Of(rest, l, s) -> S.Spots.below(Front(y, s), t)) -> S.Spots.below(Front(y, s), t):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : S.Spots.below(Front(y, _), t)
      a
    case False{}:
      ih(e)

# the front of each lane is before the old space of the first one
def front.top(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), f: S.Spaces.fit(ss, y), la: S.Cells.last(y, shown, notes, ss), od: N.Spaces.order(ss, y), re: N.Places.real(S.Spaces.spans(ss, y))) -> S.Spots.below(Front(y, s), Top(ss)):
  match ss f la od:
    case Nil{} _ _ _:
      K.none.some(S.Space, S.Spots.below(Front(y, s), 0n), s, e)
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +rr, +yy}}, +rest} Tuple{+f0, _} Tuple{_, (_, (_, +tail))} Tuple{+o0, _}:
      +s0 = {S.Space{start, lim, base, old, rr, yy} : S.Space}
      front.pick(Nat.is_eq(k, l), rest, y, l, s0, s, old, e, front.own(y, s0, k, near(y, s0, f0), (o0, Unit{}), K.p2.fst(N.Places.real(S.Space.spans(y, s0)), N.Places.real(S.Spaces.spans(rest, y)), real.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), re))),
        e0 => front.some(y, s, old, below.of(rest, y, l, s, old, e0, tail)))

def cells.top(ss: List<&2, S.Lane>, +y: Rt.Layout, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, la: S.Cells.last(y, shown, notes, ss)) -> Gc.And(S.Spots.below(shown, Top(ss)), S.Spots.below(notes, Top(ss))):
  match ss la:
    case Nil{} e:
      match e:
    case Con{S.Lane{_, S.Space{_, _, _, +old, _, _}}, _} Tuple{_, (a, (b, _))}:
      (a, b)

def miss.more(b: Bool, +rest: List<&2, Gc.Spot>, +ys: List<&2, Gc.Spot>, +x: Gc.Spot, h: {b && S.Spots.miss(Ap.app(rest, ys), x) == True{} : Bool}, ih: S.Yes(S.Spots.miss(Ap.app(rest, ys), x)) -> S.Yes(S.Spots.miss(rest, x))) -> {b && S.Spots.miss(rest, x) == True{} : Bool}:
  match b:
    case True{}:
      ih(h)
    case False{}:
      h

def miss.left(xs: List<&2, Gc.Spot>, +ys: List<&2, Gc.Spot>, +x: Gc.Spot, h: S.Yes(S.Spots.miss(Ap.app(xs, ys), x))) -> S.Yes(S.Spots.miss(xs, x)):
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      miss.more(S.Spot.is_apart(x, a), rest, ys, x, h, g => miss.left(rest, ys, x, g))

def are.left(xs: List<&2, Gc.Spot>, +ys: List<&2, Gc.Spot>, +h: S.Yes(S.Spots.are_apart(Ap.app(xs, ys)))) -> S.Yes(S.Spots.are_apart(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m = S.Spots.miss(Ap.app(rest, ys), x)
      K.and.i(S.Spots.miss(rest, x), S.Spots.are_apart(rest), miss.left(rest, ys, x, K.and.l(m, S.Spots.are_apart(Ap.app(rest, ys)), h)), are.left(rest, ys, K.and.r(m, S.Spots.are_apart(Ap.app(rest, ys)), h)))

# n words from a on: above the bottom frame, and before the old space of the first lane
def Known(+ss: List<&2, S.Lane>, +a: Nat, +n: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), Top(ss)))

def note.known(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +a: Nat, +n: Nat, +h: Gc.Spots.has(notes, a, n)) -> Known(ss, a, n):
  match st:
    case ((_, (+la, _)), (+re, _)):
      +i = has.in(notes, a, n, h)
      +r = K.p2.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, S.Spaces.spans(ss, y))), real.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), re))
      (real.in(notes, a, n, K.p2.fst(N.Places.real(notes), N.Places.real(S.Spaces.spans(ss, y)), real.app(notes, S.Spaces.spans(ss, y), r)), i), below.in(notes, Top(ss), a, n, K.p2.snd(S.Spots.below(shown, Top(ss)), S.Spots.below(notes, Top(ss)), cells.top(ss, y, shown, notes, la)), i))

def shown.known(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +a: Nat, +n: Nat, +i: S.In(shown, a, n)) -> Known(ss, a, n):
  match st:
    case ((_, (+la, _)), (+re, _)):
      (real.in(shown, a, n, K.p2.fst(N.Places.real(shown), N.Places.real(Ap.app(notes, S.Spaces.spans(ss, y))), real.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), re)), i), below.in(shown, Top(ss), a, n, K.p2.fst(S.Spots.below(shown, Top(ss)), S.Spots.below(notes, Top(ss)), cells.top(ss, y, shown, notes, la)), i))

def front.known(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +a: Nat, +n: Nat, +i: S.In(Front(y, s), a, n)) -> Known(ss, a, n):
  match st:
    case ((+ft, (+la, _)), (+re, (+od, _))):
      +r = K.p2.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, S.Spaces.spans(ss, y))), real.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), re))
      +q = K.p2.snd(N.Places.real(notes), N.Places.real(S.Spaces.spans(ss, y)), real.app(notes, S.Spaces.spans(ss, y), r))
      (real.in(S.Space.spans(y, s), a, n, real.of(ss, y, l, s, e, q), front.in(y, s, a, n, i)), below.in(Front(y, s), Top(ss), a, n, front.top(ss, y, shown, notes, l, s, e, ft, la, od, q), i))

# Two of them
# -----------

def all.apart(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, st: Stands(y, m0, shown, notes, ss)) -> S.Yes(S.Spots.are_apart(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))))):
  match st:
    case (+f, _):
      Ap.places.are(y, m0, shown, notes, ss, f)

def rest.apart(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss)) -> S.Yes(S.Spots.are_apart(Ap.app(notes, S.Spaces.spans(ss, y)))):
  K.p2.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, S.Spaces.spans(ss, y)))), Ap.Apart(shown, Ap.app(notes, S.Spaces.spans(ss, y))), Ap.are.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), all.apart(y, m0, shown, notes, ss, st)))

def shown.rest(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss)) -> Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y))):
  Ap.apart.right(shown, notes, S.Spaces.spans(ss, y), K.p2.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, S.Spaces.spans(ss, y)))), Ap.Apart(shown, Ap.app(notes, S.Spaces.spans(ss, y))), Ap.are.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), all.apart(y, m0, shown, notes, ss, st))))

def note.note(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +ne: {Nat.is_eq(n, m) == False{} : Bool}, +g: Gc.Spots.has(notes, a, n), +h: Gc.Spots.has(notes, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  has.two(notes, a, n, b, m, ne, are.left(notes, S.Spaces.spans(ss, y), rest.apart(y, m0, shown, notes, ss, st)), g, h)

def note.front(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +g: Gc.Spots.has(notes, a, n), +i: S.In(Front(y, s), b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  in.both(notes, S.Space.spans(y, s), a, n, b, m, Ap.spans.of(ss, y, l, s, notes, e, K.p2.snd(S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y))), Ap.Apart(notes, S.Spaces.spans(ss, y)), Ap.are.app(notes, S.Spaces.spans(ss, y), rest.apart(y, m0, shown, notes, ss, st)))), has.in(notes, a, n, g), front.in(y, s, b, m, i))

def note.shown(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +g: Gc.Spots.has(notes, a, n), +i: S.In(shown, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  Ap.swap(Gc.Le(Nat.add(m, b), a), Gc.Le(Nat.add(n, a), b), in.both(shown, notes, b, m, a, n, K.p2.fst(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y)), shown.rest(y, m0, shown, notes, ss, st)), i, has.in(notes, a, n, g)))

def front.shown(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +g: S.In(Front(y, s), a, n), +i: S.In(shown, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  Ap.swap(Gc.Le(Nat.add(m, b), a), Gc.Le(Nat.add(n, a), b), in.both(shown, S.Space.spans(y, s), b, m, a, n, Ap.spans.of(ss, y, l, s, shown, e, K.p2.snd(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y)), shown.rest(y, m0, shown, notes, ss, st))), i, front.in(y, s, a, n, g)))

# What a lane has
# ---------------

# where its watched frames are
def Watch(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, +base, _, _, _}:
      Nat.sub(base, 960n)

# the n words from a on are in its nursery, or in the spare words after it
def Free(+y: Rt.Layout, +s: S.Space, +a: Nat, +n: Nat) -> Data:
  Gc.And(Gc.Le(Ap.Space.start(s), a), Gc.Le(Nat.add(n, a), Ap.Space.near(y, s)))

def watch.in(+y: Rt.Layout, s: S.Space) -> S.In(Front(y, s), Watch(s), 960n):
  match s:
    case S.Space{+start, +lim, +base, +old, +rr, +yy}:
      Inl{(K.le.refl(Nat.sub(base, 960n)), K.le.refl(Nat.add(960n, Nat.sub(base, 960n))))}

def free.in(+y: Rt.Layout, s: S.Space, +a: Nat, +n: Nat, h: Free(y, s, a, n)) -> S.In(Front(y, s), a, n):
  match s h:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{+l, +r}:
      +e = Nat.add(Rt.Layout.spare(y), lim)
      Inr{Inl{(l, K.le.trans(Nat.add(n, a), e, Nat.add(Nat.sub(e, start), start), r, Ap.end.up(start, e)))}}

def watch.free.of(s: S.Space, +y: Rt.Layout, +l: Nat, +a: Nat, +n: Nat, od: N.Spaces.order([S.Lane{l, s}], y), r: Gc.Le(4n, Watch(s)), h: Free(y, s, a, n)) -> Gc.Le(Nat.add(960n, Watch(s)), a):
  match s od r h:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{Tuple{+b, _}, _} +r Tuple{+c, _}:
      K.le.trans(Nat.add(960n, Nat.sub(base, 960n)), base, a, (%K.add.comm(Nat.sub(base, 960n), 960n) : Gc.Le(_, base); sub.le(base, 960n, K.le.trans(1n, 4n, Nat.sub(base, 960n), {==}, r))), K.le.trans(base, start, a, b, c))

# Areas of the memory
# -------------------

def known.fits(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, st: Stands(y, m0, shown, notes, ss), +a: Nat, +n: Nat, +p: U32, +hp: Li.Le(U32.to_nat(p), Nat.double(n)), k: Known(ss, a, n)) -> Ar.Area.fits(Ar.Area{False{}, a, p}):
  match st k:
    case Tuple{_, (_, (_, +ft))} Tuple{+l, +r}:
      mem.fits(a, n, p, Top(ss), hp, r, l, ft)

def watch.free(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +a: Nat, +n: Nat, +h: Free(y, s, a, n)) -> Gc.Alt(Gc.Le(Nat.add(n, a), Watch(s)), Gc.Le(Nat.add(960n, Watch(s)), a)):
  match st:
    case (_, (_, (+od, _))):
      Inr{watch.free.of(s, y, l, a, n, order.of(ss, y, l, s, e, od), K.p2.fst(Gc.Le(4n, Watch(s)), Gc.Le(Nat.add(960n, Watch(s)), Top(ss)), front.known(y, m0, shown, notes, ss, st, l, s, e, Watch(s), 960n, watch.in(y, s))), h)}

# A frame of the machine, in the slice
# ------------------------------------

# k words of 64 bits from fp on are between the machine and the links
def Framed(+two: Nat, +fp: Nat, +k: Nat) -> Data:
  Gc.And(Gc.Le(64n, fp), Gc.Le(Nat.add(k, fp), Ln.Halves(two)))

def slice.fits.of(+two: Nat, h: Ar.Areas.fine(Ln.Areas(Ln.Halves(two)))) -> {Nu.fits(Nm.n32(), Nat.double(Nat.double(Ar.End(Ln.Halves(two), 128)))) == True{} : Bool}:
  match h:
    case (_, (_, ((+w, _), _))):
      w

def slice.apart.of(+two: Nat, h: Ar.Areas.fine(Ln.Areas(Ln.Halves(two)))) -> {Ar.Area.apart(Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, Ln.Halves(two), 128}) == True{} : Bool}:
  match h:
    case (_, ((+a, _), _)):
      a

def slice.fits(+two: Nat, +sm: Sw.Small(two)) -> {Nu.fits(Nm.n32(), Nat.double(Nat.double(Ar.End(Ln.Halves(two), 128)))) == True{} : Bool}:
  slice.fits.of(two, Ln.fine(two, sm))

def slice.apart(+two: Nat, +sm: Sw.Small(two)) -> {Ar.Area.apart(Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, Ln.Halves(two), 128}) == True{} : Bool}:
  slice.apart.of(two, Ln.fine(two, sm))

def frame.fits(+two: Nat, +fp: Nat, +k: Nat, +p: U32, +sm: Sw.Small(two), +hp: Li.Le(U32.to_nat(p), Nat.double(k)), h: Framed(two, fp, k)) -> Ar.Area.fits(Ar.Area{True{}, fp, p}):
  match h:
    case (_, +r):
      +q = U32.to_nat(p)
      +xs = {[fp, q, k, Ln.Halves(two)] : List<&2, Nat>}
      +a = {Li.E.d{Li.E.d{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}} : Li.E}
      +b = {Li.E.d{Li.E.d{Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.k{128n}}}} : Li.E}
      (Nu.fits.le(Nm.n32(), Nat.double(Nat.double(Ar.End(fp, p))), Nat.double(Nat.double(Ar.End(Ln.Halves(two), 128))), (%Li.ev.ex(a, xs) : Li.Le(_, Li.Ev(b, xs)); %Li.ev.ex(b, xs) : Li.Le(Li.ev(Li.E.ex(a), xs), _);
        Li.lin(xs, [Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Hy{8n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}}], Li.E.ex(a), Li.E.ex(b), {==}, (two.le(k, q, hp), (r, {==})))), slice.fits(two, sm)), {==})

def frame.machine(+two: Nat, +fp: Nat, +k: Nat, +p: U32, h: Framed(two, fp, k)) -> {Ar.Area.apart(Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, fp, p}) == True{} : Bool}:
  match h:
    case (+l, _):
      %Equal.sym(Bool, Nat.is_le(128n, Nat.double(fp)), True{}, (%Li.ev.ex(Li.E.d{Li.E.v{0n}}, [fp]) : Li.Le(128n, _); Li.lin([fp], [Li.Hy{2n, Li.Ex.k{64n}, Li.Ex.v{0n}}], Li.Ex.k{128n}, Li.E.ex(Li.E.d{Li.E.v{0n}}), {==}, (l, {==})))) : {_ || Nat.is_le(Ar.End(fp, p), 0n) == True{} : Bool}
      {==}

def frame.links(+two: Nat, +fp: Nat, +k: Nat, +p: U32, +hp: Li.Le(U32.to_nat(p), Nat.double(k)), h: Framed(two, fp, k)) -> {Ar.Area.apart(Ar.Area{True{}, Ln.Halves(two), 128}, Ar.Area{True{}, fp, p}) == True{} : Bool}:
  match h:
    case (_, +r):
      %Equal.sym(Bool, Nat.is_le(Ar.End(fp, p), Nat.double(Ln.Halves(two))), True{}, mem.end(fp, k, p, Ln.Halves(two), hp, r)) : {Nat.is_le(Ar.End(Ln.Halves(two), 128), Nat.double(fp)) || _ == True{} : Bool}
      K.or.t(Nat.is_le(Ar.End(Ln.Halves(two), 128), Nat.double(fp)))

# THE AREAS OF FINISH: the record of the own work, and the frame with the value
def finish.fine(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +two: Nat, +sm: Sw.Small(two), +id: Nat, +alt: Nat, +hi: Gc.Spots.has(notes, id, 6n), +ha: Framed(two, alt, 1n)) -> Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)):
  (({==}, {==}),
    ((slice.apart(two, sm), ({==}, (frame.machine(two, alt, 1n, 2, ha), Unit{}))), ((slice.fits(two, sm), {==}),
    (({==}, (frame.links(two, alt, 1n, 2, {==}, ha), Unit{})), (known.fits(y, m0, shown, notes, ss, st, id, 6n, 12, {==}, note.known(y, m0, shown, notes, ss, st, id, 6n, hi)),
    (({==}, Unit{}), (frame.fits(two, alt, 1n, 2, sm, {==}, ha),
    (Unit{}, Unit{}))))))))

# OF LEAVE: the record that the lane waits for, its free memory, and its watched frames
def leave.fine(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +two: Nat, +sm: Sw.Small(two), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +id: Nat, +a: Nat, +hi: Gc.Spots.has(notes, id, 6n), +hf: Free(y, s, a, 24n)) -> Ar.Areas.fine(Y.Areas(Ln.Halves(two), id, a, Watch(s))):
  (({==}, {==}),
    ((slice.apart(two, sm), ({==}, ({==}, ({==}, Unit{})))), ((slice.fits(two, sm), {==}),
    (({==}, ({==}, ({==}, Unit{}))), (known.fits(y, m0, shown, notes, ss, st, id, 6n, 12, {==}, note.known(y, m0, shown, notes, ss, st, id, 6n, hi)),
    ((mem.apart(id, 6n, 12, a, 24n, 48, {==}, {==}, note.front(y, m0, shown, notes, ss, st, l, s, e, id, 6n, a, 24n, hi, free.in(y, s, a, 24n, hf))), (mem.apart(id, 6n, 12, Watch(s), 960n, 1920, {==}, {==}, note.front(y, m0, shown, notes, ss, st, l, s, e, id, 6n, Watch(s), 960n, hi, watch.in(y, s))), Unit{})), (known.fits(y, m0, shown, notes, ss, st, a, 24n, 48, {==}, front.known(y, m0, shown, notes, ss, st, l, s, e, a, 24n, free.in(y, s, a, 24n, hf))),
    ((mem.apart(a, 24n, 48, Watch(s), 960n, 1920, {==}, {==}, watch.free(y, m0, shown, notes, ss, st, l, s, e, a, 24n, hf)), Unit{}), (known.fits(y, m0, shown, notes, ss, st, Watch(s), 960n, 1920, {==}, front.known(y, m0, shown, notes, ss, st, l, s, e, Watch(s), 960n, watch.in(y, s))),
    (Unit{}, Unit{}))))))))))

def few(k: Nat, h: L.Yes(Nat.is_le(k, 8n))) -> Li.Le(U32.to_nat(U32.from_nat(Nat.add(4n, Nat.mul(k, 4n)))), 48n):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+(+m):
      K.ff((Li.Le(U32.to_nat(U32.from_nat(Nat.add(4n, Nat.mul(9n+m, 4n)))), 48n)), h)

# OF ADOPT: the record of the own work, the place that was left, the watched frames, the frame of the next call, and the first word of the frame below the call
def adopt.fine(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Stands(y, m0, shown, notes, ss), +two: Nat, +sm: Sw.Small(two), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +id: Nat, +a: Nat, +fp: Nat, +g: Nat, +es: X.Ents(), +h8: L.Yes(Nat.is_le(List.length(&2, X.Ent, es), 8n)), +hi: Gc.Spots.has(notes, id, 6n), +ha: Gc.Spots.has(notes, a, 24n), +hf: Framed(two, fp, 2n), +hg: S.In(shown, g, 1n)) ->
    Ar.Areas.fine(X.Areas(Ln.Halves(two), id, a, Watch(s), fp, g, es)):
  (({==}, {==}),
    ((slice.apart(two, sm), ({==}, ({==}, ({==}, (frame.machine(two, fp, 2n, 4, hf), ({==}, Unit{})))))), ((slice.fits(two, sm), {==}),
    (({==}, ({==}, ({==}, (frame.links(two, fp, 2n, 4, {==}, hf), ({==}, Unit{}))))), (known.fits(y, m0, shown, notes, ss, st, id, 6n, 12, {==}, note.known(y, m0, shown, notes, ss, st, id, 6n, hi)),
    ((mem.apart(id, 6n, 12, a, 24n, U32.from_nat(Nat.add(4n, Nat.mul(List.length(&2, X.Ent, es), 4n))), {==}, few(List.length(&2, X.Ent, es), h8), note.note(y, m0, shown, notes, ss, st, id, 6n, a, 24n, {==}, hi, ha)), (mem.apart(id, 6n, 12, Watch(s), 960n, 1920, {==}, {==}, note.front(y, m0, shown, notes, ss, st, l, s, e, id, 6n, Watch(s), 960n, hi, watch.in(y, s))), ({==}, (mem.apart(id, 6n, 12, g, 1n, 2, {==}, {==}, note.shown(y, m0, shown, notes, ss, st, id, 6n, g, 1n, hi, hg)), Unit{})))), (known.fits(y, m0, shown, notes, ss, st, a, 24n, U32.from_nat(Nat.add(4n, Nat.mul(List.length(&2, X.Ent, es), 4n))), few(List.length(&2, X.Ent, es), h8), note.known(y, m0, shown, notes, ss, st, a, 24n, ha)),
    ((mem.apart(a, 24n, U32.from_nat(Nat.add(4n, Nat.mul(List.length(&2, X.Ent, es), 4n))), Watch(s), 960n, 1920, few(List.length(&2, X.Ent, es), h8), {==}, note.front(y, m0, shown, notes, ss, st, l, s, e, a, 24n, Watch(s), 960n, ha, watch.in(y, s))), ({==}, (mem.apart(a, 24n, U32.from_nat(Nat.add(4n, Nat.mul(List.length(&2, X.Ent, es), 4n))), g, 1n, 2, few(List.length(&2, X.Ent, es), h8), {==}, note.shown(y, m0, shown, notes, ss, st, a, 24n, g, 1n, ha, hg)), Unit{}))), (known.fits(y, m0, shown, notes, ss, st, Watch(s), 960n, 1920, {==}, front.known(y, m0, shown, notes, ss, st, l, s, e, Watch(s), 960n, watch.in(y, s))),
    (({==}, (mem.apart(Watch(s), 960n, 1920, g, 1n, 2, {==}, {==}, front.shown(y, m0, shown, notes, ss, st, l, s, e, Watch(s), 960n, g, 1n, watch.in(y, s), hg)), Unit{})), (frame.fits(two, fp, 2n, 4, sm, {==}, hf),
    (({==}, Unit{}), (known.fits(y, m0, shown, notes, ss, st, g, 1n, 2, {==}, shown.known(y, m0, shown, notes, ss, st, g, 1n, hg)),
    (Unit{}, Unit{}))))))))))))))

def sub.zero(p: Nat) -> {Nat.sub(1n+p, 0n) == 1n+Nat.sub(1n+p, 1n) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.one(a: Nat, b: Nat, h: Gc.Le(1n, Nat.sub(a, 1n+b))) -> {Nat.sub(a, b) == 1n+Nat.sub(a, 1n+b) : Nat}:
  match a b h:
    case 0n +b h:
      K.ff(({Nat.sub(0n, b) == 1n+Nat.sub(0n, 1n+b) : Nat}), h)
    case 1n+(+p) 0n h:
      sub.zero(p)
    case 1n+(+p) 1n+(+q) h:
      sub.one(p, q, h)

# the watched frame i is the word that the state means
def watch.word(s: S.Space, +i: Nat, h: Gc.Le(4n, Watch(s))) -> {S.Space.watch(s, i) == Nat.add(1n+i, Watch(s)) : Nat}:
  match s h:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} +h:
      %Equal.sym(Nat, Nat.sub(base, 959n), 1n+Nat.sub(base, 960n), sub.one(base, 959n, K.le.trans(1n, 4n, Nat.sub(base, 960n), {==}, h))) : {Nat.add(_, i) == Nat.add(1n+i, Nat.sub(base, 960n)) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(base, 960n), i), Nat.add(i, Nat.sub(base, 960n)), K.add.comm(Nat.sub(base, 960n), i))

# A frame of a call
# -----------------

# the state has the call of a lane at the depth 1, with frames of top words. So the first k words of its frame are between the machine and the links
def framed.of(bank: Bool, +top: Nat, +k: Nat, +h: Gc.Le(k, top)) -> Framed(Nat.double(top), Fr.Fp(1n, top, bank), k):
  match bank:
    case True{}:
      ((%Li.ev.ex(Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}, [top, k]) : Li.Le(64n, _); Li.lin([top, k], [], Li.Ex.k{64n}, Li.E.ex(Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}), {==}, {==})), (%Li.ev.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}}, [top, k]) : Li.Le(_, Nat.add(64n, Nat.mul(16n, Nat.double(top)))); %Li.ev.ex(Li.E.d{Li.E.v{0n}}, [top, k]) : Li.Le(Li.ev(Li.E.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}}), [top, k]), Nat.add(64n, Nat.mul(16n, _))); Li.lin([top, k], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.E.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}}), Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.E.ex(Li.E.d{Li.E.v{0n}})}}, {==}, (h, {==}))))
    case False{}:
      ((%Li.ev.ex(Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, [top, k]) : Li.Le(64n, _); Li.lin([top, k], [], Li.Ex.k{64n}, Li.E.ex(Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}), {==}, {==})), (%Li.ev.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}}, [top, k]) : Li.Le(_, Nat.add(64n, Nat.mul(16n, Nat.double(top)))); %Li.ev.ex(Li.E.d{Li.E.v{0n}}, [top, k]) : Li.Le(Li.ev(Li.E.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}}), [top, k]), Nat.add(64n, Nat.mul(16n, _))); Li.lin([top, k], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.E.ex(Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}}), Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.E.ex(Li.E.d{Li.E.v{0n}})}}, {==}, (h, {==}))))

def framed(+bank: Bool, +top: Nat, +two: Nat, +k: Nat, +e: {two == Nat.double(top) : Nat}, +h: Gc.Le(k, top)) -> Framed(two, Fr.Fp(1n, top, bank), k):
  %Equal.sym(Nat, two, Nat.double(top), e) : Framed(_, Fr.Fp(1n, top, bank), k)
  framed.of(bank, top, k, h)

def framed.alt(bank: Bool, +top: Nat, +two: Nat, +k: Nat, +e: {two == Nat.double(top) : Nat}, +h: Gc.Le(k, top)) -> Framed(two, Fr.Alt(1n, top, bank), k):
  match bank:
    case True{}:
      framed(False{}, top, two, k, e, h)
    case False{}:
      framed(True{}, top, two, k, e, h)
