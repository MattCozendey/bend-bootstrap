# What Show leaves as it was
# ==========================
#
#   buffers   LEMMA: the arrays and the program stay
#   zero      LEMMA: an upper half that is 0 and lies before the records stays 0. k: its word

import Base
import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_atop.bend as Ato
import ./lanes_shows_ends.bend as Ed
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_rest_held.bend as Heh
import ./lanes_rest_task.bend as Hta
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept_back.bend as Kb
import ./lanes_steps_known.bend as Kn
import ./lanes_shows_late.bend as La
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/state.bend as Lks
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_moved.bend as Mo2
import ./lanes_more_runs.bend as Mr
import ./lanes_more_zeros.bend as Mze
import ./lanes_next_call.bend as Nc
import ./lanes_more_news.bend as Ne
import ./lanes_start_saved.bend as Ns
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_record_code.bend as Rc
import ./lanes_records_kept.bend as Rk
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_show_code.bend as Scd
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ./lanes_watch.bend as Wa

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Writes in the first two buffers
# -------------------------------

def low(cs: St.Stores()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{St.Store{+c, _, _}, rest}:
      Bool.and(Bool.not(U32.is_eq(2, c)), Bool.and(Bool.not(U32.is_eq(3, c)), low(rest)))

def no(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b h:
    case True{} h:
      Equal.sym(Bool, False{}, True{}, h)
    case False{} _:
      {==}

def lows(cs: St.Stores(), +h: Yes(low(cs))) -> Gc.And(Kb.Low(cs, 2), Kb.Low(cs, 3)):
  match cs h:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{St.Store{+c, +i, +x}, +rest} +h:
      +a = {Bool.not(U32.is_eq(2, c)) : Bool}
      +b = {Bool.not(U32.is_eq(3, c)) : Bool}
      +r = {K.and.r(a, Bool.and(b, low(rest)), h) : Yes(Bool.and(b, low(rest)))}
      +t = {lows(rest, K.and.r(b, low(rest), r)) : Gc.And(Kb.Low(rest, 2), Kb.Low(rest, 3))}
      ((no(U32.is_eq(2, c), K.and.l(a, Bool.and(b, low(rest)), h)), Wa.fst(Kb.Low(rest, 2), Kb.Low(rest, 3), t)), (no(U32.is_eq(3, c), K.and.l(b, low(rest), r)), Wa.snd(Kb.Low(rest, 2), Kb.Low(rest, 3), t)))

def app(as: St.Stores(), +cs: St.Stores(), +h: Yes(low(as)), +g: Yes(low(cs))) -> Yes(low(Kn.Over(as, cs))):
  match as h:
    case Nil{} _:
      g
    case Con{St.Store{+c, +i, +x}, +rest} +h:
      +a = {Bool.not(U32.is_eq(2, c)) : Bool}
      +b = {Bool.not(U32.is_eq(3, c)) : Bool}
      +r = {K.and.r(a, Bool.and(b, low(rest)), h) : Yes(Bool.and(b, low(rest)))}
      K.and.i(a, Bool.and(b, low(Kn.Over(rest, cs))), K.and.l(a, Bool.and(b, low(rest)), h), K.and.i(b, low(Kn.Over(rest, cs)), K.and.l(b, low(rest), r), app(rest, cs, K.and.r(b, low(rest), r), g)))

def recs(r: Bool, k: Bool, +rel: U32, +i: U32, +hp: U32, +fl: U32, +fh: U32) -> Yes(low(Rc.Recs(r, k, rel, i, hp, fl, fh))):
  match r k:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def one(e: Rs.One, +rel: U32, +i: U32, +a: Nat) -> Yes(low(Rs.One.recs(e, rel, i, a))):
  match e:
    case Rs.One{+r, +k, _, _, +fl, +fh, _}:
      recs(r, k, rel, i, S.Bytes(a), fl, fh)

def all(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +h: Yes(low(cs))) -> Yes(low(Rs.All(es, rel, i, a, cs))):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      all(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), app(Rs.One.recs(e, rel, i, a), cs, one(e, rel, i, a), h))

def shorts(t: Bool, m: Bool, b3: Bool, b0: Bool, +rel: U32) -> Yes(low(Scd.Shorts(t, m, b3, b0, rel))):
  match t m b3 b0:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}

def nexts(q: Bool, g: Bool, +o: U32, +u: U32) -> Yes(low(Scd.Nexts(q, g, o, u))):
  match q g:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def moves(b: Bool, +hp: U32, +st: U32, +lm: U32) -> Yes(low(Scd.Moves(b, hp, st, lm))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat) -> Yes(low(Mdu.Hs(es, two, vs, v, hp))):
  +b = {Ak.Limit(v) : Bool}
  +p0 = {Mdu.P(es, hp) : U32}
  +q = {Mdu.Q(two, vs, v, p0) : Bool}
  +g = {Mdu.Gq(two, vs, v, p0) : Bool}
  +t = {Mdu.Tq(two, vs, v, p0) : Bool}
  +rel = {Gr.U(Sl.Slice.links(two)) : U32}
  +hq = {S.Bytes(Rs.All.end(es, hp)) : U32}
  +p = {Scd.Free(b, hq, Mdu.St0(v)) : U32}
  +o = {Scd.Free(b, Mdu.Tp(v), hq) : U32}
  +u = {U32.add(o, Mdu.Nb(two, vs, v)) : U32}
  +c0 = {Rs.All(es, rel, 0, hp, Nil{}) : St.Stores()}
  +mv = {Scd.Moves(b, hq, Mdu.St0(v), Mdu.Lm(v)) : St.Stores()}
  +fz = {Scd.Froze(p, o) : St.Stores()}
  +nx = {Scd.Nexts(q, g, o, u) : St.Stores()}
  app(Scd.Shorts(t, Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), rel), Kn.Over(nx, Kn.Over(fz, Kn.Over(mv, c0))), shorts(t, Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), rel),
    app(nx, Kn.Over(fz, Kn.Over(mv, c0)), nexts(q, g, o, u), app(fz, Kn.Over(mv, c0), {==}, app(mv, c0, moves(b, hq, Mdu.St0(v), Mdu.Lm(v)), all(es, rel, 0, hp, Nil{}, {==})))))

def puts(p: La.Two, +t: U32) -> Yes(low(La.Puts(p, t))):
  match p:
    case La.Two.none{}:
      {==}
    case La.Two.both{_, _}:
      {==}

def gives(g: Tax.Gave, +j: U32) -> Yes(low(Tax.Gives(g, j))):
  match g:
    case Tax.Gave.none{}:
      {==}
    case Tax.Gave.one{_, _}:
      {==}
    case Tax.Gave.two{_, _, _, _}:
      {==}

# The other buffers
# -----------------

def Two(+w: Bs(), +v: Bs()) -> Data:
  Gc.And(Sc.Buffer.same(w, v, 2), Sc.Buffer.same(w, v, 3))

def two.trans(+c: Bs(), +b: Bs(), +a: Bs(), h: Two(c, b), g: Two(b, a)) -> Two(c, a):
  (+h2, +h3) = h
  (+g2, +g3) = g
  (Equal.trans(Mb(), Mm.Buffers.at(c, 2), Mm.Buffers.at(b, 2), Mm.Buffers.at(a, 2), h2, g2), Equal.trans(Mb(), Mm.Buffers.at(c, 3), Mm.Buffers.at(b, 3), Mm.Buffers.at(a, 3), h3, g3))

def two.sym(+b: Bs(), +a: Bs(), h: Two(b, a)) -> Two(a, b):
  (+h2, +h3) = h
  (Equal.sym(Mb(), Mm.Buffers.at(b, 2), Mm.Buffers.at(a, 2), h2), Equal.sym(Mb(), Mm.Buffers.at(b, 3), Mm.Buffers.at(a, 3), h3))

def after(+cs: St.Stores(), +v: Bs(), +t: St.There(cs, v), +h: Yes(low(cs))) -> Two(St.After(cs, v), v):
  +l = {lows(cs, h) : Gc.And(Kb.Low(cs, 2), Kb.Low(cs, 3))}
  (Kb.after.same(cs, v, 2, t, Wa.fst(Kb.Low(cs, 2), Kb.Low(cs, 3), l)), Kb.after.same(cs, v, 3, t, Wa.snd(Kb.Low(cs, 2), Kb.Low(cs, 3), l)))

def sees.two(+two: Nat, +u: Bs(), +v: Bs(), h: Nc.Sees(two, u, v)) -> Two(u, v):
  ((_, (+a, +b)), _) = h
  (a, b)

def view.two(+v: Bs(), +bs: Bs(), +h: Sc.Shared.same(v, bs)) -> Two(v, bs):
  (Heh.two(v, bs, h), Heh.three(v, bs, h))

def side(+l: Nat, +two: Nat, +ws: List<&2, U32>, +z: Bs(), +us: Bs(), +v: Bs(), +h: Two(z, v), +sl: So.Sized(two, z), +vw: S.View.of(us, l, two, So.Out(two, ws, z))) -> Two(us, v):
  +o = {So.Out(two, ws, z) : Bs()}
  two.trans(us, o, v, two.sym(o, us, view.two(o, us, Hta.shared(us, l, two, o, vw))), two.trans(o, z, v, two.sym(z, o, sees.two(two, z, o, Ns.sees(two, ws, z, sl))), h))

# LEMMA
def buffers(+l: Nat, +two: Nat, +es: Rs.Ones(), +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +xs: List<&2, U32>, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +p: La.Two, +g1: Tax.Gave, +t: U32, +ws: List<&2, U32>, +ws2: List<&2, U32>, +us: Bs(), +bs2: Bs(), +a1: St.There(La.Puts(p, t), v), +a2: St.There(Tax.Gives(g1, Gr.U(i)), St.After(La.Puts(p, t), v)), +s1: So.Sized(two, Ed.Last(p, g1, t, i, v)), +w1: S.View.of(us, l, two, So.Out(two, ws, Ed.Last(p, g1, t, i, v))),
  +b1: St.There(Mdu.Hs(es, two, vs, v, hp), v), +b2: St.There(Ato.Cs(xs, bb, c), St.After(Mdu.Hs(es, two, vs, v, hp), v)), +b3: St.There(Tax.Gives(gg, Gr.U(i)), St.After(Ato.Cs(xs, bb, c), St.After(Mdu.Hs(es, two, vs, v, hp), v))), +s2: So.Sized(two, Mr.Last(gg, i, Ato.Cs(xs, bb, c), Mdu.Hs(es, two, vs, v, hp), v)), +w2: S.View.of(bs2, l, two, So.Out(two, ws2, Mr.Last(gg, i, Ato.Cs(xs, bb, c), Mdu.Hs(es, two, vs, v, hp), v)))) -> Two(bs2, us):
  +u1 = {St.After(La.Puts(p, t), v) : Bs()}
  +h1 = {St.After(Mdu.Hs(es, two, vs, v, hp), v) : Bs()}
  +h2 = {St.After(Ato.Cs(xs, bb, c), h1) : Bs()}
  +z1 = {Ed.Last(p, g1, t, i, v) : Bs()}
  +z2 = {Mr.Last(gg, i, Ato.Cs(xs, bb, c), Mdu.Hs(es, two, vs, v, hp), v) : Bs()}
  +q1 = {two.trans(z1, u1, v, after(Tax.Gives(g1, Gr.U(i)), u1, a2, gives(g1, Gr.U(i))), after(La.Puts(p, t), v, a1, puts(p, t))) : Two(z1, v)}
  +q2 = {two.trans(z2, h2, v, after(Tax.Gives(gg, Gr.U(i)), h2, b3, gives(gg, Gr.U(i))), two.trans(h2, h1, v, after(Ato.Cs(xs, bb, c), h1, b2, {==}), after(Mdu.Hs(es, two, vs, v, hp), v, b1, shown(es, two, vs, v, hp)))) : Two(z2, v)}
  two.trans(bs2, v, us, side(l, two, ws2, z2, bs2, v, q2, s2, w2), two.sym(us, v, side(l, two, ws, z1, us, v, q1, s1, w1)))

# A word before the records
# -------------------------

def clear(r: Bool, k: Bool, +m: Nat, +a: Nat, +h: Gc.Le(1n+m, Nat.double(a))) -> Rs.Clear(r, k, m, a):
  match r k:
    case True{} True{}:
      Inl{h}
    case False{} _:
      Unit{}
    case True{} False{}:
      Unit{}

def not.one(e: Rs.One, +rel: U32, +i: U32, +a: Nat, +m: Nat, +sz: Nat, +f: Mze.Small(sz), +r: Rs.Room(a, sz), +h: Gc.Le(1n+m, Nat.double(a))) -> {St.Not(Rs.One.recs(e, rel, i, a), 1, Gr.U(m)) == True{} : Bool}:
  match e:
    case Rs.One{+x, +k, _, _, +fl, +fh, _}:
      Rs.not.recs(x, k, rel, i, fl, fh, a, m, sz, f, r, clear(x, k, m, a, h))

def double.le(+a: Nat, +b: Nat, +m: Nat, +h: Gc.Le(a, b), +g: Gc.Le(1n+m, Nat.double(a))) -> Gc.Le(1n+m, Nat.double(b)):
  Li.le([a, b, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{0n}}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}, (g, (h, (h, Unit{}))), {==})

def before(es: Rs.Ones(), +rel: U32, +i: U32, +a: Nat, +cs: St.Stores(), +v: Bs(), +m: Nat, +sz: Nat, +f: Mze.Small(sz), s: Rs.Slots(es, i, rel, v, a, sz), +h: Gc.Le(1n+m, Nat.double(a)), +g: {St.Get(cs, v, 1, Gr.U(m)) == Some{0} : Mu()}) -> {St.Get(Rs.All(es, rel, i, a, cs), v, 1, Gr.U(m)) == Some{0} : Mu()}:
  match es s:
    case Nil{} _:
      g
    case Con{+e, +rest} Tuple{Tuple{_, Tuple{_, +r}}, s}:
      before(rest, rel, U32.inc(i), Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, i, a), cs), v, m, sz, f, s, double.le(a, Rs.Next(e, a), m, Rk.next.le(e, a), h), Mze.skip(Rs.One.recs(e, rel, i, a), cs, v, Gr.U(m), not.one(e, rel, i, a, m, sz, f, r, h), g))

def Odd(+k: Nat) -> Nat:
  Mze.At(k, 1n)

def room.le(+k: Nat, +hp: Nat, +sz: Nat, +h: Gc.Le(k, hp), +r: Rs.Room(hp, sz)) -> Rs.Room(k, sz):
  Li.le([k, hp, sz], [Li.Two{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{12n}}, Li.E.v{2n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.v{2n}, (r, (h, (h, Unit{}))), {==})

def fits(+k: Nat, +sz: Nat, +f: Mze.Small(sz), +r: Rs.Room(k, sz)) -> Pc.Fits(Odd(k)):
  Mze.fits(k, 1n, sz, f, r, {==})

def fits.even(+k: Nat, +sz: Nat, +f: Mze.Small(sz), +r: Rs.Room(k, sz)) -> Pc.Fits(Nat.double(k)):
  Mze.fits.spot(k, k, sz, f, r, K.le.refl(k))

def tops(+xs: List<&2, U32>, +bb: Nat, +c: Nat, +k: Nat, +fx: Pc.Fits(Odd(k)), +f1: Pc.Fits(Nat.double(bb)), +f2: Pc.Fits(Nat.double(Td2.Late(bb)))) -> {St.Not(Ato.Cs(xs, bb, c), 1, Gr.U(Odd(k))) == True{} : Bool}:
  +x = {Odd(k) : Nat}
  +k2 = {Td2.Late(bb) : Nat}
  %Equal.sym(Bool, U32.is_eq(Lks.At(k2), Gr.U(x)), False{}, Mo2.apart(x, k2, fx, f2, Mo2.odd.if(Nat.is_lt(k, k2), k, k2, {==}))) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(Lks.At(bb), Gr.U(x))), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Lks.At(bb), Gr.U(x)), False{}, Mo2.apart(x, bb, fx, f1, Mo2.odd.if(Nat.is_lt(k, bb), k, bb, {==}))) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

def up.is(+k: Nat) -> {U32.add(Lks.At(k), 1) == Gr.U(Odd(k)) : U32}:
  %Equal.sym(U32, Lks.At(k), Gr.U(Nat.double(k)), Lks.at.u(k)) : {U32.add(_, 1) == Gr.U(Odd(k)) : U32}
  %Gr.nat(Nat.double(k), 1n) : {_ == Gr.U(Odd(k)) : U32}
  {==}

def odd.le(+k: Nat, +hp: Nat, +h: Gc.Le(1n+k, hp)) -> Gc.Le(1n+Odd(k), Nat.double(hp)):
  Li.le([k, hp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})

# LEMMA
def zero(+es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +gg: Tax.Gave, +i: Nat, +us: Bs(), +bs2: Bs(), +sz: Nat, +k: Nat, +f: Mze.Small(sz), +r: Rs.Room(hp, sz), +s: Rs.Slots(es, 0, Gr.U(Sl.Slice.links(two)), v, hp, sz), +p: Mze.Passed(es, two, vs, v, hp, bb, c, gg, i, bs2), +m: Mo2.Moved(v, us, bb), +lk: Gc.Le(1n+k, hp), +lo: Gc.Le(Nat.add(960n, bb), hp), +h: {Me.Read(us, 1, U32.add(Lks.At(k), 1)) == Some{0} : Mu()}) -> {Me.Read(bs2, 1, U32.add(Lks.At(k), 1)) == Some{0} : Mu()}:
  ((+tt, +th), (+tg, (+sm, _))) = p
  +x = {Gr.U(Odd(k)) : U32}
  +kl = {K.le.trans(k, 1n+k, hp, K.le.right(1n, k), lk) : Gc.Le(k, hp)}
  +l2 = {K.le.trans(Td2.Late(bb), Nat.add(960n, bb), hp, K.le.right(1n, Td2.Late(bb)), lo) : Gc.Le(Td2.Late(bb), hp)}
  +l1 = {K.le.trans(bb, Td2.Late(bb), hp, K.le.right(959n, bb), l2) : Gc.Le(bb, hp)}
  +fx = {fits(k, sz, f, room.le(k, hp, sz, kl, r)) : Pc.Fits(Odd(k))}
  +f1 = {fits.even(bb, sz, f, room.le(bb, hp, sz, l1, r)) : Pc.Fits(Nat.double(bb))}
  +f2 = {fits.even(Td2.Late(bb), sz, f, room.le(Td2.Late(bb), hp, sz, l2, r)) : Pc.Fits(Nat.double(Td2.Late(bb)))}
  +g = {(%up.is(k) : {Me.Read(us, 1, _) == Some{0} : Mu()}; h) : {Me.Read(us, 1, x) == Some{0} : Mu()}}
  +e = {Mo2.odd(v, us, bb, k, 0, m, fx, f1, f2, g) : {Me.Read(v, 1, x) == Some{0} : Mu()}}
  %Equal.sym(U32, U32.add(Lks.At(k), 1), x, up.is(k)) : {Me.Read(bs2, 1, _) == Some{0} : Mu()}
  Mze.read(gg, i, Mbh.Ts(es, two, vs, v, hp, bb, c), Mdu.Hs(es, two, vs, v, hp), v, bs2, x, tt, th, tops(Mbh.Xs(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), bb, c, k, fx, f1, f2), tg, sm, Mze.shown(es, two, vs, v, hp, x, before(es, Gr.U(Sl.Slice.links(two)), 0, hp, Nil{}, v, Odd(k), sz, f, s, odd.le(k, hp, lk), e)))

# what moved up to o, moved up to w, when the memory is the same
def seen(+v: Bs(), +o: Bs(), +w: Bs(), +bb: Nat, h: Mo2.Moved(v, o, bb), +e: Sc.Buffer.same(o, w, 1)) -> Mo2.Moved(v, w, bb):
  (+p, (+t, (+a, (+b, +c)))) = h
  (p, (t, (a, (b, Equal.trans(Mb(), Mm.Buffers.at(St.After(La.Puts(p, t), v), 1), Mm.Buffers.at(o, 1), Mm.Buffers.at(w, 1), c, e)))))
