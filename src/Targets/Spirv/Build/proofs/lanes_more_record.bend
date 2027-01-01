# The record that the save looks at, after Show
# =============================================
#
# k: the count of entries that the lane had seen; the new entries stand from k on. LEMMA first: behind Show the record of the entry k is that of the first new entry, when there is one. This is First of ./lanes_more_marks.bend for the memory at the end (Mem of ./lanes_more_passed.bend).

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_ends.bend as Ed
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_marks.bend as Mma
import ./lanes_more_runs.bend as Mr
import ./lanes_shows_memory.bend as My
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_shows_own.bend as Ow
import ./lanes_shows_pads.bend as Pa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ./lanes_shows_quiet.bend as Qu
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Shc
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa
import ./lanes_shows_links.bend as Lkk

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# a word of the board that the last stores do not touch
def far(+gg: Tax.Gave, +i: Nat, +ts: St.Stores(), +hs: St.Stores(), +v: Bs(), +x: U32, +tg: St.There(Tax.Gives(gg, Gr.U(i)), v), +tt: St.There(ts, v), +th: St.There(hs, v), +n1: {St.Not(Tax.Gives(gg, Gr.U(i)), 0, x) == True{} : Bool}, +n2: {St.Not(ts, 0, x) == True{} : Bool}) -> {Me.Read(Mr.Last(gg, i, ts, hs, v), 0, x) == St.Get(hs, v, 0, x) : Mu()}:
  +a = Sx.there.after(ts, hs, v, th, tt)
  Equal.trans(Mu(), Me.Read(Mr.Last(gg, i, ts, hs, v), 0, x), Me.Read(St.After(ts, St.After(hs, v)), 0, x), St.Get(hs, v, 0, x), St.kept(Tax.Gives(gg, Gr.U(i)), St.After(ts, St.After(hs, v)), 0, x, Sx.there.after(Tax.Gives(gg, Gr.U(i)), ts, St.After(hs, v), a, Sx.there.after(Tax.Gives(gg, Gr.U(i)), hs, v, th, tg)), n1),
    Equal.trans(Mu(), Me.Read(St.After(ts, St.After(hs, v)), 0, x), Me.Read(St.After(hs, v), 0, x), St.Get(hs, v, 0, x), St.kept(ts, St.After(hs, v), 0, x, a, n2), St.get(hs, v, 0, x, th)))

# the place of the record k
def At(+two: Nat, +k: Nat) -> U32:
  U32.add(Gr.U(Lk(two)), Gr.U(Rl.Rec(k)))

def no(+gg: Tax.Gave, +i: Nat, +two: Nat, +k: Nat, +ks: Rl.Links(Lk(two)), +l8: Gc.Le(1n+k, 8n), +lo: Gc.Le(64n, i), +ft: Pc.Fits(Lk(two)), +w: Tax.Within(gg, i, Ed.Lk(two))) -> {St.Not(Tax.Gives(gg, Gr.U(i)), 0, At(two, k)) == True{} : Bool}:
  %Gr.nat(Lk(two), Rl.Rec(k)) : {St.Not(Tax.Gives(gg, Gr.U(i)), 0, _) == True{} : Bool}
  Ed.no.frame(gg, Nat.add(Lk(two), Rl.Rec(k)), i, Lk(two), lo, Rl.fits(Lk(two), Rl.Rec(k), ks, K.le.trans(1n+Rl.Rec(k), 80n, 128n, Ow.rec.hi(k, l8), {==})), ft, Inr{K.le.add(Lk(two), Rl.Rec(k))}, w)

# the stores of the records: the word of the record k
def shown(+ps: Rs.Ones(), +ys: Rs.Ones(), +qs: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +two: Nat, +k: Nat, +a: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +v: Bs(), +ks: Rl.Links(Lk(two)), +l8: Gc.Le(1n+k, 8n), +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ek: {k == Pa.Up(ps, 0n) : Nat}) ->
  {St.Get(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(Lk(two)), hp, tp, st, lm, nb, Rs.All(Pa.Pads(ps, ys, qs), Gr.U(Lk(two)), 0, a, Nil{})), v, 0, At(two, k)) == St.Get(Rs.All(ys, Gr.U(Lk(two)), Gr.U(k), a, Nil{}), v, 0, At(two, k)) : Mu()}:
  +c = Rs.All(Pa.Pads(ps, ys, qs), Gr.U(Lk(two)), 0, a, Nil{})
  Equal.trans(Mu(), St.Get(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(Lk(two)), hp, tp, st, lm, nb, c), v, 0, At(two, k)), St.Get(c, v, 0, At(two, k)), St.Get(Rs.All(ys, Gr.U(Lk(two)), Gr.U(k), a, Nil{}), v, 0, At(two, k)),
    Lkk.shown(b, q, g, t, m, b3, b0, Lk(two), hp, tp, st, lm, nb, c, v, Rl.Rec(k), ks, K.le.trans(1n+Rl.Rec(k), 80n, 128n, Ow.rec.hi(k, l8), {==}), Lkk.free(Rl.Rec(k), Ow.rec.lo(k), Ow.rec.hi(k, l8))),
    (%Equal.sym(Nat, k, Pa.Up(ps, 0n), ek) : {St.Get(c, v, 0, At(two, k)) == St.Get(Rs.All(ys, Gr.U(Lk(two)), Gr.U(_), a, Nil{}), v, 0, At(two, k)) : Mu()}; Equal.cong(St.Stores(), Mu(), z => St.Get(z, v, 0, At(two, k)), c, Rs.All(ys, Gr.U(Lk(two)), Gr.U(Pa.Up(ps, 0n)), a, Nil{}), Pa.recs(ps, ys, qs, Gr.U(Lk(two)), a, Nil{}, hq, hr))))

def given.offer(+of: S.Offer, +fs: S.Frames(), +m: Nat, +c: Nat, +fl: U32, +fh: U32, +fw: U32, +rest: Rl.News(), +cs: St.Stores(), +v: Bs(), +lk: Nat, +i: U32, +a: Nat, h: Rl.Offers(Rl.Entries(Con{Rl.New.offer{of, fs, m, c, fl, fh, fw}, rest}, a), cs, v, lk, i)) -> Rl.Said(cs, v, lk, i, S.Bytes(a)):
  ((+x, _), _) = h
  x

def given.closed(+f: Fl.Frame, +fs: S.Frames(), +m: Nat, +c: Nat, +fl: U32, +fh: U32, +fw: U32, +rest: Rl.News(), +cs: St.Stores(), +v: Bs(), +lk: Nat, +i: U32, +a: Nat, h: Rl.Offers(Rl.Entries(Con{Rl.New.closed{f, fs, m, c, fl, fh, fw}, rest}, a), cs, v, lk, i)) -> Rl.Said(cs, v, lk, i, 0):
  ((+x, _), _) = h
  x

def given(x: Rl.New, +rest: Rl.News(), +cs: St.Stores(), +v: Bs(), +lk: Nat, +i: U32, +a: Nat, h: Rl.Offers(Rl.Entries(Con{x, rest}, a), cs, v, lk, i)) -> Rl.Said(cs, v, lk, i, Rl.Given(x, a)):
  match x h:
    case Rl.New.offer{+of, +fs, +m, +c, +fl, +fh, +fw} h:
      given.offer(of, fs, m, c, fl, fh, fw, rest, cs, v, lk, i, a, h)
    case Rl.New.closed{+f, +fs, +m, +c, +fl, +fh, +fw} h:
      given.closed(f, fs, m, c, fl, fh, fw, rest, cs, v, lk, i, a, h)

def one(+k: Nat, +n: Nat) -> Gc.Le(1n+k, Nat.add(k, 1n+n)):
  Li.le([k, n], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==})

def val(+m: Mu(), +n: Mu(), +x: U32, +e: {m == n : Mu()}, +f: {n == Some{x} : Mu()}) -> {Pw.Val(m) == x : U32}:
  Equal.cong(Mu(), U32, z => Pw.Val(z), m, Some{x}, Equal.trans(Mu(), m, n, Some{x}, e, f))

# LEMMA
def first(xs: Rl.News(), +ps: Rs.Ones(), +qs: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Bs(), +hp: Nat, +ts: St.Stores(), +gg: Tax.Gave, +i: Nat, +k: Nat, +sz: So.Sized(two, v), +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ek: {k == Pa.Up(ps, 0n) : Nat}, +l8: Gc.Le(Nat.add(k, Rl.Count(Rl.Ones(xs))), 8n), +lo: Gc.Le(64n, i), +w: Tax.Within(gg, i, Ed.Lk(two)),
  +tt: St.There(ts, v), +th: St.There(Mdu.Hs(My.Es(ps, xs, qs), two, vs, v, hp), v), +n2: {St.Not(ts, 0, At(two, k)) == True{} : Bool}) -> Mma.First(xs, hp, Pw.Val(Me.Read(Mr.Last(gg, i, ts, Mdu.Hs(My.Es(ps, xs, qs), two, vs, v, hp), v), 0, So.At.rec(two, Gr.U(k))))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +xs = {Con{x, rest} : Rl.News()}
      +hs = {Mdu.Hs(My.Es(ps, xs, qs), two, vs, v, hp) : St.Stores()}
      +ks = So.links.of(two, v, sz)
      +kk = {K.le.trans(1n+k, Nat.add(k, Rl.Count(Rl.Ones(xs))), 8n, one(k, Rl.Count(Rl.Ones(rest))), l8) : Gc.Le(1n+k, 8n)}
      +k8 = {K.le.trans(k, 1n+k, 8n, K.le.right(1n, k), kk) : Gc.Le(k, 8n)}
      +p = Mdu.P(My.Es(ps, xs, qs), hp)
      +r1 = {far(gg, i, ts, hs, v, At(two, k), Qu.values(gg, two, v, i, sz, w), tt, th, no(gg, i, two, k, ks, kk, lo, Ed.fits.links(two, Wa.fst({Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()}, sz)), w), n2) : {Me.Read(Mr.Last(gg, i, ts, hs, v), 0, At(two, k)) == St.Get(hs, v, 0, At(two, k)) : Mu()}}
      +r2 = {shown(ps, Rl.Ones(xs), qs, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), two, k, hp, S.Bytes(Rs.All.end(My.Es(ps, xs, qs), hp)), Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), v, ks, kk, hq, hr, ek) : {St.Get(hs, v, 0, At(two, k)) == St.Get(Rs.All(Rl.Ones(xs), Gr.U(Lk(two)), Gr.U(k), hp, Nil{}), v, 0, At(two, k)) : Mu()}}
      +r3 = {given(x, rest, Rs.All(Rl.Ones(xs), Gr.U(Lk(two)), Gr.U(k), hp, Nil{}), v, Lk(two), Gr.U(Rl.Rec(k)), hp, Rl.offers(xs, Lk(two), k, hp, Nil{}, v, ks, l8)) : {St.Get(Rs.All(Rl.Ones(xs), Gr.U(Lk(two)), Gr.U(k), hp, Nil{}), v, 0, At(two, k)) == Some{Rl.Given(x, hp)} : Mu()}}
      %So.rec.link(two, k, k8) : {Pw.Val(Me.Read(Mr.Last(gg, i, ts, hs, v), 0, _)) == Rl.Given(x, hp) : U32}
      val(Me.Read(Mr.Last(gg, i, ts, hs, v), 0, At(two, k)), St.Get(hs, v, 0, At(two, k)), Rl.Given(x, hp), r1, Equal.trans(Mu(), St.Get(hs, v, 0, At(two, k)), St.Get(Rs.All(Rl.Ones(xs), Gr.U(Lk(two)), Gr.U(k), hp, Nil{}), v, 0, At(two, k)), Some{Rl.Given(x, hp)}, r2, r3))
