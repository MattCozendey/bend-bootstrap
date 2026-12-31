# roles: the calls that wait in a helper: the laws hold
# =====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./queue_facts.bend as Qf
import ./queue_links.bend as Ql
import ./queue_run.bend as Qr
import ./queue_spec.bend as Q
import ./queue_stays.bend as Sy
import ./queue_submit.bend as Qs
import ../main.bend as Ma
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./field_spec.bend as S
import ./queue_cancel.bend as Qc
import ./block_one.bend as On
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./queue_next.bend as Qn
import ../../../Pair/body.bend as B
import ./queue_laws.bend as Lw

# Steps
# -----

def many.of(+n: Nat, +q: Nat, +h: Gc.Le(Nat.add(16n, Nat.mul(8n, n)), 2n+q)) -> Gc.Le(Nat.mul(2n, n), q):
  L.lin([n, q], L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, L.V{1n}, [L.F{L.P{L.C{16n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}}, L.P{L.C{2n}, L.V{1n}}}], (h, Unit{}), {==})

def two.le(+q: Nat, +h: Gc.Le(Q.Steps(), q)) -> Gc.Le(2n, q):
  K.le.trans(2n, Q.Steps(), q, K.le.trans(2n, 16n, Q.Steps(), {==}, K.le.add(16n, Nat.mul(8n, Nu.Room()))), h)

def two.is(+q: Nat, +h: Gc.Le(Q.Steps(), q)) -> {2n+Nat.sub(q, 2n) == q : Nat}:
  K.le.sub(2n, q, two.le(q, h))

def mul.ge(n: Nat, +s: Nat) -> Gc.Le(n, Nat.mul(n, 1n+s)):
  match n:
    case 0n: {==}
    case 1n+(+p): K.le.trans(p, Nat.mul(p, 1n+s), Nat.add(s, Nat.mul(p, 1n+s)), mul.ge(p, s), L.le.up(s, Nat.mul(p, 1n+s)))

def round.of(+n: Nat, +z: Nat, +c: Nat, +l: Nat, +q: Nat, +y: Nat, +ny: Gc.Le(n, y), +ec: {c == Nat.mul(2n, z) : Nat}, +h: Gc.Le(Nat.add(Nat.add(Nat.add(16n, Nat.mul(8n, z)), y), l), q)) -> Gc.Le(Nat.add(n, 3n+Nat.add(c, l)), q):
  %Equal.sym(Nat, c, Nat.mul(2n, z), ec) : Gc.Le(Nat.add(n, 3n+Nat.add(_, l)), q)
  L.lin([n, z, l, q, y], L.P{L.V{0n}, L.P{L.C{3n}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}}, L.V{3n}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.P{L.P{L.P{L.C{16n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}}}}, L.V{4n}}, L.V{2n}}, L.V{3n}}], (ny, (h, Unit{})), {==})

def rounds(+n: Nat, +l: Nat, +q: Nat, +h: Gc.Le(Nat.add(Nat.mul(1n+n, Q.Steps()), l), q)) -> Gc.Le(Nat.add(n, 3n+Nat.add(Qs.Count(), l)), q):
  round.of(n, Nu.Room(), Qs.Count(), l, q, Nat.mul(n, Q.Steps()), mul.ge(n, Nat.add(15n, Nat.mul(8n, Nu.Room()))), Nu.count.is(), h)

# From the parts to the talk
# --------------------------

def has.of(+got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(),
  +eo: {open == Nil{} : Pr.Table(Pr.Open)}, h: Qs.Has(got, work, cs, run, qs, ss, m)) -> H.Worker.has(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, run, Nil{}, qs, ss, m):
  match h:
    case Tuple{hg, Tuple{Tuple{_, hd}, more}}: (hg, ((eo, hd), more))

def knew.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +eo: {open == Nil{} : Pr.Table(Pr.Open)}, +run: List<&2, H.Call>, +m: T.Mem(), +e0: Nat, +j0: Nat, +z: Nt.Res, h: Qs.Took(a, r, g, new, old, cs, got, work, run, m, e0, j0, z)) -> Q.Knew(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, run, m, e0, j0, z):
  match h:
    case Tuple{+n, Tuple{+qs, Tuple{+ss, Tuple{+xs, Tuple{e, Tuple{tb, Tuple{hs, kp}}}}}}}: (n, (qs, (e, ((ss, (xs, (tb, has.of(got, sent, lent, wait, open, work, rest, asked, cs, run, qs, ss, n, eo, hs)))), kp))))

# Submit
# ------

def Said(+t: Pr.Talk, +u: Pr.Talk) -> Data:
  {t == u : Pr.Talk}

def heard.talk(h: Pr.Heard) -> Pr.Talk:
  match h:
    case Pr.Heard{t, _}: t

def heard.is(+h: Pr.Heard, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, e: {Some{h} == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> {heard.talk(h) == u : Pr.Talk}:
  Equal.cong(Pr.Heard, Pr.Talk, y => heard.talk(y), h, Pr.Heard{u, cl}, K.some.inj(Pr.Heard, h, Pr.Heard{u, cl}, e))

def submit.said(x: Qf.Item(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +k: U32, +o: Pa.Offer, +u: Pr.Talk, +cl: List<&2, Pr.Claim>,
  e: {Maybe.map(&2, Pa.Offer, Pr.Heard, (+o1) => Pr.Heard{Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Pr.Table.put(~Pa.Offer, work, k, o1), rest, asked}, [Pr.Claim.real{o1}]}, Pr.Work.new(x, Some{B.Item.call{o}})) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) ->
  Gc.And({x == None{} : Qf.Item()}, {Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked} == u : Pr.Talk}):
  match x e:
    case None{} e1: ({==}, heard.is(Pr.Heard{Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Pr.Table.put(~Pa.Offer, work, k, o), rest, asked}, [Pr.Claim.real{o}]}, u, cl, e1))
    case Some{+y} e1: K.none.some(Pr.Heard, Gc.And({Some{y} == None{} : Qf.Item()}, {Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked} == u : Pr.Talk}), Pr.Heard{u, cl}, e1)

def submitted(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +eo: {open == Nil{} : Pr.Table(Pr.Open)}, +run: List<&2, H.Call>, +k: U32, +m: T.Mem(), +e0: Nat, +j0: Nat, +z: Nt.Res, h: Qs.Done(a, r, g, new, old, cs, got, work, run, m, k, e0, j0, z)) -> Q.Submitted(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, run, k, m, e0, j0, z):
  match h:
    case Inl{h1}: Inl{h1}
    case Inr{h1}: Inr{knew.of(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, eo, run, m, e0, j0, z, h1)}

def submit.parts(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), has: H.Worker.has(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, run, Nil{}, qs, ss, m), +k: U32, +o: Pa.Offer, +w: Nt.Wd, +v: Fl.Val, +md: H.Next.made(Some{o}, cs, v), +gv: {Re.Val.is_good(v, Re.Place.value{}) == True{} : Bool}, +hv: Ah.Holds(Re.Tree.of(v), m, new, old, w), +no: {Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +q: Nat, +many: Gc.Le(Nat.mul(2n, Nu.Room()), q)) ->
  Q.Submitted(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked}, run, k, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs)):
  match fine has:
    case Tuple{Tuple{+la, +low}, Tuple{+pl, Tuple{+hn1, Tuple{+hs1, Tuple{+hc1, Tuple{+hp, Tuple{+hf1, Tuple{+ht, _}}}}}}}} Tuple{+hg, Tuple{Tuple{+ho, +hd}, Tuple{Tuple{+hb, Tuple{+hf, +hl}}, Tuple{Tuple{+hr, _}, Tuple{+hs, +hn}}}}}:
      submitted(b, a, end, r, g, new, old, cs, fs, got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked, ho, run, k, m, e0, j0, Qr.Run(b, 2n+q, k, w, m, r, g, fs),
        Qs.submit.at(b, a, end, r, g, new, old, cs, fs, la, low, pl, hs1, hp, e0, j0, past, m, ss, xs, tb, got, work, run, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, o, w, v, md, gv, hv, no, q, many))

def submit.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), +fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), +k: U32, +o: Pa.Offer, +u: Pr.Talk, +w: Nt.Wd, +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +q: Nat, +steps: Gc.Le(Q.Steps(), q), knows: Q.Knows(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, run, qs, m), held: Q.Call.held(Q.Place{b, a, end, r, g, new, old, cs, fs}, o, m, w),
  said: Gc.And({Pr.Table.get(~Pa.Offer, work, k) == None{} : Qf.Item()}, {Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked} == u : Pr.Talk})) -> Q.Submitted(Q.Place{b, a, end, r, g, new, old, cs, fs}, u, run, k, m, e0, j0, Qr.Run(b, q, k, w, m, r, g, fs)):
  match knows held said:
    case Tuple{+ss, Tuple{+xs, Tuple{+tb, has}}} Tuple{+v, Tuple{+md, Tuple{+gv, +hv}}} Tuple{+no, +eu}:
      %eu : Q.Submitted(Q.Place{b, a, end, r, g, new, old, cs, fs}, _, run, k, m, e0, j0, Qr.Run(b, q, k, w, m, r, g, fs))
      +e2 = two.is(q, steps)
      %e2 : Q.Submitted(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, Pr.Wait.none{}, open, Qf.Work(Some{o}, work, k), rest, asked}, run, k, m, e0, j0, Qr.Run(b, _, k, w, m, r, g, fs))
      submit.parts(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, run, qs, m, ss, xs, tb, fine, has, k, o, w, v, md, gv, hv, no, e0, j0, past, Nat.sub(q, 2n), many.of(Nu.Room(), Nat.sub(q, 2n), (%Equal.sym(Nat, 2n+Nat.sub(q, 2n), q, e2) : Gc.Le(Q.Steps(), _); steps)))

def submit(p: Q.Place, t: Pr.Talk, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), fine: Q.Place.fine(p), knows: Q.Knows(p, t, run, qs, m), +k: U32, +o: Pa.Offer, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, said: {Pr.Talk.submit(t, k, Some{Pr.Landed{Pr.Talk.got(t), Some{B.Item.call{o}}}}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, +w: Nt.Wd, held: Q.Call.held(p, o, m, w), +e0: Nat, +j0: Nat, past: Q.Place.past(p, e0), +q: Nat, +steps: Gc.Le(Q.Steps(), q)) ->
  Q.Submitted(p, u, run, k, m, e0, j0, Q.Place.run(p, q, b => Wk.Code.submit(b), [S.Wd.u32(k), w], m)):
  match p t fine knows said held past:
    case Q.Place{+b, +a, +end, +r, +g, +new, +old, +cs, +fs} Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +fine1 knows1 said1 held1 +past1:
      submit.of(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, run, qs, m, fine1, k, o, u, w, e0, j0, past1, q, steps, knows1, held1, submit.said(Pr.Table.get(~Pa.Offer, work, k), got, sent, lent, wait, open, work, rest, asked, k, o, u, cl, said1))

def Lw.helper.submit(p, fine, t, run, qs, m, knows, k, o, u, cl, said, w, held, e, j, past, q, steps):
  submit(p, t, run, qs, m, fine, knows, k, o, u, cl, said, w, held, e, j, past, q, steps)

# Cancel
# ------

def cancel.said(x: Bool, +h: Pr.Heard, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, e: {Bool.pick(Maybe<&2, Pr.Heard>, x, Some{h}, None{}) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}) -> {heard.talk(h) == u : Pr.Talk}:
  match x e:
    case True{} e1: heard.is(h, u, cl, e1)
    case False{} e1: K.none.some(Pr.Heard, {heard.talk(h) == u : Pr.Talk}, Pr.Heard{u, cl}, e1)

def without.nil(+open: Pr.Table(Pr.Open), +k: U32, +eo: {open == Nil{} : Pr.Table(Pr.Open)}) -> {Pr.Opens.without(open, k) == Nil{} : Pr.Table(Pr.Open)}:
  %Equal.sym(Pr.Table(Pr.Open), open, Nil{}, eo) : {Pr.Opens.without(_, k) == Nil{} : Pr.Table(Pr.Open)}
  {==}

def canceled(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +eo: {open == Nil{} : Pr.Table(Pr.Open)}, +run: List<&2, H.Call>, +m: T.Mem(), +e0: Nat, +j0: Nat, +z: Nt.Res, h: Qc.Ended(a, r, g, new, old, cs, got, work, run, m, e0, j0, z)) -> Q.Canceled(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, run, m, e0, j0, z):
  match h:
    case Inl{h1}: Inl{knew.of(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, eo, run, m, e0, j0, z, h1)}
    case Inr{Tuple{+qs, Tuple{+ss, Tuple{+xs, Tuple{e, Tuple{tb, Tuple{hs, kp}}}}}}}:
      +n = {Nt.Wds.set(m, Wk.Busy.at(), Nt.Wd.num{0n}) : T.Mem()}
      Inr{(n, (qs, (e, ((ss, (xs, (tb, has.of(got, sent, lent, wait, open, work, rest, asked, cs, Nil{}, qs, ss, n, eo, hs)))), kp))))}

def cancel.parts(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), has: H.Worker.has(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, run, Nil{}, qs, ss, m), +k: U32, +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +q: Nat) ->
  Q.Canceled(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, Pr.Opens.without(open, k), Qf.Work(None{}, work, k), rest, asked}, run, m, e0, j0, Qc.Run(b, 2n+q, k, m, r, g, fs)):
  match fine has:
    case Tuple{Tuple{+la, +low}, Tuple{+pl, Tuple{+hn1, Tuple{+hs1, Tuple{+hc1, Tuple{+hp, Tuple{+hf1, Tuple{+ht, _}}}}}}}} Tuple{+hg, Tuple{Tuple{+ho, +hd}, Tuple{Tuple{+hb, Tuple{+hf, +hl}}, Tuple{Tuple{+hr, _}, Tuple{+hs, +hn}}}}}:
      canceled(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, Pr.Opens.without(open, k), Qf.Work(None{}, work, k), rest, asked, without.nil(open, k, ho), run, m, e0, j0, Qc.Run(b, 2n+q, k, m, r, g, fs),
        Qc.cancel.at(run, b, a, end, r, g, new, old, cs, fs, la, low, pl, hc1, hp, e0, j0, past, m, ss, xs, tb, got, work, qs, hg, hd, hb, hf, hl, hr, hs, hn, k, q))

def cancel.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), +fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), +k: U32, +u: Pr.Talk, +e0: Nat, +j0: Nat, +past: Gc.Le(Qs.Top(a), e0), +q: Nat, +steps: Gc.Le(Q.Steps(), q), knows: Q.Knows(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, run, qs, m),
  +eu: {Pr.Talk{got, sent, lent, wait, Pr.Opens.without(open, k), Qf.Work(None{}, work, k), rest, asked} == u : Pr.Talk}) -> Q.Canceled(Q.Place{b, a, end, r, g, new, old, cs, fs}, u, run, m, e0, j0, Qc.Run(b, q, k, m, r, g, fs)):
  match knows:
    case Tuple{+ss, Tuple{+xs, Tuple{+tb, has}}}:
      %eu : Q.Canceled(Q.Place{b, a, end, r, g, new, old, cs, fs}, _, run, m, e0, j0, Qc.Run(b, q, k, m, r, g, fs))
      %two.is(q, steps) : Q.Canceled(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, Pr.Opens.without(open, k), Qf.Work(None{}, work, k), rest, asked}, run, m, e0, j0, Qc.Run(b, _, k, m, r, g, fs))
      cancel.parts(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, run, qs, m, ss, xs, tb, fine, has, k, e0, j0, past, Nat.sub(q, 2n))

def cancel(p: Q.Place, t: Pr.Talk, +run: List<&2, H.Call>, +qs: H.Nexts(), +m: T.Mem(), fine: Q.Place.fine(p), knows: Q.Knows(p, t, run, qs, m), +k: U32, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, said: {Pr.Talk.cancel(t, k) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, +e0: Nat, +j0: Nat, past: Q.Place.past(p, e0), +q: Nat, +steps: Gc.Le(Q.Steps(), q)) ->
  Q.Canceled(p, u, run, m, e0, j0, Q.Place.run(p, q, b => Wk.Code.cancel(b), [S.Wd.u32(k)], m)):
  match p t fine knows said past:
    case Q.Place{+b, +a, +end, +r, +g, +new, +old, +cs, +fs} Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +fine1 knows1 said1 +past1:
      cancel.of(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, run, qs, m, fine1, k, u, e0, j0, past1, q, steps, knows1, cancel.said(Maybe.is_some(&2, Pa.Offer, Pr.Table.get(~Pa.Offer, work, k)), Pr.Heard{Pr.Talk{got, sent, lent, wait, Pr.Opens.without(open, k), Pr.Table.del(~Pa.Offer, work, k), rest, asked}, Nil{}}, u, cl, said1))

def Lw.helper.cancel(p, fine, t, run, qs, m, knows, k, u, cl, said, e, j, past, q, steps):
  cancel(p, t, run, qs, m, fine, knows, k, u, cl, said, e, j, past, q, steps)

# Next
# ----

def begun(qs: H.Nexts(), +b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +eo: {open == Nil{} : Pr.Table(Pr.Open)}, +m: T.Mem(), +l: Nat, +top: Nat, +z: Nt.Res, h: Qn.Went(qs, b, a, r, g, new, old, cs, fs, got, work, m, l, top, z)) -> Q.Begun(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, Q.Nexts.turn(qs), m, l, z):
  match qs h:
    case Nil{} Tuple{+n, Tuple{+k, Tuple{+ss, Tuple{+xs, Tuple{e, Tuple{Tuple{le, _}, Tuple{tb, Tuple{hs, kp}}}}}}}}: (n, (k, (e, (le, ((ss, (xs, (tb, has.of(got, sent, lent, wait, open, work, rest, asked, cs, Nil{}, Nil{}, ss, n, eo, hs)))), kp)))))
    case Con{H.Next{+t, Some{+o}}, +more} Tuple{+n, Tuple{+k, Tuple{+w, Tuple{+st, Tuple{+ss, Tuple{+xs, Tuple{e, Tuple{Tuple{le, _}, Tuple{hv, Tuple{Tuple{_, tb}, Tuple{hs, Tuple{et, kp}}}}}}}}}}}}:
      (n, (k, (w, (1n+st, (e, (le, (hv, (((ss, (xs, (tb, has.of(got, sent, lent, wait, open, work, rest, asked, cs, [H.Call{t, o}], more, ss, Qn.Busied(n), eo, hs)))), et), kp))))))))
    case Con{H.Next{_, None{}}, +more} h1: begun(more, b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, eo, m, l, top, z, h1)

def next.parts(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +qs: H.Nexts(), +m: T.Mem(), +ss: H.Seens(), +xs: T.Slots(), +tb: H.Table(ss, xs, m, new, old, a, Qs.Count()), fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), +room: Q.Place.room(Q.Place{b, a, end, r, g, new, old, cs, fs}), has: H.Worker.has(Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, cs, Nil{}, Nil{}, qs, ss, m), +l: Nat, +q: Nat, +fu: Gc.Le(Nat.add(List.length(&2, H.Next, qs), 3n+Nat.add(Qs.Count(), l)), q)) ->
  Q.Begun(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, Q.Nexts.turn(qs), m, l, Qn.Run(b, q, m, r, g, fs)):
  match fine has:
    case Tuple{Tuple{+la, +low}, Tuple{+pl, Tuple{+hn1, Tuple{+hs1, Tuple{+hc1, Tuple{+hp, Tuple{+hf1, Tuple{+ht, _}}}}}}}} Tuple{+hg, Tuple{Tuple{+ho, +hd}, Tuple{Tuple{+hb, Tuple{+hf, +hl}}, Tuple{_, Tuple{+hs, +hn}}}}}:
      begun(qs, b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, ho, m, l, q, Qn.Run(b, q, m, r, g, fs), Qn.next.at(qs, q, b, a, end, r, g, new, old, cs, fs, la, low, pl, room, hn1, hf1, ht, m, ss, xs, tb, got, work, hg, hd, hb, hf, hl, hs, hn, l, q, K.le.refl(q), fu))

def next.of(+b: Nat, +a: Nat, +end: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Ts.Spots(), +old: Ts.Spots(), +cs: List<&2, Cu.Cut>, +fs: R.Funs(), +got: Pr.Blocks(), +sent: Pr.Blocks(), +lent: List<&2, Pr.Spot>, +wait: Pr.Wait, +open: Pr.Table(Pr.Open), +work: Qf.Works(), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>, +qs: H.Nexts(), +m: T.Mem(), fine: Q.Place.fine(Q.Place{b, a, end, r, g, new, old, cs, fs}), +room: Q.Place.room(Q.Place{b, a, end, r, g, new, old, cs, fs}), knows: Q.Knows(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, Nil{}, qs, m), +l: Nat, +q: Nat, +fu: Gc.Le(Nat.add(List.length(&2, H.Next, qs), 3n+Nat.add(Qs.Count(), l)), q)) ->
  Q.Begun(Q.Place{b, a, end, r, g, new, old, cs, fs}, Pr.Talk{got, sent, lent, wait, open, work, rest, asked}, Q.Nexts.turn(qs), m, l, Qn.Run(b, q, m, r, g, fs)):
  match knows:
    case Tuple{+ss, Tuple{+xs, Tuple{+tb, has}}}: next.parts(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, qs, m, ss, xs, tb, fine, room, has, l, q, fu)

def next(p: Q.Place, t: Pr.Talk, +qs: H.Nexts(), +m: T.Mem(), fine: Q.Place.fine(p), room: Q.Place.room(p), knows: Q.Knows(p, t, Nil{}, qs, m), +l: Nat, +q: Nat, +steps: Gc.Le(Nat.add(Nat.mul(1n+List.length(&2, H.Next, qs), Q.Steps()), l), q)) -> Q.Begun(p, t, Q.Nexts.turn(qs), m, l, Q.Place.run(p, q, b => Wk.Code.next(b), Nil{}, m)):
  match p t fine room knows:
    case Q.Place{+b, +a, +end, +r, +g, +new, +old, +cs, +fs} Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} fine1 +room1 knows1:
      next.of(b, a, end, r, g, new, old, cs, fs, got, sent, lent, wait, open, work, rest, asked, qs, m, fine1, room1, knows1, l, q, rounds(List.length(&2, H.Next, qs), l, q, steps))

def Lw.helper.next(p, fine, room, t, qs, m, knows, l, q, steps):
  next(p, t, qs, m, fine, room, knows, l, q, steps)
