# A round of a marked function with its plain code
# ================================================
#
# Left of ./lanes_bulk_left.bend says what is left of a call of Rt.scan or Rt.slide. LEMMAS scan, slide: from such a place the plain code of the function, under a rule that lets it write where the mark writes, goes on with the same function at a later such place, or
# it ends with the words that the mark leaves. The code after a jump is not in this run (../../../../Compiler/Native/proofs/checked_hop.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_pass.bend as Ps0
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as Og
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Gd
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/bulk_rounds.bend as Br
import ../../../../Compiler/Runtime/proofs/bulk_kept.bend as Bk
import ../../../../Compiler/Runtime/proofs/round_kit.bend as Rk
import ../../../../Compiler/Runtime/proofs/round_does.bend as D0
import ../../../../Compiler/Runtime/proofs/round_scan.bend as Rs
import ../../../../Compiler/Runtime/proofs/round_slide.bend as Rd
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Me0
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_spec.bend as Sls
import ../../Link/proofs/turn_row.bend as Rw
import ../../Link/proofs/ruled_ins.bend as Iq
import ./lanes_bulk_left.bend as Lf
import ./lanes_scan_left.bend as Scl

def St(+m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>) -> Nt.State:
  Nt.State{m, gs, pg, max, oks}

def May(+nr: Ck.Rule, +u: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat) -> Data:
  {Ck.Spots.ok(nr, Bm.Rt.writes(u, us, St(m, gs, pg, max, Nil{}))) == True{} : Bool}

# the run r of a round from a place with k rounds to go: it goes on at a later place, or it has come to the end
def On(+nr: Ck.Rule, +u: Nat, +k: Nat, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +e: Bm.Entry, +q: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Ws(), us => Hp.Ex(Ss.Ws(), m => Hp.Ex(Ss.Ws(), gs => Hp.Ex(Nat, k2 =>
    Gc.And({r == Ho.tail(q, Nt.Fn.rt{u}, us, St(m, gs, pg, max, oks)) : Nt.Res}, Gc.And(Li.Le(1n+k2, k), Gc.And(Lf.Left(Nt.Fn.rt{u}, k2, us, St(m, gs, pg, max, Nil{}), e), May(nr, u, us, m, gs, pg, max))))))))

def End(+pg: Nat, +max: Nat, +oks: List<&2, Bool>, +e: Bm.Entry, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Ws(), us => Hp.Ex(Ss.Ws(), m => Hp.Ex(Ss.Ws(), gs => Hp.Ex(Nat, pe =>
    Gc.And({r == Ho.done(Nt.Wd.num{0n}, St(m, gs, pg, max, oks)) : Nt.Res}, {e == Bm.Entry{us, St(m, gs, pe, max, Nil{})} : Bm.Entry})))))

def Round(+nr: Ck.Rule, +u: Nat, +k: Nat, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +e: Bm.Entry, +q: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(On(nr, u, k, pg, max, oks, e, q, r), End(pg, max, oks, e, r))

# The registers
# -------------

def adr.of(w: Nt.Wd, h: Li.Le(1n, Bm.Adr(w))) -> {w == Nt.Wd.adr{Bm.Adr(w)} : Nt.Wd}:
  match w h:
    case Nt.Wd.ptr{+t, +d, +a, +o} h0:
      K.ff({Nt.Wd.ptr{t, d, a, o} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.ctor{+k} h0:
      K.ff({Nt.Wd.ctor{k} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.odd{+k} h0:
      K.ff({Nt.Wd.odd{k} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.lab{+k} h0:
      K.ff({Nt.Wd.lab{k} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.rfl{} h0:
      K.ff({Nt.Wd.rfl{} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.opq{} h0:
      K.ff({Nt.Wd.opq{} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.nil{} h0:
      K.ff({Nt.Wd.nil{} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.nat{+n} h0:
      K.ff({Nt.Wd.nat{n} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.word{+n, +v} h0:
      K.ff({Nt.Wd.word{n, v} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.u32{+v} h0:
      K.ff({Nt.Wd.u32{v} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.fun{+f} h0:
      K.ff({Nt.Wd.fun{f} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.exp{+f} h0:
      K.ff({Nt.Wd.exp{f} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.none{} h0:
      K.ff({Nt.Wd.none{} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.hdr{+n, +f} h0:
      K.ff({Nt.Wd.hdr{n, f} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.fwd{+a} h0:
      K.ff({Nt.Wd.fwd{a} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.adr{+a} _:
      {==}
    case Nt.Wd.num{+n} h0:
      K.ff({Nt.Wd.num{n} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.arr{+a, +s, +k, +u} h0:
      K.ff({Nt.Wd.arr{a, s, k, u} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.flat{+ws, +p} h0:
      K.ff({Nt.Wd.flat{ws, p} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.slot{+a, +n} h0:
      K.ff({Nt.Wd.slot{a, n} == Nt.Wd.adr{0n} : Nt.Wd}, h0)
    case Nt.Wd.raw{+bs} h0:
      K.ff({Nt.Wd.raw{bs} == Nt.Wd.adr{0n} : Nt.Wd}, h0)

def Gs(+hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nt.Wd, +us: Ss.Ws()) -> Ss.Ws():
  Con{hp, Con{lim, Con{from, Con{to, Con{top, us}}}}}

def Five(+gs: Ss.Ws()) -> Data:
  Hp.Ex(Nt.Wd, hp => Hp.Ex(Nt.Wd, lim => Hp.Ex(Nt.Wd, from => Hp.Ex(Ss.Ws(), us => {gs == Gs(hp, lim, from, Nt.Wd.adr{Lf.Hi(gs)}, Nt.Wd.adr{Lf.Tp(gs)}, us) : Ss.Ws()}))))

def five(gs: Ss.Ws(), h: Li.Le(1n, Lf.Hi(gs)), t: Li.Le(1n, Lf.Tp(gs))) -> Five(gs):
  match gs h t:
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, +us}}}}} +h0 +t0:
      (a, (b, (c, (us, (%Equal.sym(Nt.Wd, d, Nt.Wd.adr{Bm.Adr(d)}, adr.of(d, h0)) : {Gs(a, b, c, _, e, us) == Gs(a, b, c, Nt.Wd.adr{Bm.Adr(d)}, Nt.Wd.adr{Bm.Adr(e)}, us) : Ss.Ws()};
        %Equal.sym(Nt.Wd, e, Nt.Wd.adr{Bm.Adr(e)}, adr.of(e, t0)) : {Gs(a, b, c, Nt.Wd.adr{Bm.Adr(d)}, _, us) == Gs(a, b, c, Nt.Wd.adr{Bm.Adr(d)}, Nt.Wd.adr{Bm.Adr(e)}, us) : Ss.Ws()};
        {==})))))
    case Nil{} h0 _:
      K.ff(Five(Nil{}), h0)
    case Con{+a, Nil{}} h0 _:
      K.ff(Five([a]), h0)
    case Con{+a, Con{+b, Nil{}}} h0 _:
      K.ff(Five([a, b]), h0)
    case Con{+a, Con{+b, Con{+c, Nil{}}}} h0 _:
      K.ff(Five([a, b, c]), h0)
    case Con{+a, Con{+b, Con{+c, Con{+d, Nil{}}}}} _ t0:
      K.ff(Five([a, b, c, d]), t0)

# Rt.scan
# -------

# the steps of the scan are done: the words that it leaves
def scan.last(+n: Nat, +lo: Nat, +hi: Nat, +ws: Ss.Ws(), +top: Nat, +x: Nat, +p: Ps.Pass, +gs: Ss.Ws(), +m: Ss.Ws(), +pe: Nat, +max: Nat, +es: {p == Ps.Pass.steps(n, Ps.Pass{ws, top, x, False{}}, lo, hi) : Ps.Pass}, +le: Li.Le(top, x)) ->
  {Bm.Scan.done(p, St(m, gs, pe, max, Nil{})) == Bm.Entry{[Nt.Wd.adr{x}], St(ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{top}), pe, max, Nil{})} : Bm.Entry}:
  %Equal.sym(Ps.Pass, p, Ps.Pass{ws, top, x, False{}}, Equal.trans(Ps.Pass, p, Ps.Pass.steps(n, Ps.Pass{ws, top, x, False{}}, lo, hi), Ps.Pass{ws, top, x, False{}}, es, Br.rest(n, Ps.Pass{ws, top, x, False{}}, lo, hi, Og.not.lt(x, top, le)))) :
    {Bm.Scan.done(_, St(m, gs, pe, max, Nil{})) == Bm.Entry{[Nt.Wd.adr{x}], St(ws, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{top}), pe, max, Nil{})} : Bm.Entry}
  {==}

# the end of the old space that the mark leaves, by the steps that the test of the mark makes
def scan.top(+k: Nat, +m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat, +p: Ps.Pass, +le: Li.Le(k, Bm.Many(end)), h: Rw.Ends(k, Ps.Pass{m, t, x, False{}}, lo, hi, end, p)) -> {Bm.Scan.top(m, lo, hi, x, t, end) == Bm.Pass.top(p) : Nat}:
  (+es, (+z, f)) = h
  Equal.cong(Ps.Pass, Nat, q => Bm.Pass.top(q), Ps.Pass.steps(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi), p, Equal.trans(Ps.Pass, Ps.Pass.steps(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi), Ps.Pass.steps(k, Ps.Pass{m, t, x, False{}}, lo, hi), p,
    Br.sat(k, Bm.Many(end), le, Ps.Pass{m, t, x, False{}}, lo, hi, (%Equal.sym(Ps.Pass, Ps.Pass.steps(k, Ps.Pass{m, t, x, False{}}, lo, hi), p, es) : {Ps.Pass.more(_) == False{} : Bool}; z)), es))

def Env(+hp: Nt.Wd, +lim: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +end: Nat) -> Rs.Env:
  Rs.Env{hp, lim, ur, Hp.Eng{pg, max, oks}, fs, end}

def G5(+hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +ur: Ss.Ws()) -> Ss.Ws():
  Gs(hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, Nt.Wd.adr{top}, ur)

def le.eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Li.Le(a, b):
  %Equal.sym(Nat, a, b, e) : Li.Le(_, b)
  K.le.refl(b)

def span.less(+nr: Ck.Rule, +x: Nat, +y: Nat, +t: Nat, h: Rk.Span(nr, x, t), +xy: Li.Le(x, y), +yt: Li.Le(y, t)) -> Rk.Span(nr, y, t):
  Rk.span.at(nr, x, t, y, Nat.sub(t, y), h, xy, le.eq(Nat.add(Nat.sub(t, y), y), t, Equal.trans(Nat, Nat.add(Nat.sub(t, y), y), Nat.add(y, Nat.sub(t, y)), t, K.add.comm(Nat.sub(t, y), y), K.le.sub(y, t, yt))))

def scan.may(+nr: Ck.Rule, +k: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +m: Ss.Ws(), +t: Nat, +p: Ps.Pass, +le: Li.Le(k, Bm.Many(Lf.Words(pg))), w: Rw.Ends(k, Ps.Pass{m, t, x, False{}}, lo, hi, Lf.Words(pg), p), +sz: Rk.Span(nr, lo, hi), +sx: Rk.Span(nr, x, Bm.Pass.top(p))) ->
  May(nr, 11n, [Nt.Wd.adr{x}], m, G5(hp, lim, lo, hi, t, ur), pg, max):
  %Equal.sym(Nat, Bm.Scan.top(m, lo, hi, x, t, Lf.Words(pg)), Bm.Pass.top(p), scan.top(k, m, lo, hi, x, t, Lf.Words(pg), p, le, w)) : {(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)) && (Ck.Puts.ok(nr, x, Nat.sub(_, x)) && True{})) == True{} : Bool}
  K.and.i(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), Ck.Puts.ok(nr, x, Nat.sub(Bm.Pass.top(p), x)) && True{}, sz, K.and.i(Ck.Puts.ok(nr, x, Nat.sub(Bm.Pass.top(p), x)), True{}, sx, {==}))

def scan.alt(+nr: Ck.Rule, +k: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +lo: Nat, +hi: Nat, +m: Ss.Ws(), +t: Nat, +p: Ps.Pass, +pe: Nat, +q: Nat, +r: Nt.Res, +n2: Nat, +ws: Ss.Ws(), +top: Nat, +x2: Nat, +l2: Li.Le(2n, lo), +lh: Li.Le(lo, hi), +hx: Li.Le(hi, x2), +xt: Li.Le(x2, top), +km: Li.Le(n2, Bm.Many(Lf.Words(pg))), +pt: Li.Le(Bm.Pass.top(p), Lf.Words(pg)),
  +ep: {p == Ps.Pass.steps(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi) : Ps.Pass}, +w: Rw.Ends(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi, Lf.Words(pg), p), +my: May(nr, 11n, [Nt.Wd.adr{x2}], ws, G5(hp, lim, lo, hi, top, ur), pg, max),
  a: Gc.Alt(Gc.And({r == Ho.tail(q, Nt.Fn.rt{11n}, [Nt.Wd.adr{x2}], St(ws, G5(hp, lim, lo, hi, top, ur), pg, max, oks)) : Nt.Res}, Li.Le(1n+n2, k)), Gc.And({r == Ho.done(Nt.Wd.num{0n}, St(ws, G5(hp, lim, lo, hi, top, ur), pg, max, oks)) : Nt.Res}, Li.Le(top, x2)))) ->
  Round(nr, 11n, k, pg, max, oks, Bm.Scan.done(p, St(m, G5(hp, lim, lo, hi, t, ur), pe, max, Nil{})), q, r):
  match a:
    case Inl{Tuple{+er, +lt}}:
      Inl{([Nt.Wd.adr{x2}], (ws, (G5(hp, lim, lo, hi, top, ur), (n2, (er, (lt, ((x2, (p, (pe, (({==}, Scl.done.same(p, G5(hp, lim, lo, hi, t, ur), m, ws, top, pe, max)), (((l2, lh), (hx, xt)), ((km, pt), w)))))), my)))))))}
    case Inr{Tuple{+er, +le}}:
      Inr{([Nt.Wd.adr{x2}], (ws, (G5(hp, lim, lo, hi, top, ur), (pe, (er, scan.last(n2, lo, hi, ws, top, x2, p, G5(hp, lim, lo, hi, t, ur), m, pe, max, ep, le))))))}

def scan.of(+nr: Ck.Rule, +k: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +lo: Nat, +hi: Nat, +x: Nat, +m: Ss.Ws(), +t: Nat, +p: Ps.Pass, +pe: Nat, +q: Nat, +r: Nt.Res, +l2: Li.Le(2n, lo), +lh: Li.Le(lo, hi), +hx: Li.Le(hi, x), +km: Li.Le(k, Bm.Many(Lf.Words(pg))), +pt: Li.Le(Bm.Pass.top(p), Lf.Words(pg)),
  +ends: Rw.Ends(k, Ps.Pass{m, t, x, False{}}, lo, hi, Lf.Words(pg), p), +sz: Rk.Span(nr, lo, hi), +sx: Rk.Span(nr, x, Bm.Pass.top(p)), h: Rs.Gone(Env(hp, lim, ur, pg, max, oks, fs, Bm.Pass.top(p)), lo, hi, k, Ps.Pass{m, t, x, False{}}, x, q, r)) ->
  Round(nr, 11n, k, pg, max, oks, Bm.Scan.done(p, St(m, G5(hp, lim, lo, hi, t, ur), pe, max, Nil{})), q, r):
  (+es, (+z, f)) = ends
  (+n2, (+ws, (+top, (+x2, (+st, (+fi, ((+nn, +xx), ((+xt, +te), a)))))))) = h
  +ep = {Equal.trans(Ps.Pass, p, Ps.Pass.steps(k, Ps.Pass{m, t, x, False{}}, lo, hi), Ps.Pass.steps(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi), Equal.sym(Ps.Pass, Ps.Pass.steps(k, Ps.Pass{m, t, x, False{}}, lo, hi), p, es), st) : {p == Ps.Pass.steps(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi) : Ps.Pass}}
  +km2 = K.le.trans(n2, k, Bm.Many(Lf.Words(pg)), nn, km)
  +w2 = {Scl.ends.room(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi, Bm.Pass.top(p), Lf.Words(pg), p, pt, (Equal.sym(Ps.Pass, p, Ps.Pass.steps(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi), ep), (z, fi))) : Rw.Ends(n2, Ps.Pass{ws, top, x2, False{}}, lo, hi, Lf.Words(pg), p)}
  +gs2 = G5(hp, lim, lo, hi, top, ur)
  scan.alt(nr, k, hp, lim, ur, pg, max, oks, lo, hi, m, t, p, pe, q, r, n2, ws, top, x2, l2, lh, K.le.trans(hi, x, x2, hx, xx), xt, km2, pt, ep, w2, scan.may(nr, n2, hp, lim, ur, pg, max, lo, hi, x2, ws, top, p, km2, w2, sz, span.less(nr, x, x2, Bm.Pass.top(p), sx, xx, K.le.trans(x2, top, Bm.Pass.top(p), xt, te))), a)

def fine.of(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, +p: Ps.Pass, h: Rw.Ends(k, s, lo, hi, end, p)) -> Ps.Fine(k, s, lo, hi, end):
  (es, (z, f)) = h
  f

def more.of(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, +p: Ps.Pass, h: Rw.Ends(k, s, lo, hi, end, p)) -> {Ps.Pass.more(Ps.Pass.steps(k, s, lo, hi)) == False{} : Bool}:
  (+es, (z, f)) = h
  %Equal.sym(Ps.Pass, Ps.Pass.steps(k, s, lo, hi), p, es) : {Ps.Pass.more(_) == False{} : Bool}
  z

def up(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, +p: Ps.Pass, h: Rw.Ends(k, s, lo, hi, end, p)) -> Li.Le(Bm.Pass.top(s), Bm.Pass.top(p)):
  (+es, (z, f)) = h
  %es : Li.Le(Bm.Pass.top(s), Bm.Pass.top(_))
  Bk.steps.top(k, s, lo, hi, end, f)

def scan.gs(+nr: Ck.Rule, +k: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +lo: Nat, +hi: Nat, +x: Nat, +m: Ss.Ws(), +t: Nat, +p: Ps.Pass, +pe: Nat, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +deep: Li.Le(Nat.add(k, 1n+hi), r),
  h: Lf.Scan.way(k, m, lo, hi, x, t, Lf.Words(pg), p), +my: May(nr, 11n, [Nt.Wd.adr{x}], m, G5(hp, lim, lo, hi, t, ur), pg, max)) ->
  Round(nr, 11n, k, pg, max, oks, Bm.Scan.done(p, St(m, G5(hp, lim, lo, hi, t, ur), pe, max, Nil{})), 2n+r, Hoc.run(nr, 3n+r, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], St(m, G5(hp, lim, lo, hi, t, ur), pg, max, oks), fs)):
  ((f9, (f10, f103)), (f11, _)) = rn
  (((+l2, +lh), (+hx, +xt)), ((+km, +pt), +ends)) = h
  +s0 = {Ps.Pass{m, t, x, False{}} : Ps.Pass}
  +T = Bm.Pass.top(p)
  +my2 = {(%scan.top(k, m, lo, hi, x, t, Lf.Words(pg), p, km, ends) : {(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)) && (Ck.Puts.ok(nr, x, Nat.sub(_, x)) && True{})) == True{} : Bool}; my) : {(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)) && (Ck.Puts.ok(nr, x, Nat.sub(T, x)) && True{})) == True{} : Bool}}
  +sz = {K.and.l(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), Ck.Puts.ok(nr, x, Nat.sub(T, x)) && True{}, my2) : Rk.Span(nr, lo, hi)}
  +sx = {K.and.l(Ck.Puts.ok(nr, x, Nat.sub(T, x)), True{}, K.and.r(Ck.Puts.ok(nr, lo, Nat.sub(hi, lo)), Ck.Puts.ok(nr, x, Nat.sub(T, x)) && True{}, my2)) : Rk.Span(nr, x, T)}
  +e2 = {Scl.ends.room(k, s0, lo, hi, Lf.Words(pg), T, p, K.le.refl(T), ends) : Rw.Ends(k, s0, lo, hi, T, p)}
  +tt = {up(k, s0, lo, hi, T, p, e2) : Li.Le(t, T)}
  scan.of(nr, k, hp, lim, ur, pg, max, oks, fs, lo, hi, x, m, t, p, pe, 2n+r, Hoc.run(nr, 3n+r, Gd.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{x}], St(m, G5(hp, lim, lo, hi, t, ur), pg, max, oks), fs), l2, lh, hx, km, pt, ends, sz, sx,
    Rs.round(nr, Env(hp, lim, ur, pg, max, oks, fs, T), lo, hi, x, k, r, m, t, (pt, (K.le.trans(T, Lf.Words(pg), Nat.mul(U32.to_nat(Gc.Pages.most()), Nt.Page.words()), pt, cap), (f11, (f10, (f9, f103))))), sz, sx, l2, lh, K.le.trans(hi, t, T, K.le.trans(hi, x, t, hx, xt), tt), K.le.trans(2n, lo, x, l2, K.le.trans(lo, hi, x, lh, hx)), tt, deep, fine.of(k, s0, lo, hi, T, p, e2), more.of(k, s0, lo, hi, T, p, e2), xt))

def one.of(+a: Nat, h: Li.Le(2n, a)) -> Li.Le(1n, a):
  K.le.trans(1n, 2n, a, {==}, h)

def adr.from(+gs: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nt.Wd, +ur: Ss.Ws(), +e: {gs == Gs(hp, lim, from, to, top, ur) : Ss.Ws()}, +h: Li.Le(1n, Lf.Lo(gs))) -> {gs == Gs(hp, lim, Nt.Wd.adr{Lf.Lo(gs)}, to, top, ur) : Ss.Ws()}:
  +f = {Equal.cong(Ss.Ws(), Nt.Wd, x => Nt.Mem.get(x, Nt.Reg.from()), gs, Gs(hp, lim, from, to, top, ur), e) : {Nt.Mem.get(gs, Nt.Reg.from()) == from : Nt.Wd}}
  %Equal.trans(Nt.Wd, from, Nt.Mem.get(gs, Nt.Reg.from()), Nt.Wd.adr{Lf.Lo(gs)}, Equal.sym(Nt.Wd, Nt.Mem.get(gs, Nt.Reg.from()), from, f), adr.of(Nt.Mem.get(gs, Nt.Reg.from()), h)) : {gs == Gs(hp, lim, _, to, top, ur) : Ss.Ws()}
  e

# what holds for these words holds for the words gs
def Scan.is(+nr: Ck.Rule, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +r: Nat, +gs: Ss.Ws()) -> Data:
  Round(nr, 11n, k, pg, max, oks, e, 2n+r, Hoc.run(nr, 3n+r, Gd.Fun.body(Rt.Fun.scan()), us, St(m, gs, pg, max, oks), fs))

def scan.five(+nr: Ck.Rule, +k: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +x: Nat, +p: Ps.Pass, +pe: Nat, +deep: Li.Le(Nat.add(k, 1n+Lf.Hi(gs)), r), +my: May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +w: Lf.Scan.way(k, m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), p), +l1: Li.Le(1n, Lf.Lo(gs)), h: Five(gs)) ->
  Scan.is(nr, k, [Nt.Wd.adr{x}], m, pg, max, oks, fs, Bm.Scan.done(p, St(m, gs, pe, max, Nil{})), r, gs):
  (+hp, (+lim, (+from, (+ur, +eg)))) = h
  +lo = Lf.Lo(gs)
  +hi = Lf.Hi(gs)
  +t = Lf.Tp(gs)
  +e2 = {adr.from(gs, hp, lim, from, Nt.Wd.adr{hi}, Nt.Wd.adr{t}, ur, eg, l1) : {gs == G5(hp, lim, lo, hi, t, ur) : Ss.Ws()}}
  +my2 = {(%e2 : May(nr, 11n, [Nt.Wd.adr{x}], m, _, pg, max); my) : May(nr, 11n, [Nt.Wd.adr{x}], m, G5(hp, lim, lo, hi, t, ur), pg, max)}
  %Equal.sym(Ss.Ws(), gs, G5(hp, lim, lo, hi, t, ur), e2) : Scan.is(nr, k, [Nt.Wd.adr{x}], m, pg, max, oks, fs, Bm.Scan.done(p, St(m, _, pe, max, Nil{})), r, _)
  scan.gs(nr, k, hp, lim, ur, pg, max, oks, fs, lo, hi, x, m, t, p, pe, r, rn, cap, deep, w, my2)

def scan.way(+nr: Ck.Rule, +k: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +x: Nat, +p: Ps.Pass, +pe: Nat, +deep: Li.Le(Nat.add(k, 1n+Lf.Hi(gs)), r), +my: May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max), +w: Lf.Scan.way(k, m, Lf.Lo(gs), Lf.Hi(gs), x, Lf.Tp(gs), Lf.Words(pg), p)) ->
  Scan.is(nr, k, [Nt.Wd.adr{x}], m, pg, max, oks, fs, Bm.Scan.done(p, St(m, gs, pe, max, Nil{})), r, gs):
  (((+l2, +lh), (+hx, +xt)), _) = w
  +l1 = {one.of(Lf.Lo(gs), l2) : Li.Le(1n, Lf.Lo(gs))}
  +h1 = {K.le.trans(1n, Lf.Lo(gs), Lf.Hi(gs), l1, lh) : Li.Le(1n, Lf.Hi(gs))}
  scan.five(nr, k, m, gs, pg, max, oks, fs, r, rn, cap, x, p, pe, deep, my, w, l1, five(gs, h1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), h1, K.le.trans(Lf.Hi(gs), x, Lf.Tp(gs), hx, xt))))

# LEMMA
def scan(+nr: Ck.Rule, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +deep: Li.Le(Nat.add(k, 1n+Lf.Hi(gs)), r),
  h: Lf.Scan.left(k, us, St(m, gs, pg, max, Nil{}), e), +my: May(nr, 11n, us, m, gs, pg, max)) -> Scan.is(nr, k, us, m, pg, max, oks, fs, e, r, gs):
  (+x, (+p, (+pe, ((+eu, +ee), +w)))) = h
  +my2 = {(%eu : May(nr, 11n, _, m, gs, pg, max); my) : May(nr, 11n, [Nt.Wd.adr{x}], m, gs, pg, max)}
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Scan.is(nr, k, _, m, pg, max, oks, fs, e, r, gs)
  %Equal.sym(Bm.Entry, e, Bm.Scan.done(p, St(m, gs, pe, max, Nil{})), ee) : Scan.is(nr, k, [Nt.Wd.adr{x}], m, pg, max, oks, fs, _, r, gs)
  scan.way(nr, k, m, gs, pg, max, oks, fs, r, rn, cap, x, p, pe, deep, my2, w)

# Rt.slide
# --------

def less.self(+j: Nat, +i: Nat, +l: Li.Le(1n+j, i), e: {j == i : Nat}) -> Li.Le(1n+i, i):
  (%e : Li.Le(1n+_, i); l)

def no.less(+i: Nat, +k: Li.Le(1n+i, i)) -> {False{} == True{} : Bool}:
  %Og.not.lt(i, i, K.le.refl(i)) : {_ == True{} : Bool}
  K.le.lt(i, i, k)

def apart.if(b: Bool, +j: Nat, +i: Nat, +l: Li.Le(1n+j, i), e: {Nat.is_eq(j, i) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, no.less(i, less.self(j, i, l, K.eq.nat(j, i, e))))

# the words from i on are as they were
def asks.set(n: Nat, +ws: Ss.Ws(), +i: Nat, +j: Nat, +w: Nt.Wd, +l: Li.Le(1n+j, i), h: Sls.Asks(n, ws, i)) -> Sls.Asks(n, Nt.Wds.set(ws, j, w), i):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{Tuple{+b, +a}, r}:
      ((b, (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, j, w), i), Nt.Mem.get(ws, i), Gm.get.other(ws, j, i, w, apart.if(Nat.is_eq(j, i), j, i, l, {==}))) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}; a)),
        asks.set(p, ws, 1n+i, j, w, K.le.succ(1n+j, i, l), r))

def Fits(+m: Ss.Ws(), +i: Nat, +t: Nat) -> Type:
  @in: Li.Le(1n+i, t) -> {Nt.Wd.fit(Nt.Mem.get(m, i)) == Some{Nt.Mem.get(m, i)} : Maybe<&2, Nt.Wd>}

def En(+k: Nat, +gs: Ss.Ws(), +to: Nat, +t: Nat, +m: Ss.Ws(), +pe: Nat, +max: Nat, +i: Nat, +j: Nat) -> Bm.Entry:
  Bm.Entry{[Nt.Wd.adr{Nat.add(k, i)}, Nt.Wd.adr{Nat.add(k, j)}], St(Bm.Down(k, Nat.sub(i, j), to, t, m, i, j), gs, pe, max, Nil{})}

def H5(+hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +ur: Ss.Ws()) -> Ss.Ws():
  Gs(hp, lim, from, Nt.Wd.adr{to}, Nt.Wd.adr{top}, ur)

def Slide.is(+nr: Ck.Rule, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +r: Nat, +gs: Ss.Ws()) -> Data:
  Round(nr, 12n, k, pg, max, oks, e, 2n+r, Hoc.run(nr, 3n+r, Rl.Slide.code(), us, St(m, gs, pg, max, oks), fs))

def on.add(+p: Nat, +i: Nat) -> {Nat.add(1n+p, i) == Nat.add(p, 1n+i) : Nat}:
  Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i))

def slide.on(+nr: Ck.Rule, +p: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +to: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +t: Nat, +pe: Nat, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +sp: Rk.Span(nr, j, t),
  +two: Li.Le(2n, j), +ji: Li.Le(j, i), +sum: {Nat.add(1n+p, i) == t : Nat}, +te: Li.Le(t, Lf.Words(pg)), +o1: Li.Le(1n, to), +xt: Li.Le(Nat.sub(i, j), to), +tt: Li.Le(to, t), +b: Bool, +ask: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, +as: Sls.Asks(p, m, 1n+i), fit: Fits(m, i, t)) ->
  Slide.is(nr, 1n+p, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, En(1n+p, H5(hp, lim, from, to, t, ur), to, t, m, pe, max, i, j), r, H5(hp, lim, from, to, t, ur)):
  ((f9, f10), (f11, +f12)) = rn
  +gs = H5(hp, lim, from, to, t, ur)
  +w = Me0.Shift.word(Nat.sub(i, j), to, t, Nt.Mem.get(m, i))
  +m2 = Nt.Wds.set(m, j, w)
  +lt = {(%sum : Li.Le(1n+i, _); K.le.right(p, i)) : Li.Le(1n+i, t)}
  +i2 = {Equal.trans(Nat, Nat.add(p, 1n+i), Nat.add(1n+p, i), t, Equal.sym(Nat, Nat.add(1n+p, i), Nat.add(p, 1n+i), on.add(p, i)), sum) : {Nat.add(p, 1n+i) == t : Nat}}
  +jt = K.le.trans(1n+j, 1n+i, t, ji, lt)
  +ee = {(%Equal.sym(Nat, Nat.add(1n+p, i), Nat.add(p, 1n+i), on.add(p, i)) : {Bm.Entry{[Nt.Wd.adr{_}, Nt.Wd.adr{Nat.add(1n+p, j)}], St(Bm.Down(p, Nat.sub(i, j), to, t, m2, 1n+i, 1n+j), gs, pe, max, Nil{})} == En(p, gs, to, t, m2, pe, max, 1n+i, 1n+j) : Bm.Entry};
    %Equal.sym(Nat, Nat.add(1n+p, j), Nat.add(p, 1n+j), on.add(p, j)) : {Bm.Entry{[Nt.Wd.adr{Nat.add(p, 1n+i)}, Nt.Wd.adr{_}], St(Bm.Down(p, Nat.sub(i, j), to, t, m2, 1n+i, 1n+j), gs, pe, max, Nil{})} == En(p, gs, to, t, m2, pe, max, 1n+i, 1n+j) : Bm.Entry};
    {==}) : {En(1n+p, gs, to, t, m, pe, max, i, j) == En(p, gs, to, t, m2, pe, max, 1n+i, 1n+j) : Bm.Entry}}
  Inl{([Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}], (m2, (gs, (p, (Rd.round(nr, 2n+r, i, j, m, hp, lim, from, to, t, ur, Hp.Eng{pg, max, oks}, fs, f12, te, K.le.trans(t, Lf.Words(pg), Nat.mul(U32.to_nat(Gc.Pages.most()), Nt.Page.words()), te, cap), two, sp, lt, ji, xt, tt, b, ask, fit(lt)), (K.le.refl(1n+p),
    ((1n+i, (1n+j, (pe, (({==}, ee), (((K.le.succ(2n, j, two), ji), (i2, te)), ((o1, (xt, tt)), asks.set(p, m, 1n+i, j, w, ji, as))))))), K.and.i(Ck.Puts.ok(nr, 1n+j, Nat.sub(t, 1n+j)), True{}, span.less(nr, j, 1n+j, t, sp, K.le.succ(j, j, K.le.refl(j)), jt), {==}))))))))}

def run.slide(+fs: List<&2, Nt.Fun>, h: Iq.Runs(fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{12n}) == Some{Nt.Fun{Nt.Fn.rt{12n}, 2n, Rl.Slide.code()}} : Maybe<&2, Nt.Fun>}:
  (_, (_, a)) = h
  a

def slide.gs(+nr: Ck.Rule, k: Nat, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +ur: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +to: Nat, +i: Nat, +j: Nat, +m: Ss.Ws(), +t: Nat, +pe: Nat, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)),
  h: Lf.Slide.way(k, m, i, j, to, t, Lf.Words(pg)), +my: May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, H5(hp, lim, from, to, t, ur), pg, max), fit: Fits(m, i, t)) ->
  Slide.is(nr, k, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, En(k, H5(hp, lim, from, to, t, ur), to, t, m, pe, max, i, j), r, H5(hp, lim, from, to, t, ur)):
  match k h:
    case 0n Tuple{Tuple{_, Tuple{+sum, _}}, _}:
      Inr{([Nt.Wd.adr{i}, Nt.Wd.adr{j}], (m, (H5(hp, lim, from, to, t, ur), (pe, (Rd.slide.end(nr, 2n+r, i, j, m, hp, lim, from, to, t, ur, Hp.Eng{pg, max, oks}, fs, run.slide(fs, rn), le.eq(t, i, Equal.sym(Nat, i, t, sum))), {==})))))}
    case 1n+(+p) Tuple{Tuple{Tuple{+two, +ji}, Tuple{+sum, +te}}, Tuple{Tuple{+o1, Tuple{+xt, +tt}}, Tuple{Tuple{+b, +ask}, +as}}}:
      slide.on(nr, p, hp, lim, from, ur, pg, max, oks, fs, to, i, j, m, t, pe, r, rn, cap, K.and.l(Ck.Puts.ok(nr, j, Nat.sub(t, j)), True{}, my), two, ji, sum, te, o1, xt, tt, b, ask, as, fit)

def slide.five(+nr: Ck.Rule, +k: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +i: Nat, +j: Nat, +pe: Nat, +my: May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max), +w: Lf.Slide.way(k, m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)), fit: Fits(m, i, Lf.Tp(gs)), h: Five(gs)) ->
  Slide.is(nr, k, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, En(k, gs, Lf.Hi(gs), Lf.Tp(gs), m, pe, max, i, j), r, gs):
  (+hp, (+lim, (+from, (+ur, +e2)))) = h
  +to = Lf.Hi(gs)
  +t = Lf.Tp(gs)
  +my2 = {(%e2 : May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, _, pg, max); my) : May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, H5(hp, lim, from, to, t, ur), pg, max)}
  %Equal.sym(Ss.Ws(), gs, H5(hp, lim, from, to, t, ur), e2) : Slide.is(nr, k, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, En(k, _, to, t, m, pe, max, i, j), r, _)
  slide.gs(nr, k, hp, lim, from, ur, pg, max, oks, fs, to, i, j, m, t, pe, r, rn, cap, w, my2, fit)

def slide.way(+nr: Ck.Rule, +k: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), +i: Nat, +j: Nat, +pe: Nat, +my: May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max), +w: Lf.Slide.way(k, m, i, j, Lf.Hi(gs), Lf.Tp(gs), Lf.Words(pg)), fit: Fits(m, i, Lf.Tp(gs))) ->
  Slide.is(nr, k, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, En(k, gs, Lf.Hi(gs), Lf.Tp(gs), m, pe, max, i, j), r, gs):
  (_, ((+o1, (_, +tt)), _)) = w
  slide.five(nr, k, m, gs, pg, max, oks, fs, r, rn, cap, i, j, pe, my, w, fit, five(gs, o1, K.le.trans(1n, Lf.Hi(gs), Lf.Tp(gs), o1, tt)))

# LEMMA
def slide(+nr: Ck.Rule, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +oks: List<&2, Bool>, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +r: Nat, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)),
  h: Lf.Slide.left(k, us, St(m, gs, pg, max, Nil{}), e), +my: May(nr, 12n, us, m, gs, pg, max), fit: @+i: Nat -> Fits(m, i, Lf.Tp(gs))) -> Slide.is(nr, k, us, m, pg, max, oks, fs, e, r, gs):
  (+i, (+j, (+pe, ((+eu, +ee), +w)))) = h
  +my2 = {(%eu : May(nr, 12n, _, m, gs, pg, max); my) : May(nr, 12n, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, gs, pg, max)}
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], eu) : Slide.is(nr, k, _, m, pg, max, oks, fs, e, r, gs)
  %Equal.sym(Bm.Entry, e, En(k, gs, Lf.Hi(gs), Lf.Tp(gs), m, pe, max, i, j), ee) : Slide.is(nr, k, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], m, pg, max, oks, fs, _, r, gs)
  slide.way(nr, k, m, gs, pg, max, oks, fs, r, rn, cap, i, j, pe, my2, w, fit(i))
