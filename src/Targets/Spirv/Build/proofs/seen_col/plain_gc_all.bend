# gc_all.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend)
# ====================================================================================================
#
# Rt.scan has a mark: its run is one proof (mark.run), from the plain run (Me0.scan.all) and what the mark does (bulk_mark.bend). The mark goes the steps of scan_steps.bend; scan.code says that the plain run ends with the same words.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../../Compiler/Runtime/proofs/bulk_mark_is.bend as Bmi
import ../../../../../Compiler/Runtime/proofs/gc_all.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Runtime/proofs/gc_done.bend as Dn
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_scan.bend as Sc
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gs
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../../../../Compiler/Runtime/proofs/scan_heap.bend as Sh
import ../../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ./mark_call.bend as Mc
import ./plain_gc_inv.bend as In0
import ./plain_gc_spec.bend as Sp0

def Scan(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +i: Nat, +m: S.Ws(), +top: Nat) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Lk.Env.state(v, z, m, top), Lk.Env.fs(v))

def All(+own9: Gv9.Low, +v: Lk.Env, +z: In.Zone, +k: Nat, +m: S.Ws()) -> Data:
  Hp.Ex(S.Ws(), m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({Scan(own9, v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
      Sp.And(Dn.Heap.new(z, m2, top2, ns2, zs2), Sp.Le(top2, Nat.add(Sp.Tree.words(Me0.Zone.roots(z)), Me0.Zone.base(z)))))))))

# The last of the steps
# ---------------------

def Pass.at(s: S.Pass) -> Nat:
  match s:
    case S.Pass{_, _, x, _}:
      x

def done.is(s: S.Pass, +m: S.Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng) ->
  {Bm.Scan.done(s, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)) == Bm.Entry{[Nt.Wd.adr{Pass.at(s)}], Hp.State.of(S.Pass.words(s), Sp.Regs{hp, lim, from, to, S.Pass.up(s), full, en, next}, g)} : Bm.Entry}:
  match s:
    case S.Pass{_, _, _, _}:
      {==}

def top.is(s: S.Pass) -> {Bm.Pass.top(s) == S.Pass.up(s) : Nat}:
  match s:
    case S.Pass{_, _, _, _}:
      {==}

# no word is left
def over(s: S.Pass, no: {S.Pass.more(s) == False{} : Bool}) -> Sp.Le(S.Pass.up(s), Pass.at(s)):
  match s:
    case S.Pass{_, +top, +x, True{}}:
      K.ft(Sp.Le(top, x), no)
    case S.Pass{_, +top, +x, False{}}:
      K.lt.not(x, top, no)

def Res.top(r: Nt.Res) -> Nat:
  match r:
    case Nt.Res.ret{_, Nt.State{_, gs, _, _, _}}:
      Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))
    case _:
      0n

# two plain runs that both end give the same
def same.end(+p: Nat, +k: Nat, +r: Nt.Res, +w: Nt.Wd, +t: Nt.State, +w2: Nt.Wd, +t2: Nt.State, e: {r == Nt.Res.ret{w, t} : Nt.Res}, h: Gs.Later(p, k, r, Nt.Res.ret{w2, t2})) -> {Nt.Res.ret{w, t} == Nt.Res.ret{w2, t2} : Nt.Res}:
  match h:
    case Inl{g}:
      Equal.trans(Nt.Res, Nt.Res.ret{w, t}, r, Nt.Res.ret{w2, t2}, Equal.sym(Nt.Res, r, Nt.Res.ret{w, t}, e), g)
    case Inr{(g, _)}:
      Gs.more.no({Nt.Res.ret{w, t} == Nt.Res.ret{w2, t2} : Nt.Res}, r, w, t, e, g)

# The places
# ----------

def far.low(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +n: Nat, +h: Sp.Le(Nat.add(n, lo), hi), f: Sm.Spots.far(ps, lo, hi, at, ens)) -> Hp.Spots.apart(ps, lo, n):
  match ps f:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inl{+e}, Tuple{_, r}}:
      (Inr{e}, far.low(rest, lo, hi, at, ens, n, h, r))
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{Inr{+e}, Tuple{_, r}}:
      (Inl{K.le.trans(Nat.add(n, lo), hi, b, h, e)}, far.low(rest, lo, hi, at, ens, n, h, r))

def span(+a: Nat, +b: Nat, +h: Sp.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, K.add.comm(Nat.sub(b, a), a), K.le.sub(a, b, h))

def far.spots(+own9: Gv9.Low, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +top: Nat, +low: Sp.Le(Gv9.Lo(own9), lo), +lh: Sp.Le(lo, hi), +ha: Sp.Le(hi, at), +ta: Sp.Le(at, top), +te: Sp.Le(top, ens), +f: Sm.Spots.far(Gv9.Low.shut(own9), lo, hi, at, ens)) ->
  {Ck.Spots.ok(Gv9.rule(own9), [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{at, Nat.sub(top, at)}]) == True{} : Bool}:
  +a = Ck.Puts.ok(Gv9.rule(own9), at, Nat.sub(top, at))
  K.and.i(Ck.Puts.ok(Gv9.rule(own9), lo, Nat.sub(hi, lo)), a && True{}, Mc.puts(own9, lo, Nat.sub(hi, lo), low, far.low(Gv9.Low.shut(own9), lo, hi, at, ens, Nat.sub(hi, lo), L.le.eq(Nat.add(Nat.sub(hi, lo), lo), hi, span(lo, hi, lh)), f)),
    K.and.i(a, True{}, Mc.puts(own9, at, Nat.sub(top, at), K.le.trans(Gv9.Lo(own9), lo, at, low, K.le.trans(lo, hi, at, lh, ha)),
      Gv9.far.high(Gv9.Low.shut(own9), lo, hi, at, ens, at, Nat.sub(top, at), K.le.refl(at), (%Equal.sym(Nat, Nat.add(Nat.sub(top, at), at), top, span(at, top, ta)) : Sp.Le(_, ens); te), f)), {==}))

# the heap is right for the mark
def right(+m: S.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +top: Nat, +end: Nat, +two: Sp.Le(2n, lo), +lh: Sp.Le(lo, hi), +hx: Sp.Le(hi, x), +xt: Sp.Le(x, top), +te: Sp.Le(top, end), +st: {Bm.Steps.ok(Bm.Many(end), S.Pass{m, top, x, False{}}, lo, hi, end) == True{} : Bool}) -> {Bm.Scan.right(m, lo, hi, x, top, end) == True{} : Bool}:
  +z = Bm.Steps.ok(Bm.Many(end), S.Pass{m, top, x, False{}}, lo, hi, end)
  K.and.i(Nat.is_le(2n, lo) && Nat.is_le(lo, hi), (Nat.is_le(hi, x) && Nat.is_le(x, top)) && (Nat.is_le(top, end) && z), K.and.i(Nat.is_le(2n, lo), Nat.is_le(lo, hi), two, lh),
    K.and.i(Nat.is_le(hi, x) && Nat.is_le(x, top), Nat.is_le(top, end) && z, K.and.i(Nat.is_le(hi, x), Nat.is_le(x, top), hx, xt), K.and.i(Nat.is_le(top, end), z, te, st)))

# The run
# -------

def low.fine(+own9: Gv9.Low, z: In.Zone, fine: In0.Zone.fine(own9, z)) -> In.Zone.fine(z):
  match z fine:
    case In.Zone{+lo, _, _, _, _, _, _, _, _, _} Tuple{Tuple{+a, b}, c}:
      ((Gv9.four(own9, lo, a), b), c)

# what the steps of the mark come to
def Came(+own9: Gv9.Low, +q: Nat, +v: Lk.Env, +z: In.Zone, +m: S.Ws(), +m2: S.Ws(), +top2: Nat) -> Data:
  {Scan(own9, v, z, 1n+q, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}

def First(+z: In.Zone, +m: S.Ws()) -> S.Pass:
  S.Pass{m, Me0.Zone.base(z), In.Zone.at(z), False{}}

def mark.run(+own9: Gv9.Low, +q: Nat, v: Lk.Env, z: In.Zone, +m: S.Ws(), +m2: S.Ws(), +top2: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(Gv9.Lo(own9), In.Zone.lo(z)), +lh: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +ha: Sp.Le(In.Zone.hi(z), In.Zone.at(z)), +ab: Sp.Le(In.Zone.at(z), Me0.Zone.base(z)), +be: Sp.Le(Me0.Zone.base(z), Lk.Env.end(v)),
  +at2: Sp.Le(In.Zone.at(z), top2), +te2: Sp.Le(top2, In.Zone.ens(z)), +ss: Sh.Fines(z, Lk.Env.end(v), Bm.Many(Lk.Env.end(v)), First(z, m)), +run: {Sc.Scan(v, z, 1n+q, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
  +sm: {Co.Ends(v, z, Bm.Many(Lk.Env.end(v)), First(z, m)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, +zf9: Gv9.Far(own9, z)) -> Came(own9, q, v, z, m, m2, top2):
  match v z fv ss:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, +end} In.Zone{+lo, +hi, +at, +base, +ens, _, _, _, _, _} Tuple{+e, Tuple{_, Tuple{+f, _}}} Tuple{+fi, +no}:
      +s0 = {S.Pass{m, base, at, False{}} : S.Pass}
      +s9 = S.Pass.steps(Bm.Many(end), s0, lo, hi)
      +end2 = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      +a0 = Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, base, full, en, next}, g)
      +a9 = Hp.State.of(S.Pass.words(s9), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, S.Pass.up(s9), full, en, next}, g)
      +a2 = Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)
      +rt = right(m, lo, hi, at, base, end, Gv9.two(own9, lo, low), lh, ha, ab, be, Bmi.steps.of(Bm.Many(end), s0, lo, hi, end, fi, no))
      +et = {Equal.trans(Nat, Bm.Pass.top(s9), S.Pass.up(s9), top2, top.is(s9), Equal.cong(Nt.Res, Nat, r => Res.top(r), Nt.Res.ret{Nt.Wd.num{0n}, a9}, Nt.Res.ret{Nt.Wd.num{0n}, a2}, sm)) : {Bm.Pass.top(s9) == top2 : Nat}}
      Mc.fun.mark(own9, Nt.Fn.rt{Rt.Rt.scan()}, 1n, D.Fun.body(Rt.Fun.scan()), q, [Nt.Wd.adr{at}], a0, fs, [Nt.Wd.adr{Pass.at(s9)}], a9, Nt.Wd.num{0n}, a2, f, {==}, {==},
        (%e : {Bool.pick(Maybe<&2, Bm.Entry>, Bm.Scan.right(m, lo, hi, at, base, _), Some{Bm.Scan.done(S.Pass.steps(Bm.Many(_), s0, lo, hi), a0)}, None{}) == Some{Bm.Entry{[Nt.Wd.adr{Pass.at(s9)}], a9}} : Maybe<&2, Bm.Entry>};
          %Equal.sym(Bool, Bm.Scan.right(m, lo, hi, at, base, end), True{}, rt) : {Bool.pick(Maybe<&2, Bm.Entry>, _, Some{Bm.Scan.done(s9, a0)}, None{}) == Some{Bm.Entry{[Nt.Wd.adr{Pass.at(s9)}], a9}} : Maybe<&2, Bm.Entry>};
          Equal.cong(Bm.Entry, Maybe<&2, Bm.Entry>, y => Some{y}, Bm.Scan.done(s9, a0), Bm.Entry{[Nt.Wd.adr{Pass.at(s9)}], a9}, done.is(s9, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, base, full, en, next, g))),
        (%e : {Ck.Spots.ok(Gv9.rule(own9), [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{at, Nat.sub(Bm.Pass.top(S.Pass.steps(Bm.Many(_), s0, lo, hi)), at)}]) == True{} : Bool};
          %Equal.sym(Nat, Bm.Pass.top(s9), top2, et) : {Ck.Spots.ok(Gv9.rule(own9), [Sp.Spot{lo, Nat.sub(hi, lo)}, Sp.Spot{at, Nat.sub(_, at)}]) == True{} : Bool};
          far.spots(own9, lo, hi, at, ens, top2, low, lh, ha, at2, te2, zf9)),
        run, Inr{(O.lt.no(Pass.at(s9), S.Pass.up(s9), over(s9, no)), (Nt.Wd.num{0n}, ({==}, sm)))})

def none(-G: Type, +hi: Nat, +ens: Nat, +at: Nat, +f: Sp.Le(2n+Nat.add(hi, ens), at), +h: Sp.Le(at, ens)) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_lt(ens, ens), True{}, Equal.sym(Bool, Nat.is_lt(ens, ens), False{}, O.not.lt(ens, ens, K.le.refl(ens))),
    K.le.lt(ens, ens, K.le.trans(1n+ens, 2n+Nat.add(hi, ens), ens, K.le.trans(ens, Nat.add(hi, ens), 1n+Nat.add(hi, ens), L.le.up(hi, ens), K.le.succ(Nat.add(hi, ens), Nat.add(hi, ens), K.le.refl(Nat.add(hi, ens)))), K.le.trans(2n+Nat.add(hi, ens), at, ens, f, h)))))

def cap.of(v: Lk.Env, fv: Lk.Env.fine(v)) -> Ft.Cap(Sp.Pages.most(), Lk.Env.end(v)):
  match v fv:
    case Lk.Env{_, _, _, _, _, _, _, _} Tuple{_, Tuple{c, _}}:
      c

# there are steps for the run
def more(+own9: Gv9.Low, k: Nat, +v: Lk.Env, +z: In.Zone, +m: S.Ws(), +m2: S.Ws(), +top2: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(Gv9.Lo(own9), In.Zone.lo(z)), +lh: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +ha: Sp.Le(In.Zone.hi(z), In.Zone.at(z)), +ab: Sp.Le(In.Zone.at(z), Me0.Zone.base(z)), +be: Sp.Le(Me0.Zone.base(z), Lk.Env.end(v)),
  +at2: Sp.Le(In.Zone.at(z), top2), +te2: Sp.Le(top2, In.Zone.ens(z)), +ss: Sh.Fines(z, Lk.Env.end(v), Bm.Many(Lk.Env.end(v)), First(z, m)), +run: {Sc.Scan(v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
  +sm: {Co.Ends(v, z, Bm.Many(Lk.Env.end(v)), First(z, m)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, +zf9: Gv9.Far(own9, z), +fu: Sp.Le(2n+Nat.add(In.Zone.hi(z), In.Zone.ens(z)), Nat.add(k, In.Zone.at(z))), +ae: Sp.Le(In.Zone.at(z), In.Zone.ens(z))) ->
  {Scan(own9, v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}:
  match k:
    case 0n:
      none({Scan(own9, v, z, 0n, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, In.Zone.hi(z), In.Zone.ens(z), In.Zone.at(z), fu, ae)
    case 1n+(+q):
      mark.run(own9, q, v, z, m, m2, top2, fv, low, lh, ha, ab, be, at2, te2, ss, run, sm, zf9)

def all.zone(+own9: Gv9.Low, k: Nat, +v: Lk.Env, z: In.Zone, +m: S.Ws(), +m2: S.Ws(), +top2: Nat, +ns2: List<&2, Sp.Spot>, +zs2: Sp.Tree, +fv: Lk.Env.fine(v), +cap: Ft.Cap(Sp.Pages.most(), Lk.Env.end(v)), +fine: In0.Zone.fine(own9, z), +ready: Me0.Ready(z, m), +fuel: Sc.Fuel(z, k, In.Zone.at(z), Lk.Env.end(v)),
  +run: {Sc.Scan(v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}, +new: Dn.Heap.new(z, m2, top2, ns2, zs2), +zf9: Gv9.Far(own9, z)) ->
  {Scan(own9, v, z, k, In.Zone.at(z), m, Me0.Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res}:
  match k z fine ready fuel new:
    case +k0 In.Zone{+lo, +hi, +at, +base, +ens, +ys, +old, +xs, +fl, +km} Tuple{Tuple{+low, +ov}, Tuple{+fit, Tuple{Tuple{+ha, +fo}, +ab}}} Tuple{Tuple{+li, +ek}, Tuple{+eb, Tuple{+hx, +rm}}} Tuple{+he, +fu} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+sm2, Tuple{+te2, _}}}}}}:
      +z0 = {In.Zone{lo, hi, at, base, ens, ys, old, xs, fl, km} : In.Zone}
      +end = Lk.Env.end(v)
      +n = Bm.Many(end)
      +s0 = {S.Pass{m, base, at, False{}} : S.Pass}
      +lh = Wr.fit.le(ys, lo, hi, fit)
      +bn = K.le.trans(base, Nat.add(Mk.Size(ys), base), ens, L.le.up(Mk.Size(ys), base), rm)
      +ae = K.le.trans(at, base, ens, ab, bn)
      +fine0 = {((Gv9.four(own9, lo, low), ov), (fit, ((ha, fo), ab))) : In.Zone.fine(z0)}
      +held = {(m, (Nil{}, (0n, (xs, (So.Flags.no(Sp.Tree.count(xs)), (xs, (Me0.start(z0, m, fine0, ((li, ek), (eb, (hx, rm)))), Unit{}))))))) : Sh.Held(z0, s0)}
      +ss = Sh.fines(n, z0, end, fine0, cap, he, s0, held, K.le.trans(Nat.add(ens, ens), n, Nat.add(n, Nat.add(base, at)), K.le.trans(Nat.add(ens, ens), Nat.add(ens, end), n, K.le.mono(ens, ens, end, he), L.le.right(ens, end, end, he)), K.le.add(n, Nat.add(base, at))))
      +kb = Nat.add(n, 3n+hi)
      +ev = Co.scan.call(kb, v, z0, n, m, base, at, fv, K.le.trans(2n, 4n, lo, {==}, Gv9.four(own9, lo, low)), lh, K.le.trans(hi, at, end, ha, K.le.trans(at, ens, end, ae, he)), K.le.trans(2n, lo, at, Gv9.two(own9, lo, low), K.le.trans(lo, hi, at, lh, ha)), ab, K.le.trans(base, ens, end, bn, he), K.le.refl(kb),
        K.p2.fst(S.Fine(n, s0, lo, hi, end), {S.Pass.more(S.Pass.steps(n, s0, lo, hi)) == False{} : Bool}, ss), K.p2.snd(S.Fine(n, s0, lo, hi, end), {S.Pass.more(S.Pass.steps(n, s0, lo, hi)) == False{} : Bool}, ss))
      +s9 = S.Pass.steps(n, s0, lo, hi)
      +sm = same.end(kb, k0, Sc.Scan(v, z0, kb, at, m, base), Nt.Wd.num{0n}, Lk.Env.state(v, z0, S.Pass.words(s9), S.Pass.up(s9)), Nt.Wd.num{0n}, Lk.Env.state(v, z0, m2, top2), ev,
        Gs.later(kb, k0, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{at}], Lk.Env.state(v, z0, m, base), Lk.Env.fs(v), Nt.Wd.num{0n}, Lk.Env.state(v, z0, m2, top2), run))
      more(own9, k0, v, z0, m, m2, top2, fv, low, lh, ha, ab, K.le.trans(base, ens, end, bn, he), (%sm2 : Sp.Le(at, _); L.le.up(Sp.Tree.count(zs2), at)), te2, ss, run, sm, zf9, fu, ae)

def all.of(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +z: In.Zone, +m: S.Ws(), +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +ready: Me0.Ready(z, m), +fuel: Sc.Fuel(z, k, In.Zone.at(z), Lk.Env.end(v)), +zf9: Gv9.Far(own9, z), a: Me0.All(v, z, k, m)) -> All(own9, v, z, k, m):
  (+m2, (+top2, (+ns2, (+zs2, (+run, (+new, le)))))) = a
  (m2, (top2, (ns2, (zs2, (all.zone(own9, k, v, z, m, m2, top2, ns2, zs2, fv, cap.of(v, fv), fine, ready, fuel, run, new, zf9), (new, le))))))

def scan.all(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +z: In.Zone, +m: S.Ws(), +fv: Lk.Env.fine(v), +fine: In0.Zone.fine(own9, z), +ready: Me0.Ready(z, m), +fuel: Sc.Fuel(z, k, In.Zone.at(z), Lk.Env.end(v)), +zf9: Gv9.Far(own9, z)) -> All(own9, v, z, k, m):
  all.of(own9, k, v, z, m, fv, fine, ready, fuel, zf9, Me0.scan.all(k, v, z, m, fv, low.fine(own9, z, fine), ready, fuel))
