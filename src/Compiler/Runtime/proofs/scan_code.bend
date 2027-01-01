# collector: the code of Rt.scan does its steps
# =============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ./gc_scan.bend as Sc
import ./scan_steps.bend as S

# One step
# --------

def at.plain(w: Nt.Wd, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, h: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {S.Pass.at(w, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}:
  match w:
    case Nt.Wd.ptr{+v0, +v1, +v2, +v3}:
      K.ft({S.Pass.at(Nt.Wd.ptr{v0, v1, v2, v3}, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}, K.some.inj(Bool, True{}, False{}, h))
    case Nt.Wd.ctor{+v0}:
      {==}
    case Nt.Wd.odd{+v0}:
      {==}
    case Nt.Wd.lab{+v0}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{+v0}:
      {==}
    case Nt.Wd.word{+v0, +v1}:
      {==}
    case Nt.Wd.u32{+v0}:
      {==}
    case Nt.Wd.fun{+v0}:
      {==}
    case Nt.Wd.exp{+v0}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+v0, +v1}:
      {==}
    case Nt.Wd.fwd{+v0}:
      {==}
    case Nt.Wd.adr{+v0}:
      {==}
    case Nt.Wd.num{+v0}:
      {==}
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      {==}
    case Nt.Wd.slot{+v0, +v1}:
      {==}
    case Nt.Wd.raw{+v0}:
      {==}
    case Nt.Wd.flat{+v0, +v1}:
      {==}

def le.no(a: Nat, b: Nat, h: Sp.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b:
    case 0n +b0:
      K.ff({Nat.is_le(0n, b0) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      le.no(p, q, h)

def out.no(+b: Nat, +lo: Nat, +hi: Nat, h: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) -> {Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, Nat.is_le(lo, b), False{}, le.no(lo, b, e)) : {Bool.and(_, Nat.is_lt(b, hi)) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(Bool, Nat.is_lt(b, hi), False{}, O.not.lt(b, hi, e)) : {Bool.and(Nat.is_le(lo, b), _) == False{} : Bool}
      K.and.f(Nat.is_le(lo, b))

def at.past(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, h: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) -> {S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}:
  %Equal.sym(Bool, Bool.and(Nat.is_le(lo, b), Nat.is_lt(b, hi)), False{}, out.no(b, lo, hi, h)) : {Bool.pick(S.Pass, _, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}) == S.Pass{ws, top, x, False{}} : S.Pass}
  {==}

def at.in(+t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, l: Sp.Le(lo, b), h: Sp.Le(1n+b, hi)) -> {S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x, lo, hi) == S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x) : S.Pass}:
  %Equal.sym(Bool, Nat.is_le(lo, b), True{}, l) : {Bool.pick(S.Pass, Bool.and(_, Nat.is_lt(b, hi)), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}) == S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x) : S.Pass}
  %Equal.sym(Bool, Nat.is_lt(b, hi), True{}, K.le.lt(b, hi, h)) : {Bool.pick(S.Pass, _, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{ws, top, x, False{}}) == S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x) : S.Pass}
  {==}

def moved.new(f: Nt.Wd, +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, h: {Nt.Test.run(Nt.Test.fwd{}, f, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {S.Moved(f, t, d, o, b, ws, a, top, x) == S.Grown(Nt.Op.size.of(t, f), t, d, o, b, ws, a, top, x) : S.Pass}:
  match f:
    case Nt.Wd.ptr{+v0, +v1, +v2, +v3}:
      {==}
    case Nt.Wd.ctor{+v0}:
      {==}
    case Nt.Wd.odd{+v0}:
      {==}
    case Nt.Wd.lab{+v0}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{+v0}:
      {==}
    case Nt.Wd.word{+v0, +v1}:
      {==}
    case Nt.Wd.u32{+v0}:
      {==}
    case Nt.Wd.fun{+v0}:
      {==}
    case Nt.Wd.exp{+v0}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{+v0, +v1}:
      {==}
    case Nt.Wd.fwd{+v0}:
      K.ft({S.Moved(Nt.Wd.fwd{v0}, t, d, o, b, ws, a, top, x) == S.Grown(Nt.Op.size.of(t, Nt.Wd.fwd{v0}), t, d, o, b, ws, a, top, x) : S.Pass}, K.some.inj(Bool, True{}, False{}, h))
    case Nt.Wd.adr{+v0}:
      {==}
    case Nt.Wd.num{+v0}:
      {==}
    case Nt.Wd.arr{+v0, +v1, +v2, +v3}:
      {==}
    case Nt.Wd.slot{+v0, +v1}:
      {==}
    case Nt.Wd.raw{+v0}:
      {==}
    case Nt.Wd.flat{+v0, +v1}:
      {==}

def at.old(+w: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +c: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +ew: {w == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi), +ef: {Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}) ->
  {S.Pass.at(w, ws, a, top, x, lo, hi) == S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}} : S.Pass}:
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x, lo, hi) == S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}} : S.Pass}
  Equal.trans(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x, lo, hi), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}, at.in(t, d, b, o, ws, a, top, x, lo, hi, l, h),
    (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, b), Nt.Wd.fwd{c}, ef) : {S.Moved(_, t, d, o, b, ws, a, top, x) == S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}} : S.Pass}; {==}))

def at.new(+w: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +k: Nat, +ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +ew: {w == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(lo, b), +h: Sp.Le(1n+b, hi),
  +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) ->
  {S.Pass.at(w, ws, a, top, x, lo, hi) == S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}} : S.Pass}:
  +r = {S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}} : S.Pass}
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x, lo, hi) == r : S.Pass}
  Equal.trans(S.Pass, S.Pass.at(Nt.Wd.ptr{t, d, b, o}, ws, a, top, x, lo, hi), S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), r, at.in(t, d, b, o, ws, a, top, x, lo, hi, l, h),
    Equal.trans(S.Pass, S.Moved(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x), S.Grown(Nt.Op.size.of(t, Nt.Mem.get(ws, b)), t, d, o, b, ws, a, top, x), r, moved.new(Nt.Mem.get(ws, b), t, d, o, b, ws, a, top, x, ef),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(ws, b)), Some{Nt.Wd.num{k}}, ez) : {S.Grown(_, t, d, o, b, ws, a, top, x) == r : S.Pass}; {==})))

def in.of(z: In.Zone, +b: Nat, l: Sp.Le(In.Zone.lo(z), b), h: Sp.Le(1n+b, In.Zone.hi(z))) -> In.Zone.in(z, b):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      (l, h)

def out.of(z: In.Zone, +b: Nat, h: Sp.Alt(Sp.Le(1n+b, In.Zone.lo(z)), Sp.Le(In.Zone.hi(z), b))) -> In.Zone.out(z, b):
  match z:
    case In.Zone{_, _, _, _, _, _, _, _, _, _}:
      h

def few(-G: Type, p: Nat, +h: Nat, e: Sp.Le(Nat.add(p, 1n+h), 0n)) -> G:
  match p:
    case 0n:
      K.ff(G, e)
    case 1n+_:
      K.ff(G, e)

# Rt.follow
# ---------

# a call of it has gone some of the n steps from s on, and gave r; the steps that are left begin at the word x
def Went(+v: Lk.Env, +z: In.Zone, +n: Nat, +s: S.Pass, +x: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, n2 => Hp.Ex(S.Ws(), ws => Hp.Ex(Nat, top => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws, top)} : Nt.Res},
    Sp.And({S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z)) : S.Pass}, Sp.And(S.Fine(n2, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), Sp.And(Sp.Le(n2, n), Sp.And(Sp.Le(x, top), Sp.Le(top, Lk.Env.end(v))))))))))

def went.end(+v: Lk.Env, +z: In.Zone, +n: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws, top)} : Nt.Res}, f: S.Fine(n, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), xt: Sp.Le(x, top), te: Sp.Le(top, Lk.Env.end(v))) ->
  Went(v, z, n, S.Pass{ws, top, x, False{}}, x, r):
  (n, (ws, (top, (e, ({==}, (f, (K.le.refl(n), (xt, te))))))))

# one step first: from s, which has more, to s1
def went.step(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: S.Pass, +s1: S.Pass, +x: Nat, +r: Nt.Res, +r1: Nt.Res, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)) == s1 : S.Pass}, +er: {r == r1 : Nt.Res}, h: Went(v, z, p, s1, x, r1)) -> Went(v, z, 1n+p, s, x, r):
  (+n2, h1) = h
  (+ws, h2) = h1
  (+top, h3) = h2
  (a, h4) = h3
  (b, h5) = h4
  (f, h6) = h5
  (c, le) = h6
  (n2, (ws, (top, (Equal.trans(Nt.Res, r, r1, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws, top)}, er, a),
    ((%Equal.sym(Bool, S.Pass.more(s), True{}, m) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), s) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z)) : S.Pass};
      %Equal.sym(S.Pass, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), s1, e) : {S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass.steps(n2, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z)) : S.Pass}; b),
      (f, (K.le.succ(n2, p, c), le)))))))

def Follows(+v: Lk.Env, +z: In.Zone, +n: Nat, +k: Nat, +ws: S.Ws(), +y: Nat, +x: Nat) -> Data:
  Went(v, z, n, S.Pass{ws, 1n+y, x, True{}}, x, Sc.Follow(v, z, k, y, ws, 1n+y))

# the word of a step of Rt.follow. next: the lemma for the steps after it
def Later(+v: Lk.Env, +z: In.Zone, +p: Nat, +k: Nat, +x: Nat) -> Type:
  @+ws: S.Ws() -> @+y: Nat -> @+xy: Sp.Le(x, y) -> @+te: Sp.Le(1n+y, Lk.Env.end(v)) -> @+f: S.Fine(p, S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)) -> @+g: {S.Pass.more(S.Pass.steps(p, S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool} -> Follows(v, z, p, k, ws, y, x)

def follow.stay(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Lk.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, +e: {S.Pass.at(Nt.Mem.get(ws, y), ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{ws, 1n+y, x, False{}} : S.Pass}, +er: {Sc.Follow(v, z, 2n+s, y, ws, 1n+y) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws, 1n+y)} : Nt.Res}) -> Follows(v, z, 1n+p, 2n+s, ws, y, x):
  went.step(v, z, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws, 1n+y, x, False{}}, x, Sc.Follow(v, z, 2n+s, y, ws, 1n+y), Sc.Follow(v, z, 2n+s, y, ws, 1n+y), {==}, e, {==},
    went.end(v, z, p, ws, 1n+y, x, Sc.Follow(v, z, 2n+s, y, ws, 1n+y), er, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), K.le.succ(x, y, xy), te))

def follow.old(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Lk.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +c: Nat, +ew: {Nt.Mem.get(ws, y) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(In.Zone.lo(z), b), +h: Sp.Le(1n+b, In.Zone.hi(z)), +ef: {Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}, +lc: Sp.Le(1n+c, Lk.Env.end(v))) -> Follows(v, z, 1n+p, 2n+s, ws, y, x):
  +ws2 = Nt.Wds.set(ws, y, Nt.Wd.ptr{t, d, c, o})
  +e = at.old(Nt.Mem.get(ws, y), t, d, b, o, c, ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z), ew, l, h, ef)
  +lb = K.le.trans(1n+b, In.Zone.hi(z), Lk.Env.end(v), h, high)
  went.step(v, z, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws2, 1n+y, x, False{}}, x, Sc.Follow(v, z, 2n+s, y, ws, 1n+y), Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws2, 1n+y)}, {==}, e,
    Sc.follow.old(v, z, 1n+s, y, ws, 1n+y, fv, te, K.le.trans(2n, x, y, two, xy), t, d, o, b, ew, K.le.trans(b, 1n+b, Lk.Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), c, ws,
      Lk.run.old(v, z, s, ws, 1n+y, t, d, o, b, c, fv, ef, lb, lc), in.of(z, b, l, h)),
    went.end(v, z, p, ws2, 1n+y, x, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws2, 1n+y)}, {==}, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), K.le.succ(x, y, xy), te))

def follow.new(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Lk.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, next: Later(v, z, p, 1n+s, x), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, k: Nat, +ew: {Nt.Mem.get(ws, y) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(In.Zone.lo(z), b), +h: Sp.Le(1n+b, In.Zone.hi(z)), +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +lh: Sp.Le(Nat.add(k, b), In.Zone.hi(z)), +lt: Sp.Le(Nat.add(k, b), 1n+y), +le: Sp.Le(Nat.add(k, 1n+y), Lk.Env.end(v))) -> Follows(v, z, 1n+p, 2n+s, ws, y, x):
  match k:
    case 0n:
      K.ff(Follows(v, z, 1n+p, 2n+s, ws, y, x), some)
    case 1n+(+j):
      +y2 = Nat.add(j, 1n+y)
      +ws2 = Nt.Wds.set(Mv.Mem.moved(1n+j, ws, b, 1n+y), y, Nt.Wd.ptr{t, d, 1n+y, o})
      +e = at.new(Nt.Mem.get(ws, y), t, d, b, o, 1n+j, ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z), ew, l, h, ef, ez)
      +lb = K.le.trans(1n+b, In.Zone.hi(z), Lk.Env.end(v), h, high)
      +up = L.le.up(j, 1n+y)
      went.step(v, z, p, S.Pass{ws, 1n+y, x, True{}}, S.Pass{ws2, 1n+y2, x, True{}}, x, Sc.Follow(v, z, 2n+s, y, ws, 1n+y), Sc.Follow(v, z, 1n+s, y2, ws2, 1n+y2), {==}, e,
        Sc.follow.new(v, z, 1n+s, y, ws, 1n+y, fv, te, K.le.trans(2n, x, y, two, xy), t, d, o, b, ew, K.le.trans(b, 1n+b, Lk.Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), 1n+y, Mv.Mem.moved(1n+j, ws, b, 1n+y), y2,
          Lk.run.new(v, z, s, ws, 1n+y, t, d, o, b, 1n+j, fv, ef, ez, some, lt, le, K.le.trans(2n, In.Zone.lo(z), b, low, l), K.le.trans(1n+j, In.Zone.hi(z), s, K.le.trans(1n+j, Nat.add(1n+j, b), In.Zone.hi(z), K.le.add(1n+j, b), lh), deep)), in.of(z, b, l, h),
          up, K.le.trans(y2, 1n+y2, Lk.Env.end(v), K.le.succ(y2, y2, K.le.refl(y2)), le)),
        next(ws2, y2, K.le.trans(x, 1n+y, y2, K.le.succ(x, y, xy), up), le, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), (%e : {S.Pass.more(S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}; g)))

def follow.word(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: Nat, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Lk.Env.end(v)), +deep: Sp.Le(In.Zone.hi(z), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, next: Later(v, z, p, 1n+s, x), h: S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v))) -> Follows(v, z, 1n+p, 2n+s, ws, y, x):
  match h:
    case Inl{+no}:
      follow.stay(v, z, p, s, ws, y, x, fv, low, ord, high, two, xy, te, deep, f, g, at.plain(Nt.Mem.get(ws, y), ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z), no), Sc.follow.plain(v, z, 1n+s, y, ws, 1n+y, fv, te, no))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(+fb, +out)})))))}:
      follow.stay(v, z, p, s, ws, y, x, fv, low, ord, high, two, xy, te, deep, f, g,
        (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, y), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{ws, 1n+y, x, False{}} : S.Pass}; at.past(t, d, b, o, ws, y, 1n+y, x, In.Zone.lo(z), In.Zone.hi(z), out)),
        Sc.follow.out(v, z, 1n+s, y, ws, 1n+y, fv, te, t, d, o, b, ew, ord, fb, out.of(z, b, out)))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inl{(+c, (+ef, +lc))})})))))}:
      follow.old(v, z, p, s, ws, y, x, fv, low, ord, high, two, xy, te, deep, f, g, t, d, b, o, c, ew, l, h, ef, K.le.trans(1n+c, 1n+y, Lk.Env.end(v), lc, te))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inr{(+k, ((+ef, +ez), (+some, (+lh, (+lt, +le)))))})})))))}:
      follow.new(v, z, p, s, ws, y, x, fv, low, ord, high, two, xy, te, deep, f, g, next, t, d, b, o, k, ew, l, h, ef, ez, some, lh, lt, le)

def follow.run(n: Nat, k: Nat, +v: Lk.Env, +z: In.Zone, +ws: S.Ws(), +y: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xy: Sp.Le(x, y), +te: Sp.Le(1n+y, Lk.Env.end(v)), +fuel: Sp.Le(Nat.add(n, 1n+In.Zone.hi(z)), k), +f: S.Fine(n, S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}) -> Follows(v, z, n, k, ws, y, x):
  match n k:
    case 0n +k0:
      K.ft(Follows(v, z, 0n, k0, ws, y, x), g)
    case 1n+(+p) 0n:
      K.ff(Follows(v, z, 1n+p, 0n, ws, y, x), fuel)
    case 1n+(+p) 1n+0n:
      few(Follows(v, z, 1n+p, 1n, ws, y, x), p, In.Zone.hi(z), fuel)
    case 1n+(+p) 2n+(+s):
      +fw = L.fst(S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), f)
      +fs = L.snd(S.Word.fine(Nt.Mem.get(ws, y), ws, 1n+y, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), f)
      +fuel2 = {(%K.add.succ(p, In.Zone.hi(z)) : Sp.Le(_, 1n+s); fuel) : Sp.Le(1n+Nat.add(p, In.Zone.hi(z)), 1n+s)}
      follow.word(v, z, p, s, ws, y, x, fv, low, ord, high, two, xy, te, K.le.trans(In.Zone.hi(z), Nat.add(p, In.Zone.hi(z)), s, L.le.up(p, In.Zone.hi(z)), fuel2), fs, g,
        +ws2 => +y2 => +xy2 => +te2 => +f2 => +g2 => follow.run(p, 1n+s, v, z, ws2, y2, x, fv, low, ord, high, two, xy2, te2, fuel, f2, g2), fw)

# Rt.scan
# -------

# how it ends when the steps from s on do
def Ends(+v: Lk.Env, +z: In.Zone, +n: Nat, +s: S.Pass) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))), S.Pass.up(S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z))))}

def ends.step(+v: Lk.Env, +z: In.Zone, +p: Nat, +s: S.Pass, +s1: S.Pass, +m: {S.Pass.more(s) == True{} : Bool}, +e: {S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)) == s1 : S.Pass}) -> {Ends(v, z, 1n+p, s) == Ends(v, z, p, s1) : Nt.Res}:
  Equal.cong(S.Pass, Nt.Res, t => Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(t), S.Pass.up(t))}, S.Pass.steps(1n+p, s, In.Zone.lo(z), In.Zone.hi(z)), S.Pass.steps(p, s1, In.Zone.lo(z), In.Zone.hi(z)),
    (%Equal.sym(Bool, S.Pass.more(s), True{}, m) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), s) == S.Pass.steps(p, s1, In.Zone.lo(z), In.Zone.hi(z)) : S.Pass};
      Equal.cong(S.Pass, S.Pass, t => S.Pass.steps(p, t, In.Zone.lo(z), In.Zone.hi(z)), S.Pass.step(s, In.Zone.lo(z), In.Zone.hi(z)), s1, e)))

def ends.same(+v: Lk.Env, +z: In.Zone, +n: Nat, +n2: Nat, +s: S.Pass, +t: S.Pass, +e: {S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass.steps(n2, t, In.Zone.lo(z), In.Zone.hi(z)) : S.Pass}) -> {Ends(v, z, n, s) == Ends(v, z, n2, t) : Nt.Res}:
  Equal.cong(S.Pass, Nt.Res, r => Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(r), S.Pass.up(r))}, S.Pass.steps(n, s, In.Zone.lo(z), In.Zone.hi(z)), S.Pass.steps(n2, t, In.Zone.lo(z), In.Zone.hi(z)), e)

def more.on(+ws: S.Ws(), +top: Nat, +x: Nat, h: Sp.Le(1n+x, top)) -> {S.Pass.more(S.Pass{ws, top, x, False{}}) == True{} : Bool}:
  K.le.lt(x, top, h)

# what is known of fewer steps, with the word at x next
def Known(+v: Lk.Env, +z: In.Zone, +p: Nat, +u: Ps.At, +s: Nat) -> Type:
  @+n: Nat -> @+ws: S.Ws() -> @+top: Nat -> @+np: Sp.Le(n, p) -> @+xt: Sp.Le(Ps.At.at(u), top) -> @+te: Sp.Le(top, Lk.Env.end(v)) -> @+f: S.Fine(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)) -> @+g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool} ->
    {Sc.Run(v, z, u, s, ws, top) == Ends(v, z, n, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}

def Again(+v: Lk.Env, +z: In.Zone, +p: Nat, +a: Nat, +s: Nat) -> Type:
  Known(v, z, p, Ps.At.first{1n+a}, s)

# a new call
def again(+v: Lk.Env, +z: In.Zone, +p: Nat, +a: Nat, +s: Nat, +n: Nat, +ws: S.Ws(), +top: Nat, kn: Again(v, z, p, a, s), +np: Sp.Le(n, p), +xt: Sp.Le(1n+a, top), +te: Sp.Le(top, Lk.Env.end(v)), +f: S.Fine(n, S.Pass{ws, top, 1n+a, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, 1n+a, False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}) ->
  {Sc.Scan(v, z, 1n+s, 1n+a, ws, top) == Ends(v, z, n, S.Pass{ws, top, 1n+a, False{}}) : Nt.Res}:
  Equal.trans(Nt.Res, Sc.Scan(v, z, 1n+s, 1n+a, ws, top), Sc.Run(v, z, Ps.At.first{1n+a}, s, ws, top), Ends(v, z, n, S.Pass{ws, top, 1n+a, False{}}), Sc.call.run(v, z, s, 1n+a, ws, top), kn(n, ws, top, np, xt, te, f, g))

# after a word that is no pointer
def after(u: Ps.At, +v: Lk.Env, +z: In.Zone, +p: Nat, +s: Nat, +ws: S.Ws(), +top: Nat, same: @+w: Nt.Wd -> Known(v, z, p, Ps.At.second{Ps.At.at(u), w}, 1n+s), kn: Again(v, z, p, Ps.At.at(u), s), +xt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +f: S.Fine(p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}) ->
  {Sc.After(u, v, z, 1n+s, ws, top) == Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}) : Nt.Res}:
  match u:
    case Ps.At.first{+a}:
      same(Nt.Mem.get(ws, a))(p, ws, top, K.le.refl(p), xt, te, f, g)
    case Ps.At.second{+a, _}:
      again(v, z, p, 1n+a, s, p, ws, top, kn, K.le.refl(p), xt, te, f, g)

def scan.plain(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, +s: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +lt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, same: @+w: Nt.Wd -> Known(v, z, p, Ps.At.second{Ps.At.at(u), w}, 1n+s), kn: Again(v, z, p, Ps.At.at(u), s), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, Ps.At.at(u)), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Sc.Run(v, z, u, 1n+s, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  +e = at.plain(Nt.Mem.get(ws, Ps.At.at(u)), ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z), no)
  Equal.trans(Nt.Res, Sc.Run(v, z, u, 1n+s, ws, top), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}),
    Equal.trans(Nt.Res, Sc.Run(v, z, u, 1n+s, ws, top), Sc.After(u, v, z, 1n+s, ws, top), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), Sc.run.plain(v, z, u, 1n+s, ws, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), no),
      after(u, v, z, p, s, ws, top, same, kn, lt, te, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), (%e : {S.Pass.more(S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}; g))),
    Equal.sym(Nt.Res, Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), ends.step(v, z, p, S.Pass{ws, top, Ps.At.at(u), False{}}, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}, more.on(ws, top, Ps.At.at(u), lt), e)))

def scan.out(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, +s: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +lt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, kn: Again(v, z, p, Ps.At.at(u), s), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +ew: {Nt.Mem.get(ws, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +out: Sp.Alt(Sp.Le(1n+b, In.Zone.lo(z)), Sp.Le(In.Zone.hi(z), b))) -> {Sc.Run(v, z, u, 1n+s, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  +e = {(%Equal.sym(Nt.Wd, Nt.Mem.get(ws, Ps.At.at(u)), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{ws, top, 1n+Ps.At.at(u), False{}} : S.Pass}; at.past(t, d, b, o, ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z), out)) :
    {S.Pass.at(Nt.Mem.get(ws, Ps.At.at(u)), ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{ws, top, 1n+Ps.At.at(u), False{}} : S.Pass}}
  Equal.trans(Nt.Res, Sc.Run(v, z, u, 1n+s, ws, top), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}),
    Equal.trans(Nt.Res, Sc.Run(v, z, u, 1n+s, ws, top), Sc.Scan(v, z, 1n+s, 1n+Ps.At.at(u), ws, top), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), Sc.run.out(v, z, u, 1n+s, ws, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), t, d, o, b, ew, ord, fb, out.of(z, b, out)),
      again(v, z, p, Ps.At.at(u), s, p, ws, top, kn, K.le.refl(p), lt, te, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), (%e : {S.Pass.more(S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}; g))),
    Equal.sym(Nt.Res, Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}), Ends(v, z, p, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}), ends.step(v, z, p, S.Pass{ws, top, Ps.At.at(u), False{}}, S.Pass{ws, top, 1n+Ps.At.at(u), False{}}, more.on(ws, top, Ps.At.at(u), lt), e)))

def scan.old(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, +r: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +lt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), 1n+r), +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, kn: Again(v, z, p, Ps.At.at(u), 1n+r), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +c: Nat, +ew: {Nt.Mem.get(ws, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(In.Zone.lo(z), b), +h: Sp.Le(1n+b, In.Zone.hi(z)),
  +ef: {Nt.Mem.get(ws, b) == Nt.Wd.fwd{c} : Nt.Wd}, +lc: Sp.Le(1n+c, Lk.Env.end(v))) -> {Sc.Run(v, z, u, 2n+r, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  +ws2 = Nt.Wds.set(ws, Ps.At.at(u), Nt.Wd.ptr{t, d, c, o})
  +s1 = {S.Pass{ws2, top, 1n+Ps.At.at(u), False{}} : S.Pass}
  +e = at.old(Nt.Mem.get(ws, Ps.At.at(u)), t, d, b, o, c, ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z), ew, l, h, ef)
  +lb = K.le.trans(1n+b, In.Zone.hi(z), Lk.Env.end(v), h, high)
  Equal.trans(Nt.Res, Sc.Run(v, z, u, 2n+r, ws, top), Ends(v, z, p, s1), Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}),
    Equal.trans(Nt.Res, Sc.Run(v, z, u, 2n+r, ws, top), Sc.Scan(v, z, 2n+r, 1n+Ps.At.at(u), ws2, top), Ends(v, z, p, s1),
      Sc.run.old(v, z, u, 2n+r, ws, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two, t, d, o, b, ew, K.le.trans(b, 1n+b, Lk.Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), c, ws, Lk.run.old(v, z, 1n+r, ws, top, t, d, o, b, c, fv, ef, lb, lc), in.of(z, b, l, h)),
      again(v, z, p, Ps.At.at(u), 1n+r, p, ws2, top, kn, K.le.refl(p), lt, te, (%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f), (%e : {S.Pass.more(S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}; g))),
    Equal.sym(Nt.Res, Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}), Ends(v, z, p, s1), ends.step(v, z, p, S.Pass{ws, top, Ps.At.at(u), False{}}, s1, more.on(ws, top, Ps.At.at(u), lt), e)))

# the cells of the list behind the word move in Rt.follow, then the scan goes on
def scan.went(+v: Lk.Env, +z: In.Zone, +p: Nat, +a: Nat, +s: Nat, +s1: S.Pass, +r: Nt.Res, +run: Nt.Res, +g: {S.Pass.more(S.Pass.steps(p, s1, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, kn: Again(v, z, p, a, s), h: Went(v, z, p, s1, 1n+a, r),
  go: @+ws: S.Ws() -> @+top: Nat -> @+e: {r == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, ws, top)} : Nt.Res} -> {run == Sc.Scan(v, z, 1n+s, 1n+a, ws, top) : Nt.Res}) -> {run == Ends(v, z, p, s1) : Nt.Res}:
  (+n2, h1) = h
  (+ws, h2) = h1
  (+top, h3) = h2
  (+er, h4) = h3
  (+b, h5) = h4
  (+f, h6) = h5
  (+c, h7) = h6
  (+xt, +te) = h7
  +t = {S.Pass{ws, top, 1n+a, False{}} : S.Pass}
  Equal.trans(Nt.Res, run, Sc.Scan(v, z, 1n+s, 1n+a, ws, top), Ends(v, z, p, s1), go(ws, top, er),
    Equal.trans(Nt.Res, Sc.Scan(v, z, 1n+s, 1n+a, ws, top), Ends(v, z, n2, t), Ends(v, z, p, s1),
      again(v, z, p, a, s, n2, ws, top, kn, c, xt, te, f, (%b : {S.Pass.more(_) == False{} : Bool}; g)),
      Equal.sym(Nt.Res, Ends(v, z, p, s1), Ends(v, z, n2, t), ends.same(v, z, p, n2, s1, t, b))))

def scan.new(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, +r: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +lt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), 1n+r), +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}, kn: Again(v, z, p, Ps.At.at(u), 1n+r), +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, k: Nat, +ew: {Nt.Mem.get(ws, Ps.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +l: Sp.Le(In.Zone.lo(z), b), +h: Sp.Le(1n+b, In.Zone.hi(z)),
  +ef: {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(ws, b), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ez: {Nt.Op.size.of(t, Nt.Mem.get(ws, b)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +lh: Sp.Le(Nat.add(k, b), In.Zone.hi(z)), +lo: Sp.Le(Nat.add(k, b), top),
  +le: Sp.Le(Nat.add(k, top), Lk.Env.end(v))) -> {Sc.Run(v, z, u, 2n+r, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  match k:
    case 0n:
      K.ff({Sc.Run(v, z, u, 2n+r, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}, some)
    case 1n+(+j):
      +y = Nat.add(j, top)
      +m2 = Mv.Mem.moved(1n+j, ws, b, top)
      +ws2 = Nt.Wds.set(m2, Ps.At.at(u), Nt.Wd.ptr{t, d, top, o})
      +s1 = {S.Pass{ws2, 1n+y, 1n+Ps.At.at(u), True{}} : S.Pass}
      +e = at.new(Nt.Mem.get(ws, Ps.At.at(u)), t, d, b, o, 1n+j, ws, Ps.At.at(u), top, 1n+Ps.At.at(u), In.Zone.lo(z), In.Zone.hi(z), ew, l, h, ef, ez)
      +lb = K.le.trans(1n+b, In.Zone.hi(z), Lk.Env.end(v), h, high)
      +f1 = {(%e : S.Fine(p, _, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)); f) : S.Fine(p, s1, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v))}
      +g1 = {(%e : {S.Pass.more(S.Pass.steps(p, _, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}; g) : {S.Pass.more(S.Pass.steps(p, s1, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}}
      +hr = {K.le.trans(In.Zone.hi(z), Nat.add(p, 1n+In.Zone.hi(z)), r, K.le.trans(In.Zone.hi(z), 1n+In.Zone.hi(z), Nat.add(p, 1n+In.Zone.hi(z)), K.le.succ(In.Zone.hi(z), In.Zone.hi(z), K.le.refl(In.Zone.hi(z))), L.le.up(p, 1n+In.Zone.hi(z))), (%K.add.succ(p, 1n+In.Zone.hi(z)) : Sp.Le(_, 1n+r); deep)) : Sp.Le(In.Zone.hi(z), r)}
      +ly = K.le.trans(y, 1n+y, Lk.Env.end(v), K.le.succ(y, y, K.le.refl(y)), le)
      +ty = L.le.up(j, top)
      Equal.trans(Nt.Res, Sc.Run(v, z, u, 2n+r, ws, top), Ends(v, z, p, s1), Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}),
        scan.went(v, z, p, Ps.At.at(u), 1n+r, s1, Sc.Follow(v, z, 2n+r, y, ws2, 1n+y), Sc.Run(v, z, u, 2n+r, ws, top), g1, kn,
          follow.run(p, 2n+r, v, z, ws2, y, 1n+Ps.At.at(u), fv, low, ord, high, K.le.succ(2n, Ps.At.at(u), two), K.le.trans(1n+Ps.At.at(u), top, y, lt, ty), le,
            K.le.trans(Nat.add(p, 1n+In.Zone.hi(z)), r, 2n+r, (%K.add.succ(p, 1n+In.Zone.hi(z)) : Sp.Le(_, 1n+r); deep), K.le.succ(r, 1n+r, K.le.succ(r, r, K.le.refl(r)))), f1, g1),
          +ws4 => +top4 => +ef4 => Sc.run.new(v, z, u, 2n+r, ws, top, fv, lt, K.le.trans(1n+Ps.At.at(u), top, Lk.Env.end(v), lt, te), two, t, d, o, b, ew, K.le.trans(b, 1n+b, Lk.Env.end(v), K.le.succ(b, b, K.le.refl(b)), lb), top, m2, y,
            Lk.run.new(v, z, 1n+r, ws, top, t, d, o, b, 1n+j, fv, ef, ez, some, lo, le, K.le.trans(2n, In.Zone.lo(z), b, low, l), K.le.trans(1n+j, In.Zone.hi(z), 1n+r, K.le.trans(1n+j, Nat.add(1n+j, b), In.Zone.hi(z), K.le.add(1n+j, b), lh), K.le.succ(In.Zone.hi(z), r, hr))), in.of(z, b, l, h), ty, ly, ws4, top4, ef4)),
        Equal.sym(Nt.Res, Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}), Ends(v, z, p, s1), ends.step(v, z, p, S.Pass{ws, top, Ps.At.at(u), False{}}, s1, more.on(ws, top, Ps.At.at(u), lt), e)))

def none.s(-G: Type, p: Nat, +h: Nat, e: Sp.Le(Nat.add(p, 2n+h), 0n)) -> G:
  match p:
    case 0n:
      K.ff(G, e)
    case 1n+_:
      K.ff(G, e)

def scan.word(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, s: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +lt: Sp.Le(1n+Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), s), +f: S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool},
  same: @+w: Nt.Wd -> Known(v, z, p, Ps.At.second{Ps.At.at(u), w}, 1n+s), kn: Again(v, z, p, Ps.At.at(u), s), h: S.Word.fine(Nt.Mem.get(ws, Ps.At.at(u)), ws, top, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v))) -> {Sc.Run(v, z, u, 1n+s, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  match s h:
    case 0n _:
      none.s({Sc.Run(v, z, u, 1n, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}, p, In.Zone.hi(z), deep)
    case 1n+(+r) Inl{+no}:
      scan.plain(v, z, u, p, 1n+r, ws, top, fv, low, ord, high, two, lt, te, deep, f, g, same, kn, no)
    case 1n+(+r) Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(+fb, +out)})))))}:
      scan.out(v, z, u, p, 1n+r, ws, top, fv, low, ord, high, two, lt, te, deep, f, g, kn, t, d, b, o, ew, fb, out)
    case 1n+(+r) Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inl{(+c, (+ef, +lc))})})))))}:
      scan.old(v, z, u, p, r, ws, top, fv, low, ord, high, two, lt, te, deep, f, g, kn, t, d, b, o, c, ew, l, h, ef, K.le.trans(1n+c, top, Lk.Env.end(v), lc, te))
    case 1n+(+r) Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+l, +h), Inr{(+k, ((+ef, +ez), (+some, (+lh, (+lo, +le)))))})})))))}:
      scan.new(v, z, u, p, r, ws, top, fv, low, ord, high, two, lt, te, deep, f, g, kn, t, d, b, o, k, ew, l, h, ef, ez, some, lh, lo, le)

def scan.stop(+v: Lk.Env, +z: In.Zone, +u: Ps.At, +n: Nat, +q: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +xt: Sp.Le(Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +no: {Nat.is_lt(Ps.At.at(u), top) == False{} : Bool}, +e: {S.Pass.steps(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)) == S.Pass{ws, top, Ps.At.at(u), False{}} : S.Pass}) -> {Sc.Run(v, z, u, q, ws, top) == Ends(v, z, n, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  %Equal.sym(S.Pass, S.Pass.steps(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), S.Pass{ws, top, Ps.At.at(u), False{}}, e) : {Sc.Run(v, z, u, q, ws, top) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, S.Pass.words(_), S.Pass.up(_))} : Nt.Res}
  Sc.run.end(v, z, u, q, ws, top, fv, K.le.trans(Ps.At.at(u), top, Lk.Env.end(v), xt, te), K.lt.not(Ps.At.at(u), top, no))

def scan.if(b: Bool, +v: Lk.Env, +z: In.Zone, +u: Ps.At, +p: Nat, +s: Nat, +ws: S.Ws(), +top: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +xt: Sp.Le(Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +deep: Sp.Le(Nat.add(p, 2n+In.Zone.hi(z)), s), +q: {Nat.is_lt(Ps.At.at(u), top) == b : Bool},
  +f: S.If(b, Sp.And(S.Word.fine(Nt.Mem.get(ws, Ps.At.at(u)), ws, top, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)))), +g: {S.Pass.more(Bool.pick(S.Pass, b, S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), S.Pass{ws, top, Ps.At.at(u), False{}})) == False{} : Bool}, same: @+w: Nt.Wd -> Known(v, z, p, Ps.At.second{Ps.At.at(u), w}, 1n+s), kn: Again(v, z, p, Ps.At.at(u), s)) -> {Sc.Run(v, z, u, 1n+s, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  match b:
    case True{}:
      scan.word(v, z, u, p, s, ws, top, fv, low, ord, high, two, K.lt.le(Ps.At.at(u), top, q), te, deep, L.snd(S.Word.fine(Nt.Mem.get(ws, Ps.At.at(u)), ws, top, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), f), g, same, kn, L.fst(S.Word.fine(Nt.Mem.get(ws, Ps.At.at(u)), ws, top, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), S.Fine(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), f))
    case False{}:
      scan.stop(v, z, u, 1n+p, 1n+s, ws, top, fv, xt, te, q, (%Equal.sym(Bool, Nat.is_lt(Ps.At.at(u), top), False{}, q) : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z)), In.Zone.lo(z), In.Zone.hi(z)), S.Pass{ws, top, Ps.At.at(u), False{}}) == S.Pass{ws, top, Ps.At.at(u), False{}} : S.Pass}; {==}))

def no.fuel(-G: Type, p: Nat, +h: Nat, e: Sp.Le(Nat.add(1n+p, 2n+h), 0n)) -> G:
  K.ff(G, e)

def add.le(a: Nat, b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n +b0:
      L.le.up(b0, c)
    case 1n+p 0n:
      K.ff(Sp.Le(Nat.add(1n+p, c), c), h)
    case 1n+p 1n+r:
      add.le(p, r, c, h)

# c: more than the steps that are left
def scan.run(c: Nat, n: Nat, q: Nat, +v: Lk.Env, +z: In.Zone, +u: Ps.At, +ws: S.Ws(), +top: Nat, +nc: Sp.Le(n, c), +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, Ps.At.at(u)), +xt: Sp.Le(Ps.At.at(u), top), +te: Sp.Le(top, Lk.Env.end(v)), +fuel: Sp.Le(Nat.add(n, 2n+In.Zone.hi(z)), q), +f: S.Fine(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, Ps.At.at(u), False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}) ->
  {Sc.Run(v, z, u, q, ws, top) == Ends(v, z, n, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}:
  match c n q:
    case _ 0n +q0:
      scan.stop(v, z, u, 0n, q0, ws, top, fv, xt, te, g, {==})
    case 0n 1n+(+p) +q0:
      K.ff({Sc.Run(v, z, u, q0, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}, nc)
    case 1n+_ 1n+(+p) 0n:
      no.fuel({Sc.Run(v, z, u, 0n, ws, top) == Ends(v, z, 1n+p, S.Pass{ws, top, Ps.At.at(u), False{}}) : Nt.Res}, p, In.Zone.hi(z), fuel)
    case 1n+(+c1) 1n+(+p) 1n+(+s):
      scan.if(Nat.is_lt(Ps.At.at(u), top), v, z, u, p, s, ws, top, fv, low, ord, high, two, xt, te, fuel, {==}, f, g,
        +w => +n2 => +ws2 => +top2 => +np => +xt2 => +te2 => +f2 => +g2 => scan.run(c1, n2, 1n+s, v, z, Ps.At.second{Ps.At.at(u), w}, ws2, top2, K.le.trans(n2, p, c1, np, nc), fv, low, ord, high, K.le.succ(2n, Ps.At.at(u), two), xt2, te2,
          K.le.trans(Nat.add(n2, 2n+In.Zone.hi(z)), s, 1n+s, K.le.trans(Nat.add(n2, 2n+In.Zone.hi(z)), Nat.add(p, 2n+In.Zone.hi(z)), s, add.le(n2, p, 2n+In.Zone.hi(z), np), fuel), K.le.succ(s, s, K.le.refl(s))), f2, g2),
        +n2 => +ws2 => +top2 => +np => +xt2 => +te2 => +f2 => +g2 => scan.run(c1, n2, s, v, z, Ps.At.first{1n+Ps.At.at(u)}, ws2, top2, K.le.trans(n2, p, c1, np, nc), fv, low, ord, high, K.le.succ(2n, Ps.At.at(u), two), xt2, te2,
          K.le.trans(Nat.add(n2, 2n+In.Zone.hi(z)), Nat.add(p, 2n+In.Zone.hi(z)), s, add.le(n2, p, 2n+In.Zone.hi(z), np), fuel), f2, g2))

def scan.call(k: Nat, +v: Lk.Env, +z: In.Zone, +n: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +fv: Lk.Env.fine(v), +low: Sp.Le(2n, In.Zone.lo(z)), +ord: Sp.Le(In.Zone.lo(z), In.Zone.hi(z)), +high: Sp.Le(In.Zone.hi(z), Lk.Env.end(v)), +two: Sp.Le(2n, x), +xt: Sp.Le(x, top), +te: Sp.Le(top, Lk.Env.end(v)), +fuel: Sp.Le(Nat.add(n, 3n+In.Zone.hi(z)), k), +f: S.Fine(n, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z), Lk.Env.end(v)), +g: {S.Pass.more(S.Pass.steps(n, S.Pass{ws, top, x, False{}}, In.Zone.lo(z), In.Zone.hi(z))) == False{} : Bool}) ->
  {Sc.Scan(v, z, k, x, ws, top) == Ends(v, z, n, S.Pass{ws, top, x, False{}}) : Nt.Res}:
  match k:
    case 0n:
      none.s({Sc.Scan(v, z, 0n, x, ws, top) == Ends(v, z, n, S.Pass{ws, top, x, False{}}) : Nt.Res}, n, 1n+In.Zone.hi(z), fuel)
    case 1n+(+s):
      Equal.trans(Nt.Res, Sc.Scan(v, z, 1n+s, x, ws, top), Sc.Run(v, z, Ps.At.first{x}, s, ws, top), Ends(v, z, n, S.Pass{ws, top, x, False{}}), Sc.call.run(v, z, s, x, ws, top),
        scan.run(n, n, s, v, z, Ps.At.first{x}, ws, top, K.le.refl(n), fv, low, ord, high, two, xt, te, (%K.add.succ(n, 2n+In.Zone.hi(z)) : Sp.Le(_, 1n+s); fuel), f, g))

def scan.code() -> S.Scan.code():
  +v => +z => +n => +k => +ws => +top => +x => fv => two => low => ord => high => xt => te => fuel => fine => ends =>
    scan.call(k, v, z, n, ws, top, x, fv, low, ord, high, two, xt, te, fuel, fine, ends)
