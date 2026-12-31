# Link: locals, registers and loads
# =================================
#
# Gets(p, xs, st, h, l, ps, w): the code xs pushes the word w.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/shared/syntax.bend as Sx
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./rel.bend as Re
import ./compare.bend as Cm
import ./place.bend as Pc
import ./steps.bend as Ps
import ./state.bend as Sa
import ./sim_op.bend as Op
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nms

def Gets(+p: Pc.Pl, -xs: Pc.Is(), -st: Pc.Els(), -h: U32, -l: U32, -ps: Pc.Is(), -su: Pc.Els(), +w: Nt.Wd) -> Data:
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Re.Is(Pc.Pl.n(p), w, hi, lo), Pc.Runs(p, xs, st, h, l, ps, Con{Fg.El.w{hi, lo}, su}))>>

# Locals and registers
# --------------------

def loc.of(+p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), i) == False{} : Bool},
  q: Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(Pc.Pl.ls(p), i, Ps.Value(hi, lo)), Re.Is(Pc.Pl.n(p), w, hi, lo))>>) -> Gets(p, Con{Em.Instr.get{U32.from_nat(i)}, ps}, st, h, l, ps, st, w):
  (+hi, a) = q
  (+lo, b) = a
  (e, r) = b
  (hi, (lo, (r, Ps.get(p, i, ps, st, h, l, hi, lo, fi, ne, e))))

def wds.len(ws: Sa.Wds(), i: Nat, -w: Nt.Wd, e: {Nt.Wds.get(ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nat.is_lt(i, Sa.Len(ws)) == True{} : Bool}:
  match ws i:
    case Nil{} +i0:
      K.none.some(Nt.Wd, {Nat.is_lt(i0, Sa.Len(Nil{})) == True{} : Bool}, w, e)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      wds.len(rest, p, w, e)

def ne.flip(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, b), False{}, Q.neq.sym(b, a), K.lt.ne(a, b, h))

# the local i of the code is not the local t
def loc(+p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +s: Sa.Sees(p, hp, ws, m, gs, pages), +e: {Nt.Wds.get(ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Gets(p, Con{Em.Instr.get{U32.from_nat(i)}, ps}, st, h, l, ps, st, w):
  +t = U32.to_nat(Pc.Pl.t(p))
  +a = K.lt.le.lt(i, Sa.Len(ws), t, wds.len(ws, i, w, e), Sa.sees.tmp(p, hp, ws, m, gs, pages, s))
  loc.of(p, i, ps, st, h, l, w, N.fits.le(Nms.n32(), i, t, K.lt.weak(i, t, a), Dou.fits.u32(Pc.Pl.t(p))), ne.flip(i, t, a), Sa.locs.get(ws, Pc.Pl.ls(p), i, Pc.Pl.n(p), w, Sa.sees.locs(p, hp, ws, m, gs, pages, s), e))

def reg.val(-n: Nu.Nums, +w: Nt.Wd, +gl: Pc.Values(), +i: Nat, q: Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(gl, i, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32,
  +fi: {N.fits(Nms.n32(), i) == True{} : Bool}, eg: {Ps.Pl.gl(p) == gl : Pc.Values()}, en: {Pc.Pl.n(p) == n : Nu.Nums}) -> Gets(p, Con{Em.Instr.reg{U32.from_nat(i)}, ps}, st, h, l, ps, st, w):
  (+hi, a) = q
  (+lo, b) = a
  (e, r) = b
  (hi, (lo, ((%Equal.sym(Nu.Nums, Pc.Pl.n(p), n, en) : Re.Is(_, w, hi, lo); r : Re.Is(Pc.Pl.n(p), w, hi, lo)),
    Ps.reg(p, i, ps, st, h, l, hi, lo, fi, (%Equal.sym(Pc.Values(), Ps.Pl.gl(p), gl, eg) : Sa.At(_, i, Ps.Value(hi, lo)); e : Sa.At(Ps.Pl.gl(p), i, Ps.Value(hi, lo)))))))

# the local hr, by its number
def get.reg(+p: Pc.Pl, +hr: U32, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hi: U32, +lo: U32, +ne: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(hr)) == False{} : Bool}, +e: Sa.At(Pc.Pl.ls(p), U32.to_nat(hr), Ps.Value(hi, lo))) ->
  Pc.Runs(p, Em.Put.get(hr, ps), st, h, l, ps, Con{Fg.El.w{hi, lo}, st}):
  %U321.back(hr) : Pc.Runs(p, Em.Put.get(_, ps), st, h, l, ps, Con{Fg.El.w{hi, lo}, st})
  Ps.get(p, U32.to_nat(hr), ps, st, h, l, hi, lo, Dou.fits.u32(hr), ne, e)

# 8 times a number that is not 0 is not 0
def more.zero(+q: Nat, h: {N.fits(Nms.n32(), Q.times2(3n, 1n+q)) == True{} : Bool}) -> {U32.is_zero(U32.from_nat(Q.times2(3n, 1n+q))) == False{} : Bool}:
  U321.succ.zero(K.pred(Q.times2(3n, 1n+q)), h)

# the address a in the local, and i more words
def hp.more(+p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +i: Nat, +a: Nat, +fi: {N.fits(Nms.n32(), Q.times2(3n, i)) == True{} : Bool}, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +f: {N.fits(Nms.n32(), Nat.add(i, a)) == True{} : Bool}) ->
  Pc.Runs(p, Em.I64(0, U32.from_nat(Q.times2(3n, i)), Em.Put.add(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, Con{Fg.El.w{Op.Ah(Nat.add(i, a)), Op.Al(Nat.add(i, a))}, st}):
  +x = U32.from_nat(Q.times2(3n, i))
  +hi = H.plus(Op.Ah(a), 0, H.carry(Op.Al(a), x))
  +lo = U32.add(Op.Al(a), x)
  Op.word(p, Em.I64(0, x, Em.Put.add(ps)), Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, ps, st, hi, lo, Op.Ah(Nat.add(i, a)), Op.Al(Nat.add(i, a)),
    Op.to.adr(Nat.add(i, a), H.W64(hi, lo), f, Op.plus.of(a, i, 0, x, fa, Op.num(Q.times2(3n, i), fi))),
    Pc.frag(p, Em.I64(0, x, Em.Put.add(ps)), ps, [Fg.Fr.as{C.As.i64{0, x}}, Fg.Fr.as{C.As.op{C.Op.bin{Sx.Wasm.Binop.add{}}}}], Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, h, l, Con{Fg.El.w{hi, lo}, st}, h, l, r, {==}, {==}))

def adr.ok(-n: Nu.Nums, +a: Nat, h: {N.fits(Nms.n32(), a) == True{} : Bool}) -> Re.Is(n, Nt.Wd.adr{a}, Op.Ah(a), Op.Al(a)):
  (((%Equal.sym(Bool, Nt.Nat.fits(a), True{}, Lm.fits.back(a, h)) : {Nt.Op.fit(_, Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}), Unit{}), ({==}, {==}))

def hp.sum(+p: Pc.Pl, +q: Nat, +hr: U32, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +g: Nt.Wd, +a: Nat, +fi: {N.fits(Nms.n32(), Q.times2(3n, 1n+q)) == True{} : Bool}, eg: K.P2({g == Nt.Wd.adr{Nat.add(1n+q, a)} : Nt.Wd}, K.P2({N.fits(Nms.n32(), Nat.add(1n+q, a)) == True{} : Bool}, {Nat.is_lt(0n, a) == True{} : Bool})),
  k: Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(Pc.Pl.ls(p), U32.to_nat(hr), Ps.Value(hi, lo)), Re.Is(Pc.Pl.n(p), Nt.Wd.adr{a}, hi, lo))>>, +ap: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(hr)) == False{} : Bool}) ->
  Gets(p, Em.Put.get(hr, Em.Put.more.if(False{}, U32.from_nat(Q.times2(3n, 1n+q)), ps)), st, h, l, ps, st, g):
  (e1, f0) = eg
  (+f, _) = f0
  (+hi, k1) = k
  (+lo, k2) = k1
  (e, k3) = k2
  (+o, k4) = k3
  (eh, el) = k4
  +n = Pc.Pl.n(p)
  +m = Nat.add(1n+q, a)
  +xs = Em.I64(0, U32.from_nat(Q.times2(3n, 1n+q)), Em.Put.add(ps))
  %Equal.sym(Nt.Wd, g, Nt.Wd.adr{m}, e1) : Gets(p, Em.Put.get(hr, xs), st, h, l, ps, st, _)
  (Op.Ah(m), (Op.Al(m), (adr.ok(n, m, f),
    Pc.then(p, Em.Put.get(hr, xs), st, h, l, xs, Con{Fg.El.w{Op.Ah(a), Op.Al(a)}, st}, ps, Con{Fg.El.w{Op.Ah(m), Op.Al(m)}, st},
      get.reg(p, hr, xs, st, h, l, Op.Ah(a), Op.Al(a), ap, (%eh : Sa.At(Pc.Pl.ls(p), U32.to_nat(hr), Ps.Value(_, Op.Al(a))); %el : Sa.At(Pc.Pl.ls(p), U32.to_nat(hr), Ps.Value(hi, _)); e : Sa.At(Pc.Pl.ls(p), U32.to_nat(hr), Ps.Value(Op.Ah(a), Op.Al(a))))),
      h2 => l2 => hp.more(p, ps, st, h2, l2, r, 1n+q, a, fi, Cm.adr.fits(a, n, o), f)))))

# the code for the register hp, when it is in the local hr
def hold.of(j: Nat, +p: Pc.Pl, +hr: U32, +k: U32, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +g: Nt.Wd, +ek: {k == U32.from_nat(Q.times2(3n, j)) : U32}, +fi: {N.fits(Nms.n32(), Q.times2(3n, j)) == True{} : Bool},
  hd: Sa.Hold.of(j, g, U32.to_nat(hr), Pc.Pl.ls(p), Pc.Pl.n(p)), +ap: {Nat.is_eq(U32.to_nat(Pc.Pl.t(p)), U32.to_nat(hr)) == False{} : Bool}) -> Gets(p, Em.Hp.get(Em.Hp.local{hr, k}, ps), st, h, l, ps, st, g):
  match j:
    case 0n:
      (+hi, k1) = hd
      (+lo, k2) = k1
      (e, k3) = k2
      %Equal.sym(U32, k, 0, ek) : Gets(p, Em.Put.get(hr, Em.Put.more.if(U32.is_zero(_), _, ps)), st, h, l, ps, st, g)
      (hi, (lo, (k3, get.reg(p, hr, ps, st, h, l, hi, lo, ap, e))))
    case 1n++q:
      (+a, k1) = hd
      (eg, k2) = k1
      %Equal.sym(U32, k, U32.from_nat(Q.times2(3n, 1n+q)), ek) : Gets(p, Em.Put.get(hr, Em.Put.more.if(U32.is_zero(_), _, ps)), st, h, l, ps, st, g)
      %Equal.sym(Bool, U32.is_zero(U32.from_nat(Q.times2(3n, 1n+q))), False{}, more.zero(q, fi)) : Gets(p, Em.Put.get(hr, Em.Put.more.if(_, U32.from_nat(Q.times2(3n, 1n+q)), ps)), st, h, l, ps, st, g)
      hp.sum(p, q, hr, ps, st, h, l, r, g, a, fi, eg, k2, ap)

def val.first(+n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, +us: Pc.Values(), h: Sa.Val(n, w, v)) -> Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(Con{v, us}, 0n, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>:
  Sa.val.at(v, us, n, w, h)

def hold(hp: Em.Hp, +p: Pc.Pl, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +g: Nt.Wd, +v: Sx.Wasm.Value, +us: Pc.Values(), +eg: {Ps.Pl.gl(p) == Con{v, us} : Pc.Values()}, hd: Sa.Hold(hp, g, v, Pc.Pl.ls(p), Pc.Pl.n(p)), ap: Sa.Hp.apart(hp, Pc.Pl.t(p))) ->
  Gets(p, Em.Hp.get(hp, ps), st, h, l, ps, st, g):
  match hp:
    case Em.Hp.global{}:
      reg.val(Pc.Pl.n(p), g, Con{v, us}, 0n, val.first(Pc.Pl.n(p), g, v, us, hd), p, ps, st, h, l, {==}, eg, {==})
    case Em.Hp.local{+hr, +k}:
      (_, d0) = hd
      (+j, d1) = d0
      (ek, d2) = d1
      (fi, d3) = d2
      hold.of(j, p, hr, k, ps, st, h, l, r, g, ek, fi, d3, ap)

def reg.next(+n: Nu.Nums, +w: Nt.Wd, +v: Sx.Wasm.Value, +us: Pc.Values(), +i: Nat, q: Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(us, i, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>) ->
  Sigma<&2, &2, U32, hi => Sigma<&2, &2, U32, lo => K.P2(Sa.At(Con{v, us}, 1n+i, Ps.Value(hi, lo)), Re.Is(n, w, hi, lo))>>:
  q

def reg.of(gs: Sa.Wds(), gl: Pc.Values(), i: Nat, +p: Pc.Pl, +hp: Em.Hp, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +eg: {Ps.Pl.gl(p) == gl : Pc.Values()}, k: Sa.Regs(hp, gs, gl, Pc.Pl.ls(p), Pc.Pl.n(p)), ap: Sa.Hp.apart(hp, Pc.Pl.t(p)),
  +e: {Nt.Wds.get(gs, i) == Some{w} : Maybe<&2, Nt.Wd>}, +v: {Nat.is_lt(i, 8n) == True{} : Bool}) -> Gets(p, Em.Reg.put(i, hp, ps), st, h, l, ps, st, w):
  match gs gl i:
    case Con{+g, _} Con{+x, +us} 0n:
      (hd, _) = k
      %K.some.inj(Nt.Wd, g, w, e) : Gets(p, Em.Hp.get(hp, ps), st, h, l, ps, st, _)
      hold(hp, p, ps, st, h, l, r, g, x, us, eg, hd, ap)
    case Con{_, +rest} Con{+x, +us} 1n++j:
      (_, hr) = k
      reg.val(Pc.Pl.n(p), w, Con{x, us}, 1n+j, reg.next(Pc.Pl.n(p), w, x, us, j, Sa.locs.get(rest, us, j, Pc.Pl.n(p), w, hr, e)), p, ps, st, h, l, N.fits.le(Nms.n32(), 1n+j, 8n, K.lt.weak(1n+j, 8n, v), {==}), eg, {==})
    case Nil{} _ +i0:
      K.ff(Gets(p, Em.Reg.put(i0, hp, ps), st, h, l, ps, st, w), k)
    case Con{_, _} Nil{} +i0:
      K.ff(Gets(p, Em.Reg.put(i0, hp, ps), st, h, l, ps, st, w), k)

def reg(+p: Pc.Pl, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +s: Sa.Sees(p, hp, ws, m, gs, pages), +e: {Nt.Wds.get(gs, i) == Some{w} : Maybe<&2, Nt.Wd>}, +v: {Nat.is_lt(i, 8n) == True{} : Bool}) ->
  Gets(p, Em.Reg.put(i, hp, ps), st, h, l, ps, st, w):
  reg.of(gs, Ps.Pl.gl(p), i, p, hp, ps, st, h, l, r, w, {==}, Sa.sees.regs(p, hp, ws, m, gs, pages, s), Sa.sees.apart(p, hp, ws, m, gs, pages, s), e, v)

# Loads
# -----

def has.eq(+j: Nat, +pages: Nat) -> {Nt.Mem.has(j, pages) == Nat.is_lt(j, A.Pages.words(pages)) : Bool}:
  {==}

def load.if(b: Bool, -m: Sa.Wds(), -j: Nat, -w: Nt.Wd, e: {Nt.Mem.load.if(b, m, j) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.P2({b == True{} : Bool}, {Some{Nt.Mem.get(m, j)} == Some{w} : Maybe<&2, Nt.Wd>}):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Some{Nt.Mem.get(m, j)} == Some{w} : Maybe<&2, Nt.Wd>}), w, e)

def load.has(+j: Nat, +pages: Nat, -m: Sa.Wds(), -w: Nt.Wd, e: {Nt.Mem.load.if(Nt.Mem.has(j, pages), m, j) == Some{w} : Maybe<&2, Nt.Wd>}) -> A.Has(pages, j):
  %has.eq(j, pages) : {_ == True{} : Bool}
  K.p2.fst({Nt.Mem.has(j, pages) == True{} : Bool}, {Some{Nt.Mem.get(m, j)} == Some{w} : Maybe<&2, Nt.Wd>}, load.if(Nt.Mem.has(j, pages), m, j, w, e))

def load.word(+j: Nat, +pages: Nat, +m: Sa.Wds(), -w: Nt.Wd, e: {Nt.Mem.load.if(Nt.Mem.has(j, pages), m, j) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.get(m, j) == w : Nt.Wd}:
  K.some.inj(Nt.Wd, Nt.Mem.get(m, j), w, K.p2.snd({Nt.Mem.has(j, pages) == True{} : Bool}, {Some{Nt.Mem.get(m, j)} == Some{w} : Maybe<&2, Nt.Wd>}, load.if(Nt.Mem.has(j, pages), m, j, w, e)))

# the word i after the address a
def load.adr(+p: Pc.Pl, +a: Nat, +i: Nat, +ps: Pc.Is(), +st: Pc.Els(), +h: U32, +l: U32, +hx: U32, +lx: U32, +r: Pc.Ready(p), +w: Nt.Wd, +hp: Em.Hp, +ws: Sa.Wds(), +m: Sa.Wds(), +gs: Sa.Wds(), +pages: Nat, +few: A.Few(pages), +s: Sa.Sees(p, hp, ws, m, gs, pages),
  +el: {lx == Em.Eight(a) : U32}, +e: {Nt.Mem.load.if(Nt.Mem.has(Nat.add(i, a), pages), m, Nat.add(i, a)) == Some{w} : Maybe<&2, Nt.Wd>}) -> Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, lx}, st}, h, l, ps, st, w):
  +j = Nat.add(a, i)
  +v = Ps.Pl.word(p, j)
  +ep = Sa.sees.pages(p, hp, ws, m, gs, pages, s)
  +ha = {(%K.add.comm(i, a) : A.Has(pages, _); load.has(Nat.add(i, a), pages, m, w, e) : A.Has(pages, j)) : A.Has(pages, j)}
  %Equal.sym(U32, lx, Em.Eight(a), el) : Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, _}, st}, h, l, ps, st, w)
  %load.word(Nat.add(i, a), pages, m, w, e) : Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, Em.Eight(a)}, st}, h, l, ps, st, _)
  %K.add.comm(a, i) : Gets(p, Em.Put.load(i, ps), Con{Fg.El.w{hx, Em.Eight(a)}, st}, h, l, ps, st, Nt.Mem.get(m, _))
  (H.hi(v), (H.lo(v), (Sa.sees.word(p, hp, ws, m, gs, pages, j, s),
    Ps.load(p, a, i, v, ps, st, h, l, hx, r, (%Equal.sym(Nat, Ps.Pl.pages(p), pages, ep) : A.Few(_); few : A.Few(Ps.Pl.pages(p))), (%Equal.sym(Nat, Ps.Pl.pages(p), pages, ep) : A.Has(_, j); ha : A.Has(Ps.Pl.pages(p), j)), {==}))))
