# Prims: quotients and remainders
# ===============================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./nat.bend as Nt
import ./word.bend as Wd
import ./u32.bend as U

# Pairs
# -----

# the results of these functions
def out(n: Nat, r: Bool & Word(n)) -> Bk.Term:
  (b, w) = r
  Sp.T.both(Sp.T.bool(b), Sp.T.word(n, w))

def qr(m: Nat, r: Word(m) & U32) -> Bk.Term:
  (q, u) = r
  Sp.T.both(Sp.T.word(m, q), Sp.T.u32(u))

def nn(r: Nat & Nat) -> Bk.Term:
  (q, u) = r
  Sp.T.both(Sp.T.nat(q), Sp.T.nat(u))

def pair(a: E.X, b: E.X) -> E.X:
  E.X.c2{Pm.Name.tuple(), a, b}

def arg(x: E.X, rest: E.X) -> E.X:
  E.X.arg{Bk.Quan.Q1{}, x, rest}

def arg2(x: E.X, rest: E.X) -> E.X:
  E.X.arg{Bk.Quan.Q2{}, x, rest}

def dead(t: Bk.Term) -> W.A:
  W.A.d{t}

def live(t: Bk.Term) -> W.A:
  W.A.l{t}

# Terms without variables
# -----------------------

def shift.plain(t: Bk.Term, +d: Nat, +c0: Nat, +h: C.Pl(t)) -> {El.Term.shift(t, d, c0) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Bk.Term, El.Term.shift(a, d, c0), a, shift.plain(a, d, c0, K.and.l(C.plain(a), C.plain(b), h))) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, El.Term.shift(b, d, c0)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.shift(b, d, c0), b, shift.plain(b, d, c0, K.and.r(C.plain(a), C.plain(b), h))) : {Bk.Term.Tup{Bk.Quan.Q1{}, a, _} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({El.Term.shift(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, d, c0) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({El.Term.shift(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, d, c0) == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}, h)
    case Bk.Term.Var{+a}:
      K.ff({El.Term.shift(Bk.Term.Var{a}, d, c0) == Bk.Term.Var{a} : Bk.Term}, h)
    case Bk.Term.Ref{+a}:
      K.ff({El.Term.shift(Bk.Term.Ref{a}, d, c0) == Bk.Term.Ref{a} : Bk.Term}, h)
    case Bk.Term.Ann{+a, +b}:
      K.ff({El.Term.shift(Bk.Term.Ann{a, b}, d, c0) == Bk.Term.Ann{a, b} : Bk.Term}, h)
    case Bk.Term.Let{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.Let{a, b, c}, d, c0) == Bk.Term.Let{a, b, c} : Bk.Term}, h)
    case Bk.Term.Typ{+a}:
      K.ff({El.Term.shift(Bk.Term.Typ{a}, d, c0) == Bk.Term.Typ{a} : Bk.Term}, h)
    case Bk.Term.Min{+a, +b}:
      K.ff({El.Term.shift(Bk.Term.Min{a, b}, d, c0) == Bk.Term.Min{a, b} : Bk.Term}, h)
    case Bk.Term.All{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.All{a, b, c}, d, c0) == Bk.Term.All{a, b, c} : Bk.Term}, h)
    case Bk.Term.Lam{+a, +b}:
      K.ff({El.Term.shift(Bk.Term.Lam{a, b}, d, c0) == Bk.Term.Lam{a, b} : Bk.Term}, h)
    case Bk.Term.App{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.App{a, b, c}, d, c0) == Bk.Term.App{a, b, c} : Bk.Term}, h)
    case Bk.Term.Sig{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.Sig{a, b, c}, d, c0) == Bk.Term.Sig{a, b, c} : Bk.Term}, h)
    case Bk.Term.Prj{+a}:
      K.ff({El.Term.shift(Bk.Term.Prj{a}, d, c0) == Bk.Term.Prj{a} : Bk.Term}, h)
    case Bk.Term.Enu{+a}:
      K.ff({El.Term.shift(Bk.Term.Enu{a}, d, c0) == Bk.Term.Enu{a} : Bk.Term}, h)
    case Bk.Term.Mat{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.Mat{a, b, c}, d, c0) == Bk.Term.Mat{a, b, c} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({El.Term.shift(Bk.Term.Efq{}, d, c0) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.Eql{a, b, c}, d, c0) == Bk.Term.Eql{a, b, c} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ff({El.Term.shift(Bk.Term.Rfl{}, d, c0) == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Rwt{+a, +b, +c}:
      K.ff({El.Term.shift(Bk.Term.Rwt{a, b, c}, d, c0) == Bk.Term.Rwt{a, b, c} : Bk.Term}, h)

def subst.plain(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: C.Pl(t)) -> {El.Term.subst(t, e, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, subst.plain(a, e, d, K.and.l(C.plain(a), C.plain(b), h))) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(b, e, d), b, subst.plain(b, e, d, K.and.r(C.plain(a), C.plain(b), h))) : {Bk.Term.Tup{Bk.Quan.Q1{}, a, _} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({El.Term.subst(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, e, d) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({El.Term.subst(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, e, d) == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}, h)
    case Bk.Term.Var{+a}:
      K.ff({El.Term.subst(Bk.Term.Var{a}, e, d) == Bk.Term.Var{a} : Bk.Term}, h)
    case Bk.Term.Ref{+a}:
      K.ff({El.Term.subst(Bk.Term.Ref{a}, e, d) == Bk.Term.Ref{a} : Bk.Term}, h)
    case Bk.Term.Ann{+a, +b}:
      K.ff({El.Term.subst(Bk.Term.Ann{a, b}, e, d) == Bk.Term.Ann{a, b} : Bk.Term}, h)
    case Bk.Term.Let{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.Let{a, b, c}, e, d) == Bk.Term.Let{a, b, c} : Bk.Term}, h)
    case Bk.Term.Typ{+a}:
      K.ff({El.Term.subst(Bk.Term.Typ{a}, e, d) == Bk.Term.Typ{a} : Bk.Term}, h)
    case Bk.Term.Min{+a, +b}:
      K.ff({El.Term.subst(Bk.Term.Min{a, b}, e, d) == Bk.Term.Min{a, b} : Bk.Term}, h)
    case Bk.Term.All{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.All{a, b, c}, e, d) == Bk.Term.All{a, b, c} : Bk.Term}, h)
    case Bk.Term.Lam{+a, +b}:
      K.ff({El.Term.subst(Bk.Term.Lam{a, b}, e, d) == Bk.Term.Lam{a, b} : Bk.Term}, h)
    case Bk.Term.App{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.App{a, b, c}, e, d) == Bk.Term.App{a, b, c} : Bk.Term}, h)
    case Bk.Term.Sig{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.Sig{a, b, c}, e, d) == Bk.Term.Sig{a, b, c} : Bk.Term}, h)
    case Bk.Term.Prj{+a}:
      K.ff({El.Term.subst(Bk.Term.Prj{a}, e, d) == Bk.Term.Prj{a} : Bk.Term}, h)
    case Bk.Term.Enu{+a}:
      K.ff({El.Term.subst(Bk.Term.Enu{a}, e, d) == Bk.Term.Enu{a} : Bk.Term}, h)
    case Bk.Term.Mat{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.Mat{a, b, c}, e, d) == Bk.Term.Mat{a, b, c} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ff({El.Term.subst(Bk.Term.Efq{}, e, d) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.Eql{a, b, c}, e, d) == Bk.Term.Eql{a, b, c} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ff({El.Term.subst(Bk.Term.Rfl{}, e, d) == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Rwt{+a, +b, +c}:
      K.ff({El.Term.subst(Bk.Term.Rwt{a, b, c}, e, d) == Bk.Term.Rwt{a, b, c} : Bk.Term}, h)

# a plain term in the body of a let
def up(t: Bk.Term) -> Bk.Term:
  El.Term.shift(t, 1n, 0n)

def back(+t: Bk.Term, +v: Bk.Term, +h: C.Pl(t)) -> {t == El.Term.subst(up(t), [v], 0n) : Bk.Term}:
  %Equal.sym(Bk.Term, up(t), t, shift.plain(t, 1n, 0n, h)) : {t == El.Term.subst(_, [v], 0n) : Bk.Term}
  Equal.sym(Bk.Term, El.Term.subst(t, [v], 0n), t, subst.plain(t, [v], 0n, h))

# Word.shl.out
# ------------

def shl_out_con(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.word_shl_out_con{}>, +p: Nat, +c: Bool, r: Bool & Word(p)) ->
  E.Cl<ds, n, [dead(Sp.T.nat(p)), live(Sp.T.bool(c)), live(out(p, r))], out(1n+p, Word.shl.out.con(p, c, r))>:
  match i:
    case G.I0.mk{+hb}:
      (+hi, +t) = r
      E.cl(ds, n, [dead(Sp.T.nat(p)), live(Sp.T.bool(c)), live(out(p, (hi, t)))], out(1n+p, (hi, WCon{c, t})), G.tm(Pm.Prim.word_shl_out_con{}, [n]), pair(Wd.bit(hi), Wd.wcon(Wd.bit(c), Wd.w(p, t))), hb, {==},
        (P.bool(hi), (P.bool(c), P.word(p, t))), {==})

def shl_out(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.word_shl_out{}, Pm.Prim.word_shl_out_con{}>, m: Nat, +c: Bool, w: Word(m)) ->
  E.Cl<ds, n, [live(Sp.T.nat(m)), live(Sp.T.bool(c)), live(Sp.T.word(m, w))], out(m, Word.shl.out(m, c, w))>:
  match i m w:
    case G.I1.mk{+j, +hb, _} 0n WNil{}:
      E.cl(ds, n, [live(Sp.T.nat(0n)), live(Sp.T.bool(c)), live(Sp.T.word(0n, WNil{}))], out(0n, (c, WNil{})), G.tm(Pm.Prim.word_shl_out{}, [n, j]), pair(Wd.bit(c), Wd.w(0n, WNil{})), hb, {==}, (P.bool(c), {==}), {==})
    case G.I1.mk{+j, +hb, +g} 1n++p WCon{+b, +t}:
      +r = {out(p, Word.shl.out(p, b, t)) : Bk.Term}
      +x = {E.f3(n, Wd.n1(p), Wd.bit(b), Wd.w(p, t), r) : E.X}
      +s = {out(1n+p, Word.shl.out.con(p, c, Word.shl.out(p, b, t))) : Bk.Term}
      E.cl(ds, n, [live(Sp.T.nat(1n+p)), live(Sp.T.bool(c)), live(Sp.T.word(1n+p, WCon{b, t}))], s, G.tm(Pm.Prim.word_shl_out{}, [n, j]),
        E.X.f{j, E.X.dead{Sp.T.nat(p), arg(Wd.bit(c), arg(x, E.X.nil{}))}, s}, hb, {==},
        ((({==}, P.bool(c)), (({==}, E.ok3(ds, n, Wd.n1(p), Wd.bit(b), Wd.w(p, t), r, P.nat(p), P.bool(b), P.word(p, t), shl_out(ds, n, i, p, b, t))), Unit{})),
          shl_out_con(ds, j, G.i0(ds, j, Pm.Prim.word_shl_out_con{}, g, {==}), p, c, Word.shl.out(p, b, t))), {==})

# U32.divmod.go
# -------------

def go_fin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I1<ds, n, Pm.Prim.u32_divmod_go_fin{}, Pm.Prim.u32_sub{}>, +p: Nat, +q: Word(p), +s: U32, +b: U32, g: Bool) ->
  E.Cl<ds, n, [dead(Sp.T.nat(p)), live(Sp.T.word(p, q)), live(Sp.T.u32(s)), live(Sp.T.u32(b)), live(Sp.T.bool(g))], qr(1n+p, U32.divmod.go.fin(p, q, s, b, g))>:
  match i g:
    case G.I1.mk{+j, +hb, +h} True{}:
      E.cl(ds, n, [dead(Sp.T.nat(p)), live(Sp.T.word(p, q)), live(Sp.T.u32(s)), live(Sp.T.u32(b)), live(Sp.T.bool(True{}))], qr(1n+p, (WCon{True{}, q}, U32.sub(s, b))), G.tm(Pm.Prim.u32_divmod_go_fin{}, [n, j]),
        pair(Wd.wcon(Wd.bit(True{}), Wd.w(p, q)), E.f2(j, U.u(s), U.u(b), Sp.T.u32(U32.sub(s, b)))), hb, {==},
        (({==}, P.word(p, q)), E.ok2(ds, j, U.u(s), U.u(b), Sp.T.u32(U32.sub(s, b)), P.u32(s), P.u32(b), U.sub(ds, j, G.i1(ds, j, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, h, {==}), s, b))), {==})
    case G.I1.mk{+j, +hb, _} False{}:
      E.cl(ds, n, [dead(Sp.T.nat(p)), live(Sp.T.word(p, q)), live(Sp.T.u32(s)), live(Sp.T.u32(b)), live(Sp.T.bool(False{}))], qr(1n+p, (WCon{False{}, q}, s)), G.tm(Pm.Prim.u32_divmod_go_fin{}, [n, j]),
        pair(Wd.wcon(Wd.bit(False{}), Wd.w(p, q)), U.u(s)), hb, {==}, (({==}, P.word(p, q)), P.u32(s)), {==})

# the call of U32.divmod.go.fin in U32.divmod.go.shl, on terms
def tm.fin(j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, l: List<&2, Word(8n)>, p: Bk.Term, q: Bk.Term, s: Bk.Term, b: Bk.Term, t: Bk.Term, s2: Bk.Term, b2: Bk.Term) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.Ref{j}, p}, q}, s}, b},
    Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{k}, t}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{l}, s2}, b2}}}

def tm.let(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +l: List<&2, Word(8n)>, +p: Bk.Term, +q: Bk.Term, +b: Bk.Term, +t: Bk.Term, +v: Bk.Term, +hp: C.Pl(p), +hq: C.Pl(q), +hb: C.Pl(b), +ht: C.Pl(t)) ->
  {El.Term.inst(tm.fin(j, k, l, up(p), up(q), Bk.Term.Var{0n}, up(b), up(t), Bk.Term.Var{0n}, up(b)), v) == tm.fin(j, k, l, p, q, v, b, t, v, b) : Bk.Term}:
  %back(p, v, hp) : {tm.fin(j, k, l, _, El.Term.subst(up(q), [v], 0n), v, El.Term.subst(up(b), [v], 0n), El.Term.subst(up(t), [v], 0n), v, El.Term.subst(up(b), [v], 0n)) == tm.fin(j, k, l, p, q, v, b, t, v, b) : Bk.Term}
  %back(q, v, hq) : {tm.fin(j, k, l, p, _, v, El.Term.subst(up(b), [v], 0n), El.Term.subst(up(t), [v], 0n), v, El.Term.subst(up(b), [v], 0n)) == tm.fin(j, k, l, p, q, v, b, t, v, b) : Bk.Term}
  %back(b, v, hb) : {tm.fin(j, k, l, p, q, v, _, El.Term.subst(up(t), [v], 0n), v, _) == tm.fin(j, k, l, p, q, v, b, t, v, b) : Bk.Term}
  %back(t, v, ht) : {tm.fin(j, k, l, p, q, v, b, _, v, b) == tm.fin(j, k, l, p, q, v, b, t, v, b) : Bk.Term}
  {==}

def u32.type() -> Bk.Term:
  Bk.Term.Ref{Pm.Name.u32()}

def go_shl(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I3<ds, n, Pm.Prim.u32_divmod_go_shl{}, Pm.Prim.u32_divmod_go_fin{}, Pm.Prim.bool_or{}, Pm.Prim.u32_is_ge{}>, +p: Nat, +q: Word(p), +b: U32, r: Bool & Word(32n)) ->
  E.Cl<ds, n, [dead(Sp.T.nat(p)), live(Sp.T.word(p, q)), live(Sp.T.u32(b)), live(out(32n, r))], qr(1n+p, U32.divmod.go.shl(p, q, b, r))>:
  match i:
    case G.I3.mk{+j, +k, +l, +hb, +gf, +go, +gg}:
      (+t, +s) = r
      +s2 = {U32{s} : U32}
      +g = U32.is_ge(s2, b)
      +o = Bool.or(t, g)
      +z = {qr(1n+p, U32.divmod.go.fin(p, q, s2, b, o)) : Bk.Term}
      +xg = {E.f2(l, U.u(s2), U.u(b), Sp.T.bool(g)) : E.X}
      +xo = {E.f2(k, Wd.bit(t), xg, Sp.T.bool(o)) : E.X}
      +y = {E.X.f{j, E.X.dead{Sp.T.nat(p), arg(Wd.w(p, q), arg(U.u(s2), arg(U.u(b), arg(xo, E.X.nil{}))))}, z} : E.X}
      E.cl(ds, n, [dead(Sp.T.nat(p)), live(Sp.T.word(p, q)), live(Sp.T.u32(b)), live(out(32n, (t, s)))], z, G.tm(Pm.Prim.u32_divmod_go_shl{}, [n, j, k, l]),
        E.X.let{Bk.Quan.Q2{}, E.X.ann{E.X.c1{Pm.Name.u32(), Wd.w(32n, s)}, u32.type()},
          tm.fin(j, k, l, up(Sp.T.nat(p)), up(Sp.T.word(p, q)), Bk.Term.Var{0n}, up(Sp.T.u32(b)), up(Sp.T.bool(t)), Bk.Term.Var{0n}, up(Sp.T.u32(b))), y}, hb, {==},
        (({==}, P.word(32n, s)), (tm.let(j, k, l, Sp.T.nat(p), Sp.T.word(p, q), Sp.T.u32(b), Sp.T.bool(t), Sp.T.u32(s2), P.nat(p), P.word(p, q), P.u32(b), P.bool(t)),
          ((({==}, P.word(p, q)), (({==}, P.u32(s2)), (({==}, P.u32(b)), (({==}, E.ok2(ds, k, Wd.bit(t), xg, Sp.T.bool(o), P.bool(t),
              E.ok2(ds, l, U.u(s2), U.u(b), Sp.T.bool(g), P.u32(s2), P.u32(b), U.is_ge(ds, l, G.i2(ds, l, Pm.Prim.u32_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.u32_cmp{}, gg, {==}), s2, b)),
              B.or(ds, k, G.i0(ds, k, Pm.Prim.bool_or{}, go, {==}), t, g))), Unit{})))),
            go_fin(ds, j, G.i1(ds, j, Pm.Prim.u32_divmod_go_fin{}, Pm.Prim.u32_sub{}, gf, {==}), p, q, s2, b, o)))), {==})

def go_rec(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_divmod_go_rec{}, Pm.Prim.u32_divmod_go_shl{}, Pm.Prim.word_shl_out{}>, +p: Nat, +a: Bool, +b: U32, r: Word(p) & U32) ->
  E.Cl<ds, n, [dead(Sp.T.nat(p)), live(Sp.T.bool(a)), live(Sp.T.u32(b)), live(qr(p, r))], qr(1n+p, U32.divmod.go.rec(p, a, b, r))>:
  match i:
    case G.I2.mk{+j, +k, +hb, +gs, +go}:
      (+q, v) = r
      U32{+w} = v
      +o = {out(32n, Word.shl.out(32n, a, w)) : Bk.Term}
      +z = {qr(1n+p, U32.divmod.go.shl(p, q, b, Word.shl.out(32n, a, w))) : Bk.Term}
      +x = {E.f3(k, U.n32(), Wd.bit(a), Wd.w(32n, w), o) : E.X}
      E.cl(ds, n, [dead(Sp.T.nat(p)), live(Sp.T.bool(a)), live(Sp.T.u32(b)), live(qr(p, (q, U32{w})))], z, G.tm(Pm.Prim.u32_divmod_go_rec{}, [n, j, k]),
        E.X.f{j, E.X.dead{Sp.T.nat(p), arg(Wd.w(p, q), arg2(U.u(b), arg(x, E.X.nil{})))}, z}, hb, {==},
        ((({==}, P.word(p, q)), (({==}, P.u32(b)), (({==}, E.ok3(ds, k, U.n32(), Wd.bit(a), Wd.w(32n, w), o, P.nat(32n), P.bool(a), P.word(32n, w),
            shl_out(ds, k, G.i1(ds, k, Pm.Prim.word_shl_out{}, Pm.Prim.word_shl_out_con{}, go, {==}), 32n, a, w))), Unit{}))),
          go_shl(ds, j, G.i3(ds, j, Pm.Prim.u32_divmod_go_shl{}, Pm.Prim.u32_divmod_go_fin{}, Pm.Prim.bool_or{}, Pm.Prim.u32_is_ge{}, gs, {==}), p, q, b, Word.shl.out(32n, a, w))), {==})

def go(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I2<ds, n, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_divmod_go_rec{}>, m: Nat, a: Word(m), +b: U32) ->
  E.Cl<ds, n, [live(Sp.T.nat(m)), live(Sp.T.word(m, a)), live(Sp.T.u32(b))], qr(m, U32.divmod.go(m, a, b))>:
  match i m a:
    case G.I2.mk{+j, +k, +hb, +gl, _} 0n WNil{}:
      E.cl(ds, n, [live(Sp.T.nat(0n)), live(Sp.T.word(0n, WNil{})), live(Sp.T.u32(b))], qr(0n, (WNil{}, 0)), G.tm(Pm.Prim.u32_divmod_go{}, [n, j, k]), pair(Wd.w(0n, WNil{}), E.X.f{j, E.X.nil{}, Sp.T.u32(0)}), hb, {==},
        ({==}, (Unit{}, U.lit0(ds, j, G.i0(ds, j, Pm.Prim.u32_lit0{}, gl, {==})))), {==})
    case G.I2.mk{+j, +k, +hb, _, +gr} 1n++p WCon{+c, +h}:
      +r = {qr(p, U32.divmod.go(p, h, b)) : Bk.Term}
      +z = {qr(1n+p, U32.divmod.go.rec(p, c, b, U32.divmod.go(p, h, b))) : Bk.Term}
      +x = {E.X.f{n, arg(Wd.n1(p), arg(Wd.w(p, h), arg2(U.u(b), E.X.nil{}))), r} : E.X}
      E.cl(ds, n, [live(Sp.T.nat(1n+p)), live(Sp.T.word(1n+p, WCon{c, h})), live(Sp.T.u32(b))], z, G.tm(Pm.Prim.u32_divmod_go{}, [n, j, k]),
        E.X.f{k, E.X.dead{Sp.T.nat(p), arg(Wd.bit(c), arg2(U.u(b), arg(x, E.X.nil{})))}, z}, hb, {==},
        ((({==}, P.bool(c)), (({==}, P.u32(b)), (({==}, ((({==}, P.nat(p)), (({==}, P.word(p, h)), (({==}, P.u32(b)), Unit{}))), go(ds, n, i, p, h, b))), Unit{}))),
          go_rec(ds, k, G.i2(ds, k, Pm.Prim.u32_divmod_go_rec{}, Pm.Prim.u32_divmod_go_shl{}, Pm.Prim.word_shl_out{}, gr, {==}), p, c, b, U32.divmod.go(p, h, b))), {==})

# the call of it for 32 bits, whose divisor has the quantity Q2
def go32(k: List<&2, Word(8n)>, a: Word(32n), b: U32, r: Bk.Term) -> E.X:
  E.X.f{k, arg(U.n32(), arg(Wd.w(32n, a), arg2(U.u(b), E.X.nil{}))), r}

def go32.ok(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_divmod_go{}, k>, +a: Word(32n), +b: U32) -> E.X.ok(ds, go32(k, a, b, qr(32n, U32.divmod.go(32n, a, b))), True{}):
  ((({==}, P.nat(32n)), (({==}, P.word(32n, a)), (({==}, P.u32(b)), Unit{}))), go(ds, k, G.i2(ds, k, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_divmod_go_rec{}, g, {==}), 32n, a, b))

# U32.div
# -------

def div_fin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_div_fin{}>, r: Word(32n) & U32) -> E.Cl<ds, n, [live(qr(32n, r))], Sp.T.u32(U32.div.fin(r))>:
  match i:
    case G.I0.mk{+hb}:
      (+q, +u) = r
      E.cl(ds, n, [live(qr(32n, (q, u)))], Sp.T.u32(U32{q}), G.tm(Pm.Prim.u32_div_fin{}, [n]), E.X.c1{Pm.Name.u32(), Wd.w(32n, q)}, hb, {==}, P.word(32n, q), {==})

def div_if(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I3<ds, n, Pm.Prim.u32_div_if{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_div_fin{}, Pm.Prim.u32_divmod_go{}>, +a: Word(32n), +b: U32, z: Bool) ->
  E.Cl<ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(z))], Sp.T.u32(U32.div.if(a, b, z))>:
  match i z:
    case G.I3.mk{+j, +k, +l, +hb, +gl, _, _} True{}:
      E.cl(ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(True{}))], Sp.T.u32(0), G.tm(Pm.Prim.u32_div_if{}, [n, j, k, l]), E.X.f{j, E.X.nil{}, Sp.T.u32(0)}, hb, {==},
        (Unit{}, U.lit0(ds, j, G.i0(ds, j, Pm.Prim.u32_lit0{}, gl, {==}))), {==})
    case G.I3.mk{+j, +k, +l, +hb, _, +gf, +gg} False{}:
      +r = {qr(32n, U32.divmod.go(32n, a, b)) : Bk.Term}
      +s = {Sp.T.u32(U32.div.fin(U32.divmod.go(32n, a, b))) : Bk.Term}
      E.cl(ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(False{}))], s, G.tm(Pm.Prim.u32_div_if{}, [n, j, k, l]), E.f1(k, go32(l, a, b, r), s), hb, {==},
        E.ok1(ds, k, go32(l, a, b, r), s, go32.ok(ds, l, gg, a, b), div_fin(ds, k, G.i0(ds, k, Pm.Prim.u32_div_fin{}, gf, {==}), U32.divmod.go(32n, a, b))), {==})

def div(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_div{}, Pm.Prim.u32_div_if{}, Pm.Prim.u32_is_zero{}>, a: U32, b: U32) -> E.Cl<ds, n, U.u2(a, b), Sp.T.u32(U32.div(a, b))>:
  match i a b:
    case G.I2.mk{+j, +k, +hb, +gi, +gz} U32{+x} U32{+y}:
      +u = {E.X.c1{Pm.Name.u32(), Wd.w(32n, y)} : E.X}
      +z = U32.is_zero(U32{y})
      +r = {Sp.T.u32(U32.div.if(x, U32{y}, z)) : Bk.Term}
      E.cl(ds, n, U.u2(U32{x}, U32{y}), r, G.tm(Pm.Prim.u32_div{}, [n, j, k]), E.f3(j, Wd.w(32n, x), u, E.f1(k, u, Sp.T.bool(z)), r), hb, {==},
        E.ok3(ds, j, Wd.w(32n, x), u, E.f1(k, u, Sp.T.bool(z)), r, P.word(32n, x), P.word(32n, y), E.ok1(ds, k, u, Sp.T.bool(z), P.word(32n, y), U.is_zero(ds, k, G.i2(ds, k, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_lit0{}, gz, {==}), U32{y})),
          div_if(ds, j, G.i3(ds, j, Pm.Prim.u32_div_if{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_div_fin{}, Pm.Prim.u32_divmod_go{}, gi, {==}), x, U32{y}, z)), {==})

# U32.mod
# -------

def mod_fin(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I0<ds, n, Pm.Prim.u32_mod_fin{}>, r: Word(32n) & U32) -> E.Cl<ds, n, [live(qr(32n, r))], Sp.T.u32(U32.mod.fin(r))>:
  match i:
    case G.I0.mk{+hb}:
      (+q, +u) = r
      E.cl(ds, n, [live(qr(32n, (q, u)))], Sp.T.u32(u), G.tm(Pm.Prim.u32_mod_fin{}, [n]), U.u(u), hb, {==}, P.u32(u), {==})

def mod_if(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_mod_fin{}, Pm.Prim.u32_divmod_go{}>, +a: Word(32n), +b: U32, z: Bool) ->
  E.Cl<ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(z))], Sp.T.u32(U32.mod.if(a, b, z))>:
  match i z:
    case G.I2.mk{+j, +k, +hb, _, _} True{}:
      E.cl(ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(True{}))], Sp.T.u32(U32{a}), G.tm(Pm.Prim.u32_mod_if{}, [n, j, k]), E.X.c1{Pm.Name.u32(), Wd.w(32n, a)}, hb, {==}, P.word(32n, a), {==})
    case G.I2.mk{+j, +k, +hb, +gf, +gg} False{}:
      +r = {qr(32n, U32.divmod.go(32n, a, b)) : Bk.Term}
      +s = {Sp.T.u32(U32.mod.fin(U32.divmod.go(32n, a, b))) : Bk.Term}
      E.cl(ds, n, [live(Sp.T.word(32n, a)), live(Sp.T.u32(b)), live(Sp.T.bool(False{}))], s, G.tm(Pm.Prim.u32_mod_if{}, [n, j, k]), E.f1(j, go32(k, a, b, r), s), hb, {==},
        E.ok1(ds, j, go32(k, a, b, r), s, go32.ok(ds, k, gg, a, b), mod_fin(ds, j, G.i0(ds, j, Pm.Prim.u32_mod_fin{}, gf, {==}), U32.divmod.go(32n, a, b))), {==})

def mod(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.u32_mod{}, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_is_zero{}>, a: U32, b: U32) -> E.Cl<ds, n, U.u2(a, b), Sp.T.u32(U32.mod(a, b))>:
  match i a b:
    case G.I2.mk{+j, +k, +hb, +gi, +gz} U32{+x} U32{+y}:
      +u = {E.X.c1{Pm.Name.u32(), Wd.w(32n, y)} : E.X}
      +z = U32.is_zero(U32{y})
      +r = {Sp.T.u32(U32.mod.if(x, U32{y}, z)) : Bk.Term}
      E.cl(ds, n, U.u2(U32{x}, U32{y}), r, G.tm(Pm.Prim.u32_mod{}, [n, j, k]), E.f3(j, Wd.w(32n, x), u, E.f1(k, u, Sp.T.bool(z)), r), hb, {==},
        E.ok3(ds, j, Wd.w(32n, x), u, E.f1(k, u, Sp.T.bool(z)), r, P.word(32n, x), P.word(32n, y), E.ok1(ds, k, u, Sp.T.bool(z), P.word(32n, y), U.is_zero(ds, k, G.i2(ds, k, Pm.Prim.u32_is_zero{}, Pm.Prim.u32_is_eq{}, Pm.Prim.u32_lit0{}, gz, {==}), U32{y})),
          mod_if(ds, j, G.i2(ds, j, Pm.Prim.u32_mod_if{}, Pm.Prim.u32_mod_fin{}, Pm.Prim.u32_divmod_go{}, gi, {==}), x, U32{y}, z)), {==})

# Nat.divmod
# ----------

def n4(a: Nat, b: Nat, c: Nat, d: Nat) -> List<&2, W.A>:
  [live(Sp.T.nat(a)), live(Sp.T.nat(b)), live(Sp.T.nat(c)), live(Sp.T.nat(d))]

def four(k: List<&2, Word(8n)>, a: E.X, b: E.X, c: E.X, d: E.X, r: Bk.Term) -> E.X:
  E.X.f{k, arg(a, arg(b, arg(c, arg(d, E.X.nil{})))), r}

def nat_go(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_divmod_go{}>, x: Nat, m: Nat, +d: Nat, +r: Nat) -> E.Cl<ds, n, n4(x, m, d, r), nn(Nat.divmod.go(x, m, d, r))>:
  match i x m:
    case G.I0.mk{+hb} 0n +m0:
      E.cl(ds, n, n4(0n, m0, d, r), nn((d, r)), G.tm(Pm.Prim.nat_divmod_go{}, [n]), pair(Nt.v(d), Nt.v(r)), hb, {==}, (P.nat(d), P.nat(r)), {==})
    case G.I0.mk{+hb} 1n++p 0n:
      +z = {nn(Nat.divmod.go(p, r, 1n+d, 0n)) : Bk.Term}
      E.cl(ds, n, n4(1n+p, 0n, d, r), z, G.tm(Pm.Prim.nat_divmod_go{}, [n]), four(n, Nt.v(p), Nt.v(r), E.X.c1{Pm.Name.succ(), Nt.v(d)}, Nt.v(0n), z), hb, {==},
        ((({==}, P.nat(p)), (({==}, P.nat(r)), (({==}, P.nat(d)), (({==}, {==}), Unit{})))), nat_go(ds, n, i, p, r, 1n+d, 0n)), {==})
    case G.I0.mk{+hb} 1n++p 1n++q:
      +z = {nn(Nat.divmod.go(p, q, d, 1n+r)) : Bk.Term}
      E.cl(ds, n, n4(1n+p, 1n+q, d, r), z, G.tm(Pm.Prim.nat_divmod_go{}, [n]), four(n, Nt.v(p), Nt.v(q), Nt.v(d), E.X.c1{Pm.Name.succ(), Nt.v(r)}, z), hb, {==},
        ((({==}, P.nat(p)), (({==}, P.nat(q)), (({==}, P.nat(d)), (({==}, P.nat(r)), Unit{})))), nat_go(ds, n, i, p, q, d, 1n+r)), {==})

# the parts of Nat.divmod, as Nat.div and Nat.mod give them
def parts(p: Nat & Nat) -> {nn(p) == Sp.T.both(Sp.T.nat(Nat.div.go(p)), Sp.T.nat(Nat.mod.go(p))) : Bk.Term}:
  (q, r) = p
  {==}

def nat_of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.nat_divmod{}, Pm.Prim.nat_divmod_go{}>, +a: Nat, b: Nat) -> E.Cl<ds, n, Nt.n2(a, b), nn(Nat.divmod(a, b))>:
  match i b:
    case G.I1.mk{+j, +hb, _} 0n:
      E.cl(ds, n, Nt.n2(a, 0n), nn((0n, a)), G.tm(Pm.Prim.nat_divmod{}, [n, j]), pair(Nt.v(0n), Nt.v(a)), hb, {==}, ({==}, P.nat(a)), {==})
    case G.I1.mk{+j, +hb, +g} 1n++p:
      +z = {nn(Nat.divmod.go(a, p, 0n, 0n)) : Bk.Term}
      E.cl(ds, n, Nt.n2(a, 1n+p), z, G.tm(Pm.Prim.nat_divmod{}, [n, j]), four(j, Nt.v(a), Nt.v(p), Nt.v(0n), Nt.v(0n), z), hb, {==},
        ((({==}, P.nat(a)), (({==}, P.nat(p)), (({==}, {==}), (({==}, {==}), Unit{})))), nat_go(ds, j, G.i0(ds, j, Pm.Prim.nat_divmod_go{}, g, {==}), a, p, 0n, 0n)), {==})

def nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.nat_divmod{}, Pm.Prim.nat_divmod_go{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, Nt.n2(a, b), Sp.T.both(Sp.T.nat(Nat.div(a, b)), Sp.T.nat(Nat.mod(a, b)))>:
  %parts(Nat.divmod(a, b)) : E.Cl<ds, n, Nt.n2(a, b), _>
  nat_of(ds, n, i, a, b)

# the loop alone, from 0 and 0 on
def nat_go2(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I0<ds, n, Pm.Prim.nat_divmod_go{}>, +a: Nat, +b: Nat) -> E.Cl<ds, n, n4(a, b, 0n, 0n), Sp.T.both(Sp.T.nat(Nat.div(a, 1n+b)), Sp.T.nat(Nat.mod(a, 1n+b)))>:
  %parts(Nat.divmod(a, 1n+b)) : E.Cl<ds, n, n4(a, b, 0n, 0n), _>
  nat_go(ds, n, i, a, b, 0n, 0n)

def fin32(r: Word(32n) & U32) -> {qr(32n, r) == Sp.T.both(Sp.T.word(32n, Sp.Bits(U32.div.fin(r))), Sp.T.u32(U32.mod.fin(r))) : Bk.Term}:
  match r:
    case (_, _):
      {==}

def parts32(+v: Word(32n), b: U32, h0: {U32.is_zero(b) == False{} : Bool}) -> {qr(32n, U32.divmod.go(32n, v, b)) == Sp.T.both(Sp.T.word(32n, Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b))) : Bk.Term}:
  match b:
    case U32{+w}:
      %Equal.sym(Bool, U32.is_zero(U32{w}), False{}, h0) :
        {qr(32n, U32.divmod.go(32n, v, U32{w})) == Sp.T.both(Sp.T.word(32n, Sp.Bits(U32.div.if(v, U32{w}, _))), Sp.T.u32(U32.mod.if(v, U32{w}, _))) : Bk.Term}
      fin32(U32.divmod.go(32n, v, U32{w}))

def go2(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I2<ds, n, Pm.Prim.u32_divmod_go{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_divmod_go_rec{}>, +v: Word(32n), +b: U32, h0: {U32.is_zero(b) == False{} : Bool}) ->
  E.Cl<ds, n, [live(Sp.T.nat(32n)), live(Sp.T.word(32n, v)), live(Sp.T.u32(b))], Sp.T.both(Sp.T.word(32n, Sp.Bits(U32.div(U32{v}, b))), Sp.T.u32(U32.mod(U32{v}, b)))>:
  %parts32(v, b, h0) : E.Cl<ds, n, [live(Sp.T.nat(32n)), live(Sp.T.word(32n, v)), live(Sp.T.u32(b))], _>
  go(ds, n, i, 32n, v, b)
