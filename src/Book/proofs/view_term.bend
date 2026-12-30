# Book proofs: structural views and eliminators for Book terms
# ============================================================

import Base
import ../impl.bend as Bk
import ../../Shared/proofs/kit.bend as K
import ../../Shared/proofs/view_pick.bend as P

# Single-hit function dispatch on Bk.Term (19 constructors)
# 0:Var 1:Ref 2:Ann 3:Let 4:Typ 5:Min 6:All 7:Lam 8:App 9:Sig
# 10:Tup 11:Prj 12:Enu 13:Lab 14:Mat 15:Efq 16:Eql 17:Rfl 18:Rwt

def term.def_f(-R: Type, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => d(Bk.Term.Var{i}); \{Bk.Term.Ref: k => d(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => d(Bk.Term.Ann{x, T}); \{Bk.Term.Let: q => v => f => d(Bk.Term.Let{q, v, f});
  \{Bk.Term.Typ: q => d(Bk.Term.Typ{q}); \{Bk.Term.Min: a => b => d(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => d(Bk.Term.All{q, A, B}); \{Bk.Term.Lam: q => f => d(Bk.Term.Lam{q, f});
  \{Bk.Term.App: q => f => x => d(Bk.Term.App{q, f, x}); \{Bk.Term.Sig: q => A => B => d(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => d(Bk.Term.Tup{q, a, b}); \{Bk.Term.Prj: h => d(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => d(Bk.Term.Enu{ks}); \{Bk.Term.Lab: k => d(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => d(Bk.Term.Mat{k, h, m}); \{Bk.Term.Efq: d(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => d(Bk.Term.Eql{a, b, T}); \{Bk.Term.Rfl: d(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => f => d(Bk.Term.Rwt{e, P0, f}); \{}}}}}}}}}}}}}}}}}}}}

def term.mask_f(+idx: Nat, -R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: +i => P.mask.f(Nat.is_eq(idx, 0n), R, f(Bk.Term.Var{i}), d(Bk.Term.Var{i}));
  \{Bk.Term.Ref: +k => P.mask.f(Nat.is_eq(idx, 1n), R, f(Bk.Term.Ref{k}), d(Bk.Term.Ref{k}));
  \{Bk.Term.Ann: +x => +T => P.mask.f(Nat.is_eq(idx, 2n), R, f(Bk.Term.Ann{x, T}), d(Bk.Term.Ann{x, T}));
  \{Bk.Term.Let: +q => +v => +fn => P.mask.f(Nat.is_eq(idx, 3n), R, f(Bk.Term.Let{q, v, fn}), d(Bk.Term.Let{q, v, fn}));
  \{Bk.Term.Typ: +q => P.mask.f(Nat.is_eq(idx, 4n), R, f(Bk.Term.Typ{q}), d(Bk.Term.Typ{q}));
  \{Bk.Term.Min: +a => +b => P.mask.f(Nat.is_eq(idx, 5n), R, f(Bk.Term.Min{a, b}), d(Bk.Term.Min{a, b}));
  \{Bk.Term.All: +q => +A => +B => P.mask.f(Nat.is_eq(idx, 6n), R, f(Bk.Term.All{q, A, B}), d(Bk.Term.All{q, A, B}));
  \{Bk.Term.Lam: +q => +fn => P.mask.f(Nat.is_eq(idx, 7n), R, f(Bk.Term.Lam{q, fn}), d(Bk.Term.Lam{q, fn}));
  \{Bk.Term.App: +q => +fn => +x => P.mask.f(Nat.is_eq(idx, 8n), R, f(Bk.Term.App{q, fn, x}), d(Bk.Term.App{q, fn, x}));
  \{Bk.Term.Sig: +q => +A => +B => P.mask.f(Nat.is_eq(idx, 9n), R, f(Bk.Term.Sig{q, A, B}), d(Bk.Term.Sig{q, A, B}));
  \{Bk.Term.Tup: +q => +a => +b => P.mask.f(Nat.is_eq(idx, 10n), R, f(Bk.Term.Tup{q, a, b}), d(Bk.Term.Tup{q, a, b}));
  \{Bk.Term.Prj: +h => P.mask.f(Nat.is_eq(idx, 11n), R, f(Bk.Term.Prj{h}), d(Bk.Term.Prj{h}));
  \{Bk.Term.Enu: +ks => P.mask.f(Nat.is_eq(idx, 12n), R, f(Bk.Term.Enu{ks}), d(Bk.Term.Enu{ks}));
  \{Bk.Term.Lab: +k => P.mask.f(Nat.is_eq(idx, 13n), R, f(Bk.Term.Lab{k}), d(Bk.Term.Lab{k}));
  \{Bk.Term.Mat: +k => +h => +m => P.mask.f(Nat.is_eq(idx, 14n), R, f(Bk.Term.Mat{k, h, m}), d(Bk.Term.Mat{k, h, m}));
  \{Bk.Term.Efq: P.mask.f(Nat.is_eq(idx, 15n), R, f(Bk.Term.Efq{}), d(Bk.Term.Efq{}));
  \{Bk.Term.Eql: +a => +b => +T => P.mask.f(Nat.is_eq(idx, 16n), R, f(Bk.Term.Eql{a, b, T}), d(Bk.Term.Eql{a, b, T}));
  \{Bk.Term.Rfl: P.mask.f(Nat.is_eq(idx, 17n), R, f(Bk.Term.Rfl{}), d(Bk.Term.Rfl{}));
  \{Bk.Term.Rwt: +e => +P0 => +fn => P.mask.f(Nat.is_eq(idx, 18n), R, f(Bk.Term.Rwt{e, P0, fn}), d(Bk.Term.Rwt{e, P0, fn})); \{}}}}}}}}}}}}}}}}}}}}

def Term.HitF(idx: Nat, -R: Type, f: Bk.Term -> R, G: Bk.Term -> R -> Type) -> Type:
  match idx:
    case 0n: @+i: Nat -> G(Bk.Term.Var{i}, f(Bk.Term.Var{i}))
    case 1n: @+k: List<&2, Word(8n)> -> G(Bk.Term.Ref{k}, f(Bk.Term.Ref{k}))
    case 2n: @+x: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Ann{x, T}, f(Bk.Term.Ann{x, T}))
    case 3n: @+q: Bk.Quan -> @+v: Bk.Term -> @+fn: Bk.Term -> G(Bk.Term.Let{q, v, fn}, f(Bk.Term.Let{q, v, fn}))
    case 4n: @+q: Bk.Term -> G(Bk.Term.Typ{q}, f(Bk.Term.Typ{q}))
    case 5n: @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Min{a, b}, f(Bk.Term.Min{a, b}))
    case 6n: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> G(Bk.Term.All{q, A, B}, f(Bk.Term.All{q, A, B}))
    case 7n: @+q: Bk.Quan -> @+fn: Bk.Term -> G(Bk.Term.Lam{q, fn}, f(Bk.Term.Lam{q, fn}))
    case 8n: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x}))
    case 9n: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> G(Bk.Term.Sig{q, A, B}, f(Bk.Term.Sig{q, A, B}))
    case 10n: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b}))
    case 11n: @+h: Bk.Term -> G(Bk.Term.Prj{h}, f(Bk.Term.Prj{h}))
    case 12n: @+ks: List<&2, List<&2, Word(8n)>> -> G(Bk.Term.Enu{ks}, f(Bk.Term.Enu{ks}))
    case 13n: @+k: List<&2, Word(8n)> -> G(Bk.Term.Lab{k}, f(Bk.Term.Lab{k}))
    case 14n: @+k: List<&2, Word(8n)> -> @+h: Bk.Term -> @+m: Bk.Term -> G(Bk.Term.Mat{k, h, m}, f(Bk.Term.Mat{k, h, m}))
    case 15n: G(Bk.Term.Efq{}, f(Bk.Term.Efq{}))
    case 16n: @+a: Bk.Term -> @+b: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Eql{a, b, T}, f(Bk.Term.Eql{a, b, T}))
    case 17n: G(Bk.Term.Rfl{}, f(Bk.Term.Rfl{}))
    case 18n: @+e: Bk.Term -> @+P0: Bk.Term -> @+fn: Bk.Term -> G(Bk.Term.Rwt{e, P0, fn}, f(Bk.Term.Rwt{e, P0, fn}))
    case _: Unit

def term.at.f(+idx: Nat, -R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_f(idx, R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  hit: Term.HitF(idx, R, f, G)) -> G(t, f(t)):
  match t:
    case Bk.Term.Var{+i}:
      P.at.f(idx, 0n, R, f(Bk.Term.Var{i}), d(Bk.Term.Var{i}), r => G(Bk.Term.Var{i}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Var{i}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(i))
    case Bk.Term.Ref{+k}:
      P.at.f(idx, 1n, R, f(Bk.Term.Ref{k}), d(Bk.Term.Ref{k}), r => G(Bk.Term.Ref{k}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(k))
    case Bk.Term.Ann{+x, +T}:
      P.at.f(idx, 2n, R, f(Bk.Term.Ann{x, T}), d(Bk.Term.Ann{x, T}), r => G(Bk.Term.Ann{x, T}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Ann{x, T}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(x, T))
    case Bk.Term.Let{+q, +v, +fn}:
      P.at.f(idx, 3n, R, f(Bk.Term.Let{q, v, fn}), d(Bk.Term.Let{q, v, fn}), r => G(Bk.Term.Let{q, v, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Let{q, v, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, v, fn))
    case Bk.Term.Typ{+q}:
      P.at.f(idx, 4n, R, f(Bk.Term.Typ{q}), d(Bk.Term.Typ{q}), r => G(Bk.Term.Typ{q}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Typ{q}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q))
    case Bk.Term.Min{+a, +b}:
      P.at.f(idx, 5n, R, f(Bk.Term.Min{a, b}), d(Bk.Term.Min{a, b}), r => G(Bk.Term.Min{a, b}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(a, b))
    case Bk.Term.All{+q, +A, +B}:
      P.at.f(idx, 6n, R, f(Bk.Term.All{q, A, B}), d(Bk.Term.All{q, A, B}), r => G(Bk.Term.All{q, A, B}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.All{q, A, B}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, A, B))
    case Bk.Term.Lam{+q, +fn}:
      P.at.f(idx, 7n, R, f(Bk.Term.Lam{q, fn}), d(Bk.Term.Lam{q, fn}), r => G(Bk.Term.Lam{q, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Lam{q, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, fn))
    case Bk.Term.App{+q, +fn, +x}:
      P.at.f(idx, 8n, R, f(Bk.Term.App{q, fn, x}), d(Bk.Term.App{q, fn, x}), r => G(Bk.Term.App{q, fn, x}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.App{q, fn, x}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, fn, x))
    case Bk.Term.Sig{+q, +A, +B}:
      P.at.f(idx, 9n, R, f(Bk.Term.Sig{q, A, B}), d(Bk.Term.Sig{q, A, B}), r => G(Bk.Term.Sig{q, A, B}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Sig{q, A, B}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, A, B))
    case Bk.Term.Tup{+q, +a, +b}:
      P.at.f(idx, 10n, R, f(Bk.Term.Tup{q, a, b}), d(Bk.Term.Tup{q, a, b}), r => G(Bk.Term.Tup{q, a, b}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(q, a, b))
    case Bk.Term.Prj{+h0}:
      P.at.f(idx, 11n, R, f(Bk.Term.Prj{h0}), d(Bk.Term.Prj{h0}), r => G(Bk.Term.Prj{h0}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Prj{h0}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h0}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(h0))
    case Bk.Term.Enu{+ks}:
      P.at.f(idx, 12n, R, f(Bk.Term.Enu{ks}), d(Bk.Term.Enu{ks}), r => G(Bk.Term.Enu{ks}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Enu{ks}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(ks))
    case Bk.Term.Lab{+k}:
      P.at.f(idx, 13n, R, f(Bk.Term.Lab{k}), d(Bk.Term.Lab{k}), r => G(Bk.Term.Lab{k}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Lab{k}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(k))
    case Bk.Term.Mat{+k, +h0, +m}:
      P.at.f(idx, 14n, R, f(Bk.Term.Mat{k, h0, m}), d(Bk.Term.Mat{k, h0, m}), r => G(Bk.Term.Mat{k, h0, m}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Mat{k, h0, m}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h0, m}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(k, h0, m))
    case Bk.Term.Efq{}:
      P.at.f(idx, 15n, R, f(Bk.Term.Efq{}), d(Bk.Term.Efq{}), r => G(Bk.Term.Efq{}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Efq{}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h)
    case Bk.Term.Eql{+a, +b, +T}:
      P.at.f(idx, 16n, R, f(Bk.Term.Eql{a, b, T}), d(Bk.Term.Eql{a, b, T}), r => G(Bk.Term.Eql{a, b, T}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Eql{a, b, T}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(a, b, T))
    case Bk.Term.Rfl{}:
      P.at.f(idx, 17n, R, f(Bk.Term.Rfl{}), d(Bk.Term.Rfl{}), r => G(Bk.Term.Rfl{}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Rfl{}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h)
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      P.at.f(idx, 18n, R, f(Bk.Term.Rwt{e0, P0, fn}), d(Bk.Term.Rwt{e0, P0, fn}), r => G(Bk.Term.Rwt{e0, P0, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Rwt{e0, P0, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_f(idx, R, f, d), term.def_f(R, d), e), hit, h => h(e0, P0, fn))

def term.mask_f2(+i0: Nat, +i1: Nat, -R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: +i => P.mask.f(Bool.or(Nat.is_eq(i0, 0n), Nat.is_eq(i1, 0n)), R, f(Bk.Term.Var{i}), d(Bk.Term.Var{i}));
  \{Bk.Term.Ref: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 1n), Nat.is_eq(i1, 1n)), R, f(Bk.Term.Ref{k}), d(Bk.Term.Ref{k}));
  \{Bk.Term.Ann: +x => +T => P.mask.f(Bool.or(Nat.is_eq(i0, 2n), Nat.is_eq(i1, 2n)), R, f(Bk.Term.Ann{x, T}), d(Bk.Term.Ann{x, T}));
  \{Bk.Term.Let: +q => +v => +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 3n), Nat.is_eq(i1, 3n)), R, f(Bk.Term.Let{q, v, fn}), d(Bk.Term.Let{q, v, fn}));
  \{Bk.Term.Typ: +q => P.mask.f(Bool.or(Nat.is_eq(i0, 4n), Nat.is_eq(i1, 4n)), R, f(Bk.Term.Typ{q}), d(Bk.Term.Typ{q}));
  \{Bk.Term.Min: +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 5n), Nat.is_eq(i1, 5n)), R, f(Bk.Term.Min{a, b}), d(Bk.Term.Min{a, b}));
  \{Bk.Term.All: +q => +A => +B => P.mask.f(Bool.or(Nat.is_eq(i0, 6n), Nat.is_eq(i1, 6n)), R, f(Bk.Term.All{q, A, B}), d(Bk.Term.All{q, A, B}));
  \{Bk.Term.Lam: +q => +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 7n), Nat.is_eq(i1, 7n)), R, f(Bk.Term.Lam{q, fn}), d(Bk.Term.Lam{q, fn}));
  \{Bk.Term.App: +q => +fn => +x => P.mask.f(Bool.or(Nat.is_eq(i0, 8n), Nat.is_eq(i1, 8n)), R, f(Bk.Term.App{q, fn, x}), d(Bk.Term.App{q, fn, x}));
  \{Bk.Term.Sig: +q => +A => +B => P.mask.f(Bool.or(Nat.is_eq(i0, 9n), Nat.is_eq(i1, 9n)), R, f(Bk.Term.Sig{q, A, B}), d(Bk.Term.Sig{q, A, B}));
  \{Bk.Term.Tup: +q => +a => +b => P.mask.f(Bool.or(Nat.is_eq(i0, 10n), Nat.is_eq(i1, 10n)), R, f(Bk.Term.Tup{q, a, b}), d(Bk.Term.Tup{q, a, b}));
  \{Bk.Term.Prj: +h => P.mask.f(Bool.or(Nat.is_eq(i0, 11n), Nat.is_eq(i1, 11n)), R, f(Bk.Term.Prj{h}), d(Bk.Term.Prj{h}));
  \{Bk.Term.Enu: +ks => P.mask.f(Bool.or(Nat.is_eq(i0, 12n), Nat.is_eq(i1, 12n)), R, f(Bk.Term.Enu{ks}), d(Bk.Term.Enu{ks}));
  \{Bk.Term.Lab: +k => P.mask.f(Bool.or(Nat.is_eq(i0, 13n), Nat.is_eq(i1, 13n)), R, f(Bk.Term.Lab{k}), d(Bk.Term.Lab{k}));
  \{Bk.Term.Mat: +k => +h => +m => P.mask.f(Bool.or(Nat.is_eq(i0, 14n), Nat.is_eq(i1, 14n)), R, f(Bk.Term.Mat{k, h, m}), d(Bk.Term.Mat{k, h, m}));
  \{Bk.Term.Efq: P.mask.f(Bool.or(Nat.is_eq(i0, 15n), Nat.is_eq(i1, 15n)), R, f(Bk.Term.Efq{}), d(Bk.Term.Efq{}));
  \{Bk.Term.Eql: +a => +b => +T => P.mask.f(Bool.or(Nat.is_eq(i0, 16n), Nat.is_eq(i1, 16n)), R, f(Bk.Term.Eql{a, b, T}), d(Bk.Term.Eql{a, b, T}));
  \{Bk.Term.Rfl: P.mask.f(Bool.or(Nat.is_eq(i0, 17n), Nat.is_eq(i1, 17n)), R, f(Bk.Term.Rfl{}), d(Bk.Term.Rfl{}));
  \{Bk.Term.Rwt: +e => +P0 => +fn => P.mask.f(Bool.or(Nat.is_eq(i0, 18n), Nat.is_eq(i1, 18n)), R, f(Bk.Term.Rwt{e, P0, fn}), d(Bk.Term.Rwt{e, P0, fn})); \{}}}}}}}}}}}}}}}}}}}}

def term.at.f2(+i0: Nat, +i1: Nat, -R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_f2(i0, i1, R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  h0: Term.HitF(i0, R, f, G), h1: Term.HitF(i1, R, f, G)) -> G(t, f(t)):
  match t:
    case Bk.Term.Var{+i}:
      P.at.f2(i0, i1, 0n, R, f(Bk.Term.Var{i}), d(Bk.Term.Var{i}), r => G(Bk.Term.Var{i}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Var{i}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(i))
    case Bk.Term.Ref{+k}:
      P.at.f2(i0, i1, 1n, R, f(Bk.Term.Ref{k}), d(Bk.Term.Ref{k}), r => G(Bk.Term.Ref{k}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(k))
    case Bk.Term.Ann{+x, +T}:
      P.at.f2(i0, i1, 2n, R, f(Bk.Term.Ann{x, T}), d(Bk.Term.Ann{x, T}), r => G(Bk.Term.Ann{x, T}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Ann{x, T}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(x, T))
    case Bk.Term.Let{+q, +v, +fn}:
      P.at.f2(i0, i1, 3n, R, f(Bk.Term.Let{q, v, fn}), d(Bk.Term.Let{q, v, fn}), r => G(Bk.Term.Let{q, v, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Let{q, v, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, v, fn))
    case Bk.Term.Typ{+q}:
      P.at.f2(i0, i1, 4n, R, f(Bk.Term.Typ{q}), d(Bk.Term.Typ{q}), r => G(Bk.Term.Typ{q}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Typ{q}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q))
    case Bk.Term.Min{+a, +b}:
      P.at.f2(i0, i1, 5n, R, f(Bk.Term.Min{a, b}), d(Bk.Term.Min{a, b}), r => G(Bk.Term.Min{a, b}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(a, b))
    case Bk.Term.All{+q, +A, +B}:
      P.at.f2(i0, i1, 6n, R, f(Bk.Term.All{q, A, B}), d(Bk.Term.All{q, A, B}), r => G(Bk.Term.All{q, A, B}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.All{q, A, B}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, A, B))
    case Bk.Term.Lam{+q, +fn}:
      P.at.f2(i0, i1, 7n, R, f(Bk.Term.Lam{q, fn}), d(Bk.Term.Lam{q, fn}), r => G(Bk.Term.Lam{q, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Lam{q, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, fn))
    case Bk.Term.App{+q, +fn, +x}:
      P.at.f2(i0, i1, 8n, R, f(Bk.Term.App{q, fn, x}), d(Bk.Term.App{q, fn, x}), r => G(Bk.Term.App{q, fn, x}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.App{q, fn, x}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, fn, x))
    case Bk.Term.Sig{+q, +A, +B}:
      P.at.f2(i0, i1, 9n, R, f(Bk.Term.Sig{q, A, B}), d(Bk.Term.Sig{q, A, B}), r => G(Bk.Term.Sig{q, A, B}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Sig{q, A, B}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, A, B))
    case Bk.Term.Tup{+q, +a, +b}:
      P.at.f2(i0, i1, 10n, R, f(Bk.Term.Tup{q, a, b}), d(Bk.Term.Tup{q, a, b}), r => G(Bk.Term.Tup{q, a, b}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(q, a, b))
    case Bk.Term.Prj{+h}:
      P.at.f2(i0, i1, 11n, R, f(Bk.Term.Prj{h}), d(Bk.Term.Prj{h}), r => G(Bk.Term.Prj{h}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Prj{h}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h2 => h2(h))
    case Bk.Term.Enu{+ks}:
      P.at.f2(i0, i1, 12n, R, f(Bk.Term.Enu{ks}), d(Bk.Term.Enu{ks}), r => G(Bk.Term.Enu{ks}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Enu{ks}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(ks))
    case Bk.Term.Lab{+k}:
      P.at.f2(i0, i1, 13n, R, f(Bk.Term.Lab{k}), d(Bk.Term.Lab{k}), r => G(Bk.Term.Lab{k}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Lab{k}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(k))
    case Bk.Term.Mat{+k, +h, +m}:
      P.at.f2(i0, i1, 14n, R, f(Bk.Term.Mat{k, h, m}), d(Bk.Term.Mat{k, h, m}), r => G(Bk.Term.Mat{k, h, m}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Mat{k, h, m}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h2 => h2(k, h, m))
    case Bk.Term.Efq{}:
      P.at.f2(i0, i1, 15n, R, f(Bk.Term.Efq{}), d(Bk.Term.Efq{}), r => G(Bk.Term.Efq{}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Efq{}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h)
    case Bk.Term.Eql{+a, +b, +T}:
      P.at.f2(i0, i1, 16n, R, f(Bk.Term.Eql{a, b, T}), d(Bk.Term.Eql{a, b, T}), r => G(Bk.Term.Eql{a, b, T}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Eql{a, b, T}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(a, b, T))
    case Bk.Term.Rfl{}:
      P.at.f2(i0, i1, 17n, R, f(Bk.Term.Rfl{}), d(Bk.Term.Rfl{}), r => G(Bk.Term.Rfl{}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Rfl{}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h)
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      P.at.f2(i0, i1, 18n, R, f(Bk.Term.Rwt{e0, P0, fn}), d(Bk.Term.Rwt{e0, P0, fn}), r => G(Bk.Term.Rwt{e0, P0, fn}, r), n => Term.HitF(n, R, f, G), hd(Bk.Term.Rwt{e0, P0, fn}), Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_f2(i0, i1, R, f, d), term.def_f(R, d), e), h0, h1, h => h(e0, P0, fn))

def Tup.Sub(~G: Bk.Term -> Type, t: Bk.Term) -> Type:
  match t:
    case Bk.Term.Tup{_, a, b}:
      @-R: Type -> (G(a) -> G(b) -> R) -> R
    case _:
      Unit

def term.tup.ind(~G: Bk.Term -> Type, ~step: @+x: Bk.Term -> Tup.Sub(~G, x) -> G(x), t: Bk.Term) -> G(t):
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      step(Bk.Term.Tup{q, a, b}, R => k => k(term.tup.ind(~G, ~step, a), term.tup.ind(~G, ~step, b)))
    case Bk.Term.Var{+i}:
      step(Bk.Term.Var{i}, Unit{})
    case Bk.Term.Ref{+k}:
      step(Bk.Term.Ref{k}, Unit{})
    case Bk.Term.Ann{+x, +T}:
      step(Bk.Term.Ann{x, T}, Unit{})
    case Bk.Term.Let{+q, +v, +fn}:
      step(Bk.Term.Let{q, v, fn}, Unit{})
    case Bk.Term.Typ{+q}:
      step(Bk.Term.Typ{q}, Unit{})
    case Bk.Term.Min{+a, +b}:
      step(Bk.Term.Min{a, b}, Unit{})
    case Bk.Term.All{+q, +A, +B}:
      step(Bk.Term.All{q, A, B}, Unit{})
    case Bk.Term.Lam{+q, +fn}:
      step(Bk.Term.Lam{q, fn}, Unit{})
    case Bk.Term.App{+q, +fn, +x}:
      step(Bk.Term.App{q, fn, x}, Unit{})
    case Bk.Term.Sig{+q, +A, +B}:
      step(Bk.Term.Sig{q, A, B}, Unit{})
    case Bk.Term.Prj{+h}:
      step(Bk.Term.Prj{h}, Unit{})
    case Bk.Term.Enu{+ks}:
      step(Bk.Term.Enu{ks}, Unit{})
    case Bk.Term.Lab{+k}:
      step(Bk.Term.Lab{k}, Unit{})
    case Bk.Term.Mat{+k, +h, +m}:
      step(Bk.Term.Mat{k, h, m}, Unit{})
    case Bk.Term.Efq{}:
      step(Bk.Term.Efq{}, Unit{})
    case Bk.Term.Eql{+a, +b, +T}:
      step(Bk.Term.Eql{a, b, T}, Unit{})
    case Bk.Term.Rfl{}:
      step(Bk.Term.Rfl{}, Unit{})
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      step(Bk.Term.Rwt{e0, P0, fn}, Unit{})

# 5-case child-shape view on Bk.Term: var | k0 | k1(d) | k2(d1,d2) | k3(d1,d2,d3)
# -------------------------------------------------------------------------------

type Term.K0 is Data:
  K0.Ref{k: List<&2, Word(8n)>}
  K0.Enu{ks: List<&2, List<&2, Word(8n)>>}
  K0.Lab{k: List<&2, Word(8n)>}
  K0.Efq{}
  K0.Rfl{}

def Term.K0.term(k: Term.K0) -> Bk.Term:
  match k:
    case K0.Ref{n}:
      Bk.Term.Ref{n}
    case K0.Enu{ks}:
      Bk.Term.Enu{ks}
    case K0.Lab{n}:
      Bk.Term.Lab{n}
    case K0.Efq{}:
      Bk.Term.Efq{}
    case K0.Rfl{}:
      Bk.Term.Rfl{}

def term.shape_ind(
  ~E: Data,
  ~up: Nat -> E -> E,
  ~G: E -> Bk.Term -> Type,
  ~hvar: @+e: E -> @+i: Nat -> G(e, Bk.Term.Var{i}),
  ~hk0: @+e: E -> @+k: Term.K0 -> G(e, Term.K0.term(k)),
  ~hk1: @+e: E -> @+d: Nat -> @+a: Bk.Term -> @-mk: (Bk.Term -> Bk.Term) -> G(up(d, e), a) -> G(e, mk(a)),
  ~hk2: @+e: E -> @+d1: Nat -> @+d2: Nat -> @+a: Bk.Term -> @+b: Bk.Term -> @-mk: (Bk.Term -> Bk.Term -> Bk.Term) -> G(up(d1, e), a) -> G(up(d2, e), b) -> G(e, mk(a, b)),
  ~hk3: @+e: E -> @+d1: Nat -> @+d2: Nat -> @+d3: Nat -> @+a: Bk.Term -> @+b: Bk.Term -> @+c: Bk.Term -> @-mk: (Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term) -> G(up(d1, e), a) -> G(up(d2, e), b) -> G(up(d3, e), c) -> G(e, mk(a, b, c)),
  t: Bk.Term, +e: E) -> G(e, t):
  match t:
    case Bk.Term.Var{+i}:
      hvar(e, i)
    case Bk.Term.Ref{+k}:
      hk0(e, K0.Ref{k})
    case Bk.Term.Ann{+x, +T}:
      hk2(e, 0n, 0n, x, T, u => v => Bk.Term.Ann{u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, x, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, T, up(0n, e)))
    case Bk.Term.Let{+q, +v, +fn}:
      hk2(e, 0n, 1n, v, fn, u => w => Bk.Term.Let{q, u, w}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, v, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, fn, up(1n, e)))
    case Bk.Term.Typ{+q}:
      hk1(e, 0n, q, u => Bk.Term.Typ{u}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, q, up(0n, e)))
    case Bk.Term.Min{+a, +b}:
      hk2(e, 0n, 0n, a, b, u => v => Bk.Term.Min{u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, a, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, b, up(0n, e)))
    case Bk.Term.All{+q, +A, +B}:
      hk2(e, 0n, 1n, A, B, u => v => Bk.Term.All{q, u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, A, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, B, up(1n, e)))
    case Bk.Term.Lam{+q, +fn}:
      hk1(e, 1n, fn, u => Bk.Term.Lam{q, u}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, fn, up(1n, e)))
    case Bk.Term.App{+q, +fn, +x}:
      hk2(e, 0n, 0n, fn, x, u => v => Bk.Term.App{q, u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, fn, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, x, up(0n, e)))
    case Bk.Term.Sig{+q, +A, +B}:
      hk2(e, 0n, 1n, A, B, u => v => Bk.Term.Sig{q, u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, A, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, B, up(1n, e)))
    case Bk.Term.Tup{+q, +a, +b}:
      hk2(e, 0n, 0n, a, b, u => v => Bk.Term.Tup{q, u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, a, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, b, up(0n, e)))
    case Bk.Term.Prj{+h}:
      hk1(e, 0n, h, u => Bk.Term.Prj{u}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, h, up(0n, e)))
    case Bk.Term.Enu{+ks}:
      hk0(e, K0.Enu{ks})
    case Bk.Term.Lab{+k}:
      hk0(e, K0.Lab{k})
    case Bk.Term.Mat{+k, +h, +m}:
      hk2(e, 0n, 0n, h, m, u => v => Bk.Term.Mat{k, u, v}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, h, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, m, up(0n, e)))
    case Bk.Term.Efq{}:
      hk0(e, K0.Efq{})
    case Bk.Term.Eql{+a, +b, +T}:
      hk3(e, 0n, 0n, 0n, a, b, T, u => v => w => Bk.Term.Eql{u, v, w}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, a, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, b, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, T, up(0n, e)))
    case Bk.Term.Rfl{}:
      hk0(e, K0.Rfl{})
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      hk3(e, 0n, 2n, 0n, e0, P0, fn, u => v => w => Bk.Term.Rwt{u, v, w}, term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, e0, up(0n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, P0, up(2n, e)), term.shape_ind(~E, ~up, ~G, ~hvar, ~hk0, ~hk1, ~hk2, ~hk3, fn, up(0n, e)))

# Structural Term -> Term and Term -> Bool homomorphism combinators
# -----------------------------------------------------------------

def and3(r: Bool, a: Bool, b: Bool, c: Bool) -> Bool:
  match r:
    case False{}:
      Bool.and(Bool.and(a, b), c)
    case True{}:
      Bool.and(a, Bool.and(b, c))

def term.step(~C: Data, ~E: Data, ~up: Nat -> E -> E, ~var: C -> E -> Nat -> Bk.Term, ~ref: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~qa: Bk.Quan -> Bk.Quan, ~f: C -> E -> Bk.Term -> Bk.Term, +c: C, +e: E) -> Bk.Term -> Bk.Term:
  \{Bk.Term.Var: i => var(c, e, i);
  \{Bk.Term.Ref: k => ref(c, e, k);
  \{Bk.Term.Ann: x => T => Bk.Term.Ann{f(c, e, x), f(c, e, T)};
  \{Bk.Term.Let: q => v => fn => Bk.Term.Let{q, f(c, e, v), f(c, up(1n, e), fn)};
  \{Bk.Term.Typ: q => Bk.Term.Typ{f(c, e, q)};
  \{Bk.Term.Min: a => b => Bk.Term.Min{f(c, e, a), f(c, e, b)};
  \{Bk.Term.All: q => A => B => Bk.Term.All{q, f(c, e, A), f(c, up(1n, e), B)};
  \{Bk.Term.Lam: q => fn => Bk.Term.Lam{q, f(c, up(1n, e), fn)};
  \{Bk.Term.App: q => fn => x => Bk.Term.App{qa(q), f(c, e, fn), f(c, e, x)};
  \{Bk.Term.Sig: q => A => B => Bk.Term.Sig{q, f(c, e, A), f(c, up(1n, e), B)};
  \{Bk.Term.Tup: q => a => b => Bk.Term.Tup{q, f(c, e, a), f(c, e, b)};
  \{Bk.Term.Prj: h => Bk.Term.Prj{f(c, e, h)};
  \{Bk.Term.Enu: ks => Bk.Term.Enu{ks};
  \{Bk.Term.Lab: k => Bk.Term.Lab{k};
  \{Bk.Term.Mat: k => h => m => Bk.Term.Mat{k, f(c, e, h), f(c, e, m)};
  \{Bk.Term.Efq: Bk.Term.Efq{};
  \{Bk.Term.Eql: a => b => T => Bk.Term.Eql{f(c, e, a), f(c, e, b), f(c, e, T)};
  \{Bk.Term.Rfl: Bk.Term.Rfl{};
  \{Bk.Term.Rwt: e0 => P0 => fn => Bk.Term.Rwt{f(c, e, e0), f(c, up(2n, e), P0), f(c, e, fn)}; \{}}}}}}}}}}}}}}}}}}}}

def term.bstep(~C: Data, ~E: Data, ~r: Bool, ~up: Nat -> E -> E, ~bv: C -> E -> Nat -> Bool, ~br: C -> E -> List<&2, Word(8n)> -> Bool, ~P: C -> E -> Bk.Term -> Bool, +c: C, +e: E) -> Bk.Term -> Bool:
  \{Bk.Term.Var: i => bv(c, e, i);
  \{Bk.Term.Ref: k => br(c, e, k);
  \{Bk.Term.Ann: x => T => Bool.and(P(c, e, x), P(c, e, T));
  \{Bk.Term.Let: _ => v => fn => Bool.and(P(c, e, v), P(c, up(1n, e), fn));
  \{Bk.Term.Typ: q => P(c, e, q);
  \{Bk.Term.Min: a => b => Bool.and(P(c, e, a), P(c, e, b));
  \{Bk.Term.All: _ => A => B => Bool.and(P(c, e, A), P(c, up(1n, e), B));
  \{Bk.Term.Lam: _ => fn => P(c, up(1n, e), fn);
  \{Bk.Term.App: _ => fn => x => Bool.and(P(c, e, fn), P(c, e, x));
  \{Bk.Term.Sig: _ => A => B => Bool.and(P(c, e, A), P(c, up(1n, e), B));
  \{Bk.Term.Tup: _ => a => b => Bool.and(P(c, e, a), P(c, e, b));
  \{Bk.Term.Prj: h => P(c, e, h);
  \{Bk.Term.Enu: _ => True{};
  \{Bk.Term.Lab: _ => True{};
  \{Bk.Term.Mat: _ => h => m => Bool.and(P(c, e, h), P(c, e, m));
  \{Bk.Term.Efq: True{};
  \{Bk.Term.Eql: a => b => T => and3(r, P(c, e, a), P(c, e, b), P(c, e, T));
  \{Bk.Term.Rfl: True{};
  \{Bk.Term.Rwt: e0 => P0 => fn => and3(r, P(c, e, e0), P(c, up(2n, e), P0), P(c, e, fn)); \{}}}}}}}}}}}}}}}}}}}}

def eq_wrap(-A: Data, -l: A, -ls: A, -r: A, -rs: A, el: {l == ls : A}, er: {r == rs : A}, h: {ls == rs : A}) -> {l == r : A}:
  %Equal.sym(A, l, ls, el) : {_ == r : A}
  %Equal.sym(A, r, rs, er) : {ls == _ : A}
  h

def cg1(-mk: Bk.Term -> Bk.Term, -a0: Bk.Term, -b0: Bk.Term, e0: {a0 == b0 : Bk.Term}) -> {mk(a0) == mk(b0) : Bk.Term}:
  %e0 : {mk(a0) == mk(_) : Bk.Term}
  {==}

def cg2(-mk: Bk.Term -> Bk.Term -> Bk.Term, -a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}) -> {mk(a0, a1) == mk(b0, b1) : Bk.Term}:
  %e0 : {mk(a0, a1) == mk(_, b1) : Bk.Term}
  %e1 : {mk(a0, a1) == mk(a0, _) : Bk.Term}
  {==}

def cg3(-mk: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, -a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, -a2: Bk.Term, -b2: Bk.Term, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}, e2: {a2 == b2 : Bk.Term}) -> {mk(a0, a1, a2) == mk(b0, b1, b2) : Bk.Term}:
  %e0 : {mk(a0, a1, a2) == mk(_, b1, b2) : Bk.Term}
  %e1 : {mk(a0, a1, a2) == mk(a0, _, b2) : Bk.Term}
  %e2 : {mk(a0, a1, a2) == mk(a0, a1, _) : Bk.Term}
  {==}

def cg_app(-q0: Bk.Quan, -q1: Bk.Quan, -a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term, eq: {q0 == q1 : Bk.Quan}, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}) -> {Bk.Term.App{q0, a0, a1} == Bk.Term.App{q1, b0, b1} : Bk.Term}:
  %eq : {Bk.Term.App{q0, a0, a1} == Bk.Term.App{_, b0, b1} : Bk.Term}
  %e0 : {Bk.Term.App{q0, a0, a1} == Bk.Term.App{q0, _, b1} : Bk.Term}
  %e1 : {Bk.Term.App{q0, a0, a1} == Bk.Term.App{q0, a0, _} : Bk.Term}
  {==}

def bg_at(-gt: Bool, -gst: Bool, e: {gt == gst : Bool}, h: {gt == True{} : Bool}) -> {gst == True{} : Bool}:
  %e : {_ == True{} : Bool}
  h

def bg2(+a: Bool, +b: Bool, -R: Type, +h: {Bool.and(a, b) == True{} : Bool}, f: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> R) -> R:
  f(K.and.l(a, b, h), K.and.r(a, b, h))

def bg3(r: Bool, +a: Bool, +b: Bool, +c: Bool, -R: Type, +h: {and3(r, a, b, c) == True{} : Bool}, f: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> @+hc: {c == True{} : Bool} -> R) -> R:
  match r:
    case False{}:
      +hab = K.and.l(Bool.and(a, b), c, h)
      f(K.and.l(a, b, hab), K.and.r(a, b, hab), K.and.r(Bool.and(a, b), c, h))
    case True{}:
      +hbc = K.and.r(a, Bool.and(b, c), h)
      f(K.and.l(a, Bool.and(b, c), h), K.and.l(b, c, hbc), K.and.r(b, c, hbc))

def and_eq(-a0: Bool, -b0: Bool, -a1: Bool, -b1: Bool, e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}) -> {Bool.and(a0, a1) == Bool.and(b0, b1) : Bool}:
  %e0 : {Bool.and(a0, a1) == Bool.and(_, b1) : Bool}
  %e1 : {Bool.and(a0, a1) == Bool.and(a0, _) : Bool}
  {==}

def and_i(a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def and3_eq(r: Bool, -a0: Bool, -b0: Bool, -a1: Bool, -b1: Bool, -a2: Bool, -b2: Bool, e0: {a0 == b0 : Bool}, e1: {a1 == b1 : Bool}, e2: {a2 == b2 : Bool}) -> {and3(r, a0, a1, a2) == and3(r, b0, b1, b2) : Bool}:
  match r:
    case False{}:
      and_eq(Bool.and(a0, a1), Bool.and(b0, b1), a2, b2, and_eq(a0, b0, a1, b1, e0, e1), e2)
    case True{}:
      and_eq(a0, b0, Bool.and(a1, a2), Bool.and(b1, b2), e0, and_eq(a1, b1, a2, b2, e1, e2))

def and3_i(r: Bool, +a: Bool, +b: Bool, -c: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}, hc: {c == True{} : Bool}) -> {and3(r, a, b, c) == True{} : Bool}:
  match r:
    case False{}:
      and_i(Bool.and(a, b), c, and_i(a, b, ha, hb), hc)
    case True{}:
      and_i(a, Bool.and(b, c), ha, and_i(b, c, hb, hc))

# Master structural Term equality under up to 2 structural Bool guards (pass _ => _ => _ => True{} for unused guards)
def term.hom_eq_g2(
  ~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bk.Term, ~R: C -> E -> Bk.Term -> Bk.Term,
  ~lv: C -> E -> Nat -> Bk.Term, ~rv: C -> E -> Nat -> Bk.Term,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~rr: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~lq: Bk.Quan -> Bk.Quan, ~rq: Bk.Quan -> Bk.Quan,
  ~r1: Bool, ~G1: C -> E -> Bk.Term -> Bool, ~bv1: C -> E -> Nat -> Bool, ~br1: C -> E -> List<&2, Word(8n)> -> Bool,
  ~r2: Bool, ~G2: C -> E -> Bk.Term -> Bool, ~bv2: C -> E -> Nat -> Bool, ~br2: C -> E -> List<&2, Word(8n)> -> Bool,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bk.Term, L(c, e)) == term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e) : Bk.Term -> Bk.Term},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bk.Term, R(c, e)) == term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e) : Bk.Term -> Bk.Term},
  ~eG1: @+c: C -> @+e: E -> {term.def_f(Bool, G1(c, e)) == term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e) : Bk.Term -> Bool},
  ~eG2: @+c: C -> @+e: E -> {term.def_f(Bool, G2(c, e)) == term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e) : Bk.Term -> Bool},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> @+h1: {bv1(c, e, i) == True{} : Bool} -> @+h2: {bv2(c, e, i) == True{} : Bool} -> {lv(c, e, i) == rv(c, e, i) : Bk.Term},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> @+h1: {br1(c, e, k) == True{} : Bool} -> @+h2: {br2(c, e, k) == True{} : Bool} -> {lr(c, e, k) == rr(c, e, k) : Bk.Term},
  ~hq: @+q: Bk.Quan -> {lq(q) == rq(q) : Bk.Quan},
  t: Bk.Term, +c: C, +e: E, +h1: {G1(c, e, t) == True{} : Bool}, +h2: {G2(c, e, t) == True{} : Bool}) -> {L(c, e, t) == R(c, e, t) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Var{i}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Var{i}), R(c, e, Bk.Term.Var{i}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Var{i}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Var{i}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), hv(c, e, i, bg_at(G1(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), bg_at(G2(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2)))
    case Bk.Term.Ref{+k}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Ref{k}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Ref{k}), R(c, e, Bk.Term.Ref{k}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ref{k}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ref{k}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), hr(c, e, k, bg_at(G1(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), bg_at(G2(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2)))
    case Bk.Term.Ann{+a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Ann{a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Ann{a, b}), R(c, e, Bk.Term.Ann{a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ann{a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ann{a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, e, b), {Bk.Term.Ann{L(c, e, a), L(c, e, b)} == Bk.Term.Ann{R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, e, b), {Bk.Term.Ann{L(c, e, a), L(c, e, b)} == Bk.Term.Ann{R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Ann{u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2)))))
    case Bk.Term.Let{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Let{q, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Let{q, a, b}), R(c, e, Bk.Term.Let{q, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, up(1n, e), b), {Bk.Term.Let{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.Let{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, up(1n, e), b), {Bk.Term.Let{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.Let{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Let{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, up(1n, e), q1, q2)))))
    case Bk.Term.Typ{+a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Typ{a}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Typ{a}), R(c, e, Bk.Term.Typ{a}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Typ{a}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Typ{a}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Typ{u}, L(c, e, a), R(c, e, a), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, bg_at(G1(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), bg_at(G2(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2))))
    case Bk.Term.Min{+a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Min{a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Min{a, b}), R(c, e, Bk.Term.Min{a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Min{a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Min{a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, e, b), {Bk.Term.Min{L(c, e, a), L(c, e, b)} == Bk.Term.Min{R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, e, b), {Bk.Term.Min{L(c, e, a), L(c, e, b)} == Bk.Term.Min{R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Min{u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2)))))
    case Bk.Term.All{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.All{q, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.All{q, a, b}), R(c, e, Bk.Term.All{q, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.All{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.All{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, up(1n, e), b), {Bk.Term.All{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.All{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, up(1n, e), b), {Bk.Term.All{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.All{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.All{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, up(1n, e), q1, q2)))))
    case Bk.Term.Lam{+q, +a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Lam{q, a}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Lam{q, a}), R(c, e, Bk.Term.Lam{q, a}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lam{q, a}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lam{q, a}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Lam{q, u}, L(c, up(1n, e), a), R(c, up(1n, e), a), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, up(1n, e), bg_at(G1(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), bg_at(G2(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2))))
    case Bk.Term.App{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.App{q, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.App{q, a, b}), R(c, e, Bk.Term.App{q, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.App{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.App{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, e, b), {Bk.Term.App{lq(q), L(c, e, a), L(c, e, b)} == Bk.Term.App{rq(q), R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, e, b), {Bk.Term.App{lq(q), L(c, e, a), L(c, e, b)} == Bk.Term.App{rq(q), R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg_app(lq(q), rq(q), L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), hq(q), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2)))))
    case Bk.Term.Sig{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Sig{q, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Sig{q, a, b}), R(c, e, Bk.Term.Sig{q, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, up(1n, e), b), {Bk.Term.Sig{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.Sig{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, up(1n, e), b), {Bk.Term.Sig{q, L(c, e, a), L(c, up(1n, e), b)} == Bk.Term.Sig{q, R(c, e, a), R(c, up(1n, e), b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Sig{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, up(1n, e), q1, q2)))))
    case Bk.Term.Tup{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Tup{q, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Tup{q, a, b}), R(c, e, Bk.Term.Tup{q, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, e, b), {Bk.Term.Tup{q, L(c, e, a), L(c, e, b)} == Bk.Term.Tup{q, R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, e, b), {Bk.Term.Tup{q, L(c, e, a), L(c, e, b)} == Bk.Term.Tup{q, R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Tup{q, u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2)))))
    case Bk.Term.Prj{+a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Prj{a}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Prj{a}), R(c, e, Bk.Term.Prj{a}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Prj{a}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Prj{a}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Prj{u}, L(c, e, a), R(c, e, a), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, bg_at(G1(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), bg_at(G2(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2))))
    case Bk.Term.Enu{+ks}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Enu{ks}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Enu{ks}), R(c, e, Bk.Term.Enu{ks}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Enu{ks}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Enu{ks}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Enu{ks}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Lab{+k}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Lab{k}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Lab{k}), R(c, e, Bk.Term.Lab{k}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Lab{k}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lab{k}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lab{k}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Mat{+k, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Mat{k, a, b}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Mat{k, a, b}), R(c, e, Bk.Term.Mat{k, a, b}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg2(G1(c, e, a), G1(c, e, b), {Bk.Term.Mat{k, L(c, e, a), L(c, e, b)} == Bk.Term.Mat{k, R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => bg2(G2(c, e, a), G2(c, e, b), {Bk.Term.Mat{k, L(c, e, a), L(c, e, b)} == Bk.Term.Mat{k, R(c, e, a), R(c, e, b)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => cg2(u => v => Bk.Term.Mat{k, u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2)))))
    case Bk.Term.Efq{}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Efq{}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Efq{}), R(c, e, Bk.Term.Efq{}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Efq{}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Efq{}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Efq{}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Eql{+a, +b, +c0}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Eql{a, b, c0}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Eql{a, b, c0}), R(c, e, Bk.Term.Eql{a, b, c0}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg3(r1, G1(c, e, a), G1(c, e, b), G1(c, e, c0), {Bk.Term.Eql{L(c, e, a), L(c, e, b), L(c, e, c0)} == Bk.Term.Eql{R(c, e, a), R(c, e, b), R(c, e, c0)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => +r1a => bg3(r2, G2(c, e, a), G2(c, e, b), G2(c, e, c0), {Bk.Term.Eql{L(c, e, a), L(c, e, b), L(c, e, c0)} == Bk.Term.Eql{R(c, e, a), R(c, e, b), R(c, e, c0)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => +r2a => cg3(u => v => w => Bk.Term.Eql{u, v, w}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), L(c, e, c0), R(c, e, c0), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, e, q1, q2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, c0, c, e, r1a, r2a)))))
    case Bk.Term.Rfl{}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Rfl{}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Rfl{}), R(c, e, Bk.Term.Rfl{}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Rfl{}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rfl{}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rfl{}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Rwt{+a, +b, +c0}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Rwt{a, b, c0}), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e)(Bk.Term.Rwt{a, b, c0}), R(c, e, Bk.Term.Rwt{a, b, c0}), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bk.Term, L(c, e)), term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bk.Term, R(c, e)), term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e), eR(c, e)), bg3(r1, G1(c, e, a), G1(c, up(2n, e), b), G1(c, e, c0), {Bk.Term.Rwt{L(c, e, a), L(c, up(2n, e), b), L(c, e, c0)} == Bk.Term.Rwt{R(c, e, a), R(c, up(2n, e), b), R(c, e, c0)} : Bk.Term}, bg_at(G1(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, G1(c, e)), term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e), eG1(c, e)), h1), +p1 => +q1 => +r1a => bg3(r2, G2(c, e, a), G2(c, up(2n, e), b), G2(c, e, c0), {Bk.Term.Rwt{L(c, e, a), L(c, up(2n, e), b), L(c, e, c0)} == Bk.Term.Rwt{R(c, e, a), R(c, up(2n, e), b), R(c, e, c0)} : Bk.Term}, bg_at(G2(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, G2(c, e)), term.bstep(~C, ~E, ~r2, ~up, ~bv2, ~br2, ~G2, c, e), eG2(c, e)), h2), +p2 => +q2 => +r2a => cg3(u => v => w => Bk.Term.Rwt{u, v, w}, L(c, e, a), R(c, e, a), L(c, up(2n, e), b), R(c, up(2n, e), b), L(c, e, c0), R(c, e, c0), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, a, c, e, p1, p2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, b, c, up(2n, e), q1, q2), term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~r1, ~G1, ~bv1, ~br1, ~r2, ~G2, ~bv2, ~br2, ~eL, ~eR, ~eG1, ~eG2, ~hv, ~hr, ~hq, c0, c, e, r1a, r2a)))))

def term.hom_eq_g(
  ~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bk.Term, ~R: C -> E -> Bk.Term -> Bk.Term,
  ~lv: C -> E -> Nat -> Bk.Term, ~rv: C -> E -> Nat -> Bk.Term,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~rr: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~r1: Bool, ~G1: C -> E -> Bk.Term -> Bool, ~bv1: C -> E -> Nat -> Bool, ~br1: C -> E -> List<&2, Word(8n)> -> Bool,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bk.Term, L(c, e)) == term.step(~C, ~E, ~up, ~lv, ~lr, ~(q => q), ~L, c, e) : Bk.Term -> Bk.Term},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bk.Term, R(c, e)) == term.step(~C, ~E, ~up, ~rv, ~rr, ~(q => q), ~R, c, e) : Bk.Term -> Bk.Term},
  ~eG1: @+c: C -> @+e: E -> {term.def_f(Bool, G1(c, e)) == term.bstep(~C, ~E, ~r1, ~up, ~bv1, ~br1, ~G1, c, e) : Bk.Term -> Bool},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> @+h1: {bv1(c, e, i) == True{} : Bool} -> {lv(c, e, i) == rv(c, e, i) : Bk.Term},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> @+h1: {br1(c, e, k) == True{} : Bool} -> {lr(c, e, k) == rr(c, e, k) : Bk.Term},
  t: Bk.Term, +c: C, +e: E, +h1: {G1(c, e, t) == True{} : Bool}) -> {L(c, e, t) == R(c, e, t) : Bk.Term}:
  term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~(q => q), ~(q => q), ~r1, ~G1, ~bv1, ~br1, ~False{}, ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~eL, ~eR, ~eG1, ~(_ => _ => {==}), ~(c0 => e0 => i => h0 => _ => hv(c0, e0, i, h0)), ~(c0 => e0 => k => h0 => _ => hr(c0, e0, k, h0)), ~(_ => {==}), t, c, e, h1, {==})

def term.hom_eq_q(
  ~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bk.Term, ~R: C -> E -> Bk.Term -> Bk.Term,
  ~lv: C -> E -> Nat -> Bk.Term, ~rv: C -> E -> Nat -> Bk.Term,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~rr: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~lq: Bk.Quan -> Bk.Quan, ~rq: Bk.Quan -> Bk.Quan,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bk.Term, L(c, e)) == term.step(~C, ~E, ~up, ~lv, ~lr, ~lq, ~L, c, e) : Bk.Term -> Bk.Term},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bk.Term, R(c, e)) == term.step(~C, ~E, ~up, ~rv, ~rr, ~rq, ~R, c, e) : Bk.Term -> Bk.Term},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> {lv(c, e, i) == rv(c, e, i) : Bk.Term},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> {lr(c, e, k) == rr(c, e, k) : Bk.Term},
  ~hq: @+q: Bk.Quan -> {lq(q) == rq(q) : Bk.Quan},
  t: Bk.Term, +c: C, +e: E) -> {L(c, e, t) == R(c, e, t) : Bk.Term}:
  term.hom_eq_g2(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lq, ~rq, ~False{}, ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~False{}, ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}), ~(_ => _ => _ => True{}),
    ~eL, ~eR, ~(_ => _ => {==}), ~(_ => _ => {==}), ~(c0 => e0 => i => _ => _ => hv(c0, e0, i)), ~(c0 => e0 => k => _ => _ => hr(c0, e0, k)), ~hq, t, c, e, {==}, {==})

def term.hom_eq(
  ~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bk.Term, ~R: C -> E -> Bk.Term -> Bk.Term,
  ~lv: C -> E -> Nat -> Bk.Term, ~rv: C -> E -> Nat -> Bk.Term,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~rr: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bk.Term, L(c, e)) == term.step(~C, ~E, ~up, ~lv, ~lr, ~(q => q), ~L, c, e) : Bk.Term -> Bk.Term},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bk.Term, R(c, e)) == term.step(~C, ~E, ~up, ~rv, ~rr, ~(q => q), ~R, c, e) : Bk.Term -> Bk.Term},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> {lv(c, e, i) == rv(c, e, i) : Bk.Term},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> {lr(c, e, k) == rr(c, e, k) : Bk.Term},
  t: Bk.Term, +c: C, +e: E) -> {L(c, e, t) == R(c, e, t) : Bk.Term}:
  term.hom_eq_q(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~(q => q), ~(q => q), ~eL, ~eR, ~hv, ~hr, ~(_ => {==}), t, c, e)

def term.bool_eq(
  ~C: Data, ~E: Data, ~r: Bool, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bool, ~R: C -> E -> Bk.Term -> Bool,
  ~lv: C -> E -> Nat -> Bool, ~rv: C -> E -> Nat -> Bool,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bool, ~rr: C -> E -> List<&2, Word(8n)> -> Bool,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bool, L(c, e)) == term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e) : Bk.Term -> Bool},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bool, R(c, e)) == term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e) : Bk.Term -> Bool},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> {lv(c, e, i) == rv(c, e, i) : Bool},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> {lr(c, e, k) == rr(c, e, k) : Bool},
  t: Bk.Term, +c: C, +e: E) -> {L(c, e, t) == R(c, e, t) : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      eq_wrap(Bool, L(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Var{i}), R(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), hv(c, e, i))
    case Bk.Term.Ref{+k}:
      eq_wrap(Bool, L(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Ref{k}), R(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), hr(c, e, k))
    case Bk.Term.Ann{+a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Ann{a, b}), R(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e)))
    case Bk.Term.Let{+q, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Let{q, a, b}), R(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, up(1n, e))))
    case Bk.Term.Typ{+a}:
      eq_wrap(Bool, L(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Typ{a}), R(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e))
    case Bk.Term.Min{+a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Min{a, b}), R(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e)))
    case Bk.Term.All{+q, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.All{q, a, b}), R(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, up(1n, e))))
    case Bk.Term.Lam{+q, +a}:
      eq_wrap(Bool, L(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Lam{q, a}), R(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, up(1n, e)))
    case Bk.Term.App{+q, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.App{q, a, b}), R(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e)))
    case Bk.Term.Sig{+q, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Sig{q, a, b}), R(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, up(1n, e))))
    case Bk.Term.Tup{+q, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Tup{q, a, b}), R(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e)))
    case Bk.Term.Prj{+a}:
      eq_wrap(Bool, L(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Prj{a}), R(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e))
    case Bk.Term.Enu{+ks}:
      eq_wrap(Bool, L(c, e, Bk.Term.Enu{ks}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Enu{ks}), R(c, e, Bk.Term.Enu{ks}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Enu{ks}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Enu{ks}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Enu{ks}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Lab{+k}:
      eq_wrap(Bool, L(c, e, Bk.Term.Lab{k}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Lab{k}), R(c, e, Bk.Term.Lab{k}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Lab{k}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lab{k}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lab{k}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Mat{+k, +a, +b}:
      eq_wrap(Bool, L(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Mat{k, a, b}), R(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and_eq(L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e)))
    case Bk.Term.Efq{}:
      eq_wrap(Bool, L(c, e, Bk.Term.Efq{}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Efq{}), R(c, e, Bk.Term.Efq{}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Efq{}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Efq{}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Efq{}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Eql{+a, +b, +c0}:
      eq_wrap(Bool, L(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Eql{a, b, c0}), R(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and3_eq(r, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), L(c, e, c0), R(c, e, c0), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, c0, c, e)))
    case Bk.Term.Rfl{}:
      eq_wrap(Bool, L(c, e, Bk.Term.Rfl{}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Rfl{}), R(c, e, Bk.Term.Rfl{}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Rfl{}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rfl{}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rfl{}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Rwt{+a, +b, +c0}:
      eq_wrap(Bool, L(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e)(Bk.Term.Rwt{a, b, c0}), R(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, L(c, e)), term.bstep(~C, ~E, ~r, ~up, ~lv, ~lr, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, R(c, e)), term.bstep(~C, ~E, ~r, ~up, ~rv, ~rr, ~R, c, e), eR(c, e)), and3_eq(r, L(c, e, a), R(c, e, a), L(c, up(2n, e), b), R(c, up(2n, e), b), L(c, e, c0), R(c, e, c0), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, a, c, e), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, b, c, up(2n, e)), term.bool_eq(~C, ~E, ~r, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~eL, ~eR, ~hv, ~hr, c0, c, e)))

def term.bool_imp(
  ~C: Data, ~W: C -> Data, ~E: Data, ~rp: Bool, ~rq: Bool, ~up: Nat -> E -> E,
  ~P: C -> E -> Bk.Term -> Bool, ~Q: C -> E -> Bk.Term -> Bool,
  ~pv: C -> E -> Nat -> Bool, ~qv: C -> E -> Nat -> Bool,
  ~pr: C -> E -> List<&2, Word(8n)> -> Bool, ~qr: C -> E -> List<&2, Word(8n)> -> Bool,
  ~eP: @+c: C -> @+e: E -> {term.def_f(Bool, P(c, e)) == term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e) : Bk.Term -> Bool},
  ~eQ: @+c: C -> @+e: E -> {term.def_f(Bool, Q(c, e)) == term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e) : Bk.Term -> Bool},
  ~hv: @+c: C -> @+w: W(c) -> @+e: E -> @+i: Nat -> @+h: {pv(c, e, i) == True{} : Bool} -> {qv(c, e, i) == True{} : Bool},
  ~hr: @+c: C -> @+w: W(c) -> @+e: E -> @+k: List<&2, Word(8n)> -> @+h: {pr(c, e, k) == True{} : Bool} -> {qr(c, e, k) == True{} : Bool},
  t: Bk.Term, +c: C, +w: W(c), +e: E, +h: {P(c, e, t) == True{} : Bool}) -> {Q(c, e, t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Var{i}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, hv(c, w, e, i, bg_at(P(c, e, Bk.Term.Var{i}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Var{i}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h)))
    case Bk.Term.Ref{+k}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Ref{k}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, hr(c, w, e, k, bg_at(P(c, e, Bk.Term.Ref{k}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ref{k}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h)))
    case Bk.Term.Ann{+a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Ann{a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, e, b), {Bool.and(Q(c, e, a), Q(c, e, b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Ann{a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Ann{a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, e, b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb))))
    case Bk.Term.Let{+q, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Let{q, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, up(1n, e), b), {Bool.and(Q(c, e, a), Q(c, up(1n, e), b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Let{q, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, up(1n, e), b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, up(1n, e), hb))))
    case Bk.Term.Typ{+a}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Typ{a}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, bg_at(P(c, e, Bk.Term.Typ{a}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Typ{a}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h)))
    case Bk.Term.Min{+a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Min{a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, e, b), {Bool.and(Q(c, e, a), Q(c, e, b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Min{a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Min{a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, e, b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb))))
    case Bk.Term.All{+q, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.All{q, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, up(1n, e), b), {Bool.and(Q(c, e, a), Q(c, up(1n, e), b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.All{q, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.All{q, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, up(1n, e), b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, up(1n, e), hb))))
    case Bk.Term.Lam{+q, +a}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Lam{q, a}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, up(1n, e), bg_at(P(c, e, Bk.Term.Lam{q, a}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lam{q, a}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h)))
    case Bk.Term.App{+q, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.App{q, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, e, b), {Bool.and(Q(c, e, a), Q(c, e, b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.App{q, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.App{q, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, e, b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb))))
    case Bk.Term.Sig{+q, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Sig{q, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, up(1n, e), b), {Bool.and(Q(c, e, a), Q(c, up(1n, e), b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Sig{q, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, up(1n, e), b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, up(1n, e), hb))))
    case Bk.Term.Tup{+q, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Tup{q, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, e, b), {Bool.and(Q(c, e, a), Q(c, e, b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Tup{q, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, e, b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb))))
    case Bk.Term.Prj{+a}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Prj{a}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, bg_at(P(c, e, Bk.Term.Prj{a}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Prj{a}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h)))
    case Bk.Term.Enu{+ks}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Enu{ks}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Enu{ks}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Enu{ks}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, {==})
    case Bk.Term.Lab{+k}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Lab{k}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Lab{k}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Lab{k}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, {==})
    case Bk.Term.Mat{+k, +a, +b}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Mat{k, a, b}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg2(P(c, e, a), P(c, e, b), {Bool.and(Q(c, e, a), Q(c, e, b)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Mat{k, a, b}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => and_i(Q(c, e, a), Q(c, e, b), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb))))
    case Bk.Term.Efq{}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Efq{}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Efq{}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Efq{}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, {==})
    case Bk.Term.Eql{+a, +b, +c0}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Eql{a, b, c0}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg3(rp, P(c, e, a), P(c, e, b), P(c, e, c0), {and3(rq, Q(c, e, a), Q(c, e, b), Q(c, e, c0)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Eql{a, b, c0}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => +hc => and3_i(rq, Q(c, e, a), Q(c, e, b), Q(c, e, c0), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, e, hb), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, c0, c, w, e, hc))))
    case Bk.Term.Rfl{}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Rfl{}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Rfl{}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rfl{}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, {==})
    case Bk.Term.Rwt{+a, +b, +c0}:
      eq_wrap(Bool, Q(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e)(Bk.Term.Rwt{a, b, c0}), True{}, True{}, Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, Q(c, e)), term.bstep(~C, ~E, ~rq, ~up, ~qv, ~qr, ~Q, c, e), eQ(c, e)), {==}, bg3(rp, P(c, e, a), P(c, up(2n, e), b), P(c, e, c0), {and3(rq, Q(c, e, a), Q(c, up(2n, e), b), Q(c, e, c0)) == True{} : Bool}, bg_at(P(c, e, Bk.Term.Rwt{a, b, c0}), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bool, Bool, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bool, P(c, e)), term.bstep(~C, ~E, ~rp, ~up, ~pv, ~pr, ~P, c, e), eP(c, e)), h), +ha => +hb => +hc => and3_i(rq, Q(c, e, a), Q(c, up(2n, e), b), Q(c, e, c0), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, a, c, w, e, ha), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, b, c, w, up(2n, e), hb), term.bool_imp(~C, ~W, ~E, ~rp, ~rq, ~up, ~P, ~Q, ~pv, ~qv, ~pr, ~qr, ~eP, ~eQ, ~hv, ~hr, c0, c, w, e, hc))))

# 5-hit case-tree walk dispatch on Bk.Term (hits: Lam, App, Prj, Mat, Efq; else default d)
# ----------------------------------------------------------------------------------------

def term.mask_walk(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => f(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => f(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => f(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => f(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => f(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => f(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => f(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => d(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => d(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => f(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => f(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => d(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => f(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => f(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => d(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: d(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => f(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: f(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => f(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def walk_def(-R: Type, +t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)), e: {f(t) == d(t) : R}) -> G(t, f(t)):
  %Equal.sym(R, f(t), d(t), e) : G(t, _)
  hd(t)

def term.at.walk(-R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_walk(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  hlam: @+q: Bk.Quan -> @+fn: Bk.Term -> G(Bk.Term.Lam{q, fn}, f(Bk.Term.Lam{q, fn})),
  happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  hprj: @+h: Bk.Term -> G(Bk.Term.Prj{h}, f(Bk.Term.Prj{h})),
  hmat: @+k: List<&2, Word(8n)> -> @+h: Bk.Term -> @+m: Bk.Term -> G(Bk.Term.Mat{k, h, m}, f(Bk.Term.Mat{k, h, m})),
  hefq: G(Bk.Term.Efq{}, f(Bk.Term.Efq{}))) -> G(t, f(t)):
  match t:
    case Bk.Term.Lam{+q, +fn}:
      hlam(q, fn)
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x)
    case Bk.Term.Prj{+h}:
      hprj(h)
    case Bk.Term.Mat{+k, +h, +m}:
      hmat(k, h, m)
    case Bk.Term.Efq{}:
      hefq
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}:
      walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))

# 3-hit redex dispatch on Bk.Term (hits: Lam, Prj, Mat; else default d)
# ---------------------------------------------------------------------

def term.mask_redex(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => f(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => f(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => f(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => f(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => f(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => f(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => f(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => d(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => f(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => f(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => f(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => d(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => f(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => f(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => d(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: f(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => f(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: f(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => f(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def term.at.redex(-R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_redex(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  hlam: @+q: Bk.Quan -> @+fn: Bk.Term -> G(Bk.Term.Lam{q, fn}, f(Bk.Term.Lam{q, fn})),
  hprj: @+h: Bk.Term -> G(Bk.Term.Prj{h}, f(Bk.Term.Prj{h})),
  hmat: @+k: List<&2, Word(8n)> -> @+h: Bk.Term -> @+m: Bk.Term -> G(Bk.Term.Mat{k, h, m}, f(Bk.Term.Mat{k, h, m}))) -> G(t, f(t)):
  match t:
    case Bk.Term.Lam{+q, +fn}:
      hlam(q, fn)
    case Bk.Term.Prj{+h}:
      hprj(h)
    case Bk.Term.Mat{+k, +h, +m}:
      hmat(k, h, m)
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.App{+q, +fn, +x}:
      walk_def(R, Bk.Term.App{q, fn, x}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}:
      walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_redex(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_redex(R, f, d), term.def_f(R, d), e))

# 8-hit step/non-former dispatch on Bk.Term (hits: Var, Ref, Ann, Let, Min, App, Tup, Rwt; else default d)
# --------------------------------------------------------------------------------------------------------

def term.mask_step(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => d(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => d(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => d(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => d(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => f(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => d(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => f(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => f(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => d(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => f(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => d(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => f(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => f(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => f(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => f(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: f(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => f(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: f(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => d(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def term.at.step(-R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_step(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  hvar: @+i: Nat -> G(Bk.Term.Var{i}, f(Bk.Term.Var{i})),
  href: @+k: List<&2, Word(8n)> -> G(Bk.Term.Ref{k}, f(Bk.Term.Ref{k})),
  hann: @+x: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Ann{x, T}, f(Bk.Term.Ann{x, T})),
  hlet: @+q: Bk.Quan -> @+v: Bk.Term -> @+fn: Bk.Term -> G(Bk.Term.Let{q, v, fn}, f(Bk.Term.Let{q, v, fn})),
  hmin: @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Min{a, b}, f(Bk.Term.Min{a, b})),
  happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  htup: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b})),
  hrwt: @+e0: Bk.Term -> @+P0: Bk.Term -> @+fn: Bk.Term -> G(Bk.Term.Rwt{e0, P0, fn}, f(Bk.Term.Rwt{e0, P0, fn}))) -> G(t, f(t)):
  match t:
    case Bk.Term.Var{+i}:
      hvar(i)
    case Bk.Term.Ref{+k}:
      href(k)
    case Bk.Term.Ann{+x, +T}:
      hann(x, T)
    case Bk.Term.Let{+q, +v, +fn}:
      hlet(q, v, fn)
    case Bk.Term.Min{+a, +b}:
      hmin(a, b)
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x)
    case Bk.Term.Tup{+q, +a, +b}:
      htup(q, a, b)
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      hrwt(e0, P0, fn)
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}:
      walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}:
      walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}:
      walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_step(R, f, d), term.def_f(R, d), e))

# Inductive Bk.Term dispatch combinators (structural recursion on hit children, default hd elsewhere)
# ---------------------------------------------------------------------------------------------------

def term.app_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_f(8n, R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> @ih: G(fn, f(fn)) -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x, term.app_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~happ, fn))
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}:
      walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}:
      walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}:
      walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}:
      walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_f(8n, R, f, d), term.def_f(R, d), e))

def term.tup_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_f(10n, R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~htup: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: G(a, f(a)) -> @ihb: G(b, f(b)) -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      htup(q, a, b, term.tup_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~htup, a), term.tup_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~htup, b))
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}:
      walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.App{+q, +fn, +x}:
      walk_def(R, Bk.Term.App{q, fn, x}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}:
      walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}:
      walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_f(10n, R, f, d), term.def_f(R, d), e))

def term.mask_vals(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => f(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => d(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => f(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => f(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => f(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => f(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => f(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => f(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => d(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => f(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => d(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => f(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => f(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => f(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => f(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: f(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => f(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: f(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => f(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def term.vals_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_vals(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~href: @+k: List<&2, Word(8n)> -> G(Bk.Term.Ref{k}, f(Bk.Term.Ref{k})),
  ~happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> @ihf: G(fn, f(fn)) -> @ihx: G(x, f(x)) -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  ~htup: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: G(a, f(a)) -> @ihb: G(b, f(b)) -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Ref{+k}:
      href(k)
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x, term.vals_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~href, ~happ, ~htup, fn), term.vals_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~href, ~happ, ~htup, x))
    case Bk.Term.Tup{+q, +a, +b}:
      htup(q, a, b, term.vals_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~href, ~happ, ~htup, a), term.vals_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~href, ~happ, ~htup, b))
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}:
      walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}:
      walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}:
      walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_vals(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_vals(R, f, d), term.def_f(R, d), e))

def term.walk_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_walk(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~hlam: @+q: Bk.Quan -> @+fn: Bk.Term -> @ih: G(fn, f(fn)) -> G(Bk.Term.Lam{q, fn}, f(Bk.Term.Lam{q, fn})),
  ~happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> @ih: G(fn, f(fn)) -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  ~hprj: @+h: Bk.Term -> @ih: G(h, f(h)) -> G(Bk.Term.Prj{h}, f(Bk.Term.Prj{h})),
  ~hmat: @+k: List<&2, Word(8n)> -> @+h: Bk.Term -> @+m: Bk.Term -> @ihh: G(h, f(h)) -> @ihm: G(m, f(m)) -> G(Bk.Term.Mat{k, h, m}, f(Bk.Term.Mat{k, h, m})),
  ~hefq: G(Bk.Term.Efq{}, f(Bk.Term.Efq{})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Lam{+q, +fn}:
      hlam(q, fn, term.walk_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, fn))
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x, term.walk_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, fn))
    case Bk.Term.Prj{+h}:
      hprj(h, term.walk_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, h))
    case Bk.Term.Mat{+k, +h, +m}:
      hmat(k, h, m, term.walk_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, h), term.walk_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, m))
    case Bk.Term.Efq{}:
      hefq
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}:
      walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))

def term.walk_ind2(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_walk(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~hlam: @+q: Bk.Quan -> @+fn: Bk.Term -> @ih: G(fn, f(fn)) -> G(Bk.Term.Lam{q, fn}, f(Bk.Term.Lam{q, fn})),
  ~happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> @ih1: G(fn, f(fn)) -> @ih2: G(fn, f(fn)) -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  ~hprj: @+h: Bk.Term -> @ih1: G(h, f(h)) -> @ih2: G(h, f(h)) -> G(Bk.Term.Prj{h}, f(Bk.Term.Prj{h})),
  ~hmat: @+k: List<&2, Word(8n)> -> @+h: Bk.Term -> @+m: Bk.Term -> @ihh: G(h, f(h)) -> @ihm: G(m, f(m)) -> G(Bk.Term.Mat{k, h, m}, f(Bk.Term.Mat{k, h, m})),
  ~hefq: G(Bk.Term.Efq{}, f(Bk.Term.Efq{})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Lam{+q, +fn}:
      hlam(q, fn, term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, fn))
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x, term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, fn), term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, fn))
    case Bk.Term.Prj{+h}:
      hprj(h, term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, h), term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, h))
    case Bk.Term.Mat{+k, +h, +m}:
      hmat(k, h, m, term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, h), term.walk_ind2(~R, ~f, ~d, ~G, ~hd, ~e, ~hlam, ~happ, ~hprj, ~hmat, ~hefq, m))
    case Bk.Term.Efq{}:
      hefq
    case Bk.Term.Var{+i}:
      walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}:
      walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}:
      walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}:
      walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}:
      walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}:
      walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_walk(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_walk(R, f, d), term.def_f(R, d), e))

def term.step_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_step(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~hvar: @+i: Nat -> G(Bk.Term.Var{i}, f(Bk.Term.Var{i})),
  ~href: @+k: List<&2, Word(8n)> -> G(Bk.Term.Ref{k}, f(Bk.Term.Ref{k})),
  ~hann: @+x: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Ann{x, T}, f(Bk.Term.Ann{x, T})),
  ~hlet: @+q: Bk.Quan -> @+v: Bk.Term -> @+fn: Bk.Term -> @ihv: G(v, f(v)) -> G(Bk.Term.Let{q, v, fn}, f(Bk.Term.Let{q, v, fn})),
  ~hmin: @+a: Bk.Term -> @+b: Bk.Term -> @iha: G(a, f(a)) -> @ihb: G(b, f(b)) -> G(Bk.Term.Min{a, b}, f(Bk.Term.Min{a, b})),
  ~happ: @+q: Bk.Quan -> @+fn: Bk.Term -> @+x: Bk.Term -> @ihf: G(fn, f(fn)) -> @ihx: G(x, f(x)) -> G(Bk.Term.App{q, fn, x}, f(Bk.Term.App{q, fn, x})),
  ~htup: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: G(a, f(a)) -> @ihb: G(b, f(b)) -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b})),
  ~hrwt: @+e0: Bk.Term -> @+P0: Bk.Term -> @+fn: Bk.Term -> @ihe: G(e0, f(e0)) -> G(Bk.Term.Rwt{e0, P0, fn}, f(Bk.Term.Rwt{e0, P0, fn})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Var{+i}:
      hvar(i)
    case Bk.Term.Ref{+k}:
      href(k)
    case Bk.Term.Ann{+x, +T}:
      hann(x, T)
    case Bk.Term.Let{+q, +v, +fn}:
      hlet(q, v, fn, term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, v))
    case Bk.Term.Min{+a, +b}:
      hmin(a, b, term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, a), term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, b))
    case Bk.Term.App{+q, +fn, +x}:
      happ(q, fn, x, term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, fn), term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, x))
    case Bk.Term.Tup{+q, +a, +b}:
      htup(q, a, b, term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, a), term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, b))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      hrwt(e0, P0, fn, term.step_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~hvar, ~href, ~hann, ~hlet, ~hmin, ~happ, ~htup, ~hrwt, e0))
    case Bk.Term.Typ{+q}:
      walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}:
      walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}:
      walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}:
      walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}:
      walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}:
      walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}:
      walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}:
      walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}:
      walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}:
      walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_step(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}:
      walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_step(R, f, d), term.def_f(R, d), e))

# 5-hit type-former dispatch on Bk.Term (hits: Typ, All, Sig, Enu, Eql; else default d)
# -------------------------------------------------------------------------------------

def term.mask_type(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => f(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => f(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => f(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => f(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => d(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => f(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => d(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => f(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => f(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => d(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => f(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => f(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => d(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => f(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => f(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: f(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => d(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: f(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => f(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def term.at.type(-R: Type, t: Bk.Term, -f: Bk.Term -> R, -d: Bk.Term -> R, -G: Bk.Term -> R -> Type,
  hd: @+x: Bk.Term -> G(x, d(x)),
  e: {term.mask_type(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  htyp: @+q: Bk.Term -> G(Bk.Term.Typ{q}, f(Bk.Term.Typ{q})),
  hall: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> G(Bk.Term.All{q, A, B}, f(Bk.Term.All{q, A, B})),
  hsig: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> G(Bk.Term.Sig{q, A, B}, f(Bk.Term.Sig{q, A, B})),
  henu: @+ks: List<&2, List<&2, Word(8n)>> -> G(Bk.Term.Enu{ks}, f(Bk.Term.Enu{ks})),
  heql: @+a: Bk.Term -> @+b: Bk.Term -> @+T: Bk.Term -> G(Bk.Term.Eql{a, b, T}, f(Bk.Term.Eql{a, b, T}))) -> G(t, f(t)):
  match t:
    case Bk.Term.Typ{+q}: htyp(q)
    case Bk.Term.All{+q, +A, +B}: hall(q, A, B)
    case Bk.Term.Sig{+q, +A, +B}: hsig(q, A, B)
    case Bk.Term.Enu{+ks}: henu(ks)
    case Bk.Term.Eql{+a, +b, +T}: heql(a, b, T)
    case Bk.Term.Var{+i}: walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}: walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}: walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}: walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}: walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}: walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.App{+q, +fn, +x}: walk_def(R, Bk.Term.App{q, fn, x}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Tup{+q, +a, +b}: walk_def(R, Bk.Term.Tup{q, a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Tup{q, a, b}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}: walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lab{+k}: walk_def(R, Bk.Term.Lab{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lab{k}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}: walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}: walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rfl{}: walk_def(R, Bk.Term.Rfl{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rfl{}), term.mask_type(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}: walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_type(R, f, d), term.def_f(R, d), e))

# 3-hit data induction on Bk.Term (hits: Tup recursive, Lab, Rfl; else default d)
# -------------------------------------------------------------------------------

def term.mask_data(-R: Type, f: Bk.Term -> R, d: Bk.Term -> R) -> Bk.Term -> R:
  \{Bk.Term.Var: i => f(Bk.Term.Var{i});
  \{Bk.Term.Ref: k => f(Bk.Term.Ref{k});
  \{Bk.Term.Ann: x => T => f(Bk.Term.Ann{x, T});
  \{Bk.Term.Let: q => v => fn => f(Bk.Term.Let{q, v, fn});
  \{Bk.Term.Typ: q => f(Bk.Term.Typ{q});
  \{Bk.Term.Min: a => b => f(Bk.Term.Min{a, b});
  \{Bk.Term.All: q => A => B => f(Bk.Term.All{q, A, B});
  \{Bk.Term.Lam: q => fn => f(Bk.Term.Lam{q, fn});
  \{Bk.Term.App: q => fn => x => f(Bk.Term.App{q, fn, x});
  \{Bk.Term.Sig: q => A => B => f(Bk.Term.Sig{q, A, B});
  \{Bk.Term.Tup: q => a => b => d(Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: h => f(Bk.Term.Prj{h});
  \{Bk.Term.Enu: ks => f(Bk.Term.Enu{ks});
  \{Bk.Term.Lab: k => d(Bk.Term.Lab{k});
  \{Bk.Term.Mat: k => h => m => f(Bk.Term.Mat{k, h, m});
  \{Bk.Term.Efq: f(Bk.Term.Efq{});
  \{Bk.Term.Eql: a => b => T => f(Bk.Term.Eql{a, b, T});
  \{Bk.Term.Rfl: d(Bk.Term.Rfl{});
  \{Bk.Term.Rwt: e => P0 => fn => f(Bk.Term.Rwt{e, P0, fn}); \{}}}}}}}}}}}}}}}}}}}}

def term.data_ind(
  ~R: Type, ~f: Bk.Term -> R, ~d: Bk.Term -> R, ~G: Bk.Term -> R -> Type,
  ~hd: @+u: Bk.Term -> G(u, d(u)),
  ~e: {term.mask_data(R, f, d) == term.def_f(R, d) : Bk.Term -> R},
  ~htup: @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: G(a, f(a)) -> @ihb: G(b, f(b)) -> G(Bk.Term.Tup{q, a, b}, f(Bk.Term.Tup{q, a, b})),
  ~hlab: @+k: List<&2, Word(8n)> -> G(Bk.Term.Lab{k}, f(Bk.Term.Lab{k})),
  ~hrfl: G(Bk.Term.Rfl{}, f(Bk.Term.Rfl{})),
  t: Bk.Term) -> G(t, f(t)):
  match t:
    case Bk.Term.Tup{+q, +a, +b}: htup(q, a, b, term.data_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~htup, ~hlab, ~hrfl, a), term.data_ind(~R, ~f, ~d, ~G, ~hd, ~e, ~htup, ~hlab, ~hrfl, b))
    case Bk.Term.Lab{+k}: hlab(k)
    case Bk.Term.Rfl{}: hrfl
    case Bk.Term.Var{+i}: walk_def(R, Bk.Term.Var{i}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Var{i}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ref{+k}: walk_def(R, Bk.Term.Ref{k}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ref{k}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Ann{+x, +T}: walk_def(R, Bk.Term.Ann{x, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Ann{x, T}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Let{+q, +v, +fn}: walk_def(R, Bk.Term.Let{q, v, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Let{q, v, fn}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Typ{+q}: walk_def(R, Bk.Term.Typ{q}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Typ{q}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Min{+a, +b}: walk_def(R, Bk.Term.Min{a, b}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Min{a, b}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.All{+q, +A, +B}: walk_def(R, Bk.Term.All{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.All{q, A, B}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Lam{+q, +fn}: walk_def(R, Bk.Term.Lam{q, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Lam{q, fn}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.App{+q, +fn, +x}: walk_def(R, Bk.Term.App{q, fn, x}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.App{q, fn, x}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Sig{+q, +A, +B}: walk_def(R, Bk.Term.Sig{q, A, B}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Sig{q, A, B}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Prj{+h}: walk_def(R, Bk.Term.Prj{h}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Prj{h}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Enu{+ks}: walk_def(R, Bk.Term.Enu{ks}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Enu{ks}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Mat{+k, +h, +m}: walk_def(R, Bk.Term.Mat{k, h, m}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Mat{k, h, m}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Efq{}: walk_def(R, Bk.Term.Efq{}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Efq{}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Eql{+a, +b, +T}: walk_def(R, Bk.Term.Eql{a, b, T}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Eql{a, b, T}), term.mask_data(R, f, d), term.def_f(R, d), e))
    case Bk.Term.Rwt{+e0, +P0, +fn}: walk_def(R, Bk.Term.Rwt{e0, P0, fn}, f, d, G, hd, Equal.cong(Bk.Term -> R, R, g => g(Bk.Term.Rwt{e0, P0, fn}), term.mask_data(R, f, d), term.def_f(R, d), e))

# Live-code induction on Bk.Term (8 dead -> h0, Ann/Prj -> h1, Min/Mat/Rwt -> h2, plus Var/Ref/Let/Lam/App/Tup)
# --------------------------------------------------------------------------------------------------------------

def cast_t(-A: Type, -B: Type, e: {A == B : Type}, x: B) -> A:
  %Equal.sym(Type, A, B, e) : _
  x

def term.live_step(
  ~C: Data, ~E: Data, ~G: C -> E -> Bk.Term -> Type,
  ~g0: C -> E -> Type, ~g1: C -> E -> Bk.Term -> Type, ~g2: C -> E -> Bk.Term -> Bk.Term -> Type,
  +c: C, +e: E) -> Bk.Term -> Type:
  \{Bk.Term.Var: i => G(c, e, Bk.Term.Var{i});
  \{Bk.Term.Ref: k => G(c, e, Bk.Term.Ref{k});
  \{Bk.Term.Ann: a => _ => g1(c, e, a);
  \{Bk.Term.Let: q => a => b => G(c, e, Bk.Term.Let{q, a, b});
  \{Bk.Term.Typ: _ => g0(c, e);
  \{Bk.Term.Min: a => b => g2(c, e, a, b);
  \{Bk.Term.All: _ => _ => _ => g0(c, e);
  \{Bk.Term.Lam: q => a => G(c, e, Bk.Term.Lam{q, a});
  \{Bk.Term.App: q => a => b => G(c, e, Bk.Term.App{q, a, b});
  \{Bk.Term.Sig: _ => _ => _ => g0(c, e);
  \{Bk.Term.Tup: q => a => b => G(c, e, Bk.Term.Tup{q, a, b});
  \{Bk.Term.Prj: a => g1(c, e, a);
  \{Bk.Term.Enu: _ => g0(c, e);
  \{Bk.Term.Lab: _ => g0(c, e);
  \{Bk.Term.Mat: _ => a => b => g2(c, e, a, b);
  \{Bk.Term.Efq: g0(c, e);
  \{Bk.Term.Eql: _ => _ => _ => g0(c, e);
  \{Bk.Term.Rfl: g0(c, e);
  \{Bk.Term.Rwt: a => _ => b => g2(c, e, a, b); \{}}}}}}}}}}}}}}}}}}}}

def term.live_ind(
  ~C: Data, ~E: Data, ~G: C -> E -> Bk.Term -> Type,
  ~g0: C -> E -> Type, ~g1: C -> E -> Bk.Term -> Type, ~g2: C -> E -> Bk.Term -> Bk.Term -> Type,
  ~eG: @+c: C -> @+e: E -> {term.def_f(Type, G(c, e)) == term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e) : Bk.Term -> Type},
  ~h0: @+c: C -> @+e: E -> g0(c, e),
  ~hvar: @+c: C -> @+e: E -> @+i: Nat -> G(c, e, Bk.Term.Var{i}),
  ~href: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> G(c, e, Bk.Term.Ref{k}),
  ~h1: @+c: C -> @+e: E -> @+a: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> g1(c, e, a),
  ~h2: @+c: C -> @+e: E -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> @ihb: (@+e2: E -> G(c, e2, b)) -> g2(c, e, a, b),
  ~hlet: @+c: C -> @+e: E -> @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> @ihb: (@+e2: E -> G(c, e2, b)) -> G(c, e, Bk.Term.Let{q, a, b}),
  ~hlam: @+c: C -> @+e: E -> @+q: Bk.Quan -> @+a: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> G(c, e, Bk.Term.Lam{q, a}),
  ~happ: @+c: C -> @+e: E -> @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> @ihb: (@+e2: E -> G(c, e2, b)) -> G(c, e, Bk.Term.App{q, a, b}),
  ~htup: @+c: C -> @+e: E -> @+q: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @iha: (@+e1: E -> G(c, e1, a)) -> @ihb: (@+e2: E -> G(c, e2, b)) -> G(c, e, Bk.Term.Tup{q, a, b}),
  t: Bk.Term, +c: C, +e: E) -> G(c, e, t):
  match t:
    case Bk.Term.Var{+i}: hvar(c, e, i)
    case Bk.Term.Ref{+k}: href(c, e, k)
    case Bk.Term.Ann{+a, +b}: cast_t(G(c, e, Bk.Term.Ann{a, b}), g1(c, e, a), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Ann{a, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h1(c, e, a, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1)))
    case Bk.Term.Let{+q, +a, +b}: hlet(c, e, q, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2))
    case Bk.Term.Typ{+a}: cast_t(G(c, e, Bk.Term.Typ{a}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Typ{a}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Min{+a, +b}: cast_t(G(c, e, Bk.Term.Min{a, b}), g2(c, e, a, b), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Min{a, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h2(c, e, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2)))
    case Bk.Term.All{+q, +a, +b}: cast_t(G(c, e, Bk.Term.All{q, a, b}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.All{q, a, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Lam{+q, +a}: hlam(c, e, q, a, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1))
    case Bk.Term.App{+q, +a, +b}: happ(c, e, q, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2))
    case Bk.Term.Sig{+q, +a, +b}: cast_t(G(c, e, Bk.Term.Sig{q, a, b}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Tup{+q, +a, +b}: htup(c, e, q, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2))
    case Bk.Term.Prj{+a}: cast_t(G(c, e, Bk.Term.Prj{a}), g1(c, e, a), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Prj{a}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h1(c, e, a, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1)))
    case Bk.Term.Enu{+ks}: cast_t(G(c, e, Bk.Term.Enu{ks}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Enu{ks}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Lab{+k}: cast_t(G(c, e, Bk.Term.Lab{k}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Lab{k}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Mat{+k, +a, +b}: cast_t(G(c, e, Bk.Term.Mat{k, a, b}), g2(c, e, a, b), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h2(c, e, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2)))
    case Bk.Term.Efq{}: cast_t(G(c, e, Bk.Term.Efq{}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Efq{}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Eql{+a, +b, +T}: cast_t(G(c, e, Bk.Term.Eql{a, b, T}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Eql{a, b, T}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Rfl{}: cast_t(G(c, e, Bk.Term.Rfl{}), g0(c, e), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Rfl{}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h0(c, e))
    case Bk.Term.Rwt{+a, +P0, +b}: cast_t(G(c, e, Bk.Term.Rwt{a, P0, b}), g2(c, e, a, b), Equal.cong(Bk.Term -> Type, Type, f => f(Bk.Term.Rwt{a, P0, b}), term.def_f(Type, G(c, e)), term.live_step(~C, ~E, ~G, ~g0, ~g1, ~g2, c, e), eG(c, e)), h2(c, e, a, b, +e1 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, a, c, e1), +e2 => term.live_ind(~C, ~E, ~G, ~g0, ~g1, ~g2, ~eG, ~h0, ~hvar, ~href, ~h1, ~h2, ~hlet, ~hlam, ~happ, ~htup, b, c, e2)))

# Derived Bool / Maybe / type-former eliminators on Bk.Term
# ---------------------------------------------------------

def term.at(+idx: Nat, t: Bk.Term, -pr: Bk.Term -> Bool, -G: Bk.Term -> Type,
  +h: {pr(t) == True{} : Bool},
  e: {term.mask_f(idx, Bool, pr, _ => False{}) == term.def_f(Bool, _ => False{}) : Bk.Term -> Bool},
  hit: Term.HitF(idx, Bool, pr, u => b => @+e0: {b == True{} : Bool} -> G(u))) -> G(t):
  term.at.f(idx, Bool, t, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, hit)(h)

def term.at.m(+idx: Nat, -A: Data, t: Bk.Term, -pr: Bk.Term -> Maybe<&2, A>, -w: A, -G: Bk.Term -> Type,
  +h: {pr(t) == Some{w} : Maybe<&2, A>},
  e: {term.mask_f(idx, Maybe<&2, A>, pr, _ => None{}) == term.def_f(Maybe<&2, A>, _ => None{}) : Bk.Term -> Maybe<&2, A>},
  hit: Term.HitF(idx, Maybe<&2, A>, pr, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u))) -> G(t):
  term.at.f(idx, Maybe<&2, A>, t, pr, _ => None{}, u => m => @+e0: {m == Some{w} : Maybe<&2, A>} -> G(u), u => hm => K.none.some(A, G(u), w, hm), e, hit)(h)

def term.at.type.b(t: Bk.Term, -pr: Bk.Term -> Bool, -G: Bk.Term -> Type,
  +h: {pr(t) == True{} : Bool},
  e: {term.mask_type(Bool, pr, _ => False{}) == term.def_f(Bool, _ => False{}) : Bk.Term -> Bool},
  htyp: @+q: Bk.Term -> @+e0: {pr(Bk.Term.Typ{q}) == True{} : Bool} -> G(Bk.Term.Typ{q}),
  hall: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> @+e0: {pr(Bk.Term.All{q, A, B}) == True{} : Bool} -> G(Bk.Term.All{q, A, B}),
  hsig: @+q: Bk.Quan -> @+A: Bk.Term -> @+B: Bk.Term -> @+e0: {pr(Bk.Term.Sig{q, A, B}) == True{} : Bool} -> G(Bk.Term.Sig{q, A, B}),
  henu: @+ks: List<&2, List<&2, Word(8n)>> -> @+e0: {pr(Bk.Term.Enu{ks}) == True{} : Bool} -> G(Bk.Term.Enu{ks}),
  heql: @+a: Bk.Term -> @+b: Bk.Term -> @+T: Bk.Term -> @+e0: {pr(Bk.Term.Eql{a, b, T}) == True{} : Bool} -> G(Bk.Term.Eql{a, b, T})) -> G(t):
  term.at.type(Bool, t, pr, _ => False{}, u => b => @+e0: {b == True{} : Bool} -> G(u), u => hb => K.ff(G(u), hb), e, htyp, hall, hsig, henu, heql)(h)

# Name-mapping structural Term -> Term homomorphism (for renaming / Prims)
# ------------------------------------------------------------------------

def term.step_n(~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~var: C -> E -> Nat -> Bk.Term, ~ref: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~fk: C -> List<&2, Word(8n)> -> List<&2, Word(8n)>, ~fks: C -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>,
  ~f: C -> E -> Bk.Term -> Bk.Term, +c: C, +e: E) -> Bk.Term -> Bk.Term:
  \{Bk.Term.Var: i => var(c, e, i);
  \{Bk.Term.Ref: k => ref(c, e, k);
  \{Bk.Term.Ann: x => T => Bk.Term.Ann{f(c, e, x), f(c, e, T)};
  \{Bk.Term.Let: q => v => fn => Bk.Term.Let{q, f(c, e, v), f(c, up(1n, e), fn)};
  \{Bk.Term.Typ: q => Bk.Term.Typ{f(c, e, q)};
  \{Bk.Term.Min: a => b => Bk.Term.Min{f(c, e, a), f(c, e, b)};
  \{Bk.Term.All: q => A => B => Bk.Term.All{q, f(c, e, A), f(c, up(1n, e), B)};
  \{Bk.Term.Lam: q => fn => Bk.Term.Lam{q, f(c, up(1n, e), fn)};
  \{Bk.Term.App: q => fn => x => Bk.Term.App{q, f(c, e, fn), f(c, e, x)};
  \{Bk.Term.Sig: q => A => B => Bk.Term.Sig{q, f(c, e, A), f(c, up(1n, e), B)};
  \{Bk.Term.Tup: q => a => b => Bk.Term.Tup{q, f(c, e, a), f(c, e, b)};
  \{Bk.Term.Prj: h => Bk.Term.Prj{f(c, e, h)};
  \{Bk.Term.Enu: ks => Bk.Term.Enu{fks(c, ks)};
  \{Bk.Term.Lab: k => Bk.Term.Lab{fk(c, k)};
  \{Bk.Term.Mat: k => h => m => Bk.Term.Mat{fk(c, k), f(c, e, h), f(c, e, m)};
  \{Bk.Term.Efq: Bk.Term.Efq{};
  \{Bk.Term.Eql: a => b => T => Bk.Term.Eql{f(c, e, a), f(c, e, b), f(c, e, T)};
  \{Bk.Term.Rfl: Bk.Term.Rfl{};
  \{Bk.Term.Rwt: e0 => P0 => fn => Bk.Term.Rwt{f(c, e, e0), f(c, up(2n, e), P0), f(c, e, fn)}; \{}}}}}}}}}}}}}}}}}}}}

def cg_mat(-k0: List<&2, Word(8n)>, -k1: List<&2, Word(8n)>, -a0: Bk.Term, -b0: Bk.Term, -a1: Bk.Term, -b1: Bk.Term,
  ek: {k0 == k1 : List<&2, Word(8n)>}, e0: {a0 == b0 : Bk.Term}, e1: {a1 == b1 : Bk.Term}) -> {Bk.Term.Mat{k0, a0, a1} == Bk.Term.Mat{k1, b0, b1} : Bk.Term}:
  %ek : {Bk.Term.Mat{k0, a0, a1} == Bk.Term.Mat{_, b0, b1} : Bk.Term}
  %e0 : {Bk.Term.Mat{k0, a0, a1} == Bk.Term.Mat{k0, _, b1} : Bk.Term}
  %e1 : {Bk.Term.Mat{k0, a0, a1} == Bk.Term.Mat{k0, a0, _} : Bk.Term}
  {==}

def term.hom_eq_n(
  ~C: Data, ~E: Data, ~up: Nat -> E -> E,
  ~L: C -> E -> Bk.Term -> Bk.Term, ~R: C -> E -> Bk.Term -> Bk.Term,
  ~lv: C -> E -> Nat -> Bk.Term, ~rv: C -> E -> Nat -> Bk.Term,
  ~lr: C -> E -> List<&2, Word(8n)> -> Bk.Term, ~rr: C -> E -> List<&2, Word(8n)> -> Bk.Term,
  ~lk: C -> List<&2, Word(8n)> -> List<&2, Word(8n)>, ~rk: C -> List<&2, Word(8n)> -> List<&2, Word(8n)>,
  ~lks: C -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>, ~rks: C -> List<&2, List<&2, Word(8n)>> -> List<&2, List<&2, Word(8n)>>,
  ~eL: @+c: C -> @+e: E -> {term.def_f(Bk.Term, L(c, e)) == term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e) : Bk.Term -> Bk.Term},
  ~eR: @+c: C -> @+e: E -> {term.def_f(Bk.Term, R(c, e)) == term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e) : Bk.Term -> Bk.Term},
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> {lv(c, e, i) == rv(c, e, i) : Bk.Term},
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> {lr(c, e, k) == rr(c, e, k) : Bk.Term},
  ~hk: @+c: C -> @+k: List<&2, Word(8n)> -> {lk(c, k) == rk(c, k) : List<&2, Word(8n)>},
  ~hks: @+c: C -> @+ks: List<&2, List<&2, Word(8n)>> -> {lks(c, ks) == rks(c, ks) : List<&2, List<&2, Word(8n)>>},
  t: Bk.Term, +c: C, +e: E) -> {L(c, e, t) == R(c, e, t) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Var{i}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Var{i}), R(c, e, Bk.Term.Var{i}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Var{i}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Var{i}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Var{i}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), hv(c, e, i))
    case Bk.Term.Ref{+k}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Ref{k}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Ref{k}), R(c, e, Bk.Term.Ref{k}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Ref{k}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ref{k}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ref{k}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), hr(c, e, k))
    case Bk.Term.Ann{+a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Ann{a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Ann{a, b}), R(c, e, Bk.Term.Ann{a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Ann{a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ann{a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Ann{a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.Ann{u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e)))
    case Bk.Term.Let{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Let{q, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Let{q, a, b}), R(c, e, Bk.Term.Let{q, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Let{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Let{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.Let{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, up(1n, e))))
    case Bk.Term.Typ{+a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Typ{a}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Typ{a}), R(c, e, Bk.Term.Typ{a}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Typ{a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Typ{a}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Typ{a}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Typ{u}, L(c, e, a), R(c, e, a), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e)))
    case Bk.Term.Min{+a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Min{a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Min{a, b}), R(c, e, Bk.Term.Min{a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Min{a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Min{a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Min{a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.Min{u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e)))
    case Bk.Term.All{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.All{q, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.All{q, a, b}), R(c, e, Bk.Term.All{q, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.All{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.All{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.All{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.All{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, up(1n, e))))
    case Bk.Term.Lam{+q, +a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Lam{q, a}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Lam{q, a}), R(c, e, Bk.Term.Lam{q, a}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Lam{q, a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lam{q, a}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lam{q, a}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Lam{q, u}, L(c, up(1n, e), a), R(c, up(1n, e), a), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, up(1n, e))))
    case Bk.Term.App{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.App{q, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.App{q, a, b}), R(c, e, Bk.Term.App{q, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.App{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.App{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.App{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.App{q, u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e)))
    case Bk.Term.Sig{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Sig{q, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Sig{q, a, b}), R(c, e, Bk.Term.Sig{q, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Sig{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Sig{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.Sig{q, u, v}, L(c, e, a), R(c, e, a), L(c, up(1n, e), b), R(c, up(1n, e), b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, up(1n, e))))
    case Bk.Term.Tup{+q, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Tup{q, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Tup{q, a, b}), R(c, e, Bk.Term.Tup{q, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Tup{q, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Tup{q, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg2(u => v => Bk.Term.Tup{q, u, v}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e)))
    case Bk.Term.Prj{+a}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Prj{a}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Prj{a}), R(c, e, Bk.Term.Prj{a}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Prj{a}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Prj{a}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Prj{a}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg1(u => Bk.Term.Prj{u}, L(c, e, a), R(c, e, a), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e)))
    case Bk.Term.Enu{+ks}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Enu{ks}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Enu{ks}), R(c, e, Bk.Term.Enu{ks}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Enu{ks}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Enu{ks}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Enu{ks}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), Equal.cong(List<&2, List<&2, Word(8n)>>, Bk.Term, u => Bk.Term.Enu{u}, lks(c, ks), rks(c, ks), hks(c, ks)))
    case Bk.Term.Lab{+k}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Lab{k}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Lab{k}), R(c, e, Bk.Term.Lab{k}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Lab{k}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lab{k}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Lab{k}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), Equal.cong(List<&2, Word(8n)>, Bk.Term, u => Bk.Term.Lab{u}, lk(c, k), rk(c, k), hk(c, k)))
    case Bk.Term.Mat{+k, +a, +b}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Mat{k, a, b}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Mat{k, a, b}), R(c, e, Bk.Term.Mat{k, a, b}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Mat{k, a, b}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Mat{k, a, b}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg_mat(lk(c, k), rk(c, k), L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), hk(c, k), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e)))
    case Bk.Term.Efq{}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Efq{}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Efq{}), R(c, e, Bk.Term.Efq{}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Efq{}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Efq{}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Efq{}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Eql{+a, +b, +c0}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Eql{a, b, c0}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Eql{a, b, c0}), R(c, e, Bk.Term.Eql{a, b, c0}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Eql{a, b, c0}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Eql{a, b, c0}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg3(u => v => w => Bk.Term.Eql{u, v, w}, L(c, e, a), R(c, e, a), L(c, e, b), R(c, e, b), L(c, e, c0), R(c, e, c0), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, c0, c, e)))
    case Bk.Term.Rfl{}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Rfl{}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Rfl{}), R(c, e, Bk.Term.Rfl{}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Rfl{}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rfl{}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rfl{}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), {==})
    case Bk.Term.Rwt{+a, +b, +c0}:
      eq_wrap(Bk.Term, L(c, e, Bk.Term.Rwt{a, b, c0}), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e)(Bk.Term.Rwt{a, b, c0}), R(c, e, Bk.Term.Rwt{a, b, c0}), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e)(Bk.Term.Rwt{a, b, c0}), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bk.Term, L(c, e)), term.step_n(~C, ~E, ~up, ~lv, ~lr, ~lk, ~lks, ~L, c, e), eL(c, e)), Equal.cong(Bk.Term -> Bk.Term, Bk.Term, f => f(Bk.Term.Rwt{a, b, c0}), term.def_f(Bk.Term, R(c, e)), term.step_n(~C, ~E, ~up, ~rv, ~rr, ~rk, ~rks, ~R, c, e), eR(c, e)), cg3(u => v => w => Bk.Term.Rwt{u, v, w}, L(c, e, a), R(c, e, a), L(c, up(2n, e), b), R(c, up(2n, e), b), L(c, e, c0), R(c, e, c0), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, a, c, e), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, b, c, up(2n, e)), term.hom_eq_n(~C, ~E, ~up, ~L, ~R, ~lv, ~rv, ~lr, ~rr, ~lk, ~rk, ~lks, ~rks, ~eL, ~eR, ~hv, ~hr, ~hk, ~hks, c0, c, e)))

# Mode-aware accumulator-threading catamorphism on Bk.Term (for Facts/Term.names & folds)
# ---------------------------------------------------------------------------------------

def acc_cast(-A: Data, -G: A -> Type, -x: A, -y: A, e: {x == y : A}, h: G(y)) -> G(x):
  %Equal.sym(A, x, y, e) : G(_)
  h

def term.acc_step(~C: Data, ~E: Data, ~A: Data,
  ~dead: E -> E, ~quan: Bk.Quan -> E -> E,
  ~f0: C -> E -> A -> A, ~fv: C -> E -> Nat -> A -> A, ~fr: C -> E -> List<&2, Word(8n)> -> A -> A,
  ~F: C -> E -> Bk.Term -> A -> A, +c: C, +e: E, +a: A) -> Bk.Term -> A:
  \{Bk.Term.Var: i => fv(c, e, i, a);
  \{Bk.Term.Ref: k => fr(c, e, k, a);
  \{Bk.Term.Ann: x => T => F(c, e, x, F(c, dead(e), T, a));
  \{Bk.Term.Let: q => v => fn => F(c, quan(q, e), v, F(c, e, fn, a));
  \{Bk.Term.Typ: q => F(c, dead(e), q, a);
  \{Bk.Term.Min: x => y => F(c, e, x, F(c, e, y, a));
  \{Bk.Term.All: _ => X => Y => F(c, dead(e), X, F(c, dead(e), Y, a));
  \{Bk.Term.Lam: _ => fn => F(c, e, fn, a);
  \{Bk.Term.App: q => fn => x => F(c, e, fn, F(c, quan(q, e), x, a));
  \{Bk.Term.Sig: _ => X => Y => F(c, dead(e), X, F(c, dead(e), Y, a));
  \{Bk.Term.Tup: q => x => y => F(c, quan(q, e), x, F(c, e, y, a));
  \{Bk.Term.Prj: h => F(c, e, h, a);
  \{Bk.Term.Enu: _ => f0(c, e, a);
  \{Bk.Term.Lab: _ => f0(c, e, a);
  \{Bk.Term.Mat: _ => h => m => F(c, e, h, F(c, e, m, a));
  \{Bk.Term.Efq: f0(c, e, a);
  \{Bk.Term.Eql: x => y => T => F(c, dead(e), x, F(c, dead(e), y, F(c, dead(e), T, a)));
  \{Bk.Term.Rfl: f0(c, e, a);
  \{Bk.Term.Rwt: e0 => P0 => fn => F(c, e, e0, F(c, dead(e), P0, F(c, e, fn, a))); \{}}}}}}}}}}}}}}}}}}}}

def term.acc_ind(~C: Data, ~E: Data, ~A: Data,
  ~dead: E -> E, ~quan: Bk.Quan -> E -> E,
  ~f0: C -> E -> A -> A, ~fv: C -> E -> Nat -> A -> A, ~fr: C -> E -> List<&2, Word(8n)> -> A -> A,
  ~F: C -> E -> Bk.Term -> A -> A,
  ~G: C -> A -> A -> Type,
  ~eF: @+c: C -> @+e: E -> @+a: A -> {term.def_f(A, t => F(c, e, t, a)) == term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a) : Bk.Term -> A},
  ~h0: @+c: C -> @+e: E -> @+a: A -> G(c, a, f0(c, e, a)),
  ~hv: @+c: C -> @+e: E -> @+i: Nat -> @+a: A -> G(c, a, fv(c, e, i, a)),
  ~hr: @+c: C -> @+e: E -> @+k: List<&2, Word(8n)> -> @+a: A -> G(c, a, fr(c, e, k, a)),
  ~ht: @+c: C -> @+a: A -> @+b: A -> @+d: A -> G(c, a, b) -> G(c, b, d) -> G(c, a, d),
  t: Bk.Term, +c: C, +e: E, +a: A) -> G(c, a, F(c, e, t, a)):
  match t:
    case Bk.Term.Var{+i}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Var{i}, a), fv(c, e, i, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Var{i}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), hv(c, e, i, a))
    case Bk.Term.Ref{+k}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Ref{k}, a), fr(c, e, k, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Ref{k}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), hr(c, e, k, a))
    case Bk.Term.Ann{+x, +T}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Ann{x, T}, a), F(c, e, x, F(c, dead(e), T, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Ann{x, T}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, dead(e), T, a), F(c, e, x, F(c, dead(e), T, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, T, c, dead(e), a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, x, c, e, F(c, dead(e), T, a))))
    case Bk.Term.Let{+q, +v, +fn}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Let{q, v, fn}, a), F(c, quan(q, e), v, F(c, e, fn, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Let{q, v, fn}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, e, fn, a), F(c, quan(q, e), v, F(c, e, fn, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, fn, c, e, a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, v, c, quan(q, e), F(c, e, fn, a))))
    case Bk.Term.Typ{+q}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Typ{q}, a), F(c, dead(e), q, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Typ{q}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, q, c, dead(e), a))
    case Bk.Term.Min{+x, +y}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Min{x, y}, a), F(c, e, x, F(c, e, y, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Min{x, y}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, e, y, a), F(c, e, x, F(c, e, y, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, y, c, e, a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, x, c, e, F(c, e, y, a))))
    case Bk.Term.All{+q, +X, +Y}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.All{q, X, Y}, a), F(c, dead(e), X, F(c, dead(e), Y, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.All{q, X, Y}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, dead(e), Y, a), F(c, dead(e), X, F(c, dead(e), Y, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, Y, c, dead(e), a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, X, c, dead(e), F(c, dead(e), Y, a))))
    case Bk.Term.Lam{+q, +fn}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Lam{q, fn}, a), F(c, e, fn, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Lam{q, fn}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, fn, c, e, a))
    case Bk.Term.App{+q, +fn, +x}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.App{q, fn, x}, a), F(c, e, fn, F(c, quan(q, e), x, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.App{q, fn, x}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, quan(q, e), x, a), F(c, e, fn, F(c, quan(q, e), x, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, x, c, quan(q, e), a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, fn, c, e, F(c, quan(q, e), x, a))))
    case Bk.Term.Sig{+q, +X, +Y}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Sig{q, X, Y}, a), F(c, dead(e), X, F(c, dead(e), Y, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Sig{q, X, Y}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, dead(e), Y, a), F(c, dead(e), X, F(c, dead(e), Y, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, Y, c, dead(e), a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, X, c, dead(e), F(c, dead(e), Y, a))))
    case Bk.Term.Tup{+q, +x, +y}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Tup{q, x, y}, a), F(c, quan(q, e), x, F(c, e, y, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Tup{q, x, y}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, e, y, a), F(c, quan(q, e), x, F(c, e, y, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, y, c, e, a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, x, c, quan(q, e), F(c, e, y, a))))
    case Bk.Term.Prj{+h}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Prj{h}, a), F(c, e, h, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Prj{h}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, h, c, e, a))
    case Bk.Term.Enu{+ks}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Enu{ks}, a), f0(c, e, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Enu{ks}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), h0(c, e, a))
    case Bk.Term.Lab{+k}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Lab{k}, a), f0(c, e, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Lab{k}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), h0(c, e, a))
    case Bk.Term.Mat{+k, +h, +m}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Mat{k, h, m}, a), F(c, e, h, F(c, e, m, a)), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Mat{k, h, m}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, e, m, a), F(c, e, h, F(c, e, m, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, m, c, e, a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, h, c, e, F(c, e, m, a))))
    case Bk.Term.Efq{}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Efq{}, a), f0(c, e, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Efq{}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), h0(c, e, a))
    case Bk.Term.Eql{+x, +y, +T}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Eql{x, y, T}, a), F(c, dead(e), x, F(c, dead(e), y, F(c, dead(e), T, a))), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Eql{x, y, T}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, dead(e), y, F(c, dead(e), T, a)), F(c, dead(e), x, F(c, dead(e), y, F(c, dead(e), T, a))), ht(c, a, F(c, dead(e), T, a), F(c, dead(e), y, F(c, dead(e), T, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, T, c, dead(e), a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, y, c, dead(e), F(c, dead(e), T, a))), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, x, c, dead(e), F(c, dead(e), y, F(c, dead(e), T, a)))))
    case Bk.Term.Rfl{}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Rfl{}, a), f0(c, e, a), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Rfl{}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), h0(c, e, a))
    case Bk.Term.Rwt{+e0, +P0, +fn}:
      acc_cast(A, r => G(c, a, r), F(c, e, Bk.Term.Rwt{e0, P0, fn}, a), F(c, e, e0, F(c, dead(e), P0, F(c, e, fn, a))), Equal.cong(Bk.Term -> A, A, f => f(Bk.Term.Rwt{e0, P0, fn}), term.def_f(A, u => F(c, e, u, a)), term.acc_step(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, c, e, a), eF(c, e, a)), ht(c, a, F(c, dead(e), P0, F(c, e, fn, a)), F(c, e, e0, F(c, dead(e), P0, F(c, e, fn, a))), ht(c, a, F(c, e, fn, a), F(c, dead(e), P0, F(c, e, fn, a)), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, fn, c, e, a), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, P0, c, dead(e), F(c, e, fn, a))), term.acc_ind(~C, ~E, ~A, ~dead, ~quan, ~f0, ~fv, ~fr, ~F, ~G, ~eF, ~h0, ~hv, ~hr, ~ht, e0, c, e, F(c, dead(e), P0, F(c, e, fn, a)))))

