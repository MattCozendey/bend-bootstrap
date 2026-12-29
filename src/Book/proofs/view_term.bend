# Book proofs: structural views and eliminators for Book terms
# ============================================================

import Base
import ../impl.bend as Bk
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


