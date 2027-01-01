# A checked run in a memory of p pages touches no word behind them
# ===============================================================
#
# When a memory has at most p pages, and may get no more, a run of ../../Native/proofs/checked.bend is the same with a rule that forbids the n9 words from the end of the p pages on (High). FACT ins. Made by handover/inside/checked_high.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ./gc_spec.bend as Sp
import ./gc_lin.bend as L
import ../../Native/proofs/same_res.bend as Sm
import ./bulk_mark.bend as Bm
import ./bulk_kept.bend as Bk

def End(+p: Nat) -> Nat:
  Nat.mul(p, Nt.Page.words())

def High(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat) -> Ck.Rule:
  Ck.Rule{lo, seen, Con{Ck.Span{End(p), n9}, off}, shut, forks, marks}

# the memory has at most p pages, now and later
def Fit(+p: Nat, s: Nt.State) -> Data:
  match s:
    case Nt.State{_, _, +pages, +max, _}:
      Sp.And(Sp.Le(pages, p), Sp.Le(max, p))

def Fitted(+p: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, +u}:
      Fit(p, u)
    case _:
      Unit

def Fitted.state(+p: Nat, r: Maybe<&2, Nt.State>) -> Data:
  match r:
    case Some{+u}:
      Fit(p, u)
    case None{}:
      Unit

def Fitted.made(+p: Nat, r: Nt.Made) -> Data:
  match r:
    case Nt.Made{_, +u}:
      Fit(p, u)
    case Nt.Made.wrong{}:
      Unit

def Both(+p: Nat, +r: Nt.Res, +q: Nt.Res) -> Data:
  Sp.And({r == q : Nt.Res}, Fitted(p, r))

# A word before the end
# ---------------------

def and.fst(a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.snd(a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def mul.le(a: Nat, b: Nat, +k: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.mul(a, k), Nat.mul(b, k)):
  L.le.mul(a, b, k, h)

def le.no(x: Nat, b: Nat, h: Sp.Le(1n+x, b)) -> {Nat.is_le(b, x) == False{} : Bool}:
  match x b h:
    case _ 0n h0:
      K.ff({Nat.is_le(0n, 0n) == False{} : Bool}, h0)
    case 0n 1n+_ _:
      {==}
    case 1n+q 1n+c h0:
      le.no(q, c, h0)

# the new place does not have x
def out(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {Ck.In(off, x) == Ck.In(Con{Ck.Span{End(p), n9}, off}, x) : Bool}:
  %Equal.sym(Bool, Nat.is_le(End(p), x), False{}, le.no(x, End(p), h)) : {Ck.In(off, x) == ((_ && Nat.is_lt(x, Nat.add(n9, End(p)))) || Ck.In(off, x)) : Bool}
  {==}

def may(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), x) : Bool}:
  %out(lo, seen, off, shut, forks, marks, p, n9, x, h) : {Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == ((Nat.is_le(lo, x) && (Ck.Past0(marks, x) && Bool.not(_))) || Ck.In(seen, x)) : Bool}
  {==}

def put(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == Ck.Put.ok(High(lo, seen, off, shut, forks, marks, p, n9), x) : Bool}:
  %out(lo, seen, off, shut, forks, marks, p, n9, x, h) : {Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == (Nat.is_le(lo, x) && (Bool.not(_) && Bool.not(Ck.In(shut, x)))) : Bool}
  {==}

def puts(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +a: Nat, n: Nat, +h: Sp.Le(Nat.add(n, a), End(p))) -> {Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, n) == Ck.Puts.ok(High(lo, seen, off, shut, forks, marks, p, n9), a, n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++q:
      %put(lo, seen, off, shut, forks, marks, p, n9, Nat.add(q, a), h) : {Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, 1n+q) == (_ && Ck.Puts.ok(High(lo, seen, off, shut, forks, marks, p, n9), a, q)) : Bool}
      %puts(lo, seen, off, shut, forks, marks, p, n9, a, q, K.le.trans(Nat.add(q, a), 1n+Nat.add(q, a), End(p), K.le.succ(Nat.add(q, a), Nat.add(q, a), K.le.refl(Nat.add(q, a))), h)) : {Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, 1n+q) == (Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, Nat.add(q, a)) && _) : Bool}
      {==}

# Expressions
# -----------

def none(b: Bool, c: Bool, -A: Data) -> {Bool.pick(Maybe<&2, A>, b, None{}, None{}) == Bool.pick(Maybe<&2, A>, c, None{}, None{}) : Maybe<&2, A>}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def load.if(b: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, +x: Nat, +fit: Sp.Le(pages, p), +e: {Nt.Mem.has(x, pages) == b : Bool}) ->
  {Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x), Nt.Mem.load.if(b, m, x), None{}) == Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), x), Nt.Mem.load.if(b, m, x), None{}) : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      %may(lo, seen, off, shut, forks, marks, p, n9, x, K.le.trans(1n+x, Nat.mul(pages, Nt.Page.words()), End(p), K.lt.le(x, Nat.mul(pages, Nt.Page.words()), e), mul.le(pages, p, Nt.Page.words(), fit))) : {Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x), Nt.Mem.load.if(True{}, m, x), None{}) == Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load.if(True{}, m, x), None{}) : Maybe<&2, Nt.Wd>}
      {==}
    case False{}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), x), Nt.Wd)

def load(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Mem.load(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, w, i) == Ck.Mem.load(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +u}:
      load.if(Nt.Mem.has(Nat.add(i, a), pages), lo, seen, off, shut, forks, marks, p, n9, m, pages, Nat.add(i, a), fit, {==})
    case Nt.Wd.adr{+a}:
      load.if(Nt.Mem.has(Nat.add(i, a), pages), lo, seen, off, shut, forks, marks, p, n9, m, pages, Nat.add(i, a), fit, {==})
    case Nt.Wd.ctor{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.odd{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.lab{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.rfl{}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.opq{}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.nil{}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.nat{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.word{_, _}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.u32{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.fun{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.exp{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.none{}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.hdr{_, _}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.fwd{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.num{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.arr{_, _, _, _}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.flat{_, _}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.slot{_, _}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)
    case Nt.Wd.raw{_}:
      none(Ck.Ok(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n), Ck.Ok(High(lo, seen, off, shut, forks, marks, p, n9), 0n), Nt.Wd)

def byte(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, q: Nt.Place, +fit: Sp.Le(pages, p)) -> {Ck.Mem.byte(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, q) == Ck.Mem.byte(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, q) : Maybe<&2, Nt.Wd>}:
  match q:
    case Nt.Place{+a, +i}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, w => Nt.Raw.get(w, i), Ck.Mem.load(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Nt.Wd.adr{a}, 0n), Ck.Mem.load(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, Nt.Wd.adr{a}, 0n), load(lo, seen, off, shut, forks, marks, p, n9, m, pages, Nt.Wd.adr{a}, 0n, fit))

def load.of(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, w: Maybe<&2, Nt.Wd>, +i: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Exp.load.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, w, i) == Ck.Exp.load.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      load(lo, seen, off, shut, forks, marks, p, n9, m, pages, x, i, fit)
    case None{}:
      {==}

def field.if(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Exp.field.if(Ck.Rule{lo, seen, off, shut, forks, marks}, ok, m, pages, w, i) == Ck.Exp.field.if(High(lo, seen, off, shut, forks, marks, p, n9), ok, m, pages, w, i) : Maybe<&2, Nt.Wd>}:
  match ok w:
    case False{} _:
      {==}
    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:
      load(lo, seen, off, shut, forks, marks, p, n9, m, pages, Nt.Wd.ptr{t, d, a, u}, i, fit)
    case True{} Nt.Wd.ctor{_}:
      {==}
    case True{} Nt.Wd.odd{_}:
      {==}
    case True{} Nt.Wd.lab{_}:
      {==}
    case True{} Nt.Wd.rfl{}:
      {==}
    case True{} Nt.Wd.opq{}:
      {==}
    case True{} Nt.Wd.nil{}:
      {==}
    case True{} Nt.Wd.nat{_}:
      {==}
    case True{} Nt.Wd.word{_, _}:
      {==}
    case True{} Nt.Wd.u32{_}:
      {==}
    case True{} Nt.Wd.fun{_}:
      {==}
    case True{} Nt.Wd.exp{_}:
      {==}
    case True{} Nt.Wd.none{}:
      {==}
    case True{} Nt.Wd.hdr{_, _}:
      {==}
    case True{} Nt.Wd.fwd{_}:
      {==}
    case True{} Nt.Wd.adr{_}:
      {==}
    case True{} Nt.Wd.num{_}:
      {==}
    case True{} Nt.Wd.arr{_, _, _, _}:
      {==}
    case True{} Nt.Wd.flat{_, _}:
      {==}
    case True{} Nt.Wd.slot{_, _}:
      {==}
    case True{} Nt.Wd.raw{_}:
      {==}

def field.of(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Exp.field.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, k, w, i) == Ck.Exp.field.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, k, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      field.if(lo, seen, off, shut, forks, marks, p, n9, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i, fit)
    case None{}:
      {==}

def byte.at(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd, +fit: Sp.Le(pages, p)) -> {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Some{Nt.Wd.adr{b}}, Some{y}) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, Some{Nt.Wd.adr{b}}, Some{y}) : Maybe<&2, Nt.Wd>}:
  match y:
    case Nt.Wd.num{+n}:
      byte(lo, seen, off, shut, forks, marks, p, n9, m, pages, Nt.Place.of(n, b), fit)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.in(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd, +fit: Sp.Le(pages, p)) -> {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Some{x}, Some{y}) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, Some{x}, Some{y}) : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.adr{+b}:
      byte.at(lo, seen, off, shut, forks, marks, p, n9, m, pages, b, y, fit)
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.none(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Some{x}, None{}) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, Some{x}, None{}) : Maybe<&2, Nt.Wd>}:
  match x:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

def byte.of(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +m: Ck.Words(), +pages: Nat, x: Maybe<&2, Nt.Wd>, y: Maybe<&2, Nt.Wd>, +fit: Sp.Le(pages, p)) -> {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, x, y) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, x, y) : Maybe<&2, Nt.Wd>}:
  match x y:
    case Some{+a} Some{+b}:
      byte.in(lo, seen, off, shut, forks, marks, p, n9, m, pages, a, b, fit)
    case Some{+a} None{}:
      byte.none(lo, seen, off, shut, forks, marks, p, n9, m, pages, a)
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

# FACT
def exp(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, e, ls, m, gs, pages) == Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), e, ls, m, gs, pages) : Maybe<&2, Nt.Wd>}:
  match e:
    case Nt.Exp.loc{_}:
      {==}
    case Nt.Exp.imm{_}:
      {==}
    case Nt.Exp.reg{_}:
      {==}
    case Nt.Exp.load{+x, +i}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, x, ls, m, gs, pages, fit) : {Ck.Exp.load.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), i) == Ck.Exp.load.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, _, i) : Maybe<&2, Nt.Wd>}
      load.of(lo, seen, off, shut, forks, marks, p, n9, m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), i, fit)
    case Nt.Exp.field{+k, +x, +i}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, x, ls, m, gs, pages, fit) : {Ck.Exp.field.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, k, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), i) == Ck.Exp.field.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, k, _, i) : Maybe<&2, Nt.Wd>}
      field.of(lo, seen, off, shut, forks, marks, p, n9, m, pages, k, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), i, fit)
    case Nt.Exp.byte{+x, +y}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, x, ls, m, gs, pages, fit) : {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, _, Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), y, ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %exp(lo, seen, off, shut, forks, marks, p, n9, y, ls, m, gs, pages, fit) : {Ck.Exp.byte.run(Ck.Rule{lo, seen, off, shut, forks, marks}, m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)) == Ck.Exp.byte.run(High(lo, seen, off, shut, forks, marks, p, n9), m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), _) : Maybe<&2, Nt.Wd>}
      byte.of(lo, seen, off, shut, forks, marks, p, n9, m, pages, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages), fit)
    case Nt.Exp.op{+q, +x, +y}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, x, ls, m, gs, pages, fit) : {Nt.Exp.op.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)) == Nt.Exp.op.run(q, _, Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), y, ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %exp(lo, seen, off, shut, forks, marks, p, n9, y, ls, m, gs, pages, fit) : {Nt.Exp.op.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)) == Nt.Exp.op.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), _) : Maybe<&2, Nt.Wd>}
      {==}
    case Nt.Exp.if{+q, +x, +y, +a, +b}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, x, ls, m, gs, pages, fit) : {Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, a, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, b, ls, m, gs, pages)) == Nt.Exp.if.run(Nt.Exp.test.run(q, _, Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), y, ls, m, gs, pages)), Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), a, ls, m, gs, pages), Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), b, ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %exp(lo, seen, off, shut, forks, marks, p, n9, y, ls, m, gs, pages, fit) : {Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, a, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, b, ls, m, gs, pages)) == Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), _), Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), a, ls, m, gs, pages), Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), b, ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %exp(lo, seen, off, shut, forks, marks, p, n9, a, ls, m, gs, pages, fit) : {Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, a, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, b, ls, m, gs, pages)) == Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), _, Ck.Exp.run(High(lo, seen, off, shut, forks, marks, p, n9), b, ls, m, gs, pages)) : Maybe<&2, Nt.Wd>}
      %exp(lo, seen, off, shut, forks, marks, p, n9, b, ls, m, gs, pages, fit) : {Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, a, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, b, ls, m, gs, pages)) == Nt.Exp.if.run(Nt.Exp.test.run(q, Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, x, ls, m, gs, pages), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, y, ls, m, gs, pages)), Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, a, ls, m, gs, pages), _) : Maybe<&2, Nt.Wd>}
      {==}

def exps(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +fit: Sp.Le(pages, p)) -> {Ck.Exp.runs(Ck.Rule{lo, seen, off, shut, forks, marks}, es, ls, m, gs, pages) == Ck.Exp.runs(High(lo, seen, off, shut, forks, marks, p, n9), es, ls, m, gs, pages) : Maybe<&2, List<&2, Nt.Wd>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      %exp(lo, seen, off, shut, forks, marks, p, n9, e, ls, m, gs, pages, fit) : {Nt.Wds.cons(Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, e, ls, m, gs, pages), Ck.Exp.runs(Ck.Rule{lo, seen, off, shut, forks, marks}, rest, ls, m, gs, pages)) == Nt.Wds.cons(_, Ck.Exp.runs(High(lo, seen, off, shut, forks, marks, p, n9), rest, ls, m, gs, pages)) : Maybe<&2, List<&2, Nt.Wd>>}
      %exps(lo, seen, off, shut, forks, marks, p, n9, rest, ls, m, gs, pages, fit) : {Nt.Wds.cons(Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, e, ls, m, gs, pages), Ck.Exp.runs(Ck.Rule{lo, seen, off, shut, forks, marks}, rest, ls, m, gs, pages)) == Nt.Wds.cons(Ck.Exp.run(Ck.Rule{lo, seen, off, shut, forks, marks}, e, ls, m, gs, pages), _) : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def s.exp(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, s: Nt.State, +e: Nt.Exp, +ls: Ck.Words(), fit: Fit(p, s)) -> {Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls) == Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls) : Maybe<&2, Nt.Wd>}:
  match s fit:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{f, _}:
      exp(lo, seen, off, shut, forks, marks, p, n9, e, ls, m, gs, pages, f)

def s.exps(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words(), fit: Fit(p, s)) -> {Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls) == Ck.State.exps(High(lo, seen, off, shut, forks, marks, p, n9), s, es, ls) : Maybe<&2, List<&2, Nt.Wd>>}:
  match s fit:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{f, _}:
      exps(lo, seen, off, shut, forks, marks, p, n9, es, ls, m, gs, pages, f)

def s.test(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words(), +fit: Fit(p, s)) -> {Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls) == Ck.State.test(High(lo, seen, off, shut, forks, marks, p, n9), s, t, x, y, ls) : Maybe<&2, Bool>}:
  %s.exp(lo, seen, off, shut, forks, marks, p, n9, s, x, ls, fit) : {Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls) == Nt.Exp.test.run(t, _, Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, y, ls)) : Maybe<&2, Bool>}
  %s.exp(lo, seen, off, shut, forks, marks, p, n9, s, y, ls, fit) : {Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls) == Nt.Exp.test.run(t, Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls), _) : Maybe<&2, Bool>}
  {==}

# Stores and cells
# ----------------

def BothS(+p: Nat, +r: Maybe<&2, Nt.State>, +q: Maybe<&2, Nt.State>) -> Data:
  Sp.And({r == q : Maybe<&2, Nt.State>}, Fitted.state(p, r))

def BothM(+p: Nat, +r: Nt.Made, +q: Nt.Made) -> Data:
  Sp.And({r == q : Nt.Made}, Fitted.made(p, r))

def pick.state(b: Bool, +p: Nat, +r: Maybe<&2, Nt.State>, f: Fitted.state(p, r)) -> Fitted.state(p, Bool.pick(Maybe<&2, Nt.State>, b, r, None{})):
  match b:
    case True{}:
      f
    case False{}:
      Unit{}

def pick.made(b: Bool, +p: Nat, +r: Nt.Made, f: Fitted.made(p, r)) -> Fitted.made(p, Bool.pick(Nt.Made, b, r, Nt.Made.wrong{})):
  match b:
    case True{}:
      f
    case False{}:
      Unit{}

def store.if(ok: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +a: Nat, +w: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +e: {(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at()))) == ok : Bool}) ->
  BothS(p, Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{}), Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok(High(lo, seen, off, shut, forks, marks, p, n9), a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{})):
  match ok:
    case True{}:
      +lt = K.le.trans(1n+a, Nat.mul(pages, Nt.Page.words()), End(p), K.lt.le(a, Nat.mul(pages, Nt.Page.words()), and.fst(Nt.Mem.has(a, pages), Bool.not(Nat.is_eq(a, Nt.Flat.at())), e)), mul.le(pages, p, Nt.Page.words(), f))
      +s2 = {Some{Nt.State{Nt.Wds.set(m, a, w), gs, pages, max, oks}} : Maybe<&2, Nt.State>}
      ((%put(lo, seen, off, shut, forks, marks, p, n9, a, lt) : {Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), s2, None{}) == Bool.pick(Maybe<&2, Nt.State>, _, s2, None{}) : Maybe<&2, Nt.State>}; {==}), pick.state(Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), p, s2, (f, g)))
    case False{}:
      (none(Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), Ck.Put.ok(High(lo, seen, off, shut, forks, marks, p, n9), a), Nt.State), pick.state(Ck.Put.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), p, None{}, Unit{}))

def store(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, s: Nt.State, +a: Nat, +w: Nt.Wd, fit: Fit(p, s)) -> BothS(p, Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, w), Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, a, w)):
  match s fit:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+f, +g}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), lo, seen, off, shut, forks, marks, p, n9, a, w, m, gs, pages, max, oks, f, g, {==})

def byte.same(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == Ck.Byte.ok(High(lo, seen, off, shut, forks, marks, p, n9), x) : Bool}:
  %put(lo, seen, off, shut, forks, marks, p, n9, x, h) : {Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, x) == (Ck.Past0(marks, x) && _) : Bool}
  {==}

def byte.if(ok: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +a: Nat, +w: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +e: {(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at()))) == ok : Bool}) ->
  BothS(p, Bool.pick(Maybe<&2, Nt.State>, Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{}), Bool.pick(Maybe<&2, Nt.State>, Ck.Byte.ok(High(lo, seen, off, shut, forks, marks, p, n9), a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{})):
  match ok:
    case True{}:
      +lt = K.le.trans(1n+a, Nat.mul(pages, Nt.Page.words()), End(p), K.lt.le(a, Nat.mul(pages, Nt.Page.words()), and.fst(Nt.Mem.has(a, pages), Bool.not(Nat.is_eq(a, Nt.Flat.at())), e)), mul.le(pages, p, Nt.Page.words(), f))
      +s2 = {Some{Nt.State{Nt.Wds.set(m, a, w), gs, pages, max, oks}} : Maybe<&2, Nt.State>}
      ((%byte.same(lo, seen, off, shut, forks, marks, p, n9, a, lt) : {Bool.pick(Maybe<&2, Nt.State>, Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), s2, None{}) == Bool.pick(Maybe<&2, Nt.State>, _, s2, None{}) : Maybe<&2, Nt.State>}; {==}), pick.state(Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), p, s2, (f, g)))
    case False{}:
      (none(Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), Ck.Byte.ok(High(lo, seen, off, shut, forks, marks, p, n9), a), Nt.State), pick.state(Ck.Byte.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a), p, None{}, Unit{}))

def byte0(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, s: Nt.State, +a: Nat, +w: Nt.Wd, fit: Fit(p, s)) -> BothS(p, Ck.State.byte(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, w), Ck.State.byte(High(lo, seen, off, shut, forks, marks, p, n9), s, a, w)):
  match s fit:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+f, +g}:
      byte.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), lo, seen, off, shut, forks, marks, p, n9, a, w, m, gs, pages, max, oks, f, g, {==})

def put.of(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat, +fit: Fit(p, s)) -> BothS(p, Ck.State.put.of(Ck.Rule{lo, seen, off, shut, forks, marks}, w, s, a), Ck.State.put.of(High(lo, seen, off, shut, forks, marks, p, n9), w, s, a)):
  match w:
    case Some{+x}:
      byte0(lo, seen, off, shut, forks, marks, p, n9, s, a, x, fit)
    case None{}:
      ({==}, Unit{})

def s.put(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +s: Nt.State, q: Nt.Place, +b: Word(8n), +fit: Fit(p, s)) -> BothS(p, Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, q, b), Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, q, b)):
  match q:
    case Nt.Place{+a, +i}:
      put.of(lo, seen, off, shut, forks, marks, p, n9, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a, fit)

def fork(forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +p: Nat, +n9: Nat, t: Nt.Cell, +a: Nat) -> {Ck.Fork.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, a) == Ck.Fork.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, a) : Bool}:
  match forks t:
    case None{} _:
      {==}
    case Some{_} Nt.Cell.frame{}:
      {==}
    case Some{_} Nt.Cell.ctor{_, _}:
      {==}
    case Some{_} Nt.Cell.pair{_}:
      {==}
    case Some{_} Nt.Cell.con{}:
      {==}
    case Some{_} Nt.Cell.fun{}:
      {==}
    case Some{_} Nt.Cell.exp{}:
      {==}

def wrong(b: Bool, c: Bool) -> {Bool.pick(Nt.Made, b, Nt.Made.wrong{}, Nt.Made.wrong{}) == Bool.pick(Nt.Made, c, Nt.Made.wrong{}, Nt.Made.wrong{}) : Nt.Made}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def wrong.fit(b: Bool, +p: Nat) -> Fitted.made(p, Bool.pick(Nt.Made, b, Nt.Made.wrong{}, Nt.Made.wrong{})):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def cell.if(ok: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +t: Nt.Cell, +ws: Ck.Words(), +h: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p),
  +e: {((Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, ws), h), Nat.mul(pages, Nt.Page.words()))) && Nt.Cell.fits(t, List.length(&2, Nt.Wd, ws), ws)) == ok : Bool}) ->
  BothM(p, Bool.pick(Nt.Made, Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, List.length(&2, Nt.Wd, ws)), Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks), Nt.Made.wrong{}), Bool.pick(Nt.Made, Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, h, List.length(&2, Nt.Wd, ws)), Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks), Nt.Made.wrong{})):
  match ok:
    case True{}:
      +n = List.length(&2, Nt.Wd, ws)
      +A = Nat.is_lt(Nt.Flat.at(), h)
      +B = Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words()))
      +le = K.le.trans(Nat.add(n, h), Nat.mul(pages, Nt.Page.words()), End(p), and.snd(A, B, and.fst(A && B, Nt.Cell.fits(t, n, ws), e)), mul.le(pages, p, Nt.Page.words(), f))
      +u = Nt.State.cell.if(True{}, t, ws, h, m, gs, pages, max, oks)
      ((%fork(forks, marks, lo, seen, off, shut, p, n9, t, h) : {Bool.pick(Nt.Made, Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, n), u, Nt.Made.wrong{}) == Bool.pick(Nt.Made, _ && Ck.Puts.ok(High(lo, seen, off, shut, forks, marks, p, n9), h, n), u, Nt.Made.wrong{}) : Nt.Made};
        %puts(lo, seen, off, shut, forks, marks, p, n9, h, n, le) : {Bool.pick(Nt.Made, Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, n), u, Nt.Made.wrong{}) == Bool.pick(Nt.Made, Ck.Fork.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h) && _, u, Nt.Made.wrong{}) : Nt.Made}; {==}), pick.made(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, n), p, u, (f, g)))
    case False{}:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, h, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, h, List.length(&2, Nt.Wd, ws)), p))

def cell(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, s: Nt.State, +t: Nt.Cell, +ws: Ck.Words(), fit: Fit(p, s)) -> BothM(p, Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws)):
  match s fit:
    case Nt.State{+m, Con{Nt.Wd.adr{+h}, +gs}, +pages, +max, +oks} Tuple{+f, +g}:
      +n = List.length(&2, Nt.Wd, ws)
      cell.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), lo, seen, off, shut, forks, marks, p, n9, t, ws, h, m, gs, pages, max, oks, f, g, {==})
    case Nt.State{_, Nil{}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.ptr{_, _, _, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.ctor{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.odd{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.lab{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.rfl{}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.opq{}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.nil{}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.nat{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.word{_, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.u32{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.fun{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.exp{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.none{}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.hdr{_, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.fwd{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.num{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.arr{_, _, _, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.flat{_, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.slot{_, _}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
    case Nt.State{_, Con{Nt.Wd.raw{_}, _}, _, _, _} _:
      (wrong(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(High(lo, seen, off, shut, forks, marks, p, n9), t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, t, 0n, List.length(&2, Nt.Wd, ws)), p))

def set(s: Nt.State, +p: Nat, +i: Nat, +w: Nt.Wd, fit: Fit(p, s)) -> Fit(p, Nt.State.set(s, i, w)):
  match s:
    case Nt.State{_, _, _, _, _}:
      fit

def grow.ok(ok: Bool, +p: Nat, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +le: Sp.Le(Nat.add(n, pages), max)) -> Fitted.made(p, Nt.State.grow.ok(ok, n, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      (K.le.trans(Nat.add(n, pages), max, p, le, g), g)
    case False{}:
      (f, g)

def grow.if(in: Bool, +p: Nat, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +e: {Nat.is_le(Nat.add(n, pages), max) == in : Bool}) -> Fitted.made(p, Nt.State.grow.if(in, n, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{ok, +rest}:
      grow.ok(ok, p, n, m, gs, pages, max, rest, f, g, e)
    case True{} Nil{}:
      grow.ok(True{}, p, n, m, gs, pages, max, Nil{}, f, g, e)
    case False{} _:
      (f, g)

def grow(s: Nt.State, +p: Nat, +n: Nat, fit: Fit(p, s)) -> Fitted.made(p, Nt.State.grow(s, n)):
  match s fit:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{f, g}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), p, n, m, gs, pages, max, oks, f, g, {==})

def flat.of(w: Maybe<&2, Nt.Wd>, s: Nt.State, +p: Nat, fit: Fit(p, s)) -> Fitted.state(p, Nt.State.flat.of(w, s)):
  match w s:
    case Some{_} Nt.State{_, _, _, _, _}:
      fit
    case None{} Nt.State{_, _, _, _, _}:
      Unit{}

def flat.grow.ok(ok: Bool, +p: Nat, +n: Nat, +f0: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, fit: Sp.And(Sp.Le(pages, p), Sp.Le(max, p))) -> Fitted.made(p, Nt.State.flat.grow.ok(ok, n, f0, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      fit
    case False{}:
      fit

def flat.grow.if(in: Bool, +p: Nat, +n: Nat, +f0: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, fit: Sp.And(Sp.Le(pages, p), Sp.Le(max, p))) -> Fitted.made(p, Nt.State.flat.grow.if(in, n, f0, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{ok, +rest}:
      flat.grow.ok(ok, p, n, f0, m, gs, pages, max, rest, fit)
    case True{} Nil{}:
      flat.grow.ok(True{}, p, n, f0, m, gs, pages, max, Nil{}, fit)
    case False{} _:
      fit

def flat.grow(s: Nt.State, +p: Nat, +n: Nat, fit: Fit(p, s)) -> Fitted.made(p, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +f0 = Nt.Mem.get(m, Nt.Flat.at())
      flat.grow.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(f0)), max), p, n, f0, m, gs, pages, max, oks, fit)

# Results
# -------

def r.word(a: Maybe<&2, Nt.Wd>, +p: Nat, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, k: @+b: Nt.Wd -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.word(a, f), Nt.Res.word(a, g)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      ({==}, Unit{})

def r.words(a: Maybe<&2, List<&2, Nt.Wd>>, +p: Nat, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, k: @+b: List<&2, Nt.Wd> -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.words(a, f), Nt.Res.words(a, g)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      ({==}, Unit{})

def r.code(a: Maybe<&2, Nt.Ins>, +p: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+b: Nt.Ins -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.code(a, f), Nt.Res.code(a, g)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      ({==}, Unit{})

def r.place(a: Maybe<&2, Nt.Place>, +p: Nat, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, k: @+b: Nt.Place -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.place(a, f), Nt.Res.place(a, g)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      ({==}, Unit{})

def r.adr(a: Maybe<&2, Nat>, +p: Nat, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+b: Nat -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.adr(a, f), Nt.Res.adr(a, g)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      ({==}, Unit{})

def r.num.at(a: Nt.Wd, +p: Nat, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+b: Nat -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.num(Some{a}, f), Nt.Res.num(Some{a}, g)):
  match a:
    case Nt.Wd.num{+b}:
      k(b)
    case Nt.Wd.ptr{_, _, _, _}:
      ({==}, Unit{})
    case Nt.Wd.ctor{_}:
      ({==}, Unit{})
    case Nt.Wd.odd{_}:
      ({==}, Unit{})
    case Nt.Wd.lab{_}:
      ({==}, Unit{})
    case Nt.Wd.rfl{}:
      ({==}, Unit{})
    case Nt.Wd.opq{}:
      ({==}, Unit{})
    case Nt.Wd.nil{}:
      ({==}, Unit{})
    case Nt.Wd.nat{_}:
      ({==}, Unit{})
    case Nt.Wd.word{_, _}:
      ({==}, Unit{})
    case Nt.Wd.u32{_}:
      ({==}, Unit{})
    case Nt.Wd.fun{_}:
      ({==}, Unit{})
    case Nt.Wd.exp{_}:
      ({==}, Unit{})
    case Nt.Wd.none{}:
      ({==}, Unit{})
    case Nt.Wd.hdr{_, _}:
      ({==}, Unit{})
    case Nt.Wd.fwd{_}:
      ({==}, Unit{})
    case Nt.Wd.adr{_}:
      ({==}, Unit{})
    case Nt.Wd.arr{_, _, _, _}:
      ({==}, Unit{})
    case Nt.Wd.flat{_, _}:
      ({==}, Unit{})
    case Nt.Wd.slot{_, _}:
      ({==}, Unit{})
    case Nt.Wd.raw{_}:
      ({==}, Unit{})

def r.byte.word(n: Nat, w: Word(n), +p: Nat, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, w}}, g)):
  match n w:
    case 0n _:
      ({==}, Unit{})
    case 1n _:
      ({==}, Unit{})
    case 2n _:
      ({==}, Unit{})
    case 3n _:
      ({==}, Unit{})
    case 4n _:
      ({==}, Unit{})
    case 5n _:
      ({==}, Unit{})
    case 6n _:
      ({==}, Unit{})
    case 7n _:
      ({==}, Unit{})
    case 8n +b:
      k(b)
    case 9n+_ _:
      ({==}, Unit{})

def r.byte.at(a: Nt.Wd, +p: Nat, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.byte(Some{a}, f), Nt.Res.byte(Some{a}, g)):
  match a:
    case Nt.Wd.word{+n, +w}:
      r.byte.word(n, w, p, f, g, k)
    case Nt.Wd.ptr{_, _, _, _}:
      ({==}, Unit{})
    case Nt.Wd.ctor{_}:
      ({==}, Unit{})
    case Nt.Wd.odd{_}:
      ({==}, Unit{})
    case Nt.Wd.lab{_}:
      ({==}, Unit{})
    case Nt.Wd.rfl{}:
      ({==}, Unit{})
    case Nt.Wd.opq{}:
      ({==}, Unit{})
    case Nt.Wd.nil{}:
      ({==}, Unit{})
    case Nt.Wd.nat{_}:
      ({==}, Unit{})
    case Nt.Wd.u32{_}:
      ({==}, Unit{})
    case Nt.Wd.fun{_}:
      ({==}, Unit{})
    case Nt.Wd.exp{_}:
      ({==}, Unit{})
    case Nt.Wd.none{}:
      ({==}, Unit{})
    case Nt.Wd.hdr{_, _}:
      ({==}, Unit{})
    case Nt.Wd.fwd{_}:
      ({==}, Unit{})
    case Nt.Wd.adr{_}:
      ({==}, Unit{})
    case Nt.Wd.num{_}:
      ({==}, Unit{})
    case Nt.Wd.arr{_, _, _, _}:
      ({==}, Unit{})
    case Nt.Wd.flat{_, _}:
      ({==}, Unit{})
    case Nt.Wd.slot{_, _}:
      ({==}, Unit{})
    case Nt.Wd.raw{_}:
      ({==}, Unit{})

def r.num(a: Maybe<&2, Nt.Wd>, +p: Nat, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+b: Nat -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.num(a, f), Nt.Res.num(a, g)):
  match a:
    case Some{+b}:
      r.num.at(b, p, f, g, k)
    case None{}:
      ({==}, Unit{})

def r.byte(a: Maybe<&2, Nt.Wd>, +p: Nat, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.byte(a, f), Nt.Res.byte(a, g)):
  match a:
    case Some{+b}:
      r.byte.at(b, p, f, g, k)
    case None{}:
      ({==}, Unit{})

def r.then.same(r: Nt.Res, +p: Nat, h: Fitted(p, r), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r h:
    case Nt.Res.ret{+w, +u} h0:
      k(w)(u)(h0)
    case Nt.Res.trap{} _:
      ({==}, Unit{})
    case Nt.Res.wrong{} _:
      ({==}, Unit{})
    case Nt.Res.more{} _:
      ({==}, Unit{})

def r.then(+r: Nt.Res, -q: Nt.Res, +p: Nat, h: Both(p, r, q), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.then(r, f), Nt.Res.then(q, g)):
  match h:
    case Tuple{e, h0}:
      %e : Both(p, Nt.Res.then(r, f), Nt.Res.then(_, g))
      r.then.same(r, p, h0, f, g, k)

def r.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +u: Nt.State, +p: Nat, h: Fit(p, u), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.need.if(b, w, u, f), Nt.Res.need.if(b, w, u, g)):
  match b:
    case Some{True{}}:
      ({==}, h)
    case Some{False{}}:
      k(w)(u)(h)
    case None{}:
      ({==}, Unit{})

def r.need.same(r: Nt.Res, +p: Nat, h: Fitted(p, r), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.need(r, f), Nt.Res.need(r, g)):
  match r h:
    case Nt.Res.ret{+w, +u} h0:
      r.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, p, h0, f, g, k)
    case Nt.Res.trap{} _:
      ({==}, Unit{})
    case Nt.Res.wrong{} _:
      ({==}, Unit{})
    case Nt.Res.more{} _:
      ({==}, Unit{})

def r.need(+r: Nt.Res, -q: Nt.Res, +p: Nat, h: Both(p, r, q), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.need(r, f), Nt.Res.need(q, g)):
  match h:
    case Tuple{e, h0}:
      %e : Both(p, Nt.Res.need(r, f), Nt.Res.need(_, g))
      r.need.same(r, p, h0, f, g, k)

def r.state.same(r: Maybe<&2, Nt.State>, +p: Nat, h: Fitted.state(p, r), -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+u: Nt.State -> Fit(p, u) -> Both(p, f(u), g(u))) -> Both(p, Nt.Res.state(r, f), Nt.Res.state(r, g)):
  match r h:
    case Some{+u} h0:
      k(u)(h0)
    case None{} _:
      ({==}, Unit{})

def r.state(+r: Maybe<&2, Nt.State>, -q: Maybe<&2, Nt.State>, +p: Nat, h: BothS(p, r, q), -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+u: Nt.State -> Fit(p, u) -> Both(p, f(u), g(u))) -> Both(p, Nt.Res.state(r, f), Nt.Res.state(q, g)):
  match h:
    case Tuple{e, h0}:
      %e : Both(p, Nt.Res.state(r, f), Nt.Res.state(_, g))
      r.state.same(r, p, h0, f, g, k)

def r.made.same(r: Nt.Made, +p: Nat, h: Fitted.made(p, r), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r h:
    case Nt.Made{+w, +u} h0:
      k(w)(u)(h0)
    case Nt.Made.wrong{} _:
      ({==}, Unit{})

def r.made(+r: Nt.Made, -q: Nt.Made, +p: Nat, h: BothM(p, r, q), -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))) -> Both(p, Nt.Res.made(r, f), Nt.Res.made(q, g)):
  match h:
    case Tuple{e, h0}:
      %e : Both(p, Nt.Res.made(r, f), Nt.Res.made(_, g))
      r.made.same(r, p, h0, f, g, k)

def r.if(b: Maybe<&2, Bool>, +p: Nat, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Both(p, f(Unit{}), f2(Unit{})), j: Both(p, g(Unit{}), g2(Unit{}))) -> Both(p, Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      ({==}, Unit{})

def r.fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, +p: Nat, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: @+a: Nt.Wd -> Both(p, f(a), f2(a)), j: Both(p, g(Unit{}), g2(Unit{}))) -> Both(p, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{True{}}:
      r.word(w, p, f, f2, k)
    case Some{False{}}:
      j
    case None{}:
      ({==}, Unit{})

def r.goto.if(b: Bool, +c: Nt.Ins, +p: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Both(p, f(a), g(a))) -> Both(p, Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{}:
      k(c)
    case False{}:
      ({==}, Unit{})

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, +p: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Both(p, f(a), g(a))) -> Both(p, Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      r.goto.if(Nat.is_eq(m, n), c, p, f, g, k)
    case None{}:
      ({==}, Unit{})

# The runs
# --------

# the places of a mark are all in the memory
def spots(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, ps: List<&2, Sp.Spot>, +end: Nat, +l: Sp.Le(end, End(p)), i: Bk.Inside(ps, end)) -> {Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, ps) == Ck.Spots.ok(High(lo, seen, off, shut, forks, marks, p, n9), ps) : Bool}:
  match ps i:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+a, +n}, +r} Tuple{+a1, +i1}:
      %puts(lo, seen, off, shut, forks, marks, p, n9, a, n, K.le.trans(Nat.add(n, a), end, End(p), a1, l)) : {(Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, n) && Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, r)) == (_ && Ck.Spots.ok(High(lo, seen, off, shut, forks, marks, p, n9), r)) : Bool}
      %spots(lo, seen, off, shut, forks, marks, p, n9, r, end, l, i1) : {(Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, n) && Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, r)) == (Ck.Puts.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, a, n) && _) : Bool}
      {==}

def Pages(t: Nat & (Nat & List<&2, Bool>)) -> Nat:
  (a, _) = t
  a

def Most(t: Nat & (Nat & List<&2, Bool>)) -> Nat:
  (_, b) = t
  (c, _) = b
  c

def fit.sizes(+p: Nat, +pg: Nat, +max: Nat, +oks0: List<&2, Bool>, u: Nt.State, +z: {Bk.Sizes(u) == (pg, (max, oks0)) : Nat & (Nat & List<&2, Bool>)}, f: Sp.Le(pg, p), g: Sp.Le(max, p)) -> Fit(p, u):
  match u:
    case Nt.State{+m, +gs, +pg2, +max2, +oks}:
      ((%Equal.sym(Nat, pg2, pg, Equal.cong(Nat & (Nat & List<&2, Bool>), Nat, t => Pages(t), (pg2, (max2, oks)), (pg, (max, oks0)), z)) : Sp.Le(_, p); f), (%Equal.sym(Nat, max2, max, Equal.cong(Nat & (Nat & List<&2, Bool>), Nat, t => Most(t), (pg2, (max2, oks)), (pg, (max, oks0)), z)) : Sp.Le(_, p); g))

def m.pick(b: Bool, +p: Nat, +r: Nt.Res, h: Fitted(p, r)) -> Both(p, Bool.pick(Nt.Res, b, r, Nt.Res.wrong{}), Bool.pick(Nt.Res, b, r, Nt.Res.wrong{})):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      ({==}, Unit{})

def m.meet(b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, h: Fitted(p, r)) -> Fitted(p, Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{}))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      K.p2.snd({Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{}) == Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{}) : Nt.Res}, Fitted(p, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{})), m.pick(Sm.Same(all, r), p, r, h))

def m.ok(b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, h: Fitted(p, r)) -> Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{})):
  match b:
    case True{}:
      ({==}, m.meet(Ck.Is.more(all) || Ck.Is.more(r), p, all, r, h))
    case False{}:
      ({==}, Unit{})

def m.res(+b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, -q: Nt.Res, h: Both(p, r, q)) -> Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, b, Ck.Meet(all, q), Nt.Res.wrong{})):
  (+e, f) = h
  %e : Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, b, Ck.Meet(all, _), Nt.Res.wrong{}))
  m.ok(b, p, all, r, f)

def m.run(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, e: Maybe<&2, Bm.Entry>, s: Nt.State, +ps: List<&2, Sp.Spot>, +all: Nt.Res, k: Bk.Sized(e, s, ps), f: Fit(p, s), go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> @+fit: Fit(p, s) -> Both(p, go(ws)(s), go2(ws)(s))) -> Both(p, Ck.Mark.run(e, Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, ps), all, go), Ck.Mark.run(e, Ck.Spots.ok(High(lo, seen, off, shut, forks, marks, p, n9), ps), all, go2)):
  match e s k f:
    case Some{Bm.Entry{+ws, +u}} Nt.State{+m, +gs, +pg, +max, +oks} Tuple{+z, +i} Tuple{+f1, +f2}:
      %spots(lo, seen, off, shut, forks, marks, p, n9, ps, Nat.mul(pg, Nt.Page.words()), mul.le(pg, p, Nt.Page.words(), f1), i) : Both(p, Ck.Mark.run(Some{Bm.Entry{ws, u}}, Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, ps), all, go), Ck.Mark.run(Some{Bm.Entry{ws, u}}, _, all, go2))
      m.res(Ck.Spots.ok(Ck.Rule{lo, seen, off, shut, forks, marks}, ps), p, all, go(ws)(u), go2(ws)(u), h(ws)(u)(fit.sizes(p, pg, max, oks, u, z, f1, f2)))
    case None{} _ _ _:
      ({==}, Unit{})

def call.if(b: Bool, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, +e: {(marks && Ck.Is.bulk(f)) == b : Bool}, +fit: Fit(p, s), go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> @+fit: Fit(p, s) -> Both(p, go(ws)(s), go2(ws)(s))) -> Both(p, Ck.Call.if(b, Ck.Rule{lo, seen, off, shut, forks, marks}, f, ws, s, all, go), Ck.Call.if(b, High(lo, seen, off, shut, forks, marks, p, n9), f, ws, s, all, go2)):
  match b:
    case True{}:
      m.run(lo, seen, off, shut, forks, marks, p, n9, Bm.Fn.entry(f, ws, s), s, Bm.Fn.writes(f, ws, s), all, Bk.sized(f, ws, s, K.and.r(marks, Ck.Is.bulk(f), e)), fit, go, go2, h)
    case False{}:
      h(ws)(s)(fit)

# a call, also one that comes to a mark
def call(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, +fit: Fit(p, s), go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> @+fit: Fit(p, s) -> Both(p, go(ws)(s), go2(ws)(s))) -> Both(p, Ck.Call.run(Ck.Rule{lo, seen, off, shut, forks, marks}, f, ws, s, all, go), Ck.Call.run(High(lo, seen, off, shut, forks, marks, p, n9), f, ws, s, all, go2)):
  call.if(marks && Ck.Is.bulk(f), lo, seen, off, shut, forks, marks, p, n9, f, ws, s, all, {==}, fit, go, go2, h)

def named.same(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, +fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> {Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, m) == Ck.Plain.named(High(lo, seen, off, shut, forks, marks, p, n9), fs, m) : Maybe<&2, Nt.Fun>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# FACT
def ins(+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +marks: Bool, +p: Nat, +n9: Nat, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +fit: Fit(p, s)) -> Both(p, Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, n, c, ls, s, fs), Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Res.word(_, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, fit)))
    case 1n+(+q) Nt.Ins.let{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Res.word(_, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs, fit)))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      (%s.test(lo, seen, off, shut, forks, marks, p, n9, s, t, x, y, ls, fit) : Both(p, Nt.Res.if(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, h, ls, s, fs), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, m, ls, s, fs)), Nt.Res.if(_, z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, h, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, m, ls, s, fs))); r.if(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), p, z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, h, ls, s, fs), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, m, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, h, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, m, ls, s, fs), ins(lo, seen, off, shut, forks, marks, p, n9, 0n, h, ls, s, fs, fit), ins(lo, seen, off, shut, forks, marks, p, n9, 0n, m, ls, s, fs, fit)))
    case 1n+(+q) Nt.Ins.if{+t, +x, +y, +h, +m}:
      (%s.test(lo, seen, off, shut, forks, marks, p, n9, s, t, x, y, ls, fit) : Both(p, Nt.Res.if(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, h, ls, s, fs), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, m, ls, s, fs)), Nt.Res.if(_, z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, h, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, m, ls, s, fs))); r.if(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), p, z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, h, ls, s, fs), z => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, m, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, h, ls, s, fs), z => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, m, ls, s, fs), ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, h, ls, s, fs, fit), ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, m, ls, s, fs, fit)))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.words(_, ws => Nt.Res.made(Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), p, cell(lo, seen, off, shut, forks, marks, p, n9, s, t, ws, fit), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 1n+(+q) Nt.Ins.cell{+t, +es, +d}:
      (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.words(_, ws => Nt.Res.made(Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), ws => Nt.Res.made(Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, ws), Ck.State.cell(High(lo, seen, off, shut, forks, marks, p, n9), s, t, ws), p, cell(lo, seen, off, shut, forks, marks, p, n9, s, t, ws, fit), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)))), Nt.Res.adr(Nt.Wd.plus(_, i), b => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs))))); r.adr(Nt.Wd.plus(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), i), p, b => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs))), +b => (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs))), Nt.Res.word(_, w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)), +w => r.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), p, store(lo, seen, off, shut, forks, marks, p, n9, s, b, w, fit), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, ls, u, fs, fit2))))))
    case 1n+(+q) Nt.Ins.store{+a, +i, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.adr(Nt.Wd.plus(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), i), b => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)))), Nt.Res.adr(Nt.Wd.plus(_, i), b => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs))))); r.adr(Nt.Wd.plus(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), i), p, b => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs))), b => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs))), +b => (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs))), Nt.Res.word(_, w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)), w => Nt.Res.state(Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)), +w => r.state(Ck.State.store(Ck.Rule{lo, seen, off, shut, forks, marks}, s, b, w), Ck.State.store(High(lo, seen, off, shut, forks, marks, p, n9), s, b, w), p, store(lo, seen, off, shut, forks, marks, p, n9, s, b, w, fit), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, ls, u, fs, fit2))))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, Nt.State.set(s, i, w), fs)), Nt.Res.word(_, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, Nt.State.set(s, i, w), fs))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, Nt.State.set(s, i, w), fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, ls, Nt.State.set(s, i, w), fs, set(s, p, i, w, fit))))
    case 1n+(+q) Nt.Ins.set{+i, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, Nt.State.set(s, i, w), fs)), Nt.Res.word(_, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, Nt.State.set(s, i, w), fs))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, Nt.State.set(s, i, w), fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, Nt.State.set(s, i, w), fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, ls, Nt.State.set(s, i, w), fs, set(s, p, i, w, fit))))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)))), Nt.Res.place(Nt.Wd.place(_, Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs))))); (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, x, ls, fit) : Both(p, Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)))), Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), _), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs))))); r.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p, p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs))), +p9 => (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs))), Nt.Res.byte(_, b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)))); r.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)), +b => r.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), p, s.put(lo, seen, off, shut, forks, marks, p, n9, s, p9, b, fit), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, ls, u, fs, fit2)))))))
    case 1n+(+q) Nt.Ins.put{+a, +x, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)))), Nt.Res.place(Nt.Wd.place(_, Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs))))); (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, x, ls, fit) : Both(p, Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)))), Nt.Res.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), _), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs))))); r.place(Nt.Wd.place(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, x, ls)), p, p9 => Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs))), p9 => Nt.Res.byte(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, e, ls), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs))), +p9 => (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs))), Nt.Res.byte(_, b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)))); r.byte(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, b => Nt.Res.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)), b => Nt.Res.state(Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)), +b => r.state(Ck.State.put(Ck.Rule{lo, seen, off, shut, forks, marks}, s, p9, b), Ck.State.put(High(lo, seen, off, shut, forks, marks, p, n9), s, p9, b), p, s.put(lo, seen, off, shut, forks, marks, p, n9, s, p9, b, fit), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, ls, u, fs, fit2)))))))
    case 0n Nt.Ins.grow{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)))); r.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), p, ({==}, grow(s, p, k, fit)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 1n+(+q) Nt.Ins.grow{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.num(_, k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))); r.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), Nt.State.grow(s, k), p, ({==}, grow(s, p, k, fit)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.num(_, k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)))); r.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), p, ({==}, flat.grow(s, p, k, fit)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 1n+(+q) Nt.Ins.flat_grow{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), Nt.Res.num(_, k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))); r.num(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), Nt.State.flat.grow(s, k), p, ({==}, flat.grow(s, p, k, fit)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))
    case 0n Nt.Ins.flat_get{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls)), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), _), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs))); r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls)), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, fit)))
    case 1n+(+q) Nt.Ins.flat_get{+e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls)), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), _), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs))); r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls)), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs, fit)))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs))), Nt.Res.word(_, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), p, (Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit)), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s, p, fit)), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, ls, u, fs, fit2))))
    case 1n+(+q) Nt.Ins.flat_set{+a, +e, +d}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs))), Nt.Res.word(_, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s), Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w), s), p, (Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.State>, z => Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), z, w), s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit)), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w), s, p, fit)), u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, ls, u, fs), u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, ls, u, fs), +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, ls, u, fs, fit2))))
    case 0n Nt.Ins.call{_, _, _}:
      ({==}, Unit{})
    case 1n+(+q) Nt.Ins.call{+f, +es, +d}:
      (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(Ck.Rule{lo, seen, off, shut, forks, marks}, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws2, s0, fs)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))), Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(High(lo, seen, off, shut, forks, marks, p, n9), Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws2, s0, fs)), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(Ck.Rule{lo, seen, off, shut, forks, marks}, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws2, s0, fs)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(High(lo, seen, off, shut, forks, marks, p, n9), Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws2, s0, fs)), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), p, b => Nt.Res.then(Ck.Call.run(Ck.Rule{lo, seen, off, shut, forks, marks}, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws2, s0, fs)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.then(Ck.Call.run(High(lo, seen, off, shut, forks, marks, p, n9), Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws2, s0, fs)), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(Ck.Rule{lo, seen, off, shut, forks, marks}, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws2, s0, fs)), Ck.Call.run(High(lo, seen, off, shut, forks, marks, p, n9), Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws2, s0, fs)), p, call(lo, seen, off, shut, forks, marks, p, n9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(q, b, ws, s, fs), fit, +ws2 => +s0 => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws2, s0, fs), +ws2 => +s0 => +fit0 => ins(lo, seen, off, shut, forks, marks, p, n9, q, b, ws2, s0, fs, fit0)), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs, fit2)))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      (%s.test(lo, seen, off, shut, forks, marks, p, n9, s, t, x, y, ls, fit) : Both(p, Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}), Nt.Res.fix(_, Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{})); (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}), Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), _, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{})); r.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => ins(lo, seen, off, shut, forks, marks, p, n9, 0n, d, Nt.Wds.snoc(ls, w), s, fs, fit), ({==}, Unit{}))))
    case 1n+(+q) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      (%s.test(lo, seen, off, shut, forks, marks, p, n9, s, t, x, y, ls, fit) : Both(p, Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))))), Nt.Res.fix(_, Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, a, ls), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(High(lo, seen, off, shut, forks, marks, p, n9), s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))))); (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, a, ls, fit) : Both(p, Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))))), Nt.Res.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), _, w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(High(lo, seen, off, shut, forks, marks, p, n9), s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))))); r.fix(Ck.State.test(Ck.Rule{lo, seen, off, shut, forks, marks}, s, t, x, y, ls), Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, a, ls), p, w => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))), w => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(High(lo, seen, off, shut, forks, marks, p, n9), s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs, fit), (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)))), Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), p, b => Nt.Res.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), b => Nt.Res.need(Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.need(Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), p, ins(lo, seen, off, shut, forks, marks, p, n9, q, b, ws, s, fs, fit), w => u => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), w => u => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), 1n+q, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => +fit2 => ins(lo, seen, off, shut, forks, marks, p, n9, 1n+q, d, Nt.Wds.snoc(ls, w), u, fs, fit2))))))))
    case 0n Nt.Ins.jump{_, _}:
      ({==}, Unit{})
    case 1n+(+q) Nt.Ins.jump{+f, +es}:
      (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs))), Nt.Res.words(_, ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs)))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs)), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs)), +ws => r.code(Nt.Fun.code(Ck.Plain.find(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, f), List.length(&2, Nt.Wd, ws)), p, b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), +b => ins(lo, seen, off, shut, forks, marks, p, n9, q, b, ws, s, fs, fit))))
    case 0n Nt.Ins.goto{_, _}:
      ({==}, Unit{})
    case 1n+(+q) Nt.Ins.goto{+i, +es}:
      (%s.exps(lo, seen, off, shut, forks, marks, p, n9, s, es, ls, fit) : Both(p, Nt.Res.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), ws => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs)))), Nt.Res.words(_, ws => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, i, ls), x => Nt.Res.goto(Ck.Plain.named(High(lo, seen, off, shut, forks, marks, p, n9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs))))); r.words(Ck.State.exps(Ck.Rule{lo, seen, off, shut, forks, marks}, s, es, ls), p, ws => Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs))), ws => Nt.Res.word(Ck.State.exp(High(lo, seen, off, shut, forks, marks, p, n9), s, i, ls), x => Nt.Res.goto(Ck.Plain.named(High(lo, seen, off, shut, forks, marks, p, n9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs))), +ws => (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, i, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs))), Nt.Res.word(_, x => Nt.Res.goto(Ck.Plain.named(High(lo, seen, off, shut, forks, marks, p, n9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs)))); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, i, ls), p, x => Nt.Res.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs)), x => Nt.Res.goto(Ck.Plain.named(High(lo, seen, off, shut, forks, marks, p, n9), fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs)), +x => (%named.same(lo, seen, off, shut, forks, marks, p, n9, fs, Nt.Wd.fn(x)) : Both(p, Nt.Res.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs)), Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs))); r.goto(Ck.Plain.named(Ck.Rule{lo, seen, off, shut, forks, marks}, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), p, b => Ck.Ins.run(Ck.Rule{lo, seen, off, shut, forks, marks}, q, b, ws, s, fs), b => Ck.Ins.run(High(lo, seen, off, shut, forks, marks, p, n9), q, b, ws, s, fs), +b => ins(lo, seen, off, shut, forks, marks, p, n9, q, b, ws, s, fs, fit)))))))
    case 0n Nt.Ins.ret{+e}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.ret{w, s}), Nt.Res.word(_, w => Nt.Res.ret{w, s})); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => ({==}, fit)))
    case 1n+(+q) Nt.Ins.ret{+e}:
      (%s.exp(lo, seen, off, shut, forks, marks, p, n9, s, e, ls, fit) : Both(p, Nt.Res.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), w => Nt.Res.ret{w, s}), Nt.Res.word(_, w => Nt.Res.ret{w, s})); r.word(Ck.State.exp(Ck.Rule{lo, seen, off, shut, forks, marks}, s, e, ls), p, w => Nt.Res.ret{w, s}, w => Nt.Res.ret{w, s}, +w => ({==}, fit)))
    case 0n Nt.Ins.trap{}:
      ({==}, Unit{})
    case 1n+(+q) Nt.Ins.trap{}:
      ({==}, Unit{})
