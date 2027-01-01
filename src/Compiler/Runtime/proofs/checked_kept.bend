# A checked run leaves alone each word that its rule does not let it store
# ========================================================================
#
# For each rule o of ../../Native/proofs/checked.bend and each word x with Put.ok(o, x) false, but not the word of the flat memory (Nt.Flat.at): when the run has a result, x is in its memory what it was (FACT ins). The same for
# the run up to the first jump (FACT leg). Made by handover/inside/checked_kept.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/leg.bend as Leg
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_same.bend as Cs
import ./gc_spec.bend as Sp
import ./gc_mem.bend as M
import ../../Native/proofs/same_res.bend as Sm
import ./bulk_mark.bend as Bm
import ./bulk_kept.bend as Bk

# the word x is v in the memory that r has
def Kept(+x: Nat, +v: Nt.Wd, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, +u}:
      {Nt.State.get(u, x) == v : Nt.Wd}
    case _:
      Unit

def Kept.state(+x: Nat, +v: Nt.Wd, r: Maybe<&2, Nt.State>) -> Data:
  match r:
    case Some{+u}:
      {Nt.State.get(u, x) == v : Nt.Wd}
    case None{}:
      Unit

def Kept.made(+x: Nat, +v: Nt.Wd, r: Nt.Made) -> Data:
  match r:
    case Nt.Made{_, +u}:
      {Nt.State.get(u, x) == v : Nt.Wd}
    case Nt.Made.wrong{}:
      Unit

# THE WORD x IS NOT STORED
def No(+o: Ck.Rule, +x: Nat) -> Data:
  Sp.And({Ck.Put.ok(o, x) == False{} : Bool}, {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool})

# One step
# --------

def ne.if(b: Bool, +o: Ck.Rule, +a: Nat, +x: Nat, +e: {Nat.is_eq(a, x) == b : Bool}, h: {Ck.Put.ok(o, a) == True{} : Bool}, no: {Ck.Put.ok(o, x) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Ck.Put.ok(o, a), False{}, Equal.sym(Bool, Ck.Put.ok(o, a), True{}, h), (%Equal.sym(Nat, a, x, K.eq.nat(a, x, e)) : {Ck.Put.ok(o, _) == False{} : Bool}; no)))

def ne(+o: Ck.Rule, +a: Nat, +x: Nat, h: {Ck.Put.ok(o, a) == True{} : Bool}, no: {Ck.Put.ok(o, x) == False{} : Bool}) -> {Nat.is_eq(a, x) == False{} : Bool}:
  ne.if(Nat.is_eq(a, x), o, a, x, {==}, h, no)

def store.if(ok: Bool, +a: Nat, +w: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Nat, n: {Nat.is_eq(a, x) == False{} : Bool}) -> Kept.state(x, Nt.Mem.get(m, x), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      M.get.other(m, a, x, w, n)
    case False{}:
      Unit{}

def store.plain(s: Nt.State, +a: Nat, +w: Nt.Wd, +x: Nat, n: {Nat.is_eq(a, x) == False{} : Bool}) -> Kept.state(x, Nt.State.get(s, x), Nt.State.store(s, a, w)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, gs, pages, max, oks, x, n)

def store.pick(b: Bool, +o: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd, +x: Nat, e: {Ck.Put.ok(o, a) == b : Bool}, no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Kept.state(x, Nt.State.get(s, x), Bool.pick(Maybe<&2, Nt.State>, b, Nt.State.store(s, a, w), None{})):
  match b:
    case True{}:
      store.plain(s, a, w, x, ne(o, a, x, e, no))
    case False{}:
      Unit{}

def store(+o: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd, +x: Nat, no: No(o, x)) -> Kept.state(x, Nt.State.get(s, x), Ck.State.store(o, s, a, w)):
  (n, _) = no
  store.pick(Ck.Put.ok(o, a), o, s, a, w, x, {==}, n)

def byte.pick(b: Bool, +o: Ck.Rule, +s: Nt.State, +a: Nat, +w: Nt.Wd, +x: Nat, +no: No(o, x)) -> Kept.state(x, Nt.State.get(s, x), Bool.pick(Maybe<&2, Nt.State>, b && Ck.Put.ok(o, a), Nt.State.store(s, a, w), None{})):
  match b:
    case True{}:
      store(o, s, a, w, x, no)
    case False{}:
      Unit{}

def put.of(+o: Ck.Rule, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat, +x: Nat, no: No(o, x)) -> Kept.state(x, Nt.State.get(s, x), Ck.State.put.of(o, w, s, a)):
  match w:
    case Some{+v}:
      byte.pick(Ck.Rule.past0(o, a), o, s, a, v, x, no)
    case None{}:
      Unit{}

def put(+o: Ck.Rule, +s: Nt.State, p: Nt.Place, +b: Word(8n), +x: Nat, no: No(o, x)) -> Kept.state(x, Nt.State.get(s, x), Ck.State.put(o, s, p, b)):
  match p:
    case Nt.Place{+a, +i}:
      put.of(o, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a, x, no)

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

def less.one(i: Nat, p: Nat, h: Sp.Le(1n+i, 1n+p), ne: {Nat.is_eq(i, p) == False{} : Bool}) -> Sp.Le(1n+i, p):
  match i p h ne:
    case 0n 0n _ ne:
      K.ft(Sp.Le(1n, 0n), ne)
    case 0n 1n+r _ _:
      K.le.of_zero(r)
    case 1n+s 0n h _:
      K.ff(Sp.Le(2n+s, 0n), h)
    case 1n+s 1n+r h ne:
      less.one(s, r, h, ne)

def puts.if(s: Bool, +o: Ck.Rule, +a: Nat, +p: Nat, +i: Nat, +e: {Nat.is_eq(i, p) == s : Bool}, +lt: Sp.Le(1n+i, 1n+p), +h: {(Ck.Put.ok(o, Nat.add(p, a)) && Ck.Puts.ok(o, a, p)) == True{} : Bool}, next: Sp.Le(1n+i, p) -> {Ck.Put.ok(o, Nat.add(i, a)) == True{} : Bool}) -> {Ck.Put.ok(o, Nat.add(i, a)) == True{} : Bool}:
  match s:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Ck.Put.ok(o, Nat.add(_, a)) == True{} : Bool}
      and.fst(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)
    case False{}:
      next(less.one(i, p, lt, e))

# LEMMA. Each of n words that may be stored
def puts.at(+o: Ck.Rule, +a: Nat, n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), +h: {Ck.Puts.ok(o, a, n) == True{} : Bool}) -> {Ck.Put.ok(o, Nat.add(i, a)) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Ck.Put.ok(o, Nat.add(i, a)) == True{} : Bool}, lt)
    case 1n++p:
      puts.if(Nat.is_eq(i, p), o, a, p, i, {==}, lt, h, k => puts.at(o, a, p, i, k, and.snd(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)))

def up(n: Nat, +a: Nat) -> Sp.Le(a, Nat.add(n, a)):
  match n:
    case 0n:
      K.le.refl(a)
    case 1n++p:
      K.le.succ(a, Nat.add(p, a), up(p, a))

# the words ws from the word j of the n words at a on
def words(+o: Ck.Rule, ws: Ck.Words(), +m: Ck.Words(), +a: Nat, +j: Nat, +n: Nat, +h: {Ck.Puts.ok(o, a, n) == True{} : Bool}, +le: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), j), n), +x: Nat, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> {Nt.Mem.get(Nt.Mem.put(ws, m, Nat.add(j, a)), x) == Nt.Mem.get(m, x) : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      +l = List.length(&2, Nt.Wd, rest)
      +m2 = Nt.Wds.set(m, Nat.add(j, a), w)
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(rest, m2, Nat.add(1n+j, a)), x), Nt.Mem.get(m2, x), Nt.Mem.get(m, x),
        words(o, rest, m2, a, 1n+j, n, h, (%Equal.sym(Nat, Nat.add(l, 1n+j), 1n+Nat.add(l, j), K.add.succ(l, j)) : Sp.Le(_, n); le), x, no),
        M.get.other(m, Nat.add(j, a), x, w, ne(o, Nat.add(j, a), x, puts.at(o, a, n, j, K.le.trans(1n+j, 1n+Nat.add(l, j), n, up(l, j), le), h), no)))

def cell.if(ok: Bool, +o: Ck.Rule, +t: Nt.Cell, +ws: Ck.Words(), +a: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +h: {Ck.Puts.ok(o, a, List.length(&2, Nt.Wd, ws)) == True{} : Bool}, +x: Nat, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Kept.made(x, Nt.Mem.get(m, x), Nt.State.cell.if(ok, t, ws, a, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      +n = List.length(&2, Nt.Wd, ws)
      words(o, ws, m, a, 0n, n, h, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Sp.Le(_, n); K.le.refl(n)), x, no)
    case False{}:
      Unit{}

def cell.plain(+o: Ck.Rule, s: Nt.State, +t: Nt.Cell, +ws: Ck.Words(), h: {Ck.Puts.ok(o, Ck.State.next(s), List.length(&2, Nt.Wd, ws)) == True{} : Bool}, +x: Nat, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Kept.made(x, Nt.State.get(s, x), Nt.State.cell(s, t, ws)):
  match s h:
    case Nt.State{+m, Nil{}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.ptr{_, _, _, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.ctor{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.odd{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.lab{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.rfl{}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.opq{}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.nil{}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.nat{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.word{_, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.u32{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.fun{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.exp{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.none{}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.hdr{_, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.fwd{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.num{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.arr{_, _, _, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.flat{_, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.slot{_, _}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.raw{_}, _}, +pages, +max, +oks} _:
      Unit{}
    case Nt.State{+m, Con{Nt.Wd.adr{+a}, +gs}, +pages, +max, +oks} +h0:
      +n = List.length(&2, Nt.Wd, ws)
      cell.if(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), o, t, ws, a, m, gs, pages, max, oks, h0, x, no)

def cell.pick(b: Bool, +o: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ck.Words(), e: {Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)) == b : Bool}, +x: Nat, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Kept.made(x, Nt.State.get(s, x), Bool.pick(Nt.Made, b, Nt.State.cell(s, t, ws), Nt.Made.wrong{})):
  match b:
    case True{}:
      cell.plain(o, s, t, ws, and.snd(Ck.Fork.ok(o, t, Ck.State.next(s)), Ck.Puts.ok(o, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), e), x, no)
    case False{}:
      Unit{}

def cell(+o: Ck.Rule, +s: Nt.State, +t: Nt.Cell, +ws: Ck.Words(), +x: Nat, no: No(o, x)) -> Kept.made(x, Nt.State.get(s, x), Ck.State.cell(o, s, t, ws)):
  (+n, _) = no
  cell.pick(Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), o, s, t, ws, {==}, x, n)

def set(s: Nt.State, +i: Nat, +w: Nt.Wd, +x: Nat) -> {Nt.State.get(Nt.State.set(s, i, w), x) == Nt.State.get(s, x) : Nt.Wd}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def grow.ok(ok: Bool, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Nat) -> Kept.made(x, Nt.Mem.get(m, x), Nt.State.grow.ok(ok, n, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def grow.if(in: Bool, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, +x: Nat) -> Kept.made(x, Nt.Mem.get(m, x), Nt.State.grow.if(in, n, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{ok, +rest}:
      grow.ok(ok, n, m, gs, pages, max, rest, x)
    case True{} Nil{}:
      grow.ok(True{}, n, m, gs, pages, max, Nil{}, x)
    case False{} _:
      {==}

def grow(s: Nt.State, +n: Nat, +x: Nat) -> Kept.made(x, Nt.State.get(s, x), Nt.State.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), n, m, gs, pages, max, oks, x)

def flat.of(w: Maybe<&2, Nt.Wd>, s: Nt.State, +x: Nat, n: {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}) -> Kept.state(x, Nt.State.get(s, x), Nt.State.flat.of(w, s)):
  match w s:
    case Some{+v} Nt.State{+m, _, _, _, _}:
      M.get.other(m, Nt.Flat.at(), x, v, n)
    case None{} Nt.State{_, _, _, _, _}:
      Unit{}

def flat.grow.ok(ok: Bool, +n: Nat, +f: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +x: Nat, +ne: {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}) -> Kept.made(x, Nt.Mem.get(m, x), Nt.State.flat.grow.ok(ok, n, f, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      M.get.other(m, Nt.Flat.at(), x, Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(n, Nt.Flat.pages(f))}, ne)
    case False{}:
      {==}

def flat.grow.if(in: Bool, +n: Nat, +f: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, +x: Nat, +ne: {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}) -> Kept.made(x, Nt.Mem.get(m, x), Nt.State.flat.grow.if(in, n, f, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{ok, +rest}:
      flat.grow.ok(ok, n, f, m, gs, pages, max, rest, x, ne)
    case True{} Nil{}:
      flat.grow.ok(True{}, n, f, m, gs, pages, max, Nil{}, x, ne)
    case False{} _:
      {==}

def flat.grow(s: Nt.State, +n: Nat, +x: Nat, +ne: {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}) -> Kept.made(x, Nt.State.get(s, x), Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +f = Nt.Mem.get(m, Nt.Flat.at())
      flat.grow.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(f)), max), n, f, m, gs, pages, max, oks, x, ne)

# Results
# -------

def r.word(a: Maybe<&2, Nt.Wd>, +x: Nat, +v: Nt.Wd, -f: Nt.Wd -> Nt.Res, k: @+b: Nt.Wd -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.word(a, f)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      Unit{}

def r.words(a: Maybe<&2, List<&2, Nt.Wd>>, +x: Nat, +v: Nt.Wd, -f: List<&2, Nt.Wd> -> Nt.Res, k: @+b: List<&2, Nt.Wd> -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.words(a, f)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      Unit{}

def r.code(a: Maybe<&2, Nt.Ins>, +x: Nat, +v: Nt.Wd, -f: Nt.Ins -> Nt.Res, k: @+b: Nt.Ins -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.code(a, f)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      Unit{}

def r.place(a: Maybe<&2, Nt.Place>, +x: Nat, +v: Nt.Wd, -f: Nt.Place -> Nt.Res, k: @+b: Nt.Place -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.place(a, f)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      Unit{}

def r.adr(a: Maybe<&2, Nat>, +x: Nat, +v: Nt.Wd, -f: Nat -> Nt.Res, k: @+b: Nat -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.adr(a, f)):
  match a:
    case Some{+b}:
      k(b)
    case None{}:
      Unit{}

def r.num.at(a: Nt.Wd, +x: Nat, +v: Nt.Wd, -f: Nat -> Nt.Res, k: @+b: Nat -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.num(Some{a}, f)):
  match a:
    case Nt.Wd.num{+b}:
      k(b)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.word{_, _}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def r.byte.word(n: Nat, w: Word(n), +x: Nat, +v: Nt.Wd, -f: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f)):
  match n w:
    case 0n _:
      Unit{}
    case 1n _:
      Unit{}
    case 2n _:
      Unit{}
    case 3n _:
      Unit{}
    case 4n _:
      Unit{}
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n _:
      Unit{}
    case 8n +b:
      k(b)
    case 9n+_ _:
      Unit{}

def r.byte.at(a: Nt.Wd, +x: Nat, +v: Nt.Wd, -f: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.byte(Some{a}, f)):
  match a:
    case Nt.Wd.word{+n, +w}:
      r.byte.word(n, w, x, v, f, k)
    case Nt.Wd.ptr{_, _, _, _}:
      Unit{}
    case Nt.Wd.ctor{_}:
      Unit{}
    case Nt.Wd.odd{_}:
      Unit{}
    case Nt.Wd.lab{_}:
      Unit{}
    case Nt.Wd.rfl{}:
      Unit{}
    case Nt.Wd.opq{}:
      Unit{}
    case Nt.Wd.nil{}:
      Unit{}
    case Nt.Wd.nat{_}:
      Unit{}
    case Nt.Wd.u32{_}:
      Unit{}
    case Nt.Wd.fun{_}:
      Unit{}
    case Nt.Wd.exp{_}:
      Unit{}
    case Nt.Wd.none{}:
      Unit{}
    case Nt.Wd.hdr{_, _}:
      Unit{}
    case Nt.Wd.fwd{_}:
      Unit{}
    case Nt.Wd.adr{_}:
      Unit{}
    case Nt.Wd.num{_}:
      Unit{}
    case Nt.Wd.arr{_, _, _, _}:
      Unit{}
    case Nt.Wd.flat{_, _}:
      Unit{}
    case Nt.Wd.slot{_, _}:
      Unit{}
    case Nt.Wd.raw{_}:
      Unit{}

def r.num(a: Maybe<&2, Nt.Wd>, +x: Nat, +v: Nt.Wd, -f: Nat -> Nt.Res, k: @+b: Nat -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.num(a, f)):
  match a:
    case Some{+b}:
      r.num.at(b, x, v, f, k)
    case None{}:
      Unit{}

def r.byte(a: Maybe<&2, Nt.Wd>, +x: Nat, +v: Nt.Wd, -f: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Kept(x, v, f(b))) -> Kept(x, v, Nt.Res.byte(a, f)):
  match a:
    case Some{+b}:
      r.byte.at(b, x, v, f, k)
    case None{}:
      Unit{}

def r.then(r: Nt.Res, +x: Nat, +v: Nt.Wd, h: Kept(x, v, r), -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, v, Nt.Res.then(r, f)):
  match r h:
    case Nt.Res.ret{+w, +u} e:
      %e : Kept(x, _, Nt.Res.then(Nt.Res.ret{w, u}, f))
      k(w, u)
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} _:
      Unit{}

def r.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, +x: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, Nt.State.get(s, x), Nt.Res.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      k(w, s)
    case None{}:
      Unit{}

def r.need(r: Nt.Res, +x: Nat, +v: Nt.Wd, h: Kept(x, v, r), -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, v, Nt.Res.need(r, f)):
  match r h:
    case Nt.Res.ret{+w, +u} e:
      %e : Kept(x, _, Nt.Res.need(Nt.Res.ret{w, u}, f))
      r.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, x, f, k)
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} _:
      Unit{}

def l.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, +x: Nat, -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, Nt.State.get(s, x), Leg.need.if(b, w, s, f)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      k(w, s)
    case None{}:
      Unit{}

def l.need(r: Nt.Res, +x: Nat, +v: Nt.Wd, h: Kept(x, v, r), -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, v, Leg.need(r, f)):
  match r h:
    case Nt.Res.ret{+w, +u} e:
      %e : Kept(x, _, Leg.need(Nt.Res.ret{w, u}, f))
      l.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, x, f, k)
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} _:
      Unit{}

def r.state(r: Maybe<&2, Nt.State>, +x: Nat, +v: Nt.Wd, h: Kept.state(x, v, r), -f: Nt.State -> Nt.Res, k: @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(u))) -> Kept(x, v, Nt.Res.state(r, f)):
  match r h:
    case Some{+u} e:
      %e : Kept(x, _, f(u))
      k(u)
    case None{} _:
      Unit{}

def r.made(r: Nt.Made, +x: Nat, +v: Nt.Wd, h: Kept.made(x, v, r), -f: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Kept(x, Nt.State.get(u, x), f(w, u))) -> Kept(x, v, Nt.Res.made(r, f)):
  match r h:
    case Nt.Made{+w, +u} e:
      %e : Kept(x, _, f(w, u))
      k(w, u)
    case Nt.Made.wrong{} _:
      Unit{}

def r.if(b: Maybe<&2, Bool>, +x: Nat, +v: Nt.Wd, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, k: Kept(x, v, f(Unit{})), j: Kept(x, v, g(Unit{}))) -> Kept(x, v, Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      k
    case Some{False{}}:
      j
    case None{}:
      Unit{}

def r.fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, +x: Nat, +v: Nt.Wd, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, k: @+a: Nt.Wd -> Kept(x, v, f(a)), j: Kept(x, v, g(Unit{}))) -> Kept(x, v, Nt.Res.fix(b, w, f, g)):
  match b:
    case Some{True{}}:
      r.word(w, x, v, f, k)
    case Some{False{}}:
      j
    case None{}:
      Unit{}

def r.goto.if(b: Bool, +c: Nt.Ins, +x: Nat, +v: Nt.Wd, -f: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Kept(x, v, f(a))) -> Kept(x, v, Nt.Res.goto.if(b, c, f)):
  match b:
    case True{}:
      k(c)
    case False{}:
      Unit{}

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, +x: Nat, +v: Nt.Wd, -f: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Kept(x, v, f(a))) -> Kept(x, v, Nt.Res.goto(d, n, f)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      r.goto.if(Nat.is_eq(m, n), c, x, v, f, k)
    case None{}:
      Unit{}

# The runs
# --------

def le.ne(a: Nat, x: Nat, n: {Nat.is_eq(a, x) == False{} : Bool}, h: Sp.Le(a, x)) -> Sp.Le(1n+a, x):
  match a x:
    case 0n 0n:
      K.ft(Sp.Le(1n, 0n), n)
    case 0n 1n+(+q):
      K.le.add(0n, q)
    case 1n+(+p) 0n:
      K.ff(Sp.Le(2n+p, 0n), h)
    case 1n+(+p) 1n+(+q):
      le.ne(p, q, n, h)

def off.none(+a: Nat, +x: Nat, h: Sp.Alt(Sp.Le(1n+x, a), Sp.Le(1n+a, 1n+x))) -> Bk.Off(x, a, a):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

def off.next(+z: Nat, +a: Nat, +x: Nat, n: {Nat.is_eq(z, x) == False{} : Bool}, h: Bk.Off(x, a, z)) -> Bk.Off(x, a, 1n+z):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{le.ne(z, x, n, e)}

# a word that the rule does not let a run store is none of those that it may store
def off(+o: Ck.Rule, +a: Nat, n: Nat, +x: Nat, +h: {Ck.Puts.ok(o, a, n) == True{} : Bool}, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Bk.Off(x, a, Nat.add(n, a)):
  match n:
    case 0n:
      off.none(a, x, M.le.or(1n+x, a))
    case 1n+(+p):
      off.next(Nat.add(p, a), a, x, ne(o, Nat.add(p, a), x, K.and.l(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h), no), off(o, a, p, x, K.and.r(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h), no))

def outs(+o: Ck.Rule, ps: List<&2, Sp.Spot>, +x: Nat, +h: {Ck.Spots.ok(o, ps) == True{} : Bool}, +no: {Ck.Put.ok(o, x) == False{} : Bool}) -> Bk.Out(ps, x):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +r}:
      (off(o, a, n, x, K.and.l(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h), no), outs(o, r, x, K.and.r(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h), no))

def m.pick(b: Bool, +r: Nt.Res, +x: Nat, +v: Nt.Wd, h: Kept(x, v, r)) -> Kept(x, v, Bool.pick(Nt.Res, b, r, Nt.Res.wrong{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def m.meet(b: Bool, +all: Nt.Res, +r: Nt.Res, +x: Nat, +v: Nt.Wd, h: Kept(x, v, r)) -> Kept(x, v, Bool.pick(Nt.Res, b, Nt.Res.more{}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{}))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      m.pick(Sm.Same(all, r), r, x, v, h)

def m.go(+all: Nt.Res, +r: Nt.Res, +x: Nat, +u: Nt.Wd, +v: Nt.Wd, g: {u == v : Nt.Wd}, h: Kept(x, u, r)) -> Kept(x, v, Ck.Meet(all, r)):
  m.meet(Ck.Is.more(all) || Ck.Is.more(r), all, r, x, v, (%g : Kept(x, _, r); h))

def m.run(e: Maybe<&2, Bm.Entry>, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +x: Nat, +v: Nt.Wd, k: Bk.Kept(e, x, v), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Kept(x, Nt.State.get(s, x), go(ws)(s))) -> Kept(x, v, Ck.Mark.run(e, True{}, all, go)):
  match e k:
    case Some{Bm.Entry{+ws, +s}} g:
      m.go(all, go(ws)(s), x, Nt.State.get(s, x), v, g, h(ws)(s))
    case None{} _:
      Unit{}

def m.no(e: Maybe<&2, Bm.Entry>, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +x: Nat, +v: Nt.Wd) -> Kept(x, v, Ck.Mark.run(e, False{}, all, go)):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      Unit{}
    case None{}:
      Unit{}

def m.ok(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +x: Nat, +no: No(o, x), +e: {Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)) == b : Bool}, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Kept(x, Nt.State.get(s, x), go(ws)(s))) -> Kept(x, Nt.State.get(s, x), Ck.Mark.run(Bm.Fn.entry(f, ws, s), b, all, go)):
  match b:
    case True{}:
      m.run(Bm.Fn.entry(f, ws, s), all, go, x, Nt.State.get(s, x), Bk.kept(f, ws, s, x, outs(o, Bm.Fn.writes(f, ws, s), x, e, K.p2.fst({Ck.Put.ok(o, x) == False{} : Bool}, {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}, no))), h)
    case False{}:
      m.no(Bm.Fn.entry(f, ws, s), all, go, x, Nt.State.get(s, x))

def call.if(b: Bool, +o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +x: Nat, +no: No(o, x), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Kept(x, Nt.State.get(s, x), go(ws)(s))) -> Kept(x, Nt.State.get(s, x), Ck.Call.if(b, o, f, ws, s, all, go)):
  match b:
    case True{}:
      m.ok(Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), o, f, ws, s, all, go, x, no, {==}, h)
    case False{}:
      h(ws)(s)

# a call, also one that comes to a mark
def call(+o: Ck.Rule, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, +x: Nat, +no: No(o, x), h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Kept(x, Nt.State.get(s, x), go(ws)(s))) -> Kept(x, Nt.State.get(s, x), Ck.Call.run(o, f, ws, s, all, go)):
  call.if(Ck.Marked(o, f), o, f, ws, s, all, go, x, no, h)

def no.flat(+o: Ck.Rule, +x: Nat, no: No(o, x)) -> {Nat.is_eq(Nt.Flat.at(), x) == False{} : Bool}:
  (_, n) = no
  n

# FACT
def ins(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +x0: Nat, +no: No(o, x0)) -> Kept(x0, Nt.State.get(s, x0), Ck.Ins.run(o, n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), x0, Nt.State.get(s, x0), z => Ck.Ins.run(o, 0n, h, ls, s, fs), z => Ck.Ins.run(o, 0n, m, ls, s, fs), ins(o, 0n, h, ls, s, fs, x0, no), ins(o, 0n, m, ls, s, fs, x0, no))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), x0, Nt.State.get(s, x0), z => Ck.Ins.run(o, 1n+p, h, ls, s, fs), z => Ck.Ins.run(o, 1n+p, m, ls, s, fs), ins(o, 1n+p, h, ls, s, fs, x0, no), ins(o, 1n+p, m, ls, s, fs, x0, no))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), x0, Nt.State.get(s, x0), cell(o, s, t, ws, x0, no), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), x0, Nt.State.get(s, x0), cell(o, s, t, ws, x0, no), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), x0, Nt.State.get(s, x0), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), x0, Nt.State.get(s, x0), store(o, s, b, w, x0, no), u => Ck.Ins.run(o, 0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs, x0, no))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), x0, Nt.State.get(s, x0), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), x0, Nt.State.get(s, x0), store(o, s, b, w, x0, no), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs, x0, no))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), +w => (%set(s, i, w, x0) : Kept(x0, _, Ck.Ins.run(o, 0n, d, ls, Nt.State.set(s, i, w), fs)); ins(o, 0n, d, ls, Nt.State.set(s, i, w), fs, x0, no)))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => (%set(s, i, w, x0) : Kept(x0, _, Ck.Ins.run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs)); ins(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs, x0, no)))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), x0, Nt.State.get(s, x0), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), x0, Nt.State.get(s, x0), put(o, s, p9, b, x0, no), u => Ck.Ins.run(o, 0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs, x0, no))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), x0, Nt.State.get(s, x0), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), x0, Nt.State.get(s, x0), put(o, s, p9, b, x0, no), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs, x0, no))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), x0, Nt.State.get(s, x0), grow(s, k, x0), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), x0, Nt.State.get(s, x0), grow(s, k, x0), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), x0, Nt.State.get(s, x0), flat.grow(s, k, x0, no.flat(o, x0, no)), w => u => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), x0, Nt.State.get(s, x0), flat.grow(s, k, x0, no.flat(o, x0, no)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), x0, Nt.State.get(s, x0), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s, x0, no.flat(o, x0, no)), u => Ck.Ins.run(o, 0n, d, ls, u, fs), +u => ins(o, 0n, d, ls, u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), x0, Nt.State.get(s, x0), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s, x0, no.flat(o, x0, no)), u => Ck.Ins.run(o, 1n+p, d, ls, u, fs), +u => ins(o, 1n+p, d, ls, u, fs, x0, no)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), x0, Nt.State.get(s, x0), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), x0, Nt.State.get(s, x0), call(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), x0, no, +ws2 => +s0 => ins(o, p, b, ws2, s0, fs, x0, no)), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => ins(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no), Unit{})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), x0, Nt.State.get(s, x0), w => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no), r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), x0, Nt.State.get(s, x0), b => Nt.Res.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.need(Ck.Ins.run(o, p, b, ws, s, fs), x0, Nt.State.get(s, x0), ins(o, p, b, ws, s, fs, x0, no), w => u => Ck.Ins.run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => ins(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), b => Ck.Ins.run(o, p, b, ws, s, fs)), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, ws)), x0, Nt.State.get(s, x0), b => Ck.Ins.run(o, p, b, ws, s, fs), +b => ins(o, p, b, ws, s, fs, x0, no)))
    case 0n Nt.Ins.goto{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs))), +ws => r.word(Ck.State.exp(o, s, i, ls), x0, Nt.State.get(s, x0), x => Nt.Res.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs)), +x => r.goto(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), x0, Nt.State.get(s, x0), b => Ck.Ins.run(o, p, b, ws, s, fs), +b => ins(o, p, b, ws, s, fs, x0, no))))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.ret{w, s}, +w => {==})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.ret{w, s}, +w => {==})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+(+p) Nt.Ins.trap{}:
      Unit{}

# FACT
def leg(+o: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +x0: Nat, +no: No(o, x0)) -> Kept(x0, Nt.State.get(s, x0), Cs.Run(o, n, c, ls, s, fs)):
  match n c:
    case 0n Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 1n+(+p) Nt.Ins.let{+e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 0n Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), x0, Nt.State.get(s, x0), z => Cs.Run(o, 0n, h, ls, s, fs), z => Cs.Run(o, 0n, m, ls, s, fs), leg(o, 0n, h, ls, s, fs, x0, no), leg(o, 0n, m, ls, s, fs, x0, no))
    case 1n+(+p) Nt.Ins.if{+t, +x, +y, +h, +m}:
      r.if(Ck.State.test(o, s, t, x, y, ls), x0, Nt.State.get(s, x0), z => Cs.Run(o, 1n+p, h, ls, s, fs), z => Cs.Run(o, 1n+p, m, ls, s, fs), leg(o, 1n+p, h, ls, s, fs, x0, no), leg(o, 1n+p, m, ls, s, fs, x0, no))
    case 0n Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), x0, Nt.State.get(s, x0), cell(o, s, t, ws, x0, no), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.cell{+t, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.made(Ck.State.cell(o, s, t, ws), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +ws => r.made(Ck.State.cell(o, s, t, ws), x0, Nt.State.get(s, x0), cell(o, s, t, ws, x0, no), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), x0, Nt.State.get(s, x0), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 0n, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 0n, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), x0, Nt.State.get(s, x0), store(o, s, b, w, x0, no), u => Cs.Run(o, 0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs, x0, no))))
    case 1n+(+p) Nt.Ins.store{+a, +i, +e, +d}:
      r.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), x0, Nt.State.get(s, x0), b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 1n+p, d, ls, u, fs))), +b => r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Ck.State.store(o, s, b, w), u => Cs.Run(o, 1n+p, d, ls, u, fs)), +w => r.state(Ck.State.store(o, s, b, w), x0, Nt.State.get(s, x0), store(o, s, b, w, x0, no), u => Cs.Run(o, 1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs, x0, no))))
    case 0n Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 0n, d, ls, Nt.State.set(s, i, w), fs), +w => (%set(s, i, w, x0) : Kept(x0, _, Cs.Run(o, 0n, d, ls, Nt.State.set(s, i, w), fs)); leg(o, 0n, d, ls, Nt.State.set(s, i, w), fs, x0, no)))
    case 1n+(+p) Nt.Ins.set{+i, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs), +w => (%set(s, i, w, x0) : Kept(x0, _, Cs.Run(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs)); leg(o, 1n+p, d, ls, Nt.State.set(s, i, w), fs, x0, no)))
    case 0n Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), x0, Nt.State.get(s, x0), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 0n, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 0n, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), x0, Nt.State.get(s, x0), put(o, s, p9, b, x0, no), u => Cs.Run(o, 0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs, x0, no))))
    case 1n+(+p) Nt.Ins.put{+a, +x, +e, +d}:
      r.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), x0, Nt.State.get(s, x0), p9 => Nt.Res.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 1n+p, d, ls, u, fs))), +p9 => r.byte(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), b => Nt.Res.state(Ck.State.put(o, s, p9, b), u => Cs.Run(o, 1n+p, d, ls, u, fs)), +b => r.state(Ck.State.put(o, s, p9, b), x0, Nt.State.get(s, x0), put(o, s, p9, b, x0, no), u => Cs.Run(o, 1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs, x0, no))))
    case 0n Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), x0, Nt.State.get(s, x0), grow(s, k, x0), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.grow(s, k), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.grow(s, k), x0, Nt.State.get(s, x0), grow(s, k, x0), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), x0, Nt.State.get(s, x0), flat.grow(s, k, x0, no.flat(o, x0, no)), w => u => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 0n, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.flat_grow{+e, +d}:
      r.num(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +k => r.made(Nt.State.flat.grow(s, k), x0, Nt.State.get(s, x0), flat.grow(s, k, x0, no.flat(o, x0, no)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))
    case 0n Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), x0, Nt.State.get(s, x0), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 1n+(+p) Nt.Ins.flat_get{+e, +d}:
      r.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), x0, Nt.State.get(s, x0), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no))
    case 0n Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Cs.Run(o, 0n, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), x0, Nt.State.get(s, x0), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s, x0, no.flat(o, x0, no)), u => Cs.Run(o, 0n, d, ls, u, fs), +u => leg(o, 0n, d, ls, u, fs, x0, no)))
    case 1n+(+p) Nt.Ins.flat_set{+a, +e, +d}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), u => Cs.Run(o, 1n+p, d, ls, u, fs)), +w => r.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), x0, Nt.State.get(s, x0), flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s, x0, no.flat(o, x0, no)), u => Cs.Run(o, 1n+p, d, ls, u, fs), +u => leg(o, 1n+p, d, ls, u, fs, x0, no)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), x0, Nt.State.get(s, x0), b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => r.then(Ck.Call.run(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs)), x0, Nt.State.get(s, x0), call(o, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, b, ws2, s0, fs), x0, no, +ws2 => +s0 => ins(o, p, b, ws2, s0, fs, x0, no)), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no))))
    case 0n Nt.Ins.fix{+t, +x, +y, +a, _, _, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.more{}, +w => leg(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, x0, no), Unit{})
    case 1n+(+p) Nt.Ins.fix{+t, +x, +y, +a, +f, +es, +d}:
      r.fix(Ck.State.test(o, s, t, x, y, ls), Ck.State.exp(o, s, a, ls), x0, Nt.State.get(s, x0), w => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), z => Nt.Res.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)))), +w => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, x0, no), r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs))), +ws => r.code(Nt.Fun.code(Ck.Plain.find(o, fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), x0, Nt.State.get(s, x0), b => Leg.need(Ck.Ins.run(o, p, b, ws, s, fs), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs)), +b => l.need(Ck.Ins.run(o, p, b, ws, s, fs), x0, Nt.State.get(s, x0), ins(o, p, b, ws, s, fs, x0, no), w => u => Cs.Run(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs), +w => +u => leg(o, 1n+p, d, Nt.Wds.snoc(ls, w), u, fs, x0, no)))))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Leg.jump(p, f, ws, s), +ws => {==})
    case 0n Nt.Ins.goto{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      r.words(Ck.State.exps(o, s, es, ls), x0, Nt.State.get(s, x0), ws => Nt.Res.word(Ck.State.exp(o, s, i, ls), x => Leg.goto(p, x, ws, s)), +ws => r.word(Ck.State.exp(o, s, i, ls), x0, Nt.State.get(s, x0), x => Leg.goto(p, x, ws, s), +x => {==}))
    case 0n Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Leg.done(w, s), +w => {==})
    case 1n+(+p) Nt.Ins.ret{+e}:
      r.word(Ck.State.exp(o, s, e, ls), x0, Nt.State.get(s, x0), w => Leg.done(w, s), +w => {==})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+(+p) Nt.Ins.trap{}:
      Unit{}
