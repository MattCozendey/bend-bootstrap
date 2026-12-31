# The low words of a run
# ======================
#
# The words from the address 24 to the first cell are those of a role: some numbers, and its slots. The laws on the functions of the runtime
# say what stays of the cells, and nothing of these words. Here: a code that writes only at Reg.hp or past it leaves them as they are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./closed.bend as Cl

def Ws() -> Data:
  List<&2, Nt.Wd>

# the k words from 24 on are the same in m as in m0
def Same(+k: Nat, +m0: Ws(), +m: Ws()) -> Data:
  {Hp.Mem.words(k, m, 24n) == Hp.Mem.words(k, m0, 24n) : Ws()}

# the next cell comes after them
def High(+k: Nat, +gs: Ws()) -> Data:
  Hp.Ex(Nat, h => Hp.Ex(Ws(), rest => Gc.And({gs == Con{Nt.Wd.adr{h}, rest} : Ws()}, Gc.Le(Nat.add(k, 24n), h))))

def Safe(+k: Nat, +m0: Ws(), s: Nt.State) -> Data:
  match s:
    case Nt.State{+m, +gs, _, _, _}:
      Gc.And(High(k, gs), Same(k, m0, m))

# the state that the run r ends with
def P(+k: Nat, +m0: Ws(), r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, +s}:
      Safe(k, m0, s)
    case _:
      Unit

# One step
# --------

def word(+k: Nat, +m0: Ws(), w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> P(k, m0, f(x))) -> P(k, m0, Nt.Res.word(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def words(+k: Nat, +m0: Ws(), w: Maybe<&2, Ws()>, -f: Ws() -> Nt.Res, h: @+x: Ws() -> P(k, m0, f(x))) -> P(k, m0, Nt.Res.words(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)
    case None{}:
      Unit{}

def test(+k: Nat, +m0: Ws(), b: Maybe<&2, Bool>, -f: Nt.Res, -g: Nt.Res, h: P(k, m0, f), i: P(k, m0, g)) -> P(k, m0, Nt.Res.if(b, u => f, u => g)):
  match b:
    case Some{True{}}:
      h
    case Some{False{}}:
      i
    case None{}:
      Unit{}

def Q(+k: Nat, +m0: Ws(), r: Nt.Made) -> Data:
  match r:
    case Nt.Made{_, +s}:
      Safe(k, m0, s)
    case Nt.Made.wrong{}:
      Unit

def made(+k: Nat, +m0: Ws(), r: Nt.Made, q: Q(k, m0, r), -f: Nt.Wd -> Nt.State -> Nt.Res, h: @+x: Nt.Wd -> @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, f(x)(s))) -> P(k, m0, Nt.Res.made(r, x => s => f(x)(s))):
  match r:
    case Nt.Made{+w, +s}:
      h(w)(s)(q)
    case Nt.Made.wrong{}:
      Unit{}

def S(+k: Nat, +m0: Ws(), r: Maybe<&2, Nt.State>) -> Data:
  match r:
    case Some{+s}:
      Safe(k, m0, s)
    case None{}:
      Unit

def state(+k: Nat, +m0: Ws(), r: Maybe<&2, Nt.State>, q: S(k, m0, r), -f: Nt.State -> Nt.Res, h: @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, f(s))) -> P(k, m0, Nt.Res.state(r, s => f(s))):
  match r:
    case Some{+s}:
      h(s)(q)
    case None{}:
      Unit{}

def num(+k: Nat, +m0: Ws(), w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, h: @+x: Nat -> P(k, m0, f(x))) -> P(k, m0, Nt.Res.num(w, x => f(x))):
  match w:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      h(n)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}

def code(+k: Nat, +m0: Ws(), c: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, h: @+a: Nt.Ins -> @e: {c == Some{a} : Maybe<&2, Nt.Ins>} -> P(k, m0, f(a))) -> P(k, m0, Nt.Res.code(c, a => f(a))):
  match c:
    case Some{+a}:
      h(a)({==})
    case None{}:
      Unit{}

def then(+k: Nat, +m0: Ws(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, p: P(k, m0, r), h: @+x: Nt.Wd -> @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, f(x)(s))) -> P(k, m0, Nt.Res.then(r, x => s => f(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      h(w)(s)(p)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def need.if(+k: Nat, +m0: Ws(), z: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, +p: Safe(k, m0, s), h: P(k, m0, f(w)(s))) -> P(k, m0, Nt.Res.need.if(z, w, s, x => t => f(x)(t))):
  match z:
    case Some{True{}}:
      p
    case Some{False{}}:
      h
    case None{}:
      Unit{}

def need(+k: Nat, +m0: Ws(), r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, +p: P(k, m0, r), h: @+x: Nt.Wd -> @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, f(x)(s))) -> P(k, m0, Nt.Res.need(r, x => s => f(x)(s))):
  match r:
    case Nt.Res.ret{+w, +s}:
      need.if(k, m0, Nt.Test.run(Nt.Test.none{}, w, w), w, s, x => t => f(x)(t), p, h(w)(s)(p))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def fix(+k: Nat, +m0: Ws(), b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Res, h: @+x: Nt.Wd -> P(k, m0, f(x)), e: P(k, m0, g)) -> P(k, m0, Nt.Res.fix(b, w, x => f(x), u => g)):
  match b:
    case Some{True{}}:
      word(k, m0, w, x => f(x), h)
    case Some{False{}}:
      e
    case None{}:
      Unit{}

# Writes
# ------

# an address past the words, or before them
def Out(+k: Nat, +a: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(k, 24n), a), Gc.Le(1n+a, 24n))

def same.set(+k: Nat, +m0: Ws(), +m: Ws(), +a: Nat, +w: Nt.Wd, o: Out(k, a), h: Same(k, m0, m)) -> Same(k, m0, Nt.Wds.set(m, a, w)):
  match o:
    case Inl{le}:
      Equal.trans(Ws(), Hp.Mem.words(k, Nt.Wds.set(m, a, w), 24n), Hp.Mem.words(k, m, 24n), Hp.Mem.words(k, m0, 24n), M.words.low(k, m, a, w, 24n, le), h)
    case Inr{le}:
      Equal.trans(Ws(), Hp.Mem.words(k, Nt.Wds.set(m, a, w), 24n), Hp.Mem.words(k, m, 24n), Hp.Mem.words(k, m0, 24n), M.words.high(k, m, a, w, 24n, le), h)

def store.if(ok: Bool, +k: Nat, +m0: Ws(), +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +a: Nat, +w: Nt.Wd, o: Out(k, a), h: Safe(k, m0, Nt.State{m, gs, pages, max, oks})) -> S(k, m0, Nt.State.store.if(ok, a, w, m, gs, pages, max, oks)):
  match ok h:
    case True{} Tuple{hi, eq}:
      (hi, same.set(k, m0, m, a, w, o, eq))
    case False{} _:
      Unit{}

def store(+k: Nat, +m0: Ws(), s: Nt.State, +a: Nat, +w: Nt.Wd, o: Out(k, a), h: Safe(k, m0, s)) -> S(k, m0, Nt.State.store(s, a, w)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), k, m0, m, gs, pages, max, oks, a, w, o, h)

def cell.if(ok: Bool, +k: Nat, +m0: Ws(), +t: Nt.Cell, +ws: Ws(), +a: Nat, +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +le: Gc.Le(Nat.add(k, 24n), a), h: Same(k, m0, m)) -> Q(k, m0, Nt.State.cell.if(ok, t, ws, a, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      +n = List.length(&2, Nt.Wd, ws)
      ((Nat.add(n, a), (gs, ({==}, K.le.trans(Nat.add(k, 24n), a, Nat.add(n, a), le, L.le.up(n, a))))),
        Equal.trans(Ws(), Hp.Mem.words(k, Nt.Mem.put(ws, m, a), 24n), Hp.Mem.words(k, m, 24n), Hp.Mem.words(k, m0, 24n), M.put.low(ws, k, m, a, 24n, le), h))
    case False{}:
      Unit{}

def cell.of(+k: Nat, +m0: Ws(), +t: Nt.Cell, +ws: Ws(), +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, hi: High(k, gs), eq: Same(k, m0, m)) -> Q(k, m0, Nt.State.cell(Nt.State{m, gs, pages, max, oks}, t, ws)):
  match hi:
    case Tuple{+a, Tuple{+rest, Tuple{e, le}}}:
      %Equal.sym(Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Q(k, m0, Nt.State.cell(Nt.State{m, _, pages, max, oks}, t, ws))
      +n = List.length(&2, Nt.Wd, ws)
      cell.if(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), k, m0, t, ws, a, m, rest, pages, max, oks, le, eq)

def cell(+k: Nat, +m0: Ws(), s: Nt.State, +t: Nt.Cell, +ws: Ws(), h: Safe(k, m0, s)) -> Q(k, m0, Nt.State.cell(s, t, ws)):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{hi, eq}:
      cell.of(k, m0, t, ws, m, gs, pages, max, oks, hi, eq)

def grow.ok(ok: Bool, +k: Nat, +m0: Ws(), +n: Nat, +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, h: Safe(k, m0, Nt.State{m, gs, pages, max, oks})) -> Q(k, m0, Nt.State.grow.ok(ok, n, m, gs, pages, max, oks)):
  match ok:
    case True{}:
      h
    case False{}:
      h

def grow.if(in: Bool, oks: List<&2, Bool>, +k: Nat, +m0: Ws(), +n: Nat, +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, h: Safe(k, m0, Nt.State{m, gs, pages, max, oks})) -> Q(k, m0, Nt.State.grow.if(in, n, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{+ok, +rest}:
      grow.ok(ok, k, m0, n, m, gs, pages, max, rest, h)
    case True{} Nil{}:
      h
    case False{} _:
      h

def grow(+k: Nat, +m0: Ws(), s: Nt.State, +n: Nat, h: Safe(k, m0, s)) -> Q(k, m0, Nt.State.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), oks, k, m0, n, m, gs, pages, max, h)

# Reg.hp gets an address past the words, or another register changes
def set.of(i: Nat, +k: Nat, +m0: Ws(), +m: Ws(), +gs: Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +w: Nt.Wd, hi: High(k, gs), o: Gc.Alt(Hp.Ex(Nat, a => Gc.And({w == Nt.Wd.adr{a} : Nt.Wd}, Gc.Le(Nat.add(k, 24n), a))), Gc.Le(1n, i)), eq: Same(k, m0, m)) ->
  Safe(k, m0, Nt.State.set(Nt.State{m, gs, pages, max, oks}, i, w)):
  match i hi o:
    case 0n Tuple{+a, Tuple{+rest, Tuple{e, le}}} Inl{Tuple{+b, Tuple{ew, lb}}}:
      %Equal.sym(Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Safe(k, m0, Nt.State.set(Nt.State{m, _, pages, max, oks}, 0n, w))
      ((b, (rest, (Equal.cong(Nt.Wd, Ws(), v => Con{v, rest}, w, Nt.Wd.adr{b}, ew), lb))), eq)
    case 0n _ Inr{no}:
      K.ff(Safe(k, m0, Nt.State.set(Nt.State{m, gs, pages, max, oks}, 0n, w)), no)
    case 1n+(+j) Tuple{+a, Tuple{+rest, Tuple{e, le}}} _:
      %Equal.sym(Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Safe(k, m0, Nt.State.set(Nt.State{m, _, pages, max, oks}, 1n+j, w))
      ((a, (Nt.Wds.set(rest, j, w), ({==}, le))), eq)

def set(+k: Nat, +m0: Ws(), s: Nt.State, +i: Nat, +w: Nt.Wd, o: Gc.Alt(Hp.Ex(Nat, a => Gc.And({w == Nt.Wd.adr{a} : Nt.Wd}, Gc.Le(Nat.add(k, 24n), a))), Gc.Le(1n, i)), h: Safe(k, m0, s)) -> Safe(k, m0, Nt.State.set(s, i, w)):
  match s h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{hi, eq}:
      set.of(i, k, m0, m, gs, pages, max, oks, w, hi, o, eq)

# Addresses from Reg.hp on
# ------------------------

# the word, if there is one, is an address past the words
def Far(+k: Nat, w: Maybe<&2, Nt.Wd>) -> Data:
  match w:
    case Some{+x}:
      Hp.Ex(Nat, a => Gc.And({x == Nt.Wd.adr{a} : Nt.Wd}, Gc.Le(Nat.add(k, 24n), a)))
    case None{}:
      Unit

def far.fit(ok: Bool, +k: Nat, +a: Nat, le: Gc.Le(Nat.add(k, 24n), a)) -> Far(k, Nt.Op.fit(ok, Nt.Wd.adr{a})):
  match ok:
    case True{}:
      (a, ({==}, le))
    case False{}:
      Unit{}

def far.plus(+k: Nat, +a: Nat, v: Maybe<&2, Nt.Wd>, +le: Gc.Le(Nat.add(k, 24n), a)) -> Far(k, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, v)):
  match v:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      far.fit(Nt.Nat.fits(Nat.add(n, a)), k, Nat.add(n, a), K.le.trans(Nat.add(k, 24n), a, Nat.add(n, a), le, L.le.up(n, a)))
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}

# e is Reg.hp and some words more
def Past(+e: Nt.Exp) -> Data:
  Hp.Ex(Nt.Exp, x => {e == Rt.Plus(Rt.Reg(Nt.Reg.hp()), x) : Nt.Exp})

def past.run(+k: Nat, +m0: Ws(), s: Nt.State, +e: Nt.Exp, +ls: Ws(), p: Past(e), h: Safe(k, m0, s)) -> Far(k, Nt.State.exp(s, e, ls)):
  match s p h:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+x, ex} Tuple{Tuple{+a, Tuple{+rest, Tuple{eg, +le}}}, _}:
      %Equal.sym(Nt.Exp, e, Rt.Plus(Rt.Reg(Nt.Reg.hp()), x), ex) : Far(k, Nt.State.exp(Nt.State{m, gs, pages, max, oks}, _, ls))
      %Equal.sym(Ws(), gs, Con{Nt.Wd.adr{a}, rest}, eg) : Far(k, Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(_, 0n), Nt.Exp.run(x, ls, m, gs, pages)))
      far.plus(k, a, Nt.Exp.run(x, ls, m, gs, pages), le)

# a store there
def adr(+k: Nat, +m0: Ws(), w: Maybe<&2, Nt.Wd>, +i: Nat, f: Far(k, w), -g: Nat -> Nt.Res, h: @+a: Nat -> Out(k, a) -> P(k, m0, g(a))) -> P(k, m0, Nt.Res.adr(Nt.Wd.plus(w, i), a => g(a))):
  match w f:
    case Some{+x} Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.adr{a}, ex) : P(k, m0, Nt.Res.adr(Nt.Wd.plus(Some{_}, i), a => g(a)))
      h(Nat.add(i, a))(Inl{K.le.trans(Nat.add(k, 24n), a, Nat.add(i, a), le, L.le.up(i, a))})
    case None{} _:
      Unit{}

def word.far(+k: Nat, +m0: Ws(), w: Maybe<&2, Nt.Wd>, f: Far(k, w), -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Far(k, Some{x}) -> P(k, m0, g(x))) -> P(k, m0, Nt.Res.word(w, x => g(x))):
  match w:
    case Some{+x}:
      h(x)(f)
    case None{}:
      Unit{}

# Codes
# -----

def Knows(us: Cl.Us(), +vs: Cl.Us(), +u: Nat) -> Data:
  Gc.Alt(Cl.T(Cl.has(us, u)), Cl.T(Cl.has(vs, u)))

# the code c calls only functions of us and vs, and writes only from Reg.hp on
def Tame(c: Nt.Ins, +us: Cl.Us(), +vs: Cl.Us()) -> Data:
  match c:
    case Nt.Ins.let{_, d}:
      Tame(d, us, vs)
    case Nt.Ins.if{_, _, _, h, m}:
      Gc.And(Tame(h, us, vs), Tame(m, us, vs))
    case Nt.Ins.cell{_, _, d}:
      Tame(d, us, vs)
    case Nt.Ins.call{+u, _, d}:
      Gc.And(Knows(us, vs, u), Tame(d, us, vs))
    case Nt.Ins.fix{_, _, _, _, +u, _, d}:
      Gc.And(Knows(us, vs, u), Tame(d, us, vs))
    case Nt.Ins.store{+a, _, _, d}:
      Gc.And(Past(a), Tame(d, us, vs))
    case Nt.Ins.set{+i, +e, d}:
      Gc.And(Gc.Alt(Past(e), Gc.Le(1n, i)), Tame(d, us, vs))
    case Nt.Ins.put{_, _, _, _}:
      Empty
    case Nt.Ins.grow{_, d}:
      Tame(d, us, vs)
    case Nt.Ins.flat_get{_, d}:
      Tame(d, us, vs)
    case Nt.Ins.flat_set{_, _, _}:
      Empty
    case Nt.Ins.flat_grow{_, _}:
      Empty
    case Nt.Ins.jump{+f, _}:
      Hp.Ex(Nat, u => Gc.And({f == Nt.Fn.rt{u} : Nt.Fn}, Knows(us, vs, u)))
    case Nt.Ins.goto{_, _}:
      Empty
    case Nt.Ins.ret{_}:
      Unit
    case Nt.Ins.trap{}:
      Unit

def Tame.fun(d: Maybe<&2, Nt.Fun>, +us: Cl.Us(), +vs: Cl.Us()) -> Data:
  match d:
    case Some{Nt.Fun{_, _, c}}:
      Tame(c, us, vs)
    case None{}:
      Unit

def Tames(ts: Cl.Us(), +us: Cl.Us(), +vs: Cl.Us(), +fs: Cl.Funs()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      Gc.And(Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{t}), us, vs), Tames(rest, us, vs, fs))

def tames.if(z: Bool, +v: Nat, +u: Nat, +rest: Cl.Us(), +us: Cl.Us(), +vs: Cl.Us(), +fs: Cl.Funs(), +e: {Nat.is_eq(v, u) == z : Bool}, +a: Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{v}), us, vs), k: @x: Cl.T(Cl.has(rest, u)) -> Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{u}), us, vs), h: Cl.T(Bool.or(z, Cl.has(rest, u)))) -> Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{u}), us, vs):
  match z:
    case True{}:
      %K.eq.nat(v, u, e) : Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{_}), us, vs)
      a
    case False{}:
      k(h)

def tames.at(ts: Cl.Us(), +u: Nat, +us: Cl.Us(), +vs: Cl.Us(), +fs: Cl.Funs(), +a: Tames(ts, us, vs, fs), h: Cl.T(Cl.has(ts, u))) -> Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{u}), us, vs):
  match ts:
    case Nil{}:
      K.ff(Tame.fun(Nt.Fun.find(fs, Nt.Fn.rt{u}), us, vs), h)
    case Con{+v, +rest}:
      (+b, +c) = a
      tames.if(Nat.is_eq(v, u), v, u, rest, us, vs, fs, {==}, b, x => tames.at(rest, u, us, vs, fs, c, x), h)

def code.if(z: Bool, +c: Nt.Ins, +b: Nt.Ins, +us: Cl.Us(), +vs: Cl.Us(), e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, w: Tame(c, us, vs)) -> Tame(b, us, vs):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : Tame(_, us, vs)
      w
    case False{}:
      K.none.some(Nt.Ins, Tame(b, us, vs), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, +us: Cl.Us(), +vs: Cl.Us(), e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, w: Tame.fun(d, us, vs)) -> Tame(b, us, vs):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), c, b, us, vs, e, w)
    case None{}:
      K.none.some(Nt.Ins, Tame(b, us, vs), b, e)

# The check of a code
# -------------------

def Exp.is_past(e: Nt.Exp) -> Bool:
  match e:
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{0n}, _}:
      True{}
    case _:
      False{}

def past.of(e: Nt.Exp, h: Cl.T(Exp.is_past(e))) -> Past(e):
  match e:
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{0n}, +y}:
      (y, {==})
    case Nt.Exp.loc{+c0}:
      K.ff(Past(Nt.Exp.loc{c0}), h)
    case Nt.Exp.imm{+c0}:
      K.ff(Past(Nt.Exp.imm{c0}), h)
    case Nt.Exp.reg{+c0}:
      K.ff(Past(Nt.Exp.reg{c0}), h)
    case Nt.Exp.load{+c0, +c1}:
      K.ff(Past(Nt.Exp.load{c0, c1}), h)
    case Nt.Exp.field{+c0, +c1, +c2}:
      K.ff(Past(Nt.Exp.field{c0, c1, c2}), h)
    case Nt.Exp.byte{+c0, +c1}:
      K.ff(Past(Nt.Exp.byte{c0, c1}), h)
    case Nt.Exp.if{+c0, +c1, +c2, +c3, +c4}:
      K.ff(Past(Nt.Exp.if{c0, c1, c2, c3, c4}), h)
    case Nt.Exp.op{Nt.Op.q1{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.q1{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.succ{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.succ{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.cons{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.cons{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.snoc{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.snoc{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.to_u32{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.to_u32{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.label{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.label{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.build{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.build{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.odd{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.odd{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.data{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.data{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.prim{+o0}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.prim{o0}, x, y}), h)
    case Nt.Exp.op{Nt.Op.move{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.move{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.adr{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.adr{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.fwd{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.fwd{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.size{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.size{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.minus{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.minus{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.at{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.at{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.span{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.span{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.add{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.add{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.sub{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.sub{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.half{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.half{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.words{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.words{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.slot{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.slot{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.left{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.left{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.right{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.right{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.from{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.from{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.count{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.count{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.arr{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.arr{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.num{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.num{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.mul{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.mul{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.u32_of_num{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.u32_of_num{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.share{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.share{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.keep{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.keep{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.own{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.own{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.fresh{}, +x, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.fresh{}, x, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.loc{+c0}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.loc{c0}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.imm{+c0}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.imm{c0}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{1n+(+i)}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{1n+i}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.load{+c0, +c1}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.load{c0, c1}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.field{+c0, +c1, +c2}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.field{c0, c1, c2}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.byte{+c0, +c1}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.byte{c0, c1}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.op{+c0, +c1, +c2}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.op{c0, c1, c2}, y}), h)
    case Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.if{+c0, +c1, +c2, +c3, +c4}, +y}:
      K.ff(Past(Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.if{c0, c1, c2, c3, c4}, y}), h)

def is.known(+us: Cl.Us(), +vs: Cl.Us(), +u: Nat) -> Bool:
  Bool.or(Cl.has(us, u), Cl.has(vs, u))

def known.if(a: Bool, +us: Cl.Us(), +vs: Cl.Us(), +u: Nat, e: {Cl.has(us, u) == a : Bool}, h: Cl.T(Bool.or(a, Cl.has(vs, u)))) -> Knows(us, vs, u):
  match a:
    case True{}:
      Inl{e}
    case False{}:
      Inr{h}

def known.of(+us: Cl.Us(), +vs: Cl.Us(), +u: Nat, h: Cl.T(is.known(us, vs, u))) -> Knows(us, vs, u):
  known.if(Cl.has(us, u), us, vs, u, {==}, h)

def Fn.is_known(f: Nt.Fn, +us: Cl.Us(), +vs: Cl.Us()) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      is.known(us, vs, u)
    case Nt.Fn.def{_, _, _}:
      False{}

def fn.of(f: Nt.Fn, +us: Cl.Us(), +vs: Cl.Us(), h: Cl.T(Fn.is_known(f, us, vs))) -> Hp.Ex(Nat, u => Gc.And({f == Nt.Fn.rt{u} : Nt.Fn}, Knows(us, vs, u))):
  match f:
    case Nt.Fn.rt{+u}:
      (u, ({==}, known.of(us, vs, u, h)))
    case Nt.Fn.def{+a, +b, +c}:
      K.ff(Hp.Ex(Nat, u => Gc.And({Nt.Fn.def{a, b, c} == Nt.Fn.rt{u} : Nt.Fn}, Knows(us, vs, u))), h)

def is.tame(c: Nt.Ins, +us: Cl.Us(), +vs: Cl.Us()) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      is.tame(d, us, vs)
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.and(is.tame(h, us, vs), is.tame(m, us, vs))
    case Nt.Ins.cell{_, _, d}:
      is.tame(d, us, vs)
    case Nt.Ins.call{u, _, d}:
      Bool.and(is.known(us, vs, u), is.tame(d, us, vs))
    case Nt.Ins.fix{_, _, _, _, u, _, d}:
      Bool.and(is.known(us, vs, u), is.tame(d, us, vs))
    case Nt.Ins.store{a, _, _, d}:
      Bool.and(Exp.is_past(a), is.tame(d, us, vs))
    case Nt.Ins.set{0n, e, d}:
      Bool.and(Exp.is_past(e), is.tame(d, us, vs))
    case Nt.Ins.set{1n+_, _, d}:
      is.tame(d, us, vs)
    case Nt.Ins.put{_, _, _, _}:
      False{}
    case Nt.Ins.grow{_, d}:
      is.tame(d, us, vs)
    case Nt.Ins.flat_get{_, d}:
      is.tame(d, us, vs)
    case Nt.Ins.flat_set{_, _, _}:
      False{}
    case Nt.Ins.flat_grow{_, _}:
      False{}
    case Nt.Ins.jump{f, _}:
      Fn.is_known(f, us, vs)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

# FACT: the check finds only codes of the form
def tame.of(c: Nt.Ins, +us: Cl.Us(), +vs: Cl.Us(), +h: Cl.T(is.tame(c, us, vs))) -> Tame(c, us, vs):
  match c:
    case Nt.Ins.let{_, +d}:
      tame.of(d, us, vs, h)
    case Nt.Ins.if{_, _, _, +a, +b}:
      (tame.of(a, us, vs, K.and.l(is.tame(a, us, vs), is.tame(b, us, vs), h)), tame.of(b, us, vs, K.and.r(is.tame(a, us, vs), is.tame(b, us, vs), h)))
    case Nt.Ins.cell{_, _, +d}:
      tame.of(d, us, vs, h)
    case Nt.Ins.call{+u, _, +d}:
      (known.of(us, vs, u, K.and.l(is.known(us, vs, u), is.tame(d, us, vs), h)), tame.of(d, us, vs, K.and.r(is.known(us, vs, u), is.tame(d, us, vs), h)))
    case Nt.Ins.fix{_, _, _, _, +u, _, +d}:
      (known.of(us, vs, u, K.and.l(is.known(us, vs, u), is.tame(d, us, vs), h)), tame.of(d, us, vs, K.and.r(is.known(us, vs, u), is.tame(d, us, vs), h)))
    case Nt.Ins.store{+a, _, _, +d}:
      (past.of(a, K.and.l(Exp.is_past(a), is.tame(d, us, vs), h)), tame.of(d, us, vs, K.and.r(Exp.is_past(a), is.tame(d, us, vs), h)))
    case Nt.Ins.set{0n, +e, +d}:
      (Inl{past.of(e, K.and.l(Exp.is_past(e), is.tame(d, us, vs), h))}, tame.of(d, us, vs, K.and.r(Exp.is_past(e), is.tame(d, us, vs), h)))
    case Nt.Ins.set{1n+(+i), _, +d}:
      (Inr{K.le.of_zero(i)}, tame.of(d, us, vs, h))
    case Nt.Ins.put{+a, +b, +e, +d}:
      K.ff(Tame(Nt.Ins.put{a, b, e, d}, us, vs), h)
    case Nt.Ins.grow{_, +d}:
      tame.of(d, us, vs, h)
    case Nt.Ins.flat_get{_, +d}:
      tame.of(d, us, vs, h)
    case Nt.Ins.flat_set{+a, +b, +d}:
      K.ff(Tame(Nt.Ins.flat_set{a, b, d}, us, vs), h)
    case Nt.Ins.flat_grow{+a, +d}:
      K.ff(Tame(Nt.Ins.flat_grow{a, d}, us, vs), h)
    case Nt.Ins.jump{+f, _}:
      fn.of(f, us, vs, h)
    case Nt.Ins.goto{+a, +b}:
      K.ff(Tame(Nt.Ins.goto{a, b}, us, vs), h)
    case Nt.Ins.ret{_}:
      Unit{}
    case Nt.Ins.trap{}:
      Unit{}

# FACT: what the functions vs of a program leave alone
def Kept(+vs: Cl.Us()) -> Type:
  @+x: Ss.Fix -> @+u: Nat -> Cl.T(Cl.has(vs, u)) -> @+n: Nat -> @+ws: Ws() -> @+s: Nt.State -> @+k: Nat -> @+m0: Ws() -> Safe(k, m0, s) -> P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)))

# the code after a call of a function
def after.call(+k: Nat, +m0: Ws(), c: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, p: P(k, m0, Nt.Res.code(c, b => f(b))), h: @+x: Nt.Wd -> @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, g(x)(s))) -> P(k, m0, Nt.Res.code(c, b => Nt.Res.then(f(b), x => s => g(x)(s)))):
  match c:
    case Some{+b}:
      then(k, m0, f(b), x => s => g(x)(s), p, h)
    case None{}:
      Unit{}

def after.fix(+k: Nat, +m0: Ws(), c: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, p: P(k, m0, Nt.Res.code(c, b => f(b))), h: @+x: Nt.Wd -> @+s: Nt.State -> Safe(k, m0, s) -> P(k, m0, g(x)(s))) -> P(k, m0, Nt.Res.code(c, b => Nt.Res.need(f(b), x => s => g(x)(s)))):
  match c:
    case Some{+b}:
      need(k, m0, f(b), x => s => g(x)(s), p, h)
    case None{}:
      Unit{}

