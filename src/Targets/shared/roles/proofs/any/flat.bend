# Codes that write past the first cell, and to the flat memory
# ============================================================
#
# As low_code.bend, but a level says how far past the free place of a heap an address in a local is, and a code can write to the flat
# memory, which is one word of the memory. All its calls are in the list of the levels. So the free place only grows.

import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../closed.bend as Cl
import ../low_kept.bend as Lo

# Levels
# ------

# 0: no address; 1 and more: an address so far
def Levs() -> Data:
  List<&2, Nat>

def snoc(fs: Levs(), b: Nat) -> Levs():
  match fs:
    case Nil{}:
      [b]
    case Con{f, rest}:
      Con{f, snoc(rest, b)}

def lev(fs: Levs(), i: Nat) -> Nat:
  match fs i:
    case Nil{} _:
      0n
    case Con{f, _} 0n:
      f
    case Con{_, rest} 1n+j:
      lev(rest, j)

def Lev(+k: Nat, b: Nat, w: Maybe<&2, Nt.Wd>) -> Data:
  match b:
    case 0n:
      Unit
    case 1n+j:
      Lo.Far(Nat.add(j, k), w)

def lev.none(+k: Nat, b: Nat) -> Lev(k, b, None{}):
  match b:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def far.less(+j: Nat, +k: Nat, w: Maybe<&2, Nt.Wd>, f: Lo.Far(k, w), +le: Gc.Le(j, k)) -> Lo.Far(j, w):
  match w f:
    case Some{_} Tuple{+a, Tuple{ex, +h}}:
      (a, (ex, K.le.trans(Nat.add(j, 24n), Nat.add(k, 24n), a, L.le.right(j, k, 24n, le), h)))
    case None{} _:
      Unit{}

def lev.less(+k: Nat, g: Nat, d: Nat, +w: Maybe<&2, Nt.Wd>, l: Lev(k, d, w), h: Cl.T(Nat.is_le(g, d))) -> Lev(k, g, w):
  match g d:
    case 0n _:
      Unit{}
    case 1n+(+i) 1n+(+j):
      far.less(Nat.add(i, k), Nat.add(j, k), w, l, L.le.right(i, j, k, h))
    case 1n+(+i) 0n:
      K.ff(Lev(k, 1n+i, w), h)

def Locs(+k: Nat, fs: Levs(), ls: Lo.Ws()) -> Data:
  match fs ls:
    case Nil{} Nil{}:
      Unit
    case Con{b, rest} Con{+x, more}:
      Gc.And(Lev(k, b, Some{x}), Locs(k, rest, more))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

def locs.snoc(+k: Nat, fs: Levs(), ls: Lo.Ws(), +b: Nat, +x: Nt.Wd, h: Locs(k, fs, ls), o: Lev(k, b, Some{x})) -> Locs(k, snoc(fs, b), Nt.Wds.snoc(ls, x)):
  match fs ls h:
    case Nil{} Nil{} _:
      (o, Unit{})
    case Con{_, +rest} Con{+y, +more} Tuple{a, h}:
      (a, locs.snoc(k, rest, more, b, x, h, o))
    case Nil{} Con{+y, +more} no:
      Empty.absurd(Locs(k, snoc(Nil{}, b), Nt.Wds.snoc(Con{y, more}, x)), no)
    case Con{+f, +rest} Nil{} no:
      Empty.absurd(Locs(k, snoc(Con{f, rest}, b), Nt.Wds.snoc(Nil{}, x)), no)

def locs.at(+k: Nat, fs: Levs(), ls: Lo.Ws(), j: Nat, h: Locs(k, fs, ls)) -> Lev(k, lev(fs, j), Nt.Wds.get(ls, j)):
  match fs ls j h:
    case Nil{} _ _ _:
      Unit{}
    case Con{_, _} Con{_, _} 0n Tuple{a, _}:
      a
    case Con{_, +rest} Con{_, +more} 1n+(+p) Tuple{_, h}:
      locs.at(k, rest, more, p, h)
    case Con{+b, +rest} Nil{} +p no:
      Empty.absurd(Lev(k, lev(Con{b, rest}, p), Nt.Wds.get(Nil{}, p)), no)

# Expressions
# -----------

def numb(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.imm{Nt.Wd.num{n}}:
      n
    case _:
      0n

def up(b: Nat, +n: Nat) -> Nat:
  match b:
    case 0n:
      0n
    case 1n+j:
      1n+Nat.add(n, j)

def down(b: Nat, +n: Nat) -> Nat:
  match b:
    case 0n:
      0n
    case 1n+(+j):
      Bool.pick(Nat, Nat.is_le(n, j), 1n+Nat.sub(j, n), 0n)

def down.by(e: Nt.Exp, b: Nat) -> Nat:
  match e:
    case Nt.Exp.imm{Nt.Wd.num{n}}:
      down(b, n)
    case _:
      0n

# the level of the word of e
def dist(e: Nt.Exp, +fs: Levs()) -> Nat:
  match e:
    case Nt.Exp.loc{i}:
      lev(fs, i)
    case Nt.Exp.reg{0n}:
      1n
    case Nt.Exp.op{Nt.Op.plus{}, y, z}:
      up(dist(y, fs), numb(z))
    case Nt.Exp.op{Nt.Op.minus{}, y, z}:
      down.by(z, dist(y, fs))
    case _:
      0n

# v is a number from q on, when it is one
def Big(+q: Nat, v: Maybe<&2, Nt.Wd>) -> Data:
  match v:
    case Some{Nt.Wd.num{+n}}:
      Gc.Le(q, n)
    case _:
      Unit

def big.zero(v: Maybe<&2, Nt.Wd>) -> Big(0n, v):
  match v:
    case None{}:
      Unit{}
    case Some{Nt.Wd.num{+n}}:
      K.le.of_zero(n)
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

def big.run(e: Nt.Exp, +ls: Lo.Ws(), +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat) -> Big(numb(e), Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{+i}:
      big.zero(Nt.Exp.run(Nt.Exp.loc{i}, ls, m, gs, pages))
    case Nt.Exp.reg{+i}:
      big.zero(Nt.Exp.run(Nt.Exp.reg{i}, ls, m, gs, pages))
    case Nt.Exp.load{+c0, +c1}:
      big.zero(Nt.Exp.run(Nt.Exp.load{c0, c1}, ls, m, gs, pages))
    case Nt.Exp.field{+c0, +c1, +c2}:
      big.zero(Nt.Exp.run(Nt.Exp.field{c0, c1, c2}, ls, m, gs, pages))
    case Nt.Exp.byte{+c0, +c1}:
      big.zero(Nt.Exp.run(Nt.Exp.byte{c0, c1}, ls, m, gs, pages))
    case Nt.Exp.op{+c0, +c1, +c2}:
      big.zero(Nt.Exp.run(Nt.Exp.op{c0, c1, c2}, ls, m, gs, pages))
    case Nt.Exp.if{+c0, +c1, +c2, +c3, +c4}:
      big.zero(Nt.Exp.run(Nt.Exp.if{c0, c1, c2, c3, c4}, ls, m, gs, pages))
    case Nt.Exp.imm{Nt.Wd.num{+n}}:
      K.le.refl(n)
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.adr{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      Unit{}

def plus.adr(+k: Nat, +j: Nat, +q: Nat, +a: Nat, v: Maybe<&2, Nt.Wd>, +le: Gc.Le(Nat.add(Nat.add(j, k), 24n), a), b: Big(q, v)) -> Lo.Far(Nat.add(Nat.add(q, j), k), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{a}}, v)):
  match v b:
    case None{} _:
      Unit{}
    case Some{Nt.Wd.num{+n}} +big:
      Lo.far.fit(Nt.Nat.fits(Nat.add(n, a)), Nat.add(Nat.add(q, j), k), Nat.add(n, a),
        (%Equal.sym(Nat, Nat.add(Nat.add(Nat.add(q, j), k), 24n), Nat.add(q, Nat.add(Nat.add(j, k), 24n)), Equal.trans(Nat, Nat.add(Nat.add(Nat.add(q, j), k), 24n), Nat.add(Nat.add(q, Nat.add(j, k)), 24n), Nat.add(q, Nat.add(Nat.add(j, k), 24n)),
          Equal.cong(Nat, Nat, z => Nat.add(z, 24n), Nat.add(Nat.add(q, j), k), Nat.add(q, Nat.add(j, k)), K.add.assoc(q, j, k)), K.add.assoc(q, Nat.add(j, k), 24n))) : Gc.Le(_, Nat.add(n, a));
          L.le.both(q, n, Nat.add(Nat.add(j, k), 24n), a, big, le)))
    case Some{Nt.Wd.ptr{_, _, _, _}} _:
      Unit{}
    case Some{Nt.Wd.ctor{_}} _:
      Unit{}
    case Some{Nt.Wd.odd{_}} _:
      Unit{}
    case Some{Nt.Wd.lab{_}} _:
      Unit{}
    case Some{Nt.Wd.rfl{}} _:
      Unit{}
    case Some{Nt.Wd.opq{}} _:
      Unit{}
    case Some{Nt.Wd.nil{}} _:
      Unit{}
    case Some{Nt.Wd.nat{_}} _:
      Unit{}
    case Some{Nt.Wd.word{_, _}} _:
      Unit{}
    case Some{Nt.Wd.u32{_}} _:
      Unit{}
    case Some{Nt.Wd.fun{_}} _:
      Unit{}
    case Some{Nt.Wd.exp{_}} _:
      Unit{}
    case Some{Nt.Wd.none{}} _:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}} _:
      Unit{}
    case Some{Nt.Wd.fwd{_}} _:
      Unit{}
    case Some{Nt.Wd.adr{_}} _:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}} _:
      Unit{}
    case Some{Nt.Wd.flat{_, _}} _:
      Unit{}
    case Some{Nt.Wd.slot{_, _}} _:
      Unit{}
    case Some{Nt.Wd.raw{_}} _:
      Unit{}

def plus.lev(+k: Nat, b: Nat, +q: Nat, w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, f: Lev(k, b, w), big: Big(q, v)) -> Lev(k, up(b, q), Nt.Exp.op.run(Nt.Op.plus{}, w, v)):
  match b w f:
    case 0n _ _:
      Unit{}
    case 1n+(+j) Some{+x} Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.adr{a}, ex) : Lo.Far(Nat.add(Nat.add(q, j), k), Nt.Exp.op.run(Nt.Op.plus{}, Some{_}, v))
      plus.adr(k, j, q, a, v, le, big)
    case 1n+(+j) None{} _:
      Unit{}

def sub.le(+n: Nat, +i: Nat, +c: Nat, +a: Nat, +h: Gc.Le(Nat.add(n, Nat.add(i, c)), a)) -> Gc.Le(Nat.add(i, c), Nat.sub(a, n)):
  +le = {K.le.trans(n, Nat.add(n, Nat.add(i, c)), a, K.le.add(n, Nat.add(i, c)), h) : Gc.Le(n, a)}
  L.le.less(n, Nat.add(i, c), Nat.sub(a, n), (%Equal.sym(Nat, Nat.add(n, Nat.sub(a, n)), a, K.le.sub(n, a, le)) : Gc.Le(Nat.add(n, Nat.add(i, c)), _); h))

def minus.fit(ok: Bool, +k: Nat, +a: Nat, le: Gc.Le(Nat.add(k, 24n), a)) -> Lo.Far(k, Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.fit(ok, Nt.Wd.adr{a}), w => Nt.Wd.fit(w))):
  match ok:
    case True{}:
      Lo.far.fit(Nt.Nat.fits(a), k, a, le)
    case False{}:
      Unit{}

def minus.if(b: Bool, +k: Nat, +j: Nat, +n: Nat, +a: Nat, le: Gc.Le(Nat.add(Nat.add(j, k), 24n), a), +e: {Nat.is_le(n, j) == b : Bool}) -> Lev(k, Bool.pick(Nat, b, 1n+Nat.sub(j, n), 0n), Nt.Exp.op.run(Nt.Op.minus{}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.num{n}})):
  match b:
    case True{}:
      +i = Nat.sub(j, n)
      minus.fit(Nat.is_le(n, a), Nat.add(i, k), Nat.sub(a, n), (%Equal.sym(Nat, Nat.add(Nat.add(i, k), 24n), Nat.add(i, Nat.add(k, 24n)), K.add.assoc(i, k, 24n)) : Gc.Le(_, Nat.sub(a, n));
        sub.le(n, i, Nat.add(k, 24n), a, (%K.add.assoc(n, i, Nat.add(k, 24n)) : Gc.Le(_, a);
          %Equal.sym(Nat, Nat.add(n, i), j, K.le.sub(n, j, e)) : Gc.Le(Nat.add(_, Nat.add(k, 24n)), a); (%K.add.assoc(j, k, 24n) : Gc.Le(_, a); le)))))
    case False{}:
      Unit{}

def minus.num(+k: Nat, b: Nat, +n: Nat, w: Maybe<&2, Nt.Wd>, f: Lev(k, b, w)) -> Lev(k, down(b, n), Nt.Exp.op.run(Nt.Op.minus{}, w, Some{Nt.Wd.num{n}})):
  match b w f:
    case 0n _ _:
      Unit{}
    case 1n+(+j) Some{+x} Tuple{+a, Tuple{ex, +le}}:
      %Equal.sym(Nt.Wd, x, Nt.Wd.adr{a}, ex) : Lev(k, down(1n+j, n), Nt.Exp.op.run(Nt.Op.minus{}, Some{_}, Some{Nt.Wd.num{n}}))
      minus.if(Nat.is_le(n, j), k, j, n, a, le, {==})
    case 1n+(+j) None{} _:
      lev.none(k, Bool.pick(Nat, Nat.is_le(n, j), 1n+Nat.sub(j, n), 0n))

def minus.lev(e: Nt.Exp, +k: Nat, +b: Nat, +w: Maybe<&2, Nt.Wd>, +ls: Lo.Ws(), +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, f: Lev(k, b, w)) -> Lev(k, down.by(e, b), Nt.Exp.op.run(Nt.Op.minus{}, w, Nt.Exp.run(e, ls, m, gs, pages))):
  match e:
    case Nt.Exp.loc{_}:
      Unit{}
    case Nt.Exp.reg{_}:
      Unit{}
    case Nt.Exp.load{_, _}:
      Unit{}
    case Nt.Exp.field{_, _, _}:
      Unit{}
    case Nt.Exp.byte{_, _}:
      Unit{}
    case Nt.Exp.op{_, _, _}:
      Unit{}
    case Nt.Exp.if{_, _, _, _, _}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.num{+n}}:
      minus.num(k, b, n, w, f)
    case Nt.Exp.imm{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.ctor{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.odd{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.lab{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.rfl{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.opq{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.nat{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.word{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.u32{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.fun{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.exp{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.none{}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.fwd{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.adr{_}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.flat{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.slot{_, _}}:
      Unit{}
    case Nt.Exp.imm{Nt.Wd.raw{_}}:
      Unit{}

def lev.first(+k: Nat, +gs: Lo.Ws(), hi: Lo.High(k, gs)) -> Lo.Far(k, Nt.Wds.get(gs, 0n)):
  match hi:
    case Tuple{+a, Tuple{+rest, Tuple{e, le}}}:
      %Equal.sym(Lo.Ws(), gs, Con{Nt.Wd.adr{a}, rest}, e) : Lo.Far(k, Nt.Wds.get(_, 0n))
      (a, ({==}, le))

def lev.run(e: Nt.Exp, +fs: Levs(), +k: Nat, +ls: Lo.Ws(), +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, +hl: Locs(k, fs, ls), +hi: Lo.High(k, gs)) -> Lev(k, dist(e, fs), Nt.Exp.run(e, ls, m, gs, pages)):
  match e:
    case Nt.Exp.loc{+j}:
      locs.at(k, fs, ls, j, hl)
    case Nt.Exp.reg{0n}:
      lev.first(k, gs, hi)
    case Nt.Exp.reg{1n+_}:
      Unit{}
    case Nt.Exp.op{Nt.Op.plus{}, +y, +z}:
      plus.lev(k, dist(y, fs), numb(z), Nt.Exp.run(y, ls, m, gs, pages), Nt.Exp.run(z, ls, m, gs, pages), lev.run(y, fs, k, ls, m, gs, pages, hl, hi), big.run(z, ls, m, gs, pages))
    case Nt.Exp.op{Nt.Op.minus{}, +y, +z}:
      minus.lev(z, k, dist(y, fs), Nt.Exp.run(y, ls, m, gs, pages), ls, m, gs, pages, lev.run(y, fs, k, ls, m, gs, pages, hl, hi))
    case Nt.Exp.imm{_}:
      Unit{}
    case Nt.Exp.load{_, _}:
      Unit{}
    case Nt.Exp.field{_, _, _}:
      Unit{}
    case Nt.Exp.byte{_, _}:
      Unit{}
    case Nt.Exp.if{_, _, _, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.q1{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.succ{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.cons{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.snoc{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.to_u32{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.label{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.build{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.odd{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.data{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.prim{_}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.move{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.adr{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.fwd{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.size{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.span{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.add{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.sub{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.half{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.words{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.slot{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.left{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.right{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.from{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.count{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.arr{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.num{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.mul{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.u32_of_num{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.share{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.keep{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.own{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.fresh{}, _, _}:
      Unit{}
    case Nt.Exp.op{Nt.Op.at{}, _, _}:
      Unit{}

def lev.exp(+e: Nt.Exp, +fs: Levs(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), h: Lo.Safe(k, m0, s)) -> Lev(k, dist(e, fs), Nt.State.exp(s, e, ls)):
  match s h:
    case Nt.State{+m, +gs, +pages, _, _} Tuple{+hi, _}:
      lev.run(e, fs, k, ls, m, gs, pages, hl, hi)

def far.exp(+e: Nt.Exp, +fs: Levs(), +k: Nat, +m0: Lo.Ws(), +s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s), +i: Cl.T(Nat.is_le(1n, dist(e, fs)))) -> Lo.Far(k, Nt.State.exp(s, e, ls)):
  lev.less(k, 1n, dist(e, fs), Nt.State.exp(s, e, ls), lev.exp(e, fs, k, m0, s, ls, hl, h), i)

# the word of e with the level of e
def word.if(+k: Nat, +m0: Lo.Ws(), +b: Nat, w: Maybe<&2, Nt.Wd>, f: Lev(k, b, w), -g: Nt.Wd -> Nt.Res, h: @+x: Nt.Wd -> Lev(k, b, Some{x}) -> Lo.P(k, m0, g(x))) -> Lo.P(k, m0, Nt.Res.word(w, x => g(x))):
  match w:
    case Some{+x}:
      h(x)(f)
    case None{}:
      Unit{}

# Arguments
# ---------

def args.are(es: List<&2, Nt.Exp>, gs: Levs(), +fs: Levs()) -> Bool:
  match es gs:
    case Nil{} Nil{}:
      True{}
    case Con{e, rest} Con{g, more}:
      Bool.and(Nat.is_le(g, dist(e, fs)), args.are(rest, more, fs))
    case Nil{} Con{_, _}:
      False{}
    case Con{_, _} Nil{}:
      False{}

def Some.locs(+k: Nat, +gs: Levs(), ws: Maybe<&2, Lo.Ws()>) -> Data:
  match ws:
    case Some{+xs}:
      Locs(k, gs, xs)
    case None{}:
      Unit

def cons.locs(+k: Nat, +g: Nat, +more: Levs(), w: Maybe<&2, Nt.Wd>, ws: Maybe<&2, Lo.Ws()>, f: Lev(k, g, w), r: Some.locs(k, more, ws)) -> Some.locs(k, Con{g, more}, Nt.Wds.cons(w, ws)):
  match w ws:
    case Some{+x} Some{+xs}:
      (f, r)
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}
    case Some{_} None{}:
      Unit{}

def args.run(es: List<&2, Nt.Exp>, gs: Levs(), +fs: Levs(), +k: Nat, +ls: Lo.Ws(), +m: Lo.Ws(), +rs: Lo.Ws(), +pages: Nat, +hl: Locs(k, fs, ls), +hi: Lo.High(k, rs), +i: Cl.T(args.are(es, gs, fs))) -> Some.locs(k, gs, Nt.Exp.runs(es, ls, m, rs, pages)):
  match es gs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+e, +rest} Con{+g, +more}:
      +a = Nat.is_le(g, dist(e, fs))
      cons.locs(k, g, more, Nt.Exp.run(e, ls, m, rs, pages), Nt.Exp.runs(rest, ls, m, rs, pages), lev.less(k, g, dist(e, fs), Nt.Exp.run(e, ls, m, rs, pages), lev.run(e, fs, k, ls, m, rs, pages, hl, hi), K.and.l(a, args.are(rest, more, fs), i)),
        args.run(rest, more, fs, k, ls, m, rs, pages, hl, hi, K.and.r(a, args.are(rest, more, fs), i)))
    case Nil{} Con{+g, +more}:
      K.ff(Some.locs(k, Con{g, more}, Nt.Exp.runs(Nil{}, ls, m, rs, pages)), i)
    case Con{+e, +rest} Nil{}:
      K.ff(Some.locs(k, Nil{}, Nt.Exp.runs(Con{e, rest}, ls, m, rs, pages)), i)

def args.exps(+es: List<&2, Nt.Exp>, +gs: Levs(), +fs: Levs(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), h: Lo.Safe(k, m0, s), +i: Cl.T(args.are(es, gs, fs))) -> Some.locs(k, gs, Nt.State.exps(s, es, ls)):
  match s h:
    case Nt.State{+m, +rs, +pages, _, _} Tuple{+hi, _}:
      args.run(es, gs, fs, k, ls, m, rs, pages, hl, hi, i)

def words.locs(+k: Nat, +m0: Lo.Ws(), +gs: Levs(), w: Maybe<&2, Lo.Ws()>, q: Some.locs(k, gs, w), -f: Lo.Ws() -> Nt.Res, h: @+x: Lo.Ws() -> Locs(k, gs, x) -> Lo.P(k, m0, f(x))) -> Lo.P(k, m0, Nt.Res.words(w, x => f(x))):
  match w:
    case Some{+x}:
      h(x)(q)
    case None{}:
      Unit{}

# Functions
# ---------

# the function u with the levels of its words
type Leveled is Data:
  Leveled{u: Nat, fs: Levs()}

def Sigs() -> Data:
  List<&2, Leveled>

def sig.at(us: Sigs(), +u: Nat) -> Maybe<&2, Levs()>:
  match us:
    case Nil{}:
      None{}
    case Con{Leveled{v, fs}, rest}:
      Bool.pick(Maybe<&2, Levs()>, Nat.is_eq(v, u), Some{fs}, sig.at(rest, u))

def sig.takes(m: Maybe<&2, Levs()>, +es: List<&2, Nt.Exp>, +fs: Levs()) -> Bool:
  match m:
    case Some{gs}:
      args.are(es, gs, fs)
    case None{}:
      False{}

def is.zero(a: Nt.Exp, i: Nat) -> Bool:
  match a i:
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 0n:
      True{}
    case _ _:
      False{}

def Fn.check(f: Nt.Fn, +us: Sigs(), +es: List<&2, Nt.Exp>, +fs: Levs()) -> Bool:
  match f:
    case Nt.Fn.rt{+u}:
      sig.takes(sig.at(us, u), es, fs)
    case Nt.Fn.def{_, _, _}:
      False{}

def check(c: Nt.Ins, +us: Sigs(), +fs: Levs()) -> Bool:
  match c:
    case Nt.Ins.let{+e, d}:
      check(d, us, snoc(fs, dist(e, fs)))
    case Nt.Ins.if{_, _, _, h, m}:
      Bool.and(check(h, us, fs), check(m, us, fs))
    case Nt.Ins.cell{_, _, d}:
      check(d, us, snoc(fs, 0n))
    case Nt.Ins.call{+u, +es, d}:
      Bool.and(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)))
    case Nt.Ins.fix{_, _, _, _, +u, +es, d}:
      Bool.and(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)))
    case Nt.Ins.store{+a, +i, _, d}:
      Bool.and(Bool.or(is.zero(a, i), Nat.is_le(1n, dist(a, fs))), check(d, us, fs))
    case Nt.Ins.set{0n, +e, d}:
      Bool.and(Nat.is_le(1n, dist(e, fs)), check(d, us, fs))
    case Nt.Ins.set{1n+_, _, d}:
      check(d, us, fs)
    case Nt.Ins.put{_, _, _, _}:
      False{}
    case Nt.Ins.grow{_, d}:
      check(d, us, snoc(fs, 0n))
    case Nt.Ins.flat_get{_, d}:
      check(d, us, snoc(fs, 0n))
    case Nt.Ins.flat_set{_, _, d}:
      check(d, us, fs)
    case Nt.Ins.flat_grow{_, d}:
      check(d, us, snoc(fs, 0n))
    case Nt.Ins.jump{f, +es}:
      Fn.check(f, us, es, fs)
    case Nt.Ins.goto{_, _}:
      False{}
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

def Fun.check(d: Maybe<&2, Nt.Fun>, +us: Sigs(), +fs: Levs()) -> Bool:
  match d:
    case Some{Nt.Fun{_, _, c}}:
      check(c, us, fs)
    case None{}:
      True{}

def Checks(ts: Sigs(), +us: Sigs(), +gs: Cl.Funs()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Leveled{+u, +fs}, rest}:
      Gc.And(Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, fs)), Checks(rest, us, gs))

def checks.if(b: Bool, +v: Nat, +u: Nat, +fs: Levs(), +rs: Levs(), +m: Maybe<&2, Levs()>, +us: Sigs(), +gs: Cl.Funs(), +e: {Nat.is_eq(v, u) == b : Bool}, +a: Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{v}), us, fs)), k: @i: {m == Some{rs} : Maybe<&2, Levs()>} -> Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)), h: {Bool.pick(Maybe<&2, Levs()>, b, Some{fs}, m) == Some{rs} : Maybe<&2, Levs()>}) ->
  Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)):
  match b:
    case True{}:
      %K.some.inj(Levs(), fs, rs, h) : Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, _))
      %K.eq.nat(v, u, e) : Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{_}), us, fs))
      a
    case False{}:
      k(h)

def checks.at(ts: Sigs(), +us: Sigs(), +gs: Cl.Funs(), +u: Nat, +rs: Levs(), +a: Checks(ts, us, gs), h: {sig.at(ts, u) == Some{rs} : Maybe<&2, Levs()>}) -> Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)):
  match ts:
    case Nil{}:
      K.none.some(Levs(), Cl.T(Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, rs)), rs, h)
    case Con{Leveled{+v, +fs}, +rest}:
      (+b, +c) = a
      checks.if(Nat.is_eq(v, u), v, u, fs, rs, sig.at(rest, u), us, gs, {==}, b, i => checks.at(rest, us, gs, u, rs, c, i), h)

def code.if(z: Bool, +c: Nt.Ins, +b: Nt.Ins, +us: Sigs(), +fs: Levs(), e: {Nt.Fun.code.if(z, c) == Some{b} : Maybe<&2, Nt.Ins>}, w: Cl.T(check(c, us, fs))) -> Cl.T(check(b, us, fs)):
  match z:
    case True{}:
      %K.some.inj(Nt.Ins, c, b, e) : Cl.T(check(_, us, fs))
      w
    case False{}:
      K.none.some(Nt.Ins, Cl.T(check(b, us, fs)), b, e)

def code.in(d: Maybe<&2, Nt.Fun>, +n: Nat, +b: Nt.Ins, +us: Sigs(), +fs: Levs(), e: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}, w: Cl.T(Fun.check(d, us, fs))) -> Cl.T(check(b, us, fs)):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      code.if(Nat.is_eq(m, n), c, b, us, fs, e, w)
    case None{}:
      K.none.some(Nt.Ins, Cl.T(check(b, us, fs)), b, e)

# Runs
# ----

# a call of u with the expressions es, when the codes with p steps keep the words
def calls(m: Maybe<&2, Levs()>, +gs: Cl.Funs(), +us: Sigs(), +a: Checks(us, us, gs), +u: Nat, +p: Nat, +es: List<&2, Nt.Exp>, +fs: Levs(), +ls: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s),
  +em: {sig.at(us, u) == m : Maybe<&2, Levs()>}, i: Cl.T(sig.takes(m, es, fs)), go: @+c: Nt.Ins -> @+rs: Levs() -> @+ws: Lo.Ws() -> Cl.T(check(c, us, rs)) -> Locs(k, rs, ws) -> Lo.P(k, m0, Nt.Ins.run(p, c, ws, s, gs))) ->
  Lo.P(k, m0, Nt.Res.words(Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs))):
  match m:
    case Some{+rs}:
      +d = Nt.Fun.find(gs, Nt.Fn.rt{u})
      words.locs(k, m0, rs, Nt.State.exps(s, es, ls), args.exps(es, rs, fs, k, m0, s, ls, hl, h, i), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs), +ws => +hw =>
        Lo.code(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(p, c, ws, s, gs), +c => e => go(c)(rs)(ws)(code.in(d, List.length(&2, Nt.Wd, ws), c, us, rs, e, checks.at(us, us, gs, u, rs, a, em)))(hw)))
    case None{}:
      K.ff(Lo.P(k, m0, Nt.Res.words(Nt.State.exps(s, es, ls), ws => Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, gs))), i)

def calls.then(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Lo.Ws()>, +d: Maybe<&2, Nt.Fun>, +p: Nat, +s: Nt.State, +gs: Cl.Funs(), -g: Nt.Wd -> Nt.State -> Nt.Res, c: Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs)))), h: @+x: Nt.Wd -> @+t: Nt.State -> Lo.Safe(k, m0, t) -> Lo.P(k, m0, g(x)(t))) ->
  Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t))))):
  match w:
    case Some{+ws}:
      Lo.after.call(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t), c, h)
    case None{}:
      Unit{}

def calls.need(+k: Nat, +m0: Lo.Ws(), w: Maybe<&2, Lo.Ws()>, +d: Maybe<&2, Nt.Fun>, +p: Nat, +s: Nt.State, +gs: Cl.Funs(), -g: Nt.Wd -> Nt.State -> Nt.Res, c: Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs)))), h: @+x: Nt.Wd -> @+t: Nt.State -> Lo.Safe(k, m0, t) -> Lo.P(k, m0, g(x)(t))) ->
  Lo.P(k, m0, Nt.Res.words(w, ws => Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t))))):
  match w:
    case Some{+ws}:
      Lo.after.fix(k, m0, Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, gs), x => t => g(x)(t), c, h)
    case None{}:
      Unit{}

def zero.if(a: Nt.Exp, i: Nat, h: Cl.T(is.zero(a, i))) -> Gc.And({a == Rt.A(0n) : Nt.Exp}, {i == 0n : Nat}):
  match a i:
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 0n:
      ({==}, {==})
    case Nt.Exp.loc{+c0} +j:
      K.ff(Gc.And({Nt.Exp.loc{c0} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.reg{+c0} +j:
      K.ff(Gc.And({Nt.Exp.reg{c0} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.load{+c0, +c1} +j:
      K.ff(Gc.And({Nt.Exp.load{c0, c1} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.field{+c0, +c1, +c2} +j:
      K.ff(Gc.And({Nt.Exp.field{c0, c1, c2} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.byte{+c0, +c1} +j:
      K.ff(Gc.And({Nt.Exp.byte{c0, c1} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.op{+c0, +c1, +c2} +j:
      K.ff(Gc.And({Nt.Exp.op{c0, c1, c2} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.if{+c0, +c1, +c2, +c3, +c4} +j:
      K.ff(Gc.And({Nt.Exp.if{c0, c1, c2, c3, c4} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.ptr{+w0, +w1, +w2, +w3}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.ptr{w0, w1, w2, w3}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.ctor{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.ctor{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.odd{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.odd{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.lab{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.lab{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.rfl{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.rfl{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.opq{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.opq{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.nil{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.nil{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.nat{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.nat{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.word{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.word{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.u32{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.u32{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.fun{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.fun{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.exp{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.exp{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.none{}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.none{}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.hdr{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.hdr{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.fwd{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.fwd{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.num{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.num{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.arr{+w0, +w1, +w2, +w3}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.arr{w0, w1, w2, w3}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.flat{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.flat{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.slot{+w0, +w1}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.slot{w0, w1}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.raw{+w0}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.raw{w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.adr{1n+(+w0)}} +j:
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.adr{1n+w0}} == Rt.A(0n) : Nt.Exp}, {j == 0n : Nat}), h)
    case Nt.Exp.imm{Nt.Wd.adr{0n}} 1n+(+j):
      K.ff(Gc.And({Nt.Exp.imm{Nt.Wd.adr{0n}} == Rt.A(0n) : Nt.Exp}, {1n+j == 0n : Nat}), h)

def zero.adr(+a: Nt.Exp, +i: Nat, +k: Nat, +m0: Lo.Ws(), +m: Lo.Ws(), +rs: Lo.Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +ls: Lo.Ws(), z: Gc.And({a == Rt.A(0n) : Nt.Exp}, {i == 0n : Nat}), -g: Nat -> Nt.Res, go: @+q: Nat -> Lo.Out(k, q) -> Lo.P(k, m0, g(q))) ->
  Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(Nt.State{m, rs, pages, max, oks}, a, ls), i), q => g(q))):
  match z:
    case Tuple{ea, ei}:
      %Equal.sym(Nt.Exp, a, Rt.A(0n), ea) : Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(Nt.State{m, rs, pages, max, oks}, _, ls), i), q => g(q)))
      %Equal.sym(Nat, i, 0n, ei) : Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Some{Nt.Wd.adr{0n}}, _), q => g(q)))
      go(0n)(Inr{{==}})

def store.adr(b: Bool, +a: Nt.Exp, +i: Nat, +fs: Levs(), +k: Nat, +m0: Lo.Ws(), s: Nt.State, +ls: Lo.Ws(), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s), +e: {is.zero(a, i) == b : Bool}, j: Cl.T(Bool.or(b, Nat.is_le(1n, dist(a, fs)))), -g: Nat -> Nt.Res, go: @+q: Nat -> Lo.Out(k, q) -> Lo.P(k, m0, g(q))) ->
  Lo.P(k, m0, Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), q => g(q))):
  match b s:
    case True{} Nt.State{+m, +gs, +pages, +max, +oks}:
      zero.adr(a, i, k, m0, m, gs, pages, max, oks, ls, zero.if(a, i, e), q => g(q), go)
    case False{} Nt.State{+m, +gs, +pages, +max, +oks}:
      +z = {Nt.State{m, gs, pages, max, oks} : Nt.State}
      Lo.adr(k, m0, Nt.State.exp(z, a, ls), i, far.exp(a, fs, k, m0, z, ls, hl, h, j), q => g(q), go)

# a write to the flat memory
def flat.set(w: Maybe<&2, Nt.Wd>, s: Nt.State, +k: Nat, +m0: Lo.Ws(), h: Lo.Safe(k, m0, s)) -> Lo.S(k, m0, Nt.State.flat.of(w, s)):
  match w s h:
    case Some{+x} Nt.State{+m, _, _, _, _} Tuple{hi, eq}:
      (hi, Lo.same.set(k, m0, m, Nt.Flat.at(), x, Inr{{==}}, eq))
    case None{} _ _:
      Unit{}

def flat.ok(ok: Bool, +k: Nat, +m0: Lo.Ws(), +n: Nat, +f: Nt.Wd, +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, h: Lo.Safe(k, m0, Nt.State{m, gs, pages, max, oks})) -> Lo.Q(k, m0, Nt.State.flat.grow.ok(ok, n, f, m, gs, pages, max, oks)):
  match ok h:
    case True{} Tuple{hi, eq}:
      (hi, Lo.same.set(k, m0, m, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(f), Nat.add(n, Nt.Flat.pages(f))}, Inr{{==}}, eq))
    case False{} h:
      h

def flat.if(in: Bool, oks: List<&2, Bool>, +k: Nat, +m0: Lo.Ws(), +n: Nat, +f: Nt.Wd, +m: Lo.Ws(), +gs: Lo.Ws(), +pages: Nat, +max: Nat, h: Lo.Safe(k, m0, Nt.State{m, gs, pages, max, oks})) -> Lo.Q(k, m0, Nt.State.flat.grow.if(in, n, f, m, gs, pages, max, oks)):
  match in oks:
    case True{} Con{+ok, +rest}:
      flat.ok(ok, k, m0, n, f, m, gs, pages, max, rest, h)
    case True{} Nil{}:
      flat.ok(True{}, k, m0, n, f, m, gs, pages, max, Nil{}, h)
    case False{} Nil{}:
      h
    case False{} Con{_, _}:
      h

def flat.grow(+k: Nat, +m0: Lo.Ws(), s: Nt.State, +n: Nat, h: Lo.Safe(k, m0, s)) -> Lo.Q(k, m0, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      +f = Nt.Mem.get(m, Nt.Flat.at())
      flat.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(f)), max), oks, k, m0, n, f, m, gs, pages, max, h)

def goes(n: Nat, c: Nt.Ins, +gs: Cl.Funs(), +us: Sigs(), +a: Checks(us, us, gs), +fs: Levs(), +ls: Lo.Ws(), +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +t: Cl.T(check(c, us, fs)), +hl: Locs(k, fs, ls), +h: Lo.Safe(k, m0, s)) -> Lo.P(k, m0, Nt.Ins.run(n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      word.if(k, m0, dist(e, fs), Nt.State.exp(s, e, ls), lev.exp(e, fs, k, m0, s, ls, hl, h), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => +o => goes(n0, d, gs, us, a, snoc(fs, dist(e, fs)), Nt.Wds.snoc(ls, w), s, k, m0, t, locs.snoc(k, fs, ls, dist(e, fs), w, hl, o), h))
    case +n0 Nt.Ins.if{+o, +y, +z, +c1, +c2}:
      Lo.test(k, m0, Nt.State.test(s, o, y, z, ls), Nt.Ins.run(n0, c1, ls, s, gs), Nt.Ins.run(n0, c2, ls, s, gs), goes(n0, c1, gs, us, a, fs, ls, s, k, m0, K.and.l(check(c1, us, fs), check(c2, us, fs), t), hl, h), goes(n0, c2, gs, us, a, fs, ls, s, k, m0, K.and.r(check(c1, us, fs), check(c2, us, fs), t), hl, h))
    case +n0 Nt.Ins.cell{+y, +es, +d}:
      Lo.words(k, m0, Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, y, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws =>
        Lo.made(k, m0, Nt.State.cell(s, y, ws), Lo.cell(k, m0, s, y, ws, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => +h2 => goes(n0, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s2, k, m0, t, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h2)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d}:
      +b0 = Bool.or(is.zero(b, i), Nat.is_le(1n, dist(b, fs)))
      store.adr(is.zero(b, i), b, i, fs, k, m0, s, ls, hl, h, {==}, K.and.l(b0, check(d, us, fs), t), q => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs))), +q => +o =>
        Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, q, w), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w =>
          Lo.state(k, m0, Nt.State.store(s, q, w), Lo.store(k, m0, s, q, w, o, h), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => +h2 => goes(n0, d, gs, us, a, fs, ls, s2, k, m0, K.and.r(b0, check(d, us, fs), t), hl, h2))))
    case +n0 Nt.Ins.set{0n, +e, +d}:
      Lo.word.far(k, m0, Nt.State.exp(s, e, ls), far.exp(e, fs, k, m0, s, ls, hl, h, K.and.l(Nat.is_le(1n, dist(e, fs)), check(d, us, fs), t)), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, 0n, w), gs), +w => fw =>
        goes(n0, d, gs, us, a, fs, ls, Nt.State.set(s, 0n, w), k, m0, K.and.r(Nat.is_le(1n, dist(e, fs)), check(d, us, fs), t), hl, Lo.set(k, m0, s, 0n, w, Inl{fw}, h)))
    case +n0 Nt.Ins.set{1n+(+i), +e, +d}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, 1n+i, w), gs), +w => goes(n0, d, gs, us, a, fs, ls, Nt.State.set(s, 1n+i, w), k, m0, t, hl, Lo.set(k, m0, s, 1n+i, w, Inr{K.le.of_zero(i)}, h)))
    case +n0 Nt.Ins.put{+b, +y, +e, +d}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(n0, Nt.Ins.put{b, y, e, d}, ls, s, gs)), t)
    case +n0 Nt.Ins.grow{+e, +d}:
      Lo.num(k, m0, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +j =>
        Lo.made(k, m0, Nt.State.grow(s, j), Lo.grow(k, m0, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => +h2 => goes(n0, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s2, k, m0, t, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h2)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Lo.word(k, m0, Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(n0, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s, k, m0, t, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, gs)), +w =>
        Lo.state(k, m0, Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s), flat.set(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, b, ls), w), s, k, m0, h), s2 => Nt.Ins.run(n0, d, ls, s2, gs), +s2 => +h2 => goes(n0, d, gs, us, a, fs, ls, s2, k, m0, t, hl, h2)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Lo.num(k, m0, Nt.State.exp(s, e, ls), j => Nt.Res.made(Nt.State.flat.grow(s, j), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +j =>
        Lo.made(k, m0, Nt.State.flat.grow(s, j), flat.grow(k, m0, s, j, h), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => +h2 => goes(n0, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s2, k, m0, t, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h2)))
    case 0n Nt.Ins.call{_, _, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +td = {K.and.r(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)), t) : Cl.T(check(d, us, snoc(fs, 0n)))}
      calls.then(k, m0, Nt.State.exps(s, es, ls), Nt.Fun.find(gs, Nt.Fn.rt{u}), p, s, gs, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs),
        calls(sig.at(us, u), gs, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, K.and.l(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)), t), +c => +rs => +ws => +i => +l => goes(p, c, gs, us, a, rs, ws, s, k, m0, i, l, h)),
        +w => +s2 => +h2 => goes(1n+p, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s2, k, m0, td, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h2))
    case 0n Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d}:
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, gs), Nt.Res.more{}, +w => goes(0n, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s, k, m0, K.and.r(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)), t), locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +y, +z, +b, +u, +es, +d}:
      +td = {K.and.r(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)), t) : Cl.T(check(d, us, snoc(fs, 0n)))}
      Lo.fix(k, m0, Nt.State.test(s, o, y, z, ls), Nt.State.exp(s, b, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, gs),
        Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(gs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), v => Nt.Res.need(Nt.Ins.run(p, v, ws, s, gs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))),
        +w => goes(1n+p, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s, k, m0, td, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h),
        calls.need(k, m0, Nt.State.exps(s, es, ls), Nt.Fun.find(gs, Nt.Fn.rt{u}), p, s, gs, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, gs),
          calls(sig.at(us, u), gs, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, K.and.l(sig.takes(sig.at(us, u), es, fs), check(d, us, snoc(fs, 0n)), t), +c => +rs => +ws => +i => +l => goes(p, c, gs, us, a, rs, ws, s, k, m0, i, l, h)),
          +w => +s2 => +h2 => goes(1n+p, d, gs, us, a, snoc(fs, 0n), Nt.Wds.snoc(ls, w), s2, k, m0, td, locs.snoc(k, fs, ls, 0n, w, hl, Unit{}), h2)))
    case 0n Nt.Ins.jump{_, _}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.rt{+u}, +es}:
      calls(sig.at(us, u), gs, us, a, u, p, es, fs, ls, s, k, m0, hl, h, {==}, t, +c => +rs => +ws => +i => +l => goes(p, c, gs, us, a, rs, ws, s, k, m0, i, l, h))
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.def{+b, +y, +z}, +es}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.def{b, y, z}, es}, ls, s, gs)), t)
    case +n0 Nt.Ins.goto{+i, +es}:
      K.ff(Lo.P(k, m0, Nt.Ins.run(n0, Nt.Ins.goto{i, es}, ls, s, gs)), t)
    case _ Nt.Ins.ret{+e}:
      Lo.word(k, m0, Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, +w => h)
    case _ Nt.Ins.trap{}:
      Unit{}
