# flat: what the count knows of an environment is so
# ==================================================
#
# The count (bytes.bend: Know) says how many bytes it takes to push each level of the naive
# environment. Flat has a symbol for each level, and Select an expression for each value of the
# block. Rel says that these agree. r: the most bytes of the index of a local, as long as the
# function has few locals.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/run_levels.bend as L
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_piece.bend as Pi
import ./bytes_fits.bend as Fi

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

# Select's environment
# --------------------
#
# This part alone knows how Select keeps it.

# the word at the level i, of the n words es
def At(n: Nat, es: List<&2, Nt.Exp>, i: Nat) -> Nt.Exp:
  Sl.Env.at(Sl.Env{n, es}, i)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.self(p)

def sub.less(n: Nat, i: Nat, h: Lt(i, n)) -> {1n+Nat.sub(n, 1n+i) == Nat.sub(n, i) : Nat}:
  match n i:
    case 0n 0n:
      K.ff({1n+Nat.sub(0n, 1n) == Nat.sub(0n, 0n) : Nat}, h)
    case 0n 1n+(+ip):
      K.ff({1n+Nat.sub(0n, 2n+ip) == Nat.sub(0n, 1n+ip) : Nat}, h)
    case 1n+(+np) 0n:
      %Equal.sym(Nat, Nat.sub(np, 0n), np, K.sub.zero(np)) : {1n+_ == Nat.sub(1n+np, 0n) : Nat}
      {==}
    case 1n+np 1n+ip:
      sub.less(np, ip, h)

# the new level
def at.new(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp) -> {At(1n+n, Con{e, es}, n) == e : Nt.Exp}:
  %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.self(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
  {==}

# the levels before it stay
def at.old(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +i: Nat, h: Lt(i, n)) -> {At(1n+n, Con{e, es}, i) == At(n, es, i) : Nt.Exp}:
  %sub.less(n, i, h) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == At(n, es, i) : Nt.Exp}
  {==}

# Words that are cheap to push
# ----------------------------

# it takes at most n bytes to push e, when the index of a local has at most r bytes. The first l
# locals are set
def Near(e: Nt.Exp, +n: Nat, +l: Nat, +r: Nat) -> Data:
  match e:
    case Nt.Exp.loc{+j}:
      K.P2(Lt(j, l), {Nat.is_le(1n+Nat.min(Pi.Idx(j), r), n) == True{} : Bool})
    case Nt.Exp.load{Nt.Exp.loc{+j}, i}:
      K.P2(Lt(j, l), K.P2(Lt(i, 16n), {Nat.is_le(5n+Nat.min(Pi.Idx(j), r), n) == True{} : Bool}))
    case Nt.Exp.imm{v}:
      {Nat.is_le(Pi.Z(Em.Wd.put(v, Nil{})), n) == True{} : Bool}
    case _:
      Empty

def near.elim(-P: Nt.Exp -> Type, e: Nt.Exp, -n: Nat, -l: Nat, -r: Nat, h: Near(e, n, l, r),
  fl: @+j: Nat -> Lt(j, l) -> {Nat.is_le(1n+Nat.min(Pi.Idx(j), r), n) == True{} : Bool} -> P(Nt.Exp.loc{j}),
  fd: @+j: Nat -> @+i: Nat -> Lt(j, l) -> Lt(i, 16n) -> {Nat.is_le(5n+Nat.min(Pi.Idx(j), r), n) == True{} : Bool} -> P(Nt.Exp.load{Nt.Exp.loc{j}, i}),
  fi: @+v: Nt.Wd -> {Nat.is_le(Pi.Z(Em.Wd.put(v, Nil{})), n) == True{} : Bool} -> P(Nt.Exp.imm{v})) -> P(e):
  match e:
    case Nt.Exp.loc{+j}:
      (a, b) = h
      fl(j, a, b)
    case Nt.Exp.imm{+v}:
      fi(v, h)
    case Nt.Exp.load{Nt.Exp.loc{+j}, +i}:
      (a, c) = h
      (q, b) = c
      fd(j, i, a, q, b)
    case Nt.Exp.load{Nt.Exp.imm{_}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.reg{_}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.load{_, _}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.field{_, _, _}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.byte{_, _}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.op{_, _, _}, _}:
      match h:
    case Nt.Exp.load{Nt.Exp.if{_, _, _, _, _}, _}:
      match h:
    case Nt.Exp.reg{_}:
      match h:
    case Nt.Exp.field{_, _, _}:
      match h:
    case Nt.Exp.byte{_, _}:
      match h:
    case Nt.Exp.op{_, _, _}:
      match h:
    case Nt.Exp.if{_, _, _, _, _}:
      match h:

# with more locals
def near.up(e: Nt.Exp, +n: Nat, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Near(e, n, l, r)) -> Near(e, n, m, r):
  near.elim(x => Near(x, n, m, r), e, n, l, r, h,
    +j => a => b => (K.lt.le.lt(j, l, m, a, g), b),
    +j => +i => a => q => b => (K.lt.le.lt(j, l, m, a, g), (q, b)),
    +v => p => p)

# What is known of a level
# ------------------------

# the bytes of the constant v
def Imm(v: Fl.Val) -> Nat:
  Pi.Z(Em.Wd.put(Sl.Wd.of(v), Nil{}))

def Val.is_lab(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}:
      True{}
    case _:
      False{}

def lab.elim(-P: Fl.Val -> Data, v: Fl.Val, h: {Val.is_lab(v) == True{} : Bool}, f: @+q: List<&2, Word(8n)> -> P(Fl.Val.lab{q})) -> P(v):
  match v:
    case Fl.Val.lab{+q}:
      f(q)
    case Fl.Val.rfl{}:
      K.ff(P(Fl.Val.rfl{}), h)
    case Fl.Val.opq{}:
      K.ff(P(Fl.Val.opq{}), h)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff(P(Fl.Val.tup{q, a, b}), h)
    case Fl.Val.ctor{+a, +b}:
      K.ff(P(Fl.Val.ctor{a, b}), h)
    case Fl.Val.nat{+n}:
      K.ff(P(Fl.Val.nat{n}), h)
    case Fl.Val.u32{+n}:
      K.ff(P(Fl.Val.u32{n}), h)
    case Fl.Val.word{+m, +w}:
      K.ff(P(Fl.Val.word{m, w}), h)
    case Fl.Val.odd{+n}:
      K.ff(P(Fl.Val.odd{n}), h)
    case Fl.Val.fun{+a, +b}:
      K.ff(P(Fl.Val.fun{a, b}), h)
    case Fl.Val.exp{+a, +b}:
      K.ff(P(Fl.Val.exp{a, b}), h)
    case Fl.Val.nil{}:
      K.ff(P(Fl.Val.nil{}), h)
    case Fl.Val.con{+a, +b}:
      K.ff(P(Fl.Val.con{a, b}), h)

def lab.imm(v: Fl.Val, h: {Val.is_lab(v) == True{} : Bool}) -> {Nat.is_le(Imm(v), 8n) == True{} : Bool}:
  lab.elim(x => {Nat.is_le(Imm(x), 8n) == True{} : Bool}, v, h, +q => {==})

# k is so of the level that Flat has as s: es are the words of the n values, and l locals are set
def Know.fits(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat) -> Data:
  match k s:
    case By.Know.at{x} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      K.P2(Lt(i, n), Near(At(n, es, i), x, l, r))
    case By.Know.list{a, b} Fa.Sym.list{+i, x, y}:
      K.P2(K.P2(Lt(i, n), Near(At(n, es, i), 1n+r, l, r)), K.P2(Know.fits(a, x, n, es, l, r), Know.fits(b, y, n, es, l, r)))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{v}}:
      {Val.is_lab(v) == True{} : Bool}
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{v}}:
      {v == Fl.Val.nil{} : Fl.Val}
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{v}}:
      {Nat.is_le(Imm(v), 8n) == True{} : Bool}
    case _ _:
      Empty

def know.elim(-P: By.Know -> Fa.Sym -> Type, k: By.Know, s: Fa.Sym, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Know.fits(k, s, n, es, l, r),
  fa: @+x: Nat -> @+i: Nat -> Lt(i, n) -> Near(At(n, es, i), x, l, r) -> P(By.Know.at{x}, Fa.Sym.atom{Fl.Atom.loc{i}}),
  fl: @+a: By.Know -> @+b: By.Know -> @+i: Nat -> @+y: Fa.Sym -> @+z: Fa.Sym -> Lt(i, n) -> Near(At(n, es, i), 1n+r, l, r) -> Know.fits(a, y, n, es, l, r) -> Know.fits(b, z, n, es, l, r) -> P(By.Know.list{a, b}, Fa.Sym.list{i, y, z}),
  fb: @+v: Fl.Val -> {Val.is_lab(v) == True{} : Bool} -> P(By.Know.lab{}, Fa.Sym.atom{Fl.Atom.imm{v}}),
  fn: @+v: Fl.Val -> {v == Fl.Val.nil{} : Fl.Val} -> P(By.Know.nil{}, Fa.Sym.atom{Fl.Atom.imm{v}}),
  fi: @+v: Fl.Val -> {Nat.is_le(Imm(v), 8n) == True{} : Bool} -> P(By.Know.imm{}, Fa.Sym.atom{Fl.Atom.imm{v}})) -> P(k, s):
  match k s:
    case By.Know.at{+x} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (a, b) = h
      fa(x, i, a, b)
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.list{+a, +b} Fa.Sym.list{+i, +y, +z}:
      (h1, q) = h
      (u, v) = h1
      (h2, h3) = q
      fl(a, b, i, y, z, u, v, h2, h3)
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      fb(v, h)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      fn(v, h)
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      fi(v, h)
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match h:

def Rel(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat) -> Data:
  match kn xs:
    case Nil{} Nil{}:
      Unit
    case Con{k, kr} Con{s, xr}:
      K.P2(Know.fits(k, s, n, es, l, r), Rel(kr, xr, n, es, l, r))
    case _ _:
      Empty

# it stays so with one value more, and with more locals
def at.up(+i: Nat, +x: Nat, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, g: {Nat.is_le(l, m) == True{} : Bool}, h: K.P2(Lt(i, n), Near(At(n, es, i), x, l, r))) ->
  K.P2(Lt(i, 1n+n), Near(At(1n+n, Con{e, es}, i), x, m, r)):
  (+a, b) = h
  (K.lt.le.lt(i, n, 1n+n, a, K.le.succ(n, n, K.le.refl(n))), (%Equal.sym(Nt.Exp, At(1n+n, Con{e, es}, i), At(n, es, i), at.old(n, es, e, i, a)) : Near(_, x, m, r); near.up(At(n, es, i), x, l, m, r, g, b) : Near(At(1n+n, Con{e, es}, i), x, m, r)))

def Next.n(u: Maybe<&2, Nt.Exp>, n: Nat) -> Nat:
  match u:
    case Some{_}:
      1n+n
    case None{}:
      n

def Next.es(u: Maybe<&2, Nt.Exp>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match u:
    case Some{e}:
      Con{e, es}
    case None{}:
      es

def at.go(u: Maybe<&2, Nt.Exp>, +i: Nat, +x: Nat, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: K.P2(Lt(i, n), Near(At(n, es, i), x, l, r))) ->
  K.P2(Lt(i, Next.n(u, n)), Near(At(Next.n(u, n), Next.es(u, es), i), x, m, r)):
  match u:
    case Some{+e}:
      at.up(i, x, n, es, e, l, m, r, g, h)
    case None{}:
      (a, b) = h
      (a, near.up(At(n, es, i), x, l, m, r, g, b))

def know.go(k: By.Know, s: Fa.Sym, +u: Maybe<&2, Nt.Exp>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Know.fits(k, s, n, es, l, r)) -> Know.fits(k, s, Next.n(u, n), Next.es(u, es), m, r):
  match k s:
    case By.Know.at{+x} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      at.go(u, i, x, n, es, l, m, r, g, h)
    case By.Know.list{+a, +b} Fa.Sym.list{+i, +y, +z}:
      (h1, q) = h
      (h2, h3) = q
      (at.go(u, i, 1n+r, n, es, l, m, r, g, h1), (know.go(a, y, u, n, es, l, m, r, g, h2), know.go(b, z, u, n, es, l, m, r, g, h3)))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{_}}:
      h
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{_}}:
      h
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{_}}:
      h
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match h:

def rel.go(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +u: Maybe<&2, Nt.Exp>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Rel(kn, xs, n, es, l, r)) -> Rel(kn, xs, Next.n(u, n), Next.es(u, es), m, r):
  match kn xs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+k, +kr} Con{+s, +xr}:
      (a, b) = h
      (know.go(k, s, u, n, es, l, m, r, g, a), rel.go(kr, xr, u, n, es, l, m, r, g, b))
    case Nil{} Con{_, _}:
      match h:
    case Con{_, _} Nil{}:
      match h:

def know.up(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Know.fits(k, s, n, es, l, r)) -> Know.fits(k, s, 1n+n, Con{e, es}, m, r):
  know.go(k, s, Some{e}, n, es, l, m, r, g, h)

def rel.up(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Rel(kn, xs, n, es, l, r)) -> Rel(kn, xs, 1n+n, Con{e, es}, m, r):
  rel.go(kn, xs, Some{e}, n, es, l, m, r, g, h)

def rel.more(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Rel(kn, xs, n, es, l, r)) -> Rel(kn, xs, n, es, m, r):
  rel.go(kn, xs, None{}, n, es, l, m, r, g, h)

# more levels
def rel.add(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +ks: List<&2, By.Know>, +ys: List<&2, Fa.Sym>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Rel(kn, xs, n, es, l, r), g: Rel(ks, ys, n, es, l, r)) ->
  Rel(By.Env.with(kn, ks), List.append(&2, Fa.Sym, xs, ys), n, es, l, r):
  match kn xs:
    case Nil{} Nil{}:
      g
    case Con{_, +kr} Con{_, +xr}:
      (a, b) = h
      (a, rel.add(kr, xr, ks, ys, n, es, l, r, b, g))
    case Nil{} Con{_, _}:
      match h:
    case Con{_, _} Nil{}:
      match h:

# Atoms
# -----

# Flat's environment with the symbols xs
def Env(xs: List<&2, Fa.Sym>) -> Fa.Env():
  L.pushes(Fa.Sym, xs, Lv.Levels.none(Fa.Sym))

def none() -> Fa.Sym:
  Fa.Sym.imm(Fl.Val.nil{})

def rel.get(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, i: Nat, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Rel(kn, xs, n, es, l, r)) ->
  Know.fits(By.Know.or(List.get(&2, By.Know, kn, i)), L.get(Fa.Sym, xs, i, none()), n, es, l, r):
  match kn xs i:
    case Nil{} Nil{} _:
      {==}
    case Con{_, _} Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, +kr} Con{_, +xr} 1n+j:
      (_, b) = h
      rel.get(kr, xr, j, n, es, l, r, b)
    case Nil{} Con{_, _} _:
      match h:
    case Con{_, _} Nil{} _:
      match h:

# FACT: what the count knows of an atom is so
def atom.fits(a: Cd.Atom, +kn: List<&2, By.Know>, +xs: List<&2, Fa.Sym>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Rel(kn, xs, n, es, l, r)) -> Know.fits(By.Atom.know(a, kn), Fa.Env.sym(Env(xs), a), n, es, l, r):
  match a:
    case Cd.Atom.loc{+i}:
      %Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, Env(xs), i, none()), L.get(Fa.Sym, xs, i, none()), L.list.at(Fa.Sym, xs, i, none())) : Know.fits(By.Know.or(List.get(&2, By.Know, kn, i)), _, n, es, l, r)
      rel.get(kn, xs, i, n, es, l, r, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

# so the word that Select pushes for it is as cheap as its price
def know.cheap(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, h: Know.fits(k, s, n, es, l, r)) -> Near(Sl.Atom.exp(Sl.Env{n, es}, Fa.Sym.at(s)), By.Price(k, r), l, r):
  know.elim(k0 => s0 => Near(Sl.Atom.exp(Sl.Env{n, es}, Fa.Sym.at(s0)), By.Price(k0, r), l, r), k, s, n, es, l, r, h,
    +x => +i => a => b => b,
    +a => +b => +i => +y => +z => u => v => h2 => h3 => v,
    +v => p => lab.imm(v, p),
    +v => p => (%Equal.sym(Fl.Val, v, Fl.Val.nil{}, p) : {Nat.is_le(Imm(_), 8n) == True{} : Bool}; {==}),
    +v => p => p)

# New levels
# ----------

# a new local, and a load from the cell that it points to
def near.loc(+l: Nat, +r: Nat) -> Near(Nt.Exp.loc{l}, 1n+r, 1n+l, r):
  (K.le.lt(l, 1n+l, K.le.refl(1n+l)), Fi.min.r(Pi.Idx(l), r))

def near.load(+l: Nat, +i: Nat, +r: Nat, h: Lt(i, 16n)) -> Near(Nt.Exp.load{Nt.Exp.loc{l}, i}, 5n+r, 1n+l, r):
  (K.le.lt(l, 1n+l, K.le.refl(1n+l)), (h, Fi.min.r(Pi.Idx(l), r)))

# While the function stays in its class z, the price is the real one
# ------------------------------------------------------------------

def min.same(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.min(1n+p, 0n) == 1n+p : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(p, q), p, min.same(p, q, h))

def idx.min(+z: Fi.Cls, +j: Nat, +l: Nat, +m: Nat, +t: U32, +w: Pi.Reg, g: Fi.Ok(Fi.Go(z, m, t, w)), u: {Nat.is_le(l, m) == True{} : Bool}, a: Lt(j, l)) -> {Nat.min(Pi.Idx(j), Fi.Cls.r(z)) == Pi.Idx(j) : Nat}:
  min.same(Pi.Idx(j), Fi.Cls.r(z), Fi.dx.le(z, j, m, t, w, g, K.le.trans(j, l, m, K.lt.weak(j, l, a), u)))

def real(e: Nt.Exp, +n: Nat, +l: Nat, +z: Fi.Cls, +m: Nat, +t: U32, +w: Pi.Reg, +g: Fi.Ok(Fi.Go(z, m, t, w)), +u: {Nat.is_le(l, m) == True{} : Bool}, h: Near(e, n, l, Fi.Cls.r(z))) -> Pi.Cheap(e, n):
  near.elim(x => Pi.Cheap(x, n), e, n, l, Fi.Cls.r(z), h,
    +j => a => b => (%idx.min(z, j, l, m, t, w, g, u, a) : {Nat.is_le(1n+_, n) == True{} : Bool}; b),
    +j => +i => a => q => b => (q, (%idx.min(z, j, l, m, t, w, g, u, a) : {Nat.is_le(5n+_, n) == True{} : Bool}; b : {Nat.is_le(5n+Pi.Idx(j), n) == True{} : Bool})),
    +v => p => p)
