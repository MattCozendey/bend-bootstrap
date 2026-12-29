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
  match n:
    case 0n:
      match i:
        case 0n:
          Empty.absurd({1n+Nat.sub(0n, 1n) == Nat.sub(0n, 0n) : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+ip:
          Empty.absurd({1n+Nat.sub(0n, 2n+ip) == Nat.sub(0n, 1n+ip) : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+np:
      match i:
        case 0n:
          %Equal.sym(Nat, Nat.sub(np, 0n), np, L.sub.zero(np)) :
            {1n+_ == Nat.sub(1n+np, 0n) : Nat}
          {==}
        case 1n+ip:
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

def lt.up(+j: Nat, +l: Nat, +m: Nat, g: {Nat.is_le(l, m) == True{} : Bool}, h: Lt(j, l)) -> Lt(j, m):
  K.lt.le.lt(j, l, m, h, g)

# with more locals
def near.up(e: Nt.Exp, -n: Nat, +l: Nat, +m: Nat, -r: Nat, g: {Nat.is_le(l, m) == True{} : Bool}, h: Near(e, n, l, r)) -> Near(e, n, m, r):
  match e:
    case Nt.Exp.loc{+j}:
      (a, b) = h
      (lt.up(j, l, m, g, a), b)
    case Nt.Exp.imm{_}:
      h
    case Nt.Exp.load{Nt.Exp.loc{+j}, _}:
      (a, b) = h
      (lt.up(j, l, m, g, a), b)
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

def know.up(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Know.fits(k, s, n, es, l, r)) -> Know.fits(k, s, 1n+n, Con{e, es}, m, r):
  match k s:
    case By.Know.at{+x} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      at.up(i, x, n, es, e, l, m, r, g, h)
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
      (h2, h3) = q
      (at.up(i, 1n+r, n, es, e, l, m, r, g, h1), (know.up(a, y, n, es, e, l, m, r, g, h2), know.up(b, z, n, es, e, l, m, r, g, h3)))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match h:

def rel.up(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Rel(kn, xs, n, es, l, r)) -> Rel(kn, xs, 1n+n, Con{e, es}, m, r):
  match kn xs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+k, +kr} Con{+s, +xr}:
      (a, b) = h
      (know.up(k, s, n, es, e, l, m, r, g, a), rel.up(kr, xr, n, es, e, l, m, r, g, b))
    case Nil{} Con{_, _}:
      match h:
    case Con{_, _} Nil{}:
      match h:

def know.more(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Know.fits(k, s, n, es, l, r)) -> Know.fits(k, s, n, es, m, r):
  match k s:
    case By.Know.at{+x} Fa.Sym.atom{Fl.Atom.loc{+i}}:
      (a, b) = h
      (a, near.up(At(n, es, i), x, l, m, r, g, b))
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
      (h4, h5) = h1
      (h2, h3) = q
      ((h4, near.up(At(n, es, i), 1n+r, l, m, r, g, h5)), (know.more(a, y, n, es, l, m, r, g, h2), know.more(b, z, n, es, l, m, r, g, h3)))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match h:

def rel.more(kn: List<&2, By.Know>, xs: List<&2, Fa.Sym>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: Rel(kn, xs, n, es, l, r)) -> Rel(kn, xs, n, es, m, r):
  match kn xs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+k, +kr} Con{+s, +xr}:
      (a, b) = h
      (know.more(k, s, n, es, l, m, r, g, a), rel.more(kr, xr, n, es, l, m, r, g, b))
    case Nil{} Con{_, _}:
      match h:
    case Con{_, _} Nil{}:
      match h:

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

def lab.imm(v: Fl.Val, h: {Val.is_lab(v) == True{} : Bool}) -> {Nat.is_le(Imm(v), 8n) == True{} : Bool}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      K.ff({Nat.is_le(Imm(Fl.Val.rfl{}), 8n) == True{} : Bool}, h)
    case Fl.Val.opq{}:
      K.ff({Nat.is_le(Imm(Fl.Val.opq{}), 8n) == True{} : Bool}, h)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff({Nat.is_le(Imm(Fl.Val.tup{q, a, b}), 8n) == True{} : Bool}, h)
    case Fl.Val.ctor{+a, +b}:
      K.ff({Nat.is_le(Imm(Fl.Val.ctor{a, b}), 8n) == True{} : Bool}, h)
    case Fl.Val.nat{+v}:
      K.ff({Nat.is_le(Imm(Fl.Val.nat{v}), 8n) == True{} : Bool}, h)
    case Fl.Val.u32{+v}:
      K.ff({Nat.is_le(Imm(Fl.Val.u32{v}), 8n) == True{} : Bool}, h)
    case Fl.Val.word{+m, +w}:
      K.ff({Nat.is_le(Imm(Fl.Val.word{m, w}), 8n) == True{} : Bool}, h)
    case Fl.Val.odd{+v}:
      K.ff({Nat.is_le(Imm(Fl.Val.odd{v}), 8n) == True{} : Bool}, h)
    case Fl.Val.fun{+a, +b}:
      K.ff({Nat.is_le(Imm(Fl.Val.fun{a, b}), 8n) == True{} : Bool}, h)
    case Fl.Val.exp{+a, +b}:
      K.ff({Nat.is_le(Imm(Fl.Val.exp{a, b}), 8n) == True{} : Bool}, h)
    case Fl.Val.nil{}:
      K.ff({Nat.is_le(Imm(Fl.Val.nil{}), 8n) == True{} : Bool}, h)
    case Fl.Val.con{+a, +b}:
      K.ff({Nat.is_le(Imm(Fl.Val.con{a, b}), 8n) == True{} : Bool}, h)

# so the word that Select pushes for it is as cheap as its price
def know.cheap(k: By.Know, s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Know.fits(k, s, n, es, l, r)) -> Near(Sl.Atom.exp(Sl.Env{n, es}, Fa.Sym.at(s)), By.Price(k, r), l, r):
  match k s:
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.loc{_}}:
      (_, b) = h
      b
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.at{_} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.list{_, _} Fa.Sym.atom{Fl.Atom.imm{_}}:
      match h:
    case By.Know.list{_, _} Fa.Sym.list{_, _, _}:
      (h1, _) = h
      (_, b) = h1
      b
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      lab.imm(v, h)
    case By.Know.lab{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      %Equal.sym(Fl.Val, v, Fl.Val.nil{}, h) : {Nat.is_le(Imm(_), 8n) == True{} : Bool}
      {==}
    case By.Know.nil{} Fa.Sym.list{_, _, _}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.loc{_}}:
      match h:
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{+v}}:
      h
    case By.Know.imm{} Fa.Sym.list{_, _, _}:
      match h:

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

def real(e: Nt.Exp, +n: Nat, +l: Nat, +z: Fi.Cls, +m: Nat, +t: U32, +w: Pi.Reg, g: Fi.Ok(Fi.Go(z, m, t, w)), u: {Nat.is_le(l, m) == True{} : Bool}, h: Near(e, n, l, Fi.Cls.r(z))) -> Pi.Cheap(e, n):
  match e:
    case Nt.Exp.loc{+j}:
      (a, b) = h
      %idx.min(z, j, l, m, t, w, g, u, a) : {Nat.is_le(1n+_, n) == True{} : Bool}
      b
    case Nt.Exp.imm{_}:
      h
    case Nt.Exp.load{Nt.Exp.loc{+j}, _}:
      (a, c) = h
      (i, b) = c
      (i, (%idx.min(z, j, l, m, t, w, g, u, a) : {Nat.is_le(5n+_, n) == True{} : Bool}; b : {Nat.is_le(5n+Pi.Idx(j), n) == True{} : Bool}))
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
