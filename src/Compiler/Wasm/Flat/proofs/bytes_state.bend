# flat: how the environment grows with the instructions of a naive code
# =====================================================================
#
# Is says that the count knows the environment of a code (bytes_env.bend: Rel), whatever the
# symbols of Flat are. One lemma for each instruction gives the environment of the next code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Levels/impl.bend as Lv
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../Link/impl.bend as Lk
import ../../../Select/impl.bend as Sl
import ../../../../Shared/proofs/lin.bend as Li
import ../../../Flat/impl.bend as Fa
import ../../../Levels/proofs/pushes.bend as L
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_flat.bend as Ft
import ./bytes_case.bend as Ca
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

def Lt(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_lt(a, b))

def Syms() -> Data:
  List<&2, Fa.Sym>

def Is(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat) -> Data:
  Sigma<&2, &2, Syms(), xs => K.P2({env == En.Env(xs) : Fa.Env()}, En.Rel(kn, xs, n, es, l, r))>

# Atoms
# -----

def atom.know(+a: Cd.Atom, +env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, st: Is(env, kn, n, es, l, r)) -> En.Know.fits(By.Atom.know(a, kn), Fa.Env.sym(env, a), n, es, l, r):
  (+xs, p) = st
  (e, rel) = p
  %Equal.sym(Fa.Env(), env, En.Env(xs), e) : En.Know.fits(By.Atom.know(a, kn), Fa.Env.sym(_, a), n, es, l, r)
  En.atom.fits(a, kn, xs, n, es, l, r, rel)

# the word of an atom has its price
def atom.near(+a: Cd.Atom, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, st: Is(env, kn, n, es, l, r)) -> En.Near(Ft.wd.flat(n, es, env, a), By.Atom.price(a, kn, r), l, r):
  En.know.cheap(By.Atom.know(a, kn), Fa.Env.sym(env, a), n, es, l, r, atom.know(a, env, kn, n, es, l, r, st))

# Growth
# ------

# with more levels
def adds(+env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +ks: List<&2, By.Know>, +ys: Syms(), st: Is(env, kn, n, es, l, r), g: En.Rel(ks, ys, n, es, l, r)) ->
  Is(Lv.Levels.pushes(Fa.Sym, ys, env), By.Env.with(kn, ks), n, es, l, r):
  (+xs, p) = st
  (e, rel) = p
  -t1 = En.Env(List.append(&2, Fa.Sym, xs, ys))
  (List.append(&2, Fa.Sym, xs, ys),
    ((%Equal.sym(Fa.Env(), env, En.Env(xs), e) : {Lv.Levels.pushes(Fa.Sym, ys, _) == t1 : Fa.Env()};
      Equal.sym(Fa.Env(), t1, Lv.Levels.pushes(Fa.Sym, ys, En.Env(xs)), L.pushes.app(Fa.Sym, xs, ys, Lv.Levels.none(Fa.Sym))) : {Lv.Levels.pushes(Fa.Sym, ys, env) == t1 : Fa.Env()}),
      En.rel.add(kn, xs, ks, ys, n, es, l, r, rel, g)))

# with one word more, and more locals
def word(-env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, g: K.Yes(Nat.is_le(l, m)), st: Is(env, kn, n, es, l, r)) -> Is(env, kn, 1n+n, Con{e, es}, m, r):
  (+xs, p) = st
  (q, rel) = p
  (xs, (q, En.rel.up(kn, xs, n, es, e, l, m, r, g, rel)))

def more(-env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, g: K.Yes(Nat.is_le(l, m)), st: Is(env, kn, n, es, l, r)) -> Is(env, kn, n, es, m, r):
  (+xs, p) = st
  (q, rel) = p
  (xs, (q, En.rel.more(kn, xs, n, es, l, m, r, g, rel)))

# the last word
def last(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +x: Nat, +l: Nat, +r: Nat, h: En.Near(e, x, l, r)) -> En.Know.fits(By.Know.at{x}, Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{e, es}, l, r):
  (K.lt.refl(n), (%Equal.sym(Nt.Exp, En.At(1n+n, Con{e, es}, n), e, En.at.new(n, es, e)) : En.Near(_, x, l, r); h : En.Near(En.At(1n+n, Con{e, es}, n), x, l, r)))

# Instructions
# ------------

# a new local for a new level
def loc(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(r)]), 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  adds(env, kn, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r, [By.Know.loc(r)], [Fa.Sym.atom{Fl.Atom.loc{n}}], word(env, kn, n, es, Nt.Exp.loc{l}, l, 1n+l, r, A.le.next(l), st),
    (last(n, es, Nt.Exp.loc{l}, 1n+r, 1n+l, r, En.near.loc(l, r)), Unit{}))

# a level that is there already stays when a word comes
def keep(+k: By.Know, +s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +r: Nat, h: En.Know.fits(k, s, n, es, l, r)) -> En.Know.fits(k, s, 1n+n, Con{e, es}, l, r):
  En.know.up(k, s, n, es, e, l, l, r, K.le.refl(l), h)

# two words for two levels, and three
def two(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +f: Nt.Exp, +x: Nat, +y: Nat, +l: Nat, +m: Nat, +r: Nat, +g: K.Yes(Nat.is_le(l, m)), h: En.Near(e, x, m, r), i: En.Near(f, y, m, r), st: Is(env, kn, n, es, l, r)) ->
  Is(Lv.Levels.pushes(Fa.Sym, [Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}], env), By.Env.with(kn, [By.Know.at{x}, By.Know.at{y}]), 2n+n, Con{f, Con{e, es}}, m, r):
  adds(env, kn, 2n+n, Con{f, Con{e, es}}, m, r, [By.Know.at{x}, By.Know.at{y}], [Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}],
    word(env, kn, 1n+n, Con{e, es}, f, m, m, r, K.le.refl(m), word(env, kn, n, es, e, l, m, r, g, st)),
    (keep(By.Know.at{x}, Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{e, es}, f, m, r, last(n, es, e, x, m, r, h)), (last(1n+n, Con{e, es}, f, y, m, r, i), Unit{})))

# The arm of a constructor
# ------------------------

# n levels from i on
def Levels(n: Nat, +i: Nat) -> Syms():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fa.Sym.atom{Fl.Atom.loc{i}}, Levels(p, 1n+i)}

def levels.is(n: Nat, +i: Nat, +env: Fa.Env()) -> {Fa.Env.levels(n, i, env) == Lv.Levels.pushes(Fa.Sym, Levels(n, i), env) : Fa.Env()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      levels.is(p, 1n+i, Fa.Env.level(env, i))

# ws are q words, and x bytes push each of them
def Words(ws: List<&2, Nt.Exp>, q: Nat, +x: Nat, +l: Nat, +r: Nat) -> Data:
  match ws q:
    case Nil{} 0n:
      Unit
    case Con{e, rest} 1n+p:
      K.P2(En.Near(e, x, l, r), Words(rest, p, x, l, r))
    case _ _:
      Empty

def words.keep(ws: List<&2, Nt.Exp>, q: Nat, +k: By.Know, +s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, -x: Nat, +l: Nat, +r: Nat, w: Words(ws, q, x, l, r), h: En.Know.fits(k, s, n, es, l, r)) -> En.Know.fits(k, s, Nat.add(q, n), Ca.Envs(ws, es), l, r):
  match ws q:
    case Nil{} 0n:
      h
    case Con{+e, +rest} 1n+(+p):
      (_, v) = w
      %K.add.succ(p, n) : En.Know.fits(k, s, _, Ca.Envs(rest, Con{e, es}), l, r)
      words.keep(rest, p, k, s, 1n+n, Con{e, es}, x, l, r, v, keep(k, s, n, es, e, l, r, h))
    case Nil{} 1n+_:
      match w:
    case Con{_, _} 0n:
      match w:

def words.is(ws: List<&2, Nt.Exp>, q: Nat, -env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, -x: Nat, +l: Nat, +r: Nat, w: Words(ws, q, x, l, r), h: Is(env, kn, n, es, l, r)) -> Is(env, kn, Nat.add(q, n), Ca.Envs(ws, es), l, r):
  match ws q:
    case Nil{} 0n:
      h
    case Con{+e, +rest} 1n+(+p):
      (_, v) = w
      %K.add.succ(p, n) : Is(env, kn, _, Ca.Envs(rest, Con{e, es}), l, r)
      words.is(rest, p, env, kn, 1n+n, Con{e, es}, x, l, r, v, word(env, kn, n, es, e, l, l, r, K.le.refl(l), h))
    case Nil{} 1n+_:
      match w:
    case Con{_, _} 0n:
      match w:

# the new levels are these words
def words.rel(ws: List<&2, Nt.Exp>, q: Nat, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, w: Words(ws, q, 5n+r, l, r)) -> En.Rel(By.Loads.know(q, r), Levels(q, n), Nat.add(q, n), Ca.Envs(ws, es), l, r):
  match ws q:
    case Nil{} 0n:
      Unit{}
    case Con{+e, +rest} 1n+(+p):
      (h, +v) = w
      %K.add.succ(p, n) : En.Rel(By.Loads.know(1n+p, r), Levels(1n+p, n), _, Ca.Envs(rest, Con{e, es}), l, r)
      (words.keep(rest, p, By.Know.load(r), Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{e, es}, 5n+r, l, r, v, last(n, es, e, 5n+r, l, r, h)), words.rel(rest, p, 1n+n, Con{e, es}, l, r, v))
    case Nil{} 1n+_:
      match w:
    case Con{_, _} 0n:
      match w:

def words.loads(q: Nat, +l: Nat, +i: Nat, +r: Nat, few: K.Yes(Nat.is_le(Nat.add(q, i), 16n))) -> Words(Sl.Exp.loads(q, l, i), q, 5n+r, 1n+l, r):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = few
      (En.near.load(l, i, r, Ca.few.i(p, i, g)), words.loads(p, l, 1n+i, r, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : K.Yes(Nat.is_le(_, 16n)); g : K.Yes(Nat.is_le(Nat.add(p, 1n+i), 16n)))))

def words.locs(q: Nat, +i: Nat, +l: Nat, +r: Nat, u: K.Yes.of6(q, i, l)) -> Words(Sl.Exp.locs(q, i, Nil{}), q, 5n+r, l, r):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = u
      ((K.le.lt(i, l, K.le.trans(1n+i, 1n+Nat.add(p, i), l, Li.le.up(p, i), g)), K.le.trans(1n+Nat.min(Lk.Uleb.room(U32.from_nat(i)), r), 1n+r, 5n+r, A.min.r(Lk.Uleb.room(U32.from_nat(i)), r), Li.le([r], Nil{}, Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{5n}, Li.V{0n}}, {==}))), words.locs(p, 1n+i, l, r, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : K.Yes(Nat.is_le(_, l)); g : K.Yes(Nat.is_le(Nat.add(p, 1n+i), l)))))

def arm.words(f: Sl.Fields, +q: Nat, +l: Nat, +r: Nat, few: K.Yes(Nat.is_le(Nat.add(q, 0n), 16n))) -> Words(Ca.Arm.words(f, q, l), q, 5n+r, Ca.Arm.l(f, q, l), r):
  match f:
    case Sl.Fields.load{}:
      words.loads(q, l, 0n, r, few)
    case Sl.Fields.let{}:
      words.locs(q, 1n+l, Nat.add(q, 1n+l), r, K.le.refl(Nat.add(q, 1n+l)))

def arm.l(f: Sl.Fields, +q: Nat, +l: Nat) -> K.Yes(Nat.is_le(1n+l, Ca.Arm.l(f, q, l))):
  match f:
    case Sl.Fields.load{}:
      K.le.refl(1n+l)
    case Sl.Fields.let{}:
      Li.le.up(q, 1n+l)

# Other environments
# ------------------

# with a constant
def imm(+env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +v: Fl.Val, h: K.Yes(Nat.is_le(En.Imm(v), 8n)), st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, l, r):
  adds(env, kn, n, es, l, r, [By.Know.imm{}], [Fa.Sym.atom{Fl.Atom.imm{v}}], st, (h, Unit{}))

# only the values as
def Cut(as: List<&2, Cd.Atom>, +env: Fa.Env()) -> Syms():
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{Fa.Env.sym(env, a), Cut(rest, env)}

def cut.is(as: List<&2, Cd.Atom>, +env: Fa.Env(), +new: Fa.Env()) -> {Fa.Env.cut(as, env, new) == Lv.Levels.pushes(Fa.Sym, Cut(as, env), new) : Fa.Env()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      cut.is(rest, env, Fa.Env.push(new, Fa.Env.sym(env, a)))

def cut.rel(as: List<&2, Cd.Atom>, +env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +st: Is(env, kn, n, es, l, r)) -> En.Rel(By.Atoms.know(as, kn), Cut(as, env), n, es, l, r):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, rest}:
      (atom.know(a, env, kn, n, es, l, r, st), cut.rel(rest, env, kn, n, es, l, r, st))

# The start of a block
# --------------------

# the constants that a block knows, whatever its words are
def Const(k: By.Know, v: Fl.Val) -> Data:
  match k:
    case By.Know.lab{}:
      K.Yes(En.Val.is_lab(v))
    case By.Know.nil{}:
      {v == Fl.Val.nil{} : Fl.Val}
    case By.Know.imm{}:
      K.Yes(Nat.is_le(En.Imm(v), 8n))
    case _:
      Empty

def const.fits(k: By.Know, -v: Fl.Val, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: Const(k, v)) -> En.Know.fits(k, Fa.Sym.atom{Fl.Atom.imm{v}}, n, es, l, r):
  match k:
    case By.Know.lab{}:
      h
    case By.Know.nil{}:
      h
    case By.Know.imm{}:
      h
    case By.Know.at{_}:
      match h:
    case By.Know.list{_, _}:
      match h:

# a frame: its value, after a constant or a value that it holds
def frame.none(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, A.min.l(1n, r))), Unit{})))

def frame.const(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Te.of.imm(v), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{0n}], 2n, r, h), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

def frame.value(+r: Nat) -> Is(Te.of.loc(), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, A.min.l(1n, r)))), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

# a function, whose argument is live or dead: its argument, after a constant or a value that it captured
def fun.none.live(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, A.min.l(1n, r))), Unit{})))

def fun.const.live(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Te.of.imm(v), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r, h), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

def fun.value.live(+r: Nat) -> Is(Te.of.loc(), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, A.min.l(1n, r)))), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

def fun.none.dead(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, A.min.l(1n, r))), Unit{})))

def fun.const.dead(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Te.of.imm(v), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r, h), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

def fun.value.dead(+r: Nat) -> Is(Te.of.loc(), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Te.load.loc2(), Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, A.min.l(1n, r)))), (({==}, ({==}, A.min.l(1n, r))), Unit{}))))

# a thunk: nothing, a constant, or a value that it captured
def exp.none(+r: Nat) -> Is(Fa.Env.of(Nil{}), Nil{}, 0n, Nil{}, 2n, r):
  (Nil{}, ({==}, Unit{}))

def exp.const(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Fa.Env.of([Fl.Atom.imm{v}]), [k], 0n, Nil{}, 2n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}], ({==}, (const.fits(k, v, 0n, Nil{}, 2n, r, h), Unit{})))

def exp.value(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{6n}], 1n, [Te.load.loc2()], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, A.min.l(1n, r)))), Unit{})))

# the main block of a def, with its list of arguments and without

def main.run(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), [By.Know.nil{}], 0n, Nil{}, 1n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}], ({==}, ({==}, Unit{})))
