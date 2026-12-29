# flat: how the environment grows with the instructions of a naive code
# =====================================================================
#
# Is says that the count knows the environment of a code (bytes_env.bend: Rel), whatever the
# symbols of Flat are. One lemma for each instruction gives the environment of the next code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Link/impl.bend as Lk
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/run_levels.bend as L
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_fits.bend as Fi
import ./bytes_flat.bend as Ft
import ./bytes_case.bend as Ca

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Lt(a: Nat, b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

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
def atom.near(+a: Cd.Atom, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, st: Is(env, kn, n, es, l, r)) -> En.Near(Ft.Wd(n, es, Fa.Atom.flat(env, a)), By.Atom.price(a, kn, r), l, r):
  En.know.cheap(By.Atom.know(a, kn), Fa.Env.sym(env, a), n, es, l, r, atom.know(a, env, kn, n, es, l, r, st))

# Growth
# ------

# with more levels
def adds(+env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +ks: List<&2, By.Know>, +ys: Syms(), st: Is(env, kn, n, es, l, r), g: En.Rel(ks, ys, n, es, l, r)) ->
  Is(L.pushes(Fa.Sym, ys, env), By.Env.with(kn, ks), n, es, l, r):
  (+xs, p) = st
  (e, rel) = p
  (List.append(&2, Fa.Sym, xs, ys),
    ((%Equal.sym(Fa.Env(), env, En.Env(xs), e) : {L.pushes(Fa.Sym, ys, _) == En.Env(List.append(&2, Fa.Sym, xs, ys)) : Fa.Env()};
      Equal.sym(Fa.Env(), En.Env(List.append(&2, Fa.Sym, xs, ys)), L.pushes(Fa.Sym, ys, En.Env(xs)), L.pushes.app(Fa.Sym, xs, ys, Lv.Levels.none(Fa.Sym))) : {L.pushes(Fa.Sym, ys, env) == En.Env(List.append(&2, Fa.Sym, xs, ys)) : Fa.Env()}),
      En.rel.add(kn, xs, ks, ys, n, es, l, r, rel, g)))

# with one word more, and more locals
def word(-env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +m: Nat, +r: Nat, g: {Nat.is_le(l, m) == True{} : Bool}, st: Is(env, kn, n, es, l, r)) -> Is(env, kn, 1n+n, Con{e, es}, m, r):
  (+xs, p) = st
  (q, rel) = p
  (xs, (q, En.rel.up(kn, xs, n, es, e, l, m, r, g, rel)))

def more(-env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +m: Nat, +r: Nat, g: {Nat.is_le(l, m) == True{} : Bool}, st: Is(env, kn, n, es, l, r)) -> Is(env, kn, n, es, m, r):
  (+xs, p) = st
  (q, rel) = p
  (xs, (q, En.rel.more(kn, xs, n, es, l, m, r, g, rel)))

# the last word
def last(+n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +x: Nat, +l: Nat, +r: Nat, h: En.Near(e, x, l, r)) -> En.Know.fits(By.Know.at{x}, Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{e, es}, l, r):
  (K.le.lt(n, 1n+n, K.le.refl(1n+n)), (%Equal.sym(Nt.Exp, En.At(1n+n, Con{e, es}, n), e, En.at.new(n, es, e)) : En.Near(_, x, l, r); h : En.Near(En.At(1n+n, Con{e, es}, n), x, l, r)))

def one(-k: By.Know, -s: Fa.Sym, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, h: En.Know.fits(k, s, n, es, l, r)) -> En.Rel([k], [s], n, es, l, r):
  (h, Unit{})

def next(+l: Nat) -> {Nat.is_le(l, 1n+l) == True{} : Bool}:
  K.le.succ(l, l, K.le.refl(l))

# Instructions
# ------------

# a new local for a new level
def loc(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.level(env, n), By.Env.with(kn, [By.Know.loc(r)]), 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  adds(env, kn, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r, [By.Know.loc(r)], [Fa.Sym.atom{Fl.Atom.loc{n}}], word(env, kn, n, es, Nt.Exp.loc{l}, l, 1n+l, r, next(l), st),
    one(By.Know.loc(r), Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r, last(n, es, Nt.Exp.loc{l}, 1n+r, 1n+l, r, En.near.loc(l, r))))

# a new list, whose parts are known
def con(+a: Cd.Atom, +b: Cd.Atom, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, +st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.push(env, Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}), By.Env.with(kn, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}]), 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  +e = {Nt.Exp.loc{l} : Nt.Exp}
  adds(env, kn, 1n+n, Con{e, es}, 1n+l, r, [By.Know.list{By.Atom.know(a, kn), By.Atom.know(b, kn)}], [Fa.Sym.list{n, Fa.Env.sym(env, a), Fa.Env.sym(env, b)}], word(env, kn, n, es, e, l, 1n+l, r, next(l), st),
    ((last(n, es, e, 1n+r, 1n+l, r, En.near.loc(l, r)),
      (En.know.up(By.Atom.know(a, kn), Fa.Env.sym(env, a), n, es, e, l, 1n+l, r, next(l), atom.know(a, env, kn, n, es, l, r, st)),
        En.know.up(By.Atom.know(b, kn), Fa.Env.sym(env, b), n, es, e, l, 1n+l, r, next(l), atom.know(b, env, kn, n, es, l, r, st)))), Unit{}))

# a level that is there already stays when a word comes
def keep(+k: By.Know, +s: Fa.Sym, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +l: Nat, +r: Nat, h: En.Know.fits(k, s, n, es, l, r)) -> En.Know.fits(k, s, 1n+n, Con{e, es}, l, r):
  En.know.up(k, s, n, es, e, l, l, r, K.le.refl(l), h)

# two words for two levels, and three
def two(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +e: Nt.Exp, +f: Nt.Exp, +x: Nat, +y: Nat, +l: Nat, +m: Nat, +r: Nat, +g: {Nat.is_le(l, m) == True{} : Bool}, h: En.Near(e, x, m, r), i: En.Near(f, y, m, r), st: Is(env, kn, n, es, l, r)) ->
  Is(L.pushes(Fa.Sym, [Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}], env), By.Env.with(kn, [By.Know.at{x}, By.Know.at{y}]), 2n+n, Con{f, Con{e, es}}, m, r):
  adds(env, kn, 2n+n, Con{f, Con{e, es}}, m, r, [By.Know.at{x}, By.Know.at{y}], [Fa.Sym.atom{Fl.Atom.loc{n}}, Fa.Sym.atom{Fl.Atom.loc{1n+n}}],
    word(env, kn, 1n+n, Con{e, es}, f, m, m, r, K.le.refl(m), word(env, kn, n, es, e, l, m, r, g, st)),
    (keep(By.Know.at{x}, Fa.Sym.atom{Fl.Atom.loc{n}}, 1n+n, Con{e, es}, f, m, r, last(n, es, e, x, m, r, h)), (last(1n+n, Con{e, es}, f, y, m, r, i), Unit{})))

# the head and the tail of a list
def open(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.push(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.loc{n}}), Fa.Sym.atom{Fl.Atom.loc{1n+n}}), By.Env.with(kn, [By.Know.loc(r), By.Know.loc(r)]), 2n+n, Con{Nt.Exp.loc{1n+l}, Con{Nt.Exp.loc{l}, es}}, 2n+l, r):
  two(env, kn, n, es, Nt.Exp.loc{l}, Nt.Exp.loc{1n+l}, 1n+r, 1n+r, l, 2n+l, r, K.le.succ(l, 1n+l, next(l)), En.near.up(Nt.Exp.loc{l}, 1n+r, 1n+l, 2n+l, r, next(1n+l), En.near.loc(l, r)), En.near.loc(1n+l, r), st)

# the components of a pair
def split(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.levels(2n, n, env), By.Env.with(kn, [By.Know.load(r), By.Know.load(r)]), 2n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, es}}, 1n+l, r):
  two(env, kn, n, es, Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Nt.Exp.load{Nt.Exp.loc{l}, 1n}, 5n+r, 5n+r, l, 1n+l, r, next(l), En.near.load(l, 0n, r, {==}), En.near.load(l, 1n, r, {==}), st)

# the same after the label of its quantity
def unpair(+env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.levels(3n, n, env), By.Env.with(kn, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)]), 3n+n, Con{Nt.Exp.load{Nt.Exp.loc{l}, 1n}, Con{Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Con{Nt.Exp.loc{1n+l}, es}}}, 2n+l, r):
  +e = {Nt.Exp.loc{1n+l} : Nt.Exp}
  +f = {Nt.Exp.load{Nt.Exp.loc{l}, 0n} : Nt.Exp}
  +g = {Nt.Exp.load{Nt.Exp.loc{l}, 1n} : Nt.Exp}
  +m = {2n+l : Nat}
  +hf = En.near.up(f, 5n+r, 1n+l, m, r, next(1n+l), En.near.load(l, 0n, r, {==}))
  +hg = En.near.up(g, 5n+r, 1n+l, m, r, next(1n+l), En.near.load(l, 1n, r, {==}))
  +s0 = {Fa.Sym.atom{Fl.Atom.loc{n}} : Fa.Sym}
  +s1 = {Fa.Sym.atom{Fl.Atom.loc{1n+n}} : Fa.Sym}
  adds(env, kn, 3n+n, Con{g, Con{f, Con{e, es}}}, m, r, [By.Know.loc(r), By.Know.load(r), By.Know.load(r)], [s0, s1, Fa.Sym.atom{Fl.Atom.loc{2n+n}}],
    word(env, kn, 2n+n, Con{f, Con{e, es}}, g, m, m, r, K.le.refl(m), word(env, kn, 1n+n, Con{e, es}, f, m, m, r, K.le.refl(m), word(env, kn, n, es, e, l, m, r, K.le.succ(l, 1n+l, next(l)), st))),
    (keep(By.Know.loc(r), s0, 2n+n, Con{f, Con{e, es}}, g, m, r, keep(By.Know.loc(r), s0, 1n+n, Con{e, es}, f, m, r, last(n, es, e, 1n+r, m, r, En.near.loc(1n+l, r)))),
      (keep(By.Know.load(r), s1, 2n+n, Con{f, Con{e, es}}, g, m, r, last(1n+n, Con{e, es}, f, 5n+r, m, r, hf)), (last(2n+n, Con{f, Con{e, es}}, g, 5n+r, m, r, hg), Unit{}))))

# The arm of a constructor
# ------------------------

# n levels from i on
def Levels(n: Nat, +i: Nat) -> Syms():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fa.Sym.atom{Fl.Atom.loc{i}}, Levels(p, 1n+i)}

def levels.is(n: Nat, +i: Nat, +env: Fa.Env()) -> {Fa.Env.levels(n, i, env) == L.pushes(Fa.Sym, Levels(n, i), env) : Fa.Env()}:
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

def words.loads(q: Nat, +l: Nat, +i: Nat, +r: Nat, few: {Nat.is_le(Nat.add(q, i), 16n) == True{} : Bool}) -> Words(Sl.Exp.loads(q, l, i), q, 5n+r, 1n+l, r):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = few
      (En.near.load(l, i, r, Ca.few.i(p, i, g)), words.loads(p, l, 1n+i, r, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {Nat.is_le(_, 16n) == True{} : Bool}; g : {Nat.is_le(Nat.add(p, 1n+i), 16n) == True{} : Bool})))

def less.four(+r: Nat) -> {Nat.is_le(1n+r, 5n+r) == True{} : Bool}:
  Li.lin([r], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}, {==}, {==})

def more.i(+p: Nat, +i: Nat) -> {Nat.is_le(i, Nat.add(p, i)) == True{} : Bool}:
  Li.lin([p, i], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==})

# a local that is set costs less than a load
def near.set(+i: Nat, +l: Nat, +r: Nat, h: Lt(i, l)) -> En.Near(Nt.Exp.loc{i}, 5n+r, l, r):
  (h, K.le.trans(1n+Nat.min(Lk.Uleb.room(U32.from_nat(i)), r), 1n+r, 5n+r, Fi.min.r(Lk.Uleb.room(U32.from_nat(i)), r), less.four(r)))

def words.locs(q: Nat, +i: Nat, +l: Nat, +r: Nat, u: {Nat.is_le(Nat.add(q, i), l) == True{} : Bool}) -> Words(Sl.Exp.locs(q, i, Nil{}), q, 5n+r, l, r):
  match q:
    case 0n:
      Unit{}
    case 1n+(+p):
      +g = u
      (near.set(i, l, r, K.le.lt(i, l, K.le.trans(1n+i, 1n+Nat.add(p, i), l, more.i(p, i), g))), words.locs(p, 1n+i, l, r, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {Nat.is_le(_, l) == True{} : Bool}; g : {Nat.is_le(Nat.add(p, 1n+i), l) == True{} : Bool})))

def arm.words(f: Sl.Fields, +q: Nat, +l: Nat, +r: Nat, few: {Nat.is_le(Nat.add(q, 0n), 16n) == True{} : Bool}) -> Words(Ca.Arm.words(f, q, l), q, 5n+r, Ca.Arm.l(f, q, l), r):
  match f:
    case Sl.Fields.load{}:
      words.loads(q, l, 0n, r, few)
    case Sl.Fields.let{}:
      words.locs(q, 1n+l, Nat.add(q, 1n+l), r, K.le.refl(Nat.add(q, 1n+l)))

def arm.l(f: Sl.Fields, +q: Nat, +l: Nat) -> {Nat.is_le(1n+l, Ca.Arm.l(f, q, l)) == True{} : Bool}:
  match f:
    case Sl.Fields.load{}:
      K.le.refl(1n+l)
    case Sl.Fields.let{}:
      more.i(q, 1n+l)

# the fields of a constructor, whose word is the local l
def arm(+f: Sl.Fields, +q: Nat, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: List<&2, Nt.Exp>, +l: Nat, +r: Nat, +few: {Nat.is_le(Nat.add(q, 0n), 16n) == True{} : Bool}, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.levels(q, 1n+n, env), By.Env.with(kn, By.Loads.know(q, r)), Nat.add(q, 1n+n), Ca.Arm.es(f, q, l, es), Ca.Arm.l(f, q, l), r):
  +e = {Nt.Exp.loc{l} : Nt.Exp}
  +m = Ca.Arm.l(f, q, l)
  +ws = Ca.Arm.words(f, q, l)
  %Equal.sym(Fa.Env(), Fa.Env.levels(q, 1n+n, env), L.pushes(Fa.Sym, Levels(q, 1n+n), env), levels.is(q, 1n+n, env)) : Is(_, By.Env.with(kn, By.Loads.know(q, r)), Nat.add(q, 1n+n), Ca.Arm.es(f, q, l, es), m, r)
  adds(env, kn, Nat.add(q, 1n+n), Ca.Envs(ws, Con{e, es}), m, r, By.Loads.know(q, r), Levels(q, 1n+n),
    words.is(ws, q, env, kn, 1n+n, Con{e, es}, 5n+r, m, r, arm.words(f, q, l, r, few), word(env, kn, n, es, e, l, m, r, K.le.trans(l, 1n+l, m, next(l), arm.l(f, q, l)), st)),
    words.rel(ws, q, 1n+n, Con{e, es}, m, r, arm.words(f, q, l, r, few)))

# Other environments
# ------------------

# with a constant
def imm(+env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +v: Fl.Val, h: {Nat.is_le(En.Imm(v), 8n) == True{} : Bool}, st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.push(env, Fa.Sym.atom{Fl.Atom.imm{v}}), By.Env.with(kn, [By.Know.imm{}]), n, es, l, r):
  adds(env, kn, n, es, l, r, [By.Know.imm{}], [Fa.Sym.atom{Fl.Atom.imm{v}}], st, (h, Unit{}))

# with the parts of a list that the block made
def parts(+env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, +a: By.Know, +b: By.Know, +x: Fa.Sym, +y: Fa.Sym, f: En.Know.fits(a, x, n, es, l, r), g: En.Know.fits(b, y, n, es, l, r), st: Is(env, kn, n, es, l, r)) ->
  Is(Fa.Env.push(Fa.Env.push(env, x), y), By.Env.with(kn, [a, b]), n, es, l, r):
  adds(env, kn, n, es, l, r, [a, b], [x, y], st, (f, (g, Unit{})))

# only the values as
def Cut(as: List<&2, Cd.Atom>, +env: Fa.Env()) -> Syms():
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Fa.Env.sym(env, a), Cut(rest, env)}

def cut.is(as: List<&2, Cd.Atom>, +env: Fa.Env(), +new: Fa.Env()) -> {Fa.Env.cut(as, env, new) == L.pushes(Fa.Sym, Cut(as, env), new) : Fa.Env()}:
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

def cut(+as: List<&2, Cd.Atom>, +env: Fa.Env(), +kn: List<&2, By.Know>, -n: Nat, -es: List<&2, Nt.Exp>, -l: Nat, -r: Nat, st: Is(env, kn, n, es, l, r)) -> Is(Fa.Env.cut(as, env, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kn), n, es, l, r):
  (Cut(as, env), (cut.is(as, env, Lv.Levels.none(Fa.Sym)), cut.rel(as, env, kn, n, es, l, r, st)))

# The start of a block
# --------------------

# one of the first locals, and a word of the cell that it points to
def near.first(+r: Nat) -> {Nat.is_le(1n+Nat.min(1n, r), 2n) == True{} : Bool}:
  Fi.min.l(1n, r)

# the constants that a block knows, whatever its words are
def Const(k: By.Know, v: Fl.Val) -> Data:
  match k:
    case By.Know.lab{}:
      {En.Val.is_lab(v) == True{} : Bool}
    case By.Know.nil{}:
      {v == Fl.Val.nil{} : Fl.Val}
    case By.Know.imm{}:
      {Nat.is_le(En.Imm(v), 8n) == True{} : Bool}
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
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, near.first(r))), Unit{})))

def frame.const(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{0n}], 2n, r, h), (({==}, ({==}, near.first(r))), Unit{}))))

def frame.value(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{1n}, 2n}, Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, near.first(r)))), (({==}, ({==}, near.first(r))), Unit{}))))

# a function, whose argument is live or dead: its argument, after a constant or a value that it captured
def fun.none.live(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, near.first(r))), Unit{})))

def fun.const.live(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{1n}], By.Fun.words(False{}), r, h), (({==}, ({==}, near.first(r))), Unit{}))))

def fun.value.live(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], By.Fun.words(False{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, near.first(r)))), (({==}, ({==}, near.first(r))), Unit{}))))

def fun.none.dead(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, near.first(r))), Unit{})))

def fun.const.dead(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Fa.Env.of([Fl.Atom.imm{v}, Fl.Atom.loc{0n}]), [k, By.Know.at{2n}], 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (const.fits(k, v, 1n, [Nt.Exp.loc{1n}], By.Fun.words(True{}), r, h), (({==}, ({==}, near.first(r))), Unit{}))))

def fun.value.dead(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{1n}, Fl.Atom.loc{0n}]), [By.Know.at{6n}, By.Know.at{2n}], 2n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}, Nt.Exp.loc{1n}], By.Fun.words(True{}), r):
  ([Fa.Sym.atom{Fl.Atom.loc{1n}}, Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, near.first(r)))), (({==}, ({==}, near.first(r))), Unit{}))))

# a thunk: nothing, a constant, or a value that it captured
def exp.none(+r: Nat) -> Is(Fa.Env.of(Nil{}), Nil{}, 0n, Nil{}, 2n, r):
  (Nil{}, ({==}, Unit{}))

def exp.const(+r: Nat, +k: By.Know, +v: Fl.Val, h: Const(k, v)) -> Is(Fa.Env.of([Fl.Atom.imm{v}]), [k], 0n, Nil{}, 2n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{v}}], ({==}, (const.fits(k, v, 0n, Nil{}, 2n, r, h), Unit{})))

def exp.value(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{6n}], 1n, [Nt.Exp.load{Nt.Exp.loc{0n}, 1n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, ({==}, near.first(r)))), Unit{})))

# the main block of a def, with its list of arguments and without
def main.fun(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.loc{0n}]), [By.Know.at{2n}], 1n, [Nt.Exp.loc{0n}], 2n, r):
  ([Fa.Sym.atom{Fl.Atom.loc{0n}}], ({==}, (({==}, ({==}, near.first(r))), Unit{})))

def main.run(+r: Nat) -> Is(Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}]), [By.Know.nil{}], 0n, Nil{}, 1n, r):
  ([Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}], ({==}, ({==}, Unit{})))
