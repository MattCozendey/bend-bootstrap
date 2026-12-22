# flat: what is known of the parts of a code
# ==========================================
#
# When a code fits the levels of a block (run_kind.bend: Kd), each part of it fits the levels
# that it has there, which are those of Code.sites (specs.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Drive/proofs/tab_kit.bend as B
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re

# Constants
# ---------

# a constant that is the value of a term, and no pair
def Const(-v: Fl.Val) -> Data:
  K.P2(K.True(Re.Imm.is_plain(v)), K.True(Fl.Val.is_term(v)))

# the only constant list is nil
def Good(l: Ps.Lv) -> Data:
  match l:
    case Ps.Lv.term{Fl.Atom.imm{v}}:
      Const(v)
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      Unit
    case Ps.Lv.list{Fl.Atom.imm{v}, n}:
      K.P2({v == Fl.Val.nil{} : Fl.Val}, {n == 0n : Nat})
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Unit
    case Ps.Lv.con{_, a, b}:
      K.P2(Good(a), Good(b))

def Sized(ls: List<&2, Ps.Lv>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      K.P2(Good(l), Sized(rest))

# the code c fits the levels ls, and ends with a list (g) or the value of a term
def Fit(-c: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -g: Bool) -> Data:
  K.P2(Sized(ls), K.Kd(c, kd, Re.Lvs.shs(ls), g))

def at.good(ls: List<&2, Ps.Lv>, i: Nat, h: Sized(ls)) -> Good(Ps.Lvs.at(ls, i)):
  match ls i:
    case Nil{} _:
      ({==}, {==})
    case Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, rest} 1n+p:
      (_, r) = h
      at.good(rest, p, r)

def lv.good(a: Cd.Atom, +ls: List<&2, Ps.Lv>, h: Sized(ls)) -> Good(Ps.Atom.lv(ls, a)):
  match a:
    case Cd.Atom.loc{i}:
      at.good(ls, i, h)
    case Cd.Atom.lab{_}:
      ({==}, {==})
    case Cd.Atom.rfl{}:
      ({==}, {==})
    case Cd.Atom.opq{}:
      ({==}, {==})
    case Cd.Atom.nil{}:
      ({==}, {==})
    case Cd.Atom.glo{_}:
      ({==}, {==})
    case Cd.Atom.bad{}:
      ({==}, {==})

def lvs.good(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +h: Sized(ls)) -> Sized(Ps.Atoms.lvs(ls, as)):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, rest}:
      (lv.good(a, ls, h), lvs.good(rest, ls, h))

def app.good(ls: List<&2, Ps.Lv>, -ms: List<&2, Ps.Lv>, h: Sized(ls), g: Sized(ms)) -> Sized(Ps.Lvs.append(ls, ms)):
  match ls:
    case Nil{}:
      g
    case Con{_, rest}:
      (a, r) = h
      (a, app.good(rest, ms, r, g))

def terms.good(n: Nat, +i: Nat) -> Sized(Ps.Lvs.terms(n, i)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (Unit{}, terms.good(p, 1n+i))

def first.good(l: Bool) -> Sized([Ps.Lv.first(l)]):
  match l:
    case True{}:
      (Unit{}, Unit{})
    case False{}:
      (Unit{}, Unit{})

# Shapes
# ------

def some.of(-a: K.Sh, -b: K.Sh, e: {Some{a} == Some{b} : Maybe<&2, K.Sh>}) -> {a == b : K.Sh}:
  B.some.inj(K.Sh, a, b, e)

# the level that the atom a is has the shape of a
def at.sh(ls: List<&2, Ps.Lv>, i: Nat, +s: K.Sh, e: {K.Shs.at(Re.Lvs.shs(ls), i) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Lv.sh(Ps.Lvs.at(ls, i)) == s : K.Sh}:
  match ls i:
    case Nil{} +j:
      B.none.some(K.Sh, {Re.Lv.sh(Ps.Lvs.at(Nil{}, j)) == s : K.Sh}, s, e)
    case Con{+l, _} 0n:
      some.of(Re.Lv.sh(l), s, e)
    case Con{_, rest} 1n+p:
      at.sh(rest, p, s, e)

def when.sh(ok: Bool, +s: K.Sh, e: {K.Sh.when(ok) == Some{s} : Maybe<&2, K.Sh>}) -> {K.Sh.term{} == s : K.Sh}:
  match ok:
    case True{}:
      some.of(K.Sh.term{}, s, e)
    case False{}:
      B.none.some(K.Sh, {K.Sh.term{} == s : K.Sh}, s, e)

def lv.sh(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +s: K.Sh, e: {K.Atom.sh(a, kd, Re.Lvs.shs(ls)) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Lv.sh(Ps.Atom.lv(ls, a)) == s : K.Sh}:
  match a:
    case Cd.Atom.loc{i}:
      at.sh(ls, i, s, e)
    case Cd.Atom.lab{+k}:
      some.of(K.Sh.lab{k}, s, e)
    case Cd.Atom.rfl{}:
      some.of(K.Sh.term{}, s, e)
    case Cd.Atom.opq{}:
      some.of(K.Sh.term{}, s, e)
    case Cd.Atom.nil{}:
      some.of(K.Sh.nil{}, s, e)
    case Cd.Atom.glo{+k}:
      when.sh(K.Def.is_fun(Cd.Def.find(kd, k)), s, e)
    case Cd.Atom.bad{}:
      some.of(K.Sh.bad{}, s, e)

def app.shs(ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>) -> {Re.Lvs.shs(Ps.Lvs.append(ls, ms)) == K.Shs.append(Re.Lvs.shs(ls), Re.Lvs.shs(ms)) : List<&2, K.Sh>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{Re.Lv.sh(l), r}, Re.Lvs.shs(Ps.Lvs.append(rest, ms)), K.Shs.append(Re.Lvs.shs(rest), Re.Lvs.shs(ms)), app.shs(rest, ms))

def terms.shs(n: Nat, +i: Nat) -> {Re.Lvs.shs(Ps.Lvs.terms(n, i)) == K.Shs.terms(n) : List<&2, K.Sh>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{K.Sh.term{}, r}, Re.Lvs.shs(Ps.Lvs.terms(p, 1n+i)), K.Shs.terms(p), terms.shs(p, 1n+i))

def first.sh(l: Bool) -> {Re.Lvs.shs([Ps.Lv.first(l)]) == [K.Sh.first(l)] : List<&2, K.Sh>}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# More levels
# -----------

def more.fit(-c: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>, -ss: List<&2, K.Sh>, -g: Bool, hs: Sized(ls), hm: Sized(ms), e: {Re.Lvs.shs(ms) == ss : List<&2, K.Sh>},
  k: K.Kd(c, kd, K.Shs.append(Re.Lvs.shs(ls), ss), g)) -> Fit(c, kd, Ps.Lvs.append(ls, ms), g):
  (app.good(ls, ms, hs, hm),
    (%Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(Ps.Lvs.append(ls, ms)), K.Shs.append(Re.Lvs.shs(ls), Re.Lvs.shs(ms)), app.shs(ls, ms)) : K.Kd(c, kd, _, g);
      %Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(ms), ss, e) : K.Kd(c, kd, K.Shs.append(Re.Lvs.shs(ls), _), g);
      k))

# n more values of terms
def terms.fit(-c: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +i: Nat, -g: Bool, hs: Sized(ls), k: K.Kd(c, kd, K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(n)), g)) -> Fit(c, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(n, i)), g):
  more.fit(c, kd, ls, Ps.Lvs.terms(n, i), K.Shs.terms(n), g, hs, terms.good(n, i), terms.shs(n, i), k)

# LEMMA: after Code.tup
def tup.fit(-q: Bk.Quan, -a: Cd.Atom, -b: Cd.Atom, -d: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +i: Nat, -g: Bool, h: Fit(Cd.Code.tup{q, a, b, d}, kd, ls, g)) -> Fit(d, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, i)), g):
  (hs, (_, (_, k))) = h
  terms.fit(d, kd, ls, 1n, i, g, hs, k)

# LEMMA: after Code.pap
def pap.fit(-j: List<&2, Word(8n)>, -q: Bool, -a: Cd.Atom, -d: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +i: Nat, -g: Bool, h: Fit(Cd.Code.pap{j, q, a, d}, kd, ls, g)) -> Fit(d, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, i)), g):
  (hs, (_, (_, (_, k)))) = h
  terms.fit(d, kd, ls, 1n, i, g, hs, k)

def con.of(ma: Maybe<&2, K.Sh>, mb: Maybe<&2, K.Sh>, +a: Cd.Atom, +b: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +i: Nat, -g: Bool, +hs: Sized(ls),
  ea: {K.Atom.sh(a, kd, Re.Lvs.shs(ls)) == ma : Maybe<&2, K.Sh>}, eb: {K.Atom.sh(b, kd, Re.Lvs.shs(ls)) == mb : Maybe<&2, K.Sh>},
  k: K.Made(ma, mb, s => K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), [s]), g))) -> Fit(d, kd, Ps.Lvs.append(ls, [Ps.Lv.con{i, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), g):
  match ma mb:
    case Some{+x} Some{+y}:
      (_, (_, k2)) = k
      +l = {Ps.Lv.con{i, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)} : Ps.Lv}
      more.fit(d, kd, ls, [l], [K.Sh.con{x, y}], g, hs, ((lv.good(a, ls, hs), lv.good(b, ls, hs)), Unit{}),
        (%Equal.sym(K.Sh, Re.Lv.sh(Ps.Atom.lv(ls, a)), x, lv.sh(a, ls, kd, x, ea)) : {[K.Sh.con{_, Re.Lv.sh(Ps.Atom.lv(ls, b))}] == [K.Sh.con{x, y}] : List<&2, K.Sh>};
          %Equal.sym(K.Sh, Re.Lv.sh(Ps.Atom.lv(ls, b)), y, lv.sh(b, ls, kd, y, eb)) : {[K.Sh.con{x, _}] == [K.Sh.con{x, y}] : List<&2, K.Sh>};
          {==}), k2)
    case Some{_} None{}:
      Empty.absurd(Fit(d, kd, Ps.Lvs.append(ls, [Ps.Lv.con{i, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), g), k)
    case None{} _:
      Empty.absurd(Fit(d, kd, Ps.Lvs.append(ls, [Ps.Lv.con{i, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), g), k)

# LEMMA: after Code.con
def con.fit(+a: Cd.Atom, +b: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +i: Nat, -g: Bool, h: Fit(Cd.Code.con{a, b, d}, kd, ls, g)) ->
  Fit(d, kd, Ps.Lvs.append(ls, [Ps.Lv.con{i, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), g):
  (+hs, k) = h
  con.of(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), K.Atom.sh(b, kd, Re.Lvs.shs(ls)), a, b, d, kd, ls, i, g, hs, {==}, {==}, k)

# Lists of atoms
# --------------

# a list of shapes that is known has a first one and other ones
def con.some(m: Maybe<&2, K.Sh>, n: Maybe<&2, List<&2, K.Sh>>, -G: Type, -vs: List<&2, K.Sh>, e: {K.Shs.con(m, n) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  f: @+s: K.Sh -> @+ss: List<&2, K.Sh> -> @a: {m == Some{s} : Maybe<&2, K.Sh>} -> @b: {n == Some{ss} : Maybe<&2, List<&2, K.Sh>>} -> @c: {Con{s, ss} == vs : List<&2, K.Sh>} -> G) -> G:
  match m n:
    case Some{+s} Some{+ss}:
      f(s)(ss)({==})({==})(B.some.inj(List<&2, K.Sh>, Con{s, ss}, vs, e))
    case Some{_} None{}:
      B.none.some(List<&2, K.Sh>, G, vs, e)
    case None{} _:
      B.none.some(List<&2, K.Sh>, G, vs, e)

def lvs.shs(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +vs: List<&2, K.Sh>, e: {K.Atoms.shs(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}) -> {Re.Lvs.shs(Ps.Atoms.lvs(ls, as)) == vs : List<&2, K.Sh>}:
  match as:
    case Nil{}:
      B.some.inj(List<&2, K.Sh>, Nil{}, vs, e)
    case Con{+a, +rest}:
      con.some(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), K.Atoms.shs(rest, kd, Re.Lvs.shs(ls)), {Re.Lvs.shs(Ps.Atoms.lvs(ls, Con{a, rest})) == vs : List<&2, K.Sh>}, vs, e,
        s => ss => ea => eb => ec => (%ec : {Con{Re.Lv.sh(Ps.Atom.lv(ls, a)), Re.Lvs.shs(Ps.Atoms.lvs(ls, rest))} == _ : List<&2, K.Sh>};
          %Equal.sym(K.Sh, Re.Lv.sh(Ps.Atom.lv(ls, a)), s, lv.sh(a, ls, kd, s, ea)) : {Con{_, Re.Lvs.shs(Ps.Atoms.lvs(ls, rest))} == Con{s, ss} : List<&2, K.Sh>};
          Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{s, r}, Re.Lvs.shs(Ps.Atoms.lvs(ls, rest)), ss, lvs.shs(rest, ls, kd, ss, eb))))

def with.use(m: Maybe<&2, List<&2, K.Sh>>, -F: List<&2, K.Sh> -> Data, -G: Type, h: K.With(m, F), f: @+vs: List<&2, K.Sh> -> @e: {m == Some{vs} : Maybe<&2, List<&2, K.Sh>>} -> @k: F(vs) -> G) -> G:
  match m:
    case Some{+vs}:
      f(vs)({==})(h)
    case None{}:
      Empty.absurd(G, h)

# LEMMA: after Code.cut
def cut.fit(+as: List<&2, Cd.Atom>, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.cut{as, d}, kd, ls, g)) -> Fit(d, kd, Ps.Atoms.lvs(ls, as), g):
  (+hs, k) = h
  with.use(K.Atoms.shs(as, kd, Re.Lvs.shs(ls)), vs => K.Kd(d, kd, vs, g), Fit(d, kd, Ps.Atoms.lvs(ls, as), g), k,
    vs => e => k2 => (lvs.good(as, ls, hs), (%Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(Ps.Atoms.lvs(ls, as)), vs, lvs.shs(as, ls, kd, vs, e)) : K.Kd(d, kd, _, g); k2)))

# Captured values
# ---------------

def imm.size(v: Fl.Val) -> {K.Sh.size(Re.Imm.sh(v)) == 0n : Nat}:
  match v:
    case Fl.Val.lab{+j}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+w}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+x}:
      {==}
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      {==}

def size.sh(l: Ps.Lv, h: Good(l)) -> {K.Sh.size(Re.Lv.sh(l)) == Ps.Lv.size(l) : Nat}:
  match l:
    case Ps.Lv.term{Fl.Atom.imm{v}}:
      imm.size(v)
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      {==}
    case Ps.Lv.list{Fl.Atom.imm{_}, +n}:
      (_, hn) = h
      Equal.sym(Nat, n, 0n, hn)
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      {==}
    case Ps.Lv.con{_, _, +b}:
      (_, hb) = h
      Equal.cong(Nat, Nat, n => 1n+n, K.Sh.size(Re.Lv.sh(b)), Ps.Lv.size(b), size.sh(b, hb))

# a constant that a block knows stays a constant
def held.imm(v: Fl.Val, +s: K.Sh, e: {K.Sh.held(Some{Re.Imm.sh(v)}) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Imm.sh(v) == s : K.Sh}:
  match v:
    case Fl.Val.lab{+j}:
      some.of(Re.Imm.sh(Fl.Val.lab{j}), s, e)
    case Fl.Val.rfl{}:
      some.of(Re.Imm.sh(Fl.Val.rfl{}), s, e)
    case Fl.Val.opq{}:
      some.of(Re.Imm.sh(Fl.Val.opq{}), s, e)
    case Fl.Val.tup{+q, +a, +b}:
      some.of(Re.Imm.sh(Fl.Val.tup{q, a, b}), s, e)
    case Fl.Val.ctor{+k, +vs}:
      some.of(Re.Imm.sh(Fl.Val.ctor{k, vs}), s, e)
    case Fl.Val.nat{+n}:
      some.of(Re.Imm.sh(Fl.Val.nat{n}), s, e)
    case Fl.Val.u32{+w}:
      some.of(Re.Imm.sh(Fl.Val.u32{w}), s, e)
    case Fl.Val.word{+n, +w}:
      some.of(Re.Imm.sh(Fl.Val.word{n, w}), s, e)
    case Fl.Val.odd{+x}:
      some.of(Re.Imm.sh(Fl.Val.odd{x}), s, e)
    case Fl.Val.fun{+f, +vs}:
      some.of(Re.Imm.sh(Fl.Val.fun{f, vs}), s, e)
    case Fl.Val.exp{+f, +vs}:
      some.of(Re.Imm.sh(Fl.Val.exp{f, vs}), s, e)
    case Fl.Val.nil{}:
      some.of(Re.Imm.sh(Fl.Val.nil{}), s, e)
    case Fl.Val.con{+a, +b}:
      some.of(Re.Imm.sh(Fl.Val.con{a, b}), s, e)

# a level that a block captured, as the block has it
def Moved(a: Fl.Atom, l: Ps.Lv, i: Nat) -> Ps.Lv:
  match a:
    case Fl.Atom.imm{_}:
      l
    case Fl.Atom.loc{_}:
      Ps.Lv.move(l, i)

def list.held(n: Nat, +s: K.Sh, e: {K.Sh.held(Some{K.Sh.list{n}}) == Some{s} : Maybe<&2, K.Sh>}) -> {K.Sh.list{n} == s : K.Sh}:
  match n:
    case 0n:
      B.none.some(K.Sh, {K.Sh.list{0n} == s : K.Sh}, s, e)
    case 1n+(+p):
      some.of(K.Sh.list{1n+p}, s, e)

def moved.sh(l: Ps.Lv, -i: Nat, +s: K.Sh, h: Good(l), e: {K.Sh.held(Some{Re.Lv.sh(l)}) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Lv.sh(Moved(Ps.Lv.at(l), l, i)) == s : K.Sh}:
  match l:
    case Ps.Lv.term{Fl.Atom.imm{v}}:
      held.imm(v, s, e)
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      some.of(K.Sh.term{}, s, e)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      some.of(K.Sh.nil{}, s, e)
    case Ps.Lv.list{Fl.Atom.loc{_}, n}:
      list.held(n, s, e)
    case Ps.Lv.con{_, +a, +b}:
      (_, hb) = h
      %size.sh(b, hb) : {K.Sh.list{1n+_} == s : K.Sh}
      some.of(K.Sh.list{1n+K.Sh.size(Re.Lv.sh(b))}, s, e)

def moved.good(l: Ps.Lv, -i: Nat, h: Good(l)) -> Good(Moved(Ps.Lv.at(l), l, i)):
  match l:
    case Ps.Lv.term{Fl.Atom.imm{_}}:
      h
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      Unit{}
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      h
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Unit{}
    case Ps.Lv.con{_, _, _}:
      Unit{}

# the next number of a value, after the level at a
def next(a: Fl.Atom, i: Nat) -> Nat:
  match a:
    case Fl.Atom.imm{_}:
      i
    case Fl.Atom.loc{_}:
      1n+i

def levels.con(a: Fl.Atom, -l: Ps.Lv, -ms: List<&2, Ps.Lv>, +i: Nat) -> {Ps.Held.con(a, l, i, j => Ps.Held.levels(ms, j)) == Con{Moved(a, l, i), Ps.Held.levels(ms, next(a, i))} : List<&2, Ps.Lv>}:
  match a:
    case Fl.Atom.imm{_}:
      {==}
    case Fl.Atom.loc{_}:
      {==}

def levels.good(ms: List<&2, Ps.Lv>, +i: Nat, h: Sized(ms)) -> Sized(Ps.Held.levels(ms, i)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+l, +rest}:
      (a, r) = h
      %Equal.sym(List<&2, Ps.Lv>, Ps.Held.levels(Con{l, rest}, i), Con{Moved(Ps.Lv.at(l), l, i), Ps.Held.levels(rest, next(Ps.Lv.at(l), i))}, levels.con(Ps.Lv.at(l), l, rest, i)) : Sized(_)
      (moved.good(l, i, a), levels.good(rest, next(Ps.Lv.at(l), i), r))

def held.lv(m: Maybe<&2, K.Sh>, +a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +s: K.Sh, q: {K.Atom.sh(a, kd, Re.Lvs.shs(ls)) == m : Maybe<&2, K.Sh>}, e: {K.Sh.held(m) == Some{s} : Maybe<&2, K.Sh>}) ->
  {K.Sh.held(Some{Re.Lv.sh(Ps.Atom.lv(ls, a))}) == Some{s} : Maybe<&2, K.Sh>}:
  match m:
    case Some{+t}:
      %Equal.sym(K.Sh, Re.Lv.sh(Ps.Atom.lv(ls, a)), t, lv.sh(a, ls, kd, t, q)) : {K.Sh.held(Some{_}) == Some{s} : Maybe<&2, K.Sh>}
      e
    case None{}:
      B.none.some(K.Sh, {K.Sh.held(Some{Re.Lv.sh(Ps.Atom.lv(ls, a))}) == Some{s} : Maybe<&2, K.Sh>}, s, e)

# LEMMA: the block knows of the values that it captured what Kd says of them
def levels.shs(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +i: Nat, +vs: List<&2, K.Sh>, +hs: Sized(ls), e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}) ->
  {Re.Lvs.shs(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i)) == vs : List<&2, K.Sh>}:
  match as:
    case Nil{}:
      B.some.inj(List<&2, K.Sh>, Nil{}, vs, e)
    case Con{+a, +rest}:
      +l = Ps.Atom.lv(ls, a)
      +j = next(Ps.Lv.at(l), i)
      +ms = Ps.Atoms.lvs(ls, rest)
      %Equal.sym(List<&2, Ps.Lv>, Ps.Held.levels(Con{l, ms}, i), Con{Moved(Ps.Lv.at(l), l, i), Ps.Held.levels(ms, j)}, levels.con(Ps.Lv.at(l), l, ms, i)) : {Re.Lvs.shs(_) == vs : List<&2, K.Sh>}
      con.some(K.Sh.held(K.Atom.sh(a, kd, Re.Lvs.shs(ls))), K.Atoms.held(rest, kd, Re.Lvs.shs(ls)), {Con{Re.Lv.sh(Moved(Ps.Lv.at(l), l, i)), Re.Lvs.shs(Ps.Held.levels(ms, j))} == vs : List<&2, K.Sh>}, vs, e,
        s => ss => ea => eb => ec => (%ec : {Con{Re.Lv.sh(Moved(Ps.Lv.at(l), l, i)), Re.Lvs.shs(Ps.Held.levels(ms, j))} == _ : List<&2, K.Sh>};
          %Equal.sym(K.Sh, Re.Lv.sh(Moved(Ps.Lv.at(l), l, i)), s, moved.sh(l, i, s, lv.good(a, ls, hs), held.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, s, {==}, ea))) :
            {Con{_, Re.Lvs.shs(Ps.Held.levels(ms, j))} == Con{s, ss} : List<&2, K.Sh>};
          Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{s, r}, Re.Lvs.shs(Ps.Held.levels(ms, j)), ss, levels.shs(rest, ls, kd, j, ss, hs, eb))))

# the levels xs are values that a block captured: its values from i on, terms and lists with
# a value, and the constants among them
def Caught(xs: List<&2, Ps.Lv>, +i: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Ps.Lv.term{Fl.Atom.loc{j}}, rest}:
      K.P2({j == i : Nat}, Caught(rest, 1n+i))
    case Con{Ps.Lv.term{Fl.Atom.imm{v}}, rest}:
      K.P2(Const(v), Caught(rest, i))
    case Con{Ps.Lv.list{Fl.Atom.loc{j}, n}, rest}:
      K.P3({j == i : Nat}, K.True(Nat.is_lt(0n, n)), Caught(rest, 1n+i))
    case Con{Ps.Lv.list{Fl.Atom.imm{v}, n}, rest}:
      K.P3({v == Fl.Val.nil{} : Fl.Val}, {n == 0n : Nat}, Caught(rest, i))
    case Con{Ps.Lv.con{_, _, _}, _}:
      Empty

def held.full(n: Nat, +s: K.Sh, e: {K.Sh.held(Some{K.Sh.list{n}}) == Some{s} : Maybe<&2, K.Sh>}) -> K.True(Nat.is_lt(0n, n)):
  match n:
    case 0n:
      B.none.some(K.Sh, K.True(Nat.is_lt(0n, 0n)), s, e)
    case 1n+_:
      {==}

def caught.con(l: Ps.Lv, -ms: List<&2, Ps.Lv>, +i: Nat, +s: K.Sh, h: Good(l), e: {K.Sh.held(Some{Re.Lv.sh(l)}) == Some{s} : Maybe<&2, K.Sh>}, k: Caught(ms, next(Ps.Lv.at(l), i))) -> Caught(Con{Moved(Ps.Lv.at(l), l, i), ms}, i):
  match l:
    case Ps.Lv.term{Fl.Atom.imm{_}}:
      (h, k)
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      ({==}, k)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      (hv, hn) = h
      (hv, (hn, k))
    case Ps.Lv.list{Fl.Atom.loc{_}, +n}:
      ({==}, (held.full(n, s, e), k))
    case Ps.Lv.con{_, _, _}:
      ({==}, ({==}, k))

def caught.of(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +i: Nat, +vs: List<&2, K.Sh>, +hs: Sized(ls), e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}) -> Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i), i):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      +l = Ps.Atom.lv(ls, a)
      +j = next(Ps.Lv.at(l), i)
      +ms = Ps.Atoms.lvs(ls, rest)
      %Equal.sym(List<&2, Ps.Lv>, Ps.Held.levels(Con{l, ms}, i), Con{Moved(Ps.Lv.at(l), l, i), Ps.Held.levels(ms, j)}, levels.con(Ps.Lv.at(l), l, ms, i)) : Caught(_, i)
      con.some(K.Sh.held(K.Atom.sh(a, kd, Re.Lvs.shs(ls))), K.Atoms.held(rest, kd, Re.Lvs.shs(ls)), Caught(Con{Moved(Ps.Lv.at(l), l, i), Ps.Held.levels(ms, j)}, i), vs, e,
        s => ss => ea => eb => ec => caught.con(l, Ps.Held.levels(ms, j), i, s, lv.good(a, ls, hs), held.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, s, {==}, ea), caught.of(rest, ls, kd, j, ss, hs, eb)))

# the code f of a block that captured the values as, from its value i on, and has the
# levels ms after them
def held.fit(+as: List<&2, Cd.Atom>, -f: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +i: Nat, +vs: List<&2, K.Sh>, +ms: List<&2, Ps.Lv>, -ss: List<&2, K.Sh>, -g: Bool, +hs: Sized(ls), hm: Sized(ms), em: {Re.Lvs.shs(ms) == ss : List<&2, K.Sh>},
  e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}, k: K.Kd(f, kd, K.Shs.append(vs, ss), g)) -> Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), i), ms), g):
  +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), i)
  more.fit(f, kd, xs, ms, ss, g, levels.good(Ps.Atoms.lvs(ls, as), i, lvs.good(as, ls, hs)), hm, em,
    (%Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(xs), vs, levels.shs(as, ls, kd, i, vs, hs, e)) : K.Kd(f, kd, K.Shs.append(_, ss), g); k))

# Frames
# ------

def push.parts(-f: Cd.Code, +as: List<&2, Cd.Atom>, -c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +vs: List<&2, K.Sh>, +w: Bool, -g: Bool, +hs: Sized(ls), e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  h: K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c, kd, Re.Lvs.shs(ls), w), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(w)]), g))) ->
  K.P3({Ps.Code.gives(f) == g : Bool}, Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(w)]), g), Fit(c, kd, ls, w)):
  (gf, (kc, kf)) = h
  (gf, (held.fit(as, f, kd, ls, 1n, vs, [Ps.Lv.first(w)], [K.Sh.first(w)], g, hs, first.good(w), first.sh(w), e, kf), (hs, kc)))

# LEMMA: the frame f of Code.push, and the code c after it
def push.fit(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.push{f, as, c}, kd, ls, g)) ->
  K.P3({Ps.Code.gives(f) == g : Bool}, Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c))]), g), Fit(c, kd, ls, Ps.Code.gives(c))):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c, kd, Re.Lvs.shs(ls), Ps.Code.gives(c)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(Ps.Code.gives(c))]), g)),
    K.P3({Ps.Code.gives(f) == g : Bool}, Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(Ps.Code.gives(c))]), g), Fit(c, kd, ls, Ps.Code.gives(c))), k,
    vs => e => k2 => push.parts(f, as, c, kd, ls, vs, Ps.Code.gives(c), g, hs, e, k2))

# LEMMA: what it captured
def push.caught(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.push{f, as, c}, kd, ls, g)) -> Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), 1n):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P3({Ps.Code.gives(f) == g : Bool}, K.Kd(c, kd, Re.Lvs.shs(ls), Ps.Code.gives(c)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.first(Ps.Code.gives(c))]), g)),
    Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), 1n), k, vs => e => k2 => caught.of(as, ls, kd, 1n, vs, hs, e))

# Functions and thunks
# --------------------

def last.ret(c: Cd.Code, +ss: List<&2, K.Sh>, h: K.Last(c, K.Shs.length(ss))) -> {c == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}:
  match c:
    case Cd.Code.ret{Cd.Atom.loc{+i}}:
      Equal.cong(Nat, Cd.Code, n => Cd.Code.ret{Cd.Atom.loc{n}}, i, K.Shs.length(ss), h)
    case Cd.Code.ret{Cd.Atom.lab{+k}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.lab{k}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.ret{Cd.Atom.rfl{}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.rfl{}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.ret{Cd.Atom.opq{}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.opq{}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.ret{Cd.Atom.nil{}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.nil{}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.ret{Cd.Atom.glo{+k}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.glo{k}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.ret{Cd.Atom.bad{}}:
      Empty.absurd({Cd.Code.ret{Cd.Atom.bad{}} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.lit{+a}:
      Empty.absurd({Cd.Code.lit{a} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.eval{+a}:
      Empty.absurd({Cd.Code.eval{a} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.app{+a, +b, +c}:
      Empty.absurd({Cd.Code.app{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.apply{+a, +b, +c}:
      Empty.absurd({Cd.Code.apply{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.call{+a, +b}:
      Empty.absurd({Cd.Code.call{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.jump{+a}:
      Empty.absurd({Cd.Code.jump{a} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.push{+a, +b, +c}:
      Empty.absurd({Cd.Code.push{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.tup{+a, +b, +c, +d}:
      Empty.absurd({Cd.Code.tup{a, b, c, d} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.con{+a, +b, +c}:
      Empty.absurd({Cd.Code.con{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.clo{+a, +b, +c, +d}:
      Empty.absurd({Cd.Code.clo{a, b, c, d} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.exp{+a, +b, +c}:
      Empty.absurd({Cd.Code.exp{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.pap{+a, +b, +c, +d}:
      Empty.absurd({Cd.Code.pap{a, b, c, d} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.open{+a, +b}:
      Empty.absurd({Cd.Code.open{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.split{+a, +b, +c}:
      Empty.absurd({Cd.Code.split{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.unpair{+a, +b}:
      Empty.absurd({Cd.Code.unpair{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.data{+a, +b}:
      Empty.absurd({Cd.Code.data{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.mat{+a, +b, +c, +d}:
      Empty.absurd({Cd.Code.mat{a, b, c, d} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.case{+a, +b, +c, +d, +e}:
      Empty.absurd({Cd.Code.case{a, b, c, d, e} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.rfl{+a, +b}:
      Empty.absurd({Cd.Code.rfl{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.min{+a, +b}:
      Empty.absurd({Cd.Code.min{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.cut{+a, +b}:
      Empty.absurd({Cd.Code.cut{a, b} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.more{+a, +b, +c}:
      Empty.absurd({Cd.Code.more{a, b, c} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)
    case Cd.Code.stuck{}:
      Empty.absurd({Cd.Code.stuck{} == Cd.Code.ret{Cd.Atom.loc{K.Shs.length(ss)}} : Cd.Code}, h)

def shs.length(ls: List<&2, Ps.Lv>) -> {K.Shs.length(Re.Lvs.shs(ls)) == List.length(&2, Ps.Lv, ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, K.Shs.length(Re.Lvs.shs(rest)), List.length(&2, Ps.Lv, rest), shs.length(rest))

# only the new level comes after them
def last.is(+c: Cd.Code, +ls: List<&2, Ps.Lv>, h: K.Last(c, K.Shs.length(Re.Lvs.shs(ls)))) -> {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}:
  %shs.length(ls) : {c == Cd.Code.ret{Cd.Atom.loc{_}} : Cd.Code}
  last.ret(c, Re.Lvs.shs(ls), h)

def clo.parts(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +vs: List<&2, K.Sh>, -g: Bool, +hs: Sized(ls), e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  h: K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{}))) ->
  K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), False{})):
  (hg, (hl, (gf, kf))) = h
  (hg, (last.is(c, ls, hl), (gf, held.fit(as, f, kd, ls, 1n, vs, [Ps.Lv.first(False{})], [K.Sh.term{}], False{}, hs, first.good(False{}), first.sh(False{}), e, kf))))

# LEMMA: the code f of a function, and what comes after Code.clo
def clo.fit(-q: Bool, -f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.clo{q, f, as, c}, kd, ls, g)) ->
  K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), False{})):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{})),
    K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Lvs.append(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), [Ps.Lv.first(False{})]), False{})), k,
    vs => e => k2 => clo.parts(f, as, c, kd, ls, vs, g, hs, e, k2))

def exp.parts(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +vs: List<&2, K.Sh>, -g: Bool, +hs: Sized(ls), e: {K.Atoms.held(as, kd, Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  h: K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{}))) ->
  K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{})):
  (hg, (hl, (gf, kf))) = h
  +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
  (hg, (last.is(c, ls, hl), (gf, (levels.good(Ps.Atoms.lvs(ls, as), 0n, lvs.good(as, ls, hs)), (%Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(xs), vs, levels.shs(as, ls, kd, 0n, vs, hs, e)) : K.Kd(f, kd, _, False{}); kf)))))

# LEMMA: the same for a thunk
def exp.fit(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.exp{f, as, c}, kd, ls, g)) ->
  K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{})):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{})),
    K.P4(K.False(g), {c == Cd.Code.ret{Cd.Atom.loc{List.length(&2, Ps.Lv, ls)}} : Cd.Code}, K.False(Ps.Code.gives(f)), Fit(f, kd, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{})), k,
    vs => e => k2 => exp.parts(f, as, c, kd, ls, vs, g, hs, e, k2))

# LEMMA: what a function captured
def clo.caught(-q: Bool, -f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.clo{q, f, as, c}, kd, ls, g)) -> Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), 1n):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, K.Shs.append(vs, [K.Sh.term{}]), False{})),
    Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), 1n), k, vs => e => k2 => caught.of(as, ls, kd, 1n, vs, hs, e))

# LEMMA: what a thunk captured
def exp.caught(-f: Cd.Code, +as: List<&2, Cd.Atom>, +c: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.exp{f, as, c}, kd, ls, g)) -> Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), 0n):
  (+hs, k) = h
  with.use(K.Atoms.held(as, kd, Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, kd, vs, False{})),
    Caught(Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), 0n), k, vs => e => k2 => caught.of(as, ls, kd, 0n, vs, hs, e))

# Tests
# -----

# what Kd says of the atom a, it says of the level that a is
def to.lv(m: Maybe<&2, K.Sh>, +a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, -F: Maybe<&2, K.Sh> -> Data, q: {K.Atom.sh(a, kd, Re.Lvs.shs(ls)) == m : Maybe<&2, K.Sh>}, no: F(None{}) -> Empty, h: F(m)) -> F(Some{Re.Lv.sh(Ps.Atom.lv(ls, a))}):
  match m:
    case Some{+s}:
      %Equal.sym(K.Sh, Re.Lv.sh(Ps.Atom.lv(ls, a)), s, lv.sh(a, ls, kd, s, q)) : F(Some{_})
      h
    case None{}:
      Empty.absurd(F(Some{Re.Lv.sh(Ps.Atom.lv(ls, a))}), no(h))

def is_loc(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{_}:
      False{}

def imm.loc(-G: Type, -v: Fl.Val, -i: Nat, e: {Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}) -> G:
  B.ft(G, Equal.cong(Fl.Atom, Bool, a => Bool.not(is_loc(a)), Fl.Atom.imm{v}, Fl.Atom.loc{i}, e))

def loc.imm(-G: Type, -v: Fl.Val, -i: Nat, e: {Fl.Atom.loc{i} == Fl.Atom.imm{v} : Fl.Atom}) -> G:
  B.ft(G, Equal.cong(Fl.Atom, Bool, a => is_loc(a), Fl.Atom.loc{i}, Fl.Atom.imm{v}, e))

# a value of the block can be a pair
def apart.lv(l: Ps.Lv, -i: Nat, -A: Data, e: {Ps.Lv.at(l) == Fl.Atom.loc{i} : Fl.Atom}, h: K.Apart(Some{Re.Lv.sh(l)}, A)) -> A:
  match l:
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      h
    case Ps.Lv.term{Fl.Atom.imm{+v}}:
      imm.loc(A, v, i, e)
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Empty.absurd(A, h)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(A, h)
    case Ps.Lv.con{_, _, _}:
      Empty.absurd(A, h)

def apart.loc(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, -i: Nat, -A: Data, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: K.Apart(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), A)) -> A:
  apart.lv(Ps.Atom.lv(ls, a), i, A, e, to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.Apart(m, A), {==}, x => x, h))

# LEMMA: after Code.split of a value
def split.fit(-q: Bool, +a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.split{q, a, d}, kd, ls, g)) ->
  Fit(d, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n)), g):
  (hs, k) = h
  terms.fit(d, kd, ls, 2n, n, g, hs, apart.loc(a, ls, kd, i, K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(2n)), g), e, k))

# LEMMA: after Code.unpair of a value
def unpair.fit(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.unpair{a, d}, kd, ls, g)) ->
  Fit(d, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n)), g):
  (hs, k) = h
  terms.fit(d, kd, ls, 3n, n, g, hs, apart.loc(a, ls, kd, i, K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(3n)), g), e, k))

def case.parts(+r: Nat, -c: Cd.Code, -d: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +hs: Sized(ls), h: K.P2(K.Kd(c, kd, K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r)), g), K.Kd(d, kd, Re.Lvs.shs(ls), g))) ->
  K.P2(Fit(c, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, n)), g), Fit(d, kd, ls, g)):
  (kc, kd2) = h
  (terms.fit(c, kd, ls, r, n, g, hs, kc), (hs, kd2))

# LEMMA: both codes of Code.case of a value, which binds the r fields from the value n on
def case.fit(+a: Cd.Atom, -j: List<&2, Word(8n)>, +r: Nat, -c: Cd.Code, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.case{a, j, r, c, d}, kd, ls, g)) ->
  K.P2(Fit(c, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(r, n)), g), Fit(d, kd, ls, g)):
  (+hs, (_, k)) = h
  case.parts(r, c, d, kd, ls, n, g, hs, apart.loc(a, ls, kd, i, K.P2(K.Kd(c, kd, K.Shs.append(Re.Lvs.shs(ls), K.Shs.terms(r)), g), K.Kd(d, kd, Re.Lvs.shs(ls), g)), e, k))

def is_exp(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.exp{_, _}:
      True{}
    case _:
      False{}

def imm.apart(v: Fl.Val, -A: Data, e: {is_exp(v) == False{} : Bool}, h: K.Apart(Some{Re.Imm.sh(v)}, A)) -> A:
  match v:
    case Fl.Val.lab{+j}:
      h
    case Fl.Val.rfl{}:
      h
    case Fl.Val.opq{}:
      h
    case Fl.Val.tup{+q, +a, +b}:
      h
    case Fl.Val.ctor{+k, +vs}:
      h
    case Fl.Val.nat{+n}:
      h
    case Fl.Val.u32{+w}:
      h
    case Fl.Val.word{+n, +w}:
      h
    case Fl.Val.odd{+x}:
      h
    case Fl.Val.fun{+f, +vs}:
      h
    case Fl.Val.exp{+f, +vs}:
      B.ft(A, e)
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{+a, +b}:
      h

def is_imm(a: Fl.Atom, d: Fl.Val) -> Fl.Val:
  match a:
    case Fl.Atom.imm{v}:
      v
    case Fl.Atom.loc{_}:
      d

# a constant that is no thunk can pass a test
def const.lv(l: Ps.Lv, +v: Fl.Val, -A: Data, ok: {is_exp(v) == False{} : Bool}, e: {Ps.Lv.at(l) == Fl.Atom.imm{v} : Fl.Atom}, h: K.Apart(Some{Re.Lv.sh(l)}, A)) -> A:
  match l:
    case Ps.Lv.term{Fl.Atom.loc{+i}}:
      loc.imm(A, v, i, e)
    case Ps.Lv.term{Fl.Atom.imm{+w}}:
      +q = {Equal.cong(Fl.Atom, Fl.Val, a => is_imm(a, v), Fl.Atom.imm{w}, Fl.Atom.imm{v}, e) : {w == v : Fl.Val}}
      imm.apart(w, A, (%Equal.sym(Fl.Val, w, v, q) : {is_exp(_) == False{} : Bool}; ok), h)
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Empty.absurd(A, h)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(A, h)
    case Ps.Lv.con{_, _, _}:
      Empty.absurd(A, h)

def const.of(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +v: Fl.Val, -A: Data, ok: {is_exp(v) == False{} : Bool}, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.imm{v} : Fl.Atom}, h: K.Apart(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), A)) -> A:
  const.lv(Ps.Atom.lv(ls, a), v, A, ok, e, to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.Apart(m, A), {==}, x => x, h))

def data.exp(v: Fl.Val, h: {Fl.Val.is_data(v) == True{} : Bool}) -> {is_exp(v) == False{} : Bool}:
  match v:
    case Fl.Val.lab{+j}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+w}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+x}:
      {==}
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      B.ff({is_exp(Fl.Val.exp{f, vs}) == False{} : Bool}, h)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      {==}

def rfl.exp(v: Fl.Val, h: {Fa.Val.is_rfl(v) == True{} : Bool}) -> {is_exp(v) == False{} : Bool}:
  match v:
    case Fl.Val.lab{+j}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+w}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+x}:
      {==}
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      B.ff({is_exp(Fl.Val.exp{f, vs}) == False{} : Bool}, h)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      {==}

def data.of(-a: Cd.Atom, -d: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -g: Bool, f: K.Apart(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), K.Kd(d, kd, Re.Lvs.shs(ls), g)) -> K.Kd(d, kd, Re.Lvs.shs(ls), g), h: Fit(Cd.Code.data{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  (hs, k) = h
  (hs, f(k))

# LEMMA: after Code.data of a value
def data.loc(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.data{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  data.of(a, d, kd, ls, g, k => apart.loc(a, ls, kd, i, K.Kd(d, kd, Re.Lvs.shs(ls), g), e, k), h)

# LEMMA: after Code.data of a constant that is Data
def data.imm(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +v: Fl.Val, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.imm{v} : Fl.Atom}, ok: {Fl.Val.is_data(v) == True{} : Bool}, h: Fit(Cd.Code.data{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  data.of(a, d, kd, ls, g, k => const.of(a, ls, kd, v, K.Kd(d, kd, Re.Lvs.shs(ls), g), data.exp(v, ok), e, k), h)

def rfl.of(-a: Cd.Atom, -d: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -g: Bool, f: K.Apart(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), K.Kd(d, kd, Re.Lvs.shs(ls), g)) -> K.Kd(d, kd, Re.Lvs.shs(ls), g), h: Fit(Cd.Code.rfl{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  (hs, k) = h
  (hs, f(k))

# LEMMA: after Code.rfl of a value
def rfl.loc(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.rfl{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  rfl.of(a, d, kd, ls, g, k => apart.loc(a, ls, kd, i, K.Kd(d, kd, Re.Lvs.shs(ls), g), e, k), h)

# LEMMA: after Code.rfl of the constant Rfl
def rfl.imm(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +v: Fl.Val, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.imm{v} : Fl.Atom}, ok: {Fa.Val.is_rfl(v) == True{} : Bool}, h: Fit(Cd.Code.rfl{a, d}, kd, ls, g)) -> Fit(d, kd, ls, g):
  rfl.of(a, d, kd, ls, g, k => const.of(a, ls, kd, v, K.Kd(d, kd, Re.Lvs.shs(ls), g), rfl.exp(v, ok), e, k), h)

# Two ways
# --------

def mat.lv(l: Ps.Lv, -i: Nat, -j: List<&2, Word(8n)>, -H: Data, -M: Data, e: {Ps.Lv.at(l) == Fl.Atom.loc{i} : Fl.Atom}, h: K.Mat(Some{Re.Lv.sh(l)}, j, H, M)) -> K.P2(H, M):
  match l:
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      h
    case Ps.Lv.term{Fl.Atom.imm{+v}}:
      imm.loc(K.P2(H, M), v, i, e)
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Empty.absurd(K.P2(H, M), h)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(K.P2(H, M), h)
    case Ps.Lv.con{_, _, _}:
      Empty.absurd(K.P2(H, M), h)

def two.fit(-c: Cd.Code, -d: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -ms: List<&2, Ps.Lv>, -g: Bool, hs: Sized(ls), hm: Sized(ms), h: K.P2(K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ms), g))) -> K.P2(Fit(c, kd, ls, g), Fit(d, kd, ms, g)):
  (a, b) = h
  ((hs, a), (hm, b))

# LEMMA: both codes of Code.mat on a value
def mat.loc(+a: Cd.Atom, +j: List<&2, Word(8n)>, -c: Cd.Code, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -i: Nat, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.loc{i} : Fl.Atom}, h: Fit(Cd.Code.mat{a, j, c, d}, kd, ls, g)) ->
  K.P2(Fit(c, kd, ls, g), Fit(d, kd, ls, g)):
  (+hs, k) = h
  two.fit(c, d, kd, ls, ls, g, hs, hs, mat.lv(Ps.Atom.lv(ls, a), i, j, K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g), e,
    to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.Mat(m, j, K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g)), {==}, x => x, k)))

def lab.lv(l: Ps.Lv, +n: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, -H: Data, -M: Data, e: {Ps.Lv.at(l) == Fl.Atom.imm{Fl.Val.lab{n}} : Fl.Atom}, h: K.Mat(Some{Re.Lv.sh(l)}, j, H, M)) -> K.Data.if(Sd.Name.is_eq(n, j), H, M):
  match l:
    case Ps.Lv.term{Fl.Atom.loc{+i}}:
      loc.imm(K.Data.if(Sd.Name.is_eq(n, j), H, M), Fl.Val.lab{n}, i, e)
    case Ps.Lv.term{Fl.Atom.imm{+v}}:
      +q = {Equal.cong(Fl.Atom, Fl.Val, a => is_imm(a, v), Fl.Atom.imm{v}, Fl.Atom.imm{Fl.Val.lab{n}}, e) : {v == Fl.Val.lab{n} : Fl.Val}}
      (%q : K.Mat(Some{Re.Imm.sh(_)}, j, H, M); h : K.Mat(Some{Re.Imm.sh(Fl.Val.lab{n})}, j, H, M))
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      Empty.absurd(K.Data.if(Sd.Name.is_eq(n, j), H, M), h)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty.absurd(K.Data.if(Sd.Name.is_eq(n, j), H, M), h)
    case Ps.Lv.con{_, _, _}:
      Empty.absurd(K.Data.if(Sd.Name.is_eq(n, j), H, M), h)

def if.fit(b: Bool, -c: Cd.Code, -d: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -g: Bool, hs: Sized(ls), h: K.Data.if(b, K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g))) -> K.Data.if(b, Fit(c, kd, ls, g), Fit(d, kd, ls, g)):
  match b:
    case True{}:
      (hs, h)
    case False{}:
      (hs, h)

# LEMMA: the code that Code.mat goes on with, on the constant n
def mat.lab(+a: Cd.Atom, +j: List<&2, Word(8n)>, -c: Cd.Code, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: List<&2, Word(8n)>, -g: Bool, e: {Ps.Lv.at(Ps.Atom.lv(ls, a)) == Fl.Atom.imm{Fl.Val.lab{n}} : Fl.Atom}, h: Fit(Cd.Code.mat{a, j, c, d}, kd, ls, g)) ->
  K.Data.if(Sd.Name.is_eq(n, j), Fit(c, kd, ls, g), Fit(d, kd, ls, g)):
  (hs, k) = h
  if.fit(Sd.Name.is_eq(n, j), c, d, kd, ls, g, hs, lab.lv(Ps.Atom.lv(ls, a), n, j, K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g), e,
    to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.Mat(m, j, K.Kd(c, kd, Re.Lvs.shs(ls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g)), {==}, x => x, k)))

# Lists
# -----

# the levels of the head and the tail of the list l, after n values
def Open.levels(l: Ps.Lv, +n: Nat) -> List<&2, Ps.Lv>:
  match l:
    case Ps.Lv.con{_, a, b}:
      [a, b]
    case l0:
      [Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(Ps.Lv.size(l0))}]

def imm.open(v: Fl.Val, -f: List<&2, K.Sh> -> Data, -G: Type, h: K.Open(Some{Re.Imm.sh(v)}, f)) -> G:
  match v:
    case Fl.Val.lab{+j}:
      Empty.absurd(G, h)
    case Fl.Val.rfl{}:
      Empty.absurd(G, h)
    case Fl.Val.opq{}:
      Empty.absurd(G, h)
    case Fl.Val.tup{+q, +a, +b}:
      Empty.absurd(G, h)
    case Fl.Val.ctor{+k, +vs}:
      Empty.absurd(G, h)
    case Fl.Val.nat{+n}:
      Empty.absurd(G, h)
    case Fl.Val.u32{+w}:
      Empty.absurd(G, h)
    case Fl.Val.word{+n, +w}:
      Empty.absurd(G, h)
    case Fl.Val.odd{+x}:
      Empty.absurd(G, h)
    case Fl.Val.fun{+f, +vs}:
      Empty.absurd(G, h)
    case Fl.Val.exp{+f, +vs}:
      Empty.absurd(G, h)
    case Fl.Val.nil{}:
      Empty.absurd(G, h)
    case Fl.Val.con{+a, +b}:
      Empty.absurd(G, h)

def term.open(a: Fl.Atom, -f: List<&2, K.Sh> -> Data, -G: Type, h: K.Open(Some{Re.Term.sh(a)}, f)) -> G:
  match a:
    case Fl.Atom.loc{_}:
      Empty.absurd(G, h)
    case Fl.Atom.imm{v}:
      imm.open(v, f, G, h)

def open.lv(l: Ps.Lv, -d: Cd.Code, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, hs: Sized(ls), hl: Good(l), h: K.Open(Some{Re.Lv.sh(l)}, vs => K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), vs), g))) ->
  Fit(d, kd, Ps.Lvs.append(ls, Open.levels(l, n)), g):
  match l:
    case Ps.Lv.con{_, +a, +b}:
      (ga, gb) = hl
      more.fit(d, kd, ls, [a, b], [Re.Lv.sh(a), Re.Lv.sh(b)], g, hs, (ga, (gb, Unit{})), {==}, h)
    case Ps.Lv.list{Fl.Atom.loc{_}, +m}:
      more.fit(d, kd, ls, [Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], [K.Sh.term{}, K.Sh.list{Ps.Nat.less(m)}], g, hs, (Unit{}, (Unit{}, Unit{})), {==}, h)
    case Ps.Lv.list{Fl.Atom.imm{_}, +m}:
      (_, hm) = hl
      more.fit(d, kd, ls, [Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, Ps.Nat.less(m)}], [K.Sh.term{}, K.Sh.list{0n}], g, hs, (Unit{}, (Unit{}, Unit{})),
        Equal.cong(Nat, List<&2, K.Sh>, x => [K.Sh.term{}, K.Sh.list{Ps.Nat.less(x)}], m, 0n, hm), h)
    case Ps.Lv.term{+a}:
      term.open(a, vs => K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), vs), g), Fit(d, kd, Ps.Lvs.append(ls, Open.levels(Ps.Lv.term{a}, n)), g), h)

# LEMMA: after Code.open
def open.fit(+a: Cd.Atom, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, h: Fit(Cd.Code.open{a, d}, kd, ls, g)) -> Fit(d, kd, Ps.Lvs.append(ls, Open.levels(Ps.Atom.lv(ls, a), n)), g):
  (+hs, k) = h
  open.lv(Ps.Atom.lv(ls, a), d, kd, ls, n, g, hs, lv.good(a, ls, hs), to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.Open(m, vs => K.Kd(d, kd, K.Shs.append(Re.Lvs.shs(ls), vs), g)), {==}, x => x, k))

# which code follows Code.more on the list l
def More.of(l: Ps.Lv, H: Data, M: Data) -> Data:
  match l:
    case Ps.Lv.con{_, _, _}:
      H
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      M
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      K.P2(H, M)
    case Ps.Lv.term{_}:
      Empty

def fill.imm(v: Fl.Val) -> {Re.Imm.sh(v) == K.Sh.fill(Re.Imm.sh(v)) : K.Sh}:
  match v:
    case Fl.Val.lab{+j}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q, +a, +b}:
      {==}
    case Fl.Val.ctor{+k, +vs}:
      {==}
    case Fl.Val.nat{+n}:
      {==}
    case Fl.Val.u32{+w}:
      {==}
    case Fl.Val.word{+n, +w}:
      {==}
    case Fl.Val.odd{+x}:
      {==}
    case Fl.Val.fun{+f, +vs}:
      {==}
    case Fl.Val.exp{+f, +vs}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      {==}

def fill.sh(l: Ps.Lv) -> {Re.Lv.sh(Ps.Lv.fill(l)) == K.Sh.fill(Re.Lv.sh(l)) : K.Sh}:
  match l:
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      {==}
    case Ps.Lv.term{Fl.Atom.imm{v}}:
      fill.imm(v)
    case Ps.Lv.list{Fl.Atom.loc{_}, 0n}:
      {==}
    case Ps.Lv.list{Fl.Atom.loc{_}, 1n+_}:
      {==}
    case Ps.Lv.list{Fl.Atom.imm{_}, 0n}:
      {==}
    case Ps.Lv.list{Fl.Atom.imm{_}, 1n+_}:
      {==}
    case Ps.Lv.con{_, _, _}:
      {==}

def fill.shs(ls: List<&2, Ps.Lv>, i: Nat) -> {Re.Lvs.shs(Ps.Lvs.fill(ls, i)) == K.Shs.fill(Re.Lvs.shs(ls), i) : List<&2, K.Sh>}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{+l, +rest} 0n:
      Equal.cong(K.Sh, List<&2, K.Sh>, s => Con{s, Re.Lvs.shs(rest)}, Re.Lv.sh(Ps.Lv.fill(l)), K.Sh.fill(Re.Lv.sh(l)), fill.sh(l))
    case Con{+l, +rest} 1n+(+p):
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, r => Con{Re.Lv.sh(l), r}, Re.Lvs.shs(Ps.Lvs.fill(rest, p)), K.Shs.fill(Re.Lvs.shs(rest), p), fill.shs(rest, p))

def fill.atom(a: Cd.Atom, +ls: List<&2, Ps.Lv>) -> {Re.Lvs.shs(Ps.Atom.fill(ls, a)) == K.Atom.fill(Re.Lvs.shs(ls), a) : List<&2, K.Sh>}:
  match a:
    case Cd.Atom.loc{i}:
      fill.shs(ls, i)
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

# l is no constant list: that one has no value to fill
def NoConst(l: Ps.Lv) -> Data:
  match l:
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      Empty
    case _:
      Unit

def fill.good(l: Ps.Lv, h: Good(l), n: NoConst(l)) -> Good(Ps.Lv.fill(l)):
  match l:
    case Ps.Lv.term{_}:
      h
    case Ps.Lv.list{Fl.Atom.loc{_}, 0n}:
      Unit{}
    case Ps.Lv.list{Fl.Atom.loc{_}, 1n+_}:
      Unit{}
    case Ps.Lv.list{Fl.Atom.imm{+v}, +m}:
      Empty.absurd(Good(Ps.Lv.fill(Ps.Lv.list{Fl.Atom.imm{v}, m})), n)
    case Ps.Lv.con{_, _, _}:
      h

def fills.good(ls: List<&2, Ps.Lv>, i: Nat, h: Sized(ls), n: NoConst(Ps.Lvs.at(ls, i))) -> Sized(Ps.Lvs.fill(ls, i)):
  match ls i:
    case Nil{} _:
      Unit{}
    case Con{l, _} 0n:
      (a, r) = h
      (fill.good(l, a, n), r)
    case Con{_, rest} 1n+p:
      (a, r) = h
      (a, fills.good(rest, p, r, n))

def fill.sized(a: Cd.Atom, +ls: List<&2, Ps.Lv>, h: Sized(ls), n: NoConst(Ps.Atom.lv(ls, a))) -> Sized(Ps.Atom.fill(ls, a)):
  match a:
    case Cd.Atom.loc{i}:
      fills.good(ls, i, h, n)
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

def imm.more(v: Fl.Val, -H: Data, -M: Data, h: K.More(Some{Re.Imm.sh(v)}, H, M)) -> Empty:
  match v:
    case Fl.Val.lab{+j}:
      h
    case Fl.Val.rfl{}:
      h
    case Fl.Val.opq{}:
      h
    case Fl.Val.tup{+q, +a, +b}:
      h
    case Fl.Val.ctor{+k, +vs}:
      h
    case Fl.Val.nat{+n}:
      h
    case Fl.Val.u32{+w}:
      h
    case Fl.Val.word{+n, +w}:
      h
    case Fl.Val.odd{+x}:
      h
    case Fl.Val.fun{+f, +vs}:
      h
    case Fl.Val.exp{+f, +vs}:
      h
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{+a, +b}:
      h

def more.lv(l: Ps.Lv, -c: Cd.Code, -d: Cd.Code, -kd: List<&2, Cd.Def>, -hls: List<&2, Ps.Lv>, -ls: List<&2, Ps.Lv>, -g: Bool, f: NoConst(l) -> Sized(hls), hs: Sized(ls), h: K.More(Some{Re.Lv.sh(l)}, K.Kd(c, kd, Re.Lvs.shs(hls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g))) ->
  More.of(l, Fit(c, kd, hls, g), Fit(d, kd, ls, g)):
  match l:
    case Ps.Lv.con{_, _, _}:
      (f(Unit{}), h)
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      (hs, h)
    case Ps.Lv.list{Fl.Atom.loc{_}, _}:
      (h1, h2) = h
      ((f(Unit{}), h1), (hs, h2))
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      h
    case Ps.Lv.term{Fl.Atom.imm{v}}:
      imm.more(v, K.Kd(c, kd, Re.Lvs.shs(hls), g), K.Kd(d, kd, Re.Lvs.shs(ls), g), h)

# LEMMA: the codes of Code.more
def test.fit(+a: Cd.Atom, -c: Cd.Code, -d: Cd.Code, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, -g: Bool, h: Fit(Cd.Code.more{a, c, d}, kd, ls, g)) -> More.of(Ps.Atom.lv(ls, a), Fit(c, kd, Ps.Atom.fill(ls, a), g), Fit(d, kd, ls, g)):
  (+hs, k) = h
  more.lv(Ps.Atom.lv(ls, a), c, d, kd, Ps.Atom.fill(ls, a), ls, g, n => fill.sized(a, ls, hs, n), hs,
    (%Equal.sym(List<&2, K.Sh>, Re.Lvs.shs(Ps.Atom.fill(ls, a)), K.Atom.fill(Re.Lvs.shs(ls), a), fill.atom(a, ls)) : K.More(Some{Re.Lv.sh(Ps.Atom.lv(ls, a))}, K.Kd(c, kd, _, g), K.Kd(d, kd, Re.Lvs.shs(ls), g));
      to.lv(K.Atom.sh(a, kd, Re.Lvs.shs(ls)), a, ls, kd, m => K.More(m, K.Kd(c, kd, K.Atom.fill(Re.Lvs.shs(ls), a), g), K.Kd(d, kd, Re.Lvs.shs(ls), g)), {==}, x => x, k)))
