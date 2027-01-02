# Drive: numbers and Bools that are stored as such
# ================================================
#
# An operation on numbers needs its operands stored as numbers, and a constructor is
# stored as a number only when its fields are. The optimizer knows it of a constant, of a
# name with the sort of a number, and of a Bool that a test picked.

import Base
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_pack.bend as P
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_ops.bend as Os
import ../../../Shared/proofs/split.bend as By

# The atom of a symbol
# --------------------

def Got.list(g: Dr.Got) -> List<&2, Fl.Atom>:
  match g:
    case Dr.Got.ok{as}:
      as
    case _:
      Nil{}

def Got.is_ok(g: Dr.Got) -> Bool:
  match g:
    case Dr.Got.ok{_}:
      True{}
    case _:
      False{}

def got.inj(-as: List<&2, Fl.Atom>, -bs: List<&2, Fl.Atom>, e: {Dr.Got.ok{as} == Dr.Got.ok{bs} : Dr.Got}) -> {as == bs : List<&2, Fl.Atom>}:
  Equal.cong(Dr.Got, List<&2, Fl.Atom>, g => Got.list(g), Dr.Got.ok{as}, Dr.Got.ok{bs}, e)

def got.no(-G: Type, -g: Dr.Got, -as: List<&2, Fl.Atom>, n: {Got.is_ok(g) == False{} : Bool}, e: {g == Dr.Got.ok{as} : Dr.Got}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Got.is_ok(g), True{}, Equal.sym(Bool, Got.is_ok(g), False{}, n), Equal.cong(Dr.Got, Bool, h => Got.is_ok(h), g, Dr.Got.ok{as}, e)))

def head(as: List<&2, Fl.Atom>, a: Fl.Atom) -> Fl.Atom:
  match as:
    case Con{b, _}:
      b
    case Nil{}:
      a

def one.inj(+a: Fl.Atom, -b: Fl.Atom, e: {Dr.Got.ok{[a]} == Dr.Got.ok{[b]} : Dr.Got}) -> {a == b : Fl.Atom}:
  Equal.cong(List<&2, Fl.Atom>, Fl.Atom, as => head(as, a), [a], [b], got.inj([a], [b], e))

# the atoms as are that of the look l, and then those of m
def Split(-l: Dr.Look, -m: Dr.Got, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, a => Sigma<&2, &2, List<&2, Fl.Atom>, bs => R.P3({as == Con{a, bs} : List<&2, Fl.Atom>}, {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, {m == Dr.Got.ok{bs} : Dr.Got})>>

def split.got(m: Dr.Got, -l: Dr.Look, +a: Fl.Atom, -as: List<&2, Fl.Atom>, r: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, e: {Dr.Got.append([a], m) == Dr.Got.ok{as} : Dr.Got}) -> Split(l, m, as):
  match m:
    case Dr.Got.ok{+bs}:
      (a, (bs, (Equal.sym(List<&2, Fl.Atom>, Con{a, bs}, as, got.inj(Con{a, bs}, as, e)), (r, {==}))))
    case Dr.Got.miss{+i}:
      got.no(Split(l, m, as), m, as, {==}, e)
    case Dr.Got.no{}:
      got.no(Split(l, m, as), m, as, {==}, e)

def split.of(l: Dr.Look, +m: Dr.Got, -as: List<&2, Fl.Atom>, e: {Dr.Got.then(Dr.Look.atom(l), u => m) == Dr.Got.ok{as} : Dr.Got}) -> Split(l, m, as):
  match l:
    case Dr.Look.con{+a, +b}:
      got.no(Split(l, m, as), Dr.Got.no{}, as, {==}, e)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, +nd, +so, +up}}:
      split.got(m, l, a, as, {==}, e)
    case Dr.Look.nam{+i, Dr.Ent{None{}, +nd, +so, +up}}:
      got.no(Split(l, m, as), Dr.Got.miss{i}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.nil{}}:
      got.no(Split(l, m, as), Dr.Got.no{}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.lab{+b0}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.lab{b0}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.rfl{}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.opq{}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.opq{}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.tup{+b0, +b1, +b2}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.tup{b0, b1, b2}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.ctor{+b0, +b1}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.ctor{b0, b1}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.nat{+b0}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.nat{b0}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.u32{+b0}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.u32{b0}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.word{+b0, +b1}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.word{b0, b1}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.odd{+b0}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.odd{b0}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.fun{+b0, +b1}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.fun{b0, b1}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.exp{+b0, +b1}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.exp{b0, b1}}, as, {==}, e)
    case Dr.Look.imm{Fl.Val.con{+b0, +b1}}:
      split.got(m, l, Fl.Atom.imm{Fl.Val.con{b0, b1}}, as, {==}, e)

def atoms.split(+s: Dr.Sym, +rest: List<&2, Dr.Sym>, +t: Dr.Tab, -as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, Con{s, rest}) == Dr.Got.ok{as} : Dr.Got}) -> Split(Dr.Tab.look(t, s), Dr.Tab.atoms(t, rest), as):
  split.of(Dr.Tab.look(t, s), Dr.Tab.atoms(t, rest), as, e)

# Numbers
# -------

# the number z is y, and it is at the atom a
def Stored(-a: Fl.Atom, -env: Fl.Val, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Nt.Number, z => R.P2({y == D.K.num(z) : Cd.Val}, Os.Num.at(a, env, z))>

def imm.stored(+z: Nt.Number, -a: Fl.Atom, -env: Fl.Val, -y: Cd.Val, h: R.Is(Some{D.K.num(z)}, y), e: {Dr.Got.ok{[Fl.Atom.imm{Fl.Number.val(z)}]} == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  (z, (Equal.sym(Cd.Val, D.K.num(z), y, K.some.inj(Cd.Val, D.K.num(z), y, h)), (%one.inj(Fl.Atom.imm{Fl.Number.val(z)}, a, e) : Os.Num.at(_, env, z); {==})))

def look.stored(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), b: R.True(Dr.Look.is_num(l)), -a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  match l:
    case Dr.Look.con{_, _}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{Some{+c}, _, Dr.Sort.num{_}, _}}:
      match h:
        case (_, (_, (_, (_, (_, ((+z, (ey, (_, (st, _)))), _)))))):
          (z, (ey, (%one.inj(c, a, e) : Os.Num.at(_, env, z); st)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, _, Dr.Sort.num{_}, _}}:
      got.no(Stored(a, env, y), Dr.Got.miss{i}, [a], {==}, e)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.any{}, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.free{}, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.data{}, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.nat{+n}}:
      imm.stored(Nt.Number.nat{n}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.u32{+n}}:
      imm.stored(Nt.Number.u32{n}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.word{+n, +w}}:
      imm.stored(Nt.Number.word{n, w}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.lab{_}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.opq{}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.odd{_}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.nil{}}:
      K.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      K.ff(Stored(a, env, y), b)

# Bools
# -----

# the Bool c is y, and it is at the atom a
def Bit.at(-a: Fl.Atom, -env: Fl.Val, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Bool, c => R.P2({y == D.K.bool(c) : Cd.Val}, {Fl.Atom.val(env, a) == Some{Fl.Val.bool(c)} : Maybe<&2, Fl.Val>})>

# a constant that is a Bool
def bit.val(v: Fl.Val, b: R.True(Dr.Val.is_bool(v))) -> Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>:
  match v:
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      By.maybe.of(Bool, Pg.Program.unbit(k), m => @b3: R.True(Maybe.is_some(&2, Bool, m)) -> Sigma<&2, &2, Bool, c2 => {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.bool(c2) : Fl.Val}>, e => b3 => K.ff(Sigma<&2, &2, Bool, c2 => {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.bool(c2) : Fl.Val}>, b3), +c2 => e => b3 => (c2, Equal.cong(List<&2, Word(8n)>, Fl.Val, j => Fl.Val.ctor{j, Fl.Val.nil{}}, k, Nt.Name.bool(c2), P.unbit.name(k, c2, e))))(b)
    case Fl.Val.ctor{+k, Fl.Val.lab{+b0}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.tup{+b0, +b1, +b2}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+b0, +b1}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.nat{+b0}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.u32{+b0}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.word{+b0, +b1}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.odd{+b0}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.fun{+b0, +b1}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.exp{+b0, +b1}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.con{+b0, +b1}}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.lab{+b0}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.rfl{}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.opq{}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.tup{+b0, +b1, +b2}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.nat{+b0}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.u32{+b0}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.word{+b0, +b1}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.odd{+b0}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.fun{+b0, +b1}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.exp{+b0, +b1}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.nil{}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.con{+b0, +b1}:
      K.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)

# what is at the atom a is the Bool that y stands for
def bit.at(+a: Fl.Atom, +E: D.Env, +env: Fl.Val, +y: Cd.Val, +v: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}, d: R.Is(D.Vals.den(Fl.Atom.val(env, a), E), y), b: Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>) -> Bit.at(a, env, y):
  match b:
    case (+c, +g):
      +e2 = {(%g : {Fl.Atom.val(env, a) == Some{_} : Maybe<&2, Fl.Val>}; e) : {Fl.Atom.val(env, a) == Some{Fl.Val.bool(c)} : Maybe<&2, Fl.Val>}}
      (c, (N.is.same(D.Vals.den(Fl.Atom.val(env, a), E), y, D.K.bool(c), d, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Val.bool(c)}, e2) : R.Is(D.Vals.den(_, E), D.K.bool(c)); {==})), e2))

def imm.atom(v: Fl.Val, -a: Fl.Atom, e: {Dr.Look.atom(Dr.Look.imm{v}) == Dr.Got.ok{[a]} : Dr.Got}) -> {Fl.Atom.imm{v} == a : Fl.Atom}:
  match v:
    case Fl.Val.nil{}:
      got.no({Fl.Atom.imm{v} == a : Fl.Atom}, Dr.Got.no{}, [a], {==}, e)
    case Fl.Val.lab{+b0}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.rfl{}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.opq{}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.tup{+b0, +b1, +b2}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.ctor{+b0, +b1}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.nat{+b0}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.u32{+b0}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.word{+b0, +b1}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.odd{+b0}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.fun{+b0, +b1}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.exp{+b0, +b1}:
      one.inj(Fl.Atom.imm{v}, a, e)
    case Fl.Val.con{+b0, +b1}:
      one.inj(Fl.Atom.imm{v}, a, e)

def look.bool(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), +b: R.True(Dr.Look.is_bool(l)), +a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, d: R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y)) -> Bit.at(a, env, y):
  match l:
    case Dr.Look.imm{+v}:
      bit.at(a, R.Cx.env(x), env, y, v, (%imm.atom(v, a, e) : {Fl.Atom.val(env, _) == Some{v} : Maybe<&2, Fl.Val>}; {==}), d, bit.val(v, b))
    case Dr.Look.con{_, _}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{Some{+c}, Dr.Node.pick{_, _, _, Dr.Sym.imm{+u}, Dr.Sym.imm{+w}}, _, _}}:
      match h:
        case (_, (_, (_, (_, (_, (_, (_, (+c0, pe)))))))):
          bit.at(a, R.Cx.env(x), env, y, R.Val.pick(c0, u, w), (%one.inj(c, a, e) : {Fl.Atom.val(env, _) == Some{R.Val.pick(c0, u, w)} : Maybe<&2, Fl.Val>}; pe), d, By.bool(c0, c2 => Sigma<&2, &2, Bool, d2 => {R.Val.pick(c2, u, w) == Fl.Val.bool(d2) : Fl.Val}>, bit.val(u, K.and.l(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b)), bit.val(w, K.and.r(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b))))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.imm{_}}, _, _}}:
      got.no(Bit.at(a, env, y), Dr.Got.miss{i}, [a], {==}, e)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.nam{_}}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.con{_, _}}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.nam{_}, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.con{_, _}, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.any{}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.row{_}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.ctor{_, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.norm{_}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.view{_, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.rest{_, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.open{_}, _, _}}:
      K.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}}:
      K.ff(Bit.at(a, env, y), b)

def is_num(so: Dr.Sort) -> Bool:
  match so:
    case Dr.Sort.num{_}:
      True{}
    case _:
      False{}

def sort.no(-G: Type, +so: Dr.Sort, -t: Nt.Num, n: {is_num(so) == False{} : Bool}, h: {so == Dr.Sort.num{t} : Dr.Sort}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, is_num(so), True{}, Equal.sym(Bool, is_num(so), False{}, n), Equal.cong(Dr.Sort, Bool, a => is_num(a), so, Dr.Sort.num{t}, h)))

# what the sort of a Word says of its fields
def Word.fields(-bit: Bool, -so: Dr.Sort) -> Data:
  Sigma<&2, &2, Nat, n => R.P3({bit == True{} : Bool}, {so == Dr.Sort.num{Nt.Num.word{n}} : Dr.Sort}, {Nat.is_lt(n, 32n) == True{} : Bool})>

def u32.fields(so: Dr.Sort, +t: Nt.Num, b: R.True(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.u32(so)))) -> {so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}:
  match so:
    case Dr.Sort.num{Nt.Num.word{32n}}:
      {==}
    case Dr.Sort.num{Nt.Num.word{0n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{1n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{2n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{3n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{4n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{5n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{6n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{7n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{8n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{9n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{10n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{11n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{12n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{13n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{14n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{15n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{16n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{17n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{18n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{19n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{20n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{21n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{22n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{23n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{24n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{25n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{26n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{27n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{28n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{29n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{30n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{31n}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{33n+(+n)}}:
      K.ff({Dr.Sort.num{Nt.Num.word{33n+n}} == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.nat{}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.u32{}}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.any{}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.free{}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.data{}:
      K.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)

# the value of a symbol is at its atom
def look.den(+l: Dr.Look, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), +a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}) -> R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y):
  {\{Tuple: +u => \{Tuple: e2 => \{Tuple: d => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e2) : R.Is(D.Vals.den(_, R.Cx.env(x)), y); d); \{}}; \{}}; \{}} : @h2: Tn.At(a, x, env, y) -> R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y)}((%e : Tn.One(_, x, env, r, y); Tn.look.one(l, s, x, env, r, y, h)))

# the symbols ss of a row of one or two fields have these atoms and values
def Pair.at(-l: Dr.Look, -k: Dr.Look, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, a => Sigma<&2, &2, Fl.Atom, c => R.P3({as == [a, c] : List<&2, Fl.Atom>}, {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, {Dr.Look.atom(k) == Dr.Got.ok{[c]} : Dr.Got})>>

# the atoms of one symbol
def one.at(+p: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [p]) == Dr.Got.ok{as} : Dr.Got}) -> Sigma<&2, &2, Fl.Atom, c => R.P2({as == [c] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c]} : Dr.Got})>:
  {\{Tuple: +c2 => \{Tuple: +cs => \{Tuple: e2 => \{Tuple: lc => m2 => (c2, (Equal.trans(List<&2, Fl.Atom>, as, Con{c2, cs}, [c2], e2, Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, q => Con{c2, q}, cs, Nil{}, Equal.sym(List<&2, Fl.Atom>, Nil{}, cs, got.inj(Nil{}, cs, Equal.trans(Dr.Got, Dr.Got.ok{Nil{}}, Dr.Tab.atoms(t, Nil{}), Dr.Got.ok{cs}, Equal.sym(Dr.Got, Dr.Tab.atoms(t, Nil{}), Dr.Got.ok{Nil{}}, {==}), m2))))), lc)); \{}}; \{}}; \{}}; \{}} : @h2: Split(Dr.Tab.look(t, p), Dr.Tab.atoms(t, Nil{}), as) -> Sigma<&2, &2, Fl.Atom, c3 => R.P2({as == [c3] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c3]} : Dr.Got})>}(atoms.split(p, Nil{}, t, as, e))

def two.at(+b: Dr.Sym, +p: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [b, p]) == Dr.Got.ok{as} : Dr.Got}) -> Pair.at(Dr.Tab.look(t, b), Dr.Tab.look(t, p), as):
  {\{Tuple: +a => \{Tuple: +bs => \{Tuple: e3 => \{Tuple: la => m => {\{Tuple: +c => \{Tuple: e2 => lc => (a, (c, (Equal.trans(List<&2, Fl.Atom>, as, Con{a, bs}, [a, c], e3, Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, q => Con{a, q}, bs, [c], e2)), (la, lc)))); \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Atom, c2 => R.P2({bs == [c2] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c2]} : Dr.Got})> -> Pair.at(Dr.Tab.look(t, b), Dr.Tab.look(t, p), as)}(one.at(p, t, bs, m)); \{}}; \{}}; \{}}; \{}} : @h3: Split(Dr.Tab.look(t, b), Dr.Tab.atoms(t, [p]), as) -> Pair.at(Dr.Tab.look(t, b), Dr.Tab.look(t, p), as)}(atoms.split(b, [p], t, as, e))

# a number that is stored, of the kind that a sort says
def Kept(-c: Fl.Atom, -env: Fl.Val, -y: Cd.Val, -t: Nt.Num) -> Data:
  Sigma<&2, &2, Nt.Number, z => R.P3({y == D.K.num(z) : Cd.Val}, Os.Num.at(c, env, z), Vn.Of(z, t))>

def look.kept(+l: Dr.Look, +t: Nt.Num, +e: {Dr.Look.sort(l) == Dr.Sort.num{t} : Dr.Sort}, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), +y: Cd.Val, +h: T.Look.is(l, s, x, env, r, y), -c: Fl.Atom, a: {Dr.Look.atom(l) == Dr.Got.ok{[c]} : Dr.Got}) -> Kept(c, env, y, t):
  {\{Tuple: +z => \{Tuple: +e3 => s2 => \{Tuple: +z2 => \{Tuple: e2 => k => (z, (e3, (s2, (%Equal.sym(Nt.Number, z, z2, V.num.one(z, z2, Equal.trans(Cd.Val, D.K.num(z), y, D.K.num(z2), Equal.sym(Cd.Val, y, D.K.num(z), e3), e2))) : Vn.Of(_, t); k)))); \{}}; \{}}; \{}}; \{}} : @h4: Stored(c, env, y) -> @g2: S.Says(Dr.Sort.num{t}, y) -> Kept(c, env, y, t)}(look.stored(l, s, x, env, r, y, h, {\{Dr.Look.imm: +v => h3 => By.maybe(Nt.Number, Fl.Val.number(v), m => @h2: {Dr.Val.sort(m) == Dr.Sort.num{t} : Dr.Sort} -> R.True(Maybe.is_some(&2, Nt.Number, m)), h2 => sort.no(R.True(False{}), Dr.Sort.any{}, t, {==}, h2), _ => h2 => {==})(h3); \{Dr.Look.con: _ => _ => h3 => sort.no(R.True(False{}), Dr.Sort.any{}, t, {==}, h3); \{Dr.Look.nam: _ => \{Dr.Ent: _ => _ => \{Dr.Sort.num: _ => _ => h3 => {==}; \{Dr.Sort.any: _ => h3 => sort.no(R.True(False{}), Dr.Sort.any{}, t, {==}, h3); \{Dr.Sort.free: _ => h3 => sort.no(R.True(False{}), Dr.Sort.free{}, t, {==}, h3); \{Dr.Sort.data: _ => h3 => sort.no(R.True(False{}), Dr.Sort.data{}, t, {==}, h3); \{}}}}}; \{}}; \{}}}} : @l2: Dr.Look -> @h3: {Dr.Look.sort(l2) == Dr.Sort.num{t} : Dr.Sort} -> R.True(Dr.Look.is_num(l2))}(l, e), c, a), (%e : S.Says(_, y); S.look.kind(l, s, x, env, r, y, h)))

# Succ of one field is a Nat, or no number for sure
def is_nat_one(t: Nt.Num, ss: List<&2, Dr.Sym>) -> Bool:
  match t ss:
    case Nt.Num.nat{} Con{_, Nil{}}:
      True{}
    case _ _:
      False{}

def succ.not(so: Dr.Sort, t: Nt.Num, -G: Type, +p: Dr.Sym, n: {is_nat_one(t, [p]) == False{} : Bool}, b: R.True(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.nat(so)))) -> G:
  match so t:
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.nat{}:
      K.ft(G, n)
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.u32{}:
      K.ff(G, b)
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.word{_}:
      K.ff(G, b)
    case Dr.Sort.num{Nt.Num.u32{}} _:
      K.ff(G, b)
    case Dr.Sort.num{Nt.Num.word{_}} _:
      K.ff(G, b)
    case Dr.Sort.any{} _:
      K.ff(G, b)
    case Dr.Sort.free{} _:
      K.ff(G, b)
    case Dr.Sort.data{} _:
      K.ff(G, b)

def succ.look(l: Dr.Look, +t: Nt.Num, -G: Type, +p: Dr.Sym, n: {is_nat_one(t, [p]) == False{} : Bool}, b: R.True(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.succ(l)))) -> G:
  match l:
    case Dr.Look.imm{_}:
      K.ff(G, b)
    case Dr.Look.con{_, _}:
      succ.not(Dr.Sort.any{}, t, G, p, n, b)
    case Dr.Look.nam{_, Dr.Ent{_, _, +so, _}}:
      succ.not(so, t, G, p, n, b)

# a constructor of the label s that is a number for sure is stored as one
def ctor.stores(s: Nt.Special, ss: List<&2, Dr.Sym>, +t0: Nt.Num, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(s, k), n: {is_nat_one(t0, ss) == False{} : Bool}, -ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), ys),
  +as: List<&2, Fl.Atom>, +ea: {Dr.Tab.atoms(t, ss) == Dr.Got.ok{as} : Dr.Got}, +vs: Fl.Val, +ev: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, +b: R.True(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(s, ss, t)))) -> O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)):
  match s ss:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      succ.look(Dr.Tab.look(t, p), t0, O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), p, n, b)
    case Nt.Special.wcon{} Con{+a, Con{+p, Nil{}}}:
      %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wcon(), e) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(_, ys), Fl.Val.pack(_, vs))
      S.two.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, p), zs => O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), zs), Fl.Val.pack(Pg.Program.name.wcon(), vs)), ys, d,
        +y => +ha => +y2 => hp => {\{Tuple: +a2 => \{Tuple: +c => \{Tuple: e5 => \{Tuple: +la => lk => \{Tuple: +n3 => \{Tuple: ib => \{Tuple: sk => small2 => {\{Tuple: +d2 => \{Tuple: e1 => e22 => \{Tuple: +z => \{Tuple: e3 => \{Tuple: e4 => g => (%K.some.inj(Fl.Val, Fl.Val.con{Fl.Val.bool(d2), Fl.Val.con{Fl.Number.val(z), Fl.Val.nil{}}}, vs, (%e22 : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Some{Fl.Number.val(z)}, Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>}; (%e4 : {Fl.Atom.vals.con(Fl.Atom.val(env, a2), Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>}; (%e5 : {Fl.Atom.vals(env, _) == Some{vs} : Maybe<&2, Fl.Val>}; ev)))) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(y2)}), Fl.Val.pack(Pg.Program.name.wcon(), _)); %Equal.sym(Cd.Val, y, D.K.bool(d2), e1) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(y2)}), Fl.Val.pack(Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(d2), Fl.Val.con{Fl.Number.val(z), Fl.Val.nil{}}})); %Equal.sym(Cd.Val, y2, D.K.num(z), e3) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(d2), D.K.one(_)}), Fl.Val.pack(Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(d2), Fl.Val.con{Fl.Number.val(z), Fl.Val.nil{}}})); Vn.word.use(n3, z, g, z2 => O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{D.K.bool(d2), D.K.one(D.K.num(z2))}), Fl.Val.pack(Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(d2), Fl.Val.con{Fl.Number.val(z2), Fl.Val.nil{}}})), +w => (Nt.Number.word{1n+n3, WCon{d2, w}}, ({==}, (%Equal.sym(Bool, Nat.is_lt(n3, 32n), True{}, small2) : {Fl.Pack.con(_, Nt.Name.bool(d2), n3, w, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(d2), Fl.Val.con{Fl.Val.word{n3, w}, Fl.Val.nil{}}}) == Fl.Val.word{1n+n3, WCon{d2, w}} : Fl.Val}; By.bool(d2, c2 => {Fl.Pack.con(True{}, Nt.Name.bool(c2), n3, w, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c2), Fl.Val.con{Fl.Val.word{n3, w}, Fl.Val.nil{}}}) == Fl.Val.word{1n+n3, WCon{c2, w}} : Fl.Val}, {==}, {==})))))); \{}}; \{}}; \{}}; \{}}; \{}} : @b22: Bit.at(a2, env, y) -> @k2: Kept(c, env, y2, Nt.Num.word{n3}) -> O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(y2)}), Fl.Val.pack(Pg.Program.name.wcon(), vs))}(look.bool(Dr.Tab.look(t, a), a, x, env, r, y, Tn.look(a, t, x, env, r, h, y, ha), ib, a2, la, look.den(Dr.Tab.look(t, a), a, x, env, r, y, Tn.look(a, t, x, env, r, h, y, ha), a2, la)), look.kept(Dr.Tab.look(t, p), Nt.Num.word{n3}, sk, p, x, env, r, y2, Tn.look(p, t, x, env, r, h, y2, hp), c, lk)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q2: Pair.at(Dr.Tab.look(t, a), Dr.Tab.look(t, p), as) -> @f2: Word.fields(Dr.Look.is_bool(Dr.Tab.look(t, a)), Dr.Look.sort(Dr.Tab.look(t, p))) -> O.Stores(Dr.Sort.num{t0}, D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{y, D.K.one(y2)}), Fl.Val.pack(Pg.Program.name.wcon(), vs))}(two.at(a, p, t, as, ea), {\{True: \{Dr.Sort.num: \{Nt.Num.word: +n2 => b3 => By.bool.of(Nat.is_lt(n2, 32n), small => @b2: R.True(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Sort.when(small, Dr.Sort.num{Nt.Num.word{1n+n2}}))) -> Word.fields(True{}, Dr.Sort.num{Nt.Num.word{n2}}), e2 => b2 => (n2, ({==}, ({==}, e2))), e2 => b2 => K.ff(Word.fields(True{}, Dr.Sort.num{Nt.Num.word{n2}}), b2))(b3); \{Nt.Num.nat: b3 => K.ff(Word.fields(True{}, Dr.Sort.num{Nt.Num.nat{}}), b3); \{Nt.Num.u32: b3 => K.ff(Word.fields(True{}, Dr.Sort.num{Nt.Num.u32{}}), b3); \{}}}}; \{Dr.Sort.any: b3 => K.ff(Word.fields(True{}, Dr.Sort.any{}), b3); \{Dr.Sort.free: b3 => K.ff(Word.fields(True{}, Dr.Sort.free{}), b3); \{Dr.Sort.data: b3 => K.ff(Word.fields(True{}, Dr.Sort.data{}), b3); \{}}}}}; \{False: +so0 => b3 => K.ff(Word.fields(False{}, so0), b3); \{}}} : @bit2: Bool -> @so2: Dr.Sort -> @b3: R.True(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort.word(bit2, so2))) -> Word.fields(bit2, so2)}(Dr.Look.is_bool(Dr.Tab.look(t, a)), Dr.Look.sort(Dr.Tab.look(t, p)), b)))
    case Nt.Special.u32{} Con{+p, Nil{}}:
      %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.u32(), e) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(_, ys), Fl.Val.pack(_, vs))
      S.one.use(D.Sym.den(R.Cx.defs(x), r, p), zs => O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), zs), Fl.Val.pack(Nt.Name.u32(), vs)), ys, d,
        +y => hp => {\{Tuple: +c3 => \{Tuple: e6 => lk2 => {\{Tuple: +z3 => \{Tuple: e32 => \{Tuple: e42 => g2 => (%K.some.inj(Fl.Val, Fl.Val.con{Fl.Number.val(z3), Fl.Val.nil{}}, vs, (%e42 : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{vs} : Maybe<&2, Fl.Val>}; (%e6 : {Fl.Atom.vals(env, _) == Some{vs} : Maybe<&2, Fl.Val>}; ev))) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), D.K.one(y)), Fl.Val.pack(Nt.Name.u32(), _)); %Equal.sym(Cd.Val, y, D.K.num(z3), e32) : O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), D.K.one(_)), Fl.Val.pack(Nt.Name.u32(), Fl.Val.con{Fl.Number.val(z3), Fl.Val.nil{}})); Vn.word.use(32n, z3, g2, z22 => O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), D.K.one(D.K.num(z22))), Fl.Val.pack(Nt.Name.u32(), Fl.Val.con{Fl.Number.val(z22), Fl.Val.nil{}})), w2 => (Nt.Number.u32{U32{w2}}, ({==}, {==})))); \{}}; \{}}; \{}} : @k22: Kept(c3, env, y, Nt.Num.word{32n}) -> O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), D.K.one(y)), Fl.Val.pack(Nt.Name.u32(), vs))}(look.kept(Dr.Tab.look(t, p), Nt.Num.word{32n}, u32.fields(Dr.Look.sort(Dr.Tab.look(t, p)), t0, b), p, x, env, r, y, Tn.look(p, t, x, env, r, h, y, hp), c3, lk2)); \{}}; \{}} : @q3: Sigma<&2, &2, Fl.Atom, c4 => R.P2({as == [c4] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c4]} : Dr.Got})> -> O.Stores(Dr.Sort.num{t0}, D.K.ctor(Nt.Name.u32(), D.K.one(y)), Fl.Val.pack(Nt.Name.u32(), vs))}(one.at(p, t, as, ea)))
    case Nt.Special.succ{} Nil{}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.wcon{} Nil{}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.wcon{} Con{_, Nil{}}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.u32{} Nil{}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.zero{} _:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.wnil{} _:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)
    case Nt.Special.none{} _:
      K.ff(O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), b)

# the atoms of four symbols
def Four.at(-a: Dr.Look, -b: Dr.Look, -c: Dr.Look, -d: Dr.Look, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, p => Sigma<&2, &2, Fl.Atom, q => Sigma<&2, &2, Fl.Atom, u => Sigma<&2, &2, Fl.Atom, v =>
    R.P5({as == [p, q, u, v] : List<&2, Fl.Atom>}, {Dr.Look.atom(a) == Dr.Got.ok{[p]} : Dr.Got}, {Dr.Look.atom(b) == Dr.Got.ok{[q]} : Dr.Got}, {Dr.Look.atom(c) == Dr.Got.ok{[u]} : Dr.Got}, {Dr.Look.atom(d) == Dr.Got.ok{[v]} : Dr.Got})>>>>

def four.at(+a: Dr.Sym, +b: Dr.Sym, +c: Dr.Sym, +d: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [a, b, c, d]) == Dr.Got.ok{as} : Dr.Got}) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as):
  {\{Tuple: +p => \{Tuple: +bs => \{Tuple: e3 => \{Tuple: la => m => {\{Tuple: +q => \{Tuple: +cs => \{Tuple: e2 => \{Tuple: lb => m2 => {\{Tuple: +u => \{Tuple: +v => \{Tuple: e22 => \{Tuple: lc => ld => (p, (q, (u, (v, (Equal.trans(List<&2, Fl.Atom>, as, Con{p, Con{q, cs}}, [p, q, u, v], Equal.trans(List<&2, Fl.Atom>, as, Con{p, bs}, Con{p, Con{q, cs}}, e3, Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, z => Con{p, z}, bs, Con{q, cs}, e2)), Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, z2 => Con{p, Con{q, z2}}, cs, [u, v], e22)), (la, (lb, (lc, ld)))))))); \{}}; \{}}; \{}}; \{}} : @h2: Pair.at(Dr.Tab.look(t, c), Dr.Tab.look(t, d), cs) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(two.at(c, d, t, cs, m2)); \{}}; \{}}; \{}}; \{}} : @h3: Split(Dr.Tab.look(t, b), Dr.Tab.atoms(t, [c, d]), bs) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(atoms.split(b, [c, d], t, bs, m)); \{}}; \{}}; \{}}; \{}} : @h4: Split(Dr.Tab.look(t, a), Dr.Tab.atoms(t, [b, c, d]), as) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(atoms.split(a, [b, c, d], t, as, e))

# the stored number is the one that the symbol is known to be
def num.same(+z: Nt.Number, -a: Fl.Atom, -env: Fl.Val, -y: Cd.Val, e: {y == D.K.num(z) : Cd.Val}, h: Stored(a, env, y)) -> Os.Num.at(a, env, z):
  match h:
    case (+z2, (e2, s)):
      %V.num.one(z2, z, Equal.trans(Cd.Val, D.K.num(z2), y, D.K.num(z), Equal.sym(Cd.Val, y, D.K.num(z2), e2), e)) : Os.Num.at(a, env, _)
      s

# the symbol s, a number that is y, is stored at its atom
def sym.stored(+s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), y), b: R.True(Dr.Look.is_num(Dr.Tab.look(t, s))), -a: Fl.Atom, l: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  look.stored(Dr.Tab.look(t, s), s, x, env, r, y, Tn.look(s, t, x, env, r, h, y, d), b, a, l)
