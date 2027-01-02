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
import ./val_num.bend as Vn
import ./val_pack.bend as P
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_ops.bend as Os
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# The atom of a symbol
# --------------------

def Stores.num(t0: Nt.Num, -k: List<&2, Word(8n)>, -ys: Cd.Val, -vs: Fl.Val) -> Data:
  O.Stores(Dr.Sort.num{t0}, D.K.ctor(k, ys), Fl.Val.pack(k, vs))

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
  %e : {Got.list(Dr.Got.ok{as}) == Got.list(_) : List<&2, Fl.Atom>}
  {==}

def got.no(-G: Type, -g: Dr.Got, -as: List<&2, Fl.Atom>, n: K1.No(Got.is_ok(g)), e: {g == Dr.Got.ok{as} : Dr.Got}) -> G:
  K1.ff(G, (%n : {_ == True{} : Bool}; %e : {Got.is_ok(g) == Got.is_ok(_) : Bool}; {==}))

def head(as: List<&2, Fl.Atom>, a: Fl.Atom) -> Fl.Atom:
  match as:
    case Con{b, _}:
      b
    case Nil{}:
      a

def one.inj(+a: Fl.Atom, -b: Fl.Atom, e: {Dr.Got.ok{[a]} == Dr.Got.ok{[b]} : Dr.Got}) -> {a == b : Fl.Atom}:
  %got.inj([a], [b], e) : {head([a], a) == head(_, a) : Fl.Atom}
  {==}

# the atoms as are that of the look l, and then those of m
def Split(-l: Dr.Look, -m: Dr.Got, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, a => Sigma<&2, &2, List<&2, Fl.Atom>, bs => K1.P3({as == Con{a, bs} : List<&2, Fl.Atom>}, {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, {m == Dr.Got.ok{bs} : Dr.Got})>>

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
  Sigma<&2, &2, Nt.Number, z => K1.P2({y == D.K.num(z) : Cd.Val}, Os.Num.at(a, env, z))>

def imm.stored(+z: Nt.Number, -a: Fl.Atom, -env: Fl.Val, -y: Cd.Val, h: R.Is(Some{D.K.num(z)}, y), e: {Dr.Got.ok{[Fl.Atom.imm{Fl.Number.val(z)}]} == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  (z, (Equal.sym(Cd.Val, D.K.num(z), y, K1.some.inj(Cd.Val, D.K.num(z), y, h)), (%one.inj(Fl.Atom.imm{Fl.Number.val(z)}, a, e) : Os.Num.at(_, env, z); {==})))

def look.stored(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), b: K1.Yes(Dr.Look.is_num(l)), -a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  match l:
    case Dr.Look.con{_, _}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{Some{+c}, _, Dr.Sort.num{_}, _}}:
      match h:
        case (_, (_, (_, (_, (_, ((+z, (ey, (_, (st, _)))), _)))))):
          (z, (ey, (%one.inj(c, a, e) : Os.Num.at(_, env, z); st)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, _, Dr.Sort.num{_}, _}}:
      got.no(Stored(a, env, y), Dr.Got.miss{i}, [a], {==}, e)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.any{}, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.free{}, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, _, Dr.Sort.data{}, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.nat{+n}}:
      imm.stored(Nt.Number.nat{n}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.u32{+n}}:
      imm.stored(Nt.Number.u32{n}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.word{+n, +w}}:
      imm.stored(Nt.Number.word{n, w}, a, env, y, h, e)
    case Dr.Look.imm{Fl.Val.lab{_}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.opq{}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.odd{_}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.nil{}}:
      K1.ff(Stored(a, env, y), b)
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      K1.ff(Stored(a, env, y), b)

# Bools
# -----

# the Bool c is y, and it is at the atom a
def Bit.at(-a: Fl.Atom, -env: Fl.Val, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Bool, c => K1.P2({y == D.K.bool(c) : Cd.Val}, {Fl.Atom.val(env, a) == Some{Fl.Val.bool(c)} : Maybe<&2, Fl.Val>})>

# a constant that is a Bool
def bit.val(v: Fl.Val, b: K1.Yes(Dr.Val.is_bool(v))) -> Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>:
  match v:
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      By.maybe.of(Bool, Pg.Program.unbit(k), m => @b3: K1.Yes(Maybe.is_some(&2, Bool, m)) -> Sigma<&2, &2, Bool, c2 => {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.bool(c2) : Fl.Val}>, e => b3 => K1.ff(Sigma<&2, &2, Bool, c2 => {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.bool(c2) : Fl.Val}>, b3), +c2 => e => b3 => (c2, (%P.unbit.name(k, c2, e) : {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{_, Fl.Val.nil{}} : Fl.Val}; {==})))(b)
    case Fl.Val.ctor{+k, Fl.Val.lab{+b0}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.tup{+b0, +b1, +b2}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+b0, +b1}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.nat{+b0}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.u32{+b0}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.word{+b0, +b1}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.odd{+b0}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.fun{+b0, +b1}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.exp{+b0, +b1}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.ctor{+k, Fl.Val.con{+b0, +b1}}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.lab{+b0}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.rfl{}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.opq{}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.tup{+b0, +b1, +b2}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.nat{+b0}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.u32{+b0}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.word{+b0, +b1}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.odd{+b0}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.fun{+b0, +b1}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.exp{+b0, +b1}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.nil{}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)
    case Fl.Val.con{+b0, +b1}:
      K1.ff(Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>, b)

# what is at the atom a is the Bool that y stands for
def bit.at(+a: Fl.Atom, +E: D.Env, +env: Fl.Val, +y: Cd.Val, +v: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}, d: R.Is(D.Vals.den(Fl.Atom.val(env, a), E), y), b: Sigma<&2, &2, Bool, c => {v == Fl.Val.bool(c) : Fl.Val}>) -> Bit.at(a, env, y):
  match b:
    case (+c, g):
      -t1 = Fl.Atom.val(env, a)
      +e2 = {(%g : {t1 == Some{_} : Maybe<&2, Fl.Val>}; e) : {t1 == Some{Fl.Val.bool(c)} : Maybe<&2, Fl.Val>}}
      (c, (N.is.same(D.Vals.den(t1, E), y, D.K.bool(c), d, (%Equal.sym(Maybe<&2, Fl.Val>, t1, Some{Fl.Val.bool(c)}, e2) : R.Is(D.Vals.den(_, E), D.K.bool(c)); {==})), e2))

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

def look.bool(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), +b: K1.Yes(Dr.Look.is_bool(l)), +a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, d: R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y)) -> Bit.at(a, env, y):
  match l:
    case Dr.Look.imm{+v}:
      bit.at(a, R.Cx.env(x), env, y, v, (%imm.atom(v, a, e) : {Fl.Atom.val(env, _) == Some{v} : Maybe<&2, Fl.Val>}; {==}), d, bit.val(v, b))
    case Dr.Look.con{_, _}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{Some{+c}, Dr.Node.pick{_, _, _, Dr.Sym.imm{+u}, Dr.Sym.imm{+w}}, _, _}}:
      match h:
        case (_, (_, (_, (_, (_, (_, (_, (+c0, pe)))))))):
          bit.at(a, R.Cx.env(x), env, y, R.Val.pick(c0, u, w), (%one.inj(c, a, e) : {Fl.Atom.val(env, _) == Some{R.Val.pick(c0, u, w)} : Maybe<&2, Fl.Val>}; pe), d, By.bool(c0, c2 => Sigma<&2, &2, Bool, d2 => {R.Val.pick(c2, u, w) == Fl.Val.bool(d2) : Fl.Val}>, bit.val(u, K1.and.l(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b)), bit.val(w, K1.and.r(Dr.Val.is_bool(u), Dr.Val.is_bool(w), b))))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.imm{_}}, _, _}}:
      got.no(Bit.at(a, env, y), Dr.Got.miss{i}, [a], {==}, e)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.nam{_}}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.con{_, _}}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.nam{_}, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, Dr.Sym.con{_, _}, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.any{}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.row{_}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.ctor{_, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.norm{_}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.view{_, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.rest{_, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.open{_}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}}:
      K1.ff(Bit.at(a, env, y), b)

def is_num(so: Dr.Sort) -> Bool:
  match so:
    case Dr.Sort.num{_}:
      True{}
    case _:
      False{}

def sort.no(-G: Type, +so: Dr.Sort, -t: Nt.Num, n: K1.No(is_num(so)), h: {so == Dr.Sort.num{t} : Dr.Sort}) -> G:
  K1.ff(G, (%n : {_ == True{} : Bool}; %h : {is_num(so) == is_num(_) : Bool}; {==}))

# what the sort of a Word says of its fields
def Word.fields(-bit: Bool, -so: Dr.Sort) -> Data:
  Sigma<&2, &2, Nat, n => K1.P3(K1.Yes(bit), {so == Dr.Sort.num{Nt.Num.word{n}} : Dr.Sort}, K1.Yes(Nat.is_lt(n, 32n)))>

def u32.fields(so: Dr.Sort, +t: Nt.Num, b: K1.Yes(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.u32(so)))) -> {so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}:
  match so:
    case Dr.Sort.num{Nt.Num.word{32n}}:
      {==}
    case Dr.Sort.num{Nt.Num.word{0n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{1n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{2n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{3n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{4n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{5n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{6n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{7n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{8n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{9n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{10n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{11n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{12n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{13n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{14n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{15n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{16n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{17n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{18n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{19n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{20n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{21n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{22n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{23n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{24n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{25n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{26n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{27n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{28n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{29n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{30n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{31n}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.word{33n+(+n)}}:
      K1.ff({Dr.Sort.num{Nt.Num.word{33n+n}} == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.nat{}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.num{Nt.Num.u32{}}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.any{}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.free{}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)
    case Dr.Sort.data{}:
      K1.ff({so == Dr.Sort.num{Nt.Num.word{32n}} : Dr.Sort}, b)

# the value of a symbol is at its atom
def look.den(+l: Dr.Look, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: T.Look.is(l, s, x, env, r, y), +a: Fl.Atom, e: {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}) -> R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y):
  {\{Tuple: u => \{Tuple: e2 => \{Tuple: d => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e2) : R.Is(D.Vals.den(_, R.Cx.env(x)), y); d); \{}}; \{}}; \{}} : @h2: Tn.At(a, x, env, y) -> R.Is(D.Vals.den(Fl.Atom.val(env, a), R.Cx.env(x)), y)}((%e : Tn.One(_, x, env, r, y); Tn.look.one(l, s, x, env, r, y, h)))

# the symbols ss of a row of one or two fields have these atoms and values
def Pair.at(-l: Dr.Look, -k: Dr.Look, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, a => Sigma<&2, &2, Fl.Atom, c => K1.P3({as == [a, c] : List<&2, Fl.Atom>}, {Dr.Look.atom(l) == Dr.Got.ok{[a]} : Dr.Got}, {Dr.Look.atom(k) == Dr.Got.ok{[c]} : Dr.Got})>>

# the atoms of one symbol
def one.at(+p: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [p]) == Dr.Got.ok{as} : Dr.Got}) -> Sigma<&2, &2, Fl.Atom, c => K1.P2({as == [c] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c]} : Dr.Got})>:
  {\{Tuple: +c2 => \{Tuple: +cs => \{Tuple: e2 => \{Tuple: lc => m2 => (c2, (Equal.trans(List<&2, Fl.Atom>, as, Con{c2, cs}, [c2], e2, (%Equal.sym(List<&2, Fl.Atom>, Nil{}, cs, got.inj(Nil{}, cs, (%m2 : {Dr.Got.ok{Nil{}} == _ : Dr.Got}; Equal.sym(Dr.Got, Dr.Tab.atoms(t, Nil{}), Dr.Got.ok{Nil{}}, {==})))) : {Con{c2, cs} == Con{c2, _} : List<&2, Fl.Atom>}; {==})), lc)); \{}}; \{}}; \{}}; \{}} : @h2: Split(Dr.Tab.look(t, p), Dr.Tab.atoms(t, Nil{}), as) -> Sigma<&2, &2, Fl.Atom, c3 => K1.P2({as == [c3] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c3]} : Dr.Got})>}(atoms.split(p, Nil{}, t, as, e))

def two.at(+b: Dr.Sym, +p: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [b, p]) == Dr.Got.ok{as} : Dr.Got}) -> Pair.at(Dr.Tab.look(t, b), Dr.Tab.look(t, p), as):
  -t1 = Pair.at(Dr.Tab.look(t, b), Dr.Tab.look(t, p), as)
  {\{Tuple: +a => \{Tuple: +bs => \{Tuple: e3 => \{Tuple: la => m => {\{Tuple: +c => \{Tuple: e2 => lc => (a, (c, (Equal.trans(List<&2, Fl.Atom>, as, Con{a, bs}, [a, c], e3, (%e2 : {Con{a, bs} == Con{a, _} : List<&2, Fl.Atom>}; {==})), (la, lc)))); \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Atom, c2 => K1.P2({bs == [c2] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c2]} : Dr.Got})> -> t1}(one.at(p, t, bs, m)); \{}}; \{}}; \{}}; \{}} : @h3: Split(Dr.Tab.look(t, b), Dr.Tab.atoms(t, [p]), as) -> t1}(atoms.split(b, [p], t, as, e))

# a number that is stored, of the kind that a sort says
def Kept(-c: Fl.Atom, -env: Fl.Val, -y: Cd.Val, -t: Nt.Num) -> Data:
  Sigma<&2, &2, Nt.Number, z => K1.P3({y == D.K.num(z) : Cd.Val}, Os.Num.at(c, env, z), Vn.Of(z, t))>

def look.kept(+l: Dr.Look, +t: Nt.Num, +e: {Dr.Look.sort(l) == Dr.Sort.num{t} : Dr.Sort}, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), +y: Cd.Val, +h: T.Look.is(l, s, x, env, r, y), -c: Fl.Atom, a: {Dr.Look.atom(l) == Dr.Got.ok{[c]} : Dr.Got}) -> Kept(c, env, y, t):
  -t1 = K1.Yes(False{})
  {\{Tuple: +z => \{Tuple: +e3 => s2 => \{Tuple: +z2 => \{Tuple: e2 => k => (z, (e3, (s2, (%Equal.sym(Nt.Number, z, z2, V.num.one(z, z2, (%e3 : {_ == D.K.num(z2) : Cd.Val}; e2))) : Vn.Of(_, t); k)))); \{}}; \{}}; \{}}; \{}} : @h4: Stored(c, env, y) -> @g2: S.Says(Dr.Sort.num{t}, y) -> Kept(c, env, y, t)}(look.stored(l, s, x, env, r, y, h, {\{Dr.Look.imm: v => h3 => By.maybe(Nt.Number, Fl.Val.number(v), m => @h2: {Dr.Val.sort(m) == Dr.Sort.num{t} : Dr.Sort} -> K1.Yes(Maybe.is_some(&2, Nt.Number, m)), h2 => sort.no(t1, Dr.Sort.any{}, t, {==}, h2), _ => h2 => {==})(h3); \{Dr.Look.con: _ => _ => h3 => sort.no(t1, Dr.Sort.any{}, t, {==}, h3); \{Dr.Look.nam: _ => \{Dr.Ent: _ => _ => \{Dr.Sort.num: _ => _ => h3 => {==}; \{Dr.Sort.any: _ => h3 => sort.no(t1, Dr.Sort.any{}, t, {==}, h3); \{Dr.Sort.free: _ => h3 => sort.no(t1, Dr.Sort.free{}, t, {==}, h3); \{Dr.Sort.data: _ => h3 => sort.no(t1, Dr.Sort.data{}, t, {==}, h3); \{}}}}}; \{}}; \{}}}} : @l2: Dr.Look -> @h3: {Dr.Look.sort(l2) == Dr.Sort.num{t} : Dr.Sort} -> K1.Yes(Dr.Look.is_num(l2))}(l, e), c, a), (%e : S.Says(_, y); S.look.kind(l, s, x, env, r, y, h)))

# Succ of one field is a Nat, or no number for sure
def is_nat_one(t: Nt.Num, ss: List<&2, Dr.Sym>) -> Bool:
  match t ss:
    case Nt.Num.nat{} Con{_, Nil{}}:
      True{}
    case _ _:
      False{}

def succ.not(so: Dr.Sort, t: Nt.Num, -G: Type, +p: Dr.Sym, n: K1.No(is_nat_one(t, [p])), b: K1.Yes(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.nat(so)))) -> G:
  match so t:
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.nat{}:
      K1.ft(G, n)
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.u32{}:
      K1.ff(G, b)
    case Dr.Sort.num{Nt.Num.nat{}} Nt.Num.word{_}:
      K1.ff(G, b)
    case Dr.Sort.num{Nt.Num.u32{}} _:
      K1.ff(G, b)
    case Dr.Sort.num{Nt.Num.word{_}} _:
      K1.ff(G, b)
    case Dr.Sort.any{} _:
      K1.ff(G, b)
    case Dr.Sort.free{} _:
      K1.ff(G, b)
    case Dr.Sort.data{} _:
      K1.ff(G, b)

def succ.look(l: Dr.Look, +t: Nt.Num, -G: Type, +p: Dr.Sym, n: K1.No(is_nat_one(t, [p])), b: K1.Yes(Dr.Sort.is_eq(Dr.Sort.num{t}, Dr.Ctor.sort.succ(l)))) -> G:
  match l:
    case Dr.Look.imm{_}:
      K1.ff(G, b)
    case Dr.Look.con{_, _}:
      succ.not(Dr.Sort.any{}, t, G, p, n, b)
    case Dr.Look.nam{_, Dr.Ent{_, _, +so, _}}:
      succ.not(so, t, G, p, n, b)

# a constructor of the label s that is a number for sure is stored as one
def ctor.stores(s: Nt.Special, ss: List<&2, Dr.Sym>, +t0: Nt.Num, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, e: P.Named(s, k), n: K1.No(is_nat_one(t0, ss)), -ys: Cd.Val, d: R.is.defs2(x, r, ss, ys),
  +as: List<&2, Fl.Atom>, +ea: {Dr.Tab.atoms(t, ss) == Dr.Got.ok{as} : Dr.Got}, +vs: Fl.Val, +ev: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, +b: K1.Yes(Dr.Sort.is_eq(Dr.Sort.num{t0}, Dr.Ctor.sort(s, ss, t)))) -> Stores.num(t0, k, ys, vs):
  match s ss:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      succ.look(Dr.Tab.look(t, p), t0, Stores.num(t0, k, ys, vs), p, n, b)
    case Nt.Special.wcon{} Con{+a, Con{+p, Nil{}}}:
      +t7 = Dr.Tab.look(t, p)
      +t5 = Dr.Tab.look(t, a)
      -t2: Dr.Sort = Dr.Sort.num{t0}
      -t1 = Pg.Program.name.wcon()
      %Equal.sym(List<&2, Word(8n)>, k, t1, e) : O.Stores(t2, D.K.ctor(_, ys), Fl.Val.pack(_, vs))
      S.two.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, p), zs => O.Stores(t2, D.K.ctor(t1, zs), Fl.Val.pack(t1, vs)), ys, d,
        +y => +ha => +y2 => hp => (-t3 = D.K.ctor(t1, Cd.Val.con{y, D.K.one(y2)}); {\{Tuple: +a2 => \{Tuple: +c => \{Tuple: e5 => \{Tuple: +la => lk => \{Tuple: +n3 => \{Tuple: ib => \{Tuple: sk => small2 => {\{Tuple: +d2 => \{Tuple: e1 => e22 => \{Tuple: +z => (-t4: Fl.Val = Fl.Val.con{Fl.Val.bool(d2), Te2.con.val(z)}; \{Tuple: e3 => \{Tuple: e4 => g => (%K1.some.inj(Fl.Val, t4, vs, (%e22 : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Some{Fl.Number.val(z)}, Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>}; (%e4 : {Fl.Atom.vals.con(Fl.Atom.val(env, a2), Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{vs} : Maybe<&2, Fl.Val>}; (%e5 : {Fl.Atom.vals(env, _) == Some{vs} : Maybe<&2, Fl.Val>}; ev)))) : O.Stores(t2, t3, Fl.Val.pack(t1, _)); %Equal.sym(Cd.Val, y, D.K.bool(d2), e1) : O.Stores(t2, D.K.ctor(t1, Cd.Val.con{_, D.K.one(y2)}), Fl.Val.pack(t1, t4)); %Equal.sym(Cd.Val, y2, D.K.num(z), e3) : O.Stores(t2, D.K.ctor(t1, Cd.Val.con{D.K.bool(d2), D.K.one(_)}), Fl.Val.pack(t1, t4)); Vn.word.use(n3, z, g, z2 => O.Stores(t2, D.K.ctor(t1, Cd.Val.con{D.K.bool(d2), D.K.one(D.K.num(z2))}), Fl.Val.pack(t1, Fl.Val.con{Fl.Val.bool(d2), Te2.con.val(z2)})), +w => (Nt.Number.word{1n+n3, WCon{d2, w}}, ({==}, (%Equal.sym(Bool, Nat.is_lt(n3, 32n), True{}, small2) : {Fl.Pack.con(_, Nt.Name.bool(d2), n3, w, t1, Te.con.bool(d2, n3, w)) == Fl.Val.word{1n+n3, WCon{d2, w}} : Fl.Val}; By.bool(d2, c2 => {Fl.Pack.con(True{}, Nt.Name.bool(c2), n3, w, t1, Te.con.bool(c2, n3, w)) == Fl.Val.word{1n+n3, WCon{c2, w}} : Fl.Val}, {==}, {==})))))); \{}}; \{}}); \{}}; \{}}; \{}} : @b22: Bit.at(a2, env, y) -> @k2: Kept(c, env, y2, Nt.Num.word{n3}) -> O.Stores(t2, t3, Fl.Val.pack(t1, vs))}(look.bool(t5, a, x, env, r, y, Tn.look(a, t, x, env, r, h, y, ha), ib, a2, la, look.den(t5, a, x, env, r, y, Tn.look(a, t, x, env, r, h, y, ha), a2, la)), look.kept(t7, Nt.Num.word{n3}, sk, p, x, env, r, y2, Tn.look(p, t, x, env, r, h, y2, hp), c, lk)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q2: Pair.at(t5, t7, as) -> @f2: Word.fields(Dr.Look.is_bool(t5), Dr.Look.sort(t7)) -> O.Stores(t2, t3, Fl.Val.pack(t1, vs))}(two.at(a, p, t, as, ea), {\{True: \{Dr.Sort.num: \{Nt.Num.word: +n2 => b3 => (-t6 = Word.fields(True{}, Dr.Sort.num{Nt.Num.word{n2}}); By.bool.of(Nat.is_lt(n2, 32n), small => @b2: K1.Yes(Dr.Sort.is_eq(t2, Dr.Sort.when(small, Dr.Sort.num{Nt.Num.word{1n+n2}}))) -> t6, e2 => b2 => (n2, ({==}, ({==}, e2))), e2 => b2 => K1.ff(t6, b2))(b3)); \{Nt.Num.nat: b3 => K1.ff(Word.fields(True{}, Dr.Sort.num{Nt.Num.nat{}}), b3); \{Nt.Num.u32: b3 => K1.ff(Word.fields(True{}, Dr.Sort.num{Nt.Num.u32{}}), b3); \{}}}}; \{Dr.Sort.any: b3 => K1.ff(Word.fields(True{}, Dr.Sort.any{}), b3); \{Dr.Sort.free: b3 => K1.ff(Word.fields(True{}, Dr.Sort.free{}), b3); \{Dr.Sort.data: b3 => K1.ff(Word.fields(True{}, Dr.Sort.data{}), b3); \{}}}}}; \{False: so0 => b3 => K1.ff(Word.fields(False{}, so0), b3); \{}}} : @bit2: Bool -> @so2: Dr.Sort -> @b3: K1.Yes(Dr.Sort.is_eq(t2, Dr.Ctor.sort.word(bit2, so2))) -> Word.fields(bit2, so2)}(Dr.Look.is_bool(t5), Dr.Look.sort(t7), b))))
    case Nt.Special.u32{} Con{+p, Nil{}}:
      -t9: Dr.Sort = Dr.Sort.num{t0}
      %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.u32(), e) : O.Stores(t9, D.K.ctor(_, ys), Fl.Val.pack(_, vs))
      S.one.use(D.Sym.den(R.Cx.defs(x), r, p), zs => O.Stores(t9, D.K.ctor(Nt.Name.u32(), zs), Fl.Val.pack(Nt.Name.u32(), vs)), ys, d,
        +y => hp => (-t8 = O.Stores(t9, D.K.ctor(Nt.Name.u32(), D.K.one(y)), Fl.Val.pack(Nt.Name.u32(), vs)); {\{Tuple: +c3 => \{Tuple: e6 => lk2 => {\{Tuple: +z3 => \{Tuple: e32 => \{Tuple: e42 => g2 => (%K1.some.inj(Fl.Val, Te2.con.val(z3), vs, (%e42 : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{vs} : Maybe<&2, Fl.Val>}; (%e6 : {Fl.Atom.vals(env, _) == Some{vs} : Maybe<&2, Fl.Val>}; ev))) : O.Stores(t9, D.K.ctor(Nt.Name.u32(), D.K.one(y)), Fl.Val.pack(Nt.Name.u32(), _)); %Equal.sym(Cd.Val, y, D.K.num(z3), e32) : O.Stores(t9, D.K.ctor(Nt.Name.u32(), D.K.one(_)), Fl.Val.pack(Nt.Name.u32(), Te2.con.val(z3))); Vn.word.use(32n, z3, g2, z22 => O.Stores(t9, D.K.ctor(Nt.Name.u32(), D.K.one(D.K.num(z22))), Fl.Val.pack(Nt.Name.u32(), Te2.con.val(z22))), w2 => (Nt.Number.u32{U32{w2}}, ({==}, {==})))); \{}}; \{}}; \{}} : @k22: Kept(c3, env, y, Nt.Num.word{32n}) -> t8}(look.kept(Dr.Tab.look(t, p), Nt.Num.word{32n}, u32.fields(Dr.Look.sort(Dr.Tab.look(t, p)), t0, b), p, x, env, r, y, Tn.look(p, t, x, env, r, h, y, hp), c3, lk2)); \{}}; \{}} : @q3: Sigma<&2, &2, Fl.Atom, c4 => K1.P2({as == [c4] : List<&2, Fl.Atom>}, {Dr.Look.atom(Dr.Tab.look(t, p)) == Dr.Got.ok{[c4]} : Dr.Got})> -> t8}(one.at(p, t, as, ea))))
    case Nt.Special.succ{} Nil{}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.wcon{} Nil{}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.wcon{} Con{_, Nil{}}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.u32{} Nil{}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.zero{} _:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.wnil{} _:
      K1.ff(Stores.num(t0, k, ys, vs), b)
    case Nt.Special.none{} _:
      K1.ff(Stores.num(t0, k, ys, vs), b)

# the atoms of four symbols
def Four.at(-a: Dr.Look, -b: Dr.Look, -c: Dr.Look, -d: Dr.Look, -as: List<&2, Fl.Atom>) -> Data:
  Sigma<&2, &2, Fl.Atom, p => Sigma<&2, &2, Fl.Atom, q => Sigma<&2, &2, Fl.Atom, u => Sigma<&2, &2, Fl.Atom, v =>
    R.P5({as == [p, q, u, v] : List<&2, Fl.Atom>}, {Dr.Look.atom(a) == Dr.Got.ok{[p]} : Dr.Got}, {Dr.Look.atom(b) == Dr.Got.ok{[q]} : Dr.Got}, {Dr.Look.atom(c) == Dr.Got.ok{[u]} : Dr.Got}, {Dr.Look.atom(d) == Dr.Got.ok{[v]} : Dr.Got})>>>>

# the stored number is the one that the symbol is known to be
def num.same(+z: Nt.Number, -a: Fl.Atom, -env: Fl.Val, -y: Cd.Val, e: {y == D.K.num(z) : Cd.Val}, h: Stored(a, env, y)) -> Os.Num.at(a, env, z):
  match h:
    case (+z2, (e2, s)):
      %V.num.one(z2, z, (%e2 : {_ == D.K.num(z) : Cd.Val}; e)) : Os.Num.at(a, env, _)
      s

# the symbol s, a number that is y, is stored at its atom
def sym.stored(+s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, d: R.is.defs(x, r, s, y), b: K1.Yes(Te2.is_num.look(t, s)), -a: Fl.Atom, l: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[a]} : Dr.Got}) -> Stored(a, env, y):
  look.stored(Dr.Tab.look(t, s), s, x, env, r, y, Tn.look(s, t, x, env, r, h, y, d), b, a, l)

def four.at(+a: Dr.Sym, +b: Dr.Sym, +c: Dr.Sym, +d: Dr.Sym, +t: Dr.Tab, +as: List<&2, Fl.Atom>, e: {Dr.Tab.atoms(t, [a, b, c, d]) == Dr.Got.ok{as} : Dr.Got}) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as):
  {\{Tuple: +p => \{Tuple: +bs => \{Tuple: e3 => \{Tuple: la => m => {\{Tuple: +q => \{Tuple: +cs => \{Tuple: e2 => \{Tuple: lb => m2 => {\{Tuple: +u => \{Tuple: +v => \{Tuple: e22 => \{Tuple: lc => ld => (p, (q, (u, (v, (Equal.trans(List<&2, Fl.Atom>, as, Con{p, Con{q, cs}}, [p, q, u, v], Equal.trans(List<&2, Fl.Atom>, as, Con{p, bs}, Con{p, Con{q, cs}}, e3, Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, z => Con{p, z}, bs, Con{q, cs}, e2)), Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, z2 => Con{p, Con{q, z2}}, cs, [u, v], e22)), (la, (lb, (lc, ld)))))))); \{}}; \{}}; \{}}; \{}} : @h2: Pair.at(Dr.Tab.look(t, c), Dr.Tab.look(t, d), cs) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(two.at(c, d, t, cs, m2)); \{}}; \{}}; \{}}; \{}} : @h3: Split(Dr.Tab.look(t, b), Dr.Tab.atoms(t, [c, d]), bs) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(atoms.split(b, [c, d], t, bs, m)); \{}}; \{}}; \{}}; \{}} : @h4: Split(Dr.Tab.look(t, a), Dr.Tab.atoms(t, [b, c, d]), as) -> Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, c), Dr.Tab.look(t, d), as)}(atoms.split(a, [b, c, d], t, as, e))
