# flat: a constant that is a number fits in a word
# ================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Cv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/nums.bend as Nu

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# a list of values that fit
def Flats(vs: Fl.Val) -> Data:
  match vs:
    case Fl.Val.con{a, b}:
      K.P2(Ok(Fl.Val.is_flat(a)), Flats(b))
    case _:
      Ok(True{})

# what a constant gives fits. in: it is a list
def Fit(m: Maybe<&2, Fl.Val>, in: Bool) -> Data:
  match m in:
    case None{} _:
      Ok(True{})
    case Some{x} False{}:
      Ok(Fl.Val.is_flat(x))
    case Some{xs} True{}:
      Flats(xs)

def nat.next(f: Bool, g: Bool, h: Ok(f), e: {Bool.and(f, Bool.not(g)) == False{} : Bool}) -> Ok(g):
  match f g:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ft(Ok(False{}), e)
    case False{} _:
      K.ff(Ok(g), h)

def ctor.fit(-k: List<&2, Word(8n)>, vs: Fl.Val) -> Fit(Fc.Val.flat(Fl.Val.ctor{k, vs}), False{}):
  Fv.val.at.f(11n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.ctor{k, u}), _ => None{},
    _ => m => Fit(m, False{}), _ => {==}, {==}, {==})

def pack.nat(top: Bool, -n: Nat, -k: List<&2, Word(8n)>, vs: Fl.Val, h: @+e: {top == False{} : Bool} -> Ok(Nt.Nat.fits(1n+n))) -> Fit(Fc.Val.flat(Fl.Pack.nat(top, n, k, vs)), False{}):
  match top:
    case False{}:
      h({==})
    case True{}:
      ctor.fit(k, vs)

def pack.con.if(b: Maybe<&2, Bool>, -n: Nat, -w: Word(n), -k: List<&2, Word(8n)>, vs: Fl.Val, h: Ok(Nat.is_le(1n+n, Nu.n32()))) -> Fit(Fc.Val.flat(Fl.Pack.con.if(b, n, w, k, vs)), False{}):
  match b:
    case Some{_}:
      h
    case None{}:
      ctor.fit(k, vs)

def pack.con(small: Bool, h: List<&2, Word(8n)>, -n: Nat, -w: Word(n), -k: List<&2, Word(8n)>, vs: Fl.Val, g: @+e: Ok(small) -> Ok(Nat.is_le(1n+n, Nu.n32()))) -> Fit(Fc.Val.flat(Fl.Pack.con(small, h, n, w, k, vs)), False{}):
  match small:
    case True{}:
      pack.con.if(Pg.Program.unbit(h), n, w, k, vs, g({==}))
    case False{}:
      ctor.fit(k, vs)

def pack.u32(n: Nat, -w: Word(n), -k: List<&2, Word(8n)>, vs: Fl.Val) -> Fit(Fc.Val.flat(Fl.Pack.u32(n, w, k, vs)), False{}):
  match n:
    case 32n: {==}
    case 0n: ctor.fit(k, vs)
    case 1n: ctor.fit(k, vs)
    case 2n: ctor.fit(k, vs)
    case 3n: ctor.fit(k, vs)
    case 4n: ctor.fit(k, vs)
    case 5n: ctor.fit(k, vs)
    case 6n: ctor.fit(k, vs)
    case 7n: ctor.fit(k, vs)
    case 8n: ctor.fit(k, vs)
    case 9n: ctor.fit(k, vs)
    case 10n: ctor.fit(k, vs)
    case 11n: ctor.fit(k, vs)
    case 12n: ctor.fit(k, vs)
    case 13n: ctor.fit(k, vs)
    case 14n: ctor.fit(k, vs)
    case 15n: ctor.fit(k, vs)
    case 16n: ctor.fit(k, vs)
    case 17n: ctor.fit(k, vs)
    case 18n: ctor.fit(k, vs)
    case 19n: ctor.fit(k, vs)
    case 20n: ctor.fit(k, vs)
    case 21n: ctor.fit(k, vs)
    case 22n: ctor.fit(k, vs)
    case 23n: ctor.fit(k, vs)
    case 24n: ctor.fit(k, vs)
    case 25n: ctor.fit(k, vs)
    case 26n: ctor.fit(k, vs)
    case 27n: ctor.fit(k, vs)
    case 28n: ctor.fit(k, vs)
    case 29n: ctor.fit(k, vs)
    case 30n: ctor.fit(k, vs)
    case 31n: ctor.fit(k, vs)
    case 33n+_: ctor.fit(k, vs)

def pack.of(s: Nt.Special, +k: List<&2, Word(8n)>, vs: Fl.Val, h: Flats(vs)) -> Fit(Fc.Val.flat(Fl.Val.pack.of(s, k, vs)), False{}):
  match s:
    case Nt.Special.zero{}:
      Fv.val.at.f(11n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.zero{}, k, u)), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==}, {==})
    case Nt.Special.wnil{}:
      Fv.val.at.f(11n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wnil{}, k, u)), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==}, {==})
    case Nt.Special.succ{}:
      Fv.val.at.f2(11n, 12n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.succ{}, k, u)), _ => None{},
        u => m => Flats(u) -> Fit(m, False{}), _ => _ => {==}, {==}, _ => {==},
        +a => +b => h0 =>
          Fv.val.at.f(5n, Maybe<&2, Fl.Val>, a, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{u, b})), _ => None{},
            u => m => Flats(Fl.Val.con{u, b}) -> Fit(m, False{}), _ => _ => {==}, {==},
            +n => h1 =>
              Fv.val.at.f(11n, Maybe<&2, Fl.Val>, b, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.succ{}, k, Fl.Val.con{Fl.Val.nat{n}, u})), _ => None{},
                u => m => Flats(Fl.Val.con{Fl.Val.nat{n}, u}) -> Fit(m, False{}), _ => _ => {==}, {==},
                h2 => pack.nat(Nt.Nat.is_top(n), n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, e => nat.next(Nt.Nat.fits(n), Nt.Nat.fits(1n+n), K.p2.fst(Ok(Nt.Nat.fits(n)), Ok(True{}), h2), e)))(h1))(h0))(h)
    case Nt.Special.wcon{}:
      Fv.val.at.f2(11n, 12n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, u)), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==}, {==},
        +a => +b =>
          Fv.val.at.f(4n, Maybe<&2, Fl.Val>, a, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{u, b})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
            +j => +aj =>
              Fv.val.at.f(11n, Maybe<&2, Fl.Val>, aj, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{j, u}, b})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
                Fv.val.at.f(12n, Maybe<&2, Fl.Val>, b, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, u})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
                  +c => +d =>
                    Fv.val.at.f(7n, Maybe<&2, Fl.Val>, c, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{u, d}})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
                      +n => +w =>
                        Fv.val.at.f(11n, Maybe<&2, Fl.Val>, d, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.wcon{}, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, u}})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
                          pack.con(Nat.is_lt(n, Nu.n32()), j, n, w, k, Fl.Val.con{Fl.Val.ctor{j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, e => K.lt.le(n, Nu.n32(), e))))))))
    case Nt.Special.u32{}:
      Fv.val.at.f2(11n, 12n, Maybe<&2, Fl.Val>, vs, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.u32{}, k, u)), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==}, {==},
        +a => +b =>
          Fv.val.at.f(7n, Maybe<&2, Fl.Val>, a, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{u, b})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
            +n => +w =>
              Fv.val.at.f(11n, Maybe<&2, Fl.Val>, b, u => Fc.Val.flat(Fl.Val.pack.of(Nt.Special.u32{}, k, Fl.Val.con{Fl.Val.word{n, w}, u})), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
                pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}))))
    case Nt.Special.none{}:
      ctor.fit(k, vs)

def fields.con(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Fl.Val>, x: Fit(a, False{}), y: Fit(b, True{})) -> Fit(Fc.Fields.con(a, b), True{}):
  match a b:
    case None{} _: {==}
    case Some{_} None{}: {==}
    case Some{_} Some{_}: (x, y)

def fields.end(ok: Bool) -> Fit(Fc.Fields.end(ok), True{}):
  match ok:
    case True{}: {==}
    case False{}: {==}

def bind(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, h: Fit(m, True{})) -> Fit(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), False{}):
  match m:
    case None{}: {==}
    case Some{+vs}: pack.of(Nt.Special.of(k), k, vs, h)

def lit.const.tup(a: Cd.Val, +b: Cd.Val) -> {Fc.Lit.const(Cd.Val.tup{Bk.Quan.Q1{}, a, b}, True{}) == Fc.Fields.con(Fc.Lit.const(a, False{}), Fc.Lit.const(b, True{})) : Maybe<&2, Fl.Val>}:
  Cv.val.at.f(9n, Maybe<&2, Fl.Val>, a, u => Fc.Lit.const(Cd.Val.tup{Bk.Quan.Q1{}, u, b}, True{}), u => Fc.Fields.con(Fc.Lit.const(u, False{}), Fc.Lit.const(b, True{})),
    u => m => {m == Fc.Fields.con(Fc.Lit.const(u, False{}), Fc.Lit.const(b, True{})) : Maybe<&2, Fl.Val>}, _ => {==}, {==}, Unit{})

def lit.const(v: Cd.Val, in: Bool) -> Fit(Fc.Lit.const(v, in), in):
  match v in:
    case Cd.Val.lab{k} True{}:
      fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case Cd.Val.lab{_} False{}: {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +a, +b} True{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fc.Lit.const(Cd.Val.tup{Bk.Quan.Q1{}, a, b}, True{}), Fc.Fields.con(Fc.Lit.const(a, False{}), Fc.Lit.const(b, True{})), lit.const.tup(a, b)) : Fit(_, True{})
      fields.con(Fc.Lit.const(a, False{}), Fc.Lit.const(b, True{}), lit.const(a, False{}), lit.const(b, True{}))
    case Cd.Val.tup{Bk.Quan.Q1{}, a, +b} False{}:
      Cv.val.at.f(0n, Maybe<&2, Fl.Val>, a, u => Fc.Lit.const(Cd.Val.tup{Bk.Quan.Q1{}, u, b}, False{}), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
        +k => bind(Fc.Lit.const(b, True{}), k, lit.const(b, True{})))
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _} _: {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _} _: {==}
    case Cd.Val.rfl{} _: {==}
    case Cd.Val.opq{} _: {==}
    case Cd.Val.fun{_, _, _} _: {==}
    case Cd.Val.exp{_, _} _: {==}
    case Cd.Val.pap{_, _, _} _: {==}
    case Cd.Val.nil{} _: {==}
    case Cd.Val.con{_, _} _: {==}

def number.if(s: Nt.Special, v: Unit -> Maybe<&2, Fl.Val>, h: Fit(v(Unit{}), False{})) -> Fit(Fc.Lit.number.if(s, v), False{}):
  match s:
    case Nt.Special.none{}: {==}
    case Nt.Special.zero{}: h
    case Nt.Special.succ{}: h
    case Nt.Special.wnil{}: h
    case Nt.Special.wcon{}: h
    case Nt.Special.u32{}: h

# the number that a constant is
def number.fits(v: Cd.Val) -> Fit(Fc.Lit.number(v), False{}):
  Cv.val.at.f(3n, Maybe<&2, Fl.Val>, v, u => Fc.Lit.number(u), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
    +q => +a => +b =>
      Cv.val.at.f(0n, Maybe<&2, Fl.Val>, a, u => Fc.Lit.number(Cd.Val.tup{q, u, b}), _ => None{}, _ => m => Fit(m, False{}), _ => {==}, {==},
        +k => number.if(Nt.Special.of(k), _ => Fc.Lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{}), lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{}))))
