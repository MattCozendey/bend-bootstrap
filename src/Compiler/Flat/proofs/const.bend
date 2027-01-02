# flat: a constant that is a number fits in a word
# ================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../../Shared/proofs/split.bend as By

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
      K.ft(Ok(g), e)
    case False{} _:
      K.ff(Ok(g), h)

def ctor.fit(-k: List<&2, Word(8n)>, vs: Fl.Val) -> Fit(Fc.Val.flat(Fl.Val.ctor{k, vs}), False{}):
  match vs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def pack.u32(n: Nat, -w: Word(n), -k: List<&2, Word(8n)>, vs: Fl.Val) -> Fit(Fc.Val.flat(Fl.Pack.u32(n, w, k, vs)), False{}):
  match n:
    case 32n:
      {==}
    case 0n:
      ctor.fit(k, vs)
    case 1n:
      ctor.fit(k, vs)
    case 2n:
      ctor.fit(k, vs)
    case 3n:
      ctor.fit(k, vs)
    case 4n:
      ctor.fit(k, vs)
    case 5n:
      ctor.fit(k, vs)
    case 6n:
      ctor.fit(k, vs)
    case 7n:
      ctor.fit(k, vs)
    case 8n:
      ctor.fit(k, vs)
    case 9n:
      ctor.fit(k, vs)
    case 10n:
      ctor.fit(k, vs)
    case 11n:
      ctor.fit(k, vs)
    case 12n:
      ctor.fit(k, vs)
    case 13n:
      ctor.fit(k, vs)
    case 14n:
      ctor.fit(k, vs)
    case 15n:
      ctor.fit(k, vs)
    case 16n:
      ctor.fit(k, vs)
    case 17n:
      ctor.fit(k, vs)
    case 18n:
      ctor.fit(k, vs)
    case 19n:
      ctor.fit(k, vs)
    case 20n:
      ctor.fit(k, vs)
    case 21n:
      ctor.fit(k, vs)
    case 22n:
      ctor.fit(k, vs)
    case 23n:
      ctor.fit(k, vs)
    case 24n:
      ctor.fit(k, vs)
    case 25n:
      ctor.fit(k, vs)
    case 26n:
      ctor.fit(k, vs)
    case 27n:
      ctor.fit(k, vs)
    case 28n:
      ctor.fit(k, vs)
    case 29n:
      ctor.fit(k, vs)
    case 30n:
      ctor.fit(k, vs)
    case 31n:
      ctor.fit(k, vs)
    case 33n+_:
      ctor.fit(k, vs)

def pack.of(s: Nt.Special, +k: List<&2, Word(8n)>, +vs: Fl.Val, h: Flats(vs)) -> Fit(Fc.Val.flat(Fl.Val.pack.of(s, k, vs)), False{}):
  match s vs:
    case Nt.Special.zero{} Fl.Val.nil{}:
      {==}
    case Nt.Special.zero{} Fl.Val.lab{_}:
      {==}
    case Nt.Special.zero{} Fl.Val.rfl{}:
      {==}
    case Nt.Special.zero{} Fl.Val.opq{}:
      {==}
    case Nt.Special.zero{} Fl.Val.tup{_, _, _}:
      {==}
    case Nt.Special.zero{} Fl.Val.ctor{_, _}:
      {==}
    case Nt.Special.zero{} Fl.Val.nat{_}:
      {==}
    case Nt.Special.zero{} Fl.Val.u32{_}:
      {==}
    case Nt.Special.zero{} Fl.Val.word{_, _}:
      {==}
    case Nt.Special.zero{} Fl.Val.odd{_}:
      {==}
    case Nt.Special.zero{} Fl.Val.fun{_, _}:
      {==}
    case Nt.Special.zero{} Fl.Val.exp{_, _}:
      {==}
    case Nt.Special.zero{} Fl.Val.con{_, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{+n}, Fl.Val.nil{}}:
      By.bool(Nt.Nat.is_top(n), top => @h2: (@+e: {top == False{} : Bool} -> Ok(Nt.Nat.fits(1n+n))) -> Fit(Fc.Val.flat(Fl.Pack.nat(top, n, k, vs)), False{}), h2 => ctor.fit(k, vs), h2 => h2({==}))(e => nat.next(Nt.Nat.fits(n), Nt.Nat.fits(1n+n), K.p2.fst(Ok(Nt.Nat.fits(n)), Ok(True{}), h), e))
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.lab{_}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.rfl{}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.opq{}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.tup{_, _, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.ctor{_, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.nat{_}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.u32{_}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.word{_, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.odd{_}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.fun{_, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.exp{_, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nat{_}, Fl.Val.con{_, _}}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.lab{_}:
      {==}
    case Nt.Special.succ{} Fl.Val.rfl{}:
      {==}
    case Nt.Special.succ{} Fl.Val.opq{}:
      {==}
    case Nt.Special.succ{} Fl.Val.tup{_, _, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.ctor{_, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.nat{_}:
      {==}
    case Nt.Special.succ{} Fl.Val.u32{_}:
      {==}
    case Nt.Special.succ{} Fl.Val.word{_, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.odd{_}:
      {==}
    case Nt.Special.succ{} Fl.Val.fun{_, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.exp{_, _}:
      {==}
    case Nt.Special.succ{} Fl.Val.nil{}:
      {==}
    case Nt.Special.wnil{} Fl.Val.nil{}:
      {==}
    case Nt.Special.wnil{} Fl.Val.lab{_}:
      {==}
    case Nt.Special.wnil{} Fl.Val.rfl{}:
      {==}
    case Nt.Special.wnil{} Fl.Val.opq{}:
      {==}
    case Nt.Special.wnil{} Fl.Val.tup{_, _, _}:
      {==}
    case Nt.Special.wnil{} Fl.Val.ctor{_, _}:
      {==}
    case Nt.Special.wnil{} Fl.Val.nat{_}:
      {==}
    case Nt.Special.wnil{} Fl.Val.u32{_}:
      {==}
    case Nt.Special.wnil{} Fl.Val.word{_, _}:
      {==}
    case Nt.Special.wnil{} Fl.Val.odd{_}:
      {==}
    case Nt.Special.wnil{} Fl.Val.fun{_, _}:
      {==}
    case Nt.Special.wnil{} Fl.Val.exp{_, _}:
      {==}
    case Nt.Special.wnil{} Fl.Val.con{_, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{+j, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}}:
      By.bool(Nat.is_lt(n, 32n), small => @g: (@+e: Ok(small) -> Ok(Nat.is_le(1n+n, 32n))) -> Fit(Fc.Val.flat(Fl.Pack.con(small, j, n, w, k, vs)), False{}), g => By.maybe(Bool, Pg.Program.unbit(j), b => Fit(Fc.Val.flat(Fl.Pack.con.if(b, n, w, k, vs)), False{}), ctor.fit(k, vs), _ => g({==})), g => ctor.fit(k, vs))(e => K.lt.le(n, 32n, e))
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.lab{_}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.rfl{}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.opq{}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.tup{_, _, _}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.ctor{_, _}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nat{_}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.u32{_}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.odd{_}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.fun{_, _}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.exp{_, _}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.nil{}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.con{_, _}, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.lab{_}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.rfl{}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.opq{}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.tup{_, _, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.ctor{_, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nat{_}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.u32{_}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.word{_, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.odd{_}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.fun{_, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.exp{_, _}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.nil{}}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.lab{_}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.rfl{}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.opq{}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nat{_}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.u32{_}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.word{_, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.odd{_}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.fun{_, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.exp{_, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.ctor{_, Fl.Val.con{_, _}}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nat{_}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.word{_, _}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.lab{_}:
      {==}
    case Nt.Special.wcon{} Fl.Val.rfl{}:
      {==}
    case Nt.Special.wcon{} Fl.Val.opq{}:
      {==}
    case Nt.Special.wcon{} Fl.Val.tup{_, _, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.ctor{_, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.nat{_}:
      {==}
    case Nt.Special.wcon{} Fl.Val.u32{_}:
      {==}
    case Nt.Special.wcon{} Fl.Val.word{_, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.odd{_}:
      {==}
    case Nt.Special.wcon{} Fl.Val.fun{_, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.exp{_, _}:
      {==}
    case Nt.Special.wcon{} Fl.Val.nil{}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{+n, +w}, Fl.Val.nil{}}:
      pack.u32(n, w, k, vs)
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.lab{_}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.rfl{}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.opq{}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.tup{_, _, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.ctor{_, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.nat{_}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.u32{_}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.word{_, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.odd{_}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.fun{_, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.exp{_, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.word{_, _}, Fl.Val.con{_, _}}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.lab{_}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nat{_}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.lab{_}:
      {==}
    case Nt.Special.u32{} Fl.Val.rfl{}:
      {==}
    case Nt.Special.u32{} Fl.Val.opq{}:
      {==}
    case Nt.Special.u32{} Fl.Val.tup{_, _, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.ctor{_, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.nat{_}:
      {==}
    case Nt.Special.u32{} Fl.Val.u32{_}:
      {==}
    case Nt.Special.u32{} Fl.Val.word{_, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.odd{_}:
      {==}
    case Nt.Special.u32{} Fl.Val.fun{_, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.exp{_, _}:
      {==}
    case Nt.Special.u32{} Fl.Val.nil{}:
      {==}
    case Nt.Special.none{} _:
      ctor.fit(k, vs)

def lit.const(v: Cd.Val, in: Bool) -> Fit(Fc.Lit.const(v, in), in):
  match v in:
    case Cd.Val.lab{+k} True{}:
      By.bool(Sd.Name.is_eq(k, Pg.Program.name.unit()), ok => Fit(Fc.Fields.end(ok), True{}), {==}, {==})
    case Cd.Val.lab{_} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +a, +b} True{}:
      {\{None: _ => x2 => y2 => {==}; \{Some: _ => \{None: x2 => y2 => {==}; \{Some: _ => x2 => y2 => (x2, y2); \{}}}; \{}}} : @a2: Maybe<&2, Fl.Val> -> @b2: Maybe<&2, Fl.Val> -> @x2: Fit(a2, False{}) -> @y2: Fit(b2, True{}) -> Fit(Fc.Fields.con(a2, b2), True{})}(Fc.Lit.const(a, False{}), Fc.Lit.const(b, in), lit.const(a, False{}), lit.const(b, in))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+k}, +b} False{}:
      By.maybe(Fl.Val, Fc.Lit.const(b, True{}), m => @h: Fit(m, True{}) -> Fit(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), False{}), h => {==}, +vs => h => pack.of(Nt.Special.of(k), k, vs, h))(lit.const(b, True{}))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.rfl{}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.opq{}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.tup{_, _, _}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.fun{_, _, _}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.exp{_, _}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.pap{_, _, _}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.nil{}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.con{_, _}, _} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _} _:
      {==}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _} _:
      {==}
    case Cd.Val.rfl{} _:
      {==}
    case Cd.Val.opq{} _:
      {==}
    case Cd.Val.fun{_, _, _} _:
      {==}
    case Cd.Val.exp{_, _} _:
      {==}
    case Cd.Val.pap{_, _, _} _:
      {==}
    case Cd.Val.nil{} _:
      {==}
    case Cd.Val.con{_, _} _:
      {==}

# the number that a constant is
def number.fits(v: Cd.Val) -> Fit(Fc.Lit.number(v), False{}):
  match v:
    case Cd.Val.tup{+q, Cd.Val.lab{+k}, +b}:
      {\{Nt.Special.none: {==}; \{Nt.Special.zero: lit.const(v, False{}); \{Nt.Special.succ: lit.const(v, False{}); \{Nt.Special.wnil: lit.const(v, False{}); \{Nt.Special.wcon: lit.const(v, False{}); \{Nt.Special.u32: lit.const(v, False{}); \{}}}}}}} : @s2: Nt.Special -> Fit(Fc.Lit.number.if(s2, u => Fc.Lit.const(v, False{})), False{})}(Nt.Special.of(k))
    case Cd.Val.tup{_, Cd.Val.rfl{}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.opq{}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.tup{_, _, _}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.fun{_, _, _}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.exp{_, _}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.pap{_, _, _}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.nil{}, _}:
      {==}
    case Cd.Val.tup{_, Cd.Val.con{_, _}, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
