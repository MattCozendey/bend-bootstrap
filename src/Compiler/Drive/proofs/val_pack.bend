# Drive: a constructor that can be a number
# ==========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Native/proofs/special.bend as Sn
import ../../Flow/impl.bend as Fl
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_view.bend as W
import ../../Flow/proofs/view.bend as Vf
import ../../../Shared/proofs/nums.bend as Nu

# Names
# -----

# the name k is the one of the constructor s
def Named(s: Nt.Special, -k: List<&2, Word(8n)>) -> Data:
  match s:
    case Nt.Special.zero{}:
      {k == Nt.Name.zero() : List<&2, Word(8n)>}
    case Nt.Special.succ{}:
      {k == Nt.Name.succ() : List<&2, Word(8n)>}
    case Nt.Special.wnil{}:
      {k == Pg.Program.name.wnil() : List<&2, Word(8n)>}
    case Nt.Special.wcon{}:
      {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}
    case Nt.Special.u32{}:
      {k == Nt.Name.u32() : List<&2, Word(8n)>}
    case Nt.Special.none{}:
      Unit

def if.named(hit: Bool, s: Nt.Special, -rest: Unit -> Nt.Special, -k: List<&2, Word(8n)>, h: @e: R.True(hit) -> Named(s, k), g: Named(rest(Unit{}), k)) -> Named(Nt.Special.if(hit, s, rest), k):
  match hit:
    case True{}:
      h({==})
    case False{}:
      g

def special.named(+k: List<&2, Word(8n)>) -> Named(Nt.Special.of(k), k):
  %Equal.sym(Nt.Special, Nt.Special.of(k), Sn.Plain(k), Sn.of.is(k)) : Named(_, k)
  if.named(Sd.Name.is_eq(k, Nt.Name.zero()), Nt.Special.zero{}, u =>
    Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u =>
      Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u =>
        Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u =>
          Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{})))), k, e => K.name.eq(k, Nt.Name.zero(), e),
  if.named(Sd.Name.is_eq(k, Nt.Name.succ()), Nt.Special.succ{}, u =>
    Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u =>
      Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u =>
        Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}))), k, e => K.name.eq(k, Nt.Name.succ(), e),
  if.named(Sd.Name.is_eq(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u =>
    Nt.Special.if(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u =>
      Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{})), k, e => K.name.eq(k, Pg.Program.name.wnil(), e),
  if.named(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u =>
    Nt.Special.if(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}), k, e => K.name.eq(k, Pg.Program.name.wcon(), e),
  if.named(Sd.Name.is_eq(k, Nt.Name.u32()), Nt.Special.u32{}, u => Nt.Special.none{}, k, e => K.name.eq(k, Nt.Name.u32(), e), Unit{})))))

def unbit.of(t: Bool, f: Bool, +h: List<&2, Word(8n)>, +c: Bool, i: @e: R.True(t) -> {h == Pg.Program.name.true() : List<&2, Word(8n)>}, j: @e: R.True(f) -> {h == Pg.Program.name.false() : List<&2, Word(8n)>},
  e: {Pg.Program.unbit.if(t, f) == Some{c} : Maybe<&2, Bool>}) -> {h == Nt.Name.bool(c) : List<&2, Word(8n)>}:
  match t f:
    case True{} _:
      %K.some.inj(Bool, True{}, c, e) : {h == Nt.Name.bool(_) : List<&2, Word(8n)>}
      i({==})
    case False{} True{}:
      %K.some.inj(Bool, False{}, c, e) : {h == Nt.Name.bool(_) : List<&2, Word(8n)>}
      j({==})
    case False{} False{}:
      K.none.some(Bool, {h == Nt.Name.bool(c) : List<&2, Word(8n)>}, c, e)

# the name h is the one of the Bool c
def unbit.name(+h: List<&2, Word(8n)>, +c: Bool, e: {Pg.Program.unbit(h) == Some{c} : Maybe<&2, Bool>}) -> {h == Nt.Name.bool(c) : List<&2, Word(8n)>}:
  unbit.of(Sd.Name.is_eq(h, Pg.Program.name.true()), Sd.Name.is_eq(h, Pg.Program.name.false()), h, c, e => K.name.eq(h, Pg.Program.name.true(), e), e => K.name.eq(h, Pg.Program.name.false(), e), e)

# Numbers
# -------

# v is the constructor k of the fields vs
def Has(-v: Fl.Val, -k: List<&2, Word(8n)>, -vs: Fl.Val) -> Data:
  {Fl.Val.view(v) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}

def nat.has(top: Bool, +n: Nat, +k: List<&2, Word(8n)>, e: {k == Nt.Name.succ() : List<&2, Word(8n)>}) -> Has(Fl.Pack.nat(top, n, k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}), k, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}):
  match top:
    case False{}:
      %Equal.sym(List<&2, Word(8n)>, k, Nt.Name.succ(), e) : Has(Fl.Val.nat{1n+n}, _, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}})
      {==}
    case True{}:
      {==}

def bit.has(b: Maybe<&2, Bool>, +n: Nat, +w: Word(n), +h: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, e: {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}, g: {Pg.Program.unbit(h) == b : Maybe<&2, Bool>}) ->
  Has(Fl.Pack.con.if(b, n, w, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}), k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}):
  match b:
    case Some{+c}:
      %Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wcon(), e) : Has(Fl.Val.word{1n+n, WCon{c, w}}, _, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}})
      %Equal.sym(List<&2, Word(8n)>, h, Nt.Name.bool(c), unbit.name(h, c, g)) : Has(Fl.Val.word{1n+n, WCon{c, w}}, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.ctor{_, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}})
      {==}
    case None{}:
      {==}

def con.has(small: Bool, +n: Nat, +w: Word(n), +h: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, e: {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}) ->
  Has(Fl.Pack.con(small, h, n, w, k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}), k, Fl.Val.con{Fl.Val.ctor{h, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}):
  match small:
    case True{}:
      bit.has(Pg.Program.unbit(h), n, w, h, k, e, {==})
    case False{}:
      {==}

def u32.has(n: Nat, w: Word(n), +k: List<&2, Word(8n)>, e: {k == Nt.Name.u32() : List<&2, Word(8n)>}) -> Has(Fl.Pack.u32(n, w, k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}), k, Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}):
  Vf.pack.u32.elim(n, w, k, m => u => Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}, m => u => r => Has(r, k, Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}),
    u => (%Equal.sym(List<&2, Word(8n)>, k, Nt.Name.u32(), e) : Has(Fl.Val.u32{U32{u}}, _, Fl.Val.con{Fl.Val.word{Nu.n32(), u}, Fl.Val.nil{}}); {==}),
    m => u => _ => {==})

# what Val.pack.of makes is the constructor k of the fields vs, as a value or as a number
def pack.has(s: Nt.Special, vs: Fl.Val, +k: List<&2, Word(8n)>, e: Named(s, k)) -> Has(Fl.Val.pack.of(s, k, vs), k, vs):
  Vf.pack.elim(s, k, vs, s0 => u => r => Named(s0, k) -> Has(r, k, u),
    e0 => (%Equal.sym(List<&2, Word(8n)>, k, Nt.Name.zero(), e0) : Has(Fl.Val.nat{0n}, _, Fl.Val.nil{}); {==}),
    n => e0 => nat.has(Nt.Nat.is_top(n), n, k, e0),
    e0 => (%Equal.sym(List<&2, Word(8n)>, k, Pg.Program.name.wnil(), e0) : Has(Fl.Val.word{0n, WNil{}}, _, Fl.Val.nil{}); {==}),
    h => n => w => e0 => con.has(Nat.is_lt(n, Nu.n32()), n, w, h, k, e0),
    n => w => e0 => u32.has(n, w, k, e0),
    s0 => u => _ => {==})(e)

# the constructor k of the fields vs, as Flow's Val.pack makes it
def pack.view(+k: List<&2, Word(8n)>, vs: Fl.Val) -> Has(Fl.Val.pack(k, vs), k, vs):
  pack.has(Nt.Special.of(k), vs, k, special.named(k))

def S.val.pack(E, k, vs, xs, h, t):
  S.view.val(E, Fl.Val.pack(k, vs), k, vs, xs, pack.view(k, vs), h, t)
