# selection: what is read in the last value of a turn
# ===================================================
#
# Rt.done reads a value as a constructor: as the one that it is, or, when it is pairs, as
# Rt.strict reads them (done_spec.bend). Flow reads the same (Val.turn).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ./done_spec.bend as Ds

# The constructor
# ---------------

# the constructor that v is read as
def Val.read(+v: Fl.Val) -> Fl.Val:
  Bool.pick(Fl.Val, Maybe.is_some(&2, Fl.View, Fl.Val.view(v)), v, Ds.Val.strict(v))

# its name and its fields
def Read(+v: Fl.Val) -> Maybe<&2, Fl.View>:
  Fl.Val.view(Val.read(v))

# the pairs that follow the label k, by their fields
def Pairs(k: List<&2, Word(8n)>, vs: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.View>:
  Fl.Val.view(Fl.Norm.of(k, vs))

# Bytes
# -----

# the bytes of a list of the fields vs: Con, or Nil
def List.at(con: Bool, nil: Bool, vs: Fl.Val) -> Maybe<&2, List<&2, Word(8n)>>:
  match con nil vs:
    case True{} _ Fl.Val.con{b, Fl.Val.con{rest, Fl.Val.nil{}}}:
      Pg.Program.unbytes.con(True{}, Ds.Val.byte(b), Fs.Val.bytes(rest))
    case _ True{} Fl.Val.nil{}:
      Some{Nil{}}
    case _ _ _:
      None{}

def List.of(c: Maybe<&2, Fl.View>) -> Maybe<&2, List<&2, Word(8n)>>:
  match c:
    case Some{Fl.View{+k, vs}}:
      List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), vs)
    case None{}:
      None{}

# vs is neither no field nor two
def Is.last(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.nil{}:
      False{}
    case _:
      True{}

def Is.rest(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.con{_, w}:
      Is.last(w)
    case _:
      True{}

def Is.other(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.con{_, w}:
      Is.rest(w)
    case Fl.Val.nil{}:
      False{}
    case _:
      True{}

def last.tt(+a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Is.last(v) == True{} : Bool}) -> {None{} == List.at(True{}, True{}, Fl.Val.con{a, Fl.Val.con{b, v}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(True{}, True{}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      {==}

def rest.tt(+a: Fl.Val, v: Fl.Val, h: {Is.rest(v) == True{} : Bool}) -> {None{} == List.at(True{}, True{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      last.tt(a, c0, c1, h)

def other.tt(v: Fl.Val, h: {Is.other(v) == True{} : Bool}) -> {None{} == List.at(True{}, True{}, v) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(True{}, True{}, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      rest.tt(c0, c1, h)

def last.tf(+a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Is.last(v) == True{} : Bool}) -> {None{} == List.at(True{}, False{}, Fl.Val.con{a, Fl.Val.con{b, v}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(True{}, False{}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      {==}

def rest.tf(+a: Fl.Val, v: Fl.Val, h: {Is.rest(v) == True{} : Bool}) -> {None{} == List.at(True{}, False{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      last.tf(a, c0, c1, h)

def other.tf(v: Fl.Val, h: {Is.other(v) == True{} : Bool}) -> {None{} == List.at(True{}, False{}, v) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(True{}, False{}, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      rest.tf(c0, c1, h)

def last.ft(+a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Is.last(v) == True{} : Bool}) -> {None{} == List.at(False{}, True{}, Fl.Val.con{a, Fl.Val.con{b, v}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(False{}, True{}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      {==}

def rest.ft(+a: Fl.Val, v: Fl.Val, h: {Is.rest(v) == True{} : Bool}) -> {None{} == List.at(False{}, True{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      last.ft(a, c0, c1, h)

def other.ft(v: Fl.Val, h: {Is.other(v) == True{} : Bool}) -> {None{} == List.at(False{}, True{}, v) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(False{}, True{}, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      rest.ft(c0, c1, h)

def last.ff(+a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Is.last(v) == True{} : Bool}) -> {None{} == List.at(False{}, False{}, Fl.Val.con{a, Fl.Val.con{b, v}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(False{}, False{}, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      {==}

def rest.ff(+a: Fl.Val, v: Fl.Val, h: {Is.rest(v) == True{} : Bool}) -> {None{} == List.at(False{}, False{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      last.ff(a, c0, c1, h)

def other.ff(v: Fl.Val, h: {Is.other(v) == True{} : Bool}) -> {None{} == List.at(False{}, False{}, v) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      K.ff({None{} == List.at(False{}, False{}, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Fl.Val.con{+c0, +c1}:
      rest.ff(c0, c1, h)

def other(c: Bool, z: Bool, +vs: Fl.Val, h: {Is.other(vs) == True{} : Bool}) -> {None{} == List.at(c, z, vs) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      other.tt(vs, h)
    case True{} False{}:
      other.tf(vs, h)
    case False{} True{}:
      other.ft(vs, h)
    case False{} False{}:
      other.ff(vs, h)

# no field and two fields: ok says that the pairs end with the label ()
def none.field(c: Bool, z: Bool) -> {Pg.Program.unbytes.nil(Bool.and(z, True{})) == List.at(c, z, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def two.fields(c: Bool, z: Bool, +a: Fl.Val, +b: Fl.Val) -> {Pg.Program.unbytes.con(Bool.and(c, True{}), Pg.Program.unword(8n, Fs.Val.term(a, False{})), Pg.Program.unbytes(Fs.Val.term(b, False{}))) == List.at(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def nil.not(z: Bool) -> {Pg.Program.unbytes.nil(Bool.and(z, False{})) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def con.not(c: Bool, -w: Maybe<&2, Word(8n)>, -bs: Maybe<&2, List<&2, Word(8n)>>) -> {Pg.Program.unbytes.con(Bool.and(c, False{}), w, bs) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# Pairs
# -----
#
# The pairs b after the label k, whose fields are F: the bytes are those of the constructor.

def Got(+k: List<&2, Word(8n)>, F: Maybe<&2, Fl.Val>) -> Maybe<&2, List<&2, Word(8n)>>:
  List.of(Pairs(k, F))

# three fields and more, when there are as many
# a leaf of an array has no fields: as a constructor with too many
def open.ctor(b: Bool, +e: Bool, +vs: Fl.Val) -> {Fl.Fields.ctor(Bool.and(Bool.not(b), e), vs) == Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(e, vs)) : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def more.map(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +z: Fl.Val) ->
  {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{z, vs}, F)))) : Maybe<&2, List<&2, Word(8n)>>}:
  match F:
    case Some{+vs}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{z, vs}}}, {==})
    case None{}:
      {==}

def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.con{Fl.Val.lab{j}, ws}}}, {==})
    case False{}:
      {==}

def two.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val) ->
  {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}}, {==})
    case False{}:
      {==}

def one.ctor(e: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +z: Fl.Val, +ws: Fl.Val) ->
  {None{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}})) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}}, {==})
    case False{}:
      {==}

# the pairs end with a label, which may be ()
def end.zero(e: Bool, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes.nil(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.nil()), e)) == Got(k, Fl.Fields.end(e)) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      none.field(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()))
    case False{}:
      nil.not(Sd.Name.is_eq(k, Pg.Program.name.nil()))

def end.one(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.end(e))) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.nil{}}, {==})
    case False{}:
      {==}

def end.two(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) ->
  {Pg.Program.unbytes.con(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), e), Pg.Program.unword(8n, Fs.Val.term(x, False{})), Pg.Program.unbytes(Fs.Val.term(y, False{}))) ==
    Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.end(e)))) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), x, y)
    case False{}:
      con.not(Sd.Name.is_eq(k, Pg.Program.name.con()), Pg.Program.unword(8n, Fs.Val.term(x, False{})), Pg.Program.unbytes(Fs.Val.term(y, False{})))

# after two pairs
def pairs.two(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(b, False{})}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, b)))) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Fl.Val.lab{+c0}:
      end.two(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x, y)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      more.map(Ds.Strict.fields(12n, c1), k, x, y, c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      %open.ctor(Ds.View.leaf(Some{Fl.View{c0, c1}}), Nat.is_lt(Fl.Val.length(c1), 13n), Fl.Val.con{Fl.Val.lab{c0}, c1}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Maybe<&2, List<&2, Word(8n)>>}
      more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c0, c1}})), Nat.is_lt(Fl.Val.length(c1), 13n)), k, x, y, c0, c1)
    case Fl.Val.nat{0n}:
      more.ctor(True{}, k, x, y, Nt.Name.zero(), Fl.Val.nil{})
    case Fl.Val.nat{1n+(+c0)}:
      more.ctor(True{}, k, x, y, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}})
    case Fl.Val.u32{U32{+c0}}:
      more.ctor(True{}, k, x, y, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}})
    case Fl.Val.word{0n, +c0}:
      more.ctor(True{}, k, x, y, Pg.Program.name.wnil(), Fl.Val.nil{})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      more.ctor(True{}, k, x, y, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}})
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}

# a constructor after one pair
def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}}}) ==
    Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.lab{c0}}}, {==})
    case Fl.Val.rfl{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.rfl{}}}, {==})
    case Fl.Val.opq{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.opq{}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.ctor{c0, c1}}}, {==})
    case Fl.Val.nat{0n}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{0n}}}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{1n+c0}}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.u32{U32{c0}}}}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{0n, c0}}}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.odd{c0}}}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.fun{c0, c1}}}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.exp{c0, c1}}}, {==})
    case Fl.Val.nil{}:
      two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), x, Fl.Val.lab{j})
    case Fl.Val.con{+c0, +c1}:
      %open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Maybe<&2, List<&2, Word(8n)>>}
      two.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), k, x, j, c0, c1)

# after one pair
def pairs.one(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(b, False{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Fl.Val.lab{+c0}:
      end.one(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      pairs.two(c1, k, x, c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      ctor.one(c1, k, x, c0)
    case Fl.Val.nat{0n}:
      ctor.one(Fl.Val.nil{}, k, x, Nt.Name.zero())
    case Fl.Val.nat{1n+(+c0)}:
      ctor.one(Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, k, x, Nt.Name.succ())
    case Fl.Val.u32{U32{+c0}}:
      ctor.one(Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, k, x, Nt.Name.u32())
    case Fl.Val.word{0n, +c0}:
      ctor.one(Fl.Val.nil{}, k, x, Pg.Program.name.wnil())
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      ctor.one(Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, k, x, Pg.Program.name.wcon())
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: {Is.last(ws) == True{} : Bool}) ->
  {None{} == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}, h)

def lab.no(c: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>) -> {Pg.Program.unbytes.con(Bool.and(c, True{}), None{}, bs) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def rest.nil(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Pg.Program.unbytes.con(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), True{}), None{}, Pg.Program.unbytes(Fs.Val.term(y, False{}))) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.nil{}}}))) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      lab.no(Sd.Name.is_eq(k, Pg.Program.name.con()), Pg.Program.unbytes(Fs.Val.term(y, False{})))
    case False{}:
      two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.lab{j}, y)

# a constructor right after the label
def ctor.rest(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(ws, True{})}}}) ==
    Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, ws}}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.lab{c0}, {==})
    case Fl.Val.rfl{}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.rfl{}, {==})
    case Fl.Val.opq{}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.opq{}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.ctor{c0, c1}, {==})
    case Fl.Val.nat{0n}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.nat{0n}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.nat{1n+c0}, {==})
    case Fl.Val.u32{U32{+c0}}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.u32{U32{c0}}, {==})
    case Fl.Val.word{0n, +c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.word{0n, c0}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.word{1n+c0, WCon{c1, c2}}, {==})
    case Fl.Val.odd{+c0}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.odd{c0}, {==})
    case Fl.Val.fun{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.fun{c0, c1}, {==})
    case Fl.Val.exp{+c0, +c1}:
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, Fl.Val.exp{c0, c1}, {==})
    case Fl.Val.nil{}:
      rest.nil(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y)
    case Fl.Val.con{+c0, +c1}:
      one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1)

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}}) ==
    Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.lab{c0}}, {==})
    case Fl.Val.rfl{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.rfl{}}, {==})
    case Fl.Val.opq{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.opq{}}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.ctor{c0, c1}}, {==})
    case Fl.Val.nat{0n}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{0n}}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{1n+c0}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.u32{U32{c0}}}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{0n, c0}}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{1n+c0, WCon{c1, c2}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.odd{c0}}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.fun{c0, c1}}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.exp{c0, c1}}, {==})
    case Fl.Val.nil{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nil{}}, {==})
    case Fl.Val.con{+c0, +c1}:
      ctor.rest(c1, k, j, c0)

# LEMMA: the bytes of the pairs b after the label k
def pairs(b: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(b, False{})}) == Got(k, Ds.Strict.fields(15n, b)) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Fl.Val.lab{+c0}:
      end.zero(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      pairs.one(c1, k, c0)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      ctor.zero(c1, k, c0)
    case Fl.Val.nat{0n}:
      ctor.zero(Fl.Val.nil{}, k, Nt.Name.zero())
    case Fl.Val.nat{1n+(+c0)}:
      ctor.zero(Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, k, Nt.Name.succ())
    case Fl.Val.u32{U32{+c0}}:
      ctor.zero(Fl.Val.con{Fl.Val.word{32n, c0}, Fl.Val.nil{}}, k, Nt.Name.u32())
    case Fl.Val.word{0n, +c0}:
      ctor.zero(Fl.Val.nil{}, k, Pg.Program.name.wnil())
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      ctor.zero(Fl.Val.con{Fl.Val.bool(c1), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, k, Pg.Program.name.wcon())
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}

# the fields of a constructor k
def self.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(b, False{}), Fs.Val.term(ws, True{})}}}) ==
    List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, ws}}) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.lab{c0}}}, {==})
    case Fl.Val.rfl{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.rfl{}}}, {==})
    case Fl.Val.opq{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.opq{}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.ctor{c0, c1}}}, {==})
    case Fl.Val.nat{0n}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{0n}}}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{1n+c0}}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.u32{U32{c0}}}}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{0n, c0}}}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.odd{c0}}}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.fun{c0, c1}}}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.exp{c0, c1}}}, {==})
    case Fl.Val.nil{}:
      two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), a, b)
    case Fl.Val.con{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{c0, c1}}}, {==})

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Fs.Val.term(ws, True{})}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, ws}) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.lab{c0}}, {==})
    case Fl.Val.rfl{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.rfl{}}, {==})
    case Fl.Val.opq{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.opq{}}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.ctor{c0, c1}}, {==})
    case Fl.Val.nat{0n}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.nat{0n}}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.nat{1n+c0}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.u32{U32{c0}}}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.word{0n, c0}}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.word{1n+c0, WCon{c1, c2}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.odd{c0}}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.fun{c0, c1}}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.exp{c0, c1}}, {==})
    case Fl.Val.nil{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.nil{}}, {==})
    case Fl.Val.con{+c0, +c1}:
      self.two(c1, k, a, c0)

def self(vs: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), vs) : Maybe<&2, List<&2, Word(8n)>>}:
  match vs:
    case Fl.Val.lab{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.lab{c0}, {==})
    case Fl.Val.rfl{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.rfl{}, {==})
    case Fl.Val.opq{}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.opq{}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.tup{Bk.Quan.Q1{}, c0, c1}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.ctor{c0, c1}, {==})
    case Fl.Val.nat{0n}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.nat{0n}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.nat{1n+c0}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.u32{U32{c0}}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.word{0n, c0}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.word{1n+c0, WCon{c1, c2}}, {==})
    case Fl.Val.odd{+c0}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.odd{c0}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.fun{c0, c1}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.exp{c0, c1}, {==})
    case Fl.Val.nil{}:
      none.field(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()))
    case Fl.Val.con{+c0, +c1}:
      self.one(c1, k, c0)

# pairs whose first component is no label
def tup.bytes(a: Fl.Val, +b: Fl.Val) -> {Fs.Val.bytes(Fl.Val.tup{Bk.Quan.Q1{}, a, b}) == List.of(Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, List<&2, Word(8n)>>}:
  match a:
    case Fl.Val.lab{+c0}:
      pairs(b, c0)
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}

# LEMMA: the bytes that a value is
def bytes.read(v: Fl.Val) -> {Fs.Val.bytes(v) == List.of(Read(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{+c0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      tup.bytes(c0, c1)
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      self(c1, c0)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+c0)}:
      {==}
    case Fl.Val.u32{U32{+c0}}:
      {==}
    case Fl.Val.word{0n, +c0}:
      {==}
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      {==}
    case Fl.Val.odd{+c0}:
      {==}
    case Fl.Val.fun{+c0, +c1}:
      {==}
    case Fl.Val.exp{+c0, +c1}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      {==}
