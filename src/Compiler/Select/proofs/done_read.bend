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
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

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
      Pg.Program.unbytes.con(con, Ds.Val.byte(b), Fs.Val.bytes(rest))
    case _ True{} Fl.Val.nil{}:
      Some{Nil{}}
    case _ _ _:
      None{}

def List.of(c: Maybe<&2, Fl.View>) -> Maybe<&2, List<&2, Word(8n)>>:
  match c:
    case Some{Fl.View{+k, vs}}:
      List.at(Te.is_eq.con(k), Te.is_eq.nil(k), vs)
    case None{}:
      c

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

def rest.tt(+a: Fl.Val, v: Fl.Val, h: K.Yes(Is.rest(v))) -> {None{} == List.at(True{}, True{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(True{}, True{}, Te.con.con2(a, c0, c1)) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{_, _}:
          {==}

def rest.tf(+a: Fl.Val, v: Fl.Val, h: K.Yes(Is.rest(v))) -> {None{} == List.at(True{}, False{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(True{}, False{}, Te.con.con2(a, c0, c1)) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{_, _}:
          {==}

def rest.ft(+a: Fl.Val, v: Fl.Val, h: K.Yes(Is.rest(v))) -> {None{} == List.at(False{}, True{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(False{}, True{}, Te.con.con2(a, c0, c1)) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case _:
          {==}
    case _:
      {==}
def rest.ff(+a: Fl.Val, v: Fl.Val, h: K.Yes(Is.rest(v))) -> {None{} == List.at(False{}, False{}, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(False{}, False{}, Te.con.con2(a, c0, c1)) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case _:
          {==}
    case _:
      {==}
def other(c: Bool, z: Bool, +vs: Fl.Val, h: K.Yes(Is.other(vs))) -> {None{} == List.at(c, z, vs) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      match vs:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(True{}, True{}, vs) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{+c0, +c1}:
          rest.tt(c0, c1, h)
    case True{} False{}:
      match vs:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(True{}, False{}, vs) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{+c02, +c12}:
          rest.tf(c02, c12, h)
    case False{} True{}:
      match vs:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(False{}, True{}, vs) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{+c03, +c13}:
          rest.ft(c03, c13, h)
    case False{} False{}:
      match vs:
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          K.ff({None{} == List.at(False{}, False{}, vs) : Maybe<&2, List<&2, Word(8n)>>}, h)
        case Fl.Val.con{+c04, +c14}:
          rest.ff(c04, c14, h)

# no field and two fields: ok says that the pairs end with the label ()
def none.field(c: Bool, z: Bool) -> {Pg.Program.unbytes.nil(Bool.and(z, True{})) == List.at(c, z, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def two.fields(c: Bool, z: Bool, +a: Fl.Val, +b: Fl.Val) -> {Pg.Program.unbytes.con(Bool.and(c, True{}), Pg.Program.unword(8n, Fs.Val.term(a, False{})), Pg.Program.unbytes(Fs.Val.term(b, False{}))) == List.at(c, z, Te.con.con(a, b)) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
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

def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Maybe<&2, List<&2, Word(8n)>>}:
  match e:
    case True{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{x, Te.con.con3(y, j, ws)}, {==})
    case False{}:
      {==}

# a constructor after one pair
def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Te.Tup.Lab(j, ws)}}) ==
    Got(k, Ds.map.open(x, j, ws)) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.rfl{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.opq{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.nat{0n}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{1n+c0}}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.word{0n, +c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con3(x, j, ws), {==})
    case Fl.Val.nil{}:
      two.fields(Te.is_eq.con(k), Te.is_eq.nil(k), x, Fl.Val.lab{j})
    case Fl.Val.con{+c0, +c1}:
      %open.ctor(Ds.leaf.View(j, ws), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, ws}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Maybe<&2, List<&2, Word(8n)>>}
      By.bool(Bool.and(Bool.not(Ds.leaf.View(j, ws)), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), e => {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{x, vs2}, Fl.Fields.ctor(e, Te.con.lab(j, c0, c1)))) : Maybe<&2, List<&2, Word(8n)>>}, other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{x, Te.con.lab(j, c0, c1)}, {==}), {==})

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: K.Yes(Is.last(ws))) ->
  {None{} == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Te.con.lab(j, y, ws)))) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.lab(j, y, ws), h)

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Te.Tup.Lab(j, ws)}) ==
    Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}:
  match ws:
    case Fl.Val.lab{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.rfl{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.opq{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.nat{0n}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nat{1n+c0}}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.word{0n, +c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.word{1n+c0, WCon{c1, c2}}}, {==})
    case Fl.Val.odd{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.nil{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, ws}, {==})
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{+c02}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.rfl{}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.opq{}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q0{}, +c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q1{}, +c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.tup{Bk.Quan.Q2{}, +c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.ctor{+c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.nat{0n}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.nat{1n+(+c02)}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, Fl.Val.nat{1n+c02}, {==})
        case Fl.Val.u32{U32{+c02}}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.word{0n, +c02}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.word{1n+(+c02), WCon{+c12, +c22}}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, Fl.Val.word{1n+c02, WCon{c12, c22}}, {==})
        case Fl.Val.odd{+c02}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.fun{+c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.exp{+c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.nil{}:
          By.bool(Te.is_eq.leaf(j), b => {Pg.Program.unbytes.con(Bool.and(Te.is_eq.con(k), True{}), None{}, Pg.Program.unbytes(Fs.Val.term(c0, False{}))) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, Fl.Val.nil{}}}))) : Maybe<&2, List<&2, Word(8n)>>}, By.bool(Te.is_eq.con(k), c => {Pg.Program.unbytes.con(Bool.and(c, True{}), None{}, Pg.Program.unbytes(Fs.Val.term(c0, False{}))) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==}), two.fields(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.lab{j}, c0))
        case Fl.Val.con{+c02, +c12}:
          By.bool(Nat.is_lt(2n+Fl.Val.length(c12), 15n), e => {None{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Te.con.con2(c0, c02, c12)})) : Maybe<&2, List<&2, Word(8n)>>}, other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{Fl.Val.lab{j}, Te.con.con2(c0, c02, c12)}, {==}), {==})

# LEMMA: the bytes of the pairs b after the label k
def pairs(b: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(b, False{})}) == Got(k, Ds.Strict.fields(15n, b)) : Maybe<&2, List<&2, Word(8n)>>}:
  match b:
    case Fl.Val.lab{+c0}:
      By.bool(Te2.is_eq.unit(c0), e => {Pg.Program.unbytes.nil(Bool.and(Te.is_eq.nil(k), e)) == Got(k, Fl.Fields.end(e)) : Maybe<&2, List<&2, Word(8n)>>}, none.field(Te.is_eq.con(k), Te.is_eq.nil(k)), By.bool(Te.is_eq.nil(k), z => {Pg.Program.unbytes.nil(Bool.and(z, False{})) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==}))
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      match c1:
        case Fl.Val.lab{+c03}:
          By.bool(Te2.is_eq.unit(c03), e3 => {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{c0, vs2}, Fl.Fields.end(e3))) : Maybe<&2, List<&2, Word(8n)>>}, other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Fl.Val.nil{}}, {==}), {==})
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, +c03, +c13}:
          match c13:
            case Fl.Val.lab{+c02}:
              By.bool(Te2.is_eq.unit(c02), e2 => {Pg.Program.unbytes.con(Bool.and(Te.is_eq.con(k), e2), Pg.Program.unword(8n, Fs.Val.term(c0, False{})), Pg.Program.unbytes(Fs.Val.term(c03, False{}))) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c0, vs3}, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c03, vs3}, Fl.Fields.end(e2)))) : Maybe<&2, List<&2, Word(8n)>>}, two.fields(Te.is_eq.con(k), Te.is_eq.nil(k), c0, c03), By.bool(Te.is_eq.con(k), c => {Pg.Program.unbytes.con(Bool.and(c, False{}), Pg.Program.unword(8n, Fs.Val.term(c0, False{})), Pg.Program.unbytes(Fs.Val.term(c03, False{}))) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {==}, {==}))
            case Fl.Val.rfl{}:
              {==}
            case Fl.Val.opq{}:
              {==}
            case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
              {==}
            case Fl.Val.tup{Bk.Quan.Q1{}, +c02, +c12}:
              By.maybe(Fl.Val, Ds.Strict.fields(12n, c12), F => {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c0, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c03, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c02, vs22}, F)))) : Maybe<&2, List<&2, Word(8n)>>}, {==}, vs22 => other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Te.con.con2(c03, c02, vs22)}, {==}))
            case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
              {==}
            case Fl.Val.ctor{+c02, +c12}:
              %open.ctor(Ds.leaf.View(c02, c12), Nat.is_lt(Fl.Val.length(c12), 13n), Fl.Val.con{Fl.Val.lab{c02}, c12}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c0, vs4}, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c03, vs4}, _))) : Maybe<&2, List<&2, Word(8n)>>}
              more.ctor(Bool.and(Bool.not(Ds.leaf.View(c02, c12)), Nat.is_lt(Fl.Val.length(c12), 13n)), k, c0, c03, c02, c12)
            case Fl.Val.nat{0n}:
              more.ctor(True{}, k, c0, c03, Nt.Name.zero(), Fl.Val.nil{})
            case Fl.Val.nat{1n+(+c02)}:
              more.ctor(True{}, k, c0, c03, Nt.Name.succ(), Te.con.nat(c02))
            case Fl.Val.u32{U32{+c02}}:
              more.ctor(True{}, k, c0, c03, Nt.Name.u32(), Te.con.nil(c02))
            case Fl.Val.word{0n, _}:
              more.ctor(True{}, k, c0, c03, Pg.Program.name.wnil(), Fl.Val.nil{})
            case Fl.Val.word{1n+(+c02), WCon{+c12, +c22}}:
              more.ctor(True{}, k, c0, c03, Pg.Program.name.wcon(), Te.con.bool(c12, c02, c22))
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
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{+c03, +c13}:
          ctor.one(c13, k, c0, c03)
        case Fl.Val.nat{0n}:
          ctor.one(Fl.Val.nil{}, k, c0, Nt.Name.zero())
        case Fl.Val.nat{1n+(+c03)}:
          ctor.one(Te.con.nat(c03), k, c0, Nt.Name.succ())
        case Fl.Val.u32{U32{+c03}}:
          ctor.one(Te.con.nil(c03), k, c0, Nt.Name.u32())
        case Fl.Val.word{0n, _}:
          ctor.one(Fl.Val.nil{}, k, c0, Pg.Program.name.wnil())
        case Fl.Val.word{1n+(+c03), WCon{+c13, +c23}}:
          ctor.one(Te.con.bool(c13, c03, c23), k, c0, Pg.Program.name.wcon())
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
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      ctor.zero(c1, k, c0)
    case Fl.Val.nat{0n}:
      ctor.zero(Fl.Val.nil{}, k, Nt.Name.zero())
    case Fl.Val.nat{1n+(+c0)}:
      ctor.zero(Te.con.nat(c0), k, Nt.Name.succ())
    case Fl.Val.u32{U32{+c0}}:
      ctor.zero(Te.con.nil(c0), k, Nt.Name.u32())
    case Fl.Val.word{0n, _}:
      ctor.zero(Fl.Val.nil{}, k, Pg.Program.name.wnil())
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      ctor.zero(Te.con.bool(c1, c0, c2), k, Pg.Program.name.wcon())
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

def self(vs: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Te.Tup.Lab(k, vs)) == List.at(Te.is_eq.con(k), Te.is_eq.nil(k), vs) : Maybe<&2, List<&2, Word(8n)>>}:
  match vs:
    case Fl.Val.lab{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.rfl{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.opq{}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.ctor{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.nat{0n}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.nat{1n+(+c0)}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.nat{1n+c0}, {==})
    case Fl.Val.u32{U32{+c0}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.word{0n, +c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.word{1n+c0, WCon{c1, c2}}, {==})
    case Fl.Val.odd{+c0}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.fun{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.exp{+c0, +c1}:
      other(Te.is_eq.con(k), Te.is_eq.nil(k), vs, {==})
    case Fl.Val.nil{}:
      none.field(Te.is_eq.con(k), Te.is_eq.nil(k))
    case Fl.Val.con{+c0, +c1}:
      match c1:
        case Fl.Val.lab{+c03}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.rfl{}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.opq{}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.tup{Bk.Quan.Q0{}, +c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.tup{Bk.Quan.Q1{}, +c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.tup{Bk.Quan.Q2{}, +c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.ctor{+c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.nat{0n}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.nat{1n+(+c03)}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Fl.Val.nat{1n+c03}}, {==})
        case Fl.Val.u32{U32{+c03}}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.word{0n, +c03}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.word{1n+(+c03), WCon{+c13, +c23}}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Fl.Val.word{1n+c03, WCon{c13, c23}}}, {==})
        case Fl.Val.odd{+c03}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.fun{+c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.exp{+c03, +c13}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.nil{}:
          other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, c1}, {==})
        case Fl.Val.con{+c03, +c13}:
          match c13:
            case Fl.Val.lab{+c02}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.rfl{}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.opq{}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.tup{Bk.Quan.Q0{}, +c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.tup{Bk.Quan.Q1{}, +c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.tup{Bk.Quan.Q2{}, +c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.ctor{+c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.nat{0n}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.nat{1n+(+c02)}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Fl.Val.con{c03, Fl.Val.nat{1n+c02}}}, {==})
            case Fl.Val.u32{U32{+c02}}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.word{0n, +c02}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.word{1n+(+c02), WCon{+c12, +c22}}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Fl.Val.con{c0, Fl.Val.con{c03, Fl.Val.word{1n+c02, WCon{c12, c22}}}}, {==})
            case Fl.Val.odd{+c02}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.fun{+c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.exp{+c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})
            case Fl.Val.nil{}:
              two.fields(Te.is_eq.con(k), Te.is_eq.nil(k), c0, c03)
            case Fl.Val.con{+c02, +c12}:
              other(Te.is_eq.con(k), Te.is_eq.nil(k), Te.con.con2(c0, c03, c13), {==})

# LEMMA: the bytes that a value is
def bytes.read(v: Fl.Val) -> {Fs.Val.bytes(v) == List.of(Read(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      match c0:
        case Fl.Val.lab{+c02}:
          pairs(c1, c02)
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.nat{0n}:
          {==}
        case Fl.Val.nat{1n+(_)}:
          {==}
        case Fl.Val.u32{U32{_}}:
          {==}
        case Fl.Val.word{0n, _}:
          {==}
        case Fl.Val.word{1n+(_), WCon{_, _}}:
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
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      self(c1, c0)
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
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
