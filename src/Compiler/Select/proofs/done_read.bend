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
import ../../../Shared/proofs/nums.bend as Nu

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

# Views of Fl.Val
# ---------------

def at.none(c: Bool, z: Bool, +x: Fl.Val, h1: {None{} == List.at(True{}, True{}, x) : Maybe<&2, List<&2, Word(8n)>>}, h2: {None{} == List.at(True{}, False{}, x) : Maybe<&2, List<&2, Word(8n)>>}, h3: {None{} == List.at(False{}, True{}, x) : Maybe<&2, List<&2, Word(8n)>>}, h4: {None{} == List.at(False{}, False{}, x) : Maybe<&2, List<&2, Word(8n)>>}) -> {None{} == List.at(c, z, x) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      h1
    case True{} False{}:
      h2
    case False{} True{}:
      h3
    case False{} False{}:
      h4

# Fl.Val partitioned into nil, con, or any non-list value (where Val.term(_, True) = Efq, length = 0, List.at = None)
def by.nc(v: Fl.Val, -P: Fl.Val -> Type,
  nil_: P(Fl.Val.nil{}),
  con_: @+a: Fl.Val -> @+b: Fl.Val -> P(Fl.Val.con{a, b}),
  oth_: @+x: Fl.Val ->
    {Is.last(x) == True{} : Bool} ->
    {Is.rest(x) == True{} : Bool} ->
    {Is.other(x) == True{} : Bool} ->
    {Fs.Val.term(x, True{}) == Bk.Term.Efq{} : Bk.Term} ->
    {Fl.Val.length(x) == 0n : Nat} ->
    (@c: Bool -> @z: Bool -> {None{} == List.at(c, z, x) : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@c: Bool -> @z: Bool -> @+a: Fl.Val -> {None{} == List.at(c, z, Fl.Val.con{a, x}) : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@c: Bool -> @z: Bool -> @+a: Fl.Val -> @+b: Fl.Val -> {None{} == List.at(c, z, Fl.Val.con{a, Fl.Val.con{b, x}}) : Maybe<&2, List<&2, Word(8n)>>}) ->
    P(x)) -> P(v):
  match v:
    case Fl.Val.nil{}:
      nil_
    case Fl.Val.con{+a, +b}:
      con_(a, b)
    case Fl.Val.lab{+c0}:
      oth_(Fl.Val.lab{c0}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.lab{c0}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.lab{c0}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.lab{c0}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.rfl{}:
      oth_(Fl.Val.rfl{}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.rfl{}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.rfl{}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.rfl{}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.opq{}:
      oth_(Fl.Val.opq{}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.opq{}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.opq{}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.opq{}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.tup{+q, +c0, +c1}:
      oth_(Fl.Val.tup{q, c0, c1}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.tup{q, c0, c1}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.tup{q, c0, c1}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.tup{q, c0, c1}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.ctor{+c0, +c1}:
      oth_(Fl.Val.ctor{c0, c1}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.ctor{c0, c1}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.ctor{c0, c1}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.ctor{c0, c1}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.nat{+c0}:
      oth_(Fl.Val.nat{c0}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.nat{c0}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.nat{c0}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nat{c0}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.u32{U32{+c0}}:
      oth_(Fl.Val.u32{U32{c0}}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.u32{U32{c0}}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.u32{U32{c0}}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.u32{U32{c0}}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.word{+c0, +c1}:
      oth_(Fl.Val.word{c0, c1}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.word{c0, c1}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.word{c0, c1}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.word{c0, c1}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.odd{+c0}:
      oth_(Fl.Val.odd{c0}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.odd{c0}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.odd{c0}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.odd{c0}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.fun{+c0, +c1}:
      oth_(Fl.Val.fun{c0, c1}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.fun{c0, c1}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.fun{c0, c1}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.fun{c0, c1}}}, {==}, {==}, {==}, {==}))
    case Fl.Val.exp{+c0, +c1}:
      oth_(Fl.Val.exp{c0, c1}, {==}, {==}, {==}, {==}, {==}, c => z => at.none(c, z, Fl.Val.exp{c0, c1}, {==}, {==}, {==}, {==}), c => z => +a => at.none(c, z, Fl.Val.con{a, Fl.Val.exp{c0, c1}}, {==}, {==}, {==}, {==}), c => z => +a => +b => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.exp{c0, c1}}}, {==}, {==}, {==}, {==}))

def last.of(+c: Bool, +z: Bool, +a: Fl.Val, +b: Fl.Val, v: Fl.Val, h: {Is.last(v) == True{} : Bool}) -> {None{} == List.at(c, z, Fl.Val.con{a, Fl.Val.con{b, v}}) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(v, x => {Is.last(x) == True{} : Bool} -> {None{} == List.at(c, z, Fl.Val.con{a, Fl.Val.con{b, x}}) : Maybe<&2, List<&2, Word(8n)>>},
    h0 => K.ff({None{} == List.at(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}) : Maybe<&2, List<&2, Word(8n)>>}, h0),
    +c0 => +c1 => _ => at.none(c, z, Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{c0, c1}}}, {==}, {==}, {==}, {==}),
    +x => _ => _ => _ => _ => _ => _ => _ => f2 => _ => f2(c, z, a, b))(h)

def rest.of(+c: Bool, +z: Bool, +a: Fl.Val, v: Fl.Val, h: {Is.rest(v) == True{} : Bool}) -> {None{} == List.at(c, z, Fl.Val.con{a, v}) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(v, x => {Is.rest(x) == True{} : Bool} -> {None{} == List.at(c, z, Fl.Val.con{a, x}) : Maybe<&2, List<&2, Word(8n)>>},
    _ => at.none(c, z, Fl.Val.con{a, Fl.Val.nil{}}, {==}, {==}, {==}, {==}),
    +c0 => +c1 => h0 => last.of(c, z, a, c0, c1, h0),
    +x => _ => _ => _ => _ => _ => _ => f1 => _ => _ => f1(c, z, a))(h)

def other.of(+c: Bool, +z: Bool, vs: Fl.Val, h: {Is.other(vs) == True{} : Bool}) -> {None{} == List.at(c, z, vs) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(vs, x => {Is.other(x) == True{} : Bool} -> {None{} == List.at(c, z, x) : Maybe<&2, List<&2, Word(8n)>>},
    h0 => K.ff({None{} == List.at(c, z, Fl.Val.nil{}) : Maybe<&2, List<&2, Word(8n)>>}, h0),
    +c0 => +c1 => h0 => rest.of(c, z, c0, c1, h0),
    +x => _ => _ => _ => _ => _ => f0 => _ => _ => _ => f0(c, z))(h)

def other(c: Bool, z: Bool, +vs: Fl.Val, h: {Is.other(vs) == True{} : Bool}) -> {None{} == List.at(c, z, vs) : Maybe<&2, List<&2, Word(8n)>>}:
  match c z:
    case True{} True{}:
      other.of(True{}, True{}, vs, h)
    case True{} False{}:
      other.of(True{}, False{}, vs, h)
    case False{} True{}:
      other.of(False{}, True{}, vs, h)
    case False{} False{}:
      other.of(False{}, False{}, vs, h)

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

# Fl.Val partitioned for reading: lab, tup(Q1), any constructor view, or non-reading other
def by.read(v: Fl.Val, -P: Fl.Val -> Type,
  lab_: @+k: List<&2, Word(8n)> -> P(Fl.Val.lab{k}),
  tup1_: @+a: Fl.Val -> @+b: Fl.Val -> P(Fl.Val.tup{Bk.Quan.Q1{}, a, b}),
  view_: @+x: Fl.Val -> @+j: List<&2, Word(8n)> -> @+ws: Fl.Val ->
    {Fl.Val.view(x) == Some{Fl.View{j, ws}} : Maybe<&2, Fl.View>} ->
    {Fs.Val.term(x, False{}) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})} : Bk.Term} ->
    (@+n: Nat -> {Ds.Strict.fields(1n+n, x) == Ds.Fields.open(Some{Fl.View{j, ws}}, 1n+n) : Maybe<&2, Fl.Val>}) ->
    {Read(x) == Some{Fl.View{j, ws}} : Maybe<&2, Fl.View>} ->
    (@+b: Fl.Val -> {Read(Fl.Val.tup{Bk.Quan.Q1{}, x, b}) == None{} : Maybe<&2, Fl.View>}) ->
    P(x),
  oth_: @+x: Fl.Val ->
    {Fs.Val.bytes(x) == None{} : Maybe<&2, List<&2, Word(8n)>>} ->
    {Read(x) == None{} : Maybe<&2, Fl.View>} ->
    (@+k: List<&2, Word(8n)> -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(x, False{})}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@+k: List<&2, Word(8n)> -> @+a: Fl.Val -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Fs.Val.term(x, False{})}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@+k: List<&2, Word(8n)> -> @+a: Fl.Val -> @+b: Fl.Val -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(b, False{}), Fs.Val.term(x, False{})}}}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@+n: Nat -> {Ds.Strict.fields(1n+n, x) == None{} : Maybe<&2, Fl.Val>}) ->
    (@+b: Fl.Val -> {Fs.Val.bytes(Fl.Val.tup{Bk.Quan.Q1{}, x, b}) == None{} : Maybe<&2, List<&2, Word(8n)>>}) ->
    (@+b: Fl.Val -> {Read(Fl.Val.tup{Bk.Quan.Q1{}, x, b}) == None{} : Maybe<&2, Fl.View>}) ->
    P(x)) -> P(v):
  match v:
    case Fl.Val.lab{+c0}:
      lab_(c0)
    case Fl.Val.tup{Bk.Quan.Q1{}, +c0, +c1}:
      tup1_(c0, c1)
    case Fl.Val.ctor{+c0, +c1}:
      view_(Fl.Val.ctor{c0, c1}, c0, c1, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.nat{0n}:
      view_(Fl.Val.nat{0n}, Nt.Name.zero(), Fl.Val.nil{}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.nat{1n+(+c0)}:
      view_(Fl.Val.nat{1n+c0}, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{c0}, Fl.Val.nil{}}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.u32{U32{+c0}}:
      view_(Fl.Val.u32{U32{c0}}, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{Nu.n32(), c0}, Fl.Val.nil{}}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.word{0n, +c0}:
      view_(Fl.Val.word{0n, c0}, Pg.Program.name.wnil(), Fl.Val.nil{}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.word{1n+(+c0), WCon{True{}, +c2}}:
      view_(Fl.Val.word{1n+c0, WCon{True{}, c2}}, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(True{}), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.word{1n+(+c0), WCon{False{}, +c2}}:
      view_(Fl.Val.word{1n+c0, WCon{False{}, c2}}, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(False{}), Fl.Val.con{Fl.Val.word{c0, c2}, Fl.Val.nil{}}}, {==}, {==}, +n => {==}, {==}, +b => {==})
    case Fl.Val.rfl{}:
      oth_(Fl.Val.rfl{}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.opq{}:
      oth_(Fl.Val.opq{}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +c0, +c1}:
      oth_(Fl.Val.tup{Bk.Quan.Q0{}, c0, c1}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +c0, +c1}:
      oth_(Fl.Val.tup{Bk.Quan.Q2{}, c0, c1}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.odd{+c0}:
      oth_(Fl.Val.odd{c0}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.fun{+c0, +c1}:
      oth_(Fl.Val.fun{c0, c1}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.exp{+c0, +c1}:
      oth_(Fl.Val.exp{c0, c1}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.nil{}:
      oth_(Fl.Val.nil{}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})
    case Fl.Val.con{+c0, +c1}:
      oth_(Fl.Val.con{c0, c1}, {==}, {==}, +k => {==}, +k => +a => {==}, +k => +a => +b => {==}, +n => {==}, +b => {==}, +b => {==})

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
  by.read(b, v => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(v, False{})}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, v)))) : Maybe<&2, List<&2, Word(8n)>>},
    +c0 => end.two(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x, y),
    +c0 => +c1 => more.map(Ds.Strict.fields(12n, c1), k, x, y, c0),
    +v => +c0 => +c1 => _ => +et => ef => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(v, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c0}, Fs.Val.term(c1, True{})}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), _}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Ds.Strict.fields(13n, v)))) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(13n, v), Ds.Fields.open(Some{Fl.View{c0, c1}}, 13n), ef(12n)) :
        {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Maybe<&2, List<&2, Word(8n)>>}
      %open.ctor(Ds.View.leaf(Some{Fl.View{c0, c1}}), Nat.is_lt(Fl.Val.length(c1), 13n), Fl.Val.con{Fl.Val.lab{c0}, c1}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Maybe<&2, List<&2, Word(8n)>>}
      more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{c0, c1}})), Nat.is_lt(Fl.Val.length(c1), 13n)), k, x, y, c0, c1),
    +v => _ => _ => _ => _ => f2 => ef => _ => _ =>
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(13n, v), None{}, ef(12n)) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(v, False{})}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, _))) : Maybe<&2, List<&2, Word(8n)>>}
      f2(k, x, y))

# a constructor after one pair
def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}}}) ==
    Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n))) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(ws, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(w, True{})}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, w}}, 14n))) : Maybe<&2, List<&2, Word(8n)>>},
    two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), x, Fl.Val.lab{j}),
    +c0 => +c1 =>
      %open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}}), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, c1}}) : {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Maybe<&2, List<&2, Word(8n)>>}
      two.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{c0, c1}}})), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), k, x, j, c0, c1),
    +w => +hl => _ => _ => +et => +elen => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, _}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, w}}, 14n))) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Nat, Fl.Val.length(w), 0n, elen) :
        {None{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Bool.pick(Maybe<&2, Fl.Val>, Bool.and(Nat.is_eq(1n, _), Sd.Name.is_eq(j, Sl.Name.leaf())), None{}, Fl.Fields.ctor(Nat.is_lt(_, 14n), Fl.Val.con{Fl.Val.lab{j}, w})))) : Maybe<&2, List<&2, Word(8n)>>}
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{x, Fl.Val.con{Fl.Val.lab{j}, w}}, hl))

# after one pair
def pairs.one(b: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(b, False{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, b))) : Maybe<&2, List<&2, Word(8n)>>}:
  by.read(b, v => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(v, False{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, v))) : Maybe<&2, List<&2, Word(8n)>>},
    +c0 => end.one(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k, x),
    +c0 => +c1 => pairs.two(c1, k, x, c0),
    +v => +c0 => +c1 => _ => +et => ef => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(v, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c0}, Fs.Val.term(c1, True{})}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), _}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, v))) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(14n, v), Ds.Fields.open(Some{Fl.View{c0, c1}}, 14n), ef(13n)) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c0}, Fs.Val.term(c1, True{})}}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Maybe<&2, List<&2, Word(8n)>>}
      ctor.one(c1, k, x, c0),
    +v => _ => _ => _ => f1 => _ => ef => _ => _ =>
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(14n, v), None{}, ef(13n)) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(v, False{})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Maybe<&2, List<&2, Word(8n)>>}
      f1(k, x))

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
  by.nc(ws, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(w, True{})}}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, w}}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>},
    rest.nil(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y),
    +c0 => +c1 => one.ctor(Nat.is_lt(2n+Fl.Val.length(c1), 15n), k, j, y, c0, c1),
    +w => +hl => _ => _ => +et => +elen => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), _}}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, w}}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Nat, Fl.Val.length(w), 0n, elen) :
        {None{} == Got(k, Bool.pick(Maybe<&2, Fl.Val>, Bool.and(Nat.is_eq(1n, 1n+_), Sd.Name.is_eq(j, Sl.Name.leaf())), None{}, Fl.Fields.ctor(Nat.is_lt(1n+_, 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, w}}))) : Maybe<&2, List<&2, Word(8n)>>}
      rest.other(Sd.Name.is_eq(j, Sl.Name.leaf()), k, j, y, w, hl))

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}}) ==
    Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(ws, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(w, True{})}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, w}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>},
    other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.nil{}}, {==}),
    +c0 => +c1 => ctor.rest(c1, k, j, c0),
    +w => _ => +hr => _ => +et => +elen => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, _}}) == Got(k, Ds.Fields.open(Some{Fl.View{j, w}}, 15n)) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Nat, Fl.Val.length(w), 0n, elen) :
        {None{} == Got(k, Bool.pick(Maybe<&2, Fl.Val>, Bool.and(Nat.is_eq(1n, _), Sd.Name.is_eq(j, Sl.Name.leaf())), None{}, Fl.Fields.ctor(Nat.is_lt(_, 15n), Fl.Val.con{Fl.Val.lab{j}, w}))) : Maybe<&2, List<&2, Word(8n)>>}
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{Fl.Val.lab{j}, w}, hr))

# LEMMA: the bytes of the pairs b after the label k
def pairs(b: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(b, False{})}) == Got(k, Ds.Strict.fields(15n, b)) : Maybe<&2, List<&2, Word(8n)>>}:
  by.read(b, v => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(v, False{})}) == Got(k, Ds.Strict.fields(15n, v)) : Maybe<&2, List<&2, Word(8n)>>},
    +c0 => end.zero(Sd.Name.is_eq(c0, Pg.Program.name.unit()), k),
    +c0 => +c1 => pairs.one(c1, k, c0),
    +v => +c0 => +c1 => _ => +et => ef => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(v, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c0}, Fs.Val.term(c1, True{})}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _}) == Got(k, Ds.Strict.fields(15n, v)) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(15n, v), Ds.Fields.open(Some{Fl.View{c0, c1}}, 15n), ef(14n)) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c0}, Fs.Val.term(c1, True{})}}) == Got(k, _) : Maybe<&2, List<&2, Word(8n)>>}
      ctor.zero(c1, k, c0),
    +v => _ => _ => f0 => _ => _ => ef => _ => _ =>
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(15n, v), None{}, ef(14n)) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(v, False{})}) == Got(k, _) : Maybe<&2, List<&2, Word(8n)>>}
      f0(k))

# the fields of a constructor k
def self.two(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(b, False{}), Fs.Val.term(ws, True{})}}}) ==
    List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, ws}}) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(ws, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(b, False{}), Fs.Val.term(w, True{})}}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, w}}) : Maybe<&2, List<&2, Word(8n)>>},
    two.fields(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), a, b),
    +c0 => +c1 => other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, Fl.Val.con{c0, c1}}}, {==}),
    +w => +hl => _ => _ => +et => _ => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(b, False{}), _}}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, w}}) : Maybe<&2, List<&2, Word(8n)>>}
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.con{b, w}}, hl))

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val) ->
  {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Fs.Val.term(ws, True{})}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, ws}) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(ws, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), Fs.Val.term(w, True{})}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, w}) : Maybe<&2, List<&2, Word(8n)>>},
    other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, Fl.Val.nil{}}, {==}),
    +c0 => +c1 => self.two(c1, k, a, c0),
    +w => _ => +hr => _ => +et => _ => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a, False{}), _}}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, w}) : Maybe<&2, List<&2, Word(8n)>>}
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), Fl.Val.con{a, w}, hr))

def self(vs: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), vs) : Maybe<&2, List<&2, Word(8n)>>}:
  by.nc(vs, w => {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(w, True{})}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), w) : Maybe<&2, List<&2, Word(8n)>>},
    none.field(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil())),
    +c0 => +c1 => self.one(c1, k, c0),
    +w => _ => _ => +ho => +et => _ => _ => _ => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(w, True{}), Bk.Term.Efq{}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, _}) == List.at(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), w) : Maybe<&2, List<&2, Word(8n)>>}
      other(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(k, Pg.Program.name.nil()), w, ho))

# pairs whose first component is no label
def tup.bytes(a: Fl.Val, +b: Fl.Val) -> {Fs.Val.bytes(Fl.Val.tup{Bk.Quan.Q1{}, a, b}) == List.of(Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, List<&2, Word(8n)>>}:
  by.read(a, v => {Fs.Val.bytes(Fl.Val.tup{Bk.Quan.Q1{}, v, b}) == List.of(Read(Fl.Val.tup{Bk.Quan.Q1{}, v, b})) : Maybe<&2, List<&2, Word(8n)>>},
    +c0 => pairs(b, c0),
    +c0 => +c1 => {==},
    +v => +j => +ws => _ => +et => _ => _ => fr =>
      %Equal.sym(Bk.Term, Fs.Val.term(v, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}, et) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, _, Fs.Val.term(b, False{})}) == List.of(Read(Fl.Val.tup{Bk.Quan.Q1{}, v, b})) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.View>, Read(Fl.Val.tup{Bk.Quan.Q1{}, v, b}), None{}, fr(b)) :
        {None{} == List.of(_) : Maybe<&2, List<&2, Word(8n)>>}
      {==},
    +v => _ => _ => _ => _ => _ => _ => fb => fr =>
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(Fl.Val.tup{Bk.Quan.Q1{}, v, b}), None{}, fb(b)) :
        {_ == List.of(Read(Fl.Val.tup{Bk.Quan.Q1{}, v, b})) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.View>, Read(Fl.Val.tup{Bk.Quan.Q1{}, v, b}), None{}, fr(b)) :
        {None{} == List.of(_) : Maybe<&2, List<&2, Word(8n)>>}
      {==})

# LEMMA: the bytes that a value is
def bytes.read(v: Fl.Val) -> {Fs.Val.bytes(v) == List.of(Read(v)) : Maybe<&2, List<&2, Word(8n)>>}:
  by.read(v, x => {Fs.Val.bytes(x) == List.of(Read(x)) : Maybe<&2, List<&2, Word(8n)>>},
    +c0 => {==},
    +c0 => +c1 => tup.bytes(c0, c1),
    +x => +j => +ws => _ => +et => _ => +er => _ =>
      %Equal.sym(Bk.Term, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}, et) :
        {Pg.Program.unbytes(_) == List.of(Read(x)) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.View>, Read(x), Some{Fl.View{j, ws}}, er) :
        {Pg.Program.unbytes(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}) == List.of(_) : Maybe<&2, List<&2, Word(8n)>>}
      self(ws, j),
    +x => +eb => +er => _ => _ => _ => _ => _ => _ =>
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(x), None{}, eb) :
        {_ == List.of(Read(x)) : Maybe<&2, List<&2, Word(8n)>>}
      %Equal.sym(Maybe<&2, Fl.View>, Read(x), None{}, er) :
        {None{} == List.of(_) : Maybe<&2, List<&2, Word(8n)>>}
      {==})
