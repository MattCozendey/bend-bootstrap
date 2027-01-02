# selection: the request that is read in the last value of a turn
# ==============================================================
#
# Flow reads Do{req, k} in the pairs of a value (Val.ask). It is the constructor that
# Rt.strict reads (done_read.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ./good_list.bend as Gl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ../../../Shared/proofs/split.bend as By
import ./done_parts.bend as Sdone_p
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2

# Lists
# -----

# vs ends like a list
def end.do(k: List<&2, Word(8n)>, a: Fl.Val, c0: Fl.Val, c1: Fl.Val) -> Fs.Turn:
  Fs.Ask.end(Te.is_eq.do(k), a, Some{Fs.Live{c0, Fl.Val.chain(c1)}})

def end.lab(k: List<&2, Word(8n)>, x: Fl.Val, j: List<&2, Word(8n)>, ws: Fl.Val) -> Fs.Turn:
  Fs.Ask.end(Te.is_eq.do(k), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(ws)}})

def Is.list(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.con{_, w}:
      Is.list(w)
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

def list.of(+vs: Fl.Val, +good: K.Yes(Re.is_good.fields(vs))) -> K.Yes(Is.list(vs)):
  Gl.fields(~(vs => K.Yes(Is.list(vs))), ~({==}), ~(c0 => c1 => _ => ih => ih), vs, good)

# Requests
# --------

# the request with the fields vs; yes: the constructor is Do
def Ask.at(yes: Bool, vs: Fl.Val) -> Fs.Turn:
  match vs:
    case Fl.Val.con{req, Fl.Val.con{+f, Fl.Val.nil{}}}:
      Fs.Ask.if(yes, Fs.Val.bytes(req), f)
    case _:
      Fs.Turn.none{}

def Ask.of(c: Maybe<&2, Fl.View>) -> Fs.Turn:
  match c:
    case Some{Fl.View{+k, vs}}:
      Ask.at(Te.is_eq.do(k), vs)
    case None{}:
      Fs.Turn.none{}

def rest(-yes: Bool, +a: Fl.Val, v: Fl.Val, h: K.Yes(Dr.Is.rest(v))) -> {Fs.Turn.none{} == Ask.at(yes, Fl.Val.con{a, v}) : Fs.Turn}:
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
          K.ff({Fs.Turn.none{} == Ask.at(yes, Te.con.con2(a, c0, c1)) : Fs.Turn}, h)
        case Fl.Val.con{_, _}:
          {==}

# other fields are no request
def other(-yes: Bool, v: Fl.Val, h: K.Yes(Dr.Is.other(v))) -> {Fs.Turn.none{} == Ask.at(yes, v) : Fs.Turn}:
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
      rest(yes, c0, c1, h)

def if.yes(yes: Bool, -bs: Maybe<&2, List<&2, Word(8n)>>, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), bs, f) == Fs.Ask.if(yes, bs, f) : Fs.Turn}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

def if.none(yes: Bool, -f: Fl.Val) -> {Fs.Ask.if(Bool.and(yes, True{}), None{}, f) == Fs.Turn.none{} : Fs.Turn}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

# Pairs
# -----

# the second component of a pair

def Got(+k: List<&2, Word(8n)>, F: Maybe<&2, Fl.Val>) -> Fs.Turn:
  Ask.of(Dr.Pairs(k, F))

# the constructor j with the fields ws after the pairs of x and y, of x, or of none
def more.ctor(e: Bool, +k: List<&2, Word(8n)>, +x: Fl.Val, +y: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{y, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws})))) : Fs.Turn}:
  match e:
    case True{}:
      other(Te.is_eq.do(k), Fl.Val.con{x, Te.con.con3(y, j, ws)}, {==})
    case False{}:
      {==}

def ctor.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, list: K.Yes(Is.list(ws))) ->
  {end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}:
  match ws:
    case Fl.Val.lab{_}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.rfl{}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.opq{}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.ctor{_, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.nat{0n}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.nat{1n+(+c0)}:
      K.ff({Fs.Ask.end(Te.is_eq.do(k), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.nat{1n+c0})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.nat{1n+c0}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.u32{U32{_}}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.word{0n, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.word{1n+(+c0), WCon{+c1, +c2}}:
      K.ff({Fs.Ask.end(Te.is_eq.do(k), x, Some{Fs.Live{Fl.Val.lab{j}, Fl.Val.chain(Fl.Val.word{1n+c0, WCon{c1, c2}})}}) == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, Fl.Val.word{1n+c0, WCon{c1, c2}}}}, 14n))) : Fs.Turn}, list)
    case Fl.Val.odd{_}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.fun{_, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.exp{_, _}:
      K.ff({end.lab(k, x, j, ws) == Got(k, Ds.map.open(x, j, ws)) : Fs.Turn}, list)
    case Fl.Val.nil{}:
      if.yes(Te.is_eq.do(k), Fs.Val.bytes(x), Fl.Val.lab{j})
    case Fl.Val.con{+c0, +c1}:
      %Dr.open.ctor(Ds.leaf.View(j, ws), Nat.is_lt(1n+Fl.Val.length(c1), 14n), Fl.Val.con{Fl.Val.lab{j}, ws}) : {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _)) : Fs.Turn}
      By.bool(Bool.and(Bool.not(Ds.leaf.View(j, ws)), Nat.is_lt(1n+Fl.Val.length(c1), 14n)), e => {Fs.Turn.none{} == Got(k, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{x, vs2}, Fl.Fields.ctor(e, Te.con.lab(j, c0, c1)))) : Fs.Turn}, other(Te.is_eq.do(k), Fl.Val.con{x, Te.con.lab(j, c0, c1)}, {==}), {==})

# a constructor of one field right after the label; b: it is a leaf of an array
def rest.other(b: Bool, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val, h: K.Yes(Dr.Is.last(ws))) -> {Fs.Ask.if(Bool.and(Te.is_eq.do(k), True{}), None{}, y) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Te.con.lab(j, y, ws)))) : Fs.Turn}:
  match b:
    case True{}:
      if.none(Te.is_eq.do(k), y)
    case False{}:
      %other(Te.is_eq.do(k), Te.con.lab(j, y, ws), h) : {Fs.Ask.if(Bool.and(Te.is_eq.do(k), True{}), None{}, y) == _ : Fs.Turn}
      if.none(Te.is_eq.do(k), y)

def ctor.zero(ws: Fl.Val, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) ->
  {Fs.Ask.end(Te.is_eq.do(k), Fl.Val.lab{j}, Fs.Val.live(Fl.Val.chain(ws))) == Got(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n)) : Fs.Turn}:
  match ws:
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
        case Fl.Val.word{1n+(+c02), WCon{+c12, +c2}}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, Fl.Val.word{1n+c02, WCon{c12, c2}}, {==})
        case Fl.Val.odd{+c02}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.fun{+c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.exp{+c02, +c12}:
          rest.other(Te.is_eq.leaf(j), k, j, c0, c1, {==})
        case Fl.Val.nil{}:
          By.bool(Te.is_eq.leaf(j), b => {Fs.Ask.if(Bool.and(Te.is_eq.do(k), True{}), None{}, c0) == Got(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{c0, Fl.Val.nil{}}}))) : Fs.Turn}, if.none(Te.is_eq.do(k), c0), if.yes(Te.is_eq.do(k), None{}, c0))
        case Fl.Val.con{+c02, +c12}:
          By.bool(Nat.is_lt(2n+Fl.Val.length(c12), 15n), e => {Fs.Turn.none{} == Got(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Te.con.con2(c0, c02, c12)})) : Fs.Turn}, other(Te.is_eq.do(k), Fl.Val.con{Fl.Val.lab{j}, Te.con.con2(c0, c02, c12)}, {==}), {==})

def self.one(ws: Fl.Val, +k: List<&2, Word(8n)>, +a: Fl.Val, list: K.Yes(Is.list(ws))) -> {Fs.Ask.end(Te.is_eq.do(k), a, Fs.Val.live(Fl.Val.chain(ws))) == Ask.at(Te.is_eq.do(k), Fl.Val.con{a, ws}) : Fs.Turn}:
  match ws:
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
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.rfl{}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.opq{}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.ctor{_, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.nat{0n}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.nat{1n+(+c02)}:
          K.ff({Fs.Ask.end(Te.is_eq.do(k), a, Some{Fs.Live{c0, Fl.Val.chain(Fl.Val.nat{1n+c02})}}) == Ask.at(Te.is_eq.do(k), Fl.Val.con{a, Fl.Val.con{c0, Fl.Val.nat{1n+c02}}}) : Fs.Turn}, list)
        case Fl.Val.u32{U32{_}}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.word{0n, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.word{1n+(+c02), WCon{+c12, +c2}}:
          K.ff({Fs.Ask.end(Te.is_eq.do(k), a, Some{Fs.Live{c0, Fl.Val.chain(Fl.Val.word{1n+c02, WCon{c12, c2}})}}) == Ask.at(Te.is_eq.do(k), Fl.Val.con{a, Fl.Val.con{c0, Fl.Val.word{1n+c02, WCon{c12, c2}}}}) : Fs.Turn}, list)
        case Fl.Val.odd{_}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.fun{_, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.exp{_, _}:
          K.ff({end.do(k, a, c0, c1) == Ask.at(Te.is_eq.do(k), Te.con.con2(a, c0, c1)) : Fs.Turn}, list)
        case Fl.Val.nil{}:
          if.yes(Te.is_eq.do(k), Fs.Val.bytes(a), c0)
        case Fl.Val.con{_, _}:
          {==}

def tup.ask(a: Fl.Val, +b: Fl.Val, +good: K.Yes(Re.is_good.value(b))) -> {Fs.Val.ask(Fs.Val.live(Te.tup.Q1(a, b))) == Ask.of(Dr.Read(Te.tup.Q1(a, b))) : Fs.Turn}:
  match a:
    case Fl.Val.lab{+c0}:
      match b:
        case Fl.Val.lab{+c04}:
          By.bool(Te2.is_eq.unit(c04), e => {Fs.Turn.none{} == Got(c0, Fl.Fields.end(e)) : Fs.Turn}, {==}, {==})
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, +c04, +c1}:
          +t1 = Te.is_eq.do(c0)
          {\{Fl.Val.lab: c03 => good2 => By.bool(Te2.is_eq.unit(c03), e3 => {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.con{c04, vs2}, Fl.Fields.end(e3))) : Fs.Turn}, {==}, {==}); \{Fl.Val.rfl: good2 => {==}; \{Fl.Val.opq: good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => good2 => {==}; \{Bk.Quan.Q1: +c03 => \{Fl.Val.lab: c02 => good2 => By.bool(Te2.is_eq.unit(c02), e2 => {Fs.Ask.if(Bool.and(t1, e2), Fs.Val.bytes(c04), c03) == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c04, vs3}, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{c03, vs3}, Fl.Fields.end(e2)))) : Fs.Turn}, if.yes(t1, Fs.Val.bytes(c04), c03), By.bool(t1, yes => {Fs.Ask.if(Bool.and(yes, False{}), Fs.Val.bytes(c04), c03) == Fs.Turn.none{} : Fs.Turn}, {==}, {==})); \{Fl.Val.rfl: good2 => {==}; \{Fl.Val.opq: good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => good2 => {==}; \{Bk.Quan.Q1: +c02 => c12 => good2 => By.maybe(Fl.Val, Ds.Strict.fields(12n, c12), F => {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c04, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c03, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{c02, vs22}, F)))) : Fs.Turn}, {==}, vs22 => other(t1, Fl.Val.con{c04, Te.con.con2(c03, c02, vs22)}, {==})); \{Bk.Quan.Q2: _ => _ => good2 => {==}; \{}}}}; \{Fl.Val.ctor: +c02 => +c12 => good2 => (%Dr.open.ctor(Ds.leaf.View(c02, c12), Nat.is_lt(Fl.Val.length(c12), 13n), Fl.Val.con{Fl.Val.lab{c02}, c12}) : {Fs.Turn.none{} == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c04, vs4}, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{c03, vs4}, _))) : Fs.Turn}; more.ctor(Bool.and(Bool.not(Ds.leaf.View(c02, c12)), Nat.is_lt(Fl.Val.length(c12), 13n)), c0, c04, c03, c02, c12)); \{Fl.Val.nat: \{Zero: good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.zero(), Fl.Val.nil{}); \{Succ: c02 => good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.succ(), Te.con.nat(c02)); \{}}}; \{Fl.Val.u32: \{U32: c02 => good2 => more.ctor(True{}, c0, c04, c03, Nt.Name.u32(), Te.con.nil(c02)); \{}}; \{Fl.Val.word: \{Zero: _ => good2 => more.ctor(True{}, c0, c04, c03, Pg.Program.name.wnil(), Fl.Val.nil{}); \{Succ: c02 => \{WCon: c12 => c22 => good2 => more.ctor(True{}, c0, c04, c03, Pg.Program.name.wcon(), Te.con.bool(c12, c02, c22)); \{}}; \{}}}; \{Fl.Val.odd: _ => good2 => {==}; \{Fl.Val.fun: _ => _ => good2 => {==}; \{Fl.Val.exp: _ => _ => good2 => {==}; \{Fl.Val.nil: good2 => {==}; \{Fl.Val.con: _ => _ => good2 => {==}; \{}}}}}}}}}}}}}}; \{Bk.Quan.Q2: _ => _ => good2 => {==}; \{}}}}; \{Fl.Val.ctor: c03 => +c13 => good2 => ctor.one(c13, c0, c04, c03, list.of(c13, K.and.r(Te.is_lt.of2(c13), Re.is_good.fields(c13), good2))); \{Fl.Val.nat: \{Zero: good2 => ctor.one(Fl.Val.nil{}, c0, c04, Nt.Name.zero(), {==}); \{Succ: c03 => good2 => ctor.one(Te.con.nat(c03), c0, c04, Nt.Name.succ(), {==}); \{}}}; \{Fl.Val.u32: \{U32: c03 => good2 => ctor.one(Te.con.nil(c03), c0, c04, Nt.Name.u32(), {==}); \{}}; \{Fl.Val.word: \{Zero: _ => good2 => ctor.one(Fl.Val.nil{}, c0, c04, Pg.Program.name.wnil(), {==}); \{Succ: c03 => \{WCon: c13 => c23 => good2 => ctor.one(Te.con.bool(c13, c03, c23), c0, c04, Pg.Program.name.wcon(), {==}); \{}}; \{}}}; \{Fl.Val.odd: _ => good2 => {==}; \{Fl.Val.fun: _ => _ => good2 => {==}; \{Fl.Val.exp: _ => _ => good2 => {==}; \{Fl.Val.nil: good2 => {==}; \{Fl.Val.con: _ => _ => good2 => {==}; \{}}}}}}}}}}}}}} : @b2: Fl.Val -> @+good2: K.Yes(Re.is_good.value(b2)) -> {Fs.Ask.end(t1, c04, Fs.Val.live(b2)) == Got(c0, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{c04, vs}, Ds.Strict.fields(14n, b2))) : Fs.Turn}}(c1, Sdone_p.tup.b(c04, c1, good))
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{+c04, +c1}:
          ctor.zero(c1, c0, c04)
        case Fl.Val.nat{0n}:
          ctor.zero(Fl.Val.nil{}, c0, Nt.Name.zero())
        case Fl.Val.nat{1n+(+c04)}:
          ctor.zero(Te.con.nat(c04), c0, Nt.Name.succ())
        case Fl.Val.u32{U32{+c04}}:
          ctor.zero(Te.con.nil(c04), c0, Nt.Name.u32())
        case Fl.Val.word{0n, _}:
          ctor.zero(Fl.Val.nil{}, c0, Pg.Program.name.wnil())
        case Fl.Val.word{1n+(+c04), WCon{+c1, +c2}}:
          ctor.zero(Te.con.bool(c1, c04, c2), c0, Pg.Program.name.wcon())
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

# LEMMA: the request that a value is
def ask.read(v: Fl.Val, +good: K.Yes(Re.is_good.value(v))) -> {Fs.Val.ask(Fs.Val.live(v)) == Ask.of(Dr.Read(v)) : Fs.Turn}:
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
      tup.ask(c0, c1, Sdone_p.tup.b(c0, c1, good))
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+c0, +c1}:
      {\{Fl.Val.lab: _ => list2 => {==}; \{Fl.Val.rfl: list2 => {==}; \{Fl.Val.opq: list2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => list2 => {==}; \{Bk.Quan.Q1: _ => _ => list2 => {==}; \{Bk.Quan.Q2: _ => _ => list2 => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => list2 => {==}; \{Fl.Val.nat: \{Zero: list2 => {==}; \{Succ: _ => list2 => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => list2 => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => list2 => {==}; \{Succ: _ => \{WCon: _ => _ => list2 => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => list2 => {==}; \{Fl.Val.fun: _ => _ => list2 => {==}; \{Fl.Val.exp: _ => _ => list2 => {==}; \{Fl.Val.nil: list2 => {==}; \{Fl.Val.con: c02 => c12 => list2 => self.one(c12, c0, c02, list2); \{}}}}}}}}}}}}}} : @vs2: Fl.Val -> @list2: K.Yes(Is.list(vs2)) -> {Fs.Ask.fields(Te.is_eq.do(c0), Fs.Val.live(Fl.Val.chain(vs2))) == Ask.at(Te.is_eq.do(c0), vs2) : Fs.Turn}}(c1, list.of(c1, K.and.r(Te.is_lt.of2(c1), Re.is_good.fields(c1), good)))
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
