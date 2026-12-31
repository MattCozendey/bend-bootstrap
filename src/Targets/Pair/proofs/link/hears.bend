# A row that is heard
# ===================
#
# Says.hear asks at its end whether the role can go on. Here is a row that is not at its end: one command more, and then the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne

def Say() -> Data:
  Ro.Say<L.Body>

def Claims() -> Data:
  List<&2, Ro.Claim>

def Heard() -> Data:
  Maybe<&2, Ro.Heard>

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# the command with its bytes
def with(s: Say(), +h: Heap()) -> Ro.Say<T.Bytes()>:
  Ne.Say.of(~T.Bytes(), ~Nil{}, s, h)

def heard(ss: List<&2, Say()>, +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk) -> Heard():
  match ss:
    case Nil{}:
      Some{Ro.Heard{t, Nil{}}}
    case Con{+s, r}:
      Ro.Heard.next(Ro.Say.hear(with(s, h), main, ns, t), (+u) => heard(r, main, ns, h, u))

def app(cs: Claims(), ds: Claims()) -> Claims():
  List.append(&2, Ro.Claim, cs, ds)

def talk.of(m: Heard(), +d: Ro.Talk) -> Ro.Talk:
  match m:
    case Some{Ro.Heard{u, _}}:
      u
    case None{}:
      d

def claims.of(m: Heard()) -> Claims():
  match m:
    case Some{Ro.Heard{_, cs}}:
      cs
    case None{}:
      Nil{}

def next.with(z: Heard(), +r: List<&2, Say()>, +s: Say(), +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +c1: Claims(), +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ds: Claims(), +ez: {heard(r, main, ns, h, t) == z : Heard()}, +e: {Ro.Heard.also(c1, z) == Some{Ro.Heard{u, cs}} : Heard()},
  ih: @+es: Claims() -> {heard(r, main, ns, h, t) == Some{Ro.Heard{u, es}} : Heard()} -> {heard(List.append(&2, Say(), r, [s]), main, ns, h, t) == Some{Ro.Heard{v, app(es, ds)}} : Heard()}) ->
  {Ro.Heard.also(c1, heard(List.append(&2, Say(), r, [s]), main, ns, h, t)) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}:
  match z:
    case None{}:
      K.none.some(Ro.Heard, {Ro.Heard.also(c1, heard(List.append(&2, Say(), r, [s]), main, ns, h, t)) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}, Ro.Heard{u, cs}, e)
    case Some{Ro.Heard{+y, +es}}:
      +ey = {Equal.cong(Heard(), Ro.Talk, m => talk.of(m, t), Some{Ro.Heard{y, app(c1, es)}}, Some{Ro.Heard{u, cs}}, e) : {y == u : Ro.Talk}}
      +ec = {Equal.cong(Heard(), Claims(), m => claims.of(m), Some{Ro.Heard{y, app(c1, es)}}, Some{Ro.Heard{u, cs}}, e) : {app(c1, es) == cs : Claims()}}
      %Equal.sym(Heard(), heard(List.append(&2, Say(), r, [s]), main, ns, h, t), Some{Ro.Heard{v, app(es, ds)}}, ih(es)((%ey : {heard(r, main, ns, h, t) == Some{Ro.Heard{_, es}} : Heard()}; ez))) : {Ro.Heard.also(c1, _) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}
      %ec : {Some{Ro.Heard{v, app(c1, app(es, ds))}} == Some{Ro.Heard{v, app(_, ds)}} : Heard()}
      Equal.cong(Claims(), Heard(), x => Some{Ro.Heard{v, x}}, app(c1, app(es, ds)), app(app(c1, es), ds), Equal.sym(Claims(), app(app(c1, es), ds), app(c1, app(es, ds)), K.app.assoc(Ro.Claim, c1, es, ds)))

def next.last(m: Heard(), +r: List<&2, Say()>, +s: Say(), +main: Bool, +ns: Bo.Names, +h: Heap(), +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ds: Claims(), e: {Ro.Heard.next(m, (+t) => heard(r, main, ns, h, t)) == Some{Ro.Heard{u, cs}} : Heard()},
  ih: @+t: Ro.Talk -> @+es: Claims() -> {heard(r, main, ns, h, t) == Some{Ro.Heard{u, es}} : Heard()} -> {heard(List.append(&2, Say(), r, [s]), main, ns, h, t) == Some{Ro.Heard{v, app(es, ds)}} : Heard()}) ->
  {Ro.Heard.next(m, (+t) => heard(List.append(&2, Say(), r, [s]), main, ns, h, t)) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}:
  match m:
    case None{}:
      K.none.some(Ro.Heard, {None{} == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}, Ro.Heard{u, cs}, e)
    case Some{Ro.Heard{+t, +c1}}:
      next.with(heard(r, main, ns, h, t), r, s, main, ns, h, t, c1, u, cs, v, ds, {==}, e, ih(t))

def one.last(m: Heard(), +v: Ro.Talk, +ds: Claims(), e: {m == Some{Ro.Heard{v, ds}} : Heard()}) -> {Ro.Heard.next(m, (+t) => Some{Ro.Heard{t, Nil{}}}) == Some{Ro.Heard{v, ds}} : Heard()}:
  %Equal.sym(Heard(), m, Some{Ro.Heard{v, ds}}, e) : {Ro.Heard.next(_, (+t) => Some{Ro.Heard{t, Nil{}}}) == Some{Ro.Heard{v, ds}} : Heard()}
  Equal.cong(Claims(), Heard(), x => Some{Ro.Heard{v, x}}, app(ds, Nil{}), ds, K.app.nil(Ro.Claim, ds))

def nil.last(+s: Say(), +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ds: Claims(), et: {t == u : Ro.Talk}, ec: {Nil{} == cs : Claims()}, f: {Ro.Say.hear(with(s, h), main, ns, u) == Some{Ro.Heard{v, ds}} : Heard()}) ->
  {Ro.Heard.next(Ro.Say.hear(with(s, h), main, ns, t), (+y) => Some{Ro.Heard{y, Nil{}}}) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}:
  %ec : {Ro.Heard.next(Ro.Say.hear(with(s, h), main, ns, t), (+y) => Some{Ro.Heard{y, Nil{}}}) == Some{Ro.Heard{v, app(_, ds)}} : Heard()}
  one.last(Ro.Say.hear(with(s, h), main, ns, t), v, ds, (%Equal.sym(Ro.Talk, t, u, et) : {Ro.Say.hear(with(s, h), main, ns, _) == Some{Ro.Heard{v, ds}} : Heard()}; f))

# LAW: a row with one command more
def last(ss: List<&2, Say()>, +s: Say(), +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ds: Claims(), +e: {heard(ss, main, ns, h, t) == Some{Ro.Heard{u, cs}} : Heard()}, +f: {Ro.Say.hear(with(s, h), main, ns, u) == Some{Ro.Heard{v, ds}} : Heard()}) ->
  {heard(List.append(&2, Say(), ss, [s]), main, ns, h, t) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}:
  match ss:
    case Nil{}:
      +et = {Equal.cong(Heard(), Ro.Talk, m => talk.of(m, t), Some{Ro.Heard{t, Nil{}}}, Some{Ro.Heard{u, cs}}, e) : {t == u : Ro.Talk}}
      nil.last(s, main, ns, h, t, u, cs, v, ds, et, Equal.cong(Heard(), Claims(), m => claims.of(m), Some{Ro.Heard{t, Nil{}}}, Some{Ro.Heard{u, cs}}, e), f)
    case Con{+x, +r}:
      next.last(Ro.Say.hear(with(x, h), main, ns, t), r, s, main, ns, h, u, cs, v, ds, e, +y => +es => z => last(r, s, main, ns, h, y, u, es, v, ds, z, f))

# The end of a row
# ----------------

def ready.with(z: Heard(), +r: List<&2, Say()>, +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +c1: Claims(), +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ez: {heard(r, main, ns, h, t) == z : Heard()}, +e: {Ro.Heard.also(c1, z) == Some{Ro.Heard{u, cs}} : Heard()},
  ih: @+es: Claims() -> {heard(r, main, ns, h, t) == Some{Ro.Heard{u, es}} : Heard()} -> {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t) == Some{Ro.Heard{v, app(es, Nil{})}} : Heard()}) ->
  {Ro.Heard.also(c1, Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t)) == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}:
  match z:
    case None{}:
      K.none.some(Ro.Heard, {Ro.Heard.also(c1, Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t)) == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}, Ro.Heard{u, cs}, e)
    case Some{Ro.Heard{+y, +es}}:
      +ey = {Equal.cong(Heard(), Ro.Talk, m => talk.of(m, t), Some{Ro.Heard{y, app(c1, es)}}, Some{Ro.Heard{u, cs}}, e) : {y == u : Ro.Talk}}
      +ec = {Equal.cong(Heard(), Claims(), m => claims.of(m), Some{Ro.Heard{y, app(c1, es)}}, Some{Ro.Heard{u, cs}}, e) : {app(c1, es) == cs : Claims()}}
      %Equal.sym(Heard(), Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t), Some{Ro.Heard{v, app(es, Nil{})}}, ih(es)((%ey : {heard(r, main, ns, h, t) == Some{Ro.Heard{_, es}} : Heard()}; ez))) : {Ro.Heard.also(c1, _) == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}
      %ec : {Some{Ro.Heard{v, app(c1, app(es, Nil{}))}} == Some{Ro.Heard{v, app(_, Nil{})}} : Heard()}
      Equal.cong(Claims(), Heard(), x => Some{Ro.Heard{v, x}}, app(c1, app(es, Nil{})), app(app(c1, es), Nil{}), Equal.sym(Claims(), app(app(c1, es), Nil{}), app(c1, app(es, Nil{})), K.app.assoc(Ro.Claim, c1, es, Nil{})))

def ready.next(m: Heard(), +r: List<&2, Say()>, +main: Bool, +ns: Bo.Names, +h: Heap(), +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, e: {Ro.Heard.next(m, (+t) => heard(r, main, ns, h, t)) == Some{Ro.Heard{u, cs}} : Heard()},
  ih: @+t: Ro.Talk -> @+es: Claims() -> {heard(r, main, ns, h, t) == Some{Ro.Heard{u, es}} : Heard()} -> {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t) == Some{Ro.Heard{v, app(es, Nil{})}} : Heard()}) ->
  {Ro.Heard.next(m, t => Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, r, h), main, ns, t)) == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}:
  match m:
    case None{}:
      K.none.some(Ro.Heard, {None{} == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}, Ro.Heard{u, cs}, e)
    case Some{Ro.Heard{+t, +c1}}:
      ready.with(heard(r, main, ns, h, t), r, main, ns, h, t, c1, u, cs, v, {==}, e, ih(t))

# LAW: a row after which the role can go on is right
def ready(ss: List<&2, Say()>, +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +e: {heard(ss, main, ns, h, t) == Some{Ro.Heard{u, cs}} : Heard()}, +f: {Ro.Talk.ready(u) == Some{Ro.Heard{v, Nil{}}} : Heard()}) ->
  {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h), main, ns, t) == Some{Ro.Heard{v, app(cs, Nil{})}} : Heard()}:
  match ss:
    case Nil{}:
      %Equal.cong(Heard(), Claims(), m => claims.of(m), Some{Ro.Heard{t, Nil{}}}, Some{Ro.Heard{u, cs}}, e) : {Ro.Talk.ready(t) == Some{Ro.Heard{v, app(_, Nil{})}} : Heard()}
      %Equal.sym(Ro.Talk, t, u, Equal.cong(Heard(), Ro.Talk, m => talk.of(m, t), Some{Ro.Heard{t, Nil{}}}, Some{Ro.Heard{u, cs}}, e)) : {Ro.Talk.ready(_) == Some{Ro.Heard{v, Nil{}}} : Heard()}
      f
    case Con{+x, +r}:
      ready.next(Ro.Say.hear(with(x, h), main, ns, t), r, main, ns, h, u, cs, v, e, +y => +es => z => ready(r, main, ns, h, y, u, es, v, z, f))

# The commands of a line
# ----------------------

def says.append(ps: List<&2, L.Put>, +xs: List<&2, Say()>, +ys: List<&2, Say()>) -> {L.Puts.says(ps, List.append(&2, Say(), xs, ys)) == List.append(&2, Say(), L.Puts.says(ps, xs), ys) : List<&2, Say()>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      says.append(r, Con{L.Put.say(p), xs}, ys)

def says.last(+p: L.Put, +rev: List<&2, L.Put>) -> {L.Puts.says(Con{p, rev}, Nil{}) == List.append(&2, Say(), L.Puts.says(rev, Nil{}), [L.Put.say(p)]) : List<&2, Say()>}:
  says.append(rev, Nil{}, [L.Put.say(p)])

# LAW: a line with one command more
def put(+p: L.Put, +rev: List<&2, L.Put>, +main: Bool, +ns: Bo.Names, +h: Heap(), +t: Ro.Talk, +u: Ro.Talk, +cs: Claims(), +v: Ro.Talk, +ds: Claims(), e: {heard(L.Puts.says(rev, Nil{}), main, ns, h, t) == Some{Ro.Heard{u, cs}} : Heard()},
  f: {Ro.Say.hear(with(L.Put.say(p), h), main, ns, u) == Some{Ro.Heard{v, ds}} : Heard()}) -> {heard(L.Puts.says(Con{p, rev}, Nil{}), main, ns, h, t) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}:
  %Equal.sym(List<&2, Say()>, L.Puts.says(Con{p, rev}, Nil{}), List.append(&2, Say(), L.Puts.says(rev, Nil{}), [L.Put.say(p)]), says.last(p, rev)) : {heard(_, main, ns, h, t) == Some{Ro.Heard{v, app(cs, ds)}} : Heard()}
  last(L.Puts.says(rev, Nil{}), L.Put.say(p), main, ns, h, t, u, cs, v, ds, e, f)

# What one may count on
# ---------------------

def hold.append(+r: Ro.Run, cs: Claims(), -ds: Claims(), a: Ro.Claims.hold(r, cs), b: Ro.Claims.hold(r, ds)) -> Ro.Claims.hold(r, app(cs, ds)):
  match cs a:
    case Nil{} _:
      b
    case Con{+c, +rest} Tuple{x, y}:
      Tuple{x, hold.append(r, rest, ds, y, b)}
