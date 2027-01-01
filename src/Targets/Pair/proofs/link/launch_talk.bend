# What main still has to hear after a right row
# =============================================
#
# A right row has at most one word of the user, as the word ends the wait for it. So the responses that are left follow from the talk before the row.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./line.bend as Ln

def Bss() -> Data:
  List<&2, T.Bytes()>

# the responses that are left when the role has its word
def left(main: Bool, w: Ro.Wait, rs: Bss()) -> Bss():
  match main w:
    case True{} Ro.Wait.response{}:
      Ln.after(rs)
    case _ _:
      rs

type Fr is Data:
  Fr{left: Bss(), asked: Bss()}

def fr(main: Bool, +t: Ro.Talk) -> Fr:
  Fr{left(main, W.wait(t), W.rest(t)), W.asked(t)}

# the row is wrong, or it keeps x
def Keeps(m: Maybe<&2, Ro.Heard>, +main: Bool, +x: Fr) -> Data:
  match m:
    case Some{Ro.Heard{+u, _}}:
      {fr(main, u) == x : Fr}
    case None{}:
      Unit

# One command
# -----------

def offered(m: Maybe<&2, Pa.Offer>, +main: Bool, -got: Ro.Blocks(), -sent: Ro.Blocks(), -lent: List<&2, Ro.Spot>, -open: Ro.Table(Ro.Open), -work: Ro.Table(Pa.Offer), -k: U32, +rest: Bss(), +asked: Bss()) ->
  Keeps(Maybe.map(&2, Pa.Offer, Ro.Heard, (+o) => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, Ro.Table.put(~Pa.Offer, work, k, o), rest, asked}, [Ro.Claim.real{o}]}, m), main, Fr{rest, asked}):
  match m main:
    case Some{_} True{}:
      {==}
    case Some{_} False{}:
      {==}
    case None{} _:
      Unit{}

def submit(t: Ro.Talk, +k: U32, l: Maybe<&2, Ro.Landed>) -> Keeps(Ro.Talk.submit(t, k, l), False{}, Fr{W.rest(t), W.asked(t)}):
  match t l:
    case Ro.Talk{_, +sent, +lent, _, +open, +work, +rest, +asked} Some{Ro.Landed{+got, +x}}:
      offered(Ro.Work.new(Ro.Table.get(~Pa.Offer, work, k), x), False{}, got, sent, lent, open, work, k, rest, asked)
    case _ None{}:
      Unit{}

def left.no(w: Ro.Wait, -rs: Bss()) -> {left(False{}, w, rs) == rs : Bss()}:
  match w:
    case Ro.Wait.none{}:
      {==}
    case Ro.Wait.begin{}:
      {==}
    case Ro.Wait.response{}:
      {==}
    case Ro.Wait.any{_}:
      {==}

def map.keeps(-A: Data, m: Maybe<&2, A>, -f: A -> Ro.Heard, +main: Bool, +x: Fr, h: @+a: A -> Keeps(Some{f(a)}, main, x)) -> Keeps(Maybe.map(&2, A, Ro.Heard, f, m), main, x):
  match m:
    case Some{+a}:
      h(a)
    case None{}:
      Unit{}

def bind.keeps(-A: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, Ro.Heard>, +main: Bool, +x: Fr, h: @+a: A -> Keeps(f(a), main, x)) -> Keeps(Maybe.bind(&2, A, Ro.Heard, m, f), main, x):
  match m:
    case Some{+a}:
      h(a)
    case None{}:
      Unit{}

def value(t: Ro.Talk, +k: U32, l: Maybe<&2, Ro.Landed>, +main: Bool) -> Keeps(Ro.Talk.value(t, k, l), main, fr(main, t)):
  match t l:
    case Ro.Talk{_, +sent, +lent, +wait, +open, +work, +rest, +asked} Some{Ro.Landed{+got, +x}}:
      bind.keeps(Ro.Open, Ro.Table.get(~Ro.Open, open, k), o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x)), main, Fr{left(main, wait, rest), asked},
        +o => map.keeps(Fl.Val, Ro.Item.value(x), v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, main, Fr{left(main, wait, rest), asked}, +v => {==}))
    case _ None{}:
      Unit{}

def local(t: Ro.Talk, +k: U32, +main: Bool) -> Keeps(Ro.Talk.local(t, k), main, fr(main, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      map.keeps(Ro.Open, Ro.Table.get(~Ro.Open, open, k), o => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, Nil{}}, main, Fr{left(main, wait, rest), asked}, +o => {==})

def pick.keeps(b: Bool, -m: Ro.Heard, +main: Bool, +x: Fr, h: Keeps(Some{m}, main, x)) -> Keeps(Bool.pick(Maybe<&2, Ro.Heard>, b, Some{m}, None{}), main, x):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def cancel(t: Ro.Talk, +k: U32, +main: Bool) -> Keeps(Ro.Talk.cancel(t, k), main, fr(main, t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      pick.keeps(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, work, k)), Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked}, Nil{}}, main, Fr{left(main, wait, rest), asked}, {==})

def begin(main: Bool, t: Ro.Talk, -i: T.Bytes(), -ns: Bo.Names) -> Keeps(Ro.Say.hear(Ro.Say.begin{i}, main, ns, t), main, fr(main, t)):
  match main t:
    case True{} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _}:
      {==}
    case True{} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _}:
      Unit{}
    case True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, _, _}:
      Unit{}
    case True{} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _}:
      Unit{}
    case False{} _:
      Unit{}

def response(main: Bool, t: Ro.Talk, -r: T.Bytes(), -ns: Bo.Names) -> Keeps(Ro.Say.hear(Ro.Say.response{r}, main, ns, t), main, fr(main, t)):
  match main t:
    case True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{_, _}, _}:
      {==}
    case True{} Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Nil{}, _}:
      Unit{}
    case True{} Ro.Talk{_, _, _, Ro.Wait.none{}, _, _, _, _}:
      Unit{}
    case True{} Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _}:
      Unit{}
    case True{} Ro.Talk{_, _, _, Ro.Wait.any{_}, _, _, _, _}:
      Unit{}
    case False{} _:
      Unit{}

def submitted(main: Bool, +t: Ro.Talk, +k: U32, +h: Ro.Handle<T.Bytes()>, +ns: Bo.Names) -> Keeps(Ro.Say.hear(Ro.Say.submit{k, h}, main, ns, t), main, fr(main, t)):
  match main:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(Bss(), left(False{}, W.wait(t), W.rest(t)), W.rest(t), left.no(W.wait(t), W.rest(t))) : Keeps(Ro.Talk.submit(t, k, Ro.Handle.read(ns, Ro.Talk.got(t), h)), False{}, Fr{_, W.asked(t)})
      submit(t, k, Ro.Handle.read(ns, Ro.Talk.got(t), h))

def canceled(main: Bool, +t: Ro.Talk, +k: U32, -ns: Bo.Names) -> Keeps(Ro.Say.hear(Ro.Say.cancel{k}, main, ns, t), main, fr(main, t)):
  match main:
    case True{}:
      Unit{}
    case False{}:
      cancel(t, k, False{})

def evict(t: Ro.Talk, -cells: List<&2, U32>, main: Bool, -ns: Bo.Names) -> Keeps(Ro.Say.hear(Ro.Say.evict{cells}, main, ns, t), main, fr(main, t)):
  match t main:
    case Ro.Talk{_, _, _, _, _, _, _, _} True{}:
      {==}
    case Ro.Talk{_, _, _, _, _, _, _, _} False{}:
      {==}

def say(s: Ro.Say<T.Bytes()>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk) -> Keeps(Ro.Say.hear(s, main, ns, t), main, fr(main, t)):
  match s:
    case Ro.Say.begin{+i}:
      begin(main, t, i, ns)
    case Ro.Say.response{+r}:
      response(main, t, r, ns)
    case Ro.Say.submit{+k, +h}:
      submitted(main, t, k, h, ns)
    case Ro.Say.cancel{+k}:
      canceled(main, t, k, ns)
    case Ro.Say.local{+k}:
      local(t, k, main)
    case Ro.Say.value{+k, +h}:
      value(t, k, Ro.Handle.read(ns, Ro.Talk.got(t), h), main)
    case Ro.Say.evict{+cells}:
      evict(t, cells, main, ns)
    case Ro.Say.welcome{_}:
      {==}

# A row
# -----

def also(cs: List<&2, Ro.Claim>, m: Maybe<&2, Ro.Heard>, +main: Bool, +x: Fr, h: Keeps(m, main, x)) -> Keeps(Ro.Heard.also(cs, m), main, x):
  match m h:
    case Some{Ro.Heard{_, _}} h1:
      h1
    case None{} _:
      Unit{}

def next(m: Maybe<&2, Ro.Heard>, more: Ro.Talk -> Maybe<&2, Ro.Heard>, +main: Bool, +x: Fr, a: Keeps(m, main, x), h: @+u: Ro.Talk -> Keeps(more(u), main, fr(main, u))) -> Keeps(Ro.Heard.next(m, more), main, x):
  match m a:
    case Some{Ro.Heard{+u, +cs}} +e:
      also(cs, more(u), main, x, (%e : Keeps(more(u), main, _); h(u)))
    case None{} _:
      Unit{}

def ready(t: Ro.Talk, main: Bool) -> Keeps(Ro.Talk.ready(t), main, fr(main, t)):
  match t main:
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, +rest, +asked} +m:
      pick.keeps(Ro.Wait.is_over(Ro.Wait.none{}, open), Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}, m, fr(m, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}), {==})
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, +rest, +asked} True{}:
      pick.keeps(Ro.Wait.is_over(Ro.Wait.any{ts}, open), Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}, True{}, Fr{rest, asked}, {==})
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, +rest, +asked} False{}:
      pick.keeps(Ro.Wait.is_over(Ro.Wait.any{ts}, open), Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}, False{}, Fr{rest, asked}, {==})
    case Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _} _:
      Unit{}
    case Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, _, _} _:
      Unit{}

def says(ss: List<&2, Ro.Say<T.Bytes()>>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk) -> Keeps(Ro.Says.hear(ss, main, ns, t), main, fr(main, t)):
  match ss:
    case Nil{}:
      ready(t, main)
    case Con{+s, +rest}:
      next(Ro.Say.hear(s, main, ns, t), u => Ro.Says.hear(rest, main, ns, u), main, fr(main, t), say(s, main, ns, t), +u => says(rest, main, ns, u))

def left.none(main: Bool, -rs: Bss()) -> {left(main, Ro.Wait.none{}, rs) == rs : Bss()}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

def Fr.left(x: Fr) -> Bss():
  match x:
    case Fr{a, _}:
      a

def Fr.asked(x: Fr) -> Bss():
  match x:
    case Fr{_, a}:
      a

# LAW: v is the talk after the row
def heard(+ss: List<&2, Ro.Say<T.Bytes()>>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk, +v: Ro.Talk, +cs: List<&2, Ro.Claim>, e: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>}, +w: {W.wait(v) == Ro.Wait.none{} : Ro.Wait}) ->
  K.P2({W.rest(v) == left(main, W.wait(t), W.rest(t)) : Bss()}, {W.asked(v) == W.asked(t) : Bss()}):
  +k = {(%e : Keeps(_, main, fr(main, t)); says(ss, main, ns, t)) : {fr(main, v) == fr(main, t) : Fr}}
  Tuple{Equal.trans(Bss(), W.rest(v), left(main, W.wait(v), W.rest(v)), left(main, W.wait(t), W.rest(t)),
      (%Equal.sym(Ro.Wait, W.wait(v), Ro.Wait.none{}, w) : {W.rest(v) == left(main, _, W.rest(v)) : Bss()}; Equal.sym(Bss(), left(main, Ro.Wait.none{}, W.rest(v)), W.rest(v), left.none(main, W.rest(v)))),
      Equal.cong(Fr, Bss(), z => Fr.left(z), fr(main, v), fr(main, t), k)), Equal.cong(Fr, Bss(), z => Fr.asked(z), fr(main, v), fr(main, t), k)}

# What is left, for the outside
# -----------------------------

def Say() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

def quiet(main: Bool, w: Ro.Wait, -rs: Bss(), e: {I.Wait.is_asking(w) == False{} : Bool}) -> {left(main, w, rs) == rs : Bss()}:
  match main w e:
    case True{} Ro.Wait.response{} h:
      K.ft({Ln.after(rs) == rs : Bss()}, h)
    case True{} Ro.Wait.none{} _:
      {==}
    case True{} Ro.Wait.begin{} _:
      {==}
    case True{} Ro.Wait.any{_} _:
      {==}
    case False{} Ro.Wait.none{} _:
      {==}
    case False{} Ro.Wait.begin{} _:
      {==}
    case False{} Ro.Wait.response{} _:
      {==}
    case False{} Ro.Wait.any{_} _:
      {==}

def after.is(rs: Bss(), -ts: Bss(), h: W.Rests(True{}, rs, ts)) -> {Ln.after(rs) == ts : Bss()}:
  match rs h:
    case Con{_, _} h1:
      h1
    case Nil{} h1:
      Empty.absurd({Nil{} == ts : Bss()}, h1)

def left.begin(main: Bool, -rs: Bss()) -> {left(main, Ro.Wait.begin{}, rs) == rs : Bss()}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: main has its word, or it does not wait for one. Then what is left is what the outside has. k: the word
def outside(k: Say(), +main: Bool, +w: Ro.Wait, +rs: Bss(), +ts: Bss(), hr: W.Rests(Maybe.is_some(&2, Ro.Say<L.Body>, k) && Bool.not(I.Wait.is_begin(w)), rs, ts), hq: {k == None{} : Say()} -> {I.Wait.is_asking(w) == False{} : Bool}, +f: R.Fix, +em: {R.Fix.main(f) == main : Bool}, +ew: {W.wait(R.Fix.t(f)) == w : Ro.Wait}, hs: Ln.Speaks(f, k)) ->
  {left(main, w, rs) == ts : Bss()}:
  match k hr hs:
    case None{} +hr1 _:
      Equal.trans(Bss(), left(main, w, rs), rs, ts, quiet(main, w, rs, hq({==})), hr1)
    case Some{Ro.Say.begin{_}} hr1 Tuple{_, Tuple{b, _}}:
      +e = {Equal.trans(Ro.Wait, w, W.wait(R.Fix.t(f)), Ro.Wait.begin{}, Equal.sym(Ro.Wait, W.wait(R.Fix.t(f)), w, ew), b) : {w == Ro.Wait.begin{} : Ro.Wait}}
      %Equal.sym(Ro.Wait, w, Ro.Wait.begin{}, e) : {left(main, _, rs) == ts : Bss()}
      Equal.trans(Bss(), left(main, Ro.Wait.begin{}, rs), rs, ts, left.begin(main, rs), (%e : W.Rests(Bool.not(I.Wait.is_begin(_)), rs, ts); hr1))
    case Some{Ro.Say.response{_}} hr1 Tuple{a, Tuple{b, _}}:
      +e = {Equal.trans(Ro.Wait, w, W.wait(R.Fix.t(f)), Ro.Wait.response{}, Equal.sym(Ro.Wait, W.wait(R.Fix.t(f)), w, ew), b) : {w == Ro.Wait.response{} : Ro.Wait}}
      +m = {Equal.trans(Bool, main, R.Fix.main(f), True{}, Equal.sym(Bool, R.Fix.main(f), main, em), a) : {main == True{} : Bool}}
      %Equal.sym(Bool, main, True{}, m) : {left(_, w, rs) == ts : Bss()}
      %Equal.sym(Ro.Wait, w, Ro.Wait.response{}, e) : {left(True{}, _, rs) == ts : Bss()}
      after.is(rs, ts, (%e : W.Rests(Bool.not(I.Wait.is_begin(_)), rs, ts); hr1))
    case Some{Ro.Say.submit{_, _}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
    case Some{Ro.Say.cancel{_}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
    case Some{Ro.Say.local{_}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
    case Some{Ro.Say.value{_, _}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
    case Some{Ro.Say.evict{_}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
    case Some{Ro.Say.welcome{_}} _ h:
      Empty.absurd({left(main, w, rs) == ts : Bss()}, h)
