# roles: what a row does to the calls of a talk
# =============================================
#
# FACT pull: a right row makes the talk u of the talk t. Then the claims of the row say that the run has each call of u itself, and each list us for
# the calls of u comes from one for the calls of t (From of work_lists.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./queue_facts.bend as Qf
import ./state.bend as Sa
import ./work_real.bend as Re
import ./work_lists.bend as Li

# The commands
# ------------

def Hd(+u: Ro.Talk, +cs: Li.Claims()) -> Ro.Heard:
  Ro.Heard{u, cs}

def heard.work(h: Ro.Heard) -> Li.Tab():
  match h:
    case Ro.Heard{t, _}: Sa.Talk.work(t)

def heard.talk(h: Ro.Heard) -> Ro.Talk:
  match h:
    case Ro.Heard{t, _}: t

def heard.claims(h: Ro.Heard) -> Li.Claims():
  match h:
    case Ro.Heard{_, cs}: cs

def Is(+h: Ro.Heard, +u: Ro.Talk, +cs: Li.Claims()) -> Data:
  {Some{h} == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}

def is.work(+h: Ro.Heard, +u: Ro.Talk, +cs: Li.Claims(), +e: Is(h, u, cs)) -> {Sa.Talk.work(u) == heard.work(h) : Li.Tab()}:
  Equal.sym(Li.Tab(), heard.work(h), Sa.Talk.work(u), Equal.cong(Ro.Heard, Li.Tab(), x => heard.work(x), h, Ro.Heard{u, cs}, K.some.inj(Ro.Heard, h, Ro.Heard{u, cs}, e)))

def is.claims(+h: Ro.Heard, +u: Ro.Talk, +cs: Li.Claims(), +e: Is(h, u, cs)) -> {cs == heard.claims(h) : Li.Claims()}:
  Equal.sym(Li.Claims(), heard.claims(h), cs, Equal.cong(Ro.Heard, Li.Claims(), x => heard.claims(x), h, Ro.Heard{u, cs}, K.some.inj(Ro.Heard, h, Ro.Heard{u, cs}, e)))

def No(+u: Ro.Talk, +cs: Li.Claims()) -> Data:
  {None{} == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}

def no(-G: Type, +u: Ro.Talk, +cs: Li.Claims(), e: No(u, cs)) -> G:
  K.none.some(Ro.Heard, G, Ro.Heard{u, cs}, e)

def submit.if(m: Maybe<&2, Pa.Offer>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), +e: {Maybe.map(&2, Pa.Offer, Ro.Heard, (+o) => Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, Li.Put(work, k, o), rest, asked}, [Ro.Claim.real{o}]}, m) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match m e:
    case Some{+o} +e1:
      +h = {Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, Li.Put(work, k, o), rest, asked}, [Ro.Claim.real{o}]} : Ro.Heard}
      Inr{Inr{(k, (o, (is.work(h, u, cs, e1), is.claims(h, u, cs, e1))))}}
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def submit.at(l: Maybe<&2, Ro.Landed>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), e: {Ro.Talk.submit(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, k, l) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match l e:
    case Some{Ro.Landed{+got2, +x}} e1: submit.if(Ro.Work.new(Li.Get(work, k), x), got2, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def cancel.at(b: Bool, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), +e: {Bool.pick(Maybe<&2, Ro.Heard>, b, Some{Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Li.Del(work, k), rest, asked}, Nil{}}}, None{}) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match b e:
    case True{} +e1: Inr{Inl{(k, is.work(Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Li.Del(work, k), rest, asked}, Nil{}}, u, cs, e1))}}
    case False{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def local.at(m: Maybe<&2, Ro.Open>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), +e: {Maybe.map(&2, Ro.Open, Ro.Heard, _ => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, Nil{}}, m) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match m e:
    case Some{+o} +e1: Inl{is.work(Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, Nil{}}, u, cs, e1)}
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def value.if(m: Maybe<&2, Fl.Val>, +o: Ro.Open, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), +e: {Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, m) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match m e:
    case Some{+v} +e1: Inl{is.work(Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, u, cs, e1)}
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def value.open(m: Maybe<&2, Ro.Open>, +x: Maybe<&2, B.Item>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(),
  e: {Maybe.bind(&2, Ro.Open, Ro.Heard, m, o => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked}, [Ro.Claim.gives{Ro.Open.offer(o), v}]}, Ro.Item.value(x))) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match m e:
    case Some{+o} e1: value.if(Ro.Item.value(x), o, got, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

def value.at(l: Maybe<&2, Ro.Landed>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +k: U32, +u: Ro.Talk, +cs: Li.Claims(), e: {Ro.Talk.value(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, k, l) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(work, Sa.Talk.work(u), cs):
  match l e:
    case Some{Ro.Landed{+got2, +x}} e1: value.open(Ro.Table.get(~Ro.Open, open, k), x, got2, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case None{} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)

# FACT: a command keeps the calls, or takes one away, or adds one that it claims
def say.moved(s: Ro.Say<T.Bytes()>, +ns: B.Names, t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), e: {Ro.Say.hear(s, False{}, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Li.Moved(Sa.Talk.work(t), Sa.Talk.work(u), cs):
  match s t e:
    case Ro.Say.begin{_} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)
    case Ro.Say.response{_} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: no(Li.Moved(work, Sa.Talk.work(u), cs), u, cs, e1)
    case Ro.Say.submit{+k, +h} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: submit.at(Ro.Handle.read(ns, got, h), got, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case Ro.Say.cancel{+k} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: cancel.at(Maybe.is_some(&2, Pa.Offer, Li.Get(work, k)), got, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case Ro.Say.local{+k} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: local.at(Ro.Table.get(~Ro.Open, open, k), got, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case Ro.Say.value{+k, +h} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: value.at(Ro.Handle.read(ns, got, h), got, sent, lent, wait, open, work, rest, asked, k, u, cs, e1)
    case Ro.Say.evict{+cells} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +e1: Inl{is.work(Ro.Heard{Ro.Talk{Ro.Table.cut(~B.Item, cells, got), sent, lent, wait, open, work, rest, asked}, Nil{}}, u, cs, e1)}
    case Ro.Say.welcome{_} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +e1: Inl{is.work(Ro.Heard{Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Nil{}}, u, cs, e1)}

# The claims, as data
# -------------------

def Owns(+run: Ro.Run, cs: Li.Claims()) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Ro.Claim.real{+o}, rest}: Gc.And(Re.Stands(run, o), Owns(run, rest))
    case Con{_, rest}: Owns(run, rest)

def claim.real(run: Ro.Run, +o: Pa.Offer, h: Ro.Claim.holds(run, Ro.Claim.real{o})) -> Ro.Offer.is_real(run, o):
  match run h:
    case Ro.Run{_, _, _, _} h1: h1

def owns.of(+run: Ro.Run, cs: Li.Claims(), h: Ro.Claims.hold(run, cs)) -> Owns(run, cs):
  match cs h:
    case Nil{} _: Unit{}
    case Con{Ro.Claim.real{+o}, +rest} Tuple{a, b}: (Re.stands.of(run, o, claim.real(run, o, a)), owns.of(run, rest, b))
    case Con{Ro.Claim.input{_}, +rest} Tuple{_, b}: owns.of(run, rest, b)
    case Con{Ro.Claim.same{_, _}, +rest} Tuple{_, b}: owns.of(run, rest, b)
    case Con{Ro.Claim.gives{_, _}, +rest} Tuple{_, b}: owns.of(run, rest, b)

def owns.first(+run: Ro.Run, +o: Pa.Offer, +rest: Li.Claims(), +ds: Li.Claims(), a: Re.Stands(run, o), h: Gc.And(Owns(run, rest), Owns(run, ds))) -> Gc.And(Owns(run, Con{Ro.Claim.real{o}, rest}), Owns(run, ds)):
  (b, c) = h
  ((a, b), c)

def owns.split(+run: Ro.Run, cs: Li.Claims(), +ds: Li.Claims(), h: Owns(run, List.append(&2, Ro.Claim, cs, ds))) -> Gc.And(Owns(run, cs), Owns(run, ds)):
  match cs h:
    case Nil{} h1: (Unit{}, h1)
    case Con{Ro.Claim.real{+o}, +rest} Tuple{a, b}: owns.first(run, o, rest, ds, a, owns.split(run, rest, ds, b))
    case Con{Ro.Claim.input{_}, +rest} b: owns.split(run, rest, ds, b)
    case Con{Ro.Claim.same{_, _}, +rest} b: owns.split(run, rest, ds, b)
    case Con{Ro.Claim.gives{_, _}, +rest} b: owns.split(run, rest, ds, b)

# The calls of the new talk are those of the run
# ----------------------------------------------

def stand.unless(b: Bool, +run: Ro.Run, +j: U32, +o: Pa.Offer, +rest: Li.Tab(), a: Re.Stands(run, o), h: Sa.Works.stand(run, rest)) -> Sa.Works.stand(run, Ro.Row.unless(Pa.Offer, b, Ro.Row{j, o}, rest)):
  match b:
    case True{}: h
    case False{}: (a, h)

def stand.del(work: Li.Tab(), +run: Ro.Run, +k: U32, h: Sa.Works.stand(run, work)) -> Sa.Works.stand(run, Li.Del(work, k)):
  match work h:
    case Nil{} _: Unit{}
    case Con{Ro.Row{+j, +o}, +rest} Tuple{a, b}: stand.unless(U32.is_eq(j, k), run, j, o, Li.Del(rest, k), a, stand.del(rest, run, k, b))

def owns.one(+run: Ro.Run, +o: Pa.Offer, +cs: Li.Claims(), +e: {cs == [Ro.Claim.real{o}] : Li.Claims()}, h: Owns(run, cs)) -> Re.Stands(run, o):
  K.p2.fst(Re.Stands(run, o), Unit, (%e : Owns(run, _); h))

def stand.moved(+run: Ro.Run, +w: Li.Tab(), +w2: Li.Tab(), +cs: Li.Claims(), m: Li.Moved(w, w2, cs), h: Sa.Works.stand(run, w), c: Owns(run, cs)) -> Sa.Works.stand(run, w2):
  match m:
    case Inl{+e}: (%Equal.sym(Li.Tab(), w2, w, e) : Sa.Works.stand(run, _); h)
    case Inr{Inl{Tuple{+k, +e}}}: (%Equal.sym(Li.Tab(), w2, Li.Del(w, k), e) : Sa.Works.stand(run, _); stand.del(w, run, k, h))
    case Inr{Inr{Tuple{+k, Tuple{+o, Tuple{+e, +ec}}}}}: (%Equal.sym(Li.Tab(), w2, Li.Put(w, k, o), e) : Sa.Works.stand(run, _); (owns.one(run, o, cs, ec, c), stand.del(w, run, k, h)))

# A list for the calls before a command
# -------------------------------------

def got.mine(+run: Ro.Run, m: Maybe<&2, Pa.Offer>, +n: Maybe<&2, Pa.Offer>, h: Li.Mine(run, m)) -> Li.Got(run, m, n):
  match m h:
    case None{} _: Unit{}
    case Some{+o} h1: Inr{h1}

# v has for j what us has, but for k
def at.if(b: Bool, +run: Ro.Run, +k: U32, +j: U32, +e: {U32.is_eq(k, j) == b : Bool}, +v: Li.Tab(), +us: Li.Tab(), +ws: Li.Tab(), +mine: Li.Mine(run, Li.Get(v, k)), same: {U32.is_eq(k, j) == False{} : Bool} -> {Li.Get(v, j) == Li.Get(us, j) : Maybe<&2, Pa.Offer>}, a: Li.At(run, us, ws, j)) -> Li.At(run, v, ws, j):
  match b e:
    case True{} +e1: (%Np.eq.of(k, j, e1) : Li.At(run, v, ws, _); got.mine(run, Li.Get(v, k), Li.Get(ws, k), mine))
    case False{} +e1: (%Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(v, j), Li.Get(us, j), same(e1)) : Li.Got(run, _, Li.Get(ws, j)); a)

def same.del(+v: Li.Tab(), +us: Li.Tab(), +k: U32, +d: {Li.Del(v, k) == us : Li.Tab()}, +j: U32, +ne: {U32.is_eq(k, j) == False{} : Bool}) -> {Li.Get(v, j) == Li.Get(us, j) : Maybe<&2, Pa.Offer>}:
  %d : {Li.Get(v, j) == Li.Get(_, j) : Maybe<&2, Pa.Offer>}
  Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(Li.Del(v, k), j), Li.Get(v, j), Qf.work.other(None{}, v, k, j, ne))

def same.put(+v: Li.Tab(), +us: Li.Tab(), +k: U32, +x: Pa.Offer, +d: {Li.Del(v, k) == us : Li.Tab()}, +j: U32, +ne: {U32.is_eq(k, j) == False{} : Bool}) -> {Li.Get(v, j) == Li.Get(Con{Ro.Row{k, x}, us}, j) : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Bool, U32.is_eq(k, j), False{}, ne) : {Li.Get(v, j) == Bool.pick(Maybe<&2, Pa.Offer>, _, Some{x}, Li.Get(us, j)) : Maybe<&2, Pa.Offer>}
  same.del(v, us, k, d, j, ne)

def from.del(rows: Li.Tab(), +run: Ro.Run, +v: Li.Tab(), +us: Li.Tab(), +ws: Li.Tab(), +k: U32, +d: {Li.Del(v, k) == us : Li.Tab()}, +mine: Li.Mine(run, Li.Get(v, k)), +f: Li.From(run, us, ws)) -> Li.From.on(rows, run, v, ws):
  match rows:
    case Nil{}: Unit{}
    case Con{Ro.Row{+j, _}, +rest}: (at.if(U32.is_eq(k, j), run, k, j, {==}, v, us, ws, mine, ne => same.del(v, us, k, d, j, ne), Li.from.at(run, us, ws, j, f)), from.del(rest, run, v, us, ws, k, d, mine, f))

def from.put(rows: Li.Tab(), +run: Ro.Run, +v: Li.Tab(), +us: Li.Tab(), +ws: Li.Tab(), +k: U32, +x: Pa.Offer, +d: {Li.Del(v, k) == us : Li.Tab()}, +mine: Li.Mine(run, Li.Get(v, k)), +f: Li.From(run, Con{Ro.Row{k, x}, us}, ws)) -> Li.From.on(rows, run, v, ws):
  match rows:
    case Nil{}: Unit{}
    case Con{Ro.Row{+j, _}, +rest}: (at.if(U32.is_eq(k, j), run, k, j, {==}, v, Con{Ro.Row{k, x}, us}, ws, mine, ne => same.put(v, us, k, x, d, j, ne), Li.from.at(run, Con{Ro.Row{k, x}, us}, ws, j, f)), from.put(rest, run, v, us, ws, k, x, d, mine, f))

# a list for work, whose calls are those of ws or of the run
def Pulled(+run: Ro.Run, +work: Li.Tab(), +ws: Li.Tab()) -> Data:
  Hp.Ex(Li.Tab(), v => Gc.And(Sa.Works.same(work, v), Li.From(run, v, ws)))

def pull.del(+run: Ro.Run, +work: Li.Tab(), +k: U32, +us: Li.Tab(), +ws: Li.Tab(), +f: Li.From(run, us, ws), h: Li.Back(run, work, k, us)) -> Pulled(run, work, ws):
  (+v, (a, (+d, +m))) = h
  (v, (a, from.del(v, run, v, us, ws, k, d, m, f)))

def pull.put(+run: Ro.Run, +work: Li.Tab(), +k: U32, +x: Pa.Offer, +us: Li.Tab(), +ws: Li.Tab(), +f: Li.From(run, Con{Ro.Row{k, x}, us}, ws), h: Li.Back(run, work, k, us)) -> Pulled(run, work, ws):
  (+v, (a, (+d, +m))) = h
  (v, (a, from.put(v, run, v, us, ws, k, x, d, m, f)))

def put.open(+run: Ro.Run, +w: Li.Tab(), +k: U32, +o: Pa.Offer, us: Li.Tab(), +ws: Li.Tab(), +st: Sa.Works.stand(run, w), h: Sa.Works.same(Li.Put(w, k, o), us), +f: Li.From(run, us, ws)) -> Pulled(run, w, ws):
  match us h f:
    case Nil{} h1 _: Empty.absurd(Pulled(run, w, ws), h1)
    case Con{Ro.Row{+i, +x}, +more} Tuple{+ei, Tuple{_, h1}} +f1:
      +back = {Li.back(w, run, k, more, st, h1) : Li.Back(run, w, k, more)}
      pull.put(run, w, k, x, more, ws, (%Equal.sym(U32, k, i, ei) : Li.From(run, Con{Ro.Row{_, x}, more}, ws); f1), back)

def pull.step(+run: Ro.Run, +w: Li.Tab(), +w2: Li.Tab(), +cs: Li.Claims(), m: Li.Moved(w, w2, cs), +st: Sa.Works.stand(run, w), +us: Li.Tab(), +ws: Li.Tab(), +h: Sa.Works.same(w2, us), +f: Li.From(run, us, ws)) -> Pulled(run, w, ws):
  match m:
    case Inl{+e}: (us, ((%e : Sa.Works.same(_, us); h), f))
    case Inr{Inl{Tuple{+k, +e}}}: pull.del(run, w, k, us, ws, f, Li.back(w, run, k, us, st, (%e : Sa.Works.same(_, us); h)))
    case Inr{Inr{Tuple{+k, Tuple{+o, Tuple{+e, _}}}}}: put.open(run, w, k, o, us, ws, st, (%e : Sa.Works.same(_, us); h), f)

# The row
# -------

def Hears(+ss: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +t: Ro.Talk) -> Maybe<&2, Ro.Heard>:
  Ro.Says.hear(ss, False{}, ns, t)

def Parts(+h: Maybe<&2, Ro.Heard>, +ss: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +u: Ro.Talk, +cs: Li.Claims()) -> Data:
  Hp.Ex(Ro.Talk, t => Hp.Ex(Li.Claims(), c1 => Hp.Ex(Li.Claims(), c2 => Gc.And({h == Some{Ro.Heard{t, c1}} : Maybe<&2, Ro.Heard>}, Gc.And({Hears(ss, ns, t) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>}, {List.append(&2, Ro.Claim, c1, c2) == cs : Li.Claims()})))))

def also.of(+t: Ro.Talk, +c1: Li.Claims(), +ss: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +u: Ro.Talk, +cs: Li.Claims(), m: Maybe<&2, Ro.Heard>, +em: {Hears(ss, ns, t) == m : Maybe<&2, Ro.Heard>}, +e: {Ro.Heard.also(c1, m) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Parts(Some{Ro.Heard{t, c1}}, ss, ns, u, cs):
  match m em e:
    case None{} _ e1: no(Parts(Some{Ro.Heard{t, c1}}, ss, ns, u, cs), u, cs, e1)
    case Some{Ro.Heard{+v, +c2}} +em1 +e1:
      +h = {Ro.Heard{v, List.append(&2, Ro.Claim, c1, c2)} : Ro.Heard}
      +i = {K.some.inj(Ro.Heard, h, Ro.Heard{u, cs}, e1) : {h == Ro.Heard{u, cs} : Ro.Heard}}
      (t, (c1, (c2, ({==}, ((%Equal.cong(Ro.Heard, Ro.Talk, x => heard.talk(x), h, Ro.Heard{u, cs}, i) : {Hears(ss, ns, t) == Some{Ro.Heard{_, c2}} : Maybe<&2, Ro.Heard>}; em1), Equal.cong(Ro.Heard, Li.Claims(), x => heard.claims(x), h, Ro.Heard{u, cs}, i))))))

def next.of(h: Maybe<&2, Ro.Heard>, +ss: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +u: Ro.Talk, +cs: Li.Claims(), e: {Ro.Heard.next(h, t => Ro.Says.hear(ss, False{}, ns, t)) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> Parts(h, ss, ns, u, cs):
  match h e:
    case None{} e1: no(Parts(None{}, ss, ns, u, cs), u, cs, e1)
    case Some{Ro.Heard{+t, +c1}} e1: also.of(t, c1, ss, ns, u, cs, Hears(ss, ns, t), {==}, e1)

def ready.if(b: Bool, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Li.Tab(), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +u: Ro.Talk, +cs: Li.Claims(), +e: {Bool.pick(Maybe<&2, Ro.Heard>, b, Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}}, None{}) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> {Sa.Talk.work(u) == work : Li.Tab()}:
  match b e:
    case True{} +e1: is.work(Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}, u, cs, e1)
    case False{} e1: no({Sa.Talk.work(u) == work : Li.Tab()}, u, cs, e1)

def ready.of(t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), e: {Ro.Talk.ready(t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}) -> {Sa.Talk.work(u) == Sa.Talk.work(t) : Li.Tab()}:
  match t e:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} e1: ready.if(Ro.Wait.is_over(wait, open), got, sent, lent, wait, open, work, rest, asked, u, cs, e1)

# the run has the calls of u, and the list ws for them comes from one for t
def Pull(+run: Ro.Run, +t: Ro.Talk, +u: Ro.Talk, +ws: Li.Tab()) -> Data:
  Gc.And(Sa.Works.stand(run, Sa.Talk.work(u)), Pulled(run, Sa.Talk.work(t), ws))

def pull.first(+run: Ro.Run, +t: Ro.Talk, +t1: Ro.Talk, +u: Ro.Talk, +ws: Li.Tab(), +cs: Li.Claims(), +m: Li.Moved(Sa.Talk.work(t), Sa.Talk.work(t1), cs), +st: Sa.Works.stand(run, Sa.Talk.work(t)), h: Pull(run, t1, u, ws)) -> Pull(run, t, u, ws):
  (s2, (+v, (+a, +f))) = h
  (s2, pull.step(run, Sa.Talk.work(t), Sa.Talk.work(t1), cs, m, st, v, ws, a, f))

def pull.go(+run: Ro.Run, +t: Ro.Talk, +t1: Ro.Talk, +u: Ro.Talk, +c1: Li.Claims(), +c2: Li.Claims(), +ws: Li.Tab(), +rest: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +m: Li.Moved(Sa.Talk.work(t), Sa.Talk.work(t1), c1), +st: Sa.Works.stand(run, Sa.Talk.work(t)), +e2: {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>}, own: Gc.And(Owns(run, c1), Owns(run, c2)),
  more: @+t1: Ro.Talk -> @+c2: Li.Claims() -> {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>} -> Sa.Works.stand(run, Sa.Talk.work(t1)) -> Owns(run, c2) -> Pull(run, t1, u, ws)) -> Pull(run, t, u, ws):
  (o1, o2) = own
  pull.first(run, t, t1, u, ws, c1, m, st, more(t1)(c2)(e2)(stand.moved(run, Sa.Talk.work(t), Sa.Talk.work(t1), c1, m, st, o1))(o2))

def pull.more(+run: Ro.Run, +ns: B.Names, +s: Ro.Say<T.Bytes()>, +t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), +ws: Li.Tab(), +st: Sa.Works.stand(run, Sa.Talk.work(t)), +own: Owns(run, cs), +rest: List<&2, Ro.Say<T.Bytes()>>, h: Parts(Ro.Say.hear(s, False{}, ns, t), rest, ns, u, cs),
  more: @+t1: Ro.Talk -> @+c2: Li.Claims() -> {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>} -> Sa.Works.stand(run, Sa.Talk.work(t1)) -> Owns(run, c2) -> Pull(run, t1, u, ws)) -> Pull(run, t, u, ws):
  (+t1, (+c1, (+c2, (+e1, (+e2, +ec))))) = h
  pull.go(run, t, t1, u, c1, c2, ws, rest, ns, say.moved(s, ns, t, t1, c1, e1), st, e2, owns.split(run, c1, c2, (%Equal.sym(Li.Claims(), List.append(&2, Ro.Claim, c1, c2), cs, ec) : Owns(run, _); own)), more)

def pull.data(ss: List<&2, Ro.Say<T.Bytes()>>, +run: Ro.Run, +ns: B.Names, +t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), +ws: Li.Tab(), +e: {Hears(ss, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, +st: Sa.Works.stand(run, Sa.Talk.work(t)), +own: Owns(run, cs), +same: Sa.Works.same(Sa.Talk.work(u), ws)) -> Pull(run, t, u, ws):
  match ss e:
    case Nil{} +e1:
      +q = {ready.of(t, u, cs, e1) : {Sa.Talk.work(u) == Sa.Talk.work(t) : Li.Tab()}}
      ((%Equal.sym(Li.Tab(), Sa.Talk.work(u), Sa.Talk.work(t), q) : Sa.Works.stand(run, _); st), (ws, ((%q : Sa.Works.same(_, ws); same), Li.from.refl(ws, run, ws))))
    case Con{+s, +rest} +e1: pull.more(run, ns, s, t, u, cs, ws, st, own, rest, next.of(Ro.Say.hear(s, False{}, ns, t), rest, ns, u, cs, e1), t1 => c2 => a => b => c => pull.data(rest, run, ns, t1, u, c2, ws, a, b, c, same))

# FACT
def pull(+run: Ro.Run, +ns: B.Names, +ss: List<&2, Ro.Say<T.Bytes()>>, +t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), +ws: Li.Tab(), +e: {Ro.Says.hear(ss, False{}, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, +st: Sa.Works.stand(run, Sa.Talk.work(t)), own: Owns(run, cs), +same: Sa.Works.same(Sa.Talk.work(u), ws)) -> Pull(run, t, u, ws):
  pull.data(ss, run, ns, t, u, cs, ws, e, st, own, same)

# The calls alone
# ---------------

def stand.go(+run: Ro.Run, +t: Ro.Talk, +t1: Ro.Talk, +u: Ro.Talk, +c1: Li.Claims(), +c2: Li.Claims(), +rest: List<&2, Ro.Say<T.Bytes()>>, +ns: B.Names, +m: Li.Moved(Sa.Talk.work(t), Sa.Talk.work(t1), c1), +st: Sa.Works.stand(run, Sa.Talk.work(t)), +e2: {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>}, own: Gc.And(Owns(run, c1), Owns(run, c2)),
  more: @+t1: Ro.Talk -> @+c2: Li.Claims() -> {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>} -> Sa.Works.stand(run, Sa.Talk.work(t1)) -> Owns(run, c2) -> Sa.Works.stand(run, Sa.Talk.work(u))) -> Sa.Works.stand(run, Sa.Talk.work(u)):
  (o1, o2) = own
  more(t1)(c2)(e2)(stand.moved(run, Sa.Talk.work(t), Sa.Talk.work(t1), c1, m, st, o1))(o2)

def stand.more(+run: Ro.Run, +ns: B.Names, +s: Ro.Say<T.Bytes()>, +t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), +st: Sa.Works.stand(run, Sa.Talk.work(t)), +own: Owns(run, cs), +rest: List<&2, Ro.Say<T.Bytes()>>, h: Parts(Ro.Say.hear(s, False{}, ns, t), rest, ns, u, cs),
  more: @+t1: Ro.Talk -> @+c2: Li.Claims() -> {Hears(rest, ns, t1) == Some{Ro.Heard{u, c2}} : Maybe<&2, Ro.Heard>} -> Sa.Works.stand(run, Sa.Talk.work(t1)) -> Owns(run, c2) -> Sa.Works.stand(run, Sa.Talk.work(u))) -> Sa.Works.stand(run, Sa.Talk.work(u)):
  (+t1, (+c1, (+c2, (+e1, (+e2, +ec))))) = h
  stand.go(run, t, t1, u, c1, c2, rest, ns, say.moved(s, ns, t, t1, c1, e1), st, e2, owns.split(run, c1, c2, (%Equal.sym(Li.Claims(), List.append(&2, Ro.Claim, c1, c2), cs, ec) : Owns(run, _); own)), more)

# FACT: the run has the calls of the new talk itself
def stand(ss: List<&2, Ro.Say<T.Bytes()>>, +run: Ro.Run, +ns: B.Names, +t: Ro.Talk, +u: Ro.Talk, +cs: Li.Claims(), +e: {Hears(ss, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, +st: Sa.Works.stand(run, Sa.Talk.work(t)), +own: Owns(run, cs)) -> Sa.Works.stand(run, Sa.Talk.work(u)):
  match ss e:
    case Nil{} +e1: (%Equal.sym(Li.Tab(), Sa.Talk.work(u), Sa.Talk.work(t), ready.of(t, u, cs, e1)) : Sa.Works.stand(run, _); st)
    case Con{+s, +rest} +e1: stand.more(run, ns, s, t, u, cs, st, own, rest, next.of(Ro.Say.hear(s, False{}, ns, t), rest, ns, u, cs, e1), t1 => c2 => a => b => c => stand(rest, run, ns, t1, u, c2, a, b, c))
