# The word of the user starts main
# ================================
#
# A step without a take, whose row has the word of the user. Main waits for this word: the talk of main says so (Speaks), and the link says what the talk says (Seat). The clean and the start of role two leave side one as it is (ones.bend), so main starts (goes_word.bend), and the message leaves it running.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./supply.bend as Su9
import ./flags.bend as Fg9
import ./pair_parts.bend as Pp9
import ./pair_calm.bend as Ck9
import ./says_law.bend as Sw9
import ./pair_look.bend as Pl9
import ./pair_fit.bend as Pf9
import ./asks.bend as As9
import ./ones.bend as On1
import ./pair_last.bend as La9
import ./goes_word.bend as Gw9
import ./goes.bend as G9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Say() -> Data:
  Ro.Say<L.Body>

def some(m: Maybe<&2, Say()>) -> Bool:
  Maybe.is_some(&2, Say(), m)

# The word gets to the link
# -------------------------

def swap(a: Bool, b: Bool, c: Bool, h: So((a || b) || c)) -> So(b || (a || c)):
  match a b c h:
    case True{} True{} _ _:
      {==}
    case True{} False{} _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} _ h:
      h

def has(ss: List<&2, Say()>) -> Bool:
  Ne.Says.has_user(L.Body, ss)

def onto(as: List<&2, Say()>, +bs: List<&2, Say()>, h: So(has(as) || has(bs))) -> So(has(List.reverse.go(&2, Say(), as, bs))):
  match as h:
    case Nil{} h:
      h
    case Con{+s, +r} h:
      onto(r, Con{s, bs}, swap(Ne.Say.is_user(L.Body, s), has(r), has(bs), h))

def any(x: Ne.Says<T.Bytes()>) -> Bool:
  match x:
    case Ne.Says{_, rev}:
      has(rev)

def by.any(x: Ne.Slices<T.Bytes()>, -rev: List<&2, Say()>, -f: List<&2, Ro.Slice<L.Body>> -> Say(), e: @xs: List<&2, Ro.Slice<L.Body>> -> {Ne.Say.is_user(L.Body, f(xs)) == False{} : Bool}) -> {any(Ne.Says.by(T.Bytes(), x, rev, f)) == has(rev) : Bool}:
  match x:
    case Ne.Slices{_, +ss}:
      %Equal.sym(Bool, Ne.Say.is_user(L.Body, f(ss)), False{}, e(ss)) : {_ || has(rev) == has(rev) : Bool}
      {==}

def name.any(s: Ro.Say<T.Bytes()>, x: Ne.Says<T.Bytes()>) -> {any(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)) == (Ne.Say.is_user(T.Bytes(), s) || any(x)) : Bool}:
  match s x:
    case Ro.Say.begin{_} Ne.Says{Ne.Heap{_, _}, _}:
      {==}
    case Ro.Say.response{_} Ne.Says{Ne.Heap{_, _}, _}:
      {==}
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}} Ne.Says{+h, +rev}:
      by.any(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}}, xs => {==})
    case Ro.Say.value{+t, Ro.Handle{+root, +ss}} Ne.Says{+h, +rev}:
      by.any(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{h, Nil{}}), rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}}, xs => {==})
    case Ro.Say.cancel{_} Ne.Says{_, _}:
      {==}
    case Ro.Say.local{_} Ne.Says{_, _}:
      {==}
    case Ro.Say.evict{_} Ne.Says{_, _}:
      {==}
    case Ro.Say.welcome{_} Ne.Says{_, _}:
      {==}

def names.end(x: Ne.Says<T.Bytes()>, h: So(any(x))) -> So(any(Ne.Says.name(~T.Bytes(), ~Ro.size, Nil{}, x))):
  match x h:
    case Ne.Says{_, +rev} h:
      onto(rev, Nil{}, (%Equal.sym(Bool, has(rev) || False{}, has(rev), K.or.f(has(rev))) : So(_); h))

def names(ss: List<&2, Ro.Say<T.Bytes()>>, +x: Ne.Says<T.Bytes()>, h: So(Ne.Says.has_user(T.Bytes(), ss) || any(x))) -> So(any(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x))):
  match ss h:
    case Nil{} h:
      names.end(x, h)
    case Con{+s, +r} h:
      names(r, Ne.Say.name(~T.Bytes(), ~Ro.size, s, x), (%Equal.sym(Bool, any(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)), Ne.Say.is_user(T.Bytes(), s) || any(x), name.any(s, x)) : So(Ne.Says.has_user(T.Bytes(), r) || _); swap(Ne.Say.is_user(T.Bytes(), s), Ne.Says.has_user(T.Bytes(), r), any(x), h)))

def heard.some(s: Say(), -m: Maybe<&2, Say()>) -> {some(As9.heard(s, m)) == (Ne.Say.is_user(L.Body, s) || some(m)) : Bool}:
  match s:
    case Ro.Say.begin{_}:
      {==}
    case Ro.Say.response{_}:
      {==}
    case Ro.Say.submit{_, _}:
      {==}
    case Ro.Say.value{_, _}:
      {==}
    case Ro.Say.cancel{_}:
      {==}
    case Ro.Say.local{_}:
      {==}
    case Ro.Say.evict{_}:
      {==}
    case Ro.Say.welcome{_}:
      {==}

def ones.user(l: L.Link) -> Maybe<&2, Say()>:
  L.Side.user(L.Link.side(l, L.Who.one{}))

def says(ss: List<&2, Say()>, +l: L.Link, h: So(has(ss) || some(ones.user(l)))) -> So(some(ones.user(L.Link.says(ss, l)))):
  match ss h:
    case Nil{} h:
      h
    case Con{+s, +r} h:
      +m = {L.Link.say(s, l) : L.Link}
      +u = {ones.user(l) : Maybe<&2, Say()>}
      says(r, m, (%Equal.sym(Maybe<&2, Say()>, ones.user(m), As9.heard(s, u), Equal.cong(As9.Has, Maybe<&2, Say()>, z => Pf9.Has.user(z), As9.its(m), As9.Has{I.asked(l), As9.heard(s, u)}, As9.say(s, l))) : So(has(r) || some(_));
        %Equal.sym(Bool, some(As9.heard(s, u)), Ne.Say.is_user(L.Body, s) || some(u), heard.some(s, u)) : So(has(r) || _); swap(Ne.Say.is_user(L.Body, s), has(r), some(u), h)))

def or.left(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a h:
    case True{} _:
      {==}
    case False{} h:
      K.ff(So(b), h)

def said.word(x: Ne.Says<T.Bytes()>, +l: L.Link, h: So(any(x))) -> So(some(ones.user(Sw9.said(x, l)))):
  match x h:
    case Ne.Says{_, +ss} h:
      says(ss, l, or.left(has(ss), some(ones.user(l)), h))

def said.flags(x: Ne.Says<T.Bytes()>, +l: L.Link) -> Fg9.On(l, Sw9.said(x, l)):
  match x:
    case Ne.Says{_, +ss}:
      Fg9.says(ss, l)

# Main waits for it
# -----------------

def speaks(m: Maybe<&2, Say()>, +f: R.Fix, h: Ln.Speaks(f, m), u: So(some(m))) -> So(I.Wait.is_asking(W.wait(R.Fix.t(f)))):
  match m h u:
    case None{} _ u:
      K.ff(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), u)
    case Some{Ro.Say.begin{_}} Tuple{_, Tuple{e, _}} _:
      %Equal.sym(Ro.Wait, W.wait(R.Fix.t(f)), Ro.Wait.begin{}, e) : So(I.Wait.is_asking(_))
      {==}
    case Some{Ro.Say.response{_}} Tuple{_, Tuple{e, _}} _:
      %Equal.sym(Ro.Wait, W.wait(R.Fix.t(f)), Ro.Wait.response{}, e) : So(I.Wait.is_asking(_))
      {==}
    case Some{Ro.Say.submit{_, _}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)
    case Some{Ro.Say.value{_, _}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)
    case Some{Ro.Say.cancel{_}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)
    case Some{Ro.Say.local{_}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)
    case Some{Ro.Say.evict{_}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)
    case Some{Ro.Say.welcome{_}} h _:
      Empty.absurd(So(I.Wait.is_asking(W.wait(R.Fix.t(f)))), h)

def user.waits(runs: Bool, x: L.Wait, y: Ro.Wait, -open: Ro.Table(Ro.Open), -l: L.Link, er: {runs == False{} : Bool}, h: So(I.is.waiting(runs, x, y, open, l)), ay: So(I.Wait.is_asking(y))) -> So(I.is_user(x)):
  match runs x y er h ay:
    case True{} _ _ er _ _:
      K.ft(So(I.is_user(x)), er)
    case False{} L.Wait.none{} Ro.Wait.none{} _ _ ay:
      K.ff(So(I.is_user(x)), ay)
    case False{} L.Wait.none{} Ro.Wait.begin{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.none{} Ro.Wait.response{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.none{} Ro.Wait.any{_} _ _ ay:
      K.ff(So(I.is_user(x)), ay)
    case False{} L.Wait.user{} Ro.Wait.none{} _ _ _:
      {==}
    case False{} L.Wait.user{} Ro.Wait.begin{} _ _ _:
      {==}
    case False{} L.Wait.user{} Ro.Wait.response{} _ _ _:
      {==}
    case False{} L.Wait.user{} Ro.Wait.any{_} _ _ _:
      {==}
    case False{} L.Wait.any{} Ro.Wait.none{} _ _ ay:
      K.ff(So(I.is_user(x)), ay)
    case False{} L.Wait.any{} Ro.Wait.begin{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.any{} Ro.Wait.response{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.any{} Ro.Wait.any{_} _ _ ay:
      K.ff(So(I.is_user(x)), ay)
    case False{} L.Wait.named{_, _} Ro.Wait.none{} _ _ ay:
      K.ff(So(I.is_user(x)), ay)
    case False{} L.Wait.named{_, _} Ro.Wait.begin{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.named{_, _} Ro.Wait.response{} _ h _:
      K.ff(So(I.is_user(x)), h)
    case False{} L.Wait.named{_, _} Ro.Wait.any{_} _ _ ay:
      K.ff(So(I.is_user(x)), ay)

def seated(d: Bool, -P: Data, -Q: Data, e: {d == False{} : Bool}, h: W.Unless(d, K.P2(P, Q))) -> Q:
  match d e h:
    case True{} e _:
      K.ft(Q, e)
    case False{} _ Tuple{_, q}:
      q

def alive(main: Bool, -d: Bool, e: {main == True{} : Bool}, h: Su9.Fa(main && d)) -> {d == False{} : Bool}:
  match main e h:
    case True{} _ h:
      h
    case False{} e _:
      K.ff({d == False{} : Bool}, e)

# The step
# --------

def idle(s: L.Side, r: {L.Side.runs(s) == False{} : Bool}, d: {L.Side.is_dead(s) == False{} : Bool}) -> So(L.Side.is_idle(s)):
  match s r d:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}} _ _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _} r _:
      K.ft(So(L.Side.is_idle(s)), r)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}} _ d:
      K.ft(So(L.Side.is_idle(s)), d)

def link.same(x: L.Launch) -> {G9.Launch.link(x) == Pp9.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

def gone.on(l: L.Link) -> On1.On(l, L.Link.with_gone(l, Nil{})):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def starts(+l: L.Link, +r: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, +d: {I.s.dead(l, L.Who.one{}) == False{} : Bool}, +w: So(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{})))), +u: So(some(ones.user(l)))) -> {I.s.runs(La9.ends(l), L.Who.one{}) == True{} : Bool}:
  +c = {L.Link.clean(l) : L.Link}
  +k = {Pp9.Launch.link(L.Link.launch(c, L.Who.two{})) : L.Link}
  +s = {On1.same(l, k, On1.then(l, c, k, On1.clean(l), On1.row.launch(c, L.Who.two{}, {==}))) : Pl9.Same(l, k, L.Who.one{})}
  +n = {Pp9.Launch.link(L.Link.launch(k, L.Who.one{})) : L.Link}
  +o = {Pp9.Out.link(L.Link.out_of(n, True{})) : L.Link}
  +z = {On1.same(n, L.Link.with_gone(o, Nil{}), On1.then(n, o, L.Link.with_gone(o, Nil{}), On1.row.out_of(n, True{}), gone.on(o))) : Pl9.Same(n, L.Link.with_gone(o, Nil{}), L.Who.one{})}
  Equal.trans(Bool, I.s.runs(L.Link.with_gone(o, Nil{}), L.Who.one{}), I.s.runs(n, L.Who.one{}), True{}, Pl9.runs.eq(n, L.Link.with_gone(o, Nil{}), L.Who.one{}, z),
    (%link.same(L.Link.launch(k, L.Who.one{})) : So(I.s.runs(_, L.Who.one{}));
      Gw9.word(k)(idle(L.Link.side(k, L.Who.one{}), Equal.trans(Bool, I.s.runs(k, L.Who.one{}), I.s.runs(l, L.Who.one{}), False{}, Pl9.runs.eq(l, k, L.Who.one{}, s), r), Equal.trans(Bool, I.s.dead(k, L.Who.one{}), I.s.dead(l, L.Who.one{}), False{}, Pl9.dead.eq(l, k, L.Who.one{}, s), d)))(
        Equal.trans(Bool, I.is_user(L.Side.wait(L.Link.side(k, L.Who.one{}))), I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))), True{}, Pl9.asks.eq(l, k, L.Who.one{}, s), w))(
        (%Equal.sym(Maybe<&2, Say()>, ones.user(k), ones.user(l), Pl9.user.eq(l, k, L.Who.one{}, s)) : So(some(_)); u))))

# LAW
def User.law(-u: Unit) -> Type:
  @+f: R.Fix -> @+x: R.Fix -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+a2: Ro.Talk -> @+b2: Ro.Talk -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+cs: List<&2, Ro.Claim> -> {R.Fix.main(f) == True{} : Bool} -> La9.Starts(f, a, b) -> {I.s.runs(R.Fix.l0(f), L.Who.one{}) == False{} : Bool} ->
    {Ro.Says.hear(ss, True{}, R.Fix.ns(f), R.Fix.t(f)) == Some{Ro.Heard{R.Fix.t(x), cs}} : Maybe<&2, Ro.Heard>} -> {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool} -> {Sw9.said(La9.named(ss, Sw9.heap(f)), L.Link.next(R.Fix.l0(f), Nil{})) == R.Fix.l0(x) : L.Link} ->
    {R.Fix.main(x) == True{} : Bool} -> La9.Mids(x, a2, b2) -> {I.s.runs(La9.ends(R.Fix.l0(x)), L.Who.one{}) == True{} : Bool}

def user.law(+f: R.Fix, +x: R.Fix, +a2: Ro.Talk, +b2: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, hr: {I.s.runs(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}, hu: {Ne.Says.has_user(T.Bytes(), ss) == True{} : Bool}, +el: {Sw9.said(La9.named(ss, Sw9.heap(f)), L.Link.next(R.Fix.l0(f), Nil{})) == R.Fix.l0(x) : L.Link},
  hm: {R.Fix.main(x) == True{} : Bool}, h: La9.Mids(x, a2, b2)) -> {I.s.runs(La9.ends(R.Fix.l0(x)), L.Who.one{}) == True{} : Bool}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{nd, Tuple{sa, _}}}}, Tuple{_, Tuple{_, Tuple{sp, _}}}}:
      +l = {R.Fix.l0(x) : L.Link}
      +p = {L.Link.next(R.Fix.l0(f), Nil{}) : L.Link}
      +y = {La9.named(ss, Sw9.heap(f)) : Ne.Says<T.Bytes()>}
      +m = {Sw9.said(y, p) : L.Link}
      +u = {(%el : So(some(ones.user(_))); said.word(y, p, names(ss, Ne.Says{Sw9.heap(f), Nil{}}, or.left(Ne.Says.has_user(T.Bytes(), ss), False{}, hu)))) : So(some(ones.user(l)))}
      +r = {(%el : {I.s.runs(_, L.Who.one{}) == False{} : Bool}; Equal.trans(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(R.Fix.l0(f), L.Who.one{}), False{}, Ck9.runs.eq(R.Fix.l0(f), m, L.Who.one{}, Fg9.then(R.Fix.l0(f), p, m, Fg9.next(R.Fix.l0(f), Nil{}), said.flags(y, p))), hr)) : {I.s.runs(l, L.Who.one{}) == False{} : Bool}}
      +d = {alive(R.Fix.main(x), I.s.dead(l, L.Who.one{}), hm, nd) : {I.s.dead(l, L.Who.one{}) == False{} : Bool}}
      starts(l, r, d, user.waits(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a2), W.open(a2), l, r, seated(I.s.dead(l, L.Who.one{}), Ta.Talks(l, R.Fix.d(x), L.Who.one{}, a2), So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a2), W.open(a2), l)), d, sa), speaks(ones.user(l), Sw9.first(x, a2), sp, u)), u)

def proven(-u: Unit) -> User.law(u):
  +f => +x => +a => +b => +a2 => +b2 => +ss => +cs => _ => _ => hr => _ => hu => +el => hm => h => user.law(f, x, a2, b2, ss, hr, hu, el, hm, h)
