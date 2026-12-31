# What role one sees, through a step of the pair
# ==============================================
#
# Sight: the marks of role one are right (marks.bend), and so is what it did not look at yet (looks.bend). Here is one law for each part of a step, in the words of pair_parts.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./rows.bend as R
import ./tokens.bend as Tk
import ./roles.bend as Rk
import ./marks.bend as Ma
import ./marks_step.bend as Ms
import ./marks_new.bend as Mn
import ./marks_row.bend as Mr
import ./marks_told.bend as Mt
import ./looks.bend as Lk
import ./looks_step.bend as Ls
import ./looks_new.bend as Ln
import ./looks_row.bend as Lr
import ./looks_call.bend as Lc
import ./notes.bend as Nn
import ./says_law.bend as Sl
import ./told_law.bend as Tl
import ./told_names.bend as Na
import ./told_small.bend as Sm
import ./told_stand.bend as Sd
import ./told_mid.bend as Mi
import ./told_pair.bend as Tp
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

def Sight(+l: L.Link) -> Data:
  K.P2(Ma.Marks(L.Who.one{}, l), Lk.Looks(L.Who.one{}, l))

# The first link
# --------------

# LAW
def new(+main: Bool, +cap: Nat, +slots: U32) -> Sight(L.Link.new(main, cap, slots)):
  Tuple{Ms.new(L.Who.one{}, main, cap, slots), Ls.new(L.Who.one{}, main, cap, slots)}

# The parts that need nothing
# ---------------------------

# LAW
def next(+l: L.Link, +ps: List<&2, L.Who>, h: Sight(l)) -> Sight(L.Link.next(l, ps)):
  match h:
    case Tuple{a, b}:
      Tuple{Mn.next(L.Who.one{}, l, ps, a), Ln.next(L.Who.one{}, l, ps, b)}

# LAW
def taken(+l: L.Link, +w: L.Who, h: Sight(l)) -> Sight(L.Link.taken(l, w)):
  match h:
    case Tuple{a, b}:
      Tuple{Mn.taken(L.Who.one{}, l, w, a), Ln.taken(L.Who.one{}, l, w, b)}

# LAW
def wake(+l: L.Link, +c: U32, h: Sight(l)) -> Sight(L.Link.wake(l, c)):
  match h:
    case Tuple{a, b}:
      Tuple{Ms.wake(L.Who.one{}, l, c, a), Ls.wake(L.Who.one{}, l, c, b)}

# LAW
def died(+l: L.Link, +w: L.Who, h: Sight(l)) -> Sight(L.Link.died(l, w)):
  match h:
    case Tuple{a, b}:
      Tuple{Ms.died(L.Who.one{}, l, w, a), Ls.died(L.Who.one{}, l, w, b)}

# LAW
def clean(+l: L.Link, h: Sight(l)) -> Sight(L.Link.clean(l)):
  match h:
    case Tuple{a, b}:
      Tuple{Ms.clean(L.Who.one{}, l, a), Ls.clean(L.Who.one{}, l, b)}

# LAW
def give_up(+l: L.Link, +w: L.Who, +k: U32, h: Sight(l)) -> Sight(L.Link.give_up(l, w, k)):
  match h:
    case Tuple{a, b}:
      Tuple{Ms.give_up(L.Who.one{}, l, w, k, a), Ls.give_up(L.Who.one{}, l, w, k, b)}

# LAW
def with_gone(+l: L.Link, +x: L.Us(), h: Sight(l)) -> Sight(L.Link.with_gone(l, x)):
  match h:
    case Tuple{a, b}:
      Tuple{Mn.by(L.Who.one{}, l, L.Link.with_gone(l, x), a, Mn.gone.same(l, x, L.Who.one{})), Ln.by(L.Who.one{}, l, L.Link.with_gone(l, x), b, Ln.gone.same(l, x, L.Who.one{}))}

# The parts with one more result
# ------------------------------

def act.is(x: L.Acting) -> {Ms.Acting.link(x) == Pp.act.link(x) : L.Link}:
  match x:
    case L.Acting{_, _}:
      {==}

# LAW
def act(+l: L.Link, +w: L.Who, h: Sight(l)) -> Sight(Pp.act.link(L.Link.act(l, w))):
  match h:
    case Tuple{a, b}:
      %act.is(L.Link.act(l, w)) : Sight(_)
      Tuple{Ms.act(L.Who.one{}, l, w, a), Ls.act(L.Who.one{}, l, w, b)}

def launch.marks(x: L.Launch) -> {Mr.Launch.link(x) == Pp.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

def launch.looks(x: L.Launch) -> {Lr.Launch.link(x) == Pp.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

# LAW
def launch(+l: L.Link, +w: L.Who, h: Sight(l)) -> Sight(Pp.Launch.link(L.Link.launch(l, w))):
  match h:
    case Tuple{a, b}:
      Tuple{(%launch.marks(L.Link.launch(l, w)) : Ma.Marks(L.Who.one{}, _); Mr.launch(L.Who.one{}, l, w, a)), (%launch.looks(L.Link.launch(l, w)) : Lk.Looks(L.Who.one{}, _); Lr.launch(L.Who.one{}, l, w, b))}

def out.marks(x: L.Out) -> {Mr.Out.link(x) == Pp.Out.link(x) : L.Link}:
  match x:
    case L.Out{_, _}:
      {==}

def out.looks(x: L.Out) -> {Lr.Out.link(x) == Pp.Out.link(x) : L.Link}:
  match x:
    case L.Out{_, _}:
      {==}

# LAW
def out_of(+l: L.Link, +is_last: Bool, h: Sight(l)) -> Sight(Pp.Out.link(L.Link.out_of(l, is_last))):
  match h:
    case Tuple{a, b}:
      Tuple{(%out.marks(L.Link.out_of(l, is_last)) : Ma.Marks(L.Who.one{}, _); Mr.out_of(L.Who.one{}, l, is_last, a)), (%out.looks(L.Link.out_of(l, is_last)) : Lk.Looks(L.Who.one{}, _); Lr.out_of(L.Who.one{}, l, is_last, b))}

# The row of the user
# -------------------
#
# Main hears no call. So no command of the row needs a free number

def Plain(s: Ro.Say<L.Body>) -> Data:
  match s:
    case Ro.Say.submit{_, _}:
      Empty
    case _:
      Unit

def Plains(ss: List<&2, Ro.Say<L.Body>>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Plain(s), Plains(rest))

def plains.onto(xs: List<&2, Ro.Say<L.Body>>, ys: List<&2, Ro.Say<L.Body>>, h: Plains(xs), g: Plains(ys)) -> Plains(List.reverse.go(&2, Ro.Say<L.Body>, xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{x, rest} Tuple{a, b}:
      plains.onto(rest, Con{x, ys}, b, Tuple{a, g})

def free.say(s: Ro.Say<L.Body>, -l: L.Link, h: Plain(s)) -> Mt.Free.say(s, l):
  match s h:
    case Ro.Say.begin{_} _:
      Unit{}
    case Ro.Say.response{_} _:
      Unit{}
    case Ro.Say.submit{k, Ro.Handle{root, ss}} e:
      Empty.absurd(Mt.Free.say(Ro.Say.submit{k, Ro.Handle{root, ss}}, l), e)
    case Ro.Say.cancel{_} _:
      Unit{}
    case Ro.Say.local{_} _:
      Unit{}
    case Ro.Say.value{_, _} _:
      Unit{}
    case Ro.Say.evict{_} _:
      Unit{}
    case Ro.Say.welcome{_} _:
      Unit{}

def free.says(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link, h: Plains(ss)) -> Mt.Free.says(ss, l):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{+s, rest} Tuple{a, b}:
      Tuple{free.say(s, l, a), free.says(rest, L.Link.say(s, l), b)}

def Named(x: Ne.Says<T.Bytes()>) -> Data:
  match x:
    case Ne.Says{_, ss}:
      Plains(ss)

def by(x: Ne.Slices<T.Bytes()>, rev: List<&2, Ro.Say<L.Body>>, -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>, a: @xs: List<&2, Ro.Slice<L.Body>> -> Plain(f(xs)), h: Plains(rev)) -> Named(Ne.Says.by(T.Bytes(), x, rev, f)):
  match x:
    case Ne.Slices{_, ss}:
      Tuple{a(ss), h}

def body(k: Ne.Kept<T.Bytes()>, n: Nat, rev: List<&2, Ro.Say<L.Body>>, -f: L.Body -> Ro.Say<L.Body>, a: @b: L.Body -> Plain(f(b)), h: Plains(rev)) -> Named(Ne.Says.body(T.Bytes(), k, n, rev, f)):
  match k:
    case Ne.Kept{_, at}:
      Tuple{a(L.Body{at, n}), h}

def Heard() -> Data:
  Maybe<&2, Ro.Heard>

# main hears s
def one(s: Ro.Say<T.Bytes()>, x: Ne.Says<T.Bytes()>, -ns: Bo.Names, -t: Ro.Talk, -v: Ro.Heard, e: {Ro.Say.hear(s, True{}, ns, t) == Some{v} : Heard()}, h: Named(x)) -> Named(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)):
  match s x e h:
    case Ro.Say.begin{+i} Ne.Says{hp, rev} _ h1:
      body(Ne.Heap.add(~T.Bytes(), hp, i), Ro.size(i), rev, b => Ro.Say.begin{b}, _ => Unit{}, h1)
    case Ro.Say.response{+r} Ne.Says{hp, rev} _ h1:
      body(Ne.Heap.add(~T.Bytes(), hp, r), Ro.size(r), rev, b => Ro.Say.response{b}, _ => Unit{}, h1)
    case Ro.Say.submit{+k, Ro.Handle{+root, +ss}} +y e1 _:
      K.none.some(Ro.Heard, Named(Ne.Say.name(~T.Bytes(), ~Ro.size, Ro.Say.submit{k, Ro.Handle{root, ss}}, y)), v, e1)
    case Ro.Say.value{k, Ro.Handle{root, ss}} Ne.Says{hp, rev} _ h1:
      by(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{hp, Nil{}}), rev, xs => Ro.Say.value{k, Ro.Handle{root, xs}}, _ => Unit{}, h1)
    case Ro.Say.cancel{_} Ne.Says{_, _} _ h1:
      Tuple{Unit{}, h1}
    case Ro.Say.local{_} Ne.Says{_, _} _ h1:
      Tuple{Unit{}, h1}
    case Ro.Say.evict{_} Ne.Says{_, _} _ h1:
      Tuple{Unit{}, h1}
    case Ro.Say.welcome{_} Ne.Says{_, _} _ h1:
      Tuple{Unit{}, h1}

def also.on(k: Heard(), -cs: List<&2, Ro.Claim>, -v: Ro.Heard, h: {Ro.Heard.also(cs, k) == Some{v} : Heard()}) -> Sigma<&2, &2, Ro.Heard, u => {k == Some{u} : Heard()}>:
  match k h:
    case Some{+u} _:
      Tuple{u, {==}}
    case None{} e:
      K.none.some(Ro.Heard, Sigma<&2, &2, Ro.Heard, u => {None{} == Some{u} : Heard()}>, v, e)

# the first command is heard, and then the rest of the row
def next.on(m: Heard(), +rest: List<&2, Ro.Say<T.Bytes()>>, +ns: Bo.Names, -v: Ro.Heard, h: {Ro.Heard.next(m, u => Ro.Says.hear(rest, True{}, ns, u)) == Some{v} : Heard()}) -> K.P2(Sigma<&2, &2, Ro.Heard, u => {m == Some{u} : Heard()}>, Sigma<&2, &2, Ro.Talk, t => Sigma<&2, &2, Ro.Heard, u => {Ro.Says.hear(rest, True{}, ns, t) == Some{u} : Heard()}>>):
  match m h:
    case Some{Ro.Heard{+t, +cs}} e:
      Tuple{Tuple{Ro.Heard{t, cs}, {==}}, Tuple{t, also.on(Ro.Says.hear(rest, True{}, ns, t), cs, v, e)}}
    case None{} e:
      K.none.some(Ro.Heard, K.P2(Sigma<&2, &2, Ro.Heard, u => {None{} == Some{u} : Heard()}>, Sigma<&2, &2, Ro.Talk, t => Sigma<&2, &2, Ro.Heard, u => {Ro.Says.hear(rest, True{}, ns, t) == Some{u} : Heard()}>>), v, e)

def ends(x: Ne.Says<T.Bytes()>, h: Named(x)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, Nil{}, x)):
  match x:
    case Ne.Says{_, rev}:
      plains.onto(rev, Nil{}, h, Unit{})

def row.then(s: Ro.Say<T.Bytes()>, -rest: List<&2, Ro.Say<T.Bytes()>>, +x: Ne.Says<T.Bytes()>, -ns: Bo.Names, -t: Ro.Talk, hx: Named(x), h: K.P2(Sigma<&2, &2, Ro.Heard, u => {Ro.Say.hear(s, True{}, ns, t) == Some{u} : Heard()}>, Sigma<&2, &2, Ro.Talk, t2 => Sigma<&2, &2, Ro.Heard, u => {Ro.Says.hear(rest, True{}, ns, t2) == Some{u} : Heard()}>>),
  k: @+u: Ro.Talk -> @-v2: Ro.Heard -> {Ro.Says.hear(rest, True{}, ns, u) == Some{v2} : Heard()} -> Named(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, rest, Ne.Say.name(~T.Bytes(), ~Ro.size, s, x)))) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, rest, Ne.Say.name(~T.Bytes(), ~Ro.size, s, x))):
  match h:
    case Tuple{Tuple{u1, e1}, Tuple{+t2, Tuple{u2, e2}}}:
      k(t2)(u2)(e2)(one(s, x, ns, t, u1, e1, hx))

def row(ss: List<&2, Ro.Say<T.Bytes()>>, +x: Ne.Says<T.Bytes()>, +ns: Bo.Names, +t: Ro.Talk, -v: Ro.Heard, e: {Ro.Says.hear(ss, True{}, ns, t) == Some{v} : Heard()}, h: Named(x)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x)):
  match ss:
    case Nil{}:
      ends(x, h)
    case Con{+s, +rest}:
      row.then(s, rest, x, ns, t, h, next.on(Ro.Say.hear(s, True{}, ns, t), rest, ns, v, e), +u => v2 => e2 => h2 => row(rest, Ne.Say.name(~T.Bytes(), ~Ro.size, s, x), ns, u, v2, e2, h2))

def said.of(x: Ne.Says<T.Bytes()>, +l: L.Link, h: Named(x), g: Sight(l)) -> Sight(Sl.said(x, l)):
  match x h g:
    case Ne.Says{_, +ss} h1 Tuple{a, b}:
      Tuple{Mt.says(ss, L.Who.one{}, l, a, free.says(ss, l, h1)), Lc.says(ss, L.Who.one{}, l, b)}

# LAW: main hears a right row
def said(+ss: List<&2, Ro.Say<T.Bytes()>>, +l: L.Link, +h: Pp.Heap(), +ns: Bo.Names, +t: Ro.Talk, -v: Ro.Heard, e: {Ro.Says.hear(ss, True{}, ns, t) == Some{v} : Heard()}, g: Sight(l)) -> Sight(Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), l)):
  said.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), l, row(ss, Ne.Says{h, Nil{}}, ns, t, v, e, Unit{}), g)

# The message of a role
# ---------------------
#
# Its law is in pair_told_sight.bend. Here: what role one did not look at yet

def looks.parts(x: Ne.Parts<T.Bytes()>, +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +last: Ro.Last, +q: Maybe<&2, L.Body>, h: Lk.Looks(L.Who.one{}, l)) -> Lk.Looks(L.Who.one{}, Sm.Now.link(Tl.now.parts(x, l, w, ns, last, q))):
  match x:
    case Ne.Parts{_, +ps}:
      Lc.told(L.Who.one{}, L.Link.taken(l, w), w, ps, ns, last, q, Ln.taken(L.Who.one{}, l, w, h))

def looks.asked(x: Ne.Asked<T.Bytes()>, +ps: List<&2, Tl.Piece>, +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +last: Ro.Last, h: Lk.Looks(L.Who.one{}, l)) -> Lk.Looks(L.Who.one{}, Sm.Now.link(Tl.now.asked(x, ps, l, w, ns, last))):
  match x:
    case Ne.Asked{+hp, +q}:
      looks.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), l, w, ns, last, q, h)

def looks(m: Tl.Message, +l: L.Link, +w: L.Who, +hp: Pp.Heap(), h: Lk.Looks(L.Who.one{}, l)) -> Lk.Looks(L.Who.one{}, Sm.Now.link(Tl.now(m, l, w, hp))):
  match m:
    case Tl.Message{+ps, +ns, +last, +q}:
      looks.asked(Tl.request(last, q, hp), ps, l, w, ns, last, h)

def out.is(x: Tl.Now) -> {Sm.Now.link(x) == Pp.Now.l(Tp.out(x)) : L.Link}:
  match x:
    case Tl.Now{_, _}:
      {==}
