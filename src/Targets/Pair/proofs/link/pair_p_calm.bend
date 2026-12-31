# From one link to the next no step starts or ends
# ================================================
#
# The parts .calm of pair_parts.bend: who runs and who is dead stays, and a full supply stays full. They need nothing of the link.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ../top_flags.bend as Fl
import ../top_moves.bend as Mo
import ../top_tells.bend as Te
import ./inv.bend as I
import ./grows.bend as Gr
import ./ons_row.bend as Or
import ./ons_step.bend as Os
import ./marks_step.bend as Ms
import ./roles.bend as Rk
import ./pair_parts.bend as Pp

# The flags without the places
# ----------------------------

type Bare is Data:
  Bare{one: Fl.Flag, two: Fl.Flag, out: Fl.Flag, main: Bool}

def bare(p: Fl.Flags) -> Bare:
  match p:
    case Fl.Flags{one, two, out, _, main}:
      Bare{one, two, out, main}

def V(-l: L.Link, -m: L.Link) -> Data:
  {bare(Fl.flags(m)) == bare(Fl.flags(l)) : Bare}

def self(-l: L.Link) -> V(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: V(l, m), b: V(m, n)) -> V(l, n):
  Equal.trans(Bare, bare(Fl.flags(n)), bare(Fl.flags(m)), bare(Fl.flags(l)), b, a)

# what keeps the places as well
def of(-l: L.Link, -m: L.Link, e: Fl.E(l, m)) -> V(l, m):
  Equal.cong(Fl.Flags, Bare, z => bare(z), Fl.flags(m), Fl.flags(l), e)

# A call that somebody gets
# -------------------------

def place(l: L.Link, -next: L.Who -> L.Link -> L.Link, -none: L.Link -> L.Link, h: @+w: L.Who -> @+m: L.Link -> V(m, next(w)(m)), g: @+m: L.Link -> V(m, none(m))) -> V(l, L.Place.take(l, next, none)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +places}, +ask, +asked, +loose, +gone}:
      h(w)(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone})
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      g(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone})

def offer(b: Bool, +l: L.Link, +c: U32, +v: L.Who) -> V(l, L.Link.offer(b, l, c, v)):
  match b:
    case False{}:
      of(l, L.Link.no(l, c), Te.no(l, c))
    case True{}:
      place(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c),
        +w => +m => of(m, L.Link.send(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w, k => L.Link.no(k, c)),
          Te.sent(m, c, v, w, Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)))),
        +m => of(m, L.Link.no(m, c), Te.no(m, c)))

def named.fork(n: L.Named, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool) -> V(Te.Named.l(n), L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      +m = {L.Link.open(l, w, t, c) : L.Link}
      +k = {L.Link.part(m, p, c) : L.Link}
      then(l, m, L.Link.offer(b, k, c, w), of(l, m, Te.open(l, w, t, c)), then(m, k, L.Link.offer(b, k, c, w), of(m, k, Te.part(m, p, c)), offer(b, k, c, w)))

def fork(+l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32) -> V(l, L.Link.fork(l, w, p, t, at)):
  +m = {L.Link.use(l, L.Link.node(l, w, at)) : L.Link}
  +x = {L.Call{L.Link.node(l, w, at), w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +n = {L.Link.add(m, x) : L.Named}
  then(l, m, L.Link.fork(l, w, p, t, at), of(l, m, Fl.use(l, L.Link.node(l, w, at))), then(m, Te.Named.l(n), L.Link.fork(l, w, p, t, at), of(m, Te.Named.l(n), Te.add(m, x)), named.fork(n, w, t, p, L.Under.is_ok(p, l, w))))

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, h: V(l, other(l))) -> V(l, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      of(l, L.Link.send(True{}, l, c, w, k => L.Link.no(k, c)), Te.send(True{}, l, c, w))
    case False{}:
      h

def serve(+c: U32, +w: L.Who, +l: L.Link) -> V(l, L.Link.serve(c, w, l)):
  send(L.Link.can(l, w, c), l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))),
    send(L.Link.can(l, L.Who.two{}, c), l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)),
      send(L.Link.can(l, L.Who.one{}, c), l, c, L.Who.one{}, j => L.Link.no(j, c), of(l, L.Link.no(l, c), Te.no(l, c)))))

def named.serve(n: L.Named, +t: U32) -> V(Te.Named.l(n), L.Named.serve(n, t)):
  match n:
    case L.Named{+l, +c}:
      +m = {L.Link.open(l, L.Who.out{}, t, c) : L.Link}
      then(l, m, L.Named.serve(L.Named{l, c}, t), of(l, m, Te.open(l, L.Who.out{}, t, c)), place(m, w => k => L.Link.serve(c, w, k), k => L.Link.serve(c, L.Who.two{}, k), +w => +k => serve(c, w, k), +k => serve(c, L.Who.two{}, k)))

def submit(+l: L.Link, +t: U32, +root: U32) -> V(l, L.Link.submit(l, t, root)):
  +m = {L.Link.use(l, L.Link.node(l, L.Who.out{}, root)) : L.Link}
  +x = {L.Call{L.Link.node(l, L.Who.out{}, root), L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  +n = {L.Link.add(m, x) : L.Named}
  then(l, m, L.Link.submit(l, t, root), of(l, m, Fl.use(l, L.Link.node(l, L.Who.out{}, root))), then(m, Te.Named.l(n), L.Link.submit(l, t, root), of(m, Te.Named.l(n), Te.add(m, x)), named.serve(n, t)))

# What a side says
# ----------------

def note(n: Ro.Note, +w: L.Who, +l: L.Link) -> V(l, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(l, w, p, t, at)
    case Ro.Note.ready{+c, +at}:
      of(l, L.Link.note(Ro.Note.ready{c, at}, w, l), Fl.ended(l, c, L.Answer.value{L.Link.node(l, w, at)}))
    case Ro.Note.none{+c}:
      of(l, L.Link.note(Ro.Note.none{c}, w, l), Fl.ended(l, c, L.Answer.local{}))
    case Ro.Note.drop{+t}:
      of(l, L.Link.note(Ro.Note.drop{t}, w, l), Te.drop(l, L.Link.by_ticket(l, w, t)))

def notes(ns: List<&2, Ro.Note>, +w: L.Who, +l: L.Link) -> V(l, L.Link.notes(ns, w, l)):
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      then(l, L.Link.note(n, w, l), L.Link.notes(rest, w, L.Link.note(n, w, l)), note(n, w, l), notes(rest, w, L.Link.note(n, w, l)))

def told(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +x: Ro.Last, +q: Maybe<&2, L.Body>) -> V(l, L.Link.told(l, w, ps, ns, x, q)):
  +m = {L.Link.parts(ps, w, l) : L.Link}
  +n = {L.Link.notes(ns, w, m) : L.Link}
  then(l, m, L.Link.last(x, w, n, q), of(l, m, Te.parts(ps, w, l)), then(m, n, L.Link.last(x, w, n, q), notes(ns, w, m), of(n, L.Link.last(x, w, n, q), Te.last(x, w, n, q))))

def blocks(ss: List<&2, Ro.Slice<L.Body>>, +w: L.Who, +l: L.Link) -> V(l, L.Link.blocks(ss, w, l)):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      +m = {L.Link.block(l, w, s) : L.Link}
      then(l, m, L.Link.blocks(rest, w, m), of(l, m, Te.block(l, w, s)), blocks(rest, w, m))

def user(+l: L.Link, +s: Ro.Say<L.Body>) -> V(l, L.Link.user(l, s)):
  of(l, L.Link.user(l, s), Fl.set(l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), Fl.s.user(L.Link.side(l, L.Who.one{}), Some{s})))

def say(s: Ro.Say<L.Body>, +l: L.Link) -> V(l, L.Link.say(s, l)):
  match s:
    case Ro.Say.begin{+i}:
      user(l, Ro.Say.begin{i})
    case Ro.Say.response{+r}:
      user(l, Ro.Say.response{r})
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      then(l, m, L.Link.submit(m, t, root), blocks(ss, L.Who.out{}, l), submit(m, t, root))
    case Ro.Say.cancel{+t}:
      of(l, L.Link.say(Ro.Say.cancel{t}, l), Te.drop(l, L.Link.by_ticket(l, L.Who.out{}, t)))
    case Ro.Say.local{+c}:
      of(l, L.Link.say(Ro.Say.local{c}, l), Fl.ended(l, c, L.Answer.local{}))
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      +m = {L.Link.blocks(ss, L.Who.out{}, l) : L.Link}
      +a = {L.Answer.value{L.Link.node(m, L.Who.out{}, root)} : L.Answer}
      then(l, m, L.Link.ended(m, c, a), blocks(ss, L.Who.out{}, l), of(m, L.Link.ended(m, c, a), Fl.ended(m, c, a)))
    case Ro.Say.evict{+cells}:
      of(l, L.Link.say(Ro.Say.evict{cells}, l), Te.unkeys(cells, L.Who.out{}, l))
    case Ro.Say.welcome{_}:
      {==}

def says(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link) -> V(l, L.Link.says(ss, l)):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      then(l, L.Link.say(s, l), L.Link.says(rest, L.Link.say(s, l)), say(s, l), says(rest, L.Link.say(s, l)))

def next(l: L.Link, -ps: List<&2, L.Who>) -> V(l, L.Link.next(l, ps)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def want(c: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> V(l, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      of(l, L.Link.drop_from(l, w, n), Fl.drop_from(l, w, n))
    case None{}:
      {==}

# The parts
# ---------

def bare.main(p: Bare) -> Bool:
  match p:
    case Bare{_, _, _, x}:
      x

def bare.at(p: Bare, w: L.Who) -> Fl.Flag:
  match p w:
    case Bare{x, _, _, _} L.Who.one{}:
      x
    case Bare{_, x, _, _} L.Who.two{}:
      x
    case Bare{_, _, x, _} L.Who.out{}:
      x

def main.is(l: L.Link) -> {L.Link.main(l) == bare.main(bare(Fl.flags(l))) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.is(l: L.Link, w: L.Who) -> {I.s.runs(l, w) == Mo.Flag.runs(bare.at(bare(Fl.flags(l)), w)) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def dead.is(l: L.Link, w: L.Who) -> {I.s.dead(l, w) == Mo.Flag.dead(bare.at(bare(Fl.flags(l)), w)) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def main.eq(+l: L.Link, +m: L.Link, h: V(l, m)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %Equal.sym(Bool, L.Link.main(m), bare.main(bare(Fl.flags(m))), main.is(m)) : {_ == L.Link.main(l) : Bool}
  %Equal.sym(Bool, L.Link.main(l), bare.main(bare(Fl.flags(l))), main.is(l)) : {bare.main(bare(Fl.flags(m))) == _ : Bool}
  Equal.cong(Bare, Bool, z => bare.main(z), bare(Fl.flags(m)), bare(Fl.flags(l)), h)

def flags(+l: L.Link, +m: L.Link, +w: L.Who, +h: V(l, m)) -> Pp.Flags(l, m, w):
  Tuple{(%Equal.sym(Bool, I.s.runs(m, w), Mo.Flag.runs(bare.at(bare(Fl.flags(m)), w)), runs.is(m, w)) : {_ == I.s.runs(l, w) : Bool};
      %Equal.sym(Bool, I.s.runs(l, w), Mo.Flag.runs(bare.at(bare(Fl.flags(l)), w)), runs.is(l, w)) : {Mo.Flag.runs(bare.at(bare(Fl.flags(m)), w)) == _ : Bool};
      Equal.cong(Bare, Bool, z => Mo.Flag.runs(bare.at(z, w)), bare(Fl.flags(m)), bare(Fl.flags(l)), h)),
    (%Equal.sym(Bool, I.s.dead(m, w), Mo.Flag.dead(bare.at(bare(Fl.flags(m)), w)), dead.is(m, w)) : {_ == I.s.dead(l, w) : Bool};
      %Equal.sym(Bool, I.s.dead(l, w), Mo.Flag.dead(bare.at(bare(Fl.flags(l)), w)), dead.is(l, w)) : {Mo.Flag.dead(bare.at(bare(Fl.flags(m)), w)) == _ : Bool};
      Equal.cong(Bare, Bool, z => Mo.Flag.dead(bare.at(z, w)), bare(Fl.flags(m)), bare(Fl.flags(l)), h))}

def calm(+l: L.Link, +m: L.Link, +h: V(l, m), g: Gr.On(l, m)) -> Pp.Calm(l, m):
  Tuple{main.eq(l, m, h), Tuple{g, Tuple{flags(l, m, L.Who.one{}, h), Tuple{flags(l, m, L.Who.two{}, h), flags(l, m, L.Who.out{}, h)}}}}

# LAW
def hear() -> Pp.Hear.calm(Unit{}):
  +l => +ss => +ps => calm(l, L.Link.says(ss, L.Link.next(l, ps)), then(l, L.Link.next(l, ps), L.Link.says(ss, L.Link.next(l, ps)), next(l, ps), says(ss, L.Link.next(l, ps))),
    Gr.then(l, L.Link.next(l, ps), L.Link.says(ss, L.Link.next(l, ps)), Gr.next(l, ps), Gr.says(ss, L.Link.next(l, ps))))

# LAW
def wake() -> Pp.Wake.calm(Unit{}):
  +l => +c => calm(l, L.Link.wake(l, c), of(l, L.Link.wake(l, c), Mo.wake(l, c)), Gr.wake(l, c))

# LAW
def tells() -> Pp.Told.calm(Unit{}):
  +l => +w => +ps => +ns => +x => +q => calm(l, L.Link.told(l, w, ps, ns, x, q), told(l, w, ps, ns, x, q), Gr.told(l, w, ps, ns, x, q))

# LAW
def give() -> Pp.Give.calm(Unit{}):
  +l => +w => +k => calm(l, L.Link.give_up(l, w, k), want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), l, w), Os.give_up(l, l, w, k, Gr.self(l)))

# LAW
def clean() -> Pp.Clean.calm(Unit{}):
  +l => calm(l, L.Link.clean(l), of(l, L.Link.clean(l), Fl.clean(l)), Os.clean(l, l, Gr.self(l)))

# The next act
# ------------

def Runs(-l: L.Link, w: L.Who) -> Data:
  {Mo.Flag.runs(Mo.at(Fl.flags(l), w)) == True{} : Bool}

def runs.at(+l: L.Link, +w: L.Who, h: Runs(l, w)) -> {I.s.runs(l, w) == True{} : Bool}:
  Equal.trans(Bool, I.s.runs(l, w), Mo.Flag.runs(Mo.at(Fl.flags(l), w)), True{}, Mo.runs.is(l, w), h)

def act.of(+l: L.Link, x: L.Acting, a: Mo.Acts(l, x), g: Gr.On(l, Ms.Acting.link(x)), +o: {I.s.runs(l, L.Who.out{}) == False{} : Bool}) -> K.P2(Pp.Calm(l, Pp.act.link(x)), Pp.Takes(x)):
  match x a:
    case L.Acting{+m, L.Act.take{L.Who.one{}}} Tuple{+e, r}:
      Tuple{calm(l, m, of(l, m, e), g), runs.at(m, L.Who.one{}, (%Equal.sym(Fl.Flags, Fl.flags(m), Fl.flags(l), e) : {Mo.Flag.runs(Mo.at(_, L.Who.one{})) == True{} : Bool}; r))}
    case L.Acting{+m, L.Act.take{L.Who.two{}}} Tuple{+e, r}:
      Tuple{calm(l, m, of(l, m, e), g), runs.at(m, L.Who.two{}, (%Equal.sym(Fl.Flags, Fl.flags(m), Fl.flags(l), e) : {Mo.Flag.runs(Mo.at(_, L.Who.two{})) == True{} : Bool}; r))}
    case L.Acting{+m, L.Act.take{L.Who.out{}}} Tuple{_, r}:
      K.ft(K.P2(Pp.Calm(l, m), Empty), Equal.trans(Bool, True{}, I.s.runs(l, L.Who.out{}), False{}, Equal.sym(Bool, I.s.runs(l, L.Who.out{}), True{}, runs.at(l, L.Who.out{}, r)), o))
    case L.Acting{+m, L.Act.wake{_}} e:
      Tuple{calm(l, m, of(l, m, e), g), Unit{}}
    case L.Acting{+m, L.Act.idle{}} e:
      Tuple{calm(l, m, of(l, m, e), g), Unit{}}

# LAW
def act() -> Pp.Act.calm(Unit{}):
  +l => +w => +o => act.of(l, L.Link.act(l, w), Mo.act(l, w), Os.act(l, l, w, Gr.self(l)), o)

# One role changes
# ----------------

def Main(p: Fl.Flags) -> Bool:
  match p:
    case Fl.Flags{_, _, _, _, x}:
      x

def put.main(p: Fl.Flags, w: L.Who, -f: Fl.Flag) -> {Main(Mo.put(p, w, f)) == Main(p) : Bool}:
  match p w:
    case Fl.Flags{_, _, _, _, _} L.Who.one{}:
      {==}
    case Fl.Flags{_, _, _, _, _} L.Who.two{}:
      {==}
    case Fl.Flags{_, _, _, _, _} L.Who.out{}:
      {==}

def put.self(p: Fl.Flags, w: L.Who, -f: Fl.Flag) -> {Mo.at(Mo.put(p, w, f), w) == f : Fl.Flag}:
  match p w:
    case Fl.Flags{_, _, _, _, _} L.Who.one{}:
      {==}
    case Fl.Flags{_, _, _, _, _} L.Who.two{}:
      {==}
    case Fl.Flags{_, _, _, _, _} L.Who.out{}:
      {==}

def put.other(p: Fl.Flags, w: L.Who, -f: Fl.Flag, r: Rk.is.role(w)) -> K.P2({Mo.at(Mo.put(p, w, f), L.Who.other(w)) == Mo.at(p, L.Who.other(w)) : Fl.Flag}, {Mo.at(Mo.put(p, w, f), L.Who.out{}) == Mo.at(p, L.Who.out{}) : Fl.Flag}):
  match p w:
    case Fl.Flags{_, _, _, _, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case Fl.Flags{_, _, _, _, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case Fl.Flags{+a, +b, +c, +d, +e} L.Who.out{}:
      Empty.absurd(K.P2({Mo.at(Fl.Flags{a, b, f, d, e}, L.Who.other(L.Who.out{})) == Mo.at(Fl.Flags{a, b, c, d, e}, L.Who.other(L.Who.out{})) : Fl.Flag}, {f == c : Fl.Flag}), r)

def Main.is(l: L.Link) -> {L.Link.main(l) == Main(Fl.flags(l)) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def flags.at(+l: L.Link, +m: L.Link, +v: L.Who, +h: {Mo.at(Fl.flags(m), v) == Mo.at(Fl.flags(l), v) : Fl.Flag}) -> Pp.Flags(l, m, v):
  Tuple{(%Equal.sym(Bool, I.s.runs(m, v), Mo.Flag.runs(Mo.at(Fl.flags(m), v)), Mo.runs.is(m, v)) : {_ == I.s.runs(l, v) : Bool};
      %Equal.sym(Bool, I.s.runs(l, v), Mo.Flag.runs(Mo.at(Fl.flags(l), v)), Mo.runs.is(l, v)) : {Mo.Flag.runs(Mo.at(Fl.flags(m), v)) == _ : Bool};
      Equal.cong(Fl.Flag, Bool, z => Mo.Flag.runs(z), Mo.at(Fl.flags(m), v), Mo.at(Fl.flags(l), v), h)),
    (%Equal.sym(Bool, I.s.dead(m, v), Mo.Flag.dead(Mo.at(Fl.flags(m), v)), Mo.dead.is(m, v)) : {_ == I.s.dead(l, v) : Bool};
      %Equal.sym(Bool, I.s.dead(l, v), Mo.Flag.dead(Mo.at(Fl.flags(l), v)), Mo.dead.is(l, v)) : {Mo.Flag.dead(Mo.at(Fl.flags(m), v)) == _ : Bool};
      Equal.cong(Fl.Flag, Bool, z => Mo.Flag.dead(z), Mo.at(Fl.flags(m), v), Mo.at(Fl.flags(l), v), h))}

# f: the flags of w after it
def Puts(-l: L.Link, -m: L.Link, +w: L.Who, -f: Fl.Flag) -> Data:
  {Fl.flags(m) == Mo.put(Fl.flags(l), w, f) : Fl.Flags}

def puts.main(+l: L.Link, +m: L.Link, +w: L.Who, +f: Fl.Flag, h: Puts(l, m, w, f)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %Equal.sym(Bool, L.Link.main(m), Main(Fl.flags(m)), Main.is(m)) : {_ == L.Link.main(l) : Bool}
  %Equal.sym(Bool, L.Link.main(l), Main(Fl.flags(l)), Main.is(l)) : {Main(Fl.flags(m)) == _ : Bool}
  %Equal.sym(Fl.Flags, Fl.flags(m), Mo.put(Fl.flags(l), w, f), h) : {Main(_) == Main(Fl.flags(l)) : Bool}
  put.main(Fl.flags(l), w, f)

def puts.runs(+l: L.Link, +m: L.Link, +w: L.Who, +f: Fl.Flag, h: Puts(l, m, w, f)) -> {I.s.runs(m, w) == Mo.Flag.runs(f) : Bool}:
  %Equal.sym(Bool, I.s.runs(m, w), Mo.Flag.runs(Mo.at(Fl.flags(m), w)), Mo.runs.is(m, w)) : {_ == Mo.Flag.runs(f) : Bool}
  %Equal.sym(Fl.Flags, Fl.flags(m), Mo.put(Fl.flags(l), w, f), h) : {Mo.Flag.runs(Mo.at(_, w)) == Mo.Flag.runs(f) : Bool}
  Equal.cong(Fl.Flag, Bool, z => Mo.Flag.runs(z), Mo.at(Mo.put(Fl.flags(l), w, f), w), f, put.self(Fl.flags(l), w, f))

def puts.dead(+l: L.Link, +m: L.Link, +w: L.Who, +f: Fl.Flag, h: Puts(l, m, w, f)) -> {I.s.dead(m, w) == Mo.Flag.dead(f) : Bool}:
  %Equal.sym(Bool, I.s.dead(m, w), Mo.Flag.dead(Mo.at(Fl.flags(m), w)), Mo.dead.is(m, w)) : {_ == Mo.Flag.dead(f) : Bool}
  %Equal.sym(Fl.Flags, Fl.flags(m), Mo.put(Fl.flags(l), w, f), h) : {Mo.Flag.dead(Mo.at(_, w)) == Mo.Flag.dead(f) : Bool}
  Equal.cong(Fl.Flag, Bool, z => Mo.Flag.dead(z), Mo.at(Mo.put(Fl.flags(l), w, f), w), f, put.self(Fl.flags(l), w, f))

def puts.rest.of(+l: L.Link, +m: L.Link, +w: L.Who, +f: Fl.Flag, +h: Puts(l, m, w, f), x: K.P2({Mo.at(Mo.put(Fl.flags(l), w, f), L.Who.other(w)) == Mo.at(Fl.flags(l), L.Who.other(w)) : Fl.Flag}, {Mo.at(Mo.put(Fl.flags(l), w, f), L.Who.out{}) == Mo.at(Fl.flags(l), L.Who.out{}) : Fl.Flag})) ->
  K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{})):
  match x:
    case Tuple{a, b}:
      Tuple{flags.at(l, m, L.Who.other(w), (%Equal.sym(Fl.Flags, Fl.flags(m), Mo.put(Fl.flags(l), w, f), h) : {Mo.at(_, L.Who.other(w)) == Mo.at(Fl.flags(l), L.Who.other(w)) : Fl.Flag}; a)),
        flags.at(l, m, L.Who.out{}, (%Equal.sym(Fl.Flags, Fl.flags(m), Mo.put(Fl.flags(l), w, f), h) : {Mo.at(_, L.Who.out{}) == Mo.at(Fl.flags(l), L.Who.out{}) : Fl.Flag}; b))}

def puts.rest(+l: L.Link, +m: L.Link, +w: L.Who, +f: Fl.Flag, +h: Puts(l, m, w, f), r: Rk.is.role(w)) -> K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{})):
  puts.rest.of(l, m, w, f, h, put.other(Fl.flags(l), w, f, r))

# LAW
def died() -> Pp.Died.calm(Unit{}):
  +l => +w => r =>
    +m = {L.Link.died(l, w) : L.Link}
    +f = {Fl.Flag{False{}, True{}} : Fl.Flag}
    +h = {Mo.died(l, w) : Puts(l, m, w, f)}
    Tuple{puts.main(l, m, w, f, h), Tuple{Os.died(l, l, w, Gr.self(l)), Tuple{puts.dead(l, m, w, f, h), Tuple{puts.runs(l, m, w, f, h), puts.rest(l, m, w, f, h, r)}}}}

# LAW
def taken() -> Pp.Taken.calm(Unit{}):
  +l => +w => r =>
    +m = {L.Link.taken(l, w) : L.Link}
    +f = {Fl.Flag{False{}, Mo.Flag.dead(Mo.at(Fl.flags(l), w))} : Fl.Flag}
    +h = {Mo.taken(l, w) : Puts(l, m, w, f)}
    Tuple{puts.main(l, m, w, f, h), Tuple{Gr.taken(l, w), Tuple{puts.runs(l, m, w, f, h),
      Tuple{Equal.trans(Bool, I.s.dead(m, w), Mo.Flag.dead(Mo.at(Fl.flags(l), w)), I.s.dead(l, w), puts.dead(l, m, w, f, h), Equal.sym(Bool, I.s.dead(l, w), Mo.Flag.dead(Mo.at(Fl.flags(l), w)), Mo.dead.is(l, w))), puts.rest(l, m, w, f, h, r)}}}}

# A row and a message
# -------------------

def link.of(x: L.Launch, +l: L.Link, h: Gr.On(l, Or.Launch.link(x))) -> Gr.On(l, Pp.Launch.link(x)):
  match x:
    case L.Launch{_, _}:
      h

def out.of(x: L.Out, +l: L.Link, h: Gr.On(l, Or.Out.link(x))) -> Gr.On(l, Pp.Out.link(x)):
  match x:
    case L.Out{_, _}:
      h

# LAW
def launch() -> Pp.Launch.full(Unit{}):
  +l => +w => link.of(L.Link.launch(l, w), l, Or.launch(l, l, w, Gr.self(l)))

# LAW
def out() -> Pp.Say.full(Unit{}):
  +l => +b => out.of(L.Link.out_of(l, b), l, Or.out_of(l, l, b, Gr.self(l)))
