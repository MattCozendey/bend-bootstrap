# What the moves of the link do to the flags
# ==========================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ./top_flags.bend as F
import ./top_rows.bend as Rw

def at(p: F.Flags, w: L.Who) -> F.Flag:
  match p w:
    case F.Flags{a, _, _, _, _} L.Who.one{}: a
    case F.Flags{_, b, _, _, _} L.Who.two{}: b
    case F.Flags{_, _, c, _, _} L.Who.out{}: c

def put(p: F.Flags, w: L.Who, f: F.Flag) -> F.Flags:
  match p w:
    case F.Flags{_, b, c, ps, main} L.Who.one{}: F.Flags{f, b, c, ps, main}
    case F.Flags{a, _, c, ps, main} L.Who.two{}: F.Flags{a, f, c, ps, main}
    case F.Flags{a, b, _, ps, main} L.Who.out{}: F.Flags{a, b, f, ps, main}

def Flag.runs(f: F.Flag) -> Bool:
  match f:
    case F.Flag{b, _}: b

def Flag.dead(f: F.Flag) -> Bool:
  match f:
    case F.Flag{_, b}: b

def side.at(l: L.Link, w: L.Who) -> {F.flag(L.Link.side(l, w)) == at(F.flags(l), w) : F.Flag}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}: {==}

def flag.runs(s: L.Side) -> {L.Side.runs(s) == Flag.runs(F.flag(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def flag.dead(s: L.Side) -> {L.Side.is_dead(s) == Flag.dead(F.flag(s)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# LEMMAS: what the link says is what the flags say
def runs.is(+l: L.Link, +w: L.Who) -> {L.Side.runs(L.Link.side(l, w)) == Flag.runs(at(F.flags(l), w)) : Bool}:
  Equal.trans(Bool, L.Side.runs(L.Link.side(l, w)), Flag.runs(F.flag(L.Link.side(l, w))), Flag.runs(at(F.flags(l), w)), flag.runs(L.Link.side(l, w)), Equal.cong(F.Flag, Bool, z => Flag.runs(z), F.flag(L.Link.side(l, w)), at(F.flags(l), w), side.at(l, w)))

def dead.is(+l: L.Link, +w: L.Who) -> {L.Side.is_dead(L.Link.side(l, w)) == Flag.dead(at(F.flags(l), w)) : Bool}:
  Equal.trans(Bool, L.Side.is_dead(L.Link.side(l, w)), Flag.dead(F.flag(L.Link.side(l, w))), Flag.dead(at(F.flags(l), w)), flag.dead(L.Link.side(l, w)), Equal.cong(F.Flag, Bool, z => Flag.dead(z), F.flag(L.Link.side(l, w)), at(F.flags(l), w), side.at(l, w)))

def set.at(l: L.Link, w: L.Who, -s: L.Side) -> {F.flags(L.Link.set(l, w, s)) == put(F.flags(l), w, F.flag(s)) : F.Flags}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}: {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}: {==}

def runs.flag(s: L.Side, -b: Bool) -> {F.flag(L.Side.with_runs(s, b)) == F.Flag{b, Flag.dead(F.flag(s))} : F.Flag}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def set.runs(+l: L.Link, +w: L.Who, +b: Bool) -> {F.flags(L.Link.set(l, w, L.Side.with_runs(L.Link.side(l, w), b))) == put(F.flags(l), w, F.Flag{b, Flag.dead(at(F.flags(l), w))}) : F.Flags}:
  %side.at(l, w) : {F.flags(L.Link.set(l, w, L.Side.with_runs(L.Link.side(l, w), b))) == put(F.flags(l), w, F.Flag{b, Flag.dead(_)}) : F.Flags}
  %runs.flag(L.Link.side(l, w), b) : {F.flags(L.Link.set(l, w, L.Side.with_runs(L.Link.side(l, w), b))) == put(F.flags(l), w, _) : F.Flags}
  set.at(l, w, L.Side.with_runs(L.Link.side(l, w), b))

def ended.flag(s: L.Side) -> {F.flag(L.Side.rests(L.Side.with_runs(s, False{}), L.Wait.none{}, Tr.Tree.none{}, Nil{})) == F.Flag{False{}, Flag.dead(F.flag(s))} : F.Flag}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# LEMMA: a take
def taken(+l: L.Link, +w: L.Who) -> {F.flags(L.Link.taken(l, w)) == put(F.flags(l), w, F.Flag{False{}, Flag.dead(at(F.flags(l), w))}) : F.Flags}:
  +t: L.Side = L.Side.rests(L.Side.with_runs(L.Link.side(l, w), False{}), L.Wait.none{}, Tr.Tree.none{}, Nil{})
  %side.at(l, w) : {F.flags(L.Link.set(l, w, t)) == put(F.flags(l), w, F.Flag{False{}, Flag.dead(_)}) : F.Flags}
  %ended.flag(L.Link.side(l, w)) : {F.flags(L.Link.set(l, w, t)) == put(F.flags(l), w, _) : F.Flags}
  set.at(l, w, t)

# A launch
# --------

def idle.flag(s: L.Side, h: {L.Side.is_idle(s) == True{} : Bool}) -> {F.flag(s) == F.Flag{False{}, False{}} : F.Flag}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}: {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, d}: K.ff({F.Flag{True{}, d} == F.Flag{False{}, False{}} : F.Flag}, h)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}: K.ff({F.Flag{False{}, True{}} == F.Flag{False{}, False{}} : F.Flag}, h)

# without a row nothing changes. With one, the role was idle and lives, and runs now
def Started(+l: L.Link, +w: L.Who, x: L.Launch) -> Data:
  match x:
    case L.Launch{+m, None{}}: F.E(l, m)
    case L.Launch{+m, Some{_}}: K.P2({at(F.flags(l), w) == F.Flag{False{}, False{}} : F.Flag}, {F.flags(m) == put(F.flags(l), w, F.Flag{True{}, False{}}) : F.Flags})

def last(b: Bool, x: L.Line, +w: L.Who) -> Rw.N(x, L.Line.last(b, x, w)):
  match b:
    case True{}: Rw.evict(x, w)
    case False{}: {==}

def start.if(b: Bool, +l: L.Link, x: L.Line, +w: L.Who, +e: F.E(l, Rw.ln(x)), +i: {at(F.flags(l), w) == F.Flag{False{}, False{}} : F.Flag}) -> Started(l, w, L.Line.start.if(b, x, w)):
  match b x:
    case False{} L.Line{_, _, _, _}: e
    case True{} L.Line{+m, +rev, _, _}:
      +g: {at(F.flags(m), w) == F.Flag{False{}, False{}} : F.Flag} = Equal.trans(F.Flag, at(F.flags(m), w), at(F.flags(l), w), F.Flag{False{}, False{}}, Equal.cong(F.Flags, F.Flag, z => at(z, w), F.flags(m), F.flags(l), e), i)
      Tuple{i, (%e : {F.flags(L.Link.set(m, w, L.Side.with_runs(L.Link.side(m, w), True{}))) == put(_, w, F.Flag{True{}, False{}}) : F.Flags};
        %Equal.cong(F.Flag, F.Flag, z => F.Flag{True{}, Flag.dead(z)}, at(F.flags(m), w), F.Flag{False{}, False{}}, g) : {F.flags(L.Link.set(m, w, L.Side.with_runs(L.Link.side(m, w), True{}))) == put(F.flags(m), w, _) : F.Flags};
        set.runs(m, w, True{}))}

def launch.if(b: Bool, +l: L.Link, +w: L.Who, +e: {L.Link.is_ready(l, w) == b : Bool}) -> Started(l, w, L.Link.launch.if(b, l, w)):
  match b:
    case False{}: {==}
    case True{}:
      +x: L.Line = L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))}
      +y: L.Line = L.Link.line(w, x)
      +z: L.Line = L.Line.last(L.Line.is_over(y), y, w)
      +i: {F.flag(L.Link.side(l, w)) == F.Flag{False{}, False{}} : F.Flag} = idle.flag(L.Link.side(l, w), K.and.l(L.Side.is_idle(L.Link.side(l, w)), L.Side.hears(L.Link.side(l, w)) || (L.Wait.is_none(L.Side.wait(L.Link.side(l, w))) && ((L.Link.main(l) && L.Who.is_same(w, L.Who.one{})) || Nat.is_lt(0n, L.Side.count(L.Link.side(l, w))))), e))
      start.if(L.Line.is_over(y), l, z, w, Rw.n.tr(x, y, z, Rw.line(w, x), last(L.Line.is_over(y), y, w)), Equal.trans(F.Flag, at(F.flags(l), w), F.flag(L.Link.side(l, w)), F.Flag{False{}, False{}}, Equal.sym(F.Flag, F.flag(L.Link.side(l, w)), at(F.flags(l), w), side.at(l, w)), i))

# LEMMA
def launch(+l: L.Link, +w: L.Who) -> Started(l, w, L.Link.launch(l, w)):
  launch.if(L.Link.is_ready(l, w), l, w, {==})

# What the link waits for
# -----------------------

def Woken.l(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}: l

def wait.near(x: L.Wait, +l: L.Link, +w: L.Who) -> F.E(l, Woken.l(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}: F.set(l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}), F.s.wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}))
    case L.Wait.any{}: {==}
    case L.Wait.none{}: {==}
    case L.Wait.user{}: {==}

def woken.if(b: Bool, +l: L.Link, +w: L.Who) -> F.E(l, Woken.l(L.Woken.if(b, l, w))):
  match b:
    case True{}: wait.near(L.Side.wait(L.Link.side(l, w)), l, w)
    case False{}: {==}

def near(+l: L.Link, +w: L.Who) -> F.E(l, Woken.l(L.Link.near(l, w))):
  woken.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def Rest.l(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}: l

def rest.all(x: L.Rest, b: Bool) -> F.E(Rest.l(x), Rest.l(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}: {==}
    case L.Rest{_, _} False{}: {==}

def woken.rest(x: L.Woken, +w: L.Who) -> F.E(Woken.l(x), Rest.l(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}: {==}

def rest.or(x: L.Rest, -more: L.Link -> L.Rest, go: @+l: L.Link -> F.E(l, Rest.l(more(l)))) -> F.E(Rest.l(x), Rest.l(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}: {==}
    case L.Rest{+l, None{}}: go(l)

def near.rest(+l: L.Link, +w: L.Who) -> F.E(l, Rest.l(L.Woken.rest(L.Link.near(l, w), w))):
  F.tr(l, Woken.l(L.Link.near(l, w)), Rest.l(L.Woken.rest(L.Link.near(l, w), w)), near(l, w), woken.rest(L.Link.near(l, w), w))

def near.or(+l: L.Link, +w: L.Who, -more: L.Link -> L.Rest, go: @+k: L.Link -> F.E(k, Rest.l(more(k)))) -> F.E(l, Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, w), w), more))):
  F.tr(l, Rest.l(L.Woken.rest(L.Link.near(l, w), w)), Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, w), w), more)), near.rest(l, w), rest.or(L.Woken.rest(L.Link.near(l, w), w), more, go))

def rest(b: Bool, +l: L.Link, +is_last: Bool) -> F.E(l, Rest.l(L.Link.rest(b, l, is_last))):
  match b:
    case True{}:
      F.tr(l, Rest.l(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{})), Rest.l(L.Link.rest(True{}, l, is_last)), near.rest(l, L.Who.one{}), rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), is_last || Bool.not(L.Link.runs(l))))
    case False{}:
      F.tr(l, Rest.l(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}))), Rest.l(L.Link.rest(False{}, l, is_last)),
        near.or(l, L.Who.one{}, (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), +m => near.or(m, L.Who.two{}, k => L.Rest{k, None{}}, +k => {==})),
        rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})),
          Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{})))))

def Out.l(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}: l

def ask_said(l: L.Link) -> F.E(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def said.end(x: L.Said, y: L.Rest) -> F.E(Rest.l(y), Out.l(L.Said.end(x, y))):
  match x y:
    case L.Said{_, _} L.Rest{l, _}: ask_said(l)

def line.out(x: L.Line, +is_last: Bool) -> F.E(Rw.ln(x), Out.l(L.Line.out(x, is_last))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +a: L.Rest = L.Link.rest(L.Link.main(l), l, is_last)
      +c: Bool = Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))
      +b: L.Rest = L.Rest.all(a, c)
      F.tr(l, Rest.l(a), Out.l(L.Said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)), rest(L.Link.main(l), l, is_last),
        F.tr(Rest.l(a), Rest.l(b), Out.l(L.Said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)), rest.all(a, c), said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), b)))

# LEMMA
def out_of(+l: L.Link, +is_last: Bool) -> F.E(l, Out.l(L.Link.out_of(l, is_last))):
  +x: L.Line = L.Line{l, Nil{}, L.Link.cap(l), True{}}
  +y: L.Line = L.Line.evict(x, L.Who.out{})
  +z: L.Line = L.Link.line(L.Who.out{}, y)
  F.tr(l, Rw.ln(z), Out.l(L.Line.out(z, is_last)), Rw.n.tr(x, y, z, Rw.evict(x, L.Who.out{}), Rw.line(L.Who.out{}, y)), line.out(z, is_last))

# What comes next
# ---------------

# take: this role runs
def Acts(+l: L.Link, x: L.Acting) -> Data:
  match x:
    case L.Acting{+m, L.Act.take{+w}}: K.P2(F.E(l, m), {Flag.runs(at(F.flags(l), w)) == True{} : Bool})
    case L.Acting{+m, _}: F.E(l, m)

def acts.from(-l: L.Link, -m: L.Link, +e: F.E(l, m), x: L.Acting, +h: Acts(m, x)) -> Acts(l, x):
  match x:
    case L.Acting{+n, L.Act.take{+w}}: Tuple{F.tr(l, m, n, e, K.p2.fst(F.E(m, n), {Flag.runs(at(F.flags(m), w)) == True{} : Bool}, h)), (%e : {Flag.runs(at(_, w)) == True{} : Bool}; K.p2.snd(F.E(m, n), {Flag.runs(at(F.flags(m), w)) == True{} : Bool}, h))}
    case L.Acting{+n, L.Act.wake{_}}: F.tr(l, m, n, e, h)
    case L.Acting{+n, L.Act.idle{}}: F.tr(l, m, n, e, h)

def woken.act(+l: L.Link, x: L.Woken, other: L.Link -> L.Acting, +e: F.E(l, Woken.l(x)), go: @+m: L.Link -> Acts(m, other(m))) -> Acts(l, L.Woken.act(x, other)):
  match x:
    case L.Woken{_, Some{_}}: e
    case L.Woken{+m, None{}}: acts.from(l, m, e, other(m), go(m))

def runs.act(b: Bool, +l: L.Link, +w: L.Who, other: L.Link -> L.Acting, +e: {L.Side.runs(L.Link.side(l, w)) == b : Bool}, go: @+m: L.Link -> Acts(m, other(m))) -> Acts(l, L.Runs.act(b, l, w, other)):
  match b:
    case True{}: Tuple{{==}, Equal.trans(Bool, Flag.runs(at(F.flags(l), w)), L.Side.runs(L.Link.side(l, w)), True{}, Equal.sym(Bool, L.Side.runs(L.Link.side(l, w)), Flag.runs(at(F.flags(l), w)), runs.is(l, w)), e)}
    case False{}: woken.act(l, L.Link.near(l, w), other, near(l, w), go)

# LEMMA
def act(+l: L.Link, +w: L.Who) -> Acts(l, L.Link.act(l, w)):
  runs.act(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), {==},
    +m => runs.act(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, {==}, +k => {==}))

# LEMMA: a role that runs is the one that is taken in
def act.runs(+l: L.Link, +w: L.Who, e: {L.Side.runs(L.Link.side(l, w)) == True{} : Bool}) -> {L.Link.act(l, w) == L.Acting{l, L.Act.take{w}} : L.Acting}:
  %Equal.sym(Bool, L.Side.runs(L.Link.side(l, w)), True{}, e) : {L.Runs.act(_, l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}})) == L.Acting{l, L.Act.take{w}} : L.Acting}
  {==}

def wake(+l: L.Link, +c: U32) -> F.E(l, L.Link.wake(l, c)):
  F.stop_all(l, [c])

# The end of a role
# -----------------

def end_all(cs: L.Us(), +l: L.Link) -> F.E(l, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}: F.tr(l, L.Link.ended(l, c, L.Answer.local{}), L.Link.end_all(rest, L.Link.ended(l, c, L.Answer.local{})), F.ended(l, c, L.Answer.local{}), end_all(rest, L.Link.ended(l, c, L.Answer.local{})))

def end.flag(s: L.Side) -> {F.flag(L.Side.end(s)) == F.Flag{False{}, True{}} : F.Flag}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

# LEMMA
def died(+l: L.Link, +w: L.Who) -> {F.flags(L.Link.died(l, w)) == put(F.flags(l), w, F.Flag{False{}, True{}}) : F.Flags}:
  +s: L.Side = L.Link.side(l, w)
  +a: L.Link = L.Link.set(l, w, L.Side.end(s))
  +m: L.Link = L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a)
  +open: L.Dict(U32) = L.Side.open(L.Link.side(m, w))
  +b: L.Link = L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m)
  +c: L.Link = L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b)
  +z: L.Link = L.Link.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c)
  +e: F.E(a, z) = F.tr(a, m, z, end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a), F.tr(m, b, z, F.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m),
    F.tr(b, c, z, F.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b), F.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c))))
  %end.flag(s) : {F.flags(z) == put(F.flags(l), w, _) : F.Flags}
  Equal.trans(F.Flags, F.flags(z), F.flags(a), put(F.flags(l), w, F.flag(L.Side.end(s))), e, set.at(l, w, L.Side.end(s)))
