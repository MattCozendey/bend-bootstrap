# The loop of the host, request by request, and its end
# =====================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../Model/raw_fall.bend as Rfa
import ../control.bend as C
import ../storage.bend as S
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../top.bend as To
import ./own_links.bend as Re
import ./top_exact.bend as Ex
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_row.bend as Rw
import ./top_packet.bend as Pa
import ./top_heard.bend as Hd
import ./top_host.bend as Ho

def Bytes() -> Data:
  List<&2, T.Bytes()>

def looped(n: Nat, h: Ho.Host(), act: To.Act()) -> Ho.Res():
  H.Loop(~To.Top, ~To.Top.next, ~Rw.Env(), ~I.X, ~S.registry(~I.X, ~T.Bytes()), ~(s => c => S.change(~I.X, ~T.Bytes(), s, c)),
    ~S.route(~I.X, ~T.Bytes()), ~I.read, ~(s => x => size => Bi.local(~I.X, s, x, size)), ~S.start(~I.X, ~T.Bytes()), ~(e => k => l => m => y => bs => I.step(l, m, y, bs)),
    ~(s => k => ps => pulse => Bi.publish(~I.X, ~I.read, s, k, ps, pulse)), ~Bi.ask(~I.X), ~(s => q => Bi.external(~I.X, ~I.restore, s, q)), n, h, act)

def Run.seen(r: Ho.Run) -> Bytes():
  match r:
    case Ho.Run{_, _, seen}: seen

# what the host shows when the loop ends or has no fuel: the end, and what it asked its user, the first request first
type Fin is Data:
  Fin{o: Oc.Outcome, qs: Bytes()}

def Fin.of(+r: Ho.Res()) -> Fin:
  Fin{Bi.observe(~I.X, ~I.read, r), Rfa.sent(~I.X, Rfa.state(~I.X, r))}

def run(n: Nat, h: Ho.Host(), act: To.Act()) -> Fin:
  Fin.of(looped(n, h, act))

# the loop goes on after this answer
def Goes(a: H.Answer) -> Data:
  match a:
    case H.Answer.unsupported{}: Empty
    case H.Answer.not_done{}: Empty
    case _: Unit

def after(a: H.Answer, -n: Nat, -h: Ho.Host(), -c: To.Top, -q: H.Request, goes: Goes(a)) -> {Fin.of(H.Answer.next(~Ho.Host(), h, a, g => b => looped(n, g, To.Top.next(c, b)))) == run(n, h, To.Top.next(c, a)) : Fin}:
  match a:
    case H.Answer.ok{}: {==}
    case H.Answer.links{_}: {==}
    case H.Answer.bit{_}: {==}
    case H.Answer.output{_, _}: {==}
    case H.Answer.region{_}: {==}
    case H.Answer.lost{}: {==}
    case H.Answer.halt{_}: {==}
    case H.Answer.yield{}: {==}
    case H.Answer.out_of_memory{}: {==}
    case H.Answer.out_of_stack{}: {==}
    case H.Answer.refused{}: {==}
    case H.Answer.no_result{}: {==}
    case H.Answer.trap{}: {==}
    case H.Answer.unsupported{}: Empty.absurd({Fin.of(H.Answer.next(~Ho.Host(), h, H.Answer.unsupported{}, g => b => looped(n, g, To.Top.next(c, b)))) == run(n, h, To.Top.next(c, H.Answer.unsupported{})) : Fin}, goes)
    case H.Answer.not_done{}: Empty.absurd({Fin.of(H.Answer.next(~Ho.Host(), h, H.Answer.not_done{}, g => b => looped(n, g, To.Top.next(c, b)))) == run(n, h, To.Top.next(c, H.Answer.not_done{})) : Fin}, goes)

# LEMMA: one request
def next(+n: Nat, +h: Ho.Host(), +c: To.Top, +q: H.Request, +g: Ho.Host(), +a: H.Answer, e: {Ho.does(h, q) == H.Response{g, a} : Ho.Res()}, goes: Goes(a)) ->
  {run(1n+n, h, H.Action.send{c, q}) == run(n, g, To.Top.next(c, a)) : Fin}:
  %Equal.sym(Ho.Res(), Ho.does(h, q), H.Response{g, a}, e) : {Fin.of(H.Response.next(~Ho.Host(), _, g => b => looped(n, g, To.Top.next(c, b)))) == run(n, g, To.Top.next(c, a)) : Fin}
  after(a, n, g, c, q, goes)

def reqs(r: Ho.Run) -> Bytes():
  List.reverse(&2, T.Bytes(), Run.seen(r))

# LEMMA: no fuel
def none(f: Ho.Fix, r: Ho.Run, -t: C.Table, -m: M.Mem(), +a: Ho.Act, +b: Ho.Act, -c: To.Top, -q: H.Request) -> {run(0n, Ho.host(f, r, t, m, a, b), H.Action.send{c, q}) == Fin{Oc.Outcome.not_done{}, reqs(r)} : Fin}:
  match f r:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _}: {==}

# LEMMA: a role with too little fuel
def short(+n: Nat, +h: Ho.Host(), +c: To.Top, +q: H.Request, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, e: {Ho.does(h, q) == H.Response{Ho.host(f, r, t, m, a, b), H.Answer.not_done{}} : Ho.Res()}) ->
  {run(1n+n, h, H.Action.send{c, q}) == Fin{Oc.Outcome.not_done{}, reqs(r)} : Fin}:
  %Equal.sym(Ho.Res(), Ho.does(h, q), H.Response{Ho.host(f, r, t, m, a, b), H.Answer.not_done{}}, e) :
    {Fin.of(H.Response.next(~Ho.Host(), _, g => b => looped(n, g, To.Top.next(c, b)))) == Fin{Oc.Outcome.not_done{}, reqs(r)} : Fin}
  none(f, r, t, m, a, b, c, q)

# A request to the user
# ---------------------

def Hs() -> Data:
  H.Host<Rw.Env(), I.X>

def expose(+q: Hd.Rest, +t: C.Table, +m: M.Mem(), +ps: H.Ports(), +xs: Rw.Actors(), r: H.Range, +bs: T.Bytes(), h: M.Has(C.Table.live(t), m, r, bs)) ->
  {Ho.does(H.Host{Hd.env(q, t, m), ps, xs}, H.Request.ask{r}) == H.Host.reply(~Rw.Env(), ~I.X, ps, xs, Bi.ask(~I.X, Hd.env(q, t, m), bs)) : Ho.Res()}:
  match q r h:
    case Hd.Rest{+p, +net, +rs, +seen} H.Range{+i, +g, +o, +n} Tuple{+a, M.P4{eo, live, by, size}}:
      +e: Rw.Env() = Rw.env(p, net, t, m, rs, seen)
      +out: Ho.Res() = H.Host.reply(~Rw.Env(), ~I.X, ps, xs, Bi.ask(~I.X, e, bs))
      %Equal.sym(Nat, o, 0n, eo) : {H.Host.expose(~Rw.Env(), ~I.X, H.Host{e, ps, xs}, ps, xs, H.Range.lookup(H.Range{i, g, _, n}, C.Table.live(t)), owner => a => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, a, n), q => Bi.ask(~I.X, e, q)) == out : Ho.Res()}
      %Equal.sym(Maybe<&2, H.Backing>, H.Range.lookup(H.Range{i, g, 0n, n}, C.Table.live(t)), Some{H.Backing{None{}, g, a, n}}, Rw.lookup(C.Table.live(t), i, g, a, n, live)) :
        {H.Host.expose(~Rw.Env(), ~I.X, H.Host{e, ps, xs}, ps, xs, _, owner => a => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, a, n), q => Bi.ask(~I.X, e, q)) == out : Ho.Res()}
      %size : {Maybe.default(&2, Ho.Res(), Maybe.map(&2, T.Bytes(), Ho.Res(), ds => H.Host.reply(~Rw.Env(), ~I.X, ps, xs, Bi.ask(~I.X, e, ds)), Bi.local(~I.X, e, a, _)), H.Host.bad(~Rw.Env(), ~I.X, H.Host{e, ps, xs})) == out : Ho.Res()}
      %Equal.sym(Maybe<&2, T.Bytes()>, Bi.local(~I.X, e, a, Ro.size(bs)), Some{bs}, Rw.local(p, net, t, m, rs, seen, a, bs, by)) :
        {Maybe.default(&2, Ho.Res(), Maybe.map(&2, T.Bytes(), Ho.Res(), ds => H.Host.reply(~Rw.Env(), ~I.X, ps, xs, Bi.ask(~I.X, e, ds)), _), H.Host.bad(~Rw.Env(), ~I.X, H.Host{e, ps, xs})) == out : Ho.Res()}
      {==}

# LEMMA: with a response
def ask.more(f: Ho.Fix, +fate: List<&2, Bool>, +x: T.Bytes(), +rs: Bytes(), +seen: Bytes(), +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +r: H.Range, +bs: T.Bytes(), h: M.Has(C.Table.live(t), m, r, bs)) ->
  {Ho.does(Ho.host(f, Ho.Run{fate, Con{x, rs}, seen}, t, m, a, b), H.Request.ask{r})
    == H.Response{Ho.host(f, Ho.Run{fate, rs, Con{bs, seen}}, M.Issued.t(He.issued(t, x)), M.held(m, t, x), a, b), H.Answer.region{M.Issued.r(He.issued(t, x))}} : Ho.Res()}:
  match f:
    case Ho.Fix{+roles, +y, +i, +all}:
      +q: Hd.Rest = Ho.rest(Ho.Fix{roles, y, i, all}, Ho.Run{fate, Con{x, rs}, seen})
      +q2: Hd.Rest = Ho.rest(Ho.Fix{roles, y, i, all}, Ho.Run{fate, rs, Con{bs, seen}})
      Equal.trans(Ho.Res(), Ho.does(H.Host{Hd.env(q, t, m), Ho.ports(a, b), Ho.actors(a, b)}, H.Request.ask{r}), H.Host.reply(~Rw.Env(), ~I.X, Ho.ports(a, b), Ho.actors(a, b), Bi.private(~I.X, Hd.env(q2, t, m), x)),
        H.Response{H.Host{Hd.env(q2, M.Issued.t(He.issued(t, x)), M.held(m, t, x)), Ho.ports(a, b), Ho.actors(a, b)}, H.Answer.region{M.Issued.r(He.issued(t, x))}},
        expose(q, t, m, Ho.ports(a, b), Ho.actors(a, b), r, bs, h),
        Equal.cong(Hd.Res(), Ho.Res(), z => H.Host.reply(~Rw.Env(), ~I.X, Ho.ports(a, b), Ho.actors(a, b), z), Bi.private(~I.X, Hd.env(q2, t, m), x), H.Response{Hd.env(q2, M.Issued.t(He.issued(t, x)), M.held(m, t, x)), H.Answer.region{M.Issued.r(He.issued(t, x))}}, Ho.private(q2, t, m, x)))

# LEMMA: and without one
def ask.none(f: Ho.Fix, +fate: List<&2, Bool>, +seen: Bytes(), +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +r: H.Range, +bs: T.Bytes(), h: M.Has(C.Table.live(t), m, r, bs)) ->
  {Ho.does(Ho.host(f, Ho.Run{fate, Nil{}, seen}, t, m, a, b), H.Request.ask{r}) == H.Response{Ho.host(f, Ho.Run{fate, Nil{}, Con{bs, seen}}, t, m, a, b), H.Answer.yield{}} : Ho.Res()}:
  match f:
    case Ho.Fix{+roles, +y, +i, +all}: expose(Ho.rest(Ho.Fix{roles, y, i, all}, Ho.Run{fate, Nil{}, seen}), t, m, Ho.ports(a, b), Ho.actors(a, b), r, bs, h)

# The end
# -------

def done(n: Nat, -h: Ho.Host(), -a: H.Answer) -> {looped(n, h, H.Action.done{a}) == H.Response{h, a} : Ho.Res()}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def Rest.seen(q: Hd.Rest) -> Bytes():
  match q:
    case Hd.Rest{_, _, _, seen}: seen

def halted(+q: Hd.Rest, +t: C.Table, +m: M.Mem(), +ps: H.Ports(), +xs: Rw.Actors(), r: H.Range, +bs: T.Bytes(), +n: Nat, h: M.Has(C.Table.live(t), m, r, bs)) ->
  {run(n, H.Host{Hd.env(q, t, m), ps, xs}, H.Action.done{H.Answer.halt{r}}) == Fin{Oc.Outcome.halt{List.reverse(&2, T.Bytes(), Rest.seen(q)), bs}, List.reverse(&2, T.Bytes(), Rest.seen(q))} : Fin}:
  match q r h:
    case Hd.Rest{+p, +net, +rs, +seen} H.Range{+i, +g, +o, +l} Tuple{+a, M.P4{eo, live, by, size}}:
      +e: Rw.Env() = Rw.env(p, net, t, m, rs, seen)
      +out: Oc.Outcome = Oc.Outcome.halt{List.reverse(&2, T.Bytes(), seen), bs}
      %Equal.sym(Ho.Res(), looped(n, H.Host{e, ps, xs}, H.Action.done{H.Answer.halt{H.Range{i, g, o, l}}}), H.Response{H.Host{e, ps, xs}, H.Answer.halt{H.Range{i, g, o, l}}}, done(n, H.Host{e, ps, xs}, H.Answer.halt{H.Range{i, g, o, l}})) : {Fin.of(_) == Fin{out, List.reverse(&2, T.Bytes(), seen)} : Fin}
      %Equal.sym(Nat, o, 0n, eo) : {Fin{Bi.observe.out(ps, H.Range.lookup(H.Range{i, g, _, l}, C.Table.live(t)), seen, owner => b => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, b, n)), List.reverse(&2, T.Bytes(), seen)} == Fin{out, List.reverse(&2, T.Bytes(), seen)} : Fin}
      %Equal.sym(Maybe<&2, H.Backing>, H.Range.lookup(H.Range{i, g, 0n, l}, C.Table.live(t)), Some{H.Backing{None{}, g, a, l}}, Rw.lookup(C.Table.live(t), i, g, a, l, live)) :
        {Fin{Bi.observe.out(ps, _, seen, owner => b => n => H.Host.read(~I.X, xs, I.read, x => size => Bi.local(~I.X, e, x, size), owner, b, n)), List.reverse(&2, T.Bytes(), seen)} == Fin{out, List.reverse(&2, T.Bytes(), seen)} : Fin}
      %size : {Fin{Bi.finish(seen, Bi.local(~I.X, e, a, _)), List.reverse(&2, T.Bytes(), seen)} == Fin{out, List.reverse(&2, T.Bytes(), seen)} : Fin}
      %Equal.sym(Maybe<&2, T.Bytes()>, Bi.local(~I.X, e, a, Ro.size(bs)), Some{bs}, Rw.local(p, net, t, m, rs, seen, a, bs, by)) : {Fin{Bi.finish(seen, _), List.reverse(&2, T.Bytes(), seen)} == Fin{out, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}


# The ordinary program
# --------------------

def old(f: Ho.Fix, seen: Bytes()) -> Oc.Outcome:
  match f:
    case Ho.Fix{_, x, i, all}: I.restore(x, i, all, List.reverse(&2, T.Bytes(), seen))

def top(+l: L.Link, +x: N.Heap<H.Range>) -> To.Top:
  To.Top{To.At.replays{}, l, x}

def rev.rev(+xs: Bytes()) -> {List.reverse(&2, T.Bytes(), List.reverse(&2, T.Bytes(), xs)) == xs : Bytes()}:
  Pa.rev.back(T.Bytes(), xs)

# what the run gives after the answer to the replay
def last(n: Nat, +l: L.Link, +x: N.Heap<H.Range>, +q: Hd.Rest, +ps: H.Ports(), +xs: Rw.Actors(), +t: C.Table, +m: M.Mem(), +all: Bytes(), o: Oc.Outcome, ok: M.Ok(t)) ->
  {Fin.of(H.Response.next(~Ho.Host(), H.Host.reply(~Rw.Env(), ~I.X, ps, xs, Bi.restored(~I.X, Hd.env(q, t, m), all, o)), g => b => looped(n, g, To.Top.next(top(l, x), b)))) == Fin{o, Ex.End.sent(o, List.reverse(&2, T.Bytes(), Rest.seen(q)))} : Fin}:
  match q o:
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.halt{+qs, +bs}:
      +q2: Hd.Rest = Hd.Rest{p, net, List.drop(&2, T.Bytes(), all, List.length(&2, T.Bytes(), qs)), List.reverse(&2, T.Bytes(), qs)}
      +r: H.Range = M.Issued.r(He.issued(t, bs))
      %Equal.sym(Hd.Res(), Bi.private(~I.X, Hd.env(q2, t, m), bs), H.Response{Hd.env(q2, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{r}}, Ho.private(q2, t, m, bs)) :
        {Fin.of(H.Response.next(~Ho.Host(), H.Host.reply(~Rw.Env(), ~I.X, ps, xs, S.terminal.out(~I.X, ~T.Bytes(), _)), g => b => looped(n, g, To.Top.next(top(l, x), b)))) == Fin{Oc.Outcome.halt{qs, bs}, qs} : Fin}
      Equal.trans(Fin, run(n, H.Host{Hd.env(q2, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), ps, xs}, H.Action.done{H.Answer.halt{r}}), Fin{Oc.Outcome.halt{List.reverse(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)), bs}, List.reverse(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs))}, Fin{Oc.Outcome.halt{qs, bs}, qs},
        halted(q2, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs), ps, xs, r, bs, n, M.grown.new(t, m, Ro.size(bs), bs, {==})), Equal.cong(Bytes(), Fin, z => Fin{Oc.Outcome.halt{z, bs}, z}, List.reverse(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)), qs, rev.rev(qs)))
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.yield{+qs}:
      +q2: Hd.Rest = Hd.Rest{p, net, List.drop(&2, T.Bytes(), all, List.length(&2, T.Bytes(), qs)), List.reverse(&2, T.Bytes(), qs)}
      %Equal.sym(Ho.Res(), looped(n, H.Host{Hd.env(q2, t, m), ps, xs}, H.Action.done{H.Answer.yield{}}), H.Response{H.Host{Hd.env(q2, t, m), ps, xs}, H.Answer.yield{}}, done(n, H.Host{Hd.env(q2, t, m), ps, xs}, H.Answer.yield{})) :
        {Fin.of(_) == Fin{Oc.Outcome.yield{qs}, qs} : Fin}
      Equal.cong(Bytes(), Fin, z => Fin{Oc.Outcome.yield{z}, z}, List.reverse(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)), qs, rev.rev(qs))
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.out_of_memory{}:
      +h: Ho.Host() = H.Host{Hd.env(Hd.Rest{p, net, rs, seen}, t, m), ps, xs}
      %Equal.sym(Ho.Res(), looped(n, h, H.Action.done{H.Answer.out_of_memory{}}), H.Response{h, H.Answer.out_of_memory{}}, done(n, h, H.Answer.out_of_memory{})) : {Fin.of(_) == Fin{Oc.Outcome.out_of_memory{}, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.out_of_stack{}:
      +h: Ho.Host() = H.Host{Hd.env(Hd.Rest{p, net, rs, seen}, t, m), ps, xs}
      %Equal.sym(Ho.Res(), looped(n, h, H.Action.done{H.Answer.out_of_stack{}}), H.Response{h, H.Answer.out_of_stack{}}, done(n, h, H.Answer.out_of_stack{})) : {Fin.of(_) == Fin{Oc.Outcome.out_of_stack{}, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.refused{}:
      +h: Ho.Host() = H.Host{Hd.env(Hd.Rest{p, net, rs, seen}, t, m), ps, xs}
      %Equal.sym(Ho.Res(), looped(n, h, H.Action.done{H.Answer.refused{}}), H.Response{h, H.Answer.refused{}}, done(n, h, H.Answer.refused{})) : {Fin.of(_) == Fin{Oc.Outcome.refused{}, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.no_result{}:
      +h: Ho.Host() = H.Host{Hd.env(Hd.Rest{p, net, rs, seen}, t, m), ps, xs}
      %Equal.sym(Ho.Res(), looped(n, h, H.Action.done{H.Answer.no_result{}}), H.Response{h, H.Answer.no_result{}}, done(n, h, H.Answer.no_result{})) : {Fin.of(_) == Fin{Oc.Outcome.no_result{}, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}
    case Hd.Rest{+p, +net, +rs, +seen} Oc.Outcome.trap{}:
      +h: Ho.Host() = H.Host{Hd.env(Hd.Rest{p, net, rs, seen}, t, m), ps, xs}
      %Equal.sym(Ho.Res(), looped(n, h, H.Action.done{H.Answer.trap{}}), H.Response{h, H.Answer.trap{}}, done(n, h, H.Answer.trap{})) : {Fin.of(_) == Fin{Oc.Outcome.trap{}, List.reverse(&2, T.Bytes(), seen)} : Fin}
      {==}
    case Hd.Rest{_, _, _, _} Oc.Outcome.unsupported{}: {==}
    case Hd.Rest{_, _, _, _} Oc.Outcome.not_done{}: {==}

# the ordinary program after the same requests, and what it asked by its end
def Old(f: Ho.Fix, +r: Ho.Run) -> Fin:
  +o: Oc.Outcome = old(f, Run.seen(r))
  Fin{o, Ex.End.sent(o, reqs(r))}

# LEMMA: the replay
def replay(+k: Nat, f: Ho.Fix, r: Ho.Run, +l: L.Link, +x: N.Heap<H.Range>, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, ok: M.Ok(t)) ->
  {run(1n+k, Ho.host(f, r, t, m, a, b), H.Action.send{top(l, x), H.Request.restore{0n}}) == Old(f, r) : Fin}:
  match f r:
    case Ho.Fix{+roles, +y, +i, +all} Ho.Run{+fate, +rs, +seen}:
      last(k, l, x, Ho.rest(Ho.Fix{roles, y, i, all}, Ho.Run{fate, rs, seen}), Ho.ports(a, b), Ho.actors(a, b), t, m, all, I.restore(y, i, all, List.reverse(&2, T.Bytes(), seen)), ok)
