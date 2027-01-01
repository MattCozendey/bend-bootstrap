# The requests of the coordinator, one by one
# ===========================================
#
# The host has two slots. Each lemma: what one request does to it, and its answer.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../control.bend as C
import ../storage.bend as S
import ../instances.bend as I
import ../packet.bend as Q
import ../link.bend as L
import ../role.bend as Ro
import ../top.bend as To
import ./drops.bend as D
import ./low_core.bend as Co
import ./low_step.bend as Ls
import ./own_links.bend as Re
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_row.bend as Rw
import ./top_packet.bend as Pa
import ./top_heard.bend as Hd

def Pulse() -> Data:
  H.Pulse<I.X>

type Act is Data:
  Act.idle{x: I.X}
  Act.runs{x: I.X, p: Pulse()}
  Act.ended{x: I.X}
  Act.gone{}

def Act.port(a: Act) -> H.Port:
  match a:
    case Act.idle{_}: H.Port.idle{0n}
    case Act.runs{_, _}: H.Port.running{Nil{}}
    case Act.ended{_}: H.Port.idle{0n}
    case Act.gone{}: H.Port.idle{0n}

def Act.actor(a: Act) -> Maybe<&2, H.Actor<I.X>>:
  match a:
    case Act.idle{x}: Some{H.Actor{x, None{}}}
    case Act.runs{x, p}: Some{H.Actor{x, Some{p}}}
    case Act.ended{x}: Some{H.Actor.ended{x}}
    case Act.gone{}: None{}

def two(-A: Data, a: Maybe<&2, A>, b: Maybe<&2, A>) -> Tr.Tree<Maybe<&2, A>>:
  Tr.Tree.node{a, Tr.Tree.node{b, Tr.Tree.none{}, Tr.Tree.none{}}, Tr.Tree.none{}}

def ports(a: Act, b: Act) -> H.Ports():
  two(H.Port, Some{Act.port(a)}, Some{Act.port(b)})

def actors(a: Act, b: Act) -> Rw.Actors():
  two(H.Actor<I.X>, Act.actor(a), Act.actor(b))

def Host() -> Data:
  H.Host<Rw.Env(), I.X>

def Res() -> Data:
  H.Response<Host()>

# what a session never changes
type Fix is Data:
  Fix{roles: Tr.Tree<Maybe<&2, I.X>>, x: I.X, i: T.Bytes(), all: List<&2, T.Bytes()>}

# fate: the decisions of the machines to come. rs: the responses that are left. seen: the requests so far, the last one first
type Run is Data:
  Run{fate: List<&2, Bool>, rs: List<&2, T.Bytes()>, seen: List<&2, T.Bytes()>}

def rest(f: Fix, r: Run) -> Hd.Rest:
  match f r:
    case Fix{roles, x, i, all} Run{fate, rs, seen}: Hd.Rest{S.Plan{roles, C.Routes.of(Re.links(), Tr.Tree.none{}), x, i, all}, C.Net{Re.links(), fate}, rs, seen}

def env(f: Fix, r: Run, t: C.Table, m: M.Mem()) -> Rw.Env():
  Hd.env(rest(f, r), t, m)

def host(f: Fix, r: Run, t: C.Table, m: M.Mem(), +a: Act, +b: Act) -> Host():
  H.Host{env(f, r, t, m), ports(a, b), actors(a, b)}

def does(h: Host(), q: H.Request) -> Res():
  Co.Perform(~I.X, ~I.read, ~I.step, ~I.restore, h, q)

def copies(f: Fix, r: Run, w: L.Who) -> Hd.Copies(rest(f, r), To.Who.slot(w)):
  match f r w:
    case Fix{_, _, _, _} Run{_, _, _} L.Who.one{}: {==}
    case Fix{_, _, _, _} Run{_, _, _} L.Who.two{}: {==}
    case Fix{_, _, _, _} Run{_, _, _} L.Who.out{}: {==}

# Nothing is protected
# --------------------

def port.safe(a: Act, -k: Nat, -s: Nat, -e: Nat) -> {H.Port.safe(Some{Act.port(a)}, k, s, e) == True{} : Bool}:
  match a:
    case Act.idle{_}: {==}
    case Act.runs{_, _}: {==}
    case Act.ended{_}: {==}
    case Act.gone{}: {==}

def ports.safe(+a: Act, +b: Act, +k: Nat, +s: Nat, +e: Nat) -> {H.Ports.safe(ports(a, b), k, s, e) == True{} : Bool}:
  %Equal.sym(Bool, H.Port.safe(Some{Act.port(a)}, k, s, e), True{}, port.safe(a, k, s, e)) : {(_ && (H.Port.safe(Some{Act.port(b)}, k, s, e) && True{} && True{}) && True{}) == True{} : Bool}
  %Equal.sym(Bool, H.Port.safe(Some{Act.port(b)}, k, s, e), True{}, port.safe(b, k, s, e)) : {(True{} && (_ && True{} && True{}) && True{}) == True{} : Bool}
  {==}

def live.safe(+live: H.Regions(), +a: Act, +b: Act, +k: Nat, h: Ta.All(H.Backing, live, Co.Free), +s: Nat, +n: Nat) -> {H.Live.safe(H.Live{k, live, ports(a, b)}, s, n) == True{} : Bool}:
  %Equal.sym(Bool, H.Regions.safe(live, k, s, Nat.add(s, n)) && H.Ports.safe(ports(a, b), k, s, Nat.add(s, n)), True{},
    K.and.i(H.Regions.safe(live, k, s, Nat.add(s, n)), H.Ports.safe(ports(a, b), k, s, Nat.add(s, n)), Ls.regions.safe(live, j => j, k, s, Nat.add(s, n), h), ports.safe(a, b, k, s, Nat.add(s, n)))) :
    {(Nat.is_eq(n, 0n) || _) == True{} : Bool}
  K.or.t(Nat.is_eq(n, 0n))

# the step of a machine, whatever the host protects
def free(+live: H.Regions(), +a: Act, +b: Act, +w: L.Who, +x: I.X, +bs: T.Bytes(), +h: Ta.All(H.Backing, live, Co.Free)) ->
  {I.step(H.Live{To.Who.slot(w), live, ports(a, b)}, False{}, x, bs) == I.step(Fa.live(w), False{}, x, bs) : Maybe<&2, Pulse()>}:
  Re.step.same(x, To.Who.slot(w), live, ports(a, b), bs, +s => +n => live.safe(live, a, b, To.Who.slot(w), h, s, n))

# A step
# ------

def world(f: Fix, r: Run, t: C.Table, m: M.Mem(), +a: Act, +b: Act, w: L.Who) -> Rw.World:
  match f r:
    case Fix{roles, x, i, all} Run{fate, rs, seen}: Rw.World{S.Plan{roles, C.Routes.of(Re.links(), Tr.Tree.none{}), x, i, all}, C.Net{Re.links(), fate}, t, m, rs, seen, actors(a, b), To.Who.slot(w), ports(a, b)}

def ok(f: Fix, r: Run, t: C.Table, m: M.Mem(), +a: Act, +b: Act) -> Res():
  H.Response{host(f, r, t, m, a, b), H.Answer.ok{}}

def none() -> H.Change:
  H.Change{Nil{}, Nil{}}

def MI() -> Data:
  Maybe<&2, H.InputImage>

def step.one(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +x: I.X, +b: Act, +i: H.Input, +bs: T.Bytes(), +p: Pulse(), fine: M.Ok(t), h: Rw.Gives(world(f, r, t, m, Act.idle{x}, b, L.Who.one{}), i, bs), run: {I.step(Fa.live(L.Who.one{}), False{}, x, bs) == Some{p} : Maybe<&2, Pulse()>}) ->
  {does(host(f, r, t, m, Act.idle{x}, b), H.Request.step{0n, none(), i}) == ok(f, r, t, m, Act.runs{x, p}, b) : Res()}:
  match f r:
    case Fix{+roles, +y, +inp, +all} Run{+fate, +rs, +seen}:
      +g: Rw.Env() = env(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m)
      +a: Act = Act.idle{x}
      %Equal.sym(MI(), Rw.image(g, actors(a, b), i, 0n, ports(a, b), C.Table.live(t)), Some{H.InputImage{False{}, bs, ports(a, b), Nil{}}}, h) :
        {H.Host.record(~Rw.Env(), ~I.X, H.Host{g, ports(a, b), actors(a, b)}, actors(a, b), 0n, x, H.Port.launch(~I.X, 0n, Some{H.Port.idle{0n}}, _, mapped => ds => I.step(H.Live{0n, C.Table.live(t), ports(a, b)}, mapped, x, ds)), Some{g}) == ok(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m, Act.runs{x, p}, b) : Res()}
      %Equal.sym(Maybe<&2, Pulse()>, I.step(H.Live{0n, C.Table.live(t), ports(a, b)}, False{}, x, bs), Some{p}, Equal.trans(Maybe<&2, Pulse()>, I.step(H.Live{0n, C.Table.live(t), ports(a, b)}, False{}, x, bs), I.step(Fa.live(L.Who.one{}), False{}, x, bs), Some{p}, free(C.Table.live(t), a, b, L.Who.one{}, x, bs, M.ok.free(t, fine)), run)) :
        {H.Host.record(~Rw.Env(), ~I.X, H.Host{g, ports(a, b), actors(a, b)}, actors(a, b), 0n, x, Maybe.map(&2, Pulse(), H.Launch<I.X>, r => H.Launch{Tn.Tree.nat.add(~H.Port, ports(a, b), 0n, H.Port.running{Nil{}}), r}, _), Some{g}) == ok(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m, Act.runs{x, p}, b) : Res()}
      {==}

def step.two(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, +i: H.Input, +bs: T.Bytes(), +p: Pulse(), fine: M.Ok(t), h: Rw.Gives(world(f, r, t, m, a, Act.idle{x}, L.Who.two{}), i, bs), run: {I.step(Fa.live(L.Who.two{}), False{}, x, bs) == Some{p} : Maybe<&2, Pulse()>}) ->
  {does(host(f, r, t, m, a, Act.idle{x}), H.Request.step{1n, none(), i}) == ok(f, r, t, m, a, Act.runs{x, p}) : Res()}:
  match f r:
    case Fix{+roles, +y, +inp, +all} Run{+fate, +rs, +seen}:
      +g: Rw.Env() = env(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m)
      +b: Act = Act.idle{x}
      %Equal.sym(MI(), Rw.image(g, actors(a, b), i, 1n, ports(a, b), C.Table.live(t)), Some{H.InputImage{False{}, bs, ports(a, b), Nil{}}}, h) :
        {H.Host.record(~Rw.Env(), ~I.X, H.Host{g, ports(a, b), actors(a, b)}, actors(a, b), 1n, x, H.Port.launch(~I.X, 1n, Some{H.Port.idle{0n}}, _, mapped => ds => I.step(H.Live{1n, C.Table.live(t), ports(a, b)}, mapped, x, ds)), Some{g}) == ok(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m, a, Act.runs{x, p}) : Res()}
      %Equal.sym(Maybe<&2, Pulse()>, I.step(H.Live{1n, C.Table.live(t), ports(a, b)}, False{}, x, bs), Some{p}, Equal.trans(Maybe<&2, Pulse()>, I.step(H.Live{1n, C.Table.live(t), ports(a, b)}, False{}, x, bs), I.step(Fa.live(L.Who.two{}), False{}, x, bs), Some{p}, free(C.Table.live(t), a, b, L.Who.two{}, x, bs, M.ok.free(t, fine)), run)) :
        {H.Host.record(~Rw.Env(), ~I.X, H.Host{g, ports(a, b), actors(a, b)}, actors(a, b), 1n, x, Maybe.map(&2, Pulse(), H.Launch<I.X>, r => H.Launch{Tn.Tree.nat.add(~H.Port, ports(a, b), 1n, H.Port.running{Nil{}}), r}, _), Some{g}) == ok(Fix{roles, y, inp, all}, Run{fate, rs, seen}, t, m, a, Act.runs{x, p}) : Res()}
      {==}

# A decision
# ----------

# what the machines decide next, and what they decide then
def Run.yes(r: Run) -> Bool:
  match r:
    case Run{Nil{}, _, _}: False{}
    case Run{Con{yes, _}, _, _}: yes

def Run.next(r: Run) -> Run:
  match r:
    case Run{Nil{}, rs, seen}: Run{Nil{}, rs, seen}
    case Run{Con{_, fate}, rs, seen}: Run{fate, rs, seen}

def decision(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +b: Act, d: H.Decision) -> {does(host(f, r, t, m, a, b), H.Request.decision{0n, d}) == H.Response{host(f, Run.next(r), t, m, a, b), H.Answer.bit{Run.yes(r)}} : Res()}:
  match f r:
    case Fix{_, _, _, _} Run{Nil{}, _, _}: {==}
    case Fix{_, _, _, _} Run{Con{_, _}, _, _}: {==}

# A change
# --------

def change.none(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +b: Act) -> {does(host(f, r, t, m, a, b), H.Request.change{none()}) == ok(f, r, t, m, a, b) : Res()}:
  match f r:
    case Fix{_, _, _, _} Run{_, _, _}: {==}

def change(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +b: Act, +rs: List<&2, H.Range>, e: {C.Table.change(t, H.Change{Nil{}, rs}) == Some{C.Changed{M.dropped(t, rs), M.addrs(rs, C.Table.live(t), Nil{})}} : M.Mc()}) ->
  {does(host(f, r, t, m, a, b), H.Request.change{H.Change{Nil{}, rs}}) == ok(f, r, M.dropped(t, rs), M.freed(rs, t, m), a, b) : Res()}:
  match f r:
    case Fix{+roles, +y, +inp, +all} Run{+fate, +qs, +seen}:
      +g: Rw.Env() = env(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m)
      %Equal.sym(M.Mc(), C.Table.change(t, H.Change{Nil{}, rs}), Some{C.Changed{M.dropped(t, rs), M.addrs(rs, C.Table.live(t), Nil{})}}, e) :
        {Maybe.default(&2, Res(), Maybe.map(&2, Rw.Env(), Res(), z => H.Response{H.Host{z, ports(a, b), actors(a, b)}, H.Answer.ok{}}, Maybe.map(&2, C.Changed, Rw.Env(), x => S.changed(~I.X, ~T.Bytes(), g, x), _)), H.Host.bad(~Rw.Env(), ~I.X, H.Host{g, ports(a, b), actors(a, b)})) == ok(Fix{roles, y, inp, all}, Run{fate, qs, seen}, M.dropped(t, rs), M.freed(rs, t, m), a, b) : Res()}
      {==}

# A stop
# ------

# the machine does not run
def Act.still(a: Act) -> Data:
  match a:
    case Act.runs{_, _}: Empty
    case _: Unit

def port.has(a: Act, -k: Nat) -> {H.Port.has(Some{Act.port(a)}, k) == False{} : Bool}:
  match a:
    case Act.idle{_}: {==}
    case Act.runs{_, _}: {==}
    case Act.ended{_}: {==}
    case Act.gone{}: {==}

def ports.has(+a: Act, +b: Act, +k: Nat) -> {H.Ports.has(ports(a, b), k) == False{} : Bool}:
  %Equal.sym(Bool, H.Port.has(Some{Act.port(a)}, k), False{}, port.has(a, k)) : {(_ || (H.Port.has(Some{Act.port(b)}, k) || False{} || False{}) || False{}) == False{} : Bool}
  %Equal.sym(Bool, H.Port.has(Some{Act.port(b)}, k), False{}, port.has(b, k)) : {(False{} || (_ || False{} || False{}) || False{}) == False{} : Bool}
  {==}

def still.port(a: Act, h: Act.still(a)) -> {Act.port(a) == H.Port.idle{0n} : H.Port}:
  match a:
    case Act.idle{_}: {==}
    case Act.runs{+x, +p}: Empty.absurd({Act.port(Act.runs{x, p}) == H.Port.idle{0n} : H.Port}, h)
    case Act.ended{_}: {==}
    case Act.gone{}: {==}

def stop.two(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +b: Act, h: Act.still(b)) -> {does(host(f, r, t, m, a, b), H.Request.stop{1n}) == ok(f, r, t, m, a, Act.gone{}) : Res()}:
  match f r:
    case Fix{+roles, +y, +inp, +all} Run{+fate, +qs, +seen}:
      +g: Rw.Env() = env(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m)
      %Equal.sym(H.Port, Act.port(b), H.Port.idle{0n}, still.port(b, h)) :
        {H.Host.stop(~Rw.Env(), ~I.X, H.Host{g, two(H.Port, Some{Act.port(a)}, Some{_}), actors(a, b)}, two(H.Port, Some{Act.port(a)}, Some{_}), actors(a, b), 1n, Some{_}, g) == ok(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m, a, Act.gone{}) : Res()}
      %Equal.sym(Bool, H.Ports.has(ports(a, Act.gone{}), 1n), False{}, ports.has(a, Act.gone{}, 1n)) :
        {Bool.pick(Res(), _, H.Host.bad(~Rw.Env(), ~I.X, H.Host{g, ports(a, Act.gone{}), actors(a, b)}), H.Response{H.Host{g, ports(a, Act.gone{}), actors(a, Act.gone{})}, H.Answer.ok{}}) == ok(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m, a, Act.gone{}) : Res()}
      {==}

def stop.one(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +b: Act, h: Act.still(a)) -> {does(host(f, r, t, m, a, b), H.Request.stop{0n}) == ok(f, r, t, m, Act.gone{}, b) : Res()}:
  match f r:
    case Fix{+roles, +y, +inp, +all} Run{+fate, +qs, +seen}:
      +g: Rw.Env() = env(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m)
      %Equal.sym(H.Port, Act.port(a), H.Port.idle{0n}, still.port(a, h)) :
        {H.Host.stop(~Rw.Env(), ~I.X, H.Host{g, two(H.Port, Some{_}, Some{Act.port(b)}), actors(a, b)}, two(H.Port, Some{_}, Some{Act.port(b)}), actors(a, b), 0n, Some{_}, g) == ok(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m, Act.gone{}, b) : Res()}
      %Equal.sym(Bool, H.Ports.has(ports(Act.gone{}, b), 0n), False{}, ports.has(Act.gone{}, b, 0n)) :
        {Bool.pick(Res(), _, H.Host.bad(~Rw.Env(), ~I.X, H.Host{g, ports(Act.gone{}, b), actors(a, b)}), H.Response{H.Host{g, ports(Act.gone{}, b), actors(Act.gone{}, b)}, H.Answer.ok{}}) == ok(Fix{roles, y, inp, all}, Run{fate, qs, seen}, t, m, Act.gone{}, b) : Res()}
      {==}

# A collect
# ---------

def published(+r: Hd.Rest, +t: C.Table, +m: M.Mem(), +y: I.X, +w: Ro.Tell, +k: Nat, +ps: H.Ports(), -out: Hd.Res(), idle: {Tn.Tree.nat.get(~H.Port, ps, k) == Some{H.Port.idle{0n}} : Maybe<&2, H.Port>}, h: {Hd.pub(Pa.body(w), y, Hd.env(r, t, m), k, Pa.head(w), Nil{}) == out : Hd.Res()}) ->
  {Bi.published(~I.X, ~I.read, Hd.env(r, t, m), k, ps, H.Pulse.reply{y, Ro.Tell.bytes(w)}) == out : Hd.Res()}:
  %Equal.sym(Maybe<&2, Q.Packet>, Q.Packet.read(Ro.Tell.bytes(w)), Some{Q.Packet{Pa.head(w), Pa.body(w)}}, Pa.read(w)) :
    {Maybe.default(&2, Hd.Res(), Maybe.map(&2, Q.Packet, Hd.Res(), packet => Bi.publish.packet(~I.X, ~I.read, y, Hd.env(r, t, m), k, packet, Tn.Tree.nat.get(~H.Port, ps, k)), _), H.Response{Hd.env(r, t, m), H.Answer.unsupported{}}) == out : Hd.Res()}
  %Equal.sym(Maybe<&2, H.Port>, Tn.Tree.nat.get(~H.Port, ps, k), Some{H.Port.idle{0n}}, idle) : {Bi.publish.packet(~I.X, ~I.read, y, Hd.env(r, t, m), k, Q.Packet{Pa.head(w), Pa.body(w)}, _) == out : Hd.Res()}
  h


# the storage and the answer after the end of a role: a result is a range more
def Ended.t(t: C.Table, o: Oc.Outcome) -> C.Table:
  match o:
    case Oc.Outcome.halt{_, bs}: M.Issued.t(M.grown(t, List.length(&2, Word(8n), bs)))
    case _: t

def Ended.m(t: C.Table, m: M.Mem(), o: Oc.Outcome) -> M.Mem():
  match o:
    case Oc.Outcome.halt{_, +bs}: M.held(m, t, bs)
    case _: m

def Ended.a(t: C.Table, o: Oc.Outcome) -> H.Answer:
  match o:
    case Oc.Outcome.halt{_, bs}: H.Answer.halt{M.Issued.r(M.grown(t, List.length(&2, Word(8n), bs)))}
    case Oc.Outcome.out_of_memory{}: H.Answer.out_of_memory{}
    case Oc.Outcome.out_of_stack{}: H.Answer.out_of_stack{}
    case Oc.Outcome.refused{}: H.Answer.refused{}
    case Oc.Outcome.trap{}: H.Answer.trap{}
    case Oc.Outcome.not_done{}: H.Answer.not_done{}
    case Oc.Outcome.no_result{}: H.Answer.no_result{}
    case _: H.Answer.unsupported{}

def private(+q: Hd.Rest, +t: C.Table, +m: M.Mem(), +bs: T.Bytes()) -> {Bi.private(~I.X, Hd.env(q, t, m), bs) == H.Response{Hd.env(q, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(He.issued(t, bs))}} : Hd.Res()}:
  match q:
    case Hd.Rest{+p, +net, +rs, +seen}: Hd.stored(Hd.Rest{p, net, rs, seen}, t, m, Ro.size(bs), bs)

def terminal(+q: Hd.Rest, +t: C.Table, +m: M.Mem(), o: Oc.Outcome) -> {Bi.terminal(~I.X, Hd.env(q, t, m), o) == H.Response{Hd.env(q, Ended.t(t, o), Ended.m(t, m, o)), Ended.a(t, o)} : Hd.Res()}:
  match o:
    case Oc.Outcome.halt{_, +bs}:
      %Equal.sym(Hd.Res(), Bi.private(~I.X, Hd.env(q, t, m), bs), H.Response{Hd.env(q, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(He.issued(t, bs))}}, private(q, t, m, bs)) :
        {S.terminal.out(~I.X, ~T.Bytes(), _) == H.Response{Hd.env(q, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.halt{M.Issued.r(He.issued(t, bs))}} : Hd.Res()}
      {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: {==}
    case Oc.Outcome.out_of_stack{}: {==}
    case Oc.Outcome.refused{}: {==}
    case Oc.Outcome.trap{}: {==}
    case Oc.Outcome.not_done{}: {==}
    case Oc.Outcome.no_result{}: {==}
    case Oc.Outcome.unsupported{}: {==}

# main: a message, an end, a machine that is lost
def said.one(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, +y: I.X, +w: Ro.Tell, +t2: C.Table, +m2: M.Mem(), +ps: List<&2, H.Part>, no: {Run.yes(r) == False{} : Bool},
  h: {Hd.pub(Pa.body(w), y, env(f, Run.next(r), t, m), 0n, Pa.head(w), Nil{}) == H.Response{env(f, Run.next(r), t2, m2), H.Answer.output{Pa.head(w), ps}} : Hd.Res()}) ->
  {does(host(f, r, t, m, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}, a), H.Request.collect{0n}) == H.Response{host(f, Run.next(r), t2, m2, Act.idle{y}, a), H.Answer.output{Pa.head(w), ps}} : Res()}:
  match f r:
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen}:
      +q: Hd.Rest = rest(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen})
      %Equal.sym(Hd.Res(), Bi.published(~I.X, ~I.read, Hd.env(q, t, m), 0n, ports(Act.idle{y}, a), H.Pulse.reply{y, Ro.Tell.bytes(w)}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}},
          published(q, t, m, y, w, 0n, ports(Act.idle{y}, a), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}}, {==}, h)) :
        {H.Host.landed(~Rw.Env(), ~I.X, ports(Act.idle{y}, a), actors(Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}, a), 0n, x, y, _) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t2, m2, Act.idle{y}, a), H.Answer.output{Pa.head(w), ps}} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen}:
      +q: Hd.Rest = rest(Fix{roles, y0, inp, all}, Run{fate, qs, seen})
      %Equal.sym(Hd.Res(), Bi.published(~I.X, ~I.read, Hd.env(q, t, m), 0n, ports(Act.idle{y}, a), H.Pulse.reply{y, Ro.Tell.bytes(w)}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}},
          published(q, t, m, y, w, 0n, ports(Act.idle{y}, a), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}}, {==}, h)) :
        {H.Host.landed(~Rw.Env(), ~I.X, ports(Act.idle{y}, a), actors(Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}, a), 0n, x, y, _) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t2, m2, Act.idle{y}, a), H.Answer.output{Pa.head(w), ps}} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{True{}, +fate}, +qs, +seen}: K.ft({does(host(Fix{roles, y0, inp, all}, Run{Con{True{}, fate}, qs, seen}, t, m, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}, a), H.Request.collect{0n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t2, m2, Act.idle{y}, a), H.Answer.output{Pa.head(w), ps}} : Res()}, no)

def lost.one(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, p: Pulse(), yes: {Run.yes(r) == True{} : Bool}) ->
  {does(host(f, r, t, m, Act.runs{x, p}, a), H.Request.collect{0n}) == H.Response{host(f, Run.next(r), t, m, Act.ended{x}, a), H.Answer.lost{}} : Res()}:
  match f r p:
    case Fix{_, _, _, _} Run{Con{True{}, _}, _, _} H.Pulse.reply{_, _}: {==}
    case Fix{_, _, _, _} Run{Con{True{}, _}, _, _} H.Pulse.end{_, _}: {==}
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen} +p: K.ff({does(host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m, Act.runs{x, p}, a), H.Request.collect{0n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m, Act.ended{x}, a), H.Answer.lost{}} : Res()}, yes)
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen} +p: K.ff({does(host(Fix{roles, y0, inp, all}, Run{Con{False{}, fate}, qs, seen}, t, m, Act.runs{x, p}, a), H.Request.collect{0n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t, m, Act.ended{x}, a), H.Answer.lost{}} : Res()}, yes)

def ended.one(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, +y: I.X, o: Oc.Outcome, no: {Run.yes(r) == False{} : Bool}) ->
  {does(host(f, r, t, m, Act.runs{x, H.Pulse.end{y, o}}, a), H.Request.collect{0n}) == H.Response{host(f, Run.next(r), Ended.t(t, o), Ended.m(t, m, o), Act.ended{x}, a), Ended.a(t, o)} : Res()}:
  match f r:
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen}:
      %Equal.sym(Hd.Res(), Bi.terminal(~I.X, env(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m), o), H.Response{env(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, Ended.t(t, o), Ended.m(t, m, o)), Ended.a(t, o)}, terminal(rest(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}), t, m, o)) :
        {H.Host.reply(~Rw.Env(), ~I.X, ports(Act.ended{x}, a), actors(Act.ended{x}, a), _) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), Act.ended{x}, a), Ended.a(t, o)} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen}:
      %Equal.sym(Hd.Res(), Bi.terminal(~I.X, env(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t, m), o), H.Response{env(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o)), Ended.a(t, o)}, terminal(rest(Fix{roles, y0, inp, all}, Run{fate, qs, seen}), t, m, o)) :
        {H.Host.reply(~Rw.Env(), ~I.X, ports(Act.ended{x}, a), actors(Act.ended{x}, a), _) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), Act.ended{x}, a), Ended.a(t, o)} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{True{}, +fate}, +qs, +seen}: K.ft({does(host(Fix{roles, y0, inp, all}, Run{Con{True{}, fate}, qs, seen}, t, m, Act.runs{x, H.Pulse.end{y, o}}, a), H.Request.collect{0n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), Act.ended{x}, a), Ended.a(t, o)} : Res()}, no)

# the helper: a message, an end, a machine that is lost
def said.two(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, +y: I.X, +w: Ro.Tell, +t2: C.Table, +m2: M.Mem(), +ps: List<&2, H.Part>, no: {Run.yes(r) == False{} : Bool},
  h: {Hd.pub(Pa.body(w), y, env(f, Run.next(r), t, m), 1n, Pa.head(w), Nil{}) == H.Response{env(f, Run.next(r), t2, m2), H.Answer.output{Pa.head(w), ps}} : Hd.Res()}) ->
  {does(host(f, r, t, m, a, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}), H.Request.collect{1n}) == H.Response{host(f, Run.next(r), t2, m2, a, Act.idle{y}), H.Answer.output{Pa.head(w), ps}} : Res()}:
  match f r:
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen}:
      +q: Hd.Rest = rest(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen})
      %Equal.sym(Hd.Res(), Bi.published(~I.X, ~I.read, Hd.env(q, t, m), 1n, ports(a, Act.idle{y}), H.Pulse.reply{y, Ro.Tell.bytes(w)}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}},
          published(q, t, m, y, w, 1n, ports(a, Act.idle{y}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}}, {==}, h)) :
        {H.Host.landed(~Rw.Env(), ~I.X, ports(a, Act.idle{y}), actors(a, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}), 1n, x, y, _) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t2, m2, a, Act.idle{y}), H.Answer.output{Pa.head(w), ps}} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen}:
      +q: Hd.Rest = rest(Fix{roles, y0, inp, all}, Run{fate, qs, seen})
      %Equal.sym(Hd.Res(), Bi.published(~I.X, ~I.read, Hd.env(q, t, m), 1n, ports(a, Act.idle{y}), H.Pulse.reply{y, Ro.Tell.bytes(w)}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}},
          published(q, t, m, y, w, 1n, ports(a, Act.idle{y}), H.Response{Hd.env(q, t2, m2), H.Answer.output{Pa.head(w), ps}}, {==}, h)) :
        {H.Host.landed(~Rw.Env(), ~I.X, ports(a, Act.idle{y}), actors(a, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}), 1n, x, y, _) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t2, m2, a, Act.idle{y}), H.Answer.output{Pa.head(w), ps}} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{True{}, +fate}, +qs, +seen}: K.ft({does(host(Fix{roles, y0, inp, all}, Run{Con{True{}, fate}, qs, seen}, t, m, a, Act.runs{x, H.Pulse.reply{y, Ro.Tell.bytes(w)}}), H.Request.collect{1n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t2, m2, a, Act.idle{y}), H.Answer.output{Pa.head(w), ps}} : Res()}, no)

def lost.two(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, p: Pulse(), yes: {Run.yes(r) == True{} : Bool}) ->
  {does(host(f, r, t, m, a, Act.runs{x, p}), H.Request.collect{1n}) == H.Response{host(f, Run.next(r), t, m, a, Act.ended{x}), H.Answer.lost{}} : Res()}:
  match f r p:
    case Fix{_, _, _, _} Run{Con{True{}, _}, _, _} H.Pulse.reply{_, _}: {==}
    case Fix{_, _, _, _} Run{Con{True{}, _}, _, _} H.Pulse.end{_, _}: {==}
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen} +p: K.ff({does(host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m, a, Act.runs{x, p}), H.Request.collect{1n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m, a, Act.ended{x}), H.Answer.lost{}} : Res()}, yes)
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen} +p: K.ff({does(host(Fix{roles, y0, inp, all}, Run{Con{False{}, fate}, qs, seen}, t, m, a, Act.runs{x, p}), H.Request.collect{1n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t, m, a, Act.ended{x}), H.Answer.lost{}} : Res()}, yes)

def ended.two(f: Fix, r: Run, +t: C.Table, +m: M.Mem(), +a: Act, +x: I.X, +y: I.X, o: Oc.Outcome, no: {Run.yes(r) == False{} : Bool}) ->
  {does(host(f, r, t, m, a, Act.runs{x, H.Pulse.end{y, o}}), H.Request.collect{1n}) == H.Response{host(f, Run.next(r), Ended.t(t, o), Ended.m(t, m, o), a, Act.ended{x}), Ended.a(t, o)} : Res()}:
  match f r:
    case Fix{+roles, +y0, +inp, +all} Run{Nil{}, +qs, +seen}:
      %Equal.sym(Hd.Res(), Bi.terminal(~I.X, env(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, t, m), o), H.Response{env(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, Ended.t(t, o), Ended.m(t, m, o)), Ended.a(t, o)}, terminal(rest(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}), t, m, o)) :
        {H.Host.reply(~Rw.Env(), ~I.X, ports(a, Act.ended{x}), actors(a, Act.ended{x}), _) == H.Response{host(Fix{roles, y0, inp, all}, Run{Nil{}, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), a, Act.ended{x}), Ended.a(t, o)} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{False{}, +fate}, +qs, +seen}:
      %Equal.sym(Hd.Res(), Bi.terminal(~I.X, env(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, t, m), o), H.Response{env(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o)), Ended.a(t, o)}, terminal(rest(Fix{roles, y0, inp, all}, Run{fate, qs, seen}), t, m, o)) :
        {H.Host.reply(~Rw.Env(), ~I.X, ports(a, Act.ended{x}), actors(a, Act.ended{x}), _) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), a, Act.ended{x}), Ended.a(t, o)} : Res()}
      {==}
    case Fix{+roles, +y0, +inp, +all} Run{Con{True{}, +fate}, +qs, +seen}: K.ft({does(host(Fix{roles, y0, inp, all}, Run{Con{True{}, fate}, qs, seen}, t, m, a, Act.runs{x, H.Pulse.end{y, o}}), H.Request.collect{1n}) == H.Response{host(Fix{roles, y0, inp, all}, Run{fate, qs, seen}, Ended.t(t, o), Ended.m(t, m, o), a, Act.ended{x}), Ended.a(t, o)} : Res()}, no)
