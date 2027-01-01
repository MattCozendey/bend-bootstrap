# What the coordinator knows after a message, and what nest.bend knows
# ====================================================================
#
# The host makes a range of each block and of a request. The coordinator gives them numbers in the order of nest.bend.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../control.bend as C
import ../storage.bend as S
import ../instances.bend as I
import ../packet.bend as Q
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ../top.bend as To
import ./link/fields.bend as Fi
import ./link/message.bend as Me
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_row.bend as Rw
import ./top_packet.bend as Pa

def Res() -> Data:
  H.Response<Rw.Env()>

def Seen() -> Data:
  List<&2, T.Bytes()>

# what the host keeps beside the ranges
type Rest is Data:
  Rest{p: S.Plan<I.X, T.Bytes()>, net: C.Net, rs: Seen(), seen: Seen()}

def env(g: Rest, t: C.Table, m: M.Mem()) -> Rw.Env():
  match g:
    case Rest{p, net, rs, seen}: Rw.env(p, net, t, m, rs, seen)

# the slot k gives copies
def Copies(g: Rest, +k: Nat) -> Data:
  match g:
    case Rest{S.Plan{_, routes, _, _, _}, _, _, _}: {C.Routes.gives(routes, k) == R.Reach.never{} : R.Reach}

def stored(+g: Rest, t: C.Table, +m: M.Mem(), +n: Nat, +bs: T.Bytes()) ->
  {S.stored(~I.X, ~T.Bytes(), env(g, t, m), M.grown(t, n), Some{bs}) == H.Response{env(g, M.Issued.t(M.grown(t, n)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(M.grown(t, n))}} : Res()}:
  match g t:
    case Rest{_, _, _, _} C.Table{_, Nil{}, _, _, _}: {==}
    case Rest{_, _, _, _} C.Table{_, Con{_, _}, _, _, _}: {==}

def pub(qs: List<&2, Q.Entry>, y: I.X, e: Rw.Env(), k: Nat, head: T.Bytes(), rev: List<&2, H.Part>) -> Res():
  Bi.publish.all(~I.X, ~I.read, qs, y, e, k, head, rev)

def one(+g: Rest, +t: C.Table, +m: M.Mem(), +k: Nat, +a: Nat, +bs: T.Bytes(), copies: Copies(g, k)) ->
  {Bi.publish.one(~I.X, env(g, t, m), k, a, Ro.size(bs), S.gives(~I.X, ~T.Bytes(), env(g, t, m), k), Some{bs}) == H.Response{env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(He.issued(t, bs))}} : Res()}:
  match g:
    case Rest{S.Plan{+roles, +routes, +x, +i, +qs}, +net, +rs, +seen}:
      %Equal.sym(R.Reach, C.Routes.gives(routes, k), R.Reach.never{}, copies) :
        {Bi.publish.one(~I.X, env(Rest{S.Plan{roles, routes, x, i, qs}, net, rs, seen}, t, m), k, a, Ro.size(bs), _, Some{bs}) == H.Response{env(Rest{S.Plan{roles, routes, x, i, qs}, net, rs, seen}, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(He.issued(t, bs))}} : Res()}
      stored(Rest{S.Plan{roles, routes, x, i, qs}, net, rs, seen}, t, m, Ro.size(bs), bs)

# an entry with bytes, or without a head
def Full(n: Nat, h: T.Bytes()) -> Data:
  match n h:
    case 1n+_ _: Unit
    case 0n Nil{}: Unit
    case 0n Con{_, _}: Empty

def next(+qs: List<&2, Q.Entry>, +y: I.X, +k: Nat, +head: T.Bytes(), +rev: List<&2, H.Part>, +h: T.Bytes()) -> Rw.Env() -> H.Part -> Res():
  e => part => pub(qs, y, e, k, head, Con{part, rev})

def open(a: Nat, n: Nat, h: T.Bytes(), +qs: List<&2, Q.Entry>, +y: I.X, +e: Rw.Env(), +k: Nat, +head: T.Bytes(), +rev: List<&2, H.Part>, full: Full(n, h)) ->
  {pub(Con{Q.Entry{a, n, h}, qs}, y, e, k, head, rev) == S.publish.next(~I.X, ~T.Bytes(), Bi.publish.one(~I.X, e, k, a, n, S.gives(~I.X, ~T.Bytes(), e, k), I.read(y, a, n)), h, g => part => pub(qs, y, g, k, head, Con{part, rev})) : Res()}:
  match a n h full:
    case 0n 0n Nil{} _: {==}
    case 0n 0n Con{+b, +c} no: Empty.absurd({pub(Con{Q.Entry{0n, 0n, Con{b, c}}, qs}, y, e, k, head, rev) == S.publish.next(~I.X, ~T.Bytes(), Bi.publish.one(~I.X, e, k, 0n, 0n, S.gives(~I.X, ~T.Bytes(), e, k), I.read(y, 0n, 0n)), Con{b, c}, g => part => pub(qs, y, g, k, head, Con{part, rev})) : Res()}, no)
    case 0n 1n+_ _ _: {==}
    case 1n+_ 0n _ _: {==}
    case 1n+_ 1n+_ _ _: {==}

# LEMMA: the host makes a range with these bytes
def step(+g: Rest, +t: C.Table, +m: M.Mem(), +a: Nat, +n: Nat, +h: T.Bytes(), +qs: List<&2, Q.Entry>, +y: I.X, +k: Nat, +head: T.Bytes(), +rev: List<&2, H.Part>, +bs: T.Bytes(), full: Full(n, h), copies: Copies(g, k),
  at: {I.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, size: {Ro.size(bs) == n : Nat}) ->
  {pub(Con{Q.Entry{a, n, h}, qs}, y, env(g, t, m), k, head, rev) == pub(qs, y, env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), k, head, Con{H.Part{M.Issued.r(He.issued(t, bs)), h}, rev}) : Res()}:
  +e: Rw.Env() = env(g, t, m)
  +out: Res() = pub(qs, y, env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), k, head, Con{H.Part{M.Issued.r(He.issued(t, bs)), h}, rev})
  %Equal.sym(Res(), pub(Con{Q.Entry{a, n, h}, qs}, y, e, k, head, rev), S.publish.next(~I.X, ~T.Bytes(), Bi.publish.one(~I.X, e, k, a, n, S.gives(~I.X, ~T.Bytes(), e, k), I.read(y, a, n)), h, g => part => pub(qs, y, g, k, head, Con{part, rev})), open(a, n, h, qs, y, e, k, head, rev, full)) : {_ == out : Res()}
  %Equal.sym(Maybe<&2, T.Bytes()>, I.read(y, a, n), Some{bs}, at) : {S.publish.next(~I.X, ~T.Bytes(), Bi.publish.one(~I.X, e, k, a, n, S.gives(~I.X, ~T.Bytes(), e, k), _), h, g => part => pub(qs, y, g, k, head, Con{part, rev})) == out : Res()}
  %size : {S.publish.next(~I.X, ~T.Bytes(), Bi.publish.one(~I.X, e, k, a, _, S.gives(~I.X, ~T.Bytes(), e, k), Some{bs}), h, g => part => pub(qs, y, g, k, head, Con{part, rev})) == out : Res()}
  %Equal.sym(Res(), Bi.publish.one(~I.X, e, k, a, Ro.size(bs), S.gives(~I.X, ~T.Bytes(), e, k), Some{bs}), H.Response{env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), H.Answer.region{M.Issued.r(He.issued(t, bs))}}, one(g, t, m, k, a, bs, copies)) :
    {S.publish.next(~I.X, ~T.Bytes(), _, h, g => part => pub(qs, y, g, k, head, Con{part, rev})) == out : Res()}
  {==}

def name.open(+bs: T.Bytes(), +qs: List<&2, Q.Entry>, +y: I.X, +e: Rw.Env(), +k: Nat, +head: T.Bytes(), +rev: List<&2, H.Part>, some: Fi.Le(1n, Ro.size(bs))) ->
  {pub(Con{Q.Entry{0n, 0n, bs}, qs}, y, e, k, head, rev) == pub(qs, y, e, k, head, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, bs}, rev}) : Res()}:
  match bs:
    case Con{_, _}: {==}
    case Nil{}: Pa.no.le({pub(Con{Q.Entry{0n, 0n, Nil{}}, qs}, y, e, k, head, rev) == pub(qs, y, e, k, head, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, Nil{}}, rev}) : Res()}, some)

def some.name(+k: U32, +tail: T.Bytes()) -> Fi.Le(1n, Ro.size(Ro.Name.put(k, tail))):
  K.le.trans(1n, 1n+Ro.size(tail), Ro.size(Ro.Name.put(k, tail)), K.le.both(0n, Ro.size(tail), K.le.of_zero(Ro.size(tail))), Fi.field.more(U32.to_nat(k), tail, tail, K.le.refl(Ro.size(tail))))

# The numbers of the bodies
# -------------------------

def MP() -> Data:
  Maybe<&2, To.Parsed>

def Ps() -> Data:
  List<&2, L.Part>

def NP() -> Data:
  N.Parts<T.Bytes()>

def Parts.h(x: NP()) -> N.Heap<T.Bytes()>:
  match x:
    case N.Parts{h, _}: h

def Parts.rev(x: NP()) -> Ps():
  match x:
    case N.Parts{_, rev}: rev

def part(+k: U32, +kids: L.Us(), at: U32, n: Nat) -> L.Part:
  L.Part.block{Ro.Slice{k, kids, L.Body{at, n}}}

def size.of(t: C.Table, -n: Nat) -> {To.Size.of(M.Issued.r(M.grown(t, n))) == n : Nat}:
  match t:
    case C.Table{_, Nil{}, _, _, _}: {==}
    case C.Table{_, Con{_, _}, _, _, _}: {==}

def parsed.add(x: N.Kept<H.Range>, -k: U32, -kids: L.Us(), -n: Nat, -rev: Ps()) -> {To.Parsed.add(x, k, kids, n, rev) == To.Parsed{He.Kept.h(H.Range, x), Con{part(k, kids, He.Kept.n(H.Range, x), n), rev}} : To.Parsed}:
  match x:
    case N.Kept{_, _}: {==}

def parts.block(x: N.Kept<T.Bytes()>, -k: U32, -kids: L.Us(), -n: Nat, -rev: Ps()) -> {N.Parts.block(T.Bytes(), x, k, kids, n, rev) == N.Parts{He.Kept.h(T.Bytes(), x), Con{part(k, kids, He.Kept.n(T.Bytes(), x), n), rev}} : NP()}:
  match x:
    case N.Kept{_, _}: {==}

def names.block(+k: U32, +kids: L.Us()) -> {To.Names.of(Ro.Name.put(k, Ro.Names.list(kids, Nil{}))) == Some{Con{k, Con{U32.from_nat(List.length(&2, U32, kids)), kids}}} : Maybe<&2, L.Us()>}:
  Me.block.names(Ro.size(Ro.Name.put(k, Ro.Names.list(kids, Nil{}))), L.Us(), k, kids, xs => Some{xs}, Some{Con{k, Con{U32.from_nat(List.length(&2, U32, kids)), kids}}}, Me.block.size(k, kids), {==})

def names.retire(+k: U32) -> {To.Names.of(Ro.Name.put(k, Nil{})) == Some{[k]} : Maybe<&2, L.Us()>}:
  Fi.all([k], Ro.size(Ro.Name.put(k, Nil{})), L.Us(), xs => Some{xs}, Some{[k]}, some.name(k, Nil{}), {==})

def parse(ps: List<&2, H.Part>, x: MP()) -> MP():
  To.Parsed.all(ps, x)

# LEMMA: a range of the size n becomes a block with the next number
def parse.block(+k: U32, +kids: L.Us(), +r: H.Range, +n: Nat, +ps: List<&2, H.Part>, +h: N.Heap<H.Range>, +rev: Ps(), size: {To.Size.of(r) == n : Nat}) ->
  {parse(Con{H.Part{r, Ro.Name.put(k, Ro.Names.list(kids, Nil{}))}, ps}, Some{To.Parsed{h, rev}}) == parse(ps, Some{To.Parsed{He.Kept.h(H.Range, N.Heap.add(~H.Range, h, r)), Con{part(k, kids, He.Kept.n(H.Range, N.Heap.add(~H.Range, h, r)), n), rev}}}) : MP()}:
  +x: N.Kept<H.Range> = N.Heap.add(~H.Range, h, r)
  %Equal.sym(Maybe<&2, L.Us()>, To.Names.of(Ro.Name.put(k, Ro.Names.list(kids, Nil{}))), Some{Con{k, Con{U32.from_nat(List.length(&2, U32, kids)), kids}}}, names.block(k, kids)) :
    {parse(ps, To.Parsed.next(_, r, h, rev)) == parse(ps, Some{To.Parsed{He.Kept.h(H.Range, x), Con{part(k, kids, He.Kept.n(H.Range, x), n), rev}}}) : MP()}
  %size : {parse(ps, Some{To.Parsed.add(x, k, kids, To.Size.of(r), rev)}) == parse(ps, Some{To.Parsed{He.Kept.h(H.Range, x), Con{part(k, kids, He.Kept.n(H.Range, x), _), rev}}}) : MP()}
  Equal.cong(To.Parsed, MP(), z => parse(ps, Some{z}), To.Parsed.add(x, k, kids, To.Size.of(r), rev), To.Parsed{He.Kept.h(H.Range, x), Con{part(k, kids, He.Kept.n(H.Range, x), To.Size.of(r)), rev}}, parsed.add(x, k, kids, To.Size.of(r), rev))

def parse.retire(+k: U32, +r: H.Range, +ps: List<&2, H.Part>, +h: N.Heap<H.Range>, +rev: Ps()) ->
  {parse(Con{H.Part{r, Ro.Name.put(k, Nil{})}, ps}, Some{To.Parsed{h, rev}}) == parse(ps, Some{To.Parsed{h, Con{L.Part.retire{k}, rev}}}) : MP()}:
  %Equal.sym(Maybe<&2, L.Us()>, To.Names.of(Ro.Name.put(k, Nil{})), Some{[k]}, names.retire(k)) : {parse(ps, To.Parsed.next(_, r, h, rev)) == parse(ps, Some{To.Parsed{h, Con{L.Part.retire{k}, rev}}}) : MP()}
  {==}

# Both together
# -------------

def names(es: List<&2, Ro.Entry>, y: I.X, x: NP()) -> NP():
  N.Parts.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, es, y, x)

# the entries es of y, from the table t, the memory m, and the heaps x and z
def Cut(+g: Rest, +t: C.Table, +m: M.Mem(), +es: List<&2, Ro.Entry>, +y: I.X, +k: Nat, +head: T.Bytes(), +revp: List<&2, H.Part>, +rev: Ps(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>) -> Data:
  M.Ex(C.Table, t2 => M.Ex(M.Mem(), m2 => M.Ex(List<&2, H.Part>, ps => M.Ex(N.Heap<H.Range>, x2 => M.P3<
    {pub(Pa.entries(es), y, env(g, t, m), k, head, revp) == H.Response{env(g, t2, m2), H.Answer.output{head, List.reverse(&2, H.Part, K.rev(H.Part, ps, revp))}} : Res()},
    {parse(ps, Some{To.Parsed{x, rev}}) == Some{To.Parsed{x2, Parts.rev(names(es, y, N.Parts{z, rev}))}} : MP()},
    He.Same(x2, Parts.h(names(es, y, N.Parts{z, rev})), t2, m2)>))))

def cut.put(+g: Rest, +t: C.Table, +m: M.Mem(), +e: Ro.Entry, +es: List<&2, Ro.Entry>, +y: I.X, +k: Nat, +head: T.Bytes(), +revp: List<&2, H.Part>, +rev: Ps(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>,
  +t1: C.Table, +m1: M.Mem(), +p: H.Part, +rev1: Ps(), +x1: N.Heap<H.Range>, +z1: N.Heap<T.Bytes()>,
  e1: {pub(Con{Pa.entry(e), Pa.entries(es)}, y, env(g, t, m), k, head, revp) == pub(Pa.entries(es), y, env(g, t1, m1), k, head, Con{p, revp}) : Res()},
  e2: @+ps: List<&2, H.Part> -> {parse(Con{p, ps}, Some{To.Parsed{x, rev}}) == parse(ps, Some{To.Parsed{x1, rev1}}) : MP()},
  +e3: {names(Con{e, es}, y, N.Parts{z, rev}) == names(es, y, N.Parts{z1, rev1}) : NP()},
  ih: Cut(g, t1, m1, es, y, k, head, Con{p, revp}, rev1, x1, z1)) -> Cut(g, t, m, Con{e, es}, y, k, head, revp, rev, x, z):
  match ih:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{h1, h2, h3}}}}}:
      Tuple{t2, Tuple{m2, Tuple{Con{p, ps}, Tuple{x2, M.P3{
        Equal.trans(Res(), pub(Con{Pa.entry(e), Pa.entries(es)}, y, env(g, t, m), k, head, revp), pub(Pa.entries(es), y, env(g, t1, m1), k, head, Con{p, revp}), H.Response{env(g, t2, m2), H.Answer.output{head, List.reverse(&2, H.Part, K.rev(H.Part, ps, Con{p, revp}))}}, e1, h1),
        (%Equal.sym(NP(), names(Con{e, es}, y, N.Parts{z, rev}), names(es, y, N.Parts{z1, rev1}), e3) : {parse(Con{p, ps}, Some{To.Parsed{x, rev}}) == Some{To.Parsed{x2, Parts.rev(_)}} : MP()};
          Equal.trans(MP(), parse(Con{p, ps}, Some{To.Parsed{x, rev}}), parse(ps, Some{To.Parsed{x1, rev1}}), Some{To.Parsed{x2, Parts.rev(names(es, y, N.Parts{z1, rev1}))}}, e2(ps), h2)),
        (%Equal.sym(NP(), names(Con{e, es}, y, N.Parts{z, rev}), names(es, y, N.Parts{z1, rev1}), e3) : He.Same(x2, Parts.h(_), t2, m2); h3)}}}}}

def names.one(+a: Nat, +n: Nat, +k: U32, +kids: L.Us(), +es: List<&2, Ro.Entry>, +y: I.X, +z: N.Heap<T.Bytes()>, +rev: Ps(), +bs: T.Bytes(), +c: U32, at: {I.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, ec: {c == He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)) : U32}) ->
  {names(Con{Ro.Entry.block{Ro.Spot{a, n}, k, kids}, es}, y, N.Parts{z, rev}) == names(es, y, N.Parts{He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), Con{part(k, kids, c, n), rev}}) : NP()}:
  %Equal.sym(Maybe<&2, T.Bytes()>, I.read(y, a, n), Some{bs}, at) :
    {names(es, y, N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), z, Maybe.default(&2, T.Bytes(), _, Nil{})), k, kids, n, rev)) == names(es, y, N.Parts{He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), Con{part(k, kids, c, n), rev}}) : NP()}
  %Equal.sym(U32, c, He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), ec) :
    {names(es, y, N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs), k, kids, n, rev)) == names(es, y, N.Parts{He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), Con{part(k, kids, _, n), rev}}) : NP()}
  Equal.cong(NP(), NP(), w => names(es, y, w), N.Parts.block(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs), k, kids, n, rev), N.Parts{He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), Con{part(k, kids, He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)), n), rev}},
    parts.block(N.Heap.add(~T.Bytes(), z, bs), k, kids, n, rev))

def full.some(n: Nat, -h: T.Bytes(), some: {Nat.is_lt(0n, n) == True{} : Bool}) -> Full(n, h):
  match n:
    case 1n+_: Unit{}
    case 0n: K.ff(Full(0n, h), some)

def size.issued(+t: C.Table, +bs: T.Bytes(), +n: Nat, size: {Ro.size(bs) == n : Nat}) -> {To.Size.of(M.Issued.r(He.issued(t, bs))) == n : Nat}:
  Equal.trans(Nat, To.Size.of(M.Issued.r(He.issued(t, bs))), Ro.size(bs), n, size.of(t, Ro.size(bs)), size)

# LEMMA: the entries of a message
def cut(es: List<&2, Ro.Entry>, +g: Rest, +t: C.Table, +m: M.Mem(), +y: I.X, +k: Nat, +head: T.Bytes(), +revp: List<&2, H.Part>, +rev: Ps(), +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +copies: Copies(g, k), there: Fa.Entries.are_there(y, es), h: He.Same(x, z, t, m)) ->
  Cut(g, t, m, es, y, k, head, revp, rev, x, z):
  match es there:
    case Nil{} _: Tuple{t, Tuple{m, Tuple{Nil{}, Tuple{x, M.P3{{==}, {==}, h}}}}}
    case Con{Ro.Entry.retire{+c}, +rest} +more:
      +hd: T.Bytes() = Ro.Name.put(c, Nil{})
      +r: H.Range = H.Range{0n, 0n, 0n, 0n}
      cut.put(g, t, m, Ro.Entry.retire{c}, rest, y, k, head, revp, rev, x, z, t, m, H.Part{r, hd}, Con{L.Part.retire{c}, rev}, x, z, name.open(hd, Pa.entries(rest), y, env(g, t, m), k, head, revp, some.name(c, Nil{})),
        +ps => parse.retire(c, r, ps, x, rev), {==}, cut(rest, g, t, m, y, k, head, Con{H.Part{r, hd}, revp}, Con{L.Part.retire{c}, rev}, x, z, copies, more, h))
    case Con{Ro.Entry.block{Ro.Spot{+a, +n}, +c, +kids}, +rest} Tuple{Tuple{some, Tuple{+bs, Tuple{+at, +size}}}, more}:
      +hd: T.Bytes() = Ro.Name.put(c, Ro.Names.list(kids, Nil{}))
      +r: H.Range = M.Issued.r(He.issued(t, bs))
      +t1: C.Table = M.Issued.t(He.issued(t, bs))
      +m1: M.Mem() = M.held(m, t, bs)
      +xk: N.Kept<H.Range> = N.Heap.add(~H.Range, x, r)
      +zk: N.Kept<T.Bytes()> = N.Heap.add(~T.Bytes(), z, bs)
      +one: K.P2(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}) = He.add(x, z, t, m, bs, h)
      +rev1: Ps() = Con{part(c, kids, He.Kept.n(H.Range, xk), n), rev}
      cut.put(g, t, m, Ro.Entry.block{Ro.Spot{a, n}, c, kids}, rest, y, k, head, revp, rev, x, z, t1, m1, H.Part{r, hd}, rev1, He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk),
        step(g, t, m, a, n, hd, Pa.entries(rest), y, k, head, revp, bs, full.some(n, hd, some), copies, at, size), +ps => parse.block(c, kids, r, n, ps, x, rev, size.issued(t, bs, n, size)),
        names.one(a, n, c, kids, rest, y, z, rev, bs, He.Kept.n(H.Range, xk), at, K.p2.snd(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}, one)),
        cut(rest, g, t1, m1, y, k, head, Con{H.Part{r, hd}, revp}, rev1, He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), copies, more, K.p2.fst(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}, one)))

# The whole message
# -----------------

# the last word as the coordinator has it: the place of a request is gone
def last.of(l: Ro.Last) -> Ro.Last:
  match l:
    case Ro.Last.ask{Ro.Spot{_, n}}: Ro.Last.ask{Ro.Spot{0n, n}}
    case Ro.Last.go{}: Ro.Last.go{}
    case Ro.Last.wait{ts}: Ro.Last.wait{ts}

def Asked.h(x: N.Asked<T.Bytes()>) -> N.Heap<T.Bytes()>:
  match x:
    case N.Asked{h, _}: h

def Asked.q(x: N.Asked<T.Bytes()>) -> Maybe<&2, L.Body>:
  match x:
    case N.Asked{_, q}: q

def asks(l: Ro.Last, y: I.X, z: N.Heap<T.Bytes()>) -> N.Asked<T.Bytes()>:
  N.Last.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, l, y, z)

def Tell.es(t: Ro.Tell) -> List<&2, Ro.Entry>:
  match t:
    case Ro.Tell{es, _, _}: es

def Tell.ns(t: Ro.Tell) -> List<&2, Ro.Note>:
  match t:
    case Ro.Tell{_, ns, _}: ns

def Tell.last(t: Ro.Tell) -> Ro.Last:
  match t:
    case Ro.Tell{_, _, l}: l

# what nest.bend knows: the blocks with their numbers, and its heap after them
def known(+t: Ro.Tell, +y: I.X, +z: N.Heap<T.Bytes()>) -> NP():
  names(Tell.es(t), y, N.Parts{Asked.h(asks(Tell.last(t), y, z)), Nil{}})

def MH() -> Data:
  Maybe<&2, To.Heard>

# LAW: the host takes the message w of y apart, and the coordinator hears what nest.bend knows
def Told(+g: Rest, +t: C.Table, +m: M.Mem(), +w: Ro.Tell, +y: I.X, +k: Nat, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>) -> Data:
  M.Ex(C.Table, t2 => M.Ex(M.Mem(), m2 => M.Ex(List<&2, H.Part>, ps => M.Ex(N.Heap<H.Range>, x2 => M.P3<
    {pub(Pa.body(w), y, env(g, t, m), k, Pa.head(w), Nil{}) == H.Response{env(g, t2, m2), H.Answer.output{Pa.head(w), ps}} : Res()},
    {To.Heard.read(Pa.head(w), ps, x) == Some{To.Heard{x2, Parts.rev(known(w, y, z)), Tell.ns(w), last.of(Tell.last(w)), Asked.q(asks(Tell.last(w), y, z))}} : MH()},
    He.Same(x2, Parts.h(known(w, y, z)), t2, m2)>))))

def notes.all(+ns: List<&2, Ro.Note>) -> {To.Notes.all(Ro.Notes.put(ns)) == Some{ns} : Maybe<&2, List<&2, Ro.Note>>}:
  Me.notes.back(ns)

def heard.of(+ps: List<&2, H.Part>, +x: N.Heap<H.Range>, +ns: List<&2, Ro.Note>, +l: Ro.Last, +q: Maybe<&2, L.Body>, +x2: N.Heap<H.Range>, +bs: Ps(), e: {parse(ps, Some{To.Parsed{x, Nil{}}}) == Some{To.Parsed{x2, bs}} : MP()}) ->
  {To.Heard.of(parse(ps, Some{To.Parsed{x, Nil{}}}), To.Notes.all(Ro.Notes.put(ns)), l, q) == Some{To.Heard{x2, bs, ns, l, q}} : MH()}:
  %Equal.sym(MP(), parse(ps, Some{To.Parsed{x, Nil{}}}), Some{To.Parsed{x2, bs}}, e) : {To.Heard.of(_, To.Notes.all(Ro.Notes.put(ns)), l, q) == Some{To.Heard{x2, bs, ns, l, q}} : MH()}
  %Equal.sym(Maybe<&2, List<&2, Ro.Note>>, To.Notes.all(Ro.Notes.put(ns)), Some{ns}, notes.all(ns)) : {To.Heard.of(Some{To.Parsed{x2, bs}}, _, l, q) == Some{To.Heard{x2, bs, ns, l, q}} : MH()}
  {==}

def read.go(+ps: List<&2, H.Part>, +x: N.Heap<H.Range>, +ns: List<&2, Ro.Note>, -out: MH(), h: {To.Heard.of(parse(ps, Some{To.Parsed{x, Nil{}}}), To.Notes.all(Ro.Notes.put(ns)), Ro.Last.go{}, None{}) == out : MH()}) ->
  {To.Heard.read(Ro.Names.put([7], Ro.Notes.put(ns)), ps, x) == out : MH()}:
  Fi.num(To.Heard, 7n, Ro.Notes.put(ns), k => bs => To.Heard.next(k, bs, ps, x), out, h)

def read.wait(+ts: L.Us(), +ps: List<&2, H.Part>, +x: N.Heap<H.Range>, +ns: List<&2, Ro.Note>, -out: MH(), h: {To.Heard.of(parse(ps, Some{To.Parsed{x, Nil{}}}), To.Notes.all(Ro.Notes.put(ns)), Ro.Last.wait{ts}, None{}) == out : MH()}) ->
  {To.Heard.read(Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns))), ps, x) == out : MH()}:
  Fi.num(To.Heard, 3n, Ro.Names.list(ts, Ro.Notes.put(ns)), k => bs => To.Heard.next(k, bs, ps, x), out,
    Fi.list(To.Heard, ts, Ro.Notes.put(ns), us => rest => To.Heard.of(parse(ps, Some{To.Parsed{x, Nil{}}}), To.Notes.all(rest), Ro.Last.wait{us}, None{}), out, h))

def heard.asks(k: N.Kept<H.Range>, -n: Nat, -ps: List<&2, H.Part>, -ns: Maybe<&2, List<&2, Ro.Note>>) ->
  {To.Heard.asks(k, n, ps, ns) == To.Heard.of(parse(ps, Some{To.Parsed{He.Kept.h(H.Range, k), Nil{}}}), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{He.Kept.n(H.Range, k), n}}) : MH()}:
  match k:
    case N.Kept{_, _}: {==}

def asked.of(k: N.Kept<T.Bytes()>, -n: Nat) -> {N.Asked.of(T.Bytes(), k, n) == N.Asked{He.Kept.h(T.Bytes(), k), Some{L.Body{He.Kept.n(T.Bytes(), k), n}}} : N.Asked<T.Bytes()>}:
  match k:
    case N.Kept{_, _}: {==}

def read.ask(+r: H.Range, +ps: List<&2, H.Part>, +x: N.Heap<H.Range>, +ns: List<&2, Ro.Note>, +n: Nat, size: {To.Size.of(r) == n : Nat}, -out: MH(),
  h: {To.Heard.of(parse(ps, Some{To.Parsed{He.Kept.h(H.Range, N.Heap.add(~H.Range, x, r)), Nil{}}}), To.Notes.all(Ro.Notes.put(ns)), Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{He.Kept.n(H.Range, N.Heap.add(~H.Range, x, r)), n}}) == out : MH()}) ->
  {To.Heard.read(Ro.Names.put([0], Ro.Notes.put(ns)), Con{H.Part{r, Nil{}}, ps}, x) == out : MH()}:
  Fi.num(To.Heard, 0n, Ro.Notes.put(ns), k => bs => To.Heard.next(k, bs, Con{H.Part{r, Nil{}}, ps}, x), out,
    (%Equal.sym(Nat, To.Size.of(r), n, size) : {To.Heard.asks(N.Heap.add(~H.Range, x, r), _, ps, To.Notes.all(Ro.Notes.put(ns))) == out : MH()};
      Equal.trans(MH(), To.Heard.asks(N.Heap.add(~H.Range, x, r), n, ps, To.Notes.all(Ro.Notes.put(ns))), To.Heard.of(parse(ps, Some{To.Parsed{He.Kept.h(H.Range, N.Heap.add(~H.Range, x, r)), Nil{}}}), To.Notes.all(Ro.Notes.put(ns)), Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{He.Kept.n(H.Range, N.Heap.add(~H.Range, x, r)), n}}), out,
        heard.asks(N.Heap.add(~H.Range, x, r), n, ps, To.Notes.all(Ro.Notes.put(ns))), h)))

def full.nil(n: Nat) -> Full(n, Nil{}):
  match n:
    case 0n: Unit{}
    case 1n+_: Unit{}

def out(+g: Rest, +t: C.Table, +m: M.Mem(), +head: T.Bytes(), +ps: List<&2, H.Part>) -> Res():
  H.Response{env(g, t, m), H.Answer.output{head, ps}}

def told.go(+g: Rest, +t: C.Table, +m: M.Mem(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +y: I.X, +k: Nat, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, h: Cut(g, t, m, es, y, k, Ro.Names.put([7], Ro.Notes.put(ns)), Nil{}, Nil{}, x, z)) ->
  Told(g, t, m, Ro.Tell{es, ns, Ro.Last.go{}}, y, k, x, z):
  match h:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{h1, h2, h3}}}}}:
      Tuple{t2, Tuple{m2, Tuple{ps, Tuple{x2, M.P3{
        (%Pa.rev.back(H.Part, ps) : {pub(Pa.entries(es), y, env(g, t, m), k, Ro.Names.put([7], Ro.Notes.put(ns)), Nil{}) == out(g, t2, m2, Ro.Names.put([7], Ro.Notes.put(ns)), _) : Res()}; h1),
        read.go(ps, x, ns, Some{To.Heard{x2, Parts.rev(names(es, y, N.Parts{z, Nil{}})), ns, Ro.Last.go{}, None{}}}, heard.of(ps, x, ns, Ro.Last.go{}, None{}, x2, Parts.rev(names(es, y, N.Parts{z, Nil{}})), h2)), h3}}}}}

def told.wait(+g: Rest, +t: C.Table, +m: M.Mem(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +ts: L.Us(), +y: I.X, +k: Nat, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, h: Cut(g, t, m, es, y, k, Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns))), Nil{}, Nil{}, x, z)) ->
  Told(g, t, m, Ro.Tell{es, ns, Ro.Last.wait{ts}}, y, k, x, z):
  match h:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{h1, h2, h3}}}}}:
      +hd: T.Bytes() = Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns)))
      Tuple{t2, Tuple{m2, Tuple{ps, Tuple{x2, M.P3{
        (%Pa.rev.back(H.Part, ps) : {pub(Pa.entries(es), y, env(g, t, m), k, hd, Nil{}) == out(g, t2, m2, hd, _) : Res()}; h1),
        read.wait(ts, ps, x, ns, Some{To.Heard{x2, Parts.rev(names(es, y, N.Parts{z, Nil{}})), ns, Ro.Last.wait{ts}, None{}}}, heard.of(ps, x, ns, Ro.Last.wait{ts}, None{}, x2, Parts.rev(names(es, y, N.Parts{z, Nil{}})), h2)), h3}}}}}

def told.ask(+g: Rest, +t: C.Table, +m: M.Mem(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +a: Nat, +n: Nat, +y: I.X, +k: Nat, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +bs: T.Bytes(), +copies: Copies(g, k),
  +at: {I.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, +size: {Ro.size(bs) == n : Nat}, ec: {He.Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, bs)))) == He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)) : U32},
  h: Cut(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs), es, y, k, Ro.Names.put([0], Ro.Notes.put(ns)), [H.Part{M.Issued.r(He.issued(t, bs)), Nil{}}], Nil{}, He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, bs)))), He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, bs)))) ->
  Told(g, t, m, Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{a, n}}}, y, k, x, z):
  match h:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{h1, h2, h3}}}}}:
      +hd: T.Bytes() = Ro.Names.put([0], Ro.Notes.put(ns))
      +r: H.Range = M.Issued.r(He.issued(t, bs))
      +p: H.Part = H.Part{r, Nil{}}
      +xk: N.Kept<H.Range> = N.Heap.add(~H.Range, x, r)
      +zk: N.Kept<T.Bytes()> = N.Heap.add(~T.Bytes(), z, bs)
      +ea: {asks(Ro.Last.ask{Ro.Spot{a, n}}, y, z) == N.Asked{He.Kept.h(T.Bytes(), zk), Some{L.Body{He.Kept.n(T.Bytes(), zk), n}}} : N.Asked<T.Bytes()>} =
        (%Equal.sym(Maybe<&2, T.Bytes()>, I.read(y, a, n), Some{bs}, at) : {N.Asked.of(T.Bytes(), N.Heap.add(~T.Bytes(), z, Maybe.default(&2, T.Bytes(), _, Nil{})), n) == N.Asked{He.Kept.h(T.Bytes(), zk), Some{L.Body{He.Kept.n(T.Bytes(), zk), n}}} : N.Asked<T.Bytes()>}; asked.of(zk, n))
      Tuple{t2, Tuple{m2, Tuple{Con{p, ps}, Tuple{x2, M.P3{
        Equal.trans(Res(), pub(Con{Q.Entry{a, n, Nil{}}, Pa.entries(es)}, y, env(g, t, m), k, hd, Nil{}), pub(Pa.entries(es), y, env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), k, hd, [p]), out(g, t2, m2, hd, Con{p, ps}),
          step(g, t, m, a, n, Nil{}, Pa.entries(es), y, k, hd, Nil{}, bs, full.nil(n), copies, at, size),
          (%Pa.rev.back(H.Part, Con{p, ps}) : {pub(Pa.entries(es), y, env(g, M.Issued.t(He.issued(t, bs)), M.held(m, t, bs)), k, hd, [p]) == out(g, t2, m2, hd, _) : Res()}; h1)),
        (%Equal.sym(N.Asked<T.Bytes()>, asks(Ro.Last.ask{Ro.Spot{a, n}}, y, z), N.Asked{He.Kept.h(T.Bytes(), zk), Some{L.Body{He.Kept.n(T.Bytes(), zk), n}}}, ea) :
            {To.Heard.read(hd, Con{p, ps}, x) == Some{To.Heard{x2, Parts.rev(names(es, y, N.Parts{Asked.h(_), Nil{}})), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Asked.q(_)}} : MH()};
          %ec : {To.Heard.read(hd, Con{p, ps}, x) == Some{To.Heard{x2, Parts.rev(names(es, y, N.Parts{He.Kept.h(T.Bytes(), zk), Nil{}})), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{_, n}}}} : MH()};
          read.ask(r, ps, x, ns, n, size.issued(t, bs, n, size), Some{To.Heard{x2, Parts.rev(names(es, y, N.Parts{He.Kept.h(T.Bytes(), zk), Nil{}})), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{He.Kept.n(H.Range, xk), n}}}},
            heard.of(ps, He.Kept.h(H.Range, xk), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{He.Kept.n(H.Range, xk), n}}, x2, Parts.rev(names(es, y, N.Parts{He.Kept.h(T.Bytes(), zk), Nil{}})), h2))),
        (%Equal.sym(N.Asked<T.Bytes()>, asks(Ro.Last.ask{Ro.Spot{a, n}}, y, z), N.Asked{He.Kept.h(T.Bytes(), zk), Some{L.Body{He.Kept.n(T.Bytes(), zk), n}}}, ea) : He.Same(x2, Parts.h(names(es, y, N.Parts{Asked.h(_), Nil{}})), t2, m2); h3)}}}}}

# LEMMA
def told(+g: Rest, +t: C.Table, +m: M.Mem(), w: Ro.Tell, +y: I.X, +k: Nat, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +copies: Copies(g, k), there: Fa.Tell.is_there(y, w), +h: He.Same(x, z, t, m)) -> Told(g, t, m, w, y, k, x, z):
  match w there:
    case Ro.Tell{+es, +ns, Ro.Last.go{}} Tuple{more, _}: told.go(g, t, m, es, ns, y, k, x, z, cut(es, g, t, m, y, k, Ro.Names.put([7], Ro.Notes.put(ns)), Nil{}, Nil{}, x, z, copies, more, h))
    case Ro.Tell{+es, +ns, Ro.Last.wait{+ts}} Tuple{more, _}: told.wait(g, t, m, es, ns, ts, y, k, x, z, cut(es, g, t, m, y, k, Ro.Names.put([3], Ro.Names.list(ts, Ro.Notes.put(ns))), Nil{}, Nil{}, x, z, copies, more, h))
    case Ro.Tell{+es, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}} Tuple{more, Tuple{+bs, Tuple{+at, +size}}}:
      +r: H.Range = M.Issued.r(He.issued(t, bs))
      +t1: C.Table = M.Issued.t(He.issued(t, bs))
      +m1: M.Mem() = M.held(m, t, bs)
      +xk: N.Kept<H.Range> = N.Heap.add(~H.Range, x, r)
      +zk: N.Kept<T.Bytes()> = N.Heap.add(~T.Bytes(), z, bs)
      +one: K.P2(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}) = He.add(x, z, t, m, bs, h)
      told.ask(g, t, m, es, ns, a, n, y, k, x, z, bs, copies, at, size, K.p2.snd(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}, one),
        cut(es, g, t1, m1, y, k, Ro.Names.put([0], Ro.Notes.put(ns)), [H.Part{r, Nil{}}], Nil{}, He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), copies, more, K.p2.fst(He.Same(He.Kept.h(H.Range, xk), He.Kept.h(T.Bytes(), zk), t1, m1), {He.Kept.n(H.Range, xk) == He.Kept.n(T.Bytes(), zk) : U32}, one)))
