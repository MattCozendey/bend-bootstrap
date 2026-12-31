# roles: the offers of a main while it reads a row
# ================================================
#
# An answer ends one offer of the table, and its row on the stack gets what came. Nothing here runs code: main_row.bend shows that
# the code does the same to the slots.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Np
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../main.bend as Ma
import ./slots_number.bend as Nu
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./state.bend as Sa
import ./main_row_spec.bend as Ms

def Mines() -> Data:
  List<&2, H.Mine>

def Opens() -> Data:
  Pr.Table(Pr.Open)

def Len(ms: Mines()) -> Nat:
  List.length(&2, H.Mine, ms)

def Get(+open: Opens(), +k: U32) -> Maybe<&2, Pr.Open>:
  Pr.Table.get(~Pr.Open, open, k)

def Del(+open: Opens(), +k: U32) -> Opens():
  Pr.Table.del(~Pr.Open, open, k)

# The table of the offers
# -----------------------

def get.unless(b: Bool, +j: U32, +x: Pr.Open, +k: U32, +rest: Opens(), +e: {U32.is_eq(j, k) == b : Bool}, h: {Get(rest, k) == None{} : Maybe<&2, Pr.Open>}) -> {Get(Pr.Row.unless(Pr.Open, b, Pr.Row{j, x}, rest), k) == None{} : Maybe<&2, Pr.Open>}:
  match b:
    case True{}: h
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, k), False{}, e) : {Bool.pick(Maybe<&2, Pr.Open>, _, Some{x}, Get(rest, k)) == None{} : Maybe<&2, Pr.Open>}
      h

# FACT: an offer that ended is not open
def get.gone(open: Opens(), +k: U32) -> {Get(Del(open, k), k) == None{} : Maybe<&2, Pr.Open>}:
  match open:
    case Nil{}: {==}
    case Con{Pr.Row{+j, +x}, +rest}: get.unless(U32.is_eq(j, k), j, x, k, Del(rest, k), {==}, get.gone(rest, k))

def get.keeps(b: Bool, +j: U32, +x: Pr.Open, +k: U32, +i: U32, +rest: Opens(), +more: Opens(), +e: {U32.is_eq(j, k) == b : Bool}, +ne: {U32.is_eq(k, i) == False{} : Bool}, h: {Get(more, i) == Get(rest, i) : Maybe<&2, Pr.Open>}) ->
  {Get(Pr.Row.unless(Pr.Open, b, Pr.Row{j, x}, more), i) == Get(Con{Pr.Row{j, x}, rest}, i) : Maybe<&2, Pr.Open>}:
  match b:
    case True{}:
      %Equal.sym(U32, j, k, U.u32.eq(j, k, e)) : {Get(more, i) == Bool.pick(Maybe<&2, Pr.Open>, U32.is_eq(_, i), Some{x}, Get(rest, i)) : Maybe<&2, Pr.Open>}
      %Equal.sym(Bool, U32.is_eq(k, i), False{}, ne) : {Get(more, i) == Bool.pick(Maybe<&2, Pr.Open>, _, Some{x}, Get(rest, i)) : Maybe<&2, Pr.Open>}
      h
    case False{}: Equal.cong(Maybe<&2, Pr.Open>, Maybe<&2, Pr.Open>, y => Bool.pick(Maybe<&2, Pr.Open>, U32.is_eq(j, i), Some{x}, y), Get(more, i), Get(rest, i), h)

# FACT: and the others are as they were
def get.other(open: Opens(), +k: U32, +i: U32, +ne: {U32.is_eq(k, i) == False{} : Bool}) -> {Get(Del(open, k), i) == Get(open, i) : Maybe<&2, Pr.Open>}:
  match open:
    case Nil{}: {==}
    case Con{Pr.Row{+j, +x}, +rest}: get.keeps(U32.is_eq(j, k), j, x, k, i, rest, Del(rest, k), {==}, ne, get.other(rest, k, i, ne))

def below.unless(b: Bool, +j: U32, +x: Pr.Open, +rest: Opens(), +n: Nat, a: Gc.And(Gc.Le(1n, U32.to_nat(j)), Gc.Le(U32.to_nat(j), n)), g: H.Opens.below(rest, n)) -> H.Opens.below(Pr.Row.unless(Pr.Open, b, Pr.Row{j, x}, rest), n):
  match b:
    case True{}: g
    case False{}: (a, g)

def below.del(open: Opens(), +k: U32, +n: Nat, h: H.Opens.below(open, n)) -> H.Opens.below(Del(open, k), n):
  match open h:
    case Nil{} _: Unit{}
    case Con{Pr.Row{+j, +x}, +rest} Tuple{a, g}: below.unless(U32.is_eq(j, k), j, x, Del(rest, k), n, a, below.del(rest, k, n, g))

def below.if(b: Bool, +j: U32, +x: Pr.Open, +k: U32, +n: Nat, +rest: Opens(), +o: Pr.Open, +e: {U32.is_eq(j, k) == b : Bool}, a: Gc.And(Gc.Le(1n, U32.to_nat(j)), Gc.Le(U32.to_nat(j), n)),
  hit: {Bool.pick(Maybe<&2, Pr.Open>, b, Some{x}, Get(rest, k)) == Some{o} : Maybe<&2, Pr.Open>}, more: {Get(rest, k) == Some{o} : Maybe<&2, Pr.Open>} -> Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n))) -> Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n)):
  match b:
    case True{}:
      %U.u32.eq(j, k, e) : Gc.And(Gc.Le(1n, U32.to_nat(_)), Gc.Le(U32.to_nat(_), n))
      a
    case False{}: more(hit)

# FACT: an open offer has the ticket of a row on the stack
def below.get(open: Opens(), +k: U32, +n: Nat, +o: Pr.Open, hit: {Get(open, k) == Some{o} : Maybe<&2, Pr.Open>}, h: H.Opens.below(open, n)) -> Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n)):
  match open hit h:
    case Nil{} hit _: K.none.some(Pr.Open, Gc.And(Gc.Le(1n, U32.to_nat(k)), Gc.Le(U32.to_nat(k), n)), o, hit)
    case Con{Pr.Row{+j, +x}, +rest} hit Tuple{a, g}: below.if(U32.is_eq(j, k), j, x, k, n, rest, o, {==}, a, hit, e => below.get(rest, k, n, o, e, g))

# What came for an offer
# ----------------------

def Pick(b: Bool, x: H.Now, y: H.Now) -> H.Now:
  match b:
    case True{}: x
    case False{}: y

# the offer with the ticket t gets x
def Mines.now(ms: Mines(), +t: Nat, +x: H.Now) -> Mines():
  match ms:
    case Nil{}: Nil{}
    case Con{H.Mine{o, n}, +rest}: Con{H.Mine{o, Pick(Nat.is_eq(1n+Len(rest), t), x, n)}, Mines.now(rest, t, x)}

def now.len(ms: Mines(), +t: Nat, +x: H.Now) -> {Len(Mines.now(ms, t, x)) == Len(ms) : Nat}:
  match ms:
    case Nil{}: {==}
    case Con{H.Mine{+o, +n}, +rest}: Equal.cong(Nat, Nat, l => 1n+l, Len(Mines.now(rest, t, x)), Len(rest), now.len(rest, t, x))

# no ticket is past the last offer
def now.past(ms: Mines(), +t: Nat, +x: H.Now, +lt: Gc.Le(1n+Len(ms), t)) -> {Mines.now(ms, t, x) == ms : Mines()}:
  match ms lt:
    case Nil{} _: {==}
    case Con{H.Mine{+o, +n}, +rest} +lt:
      +l = {1n+Len(rest) : Nat}
      %Equal.sym(Bool, Nat.is_eq(l, t), False{}, K.lt.ne(l, t, K.le.lt(l, t, lt))) : {Con{H.Mine{o, Pick(_, x, n)}, Mines.now(rest, t, x)} == Con{H.Mine{o, n}, rest} : Mines()}
      Equal.cong(Mines(), Mines(), ms => Con{H.Mine{o, n}, ms}, Mines.now(rest, t, x), rest, now.past(rest, t, x, K.le.trans(l, 1n+l, t, L.le.up(1n, l), lt)))

# a ticket is a small number
def ticket.is(+t: Nat, +le: Gc.Le(t, Ma.Open.most())) -> {U32.to_nat(U32.from_nat(t)) == t : Nat}:
  U.to.from(t, Np.fits.le(32n, t, Ma.Open.most(), le, {==}))

def twice.ne(b: Bool, +a: Nat, +t: Nat, +ne: {Nat.is_eq(t, a) == False{} : Bool}, +e: {Nat.is_eq(Nat.mul(2n, a), Nat.mul(2n, t)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      +s = {Ts.twice.same(a, t, (%Ts.twice.is(a) : {Nat.is_eq(_, Nat.add(t, t)) == True{} : Bool}; %Ts.twice.is(t) : {Nat.is_eq(Nat.mul(2n, a), _) == True{} : Bool}; e)) : {a == t : Nat}}
      K.ff({True{} == False{} : Bool}, (%ne : {_ == True{} : Bool}; %Equal.sym(Nat, a, t, s) : {Nat.is_eq(t, _) == True{} : Bool}; K.eq.refl(t)))

def ended.none(x: H.Now, +o: Pa.Offer, h: Ms.Now.ended(x)) -> {None{} == H.Now.offer(x, o) : Maybe<&2, Pr.Open>}:
  match x h:
    case H.Now.open{} h: Empty.absurd({None{} == H.Now.offer(H.Now.open{}, o) : Maybe<&2, Pr.Open>}, h)
    case H.Now.local{} _: {==}
    case H.Now.value{+v} _: {==}

def One(+t: Nat, +o: Pa.Offer, +n: H.Now, +open: Opens(), +ss: H.Seens()) -> Data:
  Gc.And({H.Seens.at(ss, Nat.mul(2n, t)) == Some{H.Now.seen(n)} : Maybe<&2, H.Seen>}, {Get(open, U32.from_nat(t)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>})

def seen.hit(+k: U32, +o: Pa.Offer, +open: Opens(), +ss: H.Seens(), +x: H.Now, +end: Ms.Now.ended(x)) -> One(U32.to_nat(k), o, x, Del(open, k), Ts.Put(ss, Nat.mul(2n, U32.to_nat(k)), Some{H.Now.seen(x)})):
  (Ts.put.at(ss, Nat.mul(2n, U32.to_nat(k)), Some{H.Now.seen(x)}), (%Equal.sym(U32, U32.from_nat(U32.to_nat(k)), k, U.back(k)) : {Get(Del(open, k), _) == H.Now.offer(x, o) : Maybe<&2, Pr.Open>};
    Equal.trans(Maybe<&2, Pr.Open>, Get(Del(open, k), k), None{}, H.Now.offer(x, o), get.gone(open, k), ended.none(x, o, end))))

def ticket.ne(b: Bool, +k: U32, +t: Nat, +ft: {U32.to_nat(U32.from_nat(t)) == t : Nat}, +ne: {Nat.is_eq(t, U32.to_nat(k)) == False{} : Bool}, +e: {U32.is_eq(k, U32.from_nat(t)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%ne : {_ == True{} : Bool}; %Equal.sym(U32, k, U32.from_nat(t), U.u32.eq(k, U32.from_nat(t), e)) : {Nat.is_eq(t, U32.to_nat(_)) == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(U32.from_nat(t)), t, ft) : {Nat.is_eq(t, _) == True{} : Bool}; K.eq.refl(t)))

def seen.miss(+t: Nat, +k: U32, +o: Pa.Offer, +n: H.Now, +open: Opens(), +ss: H.Seens(), +y: Ts.X(), +ft: {U32.to_nat(U32.from_nat(t)) == t : Nat}, +ne: {Nat.is_eq(t, U32.to_nat(k)) == False{} : Bool}, h: One(t, o, n, open, ss)) -> One(t, o, n, Del(open, k), Ts.Put(ss, Nat.mul(2n, U32.to_nat(k)), y)):
  match h:
    case Tuple{+a, +b}:
      +i = {Nat.mul(2n, U32.to_nat(k)) : Nat}
      +j = {Nat.mul(2n, t) : Nat}
      (Equal.trans(Ts.X(), H.Seens.at(Ts.Put(ss, i, y), j), H.Seens.at(ss, j), Some{H.Now.seen(n)}, (%twice.ne(Nat.is_eq(i, j), U32.to_nat(k), t, ne, {==}) : {H.Seens.at(Ts.Put(ss, i, y), j) == Ts.Pick(_, y, H.Seens.at(ss, j)) : Ts.X()}; Ts.at.set(ss, i, y, j)), a),
        Equal.trans(Maybe<&2, Pr.Open>, Get(Del(open, k), U32.from_nat(t)), Get(open, U32.from_nat(t)), H.Now.offer(n, o), get.other(open, k, U32.from_nat(t), ticket.ne(U32.is_eq(k, U32.from_nat(t)), k, t, ft, ne, {==})), b))

def seen.one(b: Bool, +t: Nat, +k: U32, +o: Pa.Offer, +n: H.Now, +open: Opens(), +ss: H.Seens(), +x: H.Now, +end: Ms.Now.ended(x), +ft: {U32.to_nat(U32.from_nat(t)) == t : Nat}, +e: {Nat.is_eq(t, U32.to_nat(k)) == b : Bool}, h: One(t, o, n, open, ss)) ->
  One(t, o, Pick(b, x, n), Del(open, k), Ts.Put(ss, Nat.mul(2n, U32.to_nat(k)), Some{H.Now.seen(x)})):
  match b:
    case True{}: (%Equal.sym(Nat, t, U32.to_nat(k), K.eq.nat(t, U32.to_nat(k), e)) : One(_, o, x, Del(open, k), Ts.Put(ss, Nat.mul(2n, U32.to_nat(k)), Some{H.Now.seen(x)})); seen.hit(k, o, open, ss, x, end))
    case False{}: seen.miss(t, k, o, n, open, ss, Some{H.Now.seen(x)}, ft, e, h)

def seen.pair(+l: Nat, +m: Nat, +o: Pa.Offer, +n: H.Now, +rest: Mines(), +open: Opens(), +ss: H.Seens(), +e: {m == l : Nat}, h: One(1n+l, o, n, open, ss), g: H.Mines.seen(rest, open, ss)) ->
  Gc.And({H.Seens.at(ss, Nat.mul(2n, 1n+m)) == Some{H.Now.seen(n)} : Maybe<&2, H.Seen>}, Gc.And({Get(open, U32.from_nat(1n+m)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}, H.Mines.seen(rest, open, ss))):
  match h:
    case Tuple{a, b}:
      %Equal.sym(Nat, m, l, e) : Gc.And({H.Seens.at(ss, Nat.mul(2n, 1n+_)) == Some{H.Now.seen(n)} : Maybe<&2, H.Seen>}, Gc.And({Get(open, U32.from_nat(1n+_)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}, H.Mines.seen(rest, open, ss)))
      (a, (b, g))

# FACT: when an offer ends, its slot says so and the table has it no more
def seen.now(ms: Mines(), +open: Opens(), +ss: H.Seens(), +k: U32, +x: H.Now, +end: Ms.Now.ended(x), +few: Gc.Le(Len(ms), Ma.Open.most()), h: H.Mines.seen(ms, open, ss)) ->
  H.Mines.seen(Mines.now(ms, U32.to_nat(k), x), Del(open, k), Ts.Put(ss, Nat.mul(2n, U32.to_nat(k)), Some{H.Now.seen(x)})):
  match ms few h:
    case Nil{} _ _: Unit{}
    case Con{H.Mine{+o, +n}, +rest} +few Tuple{a, Tuple{b, g}}:
      +l = Len(rest)
      +t = {1n+l : Nat}
      +i = {Nat.mul(2n, U32.to_nat(k)) : Nat}
      +tt = {Ts.Put(ss, i, Some{H.Now.seen(x)}) : H.Seens()}
      seen.pair(l, Len(Mines.now(rest, U32.to_nat(k), x)), o, Pick(Nat.is_eq(t, U32.to_nat(k)), x, n), Mines.now(rest, U32.to_nat(k), x), Del(open, k), tt, now.len(rest, U32.to_nat(k), x), seen.one(Nat.is_eq(t, U32.to_nat(k)), t, k, o, n, open, ss, x, end, ticket.is(t, few), {==}, (a, b)),
        seen.now(rest, open, ss, k, x, end, K.le.trans(l, t, Ma.Open.most(), L.le.up(1n, l), few), g))

# the slots of the tickets are the same in tt, up to n of them
def Same(n: Nat, +ss: H.Seens(), +tt: H.Seens()) -> Data:
  match n:
    case 0n: Unit
    case 1n+(+p): Gc.And({H.Seens.at(tt, Nat.mul(2n, p)) == H.Seens.at(ss, Nat.mul(2n, p)) : Ts.X()}, Same(p, ss, tt))

# FACT: slots that keep what the tickets have
def seen.keep(ms: Mines(), +open: Opens(), +ss: H.Seens(), +tt: H.Seens(), e: Same(1n+Len(ms), ss, tt), h: H.Mines.seen(ms, open, ss)) -> H.Mines.seen(ms, open, tt):
  match ms e h:
    case Nil{} _ _: Unit{}
    case Con{H.Mine{+o, +n}, +rest} Tuple{e, es} Tuple{a, Tuple{b, g}}:
      +j = {Nat.mul(2n, 1n+Len(rest)) : Nat}
      (Equal.trans(Ts.X(), H.Seens.at(tt, j), H.Seens.at(ss, j), Some{H.Now.seen(n)}, e, a), (b, seen.keep(rest, open, ss, tt, es, g)))

# What is right
# -------------

def value.some(n: H.Now, +o: Pa.Offer, +p: Pr.Open, h: {H.Now.offer(n, o) == Some{p} : Maybe<&2, Pr.Open>}) -> {Pr.Open{None{}, o} == p : Pr.Open}:
  match n h:
    case H.Now.open{} h: K.some.inj(Pr.Open, Pr.Open{None{}, o}, p, h)
    case H.Now.local{} h: K.none.some(Pr.Open, {Pr.Open{None{}, o} == p : Pr.Open}, p, h)
    case H.Now.value{_} h: K.none.some(Pr.Open, {Pr.Open{None{}, o} == p : Pr.Open}, p, h)

# the open offer of the ticket t is that of the row
def hit.own(+t: Nat, +k: U32, +o: Pa.Offer, +n: H.Now, +open: Opens(), +p: Pr.Open, +e: {t == U32.to_nat(k) : Nat}, +b: {Get(open, U32.from_nat(t)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}, +hit: {Get(open, k) == Some{p} : Maybe<&2, Pr.Open>}) -> {Pr.Open.offer(p) == o : Pa.Offer}:
  +b2 = {(%U.back(k) : {Get(open, _) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}; %e : {Get(open, U32.from_nat(_)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}; b) : {Get(open, k) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}}
  %value.some(n, o, p, Equal.trans(Maybe<&2, Pr.Open>, H.Now.offer(n, o), Get(open, k), Some{p}, Equal.sym(Maybe<&2, Pr.Open>, Get(open, k), H.Now.offer(n, o), b2), hit)) : {Pr.Open.offer(_) == o : Pa.Offer}
  {==}

def right.con(n: H.Now, +run: Pr.Run, +o: Pa.Offer, +rest: Mines(), +more: Mines(), r: H.Mines.right(run, Con{H.Mine{o, n}, rest}), f: H.Mines.right(run, rest) -> H.Mines.right(run, more)) -> H.Mines.right(run, Con{H.Mine{o, n}, more}):
  match n r:
    case H.Now.open{} r: f(r)
    case H.Now.local{} r: f(r)
    case H.Now.value{+v} Tuple{g, r}: (g, f(r))

def right.rest(n: H.Now, +run: Pr.Run, +o: Pa.Offer, +rest: Mines(), r: H.Mines.right(run, Con{H.Mine{o, n}, rest})) -> H.Mines.right(run, rest):
  match n r:
    case H.Now.open{} r: r
    case H.Now.local{} r: r
    case H.Now.value{+v} Tuple{_, r}: r

def right.by(b: Bool, +run: Pr.Run, +t: Nat, +k: U32, +o: Pa.Offer, +n: H.Now, +rest: Mines(), +open: Opens(), +p: Pr.Open, +v: Fl.Val, +e: {Nat.is_eq(t, U32.to_nat(k)) == b : Bool}, +et: {t == 1n+Len(rest) : Nat}, +hb: {Get(open, U32.from_nat(t)) == H.Now.offer(n, o) : Maybe<&2, Pr.Open>}, +hit: {Get(open, k) == Some{p} : Maybe<&2, Pr.Open>},
  r: H.Mines.right(run, Con{H.Mine{o, n}, rest}), g: Pr.Offer.gives(run, Pr.Open.offer(p), v), f: H.Mines.right(run, rest) -> Pr.Offer.gives(run, Pr.Open.offer(p), v) -> H.Mines.right(run, Mines.now(rest, U32.to_nat(k), H.Now.value{v}))) ->
  H.Mines.right(run, Con{H.Mine{o, Pick(b, H.Now.value{v}, n)}, Mines.now(rest, U32.to_nat(k), H.Now.value{v})}):
  match b:
    case True{}:
      +ek = {K.eq.nat(t, U32.to_nat(k), e) : {t == U32.to_nat(k) : Nat}}
      %Equal.sym(Mines(), Mines.now(rest, U32.to_nat(k), H.Now.value{v}), rest, now.past(rest, U32.to_nat(k), H.Now.value{v}, L.le.eq(1n+Len(rest), U32.to_nat(k), Equal.trans(Nat, 1n+Len(rest), t, U32.to_nat(k), Equal.sym(Nat, t, 1n+Len(rest), et), ek)))) : H.Mines.right(run, Con{H.Mine{o, H.Now.value{v}}, _})
      ((%hit.own(t, k, o, n, open, p, ek, hb, hit) : Pr.Offer.gives(run, _, v); g), right.rest(n, run, o, rest, r))
    case False{}: right.con(n, run, o, rest, Mines.now(rest, U32.to_nat(k), H.Now.value{v}), r, x => f(x, g))

# FACT: a value that is right for the open offer is right for its row
def right.value(ms: Mines(), +run: Pr.Run, +open: Opens(), +ss: H.Seens(), +k: U32, +p: Pr.Open, +v: Fl.Val, +hit: {Get(open, k) == Some{p} : Maybe<&2, Pr.Open>}, +h: H.Mines.seen(ms, open, ss), r: H.Mines.right(run, ms), g: Pr.Offer.gives(run, Pr.Open.offer(p), v)) ->
  H.Mines.right(run, Mines.now(ms, U32.to_nat(k), H.Now.value{v})):
  match ms h r:
    case Nil{} _ _: Unit{}
    case Con{H.Mine{+o, +n}, +rest} Tuple{_, Tuple{+b, +g2}} r:
      right.by(Nat.is_eq(1n+Len(rest), U32.to_nat(k)), run, 1n+Len(rest), k, o, n, rest, open, p, v, {==}, {==}, b, hit, r, g, x => y => right.value(rest, run, open, ss, k, p, v, hit, g2, x, y))

def right.local.by(b: Bool, +run: Pr.Run, +o: Pa.Offer, +n: H.Now, +rest: Mines(), +more: Mines(), r: H.Mines.right(run, Con{H.Mine{o, n}, rest}), f: H.Mines.right(run, rest) -> H.Mines.right(run, more)) -> H.Mines.right(run, Con{H.Mine{o, Pick(b, H.Now.local{}, n)}, more}):
  match b:
    case True{}: f(right.rest(n, run, o, rest, r))
    case False{}: right.con(n, run, o, rest, more, r, f)

# FACT: nothing must be right of a call that main runs itself
def right.local(ms: Mines(), +run: Pr.Run, +t: Nat, r: H.Mines.right(run, ms)) -> H.Mines.right(run, Mines.now(ms, t, H.Now.local{})):
  match ms r:
    case Nil{} _: Unit{}
    case Con{H.Mine{+o, +n}, +rest} r: right.local.by(Nat.is_eq(1n+Len(rest), t), run, o, n, rest, Mines.now(rest, t, H.Now.local{}), r, x => right.local(rest, run, t, x))

# The rows of the stack
# ---------------------

def Rows() -> Data:
  List<&2, Sa.Row>

def Rows.now(rs: Rows(), +t: Nat, +x: H.Now) -> Rows():
  match rs:
    case Nil{}: Nil{}
    case Con{Sa.Row{f, None{}}, rest}: Con{Sa.Row{f, None{}}, Rows.now(rest, t, x)}
    case Con{Sa.Row{f, Some{Sa.Held{c, p, k, real, H.Mine{o, n}}}}, +rest}: Con{Sa.Row{f, Some{Sa.Held{c, p, k, real, H.Mine{o, Pick(Nat.is_eq(1n+Len(Sa.Rows.mines(rest)), t), x, n)}}}}, Rows.now(rest, t, x)}

def rows.mines(rs: Rows(), +t: Nat, +x: H.Now) -> {Sa.Rows.mines(Rows.now(rs, t, x)) == Mines.now(Sa.Rows.mines(rs), t, x) : Mines()}:
  match rs:
    case Nil{}: {==}
    case Con{Sa.Row{_, None{}}, +rest}: rows.mines(rest, t, x)
    case Con{Sa.Row{_, Some{Sa.Held{_, _, _, _, H.Mine{+o, +n}}}}, +rest}:
      Equal.cong(Mines(), Mines(), ms => Con{H.Mine{o, Pick(Nat.is_eq(1n+Len(Sa.Rows.mines(rest)), t), x, n)}, ms}, Sa.Rows.mines(Rows.now(rest, t, x)), Mines.now(Sa.Rows.mines(rest), t, x), rows.mines(rest, t, x))

def same.refl(rs: Rows()) -> Ms.Rows.same(rs, rs):
  match rs:
    case Nil{}: Unit{}
    case Con{Sa.Row{+f, None{}}, +rest}: ({==}, same.refl(rest))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: ({==}, ((n, {==}), same.refl(rest)))

def same.now(rs: Rows(), +t: Nat, +x: H.Now) -> Ms.Rows.same(rs, Rows.now(rs, t, x)):
  match rs:
    case Nil{}: Unit{}
    case Con{Sa.Row{+f, None{}}, +rest}: ({==}, same.now(rest, t, x))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest}: ({==}, ((Pick(Nat.is_eq(1n+Len(Sa.Rows.mines(rest)), t), x, n), {==}), same.now(rest, t, x)))

def held.with(+m: H.Now, h: Sa.Held) -> Sa.Held:
  match h:
    case Sa.Held{c, p, k, real, H.Mine{o, _}}: Sa.Held{c, p, k, real, H.Mine{o, m}}

def held.now(+c: Nt.Fn, +p: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +c1: Nt.Fn, +p1: Pa.Path, +k1: Nat, +real1: Pa.Offer, +o1: Pa.Offer, +n1: H.Now, +m: H.Now, +m1: H.Now,
  e: {Sa.Held{c1, p1, k1, real1, H.Mine{o1, n1}} == Sa.Held{c, p, k, real, H.Mine{o, m}} : Sa.Held}) -> {Sa.Held{c1, p1, k1, real1, H.Mine{o1, m1}} == Sa.Held{c, p, k, real, H.Mine{o, m1}} : Sa.Held}:
  Equal.cong(Sa.Held, Sa.Held, h => held.with(m1, h), Sa.Held{c1, p1, k1, real1, H.Mine{o1, n1}}, Sa.Held{c, p, k, real, H.Mine{o, m}}, e)

# FACT: answers that come one after the other
def same.trans(rs: Rows(), qs: Rows(), us: Rows(), a: Ms.Rows.same(rs, qs), b: Ms.Rows.same(qs, us)) -> Ms.Rows.same(rs, us):
  match rs qs us a b:
    case Nil{} Nil{} +us _ b: b
    case Con{Sa.Row{+f, None{}}, +rest} Con{Sa.Row{+g, None{}}, +more} Con{Sa.Row{+i, None{}}, +end} Tuple{+a, as} Tuple{+b, bs}: (Equal.trans(Fl.Frame, f, g, i, a, b), same.trans(rest, more, end, as, bs))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +p, +k, +real, H.Mine{+o, +n}}}}, +rest} Con{Sa.Row{+g, Some{Sa.Held{+c1, +p1, +k1, +real1, H.Mine{+o1, +n1}}}}, +more} Con{Sa.Row{+i, Some{+h}}, +end} Tuple{+a, Tuple{Tuple{+m, +e}, as}} Tuple{+b, Tuple{Tuple{+m1, +e1}, bs}}:
      (Equal.trans(Fl.Frame, f, g, i, a, b), ((m1, Equal.trans(Sa.Held, h, Sa.Held{c1, p1, k1, real1, H.Mine{o1, m1}}, Sa.Held{c, p, k, real, H.Mine{o, m1}}, e1, held.now(c, p, k, real, o, c1, p1, k1, real1, o1, n1, m, m1, e))), same.trans(rest, more, end, as, bs)))
    case Nil{} Con{+x, +more} +us a _: Empty.absurd(Ms.Rows.same(Nil{}, us), a)
    case Con{Sa.Row{+f, None{}}, +rest} Nil{} +us a _: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, None{}}, rest}, us), a)
    case Con{Sa.Row{+f, None{}}, +rest} Con{Sa.Row{+g, Some{Sa.Held{+c1, +p1, +k1, +real1, H.Mine{+o1, +n1}}}}, +more} +us a _: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, None{}}, rest}, us), a)
    case Con{Sa.Row{+f, None{}}, +rest} Con{Sa.Row{+g, None{}}, +more} Nil{} _ b: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, None{}}, rest}, Nil{}), b)
    case Con{Sa.Row{+f, None{}}, +rest} Con{Sa.Row{+g, None{}}, +more} Con{Sa.Row{+h, Some{Sa.Held{+c2, +p2, +k2, +real2, H.Mine{+o2, +n2}}}}, +end} _ b: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, None{}}, rest}, Con{Sa.Row{h, Some{Sa.Held{c2, p2, k2, real2, H.Mine{o2, n2}}}}, end}), b)
    case Con{Sa.Row{+f, Some{Sa.Held{+c0, +p0, +k0, +real0, H.Mine{+o0, +n0}}}}, +rest} Nil{} +us a _: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, Some{Sa.Held{c0, p0, k0, real0, H.Mine{o0, n0}}}}, rest}, us), a)
    case Con{Sa.Row{+f, Some{Sa.Held{+c0, +p0, +k0, +real0, H.Mine{+o0, +n0}}}}, +rest} Con{Sa.Row{+g, None{}}, +more} +us a _: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, Some{Sa.Held{c0, p0, k0, real0, H.Mine{o0, n0}}}}, rest}, us), a)
    case Con{Sa.Row{+f, Some{Sa.Held{+c0, +p0, +k0, +real0, H.Mine{+o0, +n0}}}}, +rest} Con{Sa.Row{+g, Some{Sa.Held{+c1, +p1, +k1, +real1, H.Mine{+o1, +n1}}}}, +more} Nil{} _ b: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, Some{Sa.Held{c0, p0, k0, real0, H.Mine{o0, n0}}}}, rest}, Nil{}), b)
    case Con{Sa.Row{+f, Some{Sa.Held{+c0, +p0, +k0, +real0, H.Mine{+o0, +n0}}}}, +rest} Con{Sa.Row{+g, Some{Sa.Held{+c1, +p1, +k1, +real1, H.Mine{+o1, +n1}}}}, +more} Con{Sa.Row{+h, None{}}, +end} _ b: Empty.absurd(Ms.Rows.same(Con{Sa.Row{f, Some{Sa.Held{c0, p0, k0, real0, H.Mine{o0, n0}}}}, rest}, Con{Sa.Row{h, None{}}, end}), b)
