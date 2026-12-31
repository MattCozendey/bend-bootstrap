import Base
import ../src/Targets/shared/target.bend as T
import ../src/Targets/shared/outcome.bend as Oc
import ../src/Targets/shared/reach.bend as R
import ../src/Shared/shared.bend as Sd
import ../src/Shared/tree.bend as Tr
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Targets/Pair/partner.bend as Pa
import ../src/Targets/Pair/body.bend as B
import ../src/Targets/Pair/Model/host.bend as H
import ../src/Targets/Pair/role.bend as Ro
import ../src/Targets/Pair/read.bend as Rd
import ../src/Targets/Pair/link.bend as L
import ../src/Targets/Pair/nest.bend as Ne

# Two roles that say random things that a role may say, a pair of them, and an outside that does so too. Each row and each message is judged by the rules of role.bend

def Bs() -> Data:
  T.Bytes()

def Row() -> Data:
  List<&2, Ro.Say<Bs()>>

# random numbers: the number j of the seed s, below n
def mix.a(+x: U32) -> U32:
  U32.mul(U32.xor(x, U32.shrn(x, 15n)), 2246822507)

def mix.b(+x: U32) -> U32:
  U32.mul(U32.xor(x, U32.shrn(x, 13n)), 3266489909)

def mix.c(+x: U32) -> U32:
  U32.xor(x, U32.shrn(x, 16n))

def mix(+s: U32, j: U32) -> U32:
  mix.c(mix.b(mix.a(U32.add(s, U32.mul(U32.inc(j), 2654435761)))))

def rnd(s: U32, j: U32, n: U32) -> U32:
  U32.mod(U32.shrn(mix(s, j), 3n), n)

def one_of(s: U32, j: U32, n: U32) -> Bool:
  U32.is_eq(rnd(s, j, n), 0)

# Values and calls: the call of x has the value 3 x + 1. A call that the program has ends with 10
def ns() -> B.Names:
  B.Names{Nil{}, [B.Func{0, Nt.Fn.rt{0n}}]}

def word(+lo: U32, +hi: U32, tail: Bs()) -> Bs():
  Con{Sd.Byte.from_u32(lo), Con{Sd.Byte.from_u32(U32.shrn(lo, 8n)), Con{Sd.Byte.from_u32(U32.shrn(lo, 16n)), Con{Sd.Byte.from_u32(U32.shrn(lo, 24n)),
  Con{Sd.Byte.from_u32(hi), Con{Sd.Byte.from_u32(U32.shrn(hi, 8n)), Con{Sd.Byte.from_u32(U32.shrn(hi, 16n)), Con{Sd.Byte.from_u32(U32.shrn(hi, 24n)), tail}}}}}}}}

def num(v: U32) -> Bs():
  word(v, 8, Nil{})

def kid() -> Bs():
  word(0, 17, Nil{})

def call(x: U32) -> Bs():
  word(x, 8, word(0, 271, Nil{}))

def kid_call() -> Bs():
  word(0, 17, word(0, 271, Nil{}))

def one_byte(n: Nat) -> Bs():
  [Sd.Word.from_nat(8n, n)]

def is_real(x: U32) -> Bool:
  U32.is_eq(U32.and(x, 15), 10)

def fresh(s: U32, j: U32) -> U32:
  U32.add(U32.mul(rnd(s, j, 65536), 16), 10)

def value(x: U32) -> U32:
  U32.inc(U32.mul(x, 3))

def Offer.x(o: Pa.Offer) -> U32:
  match o:
    case Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.con{Fl.Val.u32{x}, Fl.Val.nil{}}, Con{0n, Nil{}}}: x
    case _: 0

def Val.is(v: Fl.Val, y: U32) -> Bool:
  match v:
    case Fl.Val.u32{x}: U32.is_eq(x, y)
    case _: False{}

def Bytes.are(a: Bs(), b: Bs()) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: Nat.is_eq(Word.to_nat(8n, x), Word.to_nat(8n, y)) && Bytes.are(xs, ys)
    case _ _: False{}

def Claim.ok(c: Ro.Claim) -> Bool:
  match c:
    case Ro.Claim.input{a}: Bytes.are(a, one_byte(1n))
    case Ro.Claim.same{a, b}: Bytes.are(a, b)
    case Ro.Claim.real{o}: is_real(Offer.x(o))
    case Ro.Claim.gives{o, v}: Val.is(v, value(Offer.x(o)))

def Claims.ok(cs: List<&2, Ro.Claim>) -> Bool:
  match cs:
    case Nil{}: True{}
    case Con{c, rest}: Claim.ok(c) && Claims.ok(rest)

# The rules for a message
# -----------------------

def Talk.if(ok: Bool, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match ok:
    case True{}: Some{t}
    case False{}: None{}

def Fork.ok(o: Maybe<&2, Pa.Offer>, ok: Bool, parent: Maybe<&2, U32>, k: U32, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match o t:
    case Some{+o} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Talk.if(ok && is_real(Offer.x(o)), Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, k, Ro.Open{parent, o}), work, rest, asked})
    case None{} _: None{}

def Ready.ok(o: Maybe<&2, Pa.Offer>, v: Maybe<&2, Fl.Val>, +k: U32, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match o v t:
    case Some{o} Some{v} Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Talk.if(Val.is(v, value(Offer.x(o))), Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})
    case _ _ _: None{}

def Note.ok(n: Ro.Note, main: Bool, +t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match n t:
    case Ro.Note.fork{+p, +k, at} Ro.Talk{_, sent, _, _, open, work, _, _}:
      Fork.ok(Ro.Item.offer(Ro.Table.get(~B.Item, sent, at)), Ro.Parent.is_ok(main, p, work) && Bool.not(Ro.Opens.have(open, k)), p, k, t)
    case Ro.Note.ready{+k, at} Ro.Talk{_, sent, _, _, _, work, _, _}:
      Ready.ok(Ro.Table.get(~Pa.Offer, work, k), Ro.Item.value(Ro.Table.get(~B.Item, sent, at)), k, t)
    case Ro.Note.none{+k} Ro.Talk{got, sent, lent, wait, open, +work, rest, asked}:
      Talk.if(Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, work, k)), Ro.Talk{got, sent, lent, wait, Ro.Opens.without(open, k), Ro.Table.del(~Pa.Offer, work, k), rest, asked})
    case Ro.Note.drop{+k} Ro.Talk{got, sent, lent, wait, +open, work, rest, asked}:
      Talk.if(Ro.Opens.have(open, k), Ro.Talk{got, sent, lent, wait, Ro.Table.del(~Ro.Open, open, k), work, rest, asked})

def Talks.then(t: Maybe<&2, Ro.Talk>, next: Ro.Talk -> Maybe<&2, Ro.Talk>) -> Maybe<&2, Ro.Talk>:
  match t:
    case Some{t}: next(t)
    case None{}: None{}

def Notes.ok(xs: List<&2, Ro.Note>, +main: Bool, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match xs:
    case Nil{}: Some{t}
    case Con{n, rest}: Talks.then(Note.ok(n, main, t), u => Notes.ok(rest, main, u))

def request(asked: List<&2, Bs()>) -> Bs():
  one_byte(Nat.add(50n, List.length(&2, Bs(), asked)))

def Last.ok(l: Ro.Last, q: Maybe<&2, Bs()>, main: Bool, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match l q t:
    case Ro.Last.go{} _ u: Some{u}
    case Ro.Last.ask{_} Some{+q} Ro.Talk{got, sent, lent, _, open, work, rest, +asked}:
      Talk.if(main && Bytes.are(q, request(asked)), Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, rest, List.append(&2, Bs(), asked, [q])})
    case Ro.Last.ask{_} None{} _: None{}
    case Ro.Last.wait{+ts} _ Ro.Talk{got, sent, lent, _, +open, work, rest, asked}:
      Talk.if(Ro.List.has_one(Ro.Waits.of(ts, open)) && Ro.Opens.have_all(ts, open), Ro.Talk{got, sent, lent, Ro.Wait.any{Ro.Waits.of(ts, open)}, open, work, rest, asked})

def Last.body(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, Bs()>, l: Ro.Last, x: X) -> Maybe<&2, Bs()>:
  match l:
    case Ro.Last.ask{Ro.Spot{a, n}}: read(x)(a)(n)
    case _: None{}

def Sent.ok(s: Maybe<&2, Ro.Sent>, t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match s t:
    case Some{Ro.Sent{sent, lent}} Ro.Talk{got, _, _, wait, open, work, rest, asked}: Some{Ro.Talk{got, sent, Nil{}, wait, open, work, rest, asked}}
    case None{} _: None{}

def Tell.ok(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, Bs()>, w: Ro.Tell, +main: Bool, +x: X, +t: Ro.Talk) -> Maybe<&2, Ro.Talk>:
  match w:
    case Ro.Tell{es, notes, +last}:
      Talks.then(Sent.ok(Ro.Entries.read(~X, ~read, es, ns(), x, Some{Ro.Talk.sent(t)}), t), u =>
        Talks.then(Notes.ok(notes, main, u), v => Last.ok(last, Last.body(~X, ~read, last, x), main, v)))

# A role
# ------

type Count is Data:
  Count{values: U32, locals: U32, submits: U32, cancels: U32}

# bad: what went wrong. mem: the blocks of its last message, by their address
type Toy is Data:
  Toy{main: Bool, seed: U32, n: U32, ends: U32, slots: U32, bad: U32, t: Ro.Talk, mem: Ro.Table(Bs()), c: Count}

def Toy.read(x: Toy, a: Nat, n: Nat) -> Maybe<&2, Bs()>:
  match x:
    case Toy{_, _, _, _, _, _, _, mem, _}: Ne.Body.read(Ro.Table.get(~Bs(), mem, U32.from_nat(a)), n)

type Gen is Data:
  Gen{t: Ro.Talk, es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>, mem: Ro.Table(Bs()), key: U32}

def Gen.talk(g: Gen) -> Ro.Talk:
  match g:
    case Gen{t, _, _, _, _}: t

def Gen.key(g: Gen) -> U32:
  match g:
    case Gen{_, _, _, _, key}: key

def Gen.or(m: Maybe<&2, Gen>, g: Gen) -> Gen:
  Maybe.default(&2, Gen, m, g)

def Gen.put(g: Gen, kids: L.Us(), +body: Bs()) -> Maybe<&2, Gen>:
  match g:
    case Gen{Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, es, xs, mem, +key}:
      +ks = kids
      Maybe.map(&2, Ro.Blocks(), Gen, b =>
        Gen{Ro.Talk{got, b, lent, wait, open, work, rest, asked}, Con{Ro.Entry.block{Ro.Spot{U32.to_nat(key), Ro.size(body)}, key, ks}, es}, xs, Ro.Table.put(~Bs(), mem, key, body), U32.inc(key)},
        Ro.Blocks.add(ns(), sent, key, ks, Some{body}))

def Gen.retire(g: Gen, +k: U32) -> Gen:
  match g:
    case Gen{Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, es, xs, mem, key}:
      Gen{Ro.Talk{got, Ro.Table.del(~B.Item, sent, k), lent, wait, open, work, rest, asked}, Con{Ro.Entry.retire{k}, es}, xs, mem, key}

def Gen.with(t: Maybe<&2, Ro.Talk>, n: Ro.Note, g: Gen) -> Maybe<&2, Gen>:
  match t g:
    case Some{t} Gen{_, es, xs, mem, key}: Some{Gen{t, es, Con{n, xs}, mem, key}}
    case None{} _: None{}

def Gen.note(+n: Ro.Note, main: Bool, +g: Gen) -> Maybe<&2, Gen>:
  Gen.with(Note.ok(n, main, Gen.talk(g)), n, g)

# n of the block that comes next
def Gen.last(n: U32 -> Ro.Note, main: Bool, +g: Gen) -> Maybe<&2, Gen>:
  Gen.note(n(U32.sub(Gen.key(g), 1)), main, g)

def Gen.then(m: Maybe<&2, Gen>, f: Gen -> Maybe<&2, Gen>) -> Maybe<&2, Gen>:
  match m:
    case Some{g}: f(g)
    case None{}: None{}

def pick(ks: L.Us(), n: U32) -> Maybe<&2, U32>:
  match ks:
    case Nil{}: None{}
    case Con{k, rest}: List.get(&2, U32, Con{k, rest}, U32.to_nat(n))

def pick.of(+ks: L.Us(), s: U32, j: U32) -> Maybe<&2, U32>:
  pick(ks, rnd(s, j, U32.max(1, U32.from_nat(List.length(&2, U32, ks)))))

def names(~A: Data, t: Ro.Table(A)) -> L.Us():
  match t:
    case Nil{}: Nil{}
    case Con{Ro.Row{k, _}, rest}: Con{k, names(~A, rest)}

def Talk.open(t: Ro.Talk) -> Ro.Table(Ro.Open):
  match t:
    case Ro.Talk{_, _, _, _, open, _, _, _}: open

def Talk.work(t: Ro.Talk) -> Ro.Table(Pa.Offer):
  match t:
    case Ro.Talk{_, _, _, _, _, work, _, _}: work

def Talk.has_rest(t: Ro.Talk) -> Bool:
  match t:
    case Ro.Talk{_, _, _, _, _, _, Nil{}, _}: False{}
    case _: True{}

# the block of a new call, with its value in a block of its own or not
def Gen.call(two: Bool, +x: U32, +g: Gen) -> Maybe<&2, Gen>:
  match two:
    case False{}: Gen.put(g, Nil{}, call(x))
    case True{}: Gen.then(Gen.put(g, Nil{}, num(x)), (+h) => Gen.put(h, [U32.sub(Gen.key(h), 1)], kid_call()))

def Gen.value(two: Bool, +v: U32, +g: Gen) -> Maybe<&2, Gen>:
  match two:
    case False{}: Gen.put(g, Nil{}, num(v))
    case True{}: Gen.then(Gen.put(g, Nil{}, num(v)), (+h) => Gen.put(h, [U32.sub(Gen.key(h), 1)], kid()))

def Gen.parent(main: Bool, s: U32, j: U32, g: Gen) -> Maybe<&2, U32>:
  match main:
    case True{}: None{}
    case False{}: pick.of(names(~Pa.Offer, Talk.work(Gen.talk(g))), s, j)

def Gen.fork(+main: Bool, +s: U32, +g: Gen) -> Maybe<&2, Gen>:
  +p = Gen.parent(main, s, 11, g)
  Gen.then(Gen.call(one_of(s, 12, 3), fresh(s, 13), g), h => Gen.last(at => Ro.Note.fork{p, rnd(s, 14, 16), at}, main, h))

# an old block once more
def Gen.again(+main: Bool, +s: U32, +g: Gen) -> Maybe<&2, Gen>:
  +k = rnd(s, 15, 64)
  Bool.pick(Maybe<&2, Gen>, U32.is_eq(U32.shrn(k, 4n), U32.shrn(Gen.key(g), 4n)), None{}, Gen.note(Ro.Note.fork{Gen.parent(main, s, 11, g), rnd(s, 14, 16), k}, main, g))

def Gen.ready.of(k: Maybe<&2, U32>, main: Bool, s: U32, +g: Gen) -> Maybe<&2, Gen>:
  match k:
    case None{}: None{}
    case Some{+k}:
      x = Maybe.default(&2, U32, Maybe.map(&2, Pa.Offer, U32, Offer.x, Ro.Table.get(~Pa.Offer, Talk.work(Gen.talk(g)), k)), 0)
      Gen.then(Gen.value(one_of(s, 16, 3), value(x), g), h => Gen.last(at => Ro.Note.ready{k, at}, main, h))

def Gen.on(k: Maybe<&2, U32>, f: U32 -> Ro.Note, main: Bool, g: Gen) -> Maybe<&2, Gen>:
  match k:
    case None{}: None{}
    case Some{k}: Gen.note(f(k), main, g)

def Gen.act(kind: Nat, +main: Bool, +s: U32, +g: Gen) -> Maybe<&2, Gen>:
  match kind:
    case 0n: Gen.fork(main, s, g)
    case 1n: Gen.fork(main, s, g)
    case 2n: Gen.fork(main, s, g)
    case 3n: Gen.again(main, s, g)
    case 4n: Gen.on(pick.of(names(~Ro.Open, Talk.open(Gen.talk(g))), s, 17), k => Ro.Note.drop{k}, main, g)
    case 5n: Gen.on(pick.of(names(~Pa.Offer, Talk.work(Gen.talk(g))), s, 18), k => Ro.Note.none{k}, main, g)
    case _: Gen.ready.of(pick.of(names(~Pa.Offer, Talk.work(Gen.talk(g))), s, 19), main, s, g)

def Gen.acts(n: Nat, +main: Bool, +quiet: Bool, +s: U32, +g: Gen) -> Gen:
  match n:
    case 0n: g
    case 1n+m:
      +z = mix(s, 77)
      Gen.acts(m, main, quiet, z, Gen.or(Gen.act(Bool.pick(Nat, quiet, 9n, U32.to_nat(rnd(z, 1, 10))), main, z, g), g))

def Gen.retires(n: Nat, +s: U32, +g: Gen) -> Gen:
  match n:
    case 0n: g
    case 1n+m: Gen.retires(m, mix(s, 5), Gen.retire(g, rnd(s, 6, 64)))

type Said2 is Data:
  Said2{g: Gen, w: Ro.Tell}

def Gen.end(+g: Gen, last: Ro.Last) -> Said2:
  match g:
    case Gen{t, es, xs, mem, key}: Said2{Gen{t, es, xs, mem, key}, Ro.Tell{List.reverse(&2, Ro.Entry, es), List.reverse(&2, Ro.Note, xs), last}}

def waits(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> L.Us():
  match a b:
    case Some{+a} Some{+b}: Bool.pick(L.Us(), U32.is_eq(a, b), [a], [a, b])
    case _ _: Nil{}

def Talk.asked(t: Ro.Talk) -> List<&2, Bs()>:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, asked}: asked

# the last word: 0, 1 a request, 2 to 5 a wait for some offers, 6 for any
def Gen.last_word(+k: U32, +s: U32, g: Gen) -> Said2:
  match g:
    case Gen{+t, es, xs, mem, +key}:
      +open = names(~Ro.Open, Talk.open(t))
      +q = request(Talk.asked(t))
      +is_ask = U32.is_lt(k, 2) && Talk.has_rest(t)
      +mem2 = Ro.Table.put(~Bs(), mem, 900, q)
      Gen.end(Gen{t, es, xs, mem2, key}, Bool.pick(Ro.Last, is_ask, Ro.Last.ask{Ro.Spot{900n, Ro.size(q)}},
        Bool.pick(Ro.Last, L.Us.are(open) && U32.is_lt(k, 6), Ro.Last.wait{waits(pick.of(open, s, 21), pick.of(open, s, 22))},
          Bool.pick(Ro.Last, L.Us.are(open) && U32.is_eq(k, 6), Ro.Last.wait{Nil{}}, Ro.Last.go{}))))

def Slices.fit(ss: List<&2, Ro.Slice<Bs()>>, +slots: U32) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{Ro.Slice{c, _, _}, rest}: U32.is_lt(c, slots) && Slices.fit(rest, slots)

def Row.fits(ss: Row(), +slots: U32) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{Ro.Say.submit{t, Ro.Handle{_, xs}}, rest}: U32.is_lt(t, slots) && Slices.fit(xs, slots) && Row.fits(rest, slots)
    case Con{Ro.Say.value{_, Ro.Handle{_, xs}}, rest}: Slices.fit(xs, slots) && Row.fits(rest, slots)
    case Con{_, rest}: Row.fits(rest, slots)

def Row.count(ss: Row(), c: Count) -> Count:
  match ss c:
    case Nil{} x: x
    case Con{Ro.Say.submit{_, _}, rest} Count{a, b, c, d}: Row.count(rest, Count{a, b, U32.inc(c), d})
    case Con{Ro.Say.value{_, _}, rest} Count{a, b, c, d}: Row.count(rest, Count{U32.inc(a), b, c, d})
    case Con{Ro.Say.local{_}, rest} Count{a, b, c, d}: Row.count(rest, Count{a, U32.inc(b), c, d})
    case Con{Ro.Say.cancel{_}, rest} Count{a, b, c, d}: Row.count(rest, Count{a, b, c, U32.inc(d)})
    case Con{_, rest} x: Row.count(rest, x)

def Toy.fail(x: Toy, bad: U32) -> Maybe<&2, H.Pulse<Toy>>:
  match x:
    case Toy{main, seed, n, ends, slots, _, t, mem, c}: Some{H.Pulse.end{Toy{main, seed, n, ends, slots, bad, t, mem, c}, Oc.Outcome.trap{}}}

def Toy.said.if(u: Maybe<&2, Ro.Talk>, x: Toy, w: Ro.Tell) -> Maybe<&2, H.Pulse<Toy>>:
  match u x:
    case Some{t} Toy{main, seed, n, ends, slots, bad, _, mem, c}: Some{H.Pulse.reply{Toy{main, seed, n, ends, slots, bad, t, mem, c}, Ro.Tell.bytes(w)}}
    case None{} y: Toy.fail(y, 9)

# judged once more as a whole
def Toy.said(d: Said2, x: Toy, main: Bool, t: Ro.Talk) -> Maybe<&2, H.Pulse<Toy>>:
  match d x:
    case Said2{Gen{_, _, _, mem, _}, +w} Toy{main2, seed, n, ends, slots, bad, t2, _, c}:
      +y: Toy = Toy{main2, seed, n, ends, slots, bad, t2, mem, c}
      Toy.said.if(Tell.ok(~Toy, ~Toy.read, w, main, y, t), y, w)

def Toy.over(is_over: Bool, +x: Toy, +t: Ro.Talk, +s: U32, +main: Bool, quiet: Bool) -> Maybe<&2, H.Pulse<Toy>>:
  match is_over:
    case True{}: Some{H.Pulse.end{x, Oc.Outcome.halt{Nil{}, one_byte(99n)}}}
    case False{}:
      g = Gen.retires(U32.to_nat(rnd(s, 2, 3)), s, Gen{t, Nil{}, Nil{}, Nil{}, U32.mul(16, rnd(s, 3, 4))})
      Toy.said(Gen.last_word(Bool.pick(U32, main, rnd(s, 4, 12), U32.add(2, rnd(s, 4, 12))), s, Gen.acts(U32.to_nat(rnd(s, 5, 7)), main, quiet, s, g)), x, main, t)

def Toy.heard(h: Maybe<&2, Ro.Heard>, ss: Row(), x: Toy) -> Maybe<&2, H.Pulse<Toy>>:
  match h x:
    case None{} y: Toy.fail(y, 2)
    case Some{Ro.Heard{+t, cs}} Toy{+main, +seed, +n, +ends, +slots, bad, _, mem, c}:
      +rs = ss
      +y: Toy = Toy{main, seed, U32.inc(n), ends, slots, bad, t, mem, Row.count(rs, c)}
      +s = mix(seed, n)
      Bool.pick(Unit -> Maybe<&2, H.Pulse<Toy>>, Claims.ok(cs),
        _ => Bool.pick(Unit -> Maybe<&2, H.Pulse<Toy>>, Row.fits(rs, slots),
          _ => Toy.over(U32.is_le(ends, n), y, t, s, main, False{}),
          _ => Toy.fail(y, 4))(Unit{}),
        _ => Toy.fail(y, 3))(Unit{})

def Toy.row(m: Maybe<&2, Row()>, +x: Toy) -> Maybe<&2, H.Pulse<Toy>>:
  match m x:
    case None{} y: Toy.fail(y, 1)
    case Some{+ss} Toy{main, _, _, _, _, _, t, _, _}: Toy.heard(Ro.Says.hear(ss, main, ns(), t), ss, x)

def Toy.drive(live: H.Live, mapped: Bool, f: Nat, x: Toy, bs: Bs()) -> Maybe<&2, H.Pulse<Toy>>:
  Toy.row(Rd.Says.all(bs), x)

# The outside
# -----------

def Two() -> Data:
  Ne.Both<Toy, Toy>

def Two.read(x: Two(), a: Nat, n: Nat) -> Maybe<&2, Bs()>:
  Ne.Both.read(~Toy, ~Toy, x, a, n)

def drive(x: Two(), ss: Row()) -> Maybe<&2, H.Pulse<Two()>>:
  Ne.Both.drive(~Toy, ~Toy, ~Toy.read, ~Toy.read, ~Toy.drive, ~Toy.drive, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, Ne.Live.none(), False{}, 9n, x, Ro.Says.bytes(ss))

type Line is Data:
  Line{t: Ro.Talk, rev: Row(), cell: U32}

def Line.talk(x: Line) -> Ro.Talk:
  match x:
    case Line{t, _, _}: t

def Line.with(h: Maybe<&2, Ro.Heard>, s: Ro.Say<Bs()>, more: U32, x: Line) -> Line:
  match h x:
    case Some{Ro.Heard{t, _}} Line{_, rev, cell}: Line{t, Con{s, rev}, U32.add(cell, more)}
    case None{} y: y

def Line.say(+x: Line, main: Bool, more: U32, +s: Ro.Say<Bs()>) -> Line:
  Line.with(Ro.Say.hear(s, main, ns(), Line.talk(x)), s, more, x)

def Line.cell(x: Line) -> U32:
  match x:
    case Line{_, _, cell}: cell

def handle(two: Bool, +cell: U32, +v: U32, is_call: Bool) -> Ro.Handle<Bs()>:
  match two is_call:
    case False{} True{}: Ro.Handle{cell, [Ro.Slice{cell, Nil{}, call(v)}]}
    case False{} False{}: Ro.Handle{cell, [Ro.Slice{cell, Nil{}, num(v)}]}
    case True{} True{}: Ro.Handle{U32.inc(cell), [Ro.Slice{cell, Nil{}, num(v)}, Ro.Slice{U32.inc(cell), [cell], kid_call()}]}
    case True{} False{}: Ro.Handle{U32.inc(cell), [Ro.Slice{cell, Nil{}, num(v)}, Ro.Slice{U32.inc(cell), [cell], kid()}]}

def Open.x(o: Maybe<&2, Ro.Open>) -> U32:
  match o:
    case Some{Ro.Open{_, o}}: Offer.x(o)
    case None{}: 0

def Line.answer(k: Maybe<&2, U32>, main: Bool, +s: U32, +x: Line) -> Line:
  match k:
    case None{}: x
    case Some{+k}:
      v = value(Open.x(Ro.Table.get(~Ro.Open, Talk.open(Line.talk(x)), k)))
      Line.say(x, main, 2, Bool.pick(Ro.Say<Bs()>, one_of(s, 31, 4), Ro.Say.local{k}, Ro.Say.value{k, handle(one_of(s, 32, 3), Line.cell(x), v, False{})}))

def Line.answers(n: Nat, +main: Bool, +s: U32, +x: Line) -> Line:
  match n:
    case 0n: x
    case 1n+m: Line.answers(m, main, mix(s, 33), Line.answer(pick.of(names(~Ro.Open, Talk.open(Line.talk(x))), s, 34), main, s, x))

def Line.submits(n: Nat, +main: Bool, +s: U32, +x: Line) -> Line:
  match n:
    case 0n: x
    case 1n+m: Line.submits(m, main, mix(s, 35), Line.say(x, main, 2, Ro.Say.submit{rnd(s, 36, 16), handle(one_of(s, 37, 3), Line.cell(x), fresh(s, 38), True{})}))

def Line.cancel(k: Maybe<&2, U32>, main: Bool, x: Line) -> Line:
  match k:
    case None{}: x
    case Some{k}: Line.say(x, main, 0, Ro.Say.cancel{k})

def Line.cancels(n: Nat, +main: Bool, +s: U32, +x: Line) -> Line:
  match n:
    case 0n: x
    case 1n+m: Line.cancels(m, main, mix(s, 39), Line.cancel(pick.of(names(~Pa.Offer, Talk.work(Line.talk(x))), s, 40), main, x))

def Line.user.of(t: Ro.Talk, +main: Bool, +x: Line) -> Line:
  match t:
    case Ro.Talk{_, _, _, Ro.Wait.begin{}, _, _, _, _}: Line.say(x, main, 0, Ro.Say.begin{one_byte(1n)})
    case Ro.Talk{_, _, _, Ro.Wait.response{}, _, _, Con{r, _}, _}: Line.say(x, main, 0, Ro.Say.response{r})
    case _: x

def Line.user(main: Bool, +x: Line) -> Line:
  Line.user.of(Line.talk(x), main, x)

def is_ready(h: Maybe<&2, Ro.Heard>) -> Bool:
  Maybe.is_some(&2, Ro.Heard, h)

# a pair that waits gets the answer to one of the offers
def Line.must.of(t: Ro.Talk, +main: Bool, +s: U32, +x: Line) -> Line:
  match t:
    case Ro.Talk{_, _, _, Ro.Wait.any{ts}, _, _, _, _}: Bool.pick(Line, is_ready(Ro.Talk.ready(Line.talk(x))), x, Line.answer(pick.of(ts, s, 41), main, s, x))
    case _: x

def Line.must(main: Bool, s: U32, +x: Line) -> Line:
  Line.must.of(Line.talk(x), main, s, x)

# evicted cells that no window uses now
def Line.evict(b: Bool, main: Bool, +s: U32, x: Line) -> Line:
  match b:
    case True{}: Line.say(x, main, 0, Ro.Say.evict{[rnd(s, 42, 64), rnd(s, 43, 64)]})
    case False{}: x

def Outer.row(+main: Bool, +quiet: Bool, +s: U32, +t: Ro.Talk) -> Line:
  +n = U32.to_nat(rnd(s, 44, 4))
  +all = List.length(&2, U32, names(~Ro.Open, Talk.open(t)))
  x = Line.evict(one_of(s, 45, 4), main, s, Line.user(main, Line{t, Nil{}, U32.mul(64, rnd(s, 46, 4))}))
  y = Line.submits(Bool.pick(Nat, quiet, 0n, U32.to_nat(rnd(s, 47, 3))), main, mix(s, 48), Line.answers(Bool.pick(Nat, quiet, all, n), main, mix(s, 49), x))
  Line.must(main, mix(s, 50), Line.cancels(Bool.pick(Nat, quiet || Bool.not(one_of(s, 51, 5)), 0n, 1n), main, mix(s, 52), y))

# The run
# -------

type End is Data:
  End{bad: U32, x: Two(), steps: U32, t: Ro.Talk}

def Trace.held(x: Ne.Held) -> Bs():
  match x:
    case Ne.Held{_, row}: row

def Trace.add(+who: U32, +bs: Bs(), tail: Bs()) -> Bs():
  +n = U32.from_nat(Ro.size(bs))
  Con{Sd.Byte.from_u32(who), Con{Sd.Byte.from_u32(n), Con{Sd.Byte.from_u32(U32.shrn(n, 8n)), List.append(&2, Word(8n), bs, tail)}}}

# after a step: the row of the outside, the rows of the steps that run, the message
def Trace.step(row: Bs(), x: Two(), bs: Bs(), tail: Bs()) -> Bs():
  match x:
    case Ne.Both{_, _, _, _, xa, xb, _}: Trace.add(0, row, Trace.add(1, Trace.held(xa), Trace.add(2, Trace.held(xb), Trace.add(3, bs, tail))))

def Traces.next(p: Maybe<&2, H.Pulse<Two()>>, row: Bs(), more: Two() -> Bs() -> Bs()) -> Bs():
  match p:
    case Some{H.Pulse.reply{+x, +bs}}: Trace.step(row, x, bs, more(x)(bs))
    case _: Trace.add(4, Nil{}, Nil{})

def Traces.then(t: Maybe<&2, Ro.Talk>, more: Ro.Talk -> Bs()) -> Bs():
  match t:
    case Some{t}: more(t)
    case None{}: Trace.add(5, Nil{}, Nil{})

def Traces.talk(w: Maybe<&2, Ro.Tell>, main: Bool, x: Two(), t: Ro.Talk, more: Ro.Talk -> Bs()) -> Bs():
  match w:
    case Some{w}: Traces.then(Tell.ok(~Two(), ~Two.read, w, main, x, t), more)
    case None{}: Trace.add(6, Nil{}, Nil{})

def Tree.n(~A: Data, t: L.Dict(A)) -> U32:
  U32.from_nat(List.length(&2, U32, Tr.Tree.keys(~A, t)))

def Two.is_last(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.halt{Nil{}, b}: Bytes.are(b, one_byte(99n))
    # a lost main
    case Oc.Outcome.no_result{}: True{}
    case _: False{}

def judged(u: Maybe<&2, Ro.Talk>, x: Two(), +t: Ro.Talk, steps: U32, more: Two() -> Ro.Talk -> End) -> End:
  match u:
    case Some{u}: more(x)(u)
    case None{}: End{12, x, steps, t}

def told(w: Maybe<&2, Ro.Tell>, +main: Bool, +x: Two(), +t: Ro.Talk, +steps: U32, more: Two() -> Ro.Talk -> End) -> End:
  match w:
    case Some{w}: judged(Tell.ok(~Two(), ~Two.read, w, main, x, t), x, t, steps, more)
    case None{}: End{11, x, steps, t}

def pulsed(p: Maybe<&2, H.Pulse<Two()>>, +x0: Two(), main: Bool, t: Ro.Talk, steps: U32, more: Two() -> Ro.Talk -> End) -> End:
  match p:
    case Some{H.Pulse.reply{x, bs}}: told(Rd.Tell.read(bs), main, x, t, steps, more)
    case Some{H.Pulse.end{x, o}}: End{Bool.pick(U32, main && Two.is_last(o), 0, 13), x, steps, t}
    case None{}: End{14, x0, steps, t}

def lined(h: Maybe<&2, Ro.Heard>, ss: Row(), main: Bool, +x: Two(), t: Ro.Talk, steps: U32, more: Two() -> Ro.Talk -> End) -> End:
  match h:
    case Some{Ro.Heard{t, _}}: pulsed(drive(x, ss), x, main, t, steps, more)
    case None{}: End{15, x, steps, t}

def Line.row(x: Line) -> Row():
  match x:
    case Line{_, rev, _}: List.reverse(&2, Ro.Say<Bs()>, rev)

def Traces.row(h: Maybe<&2, Ro.Heard>, +ss: Row(), +main: Bool, x: Two(), more: Two() -> Ro.Talk -> Bs()) -> Bs():
  match h:
    case Some{Ro.Heard{+t, _}}: Traces.next(drive(x, ss), Ro.Says.bytes(ss), (+y) => bs => Traces.talk(Rd.Tell.read(bs), main, y, t, u => more(y)(u)))
    case None{}: Trace.add(7, Nil{}, Nil{})

def trace(fuel: Nat, +main: Bool, +s: U32, +steps: U32, +left: U32, +x: Two(), +t: Ro.Talk) -> Bs():
  match fuel:
    case 0n: Nil{}
    case 1n+m:
      +line = Outer.row(main, U32.is_le(left, steps), mix(s, steps), t)
      Traces.row(Ro.Talk.ready(Line.talk(line)), Line.row(line), main, x, y => u => trace(m, main, s, U32.inc(steps), left, y, u))

# left: the steps with new calls
def go(fuel: Nat, +main: Bool, +s: U32, +steps: U32, +left: U32, +x: Two(), +t: Ro.Talk) -> End:
  match fuel:
    case 0n: End{Bool.pick(U32, main || L.Us.are(names(~Pa.Offer, Talk.work(t))), 20, 0), x, steps, t}
    case 1n+m:
      +line = Outer.row(main, U32.is_le(left, steps), mix(s, steps), t)
      Bool.pick(Unit -> End, U32.is_lt(U32.add(left, 40), steps) && Bool.not(main) && Bool.not(L.Us.are(names(~Pa.Offer, Talk.work(t)))),
        _ => End{0, x, steps, t},
        _ => lined(Ro.Talk.ready(Line.talk(line)), Line.row(line), main, x, t, steps, y => u => go(m, main, s, U32.inc(steps), left, y, u)))(Unit{})

# Its choices
# -----------

def who(n: Nat) -> L.Who:
  match n:
    case 0n: L.Who.one{}
    case 1n: L.Who.two{}
    case 2n: L.Who.two{}
    case _: L.Who.out{}

def places(n: Nat, +s: U32) -> List<&2, L.Who>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{who(U32.to_nat(rnd(s, 61, 4))), places(m, mix(s, 62))}

def evicts(n: Nat, +s: U32) -> List<&2, Ne.Evict>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Ne.Evict{who(U32.to_nat(rnd(s, 63, 4))), rnd(s, 64, 12)}, evicts(m, mix(s, 65))}

def choices(n: Nat, +s: U32) -> List<&2, Ne.Choice>:
  match n:
    case 0n: Nil{}
    case 1n+m:
      Con{Ne.Choice{who(U32.to_nat(rnd(s, 66, 3))), Ne.Live.none(), False{}, places(U32.to_nat(rnd(s, 67, 8)), mix(s, 68)), evicts(U32.to_nat(U32.sub(U32.max(rnd(s, 69, 6), 3), 3)), mix(s, 70)), one_of(s, 71, 150)},
        choices(m, mix(s, 72))}

def responses() -> List<&2, Bs()>:
  [one_byte(100n), one_byte(101n), one_byte(102n), one_byte(103n)]

def Toy.new(+main: Bool, +s: U32, slots: U32) -> Toy:
  Toy{main, s, 0, Bool.pick(U32, main, U32.add(3, rnd(s, 81, 20)), Bool.pick(U32, one_of(s, 82, 5), rnd(s, 83, 30), 100000)), slots, 0, Ro.Talk.new(main, responses()), Nil{}, Count{0, 0, 0, 0}}

def slots(+s: U32) -> U32:
  Bool.pick(U32, one_of(s, 84, 3), U32.add(1, rnd(s, 85, 12)), 4096)

def start(+main: Bool, +s: U32) -> Two():
  +k = slots(s)
  Ne.Both.new(~Toy, ~Toy, Toy.new(main, mix(s, 86), k), Toy.new(False{}, mix(s, 87), k), main, choices(U32.to_nat(rnd(s, 88, 80)), mix(s, 89)), U32.to_nat(U32.add(20, rnd(s, 90, 400))), k)

def b4(+n: U32, tail: Bs()) -> Bs():
  Con{Sd.Byte.from_u32(n), Con{Sd.Byte.from_u32(U32.shrn(n, 8n)), tail}}

def Count.put(c: Count, tail: Bs()) -> Bs():
  match c:
    case Count{a, b, c, d}: b4(a, b4(b, b4(c, b4(d, tail))))

def report(e: End) -> Bs():
  match e:
    case End{bad, Ne.Both{Toy{_, _, na, _, _, bad_a, _, _, ca}, Toy{_, _, nb, _, _, bad_b, _, _, cb}, +l, _, _, _, _}, steps, _}:
      b4(bad, b4(bad_a, b4(bad_b, b4(steps, b4(na, b4(nb, b4(Tree.n(~L.Call, L.Link.calls(l)), b4(Tree.n(~L.Shape, L.Link.shapes(l)), Count.put(ca, Count.put(cb, Nil{}))))))))))

def run(+main: Bool, +s: U32) -> Bs():
  report(go(600n, main, mix(s, 91), 0, U32.add(5, rnd(s, 92, 60)), start(main, s), Ro.Talk.new(main, responses())))

def run.trace(+main: Bool, +s: U32, n: Nat) -> Bs():
  trace(n, main, mix(s, 91), 0, U32.add(5, rnd(s, 92, 60)), start(main, s), Ro.Talk.new(main, responses()))

def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{m, Con{a, Con{b, Con{c, Con{n, _}}}}}: run.trace(U32.is_eq(Sd.Byte.to_u32(m), 0), mix(B.Bytes.word(a, b, c, m), 99), U32.to_nat(Sd.Byte.to_u32(n)))
    case Con{m, Con{a, Con{b, Con{c, _}}}}: run(U32.is_eq(Sd.Byte.to_u32(m), 0), mix(B.Bytes.word(a, b, c, m), 99))
    case _: Nil{}
