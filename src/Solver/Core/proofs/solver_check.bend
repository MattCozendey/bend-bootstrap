import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../../../Theory/impl.bend as Th
import ../impl.bend as C
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../write.bend as W
import ../solver.bend as V
import ../shelf.bend as Sh
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# What the core says of a part
# ===========================
#
# What the letters of the core's reply for all defs of a book show.

def one_some(+b: Word(8n), h: Bo.True(V.Byte.is_one(b))) -> {b == Sd.Byte.from_u32(49) :
  Word(8n)}: Np.word.eq(8n, b, Sd.Byte.from_u32(49), h)

def Reads(-ds: Ctx.Defs(), -cs: Ctx.Names()) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<Ctx.Defs()>}

def at_drop(n: Nat, bs: Ctx.Name(), -j: Nat) -> {L.Bytes.at(bs, Nat.add(n, j)) == L.Bytes.at(V.Bytes.drop(n, bs), j) : Maybe<&2, Word(8n)>}:
  match n bs:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+m Con{_, rest}: at_drop(m, rest, j)

# the reply to the question for all defs
def Reply(n: Sl.Sizes, +ds: Ctx.Defs()) -> Ctx.Name():
  L.Reply.bytes(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

# the core that got the book def by def is the one after the commands of the book
def sent_defs(ds: Ctx.Defs(), -cs: Ctx.Names(), -c: C.Core) -> {L.Core.after(Sl.Commands.defs(ds, cs), c) == L.Core.after(cs, V.Core.sent(ds, c)) : C.Core}:
  match ds:
    case Nil{}: {==}
    case Con{d, rest}: sent_defs(rest, Con{Con{Sd.Byte.from_u32(66), W.Write.def(d, W.Write.token(12, Nil{}))}, cs}, c)

# c stays a name here: a check must not run the core
def book_sent(n: Sl.Sizes, ds: Ctx.Defs(), -c: C.Core) -> {L.Core.after(Sl.Commands.whole(n, ds), c) == V.Core.book(n, ds, c) : C.Core}:
  match n:
    case Sl.Sizes{x, y, z, w}: sent_defs(ds, Nil{}, L.Core.after( [ Con{Sd.Byte.from_u32(73), C.Bytes.four(x, C.Bytes.four(y, C.Bytes.four(z, C.Bytes.four(w, Nil{}))))}, Con{Sd.Byte.from_u32(66), W.Write.token(11, Nil{})} ], c))

def reply_letters(+n: Sl.Sizes, +ds: Ctx.Defs()) -> {V.Bytes.drop(12n, Reply(n, ds)) == V.Core.letters(n, ds) :
  Ctx.Name()}: Equal.cong(C.Core, Ctx.Name(), c => V.Bytes.drop(12n, L.Reply.bytes(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), c))), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()), V.Core.book(n, ds, C.Core.first()), book_sent(n, ds, C.Core.first()))

# bs is the reply, which stays a name here: a check must not run the core
def Is.reply(-bs: Ctx.Name(), n: Sl.Sizes, +ds: Ctx.Defs()) -> Data:
  {bs == Reply(n, ds) : Ctx.Name()}

# b is the letter at the index j
def Letter(+bs: Ctx.Name(), +j: Nat, +b: Word(8n)) -> Data:
  {L.Bytes.at(V.Bytes.drop(12n, bs), j) == Some{b} : Maybe<&2, Word(8n)>}

def letter(-n: Sl.Sizes, -ds: Ctx.Defs(), +j: Nat, +bs: Ctx.Name(), -b: Word(8n), eb: Is.reply(bs, n, ds), said: Letter(bs, j, b)) -> {L.Bytes.at(Reply(n, ds), Nat.add(12n, j)) == Some{b} :
  Maybe<&2, Word(8n)>}: %eb : {L.Bytes.at(_, Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}; Equal.trans(Maybe<&2, Word(8n)>, L.Bytes.at(bs, Nat.add(12n, j)), L.Bytes.at(V.Bytes.drop(12n, bs), j), Some{b}, at_drop(12n, bs, j), said)

def told_of(+n: Sl.Sizes, +ds: Ctx.Defs(), +j: Nat, +bs: Ctx.Name(), -b: Word(8n), read: Reads(ds, Sl.Commands.whole(n, ds)), eb: Is.reply(bs, n, ds), fits: Bo.True(V.Index.fits(j)), said: Letter(bs, j, b)) -> Sl.Told<ds, j, b>:
  Sl.Told{Sl.Commands.whole(n, ds), 0, V.Defs.count(ds), j, read, K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), fits), letter(n, ds, j, bs, b, eb, said)}

# Parts of a book
# ===============

def keep_if(a: Bool, b: Bool, -d: Bk.Def, -xs: Ctx.Defs(), -ys: Ctx.Defs(), eb: {a == b : Bool}, e: {xs == ys : Ctx.Defs()}) -> {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(b, d, ys) :
  Ctx.Defs()}: %eb : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(_, d, ys) : Ctx.Defs()}; %e : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(a, d, _) : Ctx.Defs()}; {==}

def is_marked(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

def marks_put(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +s: Ctx.Marks(), -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) -> {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}: %Np.name.eq(j, k, e) : Bo.True(Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s))); Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}: Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Y.Marks.has(k, s), r, Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s), Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks_empty(+k: Ctx.Name()) -> {Y.Marks.has(k, Nm.Trie.empty{}) == False{} :
  Bool}: Np.to.get(Bool, m => Bo.False(is_marked(m)), k, Nm.Trie.empty{}, {==})

def marks(ks: Ctx.Names(), +k: Ctx.Name()) -> {Y.Marks.has(k, V.Marks.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}: marks_empty(k)
    case Con{+j, +rest}: marks_put(Sd.Name.is_eq(j, k), j, k, V.Marks.of(rest), Th.Names.has(rest, k), marks(rest, k), {==})

def part_keep(ds: Ctx.Defs(), +ks: Ctx.Names()) -> {Sh.Defs.part(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : Ctx.Defs()}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, T, v, o}, +rest}: keep_if(Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Sh.Defs.part(rest, V.Marks.of(ks)), D.Defs.keep(rest, ks), marks(ks, k), part_keep(rest, ks))

def meet_go_true(ks: Ctx.Names(), -s: Ctx.Marks()) -> Bo.True(Y.Names.meet.go(ks, True{}, s)):
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def meet_go_l(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), h: Bo.False(Y.Names.meet.go(ks, a, s))) -> Bo.False(a):
  match a:
    case True{}: Equal.trans(Bool, True{}, Y.Names.meet.go(ks, True{}, s), False{}, Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s), True{}, meet_go_true(ks, s)), h)
    case False{}: {==}

def meet_go_r(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), h: Bo.False(Y.Names.meet.go(ks, a, s))) -> Bo.False(Y.Names.meet(ks, s)):
  match a:
    case True{}: K.ft(Bo.False(Y.Names.meet(ks, s)), Equal.trans(Bool, True{}, Y.Names.meet.go(ks, True{}, s), False{}, Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s), True{}, meet_go_true(ks, s)), h))
    case False{}: h

def meet_go_no(a: Bool, -ks: Ctx.Names(), -s: Ctx.Marks(), ha: Bo.False(a), hb: Bo.False(Y.Names.meet(ks, s))) -> {Y.Names.meet.go(ks, a, s) == False{} :
  Bool}: %Equal.sym(Bool, a, False{}, ha) : Bo.False(Y.Names.meet.go(ks, _, s)); hb

def meet_go_cong(a: Bool, +ks: Ctx.Names(), -s1: Ctx.Marks(), -s2: Ctx.Marks(), h: {Y.Names.meet(ks, s1) == Y.Names.meet(ks, s2) : Bool}) -> {Y.Names.meet.go(ks, a, s1) == Y.Names.meet.go(ks, a, s2) : Bool}:
  match a:
    case True{}: Equal.trans(Bool, Y.Names.meet.go(ks, True{}, s1), True{}, Y.Names.meet.go(ks, True{}, s2), meet_go_true(ks, s1), Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s2), True{}, meet_go_true(ks, s2)))
    case False{}: h

def in_go_false(ks: Ctx.Names(), -s: Ctx.Marks()) -> Bo.False(Y.Names.in.go(ks, False{}, s)):
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def in_go_l(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), h: Bo.True(Y.Names.in.go(ks, a, s))) -> Bo.True(a):
  match a:
    case True{}: {==}
    case False{}: Equal.trans(Bool, False{}, Y.Names.in.go(ks, False{}, s), True{}, Equal.sym(Bool, Y.Names.in.go(ks, False{}, s), False{}, in_go_false(ks, s)), h)

def in_go_r(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), h: Bo.True(Y.Names.in.go(ks, a, s))) -> Bo.True(Y.Names.in(ks, s)):
  match a:
    case True{}: h
    case False{}: K.ff(Bo.True(Y.Names.in(ks, s)), Equal.trans(Bool, False{}, Y.Names.in.go(ks, False{}, s), True{}, Equal.sym(Bool, Y.Names.in.go(ks, False{}, s), False{}, in_go_false(ks, s)), h))

def in_go_i(a: Bool, -ks: Ctx.Names(), -s: Ctx.Marks(), ha: Bo.True(a), hb: Bo.True(Y.Names.in(ks, s))) -> {Y.Names.in.go(ks, a, s) == True{} :
  Bool}: %Equal.sym(Bool, a, True{}, ha) : Bo.True(Y.Names.in.go(ks, _, s)); hb

def closed_go_false(ks: Ctx.Names(), -s: Ctx.Marks(), -refs: Nm.Trie<Ctx.Names()>) -> Bo.False(Y.Index.closed.go(ks, False{}, s, refs)):
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def closed_go_l(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), -refs: Nm.Trie<Ctx.Names()>, h: Bo.True(Y.Index.closed.go(ks, a, s, refs))) -> Bo.True(a):
  match a:
    case True{}: {==}
    case False{}: Equal.trans(Bool, False{}, Y.Index.closed.go(ks, False{}, s, refs), True{}, Equal.sym(Bool, Y.Index.closed.go(ks, False{}, s, refs), False{}, closed_go_false(ks, s, refs)), h)

def closed_go_r(a: Bool, ks: Ctx.Names(), -s: Ctx.Marks(), -refs: Nm.Trie<Ctx.Names()>, h: Bo.True(Y.Index.closed.go(ks, a, s, refs))) -> Bo.True(Y.Index.closed(ks, s, refs)):
  match a:
    case True{}: h
    case False{}: K.ff(Bo.True(Y.Index.closed(ks, s, refs)), Equal.trans(Bool, False{}, Y.Index.closed.go(ks, False{}, s, refs), True{}, Equal.sym(Bool, Y.Index.closed.go(ks, False{}, s, refs), False{}, closed_go_false(ks, s, refs)), h))
