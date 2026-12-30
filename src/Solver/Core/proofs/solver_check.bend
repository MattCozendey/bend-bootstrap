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
import ./write.bend as Wp

# What the core says of a part
# ===========================
#
# What the letters of the core's reply for all defs of a book show.

def one_some(+b: Word(8n), h: {V.Byte.is_one(b) == True{} : Bool}) -> {b == Sd.Byte.from_u32(49) : Word(8n)}:
  Np.word.eq(8n, b, Sd.Byte.from_u32(49), h)

def Reads(-ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

def at_drop(n: Nat, bs: List<&2, Word(8n)>, -j: Nat) -> {L.Bytes.at(bs, Nat.add(n, j)) == L.Bytes.at(V.Bytes.drop(n, bs), j) : Maybe<&2, Word(8n)>}:
  match n bs:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+m Con{_, rest}: at_drop(m, rest, j)

# the reply to the question for all defs
def Reply(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  L.Reply.bytes(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first())))

# the core that got the book def by def is the one after the commands of the book
def sent_defs(ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>, -c: C.Core) -> {L.Core.after(Sl.Commands.defs(ds, cs), c) == L.Core.after(cs, V.Core.sent(ds, c)) : C.Core}:
  match ds:
    case Nil{}: {==}
    case Con{d, rest}: sent_defs(rest, Con{Con{Sd.Byte.from_u32(66), W.Write.def(d, W.Write.token(12, Nil{}))}, cs}, c)

# c stays a name here: a check must not run the core
def book_sent(n: Sl.Sizes, ds: List<&2, Bk.Def>, -c: C.Core) -> {L.Core.after(Sl.Commands.whole(n, ds), c) == V.Core.book(n, ds, c) : C.Core}:
  match n:
    case Sl.Sizes{x, y, z, w}: sent_defs(ds, Nil{}, L.Core.after( [ Con{Sd.Byte.from_u32(73), C.Bytes.four(x, C.Bytes.four(y, C.Bytes.four(z, C.Bytes.four(w, Nil{}))))}, Con{Sd.Byte.from_u32(66), W.Write.token(11, Nil{})} ], c))

def reply_letters(+n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> {V.Bytes.drop(12n, Reply(n, ds)) == V.Core.letters(n, ds) : List<&2, Word(8n)>}:
  Equal.cong(C.Core, List<&2, Word(8n)>, c => V.Bytes.drop(12n, L.Reply.bytes(C.Core.run(L.Command.ask(0, V.Defs.count(ds)), c))), L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()), V.Core.book(n, ds, C.Core.first()), book_sent(n, ds, C.Core.first()))

# bs is the reply, which stays a name here: a check must not run the core
def Is.reply(-bs: List<&2, Word(8n)>, n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> Data:
  {bs == Reply(n, ds) : List<&2, Word(8n)>}

# b is the letter at the index j
def Letter(+bs: List<&2, Word(8n)>, +j: Nat, +b: Word(8n)) -> Data:
  {L.Bytes.at(V.Bytes.drop(12n, bs), j) == Some{b} : Maybe<&2, Word(8n)>}

def letter(-n: Sl.Sizes, -ds: List<&2, Bk.Def>, +j: Nat, +bs: List<&2, Word(8n)>, -b: Word(8n), eb: Is.reply(bs, n, ds), said: Letter(bs, j, b)) -> {L.Bytes.at(Reply(n, ds), Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}:
  %eb : {L.Bytes.at(_, Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}
  Equal.trans(Maybe<&2, Word(8n)>, L.Bytes.at(bs, Nat.add(12n, j)), L.Bytes.at(V.Bytes.drop(12n, bs), j), Some{b}, at_drop(12n, bs, j), said)

def told_of(+n: Sl.Sizes, +ds: List<&2, Bk.Def>, +j: Nat, +bs: List<&2, Word(8n)>, -b: Word(8n), read: Reads(ds, Sl.Commands.whole(n, ds)), eb: Is.reply(bs, n, ds), fits: {V.Index.fits(j) == True{} : Bool}, said: Letter(bs, j, b)) -> Sl.Told<ds, j, b>:
  Sl.Told{
    Sl.Commands.whole(n, ds), 0, V.Defs.count(ds), j, read,
    K.eq.nat(j, U32.to_nat(U32.add(0, U32.from_nat(j))), fits), letter(n, ds, j, bs, b, eb, said)}

# Parts of a book
# ===============

def keep_if(a: Bool, b: Bool, -d: Bk.Def, -xs: List<&2, Bk.Def>, -ys: List<&2, Bk.Def>, eb: {a == b : Bool}, e: {xs == ys : List<&2, Bk.Def>}) -> {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(b, d, ys) : List<&2, Bk.Def>}:
  %eb : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(_, d, ys) : List<&2, Bk.Def>}
  %e : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(a, d, _) : List<&2, Bk.Def>}
  {==}

def is_marked(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

def marks_put(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) -> {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}: %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s)) == True{} : Bool}; Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}: Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Y.Marks.has(k, s), r, Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s), Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks_empty(+k: List<&2, Word(8n)>) -> {Y.Marks.has(k, Nm.Trie.empty{}) == False{} : Bool}:
  Np.to.get(Bool, m => {is_marked(m) == False{} : Bool}, k, Nm.Trie.empty{}, {==})

def marks(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Y.Marks.has(k, V.Marks.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}: marks_empty(k)
    case Con{+j, +rest}: marks_put(Sd.Name.is_eq(j, k), j, k, V.Marks.of(rest), Th.Names.has(rest, k), marks(rest, k), {==})

def part_keep(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> {Sh.Defs.part(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+k, T, v, o}, +rest}: keep_if(Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Sh.Defs.part(rest, V.Marks.of(ks)), D.Defs.keep(rest, ks), marks(ks, k), part_keep(rest, ks))

def or_then_l(a: Bool, -b: Unit -> Bool, h: {Y.Or.then(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}: h
    case False{}: {==}

def or_then_r(a: Bool, -b: Unit -> Bool, h: {Y.Or.then(a, b) == False{} : Bool}) -> {b(Unit{}) == False{} : Bool}:
  match a:
    case True{}: K.ft({b(Unit{}) == False{} : Bool}, h)
    case False{}: h

def or_then_no(a: Bool, -b: Unit -> Bool, ha: {a == False{} : Bool}, hb: {b(Unit{}) == False{} : Bool}) -> {Y.Or.then(a, b) == False{} : Bool}:
  match a:
    case True{}: K.ft({True{} == False{} : Bool}, ha)
    case False{}: hb

def or_then_cong(a: Bool, -b: Unit -> Bool, -c: Unit -> Bool, h: {b(Unit{}) == c(Unit{}) : Bool}) -> {Y.Or.then(a, b) == Y.Or.then(a, c) : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def and_then_l(a: Bool, -b: Unit -> Bool, h: {Y.And.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def and_then_r(a: Bool, -b: Unit -> Bool, h: {Y.And.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: K.ff({b(Unit{}) == True{} : Bool}, h)

def and_then_i(a: Bool, -b: Unit -> Bool, ha: {a == True{} : Bool}, hb: {b(Unit{}) == True{} : Bool}) -> {Y.And.then(a, b) == True{} : Bool}:
  match a:
    case True{}: hb
    case False{}: K.ff({False{} == True{} : Bool}, ha)

def meet_go_true(ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>) -> {Y.Names.meet.go(ks, True{}, s) == True{} : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def meet_go_l(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, h: {Y.Names.meet.go(ks, a, s) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}: Equal.trans(Bool, True{}, Y.Names.meet.go(ks, True{}, s), False{}, Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s), True{}, meet_go_true(ks, s)), h)
    case False{}: {==}

def meet_go_r(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, h: {Y.Names.meet.go(ks, a, s) == False{} : Bool}) -> {Y.Names.meet(ks, s) == False{} : Bool}:
  match a:
    case True{}: K.ft({Y.Names.meet(ks, s) == False{} : Bool}, Equal.trans(Bool, True{}, Y.Names.meet.go(ks, True{}, s), False{}, Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s), True{}, meet_go_true(ks, s)), h))
    case False{}: h

def meet_go_no(a: Bool, -ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, ha: {a == False{} : Bool}, hb: {Y.Names.meet(ks, s) == False{} : Bool}) -> {Y.Names.meet.go(ks, a, s) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Y.Names.meet.go(ks, _, s) == False{} : Bool}
  hb

def meet_go_cong(a: Bool, +ks: List<&2, List<&2, Word(8n)>>, -s1: Nm.Trie<Bool>, -s2: Nm.Trie<Bool>, h: {Y.Names.meet(ks, s1) == Y.Names.meet(ks, s2) : Bool}) -> {Y.Names.meet.go(ks, a, s1) == Y.Names.meet.go(ks, a, s2) : Bool}:
  match a:
    case True{}: Equal.trans(Bool, Y.Names.meet.go(ks, True{}, s1), True{}, Y.Names.meet.go(ks, True{}, s2), meet_go_true(ks, s1), Equal.sym(Bool, Y.Names.meet.go(ks, True{}, s2), True{}, meet_go_true(ks, s2)))
    case False{}: h

def in_go_false(ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>) -> {Y.Names.in.go(ks, False{}, s) == False{} : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def in_go_l(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, h: {Y.Names.in.go(ks, a, s) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Equal.trans(Bool, False{}, Y.Names.in.go(ks, False{}, s), True{}, Equal.sym(Bool, Y.Names.in.go(ks, False{}, s), False{}, in_go_false(ks, s)), h)

def in_go_r(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, h: {Y.Names.in.go(ks, a, s) == True{} : Bool}) -> {Y.Names.in(ks, s) == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: K.ff({Y.Names.in(ks, s) == True{} : Bool}, Equal.trans(Bool, False{}, Y.Names.in.go(ks, False{}, s), True{}, Equal.sym(Bool, Y.Names.in.go(ks, False{}, s), False{}, in_go_false(ks, s)), h))

def in_go_i(a: Bool, -ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, ha: {a == True{} : Bool}, hb: {Y.Names.in(ks, s) == True{} : Bool}) -> {Y.Names.in.go(ks, a, s) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Y.Names.in.go(ks, _, s) == True{} : Bool}
  hb

def closed_go_false(ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, -refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> {Y.Index.closed.go(ks, False{}, s, refs) == False{} : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{_, _}: {==}

def closed_go_l(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, -refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, h: {Y.Index.closed.go(ks, a, s, refs) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Equal.trans(Bool, False{}, Y.Index.closed.go(ks, False{}, s, refs), True{}, Equal.sym(Bool, Y.Index.closed.go(ks, False{}, s, refs), False{}, closed_go_false(ks, s, refs)), h)

def closed_go_r(a: Bool, ks: List<&2, List<&2, Word(8n)>>, -s: Nm.Trie<Bool>, -refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, h: {Y.Index.closed.go(ks, a, s, refs) == True{} : Bool}) -> {Y.Index.closed(ks, s, refs) == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: K.ff({Y.Index.closed(ks, s, refs) == True{} : Bool}, Equal.trans(Bool, False{}, Y.Index.closed.go(ks, False{}, s, refs), True{}, Equal.sym(Bool, Y.Index.closed.go(ks, False{}, s, refs), False{}, closed_go_false(ks, s, refs)), h))

