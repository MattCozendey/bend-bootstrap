import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../../impl.bend as S
import ../../../Theory/impl.bend as Th
import ../impl.bend as C
import ../laws.bend as L
import ../search.bend as Y
import ../write.bend as W
import ../solver.bend as V
import ./write.bend as Wp

# A book with no bad def is one that the core accepts
# ===================================================

type And<-A: Data, -B: Data> is Data:
  And{a: A, b: B}

def no_con(-G: Type, -A: Data, -x: A, -xs: List<&2, A>, h: {Con{x, xs} == Nil{} : List<&2, A>}) -> G:
  K.ft(G, Equal.cong(List<&2, A>, Bool, ys => Nat.is_gt(List.length(&2, A, ys), 0n), Con{x, xs}, Nil{}, h))

def put_nil(ok: Bool, -i: Nat, -b: Maybe<&2, Word(8n)>, -rest: List<&2, Y.Bad>, h: {V.Bad.put(ok, i, b, rest) == Nil{} : List<&2, Y.Bad>}) ->
  And<{ok == True{} : Bool}, {rest == Nil{} : List<&2, Y.Bad>}>:
  match ok:
    case True{}:
      And{{==}, h}
    case False{}:
      no_con(And<{False{} == True{} : Bool}, {rest == Nil{} : List<&2, Y.Bad>}>, Y.Bad, Y.Bad{i, b}, rest, h)

# the byte of the reply is a 1, and the next one is asked of the core that it leaves
type Step<-r: C.Reply, -i: Nat, -rest: C.Core -> List<&2, Y.Bad>> is Data:
  Step{
    one: {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(r), 12n)) == True{} : Bool}, fits: {V.Index.fits(i) == True{} : Bool},
    more: {rest(L.Reply.core(r)) == Nil{} : List<&2, Y.Bad>}}

def step_and(-bs: List<&2, Word(8n)>, -c: C.Core, +i: Nat, -rest: C.Core -> List<&2, Y.Bad>, +one: Bool, eo: {V.Byte.is_one(L.Bytes.at(bs, 12n)) == one : Bool},
  p: And<{Bool.and(one, V.Index.fits(i)) == True{} : Bool}, {rest(c) == Nil{} : List<&2, Y.Bad>}>) -> Step<C.Reply{bs, c}, i, rest>:
  match p:
    case And{+a, b}:
      Step{
        Equal.trans(Bool, V.Byte.is_one(L.Bytes.at(bs, 12n)), one, True{}, eo, K.and.l(one, V.Index.fits(i), a)),
        K.and.r(one, V.Index.fits(i), a), b}

def next_nil(r: C.Reply, +i: Nat, -rest: C.Core -> List<&2, Y.Bad>, h: {V.Check.next(r, i, rest) == Nil{} : List<&2, Y.Bad>}) -> Step<r, i, rest>:
  match r:
    case C.Reply{+bs, c}:
      step_and(bs, c, i, rest, V.Byte.is_one(L.Bytes.at(bs, 12n)), {==},
        put_nil(Bool.and(V.Byte.is_one(L.Bytes.at(bs, 12n)), V.Index.fits(i)), i, L.Bytes.at(bs, 12n), rest(c), h))

def one_some(b: Maybe<&2, Word(8n)>, h: {V.Byte.is_one(b) == True{} : Bool}) -> {b == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case Some{x}:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, y => Some{y}, x, Sd.Byte.from_u32(49), Np.word.eq(8n, x, Sd.Byte.from_u32(49), h))

# One more command
# ----------------

def after_snoc(cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core) ->
  {L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), c) == L.Reply.core(C.Core.run(x, L.Core.after(cs, c))) : C.Core}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      after_snoc(rest, x, L.Reply.core(C.Core.run(y, c)))

def book_snoc(cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, -bs: List<&2, Word(8n)>) ->
  {L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), bs) == L.Commands.book(cs, bs) : List<&2, Word(8n)>}:
  match cs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      book_snoc(rest, from, count, L.Command.book(y, bs))

def Reads(-ds: List<&2, Bk.Def>, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

def reads_snoc(-ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>, -from: U32, -count: U32, h: Reads(ds, cs)) ->
  Reads(ds, List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)])):
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(List.append(&2, List<&2, Word(8n)>, cs, [L.Command.ask(from, count)]), Nil{}), L.Commands.book(cs, Nil{}), book_snoc(cs, from, count, Nil{})) :
    {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  h

# All defs
# --------

def Ask(+i: Nat) -> List<&2, Word(8n)>:
  L.Command.ask(U32.from_nat(i), 1)

def founds_step(-ds: List<&2, Bk.Def>, p: Nat, +i: Nat, h: L.Founds(ds, Nat.add(p, 1n+i))) -> L.Founds(ds, 1n+Nat.add(p, i)):
  %K.add.succ(p, i) : L.Founds(ds, _)
  h

# the core after the commands cs, which stays a name here: a check must not run it
def Is.after(-c: C.Core, -cs: List<&2, List<&2, Word(8n)>>) -> Data:
  {c == L.Core.after(cs, C.Core.first()) : C.Core}

def after_next(+cs: List<&2, List<&2, Word(8n)>>, -x: List<&2, Word(8n)>, -c: C.Core, ec: Is.after(c, cs)) ->
  Is.after(L.Reply.core(C.Core.run(x, c)), List.append(&2, List<&2, Word(8n)>, cs, [x])):
  Equal.trans(C.Core, L.Reply.core(C.Core.run(x, c)), L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))),
    L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
    Equal.cong(C.Core, C.Core, d => L.Reply.core(C.Core.run(x, d)), c, L.Core.after(cs, C.Core.first()), ec),
    Equal.sym(C.Core, L.Core.after(List.append(&2, List<&2, Word(8n)>, cs, [x]), C.Core.first()),
      L.Reply.core(C.Core.run(x, L.Core.after(cs, C.Core.first()))), after_snoc(cs, x, C.Core.first())))

def one_at(+i: Nat, d: C.Core, -c: C.Core, ec: {c == d : C.Core}, one: {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n)) == True{} : Bool}) ->
  {L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), d)), 12n) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  one_some(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), d)), 12n),
    (%ec : {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), _)), 12n)) == True{} : Bool}
    one))

def next_at(+i: Nat, d: C.Core, -c: C.Core, +ec: {c == d : C.Core}, -rest: C.Core -> List<&2, Y.Bad>,
  h: {V.Check.next(C.Core.run(Ask(i), c), i, rest) == Nil{} : List<&2, Y.Bad>}) -> Step<C.Core.run(Ask(i), c), i, rest>:
  %Equal.sym(C.Core, c, d, ec) : Step<C.Core.run(Ask(i), _), i, rest>
  next_nil(C.Core.run(Ask(i), d), i, rest,
    (%ec : {V.Check.next(C.Core.run(Ask(i), _), i, rest) == Nil{} : List<&2, Y.Bad>}
    h))

def found_of(-ds: List<&2, Bk.Def>, +i: Nat, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, ec: Is.after(c, cs), read: Reads(ds, cs),
  fits: {V.Index.fits(i) == True{} : Bool}, one: {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ask(i), c)), 12n)) == True{} : Bool}) -> L.Found<ds, i>:
  L.Found{
    cs, U32.from_nat(i), 1, 0n, read, K.eq.nat(i, U32.to_nat(U32.add(U32.from_nat(i), U32.from_nat(0n))), fits),
    one_at(i, L.Core.after(cs, C.Core.first()), c, ec, one)}

def go_founds.step(-ds: List<&2, Bk.Def>, p: Nat, +i: Nat, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, +ec: Is.after(c, cs), +read: Reads(ds, cs), fs: L.Founds(ds, i),
  s: Step<C.Core.run(Ask(i), c), i, d => V.Check.go(p, 1n+i, d)>,
  go: @-core: C.Core -> @cs2: List<&2, List<&2, Word(8n)>> -> Is.after(core, cs2) -> Reads(ds, cs2) -> L.Founds(ds, 1n+i) ->
    {V.Check.go(p, 1n+i, core) == Nil{} : List<&2, Y.Bad>} -> L.Founds(ds, Nat.add(p, 1n+i))) -> L.Founds(ds, 1n+Nat.add(p, i)):
  match s:
    case Step{one, fits, more}:
      founds_step(ds, p, i, go(
        L.Reply.core(C.Core.run(Ask(i), c)), List.append(&2, List<&2, Word(8n)>, cs, [Ask(i)]), after_next(cs, Ask(i), c, ec),
        reads_snoc(ds, cs, U32.from_nat(i), 1, read), Tuple{found_of(ds, i, cs, c, ec, read, fits, one), fs}, more))

def go_founds(n: Nat, +i: Nat, -ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>, -c: C.Core, +ec: Is.after(c, cs), +read: Reads(ds, cs), fs: L.Founds(ds, i),
  h: {V.Check.go(n, i, c) == Nil{} : List<&2, Y.Bad>}) -> L.Founds(ds, Nat.add(n, i)):
  match n:
    case 0n:
      fs
    case 1n+(+p):
      go_founds.step(
        ds, p, i, cs, c, ec, read, fs, next_at(i, L.Core.after(cs, C.Core.first()), c, ec, d => V.Check.go(p, 1n+i, d), h),
        core => cs2 => ec2 => read2 => fs2 => h2 => go_founds(p, 1n+i, ds, cs2, core, ec2, read2, fs2, h2))

def size_book(big: Bool, -bs: List<&2, Word(8n)>) -> {L.Command.book(V.Size.command(big), bs) == Nil{} : List<&2, Word(8n)>}:
  match big:
    case True{}:
      {==}
    case False{}:
      {==}

def commands_book(+bs: List<&2, Word(8n)>) -> {L.Commands.book(V.Book.commands(bs), Nil{}) == bs : List<&2, Word(8n)>}:
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), xs, bs),
    L.Command.book(V.Size.command(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216)), Nil{}), Nil{},
    size_book(U32.is_gt(U32.from_nat(List.length(&2, Word(8n), bs)), 16777216), Nil{}))

def commands_read(+ds: List<&2, Bk.Def>) -> Reads(ds, V.Book.commands(W.Write.book(ds))):
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(V.Book.commands(W.Write.book(ds)), Nil{}), W.Write.book(ds), commands_book(W.Write.book(ds))) :
    {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  Wp.read_write(ds)

def accepted(+ds: List<&2, Bk.Def>, h: {V.Check.book(ds) == Nil{} : List<&2, Y.Bad>}) -> L.Founds(ds, List.length(&2, Bk.Def, ds)):
  %K.add.zero(List.length(&2, Bk.Def, ds)) : L.Founds(ds, _)
  go_founds(List.length(&2, Bk.Def, ds), 0n, ds, V.Book.commands(W.Write.book(ds)),
    L.Core.after(V.Book.commands(W.Write.book(ds)), C.Core.first()), {==}, commands_read(ds), Unit{}, h)

# Parts of a book
# ===============

def keep_if(a: Bool, b: Bool, -d: Bk.Def, -xs: List<&2, Bk.Def>, -ys: List<&2, Bk.Def>, eb: {a == b : Bool}, e: {xs == ys : List<&2, Bk.Def>}) ->
  {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(b, d, ys) : List<&2, Bk.Def>}:
  %eb : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(_, d, ys) : List<&2, Bk.Def>}
  %e : {D.Defs.keep.if(a, d, xs) == D.Defs.keep.if(a, d, _) : List<&2, Bk.Def>}
  {==}

def is_marked(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

def marks_put(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +s: Nm.Trie<Bool>, -r: Bool, ih: {Y.Marks.has(k, s) == r : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, Nm.Trie.set(Bool, j, Some{True{}}, s)) == True{} : Bool}
      Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, Some{True{}}, s)), Some{True{}}, Np.get.same(Bool, j, Some{True{}}, s))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Y.Marks.has(k, s), r,
        Equal.cong(Maybe<&2, Bool>, Bool, m => is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, Some{True{}}, s)), Nm.Trie.get(Bool, k, s),
          Np.get.other(Bool, k, j, Some{True{}}, s, Np.name.sym(j, k, e))), ih)

def marks_empty(+k: List<&2, Word(8n)>) -> {Y.Marks.has(k, Nm.Trie.empty{}) == False{} : Bool}:
  Np.to.get(Bool, m => {is_marked(m) == False{} : Bool}, k, Nm.Trie.empty{}, {==})

def marks(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Y.Marks.has(k, V.Marks.of(ks)) == Th.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      marks_empty(k)
    case Con{+j, +rest}:
      marks_put(Sd.Name.is_eq(j, k), j, k, V.Marks.of(rest), Th.Names.has(rest, k), marks(rest, k), {==})

def part_keep(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> {V.Defs.part(ds, V.Marks.of(ks)) == D.Defs.keep(ds, ks) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +rest}:
      keep_if(Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Bk.Def{k, T, v, o}, V.Defs.part(rest, V.Marks.of(ks)), D.Defs.keep(rest, ks), marks(ks, k), part_keep(rest, ks))
