import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/access.bend as A
import ./read_letter.bend as Rl
import ../impl.bend as C
import ../laws.bend as La
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../../Terms/proofs/subst.bend as Ts
import ./state.bend as St
import ./impl.bend as I
import ./top_ask.bend as As
import ./top_core.bend as Co
import ./top_four.bend as Fo
import ./top_law.bend as Tl
import ./solver_check.bend as Ck
import ./solver_whole.bend as Wh

# The core gives a letter for each def that is asked
# ==================================================

def Bytes() -> Data:
  List<&2, Word(8n)>

def Defs() -> Data:
  List<&2, Bk.Def>

type Long<-bs: Bytes(), -r: C.Reply, -m: Nat> is Data:
  Long{l: Bytes(), -c: C.Core, e: {r == C.Reply{l, c} : C.Reply}, k: As.Asking<bs, c>, el: {List.length(&2, Word(8n), l) == m : Nat}}

def long_put(-bs: Bytes(), +i: U32, +p: Nat, -j: U32, -m: Nat, -t: C.Tell, +l: Bytes(), a: As.Asked<bs, t, j>,
  f: @b: U32 -> @-c: C.Core -> As.Asking<bs, c> -> Long<bs, C.Core.check(p, i, C.Reply{Con{Sd.Byte.from_u32(b), l}, c}), m>) -> Long<bs, C.Core.check(p, i, C.Reply.put(t, l)), m>:
  match a:
    case As.Asked{+b, c, e, k, _}:
      %Equal.sym(C.Tell, t, C.Tell{b, c}, e) : Long<bs, C.Core.check(p, i, C.Reply.put(_, l)), m>
      f(b, c, k)

def long_all(n: Nat, -bs: Bytes(), +i: U32, +l: Bytes(), -c: C.Core, k: As.Asking<bs, c>) -> Long<bs, C.Core.check(n, i, C.Reply{l, c}), Nat.add(n, List.length(&2, Word(8n), l))>:
  match n:
    case 0n:
      Long{l, c, {==}, k, {==}}
    case 1n++p:
      %K.add.succ(p, List.length(&2, Word(8n), l)) : Long<bs, C.Core.check(1n+p, i, C.Reply{l, c}), _>
      long_put(bs, i, p, U32.add(i, U.U(p)), Nat.add(p, 1n+List.length(&2, Word(8n), l)), C.Core.one(c, U32.add(i, U.U(p))), l, As.ask_one(bs, c, k, U32.add(i, U.U(p))),
        b => c2 => k2 => long_all(p, bs, i, Con{Sd.Byte.from_u32(b), l}, c2, k2))

# the letters of a reply start at its byte 12
def end_drop(-l: Bytes(), -c: C.Core, h: As.Shape<c>) -> {V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, c))) == l : Bytes()}:
  match h:
    case As.Shape{r, us, room, known, whole, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{r, us, room, known, whole, steps, most, reads}, e) : {V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, _))) == l : Bytes()}
      {==}

def long_end(-bs: Bytes(), -r: C.Reply, -m: Nat, a: Long<bs, r, m>) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(r)))) == m : Nat}:
  match a:
    case Long{+l, c, e, k, el}:
      %Equal.sym(C.Reply, r, C.Reply{l, c}, e) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.end(_)))) == m : Nat}
      %Equal.sym(Bytes(), V.Bytes.drop(12n, La.Reply.bytes(C.Reply.stats(l, c))), l, end_drop(l, c, As.shape(bs, c, k))) : {List.length(&2, Word(8n), _) == m : Nat}
      el

# the reply to the question for n defs from the index from on
def Said(from: U32, n: U32, c: C.Core) -> C.Reply:
  C.Reply.end(C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.freeze(c)}))

def ask_is(+from: U32, +n: U32, -c: C.Core) -> {C.Core.run(La.Command.ask(from, n), c) == Said(from, n, c) : C.Reply}:
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(from, C.Bytes.four(n, Nil{}))), C.Num{from, C.Bytes.four(n, Nil{})}, Fo.next_four(from, C.Bytes.four(n, Nil{}))) : {C.Core.ask(c, _) == Said(from, n, c) : C.Reply}
  %Equal.sym(C.Num, C.Num.next(C.Bytes.four(n, Nil{})), C.Num{n, Nil{}}, Fo.next_four(n, Nil{})) : {C.Core.ask.count(c, from, _) == Said(from, n, c) : C.Reply}
  {==}

# the core after the commands, whatever they are, gives n letters when it is asked for n defs
def ask_letters(+cs: List<&2, Bytes()>, +n: U32) -> {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first()))))) == U32.to_nat(n) : Nat}:
  %Equal.sym(C.Reply, C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first())), Said(0, n, La.Core.after(cs, C.Core.first())), ask_is(0, n, La.Core.after(cs, C.Core.first()))) :
    {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(_))) == U32.to_nat(n) : Nat}
  %K.add.zero(U32.to_nat(n)) : {List.length(&2, Word(8n), V.Bytes.drop(12n, La.Reply.bytes(Said(0, n, La.Core.after(cs, C.Core.first()))))) == _ : Nat}
  long_end(La.Commands.book(cs, Nil{}), C.Core.check(U32.to_nat(n), 0, C.Reply{Nil{}, C.Core.freeze(La.Core.after(cs, C.Core.first()))}), Nat.add(U32.to_nat(n), 0n),
    long_all(U32.to_nat(n), La.Commands.book(cs, Nil{}), 0, Nil{}, C.Core.freeze(La.Core.after(cs, C.Core.first())),
      Tl.freeze(La.Commands.book(cs, Nil{}), La.Core.after(cs, C.Core.first()), Tl.after(cs, Nil{}, C.Core.first(), Tl.first()))))

# A letter 1
# ----------

def is_49(+b: Word(8n), h: {V.Byte.is_one(b) == True{} : Bool}) -> {U32.is_eq(Sd.Byte.to_u32(b), 49) == True{} : Bool}:
  %Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), Ts.byte_same(b, Sd.Byte.from_u32(49), h)) : {U32.is_eq(Sd.Byte.to_u32(_), 49) == True{} : Bool}
  {==}

def the_book(m: Maybe<Defs()>) -> Defs():
  match m:
    case Some{ds}:
      ds
    case None{}:
      Nil{}

def is_book(m: Maybe<Defs()>) -> Bool:
  match m:
    case Some{ds}:
      True{}
    case None{}:
      False{}

def one_less(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def is_none(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def book_fits(+ds: Defs(), -es: Defs(), e: {Some{es} == Some{ds} : Maybe<Defs()>}, h: {N.fits(32n, List.length(&2, Bk.Def, es)) == True{} : Bool}) -> {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  %Equal.cong(Maybe<Defs()>, Defs(), m => the_book(m), Some{es}, Some{ds}, e) : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}
  h

def one_byte(-bs: Bytes(), +ds: Defs(), +b: Word(8n), -i: U32, +er: {Bk.Book.read(bs) == Some{ds} : Maybe<Defs()>}, h: {V.Byte.is_one(b) == True{} : Bool}, o: As.ByteOk<bs, b, i>) -> {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  match o:
    case As.ByteOk.no{e}:
      K.ft({N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(Sd.Byte.to_u32(b), 49), False{}, Equal.sym(Bool, U32.is_eq(Sd.Byte.to_u32(b), 49), True{}, is_49(b, h)), e))
    case As.ByteOk.none{e}:
      K.ff({N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, Equal.cong(Maybe<Defs()>, Bool, m => is_book(m), None{}, Some{ds}, Equal.trans(Maybe<Defs()>, None{}, Bk.Book.read(bs), Some{ds}, Equal.sym(Maybe<Defs()>, Bk.Book.read(bs), None{}, e), er)))
    case As.ByteOk.yes{x, e, nb, _}:
      book_fits(ds, St.Ctx.ds(x), Equal.trans(Maybe<Defs()>, Some{St.Ctx.ds(x)}, Bk.Book.read(bs), Some{ds}, Equal.sym(Maybe<Defs()>, Bk.Book.read(bs), Some{St.Ctx.ds(x)}, e), er), nb)

# The letters for the first n defs, when the core got the commands cs
def Letters(+cs: List<&2, Bytes()>, n: U32) -> Bytes():
  V.Bytes.drop(12n, La.Reply.bytes(C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first()))))

# one def has the letter 1, so the number of the defs is a U32
def one_fits(+cs: List<&2, Bytes()>, +n: U32, +ds: Defs(), +j: Nat, +b: Word(8n), +er: {Bk.Book.read(La.Commands.book(cs, Nil{})) == Some{ds} : Maybe<Defs()>},
  +h: {La.Bytes.at(Letters(cs, n), j) == Some{b} : Maybe<&2, Word(8n)>}, one: {V.Byte.is_one(b) == True{} : Bool}) -> {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}:
  one_byte(La.Commands.book(cs, Nil{}), ds, b, U32.add(0, U.U(j)), er, one,
    As.reply_at(La.Commands.book(cs, Nil{}), C.Core.check(U32.to_nat(n), 0, C.Reply{Nil{}, C.Core.freeze(La.Core.after(cs, C.Core.first()))}), 0, j, b,
      Tl.asked(La.Commands.book(cs, Nil{}), La.Core.after(cs, C.Core.first()), Tl.after(cs, Nil{}, C.Core.first(), Tl.first()), 0, n),
      (%ask_is(0, n, La.Core.after(cs, C.Core.first())) : {La.Bytes.at(La.Reply.bytes(_), Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>};
       %Equal.sym(Maybe<&2, Word(8n)>, La.Bytes.at(La.Reply.bytes(C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first()))), Nat.add(12n, j)), La.Bytes.at(Letters(cs, n), j),
         Ck.at_drop(12n, La.Reply.bytes(C.Core.run(La.Command.ask(0, n), La.Core.after(cs, C.Core.first()))), j)) : {_ == Some{b} : Maybe<&2, Word(8n)>}; h)))

# What is heard of a part
# -----------------------

def add_none(x: U32) -> {U32.add(0, x) == x : U32}:
  match x:
    case U32{w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, Word.zero(32n), w, False{}, False{}), w, N.zero.add(32n, w))

def nat_same(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat_same(p)

def index_fits(+i: Nat, h: {N.fits(32n, i) == True{} : Bool}) -> {V.Index.fits(i) == True{} : Bool}:
  %Equal.sym(U32, U32.add(0, U32.from_nat(i)), U32.from_nat(i), add_none(U32.from_nat(i))) : {Nat.is_eq(i, U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, Ix.to.from(i, h)) : {Nat.is_eq(i, _) == True{} : Bool}
  nat_same(i)

def Any(why: List<&2, V.Why>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# it is clean, or a def is told of
def Told(x: V.Heard) -> Bool:
  match x:
    case V.Heard{why, clean, _}:
      Bool.or(Any(why), clean)

def any_put(bad: Bool, -k: List<&2, Word(8n)>, -j: Nat, -b: Word(8n), -why: List<&2, V.Why>, h: {Any(why) == True{} : Bool}) -> {Any(V.Why.put(bad, k, j, b, why)) == True{} : Bool}:
  match bad:
    case True{}:
      {==}
    case False{}:
      h

def or_left(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def any_heard(ds: Defs(), bs: Bytes(), +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +g: Bool, +h: {Any(why) == True{} : Bool}) -> {Told(V.Heard.of(ds, bs, from, why, clean, g)) == True{} : Bool}:
  match ds bs:
    case Nil{} _:
      or_left(Any(why), clean, h)
    case Con{_, _} Nil{}:
      or_left(Any(why), False{}, h)
    case Con{+d, rest} Con{+b, more}:
      any_heard(rest, more, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), La.Def.name(d), from, b, why), Bool.and(clean, Bool.and(V.Index.fits(from), V.Byte.is_one(b))),
        Bool.or(g, Sl.Letter.gives_up(Sd.Byte.to_u32(b))), any_put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), La.Def.name(d), from, b, why, h))

# one more def, whose index is a U32
def told_put(fits: Bool, one: Bool, clean: Bool, -k: List<&2, Word(8n)>, -j: Nat, -b: Word(8n), +why: List<&2, V.Why>, ef: {fits == True{} : Bool}, h: {Bool.or(Any(why), clean) == True{} : Bool}) ->
  {Bool.or(Any(V.Why.put(Bool.and(fits, Bool.not(one)), k, j, b, why)), Bool.and(clean, Bool.and(fits, one))) == True{} : Bool}:
  match fits one clean:
    case False{} _ _:
      K.ff({Bool.or(Any(why), Bool.and(clean, False{})) == True{} : Bool}, ef)
    case True{} True{} True{}:
      h
    case True{} True{} False{}:
      h
    case True{} False{} _:
      {==}

def told_heard(ds: Defs(), bs: Bytes(), +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +g: Bool, +el: {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, ds) : Nat},
  +hf: {N.fits(32n, Nat.add(from, List.length(&2, Bk.Def, ds))) == True{} : Bool}, h: {Bool.or(Any(why), clean) == True{} : Bool}) -> {Told(V.Heard.of(ds, bs, from, why, clean, g)) == True{} : Bool}:
  match ds bs:
    case Nil{} _:
      h
    case Con{d, rest} Nil{}:
      K.ft({Told(V.Heard{why, False{}, True{}}) == True{} : Bool}, Equal.cong(Nat, Bool, n => is_none(n), 0n, 1n+List.length(&2, Bk.Def, rest), el))
    case Con{+d, +rest} Con{+b, +more}:
      told_heard(rest, more, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), La.Def.name(d), from, b, why), Bool.and(clean, Bool.and(V.Index.fits(from), V.Byte.is_one(b))),
        Bool.or(g, Sl.Letter.gives_up(Sd.Byte.to_u32(b))), Equal.cong(Nat, Nat, n => one_less(n), 1n+List.length(&2, Word(8n), more), 1n+List.length(&2, Bk.Def, rest), el),
        (%K.add.succ(from, List.length(&2, Bk.Def, rest)) : {N.fits(32n, _) == True{} : Bool}; hf),
        told_put(V.Index.fits(from), V.Byte.is_one(b), clean, La.Def.name(d), from, b, why, index_fits(from, N.fits.add(32n, from, 1n+List.length(&2, Bk.Def, rest), hf)), h))
