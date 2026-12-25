import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

import ./top_ask.bend as As
import ./top_dead.bend as De

import ./top_shut.bend as Sh
import ./top_bytes.bend as By

import ./read.bend as Re
import ./read_on.bend as Ro
import ./top_reads.bend as Rs

# Laws
# ====

# Between the commands
# --------------------

type CoreOk<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  CoreOk.read{h: Re.Read<bs, c>}
  CoreOk.ask{h: As.Asking<bs, c>}

def freeze_read(-bs: List<&2, Word(8n)>, -c: C.Core, h: Re.Read<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case Re.Read.shut{h}:
      As.Asking.dull{Sh.shut_freeze(c, h)}
    case Re.Read.lost{o, l}:
      By.lost_freeze(bs, c, o, l)
    case Re.Read.on{h}:
      Re.freeze(bs, c, h)

def freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case CoreOk.read{h}:
      freeze_read(bs, c, h)
    case CoreOk.ask{h}:
      Sh.ask_freeze(bs, c, h)

def lost_text(z: Bool, -bs: List<&2, Word(8n)>, -c: C.Core, o: By.Open<c>, l: By.Never<bs>, +xs: List<&2, Word(8n)>, ez: {By.is_even(xs) == z : Bool}) -> Re.Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  match z:
    case True{}:
      Re.Read.lost{By.open_text(c, o, xs), By.lost_more(bs, l, xs, ez)}
    case False{}:
      Re.Read.shut{By.open_odd(c, o, xs, ez)}

def text_read(-bs: List<&2, Word(8n)>, -c: C.Core, h: Re.Read<bs, c>, +xs: List<&2, Word(8n)>) -> Re.Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  match h:
    case Re.Read.shut{h}:
      Re.Read.shut{Sh.shut_text(c, h, xs)}
    case Re.Read.lost{o, l}:
      lost_text(By.is_even(xs), bs, c, o, l, xs, {==})
    case Re.Read.on{h}:
      Re.text(bs, c, h, xs)

def text(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +xs: List<&2, Word(8n)>) -> Re.Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  match h:
    case CoreOk.read{h}:
      text_read(bs, c, h, xs)
    case CoreOk.ask{As.Asking.dull{k}}:
      Re.Read.shut{Sh.shut_text(c, Sh.dull_shut(c, k), xs)}
    case CoreOk.ask{As.Asking.idle{bad, k, _}}:
      Re.Read.shut{Sh.any_text(bad, c, k, xs)}
    case CoreOk.ask{As.Asking.good{x, _, k}}:
      Re.Read.shut{Sh.good_text(x, c, k, xs)}

# The commands
# ------------

def read_shape(-bs: List<&2, Word(8n)>, -c: C.Core, h: Re.Read<bs, c>) -> As.Shape<c>:
  match h:
    case Re.Read.shut{Sh.Shut{r, us, room, known, steps, most, reads, _, e}}:
      As.Shape{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads, e}
    case Re.Read.lost{By.Open{r, us, room, known, steps, most, reads, e}, _}:
      As.Shape{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads, e}
    case Re.Read.on{h}:
      Re.shape(bs, c, h)

def shape(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> As.Shape<c>:
  match h:
    case CoreOk.read{h}:
      read_shape(bs, c, h)
    case CoreOk.ask{h}:
      As.shape(bs, c, h)

# the core of each state as Data
def ask_core(-bs: List<&2, Word(8n)>, -c: C.Core, k: As.Asking<bs, c>) -> Da.CoOf<c>:
  match k:
    case As.Asking.dull{As.Any{m, n, st, order, count, us, room, known, steps, most, reads, e}}:
      Da.CoOf{Da.CD{Da.RD{m, n, st, order, count, True{}}, us, room, known, False{}, steps, most, reads}, e}
    case As.Asking.idle{bad, As.Any{m, n, st, order, count, us, room, known, steps, most, reads, e}, _}:
      Da.CoOf{Da.CD{Da.RD{m, n, st, order, count, bad}, us, room, known, True{}, steps, most, reads}, e}
    case As.Asking.good{_, _, Co.Checking{w, m, us, order, n, count, bad, room, known, steps, most, reads, e, _, _, _, _, _, _}}:
      Da.CoOf{Da.CD{Da.RD{m, n, Nil{}, order, count, bad}, us, room, known, True{}, steps, most, reads}, e}

def on_core(-c: C.Core, -r: R.Reader, us: Ar.Tree<U32>, room: U32, known: Kn.Known, e: {c == C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}, o: Da.ReOf<r>) -> Da.CoOf<c>:
  match o:
    case Da.ReOf{x, q}:
      Da.CoOf{Da.CD{x, us, room, known, False{}, 0, 0, 0}, (%q : {c == C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}; e)}

def read_core(-bs: List<&2, Word(8n)>, -c: C.Core, h: Re.Read<bs, c>) -> Da.CoOf<c>:
  match h:
    case Re.Read.shut{Sh.Shut{r, us, room, known, steps, most, reads, _, e}}:
      Da.CoOf{Da.CD{r, us, room, known, False{}, steps, most, reads}, e}
    case Re.Read.lost{By.Open{r, us, room, known, steps, most, reads, e}, _}:
      Da.CoOf{Da.CD{r, us, room, known, False{}, steps, most, reads}, e}
    case Re.Read.on{Ro.Reading{_, _, _, its, _, d, dn, r, known, us, room, on, _, _, e}}:
      on_core(c, r, us, room, known, e, Ro.on_of(its, r, d, dn, Some{known}, on))

def core_of(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> Da.CoOf<c>:
  match h:
    case CoreOk.read{h}:
      read_core(bs, c, h)
    case CoreOk.ask{h}:
      ask_core(bs, c, h)

def NumX(n: C.Num) -> U32:
  match n:
    case C.Num{x, _}:
      x

def NumR(n: C.Num) -> List<&2, Word(8n)>:
  match n:
    case C.Num{_, r}:
      r

def sized_letters(+rows: U32, +book: U32, +names: U32, r: C.Num, -c: C.Core, h: As.Shape<c>) -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.letters(rows, U32.max(book, 13), names, r, c))>:
  match r h:
    case C.Num{+letters, rest} As.Shape{r, us, room, known, whole, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{r, us, room, known, whole, steps, most, reads}, e) : Re.Read<Nil{}, La.Reply.core(C.Core.sized.letters(rows, U32.max(book, 13), names, C.Num{letters, rest}, _))>
      Re.start(C.Size.of(rows), C.Size.of(U32.max(book, 13)), C.Size.of(names), C.Size.of(letters),
        T.size_top(rows), T.size_top(U32.max(book, 13)), T.book_size(book), T.size_top(names), T.size_top(letters))

def sized_names(+rows: U32, +book: U32, r: C.Num, -c: C.Core, h: As.Shape<c>) -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.names(rows, U32.max(book, 13), r, c))>:
  match r:
    case C.Num{+names, rest}:
      sized_letters(rows, book, names, C.Num.next(rest), c, h)

def sized_book(+rows: U32, r: C.Num, -c: C.Core, h: As.Shape<c>) -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.book(rows, r, c))>:
  match r:
    case C.Num{+book, rest}:
      sized_names(rows, book, C.Num.next(rest), c, h)

def sized(r: C.Num, -c: C.Core, h: As.Shape<c>) -> Re.Read<Nil{}, La.Reply.core(C.Core.sized(r, c))>:
  match r:
    case C.Num{+rows, rest}:
      sized_book(rows, C.Num.next(rest), c, h)

# a question gives an answer for each def, and the core that takes the next command
def asked(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +from: U32, +n: U32) -> As.Answers<bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.freeze(c)}), from>:
  As.ask_all(U32.to_nat(n), bs, from, Nil{}, C.Core.freeze(c), freeze(bs, c, h), Unit{})

def ask_count(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +from: U32, r: C.Num) -> As.Asking<bs, La.Reply.core(C.Core.ask.count(c, from, r))>:
  match r:
    case C.Num{+n, _}:
      As.reply_core(bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.freeze(c)}), from, asked(bs, c, h, from, n))

def ask(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, r: C.Num) -> As.Asking<bs, La.Reply.core(C.Core.ask(c, r))>:
  match r:
    case C.Num{+from, rest}:
      ask_count(bs, c, h, from, C.Num.next(rest))

def go(z1: Bool, z2: Bool, z3: Bool, z4: Bool, -bs: List<&2, Word(8n)>, -c: C.Core, +h: CoreOk<bs, c>, +xs: List<&2, Word(8n)>) ->
  CoreOk<La.Command.book.if(z1, z2, xs, bs), La.Reply.core(C.Core.go(Bool.pick(Nat, z1, 0n, Bool.pick(Nat, z2, 1n, Bool.pick(Nat, z3, 2n, Bool.pick(Nat, z4, 3n, 4n)))), xs, c))>:
  match z1 z2 z3 z4:
    case True{} _ _ _:
      CoreOk.read{sized(C.Num.next(xs), c, shape(bs, c, h))}
    case False{} True{} _ _:
      CoreOk.read{text(bs, c, h, xs)}
    case False{} False{} True{} _:
      CoreOk.ask{ask(bs, c, h, C.Num.next(xs))}
    case False{} False{} False{} True{}:
      %Equal.sym(C.Core, La.Reply.core(C.Core.reads(c)), c, Rs.reads_same(c, core_of(bs, c, h))) : CoreOk<bs, _>
      h
    case False{} False{} False{} False{}:
      h

def run(i: List<&2, Word(8n)>, -bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> CoreOk<La.Command.book(i, bs), La.Reply.core(C.Core.run(i, c))>:
  match i:
    case Nil{}:
      h
    case Con{+b, +xs}:
      +x = Sd.Byte.to_u32(b)
      go(U32.is_eq(x, 73), U32.is_eq(x, 66), U32.is_eq(x, 67), U32.is_eq(x, 82), bs, c, h, xs)

def after(cs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> CoreOk<La.Commands.book(cs, bs), La.Core.after(cs, c)>:
  match cs:
    case Nil{}:
      h
    case Con{+i, rest}:
      after(rest, La.Command.book(i, bs), La.Reply.core(C.Core.run(i, c)), run(i, bs, c, h))

def first() -> CoreOk<Nil{}, C.Core.first()>:
  CoreOk.read{Re.Read.shut{Sh.shut_first()}}
