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

# The bytes of a book
# ===================
#
# What the compiler's reader has on its stack after some bytes, and a core whose bytes are no book.

def is_even(xs: List<&2, Word(8n)>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, Nil{}}:
      False{}
    case Con{_, Con{_, rest}}:
      is_even(rest)

# the stack after the tokens xs, or None
def Items(xs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>) -> Maybe<List<&2, Bk.Item>>:
  match xs:
    case Nil{}:
      st
    case Con{_, Nil{}}:
      None{}
    case Con{tag, Con{b, rest}}:
      Items(rest, Bk.Book.read.step(st, tag, b))

def read_items(xs: List<&2, Word(8n)>, -st: Maybe<List<&2, Bk.Item>>) -> {Bk.Book.read.go(xs, st) == Bk.Book.read.done(Items(xs, st)) : Maybe<List<&2, Bk.Def>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{tag, Con{b, rest}}:
      read_items(rest, Bk.Book.read.step(st, tag, b))

def items_none(xs: List<&2, Word(8n)>) -> {Items(xs, None{}) == None{} : Maybe<List<&2, Bk.Item>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{tag, Con{b, rest}}:
      items_none(rest)

def items_more(ys: List<&2, Word(8n)>, -xs: List<&2, Word(8n)>, -st: Maybe<List<&2, Bk.Item>>, h: {is_even(ys) == True{} : Bool}) -> {Items(List.append(&2, Word(8n), ys, xs), st) == Items(xs, Items(ys, st)) : Maybe<List<&2, Bk.Item>>}:
  match ys:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      K.ff({Items(List.append(&2, Word(8n), [a], xs), st) == Items(xs, None{}) : Maybe<List<&2, Bk.Item>>}, h)
    case Con{tag, Con{b, rest}}:
      items_more(rest, xs, Bk.Book.read.step(st, tag, b), h)

def even_more(ys: List<&2, Word(8n)>, -xs: List<&2, Word(8n)>, h: {is_even(ys) == True{} : Bool}) -> {is_even(List.append(&2, Word(8n), ys, xs)) == is_even(xs) : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      K.ff({is_even(List.append(&2, Word(8n), [a], xs)) == is_even(xs) : Bool}, h)
    case Con{tag, Con{b, rest}}:
      even_more(rest, xs, h)

# no book begins with the bytes bs
type Never<-bs: List<&2, Word(8n)>> is Data:
  Never{ys: List<&2, Word(8n)>, eb: {ys == bs : List<&2, Word(8n)>}, ev: {is_even(ys) == True{} : Bool}, e: {Items(ys, Some{Nil{}}) == None{} : Maybe<List<&2, Bk.Item>>}}

def lost_read(-bs: List<&2, Word(8n)>, h: Never<bs>) -> {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}:
  match h:
    case Never{+ys, eb, ev, e}:
      %eb : {Bk.Book.read(_) == None{} : Maybe<List<&2, Bk.Def>>}
      %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(ys, Some{Nil{}}), Bk.Book.read.done(Items(ys, Some{Nil{}})), read_items(ys, Some{Nil{}})) : {_ == None{} : Maybe<List<&2, Bk.Def>>}
      %Equal.sym(Maybe<List<&2, Bk.Item>>, Items(ys, Some{Nil{}}), None{}, e) : {Bk.Book.read.done(_) == None{} : Maybe<List<&2, Bk.Def>>}
      {==}

def lost_more(-bs: List<&2, Word(8n)>, h: Never<bs>, +xs: List<&2, Word(8n)>, hx: {is_even(xs) == True{} : Bool}) -> Never<List.append(&2, Word(8n), bs, xs)>:
  match h:
    case Never{+ys, eb, +ev, e}:
      %eb : Never<List.append(&2, Word(8n), _, xs)>
      Never{List.append(&2, Word(8n), ys, xs), {==},
        (%Equal.sym(Bool, is_even(List.append(&2, Word(8n), ys, xs)), is_even(xs), even_more(ys, xs, ev)) : {_ == True{} : Bool}; hx),
        (%Equal.sym(Maybe<List<&2, Bk.Item>>, Items(List.append(&2, Word(8n), ys, xs), Some{Nil{}}), Items(xs, Items(ys, Some{Nil{}})), items_more(ys, xs, Some{Nil{}}, ev)) : {_ == None{} : Maybe<List<&2, Bk.Item>>};
         %Equal.sym(Maybe<List<&2, Bk.Item>>, Items(ys, Some{Nil{}}), None{}, e) : {Items(xs, _) == None{} : Maybe<List<&2, Bk.Item>>};
         items_none(xs))}

# An odd byte
# -----------

def odd_no(-r: R.Reader, h: Da.ReOf<r>, -x: Word(8n)) -> Ov.Over<R.Reader.bytes([x], r)>:
  match h:
    case Da.ReOf{Da.RD{+m, +n, st, +order, +count, bad}, e}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, e) : Ov.Over<R.Reader.bytes([x], _)>
      Ov.no(m, n, order, count)

def token_of(-r: R.Reader, h: Da.ReOf<r>, +tag: Word(8n), +b: Word(8n)) -> Da.ReOf<R.Reader.token(r, tag, b)>:
  match h:
    case Da.ReOf{+x, e}:
      %Equal.sym(R.Reader, r, Da.re(x), e) : Da.ReOf<R.Reader.token(_, tag, b)>
      Da.re_of(R.Reader.token(Da.re(x), tag, b))

def odd_go(xs: List<&2, Word(8n)>, -r: R.Reader, h: Da.ReOf<r>, o: {is_even(xs) == False{} : Bool}) -> Ov.Over<R.Reader.bytes(xs, r)>:
  match xs:
    case Nil{}:
      K.ff(Ov.Over<R.Reader.bytes(Nil{}, r)>, Equal.sym(Bool, True{}, False{}, o))
    case Con{x, Nil{}}:
      odd_no(r, h, x)
    case Con{+tag, Con{+b, rest}}:
      odd_go(rest, R.Reader.token(r, tag, b), token_of(r, h, tag, b), o)

# A core whose bytes are no book
# ------------------------------

# the core that reads: its book is not whole. Any store
type Open<-c: C.Core> is Data:
  Open{r: Da.RD, us: Ar.Tree<U32>, room: U32, known: Kn.Known, steps: U32, most: U32, reads: U32, e: {c == C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads} : C.Core}}

def fill_of(+r: Da.RD, +room: U32) -> Da.ReOf<C.Reader.refill(Da.re(r), room)>:
  Da.re_of(C.Reader.refill(Da.re(r), room))

# the core after the bytes xs, which reads on
def open_text.eq(+m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +bad: Bool, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, -steps: U32, -most: U32, -reads: U32, +xs: List<&2, Word(8n)>) ->
  {La.Reply.core(C.Core.text(C.Core{Da.re(Da.RD{m, n, st, order, count, bad}), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, xs))
    == C.Core{R.Reader.bytes(xs, C.Reader.refill(Da.re(Da.RD{m, n, st, order, count, bad}), room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}:
  Sh.read_core(R.Reader.bytes(xs, C.Reader.refill(Da.re(Da.RD{m, n, st, order, count, bad}), room)), Ar.arr(U32, us), room, known)

def open_of(-r: R.Reader, h: Da.ReOf<r>, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known) -> Open<C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>:
  match h:
    case Da.ReOf{+x, e}:
      %Equal.sym(R.Reader, r, Da.re(x), e) : Open<C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>
      Open{x, us, room, known, 0, 0, 0, {==}}

def open_text(-c: C.Core, h: Open<c>, +xs: List<&2, Word(8n)>) -> Open<La.Reply.core(C.Core.text(c, xs))>:
  match h:
    case Open{Da.RD{+m, +n, +st, +order, +count, +bad}, +us, +room, +known, steps, most, reads, e}:
      +r : Da.RD = Da.RD{m, n, st, order, count, bad}
      %Equal.sym(C.Core, c, C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Open<La.Reply.core(C.Core.text(_, xs))>
      %Equal.sym(C.Core, La.Reply.core(C.Core.text(C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, xs)),
          C.Core{R.Reader.bytes(xs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0},
          open_text.eq(m, n, st, order, count, bad, us, room, known, steps, most, reads, xs)) : Open<_>
      open_of(R.Reader.bytes(xs, C.Reader.refill(Da.re(r), room)), Da.re_of(R.Reader.bytes(xs, C.Reader.refill(Da.re(r), room))), us, room, known)

def open_odd(-c: C.Core, h: Open<c>, +xs: List<&2, Word(8n)>, o: {is_even(xs) == False{} : Bool}) -> Sh.Shut<La.Reply.core(C.Core.text(c, xs))>:
  match h:
    case Open{Da.RD{+m, +n, +st, +order, +count, +bad}, +us, +room, +known, steps, most, reads, e}:
      +r : Da.RD = Da.RD{m, n, st, order, count, bad}
      %Equal.sym(C.Core, c, C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : Sh.Shut<La.Reply.core(C.Core.text(_, xs))>
      %Equal.sym(C.Core, La.Reply.core(C.Core.text(C.Core{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, xs)),
          C.Core{R.Reader.bytes(xs, C.Reader.refill(Da.re(r), room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0},
          open_text.eq(m, n, st, order, count, bad, us, room, known, steps, most, reads, xs)) : Sh.Shut<_>
      Sh.shut_of(R.Reader.bytes(xs, C.Reader.refill(Da.re(r), room)), us, room, known, odd_go(xs, C.Reader.refill(Da.re(r), room), fill_of(r, room), o))

def frozen_ask(z: Bool, -bs: List<&2, Word(8n)>, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +bad: Bool, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  ez: {Sh.Whole(bad, m, n, st) == z : Bool}, h: Never<bs>) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, bad, us, room, known)>:
  match z:
    case True{}:
      As.Asking.idle{True{}, Sh.any_frozen(m, n, st, order, count, bad, us, room, known, True{}, ez), lost_read(bs, h)}
    case False{}:
      As.Asking.dull{Sh.any_frozen(m, n, st, order, count, bad, us, room, known, False{}, ez)}

def lost_freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: Open<c>, l: Never<bs>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case Open{Da.RD{+m, +n, +st, +order, +count, +bad}, +us, +room, +known, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{Da.re(Da.RD{m, n, st, order, count, bad}), Ar.arr(U32, us), room, known, False{}, steps, most, reads}, e) : As.Asking<bs, C.Core.freeze(_)>
      %Equal.sym(C.Core, C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, False{}, steps, most, reads}),
          Sh.Frozen(m, n, st, order, count, bad, us, room, known), Sh.freeze_eq(m, n, st, order, count, bad, us, room, known, steps, most, reads)) : As.Asking<bs, _>
      frozen_ask(Sh.Whole(bad, m, n, st), bs, m, n, st, order, count, bad, us, room, known, {==}, l)
