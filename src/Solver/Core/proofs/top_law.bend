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
import ./rows_facts.bend as Rf
import ./seal_told.bend as Tl
import ./sealed_twice.bend as Sw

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
    case As.Asking.good{_, _, Co.Checking{w, m, us, order, n, count, bad, room, known, steps, most, reads, e, _, _, _, _, _, _, _, _, _}}:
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

# A new era of facts
# ------------------

def M.era(one: Bool, m: St.M) -> St.M:
  match one m:
    case True{} St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}
    case False{} m:
      m

def era_core(one: Bool, m: St.M, -n: R.Names, -st: List<&2, U32>, -order: Array<U32>, -count: U32, -bad: Bool, -us: Array<U32>, -room: U32, -known: Kn.Known, -whole: Bool, -steps: U32, -most: U32, -reads: U32) ->
  {C.Core.era(one, C.Core{R.Reader{St.st(m), n, st, order, count, bad}, us, room, known, whole, steps, most, reads}) == C.Core{R.Reader{St.st(M.era(one, m)), n, st, order, count, bad}, us, room, known, whole, steps, most, reads} : C.Core}:
  match one m:
    case True{} St.M{rows, heads, mask, weak, n2, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      {==}
    case False{} St.M{rows, heads, mask, weak, n2, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      {==}

def any_era(-whole: Bool, -bad: Bool, +one: Bool, -c: C.Core, k: As.Any<whole, bad, c>) -> As.Any<whole, bad, C.Core.era(one, c)>:
  match k:
    case As.Any{+m, +n, +st, +order, +count, +us, +room, +known, +steps, +most, +reads, e}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, e) : As.Any<whole, bad, C.Core.era(one, _)>
      %Equal.sym(C.Core, C.Core.era(one, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}), C.Core{R.Reader{St.st(M.era(one, m)), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, era_core(one, m, Da.na(n), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)) : As.Any<whole, bad, _>
      As.Any{M.era(one, m), n, st, order, count, us, room, known, steps, most, reads, {==}}

def dead_same(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the facts of all defs do not hang on the era: the book of the store is sealed, or the check opens opaque defs
def fo_era(+x: St.Ctx, o: Bool, -v: St.World, eo: {St.World.open(v) == o : Bool}) -> St.Facts<St.Ctx.ds(Co.After(x, o)), v>:
  match x o:
    case St.Ctx{k, N, +ds, w0, d} True{}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(v), True{}, eo) : {Bool.or(_, U32.is_zero(St.World.era(v))) == True{} : Bool}; {==})}
    case St.Ctx{k, N, +ds, w0, d} False{}:
      St.Facts.on{Sw.sealed_twice(ds)}

def weaks_era(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool, ws: St.Weaks<N, ds, w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, weak>) -> St.Weaks<N, ds, w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, weak>:
  Sk.weaks_up(N, ds, w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, dead_same(U32.is_zero(left)), weak, ws)

def sames_era(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool, fo: St.Facts<ds, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}>, sa: St.Sames<N, ds, w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}>) -> St.Sames<N, ds, w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}>:
  Rf.sames_fo(N, ds, w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}, {==}, fo,
    Sk.sames_up(N, ds, w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, dead_same(U32.is_zero(left)), St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, sa))

def mk_same(-m: St.M, -m2: St.M, -k: Bool, em: {St.M.mask(m) == St.M.mask(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), k) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), k) == True{} : Bool}:
  %em : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), k) == True{} : Bool}
  h

def ok_era_at(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  hc: {St.Ctx.checks(c) == True{} : Bool}, fo: St.Facts<St.Ctx.ds(c), St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}>
) -> St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, fr2, et, tm, b0, ob, dn2, fd2, fn2, ln2, de2}, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, weaks_era(St.Ctx.N(c), St.Ctx.ds(c), w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ws),
        nw, I.stamp_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, 4294967290, {==}, {==}, gb), mk_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, St.Ctx.checks(c), {==}, mk), St.Based.check{e, fr2, et, tm, b0, ob, dn2, fd2, fn2, ln2, de2},
        St.WorldOk{hb, dn, fd, fn, ln, de, sames_era(St.Ctx.N(c), St.Ctx.ds(c), w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, fo, sa), so}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      I.tt_ff(St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}>, St.Ctx.checks(c), hc, e)

def ok_era1(+x: St.Ctx, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o), w, m>, hc: {St.Ctx.checks(Co.After(x, o)) == True{} : Bool}, eo: {St.World.open(St.M.w(m)) == o : Bool}) ->
  St.Ok<Co.After(x, o), w, M.era(True{}, m)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +top, +era, +open}}:
      ok_era_at(Co.After(x, o), w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ok, hc,
        fo_era(x, o, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}, eo))

def ok_era(one: Bool, +x: St.Ctx, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o), w, m>, hc: {St.Ctx.checks(Co.After(x, o)) == True{} : Bool}, eo: {St.World.open(St.M.w(m)) == o : Bool}) ->
  St.Ok<Co.After(x, o), w, M.era(one, m)>:
  match one:
    case True{}:
      ok_era1(x, o, w, m, ok, hc, eo)
    case False{}:
      ok

def era_open(one: Bool, m: St.M, -o: Bool, eo: {St.World.open(St.M.w(m)) == o : Bool}) -> {St.World.open(St.M.w(M.era(one, m))) == o : Bool}:
  match one m:
    case True{} St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      eo
    case False{} m:
      eo

def era_defs(one: Bool, -x: St.Ctx, m: St.M, sd: Co.SessOk<x, St.World.defs(St.M.w(m))>) -> Co.SessOk<x, St.World.defs(St.M.w(M.era(one, m)))>:
  match one m:
    case True{} St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      sd
    case False{} m:
      sd

def checking_era(+x: St.Ctx, +one: Bool, -c: C.Core, k: Co.Checking<x, c>) -> Co.Checking<x, C.Core.era(one, c)>:
  match k:
    case Co.Checking{w, +m, +us, +order, +n, +count, +bad, +room, +known, +steps, +most, +reads, e, +fx, +o, ok, +eo, sd, fu, ec, nb, er}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e) : Co.Checking<x, C.Core.era(one, _)>
      %Equal.sym(C.Core, C.Core.era(one, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}), C.Core{R.Reader{St.st(M.era(one, m)), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, era_core(one, m, Da.na(n), Nil{}, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, True{}, steps, most, reads)) : Co.Checking<x, _>
      Co.Checking{w, M.era(one, m), us, order, n, count, bad, room, known, steps, most, reads, {==}, fx, o,
        ok_era(one, x, o, w, m, ok, Co.after_checks(x, o, Co.fixed_hc(x, fx)), eo), era_open(one, m, o, eo), era_defs(one, x, m, sd), fu, ec, nb, er}

def ask_era(-bs: List<&2, Word(8n)>, +one: Bool, -c: C.Core, k: As.Asking<bs, c>) -> As.Asking<bs, C.Core.era(one, c)>:
  match k:
    case As.Asking.dull{k}:
      As.Asking.dull{any_era(False{}, True{}, one, c, k)}
    case As.Asking.idle{bad, k, e}:
      As.Asking.idle{bad, any_era(True{}, bad, one, c, k), e}
    case As.Asking.good{+x, er, k}:
      As.Asking.good{x, er, checking_era(x, one, c, k)}

# a question gives an answer for each def, and the core that takes the next command
def asked(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +from: U32, +n: U32) -> As.Answers<bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c))}), from>:
  As.ask_all(U32.to_nat(n), bs, from, Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c)), ask_era(bs, U32.is_eq(n, 1), C.Core.freeze(c), freeze(bs, c, h)), Unit{})

def ask_count(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +from: U32, r: C.Num) -> As.Asking<bs, La.Reply.core(C.Core.ask.count(c, from, r))>:
  match r:
    case C.Num{+n, _}:
      As.reply_core(bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c))}), from, asked(bs, c, h, from, n))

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
