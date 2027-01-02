import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/split.bend as Sz

# Laws
# ====

# Between the commands
# --------------------

type CoreOk<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  CoreOk.read{h: Re.Read<bs, c>}
  CoreOk.ask{h: As.Asking<bs, c>}

def freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case CoreOk.read{h}:
      match h:
        case Re.Read.shut{h2}:
          As.Asking.dull{Sh.shut_freeze(c, h2)}
        case Re.Read.lost{o, l}:
          By.lost_freeze(bs, c, o, l)
        case Re.Read.on{h2}:
          Re.freeze(bs, c, h2)
    case CoreOk.ask{h}:
      Sh.ask_freeze(bs, c, h)

def core_of(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>) -> Da.CoOf<c>:
  match h:
    case CoreOk.read{h}:
      match h:
        case Re.Read.shut{Sh.Shut{r, us2, room2, known2, steps2, most2, reads2, _, e2}}:
          Da.CoOf{Da.CD{r, us2, room2, known2, False{}, steps2, most2, reads2}, e2}
        case Re.Read.lost{By.Open{r, us2, room2, known2, steps2, most2, reads2, e2}, _}:
          Da.CoOf{Da.CD{r, us2, room2, known2, False{}, steps2, most2, reads2}, e2}
        case Re.Read.on{Ro.Reading{_, _, _, its, _, d, dn, r, known2, us2, room2, on, _, _, e2}}:
          {\{Da.ReOf: x => q => Da.CoOf{Da.CD{x, us2, room2, known2, False{}, 0, 0, 0}, (%q : {c == C.Core{_, Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0} : C.Core}; e2)}; \{}} : @o2: Da.ReOf<r> -> Da.CoOf<c>}(Ro.on_of(its, r, d, dn, Some{known2}, on))
    case CoreOk.ask{h}:
      match h:
        case As.Asking.dull{As.Any{m, n, st, order, count, us, room, known, steps, most, reads, e}}:
          Da.CoOf{Da.CD{Da.RD{m, n, st, order, count, True{}}, us, room, known, False{}, steps, most, reads}, e}
        case As.Asking.idle{bad, As.Any{m, n, st, order, count, us, room, known, steps, most, reads, e}, _}:
          Da.CoOf{Da.CD{Da.RD{m, n, st, order, count, bad}, us, room, known, True{}, steps, most, reads}, e}
        case As.Asking.good{_, _, Co.Checking{_, m, us, order, n, count, bad, room, known, steps, most, reads, e, _, _, _, _, _, _, _, _, _}}:
          Da.CoOf{Da.CD{Da.RD{m, n, Nil{}, order, count, bad}, us, room, known, True{}, steps, most, reads}, e}

# A new era of facts
# ------------------

def dead_same(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the facts of all defs do not hang on the era: the book of the store is sealed, or the check opens opaque defs
def fo_era(+x: St.Ctx, o: Bool, -v: St.World, eo: {St.World.open(v) == o : Bool}) -> St.Facts<St.Ctx.ds(Co.After(x, o)), v>:
  match x o:
    case St.Ctx{_, N, _, _, _} True{}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(v), o, eo) : {Bool.or(_, U32.is_zero(St.World.era(v))) == o : Bool}; {==})}
    case St.Ctx{_, N, +ds, _, _} False{}:
      St.Facts.on{Sw.sealed_twice(ds)}

def mk_same(-m: St.M, -m2: St.M, -k: Bool, em: {St.M.mask(m) == St.M.mask(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), k) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), k) == True{} : Bool}:
  %em : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), k) == True{} : Bool}
  h

def ok_era1(+x: St.Ctx, +o: Bool, -w: Mg.Rows, +m: St.M, ok: St.Ok<Co.After(x, o), w, m>, hc: {St.Ctx.checks(Co.After(x, o)) == True{} : Bool}, eo: {St.World.open(St.M.w(m)) == o : Bool}) ->
  St.Ok<Co.After(x, o), w, As.M.era(True{}, m)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +top, +era, +open}}:
      match ok:
        case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, fr2, et, tm, b0, ob, dn2, fd2, fn2, ln2, de2}, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
          St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, Sk.weaks_up(St.Ctx.N(Co.After(x, o)), St.Ctx.ds(Co.After(x, o)), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, dead_same(U32.is_zero(left)), weak, ws),
            nw, I.stamp_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, 4294967290, {==}, {==}, gb), mk_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, St.Ctx.checks(Co.After(x, o)), {==}, mk), St.Based.check{e, fr2, et, tm, b0, ob, dn2, fd2, fn2, ln2, de2},
            St.WorldOk{hb, dn, fd, fn, ln, de, Rf.sames_fo(St.Ctx.N(Co.After(x, o)), St.Ctx.ds(Co.After(x, o)), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}, {==}, fo_era(x, o, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}, eo), Sk.sames_up(St.Ctx.N(Co.After(x, o)), St.Ctx.ds(Co.After(x, o)), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}, dead_same(U32.is_zero(left)), St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, sa)), so}}
        case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
          I.tt_ff(St.Ok<Co.After(x, o), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}>, St.Ctx.checks(Co.After(x, o)), hc, e)

def era_open(one: Bool, m: St.M, -o: Bool, eo: {St.World.open(St.M.w(m)) == o : Bool}) -> {St.World.open(St.M.w(As.M.era(one, m))) == o : Bool}:
  match one m:
    case True{} St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      eo
    case False{} m:
      eo

def era_defs(one: Bool, -x: St.Ctx, m: St.M, sd: Co.SessOk<x, St.World.defs(St.M.w(m))>) -> Co.SessOk<x, St.World.defs(St.M.w(As.M.era(one, m)))>:
  match one m:
    case True{} St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      sd
    case False{} m:
      sd

def ask_era(-bs: List<&2, Word(8n)>, +one: Bool, -c: C.Core, k: As.Asking<bs, c>) -> As.Asking<bs, C.Core.era(one, c)>:
  match k:
    case As.Asking.dull{k}:
      As.Asking.dull{As.any_era(False{}, True{}, one, c, k)}
    case As.Asking.idle{bad, k, e}:
      As.Asking.idle{bad, As.any_era(True{}, bad, one, c, k), e}
    case As.Asking.good{+x, er, k}:
      As.Asking.good{x, er, {\{Co.Checking: +w => +m => +us => +order => +n => +count => +bad2 => +room => +known => +steps => +most => +reads => e2 => +fx => +o => +ok => +eo => sd => fu => ec => nb => er2 => (%Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad2}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, e2) : Co.Checking<x, C.Core.era(one, _)>; %Equal.sym(C.Core, C.Core.era(one, C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad2}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}), C.Core{R.Reader{St.st(As.M.era(one, m)), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad2}, Ar.arr(U32, us), room, known, True{}, steps, most, reads}, As.era_core(one, m, Da.na(n), Nil{}, Ar.arr(U32, order), count, bad2, Ar.arr(U32, us), room, known, True{}, steps, most, reads)) : Co.Checking<x, _>; Co.Checking{w, As.M.era(one, m), us, order, n, count, bad2, room, known, steps, most, reads, {==}, fx, o, Sz.bool(one, one2 => St.Ok<Co.After(x, o), w, As.M.era(one2, m)>, ok_era1(x, o, w, m, ok, Co.after_checks(x, o, Co.fixed_hc(x, fx)), eo), ok), era_open(one, m, o, eo), era_defs(one, x, m, sd), fu, ec, nb, er2}); \{}} : @k2: Co.Checking<x, c> -> Co.Checking<x, C.Core.era(one, c)>}(k)}

# a question gives an answer for each def, and the core that takes the next command
def asked(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, +from: U32, +n: U32) -> As.Answers<bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c))}), from>:
  As.ask_all(U32.to_nat(n), bs, from, Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c)), ask_era(bs, U32.is_eq(n, 1), C.Core.freeze(c), freeze(bs, c, h)), Unit{})

def ask(-bs: List<&2, Word(8n)>, -c: C.Core, h: CoreOk<bs, c>, r: C.Num) -> As.Asking<bs, La.Reply.core(C.Core.ask(c, r))>:
  match r:
    case C.Num{+from, rest}:
      {\{C.Num: +n => _ => As.reply_core(bs, C.Core.check(U32.to_nat(n), from, C.Reply{Nil{}, C.Core.era(U32.is_eq(n, 1), C.Core.freeze(c))}), from, asked(bs, c, h, from, n)); \{}} : @r2: C.Num -> As.Asking<bs, La.Reply.core(C.Core.ask.count(c, from, r2))>}(C.Num.next(rest))

def after(cs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Word(8n)>, -c: C.Core, +h: CoreOk<bs, c>) -> CoreOk<La.Commands.book(cs, bs), La.Core.after(cs, c)>:
  match cs:
    case Nil{}:
      h
    case Con{+i, rest}:
      after(rest, La.Command.book(i, bs), La.Reply.core(C.Core.run(i, c)), {\{Nil: h; \{Con: +b => +xs => (+x = Sd.Byte.to_u32(b); {\{True: _ => _ => _ => CoreOk.read{{\{C.Num: +rows => rest5 => {\{C.Num: +book => rest4 => {\{C.Num: +names => rest3 => {\{C.Num: +letters => rest2 => \{As.Shape: r2 => us2 => room2 => known2 => whole => steps2 => most2 => reads2 => e2 => (%Equal.sym(C.Core, c, C.Core{r2, us2, room2, known2, whole, steps2, most2, reads2}, e2) : Re.Read<Nil{}, La.Reply.core(C.Core.sized.letters(rows, U32.max(book, 13), names, C.Num{letters, rest2}, _))>; Re.start(C.Size.of(rows), C.Size.of(U32.max(book, 13)), C.Size.of(names), C.Size.of(letters), T.size_top(rows), T.size_top(U32.max(book, 13)), T.book_size(book), T.size_top(names), T.size_top(letters))); \{}}; \{}} : @r3: C.Num -> @h23: As.Shape<c> -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.letters(rows, U32.max(book, 13), names, r3, c))>}(C.Num.next(rest3), {\{CoreOk.read: \{Re.Read.shut: \{Sh.Shut: r => us => room => known => steps => most => reads => _ => e => As.Shape{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads, e}; \{}}; \{Re.Read.lost: \{By.Open: r => us => room => known => steps => most => reads => e => _ => As.Shape{Da.re(r), Ar.arr(U32, us), room, known, False{}, steps, most, reads, e}; \{}}; \{Re.Read.on: h22 => Re.shape(bs, c, h22); \{}}}}; \{CoreOk.ask: h3 => As.shape(bs, c, h3); \{}}} : @h5: CoreOk<bs, c> -> As.Shape<c>}(h)); \{}} : @r4: C.Num -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.names(rows, U32.max(book, 13), r4, c))>}(C.Num.next(rest4)); \{}} : @r5: C.Num -> Re.Read<Nil{}, La.Reply.core(C.Core.sized.book(rows, r5, c))>}(C.Num.next(rest5)); \{}} : @r6: C.Num -> Re.Read<Nil{}, La.Reply.core(C.Core.sized(r6, c))>}(C.Num.next(xs))}; \{False: \{True: _ => _ => CoreOk.read{{\{CoreOk.read: \{Re.Read.shut: h2 => Re.Read.shut{Sh.shut_text(c, h2, xs)}; \{Re.Read.lost: +o => l => Sz.bool.of(By.is_even(xs), z => Re.Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>, ez => Re.Read.lost{By.open_text(c, o, xs), By.lost_more(bs, l, xs, ez)}, ez => Re.Read.shut{By.open_odd(c, o, xs, ez)}); \{Re.Read.on: h2 => Re.text(bs, c, h2, xs); \{}}}}; \{CoreOk.ask: \{As.Asking.dull: k => Re.Read.shut{Sh.shut_text(c, Sh.dull_shut(c, k), xs)}; \{As.Asking.idle: bad => k => _ => Re.Read.shut{Sh.any_text(bad, c, k, xs)}; \{As.Asking.good: x2 => _ => k => Re.Read.shut{Sh.good_text(x2, c, k, xs)}; \{}}}}; \{}}} : @h4: CoreOk<bs, c> -> Re.Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>}(h)}; \{False: \{True: _ => CoreOk.ask{ask(bs, c, h, C.Num.next(xs))}; \{False: \{True: (%Equal.sym(C.Core, La.Reply.core(C.Core.reads(c)), c, Rs.reads_same(c, core_of(bs, c, h))) : CoreOk<bs, _>; h); \{False: h; \{}}}; \{}}}; \{}}}; \{}}} : @z12: Bool -> @z22: Bool -> @z32: Bool -> @z42: Bool -> CoreOk<La.Command.book.if(z12, z22, xs, bs), La.Reply.core(C.Core.go(Bool.pick(Nat, z12, 0n, Bool.pick(Nat, z22, 1n, Bool.pick(Nat, z32, 2n, Bool.pick(Nat, z42, 3n, 4n)))), xs, c))>}(U32.is_eq(x, 73), U32.is_eq(x, 66), U32.is_eq(x, 67), U32.is_eq(x, 82))); \{}}} : @i2: List<&2, Word(8n)> -> CoreOk<La.Command.book(i2, bs), La.Reply.core(C.Core.run(i2, c))>}(i))

def first() -> CoreOk<Nil{}, C.Core.first()>:
  CoreOk.read{Re.Read.shut{Sh.shut_first()}}
