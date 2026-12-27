import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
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
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./read_named.bend as Rd
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./subst_terms.bend as Tms
import ./store_two.bend as Tw
import ./store_loose.bend as Lo
import ./store_bits.bend as B
import ./read_token.bend as Rt
import ./read_tokname.bend as Tn
import ./store_fill.bend as Fi
import ./read_tokmore.bend as Tm
import ./read_tokdef.bend as Td
import ./top_bytes.bend as By
import ./read_step.bend as Rp
import ./read_first.bend as Rf
import ./read_new.bend as Nw
import ./top_ask.bend as As

# A book that is read so far
# ==========================

type Reading<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  Reading{
    ys: List<&2, Word(8n)>, eb: {ys == bs : List<&2, Word(8n)>}, ev: {By.is_even(ys) == True{} : Bool}, its: List<&2, Bk.Item>, ei: {By.Items(ys, Some{Nil{}}) == Some{its} : Maybe<List<&2, Bk.Item>>},
    d: Nat, dn: Nat, -r: R.Reader, known: Kn.Known, us: Ar.Tree<U32>, room: U32, on: Rt.On<its, r, d, dn, Some{known}>,
    er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, e: {c == C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}}

# the core gave up, or no book begins with the bytes, or they are read so far
type Read<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  Read.shut{h: Sh.Shut<c>}
  Read.lost{o: By.Open<c>, l: By.Never<bs>}
  Read.on{h: Reading<bs, c>}

def shape(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>) -> As.Shape<c>:
  match h:
    case Reading{ys, eb, ev, its, ei, d, dn, r, known, us, room, on, er, fu, e}:
      As.Shape{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0, e}

def on_of(-its: List<&2, Bk.Item>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, h: Rt.On<its, r, d, dn, kp>) -> Da.ReOf<r>:
  match h:
    case Rt.On{N, ds, w, m, n, l, st, order, count, e, en, sk}:
      Da.ReOf{Da.RD{m, n, st, order, count, False{}}, e}

def open(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>) -> By.Open<c>:
  match h:
    case Reading{ys, eb, ev, its, ei, d, dn, r, +known, +us, +room, on, er, fu, e}:
      %Equal.sym(C.Core, c, C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, e) : By.Open<_>
      By.open_of(r, on_of(its, r, d, dn, Some{known}, on), us, room, known)

# More bytes
# ----------

def fill_w(m: St.M, -room: U32) -> {St.M.w(Sh.M.fill(m, room)) == St.M.w(m) : St.World}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

def fill_env(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, +d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>) ->
  Rt.Env<N, ds, w, Sh.M.fill(m, U.U(P.Pow(d))), n, l, count, d, dn, kp>:
  match en:
    case Rt.Env{+ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      +e = Equal.sym(St.World, St.M.w(Sh.M.fill(m, U.U(P.Pow(d)))), St.M.w(m), fill_w(m, U.U(P.Pow(d))))
      Rt.Env{Rk.fill(N, ds, w, d, m, ok), tb, (%e : P.Full(S.Def, dn, St.World.defs(_)); fd), (%e : Ar.All<S.Def, x => {Rr.Def.rule(x) == 0 : U32}, St.World.defs(_)>; pl), ec, fl, fi, sd, kn}

def fill_on(-its: List<&2, Bk.Item>, -r: R.Reader, +d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, h: Rt.On<its, r, d, dn, kp>) -> Rt.On<its, C.Reader.refill(r, U.U(P.Pow(d))), d, dn, kp>:
  match h:
    case Rt.On{N, ds, w, +m, +n, l, +st, +order, +count, e, en, sk}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : Rt.On<its, C.Reader.refill(_, U.U(P.Pow(d))), d, dn, kp>
      Rt.On{N, ds, w, Sh.M.fill(m, U.U(P.Pow(d))), n, l, st, order, count,
        Equal.cong(S.St, R.Reader, s => R.Reader{s, Da.na(n), st, Ar.arr(U32, order), count, False{}}, C.St.refill(St.st(m), U.U(P.Pow(d))), St.st(Sh.M.fill(m, U.U(P.Pow(d)))), Sh.fill_eq(m, U.U(P.Pow(d)))),
        fill_env(N, ds, w, m, n, l, count, d, dn, kp, en), sk}

def even_app(+ys: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ev: {By.is_even(ys) == True{} : Bool}, hx: {By.is_even(xs) == True{} : Bool}) -> {By.is_even(List.append(&2, Word(8n), ys, xs)) == True{} : Bool}:
  Equal.trans(Bool, By.is_even(List.append(&2, Word(8n), ys, xs)), By.is_even(xs), True{}, By.even_more(ys, xs, ev), hx)

def items_app(+ys: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, -X: Maybe<List<&2, Bk.Item>>, -Y: Maybe<List<&2, Bk.Item>>, ev: {By.is_even(ys) == True{} : Bool}, ei: {By.Items(ys, Some{Nil{}}) == X : Maybe<List<&2, Bk.Item>>}, e: {By.Items(xs, X) == Y : Maybe<List<&2, Bk.Item>>}) ->
  {By.Items(List.append(&2, Word(8n), ys, xs), Some{Nil{}}) == Y : Maybe<List<&2, Bk.Item>>}:
  %Equal.sym(Maybe<List<&2, Bk.Item>>, By.Items(List.append(&2, Word(8n), ys, xs), Some{Nil{}}), By.Items(xs, By.Items(ys, Some{Nil{}})), By.items_more(ys, xs, Some{Nil{}}, ev)) : {_ == Y : Maybe<List<&2, Bk.Item>>}
  %Equal.sym(Maybe<List<&2, Bk.Item>>, By.Items(ys, Some{Nil{}}), X, ei) : {By.Items(xs, _) == Y : Maybe<List<&2, Bk.Item>>}
  e

def read_eq(+ys: List<&2, Word(8n)>, -bs: List<&2, Word(8n)>, -its: List<&2, Bk.Item>, eb: {ys == bs : List<&2, Word(8n)>}, ei: {By.Items(ys, Some{Nil{}}) == Some{its} : Maybe<List<&2, Bk.Item>>}) -> {Bk.Book.read(bs) == Bk.Book.read.done(Some{its}) : Maybe<List<&2, Bk.Def>>}:
  %eb : {Bk.Book.read(_) == Bk.Book.read.done(Some{its}) : Maybe<List<&2, Bk.Def>>}
  %ei : {Bk.Book.read(ys) == Bk.Book.read.done(_) : Maybe<List<&2, Bk.Def>>}
  By.read_items(ys, Some{Nil{}})

def bytes_of(xs: List<&2, Word(8n)>, -r: R.Reader, h: Da.ReOf<r>) -> Da.ReOf<R.Reader.bytes(xs, r)>:
  match h:
    case Da.ReOf{+x, e}:
      %Equal.sym(R.Reader, r, Da.re(x), e) : Da.ReOf<R.Reader.bytes(xs, _)>
      Da.re_of(R.Reader.bytes(xs, Da.re(x)))

def read_core(-r: R.Reader, +xs: List<&2, Word(8n)>, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known, h: Da.ReOf<r>) ->
  {La.Reply.core(C.Core.text(C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, xs)) == C.Core{R.Reader.bytes(xs, C.Reader.refill(r, room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}:
  match h:
    case Da.ReOf{Da.RD{+m, +n, +st, +order, +count, +bad}, e}:
      %Equal.sym(R.Reader, r, Da.re(Da.RD{m, n, st, order, count, bad}), e) : {La.Reply.core(C.Core.text(C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, xs)) == C.Core{R.Reader.bytes(xs, C.Reader.refill(_, room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0} : C.Core}
      By.open_text.eq(m, n, st, order, count, bad, us, room, known, 0, 0, 0, xs)

def text_tk(+ys: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ev: {By.is_even(ys) == True{} : Bool}, +hx: {By.is_even(xs) == True{} : Bool}, -X: Maybe<List<&2, Bk.Item>>, +ei: {By.Items(ys, Some{Nil{}}) == X : Maybe<List<&2, Bk.Item>>},
  +d: Nat, +dn: Nat, -r: R.Reader, +known: Kn.Known, +us: Ar.Tree<U32>, +room: U32, er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, o: Da.ReOf<r>, t: Rt.Tk<By.Items(xs, X), r, d, dn, Some{known}>) ->
  Read<List.append(&2, Word(8n), ys, xs), C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}>:
  match t:
    case Rt.Tk.lost{e}:
      Read.lost{By.open_of(r, o, us, room, known), By.Never{List.append(&2, Word(8n), ys, xs), {==}, even_app(ys, xs, ev, hx), items_app(ys, xs, X, None{}, ev, ei, e)}}
    case Rt.Tk.over{o}:
      Read.shut{Sh.shut_of(r, us, room, known, o)}
    case Rt.Tk.on{+its, e, on}:
      Read.on{Reading{List.append(&2, Word(8n), ys, xs), {==}, even_app(ys, xs, ev, hx), its, items_app(ys, xs, X, Some{its}, ev, ei, e), d, dn, r, known, us, room, on, er, fu, {==}}}

def text_even(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>, +xs: List<&2, Word(8n)>, +hx: {By.is_even(xs) == True{} : Bool}) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  match h:
    case Reading{+ys, eb, +ev, +its, +ei, +d, +dn, r, +known, +us, +room, +on, +er, fu, e}:
      +on2 : Rt.On<its, C.Reader.refill(r, room), d, dn, Some{known}> = (%Equal.sym(U32, room, U.U(P.Pow(d)), er) : Rt.On<its, C.Reader.refill(r, _), d, dn, Some{known}>; fill_on(its, r, d, dn, Some{known}, on))
      %eb : Read<List.append(&2, Word(8n), _, xs), La.Reply.core(C.Core.text(c, xs))>
      %Equal.sym(C.Core, c, C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, e) : Read<List.append(&2, Word(8n), ys, xs), La.Reply.core(C.Core.text(_, xs))>
      %Equal.sym(C.Core, La.Reply.core(C.Core.text(C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, xs)), C.Core{R.Reader.bytes(xs, C.Reader.refill(r, room)), Ar.arr(U32, us), room, known, False{}, 0, 0, 0},
          read_core(r, xs, us, room, known, on_of(its, r, d, dn, Some{known}, on))) : Read<List.append(&2, Word(8n), ys, xs), _>
      text_tk(ys, xs, ev, hx, Some{its}, ei, d, dn, R.Reader.bytes(xs, C.Reader.refill(r, room)), known, us, room, er, fu, bytes_of(xs, C.Reader.refill(r, room), on_of(its, C.Reader.refill(r, room), d, dn, Some{known}, on2)),
        Rp.bytes(xs, Some{its}, C.Reader.refill(r, room), d, dn, Some{known}, Rt.Tk.on{its, {==}, on2}, hx))

def text_if(b: Bool, -bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>, +xs: List<&2, Word(8n)>, hx: {By.is_even(xs) == b : Bool}) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  match b:
    case True{}:
      text_even(bs, c, h, xs, hx)
    case False{}:
      Read.shut{By.open_odd(c, open(bs, c, h), xs, hx)}

def text(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>, +xs: List<&2, Word(8n)>) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  text_if(By.is_even(xs), bs, c, h, xs, {==})

# A question
# ----------

def none_ask(z: Bool, -bs: List<&2, Word(8n)>, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  ez: {Sh.Whole(False{}, m, n, st) == z : Bool}, h: {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match z:
    case True{}:
      As.Asking.idle{True{}, Sh.any_frozen(m, n, st, order, count, False{}, us, room, known, True{}, ez), h}
    case False{}:
      As.Asking.dull{Sh.any_frozen(m, n, st, order, count, False{}, us, room, known, False{}, ez)}

# the rows that the store has, which are live
type Rows.Is<-w: Mg.Rows> is Data:
  Rows.Is{v: Mg.Rows, e: {v == w : Mg.Rows}}

def held(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Rows.Is<w>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, St.Rows.Held{v, e, _}, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      Rows.Is{v, e}

def good_at(-bs: List<&2, Word(8n)>, +N: Mg.Names, +ds: List<&2, Bk.Def>, +w: Mg.Rows, +d: Nat, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  +ez: {Sh.Whole(False{}, m, n, st) == True{} : Bool}, hb: {Bk.Book.read(bs) == Some{ds} : Maybe<List<&2, Bk.Def>>}, ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool},
  er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, +m2: St.M, e: {C.St.freeze(C.St.known(St.st(m), known)) == St.st(m2) : S.St}, +fx: I.Fixed<Rr.Cy(N, ds, w, d)>, +ok: St.Ok<Rr.Cy(N, ds, w, d), w, m2>, eo: {St.World.open(St.M.w(m2)) == True{} : Bool}) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  %Equal.sym(Bool, Sh.Whole(False{}, m, n, st), True{}, ez) : As.Asking<bs, C.Core{R.Reader{C.St.freeze(C.St.known(St.st(m), known)), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, _, 0, 0, 0}>
  %Equal.sym(S.St, C.St.freeze(C.St.known(St.st(m), known)), St.st(m2), e) : As.Asking<bs, C.Core{R.Reader{_, Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, True{}, 0, 0, 0}>
  As.Asking.good{Rr.Cy(N, ds, w, d), hb, Co.Checking{w, m2, us, order, n, count, True{}, room, known, 0, 0, 0, {==}, fx, True{}, ok, eo, Co.sess_of(Rr.Cy(N, ds, w, d), w, m2, ok, Co.fixed_hc(Rr.Cy(N, ds, w, d), fx)), fu, ec, fl, er}}

def good_v(-bs: List<&2, Word(8n)>, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  +ez: {Sh.Whole(False{}, m, n, st) == True{} : Bool}, hb: {Bk.Book.read(bs) == Some{ds} : Maybe<List<&2, Bk.Def>>}, ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool},
  er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, +m2: St.M, e: {C.St.freeze(C.St.known(St.st(m), known)) == St.st(m2) : S.St}, fx: I.Fixed<Rr.Cy(N, ds, w, d)>, ok: St.Ok<Rr.Cy(N, ds, w, d), w, m2>, eo: {St.World.open(St.M.w(m2)) == True{} : Bool}, h: Rows.Is<w>) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match h:
    case Rows.Is{+v, +ev}:
      +wv = Equal.sym(Mg.Rows, v, w, ev)
      good_at(bs, N, ds, v, d, m, n, st, order, count, us, room, known, ez, hb, ec, fl, er, fu, m2, e, (%wv : I.Fixed<Rr.Cy(N, ds, _, d)>; fx), (%wv : St.Ok<Rr.Cy(N, ds, _, d), _, m2>; ok), eo)

def good_go(-bs: List<&2, Word(8n)>, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  +ez: {Sh.Whole(False{}, m, n, st) == True{} : Bool}, hb: {Bk.Book.read(bs) == Some{ds} : Maybe<List<&2, Bk.Def>>}, ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool},
  er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, f: Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))>) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match f:
    case Rr.Frozen{+m2, e, fx, +ok, eo}:
      +h = held(Rr.Cy(N, ds, w, d), w, m2, ok)
      good_v(bs, N, ds, w, d, m, n, st, order, count, us, room, known, ez, hb, ec, fl, er, fu, m2, e, fx, ok, eo, h)

def good_ask(z: Bool, -bs: List<&2, Word(8n)>, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, -dn: Nat, +m: St.M, +n: Da.NM, -l: Se.Lts, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  +ez: {Sh.Whole(False{}, m, n, st) == z : Bool}, hb: {Bk.Book.read(bs) == Some{ds} : Maybe<List<&2, Bk.Def>>}, er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, Some{known}>) ->
  As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match z en:
    case False{} _:
      As.Asking.dull{Sh.any_frozen(m, n, st, order, count, False{}, us, room, known, False{}, ez)}
    case True{} Rt.Env{+ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      good_go(bs, N, ds, w, d, m, n, st, order, count, us, room, known, ez, hb, ec, fl, er, fu, Rk.freeze(N, ds, w, d, m, ok, pl, known, kn, fi, sd))

def freeze_items(its: List<&2, Bk.Item>, -bs: List<&2, Word(8n)>, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, -dn: Nat, +m: St.M, +n: Da.NM, -l: Se.Lts, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  hb: {Bk.Book.read(bs) == Bk.Book.read.done(Some{its}) : Maybe<List<&2, Bk.Def>>}, er: {room == U.U(P.Pow(d)) : U32}, fu: P.Uses<us>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, Some{known}>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match its sk:
    case Nil{} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.defs{es}, Nil{}} Ar.Both{e1, Ar.Both{e2, e3}}:
      good_ask(Sh.Whole(False{}, m, n, st), bs, N, ds, w, d, dn, m, n, l, st, order, count, us, room, known, {==}, (%e2 : {Bk.Book.read(bs) == Some{_} : Maybe<List<&2, Bk.Def>>}; hb), er, fu, en)
    case Con{Bk.Item.defs{es}, Con{_, _}} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.quan{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.nat{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.name{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.names{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.bool{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.term{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)
    case Con{Bk.Item.def{_}, _} _:
      none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb)

def freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case Reading{+ys, eb, ev, +its, ei, +d, dn, r, +known, +us, +room, Rt.On{+N, +ds, w, +m, +n, l, +st, +order, +count, e, en, sk}, er, fu, ec}:
      %Equal.sym(C.Core, c, C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, ec) : As.Asking<bs, C.Core.freeze(_)>
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : As.Asking<bs, C.Core.freeze(C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0})>
      %Equal.sym(C.Core, C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}), Sh.Frozen(m, n, st, order, count, False{}, us, room, known),
          Sh.freeze_eq(m, n, st, order, count, False{}, us, room, known, 0, 0, 0)) : As.Asking<bs, _>
      freeze_items(its, bs, N, ds, w, d, dn, m, n, l, st, order, count, us, room, known, read_eq(ys, bs, its, eb, ei), er, fu, en, sk)
