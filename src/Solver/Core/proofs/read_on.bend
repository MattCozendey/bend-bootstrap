import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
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
import ../../../Shared/proofs/split.bend as Sz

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
    case Reading{_, _, _, _, _, _, _, r, known, us, room, _, _, _, e}:
      As.Shape{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0, e}

def on_of(-its: List<&2, Bk.Item>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, h: Rt.On<its, r, d, dn, kp>) -> Da.ReOf<r>:
  match h:
    case Rt.On{N, _, _, m, n, _, st, order, count, e, _, _}:
      Da.ReOf{Da.RD{m, n, st, order, count, False{}}, e}

def fill_on(-its: List<&2, Bk.Item>, -r: R.Reader, +d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, h: Rt.On<its, r, d, dn, kp>) -> Rt.On<its, C.Reader.refill(r, U.U(P.Pow(d))), d, dn, kp>:
  match h:
    case Rt.On{N, ds, w, +m, +n, l, +st, +order, +count, e, en, sk}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : Rt.On<its, C.Reader.refill(_, U.U(P.Pow(d))), d, dn, kp>
      Rt.On{N, ds, w, Sh.M.fill(m, U.U(P.Pow(d))), n, l, st, order, count,
        Equal.cong(S.St, R.Reader, s => R.Reader{s, Da.na(n), st, Ar.arr(U32, order), count, False{}}, C.St.refill(St.st(m), U.U(P.Pow(d))), St.st(Sh.M.fill(m, U.U(P.Pow(d)))), Sh.fill_eq(m, U.U(P.Pow(d)))),
        {\{Rt.Env: +ok => tb => fd => pl => ec => fl => fi => sd => kn => (+e2 = Equal.sym(St.World, St.M.w(Sh.M.fill(m, U.U(P.Pow(d)))), St.M.w(m), {\{St.M: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @m2: St.M -> {St.M.w(Sh.M.fill(m2, U.U(P.Pow(d)))) == St.M.w(m2) : St.World}}(m)); Rt.Env{Rk.fill(N, ds, w, d, m, ok), tb, (%e2 : P.Full(S.Def, dn, St.World.defs(_)); fd), (%e2 : Ar.All<S.Def, x => {Rr.Def.rule(x) == 0 : U32}, St.World.defs(_)>; pl), ec, fl, fi, sd, kn}); \{}} : @en2: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp> -> Rt.Env<N, ds, w, Sh.M.fill(m, U.U(P.Pow(d))), n, l, count, d, dn, kp>}(en), sk}

def even_app(+ys: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ev: {By.is_even(ys) == True{} : Bool}, hx: {By.is_even(xs) == True{} : Bool}) -> {By.is_even(List.append(&2, Word(8n), ys, xs)) == True{} : Bool}:
  Equal.trans(Bool, By.is_even(List.append(&2, Word(8n), ys, xs)), By.is_even(xs), True{}, By.even_more(ys, xs, ev), hx)

def items_app(+ys: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, -X: Maybe<List<&2, Bk.Item>>, -Y: Maybe<List<&2, Bk.Item>>, ev: {By.is_even(ys) == True{} : Bool}, ei: {By.Items(ys, Some{Nil{}}) == X : Maybe<List<&2, Bk.Item>>}, e: {By.Items(xs, X) == Y : Maybe<List<&2, Bk.Item>>}) ->
  {By.Items(List.append(&2, Word(8n), ys, xs), Some{Nil{}}) == Y : Maybe<List<&2, Bk.Item>>}:
  %Equal.sym(Maybe<List<&2, Bk.Item>>, By.Items(List.append(&2, Word(8n), ys, xs), Some{Nil{}}), By.Items(xs, By.Items(ys, Some{Nil{}})), By.items_more(ys, xs, Some{Nil{}}, ev)) : {_ == Y : Maybe<List<&2, Bk.Item>>}
  %Equal.sym(Maybe<List<&2, Bk.Item>>, By.Items(ys, Some{Nil{}}), X, ei) : {By.Items(xs, _) == Y : Maybe<List<&2, Bk.Item>>}
  e

def text(-bs: List<&2, Word(8n)>, -c: C.Core, +h: Reading<bs, c>, +xs: List<&2, Word(8n)>) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  Sz.bool.of(By.is_even(xs), b => Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>, +hx => {\{Reading: +ys => eb => +ev => +its3 => +ei => +d2 => +dn2 => r2 => +known2 => +us2 => +room2 => +on4 => +er => fu => e5 => (+on2 : Rt.On<its3, C.Reader.refill(r2, room2), d2, dn2, Some{known2}> = (%Equal.sym(U32, room2, U.U(P.Pow(d2)), er) : Rt.On<its3, C.Reader.refill(r2, _), d2, dn2, Some{known2}>; fill_on(its3, r2, d2, dn2, Some{known2}, on4)); %eb : Read<List.append(&2, Word(8n), _, xs), La.Reply.core(C.Core.text(c, xs))>; %Equal.sym(C.Core, c, C.Core{r2, Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}, e5) : Read<List.append(&2, Word(8n), ys, xs), La.Reply.core(C.Core.text(_, xs))>; %Equal.sym(C.Core, La.Reply.core(C.Core.text(C.Core{r2, Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}, xs)), C.Core{R.Reader.bytes(xs, C.Reader.refill(r2, room2)), Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}, {\{Da.ReOf: \{Da.RD: +m => +n => +st => +order => +count => +bad => e3 => (%Equal.sym(R.Reader, r2, Da.re(Da.RD{m, n, st, order, count, bad}), e3) : {La.Reply.core(C.Core.text(C.Core{_, Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}, xs)) == C.Core{R.Reader.bytes(xs, C.Reader.refill(_, room2)), Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0} : C.Core}; By.open_text.eq(m, n, st, order, count, bad, us2, room2, known2, 0, 0, 0, xs)); \{}}; \{}} : @h3: Da.ReOf<r2> -> {La.Reply.core(C.Core.text(C.Core{r2, Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}, xs)) == C.Core{R.Reader.bytes(xs, C.Reader.refill(r2, room2)), Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0} : C.Core}}(on_of(its3, r2, d2, dn2, Some{known2}, on4))) : Read<List.append(&2, Word(8n), ys, xs), _>; {\{Rt.Tk.lost: e4 => Read.lost{By.open_of(R.Reader.bytes(xs, C.Reader.refill(r2, room2)), {\{Da.ReOf: +x => e2 => (%Equal.sym(R.Reader, C.Reader.refill(r2, room2), Da.re(x), e2) : Da.ReOf<R.Reader.bytes(xs, _)>; Da.re_of(R.Reader.bytes(xs, Da.re(x)))); \{}} : @h22: Da.ReOf<C.Reader.refill(r2, room2)> -> Da.ReOf<R.Reader.bytes(xs, C.Reader.refill(r2, room2))>}(on_of(its3, C.Reader.refill(r2, room2), d2, dn2, Some{known2}, on2)), us2, room2, known2), By.Never{List.append(&2, Word(8n), ys, xs), {==}, even_app(ys, xs, ev, hx), items_app(ys, xs, Some{its3}, None{}, ev, ei, e4)}}; \{Rt.Tk.over: o2 => Read.shut{Sh.shut_of(R.Reader.bytes(xs, C.Reader.refill(r2, room2)), us2, room2, known2, o2)}; \{Rt.Tk.on: +its2 => e4 => on3 => Read.on{Reading{List.append(&2, Word(8n), ys, xs), {==}, even_app(ys, xs, ev, hx), its2, items_app(ys, xs, Some{its3}, Some{its2}, ev, ei, e4), d2, dn2, R.Reader.bytes(xs, C.Reader.refill(r2, room2)), known2, us2, room2, on3, er, fu, {==}}}; \{}}}} : @t2: Rt.Tk<By.Items(xs, Some{its3}), R.Reader.bytes(xs, C.Reader.refill(r2, room2)), d2, dn2, Some{known2}> -> Read<List.append(&2, Word(8n), ys, xs), C.Core{R.Reader.bytes(xs, C.Reader.refill(r2, room2)), Ar.arr(U32, us2), room2, known2, False{}, 0, 0, 0}>}(Rp.bytes(xs, Some{its3}, C.Reader.refill(r2, room2), d2, dn2, Some{known2}, Rt.Tk.on{its3, {==}, on2}, hx))); \{}} : @h4: Reading<bs, c> -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>}(h), hx => Read.shut{By.open_odd(c, {\{Reading: _ => _ => _ => its => _ => d => dn => r => +known => +us => +room => on => _ => _ => e => (%Equal.sym(C.Core, c, C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, e) : By.Open<_>; By.open_of(r, on_of(its, r, d, dn, Some{known}, on), us, room, known)); \{}} : @h2: Reading<bs, c> -> By.Open<c>}(h), xs, hx)})

# A question
# ----------

def none_ask(z: Bool, -bs: List<&2, Word(8n)>, +m: St.M, +n: Da.NM, +st: List<&2, U32>, +order: Ar.Tree<U32>, +count: U32, +us: Ar.Tree<U32>, +room: U32, +known: Kn.Known,
  ez: {Sh.Whole(False{}, m, n, st) == z : Bool}, h: {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>:
  match z:
    case True{}:
      As.Asking.idle{z, Sh.any_frozen(m, n, st, order, count, False{}, us, room, known, z, ez), h}
    case False{}:
      As.Asking.dull{Sh.any_frozen(m, n, st, order, count, z, us, room, known, z, ez)}

# the rows that the store has, which are live
type Rows.Is<-w: Mg.Rows> is Data:
  Rows.Is{v: Mg.Rows, e: {v == w : Mg.Rows}}

def freeze(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading<bs, c>) -> As.Asking<bs, C.Core.freeze(c)>:
  match h:
    case Reading{+ys, eb, _, +its, ei, +d, dn, r, +known, +us, +room, Rt.On{+N, +ds, w, +m, +n, l, +st, +order, +count, e, en, sk}, er, fu, ec}:
      %Equal.sym(C.Core, c, C.Core{r, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}, ec) : As.Asking<bs, C.Core.freeze(_)>
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : As.Asking<bs, C.Core.freeze(C.Core{_, Ar.arr(U32, us), room, known, False{}, 0, 0, 0})>
      %Equal.sym(C.Core, C.Core.freeze(C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, Ar.arr(U32, us), room, known, False{}, 0, 0, 0}), Sh.Frozen(m, n, st, order, count, False{}, us, room, known),
          Sh.freeze_eq(m, n, st, order, count, False{}, us, room, known, 0, 0, 0)) : As.Asking<bs, _>
      {\{Nil: hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Con: \{Bk.Item.defs: _ => \{Nil: hb2 => \{Ar.Both: _ => \{Ar.Both: e2 => _ => {\{False: +ez2 => _ => As.Asking.dull{Sh.any_frozen(m, n, st, order, count, False{}, us, room, known, False{}, ez2)}; \{True: +ez2 => \{Rt.Env: +ok => _ => _ => pl => ec2 => fl => fi => sd => kn => {\{Rr.Frozen: +m2 => e3 => +fx => +ok3 => eo => (+h3 = {\{St.Ok: _ => _ => _ => _ => _ => \{St.Rows.Held: v => e22 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => Rows.Is{v, e22}; \{}}; \{}} : @ok2: St.Ok<Rr.Cy(N, ds, w, d), w, m2> -> Rows.Is<w>}(ok3); {\{Rows.Is: +v2 => +ev => (+wv = Equal.sym(Mg.Rows, v2, w, ev); %Equal.sym(Bool, Sh.Whole(False{}, m, n, st), True{}, ez2) : As.Asking<bs, C.Core{R.Reader{C.St.freeze(C.St.known(St.st(m), known)), Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, _, 0, 0, 0}>; %Equal.sym(S.St, C.St.freeze(C.St.known(St.st(m), known)), St.st(m2), e3) : As.Asking<bs, C.Core{R.Reader{_, Da.na(n), Nil{}, Ar.arr(U32, order), count, True{}}, Ar.arr(U32, us), room, known, True{}, 0, 0, 0}>; As.Asking.good{Rr.Cy(N, ds, v2, d), (%e2 : {Bk.Book.read(bs) == Some{_} : Maybe<List<&2, Bk.Def>>}; hb2), Co.Checking{v2, m2, us, order, n, count, True{}, room, known, 0, 0, 0, {==}, (%wv : I.Fixed<Rr.Cy(N, ds, _, d)>; fx), True{}, (%wv : St.Ok<Rr.Cy(N, ds, _, d), _, m2>; ok3), eo, Co.sess_of(Rr.Cy(N, ds, v2, d), v2, m2, (%wv : St.Ok<Rr.Cy(N, ds, _, d), _, m2>; ok3), Co.fixed_hc(Rr.Cy(N, ds, v2, d), (%wv : I.Fixed<Rr.Cy(N, ds, _, d)>; fx))), fu, ec2, fl, er}}); \{}} : @h2: Rows.Is<w> -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>}(h3)); \{}} : @f2: Rr.Frozen<N, ds, w, d, C.St.freeze(C.St.known(St.st(m), known))> -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>}(Rk.freeze(N, ds, w, d, m, ok, pl, known, kn, fi, sd)); \{}}; \{}}} : @z2: Bool -> @+ez2: {Sh.Whole(False{}, m, n, st) == z2 : Bool} -> @en2: Rt.Env<N, ds, w, m, n, l, count, d, dn, Some{known}> -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>}(Sh.Whole(False{}, m, n, st), {==}, en); \{}}; \{}}; \{Con: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{}}}; \{Bk.Item.quan: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.nat: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.name: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.names: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.bool: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.term: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{Bk.Item.def: _ => _ => hb2 => _ => none_ask(Sh.Whole(False{}, m, n, st), bs, m, n, st, order, count, us, room, known, {==}, hb2); \{}}}}}}}}}; \{}}} : @its2: List<&2, Bk.Item> -> @hb2: {Bk.Book.read(bs) == Bk.Book.read.done(Some{its2}) : Maybe<List<&2, Bk.Def>>} -> @sk2: Ss.Sk(its2, st, N, ds, w, l) -> As.Asking<bs, Sh.Frozen(m, n, st, order, count, False{}, us, room, known)>}(its, (%eb : {Bk.Book.read(_) == Bk.Book.read.done(Some{its}) : Maybe<List<&2, Bk.Def>>}; %ei : {Bk.Book.read(ys) == Bk.Book.read.done(_) : Maybe<List<&2, Bk.Def>>}; By.read_items(ys, Some{Nil{}})), sk)
