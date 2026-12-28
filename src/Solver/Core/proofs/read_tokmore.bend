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

# More tokens
# ===========

type Two<-A: Data, -B: Data> is Data:
  Two{a: A, b: B}

def hd(z: List<&2, U32>) -> U32:
  match z:
    case Nil{}:
      0
    case Con{x, _}:
      x

def tl(z: List<&2, U32>) -> List<&2, U32>:
  match z:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def un_top(-F: U32 -> Data, -G: List<&2, U32> -> Data, -x: U32, -rest: List<&2, U32>, t: Ss.Top<Con{x, rest}, F, G>) -> Two<F(x), G(rest)>:
  match t:
    case Ss.Top{y, r, +e, p, g}:
      Two{(%Equal.sym(U32, x, y, Equal.cong(List<&2, U32>, U32, z => hd(z), Con{x, rest}, Con{y, r}, e)) : F(_); p),
        (%Equal.sym(List<&2, U32>, rest, r, Equal.cong(List<&2, U32>, List<&2, U32>, z => tl(z), Con{x, rest}, Con{y, r}, e)) : G(_); g)}

def mat_go(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: Mg.Name, +H: Bk.Term, +M: Bk.Term, +a: U32, +b: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}, g: {Mg.Names.get(N, x) == k : Mg.Name},
  pb: Mg.Is<N, w, b, M>, ob: {Mg.Ref.is_new(b) == False{} : Bool}, t: Two<Ss.Tm<N, w, a, H>, Ss.Sk(its, st, N, ds, w, l)>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{k, H, M}}, its}}, R.Reader.made(S.Mk.mat(St.st(m), x, a, b), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match t:
    case Two{Ss.Tm{pa, oa}, sk}:
      Rt.tk_made(S.Mk.mat(St.st(m), x, a, b), Bk.Term.Mat{k, H, M}, N, ds, w, m, n, l, order, count, d, dn, kp, its, st, en, sk,
        (%g : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.mat(St.st(m), x, a, b), Bk.Term.Mat{_, H, M});
         Sl.mk_mat(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, a, b, H, M, h, pa, pb, Rt.older(Rr.Cx(N, ds, d), a, {==}, oa), Rt.older(Rr.Cx(N, ds, d), b, {==}, ob))))

def mat_on(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: Mg.Name, +H: Bk.Term, +M: Bk.Term, +a: U32, +b: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>, +x: U32, +h: {Mg.Names.has(N, x) == True{} : Bool}, +g: {Mg.Names.get(N, x) == k : Mg.Name},
  t: Two<Ss.Tm<N, w, b, M>, Ss.Top<Con{a, st}, x => Ss.Tm<N, w, x, H>, r => Ss.Sk(its, r, N, ds, w, l)>>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{k, H, M}}, its}}, R.Reader.made(S.Mk.mat(St.st(m), x, a, b), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match t:
    case Two{Ss.Tm{pb, ob}, t}:
      mat_go(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, H, M, a, b, its, st, x, h, g, pb, ob, un_top(x => Ss.Tm<N, w, x, H>, r => Ss.Sk(its, r, N, ds, w, l), a, st, t))

def named_mat(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +k: Mg.Name, +H: Bk.Term, +M: Bk.Term, +a: U32, +b: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>,
  x: Tn.Nd<ds, w, m, l, count, d, dn, kp, k, Con{Bk.Item.term{M}, Con{Bk.Item.term{H}, its}}, Con{b, Con{a, st}}, r>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{k, H, M}}, its}}, R.Reader.with_name(1n, r, St.st(m), Ar.arr(U32, order), count, st, a, b), d, dn, kp>:
  match x:
    case Tn.Nd.no{+n, eq, z}:
      Rt.Tk.over{Ov.with_mat(m, r, Ov.NamedOut{n, 0, eq, Ov.Out.room{Tn.no_room(n, z)}}, order, count, st, a, b)}
    case Tn.Nd.on{+N, +n, +x, eq, +en, +h, +g, sk}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{k, H, M}}, its}}, R.Reader.with_name(1n, _, St.st(m), Ar.arr(U32, order), count, st, a, b), d, dn, kp>
      mat_on(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, H, M, a, b, its, st, x, h, g,
        un_top(x => Ss.Tm<N, w, x, M>, r => Ss.Top<r, x => Ss.Tm<N, w, x, H>, r => Ss.Sk(its, r, N, ds, w, l)>, b, Con{a, st}, sk))

# Lists of names
# --------------

def tk_listed(-r: S.St & U32, +js: List<&2, Mg.Name>, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +its: List<&2, Bk.Item>, +st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l), a: Lb.Listed<Rr.Cx(N, ds, d), w, m, r, js>) ->
  Rt.Tk<Some{Con{Bk.Item.names{js}, its}}, R.Reader.made(r, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match a:
    case Lb.Listed{w2, +m2, +t, T, e, ok2, +la, p, tt, ot, St.May.dead{el}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Rt.Tk<Some{Con{Bk.Item.names{js}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Rt.Tk.over{Ov.Over.out{m2, n, Con{t, st}, order, count, False{}, Ov.Out.steps{el}, {==}}}
    case Lb.Listed{w2, +m2, +t, T, e, ok2, +la, p, tt, ot, St.May.yes{q}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Rt.Tk<Some{Con{Bk.Item.names{js}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Rt.Tk.on{Con{Bk.Item.names{js}, its}, {==},
        Rt.On{N, ds, w2, m2, n, l, Con{t, st}, order, count, {==}, Rt.env_later(N, ds, w, m, w2, m2, n, l, count, d, dn, kp, la, ok2, en),
          Ss.Top{t, st, {==}, Ss.Ls{(%q : Mg.Labs<N, w2, Mg.Idx(t), _>; p), tt, Rt.not_new(Mg.Ref.is_new(t), ot)}, Ss.sk_rows(its, st, N, ds, w, l, w2, Rt.later_ext(w, m, w2, m2, la), sk)}}}

def label_on(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: Mg.Name, +ks: List<&2, Mg.Name>, +a: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}, g: {Mg.Names.get(N, x) == k : Mg.Name},
  t: Two<Ss.Ls<N, w, a, ks>, Ss.Sk(its, st, N, ds, w, l)>) ->
  Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.made(S.Mk(St.st(m), 24, 0, x, a, 0, 0), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match t:
    case Two{Ss.Ls{pa, ca, oa}, sk}:
      tk_listed(S.Mk(St.st(m), 24, 0, x, a, 0, 0), Con{k, ks}, N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk,
        (%g : Lb.Listed<Rr.Cx(N, ds, d), w, m, S.Mk(St.st(m), 24, 0, x, a, 0, 0), Con{_, ks}>;
         Sl.mk_label(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, a, ks, pa, ca, h, Rt.older(Rr.Cx(N, ds, d), a, {==}, oa))))

def named_label(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +k: Mg.Name, +ks: List<&2, Mg.Name>, +a: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>,
  x: Tn.Nd<ds, w, m, l, count, d, dn, kp, k, Con{Bk.Item.names{ks}, its}, Con{a, st}, r>) ->
  Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.with_name(0n, r, St.st(m), Ar.arr(U32, order), count, st, a, 0), d, dn, kp>:
  match x:
    case Tn.Nd.no{+n, eq, z}:
      Rt.Tk.over{Ov.with_label(m, r, Ov.NamedOut{n, 0, eq, Ov.Out.room{Tn.no_room(n, z)}}, order, count, st, a, 0)}
    case Tn.Nd.on{+N, +n, +x, eq, +en, +h, +g, sk}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.with_name(0n, _, St.st(m), Ar.arr(U32, order), count, st, a, 0), d, dn, kp>
      label_on(N, ds, w, m, n, l, order, count, d, dn, kp, en, k, ks, a, its, st, x, h, g, un_top(x => Ss.Ls<N, w, x, ks>, r => Ss.Sk(its, r, N, ds, w, l), a, st, sk))

def new_of(-t: U32, -k: U32, -i: U32, -l: U32, -b: Bool, r: B.RefIs<t, k, i, l, b>) -> {Mg.Ref.is_new(t) == b : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      en

def enum_tm(-N: Mg.Names, -w: Mg.Rows, +x: U32, +ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, Mg.Idx(x), ks>, c: {S.Ref.is_closed(x) == True{} : Bool}, o: {Mg.Ref.is_new(x) == False{} : Bool}) -> Ss.Tm<N, w, S.Labels.enum(x), Bk.Term.Enu{ks}>:
  Ss.Tm{
    Lb.enum_as(N, w, x, S.Labels.enum(x), ks, S.Ref.at(x), S.Ref.loose(x), Mg.Ref.is_new(x), U.zero.eq(S.Ref.loose(x), Si.closed_zero(x, c)), {==}, {==}, B.enum_is(x), p),
    Equal.trans(Bool, Mg.Ref.is_new(S.Labels.enum(x)), Mg.Ref.is_new(x), False{}, new_of(S.Labels.enum(x), 20, S.Ref.at(x), S.Ref.loose(x), Mg.Ref.is_new(x), B.enum_is(x)), o)}

# A byte
# ------

def byte_on(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +bt: Word(8n), +k: Mg.Name, +its: List<&2, Bk.Item>, +st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l), -r: R.Named, b: Rl.Byte<l, N, dn, Con{bt, k}, r>) ->
  Rt.Tk<Some{Con{Bk.Item.name{Con{bt, k}}, its}}, R.Token.name(r, St.st(m), Ar.arr(U32, order), count, st), d, dn, kp>:
  match b:
    case Rl.Byte.no{+n2, eq, z}:
      Rt.Tk.over{Ov.token_name(m, r, Ov.NamedOut{n2, 0, eq, Ov.Out.room{Tn.no_room(n2, z)}}, order, count, st)}
    case Rl.Byte.on{+n2, +l2, +x, eq, up, tb, at}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n2), x}, eq) : Rt.Tk<Some{Con{Bk.Item.name{Con{bt, k}}, its}}, R.Token.name(_, St.st(m), Ar.arr(U32, order), count, st), d, dn, kp>
      Rt.tk_push(N, ds, w, m, n2, l2, order, count, d, dn, kp, Tn.env_tb(N, ds, w, m, n, n2, l, l2, count, d, dn, kp, tb, en), Bk.Item.name{Con{bt, k}}, its, x, st,
        Ss.Top{x, st, {==}, at, Ss.sk_sub(its, st, N, ds, w, l, l2, up, sk)})

def byte_if(z: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +bt: Word(8n), +i: U32, +k: Mg.Name, a: Rn.At<l, i, k>, +its: List<&2, Bk.Item>, +st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l), +ez: {U32.is_zero(Sd.Byte.to_u32(bt)) == z : Bool}) ->
  Rt.Tk<Some{Con{Bk.Item.name{Con{bt, k}}, its}}, R.Token.byte.if(z, Sd.Byte.to_u32(bt), St.st(m), Da.na(n), Ar.arr(U32, order), count, st, i), d, dn, kp>:
  match z:
    case True{}:
      Rt.Tk.over{Ov.no(m, n, order, count)}
    case False{}:
      +tb = Tn.tb_of(N, ds, w, m, n, l, count, d, dn, kp, en)
      byte_on(N, ds, w, m, n, l, order, count, d, dn, kp, en, bt, k, its, st, sk, R.Name.byte(Da.na(n), Sd.Byte.to_u32(bt), i), Rl.byte_tables(n, l, N, dn, tb, bt, i, k, ez, a, tb))

# A variable
# ----------

# the numbers up to a symbolic limit
def CapL(+L: U32, n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.min(U32.inc(CapL(L, p)), L)

def cap_eq(n: Nat) -> {Ss.Cap(n) == CapL(S.LEVELS(), n) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, z => U32.min(U32.inc(z), S.LEVELS()), Ss.Cap(p), CapL(S.LEVELS(), p), cap_eq(p))

def cap_le(+L: U32, n: Nat) -> {Nat.is_le(U32.to_nat(CapL(L, n)), U32.to_nat(L)) == True{} : Bool}:
  match n:
    case 0n:
      K.le.of_zero(U32.to_nat(L))
    case 1n+p:
      T.min_le(U32.inc(CapL(L, p)), L)

def min_as(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      {==}

def cap_go(b: Bool, +c: U32, +L: U32, +p: Nat, +ec: {U32.to_nat(U32.inc(c)) == 1n+U32.to_nat(c) : Nat}, +hc: {U32.is_lt(U32.inc(c), L) == b : Bool}, h: {U32.is_lt(Bool.pick(U32, b, U32.inc(c), L), L) == True{} : Bool},
  f: @g: {U32.is_lt(c, L) == True{} : Bool} -> {U32.to_nat(c) == p : Nat}) -> {U32.to_nat(Bool.pick(U32, b, U32.inc(c), L)) == 1n+p : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), 1n+p, ec, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(c), p,
        f((%Equal.sym(Bool, U32.is_lt(c, L), Nat.is_lt(U32.to_nat(c), U32.to_nat(L)), Lo.lt_nat(c, L)) : {_ == True{} : Bool};
           K.lt.pred(U32.to_nat(c), U32.to_nat(L), (%ec : {Nat.is_lt(_, U32.to_nat(L)) == True{} : Bool}; %Lo.lt_nat(U32.inc(c), L) : {_ == True{} : Bool}; hc))))))
    case False{}:
      Rl.lt_not({U32.to_nat(L) == 1n+p : Nat}, U32.to_nat(L), (%Lo.lt_nat(L, L) : {_ == True{} : Bool}; h))

def le_top(+c: U32, +L: U32, +t: U32, h: {Nat.is_le(U32.to_nat(c), U32.to_nat(L)) == True{} : Bool}, hl: {U32.is_lt(L, t) == True{} : Bool}) -> {U32.is_lt(c, t) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(c, t), Nat.is_lt(U32.to_nat(c), U32.to_nat(t)), Lo.lt_nat(c, t)) : {_ == True{} : Bool}
  K.le.lt(U32.to_nat(c), U32.to_nat(t), K.le.trans(1n+U32.to_nat(c), 1n+U32.to_nat(L), U32.to_nat(t), K.le.both(U32.to_nat(c), U32.to_nat(L), h), K.lt.le(U32.to_nat(L), U32.to_nat(t), (%Lo.lt_nat(L, t) : {_ == True{} : Bool}; hl))))

def cap_inc(+c: U32, +L: U32, h: {Nat.is_le(U32.to_nat(c), U32.to_nat(L)) == True{} : Bool}, +hl: {U32.is_lt(L, 4294967295) == True{} : Bool}) -> {U32.to_nat(U32.inc(c)) == 1n+U32.to_nat(c) : Nat}:
  Lo.inc_nat(c, le_top(c, L, 4294967295, h, hl))

def cap_nat(n: Nat, +L: U32, +hl: {U32.is_lt(L, 4294967295) == True{} : Bool}, h: {U32.is_lt(CapL(L, n), L) == True{} : Bool}) -> {U32.to_nat(CapL(L, n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +c = CapL(L, p)
      %Equal.sym(U32, U32.min(U32.inc(c), L), Bool.pick(U32, U32.is_lt(U32.inc(c), L), U32.inc(c), L), min_as(U32.inc(c), L)) : {U32.to_nat(_) == 1n+p : Nat}
      cap_go(U32.is_lt(U32.inc(c), L), c, L, p, cap_inc(c, L, cap_le(L, p), hl), {==},
        (%min_as(U32.inc(c), L) : {U32.is_lt(_, L) == True{} : Bool}; h), g => cap_nat(p, L, hl, g))

def cap_real(+n: Nat, h: {U32.is_lt(Ss.Cap(n), S.LEVELS()) == True{} : Bool}) -> {U32.to_nat(Ss.Cap(n)) == n : Nat}:
  %Equal.sym(U32, Ss.Cap(n), CapL(S.LEVELS(), n), cap_eq(n)) : {U32.to_nat(_) == n : Nat}
  cap_nat(n, S.LEVELS(), {==}, (%cap_eq(n) : {U32.is_lt(_, S.LEVELS()) == True{} : Bool}; h))

def var_new(+i: U32, h: {U32.is_lt(i, S.LEVELS()) == True{} : Bool}) -> {Mg.Ref.is_new(S.Ref.var(i)) == False{} : Bool}:
  new_of(S.Ref.var(i), 23, i, U32.min(U32.inc(i), 3), False{}, B.var_is(i, U32.min(U32.inc(i), 3), Si.shape_lt(i, Q.lt.trans(i, S.LEVELS(), 16777216, h, {==})), Fi.min_shape(U32.inc(i))))

def var_if(z: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +i: Nat, +its: List<&2, Bk.Item>, +st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l), +ez: {U32.is_lt(Ss.Cap(i), S.LEVELS()) == z : Bool}) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Var{i}}, its}}, R.Reader.var(z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st, Ss.Cap(i)), d, dn, kp>:
  match z:
    case False{}:
      Rt.Tk.over{Ov.no(m, n, order, count)}
    case True{}:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Var{i}}, its, S.Ref.var(Ss.Cap(i)), st,
        Ss.Top{S.Ref.var(Ss.Cap(i)), st, {==}, Ss.Tm{(%cap_real(i, ez) : Mg.Is<N, w, S.Ref.var(Ss.Cap(i)), Bk.Term.Var{_}>; Sl.is_var(Rr.Cx(N, ds, d), w, Ss.Cap(i), ez)), var_new(Ss.Cap(i), ez)}, sk})

def t_mat(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.mat(its), R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.term{+I1}, Con{Bk.Item.term{+I2}, Con{Bk.Item.name{+I3}, +its}}} Ss.Top{+x1, +r1, e1, Ss.Tm{+p1, +o1}, Ss.Top{+x2, +r2, e2, Ss.Tm{+p2, +o2}, Ss.Top{+x3, +r3, e3, +a3, sk}}}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{I3, I2, I1}}, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{I3, I2, I1}}, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, _}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{I3, I2, I1}}, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, _}}), d, dn, kp>
      named_mat(R.Name.dense(Da.na(n), x3), ds, w, m, l, order, count, d, dn, kp, I3, I2, I1, x2, x1, its, r3,
        Tn.nd(N, ds, w, m, n, l, count, d, dn, kp, en, x3, I3, a3, Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, its}}, Con{x1, Con{x2, r3}}, Ss.Top{x1, Con{x2, r3}, {==}, Ss.Tm{p1, o1}, Ss.Top{x2, r3, {==}, Ss.Tm{p2, o2}, sk}}))
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Nil{}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.quan{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.nat{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.name{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.names{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.bool{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.def{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.defs{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Nil{}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.quan{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.nat{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.names{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.bool{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.def{_}, _}}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, Con{Bk.Item.term{_}, Con{Bk.Item.defs{_}, _}}} _:
      Rt.Tk.lost{{==}}

def t_names(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.names(its), R.Token.of(8n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.name{+I1}, Con{Bk.Item.names{+I2}, +its}} Ss.Top{+x1, +r1, e1, +a1, Ss.Top{+x2, +r2, e2, Ss.Ls{+p2, +c2, +o2}, sk}}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.names{Con{I1, I2}}, its}}, R.Token.of(8n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Rt.Tk<Some{Con{Bk.Item.names{Con{I1, I2}}, its}}, R.Token.of(8n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, _}), d, dn, kp>
      named_label(R.Name.dense(Da.na(n), x1), ds, w, m, l, order, count, d, dn, kp, I1, I2, x2, its, r2,
        Tn.nd(N, ds, w, m, n, l, count, d, dn, kp, en, x1, I1, a1, Con{Bk.Item.names{I2}, its}, Con{x2, r2}, Ss.Top{x2, r2, {==}, Ss.Ls{p2, c2, o2}, sk}))
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Nil{}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.quan{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.nat{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.name{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.bool{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.term{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.def{_}, _}} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, Con{Bk.Item.defs{_}, _}} _:
      Rt.Tk.lost{{==}}

def t_byte(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +bt: Word(8n), its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.byte(its, bt), R.Token.of(6n, Sd.Byte.to_u32(bt), St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.name{+I1}, +its} Ss.Top{+x1, +r1, e1, +a1, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.name{Con{bt, I1}}, its}}, R.Token.of(6n, Sd.Byte.to_u32(bt), St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      byte_if(U32.is_zero(Sd.Byte.to_u32(bt)), N, ds, w, m, n, l, order, count, d, dn, kp, en, bt, x1, I1, a1, its, r1, sk, {==})
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}

def t_var(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.var(its), R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.nat{+I1}, +its} Ss.Top{+x1, +r1, e1, +q1, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Var{I1}}, its}}, R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(U32, x1, Ss.Cap(I1), q1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Var{I1}}, its}}, R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{_, r1}), d, dn, kp>
      var_if(U32.is_lt(Ss.Cap(I1), S.LEVELS()), N, ds, w, m, n, l, order, count, d, dn, kp, en, I1, its, r1, sk, {==})
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}

def t_succ(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.succ(its), R.Token.of(4n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.nat{+I1}, +its} Ss.Top{+x1, +r1, e1, +q1, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.nat{1n+I1}, its}}, R.Token.of(4n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(U32, x1, Ss.Cap(I1), q1) : Rt.Tk<Some{Con{Bk.Item.nat{1n+I1}, its}}, R.Token.of(4n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{_, r1}), d, dn, kp>
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.nat{1n+I1}, its, Ss.Cap(1n+I1), r1, Ss.Top{Ss.Cap(1n+I1), r1, {==}, {==}, sk})
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.names{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}

def t_enu(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.enu(its), R.Token.high(10n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.names{+I1}, +its} Ss.Top{+x1, +r1, e1, Ss.Ls{+p1, +c1, +o1}, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Enu{I1}}, its}}, R.Token.high(10n, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Enu{I1}}, its, S.Labels.enum(x1), r1, Ss.Top{S.Labels.enum(x1), r1, {==}, enum_tm(N, w, x1, I1, p1, c1, o1), sk})
    case Nil{} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.quan{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.nat{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.name{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.bool{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.term{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.def{_}, _} _:
      Rt.Tk.lost{{==}}
    case Con{Bk.Item.defs{_}, _} _:
      Rt.Tk.lost{{==}}
