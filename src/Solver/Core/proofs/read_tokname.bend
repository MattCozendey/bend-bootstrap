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

# Names on the stack
# ==================

# a name gets its number: the state with the names that there are then
type Nd<-ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, -k: Mg.Name, -its: List<&2, Bk.Item>, -st: List<&2, U32>, -r: R.Named> is Data:
  Nd.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Nd.on{
    N: Mg.Names, n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
    h: {Mg.Names.has(N, x) == True{} : Bool}, g: {Mg.Names.get(N, x) == k : Mg.Name}, sk: Ss.Sk(its, st, N, ds, w, l)}

def env_tb(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -n2: Da.NM, -l: Se.Lts, -l2: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, tb2: Rn.Tb<n2, l2, N, dn>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>) ->
  Rt.Env<N, ds, w, m, n2, l2, count, d, dn, kp>:
  match en:
    case Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      Rt.Env{ok, tb2, fd, pl, ec, fl, fi, sd, kn}

def tb_of(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>) -> Rn.Tb<n, l, N, dn>:
  match en:
    case Rt.Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      tb

def nd_go(+N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, -n: Da.NM, +l: Se.Lts, -count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  -i: U32, +k: Mg.Name, a: Rn.At<l, i, k>, +its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l), -r: R.Named, x: Rm.Dense<l, N, dn, k, r>) -> Nd<ds, w, m, l, count, d, dn, kp, k, its, st, r>:
  match x:
    case Rm.Dense.no{n2, eq, z}:
      Nd.no{n2, eq, z}
    case Rm.Dense.old{n2, y, eq, tb, h, g}:
      Nd.on{N, n2, y, eq, env_tb(N, ds, w, m, n, n2, l, l, count, d, dn, kp, tb, en), h, g, sk}
    case Rm.Dense.new{n2, y, eq, tb, h, g, no, lt}:
      Nd.on{Rk.Named(N, k), n2, y, eq, Rt.env_named(N, ds, w, m, n, n2, l, count, d, dn, kp, i, k, a, no, lt, tb, en), h, g,
        Ss.sk_named(its, st, N, ds, w, l, Lb.names_ok(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en)), k, sk)}

def nd(+N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, -count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +i: U32, +k: Mg.Name, +a: Rn.At<l, i, k>, +its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) -> Nd<ds, w, m, l, count, d, dn, kp, k, its, st, R.Name.dense(Da.na(n), i)>:
  +tb = tb_of(N, ds, w, m, n, l, count, d, dn, kp, en)
  nd_go(N, ds, w, m, n, l, count, d, dn, kp, en, i, k, a, its, st, sk, R.Name.dense(Da.na(n), i), Rm.number_tables(n, l, N, dn, tb, i, k, a, tb))

def no_room(-n: Da.NM, z: {Ov.NM.room(n) == 0 : U32}) -> {U32.is_zero(Ov.NM.room(n)) == True{} : Bool}:
  %Equal.sym(U32, Ov.NM.room(n), 0, z) : {U32.is_zero(_) == True{} : Bool}
  {==}

def leaf_en(-t: U32, -k: U32, -i: U32, r: B.RefIs<t, k, i, 0, False{}>) -> {Mg.Ref.is_new(t) == False{} : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      en

# the leaf of the kind kd with the number i has no bit 31
def leaf_old(+kd: U32, +i: U32, h: {U32.is_lt(i, 16777216) == True{} : Bool}, sk: B.Shape5<kd>) -> {Mg.Ref.is_new(S.Ref.leaf(kd, i)) == False{} : Bool}:
  leaf_en(S.Ref.leaf(kd, i), kd, i, B.leaf_is(kd, i, sk, Si.shape_lt(i, h)))

def named_lab(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +k: Mg.Name, +its: List<&2, Bk.Item>, +st: List<&2, U32>, x: Nd<ds, w, m, l, count, d, dn, kp, k, its, st, r>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Lab{k}}, its}}, R.Reader.named(r, St.st(m), Ar.arr(U32, order), count, st, 15), d, dn, kp>:
  match x:
    case Nd.no{+n, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), 0}, eq) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Lab{k}}, its}}, R.Reader.named(_, St.st(m), Ar.arr(U32, order), count, st, 15), d, dn, kp>
      Rt.Tk.over{Ov.Over.out{m, n, Con{S.Ref.leaf(15, 0), st}, order, count, False{}, Ov.Out.room{no_room(n, z)}, {==}}}
    case Nd.on{+N, +n, +x, eq, +en, +h, g, sk}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Lab{k}}, its}}, R.Reader.named(_, St.st(m), Ar.arr(U32, order), count, st, 15), d, dn, kp>
      +sm = Sl.name_small(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, h)
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Lab{k}}, its, S.Ref.leaf(15, x), st,
        Ss.Top{S.Ref.leaf(15, x), st, {==}, Ss.Tm{(%g : Mg.Is<N, w, S.Ref.leaf(15, x), Bk.Term.Lab{_}>; Sl.is_lab(Rr.Cx(N, ds, d), w, x, h, sm)), leaf_old(15, x, sm, B.shape5(15, {==}, B.bits(15)))}, sk})

def named_ref(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +k: Mg.Name, +its: List<&2, Bk.Item>, +st: List<&2, U32>, x: Nd<ds, w, m, l, count, d, dn, kp, k, its, st, r>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Ref{k}}, its}}, R.Reader.named(r, St.st(m), Ar.arr(U32, order), count, st, 3), d, dn, kp>:
  match x:
    case Nd.no{+n, eq, z}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), 0}, eq) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Ref{k}}, its}}, R.Reader.named(_, St.st(m), Ar.arr(U32, order), count, st, 3), d, dn, kp>
      Rt.Tk.over{Ov.Over.out{m, n, Con{S.Ref.leaf(3, 0), st}, order, count, False{}, Ov.Out.room{no_room(n, z)}, {==}}}
    case Nd.on{+N, +n, +x, eq, +en, +h, g, sk}:
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Ref{k}}, its}}, R.Reader.named(_, St.st(m), Ar.arr(U32, order), count, st, 3), d, dn, kp>
      +sm = Sl.name_small(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, h)
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Ref{k}}, its, S.Ref.leaf(3, x), st,
        Ss.Top{S.Ref.leaf(3, x), st, {==}, Ss.Tm{(%g : Mg.Is<N, w, S.Ref.leaf(3, x), Bk.Term.Ref{_}>; Sl.is_ref(Rr.Cx(N, ds, d), w, x, h, sm, St.uncut_open(N, x, St.read_uncut(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), {==})))), leaf_old(3, x, sm, B.shape5(3, {==}, B.bits(3)))}, sk})

def t_lab(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.lab(its), R.Token.high(11n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.name{+I1}, +its} Ss.Top{+x1, +r1, e1, +a1, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Lab{I1}}, its}}, R.Token.high(11n, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      named_lab(R.Name.dense(Da.na(n), x1), ds, w, m, l, order, count, d, dn, kp, I1, its, r1, nd(N, ds, w, m, n, l, count, d, dn, kp, en, x1, I1, a1, its, r1, sk))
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

def t_ref(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.ref(its), R.Token.of(15n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.name{+I1}, +its} Ss.Top{+x1, +r1, e1, +a1, sk}:
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Ref{I1}}, its}}, R.Token.of(15n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      named_ref(R.Name.dense(Da.na(n), x1), ds, w, m, l, order, count, d, dn, kp, I1, its, r1, nd(N, ds, w, m, n, l, count, d, dn, kp, en, x1, I1, a1, its, r1, sk))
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
