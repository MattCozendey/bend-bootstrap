import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ../read.bend as R
import ../known.bend as Kn
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./top_nums.bend as T
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./read_rel.bend as Rr
import ./read_seek.bend as Se
import ./read_letter.bend as Rl
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./store_bits.bend as B
import ./read_token.bend as Rt
import ./read_tokname.bend as Tn
import ./store_fill.bend as Fi
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Na
import ./read_new.bend as Re
import ../../../Shared/proofs/order.bend as Or
import ./impl.bend as Simpl

# More tokens
# ===========

type Two<-A: Data, -B: Data> is Data:
  Two{a: A, b: B}

def un_top(-F: U32 -> Data, -G: List<&2, U32> -> Data, -x: U32, -rest: List<&2, U32>, t: Ss.Top<Con{x, rest}, F, G>) -> Two<F(x), G(rest)>:
  match t:
    case Ss.Top{y, r, +e, p, g}:
      Two{(%Equal.sym(U32, x, y, Equal.cong(List<&2, U32>, U32, z => {\{Nil: 0; \{Con: x2 => _ => x2; \{}}} : @z2: List<&2, U32> -> U32}(z), Con{x, rest}, Con{y, r}, e)) : F(_); p),
        (%Equal.sym(List<&2, U32>, rest, r, Equal.cong(List<&2, U32>, List<&2, U32>, z => {\{Nil: Nil{}; \{Con: _ => r2 => r2; \{}}} : @z3: List<&2, U32> -> List<&2, U32>}(z), Con{x, rest}, Con{y, r}, e)) : G(_); g)}

def mat_go(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: Mg.Name, +H: Bk.Term, +M: Bk.Term, +a: U32, +b: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>, +x: U32, h: K.Yes(Mg.Names.has(N, x)), g: {Mg.Names.get(N, x) == k : Mg.Name},
  pb: Mg.Is<N, w, b, M>, ob: K.No(Mg.Ref.is_new(b)), t: Two<Ss.Tm<N, w, a, H>, Ss.Sk(its, st, N, ds, w, l)>) ->
  Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Mat{k, H, M}}, its}}, R.Reader.made(S.Mk.mat(St.st(m), x, a, b), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match t:
    case Two{Ss.Tm{pa, oa}, sk}:
      Rt.tk_made(S.Mk.mat(St.st(m), x, a, b), Bk.Term.Mat{k, H, M}, N, ds, w, m, n, l, order, count, d, dn, kp, its, st, en, sk,
        (%g : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.mat(St.st(m), x, a, b), Bk.Term.Mat{_, H, M});
         Sl.mk_mat(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, a, b, H, M, h, pa, pb, Rt.older(Rr.Cx(N, ds, d), a, {==}, oa), Rt.older(Rr.Cx(N, ds, d), b, {==}, ob))))

def mat_on(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>,
  +k: Mg.Name, +H: Bk.Term, +M: Bk.Term, +a: U32, +b: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>, +x: U32, +h: K.Yes(Mg.Names.has(N, x)), +g: {Mg.Names.get(N, x) == k : Mg.Name},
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
      Rt.Tk.over{Ov.with_mat(m, r, Ov.NamedOut{n, 0, eq, Ov.Out.room{Re.room_no(n, z)}}, order, count, st, a, b)}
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
    case Lb.Listed{_, +m2, +t, T, e, _, _, _, _, _, St.May.dead{el}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Rt.Tk<Some{Con{Bk.Item.names{js}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Rt.Tk.over{Ov.Over.out{m2, n, Con{t, st}, order, count, False{}, Ov.Out.steps{el}, {==}}}
    case Lb.Listed{w2, +m2, +t, T, e, ok2, +la, p, tt, ot, St.May.yes{q}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Rt.Tk<Some{Con{Bk.Item.names{js}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Rt.Tk.on{Con{Bk.Item.names{js}, its}, {==},
        Rt.On{N, ds, w2, m2, n, l, Con{t, st}, order, count, {==}, Rt.env_later(N, ds, w, m, w2, m2, n, l, count, d, dn, kp, la, ok2, en),
          Ss.Top{t, st, {==}, Ss.Ls{(%q : Mg.Labs<N, w2, Mg.Idx(t), _>; p), tt, Rt.not_new(Mg.Ref.is_new(t), ot)}, Ss.sk_rows(its, st, N, ds, w, l, w2, Simpl.ext_of(w, m, w2, m2, la), sk)}}}

def named_label(-r: R.Named, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +k: Mg.Name, +ks: List<&2, Mg.Name>, +a: U32, +its: List<&2, Bk.Item>, +st: List<&2, U32>,
  x: Tn.Nd<ds, w, m, l, count, d, dn, kp, k, Con{Bk.Item.names{ks}, its}, Con{a, st}, r>) ->
  Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.with_name(0n, r, St.st(m), Ar.arr(U32, order), count, st, a, 0), d, dn, kp>:
  match x:
    case Tn.Nd.no{+n, eq, z}:
      Rt.Tk.over{Ov.with_label(m, r, Ov.NamedOut{n, 0, eq, Ov.Out.room{Re.room_no(n, z)}}, order, count, st, a, 0)}
    case Tn.Nd.on{+N, +n, +x, eq, +en, +h, +g, sk}:
      -t1 = S.Mk(St.st(m), 24, 0, x, a, 0, 0)
      %Equal.sym(R.Named, r, R.Named{Da.na(n), x}, eq) : Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.with_name(0n, _, St.st(m), Ar.arr(U32, order), count, st, a, 0), d, dn, kp>
      {\{Two: \{Ss.Ls: pa => ca => oa => sk2 => tk_listed(t1, Con{k, ks}, N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk2, (%g : Lb.Listed<Rr.Cx(N, ds, d), w, m, t1, Con{_, ks}>; Lb.label(Rr.Cx(N, ds, d), w, m, Rt.ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), x, a, ks, pa, ca, h, Rt.older(Rr.Cx(N, ds, d), a, {==}, oa)))); \{}}; \{}} : @t2: Two<Ss.Ls<N, w, a, ks>, Ss.Sk(its, st, N, ds, w, l)> -> Rt.Tk<Some{Con{Bk.Item.names{Con{k, ks}}, its}}, R.Reader.made(t1, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>}(un_top(x => Ss.Ls<N, w, x, ks>, r => Ss.Sk(its, r, N, ds, w, l), a, st, sk))

def new_of(-t: U32, -k: U32, -i: U32, -l: U32, -b: Bool, r: B.RefIs<t, k, i, l, b>) -> {Mg.Ref.is_new(t) == b : Bool}:
  match r:
    case B.RefIs{_, _, _, en}:
      en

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
def cap_inc(+c: U32, +L: U32, h: K.Yes(Nat.is_le(U32.to_nat(c), U32.to_nat(L))), +hl: K.Yes(U32.is_lt(L, 4294967295))) -> {U32.to_nat(U32.inc(c)) == 1n+U32.to_nat(c) : Nat}:
  Na.inc.to(c, 4294967295, (%Equal.sym(Bool, U32.is_lt(c, 4294967295), Nat.is_lt(U32.to_nat(c), U32.to_nat(4294967295)), Na.lt.to(c, 4294967295)) : K.Yes(_); K.le.lt(U32.to_nat(c), U32.to_nat(4294967295), K.le.trans(1n+U32.to_nat(c), 1n+U32.to_nat(L), U32.to_nat(4294967295), K.le.both(U32.to_nat(c), U32.to_nat(L), h), K.lt.le(U32.to_nat(L), U32.to_nat(4294967295), (%Na.lt.to(L, 4294967295) : K.Yes(_); hl))))))

def cap_nat(n: Nat, +L: U32, +hl: K.Yes(U32.is_lt(L, 4294967295)), h: K.Yes(U32.is_lt(CapL(L, n), L))) -> {U32.to_nat(CapL(L, n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +c = CapL(L, p)
      %Equal.sym(U32, U32.min(U32.inc(c), L), Bool.pick(U32, U32.is_lt(U32.inc(c), L), U32.inc(c), L), Or.min.is(U32.inc(c), L)) : {U32.to_nat(_) == 1n+p : Nat}
      By.bool.of(U32.is_lt(U32.inc(c), L), b => @h2: K.Yes(U32.is_lt(Bool.pick(U32, b, U32.inc(c), L), L)) -> {U32.to_nat(Bool.pick(U32, b, U32.inc(c), L)) == 1n+p : Nat}, +hc => h2 => (%cap_nat(p, L, hl, (%Equal.sym(Bool, U32.is_lt(c, L), Nat.is_lt(U32.to_nat(c), U32.to_nat(L)), Na.lt.to(c, L)) : K.Yes(_); K.lt.pred(U32.to_nat(c), U32.to_nat(L), (%cap_inc(c, L, By.nat(p, n2 => K.Yes(Nat.is_le(U32.to_nat(CapL(L, n2)), U32.to_nat(L))), K.le.of_zero(U32.to_nat(L)), p2 => T.min_le(U32.inc(CapL(L, p2)), L)), hl) : K.Yes(Nat.is_lt(_, U32.to_nat(L))); %Na.lt.to(U32.inc(c), L) : K.Yes(_); hc)))) : {U32.to_nat(U32.inc(c)) == 1n+_ : Nat}; cap_inc(c, L, By.nat(p, n2 => K.Yes(Nat.is_le(U32.to_nat(CapL(L, n2)), U32.to_nat(L))), K.le.of_zero(U32.to_nat(L)), p2 => T.min_le(U32.inc(CapL(L, p2)), L)), hl)), hc => h2 => Rl.lt_not({U32.to_nat(L) == 1n+p : Nat}, U32.to_nat(L), (%Na.lt.to(L, L) : K.Yes(_); h2)))((%Or.min.is(U32.inc(c), L) : K.Yes(U32.is_lt(_, L)); h))

def t_mat(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.mat(its), R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.term{+I1}, Con{Bk.Item.term{+I2}, Con{Bk.Item.name{+I3}, +its}}} Ss.Top{+x1, +r1, e1, Ss.Tm{+p1, +o1}, Ss.Top{+x2, +r2, e2, Ss.Tm{+p2, +o2}, Ss.Top{+x3, +r3, e3, +a3, sk}}}:
      -t1: Bk.Item = Bk.Item.term{Bk.Term.Mat{I3, I2, I1}}
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{t1, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Rt.Tk<Some{Con{t1, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, _}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Rt.Tk<Some{Con{t1, its}}, R.Token.high(12n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, _}}), d, dn, kp>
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

def t_byte(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +bt: Word(8n), +its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.byte(its, bt), R.Token.of(6n, Sd.Byte.to_u32(bt), St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.name{+I1}, +its} Ss.Top{+x1, +r1, e1, +a1, sk}:
      -t4 = Ar.arr(U32, order)
      +t3 = Sd.Byte.to_u32(bt)
      +t2: Bk.Item = Bk.Item.name{Con{bt, I1}}
      -t1 = R.Name.byte(Da.na(n), t3, x1)
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{t2, its}}, R.Token.of(6n, t3, St.st(m), Da.na(n), t4, count, _), d, dn, kp>
      By.bool.of(U32.is_zero(t3), z => Rt.Tk<Some{Con{t2, its}}, R.Token.byte.if(z, t3, St.st(m), Da.na(n), t4, count, r1, x1), d, dn, kp>, +ez => Rt.Tk.over{Ov.no(m, n, order, count)}, ez => (+tb = Tn.tb_of(N, ds, w, m, n, l, count, d, dn, kp, en); {\{Rl.Byte.no: +n2 => eq => z2 => Rt.Tk.over{Ov.token_name(m, t1, Ov.NamedOut{n2, 0, eq, Ov.Out.room{Re.room_no(n2, z2)}}, order, count, r1)}; \{Rl.Byte.on: +n2 => +l2 => +x => eq => up => tb2 => at => (%Equal.sym(R.Named, t1, R.Named{Da.na(n2), x}, eq) : Rt.Tk<Some{Con{t2, its}}, R.Token.name(_, St.st(m), t4, count, r1), d, dn, kp>; Rt.tk_push(N, ds, w, m, n2, l2, order, count, d, dn, kp, Tn.env_tb(N, ds, w, m, n, n2, l, l2, count, d, dn, kp, tb2, en), t2, its, x, r1, Ss.Top{x, r1, {==}, at, Ss.sk_sub(its, r1, N, ds, w, l, l2, up, sk)})); \{}}} : @b2: Rl.Byte<l, N, dn, Con{bt, I1}, t1> -> Rt.Tk<Some{Con{t2, its}}, R.Token.name(t1, St.st(m), t4, count, r1), d, dn, kp>}(Rl.byte_tables(n, l, N, dn, tb, bt, x1, I1, ez, a1, tb))))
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

def t_var(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, +its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.var(its), R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Con{Bk.Item.nat{+I1}, +its} Ss.Top{+x1, +r1, e1, +q1, sk}:
      +t2 = S.Ref.var(Ss.Cap(I1))
      +t1: Bk.Item = Bk.Item.term{Bk.Term.Var{I1}}
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      %Equal.sym(U32, x1, Ss.Cap(I1), q1) : Rt.Tk<Some{Con{t1, its}}, R.Token.of(14n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{_, r1}), d, dn, kp>
      By.bool.of(U32.is_lt(Ss.Cap(I1), S.LEVELS()), z2 => Rt.Tk<Some{Con{t1, its}}, R.Reader.var(z2, St.st(m), Da.na(n), Ar.arr(U32, order), count, r1, Ss.Cap(I1)), d, dn, kp>, +ez => Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, t1, its, t2, r1, Ss.Top{t2, r1, {==}, Ss.Tm{(%{(%Equal.sym(U32, Ss.Cap(I1), CapL(S.LEVELS(), I1), cap_eq(I1)) : {U32.to_nat(_) == I1 : Nat}; cap_nat(I1, S.LEVELS(), {==}, (%cap_eq(I1) : K.Yes(U32.is_lt(_, S.LEVELS())); ez))) : {U32.to_nat(Ss.Cap(I1)) == I1 : Nat}} : Mg.Is<N, w, t2, Bk.Term.Var{_}>; Sl.is_var(Rr.Cx(N, ds, d), w, Ss.Cap(I1), ez)), new_of(t2, 23, Ss.Cap(I1), U32.min(U32.inc(Ss.Cap(I1)), 3), False{}, B.var_is(Ss.Cap(I1), U32.min(U32.inc(Ss.Cap(I1)), 3), Si.shape_lt(Ss.Cap(I1), Q.lt.trans(Ss.Cap(I1), S.LEVELS(), 16777216, ez, {==})), Fi.min_shape(U32.inc(Ss.Cap(I1)))))}, sk}), ez => Rt.Tk.over{Ov.no(m, n, order, count)})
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
      +t1 = S.Labels.enum(x1)
      +en = en
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Rt.Tk<Some{Con{Bk.Item.term{Bk.Term.Enu{I1}}, its}}, R.Token.high(10n, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Enu{I1}}, its, t1, r1, Ss.Top{t1, r1, {==}, Ss.Tm{ Lb.enum_as(N, w, x1, t1, I1, S.Ref.at(x1), S.Ref.loose(x1), Mg.Ref.is_new(x1), Q.eq.of(S.Ref.loose(x1), 0, Si.closed_zero(x1, c1)), {==}, {==}, B.enum_is(x1), p1), (%o1 : {Mg.Ref.is_new(t1) == _ : Bool}; new_of(t1, 20, S.Ref.at(x1), S.Ref.loose(x1), Mg.Ref.is_new(x1), B.enum_is(x1)))}, sk})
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
