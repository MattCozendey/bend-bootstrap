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

# Tokens that take nothing from the stack
# =======================================

# the letter 0 ends each name
def root_up(-e: Se.Lt, +t: Se.Lts, a: Rn.At<t, 0, Nil{}>) -> Rn.At<Con{e, t}, 0, Nil{}>:
  match a:
    case Rn.At{b, p, n, in}:
      Rn.At{b, p, n, Se.In.there{e, t, in, {==}}}

def at_root(l: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(l, rows), h: {Nat.is_eq(Se.Len(l), 0n) == False{} : Bool}) -> Rn.At<l, 0, Nil{}>:
  match l ok:
    case Nil{} _:
      K.ff(Rn.At<Nil{}, 0, Nil{}>, Equal.sym(Bool, True{}, False{}, h))
    case Con{+e, +t} Se.LtOk.zero{ee, et, at, r}:
      Rn.At{0, 0, 0, Se.In.here{t, (%ee : {Con{e, t} == Con{_, t} : Se.Lts}; {==})}}
    case Con{+e, +t} Se.LtOk.next{i, p, n, bt, kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}:
      root_up(e, t, at_root(t, rows, r, ti))

def root_tb(-n: Da.NM, -l: Se.Lts, -M: Mg.Names, -e: Nat, t: Rn.Tb<n, l, M, e>) -> Rn.At<l, 0, Nil{}>:
  match t:
    case Rn.Tb{rows, heads, dense, d, +v, el, en, hd, he, fr, fh, fd, ok, lk, hv, de, cv, bl, ls, l1, m1, ms}:
      %el : Rn.At<_, 0, Nil{}>
      at_root(v, rows, ok, l1)

def none_labs(-N: Mg.Names, -w: Mg.Rows) -> Ss.Ls<N, w, 0, Nil{}>:
  Ss.Ls{Mg.Labs.none{{==}, {==}}, {==}, {==}}

# the defs begin
def defs_not(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, -X: Maybe<List<&2, Bk.Item>>, -st: List<&2, U32>, x: U32, r: List<&2, U32>, e: {st == Con{x, r} : List<&2, U32>}) ->
  Rt.Tk<X, R.Token.of(11n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Rt.Tk<X, R.Token.of(11n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
  Rt.Tk.over{Ov.no(m, n, order, count)}

def t_begin(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +z: U32, +its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Some{Con{Bk.Item.defs{Nil{}}, its}}, R.Token.of(11n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match its sk:
    case Nil{} Ar.Both{e, ed}:
      %Equal.sym(List<&2, U32>, st, Nil{}, e) : Rt.Tk<Some{[Bk.Item.defs{Nil{}}]}, R.Token.of(11n, z, St.st(m), Da.na(n), Ar.arr(U32, order), count, _), d, dn, kp>
      Rt.Tk.on{[Bk.Item.defs{Nil{}}], {==}, Rt.On{N, ds, w, m, n, l, [0], order, count, {==}, en, Ar.Both{{==}, Ar.Both{Equal.sym(List<&2, Bk.Def>, ds, Nil{}, ed), {==}}}}}
    case Con{Bk.Item.quan{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.quan{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.nat{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.nat{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.name{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.name{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.names{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.names{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.bool{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.bool{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.term{+i}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.term{i}, its}}}, st, x, r, e)
    case Con{Bk.Item.def{Bk.Def{+j, +T, +v, +o}}, +its} Ss.Top{x, r, e, _, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.def{Bk.Def{j, T, v, o}}, its}}}, st, x, r, e)
    case Con{Bk.Item.defs{+i}, +its} Ar.Both{e, _}:
      defs_not(N, ds, w, m, n, l, order, count, d, dn, kp, en, z, Some{Con{Bk.Item.defs{Nil{}}, Con{Bk.Item.defs{i}, its}}}, st, 0, Nil{}, e)

# One token
# =========

def step(t: Nat, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Ar.Tree<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +en: Rt.Env<N, ds, w, m, n, l, count, d, dn, kp>, +bt: Word(8n), +its: List<&2, Bk.Item>, +st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Rt.Tk<Bk.Book.read.token(t, its, bt), R.Token.of(t, Sd.Byte.to_u32(bt), St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match t:
    case 0n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.quan{Bk.Quan.Q0{}}, its, 0, st, Ss.Top{0, st, {==}, {==}, sk})
    case 1n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.quan{Bk.Quan.Q1{}}, its, 1, st, Ss.Top{1, st, {==}, {==}, sk})
    case 2n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.quan{Bk.Quan.Q2{}}, its, 2, st, Ss.Top{2, st, {==}, {==}, sk})
    case 3n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.nat{0n}, its, 0, st, Ss.Top{0, st, {==}, {==}, sk})
    case 4n:
      Tm.t_succ(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 5n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.name{Nil{}}, its, 0, st, Ss.Top{0, st, {==}, root_tb(n, l, N, dn, Tn.tb_of(N, ds, w, m, n, l, count, d, dn, kp, en)), sk})
    case 6n:
      Tm.t_byte(N, ds, w, m, n, l, order, count, d, dn, kp, en, bt, its, st, sk)
    case 7n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.names{Nil{}}, its, 0, st, Ss.Top{0, st, {==}, none_labs(N, w), sk})
    case 8n:
      Tm.t_names(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 9n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.bool{False{}}, its, 0, st, Ss.Top{0, st, {==}, {==}, sk})
    case 10n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.bool{True{}}, its, 1, st, Ss.Top{1, st, {==}, {==}, sk})
    case 11n:
      t_begin(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 12n:
      Td.t_defs(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 13n:
      Td.t_def(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 14n:
      Tm.t_var(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 15n:
      Tn.t_ref(N, ds, w, m, n, l, order, count, d, dn, kp, en, Sd.Byte.to_u32(bt), its, st, sk)
    case 16n:
      Rt.t_ann(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 17n:
      Rt.t_let(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 18n:
      Rt.t_typ(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 19n:
      Rt.t_min(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 20n:
      Rt.t_all(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 21n:
      Rt.t_lam(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 22n:
      Rt.t_app(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 23n:
      Rt.t_sig(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 24n:
      Rt.t_tup(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 25n:
      Rt.t_prj(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 26n:
      Tm.t_enu(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 27n:
      Tn.t_lab(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 28n:
      Tm.t_mat(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 29n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Efq{}}, its, S.EFQ(), st, Ss.Top{S.EFQ(), st, {==}, Ss.Tm{Sl.is_efq(Rr.Cx(N, ds, d), w), {==}}, sk})
    case 30n:
      Rt.t_eql(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 31n:
      Rt.tk_push(N, ds, w, m, n, l, order, count, d, dn, kp, en, Bk.Item.term{Bk.Term.Rfl{}}, its, S.RFL(), st, Ss.Top{S.RFL(), st, {==}, Ss.Tm{Sl.is_rfl(Rr.Cx(N, ds, d), w), {==}}, sk})
    case 32n:
      Rt.t_rwt(N, ds, w, m, n, l, order, count, d, dn, kp, en, its, st, sk)
    case 33n+_:
      Rt.Tk.lost{{==}}

def step_on(-r: R.Reader, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, +its: List<&2, Bk.Item>, h: Rt.On<its, r, d, dn, kp>, +tag: Word(8n), +b: Word(8n)) -> Rt.Tk<Bk.Book.read.token(Word.to_nat(8n, tag), its, b), R.Reader.token(r, tag, b), d, dn, kp>:
  match h:
    case Rt.On{+N, +ds, w, +m, +n, +l, +st, +order, +count, e, +en, sk}:
      %Equal.sym(R.Reader, r, R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}}, e) : Rt.Tk<Bk.Book.read.token(Word.to_nat(8n, tag), its, b), R.Reader.token(_, tag, b), d, dn, kp>
      step(Word.to_nat(8n, tag), N, ds, w, m, n, l, order, count, d, dn, kp, en, b, its, st, sk)

def one(-X: Maybe<List<&2, Bk.Item>>, -r: R.Reader, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, t: Rt.Tk<X, r, d, dn, kp>, +tag: Word(8n), +b: Word(8n)) -> Rt.Tk<Bk.Book.read.step(X, tag, b), R.Reader.token(r, tag, b), d, dn, kp>:
  match t:
    case Rt.Tk.lost{e}:
      Rt.Tk.lost{(%Equal.sym(Maybe<List<&2, Bk.Item>>, X, None{}, e) : {Bk.Book.read.step(_, tag, b) == None{} : Maybe<List<&2, Bk.Item>>}; {==})}
    case Rt.Tk.over{o}:
      Rt.Tk.over{Ov.token(r, o, tag, b)}
    case Rt.Tk.on{+its, e, h}:
      %Equal.sym(Maybe<List<&2, Bk.Item>>, X, Some{its}, e) : Rt.Tk<Bk.Book.read.step(_, tag, b), R.Reader.token(r, tag, b), d, dn, kp>
      step_on(r, d, dn, kp, its, h, tag, b)

# Many tokens
# ===========

def bytes(bs: List<&2, Word(8n)>, -X: Maybe<List<&2, Bk.Item>>, -r: R.Reader, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, t: Rt.Tk<X, r, d, dn, kp>, ev: {By.is_even(bs) == True{} : Bool}) -> Rt.Tk<By.Items(bs, X), R.Reader.bytes(bs, r), d, dn, kp>:
  match bs:
    case Nil{}:
      t
    case Con{x, Nil{}}:
      K.ff(Rt.Tk<By.Items([x], X), R.Reader.bytes([x], r), d, dn, kp>, ev)
    case Con{+tag, Con{+b, rest}}:
      bytes(rest, Bk.Book.read.step(X, tag, b), R.Reader.token(r, tag, b), d, dn, kp, one(X, r, d, dn, kp, t, tag, b), ev)

# the tokens of a body of known.bend
def TokBytes(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(x), TokBytes(rest)}}

def tokens(xs: List<&2, U32>, -X: Maybe<List<&2, Bk.Item>>, -r: R.Reader, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, t: Rt.Tk<X, r, d, dn, kp>) -> Rt.Tk<By.Items(TokBytes(xs), X), Kn.Reader.tokens(xs, r), d, dn, kp>:
  match xs:
    case Nil{}:
      t
    case Con{+x, rest}:
      tokens(rest, Bk.Book.read.step(X, Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(x)), Kn.Reader.token(r, x), d, dn, kp, one(X, r, d, dn, kp, t, Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(x)))
