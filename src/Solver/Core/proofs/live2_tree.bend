import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_called.bend as Cl
import ./live_ref.bend as Rf
import ./live_walk.bend as W
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nat.bend as Znat
import ../../../Compiler/Naive/proofs/terms.bend as Te
import ./terms.bend as Te2

# The case tree in the walk of the live check
# ===========================================

# The head of a call
# ------------------

# a number of the kind kd takes an argument, or is a call whose head does
def gd.N(+c: St.Ctx, i: Nat, g: L.Guard) -> Lv.Guard:
  R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n)

def TakesK(+kd: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(kd, 9), 4), U32.is_eq(kd, S.K.APL()))

def Hd(T: Bk.Term) -> Bool:
  Te.takes.head(T)

def form_no(-G: Data, +a: Nat, -b: Nat, e: {a == b : Nat}, h: K.No(Nat.is_eq(a, b))) -> G:
  K.ft(G, (%{(%e : K.Yes(Nat.is_eq(a, _)); K.eq.refl(a)) : K.Yes(Nat.is_eq(a, b))} : K.No(_); h))

def hd_leaf(k: Nat, -N: Mg.Names, -x: U32, f: {Mg.Form(k) == 0n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Leaf(N, k, x))):
  Tb.of(~Mg.Form, 0n, k => @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Leaf(N, k, x))), k, f, m => {==}, ((h => K.ff(K.Yes(Hd(Mg.Leaf(N, 3n, x))), h)), (h => {==}), (h => K.ff(K.Yes(Hd(Mg.Leaf(N, 15n, x))), h)), (h => K.ff(K.Yes(Hd(Mg.Leaf(N, 16n, x))), h)), (h => K.ff(K.Yes(Hd(Mg.Leaf(N, 22n, x))), h)), (h => K.ff(K.Yes(Hd(Mg.Leaf(N, 23n, x))), h)), Unit{}))(h)

def hd_a(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, f: {Mg.Form(k) == 1n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Made1(N, k, m, a, X))):
  Tb.of(~Mg.Form, 1n, k => @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Made1(N, k, m, a, X))), k, f, m => {==}, ((h => {==}), (h => {==}), (h => K.ff(K.Yes(Hd(Mg.Made1(N, 19n, m, a, X))), h)), Unit{}))(h)

def hd_b(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, f: {Mg.Form(k) == 2n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Made1(N, k, m, a, X))):
  Tb.of(~Mg.Form, 2n, k => @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Made1(N, k, m, a, X))), k, f, m => {==}, ((h => K.ff(K.Yes(Hd(Mg.Made1(N, 4n, m, a, X))), h)), (h => K.ff(K.Yes(Hd(Mg.Made1(N, 14n, m, a, X))), h)), Unit{}))(h)

def hd_ab(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, ok: K.Yes(Mg.Row.ab.ok(k, m, a, Y)), ih: K.Yes(TakesK(S.Ref.kind(a))) -> K.Yes(Hd(X)), f: {Mg.Form(k) == 3n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Made2(N, k, m, a, X, Y))):
  Tb.of(~Mg.Form, 3n, k => @ok: K.Yes(Mg.Row.ab.ok(k, m, a, Y)) -> @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Made2(N, k, m, a, X, Y))), k, f, m => {==}, ((ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 1n, m, a, X, Y))), h)), (ok => h => ih(ok)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 5n, m, a, X, Y))), h)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 6n, m, a, X, Y))), h)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 8n, m, a, X, Y))), h)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 13n, m, a, X, Y))), h)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 17n, m, a, X, Y))), h)), (ok => h => K.ff(K.Yes(Hd(Mg.Made2(N, 18n, m, a, X, Y))), h)), Unit{}))(ok)(h)

def hd_bc(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, f: {Mg.Form(k) == 4n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Made2(N, k, m, a, X, Y))):
  Tb.of(~Mg.Form, 4n, k => @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Made2(N, k, m, a, X, Y))), k, f, m => {==}, ((h => {==}), Unit{}))(h)

def hd_abc(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, f: {Mg.Form(k) == 5n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(Mg.Made3(k, X, Y, Z))):
  Tb.of(~Mg.Form, 5n, k => @h: K.Yes(TakesK(U.U(k))) -> K.Yes(Hd(Mg.Made3(k, X, Y, Z))), k, f, m => {==}, ((h => K.ff(K.Yes(Hd(Mg.Made3(7n, X, Y, Z))), h)), (h => K.ff(K.Yes(Hd(Mg.Made3(21n, X, Y, Z))), h)), Unit{}))(h)

def hd_labs(k: Nat, -T: Bk.Term, f: {Mg.Form(k) == 6n : Nat}, h: K.Yes(TakesK(U.U(k)))) -> K.Yes(Hd(T)):
  match k:
    case 0n:
      K.ff(K.Yes(Hd(T)), h)
    case 1n:
      K.ff(K.Yes(Hd(T)), h)
    case 2n:
      form_no(K.Yes(Hd(T)), 3n, 6n, f, {==})
    case 3n:
      K.ff(K.Yes(Hd(T)), h)
    case 4n:
      K.ff(K.Yes(Hd(T)), h)
    case 5n:
      K.ff(K.Yes(Hd(T)), h)
    case 6n:
      K.ff(K.Yes(Hd(T)), h)
    case 7n:
      K.ff(K.Yes(Hd(T)), h)
    case 8n:
      K.ff(K.Yes(Hd(T)), h)
    case 9n:
      form_no(K.Yes(Hd(T)), 1n, 6n, f, {==})
    case 10n:
      form_no(K.Yes(Hd(T)), 1n, 6n, f, {==})
    case 11n:
      form_no(K.Yes(Hd(T)), 4n, 6n, f, {==})
    case 12n:
      form_no(K.Yes(Hd(T)), 0n, 6n, f, {==})
    case 13n:
      K.ff(K.Yes(Hd(T)), h)
    case 14n:
      K.ff(K.Yes(Hd(T)), h)
    case 15n:
      K.ff(K.Yes(Hd(T)), h)
    case 16n:
      K.ff(K.Yes(Hd(T)), h)
    case 17n:
      K.ff(K.Yes(Hd(T)), h)
    case 18n:
      K.ff(K.Yes(Hd(T)), h)
    case 19n:
      K.ff(K.Yes(Hd(T)), h)
    case 20n:
      K.ff(K.Yes(Hd(T)), h)
    case 21n:
      K.ff(K.Yes(Hd(T)), h)
    case 22n:
      K.ff(K.Yes(Hd(T)), h)
    case 23n:
      K.ff(K.Yes(Hd(T)), h)
    case 24n+j:
      form_no(K.Yes(Hd(T)), 7n, 6n, f, {==})

# a term of such a kind has a head that takes an argument
def hd_takes(-N: Mg.Names, -w: Mg.Rows, -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +kd: U32, +ek: {kd == S.Ref.kind(t) : U32}, h: K.Yes(TakesK(kd))) -> K.Yes(Hd(T)):
  match p:
    case Mg.Is.leaf{f, _, eq, _}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Leaf(N, U32.to_nat(_), S.Ref.at(t))))
      hd_leaf(U32.to_nat(kd), N, S.Ref.at(t), (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 0n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.a{m, +a, _, _, X, f, _, _, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Made1(N, U32.to_nat(_), m, a, X)))
      hd_a(U32.to_nat(kd), N, m, a, X, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 1n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.b{m, a, _, _, X, f, _, _, _, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, Mg.Knd(t), m, a, X), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Made1(N, U32.to_nat(_), m, a, X)))
      hd_b(U32.to_nat(kd), N, m, a, X, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 2n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.ab{m, +a, _, _, X, Y, f, _, px, _, ok, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Made2(N, U32.to_nat(_), m, a, X, Y)))
      hd_ab(U32.to_nat(kd), N, m, a, X, Y, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : K.Yes(Mg.Row.ab.ok(U32.to_nat(_), m, a, Y)); ok), z => hd_takes(N, w, a, X, px, S.Ref.kind(a), {==}, z), (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 3n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.bc{m, a, _, _, X, Y, f, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, Mg.Knd(t), m, a, X, Y), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Made2(N, U32.to_nat(_), m, a, X, Y)))
      hd_bc(U32.to_nat(kd), N, m, a, X, Y, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 4n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.abc{_, _, _, _, X, Y, Z, f, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, T, Mg.Made3(Mg.Knd(t), X, Y, Z), eq) : K.Yes(Hd(_))
      %ek : K.Yes(Hd(Mg.Made3(U32.to_nat(_), X, Y, Z)))
      hd_abc(U32.to_nat(kd), X, Y, Z, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 5n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))
    case Mg.Is.labs{_, f, _, _, _}:
      hd_labs(U32.to_nat(kd), T, (%Equal.sym(U32, kd, S.Ref.kind(t), ek) : {Mg.Form(U32.to_nat(_)) == 6n : Nat}; f), (%Equal.sym(U32, U.U(U32.to_nat(kd)), kd, U3.back(kd)) : K.Yes(TakesK(_)); h))

# The next argument
# -----------------

def cols_turn(xs: List<&2, Bool>, +acc: List<&2, Bool>, +l: Bool) -> {Lv.Cols.add(L.Bools.turn(xs, acc), l) == L.Bools.turn(xs, Lv.Cols.add(acc, l)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      cols_turn(rest, Con{x, acc}, l)

def cols_len(xs: List<&2, Bool>, +l: Bool) -> {List.length(&2, Bool, Lv.Cols.add(xs, l)) == 1n+List.length(&2, Bool, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %cols_len(rest, l) : {1n+List.length(&2, Bool, Lv.Cols.add(rest, l)) == 1n+_ : Nat}
      {==}

# one more column
def cols_more(+cols: List<&2, Bool>, +l: Bool) -> {List.length(&2, Bool, L.Bools.turn(cols, Con{l, Nil{}})) == 1n+List.length(&2, Bool, L.Bools.turn(cols, Nil{})) : Nat}:
  %cols_turn(cols, Nil{}, l) : {List.length(&2, Bool, _) == 1n+List.length(&2, Bool, L.Bools.turn(cols, Nil{})) : Nat}
  cols_len(L.Bools.turn(cols, Nil{}), l)

# the next argument of the core is the one of the kernel, under a guard that is good for one turn less
type Nexted<-c: St.Ctx, -i: Nat, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -ps: List<&2, L.Tag>, -lv: Bool, -l: U32, -r: L.Next> is Data:
  Nexted{
    tag: L.Tag, g2: L.Guard, ps2: List<&2, L.Tag>, e: {r == L.Next{tag, g2, ps2} : L.Next},
    en: {Lv.Next{R.tg(tag), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, 0n), R.tgs(ps2)} == Lv.Guard.next(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 0n), R.tgs(ps), lv) : Lv.Next},
    ok: W.GuardOk<St.Ctx.N(c), d, most, p, g2, 0n, l>}

def next_new(-c: St.Ctx, -i: Nat, -d: Nat, +most: Nat, +fm: K.Yes(N.fits(32n, most)), +p: Nat, +depth: U32, +tags: List<&2, L.Tag>, +cols: List<&2, Bool>, +n: U32, +hits: L.Hits, +live: Bool, -lv: Bool, el: R.Bl(live, lv), -l: U32,
  gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, L.Guard{depth, tags, cols, n, hits}, 0n, l>
) -> Nexted<c, i, d, most, p, L.Guard{depth, tags, cols, n, hits}, Nil{}, lv, l, L.Next{L.Tag.at{n, L.Path.nil{}}, L.Guard{depth, tags, Con{live, cols}, U32.inc(n), hits}, Nil{}}>:
  match gg:
    case W.GuardOk{hu, ho, +hn, +hm, hl}:
      -t5: Lv.Piece = Lv.Piece{U32.to_nat(n), Nil{}}
      -t4 = L.Bools.turn(cols, Con{live, Nil{}})
      +t3 = L.Bools.turn(cols, Nil{})
      -t2 = R.hs(St.Ctx.N(c), hits)
      -t1: Lv.Next = Lv.Next{Some{t5}, Lv.Guard{St.Ctx.ds(c), i, t4, R.tgs(tags), t2}, Nil{}}
      +len = List.length(&2, Bool, t3)
      +hs: K.Yes(Nat.is_le(Nat.add(1n+len, p), most)) = (%K.add.succ(len, p) : K.Yes(Nat.is_le(_, most)); hm)
      +hi: {U32.to_nat(U32.inc(n)) == 1n+U32.to_nat(n) : Nat} = Cl.inc_to(n, (%Equal.sym(Nat, U32.to_nat(n), len, hn) : K.Yes(N.fits(32n, 1n+_)); N.fits.le(32n, 1n+len, most, K.le.trans(1n+len, Nat.add(1n+len, p), most, K.le.add(1n+len, p), hs), fm)))
      Nexted{L.Tag.at{n, L.Path.nil{}}, L.Guard{depth, tags, Con{live, cols}, U32.inc(n), hits}, Nil{}, {==},
        (%el : {t1 == Lv.Next{Some{Lv.Piece{len, Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(t3, _), R.tgs(tags), t2}, Nil{}} : Lv.Next};
        (%hn : {t1 == Lv.Next{Some{Lv.Piece{_, Nil{}}}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(t3, live), R.tgs(tags), t2}, Nil{}} : Lv.Next};
        (%cols_turn(cols, Nil{}, live) : {Lv.Next{Some{t5}, Lv.Guard{St.Ctx.ds(c), i, _, R.tgs(tags), t2}, Nil{}} == Lv.Next{Some{t5}, Lv.Guard{St.Ctx.ds(c), i, Lv.Cols.add(t3, live), R.tgs(tags), t2}, Nil{}} : Lv.Next}; {==}))),
        W.GuardOk{hu, ho,
          (%Equal.sym(Nat, List.length(&2, Bool, t4), 1n+len, cols_more(cols, live)) : {U32.to_nat(U32.inc(n)) == _ : Nat}; (%hn : {U32.to_nat(U32.inc(n)) == 1n+_ : Nat}; hi)),
          (%Equal.sym(Nat, List.length(&2, Bool, t4), 1n+len, cols_more(cols, live)) : K.Yes(Nat.is_le(Nat.add(_, p), most)); hs), hl}}

def next_is(-c: St.Ctx, -i: Nat, -d: Nat, +most: Nat, +fm: K.Yes(N.fits(32n, most)), +p: Nat, +ps: List<&2, L.Tag>, +g: L.Guard, +live: Bool, -lv: Bool, el: R.Bl(live, lv), -l: U32,
  gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>
) -> Nexted<c, i, d, most, p, g, ps, lv, l, L.Guard.next(ps, g, live)>:
  match ps g:
    case Con{+x, +rest} L.Guard{+depth, +tags, +cols, +n, +hits}:
      Nexted{x, g, rest, {==}, {==}, W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg)}
    case Nil{} L.Guard{+depth, +tags, +cols, +n, +hits}:
      next_new(c, i, d, most, fm, p, depth, tags, cols, n, hits, live, lv, el, l, gg)

# a field of a piece
def field_is(p: L.Tag, -b: Bool) -> {R.tg(L.Tag.in(b, p)) == Lv.Piece.field(R.tg(p), b) : Maybe<&2, Lv.Piece>}:
  match p:
    case L.Tag.none{}:
      {==}
    case L.Tag.at{_, _}:
      {==}

# Turns
# -----

def add_tree(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -ps: List<&2, L.Tag>, -t: U32, -T: Bk.Term, -es: W.Ens,
  pt: St.Is(c, w, t, T), x: W.TermOk<T, U32.to_nat(l)>, y: W.GuardOk<St.Ctx.N(c), d, most, p, g, 0n, l>, +r: W.Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  W.Rest(c, d, most, w, p, U32.to_nat(l), Con{W.En.tree{l, g, ps, t, T}, es}):
  Ar.Both{
    K.and.i(Nat.is_le(U32.to_nat(l), U32.to_nat(l)), W.Es.le(es, U32.to_nat(l)), K.le.refl(U32.to_nat(l)), Lt.fst(W.Yes.le(es, l), W.EsOk(c, d, most, w, p, es), r)),
    Ar.Both{Ar.Both{pt, Ar.Both{x, y}}, r}}

# L.Tree.way of a number of the kind kd
def Tway(+kd: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(kd, S.K.EFQ()), 1n, Bool.pick(Nat, TakesK(kd), 0n, 2n))

def leaf_on(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: K.Yes(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +leaf: Bool, +T: Bk.Term, pt: St.Is(c, w, t, T), gt: W.TermOk<T, U32.to_nat(l)>, lok: W.Leaf.ok(leaf, True{}, t), hl: W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}) -> K.Yes(Lt.Leafy(T))) -> W.Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, True{}, t, W.td(rest)}), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  +t1: W.En = W.En.term{l, g, 0n, True{}, leaf, t, T}
  -t2 = W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t1, rest})
  W.Turn.go{w, m, us, Con{t1, rest}, {==}, ok, Sl.later_refl(w, m), fu,
    Ar.Both{Ar.Both{pt, Ar.Both{gt, Ar.Both{W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), lok}}}, gr},
    +x => St.May.yes{Ar.Both{Lt.Tr.leaf{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), T, W.its.N(c, i, rest), {==}, hl(Lt.snd(Lt.Trace<d, us, t2>, W.Front(Con{t1, rest}), x)), Lt.fst(Lt.Trace<d, us, t2>, W.Front(Con{t1, rest}), x)}, Unit{}}}}

# Calls
# -----

def NotVar(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Var{_}:
      False{}
    case _:
      True{}

# only a term of the kind of the variables is a variable
def not_var(k: Nat, -N: Mg.Names, -w: Mg.Rows, -t: U32, +Y: Bk.Term, v: Mg.Viewed(N, w, t, Mg.Form(k), k, Y)) -> K.Yes(Bool.or(Nat.is_eq(k, 23n), NotVar(Y))):
  match k v:
    case 0n v:
      Empty.absurd(K.Yes(NotVar(Y)), v)
    case 1n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 1n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 2n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 2n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 3n Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 3n, S.Ref.at(t)), eq) : K.Yes(NotVar(_))
      {==}
    case 4n Mg.View1b{_, +a, _, _, X, _, _, ok, eq}:
      {\{Bk.Term.Var: _ => h2 => h2; \{Bk.Term.Ref: _ => h2 => {==}; \{Bk.Term.Ann: _ => _ => h2 => {==}; \{Bk.Term.Let: _ => _ => _ => h2 => {==}; \{Bk.Term.Typ: _ => h2 => {==}; \{Bk.Term.Min: _ => _ => h2 => {==}; \{Bk.Term.All: _ => _ => _ => h2 => {==}; \{Bk.Term.Lam: _ => _ => h2 => {==}; \{Bk.Term.App: _ => _ => _ => h2 => {==}; \{Bk.Term.Sig: _ => _ => _ => h2 => {==}; \{Bk.Term.Tup: _ => _ => _ => h2 => {==}; \{Bk.Term.Prj: _ => h2 => {==}; \{Bk.Term.Enu: _ => h2 => {==}; \{Bk.Term.Lab: _ => h2 => {==}; \{Bk.Term.Mat: _ => _ => _ => h2 => {==}; \{Bk.Term.Efq: h2 => {==}; \{Bk.Term.Eql: _ => _ => _ => h2 => {==}; \{Bk.Term.Rfl: h2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @Y2: Bk.Term -> @h2: K.Yes(Nat.is_eq(Mg.Term.loose(Y2), 0n)) -> K.Yes(NotVar(Y2))}(Y, K.and.l(Nat.is_eq(Mg.Term.loose(Y), 0n), Mg.Term.below(Y, U32.to_nat(a)), (%Equal.sym(Bk.Term, Y, X, eq) : K.Yes(Bool.and(Nat.is_eq(Mg.Term.loose(_), 0n), Mg.Term.below(_, U32.to_nat(a)))); ok)))
    case 5n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 5n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 6n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 6n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 7n Mg.View3{_, _, _, _, X, Y1, Z, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made3(7n, X, Y1, Z), eq) : K.Yes(NotVar(_))
      {==}
    case 8n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 8n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 9n Mg.View1{m, +a, _, _, X, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 9n, m, a, X), eq) : K.Yes(NotVar(_))
      {==}
    case 10n Mg.View1{m, +a, _, _, X, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 10n, m, a, X), eq) : K.Yes(NotVar(_))
      {==}
    case 11n Mg.View2b{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 11n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 12n Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 12n, S.Ref.at(t)), eq) : K.Yes(NotVar(_))
      {==}
    case 13n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 13n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 14n Mg.View1b{m, +a, _, _, X, _, _, ok, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 14n, m, a, X), eq) : K.Yes(NotVar(_))
      By.nat(U32.to_nat(a), n => @z: K.No(Nat.is_eq(n, 0n)) -> K.Yes(NotVar(Mg.Sucs(n, Mg.Names.get(N, 5), Mg.Names.get(N, 4), X))), z => K.ft(K.Yes(NotVar(X)), z), p => z => {==})(Cp.nz(a, K.t.l(a, ok)))
    case 15n Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 15n, S.Ref.at(t)), eq) : K.Yes(NotVar(_))
      {==}
    case 16n Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 16n, S.Ref.at(t)), eq) : K.Yes(NotVar(_))
      {==}
    case 17n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 17n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 18n Mg.View2{m, +a, _, _, X, Y1, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made2(N, 18n, m, a, X, Y1), eq) : K.Yes(NotVar(_))
      {==}
    case 19n Mg.View1{m, +a, _, _, X, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made1(N, 19n, m, a, X), eq) : K.Yes(NotVar(_))
      {==}
    case 20n Mg.ViewL{ks, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Bk.Term.Enu{ks}, eq) : K.Yes(NotVar(_))
      {==}
    case 21n Mg.View3{_, _, _, _, X, Y1, Z, _, _, _, _, eq}:
      %Equal.sym(Bk.Term, Y, Mg.Made3(21n, X, Y1, Z), eq) : K.Yes(NotVar(_))
      {==}
    case 22n Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, Y, Mg.Leaf(N, 22n, S.Ref.at(t)), eq) : K.Yes(NotVar(_))
      {==}
    case 23n Mg.View0{_, _, _}:
      {==}
    case 24n+j v:
      Empty.absurd(K.Yes(NotVar(Y)), v)

# the tag of a variable
def tag0(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, -d: Nat, -most: Nat, -p: Nat, g: L.Guard, +l: U32, +x: U32, gg: W.GuardOk<N, d, most, p, g, 0n, l>) -> {R.tg(L.Guard.tag(g, l, x)) == Lv.Tags.at(Lv.Guard.tags(R.gd(N, ds, i, g, 0n)), U32.to_nat(x)) : Maybe<&2, Lv.Piece>}:
  match gg:
    case W.GuardOk{hu, _, _, _, _}:
      R.tag_at(N, ds, i, g, 0n, l, x, hu)

def node_var(live: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: K.Yes(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +el: R.Bl(live, Ev.Quan.live(Mg.Quan.of(mm))), +xo: W.TermOk<X, U32.to_nat(l)>, +lo: K.Yes(Nat.is_le(1n+U32.to_nat(S.Ref.at(b)), U32.to_nat(l))), +hh: K.Yes(Hd(X))) -> W.Step<c, d, most, i, w, m, p, L.Tree.node.if(live, St.st(m), Ar.arr(U32, us), U32.sub(l, U32.inc(S.Ref.at(b))), L.Todo.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, W.td(rest)}), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Te2.Var.at(b)}}, rest}>:
  match live:
    case True{}:
      +t3 = L.Guard.tag(g, l, S.Ref.at(b))
      -t2: W.En = W.En.tree{l, g, ps, t, Bk.Term.App{Mg.Quan.of(mm), X, Te2.Var.at(b)}}
      +t1: W.En = W.En.tree{l, g, Con{t3, ps}, a, X}
      %Equal.sym(U32, U32.sub(l, U32.inc(S.Ref.at(b))), U.U(Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b)))), W.level_at(l, S.Ref.at(b), lo)) : W.Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), _, L.Todo.tree{l, g, Con{t3, ps}, a, W.td(rest)}), us, Con{t2, rest}>
      W.use_of(c, d, most, i, w, m, ok, p, us, fu, Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), Con{t1, rest}, Lt.snd(K.Yes(W.Es.le(Con{t1, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{t1, rest}), add_tree(c, d, most, w, p, l, g, Con{t3, ps}, a, X, rest, px, xo, W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), gr)), Con{t2, rest},
        us2 => sp => x => St.May.yes{Ar.Both{Lt.Tr.node{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), Mg.Quan.of(mm), X, U32.to_nat(S.Ref.at(b)), Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), W.its.N(c, i, rest), us2, {==}, hh, W.level_is(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), lo),
      W.level_lt(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), P.Pow(d), lo, W.guard_l(St.Ctx.N(c), d, most, 1n+p, g, 0n, l, gg)), Lt.Taken.live{Equal.sym(Bool, live, Ev.Quan.live(Mg.Quan.of(mm)), el), sp},
      (%tag0(St.Ctx.N(c), St.Ctx.ds(c), i, d, most, 1n+p, g, l, S.Ref.at(b), gg) : Lt.Trace<d, us2, Con{Lt.It.tree{U32.to_nat(l), gd.N(c, i, g), Con{_, R.tgs(ps)}, X}, W.its.N(c, i, rest)}>; Lt.fst(Lt.Trace<d, us2, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t1, rest})>, W.Front(Con{t1, rest}), x))}, Unit{}}})
    case False{}:
      +t4: W.En = W.En.tree{l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X}
      W.Turn.go{w, m, us, Con{t4, rest}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(W.Es.le(Con{t4, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{t4, rest}), add_tree(c, d, most, w, p, l, g, Con{L.Guard.tag(g, l, S.Ref.at(b)), ps}, a, X, rest, px, xo, W.guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, gg), gr)),
        x => St.May.yes{Ar.Both{Lt.Tr.node{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), Mg.Quan.of(mm), X, U32.to_nat(S.Ref.at(b)), Nat.sub(U32.to_nat(l), 1n+U32.to_nat(S.Ref.at(b))), W.its.N(c, i, rest), us, {==}, hh, W.level_is(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), lo),
      W.level_lt(U32.to_nat(l), U32.to_nat(S.Ref.at(b)), P.Pow(d), lo, W.guard_l(St.Ctx.N(c), d, most, 1n+p, g, 0n, l, gg)), Lt.Taken.dead{Equal.sym(Bool, live, Ev.Quan.live(Mg.Quan.of(mm)), el), {==}},
      (%tag0(St.Ctx.N(c), St.Ctx.ds(c), i, d, most, 1n+p, g, l, S.Ref.at(b), gg) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), gd.N(c, i, g), Con{_, R.tgs(ps)}, X}, W.its.N(c, i, rest)}>; Lt.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t4, rest})>, W.Front(Con{t4, rest}), x))}, Unit{}}}}

def app_parts(+X: Bk.Term, +Y: Bk.Term, -q: Bk.Quan, +l: Nat, x: W.TermOk<Bk.Term.App{q, X, Y}, l>) -> Ar.Both<W.TermOk<X, l>, W.TermOk<Y, l>>:
  W.of_two(X, Y, Bk.Term.App{q, X, Y}, l, {==}, {==}, x)

# Any part of the case tree
# -------------------------

def way_leaf(-t: U32, -k: Nat, ek: {U.U(k) == S.Ref.kind(t) : U32}, h: {Tway(U.U(k)) == 2n : Nat}) -> {L.Tree.way(t) == 2n : Nat}:
  %ek : {Tway(_) == 2n : Nat}
  h

def tree_leaf(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: K.Yes(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +leaf: Bool, +T: Bk.Term, pt: St.Is(c, w, t, T), gt: W.TermOk<T, U32.to_nat(l)>, ew: {L.Tree.way(t) == 2n : Nat}, lok: W.Leaf.ok(leaf, True{}, t), hl: W.Front(Con{W.En.term{l, g, 0n, True{}, leaf, t, T}, rest}) -> K.Yes(Lt.Leafy(T))) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  %Equal.sym(Nat, L.Tree.way(t), 2n, ew) : W.Step<c, d, most, i, w, m, p, L.Tree.go(_, St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>
  leaf_on(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, leaf, T, pt, gt, lok, hl)

# the kinds that are not told by the kind alone
def leaf_open(-t: U32, -k: Nat, ek: {U.U(k) == S.Ref.kind(t) : U32}, h: K.Yes(Bool.or(U32.is_eq(U.U(k), S.K.APP()), U32.is_eq(U.U(k), S.K.FLT())))) -> W.Leaf.ok(True{}, True{}, t):
  Ar.Both{{==}, (%ek : K.Yes(Bool.or(U32.is_eq(_, S.K.APP()), U32.is_eq(_, S.K.FLT()))); h)}

def tree_at(k: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +rest: W.Ens, +fm: K.Yes(N.fits(32n, most)), +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest), +T: Bk.Term, +pt: St.Is(c, w, t, T), +ek: {U.U(k) == S.Ref.kind(t) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T), +gt: W.TermOk<T, U32.to_nat(l)>) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  match k v:
    case 0n v:
      Empty.absurd(W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>, v)
    case 1n Mg.View2{_, _, _, _, +X, +Y, _, _, _, _, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, True{}, T, pt, gt, way_leaf(t, 1n, ek, {==}), leaf_open(t, 1n, ek, {==}), x => x)
    case 2n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      -t4 = Mg.Quan.of(mm)
      -t3 = Ar.arr(U32, us)
      -t2 = Mg.Made2(St.Ctx.N(c), 2n, mm, a, X, Y)
      -t1: W.En = W.En.tree{l, g, ps, t, Mg.App.of(mm, X, Y)}
      %Equal.sym(Bk.Term, T, t2, eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), t3, l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), t3, l, g, ps, t, W.td(rest)), us, Con{t1, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), t3, l, g, ps, t, W.td(rest)), us, Con{t1, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : W.Step<c, d, most, i, w, m, p, L.Tree.row(2n, _, t3, l, g, ps, t, W.td(rest)), us, Con{t1, rest}>
      By.bool.of(S.Ref.is(b, S.K.VAR()), v3 => W.Step<c, d, most, i, w, m, p, L.Tree.node(v3, St.st(m), t3, l, g, ps, mm, a, b, t, W.td(rest)), us, Con{t1, rest}>, +ev => (+eY = {{\{Mg.View0: _ => eq2 => _ => eq2; \{}} : @v2: Mg.View0<St.Ctx.N(c), b, 23n, Y> -> {Y == Te2.Var.at(b) : Bk.Term}}(Mg.Is.view(St.Ctx.N(c), w, b, Y, py, 23n, (%Q.eq.of(S.Ref.kind(b), 23, ev) : {U32.to_nat(S.Ref.kind(b)) == U32.to_nat(_) : Nat}; {==}))) : {Y == Te2.Var.at(b) : Bk.Term}}; %Equal.sym(Bk.Term, Y, Te2.Var.at(b), eY) : W.Step<c, d, most, i, w, m, p, L.Tree.node(True{}, St.st(m), t3, l, g, ps, mm, a, b, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.App{t4, X, _}}, rest}>; node_var(S.Quan.live(S.Quan.of(mm)), c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, mm, a, b, e, X, px, W.live_of(mm), Lt.fst(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, app_parts(X, Y, t4, U32.to_nat(l), W.term_is(T, t2, U32.to_nat(l), eq, gt))), W.term_lo(Te2.Var.at(b), U32.to_nat(l), W.term_is(Y, Te2.Var.at(b), U32.to_nat(l), eY, Lt.snd(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, app_parts(X, Y, t4, U32.to_nat(l), W.term_is(T, t2, U32.to_nat(l), eq, gt))))), hd_takes(St.Ctx.N(c), w, a, X, px, S.Ref.kind(a), {==}, ok1))), ev => leaf_on(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, Mg.App.of(mm, X, Y), (%eq : St.Is(c, w, t, _); pt), W.term_is(T, t2, U32.to_nat(l), eq, gt), Unit{}, x6 => {\{Bk.Term.Var: w2893 => h2 => K.ff(K.Yes(Lt.Leafy(Bk.Term.App{t4, X, Bk.Term.Var{w2893}})), h2); \{Bk.Term.Ref: _ => h2 => {==}; \{Bk.Term.Ann: _ => _ => h2 => {==}; \{Bk.Term.Let: _ => _ => _ => h2 => {==}; \{Bk.Term.Typ: _ => h2 => {==}; \{Bk.Term.Min: _ => _ => h2 => {==}; \{Bk.Term.All: _ => _ => _ => h2 => {==}; \{Bk.Term.Lam: _ => _ => h2 => {==}; \{Bk.Term.App: _ => _ => _ => h2 => {==}; \{Bk.Term.Sig: _ => _ => _ => h2 => {==}; \{Bk.Term.Tup: _ => _ => _ => h2 => {==}; \{Bk.Term.Prj: _ => h2 => {==}; \{Bk.Term.Enu: _ => h2 => {==}; \{Bk.Term.Lab: _ => h2 => {==}; \{Bk.Term.Mat: _ => _ => _ => h2 => {==}; \{Bk.Term.Efq: h2 => {==}; \{Bk.Term.Eql: _ => _ => _ => h2 => {==}; \{Bk.Term.Rfl: h2 => {==}; \{Bk.Term.Rwt: _ => _ => _ => h2 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @Y2: Bk.Term -> @h2: K.Yes(NotVar(Y2)) -> K.Yes(Lt.Leafy(Bk.Term.App{t4, X, Y2}))}(Y, Bo.or.not(Nat.is_eq(Mg.Knd(b), 23n), NotVar(Y), not_var(Mg.Knd(b), St.Ctx.N(c), w, b, Y, Mg.Is.view.at(St.Ctx.N(c), w, b, Y, py)), (%Znat.eq.to(S.Ref.kind(b), 23) : K.No(_); ev)))))
    case 3n Mg.View0{_, +eq, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 3n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 3n, S.Ref.at(t)), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 4n Mg.View1b{_, _, _, _, +X, _, _, _, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, True{}, T, pt, gt, way_leaf(t, 4n, ek, {==}), leaf_open(t, 4n, ek, {==}), x => x)
    case 5n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 5n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 5n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 6n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 6n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 6n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 7n Mg.View3{_, _, _, _, +X, +Y, +Z, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 7n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made3(7n, X, Y, Z), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 8n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 8n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 8n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 9n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      -t13 = W.EsOk(c, d, most, w, p, rest)
      -t11 = Ar.arr(U32, us)
      -t8 = L.Guard.next(ps, g, S.Quan.live(S.Quan.of(mm)))
      -t7 = U.U(U32.to_nat(l))
      -t10 = P.With(U32, us, t7, S.Quan.of(mm))
      -t5: W.En = W.En.tree{l, g, ps, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}
      %Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 9n, mm, a, X), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), t11, l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), t11, l, g, ps, t, W.td(rest)), us, Con{t5, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), t11, l, g, ps, t, W.td(rest)), us, Con{t5, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : W.Step<c, d, most, i, w, m, p, L.Tree.row(9n, _, t11, l, g, ps, t, W.td(rest)), us, Con{t5, rest}>
      {\{Nexted: +tag => +g2 => +ps2 => er => en => gn => (-t12 = R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, L.Guard.bind(g2, tag), 0n); (+t6: W.En = W.En.tree{U32.inc(l), L.Guard.bind(g2, tag), ps2, a, X}; (%Equal.sym(L.Next, t8, L.Next{tag, g2, ps2}, er) : W.Step<c, d, most, i, w, m, p, L.Tree.lam(_, St.st(m), t11, l, S.Quan.of(mm), a, W.td(rest)), us, Con{t5, rest}>; W.bind(c, d, most, i, w, m, ok, p, us, fu, l, S.Quan.of(mm), Con{t6, rest}, Con{t5, rest}, +h => (+t9 = Znat.inc.to(l, U32.from_nat(P.Pow(d)), h); Ar.Both{Ar.Both{px, Ar.Both{(%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), t9) : W.TermOk<X, _>; W.of_lam(Mg.Quan.of(mm), X, U32.to_nat(l), W.term_is(T, Mg.Made1(St.Ctx.N(c), 9n, mm, a, X), U32.to_nat(l), eq, gt))), {\{L.Guard: +depth => _ => _ => _ => _ => \{W.GuardOk: hu => ho => hn => hm => _ => W.GuardOk{(%Equal.trans(U32, t7, U.U(U32.to_nat(depth)), depth, (%K.add.zero(U32.to_nat(depth)) : {t7 == U.U(_) : U32}; %hu : {t7 == U.U(_) : U32}; {==}), U3.back(depth)) : {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(U32.inc(_)), 0n) : Nat}; %Equal.sym(U32, t7, l, U3.back(l)) : {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(U32.inc(_)), 0n) : Nat}; Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(l)), 0n), U32.to_nat(U32.inc(l)), K.add.zero(U32.to_nat(U32.inc(l))))), ho, hn, hm, (%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), t9) : K.Yes(Nat.is_le(_, P.Pow(d))); K.lt.le(U32.to_nat(l), P.Pow(d), W.lt_uses(d, hd, l, h)))}; \{}}; \{}} : @g3: L.Guard -> @y2: W.GuardOk<St.Ctx.N(c), d, most, p, g3, 0n, l> -> W.GuardOk<St.Ctx.N(c), d, most, p, L.Guard.bind(g3, tag), 0n, U32.inc(l)>}(g2, gn)}}, Ar.Both{W.le_inc(rest, l, t9, Lt.fst(W.Yes.le(rest, l), t13, gr)), Lt.snd(W.Yes.le(rest, l), t13, gr)}}), +h => x3 => St.May.yes{Ar.Both{Lt.Tr.tlam{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), S.Quan.of(mm), X, Lv.Next{R.tg(tag), gd.N(c, i, g2), R.tgs(ps2)}, W.its.N(c, i, rest), {==}, en, W.lt_uses(d, hd, l, h), (%W.its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : K.Yes(_); Lt.fst(W.Yes.le(rest, l), t13, gr)), (%Equal.sym(Lv.Guard, Lv.Guard.bind(gd.N(c, i, g2), R.tg(tag)), t12, R.gd_tag(St.Ctx.N(c), St.Ctx.ds(c), i, g2, tag)) : Lt.Trace<d, t10, Con{Lt.It.tree{1n+U32.to_nat(l), _, R.tgs(ps2), X}, W.its.N(c, i, rest)}>; (%Znat.inc.to(l, U32.from_nat(P.Pow(d)), h) : Lt.Trace<d, t10, Con{Lt.It.tree{_, t12, R.tgs(ps2), X}, W.its.N(c, i, rest)}>; Lt.fst(Lt.Trace<d, t10, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t6, rest})>, W.Front(Con{t6, rest}), x3)))}, Unit{}}})))); \{}} : @z2: Nexted<c, i, d, most, p, g, ps, Ev.Quan.live(Mg.Quan.of(mm)), l, t8> -> W.Step<c, d, most, i, w, m, p, L.Tree.lam(t8, St.st(m), t11, l, S.Quan.of(mm), a, W.td(rest)), us, Con{t5, rest}>}(next_is(c, i, d, most, fm, p, ps, g, S.Quan.live(S.Quan.of(mm)), Ev.Quan.live(Mg.Quan.of(mm)), W.live_of(mm), l, gg))
    case 10n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      -t17 = L.Guard.next(ps, g, True{})
      -t16 = Ar.arr(U32, us)
      -t15: W.En = W.En.tree{l, g, ps, t, Bk.Term.Prj{X}}
      %Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 10n, mm, a, X), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), t16, l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), t16, l, g, ps, t, W.td(rest)), us, Con{t15, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), t16, l, g, ps, t, W.td(rest)), us, Con{t15, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : W.Step<c, d, most, i, w, m, p, L.Tree.row(10n, _, t16, l, g, ps, t, W.td(rest)), us, Con{t15, rest}>
      {\{Nexted: +tag2 => +g22 => +ps22 => er2 => en2 => gn2 => (+t18 = L.Tag.in(False{}, tag2); (+t14: W.En = W.En.tree{l, g22, Con{t18, Con{L.Tag.in(True{}, tag2), ps22}}, a, X}; (%Equal.sym(L.Next, t17, L.Next{tag2, g22, ps22}, er2) : W.Step<c, d, most, i, w, m, p, L.Tree.prj(_, St.st(m), t16, l, a, W.td(rest)), us, Con{t15, rest}>; W.Turn.go{w, m, us, Con{t14, rest}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(W.Es.le(Con{t14, rest}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{t14, rest}), add_tree(c, d, most, w, p, l, g22, Con{t18, Con{L.Tag.in(True{}, tag2), ps22}}, a, X, rest, px, W.of_same(X, Bk.Term.Prj{X}, U32.to_nat(l), {==}, {==}, W.term_is(T, Mg.Made1(St.Ctx.N(c), 10n, mm, a, X), U32.to_nat(l), eq, gt)), gn2, gr)), x4 => St.May.yes{Ar.Both{Lt.Tr.tprj{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), X, Lv.Next{R.tg(tag2), gd.N(c, i, g22), R.tgs(ps22)}, W.its.N(c, i, rest), {==}, en2, (%field_is(tag2, False{}) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), gd.N(c, i, g22), Con{_, Con{Lv.Piece.field(R.tg(tag2), True{}), R.tgs(ps22)}}, X}, W.its.N(c, i, rest)}>; (%field_is(tag2, True{}) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), gd.N(c, i, g22), Con{R.tg(t18), Con{_, R.tgs(ps22)}}, X}, W.its.N(c, i, rest)}>; Lt.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t14, rest})>, W.Front(Con{t14, rest}), x4)))}, Unit{}}}}))); \{}} : @z22: Nexted<c, i, d, most, p, g, ps, True{}, l, t17> -> W.Step<c, d, most, i, w, m, p, L.Tree.prj(t17, St.st(m), t16, l, a, W.td(rest)), us, Con{t15, rest}>}(next_is(c, i, d, most, fm, p, ps, g, True{}, True{}, {==}, l, gg))
    case 11n Mg.View2b{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      -t24 = L.Guard.next(ps, g, True{})
      -t23 = Ar.arr(U32, us)
      -t22 = Mg.Made2(St.Ctx.N(c), 11n, mm, a, X, Y)
      -t21: W.En = W.En.tree{l, g, ps, t, St.Mat.get(c, a, X, Y)}
      %Equal.sym(Bk.Term, T, t22, eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), t23, l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), t23, l, g, ps, t, W.td(rest)), us, Con{t21, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.row(U32.to_nat(_), S.Row.view(St.st(m), t), t23, l, g, ps, t, W.td(rest)), us, Con{t21, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : W.Step<c, d, most, i, w, m, p, L.Tree.row(11n, _, t23, l, g, ps, t, W.td(rest)), us, Con{t21, rest}>
      {\{Nexted: +tag3 => +g23 => +ps23 => er3 => en3 => +gn3 => (+t20: W.En = W.En.tree{l, L.Guard.hit(tag3, a, g23), ps23, b, X}; (+t19: W.En = W.En.tree{l, g23, Con{tag3, ps23}, e, Y}; (%Equal.sym(L.Next, t24, L.Next{tag3, g23, ps23}, er3) : W.Step<c, d, most, i, w, m, p, L.Tree.mat(_, St.st(m), t23, l, a, b, e, W.td(rest)), us, Con{t21, rest}>; W.Turn.go{w, m, us, Con{t20, Con{t19, rest}}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(W.Es.le(Con{t20, Con{t19, rest}}, U32.to_nat(l))), W.EsOk(c, d, most, w, p, Con{t20, Con{t19, rest}}), add_tree(c, d, most, w, p, l, L.Guard.hit(tag3, a, g23), ps23, b, X, Con{t19, rest}, px, Lt.fst(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, W.of_two(X, Y, St.Mat.get(c, a, X, Y), U32.to_nat(l), {==}, {==}, W.term_is(T, t22, U32.to_nat(l), eq, gt))), {\{L.Guard: _ => _ => _ => _ => _ => \{L.Tag.none: y22 => y22; \{L.Tag.at: _ => _ => \{W.GuardOk: hu2 => ho2 => hn2 => hm2 => hl => W.GuardOk{hu2, Ar.Both{ok1, ho2}, hn2, hm2, hl}; \{}}; \{}}}; \{}} : @g4: L.Guard -> @x23: L.Tag -> @y3: W.GuardOk<St.Ctx.N(c), d, most, p, g4, 0n, l> -> W.GuardOk<St.Ctx.N(c), d, most, p, L.Guard.hit(x23, a, g4), 0n, l>}(g23, tag3, gn3), add_tree(c, d, most, w, p, l, g23, Con{tag3, ps23}, e, Y, rest, py, Lt.snd(W.TermOk<X, U32.to_nat(l)>, W.TermOk<Y, U32.to_nat(l)>, W.of_two(X, Y, St.Mat.get(c, a, X, Y), U32.to_nat(l), {==}, {==}, W.term_is(T, t22, U32.to_nat(l), eq, gt))), gn3, gr))), x5 => St.May.yes{Ar.Both{Lt.Tr.tmat{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), Mg.Names.get(St.Ctx.N(c), a), X, Y, Lv.Next{R.tg(tag3), gd.N(c, i, g23), R.tgs(ps23)}, W.its.N(c, i, rest), {==}, en3, (%{\{L.Guard: _ => _ => _ => _ => _ => \{L.Tag.none: {==}; \{L.Tag.at: _ => _ => {==}; \{}}}; \{}} : @g32: L.Guard -> @p22: L.Tag -> {R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, L.Guard.hit(p22, a, g32), 0n) == Lv.Guard.hit(gd.N(c, i, g32), R.tg(p22), Mg.Names.get(St.Ctx.N(c), a)) : Lv.Guard}}(g23, tag3) : Lt.Trace<d, us, Con{Lt.It.tree{U32.to_nat(l), _, R.tgs(ps23), X}, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t19, rest})}>; Lt.fst(Lt.Trace<d, us, W.its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t20, Con{t19, rest}})>, W.Front(Con{t20, Con{t19, rest}}), x5))}, Unit{}}}}))); \{}} : @z23: Nexted<c, i, d, most, p, g, ps, True{}, l, t24> -> W.Step<c, d, most, i, w, m, p, L.Tree.mat(t24, St.st(m), t23, l, a, b, e, W.td(rest)), us, Con{t21, rest}>}(next_is(c, i, d, most, fm, p, ps, g, True{}, True{}, {==}, l, gg))
    case 12n Mg.View0{_, +eq, _}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 12n, S.Ref.at(t)), eq) : W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, _}, rest}>
      %ek : W.Step<c, d, most, i, w, m, p, L.Tree.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, Bk.Term.Efq{}}, rest}>
      W.Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(W.Yes.le(rest, l), W.EsOk(c, d, most, w, p, rest), gr), x2 => St.May.yes{Ar.Both{Lt.Tr.efq{U32.to_nat(l), gd.N(c, i, g), R.tgs(ps), W.its.N(c, i, rest), {==}, Lt.fst(Lt.Trace<d, us, W.its.N(c, i, rest)>, W.Front(rest), x2)}, Unit{}}}}
    case 13n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 13n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 13n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 14n Mg.View1b{+mm, +a, _, _, +X, _, _, +ok1, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 14n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 14n, mm, a, X), eq) : K.Yes(Lt.Leafy(_)); By.nat(U32.to_nat(a), n => @z: K.No(Nat.is_eq(n, 0n)) -> K.Yes(Lt.Leafy(Mg.Sucs(n, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X))), z => K.ft(K.Yes(Lt.Leafy(X)), z), p2 => z => {==})(Cp.nz(a, K.t.l(a, ok1)))))
    case 15n Mg.View0{_, +eq, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 15n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 15n, S.Ref.at(t)), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 16n Mg.View0{_, +eq, _}:
      Rf.free_no(S.Ref.at(t), (%eq : K.Yes(Mg.Term.below(_, 0n)); W.term_be(T, U32.to_nat(l), gt)), W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>)
    case 17n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 17n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 17n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 18n Mg.View2{+mm, +a, _, _, +X, +Y, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 18n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made2(St.Ctx.N(c), 18n, mm, a, X, Y), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 19n Mg.View1{+mm, +a, _, _, +X, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 19n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made1(St.Ctx.N(c), 19n, mm, a, X), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 20n Mg.ViewL{+ks, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 20n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 21n Mg.View3{_, _, _, _, +X, +Y, +Z, _, _, _, _, +eq}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 21n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Made3(21n, X, Y, Z), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 22n Mg.View0{_, +eq, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 22n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 22n, S.Ref.at(t)), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 23n Mg.View0{_, +eq, _}:
      tree_leaf(c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, False{}, T, pt, gt, way_leaf(t, 23n, ek, {==}), Unit{}, x => (%Equal.sym(Bk.Term, T, Mg.Leaf(St.Ctx.N(c), 23n, S.Ref.at(t)), eq) : K.Yes(Lt.Leafy(_)); {==}))
    case 24n+j v:
      Empty.absurd(W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>, v)

# one turn of the walk at a part of the case tree
def tree_go(
  -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat,
  +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +ps: List<&2, L.Tag>, +t: U32, +T: Bk.Term, +rest: W.Ens,
  +no: St.NamesOk<St.Ctx.N(c)>, +fm: K.Yes(N.fits(32n, most)), +pt: St.Is(c, w, t, T), +gt: W.TermOk<T, U32.to_nat(l)>,
  +gg: W.GuardOk<St.Ctx.N(c), d, most, 1n+p, g, 0n, l>, +gr: W.Rest(c, d, most, w, p, U32.to_nat(l), rest)
) -> W.Step<c, d, most, i, w, m, p, L.Tree.go(L.Tree.way(t), St.st(m), Ar.arr(U32, us), l, g, ps, t, W.td(rest)), us, Con{W.En.tree{l, g, ps, t, T}, rest}>:
  tree_at(Mg.Knd(t), c, d, most, i, hd, w, m, ok, p, us, fu, l, g, ps, t, rest, fm, gg, gr, T, pt, U3.back(S.Ref.kind(t)), Mg.Is.view.at(St.Ctx.N(c), w, t, T, pt), gt)
