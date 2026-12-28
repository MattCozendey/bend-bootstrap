import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../store.bend as S
import ../eval.bend as E
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./known_terms.bend as Kn
import ./live_called.bend as Cl

# The head of a call that may be there
# ====================================

# Places in the book
# ------------------

def cmp_shift(C: Nat, -a: Nat, -b: Nat) -> {Nat.cmp(Nat.add(C, a), Nat.add(C, b)) == Nat.cmp(a, b) : Cmp}:
  match C:
    case 0n:
      {==}
    case 1n+p:
      cmp_shift(p, a, b)

def cmp_flip(+C: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Nat.add(a, C), Nat.add(b, C)) == Nat.cmp(a, b) : Cmp}:
  %Equal.sym(Nat, Nat.add(a, C), Nat.add(C, a), K.add.comm(a, C)) : {Nat.cmp(_, Nat.add(b, C)) == Nat.cmp(a, b) : Cmp}
  %Equal.sym(Nat, Nat.add(b, C), Nat.add(C, b), K.add.comm(b, C)) : {Nat.cmp(Nat.add(C, a), _) == Nat.cmp(a, b) : Cmp}
  cmp_shift(C, a, b)

def order_go(+C: Nat, +L: Nat, +a: Nat, +s: Nat, +j: Nat, +i: Nat, ea: {Nat.add(a, L) == Nat.add(j, C) : Nat}, es: {Nat.add(s, L) == Nat.add(i, C) : Nat}) -> {Nat.cmp(a, s) == Nat.cmp(j, i) : Cmp}:
  %cmp_flip(C, j, i) : {Nat.cmp(a, s) == _ : Cmp}
  %cmp_flip(L, a, s) : {_ == Nat.cmp(Nat.add(j, C), Nat.add(i, C)) : Cmp}
  %Equal.sym(Nat, Nat.add(a, L), Nat.add(j, C), ea) : {Nat.cmp(_, Nat.add(s, L)) == Nat.cmp(Nat.add(j, C), Nat.add(i, C)) : Cmp}
  %Equal.sym(Nat, Nat.add(s, L), Nat.add(i, C), es) : {Nat.cmp(Nat.add(j, C), _) == Nat.cmp(Nat.add(j, C), Nat.add(i, C)) : Cmp}
  {==}

def cmp_u(+a: U32, +b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  %R.u_to(a) : {U32.cmp(_, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}
  %R.u_to(b) : {U32.cmp(U.U(U32.to_nat(a)), _) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}
  U.cmp(U32.to_nat(a), U32.to_nat(b), A.fits.u32(a), A.fits.u32(b))

def Off(a: Nat, n: Nat) -> Nat:
  match a:
    case 0n:
      n
    case 1n+p:
      Off(p, K.pred(n))

def off_is(a: Nat, -b: Nat) -> {Off(a, Nat.add(a, b)) == b : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      off_is(p, b)

def order_at(+C: Nat, +a: Nat, +s: Nat, +j: Nat, +i: Nat, -L: Nat, +el: {Off(a, Nat.add(j, C)) == L : Nat}, ea: {Nat.add(a, L) == Nat.add(j, C) : Nat}, es: {Nat.add(s, L) == Nat.add(i, C) : Nat}) -> {Nat.cmp(a, s) == Nat.cmp(j, i) : Cmp}:
  order_go(C, Off(a, Nat.add(j, C)), a, s, j, i,
    (%Equal.sym(Nat, Off(a, Nat.add(j, C)), L, el) : {Nat.add(a, _) == Nat.add(j, C) : Nat}; ea),
    (%Equal.sym(Nat, Off(a, Nat.add(j, C)), L, el) : {Nat.add(s, _) == Nat.add(i, C) : Nat}; es))

def order_x(+x: U32, -L: Nat, +a: Nat, +s: Nat, +j: Nat, +i: Nat, +ea: {Nat.add(a, L) == Nat.add(j, St.Whole(x, j)) : Nat}, es: {Nat.add(s, L) == Nat.add(i, St.Whole(x, i)) : Nat}) -> {Nat.cmp(a, s) == Nat.cmp(j, i) : Cmp}:
  order_at(U32.to_nat(x), a, s, j, i, L,
    (%St.whole_is(x, j) : {Off(a, Nat.add(j, _)) == L : Nat}; (%ea : {Off(a, _) == L : Nat}; off_is(a, L))),
    (%St.whole_is(x, j) : {Nat.add(a, L) == Nat.add(j, _) : Nat}; ea),
    (%St.whole_is(x, i) : {Nat.add(s, L) == Nat.add(i, _) : Nat}; es))

# the places of two defs are in the order of their indexes
def order(-ds: List<&2, Bk.Def>, +a: U32, +s: U32, +j: Nat, +i: Nat, ea: St.Placed(ds, a, j), es: St.Placed(ds, s, i)) -> {U32.cmp(a, s) == Nat.cmp(j, i) : Cmp}:
  Equal.trans(Cmp, U32.cmp(a, s), Nat.cmp(U32.to_nat(a), U32.to_nat(s)), Nat.cmp(j, i), cmp_u(a, s),
    order_x(16777216, List.length(&2, Bk.Def, ds), U32.to_nat(a), U32.to_nat(s), j, i, ea, es))

# Reading the def of a name
# -------------------------

def place_is(+m: St.M, +k: U32) -> {L.Place.of(St.st(m), k) == L.Place{St.st(m), L.Def.place(P.At(S.Def, St.World.defs(St.M.w(m)), k))} : L.Place}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) :
        {L.Place.got(S.World.def.at(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new) ==
          L.Place{St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), L.Def.place(P.At(S.Def, defs, k))} : L.Place}
      {==}

def defs_go(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, r: Nat, -p: Nat, o: St.DefsOk(N, ds, w, defs, Nat.add(r, 1n+p))) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  match r:
    case 0n:
      Ar.Both{l, _} = o
      l
    case 1n+q:
      Ar.Both{_, t} = o
      defs_go(N, ds, w, defs, q, p, t)

def defs_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, +n: Nat, +p: Nat, h: R.Tr(Nat.is_lt(p, n)), o: St.DefsOk(N, ds, w, defs, n)) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  defs_go(N, ds, w, defs, Nat.sub(n, 1n+p), p,
    (%(Equal.sym(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), n, Equal.trans(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), Nat.add(1n+p, Nat.sub(n, 1n+p)), n, K.add.comm(Nat.sub(n, 1n+p), 1n+p), K.le.sub(1n+p, n, K.lt.le(p, n, h)))) : {n == Nat.add(Nat.sub(n, 1n+p), 1n+p) : Nat}) : St.DefsOk(N, ds, w, defs, _);
     o))

def lt_len(a: Nat, N: Mg.Names, b: Nat, h: R.Tr(Nat.is_lt(a, List.length(&2, Mg.Name, N))), g: R.Tr(Nat.is_le(List.length(&2, Mg.Name, N), b))) -> R.Tr(Nat.is_lt(a, b)):
  match a N b:
    case a Nil{} b:
      K.lt.zero(R.Tr(Nat.is_lt(a, b)), a, h)
    case a Con{x, rest} 0n:
      K.zero.succ(R.Tr(Nat.is_lt(a, 0n)), List.length(&2, Mg.Name, rest), Equal.sym(Nat, 1n+List.length(&2, Mg.Name, rest), 0n, K.le.zero(1n+List.length(&2, Mg.Name, rest), g)))
    case 0n Con{x, rest} 1n+b:
      {==}
    case 1n+a Con{x, rest} 1n+b:
      lt_len(a, rest, b, h, g)

def lt_names(-N: Mg.Names, no: St.NamesOk<N>, a: Nat, b: Nat, h: R.Tr(Nat.is_lt(a, List.length(&2, Mg.Name, N))), g: R.Tr(Nat.is_le(List.length(&2, Mg.Name, N), b))) -> R.Tr(Nat.is_lt(a, b)):
  match no:
    case St.NamesOk{k0, more, +eq, df, so}:
      lt_len(a, Con{k0, List.append(&2, Mg.Name, Kn.Kt.names(), more)}, b, (%eq : R.Tr(Nat.is_lt(a, List.length(&2, Mg.Name, _))); h), (%eq : R.Tr(Nat.is_le(List.length(&2, Mg.Name, _), b)); g))

def names_lt(+k: U32, -N: Mg.Names, h: R.Tr(Mg.Names.has(N, k))) -> R.Tr(Nat.is_lt(U32.to_nat(k), List.length(&2, Mg.Name, N))):
  K.and.r(Bool.not(U32.is_zero(k)), Nat.is_lt(U32.to_nat(k), List.length(&2, Mg.Name, N)), h)

def world_def(-c: St.Ctx, -w: Mg.Rows, -m: St.M, no: St.NamesOk<St.Ctx.N(c)>, +k: U32, hk: R.Tr(Mg.Names.has(St.Ctx.N(c), k)), z: St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, St.M.w(m)>) -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, P.At(S.Def, St.World.defs(St.M.w(m)), k)>:
  match z:
    case St.WorldOk{hb, +dn, fd, fn, ln, de, sa, so}:
      %R.u_to(k) : St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, _, P.At(S.Def, St.World.defs(St.M.w(m)), _)>
      defs_at(St.Ctx.N(c), St.Ctx.ds(c), w, St.World.defs(St.M.w(m)), P.Pow(dn), U32.to_nat(k),
        lt_names(St.Ctx.N(c), no, U32.to_nat(k), P.Pow(dn), names_lt(k, St.Ctx.N(c), hk), ln), de)

def state_def(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +k: U32, hk: R.Tr(Mg.Names.has(St.Ctx.N(c), k))) -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, P.At(S.Def, St.World.defs(St.M.w(m)), k)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      world_def(c, w, m, no, k, hk, wk)

# Answers
# -------

def said_yes(-w: Mg.Rows, -m: St.M, -A: Data, -B: Data, f: A -> B, b: Bool, q: St.If<b, St.May<m, A>>) -> St.If<b, St.May<m, B>>:
  match q:
    case St.If.no{e}:
      St.If.no{e}
    case St.If.yes{St.May.dead{e}}:
      St.If.yes{St.May.dead{e}}
    case St.If.yes{St.May.yes{a}}:
      St.If.yes{St.May.yes{f(a)}}

def said_map(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -A: Data, -B: Data, f: A -> B, z: St.Said<c, w, m, r, A>) -> St.Said<c, w, m, r, B>:
  match z:
    case St.Said{w2, +m2, +b, e, ok, la, q}:
      St.Said{w2, m2, b, e, ok, la, said_yes(w2, m2, A, B, f, b, q)}

def lt_eo(-x: Cmp, h: {x == LT{} : Cmp}) -> R.Tr(Cmp.is_lt(x)):
  Equal.cong(Cmp, Bool, Cmp.is_lt, x, LT{}, h)

# The way of a def
# ----------------

def Way(+cu: Cmp) -> Nat:
  Bool.pick(Nat, Cmp.is_lt(cu), 0n, Bool.pick(Nat, Cmp.is_eq(cu), 1n, 2n))

def way_go(cu: Cmp, -c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>) ->
  St.Said<c, w, m, L.Called.go(Way(cu), St.st(m), xs, g, l), R.Tr(Lv.Bool.or_else(Cmp.is_lt(cu), u => Lv.Term.called.own(Cmp.is_eq(cu), u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))))>:
  match cu:
    case LT{}:
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{{==}}}}
    case GT{}:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case EQ{}:
      said_map(c, w, m, L.Down.go(S.Steps.of(l), L.Down{0n, St.st(m), xs, L.Guard.cols(g)}, g, l, 0), Cl.Dq(0n, ys, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n), R.Tr(Cmp.is_lt(Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))),
        h => lt_eo(Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n), h), Cl.down(S.Steps.of(l), 0n, xs, L.Guard.cols(g), c, i, hc, no, g, k, l, hu, ho, fa, 0, w, m, ok, ys, pa, {==}))

def head_open(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -k: Nat, -nm: Mg.Name, -xs: List<&2, Ev.Arg>) ->
  R.Bl(Lv.Term.called.at(Lv.Book.index(ds, nm), i, u => Lv.Arg.descend(xs, R.gd(N, ds, i, g, k), 0n)), Lv.Term.called.head(Bk.Term.Ref{nm}, xs, R.gd(N, ds, i, g, k))):
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      {==}

# the call names the def x of the number q
def def_go(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>,
  +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -q: U32, -x: S.Def, z: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, q, x>, cu: {Mg.Names.cut(St.Ctx.N(c), q) == False{} : Bool}
) -> St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(x)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>:
  match z:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case St.DefOk.out{kc, _, _}:
      St.cut_open(St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(x)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>, Mg.Names.cut(St.Ctx.N(c), q), kc, cu)
    case St.DefOk.shut{sh, +a, t, b, f, e, +j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      %Equal.sym(S.Def, x, S.Def{a, t, b, f}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), Some{j}, gj) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), a}, self, xs, g, l), R.Tr(Lv.Term.called.at(_, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Bool, U32.is_zero(a), False{}, nz) : St.Said<c, w, m, L.Called.go(Bool.pick(Nat, _, 2n, Way(U32.cmp(a, self))), St.st(m), xs, g, l), R.Tr(Lv.Term.called.at(Some{j}, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      +eo = order(St.Ctx.ds(c), a, self, j, i, pl, ps)
      %eo : St.Said<c, w, m, L.Called.go(Way(U32.cmp(a, self)), St.st(m), xs, g, l), R.Tr(Lv.Bool.or_else(Cmp.is_lt(_), u => Lv.Term.called.own(Cmp.is_eq(_), u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))))>
      way_go(U32.cmp(a, self), c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa)
    case St.DefOk.some{+a, t, b, f, e, +j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      %Equal.sym(S.Def, x, S.Def{a, t, b, f}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), Some{j}, gj) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), a}, self, xs, g, l), R.Tr(Lv.Term.called.at(_, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Bool, U32.is_zero(a), False{}, nz) : St.Said<c, w, m, L.Called.go(Bool.pick(Nat, _, 2n, Way(U32.cmp(a, self))), St.st(m), xs, g, l), R.Tr(Lv.Term.called.at(Some{j}, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      +eo = order(St.Ctx.ds(c), a, self, j, i, pl, ps)
      %eo : St.Said<c, w, m, L.Called.go(Way(U32.cmp(a, self)), St.st(m), xs, g, l), R.Tr(Lv.Bool.or_else(Cmp.is_lt(_), u => Lv.Term.called.own(Cmp.is_eq(_), u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))))>
      way_go(U32.cmp(a, self), c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa)

# The head
# --------

def Quiet(H: Bk.Term) -> Bool:
  match H:
    case Bk.Term.App{_, _, _}:
      False{}
    case Bk.Term.Ref{_}:
      False{}
    case _:
      True{}

# L.Called.spine's way of a head of the kind kd
def Head.way(+kd: U32) -> Nat:
  Bool.pick(Nat, Bool.or(U32.is_lt(U32.sub(kd, 1), 2), U32.is_eq(kd, S.K.FLT())), 2n, Bool.pick(Nat, U32.is_eq(kd, S.K.REF()), 0n, 1n))

# a term of the kind kd takes an argument, or is a call whose head does
def Head.takes(+kd: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(kd, 9), 4), U32.is_eq(kd, S.K.APL()))

type Headed<-N: Mg.Names, -h: U32, -H: Bk.Term, -way: Nat, -tk: Bool> is Data:
  Head.ref{ew: {way == 0n : Nat}, ht: {False{} == tk : Bool}, ha: {Mg.Names.has(N, S.Ref.at(h)) == True{} : Bool}, hu: {Mg.Names.cut(N, S.Ref.at(h)) == False{} : Bool}, eq: {H == Bk.Term.Ref{Mg.Names.get(N, S.Ref.at(h))} : Bk.Term}}
  Head.no{ew: {way == 1n : Nat}, hn: {Quiet(H) == True{} : Bool}, ht: {Ev.Term.takes(H) == tk : Bool}}
  Head.halt{ew: {way == 2n : Nat}}

def free_no(x: U32, h: R.Tr(Mg.Name.below(Mg.Free.name(x), 0n)), -G: Type) -> G:
  K.lt.zero(G, List.length(&2, Word(8n), Mg.Zeros(U32.to_nat(x))), h)

def quiet_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, z: R.Fa(Nat.is_eq(n, 0n))) -> R.Tr(Quiet(Mg.Sucs(n, s, u, X))):
  match n:
    case 0n:
      K.ft(R.Tr(Quiet(X)), z)
    case 1n+p:
      {==}

def takes_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, z: R.Fa(Nat.is_eq(n, 0n))) -> {Ev.Term.takes(Mg.Sucs(n, s, u, X)) == False{} : Bool}:
  match n:
    case 0n:
      K.ft({Ev.Term.takes(X) == False{} : Bool}, z)
    case 1n+p:
      {==}

def head_of(k: Nat, -N: Mg.Names, -w: Mg.Rows, +h: U32, -H: Bk.Term, ek: {U.U(k) == S.Ref.kind(h) : U32}, v: Mg.Viewed(N, w, h, Mg.Form(k), k, H), nb: R.Tr(Mg.Term.below(H, 0n))) -> Headed<N, h, H, Head.way(S.Ref.kind(h)), Head.takes(S.Ref.kind(h))>:
  match k v:
    case 0n v:
      Empty.absurd(Headed<N, h, H, Head.way(S.Ref.kind(h)), Head.takes(S.Ref.kind(h))>, v)
    case 1n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.halt{{==}}
    case 2n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.halt{{==}}
    case 3n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.ref{{==}, {==}, K.and.r(S.Ref.is_closed(h), Mg.Names.has(N, S.Ref.at(h)), K.and.r(Bool.not(Mg.Ref.is_new(h)), Bool.and(S.Ref.is_closed(h), Mg.Names.has(N, S.Ref.at(h))), ok)), cu0, eq}
    case 4n Mg.View1b{m, a, b, c, X, r, px, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.halt{{==}}
    case 5n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 5n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 5n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(5n)) : Bool}; {==})}
    case 6n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 6n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 6n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(6n)) : Bool}; {==})}
    case 7n Mg.View3{m, a, b, c, X, Y, Z, r, px, py, pz, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made3(7n, X, Y, Z), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made3(7n, X, Y, Z), eq) : {Ev.Term.takes(_) == Head.takes(U.U(7n)) : Bool}; {==})}
    case 8n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 8n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 8n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(8n)) : Bool}; {==})}
    case 9n Mg.View1{m, a, b, c, X, r, px, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 9n, m, a, X), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 9n, m, a, X), eq) : {Ev.Term.takes(_) == Head.takes(U.U(9n)) : Bool}; {==})}
    case 10n Mg.View1{m, a, b, c, X, r, px, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 10n, m, a, X), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 10n, m, a, X), eq) : {Ev.Term.takes(_) == Head.takes(U.U(10n)) : Bool}; {==})}
    case 11n Mg.View2b{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 11n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 11n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(11n)) : Bool}; {==})}
    case 12n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 12n, S.Ref.at(h)), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 12n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Head.takes(U.U(12n)) : Bool}; {==})}
    case 13n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 13n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 13n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(13n)) : Bool}; {==})}
    case 14n Mg.View1b{m, +a, b, c, X, r, px, +ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 14n, m, a, X), eq) : R.Tr(Quiet(_)); quiet_sucs(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok))))), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 14n, m, a, X), eq) : {Ev.Term.takes(_) == False{} : Bool}; takes_sucs(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok)))))}
    case 15n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 15n, S.Ref.at(h)), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 15n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Head.takes(U.U(15n)) : Bool}; {==})}
    case 16n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      free_no(S.Ref.at(h), (%eq : R.Tr(Mg.Term.below(_, 0n)); nb), Headed<N, h, H, Head.way(U.U(16n)), Head.takes(U.U(16n))>)
    case 17n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 17n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 17n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(17n)) : Bool}; {==})}
    case 18n Mg.View2{m, a, b, c, X, Y, r, px, py, ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 18n, m, a, X, Y), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 18n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Head.takes(U.U(18n)) : Bool}; {==})}
    case 19n Mg.View1{m, a, b, c, X, r, px, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 19n, m, a, X), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 19n, m, a, X), eq) : {Ev.Term.takes(_) == Head.takes(U.U(19n)) : Bool}; {==})}
    case 20n Mg.ViewL{ks, ok, p, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Bk.Term.Enu{ks}, eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Bk.Term.Enu{ks}, eq) : {Ev.Term.takes(_) == Head.takes(U.U(20n)) : Bool}; {==})}
    case 21n Mg.View3{m, a, b, c, X, Y, Z, r, px, py, pz, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made3(21n, X, Y, Z), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made3(21n, X, Y, Z), eq) : {Ev.Term.takes(_) == Head.takes(U.U(21n)) : Bool}; {==})}
    case 22n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 22n, S.Ref.at(h)), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 22n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Head.takes(U.U(22n)) : Bool}; {==})}
    case 23n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 23n, S.Ref.at(h)), eq) : R.Tr(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 23n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Head.takes(U.U(23n)) : Bool}; {==})}
    case 24n+j v:
      Empty.absurd(Headed<N, h, H, Head.way(S.Ref.kind(h)), Head.takes(S.Ref.kind(h))>, v)

def quiet_called(H: Bk.Term, -xs: List<&2, Ev.Arg>, -g: Lv.Guard, h: R.Tr(Quiet(H))) -> R.Tr(Lv.Term.called.head(Ev.Term.head(H), xs, g)):
  match H:
    case Bk.Term.Var{a0}:
      {==}
    case Bk.Term.Ref{a0}:
      K.ff(R.Tr(Lv.Term.called.head(Ev.Term.head(Bk.Term.Ref{a0}), xs, g)), h)
    case Bk.Term.Ann{a0, a1}:
      {==}
    case Bk.Term.Let{a0, a1, a2}:
      {==}
    case Bk.Term.Typ{a0}:
      {==}
    case Bk.Term.Min{a0, a1}:
      {==}
    case Bk.Term.All{a0, a1, a2}:
      {==}
    case Bk.Term.Lam{a0, a1}:
      {==}
    case Bk.Term.App{a0, a1, a2}:
      K.ff(R.Tr(Lv.Term.called.head(Ev.Term.head(Bk.Term.App{a0, a1, a2}), xs, g)), h)
    case Bk.Term.Sig{a0, a1, a2}:
      {==}
    case Bk.Term.Tup{a0, a1, a2}:
      {==}
    case Bk.Term.Prj{a0}:
      {==}
    case Bk.Term.Enu{a0}:
      {==}
    case Bk.Term.Lab{a0}:
      {==}
    case Bk.Term.Mat{a0, a1, a2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a0, a1, a2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{a0, a1, a2}:
      {==}

# Calls
# -----

# the number of the head of a spine
def Spine.h(x: E.Spine) -> U32:
  match x:
    case E.Spine{s, h, xs, call}:
      h

def Tk(t: U32) -> Bool:
  Head.takes(S.Ref.kind(t))

type Called<-c: St.Ctx, -w: Mg.Rows, -h: U32, -tk: Bool> is Data:
  Called{m: U32, a: U32, b: U32, e: U32, X: Bk.Term, -T: Bk.Term, r: Mg.Rowed<w, h, m, a, b, e, T>, px: St.Is(c, w, a, X), hk: {Tk(a) == tk : Bool}}

def is_called(k: Nat, -c: St.Ctx, -w: Mg.Rows, -h: U32, -H: Bk.Term, +ek: {U.U(k) == S.Ref.kind(h) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(k), k, H), hc: R.Tr(E.Ref.is_call(h))) -> Called<c, w, h, Tk(h)>:
  match k v:
    case 0n v:
      Empty.absurd(Called<c, w, h, Tk(h)>, v)
    case 1n Mg.View2{m, +a, b, e, X, Y, r, px, py, ok, eq}:
      %ek : Called<c, w, h, Head.takes(_)>
      Called{m, a, b, e, X, H, r, px, K.not.t(Tk(a), ok)}
    case 2n Mg.View2{m, +a, b, e, X, Y, r, px, py, ok, eq}:
      %ek : Called<c, w, h, Head.takes(_)>
      Called{m, a, b, e, X, H, r, px, ok}
    case 3n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(3n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 4n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(4n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 5n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(5n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 6n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(6n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 7n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(7n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 8n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(8n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 9n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(9n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 10n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(10n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 11n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(11n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 12n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(12n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 13n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(13n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 14n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(14n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 15n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(15n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 16n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(16n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 17n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(17n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 18n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(18n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 19n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(19n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 20n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(20n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 21n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(21n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 22n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(22n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 23n v:
      K.ff(Called<c, w, h, Tk(h)>, (%Equal.sym(U32, U.U(23n), S.Ref.kind(h), ek) : R.Tr(U32.is_lt(U32.sub(_, 1), 2)); hc))
    case 24n+j v:
      Empty.absurd(Called<c, w, h, Tk(h)>, v)

def heads_row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +h: U32, +xs: E.Args, -tk: Bool, z: Called<c, w, h, tk>, +p: Nat,
  rec: @ok: St.Ok<c, w, m> -> @a: U32 -> @xs: E.Args -> @X: Bk.Term -> @px: St.Is(c, w, a, X) -> {Tk(Spine.h(E.Spine.open(p, E.Spine.of(St.st(m), a, xs)))) == Tk(a) : Bool}
) -> {Tk(Spine.h(E.Spine.open(p, E.Spine.next(S.Row.view(St.st(m), h), xs)))) == tk : Bool}:
  match z:
    case Called{+q, +a, +b, +e, +X, T, r, px, hk}:
      +ok = ok
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), q, a, b, e}, St.view_is(c, w, m, ok, h, q, a, b, e, T, r)) : {Tk(Spine.h(E.Spine.open(p, E.Spine.next(_, xs)))) == tk : Bool}
      %hk : {Tk(Spine.h(E.Spine.open(p, E.Spine.of(St.st(m), a, E.Args.arg{S.Quan.of(q), b, xs})))) == _ : Bool}
      rec(ok, a, E.Args.arg{S.Quan.of(q), b, xs}, X, px)

def heads_if(b: Bool, +h: U32, +eb: {E.Ref.is_call(h) == b : Bool}, +p: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +xs: E.Args, +H: Bk.Term, ph: St.Is(c, w, h, H),
  rec: @ok: St.Ok<c, w, m> -> @a: U32 -> @xs: E.Args -> @X: Bk.Term -> @px: St.Is(c, w, a, X) -> {Tk(Spine.h(E.Spine.open(p, E.Spine.of(St.st(m), a, xs)))) == Tk(a) : Bool}
) -> {Tk(Spine.h(E.Spine.open(1n+p, E.Spine{St.st(m), h, xs, b}))) == Tk(h) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      heads_row(c, w, m, ok, h, xs, Tk(h), is_called(Mg.Knd(h), c, w, h, H, R.u_to(S.Ref.kind(h)), Mg.Is.view.at(St.Ctx.N(c), w, h, H, ph), eb), p, rec)

# the head of a call takes an argument when the kind of the call says it
def heads(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +h: U32, +xs: E.Args, +H: Bk.Term, ph: St.Is(c, w, h, H)) -> {Tk(Spine.h(E.Spine.open(n, E.Spine.of(St.st(m), h, xs)))) == Tk(h) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      heads_if(E.Ref.is_call(h), h, {==}, p, c, w, m, ok, xs, H, ph, ok2 => +a => +ys => +X => px => heads(p, c, w, m, ok2, a, ys, X, px))

# what the core has seen of a call T, with the number t, that it lets be there
def Seen(-G: Lv.Guard, -T: Bk.Term, -tk: Bool) -> Data:
  Ar.Both<R.Tr(Lv.Term.called(G, T)), {Ev.Term.takes(Ev.Term.head(T)) == tk : Bool}>

def head_takes(+ys: List<&2, Sp.Call>, -H: Bk.Term, -tk: Bool, h: {Ev.Term.takes(Ev.Term.head(H)) == tk : Bool}) -> {Ev.Term.takes(Ev.Term.head(Sp.Calls(ys, H))) == tk : Bool}:
  %Equal.sym(Bk.Term, Ev.Term.head(Sp.Calls(ys, H)), Ev.Term.head(H), Cl.calls_head(ys, H)) : {Ev.Term.takes(_) == tk : Bool}
  h

# what the kernel asks of a call, by its head and arguments
def called_calls(-G: Lv.Guard, +ys: List<&2, Sp.Call>, -H: Bk.Term, h: R.Tr(Lv.Term.called.head(Ev.Term.head(H), Cl.Args(ys, Nil{}), G)), ea: {Ev.Term.args(H, Cl.Args(ys, Nil{})) == Cl.Args(ys, Nil{}) : List<&2, Ev.Arg>}) -> R.Tr(Lv.Term.called(G, Sp.Calls(ys, H))):
  %Equal.sym(Bk.Term, Ev.Term.head(Sp.Calls(ys, H)), Ev.Term.head(H), Cl.calls_head(ys, H)) : R.Tr(Lv.Term.called.head(_, Ev.Term.args(Sp.Calls(ys, H), Nil{}), G))
  %Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(Sp.Calls(ys, H), Nil{}), Ev.Term.args(H, Cl.Args(ys, Nil{})), Cl.calls_args(ys, H, Nil{})) : R.Tr(Lv.Term.called.head(Ev.Term.head(H), _, G))
  %Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(H, Cl.Args(ys, Nil{})), Cl.Args(ys, Nil{}), ea) : R.Tr(Lv.Term.called.head(Ev.Term.head(H), _, G))
  h

def quiet_takes(H: Bk.Term, -tk: Bool, h: R.Tr(Quiet(H)), ht: {Ev.Term.takes(H) == tk : Bool}) -> {Ev.Term.takes(Ev.Term.head(H)) == tk : Bool}:
  match H:
    case Bk.Term.Var{a0}:
      ht
    case Bk.Term.Ref{a0}:
      ht
    case Bk.Term.Ann{a0, a1}:
      ht
    case Bk.Term.Let{a0, a1, a2}:
      ht
    case Bk.Term.Typ{a0}:
      ht
    case Bk.Term.Min{a0, a1}:
      ht
    case Bk.Term.All{a0, a1, a2}:
      ht
    case Bk.Term.Lam{a0, a1}:
      ht
    case Bk.Term.App{a0, a1, a2}:
      K.ff({Ev.Term.takes(Ev.Term.head(Bk.Term.App{a0, a1, a2})) == tk : Bool}, h)
    case Bk.Term.Sig{a0, a1, a2}:
      ht
    case Bk.Term.Tup{a0, a1, a2}:
      ht
    case Bk.Term.Prj{a0}:
      ht
    case Bk.Term.Enu{a0}:
      ht
    case Bk.Term.Lab{a0}:
      ht
    case Bk.Term.Mat{a0, a1, a2}:
      ht
    case Bk.Term.Efq{}:
      ht
    case Bk.Term.Eql{a0, a1, a2}:
      ht
    case Bk.Term.Rfl{}:
      ht
    case Bk.Term.Rwt{a0, a1, a2}:
      ht
def quiet_args(H: Bk.Term, -xs: List<&2, Ev.Arg>, h: R.Tr(Quiet(H))) -> {Ev.Term.args(H, xs) == xs : List<&2, Ev.Arg>}:
  match H:
    case Bk.Term.Var{a0}:
      {==}
    case Bk.Term.Ref{a0}:
      {==}
    case Bk.Term.Ann{a0, a1}:
      {==}
    case Bk.Term.Let{a0, a1, a2}:
      {==}
    case Bk.Term.Typ{a0}:
      {==}
    case Bk.Term.Min{a0, a1}:
      {==}
    case Bk.Term.All{a0, a1, a2}:
      {==}
    case Bk.Term.Lam{a0, a1}:
      {==}
    case Bk.Term.App{a0, a1, a2}:
      K.ff({Ev.Term.args(Bk.Term.App{a0, a1, a2}, xs) == xs : List<&2, Ev.Arg>}, h)
    case Bk.Term.Sig{a0, a1, a2}:
      {==}
    case Bk.Term.Tup{a0, a1, a2}:
      {==}
    case Bk.Term.Prj{a0}:
      {==}
    case Bk.Term.Enu{a0}:
      {==}
    case Bk.Term.Lab{a0}:
      {==}
    case Bk.Term.Mat{a0, a1, a2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a0, a1, a2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{a0, a1, a2}:
      {==}

def head_go(-way: Nat, -c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, +ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), +h: U32, +H: Bk.Term, -tk: Bool, z: Headed<St.Ctx.N(c), h, H, way, tk>) -> St.Said<c, w, m, L.Called.head(way, St.st(m), h, xs, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, H), tk)>:
  match z:
    case Head.halt{ew}:
      %Equal.sym(Nat, way, 2n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, H), tk)>
      Cl.down_dead(c, w, m, Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, H), tk), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case Head.no{ew, +hn, ht}:
      %Equal.sym(Nat, way, 1n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, H), tk)>
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{Ar.Both{called_calls(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), ys, H, quiet_called(H, Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), hn), quiet_args(H, Cl.Args(ys, Nil{}), hn)), head_takes(ys, H, tk, quiet_takes(H, tk, hn, ht))}}}}
    case Head.ref{ew, ht, ha, hq, eq}:
      +k0 = S.Ref.at(h)
      %Equal.sym(Nat, way, 0n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, H), tk)>
      %Equal.sym(Bk.Term, H, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}, eq) : St.Said<c, w, m, L.Called.head(0n, St.st(m), h, xs, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, _), tk)>
      %Equal.sym(L.Place, L.Place.of(St.st(m), k0), L.Place{St.st(m), L.Def.place(P.At(S.Def, St.World.defs(St.M.w(m)), k0))}, place_is(m, k0)) : St.Said<c, w, m, L.Called.place(_, self, xs, g, l), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}), tk)>
      said_map(c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(P.At(S.Def, St.World.defs(St.M.w(m)), k0))}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k0)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), Sp.Calls(ys, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}), tk),
        h => Ar.Both{called_calls(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), ys, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}, (%head_open(St.Ctx.N(c), St.Ctx.ds(c), i, g, k, Mg.Names.get(St.Ctx.N(c), k0), Cl.Args(ys, Nil{})) : R.Tr(_); h), {==}), head_takes(ys, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}, tk, ht)},
        def_go(c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa, self, ps, k0, P.At(S.Def, St.World.defs(St.M.w(m)), k0), state_def(c, w, m, ok, k0, ha), hq))

def tk_of(-r: E.Spine, -s: S.St, -h: U32, -xs: E.Args, -call: Bool, -tk: Bool, e: {r == E.Spine{s, h, xs, call} : E.Spine}, hk: {Tk(Spine.h(r)) == tk : Bool}) -> {Tk(h) == tk : Bool}:
  %e : {Tk(Spine.h(_)) == tk : Bool}
  hk

def called_spine(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -T: Bk.Term, nb: R.Tr(Mg.Term.below(T, 0n)), -r: E.Spine, -tk: Bool, hk: {Tk(Spine.h(r)) == tk : Bool}, z: Sp.Opened<c, w, m, False{}, r, T>) -> St.Said<c, w, m, L.Called.spine(r, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, tk)>:
  match z:
    case Sp.Opened{+h, +xs, call, +H, +ys, e, ec, ph, th, pa, +eq}:
      +e = e
      %tk_of(r, St.st(m), h, xs, call, tk, e, hk) : St.Said<c, w, m, L.Called.spine(r, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, _)>
      %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, call}, e) : St.Said<c, w, m, L.Called.spine(_, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, Tk(h))>
      %ec : St.Said<c, w, m, L.Called.spine(E.Spine{St.st(m), h, xs, _}, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, Tk(h))>
      %eq : St.Said<c, w, m, L.Called.spine(E.Spine{St.st(m), h, xs, E.Ref.is_call(h)}, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), _, Tk(h))>
      head_go(Head.way(S.Ref.kind(h)), c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa, self, ps, h, H, Tk(h),
        head_of(Mg.Knd(h), St.Ctx.N(c), w, h, H, R.u_to(S.Ref.kind(h)), Mg.Is.view.at(St.Ctx.N(c), w, h, H, ph), Cl.calls_below(ys, H, (%Equal.sym(Bk.Term, Sp.Calls(ys, H), T, eq) : R.Tr(Mg.Term.below(_, 0n)); nb))))

# the core lets the call t be there only when the kernel does
def called_of(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), +t: U32, +T: Bk.Term, +pt: St.Is(c, w, t, T), nb: R.Tr(Mg.Term.below(T, 0n))) -> St.Said<c, w, m, L.Called.of(True{}, St.st(m), t, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, Tk(t))>:
  called_spine(c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, self, ps, T, nb, E.Spine.open(S.Steps.of(t), E.Spine.of(St.st(m), t, E.Args.nil{})), Tk(t), heads(S.Steps.of(t), c, w, m, ok, t, E.Args.nil{}, T, pt), Sp.spine_open(S.Steps.of(t), c, w, m, ok, False{}, t, E.Args.nil{}, T, Nil{}, pt, Unit{}, Sp.Args.nil{{==}, {==}}))
