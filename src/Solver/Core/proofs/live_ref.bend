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
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +open}}:
      %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) :
        {L.Place.got(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, open, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left) ==
          L.Place{St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}), L.Def.place(P.At(S.Def, defs, k))} : L.Place}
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
    case St.WorldOk{hb, +dn, fd, fn, ln, de, sa}:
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
  +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -q: U32, -x: S.Def, z: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, q, x>
) -> St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(x)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>:
  match z:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case St.DefOk.some{+a, t, b, f, e, +j, T, v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      %Equal.sym(S.Def, x, S.Def{a, t, b, f}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), R.Tr(Lv.Term.called.at(Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q)), Some{j}, gj) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), a}, self, xs, g, l), R.Tr(Lv.Term.called.at(_, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      %Equal.sym(Bool, U32.is_zero(a), False{}, nz) : St.Said<c, w, m, L.Called.go(Bool.pick(Nat, _, 2n, Way(U32.cmp(a, self))), St.st(m), xs, g, l), R.Tr(Lv.Term.called.at(Some{j}, i, u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n)))>
      +eo = order(St.Ctx.ds(c), a, self, j, i, pl, ps)
      %eo : St.Said<c, w, m, L.Called.go(Way(U32.cmp(a, self)), St.st(m), xs, g, l), R.Tr(Lv.Bool.or_else(Cmp.is_lt(_), u => Lv.Term.called.own(Cmp.is_eq(_), u => Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), 0n))))>
      way_go(U32.cmp(a, self), c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa)

