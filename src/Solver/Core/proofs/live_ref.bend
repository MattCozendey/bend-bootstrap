import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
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
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./known_terms.bend as Kn
import ./live_called.bend as Cl
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/u32.bend as U3
import ./top_places.bend as Stop_pl
import ../../../Compiler/Naive/proofs/terms.bend as Te

# The head of a call that may be there
# ====================================

# Places in the book
# ------------------
def descend.Args(ys: List<&2, Sp.Call>, c: St.Ctx, i: Nat, g: L.Guard, k: Nat) -> Cmp:
  Lv.Arg.descend(Cl.Args(ys, Nil{}), R.gd.N(c, i, g, k), 0n)

def index.ds(+c: St.Ctx, q: U32) -> Maybe<&2, Nat>:
  Lv.Book.index(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), q))

def cmp_flip(+C: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Nat.add(a, C), Nat.add(b, C)) == Nat.cmp(a, b) : Cmp}:
  %Equal.sym(Nat, Nat.add(a, C), Nat.add(C, a), K.add.comm(a, C)) : {Nat.cmp(_, Nat.add(b, C)) == Nat.cmp(a, b) : Cmp}
  %Equal.sym(Nat, Nat.add(b, C), Nat.add(C, b), K.add.comm(b, C)) : {Nat.cmp(Nat.add(C, a), _) == Nat.cmp(a, b) : Cmp}
  Na.cmp.add(C, a, b)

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
  -t1 = Nat.cmp(Nat.add(j, C), Nat.add(i, C))
  %cmp_flip(C, j, i) : {Nat.cmp(a, s) == _ : Cmp}
  %cmp_flip(Off(a, Nat.add(j, C)), a, s) : {_ == t1 : Cmp}
  %Equal.sym(Nat, Nat.add(a, Off(a, Nat.add(j, C))), Nat.add(j, C), (%Equal.sym(Nat, Off(a, Nat.add(j, C)), L, el) : {Nat.add(a, _) == Nat.add(j, C) : Nat}; ea)) : {Nat.cmp(_, Nat.add(s, Off(a, Nat.add(j, C)))) == t1 : Cmp}
  %Equal.sym(Nat, Nat.add(s, Off(a, Nat.add(j, C))), Nat.add(i, C), (%Equal.sym(Nat, Off(a, Nat.add(j, C)), L, el) : {Nat.add(s, _) == Nat.add(i, C) : Nat}; es)) : {Nat.cmp(Nat.add(j, C), _) == t1 : Cmp}
  {==}

# the places of two defs are in the order of their indexes
def order(-ds: List<&2, Bk.Def>, +a: U32, +s: U32, +j: Nat, +i: Nat, +ea: St.Placed(ds, a, j), es: St.Placed(ds, s, i)) -> {U32.cmp(a, s) == Nat.cmp(j, i) : Cmp}:
  -t1 = List.length(&2, Bk.Def, ds)
  %order_at(U32.to_nat(16777216), U32.to_nat(a), U32.to_nat(s), j, i, t1, (%St.whole_is(16777216, j) : {Off(U32.to_nat(a), Nat.add(j, _)) == t1 : Nat}; (%ea : {Off(U32.to_nat(a), _) == t1 : Nat}; off_is(U32.to_nat(a), t1))), (%St.whole_is(16777216, j) : {Nat.add(U32.to_nat(a), t1) == Nat.add(j, _) : Nat}; ea), (%St.whole_is(16777216, i) : {Nat.add(U32.to_nat(s), t1) == Nat.add(i, _) : Nat}; es)) : {U32.cmp(a, s) == _ : Cmp}
  (%U3.back(a) : {U32.cmp(_, s) == Nat.cmp(U32.to_nat(a), U32.to_nat(s)) : Cmp}; %U3.back(s) : {U32.cmp(U.U(U32.to_nat(a)), _) == Nat.cmp(U32.to_nat(a), U32.to_nat(s)) : Cmp}; U.cmp(U32.to_nat(a), U32.to_nat(s), Dou.fits.u32(a), Dou.fits.u32(s)))

# Calls
# -----

# the number of the head of a spine
def Spine.h(x: E.Spine) -> U32:
  match x:
    case E.Spine{_, h, _, _}:
      h

def heads_row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +h: U32, +xs: E.Args, -H: Bk.Term, z: Sp.Called<c, w, h, H>, +p: Nat,
  rec: @ok: St.Ok<c, w, m> -> @a: U32 -> @xs: E.Args -> @X: Bk.Term -> @px: St.Is(c, w, a, X) -> {Sp.Tk(Spine.h(E.Spine.open(p, E.Spine.of(St.st(m), a, xs)))) == Sp.Tk(a) : Bool}
) -> {Sp.Tk(Spine.h(E.Spine.open(p, E.Spine.next(S.Row.view(St.st(m), h), xs)))) == Sp.Tk(h) : Bool}:
  match z:
    case Sp.Called{+q, +a, +b, +e, +X, X2, r, px, px2, hk, eq}:
      +ok = ok
      %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), q, a, b, e}, St.view_is(c, w, m, ok, h, q, a, b, e, H, r)) : {Sp.Tk(Spine.h(E.Spine.open(p, E.Spine.next(_, xs)))) == Sp.Tk(h) : Bool}
      %hk : {Sp.Tk(Spine.h(E.Spine.open(p, E.Spine.of(St.st(m), a, E.Args.arg{S.Quan.of(q), b, xs})))) == _ : Bool}
      rec(ok, a, E.Args.arg{S.Quan.of(q), b, xs}, X, px)

# the head of a call takes an argument when the kind of the call says it
def heads(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +h: U32, +xs: E.Args, +H: Bk.Term, ph: St.Is(c, w, h, H)) -> {Sp.Tk(Spine.h(E.Spine.open(n, E.Spine.of(St.st(m), h, xs)))) == Sp.Tk(h) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      By.bool.of(E.Ref.is_call(h), b => {Sp.Tk(Spine.h(E.Spine.open(1n+p, E.Spine{St.st(m), h, xs, b}))) == Sp.Tk(h) : Bool}, +eb => heads_row(c, w, m, ok, h, xs, H, Sp.called(c, w, h, H, eb, ph), p, ok2 => a => ys => X => px => heads(p, c, w, m, ok2, a, ys, X, px)), eb => {==})

# Reading the def of a name
# -------------------------

def place_is(+m: St.M, +k: U32) -> {L.Place.of(St.st(m), k) == L.Place{St.st(m), L.Def.place(P.At(S.Def, St.World.defs(St.M.w(m)), k))} : L.Place}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) :
        {L.Place.got(S.World.def.at(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new) ==
          L.Place{St.st(m), L.Def.place(P.At(S.Def, defs, k))} : L.Place}
      {==}

def defs_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, +n: Nat, +p: Nat, h: K.Yes(Nat.is_lt(p, n)), o: St.DefsOk(N, ds, w, defs, n)) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  -t1 = Nat.add(Nat.sub(n, 1n+p), 1n+p)
  Stop_pl.defs_go(N, ds, w, defs, Nat.sub(n, 1n+p), p, (%(Equal.sym(Nat, t1, n, (%K.le.sub(1n+p, n, K.lt.le(p, n, h)) : {t1 == _ : Nat}; K.add.comm(Nat.sub(n, 1n+p), 1n+p))) : {n == t1 : Nat}) : St.DefsOk(N, ds, w, defs, _);
     o))

def lt_len(a: Nat, N: Mg.Names, b: Nat, h: K.Yes(Nat.is_lt(a, List.length(&2, Mg.Name, N))), g: K.Yes(Nat.is_le(List.length(&2, Mg.Name, N), b))) -> K.Yes(Nat.is_lt(a, b)):
  match a N b:
    case a Nil{} b:
      K.lt.zero(K.Yes(Nat.is_lt(a, b)), a, h)
    case a Con{_, rest} 0n:
      K.zero.succ(K.Yes(Nat.is_lt(a, 0n)), List.length(&2, Mg.Name, rest), Equal.sym(Nat, 1n+List.length(&2, Mg.Name, rest), 0n, K.le.zero(1n+List.length(&2, Mg.Name, rest), g)))
    case 0n Con{_, _} 1n+b:
      {==}
    case 1n+a Con{_, rest} 1n+b:
      lt_len(a, rest, b, h, g)

# Answers
# -------

def said_yes(-w: Mg.Rows, -m: St.M, -A: Data, -B: Data, f: A -> B, b: Bool, q: St.If<b, St.May<m, A>>) -> St.If<b, St.May<m, B>>:
  match q:
    case St.If.no{_}:
      q
    case St.If.yes{St.May.dead{_}}:
      q
    case St.If.yes{St.May.yes{a}}:
      St.If.yes{St.May.yes{f(a)}}

def said_map(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -A: Data, -B: Data, f: A -> B, z: St.Said<c, w, m, r, A>) -> St.Said<c, w, m, r, B>:
  match z:
    case St.Said{w2, +m2, +b, e, ok, la, q}:
      St.Said{w2, m2, b, e, ok, la, said_yes(w2, m2, A, B, f, b, q)}

# The way of a def
# ----------------

def Way(+cu: Cmp) -> Nat:
  Bool.pick(Nat, Cmp.is_lt(cu), 0n, Bool.pick(Nat, Cmp.is_eq(cu), 1n, 2n))

def way_go(cu: Cmp, -c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: K.Yes(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>) ->
  St.Said<c, w, m, L.Called.go(Way(cu), St.st(m), xs, g, l), K.Yes(Lv.Bool.or_else(Cmp.is_lt(cu), u => Lv.Term.called.own(Cmp.is_eq(cu), u => descend.Args(ys, c, i, g, k))))>:
  match cu:
    case LT{}:
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{{==}}}}
    case GT{}:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case EQ{}:
      said_map(c, w, m, L.Down.go(S.Steps.of(l), L.Down{0n, St.st(m), xs, L.Guard.cols(g)}, g, l, 0), Cl.Dq(0n, ys, R.gd.N(c, i, g, k), 0n), K.Yes(Cmp.is_lt(descend.Args(ys, c, i, g, k))),
        h => Equal.cong(Cmp, Bool, Cmp.is_lt, descend.Args(ys, c, i, g, k), LT{}, h), Cl.down(S.Steps.of(l), 0n, xs, L.Guard.cols(g), c, i, hc, no, g, k, l, hu, ho, fa, 0, w, m, ok, ys, pa, {==}))

# the call names the def x of the number q
def def_go(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: K.Yes(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +xs: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>,
  +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -q: U32, -x: S.Def, z: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, q, x>, cu: K.No(Mg.Names.cut(St.Ctx.N(c), q))
) -> St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(x)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, q), i, u => descend.Args(ys, c, i, g, k)))>:
  match z:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, q), i, u => descend.Args(ys, c, i, g, k)))>
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case St.DefOk.out{kc, _, _}:
      St.cut_open(St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(x)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, q), i, u => descend.Args(ys, c, i, g, k)))>, Mg.Names.cut(St.Ctx.N(c), q), kc, cu)
    case St.DefOk.shut{_, +a, t, b, f, e, +j, T, _, _, nz, pl, _, _, gj, _, _, _, _}:
      -t1 = descend.Args(ys, c, i, g, k)
      %Equal.sym(S.Def, x, S.Def{a, t, b, f}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, q), i, u => t1))>
      %Equal.sym(Maybe<&2, Nat>, index.ds(c, q), Some{j}, gj) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), a}, self, xs, g, l), K.Yes(Lv.Term.called.at(_, i, u => t1))>
      %Equal.sym(Bool, U32.is_zero(a), False{}, nz) : St.Said<c, w, m, L.Called.go(Bool.pick(Nat, _, 2n, Way(U32.cmp(a, self))), St.st(m), xs, g, l), K.Yes(Lv.Term.called.at(Some{j}, i, u => t1))>
      +eo = order(St.Ctx.ds(c), a, self, j, i, pl, ps)
      %eo : St.Said<c, w, m, L.Called.go(Way(U32.cmp(a, self)), St.st(m), xs, g, l), K.Yes(Lv.Bool.or_else(Cmp.is_lt(_), u => Lv.Term.called.own(Cmp.is_eq(_), u => t1)))>
      way_go(U32.cmp(a, self), c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa)
    case St.DefOk.some{+a, t, b, f, e, +j, T, _, _, _, nz, pl, _, _, gj, _, _, _, _, _, _, _, _}:
      -t2 = descend.Args(ys, c, i, g, k)
      %Equal.sym(S.Def, x, S.Def{a, t, b, f}, e) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(_)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, q), i, u => t2))>
      %Equal.sym(Maybe<&2, Nat>, index.ds(c, q), Some{j}, gj) : St.Said<c, w, m, L.Called.place(L.Place{St.st(m), a}, self, xs, g, l), K.Yes(Lv.Term.called.at(_, i, u => t2))>
      %Equal.sym(Bool, U32.is_zero(a), False{}, nz) : St.Said<c, w, m, L.Called.go(Bool.pick(Nat, _, 2n, Way(U32.cmp(a, self))), St.st(m), xs, g, l), K.Yes(Lv.Term.called.at(Some{j}, i, u => t2))>
      +eo = order(St.Ctx.ds(c), a, self, j, i, pl, ps)
      %eo : St.Said<c, w, m, L.Called.go(Way(U32.cmp(a, self)), St.st(m), xs, g, l), K.Yes(Lv.Bool.or_else(Cmp.is_lt(_), u => Lv.Term.called.own(Cmp.is_eq(_), u => t2)))>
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

type Headed<-N: Mg.Names, -h: U32, -H: Bk.Term, -way: Nat, -tk: Bool> is Data:
  Head.ref{ew: {way == 0n : Nat}, ht: {False{} == tk : Bool}, ha: K.Yes(Mg.Names.has(N, S.Ref.at(h))), hu: K.No(Mg.Names.cut(N, S.Ref.at(h))), eq: {H == Bk.Term.Ref{Mg.Names.get(N, S.Ref.at(h))} : Bk.Term}}
  Head.no{ew: {way == 1n : Nat}, hn: K.Yes(Quiet(H)), ht: {Ev.Term.takes(H) == tk : Bool}}
  Head.halt{ew: {way == 2n : Nat}}

def free_no(x: U32, h: K.Yes(Mg.Name.below(Mg.Free.name(x), 0n)), -G: Type) -> G:
  K.lt.zero(G, List.length(&2, Word(8n), Mg.Zeros(U32.to_nat(x))), h)

def head_of(k: Nat, -N: Mg.Names, -w: Mg.Rows, +h: U32, -H: Bk.Term, ek: {U.U(k) == S.Ref.kind(h) : U32}, v: Mg.Viewed(N, w, h, Mg.Form(k), k, H), nb: K.Yes(Mg.Term.below(H, 0n))) -> Headed<N, h, H, Head.way(S.Ref.kind(h)), Sp.Head.takes(S.Ref.kind(h))>:
  match k v:
    case 0n v:
      Empty.absurd(Headed<N, h, H, Head.way(S.Ref.kind(h)), Sp.Head.takes(S.Ref.kind(h))>, v)
    case 1n Mg.View2{_, _, _, _, X, Y, _, _, _, _, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.halt{{==}}
    case 2n Mg.View2{_, _, _, _, X, Y, _, _, _, _, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.halt{{==}}
    case 3n Mg.View0{ok, +eq, cu0}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.ref{{==}, {==}, K.and.r(S.Ref.is_closed(h), Mg.Names.has(N, S.Ref.at(h)), K.and.r(Bool.not(Mg.Ref.is_new(h)), Bool.and(S.Ref.is_closed(h), Mg.Names.has(N, S.Ref.at(h))), ok)), cu0, eq}
    case 4n Mg.View1b{_, _, _, _, X, _, _, _, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.halt{{==}}
    case 5n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 5n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 5n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(5n)) : Bool}; {==})}
    case 6n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 6n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 6n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(6n)) : Bool}; {==})}
    case 7n Mg.View3{_, _, _, _, X, Y, Z, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made3(7n, X, Y, Z), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made3(7n, X, Y, Z), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(7n)) : Bool}; {==})}
    case 8n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 8n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 8n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(8n)) : Bool}; {==})}
    case 9n Mg.View1{m, +a, _, _, X, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 9n, m, a, X), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 9n, m, a, X), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(9n)) : Bool}; {==})}
    case 10n Mg.View1{m, +a, _, _, X, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 10n, m, a, X), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 10n, m, a, X), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(10n)) : Bool}; {==})}
    case 11n Mg.View2b{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 11n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 11n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(11n)) : Bool}; {==})}
    case 12n Mg.View0{_, +eq, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 12n, S.Ref.at(h)), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 12n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(12n)) : Bool}; {==})}
    case 13n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 13n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 13n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(13n)) : Bool}; {==})}
    case 14n Mg.View1b{m, +a, _, _, X, _, _, +ok, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 14n, m, a, X), eq) : K.Yes(Quiet(_)); By.nat(U32.to_nat(a), n => @z: K.No(Nat.is_eq(n, 0n)) -> K.Yes(Quiet(Mg.Sucs(n, Mg.Names.get(N, 5), Mg.Names.get(N, 4), X))), z => K.ft(K.Yes(Quiet(X)), z), p => z => {==})(Cp.nz(a, K.t.l(a, ok)))), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 14n, m, a, X), eq) : K.No(Ev.Term.takes(_)); By.nat(U32.to_nat(a), n2 => @z2: K.No(Nat.is_eq(n2, 0n)) -> K.No(Ev.Term.takes(Mg.Sucs(n2, Mg.Names.get(N, 5), Mg.Names.get(N, 4), X))), z2 => K.ft(K.No(Ev.Term.takes(X)), z2), p2 => z2 => {==})(Cp.nz(a, K.t.l(a, ok))))}
    case 15n Mg.View0{_, +eq, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 15n, S.Ref.at(h)), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 15n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(15n)) : Bool}; {==})}
    case 16n Mg.View0{_, +eq, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      free_no(S.Ref.at(h), (%eq : K.Yes(Mg.Term.below(_, 0n)); nb), Headed<N, h, H, Head.way(U.U(16n)), Sp.Head.takes(U.U(16n))>)
    case 17n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 17n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 17n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(17n)) : Bool}; {==})}
    case 18n Mg.View2{m, +a, _, _, X, Y, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made2(N, 18n, m, a, X, Y), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made2(N, 18n, m, a, X, Y), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(18n)) : Bool}; {==})}
    case 19n Mg.View1{m, +a, _, _, X, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made1(N, 19n, m, a, X), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made1(N, 19n, m, a, X), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(19n)) : Bool}; {==})}
    case 20n Mg.ViewL{ks, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Bk.Term.Enu{ks}, eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Bk.Term.Enu{ks}, eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(20n)) : Bool}; {==})}
    case 21n Mg.View3{_, _, _, _, X, Y, Z, _, _, _, _, +eq}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Made3(21n, X, Y, Z), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Made3(21n, X, Y, Z), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(21n)) : Bool}; {==})}
    case 22n Mg.View0{_, +eq, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 22n, S.Ref.at(h)), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 22n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(22n)) : Bool}; {==})}
    case 23n Mg.View0{_, +eq, _}:
      %ek : Headed<N, h, H, Head.way(_), Sp.Head.takes(_)>
      Head.no{{==}, (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 23n, S.Ref.at(h)), eq) : K.Yes(Quiet(_)); {==}), (%Equal.sym(Bk.Term, H, Mg.Leaf(N, 23n, S.Ref.at(h)), eq) : {Ev.Term.takes(_) == Sp.Head.takes(U.U(23n)) : Bool}; {==})}
    case 24n+j v:
      Empty.absurd(Headed<N, h, H, Head.way(S.Ref.kind(h)), Sp.Head.takes(S.Ref.kind(h))>, v)

def quiet_called(H: Bk.Term, -xs: List<&2, Ev.Arg>, -g: Lv.Guard, h: K.Yes(Quiet(H))) -> K.Yes(Lv.Term.called.head(Ev.Term.head(H), xs, g)):
  match H:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      K.ff(K.Yes(Lv.Term.called.head(Ev.Term.head(H), xs, g)), h)
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      K.ff(K.Yes(Lv.Term.called.head(Ev.Term.head(H), xs, g)), h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# what the core has seen of a call T, with the number t, that it lets be there
def Seen(-G: Lv.Guard, -T: Bk.Term, -tk: Bool) -> Data:
  Ar.Both<K.Yes(Lv.Term.called(G, T)), {Te.takes.head(T) == tk : Bool}>

def head_takes(+ys: List<&2, Sp.Call>, -H: Bk.Term, -tk: Bool, h: {Ev.Term.takes(Ev.Term.head(H)) == tk : Bool}) -> {Ev.Term.takes(Ev.Term.head(Sp.Calls(ys, H))) == tk : Bool}:
  %Equal.sym(Bk.Term, Ev.Term.head(Sp.Calls(ys, H)), Ev.Term.head(H), Cl.calls_head(ys, H)) : {Ev.Term.takes(_) == tk : Bool}
  h

# what the kernel asks of a call, by its head and arguments
def called_calls(-G: Lv.Guard, +ys: List<&2, Sp.Call>, -H: Bk.Term, h: K.Yes(Lv.Term.called.head(Ev.Term.head(H), Cl.Args(ys, Nil{}), G)), ea: {Ev.Term.args(H, Cl.Args(ys, Nil{})) == Cl.Args(ys, Nil{}) : List<&2, Ev.Arg>}) -> K.Yes(Lv.Term.called(G, Sp.Calls(ys, H))):
  %Equal.sym(Bk.Term, Ev.Term.head(Sp.Calls(ys, H)), Ev.Term.head(H), Cl.calls_head(ys, H)) : K.Yes(Lv.Term.called.head(_, Ev.Term.args(Sp.Calls(ys, H), Nil{}), G))
  %Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(Sp.Calls(ys, H), Nil{}), Ev.Term.args(H, Cl.Args(ys, Nil{})), Cl.calls_args(ys, H, Nil{})) : K.Yes(Lv.Term.called.head(Ev.Term.head(H), _, G))
  %Equal.sym(List<&2, Ev.Arg>, Ev.Term.args(H, Cl.Args(ys, Nil{})), Cl.Args(ys, Nil{}), ea) : K.Yes(Lv.Term.called.head(Ev.Term.head(H), _, G))
  h

def quiet_takes(H: Bk.Term, -tk: Bool, h: K.Yes(Quiet(H)), ht: {Ev.Term.takes(H) == tk : Bool}) -> {Ev.Term.takes(Ev.Term.head(H)) == tk : Bool}:
  match H:
    case Bk.Term.Var{_}:
      ht
    case Bk.Term.Ref{_}:
      ht
    case Bk.Term.Ann{_, _}:
      ht
    case Bk.Term.Let{_, _, _}:
      ht
    case Bk.Term.Typ{_}:
      ht
    case Bk.Term.Min{_, _}:
      ht
    case Bk.Term.All{_, _, _}:
      ht
    case Bk.Term.Lam{_, _}:
      ht
    case Bk.Term.App{_, _, _}:
      K.ff({Ev.Term.takes(Ev.Term.head(H)) == tk : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      ht
    case Bk.Term.Tup{_, _, _}:
      ht
    case Bk.Term.Prj{_}:
      ht
    case Bk.Term.Enu{_}:
      ht
    case Bk.Term.Lab{_}:
      ht
    case Bk.Term.Mat{_, _, _}:
      ht
    case Bk.Term.Efq{}:
      ht
    case Bk.Term.Eql{_, _, _}:
      ht
    case Bk.Term.Rfl{}:
      ht
    case Bk.Term.Rwt{_, _, _}:
      ht

def quiet_args(H: Bk.Term, -xs: List<&2, Ev.Arg>, h: K.Yes(Quiet(H))) -> {Ev.Term.args(H, xs) == xs : List<&2, Ev.Arg>}:
  match H:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      K.ff({Ev.Term.args(H, xs) == xs : List<&2, Ev.Arg>}, h)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def called_spine(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: K.Yes(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), -T: Bk.Term, nb: K.Yes(Mg.Term.below(T, 0n)), -r: E.Spine, -tk: Bool, hk: {Sp.Tk(Spine.h(r)) == tk : Bool}, z: Sp.Opened<c, w, m, False{}, r, T>) -> St.Said<c, w, m, L.Called.spine(r, g, l, self), Seen(R.gd.N(c, i, g, k), T, tk)>:
  match z:
    case Sp.Opened{+h, +xs, call, +H, +ys, e, ec, ph, _, pa, +eq}:
      -t5 = St.World.defs(St.M.w(m))
      -t1 = R.gd.N(c, i, g, k)
      -t3 = Seen(t1, Sp.Calls(ys, H), Sp.Tk(h))
      +e = e
      %{(%e : {Sp.Tk(Spine.h(_)) == tk : Bool}; hk) : {Sp.Tk(h) == tk : Bool}} : St.Said<c, w, m, L.Called.spine(r, g, l, self), Seen(t1, T, _)>
      %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, call}, e) : St.Said<c, w, m, L.Called.spine(_, g, l, self), Seen(t1, T, Sp.Tk(h))>
      %ec : St.Said<c, w, m, L.Called.spine(E.Spine{St.st(m), h, xs, _}, g, l, self), Seen(t1, T, Sp.Tk(h))>
      %eq : St.Said<c, w, m, L.Called.spine(E.Spine{St.st(m), h, xs, E.Ref.is_call(h)}, g, l, self), Seen(t1, _, Sp.Tk(h))>
      {\{Head.halt: ew => (%Equal.sym(Nat, Head.way(S.Ref.kind(h)), 2n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), t3>; Cl.down_dead(c, w, m, t3, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))); \{Head.no: ew => +hn => ht => (%Equal.sym(Nat, Head.way(S.Ref.kind(h)), 1n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), t3>; St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{Ar.Both{called_calls(t1, ys, H, quiet_called(H, Cl.Args(ys, Nil{}), t1, hn), quiet_args(H, Cl.Args(ys, Nil{}), hn)), head_takes(ys, H, Sp.Tk(h), quiet_takes(H, Sp.Tk(h), hn, ht))}}}}); \{Head.ref: ew => ht => ha => hq => eq3 => (+k0 = S.Ref.at(h); -t4 = P.At(S.Def, t5, k0); -t2: Bk.Term = Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k0)}; %Equal.sym(Nat, Head.way(S.Ref.kind(h)), 0n, ew) : St.Said<c, w, m, L.Called.head(_, St.st(m), h, xs, g, l, self), t3>; %Equal.sym(Bk.Term, H, t2, eq3) : St.Said<c, w, m, L.Called.head(0n, St.st(m), h, xs, g, l, self), Seen(t1, Sp.Calls(ys, _), Sp.Tk(h))>; %Equal.sym(L.Place, L.Place.of(St.st(m), k0), L.Place{St.st(m), L.Def.place(t4)}, place_is(m, k0)) : St.Said<c, w, m, L.Called.place(_, self, xs, g, l), Seen(t1, Sp.Calls(ys, t2), Sp.Tk(h))>; said_map(c, w, m, L.Called.place(L.Place{St.st(m), L.Def.place(t4)}, self, xs, g, l), K.Yes(Lv.Term.called.at(index.ds(c, k0), i, u => descend.Args(ys, c, i, g, k))), Seen(t1, Sp.Calls(ys, t2), Sp.Tk(h)), h2 => Ar.Both{called_calls(t1, ys, t2, (%{\{L.Guard: _ => _ => _ => _ => _ => {==}; \{}} : @g2: L.Guard -> R.Bl(Lv.Term.called.at(index.ds(c, k0), i, u3 => descend.Args(ys, c, i, g2, k)), Lv.Term.called.head(t2, Cl.Args(ys, Nil{}), R.gd.N(c, i, g2, k)))}(g) : K.Yes(_); h2), {==}), head_takes(ys, t2, Sp.Tk(h), ht)}, def_go(c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, xs, ys, pa, self, ps, k0, t4, {\{St.Ok: no3 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => \{St.WorldOk: _ => +dn => _ => _ => ln => de => _ => _ => (%U3.back(k0) : St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, _, P.At(S.Def, t5, _)>; defs_at(St.Ctx.N(c), St.Ctx.ds(c), w, t5, P.Pow(dn), U32.to_nat(k0), {\{St.NamesOk: k02 => more => +eq2 => _ => _ => lt_len(U32.to_nat(k0), Con{k02, Kn.append.of2(more)}, P.Pow(dn), (%eq2 : K.Yes(Nat.is_lt(U32.to_nat(k0), List.length(&2, Mg.Name, _))); K.and.r(Bool.not(U32.is_zero(k0)), Nat.is_lt(U32.to_nat(k0), List.length(&2, Mg.Name, St.Ctx.N(c))), ha)), (%eq2 : K.Yes(Nat.is_le(List.length(&2, Mg.Name, _), P.Pow(dn))); ln)); \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> K.Yes(Nat.is_lt(U32.to_nat(k0), P.Pow(dn)))}(no3), de)); \{}}; \{}} : @ok2: St.Ok<c, w, m> -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k0, t4>}(ok), hq))); \{}}}} : @z2: Headed<St.Ctx.N(c), h, H, Head.way(S.Ref.kind(h)), Sp.Tk(h)> -> St.Said<c, w, m, L.Called.head(Head.way(S.Ref.kind(h)), St.st(m), h, xs, g, l, self), t3>}(head_of(Mg.Knd(h), St.Ctx.N(c), w, h, H, U3.back(S.Ref.kind(h)), Mg.Is.view.at(St.Ctx.N(c), w, h, H, ph), Cl.calls_below(ys, H, (%Equal.sym(Bk.Term, Sp.Calls(ys, H), T, eq) : K.Yes(Mg.Term.below(_, 0n)); nb))))

# the core lets the call t be there only when the kernel does
def called_of(-c: St.Ctx, +i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: K.Yes(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +self: U32, +ps: St.Placed(St.Ctx.ds(c), self, i), +t: U32, +T: Bk.Term, +pt: St.Is(c, w, t, T), nb: K.Yes(Mg.Term.below(T, 0n))) -> St.Said<c, w, m, L.Called.of(True{}, St.st(m), t, g, l, self), Seen(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), T, Sp.Tk(t))>:
  called_spine(c, i, hc, no, g, k, l, hu, ho, fa, w, m, ok, self, ps, T, nb, E.Spine.open(S.Steps.of(t), E.Spine.of(St.st(m), t, E.Args.nil{})), Sp.Tk(t), heads(S.Steps.of(t), c, w, m, ok, t, E.Args.nil{}, T, pt), Sp.spine_open(S.Steps.of(t), c, w, m, ok, False{}, t, E.Args.nil{}, T, Nil{}, pt, Unit{}, Sp.Args.nil{{==}, {==}}))
