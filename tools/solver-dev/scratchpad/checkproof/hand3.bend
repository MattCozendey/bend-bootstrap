# fitting says yes only for types that fit in the theory: the hypothesis on C.Val.fits, in the
# shape of Sd.same_sound, and on C.Val.suits, in the shape of Sd.alike_sound
def Fits.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @m: Nat -> @l: Nat -> @a: M.Val -> @b: M.Val -> @log: List<&2, Nat> -> V.Val.Scoped(ns, l, a) -> V.Val.Scoped(ns, l, b) -> {Cv.Got.yes(C.Val.fits(m, tb, l, a, b, log)) == True{} : Bool} -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>

def Suits.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @a: M.Val -> @b: M.Val -> V.Val.Scoped(ns, l, a) -> V.Val.Scoped(ns, l, b) -> {C.Val.suits(l, a, b) == True{} : Bool} -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>

def fits_got(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), -G: List<&2, Bk.Term>, -t: Bk.Term, +l: Nat, +U: M.Val, +A: M.Val, +lg: List<&2, Nat>, g: C.Got, hg: {g == C.Val.fits(4000000000n, tb, l, U, A, lg) : C.Got}, sU: V.Val.Scoped(ns, l, U), sA: V.Val.Scoped(ns, l, A), pu: Th.Typed<ds, G, t, V.Val.back(ns, l, U)>) -> S.Res.Gives(Ck.Res.of(g), Th.Typed<ds, G, t, V.Val.back(ns, l, A)>):
  match g:
    case C.Got{C.Ans.yes{}, lg2}:
      Th.Typed.conv{V.Val.back(ns, l, U), pu, fs(4000000000n, l, U, A, lg, sU, sA, (%hg : {Cv.Got.yes(_) == True{} : Bool}; {==}))}
    case C.Got{C.Ans.no{}, lg2}:
      Unit{}
    case C.Got{C.Ans.stop{}, lg2}:
      Unit{}

# Ck.Check.fits: a term of the type U has the type A, when it says yes
def fits_res(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), -G: List<&2, Bk.Term>, -t: Bk.Term, +l: Nat, +U: M.Val, +A: M.Val, +lg: List<&2, Nat>, su: Sigma<V.Val.Scoped(ns, l, U), _ => Th.Typed<ds, G, t, V.Val.back(ns, l, U)>>, sA: V.Val.Scoped(ns, l, A), same: Bool, hs: {same == C.Val.suits(l, U, A) : Bool}) -> S.Res.Gives(Ck.Check.same.if(same, lg, x => C.Val.fits(4000000000n, tb, l, U, A, x)), Th.Typed<ds, G, t, V.Val.back(ns, l, A)>):
  match su:
    case (sU, pu):
      match same:
        case True{}:
          Th.Typed.conv{V.Val.back(ns, l, U), pu, ss(l, U, A, sU, sA, (%hs : {_ == True{} : Bool}; {==}))}
        case False{}:
          fits_got(ds, ns, tb, fs, G, t, l, U, A, lg, C.Val.fits(4000000000n, tb, l, U, A, lg), {==}, sU, sA, pu)
