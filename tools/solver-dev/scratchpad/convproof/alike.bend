# Alike
# -----

# the hypothesis on C.Val.peel, as Forces: the term of a value reduces to the term of what
# C.Val.peel gives for it on no argument, and the invariant is kept. OPEN: see the end
def Peels(~Sc: Nat -> M.Val -> Type, ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @v: M.Val -> Sc(l, v) -> Forced.if(Sc, C.Val.is_stop(C.Val.peel(1000n, v, Nil{})), ds, ns, l, v, C.Val.peel(1000n, v, Nil{}))

# when C.Alike.all says yes, each pair of todo converts
def alike_all(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~peels: Peels(Sc, ds, ns), ~parts: Parts(Sc, ds, ns), n: Nat, todo: List<&2, C.Todo>, s: Todo.Scoped(Sc, todo), e: {C.Alike.all(n, todo) == True{} : Bool}) -> Todo.Conv(ds, ns, todo):
  match n todo:
    case 0n Nil{}:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 0n Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.fail{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 1n+p Con{C.Todo.stop{}, rest}:
      K.ff(Empty, e)
    case 0n Con{C.Todo.pair{l, a, b}, rest}:
      K.ff(Done(ds, ns, l, a, b, rest), e)
    case 1n+p Con{C.Todo.pair{+l, +a, +b}, +rest}:
      match s:
        case (sa, (sb, sr)):
          finish(Sc, ds, ns, l, a, b, rest, C.Conv.next(l, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest), pre(ds, Sc, ns, parts, C.Val.is_stop(C.Val.peel(1000n, a, Nil{})), C.Val.is_stop(C.Val.peel(1000n, b, Nil{})), l, a, b, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest, peels(l, a, sa), peels(l, b, sb), sr), sn => alike_all(ds, Sc, ns, peels, parts, p, C.Conv.next(l, C.Val.peel(1000n, a, Nil{}), C.Val.peel(1000n, b, Nil{}), rest), sn, e))

# when C.Val.alike says yes for the values a and b under l binders, their terms convert in
# the theory of the book ds, with no table of bodies
def alike_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~peels: Peels(Sc, ds, ns), ~parts: Parts(Sc, ds, ns), +l: Nat, +a: M.Val, +b: M.Val, sa: Sc(l, a), sb: Sc(l, b), e: {C.Val.alike(l, a, b) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.conv(ds, ns, l, a, b, alike_all(ds, Sc, ns, peels, parts, 256n, Con{C.Todo.pair{l, a, b}, Nil{}}, (sa, (sb, Unit{})), e))

