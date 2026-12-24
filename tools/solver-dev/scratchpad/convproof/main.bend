# The loop
# --------

def conv_pre(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -x: Bk.Term, -y: Bk.Term, pa: Th.Pars<ds, a, x>, pb: Th.Pars<ds, b, y>, c: Th.Conv<ds, x, y>) -> Th.Conv<ds, a, b>:
  match c:
    case Th.Conv{m, px, py}:
      Th.Conv{m, P.trans(ds, a, x, m, pa, px), P.trans(ds, b, y, m, pb, py)}

def wrap2(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -x: M.Val, -y: M.Val, -rest: List<&2, C.Todo>, px: Th.Pars<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, x)>, py: Th.Pars<ds, V.Val.back(ns, l, b), V.Val.back(ns, l, y)>, d: Done(ds, ns, l, x, y, rest)) -> Done(ds, ns, l, a, b, rest):
  match d:
    case (cv, cr):
      (conv_pre(ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b), V.Val.back(ns, l, x), V.Val.back(ns, l, y), px, py, cv), cr)

# what is enough for the weak heads x and y is enough for the values a and b that reduce to them
def wrap(~Sc: Nat -> M.Val -> Type, -ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -x: M.Val, -y: M.Val, -rest: List<&2, C.Todo>, -todo: List<&2, C.Todo>, px: Th.Pars<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, x)>, py: Th.Pars<ds, V.Val.back(ns, l, b), V.Val.back(ns, l, y)>, st: Step(Sc, ds, ns, l, x, y, rest, todo)) -> Step(Sc, ds, ns, l, a, b, rest, todo):
  match st:
    case (sn, k):
      (sn, c => wrap2(ds, ns, l, a, b, x, y, rest, px, py, k(c)))

# one turn of C.Conv.all: what C.Conv.next gives for the two forced values is enough
def pre(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~parts: Parts(Sc, ds, ns), s1: Bool, s2: Bool, +l: Nat, -a: M.Val, -b: M.Val, +x: M.Val, +y: M.Val, +rest: List<&2, C.Todo>, fx: Forced.if(Sc, s1, ds, ns, l, a, x), fy: Forced.if(Sc, s2, ds, ns, l, b, y), sr: Todo.Scoped(Sc, rest)) -> Step(Sc, ds, ns, l, a, b, rest, C.Conv.next.if(s1 || s2, l, x, y, rest)):
  match s1 s2:
    case True{} True{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case True{} False{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case False{} True{}:
      (Unit{}, c => Empty.absurd(Done(ds, ns, l, a, b, rest), c))
    case False{} False{}:
      match fx:
        case (px, sx):
          match fy:
            case (py, sy):
              wrap(Sc, ds, ns, l, a, b, x, y, rest, C.Todo.parts(l, x, y, rest), px, py, parts(l, x, y, rest, sx, sy, sr))

def finish(~Sc: Nat -> M.Val -> Type, -ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, -rest: List<&2, C.Todo>, -todo: List<&2, C.Todo>, st: Step(Sc, ds, ns, l, a, b, rest, todo), rec: Todo.Scoped(Sc, todo) -> Todo.Conv(ds, ns, todo)) -> Done(ds, ns, l, a, b, rest):
  match st:
    case (sn, k):
      k(rec(sn))

# when C.Conv.all says yes, each pair of todo converts
def all_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), n: Nat, +m: Nat, todo: List<&2, C.Todo>, +log: List<&2, Nat>, s: Todo.Scoped(Sc, todo), e: {Got.yes(C.Conv.all(n, m, tb, todo, log)) == True{} : Bool}) -> Todo.Conv(ds, ns, todo):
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
          finish(Sc, ds, ns, l, a, b, rest, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), pre(ds, Sc, ns, parts, C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, a, log))), C.Val.is_stop(M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log))))), l, a, b, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest, forces(m, l, a, log, sa), forces(m, l, b, M.Ran.log(M.Val.force(m, tb, a, log)), sb), sr), sn => all_conv(ds, Sc, ns, tb, forces, parts, p, m, C.Conv.next(l, M.Ran.val(M.Val.force(m, tb, a, log)), M.Ran.val(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), rest), M.Ran.log(M.Val.force(m, tb, b, M.Ran.log(M.Val.force(m, tb, a, log)))), sn, e))

def Done.conv(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -a: M.Val, -b: M.Val, d: Done(ds, ns, l, a, b, Nil{})) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  match d:
    case (c, _):
      c

# THE THEOREM. When C.Val.same says yes for the values a and b under l binders, their terms
# convert in the theory of the book ds
def same_conv(~ds: List<&2, Bk.Def>, ~Sc: Nat -> M.Val -> Type, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~forces: Forces(Sc, ds, ns, tb), ~parts: Parts(Sc, ds, ns), +m: Nat, +l: Nat, +a: M.Val, +b: M.Val, +log: List<&2, Nat>, sa: Sc(l, a), sb: Sc(l, b), e: {Got.yes(C.Val.same(m, tb, l, a, b, log)) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>:
  Done.conv(ds, ns, l, a, b, all_conv(ds, Sc, ns, tb, forces, parts, 4000000000n, m, Con{C.Todo.pair{l, a, b}, Nil{}}, log, (sa, (sb, Unit{})), e))

