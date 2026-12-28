import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Compiler/Spirv/Shader/proofs/lane.bend as L
import ../memory.bend as Mm
import ../lane.bend as Ln
import ../dispatch.bend as Ds

# One lane works, the others only end
# ===================================
#
# Then the order of the steps changes nothing.

def Lanes() -> Data:
  List<&2, Ln.Lane>

def And(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

# Quiet lanes
# -----------

# the step s leaves the buffers bs as they are, and go holds for the lane, if it has not ended
def Quiet.after(s: Maybe<&2, Ln.Stepped>, bs: Mm.Buffers, go: Ln.Lane -> Type) -> Type:
  match s:
    case None{}:
      Empty
    case Some{Ln.Stepped{None{}, ds}}:
      {ds == bs : Mm.Buffers}
    case Some{Ln.Stepped{Some{l}, ds}}:
      And({ds == bs : Mm.Buffers}, go(l))

# whatever is in the buffers, the lane ends within k steps, and no step reads or changes them
def Quiet(k: Nat, +c: Ln.Code, +l: Ln.Lane) -> Type:
  match k:
    case 0n:
      Empty
    case 1n+p:
      @+bs: Mm.Buffers -> Quiet.after(Ln.Lane.step(l, c, bs), bs, m => Quiet(p, c, m))

# each lane with its own bound
def Quiets(ks: List<&2, Nat>, +c: Ln.Code, ls: Lanes()) -> Type:
  match ks ls:
    case Nil{} Nil{}:
      Unit
    case Con{k, rest} Con{l, more}:
      And(Quiet(k, c, l), Quiets(rest, c, more))
    case _ _:
      Empty

def Sum(ks: List<&2, Nat>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, rest}:
      Nat.add(k, Sum(rest))

# What a dispatch does
# --------------------

# whatever the order: s steps, at most k, end each lane and leave the buffers t, but for the marks; all that is left of the
# steps and of the order is there for what comes next
def Done(k: Nat, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Nat, s => Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, K.P2(L.Le(s, k), L.End(ds, t)), _ =>
    @+f: Nat -> {Ds.Run.go(Nat.add(s, f), r, c, order) == Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, s)} : Ds.Ran}>>>

# What holds between two steps
# ----------------------------

# the first lane still works
def Works(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, ls: Lanes(), bs: Mm.Buffers) -> Type:
  match ls:
    case Nil{}:
      Empty
    case Con{l, more}:
      Sigma<&2, &1, Nat, k0 => Sigma<&2, &1, List<&2, Nat>, ks => Sigma<&2, &1, K.P2(L.Goes(k0, c, t, l, bs), L.Le(Nat.add(k0, Sum(ks)), k)), _ => Quiets(ks, c, more)>>>

# it has ended
def Rests(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, +ls: Lanes(), bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, List<&2, Nat>, ks => Sigma<&2, &1, K.P2(L.End(bs, t), L.Le(Sum(ks), k)), _ => Quiets(ks, c, ls)>>

def Good(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, r: Ds.Run) -> Type:
  match r:
    case Ds.Run.unsupported{}:
      Empty
    case Ds.Run.on{+ls, +bs}:
      Either<&1, &1, Works(k, c, t, ls, bs), Rests(k, c, t, ls, bs)>

# A step of a quiet lane
# ----------------------

def Adds(l: Ln.Lane, r: Ds.Run) -> Ds.Run:
  match r:
    case Ds.Run.unsupported{}:
      Ds.Run.unsupported{}
    case Ds.Run.on{ls, bs}:
      Ds.Run.on{Con{l, ls}, bs}

def after.con(s: Maybe<&2, Ln.Stepped>, -l: Ln.Lane, -xs: Lanes(), -ys: Lanes()) -> {Ds.Run.after(s, Con{l, xs}, ys) == Adds(l, Ds.Run.after(s, xs, ys)) : Ds.Run}:
  match s:
    case None{}:
      {==}
    case Some{Ln.Stepped{None{}, bs}}:
      {==}
    case Some{Ln.Stepped{Some{m}, bs}}:
      {==}

def lane.con(ys: Lanes(), -l: Ln.Lane, -xs: Lanes(), +c: Ln.Code, +bs: Mm.Buffers) -> {Ds.Run.lane(ys, Con{l, xs}, c, bs) == Adds(l, Ds.Run.lane(ys, xs, c, bs)) : Ds.Run}:
  match ys:
    case Nil{}:
      {==}
    case Con{+m, rest}:
      after.con(Ln.Lane.step(m, c, bs), l, xs, rest)

# the step of the lane i of ls
def At(+ls: Lanes(), +i: Nat, +c: Ln.Code, +bs: Mm.Buffers) -> Ds.Run:
  Ds.Run.lane(List.drop(&2, Ln.Lane, ls, i), List.take(&2, Ln.Lane, ls, i), c, bs)

def Turned(+c: Ln.Code, +bs: Mm.Buffers, n: Nat, +r: Ds.Run) -> Type:
  Sigma<&2, &1, List<&2, Nat>, js => Sigma<&2, &1, Lanes(), ms => Sigma<&2, &1, K.P2({r == Ds.Run.on{ms, bs} : Ds.Run}, L.Le(1n+Sum(js), n)), _ => Quiets(js, c, ms)>>>

def turn.one(s: Maybe<&2, Ln.Stepped>, +p: Nat, +ks: List<&2, Nat>, +c: Ln.Code, +bs: Mm.Buffers, +ls: Lanes(), h: Quiet.after(s, bs, m => Quiet(p, c, m)), q: Quiets(ks, c, ls)) ->
  Turned(c, bs, 1n+Nat.add(p, Sum(ks)), Ds.Run.after(s, Nil{}, ls)):
  match s h:
    case None{} e:
      Empty.absurd(Turned(c, bs, 1n+Nat.add(p, Sum(ks)), Ds.Run.unsupported{}), e)
    case Some{Ln.Stepped{None{}, +ds}} e:
      (ks, (ls, ((Equal.cong(Mm.Buffers, Ds.Run, x => Ds.Run.on{ls, x}, ds, bs, e), Dv.le.right(p, Sum(ks))), q)))
    case Some{Ln.Stepped{Some{+m}, +ds}} Tuple{e, g}:
      (Con{p, ks}, (Con{m, ls}, ((Equal.cong(Mm.Buffers, Ds.Run, x => Ds.Run.on{Con{m, ls}, x}, ds, bs, e), K.le.refl(Nat.add(p, Sum(ks)))), (g, q))))

def turn.up(+k: Nat, +m: Nat, +c: Ln.Code, +bs: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +i: Nat, a: Quiet(k, c, l), h: Turned(c, bs, m, At(ls, i, c, bs))) ->
  Turned(c, bs, Nat.add(k, m), At(Con{l, ls}, 1n+i, c, bs)):
  match h:
    case (+js, (+ms, ((e, g), q))):
      (Con{k, js}, (Con{l, ms}, ((Equal.trans(Ds.Run, At(Con{l, ls}, 1n+i, c, bs), Adds(l, At(ls, i, c, bs)), Ds.Run.on{Con{l, ms}, bs},
        lane.con(List.drop(&2, Ln.Lane, ls, i), l, List.take(&2, Ln.Lane, ls, i), c, bs), Equal.cong(Ds.Run, Ds.Run, r => Adds(l, r), At(ls, i, c, bs), Ds.Run.on{ms, bs}, e)),
        (%K.add.succ(k, Sum(js)) : L.Le(_, Nat.add(k, m)); K.le.mono(k, 1n+Sum(js), m, g))), (a, q))))

def turn(ls: Lanes(), ks: List<&2, Nat>, i: Nat, +c: Ln.Code, +bs: Mm.Buffers, h: L.Le(1n+i, List.length(&2, Ln.Lane, ls)), q: Quiets(ks, c, ls)) -> Turned(c, bs, Sum(ks), At(ls, i, c, bs)):
  match ls ks i q:
    case Nil{} +ks +i _:
      K.ff(Turned(c, bs, Sum(ks), At(Nil{}, i, c, bs)), h)
    case Con{+l, +more} Nil{} +i e:
      Empty.absurd(Turned(c, bs, 0n, At(Con{l, more}, i, c, bs)), e)
    case Con{+l, +more} Con{0n, +ks} +i Tuple{e, _}:
      Empty.absurd(Turned(c, bs, Sum(ks), At(Con{l, more}, i, c, bs)), e)
    case Con{+l, +more} Con{1n++p, +ks} 0n Tuple{a, b}:
      turn.one(Ln.Lane.step(l, c, bs), p, ks, c, bs, more, a(bs), b)
    case Con{+l, +more} Con{1n++p, +ks} 1n++j Tuple{a, b}:
      turn.up(1n+p, Sum(ks), c, bs, l, more, j, a, turn(more, ks, j, c, bs, h, b))

# A step of any lane
# ------------------

def work(s: Maybe<&2, Ln.Stepped>, +p: Nat, +q: Nat, +ks: List<&2, Nat>, +c: Ln.Code, +t: Mm.Buffers, +ls: Lanes(), h: L.After(s, m => ds => L.Goes(p, c, t, m, ds), t),
  +e: L.Le(Nat.add(p, Sum(ks)), q), g: Quiets(ks, c, ls)) -> Good(q, c, t, Ds.Run.after(s, Nil{}, ls)):
  match s h:
    case None{} x:
      Empty.absurd(Empty, x)
    case Some{Ln.Stepped{None{}, +ds}} x:
      Inr{(ks, ((x, K.le.trans(Sum(ks), Nat.add(p, Sum(ks)), q, Dv.le.right(p, Sum(ks)), e)), g))}
    case Some{Ln.Stepped{Some{+m}, +ds}} x:
      Inl{(p, (ks, ((x, e), g)))}

def works.on(+q: Nat, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, +i: Nat, +k0: Nat, +n: Nat, +x: L.Goes(k0, c, t, l, bs), +e: L.Le(Nat.add(k0, n), 1n+q),
  h: Turned(c, bs, n, At(ls, i, c, bs))) -> Good(q, c, t, At(Con{l, ls}, 1n+i, c, bs)):
  match h:
    case (+js, (+ms, ((d, g), y))):
      %Equal.sym(Ds.Run, At(Con{l, ls}, 1n+i, c, bs), Adds(l, At(ls, i, c, bs)), lane.con(List.drop(&2, Ln.Lane, ls, i), l, List.take(&2, Ln.Lane, ls, i), c, bs)) : Good(q, c, t, _)
      %Equal.sym(Ds.Run, At(ls, i, c, bs), Ds.Run.on{ms, bs}, d) : Good(q, c, t, Adds(l, _))
      Inl{(k0, (js, ((x, K.le.trans(1n+Nat.add(k0, Sum(js)), Nat.add(k0, n), 1n+q, (%K.add.succ(k0, Sum(js)) : L.Le(_, Nat.add(k0, n)); K.le.mono(k0, 1n+Sum(js), n, g)), e)), y)))}

def works(i: Nat, +q: Nat, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, k0: Nat, +ks: List<&2, Nat>, h: L.Le(i, List.length(&2, Ln.Lane, ls)),
  +x: L.Goes(k0, c, t, l, bs), +e: L.Le(Nat.add(k0, Sum(ks)), 1n+q), g: Quiets(ks, c, ls)) -> Good(q, c, t, At(Con{l, ls}, i, c, bs)):
  match i k0:
    case +i 0n:
      Empty.absurd(Good(q, c, t, At(Con{l, ls}, i, c, bs)), x)
    case 0n 1n++p:
      work(Ln.Lane.step(l, c, bs), p, q, ks, c, t, ls, x, e, g)
    case 1n++j 1n++p:
      works.on(q, c, t, l, ls, bs, j, 1n+p, Sum(ks), x, e, turn(ls, ks, j, c, bs, h, g))

def rests(+q: Nat, +c: Ln.Code, +t: Mm.Buffers, +bs: Mm.Buffers, +n: Nat, +r: Ds.Run, +x: L.End(bs, t), +e: L.Le(n, 1n+q), h: Turned(c, bs, n, r)) -> Good(q, c, t, r):
  match h:
    case (+js, (+ms, ((d, g), y))):
      %Equal.sym(Ds.Run, r, Ds.Run.on{ms, bs}, d) : Good(q, c, t, _)
      Inr{(js, ((x, K.le.trans(1n+Sum(js), n, 1n+q, g, e)), y))}

def next(+q: Nat, +i: Nat, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, h: L.Le(i, List.length(&2, Ln.Lane, ls)), g: Good(1n+q, c, t, Ds.Run.on{Con{l, ls}, bs})) ->
  Good(q, c, t, At(Con{l, ls}, i, c, bs)):
  match g:
    case Inl{(+k0, (+ks, ((+x, +e), y)))}:
      works(i, q, c, t, l, ls, bs, k0, ks, h, x, e, y)
    case Inr{(+ks, ((+x, +e), y))}:
      rests(q, c, t, bs, Sum(ks), At(Con{l, ls}, i, c, bs), x, e, turn(Con{l, ls}, ks, i, c, bs, h, y))

# All the steps
# -------------

# the lane that is next, of 1 + n
def Index(order: List<&2, Nat>, +n: Nat) -> Nat:
  match order:
    case Nil{}:
      0n
    case Con{o, _}:
      Nat.mod(o, 1n+n)

def Rest(order: List<&2, Nat>) -> List<&2, Nat>:
  match order:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def index.le(order: List<&2, Nat>, +n: Nat) -> L.Le(Index(order, n), n):
  match order:
    case Nil{}:
      K.le.of_zero(n)
    case Con{+o, _}:
      K.p2.snd({o == Nat.add(Nat.mul(Nat.div(o, 1n+n), 1n+n), Nat.mod(o, 1n+n)) : Nat}, L.Le(Nat.mod(o, 1n+n), n), Dv.divmod.is(o, n))

def over(f: Nat, +r: Ds.Run, +c: Ln.Code, +os: List<&2, Nat>) -> {Ds.Run.go.if(f, True{}, r, c, os) == Ds.Ran{r, f, os} : Ds.Ran}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def done.now(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, +bs: Mm.Buffers, +order: List<&2, Nat>, +x: L.End(bs, t)) -> Done(k, c, t, Ds.Run.on{Nil{}, bs}, order):
  (0n, (bs, ((K.le.of_zero(k), x), +f => (%Equal.sym(List<&2, Nat>, List.drop(&2, Nat, order, 0n), order, K.drop.zero(Nat, order)) :
    {Ds.Run.go.if(f, True{}, Ds.Run.on{Nil{}, bs}, c, order) == Ds.Ran{Ds.Run.on{Nil{}, bs}, f, _} : Ds.Ran}; over(f, Ds.Run.on{Nil{}, bs}, c, order)))))

def done.next(+q: Nat, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, order: List<&2, Nat>,
  h: Done(q, c, t, At(Con{l, ls}, Index(order, List.length(&2, Ln.Lane, ls)), c, bs), Rest(order))) -> Done(1n+q, c, t, Ds.Run.on{Con{l, ls}, bs}, order):
  match order h:
    case Nil{} Tuple{+s, Tuple{+ds, Tuple{p, g}}}:
      (1n+s, (ds, (p, g)))
    case Con{+o, +rest} Tuple{+s, Tuple{+ds, Tuple{p, g}}}:
      (1n+s, (ds, (p, g)))

def none.left(+c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, g: Good(0n, c, t, Ds.Run.on{Con{l, ls}, bs})) -> Empty:
  match g:
    case Inl{(0n, (+ks, ((x, e), y)))}:
      x
    case Inl{(1n+p, (+ks, ((x, e), y)))}:
      K.ff(Empty, e)
    case Inr{(Nil{}, (_, y))}:
      y
    case Inr{(Con{0n, _}, (_, (y, _)))}:
      y
    case Inr{(Con{1n+p, _}, ((_, e), _))}:
      K.ff(Empty, e)

def over.end(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, +bs: Mm.Buffers, g: Good(k, c, t, Ds.Run.on{Nil{}, bs})) -> L.End(bs, t):
  match g:
    case Inl{e}:
      Empty.absurd(L.End(bs, t), e)
    case Inr{(_, ((x, _), _))}:
      x

def ends(k: Nat, +c: Ln.Code, +t: Mm.Buffers, r: Ds.Run, +order: List<&2, Nat>, g: Good(k, c, t, r)) -> Done(k, c, t, r, order):
  match k r:
    case +k Ds.Run.unsupported{}:
      Empty.absurd(Done(k, c, t, Ds.Run.unsupported{}, order), g)
    case +k Ds.Run.on{Nil{}, +bs}:
      done.now(k, c, t, bs, order, over.end(k, c, t, bs, g))
    case 0n Ds.Run.on{Con{+l, +ls}, +bs}:
      Empty.absurd(Done(0n, c, t, Ds.Run.on{Con{l, ls}, bs}, order), none.left(c, t, l, ls, bs, g))
    case 1n++q Ds.Run.on{Con{+l, +ls}, +bs}:
      +i = Index(order, List.length(&2, Ln.Lane, ls))
      done.next(q, c, t, l, ls, bs, order, ends(q, c, t, At(Con{l, ls}, i, c, bs), Rest(order),
        next(q, i, c, t, l, ls, bs, index.le(order, List.length(&2, Ln.Lane, ls)), g)))

# LAW: when the first lane, alone, ends within k0 steps and leaves the buffers t, and the others are quiet, the dispatch does the
# same in each order
def any_order(+k0: Nat, +ks: List<&2, Nat>, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +ls: Lanes(), +bs: Mm.Buffers, +order: List<&2, Nat>,
  x: L.Goes(k0, c, t, l, bs), q: Quiets(ks, c, ls)) -> Done(Nat.add(k0, Sum(ks)), c, t, Ds.Run.on{Con{l, ls}, bs}, order):
  ends(Nat.add(k0, Sum(ks)), c, t, Ds.Run.on{Con{l, ls}, bs}, order, Inl{(k0, (ks, ((x, K.le.refl(Nat.add(k0, Sum(ks)))), q)))})

# the same for each number of steps f from k on
def Ends(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>, +f: Nat) -> Data:
  Sigma<&2, &2, Nat, s => Sigma<&2, &2, Mm.Buffers, ds => K.P2(K.P2(L.Le(s, k), L.End(ds, t)),
    {Ds.Run.go(f, r, c, order) == Ds.Ran{Ds.Run.on{Nil{}, ds}, Nat.sub(f, s), List.drop(&2, Nat, order, s)} : Ds.Ran})>>

def done.from(+k: Nat, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>, +f: Nat, +h: L.Le(k, f), d: Done(k, c, t, r, order)) -> Ends(k, c, t, r, order, f):
  match d:
    case (+s, (+ds, ((+a, +b), g))):
      (s, (ds, ((a, b), (%K.le.sub(s, f, K.le.trans(s, k, f, a, h)) :
        {Ds.Run.go(_, r, c, order) == Ds.Ran{Ds.Run.on{Nil{}, ds}, Nat.sub(f, s), List.drop(&2, Nat, order, s)} : Ds.Ran}; g(Nat.sub(f, s))))))
