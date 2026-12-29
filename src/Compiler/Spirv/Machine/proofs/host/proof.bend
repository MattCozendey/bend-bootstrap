import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../Naive/proofs/lin.bend as Li
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../../../Spirv/shared/lane.bend as Ln
import ../../../../../Spirv/shared/dispatch.bend as Ds
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../turn.bend as T
import ../dispatch.bend as D
import ./law.bend as Lw
import ./model.bend as M
import ./fuel.bend as Fu
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./one.bend as On
import ./run.bend as R

# The run of the host is that of the model: the proof
# ===================================================

# How many steps
# --------------

# u: the steps of the lanes; x: the cost of j turns; c: that of one; p and q: the steps of the lanes but the first one, and 71 for each
def sum(+u: Nat, +x: Nat, +c: Nat, +jc: Nat, +p: Nat, +q: Nat, +jq: Nat, +kq: Nat, +h1: L.Le(u, Nat.add(Nat.add(28n, Nat.add(28n, x)), p)), +h2: L.Le(x, Nat.add(c, jc)), +h3: L.Le(p, q), +h4: L.Le(jc, jq)) ->
  L.Le(Nat.add(1n+u, kq), Nat.add(1n+Nat.add(28n+Nat.add(28n, c), q), Nat.add(jq, kq))):
  Li.lin([u, x, c, jc, p, q, jq, kq], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{6n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{2n}}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}}, {==}, (h1, (h2, (h3, (h4, {==})))))

def less(m: Nat) -> L.Le(Nat.mul(K.pred(m), 71n), Nat.mul(m, 71n)):
  match m:
    case 0n:
      {==}
    case 1n++p:
      Dv.le.right(71n, Nat.mul(p, 71n))

# c: what a turn costs; q: 71 for each lane
def sums(+u: Nat, +x: Nat, +c: Nat, +j: Nat, +k: Nat, +p: Nat, +q: Nat, +h1: L.Le(u, Nat.add(Nat.add(28n, Nat.add(28n, x)), p)), +h2: L.Le(x, Nat.mul(1n+j, c)), +h3: L.Le(p, q)) ->
  L.Le(Nat.add(1n+u, Nat.mul(k, 1n+Nat.add(28n+Nat.add(28n, c), q))), Nat.mul(1n+Nat.add(j, k), 1n+Nat.add(28n+Nat.add(28n, c), q))):
  +t : Nat = 1n+Nat.add(28n+Nat.add(28n, c), q)
  %Equal.sym(Nat, Nat.mul(Nat.add(j, k), t), Nat.add(Nat.mul(j, t), Nat.mul(k, t)), Li.mul.add.l(j, k, t)) : L.Le(Nat.add(1n+u, Nat.mul(k, t)), Nat.add(t, _))
  sum(u, x, c, Nat.mul(j, c), p, q, Nat.mul(j, t), Nat.mul(k, t), h1, h2, h3, On.mul.le(j, c, t, Li.lin([c, q], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{28n}, Li.Ex.add{Li.Ex.k{28n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}}, {==}, {==})))

def bound.open(+m: Nat, +g: U32) -> {Lw.Bound(m, g) == Nat.mul(m, 1n+Nat.add(Lw.Single(), Nat.mul(U32.to_nat(g), 71n))) : Nat}:
  {==}

def bound.def(+m: Nat, +g: U32) -> {Lw.Bound(m, g) == Nat.mul(m, 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n))) : Nat}:
  Equal.trans(Nat, Lw.Bound(m, g), Nat.mul(m, 1n+Nat.add(Lw.Single(), Nat.mul(U32.to_nat(g), 71n))),
    Nat.mul(m, 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n))),
    bound.open(m, g),
    Equal.cong(Nat, Nat, s => Nat.mul(m, 1n+Nat.add(s, Nat.mul(U32.to_nat(g), 71n))), Lw.Single(), 28n+Nat.add(28n, T.Cost(1n)), On.single.def(Unit{})))

# a dispatch of j turns takes no more than what the bound has for it
def bound(+g: U32, +j: Nat, +k: Nat, +u: Nat, +h: L.Le(u, Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)))) -> L.Le(Nat.add(1n+u, Lw.Bound(k, g)), Lw.Bound(1n+Nat.add(j, k), g)):
  +t : Nat = 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n))
  %Equal.sym(Nat, Lw.Bound(k, g), Nat.mul(k, t), bound.def(k, g)) : L.Le(Nat.add(1n+u, _), Lw.Bound(1n+Nat.add(j, k), g))
  %Equal.sym(Nat, Lw.Bound(1n+Nat.add(j, k), g), Nat.mul(1n+Nat.add(j, k), t), bound.def(1n+Nat.add(j, k), g)) : L.Le(Nat.add(1n+u, Nat.mul(k, t)), _)
  sums(u, T.Cost(j), T.Cost(1n), j, k, Nat.mul(K.pred(U32.to_nat(g)), 71n), Nat.mul(U32.to_nat(g), 71n), h, On.cost(j, j, K.le.succ(j, j, K.le.refl(j))), less(U32.to_nat(g)))

def cancel(a: Nat, +b: Nat, +c: Nat, h: L.Le(Nat.add(a, b), Nat.add(a, c))) -> L.Le(b, c):
  match a:
    case 0n:
      h
    case 1n+p:
      cancel(p, b, c, h)

# f is a, and at least b more
def rest(+a: Nat, +b: Nat, +f: Nat, +h: L.Le(Nat.add(a, b), f)) -> {Nat.add(a, Nat.sub(f, a)) == f : Nat}:
  K.le.sub(a, f, K.le.trans(a, Nat.add(a, b), f, K.le.add(a, b), h))

def rest.le(+a: Nat, +b: Nat, +f: Nat, +h: L.Le(Nat.add(a, b), f)) -> L.Le(b, Nat.sub(f, a)):
  cancel(a, b, Nat.sub(f, a), (%Equal.sym(Nat, Nat.add(a, Nat.sub(f, a)), f, rest(a, b, f, h)) : L.Le(Nat.add(a, b), _); h))

def split(+u: Nat, +f: Nat) -> {Nat.add(u, 1n+f) == Nat.add(1n+u, f) : Nat}:
  K.add.succ(u, f)

# The model ends
# --------------

def Ended(c: M.Cfg, d: Sv.Spirv.Outcome) -> Sv.Spirv.Outcome:
  match c:
    case M.Cfg.end{o}:
      o
    case _:
      d

def end.is(+k: Nat, +o: Sv.Spirv.Outcome, +p: Sv.Spirv.Outcome, +most: U32, +d: M.Cfg, g: {d == M.Cfg.end{o} : M.Cfg}, +e: {M.Steps(k, d, most) == M.Cfg.end{p} : M.Cfg}) -> {o == p : Sv.Spirv.Outcome}:
  Equal.cong(M.Cfg, Sv.Spirv.Outcome, c => Ended(c, o), M.Cfg.end{o}, M.Cfg.end{p}, Equal.trans(M.Cfg, M.Cfg.end{o}, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.end{p},
    Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.end{o}, Tu.ended(k, o, most)), (%g : {M.Steps(k, _, most) == M.Cfg.end{p} : M.Cfg}; e)))

# the law for fewer than n steps of the model
def Ih(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome) -> Type:
  @+k: Nat -> @+lt: L.Le(1n+k, n) -> @+ds: Mm.Buffers -> @+order: List<&2, Nat> -> @+ts: List<&2, Nat> -> @+gs: Sr.Grows() -> @+xs: M.Bytes() -> @+qs: M.Bytes() -> @+f: Nat -> @+e: {M.Steps(k, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == M.Cfg.end{o} : M.Cfg} -> @+enough: L.Le(Lw.Bound(k, g), f) ->
    {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}

def ends.rel(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome, +k: Nat, +lt: L.Le(1n+k, n), +os: List<&2, Nat>, +ts: List<&2, Nat>, +y: Sv.Spirv.Next, +d: M.Cfg, +f: Nat, +e: {M.Steps(k, d, most) == M.Cfg.end{o} : M.Cfg}, +enough: L.Le(Lw.Bound(k, g), f),
  ih: Ih(n, words, g, most, o), h: Sr.Rel(Lw.Host(words, g, most), os, ts, y, d)) -> {Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match h:
    case Inl{+b}:
      Tu.not_bad({Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}, k, most, M.Cfg.end{o}, (%b : {M.Steps(k, _, most) == M.Cfg.end{o} : M.Cfg}; e), {==})
    case Inr{Inl{(+p, (+a, +b))}}:
      %Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.Next.end{p}, a) : {Sv.Spirv.go(f, _, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
      Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(f, Sv.Spirv.Next.end{p}, Lw.Host(words, g, most)), p, o, Fu.ended(f, p, Lw.Host(words, g, most)), end.is(k, p, o, most, d, b, e))
    case Inr{Inr{(+ds, (+gs, (+xs, (+qs, (+a, +b)))))}}:
      %Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, os, ts, gs, xs, qs), a) : {Sv.Spirv.go(f, _, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
      ih(k)(lt)(ds)(os)(ts)(gs)(xs)(qs)(f)((%b : {M.Steps(k, _, most) == M.Cfg.end{o} : M.Cfg}; e))(enough)

def ends.step(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome, +j: Nat, +k: Nat, +lt: L.Le(1n+k, n), +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +f: Nat, +enough: L.Le(Lw.Bound(1n+Nat.add(j, k), g), f), ih: Ih(n, words, g, most, o),
  +u: Nat, +y: Sv.Spirv.Next, +d: M.Cfg, +os: List<&2, Nat>, p: K.P2(L.Le(u, Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n))), K.P2(Sr.Rel(Lw.Host(words, g, most), os, ts, y, d), {M.Steps(k, d, Sv.Spirv.Host.most(Lw.Host(words, g, most))) == M.Cfg.end{o} : M.Cfg})),
  go: @+f2: Nat -> {Sv.Spirv.go(Nat.add(u, 1n+f2), x, Lw.Host(words, g, most)) == Sv.Spirv.go(f2, y, Lw.Host(words, g, most)) : Sv.Spirv.Outcome}) -> {Sv.Spirv.go(f, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match p:
    case (+le, (rel, e)):
      +all = K.le.trans(Nat.add(1n+u, Lw.Bound(k, g)), Lw.Bound(1n+Nat.add(j, k), g), f, bound(g, j, k, u, le), enough)
      +f2 = Nat.sub(f, 1n+u)
      %rest(1n+u, Lw.Bound(k, g), f, all) : {Sv.Spirv.go(_, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
      %split(u, f2) : {Sv.Spirv.go(_, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
      Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(u, 1n+f2), x, Lw.Host(words, g, most)), Sv.Spirv.go(f2, y, Lw.Host(words, g, most)), o, go(f2),
        ends.rel(n, words, g, most, o, k, lt, os, ts, y, d, f2, (%R.most.is(words, g, most) : {M.Steps(k, d, _) == M.Cfg.end{o} : M.Cfg}; e), rest.le(1n+u, Lw.Bound(k, g), f, all), ih, rel))

def ends.next(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome, +j: Nat, +k: Nat, +lt: L.Le(1n+k, n), +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +f: Nat, +enough: L.Le(Lw.Bound(1n+Nat.add(j, k), g), f), ih: Ih(n, words, g, most, o),
  h: R.Joined(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Lw.Host(words, g, most), ts, x, k, M.Cfg.end{o})) -> {Sv.Spirv.go(f, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match h:
    case (+u, (+y, (+d, (+os, (p, go))))):
      ends.step(n, words, g, most, o, j, k, lt, ts, x, f, enough, ih, u, y, d, os, p, go)

def ends.whole(+n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +o: Sv.Spirv.Outcome, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +f: Nat, +enough: L.Le(Lw.Bound(n, g), f), ih: Ih(n, words, g, most, o),
  +one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, +j: Nat, +s: Me.St, +k: Nat,
  p1: K.P2(L.Le(j, 1n+Sv.Spirv.turn(ts)), {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>}),
  p2: K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, R.Later(ts, gs, xs, qs), most), most) == M.Cfg.end{o} : M.Cfg})) -> {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match p1 p2:
    case Tuple{+a, +run} Tuple{+d, +e}:
      ends.next(n, words, g, most, o, j, k, (%Equal.sym(Nat, n, 1n+Nat.add(j, k), d) : L.Le(1n+k, _); Dv.le.right(j, k)), Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), f,
        (%d : L.Le(Lw.Bound(_, g), f); enough), ih, R.both(words, g, most, few, some, ds, order, ts, gs, xs, qs, j, s, k, M.Cfg.end{o}, one, a, run, e))

def ends.at(+n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +o: Sv.Spirv.Outcome, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +f: Nat, +enough: L.Le(Lw.Bound(n, g), f), ih: Ih(n, words, g, most, o),
  h: R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, M.Cfg.end{o})) -> {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match h:
    case (_, Inr{(_, on)}):
      K.ff({Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}, on)
    case (+one, Inl{(+j, (+s, (+k, (p1, p2))))}):
      ends.whole(n, words, g, most, few, some, o, ds, order, ts, gs, xs, qs, f, enough, ih, one, j, s, k, p1, p2)

def model(+n: Nat, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +o: Sv.Spirv.Outcome, +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == M.Cfg.end{o} : M.Cfg}) ->
  R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, M.Cfg.end{o}):
  R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, qs, most, M.Cfg.end{o}, {==}, e)

# by the most steps that the model may still take
def ends(l: Nat, +n: Nat, +le: L.Le(n, l), +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +o: Sv.Spirv.Outcome, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +f: Nat, +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == M.Cfg.end{o} : M.Cfg}, +enough: L.Le(Lw.Bound(n, g), f)) ->
  {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match l:
    case 0n:
      ends.at(n, words, g, most, few, some, o, ds, order, ts, gs, xs, qs, f, enough, +k => +lt => +ds => +order => +ts => +gs => +xs => +qs => +f => +e => +enough =>
        K.ff({Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}, K.le.trans(1n+k, n, 0n, lt, le)), model(n, ds, order, ts, gs, xs, qs, most, o, e))
    case 1n++p:
      ends.at(n, words, g, most, few, some, o, ds, order, ts, gs, xs, qs, f, enough, +k => +lt => +ds => +order => +ts => +gs => +xs => +qs => +f => +e => +enough =>
        ends(p, k, K.le.trans(1n+k, n, 1n+p, lt, le), words, g, most, few, some, o, ds, order, ts, gs, xs, qs, f, e, enough), model(n, ds, order, ts, gs, xs, qs, most, o, e))

# The model goes on
# -----------------

def on.good(c: M.Cfg, on: R.Yes(Tu.is_on(c))) -> {Tu.is_bad(c) == False{} : Bool}:
  match c:
    case M.Cfg.on{_, _, _, _}:
      {==}
    case M.Cfg.end{_}:
      {==}
    case M.Cfg.bad{}:
      K.ff({True{} == False{} : Bool}, on)

def not_end(-G: Type, +k: Nat, +o: Sv.Spirv.Outcome, +most: U32, +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), e: {M.Steps(k, M.Cfg.end{o}, most) == c : M.Cfg}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Tu.is_on(c), True{}, Equal.cong(M.Cfg, Bool, x => Tu.is_on(x), M.Cfg.end{o}, c,
    Equal.trans(M.Cfg, M.Cfg.end{o}, M.Steps(k, M.Cfg.end{o}, most), c, Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{o}, most), M.Cfg.end{o}, Tu.ended(k, o, most)), e)), on))

# the law for f dispatches
def Goes(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg) -> Type:
  @+n: Nat -> @+ds: Mm.Buffers -> @+order: List<&2, Nat> -> @+ts: List<&2, Nat> -> @+gs: Sr.Grows() -> @+xs: M.Bytes() -> @+qs: M.Bytes() -> @+e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg} -> @+long: L.Le(Lw.Long(f, ts), n) -> {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}

def goes.rel(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +k: Nat, +os: List<&2, Nat>, +ts: List<&2, Nat>, +y: Sv.Spirv.Next, +d: M.Cfg, +e: {M.Steps(k, d, most) == c : M.Cfg}, +long: L.Le(Lw.Long(f, ts), k),
  ih: Goes(f, words, g, most, c), h: Sr.Rel(Lw.Host(words, g, most), os, ts, y, d)) -> {Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case Inl{+b}:
      Tu.not_bad({Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, k, most, c, (%b : {M.Steps(k, _, most) == c : M.Cfg}; e), on.good(c, on))
    case Inr{Inl{(+p, (_, +b))}}:
      not_end({Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, k, p, most, c, on, (%b : {M.Steps(k, _, most) == c : M.Cfg}; e))
    case Inr{Inr{(+ds, (+gs, (+xs, (+qs, (+a, +b)))))}}:
      %Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, os, ts, gs, xs, qs), a) : {Sv.Spirv.go(f, _, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}
      ih(k)(ds)(os)(ts)(gs)(xs)(qs)((%b : {M.Steps(k, _, most) == c : M.Cfg}; e))(long)

# fewer steps than those of the dispatch and f more
def fewer(+f: Nat, +u: Nat, +x: Sv.Spirv.Next, +h: Sv.Spirv.Host, +e: {Sv.Spirv.go(Nat.add(u, 1n+f), x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, m: {Sv.Spirv.go(1n+f, x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} | {Sv.Spirv.go(Nat.add(1n+f, u), x, h) == Sv.Spirv.go(1n+f, x, h) : Sv.Spirv.Outcome}) ->
  {Sv.Spirv.go(1n+f, x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match m:
    case Inl{a}:
      a
    case Inr{+a}:
      Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(1n+f, x, h), Sv.Spirv.go(Nat.add(1n+f, u), x, h), Sv.Spirv.Outcome.not_done{}, Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(1n+f, u), x, h), Sv.Spirv.go(1n+f, x, h), a),
        (%K.add.comm(u, 1n+f) : {Sv.Spirv.go(_, x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; e))

def goes.step(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +b: Nat, +k: Nat, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +long: L.Le(Lw.Long(f, ts), k), ih: Goes(f, words, g, most, c),
  +u: Nat, +y: Sv.Spirv.Next, +d: M.Cfg, +os: List<&2, Nat>, p: K.P2(L.Le(u, b), K.P2(Sr.Rel(Lw.Host(words, g, most), os, ts, y, d), {M.Steps(k, d, Sv.Spirv.Host.most(Lw.Host(words, g, most))) == c : M.Cfg})),
  go: @+f2: Nat -> {Sv.Spirv.go(Nat.add(u, 1n+f2), x, Lw.Host(words, g, most)) == Sv.Spirv.go(f2, y, Lw.Host(words, g, most)) : Sv.Spirv.Outcome}) ->
  {Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match p:
    case (_, (rel, e)):
      fewer(f, u, x, Lw.Host(words, g, most), Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(u, 1n+f), x, Lw.Host(words, g, most)), Sv.Spirv.go(f, y, Lw.Host(words, g, most)), Sv.Spirv.Outcome.not_done{}, go(f),
        goes.rel(f, words, g, most, c, on, k, os, ts, y, d, (%R.most.is(words, g, most) : {M.Steps(k, d, _) == c : M.Cfg}; e), long, ih, rel)), Fu.more(1n+f, u, x, Lw.Host(words, g, most)))

def goes.next(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +b: Nat, +k: Nat, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +long: L.Le(Lw.Long(f, ts), k), ih: Goes(f, words, g, most, c), h: R.Joined(b, Lw.Host(words, g, most), ts, x, k, c)) ->
  {Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case (+u, (+y, (+d, (+os, (p, go))))):
      goes.step(f, words, g, most, c, on, b, k, ts, x, long, ih, u, y, d, os, p, go)

# l: the steps of the model after this dispatch
def long.not(+t: Nat, +l: Nat, +n: Nat, +a: L.Le(2n+Nat.add(t, l), n), +b: L.Le(n, 1n+t)) -> L.Le(1n, 0n):
  Li.lin([t, l, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (a, (b, {==})))

def long.rest(+t: Nat, +l: Nat, +j: Nat, +k: Nat, +a: L.Le(2n+Nat.add(t, l), 1n+Nat.add(j, k)), +b: L.Le(j, 1n+t)) -> L.Le(l, k):
  Li.lin([t, l, j, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (a, (b, {==})))

def goes.whole(+f: Nat, +n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +long: L.Le(Lw.Long(1n+f, ts), n), ih: Goes(f, words, g, most, c),
  +one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, +j: Nat, +s: Me.St, +k: Nat,
  p1: K.P2(L.Le(j, 1n+Sv.Spirv.turn(ts)), {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>}),
  p2: K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, R.Later(ts, gs, xs, qs), most), most) == c : M.Cfg})) ->
  {Sv.Spirv.go(1n+f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match p1 p2:
    case Tuple{+a, +run} Tuple{+d, +e}:
      goes.next(f, words, g, most, c, on, Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), k, Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs),
        long.rest(Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts)), j, k, (%d : L.Le(2n+Nat.add(Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts))), _); long), a), ih,
        R.both(words, g, most, few, some, ds, order, ts, gs, xs, qs, j, s, k, c, one, a, run, e))

def goes.at(+f: Nat, +n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +long: L.Le(Lw.Long(1n+f, ts), n), ih: Goes(f, words, g, most, c), h: R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, c)) ->
  {Sv.Spirv.go(1n+f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case (_, Inr{(b, _)}):
      K.ff({Sv.Spirv.go(1n+f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, long.not(Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts)), n, long, b))
    case (+one, Inl{(+j, (+s, (+k, (p1, p2))))}):
      goes.whole(f, n, words, g, most, few, some, c, on, ds, order, ts, gs, xs, qs, long, ih, one, j, s, k, p1, p2)

# a dispatch starts with a step to take
def begins(+m: Sx.Module, +lc: Ln.Code, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +h: Sv.Spirv.Host, +one: {Sv.Spirv.control(ds, 1) == 0 : U32}) -> {Sv.Spirv.go(0n, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, lc}], g, most}, ds, order, ts, gs, xs, qs), h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, lc}], g, most}, ds, order, ts, gs, xs, qs),
    Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, lc, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(m)), On.Fresh(ds, Sv.Spirv.turn(ts))), lc, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}},
    On.opens(m, lc, Sx.Module.words(m), g, most, ds, order, ts, gs, xs, qs, one, {==})) : {Sv.Spirv.go(0n, _, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}
  {==}

def goes.none(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}) -> {Sv.Spirv.go(0n, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  %On.host(words, g, most) : {Sv.Spirv.go(0n, Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}
  begins(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), g, most, ds, order, ts, gs, xs, qs, Lw.Host(words, g, most), R.only(ds, one))

def goes(f: Nat, +n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}, +long: L.Le(Lw.Long(f, ts), n)) ->
  {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match f:
    case 0n:
      goes.none(words, g, most, ds, order, ts, gs, xs, qs, K.p2.fst({Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, Either<&2, &2, R.Whole(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, c), K.P2(L.Le(n, 1n+Sv.Spirv.turn(ts)), R.Yes(Tu.is_on(c)))>,
        R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, qs, most, c, on.good(c, on), e)))
    case 1n++p:
      goes.at(p, n, words, g, most, few, some, c, on, ds, order, ts, gs, xs, qs, long, +n => +ds => +order => +ts => +gs => +xs => +qs => +e => +long => goes(p, n, words, g, most, few, some, c, on, ds, order, ts, gs, xs, qs, e, long),
        R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, qs, most, c, on.good(c, on), e))

# The laws
# --------

# the first buffers have no marks
def first(+code: List<&2, U32>) -> {Mm.Buffers.settle(Sv.Spirv.first(code)) == Sv.Spirv.first(code) : Mm.Buffers}:
  {==}

def run.is(+f: Nat, +h: Sv.Spirv.Host, +code: List<&2, U32>, +order: List<&2, Nat>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: M.Bytes(), +o: Sv.Spirv.Outcome,
  e: {Sv.Spirv.go(f, Sv.Spirv.dispatch(h, Sv.Spirv.first(code), order, turns, grows, ins, Nil{}), h) == o : Sv.Spirv.Outcome}) -> {Lw.Run(f, h, code, order, turns, grows, ins) == o : Sv.Spirv.Outcome}:
  e

def Lw.ends(words, groups, most, code, order, turns, grows, ins, k, f, o, few, some, e, enough):
  run.is(f, Lw.Host(words, groups, most), code, order, turns, grows, ins, o,
    ends(k, k, K.le.refl(k), words, groups, most, few, some, o, Sv.Spirv.first(code), order, turns, grows, ins, Nil{}, f,
      (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(Sv.Spirv.first(code)), Sv.Spirv.first(code), first(code)) : {M.Steps(k, M.Next(_, M.Rest{turns, grows, ins, Nil{}}), most) == M.Cfg.end{o} : M.Cfg}; e), enough))

def early.of(+f: Nat, +g: Nat, +x: Sv.Spirv.Next, +h: Sv.Spirv.Host, +o: Sv.Spirv.Outcome, e: {Sv.Spirv.go(Nat.add(f, g), x, h) == o : Sv.Spirv.Outcome}, m: {Sv.Spirv.go(f, x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} | {Sv.Spirv.go(Nat.add(f, g), x, h) == Sv.Spirv.go(f, x, h) : Sv.Spirv.Outcome}) ->
  {Sv.Spirv.go(f, x, h) == o : Sv.Spirv.Outcome} | {Sv.Spirv.go(f, x, h) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match m:
    case Inl{a}:
      Inr{a}
    case Inr{a}:
      Inl{Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(f, x, h), Sv.Spirv.go(Nat.add(f, g), x, h), o, Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(f, g), x, h), Sv.Spirv.go(f, x, h), a), e)}

def early.run(+f: Nat, +g: Nat, +h: Sv.Spirv.Host, +code: List<&2, U32>, +order: List<&2, Nat>, +turns: List<&2, Nat>, +grows: List<&2, Maybe<&2, Nat>>, +ins: M.Bytes(), +o: Sv.Spirv.Outcome,
  e: {Lw.Run(Nat.add(f, g), h, code, order, turns, grows, ins) == o : Sv.Spirv.Outcome}) ->
  {Lw.Run(f, h, code, order, turns, grows, ins) == o : Sv.Spirv.Outcome} | {Lw.Run(f, h, code, order, turns, grows, ins) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  early.of(f, g, Sv.Spirv.dispatch(h, Sv.Spirv.first(code), order, turns, grows, ins, Nil{}), h, o, e, Fu.more(f, g, Sv.Spirv.dispatch(h, Sv.Spirv.first(code), order, turns, grows, ins, Nil{}), h))

def Lw.early(words, groups, most, code, order, turns, grows, ins, k, f, o, few, some, e):
  early.run(f, Lw.Bound(k, groups), Lw.Host(words, groups, most), code, order, turns, grows, ins, o,
    Lw.ends(words, groups, most, code, order, turns, grows, ins, k, Nat.add(f, Lw.Bound(k, groups)), o, few, some, e, Dv.le.right(f, Lw.Bound(k, groups))))

def Lw.goes_on(words, groups, most, code, order, turns, grows, ins, f, vs, m, b, r, few, some, e):
  run.is(f, Lw.Host(words, groups, most), code, order, turns, grows, ins, Sv.Spirv.Outcome.not_done{},
    goes(f, Lw.Long(f, turns), words, groups, most, few, some, M.Cfg.on{vs, m, b, r}, {==}, Sv.Spirv.first(code), order, turns, grows, ins, Nil{},
      (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(Sv.Spirv.first(code)), Sv.Spirv.first(code), first(code)) : {M.Steps(Lw.Long(f, turns), M.Next(_, M.Rest{turns, grows, ins, Nil{}}), most) == M.Cfg.on{vs, m, b, r} : M.Cfg}; e),
      K.le.refl(Lw.Long(f, turns))))
