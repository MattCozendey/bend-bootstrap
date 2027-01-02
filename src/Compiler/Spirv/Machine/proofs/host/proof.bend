import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/lin.bend as Li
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
import ../../../../../Shared/proofs/split.bend as By

# The run of the host is that of the model: the proof
# ===================================================

# How many steps
# --------------

# u: the steps of the lanes; x: the cost of j turns; c: that of one; p and q: the steps of the lanes but the first one, and 71 for each

def bound.def(+m: Nat, +g: U32) -> {Lw.Bound(m, g) == Nat.mul(m, 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n))) : Nat}:
  Equal.trans(Nat, Lw.Bound(m, g), Nat.mul(m, 1n+Nat.add(Lw.Single(), Nat.mul(U32.to_nat(g), 71n))),
    Nat.mul(m, 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n))),
    {==},
    Equal.cong(Nat, Nat, s => Nat.mul(m, 1n+Nat.add(s, Nat.mul(U32.to_nat(g), 71n))), Lw.Single(), 28n+Nat.add(28n, T.Cost(1n)), On.single.def(Unit{})))

def cancel(a: Nat, +b: Nat, +c: Nat, h: L.Le(Nat.add(a, b), Nat.add(a, c))) -> L.Le(b, c):
  match a:
    case 0n:
      h
    case 1n+p:
      cancel(p, b, c, h)

# f is a, and at least b more
def rest(+a: Nat, +b: Nat, +f: Nat, +h: L.Le(Nat.add(a, b), f)) -> {Nat.add(a, Nat.sub(f, a)) == f : Nat}:
  K.le.sub(a, f, K.le.trans(a, Nat.add(a, b), f, K.le.add(a, b), h))

# The model ends
# --------------

def Ended(c: M.Cfg, d: Sv.Spirv.Outcome) -> Sv.Spirv.Outcome:
  match c:
    case M.Cfg.end{o}:
      o
    case _:
      d

# the law for fewer than n steps of the model
def Ih(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome) -> Type:
  @+k: Nat -> @+lt: L.Le(1n+k, n) -> @+ds: Mm.Buffers -> @+order: List<&2, Nat> -> @+ts: List<&2, Nat> -> @+gs: Sr.Grows() -> @+xs: M.Bytes() -> @+qs: M.Bytes() -> @+f: Nat -> @+e: {M.Steps(k, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == M.Cfg.end{o} : M.Cfg} -> @+enough: L.Le(Lw.Bound(k, g), f) ->
    {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}

def ends.next(+n: Nat, +words: Nat, +g: U32, +most: U32, +o: Sv.Spirv.Outcome, +j: Nat, +k: Nat, +lt: L.Le(1n+k, n), +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +f: Nat, +enough: L.Le(Lw.Bound(1n+Nat.add(j, k), g), f), ih: Ih(n, words, g, most, o),
  h: R.Joined(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Lw.Host(words, g, most), ts, x, k, M.Cfg.end{o})) -> {Sv.Spirv.go(f, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match h:
    case (+u, (+y, (+d, (+os, (p, go))))):
      match p:
        case (+le, (rel, +e)):
          +all = K.le.trans(Nat.add(1n+u, Lw.Bound(k, g)), Lw.Bound(1n+Nat.add(j, k), g), f, (+t : Nat = 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n)); %Equal.sym(Nat, Lw.Bound(k, g), Nat.mul(k, t), bound.def(k, g)) : L.Le(Nat.add(1n+u, _), Lw.Bound(1n+Nat.add(j, k), g)); %Equal.sym(Nat, Lw.Bound(1n+Nat.add(j, k), g), Nat.mul(1n+Nat.add(j, k), t), bound.def(1n+Nat.add(j, k), g)) : L.Le(Nat.add(1n+u, Nat.mul(k, t)), _); +t2 : Nat = 1n+Nat.add(28n+Nat.add(28n, T.Cost(1n)), Nat.mul(U32.to_nat(g), 71n)); %Equal.sym(Nat, Nat.mul(Nat.add(j, k), t2), Nat.add(Nat.mul(j, t2), Nat.mul(k, t2)), Li.mul.add(j, k, t2)) : L.Le(Nat.add(1n+u, Nat.mul(k, t2)), Nat.add(t2, _)); Li.le([u, T.Cost(j), T.Cost(1n), Nat.mul(j, T.Cost(1n)), Nat.mul(K.pred(U32.to_nat(g)), 71n), Nat.mul(U32.to_nat(g), 71n), Nat.mul(j, t2), Nat.mul(k, t2)], [Li.F{Li.V{0n}, Li.P{Li.P{Li.C{28n}, Li.P{Li.C{28n}, Li.V{1n}}}, Li.V{4n}}}, Li.F{Li.V{1n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.F{Li.V{4n}, Li.V{5n}}, Li.F{Li.V{3n}, Li.V{6n}}], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{7n}}, Li.P{Li.P{Li.C{1n}, Li.P{Li.P{Li.C{28n}, Li.P{Li.C{28n}, Li.V{2n}}}, Li.V{5n}}}, Li.P{Li.V{6n}, Li.V{7n}}}, (le, (On.cost(j, j, K.le.succ(j, j, K.le.refl(j))), (By.nat(U32.to_nat(g), m => L.Le(Nat.mul(K.pred(m), 71n), Nat.mul(m, 71n)), {==}, +p2 => Dv.le.right(71n, Nat.mul(p2, 71n))), (On.mul.le(j, T.Cost(1n), t2, Li.le([T.Cost(1n), Nat.mul(U32.to_nat(g), 71n)], [], Li.V{0n}, Li.P{Li.C{1n}, Li.P{Li.P{Li.C{28n}, Li.P{Li.C{28n}, Li.V{0n}}}, Li.V{1n}}}, {==})), {==})))))), enough)
          +f2 = Nat.sub(f, 1n+u)
          %rest(1n+u, Lw.Bound(k, g), f, all) : {Sv.Spirv.go(_, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
          %K.add.succ(u, f2) : {Sv.Spirv.go(_, x, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}
          Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(u, 1n+f2), x, Lw.Host(words, g, most)), Sv.Spirv.go(f2, y, Lw.Host(words, g, most)), o, go(f2),
            {\{Inl: +b => Tu.not_bad({Sv.Spirv.go(f2, y, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}, k, most, M.Cfg.end{o}, (%b : {M.Steps(k, _, most) == M.Cfg.end{o} : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == M.Cfg.end{o} : M.Cfg}; e)), {==}); \{Inr: \{Inl: \{Tuple: +p3 => \{Tuple: +a => +b => (%Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.Next.end{p3}, a) : {Sv.Spirv.go(f2, _, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}; Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(f2, Sv.Spirv.Next.end{p3}, Lw.Host(words, g, most)), p3, o, Fu.ended(f2, p3, Lw.Host(words, g, most)), Equal.cong(M.Cfg, Sv.Spirv.Outcome, c => Ended(c, p3), M.Cfg.end{p3}, M.Cfg.end{o}, Equal.trans(M.Cfg, M.Cfg.end{p3}, M.Steps(k, M.Cfg.end{p3}, most), M.Cfg.end{o}, Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{p3}, most), M.Cfg.end{p3}, Tu.ended(k, p3, most)), (%b : {M.Steps(k, _, most) == M.Cfg.end{o} : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == M.Cfg.end{o} : M.Cfg}; e)))))); \{}}; \{}}; \{Inr: \{Tuple: +ds => \{Tuple: +gs => \{Tuple: +xs => \{Tuple: +qs => \{Tuple: +a => +b => (%Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, os, ts, gs, xs, qs), a) : {Sv.Spirv.go(f2, _, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}; ih(k)(lt)(ds)(os)(ts)(gs)(xs)(qs)(f2)((%b : {M.Steps(k, _, most) == M.Cfg.end{o} : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == M.Cfg.end{o} : M.Cfg}; e)))(cancel(1n+u, Lw.Bound(k, g), Nat.sub(f, 1n+u), (%Equal.sym(Nat, Nat.add(1n+u, Nat.sub(f, 1n+u)), f, rest(1n+u, Lw.Bound(k, g), f, all)) : L.Le(Nat.add(1n+u, Lw.Bound(k, g)), _); all)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @h2: Sr.Rel(Lw.Host(words, g, most), os, ts, y, d) -> {Sv.Spirv.go(f2, y, Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}}(rel))

def ends.at(+n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +o: Sv.Spirv.Outcome, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +f: Nat, +enough: L.Le(Lw.Bound(n, g), f), ih: Ih(n, words, g, most, o),
  h: R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, M.Cfg.end{o})) -> {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}:
  match h:
    case (_, Inr{(_, on)}):
      K.ff({Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == o : Sv.Spirv.Outcome}, on)
    case (+one, Inl{(+j, (+s, (+k, (p1, p2))))}):
      match p1 p2:
        case Tuple{+a, +run} Tuple{+d, +e}:
          ends.next(n, words, g, most, o, j, k, (%Equal.sym(Nat, n, 1n+Nat.add(j, k), d) : L.Le(1n+k, _); Dv.le.right(j, k)), Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), f,
            (%d : L.Le(Lw.Bound(_, g), f); enough), ih, R.both(words, g, most, few, some, ds, order, ts, gs, xs, qs, j, s, k, M.Cfg.end{o}, one, a, run, e))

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

# the law for f dispatches
def Goes(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg) -> Type:
  @+n: Nat -> @+ds: Mm.Buffers -> @+order: List<&2, Nat> -> @+ts: List<&2, Nat> -> @+gs: Sr.Grows() -> @+xs: M.Bytes() -> @+qs: M.Bytes() -> @+e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg} -> @+long: L.Le(Lw.Long(f, ts), n) -> {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}

def goes.next(+f: Nat, +words: Nat, +g: U32, +most: U32, +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +b: Nat, +k: Nat, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +long: L.Le(Lw.Long(f, ts), k), ih: Goes(f, words, g, most, c), h: R.Joined(b, Lw.Host(words, g, most), ts, x, k, c)) ->
  {Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case (+u, (+y, (+d, (+os, (p, go))))):
      match p:
        case (+_, (rel, +e)):
          {\{Inl: a2 => a2; \{Inr: +a2 => Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)), Sv.Spirv.go(Nat.add(1n+f, u), x, Lw.Host(words, g, most)), Sv.Spirv.Outcome.not_done{}, Equal.sym(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(1n+f, u), x, Lw.Host(words, g, most)), Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)), a2), (%K.add.comm(u, 1n+f) : {Sv.Spirv.go(_, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(u, 1n+f), x, Lw.Host(words, g, most)), Sv.Spirv.go(f, y, Lw.Host(words, g, most)), Sv.Spirv.Outcome.not_done{}, go(f), {\{Inl: +b2 => Tu.not_bad({Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, k, most, c, (%b2 : {M.Steps(k, _, most) == c : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == c : M.Cfg}; e)), on.good(c, on)); \{Inr: \{Inl: \{Tuple: +p2 => \{Tuple: _ => +b2 => K.ff({Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, Equal.trans(Bool, False{}, Tu.is_on(c), True{}, Equal.cong(M.Cfg, Bool, x2 => Tu.is_on(x2), M.Cfg.end{p2}, c, Equal.trans(M.Cfg, M.Cfg.end{p2}, M.Steps(k, M.Cfg.end{p2}, most), c, Equal.sym(M.Cfg, M.Steps(k, M.Cfg.end{p2}, most), M.Cfg.end{p2}, Tu.ended(k, p2, most)), (%b2 : {M.Steps(k, _, most) == c : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == c : M.Cfg}; e)))), on)); \{}}; \{}}; \{Inr: \{Tuple: +ds => \{Tuple: +gs => \{Tuple: +xs => \{Tuple: +qs => \{Tuple: +a => +b2 => (%Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, os, ts, gs, xs, qs), a) : {Sv.Spirv.go(f, _, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}; ih(k)(ds)(os)(ts)(gs)(xs)(qs)((%b2 : {M.Steps(k, _, most) == c : M.Cfg}; (%R.most.is(words, g, most) : {M.Steps(k, d, _) == c : M.Cfg}; e)))(long)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @h2: Sr.Rel(Lw.Host(words, g, most), os, ts, y, d) -> {Sv.Spirv.go(f, y, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}}(rel)))); \{}}} : @m2: {Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome} | {Sv.Spirv.go(Nat.add(1n+f, u), x, Lw.Host(words, g, most)) == Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) : Sv.Spirv.Outcome} -> {Sv.Spirv.go(1n+f, x, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}}(Fu.more(1n+f, u, x, Lw.Host(words, g, most)))

def goes.at(+f: Nat, +n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +long: L.Le(Lw.Long(1n+f, ts), n), ih: Goes(f, words, g, most, c), h: R.Goes(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, c)) ->
  {Sv.Spirv.go(1n+f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match h:
    case (_, Inr{(b, _)}):
      K.ff({Sv.Spirv.go(1n+f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}, Li.le([Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts)), n], [Li.F{Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.V{2n}}, Li.F{Li.V{2n}, Li.P{Li.C{1n}, Li.V{0n}}}], Li.C{1n}, Li.C{0n}, (long, (b, {==}))))
    case (+one, Inl{(+j, (+s, (+k, (p1, p2))))}):
      match p1 p2:
        case Tuple{+a, +run} Tuple{+d, +e}:
          goes.next(f, words, g, most, c, on, Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), k, Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs),
            Li.le([Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts)), j, k], [Li.F{Li.P{Li.C{2n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.P{Li.C{1n}, Li.P{Li.V{2n}, Li.V{3n}}}}, Li.F{Li.V{2n}, Li.P{Li.C{1n}, Li.V{0n}}}], Li.V{1n}, Li.V{3n}, ((%d : L.Le(2n+Nat.add(Sv.Spirv.turn(ts), Lw.Long(f, Sv.Spirv.rest(Nat, ts))), _); long), (a, {==}))), ih,
            R.both(words, g, most, few, some, ds, order, ts, gs, xs, qs, j, s, k, c, one, a, run, e))

def goes(f: Nat, +n: Nat, +words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: R.Yes(U32.is_lt(0, g)), +c: M.Cfg, +on: R.Yes(Tu.is_on(c)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +e: {M.Steps(n, M.Next(Mm.Buffers.settle(ds), M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}, +long: L.Le(Lw.Long(f, ts), n)) ->
  {Sv.Spirv.go(f, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}:
  match f:
    case 0n:
      %On.host(words, g, most) : {Sv.Spirv.go(0n, Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, qs), Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}
      %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most}, ds, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(Ck.Tree(words))), On.Fresh(ds, Sv.Spirv.turn(ts))), Ds.Code.of(Ck.Tree(words)), order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}}, On.opens(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), Sx.Module.words(Ck.Tree(words)), g, most, ds, order, ts, gs, xs, qs, R.only(ds, K.p2.fst({Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, Either<&2, &2, R.Whole(n, Sv.Spirv.turn(ts), Mm.Buffers.settle(ds), R.Later(ts, gs, xs, qs), most, c), K.P2(L.Le(n, 1n+Sv.Spirv.turn(ts)), R.Yes(Tu.is_on(c)))>, R.model(n, Mm.Buffers.settle(ds), ts, gs, xs, qs, most, c, on.good(c, on), e))), {==})) : {Sv.Spirv.go(0n, _, Lw.Host(words, g, most)) == Sv.Spirv.Outcome.not_done{} : Sv.Spirv.Outcome}
      {==}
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
