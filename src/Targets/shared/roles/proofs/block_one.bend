# roles: the writer of a block at an entry of one word
# ====================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./block_spec.bend as S
import ./names_spec.bend as Ns
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/sized.bend as Si
import ../../../../Compiler/Names/proof.bend as Np
import ./block_items.bend as I
import ./block_row.bend as R
import ./block_mean.bend as Me
import ./block_label.bend as La
import ./block_step.bend as St
import ./block_leaf.bend as Lf
import ./block_known.bend as Kn
import ./block_state.bend as T

def zt(+c: T.Ctx, +js: I.Its()) -> Gc.Le(T.C.z(c), I.Top(js, T.C.z(c))):
  L.le.up(Nat.double(I.Cnt(js)), T.C.z(c))

# the words of the item on top
def item(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, Con{it, js}, cs, m, n)) -> I.It.at(it, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c)))):
  ((((a, _), _), _), _) = ok
  a

def goes(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, Con{it, js}, cs, m, n)) -> I.Cond(T.C.u(c), I.It.go(it, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))):
  ((((_, a), _), _), _) = ok
  a

def nums(+c: T.Ctx, +q: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, js, cs, m, n)) -> T.Num(c, q, js, R.len(cs), n):
  (_, (a, _)) = ok
  a

def inv(+c: T.Ctx, +q: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, js, cs, m, n)) -> T.Inv(c, js, cs, m):
  (a, _) = ok
  a

def lt(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, Con{it, js}, cs, m, n)) -> Gc.Le(1n+Nat.add(R.len(cs), T.C.a(c)), T.C.end(c)):
  K.le.trans(1n+Nat.add(R.len(cs), T.C.a(c)), T.C.z(c), T.C.end(c), T.row.low(c, R.len(cs), K.le.trans(1n+R.len(cs), Nat.add(T.It.words(it), R.len(cs)), T.C.k(c), L.le.right(1n, T.It.words(it), R.len(cs), T.it.one(it)),
    T.room.one(c, q, it, js, R.len(cs), n, nums(c, q, Con{it, js}, cs, m, n, ok)))), K.le.trans(T.C.z(c), T.C.hi(c), T.C.end(c), T.z.hi(c), T.hi.end(c)))

def te(+c: T.Ctx, +q: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, ok: T.Ok(c, q, Con{it, js}, cs, m, n)) -> Gc.Le(2n+I.Top(js, T.C.z(c)), T.C.end(c)):
  K.le.trans(2n+I.Top(js, T.C.z(c)), T.C.hi(c), T.C.end(c), T.top.hi(c, Con{it, js}, T.room.all(c, q, Con{it, js}, R.len(cs), n, nums(c, q, Con{it, js}, cs, m, n, ok))), T.hi.end(c))

# the steps that are left are enough to find a label
def steps(+c: T.Ctx, +p: Nat, +it: I.It, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +co: Gc.Le(1n, T.It.cost(it)), ok: T.Ok(c, 1n+p, Con{it, js}, cs, m, n)) -> Gc.Le(1n+Ns.Names.count(T.C.ns(c)), p):
  (_, ((_, (_, +st)), _)) = ok
  L.lin([Ns.Names.count(T.C.ns(c)), p, T.It.cost(it), T.Cost(js), Nat.mul(5n, n)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.C{1n}, L.V{2n}}, L.F{L.P{L.P{L.V{2n}, L.V{3n}}, L.P{L.V{4n}, L.P{L.C{4n}, L.V{0n}}}}, L.P{L.C{1n}, L.V{1n}}}], (co, (st, Unit{})), {==})

# the item on top gives the word lo, hi, and the run goes on
def one(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +it: I.It, +lo: Word(32n), +hi: Word(32n), +ew: {T.It.words(it) == 1n : Nat}, +ne: Gc.Le(1n, T.It.need(it)), +co: Gc.Le(1n, T.It.cost(it)), +pl: {Me.Cell.is_plain(T.Cell(lo, hi)) == True{} : Bool},
  +same: {Me.Push(T.C.bn(c), T.C.kids(c), T.Cell(lo, hi), T.Row(c, cs)) == T.It.does(it, T.C.bn(c), T.C.kids(c), T.Row(c, cs)) : Me.Got()}, +ok: T.Ok(c, 1n+p, Con{it, js}, cs, m, n), next: T.Next(c, p),
  e: {T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n) == T.Run(c, p, js, 1n+R.len(cs), T.Put(c, R.len(cs), m, lo, hi), n) : Nt.Res}) -> T.Res(c, T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n)):
  T.res.move(c, T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n), T.Run(c, p, js, 1n+R.len(cs), T.Put(c, R.len(cs), m, lo, hi), n), e,
    T.after.word(c, 1n, p, it, js, cs, m, n, lo, hi, ew, ne, co, pl, same, ok, +o => next(p, K.le.refl(p), js, St.Snoc(cs, T.Cell(lo, hi)), T.Put(c, R.len(cs), m, lo, hi), n, o)))

# the item on top does not go over
def stop(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +it: I.It, +ok: T.Ok(c, 1n+p, Con{it, js}, cs, m, n), e: {T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, T.C.r(c), T.C.g(c))} : Nt.Res}, no: I.Cond(T.C.u(c), Empty)) -> T.Res(c, T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n)):
  T.none(c, T.Run(c, 1n+p, Con{it, js}, R.len(cs), m, n), Con{it, js}, cs, m, inv(c, 1n+p, Con{it, js}, cs, m, n, ok), e, no)

def cond.map(u: Bool, -a: Data, -d: Data, f: a -> d, h: I.Cond(u, a)) -> I.Cond(u, d):
  match u h:
    case True{} x: f(x)
    case False{} _: Unit{}

def goes.no(-d: Data, h: Gc.And({False{} == True{} : Bool}, d)) -> Empty:
  (e, _) = h
  K.ff(Empty, e)

# Known words
# -----------

def zeros(+k: Word(24n)) -> {Word.and(24n, k, Word.zero(24n)) == Word.zero(24n) : Word(24n)}:
  Wo.and.zero(24n, k)

def offer.plain(+k: Word(24n)) -> {Bool.not(Nat.is_eq(B.Word.tag(S.Offer.high(k)), 16n)) && (Bool.not(Nat.is_eq(B.Word.tag(S.Offer.high(k)), 14n)) && Bool.not(Nat.is_eq(B.Word.tag(S.Offer.high(k)), 10n)) && Bool.not(Nat.is_eq(B.Word.tag(S.Offer.high(k)), 11n))) == True{} : Bool}:
  %Equal.sym(Word(24n), Word.and(24n, k, Word.zero(24n)), Word.zero(24n), zeros(k)) : {Bool.not(Nat.is_eq(U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}), 16n)) && (Bool.not(Nat.is_eq(U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}), 14n)) && Bool.not(Nat.is_eq(U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}), 10n)) && Bool.not(Nat.is_eq(U32.to_nat(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}}}), 11n))) == True{} : Bool}
  {==}

def push.word(+bn: B.Names, +kids: B.Vals(), +lo: U32, +hi: U32, g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{lo, hi}, g) == S.Word.push(bn, kids, lo, hi, g) : Me.Got()}:
  {==}

def push.hole(+bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{0, 18}, g) == S.Item.push(B.Item.hole{}, g) : Me.Got()}:
  match g:
    case Some{B.Got{_, _}}: {==}
    case None{}: {==}

def hole.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.hole{}}, js}, cs, m, n), next: T.Next(c, p), h: I.It.at(I.It.new{S.Entry.hole{}}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.hole{}}, js}, R.len(cs), m, n)):
  (+w, +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.hole{}}, Lf.Bits(0), Lf.Bits(18), {==}, {==}, {==}, {==}, push.hole(T.C.bn(c), T.C.kids(c), T.Row(c, cs)), ok, next,
    Lf.hole(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.hole{}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.hole{}}, js, cs, m, n, ok), w, f))

def child.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, i: U32, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.child{i}}, js}, cs, m, n), next: T.Next(c, p), h: I.It.at(I.It.new{S.Entry.child{i}}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.child{i}}, js}, R.len(cs), m, n)):
  match i ok h:
    case U32{+x} +ok Tuple{+w, +f}:
      one(c, p, js, cs, m, n, I.It.new{S.Entry.child{U32{x}}}, x, Lf.Bits(17), {==}, {==}, {==}, {==}, {==}, ok, next,
        Kn.child(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.child{U32{x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.child{U32{x}}}, js, cs, m, n, ok), x, w, f))

def offer.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, t: U32, +k: Word(24n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.offer{t, k}}, js}, cs, m, n), next: T.Next(c, p), h: I.It.at(I.It.new{S.Entry.offer{t, k}}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.offer{t, k}}, js}, R.len(cs), m, n)):
  match t ok h:
    case U32{+x} +ok Tuple{+w, +f}:
      one(c, p, js, cs, m, n, I.It.new{S.Entry.offer{U32{x}, k}}, x, Kn.High(k), {==}, {==}, {==}, offer.plain(k), {==}, ok, next,
        Kn.offer(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.offer{U32{x}, k}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.offer{U32{x}, k}}, js, cs, m, n, ok), x, k, w, f))

def hole(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.hole{}}, js}, cs, m, n), next: T.Next(c, p)) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.hole{}}, js}, R.len(cs), m, n)):
  hole.at(c, p, js, cs, m, n, ok, next, item(c, 1n+p, I.It.new{S.Entry.hole{}}, js, cs, m, n, ok))

def child(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +i: U32, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.child{i}}, js}, cs, m, n), next: T.Next(c, p)) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.child{i}}, js}, R.len(cs), m, n)):
  child.at(c, p, js, cs, m, n, i, ok, next, item(c, 1n+p, I.It.new{S.Entry.child{i}}, js, cs, m, n, ok))

def offer(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +t: U32, +k: Word(24n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.offer{t, k}}, js}, cs, m, n), next: T.Next(c, p)) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.offer{t, k}}, js}, R.len(cs), m, n)):
  offer.at(c, p, js, cs, m, n, t, k, ok, next, item(c, 1n+p, I.It.new{S.Entry.offer{t, k}}, js, cs, m, n, ok))

# Labels
# ------

def Ks() -> Data:
  List<&2, Nm.Name()>

def Has(+ks: Ks(), +k: Nm.Name(), +t: Bool) -> Data:
  {S.Names.has(ks, k) == t : Bool}

# w is the number that the law reads as k; or it is none, and k is not one of ks
def Label.is(+w: Nt.Wd, +ks: Ks(), +all: List<&2, B.Label>, +k: Nm.Name()) -> Data:
  Gc.Alt(Gc.And({w == Nt.Wd.none{} : Nt.Wd}, Has(ks, k, False{})), Hp.Ex(Word(32n), v => Gc.And({w == Nt.Wd.u32{v} : Nt.Wd}, {B.Labels.find(all, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>})))

def has.other(+ks: Ks(), +j: Nm.Name(), +k: Nm.Name(), +w: Nt.Wd, +all: List<&2, B.Label>, +e: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: Label.is(w, ks, all, k)) -> Label.is(w, Con{j, ks}, all, k):
  match h:
    case Inl{Tuple{a, b}}: Inl{(a, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, e) : {Bool.or(_, S.Names.has(ks, k)) == False{} : Bool}; b))}
    case Inr{x}: Inr{x}

def label.here(x: U32, +j: Nm.Name(), +ks: Ks(), +all: List<&2, B.Label>, h: {B.Labels.find(all, x) == Some{j} : Maybe<&2, Nm.Name()>}) -> Label.is(S.Wd.u32(x), Con{j, ks}, all, j):
  match x h:
    case U32{+v} e: Inr{(v, ({==}, e))}

def label.if(t: Bool, +j: Nm.Name(), +ks: Ks(), +x: U32, +w: Nt.Wd, +all: List<&2, B.Label>, +k: Nm.Name(), +e: {Sd.Name.is_eq(k, j) == t : Bool}, h: {B.Labels.find(all, x) == Some{j} : Maybe<&2, Nm.Name()>}, more: Label.is(w, ks, all, k)) ->
  Label.is(Bool.pick(Nt.Wd, t, S.Wd.u32(x), w), Con{j, ks}, all, k):
  match t:
    case True{}:
      %Equal.sym(Nm.Name(), k, j, Np.name.eq(k, j, e)) : Label.is(S.Wd.u32(x), Con{j, ks}, all, _)
      label.here(x, j, ks, all, h)
    case False{}: has.other(ks, j, k, w, all, Np.name.sym(k, j, e), more)

def named(ks: Ks(), +all: List<&2, B.Label>, +ns: Nm.Names, +k: Nm.Name(), h: Ns.Labels.apart(ks, all, ns)) -> Label.is(La.Named(ks, ns, k), ks, all, k):
  match ks h:
    case Nil{} _: Inl{({==}, {==})}
    case Con{+j, +rest} Tuple{a, Tuple{_, d}}:
      label.if(Sd.Name.is_eq(k, j), j, rest, Nm.Names.label(ns, j), La.Named(rest, ns, k), all, k, {==}, a, named(rest, all, ns, k, d))

# the run that finds the number of k
def Finds(+q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +k: Nm.Name(), +s: Nt.State) -> Data:
  {Gc.Fn.run(q, Nt.Fn.rt{u}, [Nt.Wd.lab{k}], s, fs) == Nt.Res.ret{w, s} : Nt.Res}

def find.all(ks: Ks(), +q: Nat, +u: Nat, +fs: List<&2, Nt.Fun>, +ns: Nm.Names, +k: Nm.Name(), +m: I.Mem(), +r: Gc.Regs, +g: Hp.Eng, linked: Gc.Funs.in(Bl.Label.all(ks, ns, u), fs), +steps: Gc.Le(La.Len(ks), q)) ->
  Finds(1n+q, u, fs, La.Named(ks, ns, k), k, Hp.State.of(m, r, g)):
  match ks linked:
    case Nil{} Tuple{+here, _}:
      Do.fun.run(Rt.Def(u, 1n, Rt.Ret(Nt.Wd.none{})), q, [Nt.Wd.lab{k}], Hp.State.of(m, r, g), fs, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, r, g)}, here, {==}, (Nt.Wd.none{}, ({==}, {==})))
    case Con{+j, +rest} li:
      La.found(Con{j, rest}, 1n+q, u, fs, Con{j, rest}, ns, k, m, r, g, li, {==}, K.le.refl(1n+La.Len(rest)), K.le.succ(1n+La.Len(rest), q, steps))

def Found(+c: T.Ctx, +q: Nat, +k: Nm.Name(), +m: I.Mem()) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And(Finds(q, Bl.Code.label(T.C.b(c)), T.C.fs(c), w, k, Hp.State.of(m, T.C.r(c), T.C.g(c))),
    Gc.Alt(Gc.And({w == Nt.Wd.none{} : Nt.Wd}, Has(T.C.ks(c), k, False{})), Hp.Ex(Word(32n), v => Gc.And({w == Nt.Wd.u32{v} : Nt.Wd}, {B.Names.label(T.C.bn(c), U32{v}) == Some{k} : Maybe<&2, Nm.Name()>})))))

def found.of(ns: Nm.Names, +b: Nat, +o: Nt.Ins, +fs: List<&2, Nt.Fun>, +us: List<&2, B.Func>, q: Nat, +k: Nm.Name(), +m: I.Mem(), +r: Gc.Regs, +g: Hp.Eng, linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), fine: Ns.Names.fine(ns), steps: Gc.Le(1n+Ns.Names.count(ns), q)) ->
  Hp.Ex(Nt.Wd, w => Gc.And(Finds(q, Bl.Code.label(b), fs, w, k, Hp.State.of(m, r, g)),
    Gc.Alt(Gc.And({w == Nt.Wd.none{} : Nt.Wd}, Has(Ns.Names.keys(ns), k, False{})), Hp.Ex(Word(32n), v => Gc.And({w == Nt.Wd.u32{v} : Nt.Wd}, {B.Names.label(Ns.Names.of(ns, us), U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}))))):
  match ns q linked fine steps:
    case Nm.Names{+ls, +gs, +ks, +hs} 0n _ _ no: K.ff(Hp.Ex(Nt.Wd, w => Gc.And(Finds(0n, Bl.Code.label(b), fs, w, k, Hp.State.of(m, r, g)),
      Gc.Alt(Gc.And({w == Nt.Wd.none{} : Nt.Wd}, Has(ks, k, False{})), Hp.Ex(Word(32n), v => Gc.And({w == Nt.Wd.u32{v} : Nt.Wd}, {B.Names.label(Ns.Names.of(Nm.Names{ls, gs, ks, hs}, us), U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}))))), no)
    case Nm.Names{+ls, +gs, +ks, +hs} 1n+(+p) Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, li}}}}}}} fi st:
      +n1 = {Nm.Names{ls, gs, ks, hs} : Nm.Names}
      (La.Named(ks, n1, k), (find.all(ks, p, Bl.Code.label(b), fs, n1, k, m, r, g, li, st), named(ks, Ns.Labels.of(ks, n1), n1, k, fi)))

# FACT: Code.label finds the number of a label
def found(+c: T.Ctx, +q: Nat, +k: Nm.Name(), +m: I.Mem(), steps: Gc.Le(1n+Ns.Names.count(T.C.ns(c)), q)) -> Found(c, q, k, m):
  found.of(T.C.ns(c), T.C.b(c), T.C.o(c), T.C.fs(c), T.C.us(c), q, k, m, T.C.r(c), T.C.g(c), T.C.linked(c), T.C.fine(c), steps)

# Values of one word
# ------------------

def leaf.is(+v: Nt.Wd, +m: I.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{v}, m, new, old, w)) -> {w == v : Nt.Wd}:
  Ah.holds.arr(m, new, old, v, w, Ah.leaf(v, m, new, old, w, h))

def of.bits(x: U32) -> {U32{Lf.Bits(x)} == x : U32}:
  match x:
    case U32{_}: {==}

def Pushed(+c: T.Ctx, +x: Fl.Val, g: Me.Got()) -> Me.Got():
  S.Item.push(B.Item.val{S.Val.sent(x)}, g)

def nil.same(+bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{0, 12}, g) == S.Item.push(B.Item.val{Fl.Val.nil{}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: {==}
    case None{}: {==}

def nil.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.nil{}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.nil{}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.nil{}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.nil{}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.nil{}}}, Lf.Bits(0), Lf.Bits(12), {==}, {==}, {==}, {==}, nil.same(T.C.bn(c), T.C.kids(c), T.Row(c, cs)), ok, next,
    Lf.nil(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.nil{}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.nil{}}}, js, cs, m, n, ok), leaf.is(Nt.Wd.nil{}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def rfl.same(+bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{0, 1}, g) == S.Item.push(B.Item.val{Fl.Val.rfl{}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: {==}
    case None{}: {==}

def rfl.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.rfl{}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.rfl{}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.rfl{}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.rfl{}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.rfl{}}}, Lf.Bits(0), Lf.Bits(1), {==}, {==}, {==}, {==}, rfl.same(T.C.bn(c), T.C.kids(c), T.Row(c, cs)), ok, next,
    Lf.rfl(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.rfl{}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.rfl{}}}, js, cs, m, n, ok), leaf.is(Nt.Wd.rfl{}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def opq.same(+bn: B.Names, +kids: B.Vals(), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{0, 2}, g) == S.Item.push(B.Item.val{Fl.Val.opq{}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: {==}
    case None{}: {==}

def opq.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.opq{}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.opq{}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.opq{}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.opq{}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.opq{}}}, Lf.Bits(0), Lf.Bits(2), {==}, {==}, {==}, {==}, opq.same(T.C.bn(c), T.C.kids(c), T.Row(c, cs)), ok, next,
    Lf.opq(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.opq{}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.opq{}}}, js, cs, m, n, ok), leaf.is(Nt.Wd.opq{}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def u32.same(+bn: B.Names, +kids: B.Vals(), +x: Word(32n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{x}, 8}, g) == S.Item.push(B.Item.val{Fl.Val.u32{U32{x}}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: {==}
    case None{}: {==}

def u32.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(32n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.u32{U32{x}}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.u32{U32{x}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.u32{U32{x}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.u32{U32{x}}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.u32{U32{x}}}}, x, Lf.Bits(8), {==}, {==}, {==}, {==}, u32.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Lf.u32(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.u32{U32{x}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.u32{U32{x}}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.u32{x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def nat.back(+i: Nat, +h: {Nt.Nat.fits(i) == True{} : Bool}) -> {U32.to_nat(U32{Lf.Bits(U32.from_nat(i))}) == i : Nat}:
  %Equal.sym(U32, U32{Lf.Bits(U32.from_nat(i))}, U32.from_nat(i), of.bits(U32.from_nat(i))) : {U32.to_nat(_) == i : Nat}
  K.eq.nat(U32.to_nat(U32.from_nat(i)), i, h)

def nat.same(+bn: B.Names, +kids: B.Vals(), +i: Nat, +h: {Nt.Nat.fits(i) == True{} : Bool}, g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Lf.Bits(U32.from_nat(i))}, 7}, g) == S.Item.push(B.Item.val{Fl.Val.nat{i}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Nat, Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.nat{j}}, st}, rest}}, U32.to_nat(U32{Lf.Bits(U32.from_nat(i))}), i, nat.back(i, h))
    case None{}: {==}

def nat.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +i: Nat, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.nat{i}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.nat{i}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.nat{i}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.nat{i}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.nat{i}}}, Lf.Bits(U32.from_nat(i)), Lf.Bits(7), {==}, {==}, {==}, {==}, nat.same(T.C.bn(c), T.C.kids(c), i, good, T.Row(c, cs)), ok, next,
    Lf.nat(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.nat{i}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.nat{i}}}, js, cs, m, n, ok), i, Lf.Bits(U32.from_nat(i)), of.bits(U32.from_nat(i)), leaf.is(Nt.Wd.nat{i}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n0.same(+bn: B.Names, +kids: B.Vals(), +x: Word(0n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(0n, 32n, x)}, 9}, g) == S.Item.push(B.Item.val{Fl.Val.word{0n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(0n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{0n, j}}, st}, rest}}, Sd.Word.resize(32n, 0n, Sd.Word.resize(0n, 32n, x)), x, Si.back(32n, 0n, x, {==}))
    case None{}: {==}

def word.n0.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(0n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{0n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{0n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{0n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{0n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{0n, x}}}, Sd.Word.resize(0n, 32n, x), Lf.Bits(9), {==}, {==}, {==}, {==}, word.n0.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n0(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{0n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{0n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{0n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n1.same(+bn: B.Names, +kids: B.Vals(), +x: Word(1n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(1n, 32n, x)}, 265}, g) == S.Item.push(B.Item.val{Fl.Val.word{1n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(1n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{1n, j}}, st}, rest}}, Sd.Word.resize(32n, 1n, Sd.Word.resize(1n, 32n, x)), x, Si.back(32n, 1n, x, {==}))
    case None{}: {==}

def word.n1.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(1n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{1n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{1n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{1n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{1n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{1n, x}}}, Sd.Word.resize(1n, 32n, x), Lf.Bits(265), {==}, {==}, {==}, {==}, word.n1.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n1(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{1n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{1n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{1n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n2.same(+bn: B.Names, +kids: B.Vals(), +x: Word(2n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(2n, 32n, x)}, 521}, g) == S.Item.push(B.Item.val{Fl.Val.word{2n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(2n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{2n, j}}, st}, rest}}, Sd.Word.resize(32n, 2n, Sd.Word.resize(2n, 32n, x)), x, Si.back(32n, 2n, x, {==}))
    case None{}: {==}

def word.n2.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(2n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{2n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{2n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{2n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{2n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{2n, x}}}, Sd.Word.resize(2n, 32n, x), Lf.Bits(521), {==}, {==}, {==}, {==}, word.n2.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n2(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{2n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{2n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{2n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n3.same(+bn: B.Names, +kids: B.Vals(), +x: Word(3n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(3n, 32n, x)}, 777}, g) == S.Item.push(B.Item.val{Fl.Val.word{3n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(3n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{3n, j}}, st}, rest}}, Sd.Word.resize(32n, 3n, Sd.Word.resize(3n, 32n, x)), x, Si.back(32n, 3n, x, {==}))
    case None{}: {==}

def word.n3.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(3n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{3n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{3n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{3n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{3n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{3n, x}}}, Sd.Word.resize(3n, 32n, x), Lf.Bits(777), {==}, {==}, {==}, {==}, word.n3.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n3(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{3n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{3n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{3n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n4.same(+bn: B.Names, +kids: B.Vals(), +x: Word(4n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(4n, 32n, x)}, 1033}, g) == S.Item.push(B.Item.val{Fl.Val.word{4n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(4n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{4n, j}}, st}, rest}}, Sd.Word.resize(32n, 4n, Sd.Word.resize(4n, 32n, x)), x, Si.back(32n, 4n, x, {==}))
    case None{}: {==}

def word.n4.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(4n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{4n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{4n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{4n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{4n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{4n, x}}}, Sd.Word.resize(4n, 32n, x), Lf.Bits(1033), {==}, {==}, {==}, {==}, word.n4.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n4(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{4n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{4n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{4n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n5.same(+bn: B.Names, +kids: B.Vals(), +x: Word(5n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(5n, 32n, x)}, 1289}, g) == S.Item.push(B.Item.val{Fl.Val.word{5n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(5n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{5n, j}}, st}, rest}}, Sd.Word.resize(32n, 5n, Sd.Word.resize(5n, 32n, x)), x, Si.back(32n, 5n, x, {==}))
    case None{}: {==}

def word.n5.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(5n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{5n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{5n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{5n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{5n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{5n, x}}}, Sd.Word.resize(5n, 32n, x), Lf.Bits(1289), {==}, {==}, {==}, {==}, word.n5.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n5(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{5n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{5n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{5n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n6.same(+bn: B.Names, +kids: B.Vals(), +x: Word(6n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(6n, 32n, x)}, 1545}, g) == S.Item.push(B.Item.val{Fl.Val.word{6n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(6n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{6n, j}}, st}, rest}}, Sd.Word.resize(32n, 6n, Sd.Word.resize(6n, 32n, x)), x, Si.back(32n, 6n, x, {==}))
    case None{}: {==}

def word.n6.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(6n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{6n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{6n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{6n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{6n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{6n, x}}}, Sd.Word.resize(6n, 32n, x), Lf.Bits(1545), {==}, {==}, {==}, {==}, word.n6.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n6(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{6n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{6n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{6n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n7.same(+bn: B.Names, +kids: B.Vals(), +x: Word(7n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(7n, 32n, x)}, 1801}, g) == S.Item.push(B.Item.val{Fl.Val.word{7n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(7n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{7n, j}}, st}, rest}}, Sd.Word.resize(32n, 7n, Sd.Word.resize(7n, 32n, x)), x, Si.back(32n, 7n, x, {==}))
    case None{}: {==}

def word.n7.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(7n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{7n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{7n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{7n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{7n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{7n, x}}}, Sd.Word.resize(7n, 32n, x), Lf.Bits(1801), {==}, {==}, {==}, {==}, word.n7.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n7(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{7n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{7n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{7n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n8.same(+bn: B.Names, +kids: B.Vals(), +x: Word(8n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(8n, 32n, x)}, 2057}, g) == S.Item.push(B.Item.val{Fl.Val.word{8n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(8n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{8n, j}}, st}, rest}}, Sd.Word.resize(32n, 8n, Sd.Word.resize(8n, 32n, x)), x, Si.back(32n, 8n, x, {==}))
    case None{}: {==}

def word.n8.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(8n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{8n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{8n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{8n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{8n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{8n, x}}}, Sd.Word.resize(8n, 32n, x), Lf.Bits(2057), {==}, {==}, {==}, {==}, word.n8.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n8(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{8n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{8n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{8n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n9.same(+bn: B.Names, +kids: B.Vals(), +x: Word(9n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(9n, 32n, x)}, 2313}, g) == S.Item.push(B.Item.val{Fl.Val.word{9n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(9n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{9n, j}}, st}, rest}}, Sd.Word.resize(32n, 9n, Sd.Word.resize(9n, 32n, x)), x, Si.back(32n, 9n, x, {==}))
    case None{}: {==}

def word.n9.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(9n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{9n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{9n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{9n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{9n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{9n, x}}}, Sd.Word.resize(9n, 32n, x), Lf.Bits(2313), {==}, {==}, {==}, {==}, word.n9.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n9(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{9n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{9n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{9n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n10.same(+bn: B.Names, +kids: B.Vals(), +x: Word(10n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(10n, 32n, x)}, 2569}, g) == S.Item.push(B.Item.val{Fl.Val.word{10n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(10n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{10n, j}}, st}, rest}}, Sd.Word.resize(32n, 10n, Sd.Word.resize(10n, 32n, x)), x, Si.back(32n, 10n, x, {==}))
    case None{}: {==}

def word.n10.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(10n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{10n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{10n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{10n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{10n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{10n, x}}}, Sd.Word.resize(10n, 32n, x), Lf.Bits(2569), {==}, {==}, {==}, {==}, word.n10.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n10(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{10n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{10n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{10n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n11.same(+bn: B.Names, +kids: B.Vals(), +x: Word(11n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(11n, 32n, x)}, 2825}, g) == S.Item.push(B.Item.val{Fl.Val.word{11n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(11n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{11n, j}}, st}, rest}}, Sd.Word.resize(32n, 11n, Sd.Word.resize(11n, 32n, x)), x, Si.back(32n, 11n, x, {==}))
    case None{}: {==}

def word.n11.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(11n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{11n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{11n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{11n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{11n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{11n, x}}}, Sd.Word.resize(11n, 32n, x), Lf.Bits(2825), {==}, {==}, {==}, {==}, word.n11.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n11(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{11n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{11n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{11n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n12.same(+bn: B.Names, +kids: B.Vals(), +x: Word(12n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(12n, 32n, x)}, 3081}, g) == S.Item.push(B.Item.val{Fl.Val.word{12n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(12n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{12n, j}}, st}, rest}}, Sd.Word.resize(32n, 12n, Sd.Word.resize(12n, 32n, x)), x, Si.back(32n, 12n, x, {==}))
    case None{}: {==}

def word.n12.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(12n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{12n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{12n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{12n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{12n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{12n, x}}}, Sd.Word.resize(12n, 32n, x), Lf.Bits(3081), {==}, {==}, {==}, {==}, word.n12.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n12(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{12n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{12n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{12n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n13.same(+bn: B.Names, +kids: B.Vals(), +x: Word(13n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(13n, 32n, x)}, 3337}, g) == S.Item.push(B.Item.val{Fl.Val.word{13n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(13n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{13n, j}}, st}, rest}}, Sd.Word.resize(32n, 13n, Sd.Word.resize(13n, 32n, x)), x, Si.back(32n, 13n, x, {==}))
    case None{}: {==}

def word.n13.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(13n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{13n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{13n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{13n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{13n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{13n, x}}}, Sd.Word.resize(13n, 32n, x), Lf.Bits(3337), {==}, {==}, {==}, {==}, word.n13.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n13(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{13n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{13n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{13n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n14.same(+bn: B.Names, +kids: B.Vals(), +x: Word(14n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(14n, 32n, x)}, 3593}, g) == S.Item.push(B.Item.val{Fl.Val.word{14n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(14n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{14n, j}}, st}, rest}}, Sd.Word.resize(32n, 14n, Sd.Word.resize(14n, 32n, x)), x, Si.back(32n, 14n, x, {==}))
    case None{}: {==}

def word.n14.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(14n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{14n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{14n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{14n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{14n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{14n, x}}}, Sd.Word.resize(14n, 32n, x), Lf.Bits(3593), {==}, {==}, {==}, {==}, word.n14.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n14(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{14n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{14n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{14n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n15.same(+bn: B.Names, +kids: B.Vals(), +x: Word(15n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(15n, 32n, x)}, 3849}, g) == S.Item.push(B.Item.val{Fl.Val.word{15n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(15n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{15n, j}}, st}, rest}}, Sd.Word.resize(32n, 15n, Sd.Word.resize(15n, 32n, x)), x, Si.back(32n, 15n, x, {==}))
    case None{}: {==}

def word.n15.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(15n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{15n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{15n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{15n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{15n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{15n, x}}}, Sd.Word.resize(15n, 32n, x), Lf.Bits(3849), {==}, {==}, {==}, {==}, word.n15.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n15(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{15n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{15n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{15n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n16.same(+bn: B.Names, +kids: B.Vals(), +x: Word(16n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(16n, 32n, x)}, 4105}, g) == S.Item.push(B.Item.val{Fl.Val.word{16n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(16n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{16n, j}}, st}, rest}}, Sd.Word.resize(32n, 16n, Sd.Word.resize(16n, 32n, x)), x, Si.back(32n, 16n, x, {==}))
    case None{}: {==}

def word.n16.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(16n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{16n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{16n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{16n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{16n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{16n, x}}}, Sd.Word.resize(16n, 32n, x), Lf.Bits(4105), {==}, {==}, {==}, {==}, word.n16.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n16(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{16n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{16n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{16n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n17.same(+bn: B.Names, +kids: B.Vals(), +x: Word(17n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(17n, 32n, x)}, 4361}, g) == S.Item.push(B.Item.val{Fl.Val.word{17n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(17n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{17n, j}}, st}, rest}}, Sd.Word.resize(32n, 17n, Sd.Word.resize(17n, 32n, x)), x, Si.back(32n, 17n, x, {==}))
    case None{}: {==}

def word.n17.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(17n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{17n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{17n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{17n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{17n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{17n, x}}}, Sd.Word.resize(17n, 32n, x), Lf.Bits(4361), {==}, {==}, {==}, {==}, word.n17.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n17(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{17n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{17n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{17n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n18.same(+bn: B.Names, +kids: B.Vals(), +x: Word(18n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(18n, 32n, x)}, 4617}, g) == S.Item.push(B.Item.val{Fl.Val.word{18n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(18n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{18n, j}}, st}, rest}}, Sd.Word.resize(32n, 18n, Sd.Word.resize(18n, 32n, x)), x, Si.back(32n, 18n, x, {==}))
    case None{}: {==}

def word.n18.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(18n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{18n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{18n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{18n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{18n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{18n, x}}}, Sd.Word.resize(18n, 32n, x), Lf.Bits(4617), {==}, {==}, {==}, {==}, word.n18.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n18(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{18n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{18n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{18n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n19.same(+bn: B.Names, +kids: B.Vals(), +x: Word(19n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(19n, 32n, x)}, 4873}, g) == S.Item.push(B.Item.val{Fl.Val.word{19n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(19n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{19n, j}}, st}, rest}}, Sd.Word.resize(32n, 19n, Sd.Word.resize(19n, 32n, x)), x, Si.back(32n, 19n, x, {==}))
    case None{}: {==}

def word.n19.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(19n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{19n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{19n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{19n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{19n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{19n, x}}}, Sd.Word.resize(19n, 32n, x), Lf.Bits(4873), {==}, {==}, {==}, {==}, word.n19.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n19(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{19n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{19n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{19n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n20.same(+bn: B.Names, +kids: B.Vals(), +x: Word(20n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(20n, 32n, x)}, 5129}, g) == S.Item.push(B.Item.val{Fl.Val.word{20n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(20n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{20n, j}}, st}, rest}}, Sd.Word.resize(32n, 20n, Sd.Word.resize(20n, 32n, x)), x, Si.back(32n, 20n, x, {==}))
    case None{}: {==}

def word.n20.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(20n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{20n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{20n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{20n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{20n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{20n, x}}}, Sd.Word.resize(20n, 32n, x), Lf.Bits(5129), {==}, {==}, {==}, {==}, word.n20.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n20(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{20n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{20n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{20n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n21.same(+bn: B.Names, +kids: B.Vals(), +x: Word(21n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(21n, 32n, x)}, 5385}, g) == S.Item.push(B.Item.val{Fl.Val.word{21n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(21n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{21n, j}}, st}, rest}}, Sd.Word.resize(32n, 21n, Sd.Word.resize(21n, 32n, x)), x, Si.back(32n, 21n, x, {==}))
    case None{}: {==}

def word.n21.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(21n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{21n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{21n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{21n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{21n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{21n, x}}}, Sd.Word.resize(21n, 32n, x), Lf.Bits(5385), {==}, {==}, {==}, {==}, word.n21.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n21(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{21n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{21n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{21n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n22.same(+bn: B.Names, +kids: B.Vals(), +x: Word(22n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(22n, 32n, x)}, 5641}, g) == S.Item.push(B.Item.val{Fl.Val.word{22n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(22n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{22n, j}}, st}, rest}}, Sd.Word.resize(32n, 22n, Sd.Word.resize(22n, 32n, x)), x, Si.back(32n, 22n, x, {==}))
    case None{}: {==}

def word.n22.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(22n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{22n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{22n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{22n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{22n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{22n, x}}}, Sd.Word.resize(22n, 32n, x), Lf.Bits(5641), {==}, {==}, {==}, {==}, word.n22.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n22(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{22n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{22n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{22n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n23.same(+bn: B.Names, +kids: B.Vals(), +x: Word(23n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(23n, 32n, x)}, 5897}, g) == S.Item.push(B.Item.val{Fl.Val.word{23n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(23n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{23n, j}}, st}, rest}}, Sd.Word.resize(32n, 23n, Sd.Word.resize(23n, 32n, x)), x, Si.back(32n, 23n, x, {==}))
    case None{}: {==}

def word.n23.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(23n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{23n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{23n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{23n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{23n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{23n, x}}}, Sd.Word.resize(23n, 32n, x), Lf.Bits(5897), {==}, {==}, {==}, {==}, word.n23.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n23(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{23n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{23n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{23n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n24.same(+bn: B.Names, +kids: B.Vals(), +x: Word(24n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(24n, 32n, x)}, 6153}, g) == S.Item.push(B.Item.val{Fl.Val.word{24n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(24n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{24n, j}}, st}, rest}}, Sd.Word.resize(32n, 24n, Sd.Word.resize(24n, 32n, x)), x, Si.back(32n, 24n, x, {==}))
    case None{}: {==}

def word.n24.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(24n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{24n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{24n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{24n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{24n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{24n, x}}}, Sd.Word.resize(24n, 32n, x), Lf.Bits(6153), {==}, {==}, {==}, {==}, word.n24.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n24(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{24n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{24n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{24n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n25.same(+bn: B.Names, +kids: B.Vals(), +x: Word(25n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(25n, 32n, x)}, 6409}, g) == S.Item.push(B.Item.val{Fl.Val.word{25n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(25n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{25n, j}}, st}, rest}}, Sd.Word.resize(32n, 25n, Sd.Word.resize(25n, 32n, x)), x, Si.back(32n, 25n, x, {==}))
    case None{}: {==}

def word.n25.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(25n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{25n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{25n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{25n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{25n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{25n, x}}}, Sd.Word.resize(25n, 32n, x), Lf.Bits(6409), {==}, {==}, {==}, {==}, word.n25.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n25(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{25n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{25n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{25n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n26.same(+bn: B.Names, +kids: B.Vals(), +x: Word(26n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(26n, 32n, x)}, 6665}, g) == S.Item.push(B.Item.val{Fl.Val.word{26n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(26n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{26n, j}}, st}, rest}}, Sd.Word.resize(32n, 26n, Sd.Word.resize(26n, 32n, x)), x, Si.back(32n, 26n, x, {==}))
    case None{}: {==}

def word.n26.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(26n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{26n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{26n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{26n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{26n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{26n, x}}}, Sd.Word.resize(26n, 32n, x), Lf.Bits(6665), {==}, {==}, {==}, {==}, word.n26.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n26(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{26n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{26n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{26n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n27.same(+bn: B.Names, +kids: B.Vals(), +x: Word(27n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(27n, 32n, x)}, 6921}, g) == S.Item.push(B.Item.val{Fl.Val.word{27n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(27n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{27n, j}}, st}, rest}}, Sd.Word.resize(32n, 27n, Sd.Word.resize(27n, 32n, x)), x, Si.back(32n, 27n, x, {==}))
    case None{}: {==}

def word.n27.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(27n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{27n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{27n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{27n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{27n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{27n, x}}}, Sd.Word.resize(27n, 32n, x), Lf.Bits(6921), {==}, {==}, {==}, {==}, word.n27.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n27(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{27n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{27n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{27n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n28.same(+bn: B.Names, +kids: B.Vals(), +x: Word(28n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(28n, 32n, x)}, 7177}, g) == S.Item.push(B.Item.val{Fl.Val.word{28n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(28n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{28n, j}}, st}, rest}}, Sd.Word.resize(32n, 28n, Sd.Word.resize(28n, 32n, x)), x, Si.back(32n, 28n, x, {==}))
    case None{}: {==}

def word.n28.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(28n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{28n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{28n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{28n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{28n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{28n, x}}}, Sd.Word.resize(28n, 32n, x), Lf.Bits(7177), {==}, {==}, {==}, {==}, word.n28.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n28(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{28n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{28n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{28n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n29.same(+bn: B.Names, +kids: B.Vals(), +x: Word(29n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(29n, 32n, x)}, 7433}, g) == S.Item.push(B.Item.val{Fl.Val.word{29n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(29n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{29n, j}}, st}, rest}}, Sd.Word.resize(32n, 29n, Sd.Word.resize(29n, 32n, x)), x, Si.back(32n, 29n, x, {==}))
    case None{}: {==}

def word.n29.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(29n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{29n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{29n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{29n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{29n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{29n, x}}}, Sd.Word.resize(29n, 32n, x), Lf.Bits(7433), {==}, {==}, {==}, {==}, word.n29.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n29(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{29n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{29n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{29n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n30.same(+bn: B.Names, +kids: B.Vals(), +x: Word(30n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(30n, 32n, x)}, 7689}, g) == S.Item.push(B.Item.val{Fl.Val.word{30n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(30n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{30n, j}}, st}, rest}}, Sd.Word.resize(32n, 30n, Sd.Word.resize(30n, 32n, x)), x, Si.back(32n, 30n, x, {==}))
    case None{}: {==}

def word.n30.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(30n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{30n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{30n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{30n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{30n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{30n, x}}}, Sd.Word.resize(30n, 32n, x), Lf.Bits(7689), {==}, {==}, {==}, {==}, word.n30.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n30(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{30n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{30n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{30n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n31.same(+bn: B.Names, +kids: B.Vals(), +x: Word(31n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(31n, 32n, x)}, 7945}, g) == S.Item.push(B.Item.val{Fl.Val.word{31n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(31n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{31n, j}}, st}, rest}}, Sd.Word.resize(32n, 31n, Sd.Word.resize(31n, 32n, x)), x, Si.back(32n, 31n, x, {==}))
    case None{}: {==}

def word.n31.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(31n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{31n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{31n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{31n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{31n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{31n, x}}}, Sd.Word.resize(31n, 32n, x), Lf.Bits(7945), {==}, {==}, {==}, {==}, word.n31.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n31(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{31n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{31n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{31n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.n32.same(+bn: B.Names, +kids: B.Vals(), +x: Word(32n), g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{Sd.Word.resize(32n, 32n, x)}, 8201}, g) == S.Item.push(B.Item.val{Fl.Val.word{32n, x}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Word(32n), Me.Got(), j => Some{B.Got{Con{B.Item.val{Fl.Val.word{32n, j}}, st}, rest}}, Sd.Word.resize(32n, 32n, Sd.Word.resize(32n, 32n, x)), x, Si.back(32n, 32n, x, {==}))
    case None{}: {==}

def word.n32.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +x: Word(32n), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{32n, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{32n, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{32n, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{32n, x}}}, js}, R.len(cs), m, n)):
  ((+good, +holds), +f) = h
  one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.word{32n, x}}}, Sd.Word.resize(32n, 32n, x), Lf.Bits(8201), {==}, {==}, {==}, {==}, word.n32.same(T.C.bn(c), T.C.kids(c), x, T.Row(c, cs)), ok, next,
    Kn.word.n32(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{32n, x}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.word{32n, x}}}, js, cs, m, n, ok), x, leaf.is(Nt.Wd.word{32n, x}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f))

def word.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, k: Nat, +x: Word(k), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{k, x}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.word{k, x}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.word{k, x}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{k, x}}}, js}, R.len(cs), m, n)):
  match k x ok next h:
    case 0n +x +ok next h: word.n0.at(c, p, js, cs, m, n, x, ok, next, h)
    case 1n +x +ok next h: word.n1.at(c, p, js, cs, m, n, x, ok, next, h)
    case 2n +x +ok next h: word.n2.at(c, p, js, cs, m, n, x, ok, next, h)
    case 3n +x +ok next h: word.n3.at(c, p, js, cs, m, n, x, ok, next, h)
    case 4n +x +ok next h: word.n4.at(c, p, js, cs, m, n, x, ok, next, h)
    case 5n +x +ok next h: word.n5.at(c, p, js, cs, m, n, x, ok, next, h)
    case 6n +x +ok next h: word.n6.at(c, p, js, cs, m, n, x, ok, next, h)
    case 7n +x +ok next h: word.n7.at(c, p, js, cs, m, n, x, ok, next, h)
    case 8n +x +ok next h: word.n8.at(c, p, js, cs, m, n, x, ok, next, h)
    case 9n +x +ok next h: word.n9.at(c, p, js, cs, m, n, x, ok, next, h)
    case 10n +x +ok next h: word.n10.at(c, p, js, cs, m, n, x, ok, next, h)
    case 11n +x +ok next h: word.n11.at(c, p, js, cs, m, n, x, ok, next, h)
    case 12n +x +ok next h: word.n12.at(c, p, js, cs, m, n, x, ok, next, h)
    case 13n +x +ok next h: word.n13.at(c, p, js, cs, m, n, x, ok, next, h)
    case 14n +x +ok next h: word.n14.at(c, p, js, cs, m, n, x, ok, next, h)
    case 15n +x +ok next h: word.n15.at(c, p, js, cs, m, n, x, ok, next, h)
    case 16n +x +ok next h: word.n16.at(c, p, js, cs, m, n, x, ok, next, h)
    case 17n +x +ok next h: word.n17.at(c, p, js, cs, m, n, x, ok, next, h)
    case 18n +x +ok next h: word.n18.at(c, p, js, cs, m, n, x, ok, next, h)
    case 19n +x +ok next h: word.n19.at(c, p, js, cs, m, n, x, ok, next, h)
    case 20n +x +ok next h: word.n20.at(c, p, js, cs, m, n, x, ok, next, h)
    case 21n +x +ok next h: word.n21.at(c, p, js, cs, m, n, x, ok, next, h)
    case 22n +x +ok next h: word.n22.at(c, p, js, cs, m, n, x, ok, next, h)
    case 23n +x +ok next h: word.n23.at(c, p, js, cs, m, n, x, ok, next, h)
    case 24n +x +ok next h: word.n24.at(c, p, js, cs, m, n, x, ok, next, h)
    case 25n +x +ok next h: word.n25.at(c, p, js, cs, m, n, x, ok, next, h)
    case 26n +x +ok next h: word.n26.at(c, p, js, cs, m, n, x, ok, next, h)
    case 27n +x +ok next h: word.n27.at(c, p, js, cs, m, n, x, ok, next, h)
    case 28n +x +ok next h: word.n28.at(c, p, js, cs, m, n, x, ok, next, h)
    case 29n +x +ok next h: word.n29.at(c, p, js, cs, m, n, x, ok, next, h)
    case 30n +x +ok next h: word.n30.at(c, p, js, cs, m, n, x, ok, next, h)
    case 31n +x +ok next h: word.n31.at(c, p, js, cs, m, n, x, ok, next, h)
    case 32n +x +ok next h: word.n32.at(c, p, js, cs, m, n, x, ok, next, h)
    case 33n+(+i) +x +ok next Tuple{Tuple{no, _}, _}: K.ff(T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.word{33n+i, x}}}, js}, R.len(cs), m, n)), no)

def lab.same(+bn: B.Names, +kids: B.Vals(), +k: Nm.Name(), +v: Word(32n), +e: {B.Names.label(bn, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}, g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{v}, 0}, g) == S.Item.push(B.Item.val{Fl.Val.lab{k}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Maybe<&2, Nm.Name()>, Me.Got(), j => B.Got.val(st, rest, Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, i => Fl.Val.lab{i}, j)), B.Names.label(bn, U32{v}), Some{k}, e)
    case None{}: {==}

def lab.un(+ks: Ks(), +k: Nm.Name(), -d: Data, +no: Has(ks, k, False{}), h: Gc.And({S.Val.goes(Fl.Val.lab{k}, ks) == True{} : Bool}, d)) -> Empty:
  (e1, _) = h
  K.ff(Empty, Equal.trans(Bool, False{}, S.Names.has(ks, k), True{}, Equal.sym(Bool, S.Names.has(ks, k), False{}, no), e1))

def lab.if(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js}, cs, m, n), next: T.Next(c, p), +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.lab{k} : Nt.Wd}, +f: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, h: Found(c, p, k, m)) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js}, R.len(cs), m, n)):
  match h:
    case Tuple{+w, Tuple{+run, Inl{Tuple{+e, +no}}}}:
      stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, ok, Lf.lab.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, ok), k, (%e : Finds(p, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), ew, f),
        cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.lab{k}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => lab.un(T.C.ks(c), k, Gc.Holds(Re.Tree.of(Fl.Val.lab{k}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), no, y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, ok)))
    case Tuple{+w, Tuple{+run, Inr{Tuple{+v, Tuple{+e, +same}}}}}:
      one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, v, Lf.Bits(0), {==}, {==}, {==}, {==}, lab.same(T.C.bn(c), T.C.kids(c), k, v, same, T.Row(c, cs)), ok, next,
        Lf.lab(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, ok), k, v, (%e : Finds(p, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), ew, f))

def lab.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.lab{k}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.lab{k}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  lab.if(c, p, js, cs, m, n, k, ok, next, leaf.is(Nt.Wd.lab{k}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f, found(c, p, k, m, steps(c, p, I.It.new{S.Entry.val{Fl.Val.lab{k}}}, js, cs, m, n, {==}, ok)))

def ctor.same(+bn: B.Names, +kids: B.Vals(), +k: Nm.Name(), +v: Word(32n), +e: {B.Names.label(bn, U32{v}) == Some{k} : Maybe<&2, Nm.Name()>}, g: Me.Got()) -> {Me.Push(bn, kids, B.Cell{U32{v}, 6}, g) == S.Item.push(B.Item.val{Fl.Val.ctor{k, Fl.Val.nil{}}}, g) : Me.Got()}:
  match g:
    case Some{B.Got{+st, +rest}}: Equal.cong(Maybe<&2, Nm.Name()>, Me.Got(), j => B.Got.val(st, rest, Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, i => Fl.Val.ctor{i, Fl.Val.nil{}}, j)), B.Names.label(bn, U32{v}), Some{k}, e)
    case None{}: {==}

def ctor.un(+ks: Ks(), +k: Nm.Name(), -d: Data, +no: Has(ks, k, False{}), h: Gc.And({S.Val.goes(Fl.Val.ctor{k, Fl.Val.nil{}}, ks) == True{} : Bool}, d)) -> Empty:
  (e1, _) = h
  K.ff(Empty, Equal.trans(Bool, False{}, S.Names.has(ks, k), True{}, Equal.sym(Bool, S.Names.has(ks, k), False{}, no), K.and.l(S.Names.has(ks, k), True{}, e1)))

def ctor.if(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js}, cs, m, n), next: T.Next(c, p), +ew: {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ctor{k} : Nt.Wd}, +f: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, h: Found(c, p, k, m)) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js}, R.len(cs), m, n)):
  match h:
    case Tuple{+w, Tuple{+run, Inl{Tuple{+e, +no}}}}:
      stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, ok, Lf.ctor.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, ok), k, (%e : Finds(p, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), ew, f),
        cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => ctor.un(T.C.ks(c), k, Gc.Holds(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), no, y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, ok)))
    case Tuple{+w, Tuple{+run, Inr{Tuple{+v, Tuple{+e, +same}}}}}:
      one(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, v, Lf.Bits(6), {==}, {==}, {==}, {==}, ctor.same(T.C.bn(c), T.C.kids(c), k, v, same, T.Row(c, cs)), ok, next,
        Lf.ctor(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, ok), k, v, (%e : Finds(p, Bl.Code.label(T.C.b(c)), T.C.fs(c), _, k, Hp.State.of(m, T.C.r(c), T.C.g(c))); run), ew, f))

def ctor.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js}, cs, m, n), next: T.Next(c, p), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.ctor{k, Fl.Val.nil{}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.ctor{k, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  ctor.if(c, p, js, cs, m, n, k, ok, next, leaf.is(Nt.Wd.ctor{k}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f, found(c, p, k, m, steps(c, p, I.It.new{S.Entry.val{Fl.Val.ctor{k, Fl.Val.nil{}}}}, js, cs, m, n, {==}, ok)))

def odd.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +k: Nm.Name(), +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.odd{k}}}, js}, cs, m, n), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.odd{k}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.odd{k}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.odd{k}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.odd{k}}}, ok, Lf.odd.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.odd{k}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.odd{k}}}, js, cs, m, n, ok), k, leaf.is(Nt.Wd.odd{k}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f),
    cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.odd{k}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => goes.no(Gc.Holds(Re.Tree.of(Fl.Val.odd{k}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.odd{k}}}, js, cs, m, n, ok)))

def fun.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, js}, cs, m, n), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.fun{e, Fl.Val.nil{}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.fun{e, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, ok, Lf.fun.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, js, cs, m, n, ok), e, leaf.is(Nt.Wd.fun{e}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f),
    cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => goes.no(Gc.Holds(Re.Tree.of(Fl.Val.fun{e, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.nil{}}}}, js, cs, m, n, ok)))

def fun.cell.if(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js}, cs, m, n), +f: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, u} : Nt.Wd}))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js}, R.len(cs), m, n)):
  (+a, (+u, +ew)) = h
  stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, ok, Lf.fun.cell.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok), False{}, a, u, ew, f),
    cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => goes.no(Gc.Holds(Re.Tree.of(Fl.Val.fun{e, Fl.Val.con{v, vs}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok)))

def fun.cell.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js}, cs, m, n), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.fun{e, Fl.Val.con{v, vs}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.fun{e, Fl.Val.con{v, vs}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.fun{e, Fl.Val.con{v, vs}}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  fun.cell.if(c, p, js, cs, m, n, e, v, vs, ok, f, Ah.pointer(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), e}}, Re.Val.tree(Fl.Val.con{v, vs}, True{})}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Ah.solid(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), e}}, Re.Val.tree(Fl.Val.con{v, vs}, True{})}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), {==}, holds)))

def exp.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, js}, cs, m, n), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.exp{e, Fl.Val.nil{}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.exp{e, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, ok, Lf.exp.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, js, cs, m, n, ok), e, leaf.is(Nt.Wd.exp{e}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), holds), f),
    cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => goes.no(Gc.Holds(Re.Tree.of(Fl.Val.exp{e, Fl.Val.nil{}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.nil{}}}}, js, cs, m, n, ok)))

def exp.cell.if(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js}, cs, m, n), +f: {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd}, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {Nt.Mem.get(m, I.Top(js, T.C.z(c))) == Nt.Wd.ptr{Nt.Cell.exp{}, False{}, a, u} : Nt.Wd}))) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js}, R.len(cs), m, n)):
  (+a, (+u, +ew)) = h
  stop(c, p, js, cs, m, n, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, ok, Lf.exp.cell.no(T.C.fs(c), T.C.b(c), T.here(c), T.C.r(c), T.C.g(c), T.C.end(c), T.pages.is(c), T.cap.is(c), T.C.a(c), T.C.z(c), T.two(c), p, R.len(cs), I.Top(js, T.C.z(c)), n, m, lt(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok), zt(c, js), te(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok), False{}, a, u, ew, f),
    cond.map(T.C.u(c), I.It.go(I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, T.C.ks(c), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), Empty, y => goes.no(Gc.Holds(Re.Tree.of(Fl.Val.exp{e, Fl.Val.con{v, vs}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c)))), y), goes(c, 1n+p, I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js, cs, m, n, ok)))

def exp.cell.at(+c: T.Ctx, +p: Nat, +js: I.Its(), +cs: B.Cells(), +m: I.Mem(), +n: Nat, +e: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +ok: T.Ok(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js}, cs, m, n), h: Gc.And(Gc.And({Re.Val.is_good(Fl.Val.exp{e, Fl.Val.con{v, vs}}, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(Fl.Val.exp{e, Fl.Val.con{v, vs}}), m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))))), {Nt.Mem.get(m, 1n+I.Top(js, T.C.z(c))) == Nt.Wd.num{0n} : Nt.Wd})) -> T.Res(c, T.Run(c, 1n+p, Con{I.It.new{S.Entry.val{Fl.Val.exp{e, Fl.Val.con{v, vs}}}}, js}, R.len(cs), m, n)):
  ((_, holds), f) = h
  exp.cell.if(c, p, js, cs, m, n, e, v, vs, ok, f, Ah.pointer(Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), e}}, Re.Val.tree(Fl.Val.con{v, vs}, True{})}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), Ah.solid(Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), e}}, Re.Val.tree(Fl.Val.con{v, vs}, True{})}, m, T.C.new(c), T.C.old(c), Nt.Mem.get(m, I.Top(js, T.C.z(c))), {==}, holds)))
