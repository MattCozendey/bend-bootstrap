# Link: the object of some functions has the labels of their codes
# ================================================================
#
# While Object lowers a code to x86-64, it puts each label that the code names into the
# label table of the object (code.ls), and it never takes one away. So the table of the
# whole object has the labels of each of its functions (Codes).

import Base
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Emit/impl.bend as Em
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ./table.bend as Tb
import ./out.bend as Ot
import ./object.bend as Oj
import ./bodies.bend as Bo
import ./x86_emit.bend as Xe

# Label table membership & monotonicity
# -------------------------------------

# the table t has the name k
def In(-t: Tb.Tab(), +k: Tb.Key()) -> Data:
  {Maybe.is_some(&2, Ob.Place, Nm.Trie.get(Ob.Place, k, t)) == True{} : Bool}

def Added.t(a: Ob.Added) -> Tb.Tab():
  match a:
    case Ob.Added{t, _}:
      t

def is.some(m: Maybe<&2, Ob.Place>, +j: Tb.Key(), +t: Tb.Tab(), e: {Nm.Trie.get(Ob.Place, j, t) == m : Maybe<&2, Ob.Place>}) -> In(Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t)), j):
  match m:
    case Some{+p}:
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, t), Some{p}, e) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      {==}
    case None{}:
      +q = Ob.Table.free(t, Nm.Name.hash(j))
      %Equal.sym(Maybe<&2, Ob.Place>, Nm.Trie.get(Ob.Place, j, Nm.Trie.set(Ob.Place, j, Some{q}, t)), Some{q}, Np.get.same(Ob.Place, j, Some{q}, t)) : {Maybe.is_some(&2, Ob.Place, _) == True{} : Bool}
      {==}

def add.it(+j: Tb.Key(), +t: Tb.Tab()) -> In(Added.t(Ob.Table.add(j, t)), j):
  is.some(Nm.Trie.get(Ob.Place, j, t), j, t, {==})

def Keeps.val(v1: Maybe<&2, Ob.Place>, v2: Maybe<&2, Ob.Place>) -> Bool:
  match v1:
    case None{}:
      True{}
    case Some{_}:
      Maybe.is_some(&2, Ob.Place, v2)

def kv.refl(v: Maybe<&2, Ob.Place>) -> {Keeps.val(v, v) == True{} : Bool}:
  match v:
    case None{}:
      {==}
    case Some{_}:
      {==}

def kv.trans(v1: Maybe<&2, Ob.Place>, v2: Maybe<&2, Ob.Place>, -v3: Maybe<&2, Ob.Place>,
  a: {Keeps.val(v1, v2) == True{} : Bool}, b: {Keeps.val(v2, v3) == True{} : Bool}) -> {Keeps.val(v1, v3) == True{} : Bool}:
  match v1 v2:
    case None{} _:
      {==}
    case Some{_} None{}:
      K.ff({Maybe.is_some(&2, Ob.Place, v3) == True{} : Bool}, a)
    case Some{_} Some{_}:
      b

def kv.some(v1: Maybe<&2, Ob.Place>, -q: Ob.Place) -> {Keeps.val(v1, Some{q}) == True{} : Bool}:
  match v1:
    case None{}:
      {==}
    case Some{_}:
      {==}

def kv.in(v1: Maybe<&2, Ob.Place>, -v2: Maybe<&2, Ob.Place>,
  hv: {Keeps.val(v1, v2) == True{} : Bool}, h: {Maybe.is_some(&2, Ob.Place, v1) == True{} : Bool}) -> {Maybe.is_some(&2, Ob.Place, v2) == True{} : Bool}:
  match v1:
    case None{}:
      K.ff({Maybe.is_some(&2, Ob.Place, v2) == True{} : Bool}, h)
    case Some{_}:
      hv

# Data-level monotonicity on label tries: every populated entry of t stays populated in u
def Keeps(t: Tb.Tab(), u: Tb.Tab()) -> Data:
  match t u:
    case Nm.Trie.empty{} _:
      Unit
    case Nm.Trie.node{h1, k1, v1, lo1, hi1} Nm.Trie.node{h2, k2, v2, lo2, hi2}:
      K.P2({h1 == h2 : U32}, K.P2({k1 == k2 : Tb.Key()}, K.P2({Keeps.val(v1, v2) == True{} : Bool}, K.P2(Keeps(lo1, lo2), Keeps(hi1, hi2)))))
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{}:
      Empty

def keeps.refl(t: Tb.Tab()) -> Keeps(t, t):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{_, _, v, lo, hi}:
      ({==}, ({==}, (kv.refl(v), (keeps.refl(lo), keeps.refl(hi)))))

def keeps.trans(t: Tb.Tab(), u: Tb.Tab(), v: Tb.Tab(), a: Keeps(t, u), b: Keeps(u, v)) -> Keeps(t, v):
  match t u v:
    case Nm.Trie.empty{} _ _:
      Unit{}
    case Nm.Trie.node{+h1, +k1, +v1, lo1, hi1} Nm.Trie.node{+h2, +k2, +v2, lo2, hi2} Nm.Trie.node{+h3, +k3, +v3, lo3, hi3}:
      (eh1, ar1) = a
      (ek1, ar2) = ar1
      (ev1, ar3) = ar2
      (alo, ahi) = ar3
      (eh2, br1) = b
      (ek2, br2) = br1
      (ev2, br3) = br2
      (blo, bhi) = br3
      (Equal.trans(U32, h1, h2, h3, eh1, eh2),
        (Equal.trans(Tb.Key(), k1, k2, k3, ek1, ek2),
          (kv.trans(v1, v2, v3, ev1, ev2),
            (keeps.trans(lo1, lo2, lo3, alo, blo), keeps.trans(hi1, hi2, hi3, ahi, bhi)))))
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{}:
      Empty.absurd(Empty, b)
    case Nm.Trie.node{+h1, +k1, +v1, +lo1, +hi1} Nm.Trie.empty{} +v0:
      Empty.absurd(Keeps(Nm.Trie.node{h1, k1, v1, lo1, hi1}, v0), a)

def keeps.eq(+u: Tb.Tab(), +v: Tb.Tab(), e: {u == v : Tb.Tab()}) -> Keeps(u, v):
  %e : Keeps(u, _)
  keeps.refl(u)

def keeps.put.if(has: Bool, zero: Bool, -i: U32, -j: Tb.Key(), +u: Maybe<&2, Ob.Place>, +q: Ob.Place, +lo: Tb.Tab(), +hi: Tb.Tab(), -lo2: Tb.Tab(), -hi2: Tb.Tab(), kl: Keeps(lo, lo2), kh: Keeps(hi, hi2)) ->
  Keeps(Nm.Trie.node{i, j, u, lo, hi}, Nm.Put.if(Ob.Place, has, zero, x => Nm.Trie.node{i, j, Some{q}, lo, hi}, x => Nm.Trie.node{i, j, u, lo2, hi}, x => Nm.Trie.node{i, j, u, lo, hi2})):
  match has zero:
    case True{} _:
      ({==}, ({==}, (kv.some(u, q), (keeps.refl(lo), keeps.refl(hi)))))
    case False{} True{}:
      ({==}, ({==}, (kv.refl(u), (kl, keeps.refl(hi)))))
    case False{} False{}:
      ({==}, ({==}, (kv.refl(u), (keeps.refl(lo), kh))))

def keeps.put(t: Tb.Tab(), +b: U32, +h: U32, +k: Tb.Key(), +q: Ob.Place) -> Keeps(t, Nm.Trie.put(Ob.Place, t, b, h, k, Some{q})):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      keeps.put.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, q, lo, hi,
        Nm.Trie.put(Ob.Place, lo, U32.shr(b), h, k, Some{q}),
        Nm.Trie.put(Ob.Place, hi, U32.shr(b), h, k, Some{q}),
        keeps.put(lo, U32.shr(b), h, k, q),
        keeps.put(hi, U32.shr(b), h, k, q))

def keeps.add.if(m: Maybe<&2, Ob.Place>, +j: Tb.Key(), +t: Tb.Tab()) -> Keeps(t, Added.t(Ob.Table.add.if(m, Nm.Name.hash(j), j, t))):
  match m:
    case Some{_}:
      keeps.refl(t)
    case None{}:
      keeps.put(t, Nm.Name.hash(j), Nm.Name.hash(j), j, Ob.Table.free(t, Nm.Name.hash(j)))

def keeps.add(+j: Tb.Key(), +t: Tb.Tab()) -> Keeps(t, Added.t(Ob.Table.add(j, t))):
  keeps.add.if(Nm.Trie.get(Ob.Place, j, t), j, t)

def keeps.find.if(has: Bool, zero: Bool, +v1: Maybe<&2, Ob.Place>, +v2: Maybe<&2, Ob.Place>,
  +lo1: Tb.Tab(), +lo2: Tb.Tab(), +hi1: Tb.Tab(), +hi2: Tb.Tab(), +b: U32, +h: U32, +k: Tb.Key(),
  hv: {Keeps.val(v1, v2) == True{} : Bool},
  hl: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, lo1, U32.shr(b), h, k)) == True{} : Bool} -> {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, lo2, U32.shr(b), h, k)) == True{} : Bool},
  hh: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, hi1, U32.shr(b), h, k)) == True{} : Bool} -> {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, hi2, U32.shr(b), h, k)) == True{} : Bool},
  hm: {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has, zero, v1, x => Nm.Trie.find(Ob.Place, lo1, U32.shr(b), h, k), x => Nm.Trie.find(Ob.Place, hi1, U32.shr(b), h, k))) == True{} : Bool}) ->
  {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, has, zero, v2, x => Nm.Trie.find(Ob.Place, lo2, U32.shr(b), h, k), x => Nm.Trie.find(Ob.Place, hi2, U32.shr(b), h, k))) == True{} : Bool}:
  match has zero:
    case True{} _:
      kv.in(v1, v2, hv, hm)
    case False{} True{}:
      hl(hm)
    case False{} False{}:
      hh(hm)

def keeps.find(t: Tb.Tab(), u: Tb.Tab(), +b: U32, +h: U32, +k: Tb.Key(), kp: Keeps(t, u),
  hm: {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)) == True{} : Bool}) ->
  {Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, u, b, h, k)) == True{} : Bool}:
  match t u:
    case Nm.Trie.empty{} +u0:
      K.ff({Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, u0, b, h, k)) == True{} : Bool}, hm)
    case Nm.Trie.node{+h1, +k1, +v1, +lo1, +hi1} Nm.Trie.node{+h2, +k2, +v2, +lo2, +hi2}:
      (eh, r1) = kp
      (ek, r2) = r1
      (hv, r3) = r2
      (klo, khi) = r3
      %eh : {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, Nm.Node.has(_, k2, h, k), Nm.Bit.is_zero(b), v2, x => Nm.Trie.find(Ob.Place, lo2, U32.shr(b), h, k), x => Nm.Trie.find(Ob.Place, hi2, U32.shr(b), h, k))) == True{} : Bool}
      %ek : {Maybe.is_some(&2, Ob.Place, Nm.Find.if(Ob.Place, Nm.Node.has(h1, _, h, k), Nm.Bit.is_zero(b), v2, x => Nm.Trie.find(Ob.Place, lo2, U32.shr(b), h, k), x => Nm.Trie.find(Ob.Place, hi2, U32.shr(b), h, k))) == True{} : Bool}
      keeps.find.if(Nm.Node.has(h1, k1, h, k), Nm.Bit.is_zero(b), v1, v2, lo1, lo2, hi1, hi2, b, h, k, hv,
        x => keeps.find(lo1, lo2, U32.shr(b), h, k, klo, x),
        x => keeps.find(hi1, hi2, U32.shr(b), h, k, khi, x), hm)
    case Nm.Trie.node{_, _, _, _, _} Nm.Trie.empty{}:
      Empty.absurd({False{} == True{} : Bool}, kp)

def keeps.in(+t: Tb.Tab(), +u: Tb.Tab(), +k: Tb.Key(), kp: Keeps(t, u), hm: In(t, k)) -> In(u, k):
  keeps.find(t, u, Nm.Name.hash(k), Nm.Name.hash(k), k, kp, hm)

def labs(t: Ob.Tables) -> Tb.Tab():
  match t:
    case Ob.Tables{ls, _, _, _}:
      ls

def Ls(o: Ob.Out) -> Tb.Tab():
  labs(Ot.tabs(o))

# Codes
# -----

# the table u has each label that the code xs names
def Names(xs: List<&2, Em.Instr>, +u: Tb.Tab()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      K.P2(In(u, k), Names(rest, u))
    case Con{Em.Instr.kind{+k}, rest}:
      K.P2(In(u, k), Names(rest, u))
    case Con{Em.Instr.lab{+k}, rest}:
      K.P2(In(u, k), Names(rest, u))
    case Con{Em.Instr.if{a, b}, rest}:
      K.P2(Names(a, u), K.P2(Names(b, u), Names(rest, u)))
    case Con{Em.Instr.when{a}, rest}:
      K.P2(Names(a, u), Names(rest, u))
    case Con{_, rest}:
      Names(rest, u)

def names.keep(xs: List<&2, Em.Instr>, +u: Tb.Tab(), +v: Tb.Tab(), +kp: Keeps(u, v), h: Names(xs, u)) -> Names(xs, v):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Em.Instr.ctor{+k, _, _}, rest}:
      (a, b) = h
      (keeps.in(u, v, k, kp, a), names.keep(rest, u, v, kp, b))
    case Con{Em.Instr.kind{+k}, rest}:
      (a, b) = h
      (keeps.in(u, v, k, kp, a), names.keep(rest, u, v, kp, b))
    case Con{Em.Instr.lab{+k}, rest}:
      (a, b) = h
      (keeps.in(u, v, k, kp, a), names.keep(rest, u, v, kp, b))
    case Con{Em.Instr.if{a, b}, rest}:
      (ha, r) = h
      (hb, hr) = r
      (names.keep(a, u, v, kp, ha), (names.keep(b, u, v, kp, hb), names.keep(rest, u, v, kp, hr)))
    case Con{Em.Instr.when{a}, rest}:
      (ha, hr) = h
      (names.keep(a, u, v, kp, ha), names.keep(rest, u, v, kp, hr))
    case Con{Em.Instr.op{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.i64{_, _}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.mask{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.ref{_, _, _, _}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.i32{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.get{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.set{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.tee{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.reg{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.reg_set{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.load{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.store{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.load8{}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.store8{}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.grow{}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.call{_, _}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.jump{_, _}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.goto{_}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.flat_grow{}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.flat_store{}, rest}:
      names.keep(rest, u, v, kp, h)
    case Con{Em.Instr.flat_load{}, rest}:
      names.keep(rest, u, v, kp, h)

# Single-step Out helpers
# -----------------------

def Step.ls(+o: Ob.Out, +o2: Ob.Out) -> Data:
  K.P2(Xe.Wait.ok(o2), {Ls(o2) == Ls(o) : Tb.Tab()})

def pure.ls.go(+o: Ob.Out, +o2: Ob.Out, +bs: List<&2, Word(8n)>, +s: Xe.Step(o, o2, bs)) -> Step.ls(o, o2):
  (Xe.step.wait_ok(o, o2, bs, s), Equal.cong(Ob.Tables, Tb.Tab(), t => labs(t), Ot.tabs(o2), Ot.tabs(o), Xe.step.tabs(o, o2, bs, s)))

def pure.ls(f: Ob.Out -> Ob.Out, pf: Xe.Pure(f), +o: Ob.Out, ok: Xe.Wait.ok(o)) -> Step.ls(o, f(o)):
  (+bs, hf) = pf
  pure.ls.go(o, f(o), bs, hf(o, ok))

def added.ls(a: Ob.Added, -cs: Tb.Tab(), -vs: Tb.Tab(), -ts: Tb.Tab(), -f: Ob.Place -> Ob.Part, -n: Nat, -w: U32, -ps: Ob.Seq, -z: Nat) ->
  K.P2(Xe.Wait.ok(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z)),
       {Ls(Ob.Out.part(Ob.Added.named(a, ls2 => Ob.Tables{ls2, cs, vs, ts}, f), n, w, ps, z)) == Added.t(a) : Tb.Tab()}):
  match a:
    case Ob.Added{_, _}:
      (Unit{}, {==})

def out.label.ls(+k: Tb.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out) ->
  K.P2(Xe.Wait.ok(Ob.Out.label(k, f, o)), {Ls(Ob.Out.label(k, f, o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  match o:
    case Ob.Out{n, w, ps, z, Ob.Tables{ls, cs, vs, ts}}:
      added.ls(Ob.Table.add(k, ls), cs, vs, ts, f, n, w, ps, z)

def added.def.ls(a: Ob.Added, -ls: Tb.Tab(), -mk: Tb.Tab() -> Ob.Tables, emk: @t: Tb.Tab() -> {labs(mk(t)) == ls : Tb.Tab()}, -f: Ob.Place -> Ob.Part, -n: Nat, -w: U32, -ps: Ob.Seq, -z: Nat) ->
  K.P2(Xe.Wait.ok(Ob.Out.part(Ob.Added.named(a, mk, f), n, w, ps, z)),
       {Ls(Ob.Out.part(Ob.Added.named(a, mk, f), n, w, ps, z)) == ls : Tb.Tab()}):
  match a:
    case Ob.Added{+t0, _}:
      (Unit{}, emk(t0))

def out.def.ls(s: Nt.Side, +k: Tb.Key(), -f: Ob.Place -> Ob.Part, o: Ob.Out) -> Step.ls(o, Ob.Out.def(s, k, f, o)):
  match s o:
    case Nt.Side.call{} Ob.Out{n, w, ps, z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.def.ls(Ob.Table.add(k, cs), ls, cs2 => Ob.Tables{ls, cs2, vs, ts}, t0 => {==}, f, n, w, ps, z)
    case Nt.Side.value{} Ob.Out{n, w, ps, z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.def.ls(Ob.Table.add(k, vs), ls, vs2 => Ob.Tables{ls, cs, vs2, ts}, t0 => {==}, f, n, w, ps, z)
    case Nt.Side.tree{} Ob.Out{n, w, ps, z, Ob.Tables{+ls, +cs, +vs, +ts}}:
      added.def.ls(Ob.Table.add(k, ts), ls, ts2 => Ob.Tables{ls, cs, vs, ts2}, t0 => {==}, f, n, w, ps, z)

def step.then(+o: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, a: Step.ls(o, o1), b: Step.ls(o1, o2)) -> Step.ls(o, o2):
  (_, e1) = a
  (ok2, e2) = b
  (ok2, Equal.trans(Tb.Tab(), Ls(o2), Ls(o1), Ls(o), e2, e1))

def step.label.then(+o: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, +k: Tb.Key(),
  a: K.P2(Xe.Wait.ok(o1), {Ls(o1) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}),
  b: Step.ls(o1, o2)) ->
  K.P2(Xe.Wait.ok(o2), {Ls(o2) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  (_, e1) = a
  (ok2, e2) = b
  (ok2, Equal.trans(Tb.Tab(), Ls(o2), Ls(o1), Added.t(Ob.Table.add(k, Ls(o))), e2, e1))

def step.pre.label(+o: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, +k: Tb.Key(),
  a: Step.ls(o, o1),
  b: K.P2(Xe.Wait.ok(o2), {Ls(o2) == Added.t(Ob.Table.add(k, Ls(o1))) : Tb.Tab()})) ->
  K.P2(Xe.Wait.ok(o2), {Ls(o2) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  (_, e1) = a
  (ok2, e2) = b
  (ok2, Equal.trans(Tb.Tab(), Ls(o2), Added.t(Ob.Table.add(k, Ls(o1))), Added.t(Ob.Table.add(k, Ls(o))), e2,
    Equal.cong(Tb.Tab(), Tb.Tab(), t => Added.t(Ob.Table.add(k, t)), Ls(o1), Ls(o), e1)))

def push.store.ls(+ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +o1: Ob.Out, s1: Step.ls(o, o1)) ->
  Step.ls(o, Ob.Store.slot(ctx, d, Ob.R.r11(), o1)):
  (+ok1, e1) = s1
  step.then(o, o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), (ok1, e1),
    pure.ls(u => Ob.Store.slot(ctx, d, Ob.R.r11(), u), Xe.pure.store_slot(ctx, d, Ob.R.r11()), o1, ok1))

def push.with.ls.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out,
  hf: @+r: U32 -> Step.ls(o, f(r, o))) -> Step.ls(o, Ob.Push.with.if(in_reg, ctx, d, f, o)):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      push.store.ls(ctx, d, o, f(Ob.R.r11(), o), hf(Ob.R.r11()))

def push.store.label(+ctx: Ob.Ctx, +d: U32, +k: Tb.Key(), +o: Ob.Out, +o1: Ob.Out,
  s1: K.P2(Xe.Wait.ok(o1), {Ls(o1) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()})) ->
  K.P2(Xe.Wait.ok(Ob.Store.slot(ctx, d, Ob.R.r11(), o1)), {Ls(Ob.Store.slot(ctx, d, Ob.R.r11(), o1)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  (+ok1, e1) = s1
  step.label.then(o, o1, Ob.Store.slot(ctx, d, Ob.R.r11(), o1), k, (ok1, e1),
    pure.ls(u => Ob.Store.slot(ctx, d, Ob.R.r11(), u), Xe.pure.store_slot(ctx, d, Ob.R.r11()), o1, ok1))

def push.with.label.if(in_reg: Bool, +ctx: Ob.Ctx, +d: U32, +k: Tb.Key(), f: U32 -> Ob.Out -> Ob.Out, +o: Ob.Out,
  hf: @+r: U32 -> K.P2(Xe.Wait.ok(f(r, o)), {Ls(f(r, o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()})) ->
  K.P2(Xe.Wait.ok(Ob.Push.with.if(in_reg, ctx, d, f, o)), {Ls(Ob.Push.with.if(in_reg, ctx, d, f, o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  match in_reg:
    case True{}:
      hf(Ob.Slot.reg(d))
    case False{}:
      push.store.label(ctx, d, k, o, f(Ob.R.r11(), o), hf(Ob.R.r11()))

def jump.fn.ls(f: Nt.Fn, +o: Ob.Out, ok: Xe.Wait.ok(o)) -> Step.ls(o, Ob.Emit.jump.fn(f, o)):
  match f:
    case Nt.Fn.rt{+u}:
      pure.ls(o1 => Ob.X.imm32(Ob.R.r11(), U32.from_nat(u), o1), Xe.pure.imm32(Ob.R.r11(), U32.from_nat(u)), o, ok)
    case Nt.Fn.def{+s, +name, +u}:
      +o1 = Ob.Out.bytes([65, 187], o)
      step.then(o, o1, Ob.Out.def(s, name, p => Ob.Part.fn{s, p, u}, o1),
        pure.ls(o0 => Ob.Out.bytes([65, 187], o0), Xe.pure.bytes([65, 187]), o, ok),
        out.def.ls(s, name, p => Ob.Part.fn{s, p, u}, o1))

def emit.jump.ls(+f: Nt.Fn, +k: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, ok: Xe.Wait.ok(o)) -> Step.ls(o, Ob.Emit.jump(f, k, ctx, d, o)):
  +base = U32.sub(d, k)
  p1 = Xe.pure.then(o0 => Ob.Copy.args.over(k, base, ctx, o0), o0 => Ob.Shift.if(base, k, ctx, o0), Xe.pure.copy_args_over(k, base, ctx), Xe.pure.shift_if(base, k, ctx))
  +o1 = Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o))
  +s1 = pure.ls(o0 => Ob.Shift.if(base, k, ctx, Ob.Copy.args.over(k, base, ctx, o0)), p1, o, ok)
  +ok1 = K.p2.fst(Xe.Wait.ok(o1), {Ls(o1) == Ls(o) : Tb.Tab()}, s1)
  +o2 = Ob.Emit.jump.fn(f, o1)
  +s2 = jump.fn.ls(f, o1, ok1)
  +ok2 = K.p2.fst(Xe.Wait.ok(o2), {Ls(o2) == Ls(o1) : Tb.Tab()}, s2)
  +s3 = pure.ls(o0 => Ob.Out.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30], o0), Xe.pure.bytes([73, 193, 227, 4, 72, 137, 236, 93, 67, 255, 36, 30]), o2, ok2)
  step.then(o, o2, Ob.Emit.jump(f, k, ctx, d, o), step.then(o, o1, o2, s1, s2), s3)

def out.cat.ls(a: Ob.Out, b: Ob.Out) -> Step.ls(b, Ob.Out.cat(a, b)):
  match a b:
    case Ob.Out{_, _, _, _, _} Ob.Out{_, _, _, _, _}:
      (Unit{}, {==})

def if.join.ls(+o_t: Ob.Out, oa: Ob.Out, ob: Ob.Out) -> Step.ls(ob, Ob.Out.if.join(o_t, oa, ob)):
  match oa ob:
    case Ob.Out{+na, +wa, +psa, +sa, +ta} Ob.Out{+nb, +wb, +psb, +sb, +tb}:
      +o1 = Ob.Out.je(Nat.add(sa, Ob.Jmp.len(sb)), o_t)
      +o2 = Ob.Out.cat(o1, Ob.Out{na, wa, psa, sa, ta})
      +o3 = Ob.Out.jmp(sb, o2)
      out.cat.ls(o3, Ob.Out{nb, wb, psb, sb, tb})

def when.join.ls(+o_t: Ob.Out, oa: Ob.Out) -> Step.ls(oa, Ob.Out.when.join(o_t, oa)):
  match oa:
    case Ob.Out{+na, +wa, +psa, +sa, +ta}:
      +o1 = Ob.Out.je(sa, o_t)
      out.cat.ls(o1, Ob.Out{na, wa, psa, sa, ta})

# Code induction
# --------------

def Code.ls(+xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out) -> Data:
  +o2 = Ob.Out.code(xs, ctx, d, o)
  K.P2(Xe.Wait.ok(o2), K.P2(Keeps(Ls(o), Ls(o2)), Names(xs, Ls(o2))))

def code.step.eq.go(+o: Ob.Out, +o1: Ob.Out, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  e1: {Ls(o1) == Ls(o) : Tb.Tab()}, r: Code.ls(rest, ctx, d2, o1)) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d2, o1)), K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d2, o1))), Names(rest, Ls(Ob.Out.code(rest, ctx, d2, o1))))):
  (ok2, p2) = r
  (kp2, ns2) = p2
  (ok2, (keeps.trans(Ls(o), Ls(o1), Ls(Ob.Out.code(rest, ctx, d2, o1)), keeps.eq(Ls(o), Ls(o1), Equal.sym(Tb.Tab(), Ls(o1), Ls(o), e1)), kp2), ns2))

def code.step.eq(+o: Ob.Out, +o1: Ob.Out, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  s1: Step.ls(o, o1), hr: @ok1: Xe.Wait.ok(o1) -> Code.ls(rest, ctx, d2, o1)) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d2, o1)), K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d2, o1))), Names(rest, Ls(Ob.Out.code(rest, ctx, d2, o1))))):
  (ok1, e1) = s1
  code.step.eq.go(o, o1, rest, ctx, d2, e1, hr(ok1))

def code.step.label.go(+o: Ob.Out, +o1: Ob.Out, +k: Tb.Key(), +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  +e1: {Ls(o1) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}, r: Code.ls(rest, ctx, d2, o1)) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d2, o1)), K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d2, o1))), K.P2(In(Ls(Ob.Out.code(rest, ctx, d2, o1)), k), Names(rest, Ls(Ob.Out.code(rest, ctx, d2, o1)))))):
  (ok2, p2) = r
  (+kp2, ns2) = p2
  +in1 = {(%Equal.sym(Tb.Tab(), Ls(o1), Added.t(Ob.Table.add(k, Ls(o))), e1) : In(_, k); add.it(k, Ls(o))) : In(Ls(o1), k)}
  +kp1 = {(%Equal.sym(Tb.Tab(), Ls(o1), Added.t(Ob.Table.add(k, Ls(o))), e1) : Keeps(Ls(o), _); keeps.add(k, Ls(o))) : Keeps(Ls(o), Ls(o1))}
  (ok2, (keeps.trans(Ls(o), Ls(o1), Ls(Ob.Out.code(rest, ctx, d2, o1)), kp1, kp2), (keeps.in(Ls(o1), Ls(Ob.Out.code(rest, ctx, d2, o1)), k, kp2, in1), ns2)))

def code.step.label(+o: Ob.Out, +o1: Ob.Out, +k: Tb.Key(), +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d2: U32,
  s1: K.P2(Xe.Wait.ok(o1), {Ls(o1) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}),
  hr: @ok1: Xe.Wait.ok(o1) -> Code.ls(rest, ctx, d2, o1)) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d2, o1)), K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d2, o1))), K.P2(In(Ls(Ob.Out.code(rest, ctx, d2, o1)), k), Names(rest, Ls(Ob.Out.code(rest, ctx, d2, o1)))))):
  (ok1, e1) = s1
  code.step.label.go(o, o1, k, rest, ctx, d2, e1, hr(ok1))

def ls.reset(o: Ob.Out) -> {Ls(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o)}) == Ls(o) : Tb.Tab()}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def code.step.if(+o: Ob.Out, +o_t: Ob.Out, +oa: Ob.Out, +ob: Ob.Out, +a: List<&2, Em.Instr>, +b: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d0: U32, +d: U32,
  st: Step.ls(o, o_t),
  ha: Code.ls(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}),
  hb: Code.ls(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}),
  +eoa: {oa == Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}) : Ob.Out},
  +eob: {ob == Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}) : Ob.Out},
  hr: Code.ls(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))),
    K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob)))),
      K.P2(Names(a, Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob)))),
        K.P2(Names(b, Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob)))),
             Names(rest, Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob)))))))):
  (_, et) = st
  (_, pa) = ha
  (kpa0, na0) = pa
  (_, pb) = hb
  (kpb0, nb0) = pb
  (okr, pr) = hr
  (kpr, nr) = pr
  +kpa = {(%ls.reset(o_t) : Keeps(_, Ls(oa)); %Equal.sym(Ob.Out, oa, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), eoa) : Keeps(Ls(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), Ls(_)); kpa0) : Keeps(Ls(o_t), Ls(oa))}
  +na = {(%Equal.sym(Ob.Out, oa, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), eoa) : Names(a, Ls(_)); na0) : Names(a, Ls(oa))}
  +kpb = {(%ls.reset(oa) : Keeps(_, Ls(ob)); %Equal.sym(Ob.Out, ob, Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}), eob) : Keeps(Ls(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}), Ls(_)); kpb0) : Keeps(Ls(oa), Ls(ob))}
  +nb = {(%Equal.sym(Ob.Out, ob, Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}), eob) : Names(b, Ls(_)); nb0) : Names(b, Ls(ob))}
  +ej = K.p2.snd(Xe.Wait.ok(Ob.Out.if.join(o_t, oa, ob)), {Ls(Ob.Out.if.join(o_t, oa, ob)) == Ls(ob) : Tb.Tab()}, if.join.ls(o_t, oa, ob))
  +kpb_r = keeps.trans(Ls(ob), Ls(Ob.Out.if.join(o_t, oa, ob)), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))),
    keeps.eq(Ls(ob), Ls(Ob.Out.if.join(o_t, oa, ob)), Equal.sym(Tb.Tab(), Ls(Ob.Out.if.join(o_t, oa, ob)), Ls(ob), ej)), kpr)
  +kpa_r = keeps.trans(Ls(oa), Ls(ob), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))), kpb, kpb_r)
  +kp_all = keeps.trans(Ls(o), Ls(o_t), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))),
    keeps.eq(Ls(o), Ls(o_t), Equal.sym(Tb.Tab(), Ls(o_t), Ls(o), et)),
    keeps.trans(Ls(o_t), Ls(oa), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))), kpa, kpa_r))
  (okr, (kp_all, (names.keep(a, Ls(oa), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))), kpa_r, na),
    (names.keep(b, Ls(ob), Ls(Ob.Out.code(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob))), kpb_r, nb), nr))))

def code.step.when(+o: Ob.Out, +o_t: Ob.Out, +oa: Ob.Out, +a: List<&2, Em.Instr>, +rest: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d0: U32,
  st: Step.ls(o, o_t),
  ha: Code.ls(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}),
  +eoa: {oa == Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}) : Ob.Out},
  hr: Code.ls(rest, ctx, d0, Ob.Out.when.join(o_t, oa))) ->
  K.P2(Xe.Wait.ok(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))),
    K.P2(Keeps(Ls(o), Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa)))),
      K.P2(Names(a, Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa)))),
           Names(rest, Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))))))):
  (_, et) = st
  (_, pa) = ha
  (kpa0, na0) = pa
  (okr, pr) = hr
  (kpr, nr) = pr
  +kpa = {(%ls.reset(o_t) : Keeps(_, Ls(oa)); %Equal.sym(Ob.Out, oa, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), eoa) : Keeps(Ls(Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), Ls(_)); kpa0) : Keeps(Ls(o_t), Ls(oa))}
  +na = {(%Equal.sym(Ob.Out, oa, Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}), eoa) : Names(a, Ls(_)); na0) : Names(a, Ls(oa))}
  +ej = K.p2.snd(Xe.Wait.ok(Ob.Out.when.join(o_t, oa)), {Ls(Ob.Out.when.join(o_t, oa)) == Ls(oa) : Tb.Tab()}, when.join.ls(o_t, oa))
  +kpa_r = keeps.trans(Ls(oa), Ls(Ob.Out.when.join(o_t, oa)), Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))),
    keeps.eq(Ls(oa), Ls(Ob.Out.when.join(o_t, oa)), Equal.sym(Tb.Tab(), Ls(Ob.Out.when.join(o_t, oa)), Ls(oa), ej)), kpr)
  +kp_all = keeps.trans(Ls(o), Ls(o_t), Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))),
    keeps.eq(Ls(o), Ls(o_t), Equal.sym(Tb.Tab(), Ls(o_t), Ls(o), et)),
    keeps.trans(Ls(o_t), Ls(oa), Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))), kpa, kpa_r))
  (okr, (kp_all, (names.keep(a, Ls(oa), Ls(Ob.Out.code(rest, ctx, d0, Ob.Out.when.join(o_t, oa))), kpa_r, na), nr)))

def ctor.step(+k: Tb.Key(), +flags: U32, +lo: U32, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Xe.Wait.ok(o)) ->
  K.P2(Xe.Wait.ok(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)),
       {Ls(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  push.with.label.if(U32.is_lt(d, 8), ctx, d, k,
    +r => o1 => Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1))), o,
    +r =>
      +pre = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))
      ppre = Xe.pure.then(o0 => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0), o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), o0), Xe.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r))), Xe.pure.byte(U32.add(184, Ob.Reg.lo(r))))
      step.pre.label(o, pre, Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, pre), k,
        pure.ls(o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0)), ppre, o, ok),
        out.label.ls(k, p => Ob.Part.ctor{p, flags, lo}, pre)))

def kind.step(+k: Tb.Key(), +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Xe.Wait.ok(o)) ->
  K.P2(Xe.Wait.ok(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)),
       {Ls(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  push.with.label.if(U32.is_lt(d, 8), ctx, d, k,
    +r => o1 => Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o1))), o,
    +r =>
      +pre = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o))
      ppre = Xe.pure.then(o0 => Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o0), o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), o0), Xe.pure.rex_opt(0, 0, Ob.Reg.hi(r)), Xe.pure.byte(U32.add(184, Ob.Reg.lo(r))))
      step.pre.label(o, pre, Ob.Out.label(k, p => Ob.Part.kind{p}, pre), k,
        pure.ls(o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o0)), ppre, o, ok),
        out.label.ls(k, p => Ob.Part.kind{p}, pre)))

def lab.step(+k: Tb.Key(), +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Xe.Wait.ok(o)) ->
  K.P2(Xe.Wait.ok(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)),
       {Ls(Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}):
  push.with.label.if(U32.is_lt(d, 8), ctx, d, k,
    +r => o1 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o,
    +r =>
      +pre = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))
      +mid = Ob.Out.label(k, p => Ob.Part.kind{p}, pre)
      ppre = Xe.pure.then(o0 => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0), o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), o0), Xe.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r))), Xe.pure.byte(U32.add(184, Ob.Reg.lo(r))))
      +smid = step.pre.label(o, pre, mid, k, pure.ls(o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0)), ppre, o, ok), out.label.ls(k, p => Ob.Part.kind{p}, pre))
      +okm = K.p2.fst(Xe.Wait.ok(mid), {Ls(mid) == Added.t(Ob.Table.add(k, Ls(o))) : Tb.Tab()}, smid)
      step.label.then(o, mid, Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), mid), k, smid,
        pure.ls(o0 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), o0), Xe.pure.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data())), mid, okm)))

def ref.step(+hi: U32, +s: Nt.Side, +k: Tb.Key(), +u: Nat, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Xe.Wait.ok(o)) ->
  Step.ls(o, Ob.Push.with(ctx, d, +r => o1 => Ob.Out.u32(hi, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o)):
  push.with.ls.if(U32.is_lt(d, 8), ctx, d,
    +r => o1 => Ob.Out.u32(hi, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o1)))), o,
    +r =>
      +pre = Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o))
      +mid = Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, pre)
      ppre = Xe.pure.then(o0 => Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0), o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), o0), Xe.pure.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r))), Xe.pure.byte(U32.add(184, Ob.Reg.lo(r))))
      +smid = step.then(o, pre, mid, pure.ls(o0 => Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o0)), ppre, o, ok), out.def.ls(s, k, p => Ob.Part.fn{s, p, u}, pre))
      +okm = K.p2.fst(Xe.Wait.ok(mid), {Ls(mid) == Ls(o) : Tb.Tab()}, smid)
      step.then(o, mid, Ob.Out.u32(hi, mid), smid, pure.ls(o0 => Ob.Out.u32(hi, o0), Xe.pure.u32(hi), mid, okm)))

def code.ls(xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +d: U32, +o: Ob.Out, +ok: Xe.Wait.ok(o)) -> Code.ls(xs, ctx, d, o):
  match xs:
    case Nil{}:
      (ok, (keeps.refl(Ls(o)), Unit{}))
    case Con{Em.Instr.op{+op}, +rest}:
      code.step.eq(o, Ob.Emit.op(op, ctx, d, o), rest, ctx, Ob.Op.next_d(op, d),
        pure.ls(o0 => Ob.Emit.op(op, ctx, d, o0), Xe.pure.op(op, ctx, d), o, ok),
        ok1 => code.ls(rest, ctx, Ob.Op.next_d(op, d), Ob.Emit.op(op, ctx, d, o), ok1))
    case Con{Em.Instr.i64{+hi, +lo}, +rest}:
      code.step.eq(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o), rest, ctx, U32.inc(d),
        pure.ls(o0 => Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o0), Xe.pure.push_with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), +r => Xe.pure.imm(r, hi, lo)), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.imm(r, hi, lo, o1), o), ok1))
    case Con{Em.Instr.mask{+m}, +rest}:
      code.step.eq(o, Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o), rest, ctx, U32.inc(d),
        pure.ls(o0 => Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o0), Xe.pure.push_with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), +r => Xe.pure.mask(m, r)), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.Emit.mask(m, r, o1), o), ok1))
    case Con{Em.Instr.i32{+x}, +rest}:
      code.step.eq(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o), rest, ctx, U32.inc(d),
        pure.ls(o0 => Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o0), Xe.pure.push_with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), +r => Xe.pure.imm32(r, x)), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.imm32(r, x, o1), o), ok1))
    case Con{Em.Instr.ctor{+k, +flags, +lo}, +rest}:
      +o1 = Ob.Push.with(ctx, d, +r => o2 => Ob.Out.label(k, p => Ob.Part.ctor{p, flags, lo}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o2))), o)
      code.step.label(o, o1, k, rest, ctx, U32.inc(d), ctor.step(k, flags, lo, ctx, d, o, ok), ok1 => code.ls(rest, ctx, U32.inc(d), o1, ok1))
    case Con{Em.Instr.kind{+k}, +rest}:
      +o1 = Ob.Push.with(ctx, d, +r => o2 => Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Rex.opt(0, 0, Ob.Reg.hi(r), o2))), o)
      code.step.label(o, o1, k, rest, ctx, U32.inc(d), kind.step(k, ctx, d, o, ok), ok1 => code.ls(rest, ctx, U32.inc(d), o1, ok1))
    case Con{Em.Instr.lab{+k}, +rest}:
      +o1 = Ob.Push.with(ctx, d, +r => o2 => Ob.Out.u32(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Ob.Out.label(k, p => Ob.Part.kind{p}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o2)))), o)
      code.step.label(o, o1, k, rest, ctx, U32.inc(d), lab.step(k, ctx, d, o, ok), ok1 => code.ls(rest, ctx, U32.inc(d), o1, ok1))
    case Con{Em.Instr.ref{+hi, +s, +k, +u}, +rest}:
      +o1 = Ob.Push.with(ctx, d, +r => o2 => Ob.Out.u32(hi, Ob.Out.def(s, k, p => Ob.Part.fn{s, p, u}, Ob.Out.byte(U32.add(184, Ob.Reg.lo(r)), Ob.Out.byte(Ob.Rex(1, 0, 0, Ob.Reg.hi(r)), o2)))), o)
      code.step.eq(o, o1, rest, ctx, U32.inc(d), ref.step(hi, s, k, u, ctx, d, o, ok), ok1 => code.ls(rest, ctx, U32.inc(d), o1, ok1))
    case Con{Em.Instr.get{+i}, +rest}:
      code.step.eq(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), o), rest, ctx, U32.inc(d),
        pure.ls(o0 => Ob.Push.with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), o0), Xe.pure.push_with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), +r => Xe.pure.load_rbp(r, Ob.Local.slot(i))), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.load_rbp(r, Ob.Local.slot(i), o1), o), ok1))
    case Con{Em.Instr.set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.step.eq(o, Ob.Store.local(ctx, a, i, o), rest, ctx, a,
        pure.ls(o0 => Ob.Store.local(ctx, a, i, o0), Xe.pure.store_local(ctx, a, i), o, ok),
        ok1 => code.ls(rest, ctx, a, Ob.Store.local(ctx, a, i, o), ok1))
    case Con{Em.Instr.tee{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.step.eq(o, Ob.Store.local(ctx, a, i, o), rest, ctx, d,
        pure.ls(o0 => Ob.Store.local(ctx, a, i, o0), Xe.pure.store_local(ctx, a, i), o, ok),
        ok1 => code.ls(rest, ctx, d, Ob.Store.local(ctx, a, i, o), ok1))
    case Con{Em.Instr.reg{+i}, +rest}:
      code.step.eq(o, Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o), rest, ctx, U32.inc(d),
        pure.ls(o0 => Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o0), Xe.pure.push_with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), +r => Xe.pure.load_base(r, Ob.R.r15(), U32.shln(i, 3n))), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(d), Ob.Push.with(ctx, d, r => o1 => Ob.X.load_base(r, Ob.R.r15(), U32.shln(i, 3n), o1), o), ok1))
    case Con{Em.Instr.reg_set{+i}, +rest}:
      +a = U32.sub(d, 1)
      code.step.eq(o, Ob.Store.reg(ctx, a, i, o), rest, ctx, a,
        pure.ls(o0 => Ob.Store.reg(ctx, a, i, o0), Xe.pure.store_reg(ctx, a, i), o, ok),
        ok1 => code.ls(rest, ctx, a, Ob.Store.reg(ctx, a, i, o), ok1))
    case Con{Em.Instr.load{+off}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, d,
        pure.ls(o0 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r12(), Ob.R.r11(), off, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.load(off, ctx, a), o, ok),
        ok1 => code.ls(rest, ctx, d, o1, ok1))
    case Con{Em.Instr.store{+off}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, a,
        pure.ls(o0 => Ob.X.store_idx(Ob.R.r12(), Ob.R.r11(), off, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.store(off, ctx, a, b), o, ok),
        ok1 => code.ls(rest, ctx, a, o1, ok1))
    case Con{Em.Instr.load8{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, d,
        pure.ls(o0 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load8_r11(Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.load8(ctx, a), o, ok),
        ok1 => code.ls(rest, ctx, d, o1, ok1))
    case Con{Em.Instr.store8{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, a,
        pure.ls(o0 => Ob.X.store8_r11_bl(Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.store8(ctx, a, b), o, ok),
        ok1 => code.ls(rest, ctx, a, o1, ok1))
    case Con{Em.Instr.grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.step.eq(o, o1, rest, ctx, d,
        pure.ls(o0 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 96], Ob.Load.slot(ctx, a, Ob.R.rbx(), o0))), Xe.pure.grow(ctx, a), o, ok),
        ok1 => code.ls(rest, ctx, d, o1, ok1))
    case Con{Em.Instr.flat_load{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, d,
        pure.ls(o0 => Ob.Store.slot(ctx, a, Ob.R.r11(), Ob.X.load_idx(Ob.R.r11(), Ob.R.r13(), Ob.R.r11(), 0, Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.flat_load(ctx, a), o, ok),
        ok1 => code.ls(rest, ctx, d, o1, ok1))
    case Con{Em.Instr.flat_store{}, +rest}:
      +a = U32.sub(d, 2)
      +b = U32.sub(d, 1)
      +o1 = Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o))))
      code.step.eq(o, o1, rest, ctx, a,
        pure.ls(o0 => Ob.X.store_idx(Ob.R.r13(), Ob.R.r11(), 0, Ob.R.rbx(), Ob.Load.slot(ctx, b, Ob.R.rbx(), Ob.X.mov32(Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, a, Ob.R.r11(), o0)))), Xe.pure.flat_store(ctx, a, b), o, ok),
        ok1 => code.ls(rest, ctx, a, o1, ok1))
    case Con{Em.Instr.flat_grow{}, +rest}:
      +a = U32.sub(d, 1)
      +o1 = Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o)))
      code.step.eq(o, o1, rest, ctx, d,
        pure.ls(o0 => Ob.Store.slot(ctx, a, Ob.R.rbx(), Ob.Out.bytes([76, 141, 29, 4, 0, 0, 0, 65, 255, 103, 104], Ob.Load.slot(ctx, a, Ob.R.rbx(), o0))), Xe.pure.flat_grow(ctx, a), o, ok),
        ok1 => code.ls(rest, ctx, d, o1, ok1))
    case Con{Em.Instr.call{+u, +k}, +rest}:
      code.step.eq(o, Ob.Emit.call(u, k, ctx, d, o), rest, ctx, U32.inc(U32.sub(d, k)),
        pure.ls(o0 => Ob.Emit.call(u, k, ctx, d, o0), Xe.pure.call(u, k, ctx, d), o, ok),
        ok1 => code.ls(rest, ctx, U32.inc(U32.sub(d, k)), Ob.Emit.call(u, k, ctx, d, o), ok1))
    case Con{Em.Instr.jump{+f, +k}, +rest}:
      code.step.eq(o, Ob.Emit.jump(f, k, ctx, d, o), rest, ctx, 0,
        emit.jump.ls(f, k, ctx, d, o, ok),
        ok1 => code.ls(rest, ctx, 0, Ob.Emit.jump(f, k, ctx, d, o), ok1))
    case Con{Em.Instr.goto{+t}, +rest}:
      code.step.eq(o, Ob.Emit.goto(t, ctx, d, o), rest, ctx, 0,
        pure.ls(o0 => Ob.Emit.goto(t, ctx, d, o0), Xe.pure.goto(t, ctx, d), o, ok),
        ok1 => code.ls(rest, ctx, 0, Ob.Emit.goto(t, ctx, d, o), ok1))
    case Con{Em.Instr.if{+a, +b}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa = Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)})
      +ob = Ob.Out.code(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)})
      +st = pure.ls(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)), Xe.pure.if_test(ctx, d0), o, ok)
      +ha = code.ls(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, Unit{})
      +hb = code.ls(b, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(oa)}, Unit{})
      +okj = K.p2.fst(Xe.Wait.ok(Ob.Out.if.join(o_t, oa, ob)), {Ls(Ob.Out.if.join(o_t, oa, ob)) == Ls(ob) : Tb.Tab()}, if.join.ls(o_t, oa, ob))
      code.step.if(o, o_t, oa, ob, a, b, rest, ctx, d0, d, st, ha, hb, {==}, {==}, code.ls(rest, ctx, d, Ob.Out.if.join(o_t, oa, ob), okj))
    case Con{Em.Instr.when{+a}, +rest}:
      +d0 = U32.sub(d, 1)
      +o_t = Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o))
      +oa = Ob.Out.code(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)})
      +st = pure.ls(o0 => Ob.X.rr32(133, Ob.R.r11(), Ob.R.r11(), Ob.Load.slot(ctx, d0, Ob.R.r11(), o0)), Xe.pure.if_test(ctx, d0), o, ok)
      +ha = code.ls(a, ctx, d0, Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, Ob.Out.tables(o_t)}, Unit{})
      +okj = K.p2.fst(Xe.Wait.ok(Ob.Out.when.join(o_t, oa)), {Ls(Ob.Out.when.join(o_t, oa)) == Ls(oa) : Tb.Tab()}, when.join.ls(o_t, oa))
      code.step.when(o, o_t, oa, a, rest, ctx, d0, st, ha, {==}, code.ls(rest, ctx, d0, Ob.Out.when.join(o_t, oa), okj))

# Objects
# -------

def with.labs(o: Ob.Out, -t: U32, -n: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Lk.Obj.labels(Ob.Obj.with(o, t, n, z, bs)) == Ls(o) : Tb.Tab()}:
  match o:
    case Ob.Out{_, _, _, _, Ob.Tables{_, _, _, _}}:
      {==}

def add.ls.go(+xs: List<&2, Em.Instr>, +ctx: Ob.Ctx, +o0: Ob.Out, +o1: Ob.Out, +o2: Ob.Out, +o3: Ob.Out,
  s1: Step.ls(o0, o1),
  hc: Code.ls(xs, ctx, 0, o1),
  +e2: {o2 == Ob.Out.code(xs, ctx, 0, o1) : Ob.Out},
  +e3: {o3 == Ob.X.epilogue(o2) : Ob.Out}) ->
  K.P2(Keeps(Ls(o0), Ls(o3)), Names(xs, Ls(o3))):
  (_, e1) = s1
  (ok2, p2) = hc
  (kp2, ns2) = p2
  +ok2_ = {(%Equal.sym(Ob.Out, o2, Ob.Out.code(xs, ctx, 0, o1), e2) : Xe.Wait.ok(_); ok2) : Xe.Wait.ok(o2)}
  +kp2_ = {(%Equal.sym(Ob.Out, o2, Ob.Out.code(xs, ctx, 0, o1), e2) : Keeps(Ls(o1), Ls(_)); kp2) : Keeps(Ls(o1), Ls(o2))}
  +ns2_ = {(%Equal.sym(Ob.Out, o2, Ob.Out.code(xs, ctx, 0, o1), e2) : Names(xs, Ls(_)); ns2) : Names(xs, Ls(o2))}
  +se = pure.ls(o => Ob.X.epilogue(o), Xe.pure.epilogue(), o2, ok2_)
  +ee = K.p2.snd(Xe.Wait.ok(Ob.X.epilogue(o2)), {Ls(Ob.X.epilogue(o2)) == Ls(o2) : Tb.Tab()}, se)
  +e32 = Equal.trans(Tb.Tab(), Ls(o3), Ls(Ob.X.epilogue(o2)), Ls(o2), Equal.cong(Ob.Out, Tb.Tab(), z => Ls(z), o3, Ob.X.epilogue(o2), e3), ee)
  +kp_23 = keeps.eq(Ls(o2), Ls(o3), Equal.sym(Tb.Tab(), Ls(o3), Ls(o2), e32))
  (keeps.trans(Ls(o0), Ls(o1), Ls(o3), keeps.eq(Ls(o0), Ls(o1), Equal.sym(Tb.Tab(), Ls(o1), Ls(o0), e1)), keeps.trans(Ls(o1), Ls(o2), Ls(o3), kp2_, kp_23)),
   names.keep(xs, Ls(o2), Ls(o3), kp_23, ns2_))

def add.ls(b: Em.Body, o: Ob.Obj) -> K.P2(Keeps(Lk.Obj.labels(o), Lk.Obj.labels(Ob.Obj.add(b, o))), Names(Bo.Body.xs(b), Lk.Obj.labels(Ob.Obj.add(b, o)))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, Ob.Tables{+ls0, +cs0, +vs0, +ts0}}:
      +tb = {Ob.Tables{ls0, cs0, vs0, ts0} : Ob.Tables}
      +p = Ob.Body.arity(t)
      +m = Ob.Locals.total(p, ls)
      +st = Ob.Code.depth(xs, Ob.Depth{0, 0, 0})
      +ctx: Ob.Ctx = Ob.Ctx{m, Ob.Spills.of(Ob.Depth.peak(st))}
      +t_out = Ob.If.u32(U32.is_lt(Ob.Depth.ps(st), 2147483648), u => t, u => 4294967295)
      +o0 = {Ob.Out{0n, 0, Ob.Seq.nil{}, 0n, tb} : Ob.Out}
      +o1 = Ob.Out.prologue(p, ctx, o0)
      +o2 = Ob.Out.code(xs, ctx, 0, o1)
      +o3 = Ob.X.epilogue(o2)
      +s1 = pure.ls(u => Ob.Out.prologue(p, ctx, u), Xe.pure.prologue(p, ctx), o0, Unit{})
      +ok1 = K.p2.fst(Xe.Wait.ok(o1), {Ls(o1) == Ls(o0) : Tb.Tab()}, s1)
      +r = add.ls.go(xs, ctx, o0, o1, o2, o3, s1, code.ls(xs, ctx, 0, o1, ok1), {==}, {==})
      %Equal.sym(Tb.Tab(), Lk.Obj.labels(Ob.Obj.with(o3, t_out, n, z, bs)), Ls(o3), with.labs(o3, t_out, n, z, bs)) :
        K.P2(Keeps(ls0, _), Names(xs, _))
      r

def adds.keep(es: List<&2, Em.Body>, +o: Ob.Obj) -> Keeps(Lk.Obj.labels(o), Lk.Obj.labels(Oj.adds(es, o))):
  match es:
    case Nil{}:
      keeps.refl(Lk.Obj.labels(o))
    case Con{+b, +rest}:
      +kp1 = K.p2.fst(Keeps(Lk.Obj.labels(o), Lk.Obj.labels(Ob.Obj.add(b, o))), Names(Bo.Body.xs(b), Lk.Obj.labels(Ob.Obj.add(b, o))), add.ls(b, o))
      keeps.trans(Lk.Obj.labels(o), Lk.Obj.labels(Ob.Obj.add(b, o)), Lk.Obj.labels(Oj.adds(rest, Ob.Obj.add(b, o))), kp1, adds.keep(rest, Ob.Obj.add(b, o)))

# the table u has the labels of the functions es
def Codes(es: List<&2, Em.Body>, +u: Tb.Tab()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Names(Bo.Body.xs(b), u), Codes(rest, u))

# also when more functions come after them
def adds.it(es: List<&2, Em.Body>, +more: List<&2, Em.Body>, +o: Ob.Obj) -> Codes(es, Lk.Obj.labels(Oj.adds(more, Oj.adds(es, o)))):
  match es:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +o1 = Ob.Obj.add(b, o)
      +o2 = Oj.adds(rest, o1)
      +o3 = Oj.adds(more, o2)
      +nb = K.p2.snd(Keeps(Lk.Obj.labels(o), Lk.Obj.labels(o1)), Names(Bo.Body.xs(b), Lk.Obj.labels(o1)), add.ls(b, o))
      +kp = keeps.trans(Lk.Obj.labels(o1), Lk.Obj.labels(o2), Lk.Obj.labels(o3), adds.keep(rest, o1), adds.keep(more, o2))
      (names.keep(Bo.Body.xs(b), Lk.Obj.labels(o1), Lk.Obj.labels(o3), kp, nb), adds.it(rest, more, o1))

# Programs
# --------

# FACT: the object of a home has the labels of its functions
def home(+fs: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(fs), Lk.Obj.labels(Ob.Obj.of(fs))):
  %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : Codes(Oj.Funs.put(fs), Lk.Obj.labels(_))
  adds.it(Oj.Funs.put(fs), Nil{}, Ob.Obj.empty())

def adds.app(xs: List<&2, Em.Body>, +ys: List<&2, Em.Body>, +o: Ob.Obj) -> {Oj.adds(List.append(&2, Em.Body, xs, ys), o) == Oj.adds(ys, Oj.adds(xs, o)) : Ob.Obj}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      adds.app(rest, ys, Ob.Obj.add(b, o))

# what Lk.Runtime.with puts after the functions that start the program
def Exports() -> List<&2, Em.Body>:
  [Md.Export.alloc(), Md.Export.run(), Md.Export.save(), Md.Export.load()]

# FACT: the object of the runtime has the labels of the functions that start the program
def starts(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(ss), Lk.Obj.labels(Lk.Runtime.with(Ob.Obj.of(rs), ss))):
  %Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(Oj.Funs.put(ss), Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Codes(Oj.Funs.put(ss), Lk.Obj.labels(Oj.adds(Exports(), _)))
  adds.it(Oj.Funs.put(ss), Exports(), Ob.Obj.of(rs))

# FACT: and those of the functions of the runtime
def helpers(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> Codes(Oj.Funs.put(rs), Lk.Obj.labels(Lk.Runtime.with(Ob.Obj.of(rs), ss))):
  +gs = Oj.Funs.put(rs)
  +hs = Oj.Funs.put(ss)
  +o = Ob.Obj.empty()
  %Equal.sym(Ob.Obj, Ob.Obj.funs(ss, Ob.Obj.of(rs)), Oj.adds(hs, Ob.Obj.of(rs)), Oj.funs(ss, Ob.Obj.of(rs))) : Codes(gs, Lk.Obj.labels(Oj.adds(Exports(), _)))
  %Equal.sym(Ob.Obj, Ob.Obj.of(rs), Oj.adds(gs, o), Oj.funs(rs, o)) : Codes(gs, Lk.Obj.labels(Oj.adds(Exports(), Oj.adds(hs, _))))
  %adds.app(hs, Exports(), Oj.adds(gs, o)) : Codes(gs, Lk.Obj.labels(_))
  adds.it(gs, List.append(&2, Em.Body, hs, Exports()), o)
