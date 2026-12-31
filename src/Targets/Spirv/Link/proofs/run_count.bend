# How many pieces a run can add
# =============================
#
# Each step adds no more pieces than its new function has.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../Code/impl.bend as Cd
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cells_row.bend as R
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fit_order.bend as Fo
import ./fit_sizes.bend as Z
import ./fun_runs.bend as Ru
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces_tree.bend as T
import ./store_ops.bend as So
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

def Cnt(d: Dn()) -> Nat:
  match d:
    case Rl.Relocation.duplicate{}:
      0n
    case Rl.Relocation{Rl.Store{_, _, _, count}, _}:
      count

def low.cnt(d: Dn(), +n: Nat, h: Z.Le(Cnt(d), n)) -> Fu.Low(d, n):
  match d:
    case Rl.Relocation.duplicate{}:
      Unit{}
    case Rl.Relocation{Rl.Store{_, _, _, _}, _}:
      h

def write.cnt(+j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) -> {Cnt(Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl, t, count, js)) == count : Nat}:
  +c = Tc.Held(j, w, p, b)
  %Equal.sym(Dn(), Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl, t, count, js), Fi.Store.at(Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names), Tc.Added(b, j, cl), Rl.Table.set.u32(t, U32.from_nat(j), c), count, So.Changed(c, js)),
    So.write.held(j, w, p, b, names, cl, t, count, js)) : {Cnt(_) == count : Nat}
  {==}

def place.cnt(m: Maybe<&2, Rl.Cell>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) -> Z.Le(Cnt(Fu.Placed(m, b, names, cl, t, count, js)), Nat.add(count, Fu.Ps(b))):
  match m:
    case None{}:
      +n = Nat.add(count, Fu.Ps(b))
      %Equal.sym(Nat, Cnt(Fu.Placed(None{}, b, names, cl, t, count, js)), n, write.cnt(count, R.Size(b), Fu.Ps(b), b, names, cl, t, n, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))))) : Z.Le(_, n)
      K.le.refl(n)
    case Some{Rl.Cell{+j, +w, +p, +o}}:
      %Equal.sym(Nat, Cnt(Fu.Placed(Some{Rl.Cell{j, w, p, o}}, b, names, cl, t, count, js)), count, write.cnt(j, w, p, b, names, cl, t, count, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))))) : Z.Le(_, Nat.add(count, Fu.Ps(b)))
      K.le.add(count, Fu.Ps(b))

def new.if(m: Bool, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) ->
  Z.Le(Cnt(Ct.If(~Dn(), m, u => Fu.Placed(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js), u => Rl.Relocation.duplicate{})), Nat.add(count, Fu.Ps(b))):
  match m:
    case True{}:
      place.cnt(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js)
    case False{}:
      K.le.of_zero(Nat.add(count, Fu.Ps(b)))

def new.cnt(+b: Cd.Body, d: Dn()) -> Z.Le(Cnt(Ru.New(b, d)), Nat.add(Cnt(d), Fu.Ps(b))):
  match d:
    case Rl.Relocation.duplicate{}:
      K.le.of_zero(Fu.Ps(b))
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      new.if(Maybe.is_none(&2, Nat, Nm.Trie.get(Nat, Sp.Key(b), names)), b, names, cl, t, count, js)

def free.cnt(c: Maybe<&2, Rl.Cell>, removed: Bool, d: Dn()) -> {Cnt(Rl.Relocation.free(c, removed, d)) == Cnt(d) : Nat}:
  match c d:
    case None{} _:
      {==}
    case Some{Rl.Cell{_, _, _, None{}}} _:
      {==}
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation.duplicate{}:
      {==}
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation{Rl.Store{_, _, _, _}, _}:
      {==}

def put.if(c: Bool, +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +o: Rl.Cell, +names: R.Names(), +cl: Rl.Callers(), +cl1: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr()) ->
  Z.Le(Cnt(Ct.If(~Dn(), c, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl1, t, count, js), u => Ru.New(b, Rl.Relocation.free(Some{o}, False{}, Fi.Store.at(names, cl, t, count, js))))), Nat.add(count, Fu.Ps(b))):
  match c:
    case True{}:
      %Equal.sym(Nat, Cnt(Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl1, t, count, js)), count, write.cnt(j, w, p, b, names, cl1, t, count, js)) : Z.Le(_, Nat.add(count, Fu.Ps(b)))
      K.le.add(count, Fu.Ps(b))
    case False{}:
      +d = Fi.Store.at(names, cl, t, count, js)
      +f = Rl.Relocation.free(Some{o}, False{}, d)
      %free.cnt(Some{o}, False{}, d) : Z.Le(Cnt(Ru.New(b, f)), Nat.add(_, Fu.Ps(b)))
      new.cnt(b, f)

def put.cnt(c: Maybe<&2, Rl.Cell>, +b: Cd.Body, d: Dn()) -> Z.Le(Cnt(Rl.Relocation.put.at(c, b, Fu.Ps(b), d)), Nat.add(Cnt(d), Fu.Ps(b))):
  match c d:
    case None{} +e:
      new.cnt(b, e)
    case Some{Rl.Cell{_, _, _, None{}}} +e:
      new.cnt(b, e)
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation.duplicate{}:
      K.le.of_zero(Fu.Ps(b))
    case Some{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}} Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      put.if(Nat.is_le(R.Size(b), w) && Nat.is_le(Fu.Ps(b), p), j, w, p, b, Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}, names, cl, Rl.Callers.drop(ws, j, cl), t, count, js)

def turn.if(c: Bool, +x: Cd.Body, +b: Cd.Body, +d: Dn()) -> Z.Le(Cnt(Ct.If(~Dn(), c, u => d, u => Ru.Put(x, b, d))), Nat.add(Cnt(d), Fu.Ps(b))):
  match c:
    case True{}:
      K.le.add(Cnt(d), Fu.Ps(b))
    case False{}:
      put.cnt(Ru.Find(d, Sp.Key(x)), b, d)

def turn.cnt(+x: Cd.Body, +b: Cd.Body, +d: Dn()) -> Z.Le(Cnt(Ru.Turn(x, b, d)), Nat.add(Cnt(d), Fu.Ps(b))):
  turn.if(Ru.Same(x, b), x, b, d)

# Lists
# -----

def Pc(_k: S.Name(), b: Cd.Body) -> Nat:
  Fu.Ps(b)

# all pieces of the functions bs
def All(bs: Fs()) -> Nat:
  Fo.Total(~Pc, Nil{}, bs)

def next.le(+a: Nat, +c: Nat, +p: Nat, +t: Nat, +x: Nat, h: Z.Le(a, Nat.add(c, p)), g: Z.Le(x, Nat.add(a, t))) -> Z.Le(x, Nat.add(c, Nat.add(p, t))):
  %K.add.assoc(c, p, t) : Z.Le(x, _)
  K.le.trans(x, Nat.add(a, t), Nat.add(Nat.add(c, p), t), g, Z.le.both(a, Nat.add(c, p), t, t, h, K.le.refl(t)))

def news.cnt(bs: Fs(), +d: Dn()) -> Z.Le(Cnt(Rl.Relocation.news(bs, d)), Nat.add(Cnt(d), All(bs))):
  match bs:
    case Nil{}:
      K.le.add(Cnt(d), 0n)
    case Con{+b, +rest}:
      next.le(Cnt(Ru.New(b, d)), Cnt(d), Fu.Ps(b), All(rest), Cnt(Rl.Relocation.news(rest, Ru.New(b, d))), new.cnt(b, d), news.cnt(rest, Ru.New(b, d)))

def drop.cnt(xs: Fs(), +d: Dn()) -> {Cnt(Rl.Relocation.drop(xs, d)) == Cnt(d) : Nat}:
  match xs:
    case Nil{}:
      Equal.cong(Dn(), Nat, x => Cnt(x), Rl.Relocation.drop(Nil{}, d), d, Ru.drop.nil(d))
    case Con{+x, +rest}:
      %Equal.sym(Dn(), Rl.Relocation.drop(Con{x, rest}, d), Rl.Relocation.drop(rest, Ru.Gone(x, d)), Ru.drop.next(x, rest, d)) : {Cnt(_) == Cnt(d) : Nat}
      Equal.trans(Nat, Cnt(Rl.Relocation.drop(rest, Ru.Gone(x, d))), Cnt(Ru.Gone(x, d)), Cnt(d), drop.cnt(rest, Ru.Gone(x, d)), free.cnt(Ru.Find(d, Sp.Key(x)), True{}, d))

def next.if(c: Bool, +x: Cd.Body, +us: Fs(), +b: Cd.Body, +vs: Fs(), +d: Dn(), ih: Z.Le(Cnt(Rl.Relocation.replace(us, vs, Ru.Turn(x, b, d))), Nat.add(Cnt(Ru.Turn(x, b, d)), All(vs)))) ->
  Z.Le(Cnt(Ct.If(~Dn(), c, u => Rl.Relocation.replace(us, vs, Ru.Turn(x, b, d)), u => Rl.Relocation.news(Con{b, vs}, Rl.Relocation.drop(Con{x, us}, d)))), Nat.add(Cnt(d), All(Con{b, vs}))):
  match c:
    case True{}:
      next.le(Cnt(Ru.Turn(x, b, d)), Cnt(d), Fu.Ps(b), All(vs), Cnt(Rl.Relocation.replace(us, vs, Ru.Turn(x, b, d))), turn.cnt(x, b, d), ih)
    case False{}:
      %drop.cnt(Con{x, us}, d) : Z.Le(Cnt(Rl.Relocation.news(Con{b, vs}, Rl.Relocation.drop(Con{x, us}, d))), Nat.add(_, All(Con{b, vs})))
      news.cnt(Con{b, vs}, Rl.Relocation.drop(Con{x, us}, d))

def replace.cnt(xs: Fs(), ys: Fs(), +d: Dn()) -> Z.Le(Cnt(Rl.Relocation.replace(xs, ys, d)), Nat.add(Cnt(d), All(ys))):
  match xs ys:
    case Nil{} Nil{}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Nil{}, Nil{}, d), d, Ru.nil.nil(d)) : Z.Le(Cnt(_), Nat.add(Cnt(d), 0n))
      K.le.add(Cnt(d), 0n)
    case Nil{} Con{+b, +rest}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Nil{}, Con{b, rest}, d), Rl.Relocation.news(Con{b, rest}, d), Ru.nil.con(b, rest, d)) : Z.Le(Cnt(_), Nat.add(Cnt(d), All(Con{b, rest})))
      news.cnt(Con{b, rest}, d)
    case Con{+x, +rest} Nil{}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Con{x, rest}, Nil{}, d), Rl.Relocation.drop(Con{x, rest}, d), Ru.con.nil(x, rest, d)) : Z.Le(Cnt(_), Nat.add(Cnt(d), 0n))
      %Equal.sym(Nat, Cnt(Rl.Relocation.drop(Con{x, rest}, d)), Cnt(d), drop.cnt(Con{x, rest}, d)) : Z.Le(_, Nat.add(Cnt(d), 0n))
      K.le.add(Cnt(d), 0n)
    case Con{+x, +us} Con{+b, +vs}:
      %Equal.sym(Dn(), Rl.Relocation.replace(Con{x, us}, Con{b, vs}, d), Ru.Next(x, us, b, vs, d), Ru.replace.next(x, us, b, vs, d)) : Z.Le(Cnt(_), Nat.add(Cnt(d), All(Con{b, vs})))
      next.if(Nt.Fn.is_eq(Ru.Fn.of(x), Ru.Fn.of(b)), x, us, b, vs, d, replace.cnt(us, vs, Ru.Turn(x, b, d)))

# all pieces of the new functions of the edits
def Added(es: Ru.Es()) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{Be.Edit{_, _, p}, rest}:
      Nat.add(All(Pk.Of(p)), Added(rest))

# FACT: the edits add no more pieces than their functions have
def edits.cnt(es: Ru.Es(), +d: Dn()) -> Z.Le(Cnt(Rl.Relocation.edits(es, d)), Nat.add(Cnt(d), Added(es))):
  match es:
    case Nil{}:
      K.le.add(Cnt(d), 0n)
    case Con{Be.Edit{_, +o, +p}, +rest}:
      +d1 = Ru.Swap(o, p, d)
      next.le(Cnt(d1), Cnt(d), All(Pk.Of(p)), Added(rest), Cnt(Rl.Relocation.edits(rest, d1)), replace.cnt(Pk.Of(o), Pk.Of(p), d), edits.cnt(rest, d1))
