# Calls: where the call of a def goes
# ===================================
#
# A call that stays goes to the first block of the def (Dr.Def.entry), which gets the
# arguments as values, without the list. Here is that this is the place of K's call, and
# that K held the words that the block needs.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as STn
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ../../../Shared/proofs/kit.bend as Wk
import ./tab_kit.bend as Tk
import ../../../Shared/proofs/tree_nat.bend as Ix
import ./tab_view.bend as Tv
import ./tab_names.bend as Tn
import ./tab_first.bend as Tf
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./val_num.bend as Vn
import ./val_fields.bend as Vf
import ./val_norm.bend as Vo
import ./call_few.bend as F
import ./call_take.bend as Ta
import ./call_words.bend as Wo

# The table of the arguments
# --------------------------

# the name of the value p
def ent(p: Nat) -> Dr.Ent:
  Dr.Ent{Some{Fl.Atom.loc{p}}, Dr.Node.any{}, Dr.Sort.any{}, None{}}

# the names of the first n values, by their numbers
def seq(n: Nat) -> Tr.Tree<Maybe<&2, Dr.Ent>>:
  match n:
    case 0n:
      Tr.Tree.none{}
    case 1n+(+p):
      STn.Tree.nat.add(~Dr.Ent, seq(p), p, ent(p))

# the same, the last one first
def ents(n: Nat) -> List<&2, Dr.Ent>:
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{ent(p), ents(p)}

def seq.list(n: Nat) -> {D.Ix.list(seq(n), n) == ents(n) : List<&2, Dr.Ent>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, Dr.Ent>, D.Ix.list(seq(1n+p), 1n+p), Con{ent(p), D.Ix.list(seq(p), p)}, ents(1n+p), Tv.list.push(seq(p), p, ent(p)),
        Equal.cong(List<&2, Dr.Ent>, List<&2, Dr.Ent>, z => Con{ent(p), z}, D.Ix.list(seq(p), p), ents(p), seq.list(p)))

def news.seq(r: Nat, +m: Nat) -> {Dr.Tab.news(r, Dr.Tab{seq(m), m, m}, Dr.Sort.any{}, None{}) == Dr.Tab{seq(Nat.add(r, m)), Nat.add(r, m), Nat.add(r, m)} : Dr.Tab}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      %K.add_succ(p, m) : {Dr.Tab.news(p, Dr.Tab{seq(1n+m), 1n+m, 1n+m}, Dr.Sort.any{}, None{}) == Dr.Tab{seq(_), _, _} : Dr.Tab}
      news.seq(p, 1n+m)

def args.tab(+n: Nat) -> {Dr.Tab.args(n) == Dr.Tab{seq(n), n, n} : Dr.Tab}:
  %K.add_zero(n) : {Dr.Tab.args(n) == Dr.Tab{seq(_), _, _} : Dr.Tab}
  news.seq(n, 0n)

def seq.right(n: Nat) -> R.True(D.Ents.are_right(seq(n), n, n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Dr.Ent>, STn.Tree.nat.get(~Dr.Ent, seq(1n+p), p), Some{ent(p)}, Ix.get.same(~Dr.Ent, seq(p), p, ent(p))) :
        R.True(D.Ent.right(_, seq(1n+p), p, 1n+p, j => D.Ents.are_right(seq(1n+p), p, j)))
      K.and.i(Nat.is_eq(1n+p, 1n+p), D.Ents.are_right(seq(1n+p), p, p), Vn.nat.same(1n+p),
        (%Equal.sym(Bool, D.Ents.are_right(seq(1n+p), p, p), D.Ents.are_right(seq(p), p, p), Tv.right.agree(seq(1n+p), seq(p), p, p, Tv.agree.set(seq(p), p, ent(p), p, Wk.le.refl(p)))) : R.True(_); seq.right(p)))

def ents.fit(n: Nat, +env: Fl.Val) -> R.True(D.Ents.fit(ents(n), env)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      ents.fit(p, env)

def seq.fit(+n: Nat, +env: Fl.Val) -> R.True(D.Ents.fit(D.Ix.list(seq(n), n), env)):
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(seq(n), n), ents(n), seq.list(n)) : R.True(D.Ents.fit(_, env))
  ents.fit(n, env)

# the table is right for n values
def seq.fits(+n: Nat, +env: Fl.Val, l: {Fl.Val.length(env) == n : Nat}) -> R.True(D.Tab.fits(False{}, Dr.Tab{seq(n), n, n}, env)):
  K.and.i(D.Ents.are_right(seq(n), n, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(seq(n), n), env)), seq.right(n),
    K.and.i(Nat.is_eq(n, Fl.Val.length(env)), D.Ents.fit(D.Ix.list(seq(n), n), env), (%Equal.sym(Nat, Fl.Val.length(env), n, l) : R.True(Nat.is_eq(n, _)); Vn.nat.same(n)), seq.fit(n, env)))

# What the names stand for
# ------------------------

def cut(gs: D.Rho(), n: Nat) -> D.Rho():
  List.take(&2, Maybe<&2, Cd.Val>, gs, n)

def cut.zero(gs: D.Rho()) -> {Nil{} == cut(gs, 0n) : D.Rho()}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def cut.next(gs: D.Rho(), p: Nat, h: R.True(Nat.is_lt(p, D.Rho.length(gs)))) -> {D.Rho.snoc(cut(gs, p), D.Rho.at(gs, p)) == cut(gs, 1n+p) : D.Rho()}:
  match gs p:
    case Nil{} +q:
      Tk.lt.zero({D.Rho.snoc(cut(Nil{}, q), D.Rho.at(Nil{}, q)) == cut(Nil{}, 1n+q) : D.Rho()}, q, h)
    case Con{_, Nil{}} 0n:
      {==}
    case Con{_, Con{_, _}} 0n:
      {==}
    case Con{+v, +rest} 1n+(+q):
      Equal.cong(D.Rho(), D.Rho(), z => Con{v, z}, D.Rho.snoc(cut(rest, q), D.Rho.at(rest, q)), cut(rest, 1n+q), cut.next(rest, q, h))

def cut.all(gs: D.Rho()) -> {cut(gs, D.Rho.length(gs)) == gs : D.Rho()}:
  match gs:
    case Nil{}:
      {==}
    case Con{+v, +rest}:
      Equal.cong(D.Rho(), D.Rho(), z => Con{v, z}, cut(rest, D.Rho.length(rest)), rest, cut.all(rest))

def ents.eval(n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +h: Ki.Le(n, D.Rho.length(gs))) -> {D.Ents.eval(kd, ents(n), gs) == cut(gs, n) : D.Rho()}:
  match n:
    case 0n:
      cut.zero(gs)
    case 1n+(+p):
      %Equal.sym(D.Rho(), D.Ents.eval(kd, ents(p), gs), cut(gs, p), ents.eval(p, kd, gs, Ki.le.trans(p, 1n+p, D.Rho.length(gs), Ki.le.up(p, p, Ki.le.refl(p)), h))) : {D.Rho.snoc(_, D.Rho.at(gs, p)) == cut(gs, 1n+p) : D.Rho()}
      cut.next(gs, p, Ki.lt.of(p, D.Rho.length(gs), h))

# the names stand for the values that the block gets
def seq.all(+n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), l: {D.Rho.length(gs) == n : Nat}) -> {D.Ents.eval(kd, D.Ix.list(seq(n), n), gs) == gs : D.Rho()}:
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(seq(n), n), ents(n), seq.list(n)) : {D.Ents.eval(kd, _, gs) == gs : D.Rho()}
  %l : {D.Ents.eval(kd, ents(_), gs) == gs : D.Rho()}
  Equal.trans(D.Rho(), D.Ents.eval(kd, ents(D.Rho.length(gs)), gs), cut(gs, D.Rho.length(gs)), gs, ents.eval(D.Rho.length(gs), kd, gs, Ki.le.refl(D.Rho.length(gs))), cut.all(gs))

# The list of the arguments
# -------------------------

def past(gs: D.Rho(), i: Nat) -> D.Rho():
  List.drop(&2, Maybe<&2, Cd.Val>, gs, i)

def past.zero(gs: D.Rho()) -> {past(gs, 0n) == gs : D.Rho()}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def is_con(gs: D.Rho()) -> Bool:
  match gs:
    case Con{_, _}:
      True{}
    case Nil{}:
      False{}

def head(gs: D.Rho()) -> Maybe<&2, Cd.Val>:
  match gs:
    case Con{v, _}:
      v
    case Nil{}:
      None{}

def rest(gs: D.Rho()) -> D.Rho():
  match gs:
    case Con{_, t}:
      t
    case Nil{}:
      Nil{}

# the name i stands for the first one of the values from i on
def past.at(gs: D.Rho(), i: Nat, -v: Maybe<&2, Cd.Val>, -q: D.Rho(), +e: {past(gs, i) == Con{v, q} : D.Rho()}) -> R.P2({D.Rho.at(gs, i) == v : Maybe<&2, Cd.Val>}, {past(gs, 1n+i) == q : D.Rho()}):
  match gs i:
    case Nil{} +j:
      K.ff(R.P2({D.Rho.at(Nil{}, j) == v : Maybe<&2, Cd.Val>}, {past(Nil{}, 1n+j) == q : D.Rho()}), Equal.cong(D.Rho(), Bool, z => is_con(z), Nil{}, Con{v, q}, e))
    case Con{+w, +t} 0n:
      (Equal.cong(D.Rho(), Maybe<&2, Cd.Val>, z => head(z), Con{w, t}, Con{v, q}, e),
        Equal.trans(D.Rho(), past(t, 0n), t, q, past.zero(t), Equal.cong(D.Rho(), D.Rho(), z => rest(z), Con{w, t}, Con{v, q}, e)))
    case Con{_, +t} 1n+(+j):
      past.at(t, j, v, q, e)

# the list that the block makes is the list of the call
def list.den(ds: List<&2, Bool>, vs: Cd.Val, s: Ta.Same(ds, vs), +kd: List<&2, Cd.Def>, +gs: D.Rho(), +i: Nat, +e: {past(gs, i) == D.Rho.of(vs) : D.Rho()}) ->
  R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)):
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{+d, +ds2} Cd.Val.con{+v, +ys}:
      Ki.p2.use({D.Rho.at(gs, i) == Some{v} : Maybe<&2, Cd.Val>}, {past(gs, 1n+i) == D.Rho.of(ys) : D.Rho()}, R.Is(D.Sym.den(kd, gs, Dr.Args.zip(Con{d, ds2}, Dr.Sym.nams(1n+F.len(ds2), i))), Ta.zip(Con{d, ds2}, Cd.Val.con{v, ys})),
        past.at(gs, i, Some{v}, D.Rho.of(ys), e),
        a => b => Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, D.Sym.den(kd, gs, Dr.Sym.con{Dr.Sym.nam{i}, Dr.Args.zip(ds2, Dr.Sym.nams(F.len(ds2), 1n+i))}), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Ta.zip(ds2, ys)}, {==},
          Sy.con.mk(D.Rho.at(gs, i), D.Sym.den(kd, gs, Dr.Args.zip(ds2, Dr.Sym.nams(F.len(ds2), 1n+i))), v, Ta.zip(ds2, ys), a, list.den(ds2, ys, s, kd, gs, 1n+i, b))))
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd(R.Is(D.Sym.den(kd, gs, Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), i))), Ta.zip(ds, vs)), s)

def same.length(ds: List<&2, Bool>, vs: Cd.Val, s: Ta.Same(ds, vs)) -> {D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}:
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{_, +ds2} Cd.Val.con{_, +ys}:
      Equal.cong(Nat, Nat, z => 1n+z, D.Rho.length(D.Rho.of(ys)), F.len(ds2), same.length(ds2, ys, s))
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd({D.Rho.length(D.Rho.of(vs)) == F.len(ds) : Nat}, s)

def k.length(ds: List<&2, Bool>, vs: Cd.Val, s: Ta.Same(ds, vs)) -> {Vf.Val.length(vs) == F.len(ds) : Nat}:
  match ds vs:
    case Nil{} Cd.Val.nil{}:
      {==}
    case Con{_, +ds2} Cd.Val.con{_, +ys}:
      Equal.cong(Nat, Nat, z => 1n+z, Vf.Val.length(ys), F.len(ds2), k.length(ds2, ys, s))
    case Nil{} Cd.Val.tup{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.lab{_}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.rfl{}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.opq{}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.fun{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.exp{_, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.pap{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Nil{} Cd.Val.con{_, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.tup{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.lab{_}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.rfl{}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.opq{}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.fun{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.exp{_, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.pap{_, _, _}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)
    case Con{_, _} Cd.Val.nil{}:
      Empty.absurd({Vf.Val.length(vs) == F.len(ds) : Nat}, s)

# a list of values of Flow is as long as the one of K
def flow.length(+ds: List<&2, Bool>, +us: Fl.Val, +E: D.Env, +vs: Cd.Val, h: R.Is(D.Val.den(E, us), vs), s: Ta.Same(ds, vs)) -> {Fl.Val.length(us) == F.len(ds) : Nat}:
  Equal.trans(Nat, Fl.Val.length(us), Vf.Val.length(vs), F.len(ds), Equal.sym(Nat, Vf.Val.length(vs), Fl.Val.length(us), Vo.length.same(us, E, vs, h)), k.length(ds, vs, s))

# The place
# ---------

def body(+ds: List<&2, Bool>, c: Cd.Code) -> Dr.Body:
  Dr.Body.go{c, [Dr.Args.zip(ds, Dr.Sym.nams(F.len(ds), 0n))], Nil{}, F.len(ds)}

def table(+ds: List<&2, Bool>) -> Dr.Tab:
  Dr.Tab{seq(F.len(ds)), F.len(ds), F.len(ds)}

# the names of the block stand for its values
def table.eval(+ds: List<&2, Bool>, +vs: Cd.Val, s: Ta.Same(ds, vs), +kd: List<&2, Cd.Def>) -> {D.Tab.eval(kd, table(ds), D.Rho.of(vs)) == D.Rho.of(vs) : D.Rho()}:
  seq.all(F.len(ds), kd, D.Rho.of(vs), same.length(ds, vs, s))

# LEMMA: the first block of the def is where K's call goes
def pos.ok(+ds: List<&2, Bool>, +c: Cd.Code, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs), w: R.True(Ks.Val.are_terms(vs))) ->
  {D.Tpl.pos(Dr.Def.entry(ds, c), E, us, gs) == Some{Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, vs)), gs}}} : Maybe<&2, Cd.Step>}:
  +n = F.len(ds)
  +kd = D.Env.defs(E)
  +z = {Some{Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, vs)), gs}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : {D.Tpl.pos.of(_, D.Fit.terms{}, body(ds, c), Dr.Tab.args(n), kd, us, gs) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Dr.Tab, Dr.Tab.args(n), table(ds), args.tab(n)) : {D.Tpl.pos.of(Some{vs}, D.Fit.terms{}, body(ds, c), _, kd, us, gs) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, Bool.and(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, table(ds), us)), True{},
    K.and.i(D.Vals.fit(D.Fit.terms{}, vs), D.Tab.fits(False{}, table(ds), us), w, seq.fits(n, us, flow.length(ds, us, E, vs, du, s)))) :
      {D.Step.when(_, u => D.Body.pos(body(ds, c), kd, D.Tab.eval(kd, table(ds), D.Rho.of(vs)), gs)) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(D.Rho(), D.Tab.eval(kd, table(ds), D.Rho.of(vs)), D.Rho.of(vs), table.eval(ds, vs, s, kd)) : {D.Body.pos(body(ds, c), kd, _, gs) == z : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, D.Rho.of(vs), [Dr.Args.zip(ds, Dr.Sym.nams(n, 0n))]), Some{Sy.one(Ta.zip(ds, vs))},
    Sy.syms.one(Dr.Args.zip(ds, Dr.Sym.nams(n, 0n)), kd, D.Rho.of(vs), Ta.zip(ds, vs), list.den(ds, vs, s, kd, D.Rho.of(vs), 0n, past.zero(D.Rho.of(vs))))) :
      {D.Step.map(_, xs => Cd.Step.next{Cd.State{c, xs, gs}}) == z : Maybe<&2, Cd.Step>}
  {==}

# the block needs the words of the arguments, each one alone
def words.ok(+ds: List<&2, Bool>, +c: Cd.Code, +E: D.Env, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.Is(D.Val.den(E, us), vs), +s: Ta.Same(ds, vs)) ->
  Ki.Le(D.Tpl.words(Dr.Def.entry(ds, c), E, us, gs), Nat.add(Wo.all(vs), Sp.Frames.words(gs))):
  +n = F.len(ds)
  +kd = D.Env.defs(E)
  +w = Nat.add(Wo.all(vs), Sp.Frames.words(gs))
  +p = D.Ents.eval(kd, D.Ix.list(seq(n), n), D.Rho.of(vs))
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{vs}, du) : Ki.Le(D.Tpl.words.of(_, Fl.Way.run{}, body(ds, c), Dr.Tab.args(n), kd, gs), w)
  %Equal.sym(Dr.Tab, Dr.Tab.args(n), table(ds), args.tab(n)) : Ki.Le(D.Tpl.words.of(Some{vs}, Fl.Way.run{}, body(ds, c), _, kd, gs), w)
  Ki.sig.use(Cd.Val, zs => R.P2(R.Is(D.Syms.den(kd, p, Dr.Ents.first(seq(n), n, 0n, n)), zs), Ki.Le(Wo.all(zs), Wo.all(vs))),
    Ki.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, Dr.Ents.first(seq(n), n, 0n, n)), True{}), Sp.Frames.words(gs)), w),
    Tf.first.zero(seq(n), n, n, n, kd, vs, seq.right(n), Equal.sym(Nat, D.Rho.length(D.Rho.of(vs)), n, same.length(ds, vs, s))),
    zs => q => Ki.p2.use(R.Is(D.Syms.den(kd, p, Dr.Ents.first(seq(n), n, 0n, n)), zs), Ki.Le(Wo.all(zs), Wo.all(vs)), Ki.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, Dr.Ents.first(seq(n), n, 0n, n)), True{}), Sp.Frames.words(gs)), w), q,
      a => b => (%Equal.sym(Maybe<&2, Cd.Val>, D.Syms.den(kd, p, Dr.Ents.first(seq(n), n, 0n, n)), Some{zs}, a) : Ki.Le(Nat.add(D.Maybe.words(_, True{}), Sp.Frames.words(gs)), w);
        Ki.le.plus(Wo.all(zs), Wo.all(vs), Sp.Frames.words(gs), Sp.Frames.words(gs), b, Ki.le.refl(Sp.Frames.words(gs))))))

# LEMMA: a call that stays, on the arguments vs
def calls.ok(+ds: List<&2, Bool>, +c: Cd.Code, +x: R.Cx, +n: Nat, +us: Fl.Val, +vs: Cd.Val, +gs: List<&2, Cd.Frame>, +du: R.Is(D.Val.den(R.Cx.env(x), us), vs), +s: Ta.Same(ds, vs), w: R.True(Ks.Val.are_terms(vs)), l: Ki.Lt(R.Cx.start(x), n),
  +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, vs)), gs}} : Cd.Step}, +m: R.Held(x, n, 2n, R.Hands(Ta.zip(ds, vs), gs))) -> R.Calls(Dr.Def.entry(ds, c), x, us, gs):
  +E = R.Cx.env(x)
  +xs = Ta.zip(ds, vs)
  +f = Sp.Frames.words(gs)
  +h = R.Hands(xs, gs)
  +need = D.Tpl.words(Dr.Def.entry(ds, c), E, us, gs)
  +fst = {Wo.all.zip(ds, vs, s) : Ki.Le(Wo.all(vs), Wo.one(xs))}
  (n, (l, ((Equal.trans(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.entry(ds, c), E, us, gs), Some{Cd.Step.next{Cd.State{c, Sy.one(xs), gs}}}, Some{R.Cx.at(x, n)}, pos.ok(ds, c, E, us, vs, gs, du, s, w),
      Equal.cong(Cd.Step, Maybe<&2, Cd.Step>, z => Some{z}, Cd.Step.next{Cd.State{c, Sy.one(xs), gs}}, R.Cx.at(x, n), Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(xs), gs}}, k0))),
    (Wo.held.by(x, n, 2n, h, 4n, need, m,
        Li.lin([Wo.all(vs), Wo.one(xs), f, need], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, {==},
          (fst, (words.ok(ds, c, E, us, vs, gs, du, s), {==})))),
      (vs, (du, Wo.held.by(x, n, 2n, h, 5n, R.Gives(vs, gs), m,
        Li.lin([Wo.all(vs), Wo.one(xs), f], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.k{5n}}, {==}, (fst, {==}))))))),
    (%Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(xs), gs}}, k0) : R.Held(x, n, 4n, R.Step.size(_));
      Wo.held.by(x, n, 2n, h, 4n, Nat.add(Wo.all(Sy.one(xs)), f), m,
        Li.lin([Wo.all(Sy.one(xs)), Wo.one(xs), f], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.k{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.k{4n}}, {==}, (Wo.all.one(xs), {==})))))))
