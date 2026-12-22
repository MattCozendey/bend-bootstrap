# Drive: the plain version of a block starts right
# ================================================
#
# When a number is of another kind than the optimizer took, or a constructor has another
# number of fields, a block goes back to its start, in its plain version. That one gets the
# same values at the same place of K, and has a smaller rank.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./tab_nat.bend as Tn
import ./val_kit.bend as Vk
import ./val_den.bend as Vd
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_rounds.bend as Wr
import ./step_place.bend as Pl

# Its values
# ----------

# the levels from 1 + i on have the values that those from i on have in a list without its
# first value
def levels.shift(n: Nat, +i: Nat, +a: Fl.Val, +b: Fl.Val) -> {Fl.Atom.vals(Fl.Val.con{a, b}, Dr.Levels.of(n, 1n+i)) == Fl.Atom.vals(b, Dr.Levels.of(n, i)) : Maybe<&2, Fl.Val>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Maybe<&2, Fl.Val>, Maybe<&2, Fl.Val>, z => Fl.Atom.vals.con(Fl.Val.at(b, i), z), Fl.Atom.vals(Fl.Val.con{a, b}, Dr.Levels.of(p, 2n+i)), Fl.Atom.vals(b, Dr.Levels.of(p, 1n+i)), levels.shift(p, 1n+i, a, b))

def First(-v: Fl.Val, -vs: Fl.Val) -> Data:
  {Fl.Atom.vals(Fl.Val.append(v, vs), Dr.Levels.of(Fl.Val.length(v), 0n)) == Some{v} : Maybe<&2, Fl.Val>}

def first.con(+a: Fl.Val, +b: Fl.Val, +vs: Fl.Val, h: First(b, vs)) -> First(Fl.Val.con{a, b}, vs):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(Fl.Val.con{a, Fl.Val.append(b, vs)}, Dr.Levels.of(Fl.Val.length(b), 1n)), Fl.Atom.vals(Fl.Val.append(b, vs), Dr.Levels.of(Fl.Val.length(b), 0n)), levels.shift(Fl.Val.length(b), 0n, a, Fl.Val.append(b, vs))) :
    {Fl.Atom.vals.con(Some{a}, _) == Some{Fl.Val.con{a, b}} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(Fl.Val.append(b, vs), Dr.Levels.of(Fl.Val.length(b), 0n)), Some{b}, h) : {Fl.Atom.vals.con(Some{a}, _) == Some{Fl.Val.con{a, b}} : Maybe<&2, Fl.Val>}
  {==}

# the first levels name the values v, with which the block started
def first.vals(v: Fl.Val, +vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, v), ys), +t: R.True(Ks.Val.are_terms(ys))) -> First(v, vs):
  match v:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a, +b}:
      Vk.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @t: R.True(Ks.Val.are_terms(z)) -> First(Fl.Val.con{a, b}, vs), ys, d,
        y => z => i => j => h => first.con(a, b, vs, first.vals(b, vs, E, z, j, Vk.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), h))))(t)
    case Fl.Val.lab{+k}:
      Vd.no.list(First(Fl.Val.lab{k}, vs), Fl.Val.lab{k}, E, ys, d, t, {==})
    case Fl.Val.rfl{}:
      Vd.no.list(First(Fl.Val.rfl{}, vs), Fl.Val.rfl{}, E, ys, d, t, {==})
    case Fl.Val.opq{}:
      Vd.no.list(First(Fl.Val.opq{}, vs), Fl.Val.opq{}, E, ys, d, t, {==})
    case Fl.Val.tup{+q, +a, +b}:
      Vd.no.list(First(Fl.Val.tup{q, a, b}, vs), Fl.Val.tup{q, a, b}, E, ys, d, t, {==})
    case Fl.Val.ctor{+k, +as}:
      Vd.no.list(First(Fl.Val.ctor{k, as}, vs), Fl.Val.ctor{k, as}, E, ys, d, t, {==})
    case Fl.Val.nat{+n}:
      Vd.no.list(First(Fl.Val.nat{n}, vs), Fl.Val.nat{n}, E, ys, d, t, {==})
    case Fl.Val.u32{+n}:
      Vd.no.list(First(Fl.Val.u32{n}, vs), Fl.Val.u32{n}, E, ys, d, t, {==})
    case Fl.Val.word{+n, +w}:
      Vd.no.list(First(Fl.Val.word{n, w}, vs), Fl.Val.word{n, w}, E, ys, d, t, {==})
    case Fl.Val.odd{+k}:
      Vk.no.use(First(Fl.Val.odd{k}, vs), ys, d)
    case Fl.Val.fun{+f, +as}:
      Vd.no.list(First(Fl.Val.fun{f, as}, vs), Fl.Val.fun{f, as}, E, ys, d, t, {==})
    case Fl.Val.exp{+f, +as}:
      Vd.no.list(First(Fl.Val.exp{f, as}, vs), Fl.Val.exp{f, as}, E, ys, d, t, {==})

# Its template
# ------------

def plain.way(w: Fl.Way, b: Dr.Body, -t2: Dr.Tab, -sl: Bool) -> {R.Tpl.way(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl})) == Fl.Way.run{} : Fl.Way}:
  match w b:
    case Fl.Way.frame{} Dr.Body.go{_, _, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.frs{_}:
      {==}
    case Fl.Way.run{} _:
      {==}
    case Fl.Way.fun{_} _:
      {==}
    case Fl.Way.exp{} _:
      {==}

def go.pos(ys: Maybe<&2, Cd.Val>, -c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -n: Nat, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -env: Fl.Val, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.pos.of(ys, D.Fit.terms{}, Dr.Body.go{c, e, fs, n}, t, kd, env, kf) == D.Tpl.pos.of(ys, D.Fit.terms{}, Dr.Body.go{c, e, fs, 0n}, t, kd, env, kf) : Maybe<&2, Cd.Step>}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

# it starts at the same place
def plain.pos(w: Fl.Way, b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) ->
  {D.Tpl.pos(Dr.Tpl{w, b, t2, sl}, E, env, kf) == D.Tpl.pos(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}), E, env, kf) : Maybe<&2, Cd.Step>}:
  match w b:
    case Fl.Way.frame{} Dr.Body.go{+c, +e, +fs, +n}:
      go.pos(D.Val.den(E, env), c, e, fs, n, t2, D.Env.defs(E), env, kf)
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      {==}
    case Fl.Way.frame{} Dr.Body.frs{_}:
      {==}
    case Fl.Way.run{} _:
      {==}
    case Fl.Way.fun{_} _:
      {==}
    case Fl.Way.exp{} _:
      {==}

def first.no(b: Bool, -i: Nat, -rest: List<&2, Dr.Sym>, e: {b == False{} : Bool}, h: {rest == Nil{} : List<&2, Dr.Sym>}) -> {Dr.First.if(b, i, rest) == Nil{} : List<&2, Dr.Sym>}:
  match b:
    case True{}:
      Tk.ft({Con{Dr.Sym.nam{i}, rest} == Nil{} : List<&2, Dr.Sym>}, e)
    case False{}:
      h

def lt.no(j: Nat) -> {Bool.and(Nat.is_le(0n, j), Nat.is_lt(j, 0n)) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

# no names are among the first 0 ones
def first.none(es: List<&2, Dr.Ent>, m: Nat) -> {Dr.Ents.first(es, m, 0n, 0n) == Nil{} : List<&2, Dr.Sym>}:
  match es m:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{Dr.Ent{Some{Fl.Atom.loc{+j}}, _, _, _}, +rest} 1n+(+i):
      first.no(Bool.and(Nat.is_le(0n, j), Nat.is_lt(j, 0n)), i, Dr.Ents.first(rest, i, 0n, 0n), lt.no(j), first.none(rest, i))
    case Con{Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}, +rest} 1n+(+i):
      first.none(rest, i)
    case Con{Dr.Ent{None{}, _, _, _}, +rest} 1n+(+i):
      first.none(rest, i)

def go.words(ys: Maybe<&2, Cd.Val>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +n: Nat, t: Dr.Tab, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>) ->
  Tn.Le(D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.go{c, e, fs, 0n}, t, kd, kf), D.Tpl.words.of(ys, Fl.Way.frame{}, Dr.Body.go{c, e, fs, n}, t, kd, kf)):
  match ys t:
    case None{} _:
      {==}
    case Some{+xs} Dr.Tab{+es, +m, +k}:
      +p = {D.Tab.eval(kd, Dr.Tab{es, m, k}, D.Rho.of(xs)) : D.Rho()}
      +a = D.Maybe.words(D.Syms.den(kd, p, Dr.Ents.first(es, m, 1n, 1n+n)), True{})
      +b = D.Frames.words(D.Frs.den(kd, p, fs, kf))
      %Equal.sym(List<&2, Dr.Sym>, Dr.Ents.first(es, m, 0n, 0n), Nil{}, first.none(es, m)) : Tn.Le(Nat.add(D.Maybe.words(D.Syms.den(kd, p, _), True{}), b), Nat.add(a, b))
      Tn.le.add(0n, a, b, b, Tn.le.zero(a), Tn.le.refl(b))

def le.same(-a: Nat, +b: Nat, e: {a == b : Nat}) -> Tn.Le(a, b):
  %Equal.sym(Nat, a, b, e) : Tn.Le(_, b)
  Tn.le.refl(b)

# only a body go asks which way the values came
def fun.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -f: Cd.Code, -vs: List<&2, Dr.Sym>, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.fun{f, vs}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.fun{f, vs}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def pap.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -k: List<&2, Word(8n)>, -d: Bool, -l: Dr.Sym, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.pap{k, d, l}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.pap{k, d, l}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

def frs.words(ys: Maybe<&2, Cd.Val>, -w: Fl.Way, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -kf: List<&2, Cd.Frame>) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.frs{fs}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.frs{fs}, t, kd, kf) : Nat}:
  match ys:
    case Some{_}:
      {==}
    case None{}:
      {==}

# a function and a thunk count their values as a jump does
def first.way(w: Fl.Way, t: Dr.Tab, -n: Nat, h: {T.Way.is_first(w) == False{} : Bool}) -> {Dr.Tab.first(t, Fl.Way.run{}, n) == Dr.Tab.first(t, w, n) : List<&2, Dr.Sym>}:
  match w t:
    case Fl.Way.run{} _:
      {==}
    case Fl.Way.fun{_} Dr.Tab{_, _, _}:
      {==}
    case Fl.Way.exp{} Dr.Tab{_, _, _}:
      {==}
    case Fl.Way.frame{} +t0:
      Tk.ft({Dr.Tab.first(t0, Fl.Way.run{}, n) == Dr.Tab.first(t0, Fl.Way.frame{}, n) : List<&2, Dr.Sym>}, h)

def go.way(ys: Maybe<&2, Cd.Val>, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +n: Nat, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {T.Way.is_first(w) == False{} : Bool}) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, Dr.Body.go{c, e, fs, n}, t, kd, kf) == D.Tpl.words.of(ys, w, Dr.Body.go{c, e, fs, n}, t, kd, kf) : Nat}:
  match ys:
    case Some{+xs}:
      +p = {D.Tab.eval(kd, t, D.Rho.of(xs)) : D.Rho()}
      Equal.cong(List<&2, Dr.Sym>, Nat, z => Nat.add(D.Maybe.words(D.Syms.den(kd, p, z), True{}), D.Frames.words(D.Frs.den(kd, p, fs, kf))), Dr.Tab.first(t, Fl.Way.run{}, n), Dr.Tab.first(t, w, n), first.way(w, t, n, h))
    case None{}:
      {==}

def body.words(+ys: Maybe<&2, Cd.Val>, +w: Fl.Way, b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, h: {T.Way.is_first(w) == False{} : Bool}) ->
  {D.Tpl.words.of(ys, Fl.Way.run{}, b, t, kd, kf) == D.Tpl.words.of(ys, w, b, t, kd, kf) : Nat}:
  match b:
    case Dr.Body.fun{f, vs}:
      fun.words(ys, w, f, vs, t, kd, kf)
    case Dr.Body.pap{k, d, l}:
      pap.words(ys, w, k, d, l, t, kd, kf)
    case Dr.Body.frs{fs}:
      frs.words(ys, w, fs, t, kd, kf)
    case Dr.Body.go{+c, +e, +fs, +n}:
      go.way(ys, w, c, e, fs, n, t, kd, kf, h)

# it needs at most as many words
def plain.words(w: Fl.Way, b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) ->
  Tn.Le(D.Tpl.words(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}), E, env, kf), D.Tpl.words(Dr.Tpl{w, b, t2, sl}, E, env, kf)):
  match w b:
    case Fl.Way.frame{} Dr.Body.go{+c, +e, +fs, +n}:
      go.words(D.Val.den(E, env), c, e, fs, n, t2, D.Env.defs(E), kf)
    case Fl.Way.frame{} Dr.Body.fun{+f, +vs}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, Dr.Body.fun{f, vs}, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), Fl.Way.frame{}, Dr.Body.fun{f, vs}, t2, D.Env.defs(E), kf),
        fun.words(D.Val.den(E, env), Fl.Way.frame{}, f, vs, t2, D.Env.defs(E), kf))
    case Fl.Way.frame{} Dr.Body.pap{+k, +d, +l}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, Dr.Body.pap{k, d, l}, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), Fl.Way.frame{}, Dr.Body.pap{k, d, l}, t2, D.Env.defs(E), kf),
        pap.words(D.Val.den(E, env), Fl.Way.frame{}, k, d, l, t2, D.Env.defs(E), kf))
    case Fl.Way.frame{} Dr.Body.frs{+fs}:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, Dr.Body.frs{fs}, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), Fl.Way.frame{}, Dr.Body.frs{fs}, t2, D.Env.defs(E), kf),
        frs.words(D.Val.den(E, env), Fl.Way.frame{}, fs, t2, D.Env.defs(E), kf))
    case Fl.Way.run{} +b0:
      Tn.le.refl(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b0, t2, D.Env.defs(E), kf))
    case Fl.Way.fun{+d} +b0:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b0, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), Fl.Way.fun{d}, b0, t2, D.Env.defs(E), kf), body.words(D.Val.den(E, env), Fl.Way.fun{d}, b0, t2, D.Env.defs(E), kf, {==}))
    case Fl.Way.exp{} +b0:
      le.same(D.Tpl.words.of(D.Val.den(E, env), Fl.Way.run{}, b0, t2, D.Env.defs(E), kf), D.Tpl.words.of(D.Val.den(E, env), Fl.Way.exp{}, b0, t2, D.Env.defs(E), kf), body.words(D.Val.den(E, env), Fl.Way.exp{}, b0, t2, D.Env.defs(E), kf, {==}))
