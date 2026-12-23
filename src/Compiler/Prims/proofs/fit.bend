# Prims: what Def.fit says
# ========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./same.bend as S
import ./call.bend as L
import ./good.bend as G

# Names
# -----

def hd(ns: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      None{}
    case Con{n, _}:
      Some{n}

def add.hd.if(same: Bool, +m: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -more: Unit -> List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, h: {Some{m} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {hd(Pm.Names.add.if(same, m, rest, more)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match same:
    case True{}:
      h
    case False{}:
      h

def add.hd(ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, h: {hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {hd(Pm.Names.add(ms, n)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      K.ns2(List<&2, Word(8n)>, k, {Some{n} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Con{+m, +rest}:
      add.hd.if(Sd.Name.is_eq(m, n), m, rest, u => Pm.Names.add(rest, n), k, h)

# the names that a body calls come after the name of the def
def join.hd(ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, h: {hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {hd(Pm.Names.join(ns, ms)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      join.hd(rest, Pm.Names.add(ms, n), k, add.hd(ms, n, k, h))

# The body
# --------

# m is right for a def of the name k with the body b, when it is made from the row r of p
def OkR(-r: Pm.Row, -p: Pm.Prim, -b: Bk.Term, -k: List<&2, Word(8n)>, m: Maybe<&2, Pm.Fit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Pm.Fit{q, us, cs}}:
      K.P2({p == q : Pm.Prim}, K.P2({us == G.Row.us(r) : List<&2, Pm.Prim>}, {b == Pm.Pat.term(G.Row.v(r), Con{k, cs}, Pg.Program.name.unit()) : Bk.Term}))

def if.ok(ok: Bool, -p: Pm.Prim, -us: List<&2, Pm.Prim>, +v: Pm.Pat, ns: List<&2, List<&2, Word(8n)>>, +b: Bk.Term, +k: List<&2, Word(8n)>,
  hk: {hd(ns) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, hb: {Pm.Term.is_eq(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())) == ok : Bool}) -> OkR(Pm.Row{us, v}, p, b, k, Pm.Fit.if(ok, p, us, ns)):
  match ok ns:
    case False{} Nil{}:
      Unit{}
    case False{} Con{_, _}:
      Unit{}
    case True{} Nil{}:
      Unit{}
    case True{} Con{+n, +cs}:
      ({==}, ({==},
        (%K.inj2(List<&2, Word(8n)>, n, k, hk) : {b == Pm.Pat.term(v, Con{_, cs}, Pg.Program.name.unit()) : Bk.Term}; S.term.eq(b, Pm.Pat.term(v, Con{n, cs}, Pg.Program.name.unit()), hb))))

def row.ok(r: Pm.Row, -p: Pm.Prim, +ns: List<&2, List<&2, Word(8n)>>, +b: Bk.Term, +k: List<&2, Word(8n)>, hk: {hd(ns) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> OkR(r, p, b, k, Pm.Row.fit(r, p, ns, b)):
  match r:
    case Pm.Row{+us, +v}:
      if.ok(Pm.Term.is_eq(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())), p, us, v, ns, b, k, hk, {==})

# m is right for a def of the name k with the body o
def Ok(-o: Maybe<Bk.Term>, -k: List<&2, Word(8n)>, m: Maybe<&2, Pm.Fit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Pm.Fit{p, us, cs}}:
      K.P2({us == G.us(p) : List<&2, Pm.Prim>}, {o == Some{G.tm(p, Con{k, cs})} : Maybe<Bk.Term>})

def ok.at(-p: Pm.Prim, -q: Pm.Prim, -us: List<&2, Pm.Prim>, -cs: List<&2, List<&2, Word(8n)>>, +b: Bk.Term, -k: List<&2, Word(8n)>,
  +hp: {p == q : Pm.Prim}, hu: {us == G.us(p) : List<&2, Pm.Prim>}, hb: {b == G.tm(p, Con{k, cs}) : Bk.Term}) -> Ok(Some{b}, k, Some{Pm.Fit{q, us, cs}}):
  ((%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu),
    (%hp : {Some{b} == Some{G.tm(_, Con{k, cs})} : Maybe<Bk.Term>}; %hb : {Some{b} == Some{_} : Maybe<Bk.Term>}; {==}))

def ok.of(m: Maybe<&2, Pm.Fit>, -p: Pm.Prim, +b: Bk.Term, -k: List<&2, Word(8n)>, h: OkR(Pm.Prim.row(p), p, b, k, m)) -> Ok(Some{b}, k, m):
  match m:
    case None{}:
      Unit{}
    case Some{Pm.Fit{+q, +us, +cs}}:
      (hp, h2) = h
      (hu, hb) = h2
      ok.at(p, q, us, cs, b, k, hp, hu, hb)

def guess.ok(g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term) -> Ok(Some{b}, k, Pm.Guess.fit(g, k, b)):
  match g:
    case None{}:
      Unit{}
    case Some{+p}:
      +ns = Pm.Names.join(Pm.Term.names(b, Nil{}), [k])
      ok.of(Pm.Row.fit(Pm.Prim.row(p), p, ns, b), p, b, k, row.ok(Pm.Prim.row(p), p, ns, b, k, join.hd(Pm.Term.names(b, Nil{}), [k], k, {==})))

def fit.ok(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Ok(L.bod(Sp.Defs.first(d)), k, Pm.Def.fit(d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      guess.ok(Pm.Prim.guess(Pm.Prim.named(k), b), k, b)
