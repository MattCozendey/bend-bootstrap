# Prims: what Def.fit says
# ========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ../../../Book/Same/proof.bend as S
import ./call.bend as L
import ./good.bend as G
import ./rn_name.bend as N
import ./rn_term.bend as T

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

# m is right for a def of the name k with the body o, read through r
def OkV(-r: Pm.Ren, -o: Maybe<Bk.Term>, -k: List<&2, Word(8n)>, m: Maybe<&2, Pm.Fit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Pm.Fit{p, us, cs}}:
      K.P2({us == G.us(p) : List<&2, Pm.Prim>}, {T.Mt.ren(r, o) == Some{G.tm(p, Con{Pm.Ren.name(r, k), Pm.Ren.names(r, cs)})} : Maybe<Bk.Term>})

# the defs that m says its def calls are those of its primitive
def Us(m: Maybe<&2, Pm.Fit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Pm.Fit{p, us, _}}:
      {us == G.us(p) : List<&2, Pm.Prim>}

def back.ok(+r: Pm.Ren, +h: N.Ok(r), m: Maybe<&2, Pm.Fit>, -p: Pm.Prim, +b: Bk.Term, +k: List<&2, Word(8n)>, hm: OkR(Pm.Prim.row(p), p, Pm.Term.ren(r, b), Pm.Ren.name(r, k), m)) ->
  OkV(r, Some{b}, k, Pm.Fit.back(Pm.Ren.swap(r), m)):
  match m:
    case None{}:
      Unit{}
    case Some{Pm.Fit{+q, +us, +cs}}:
      (+hp, h2) = hm
      (hu, hb) = h2
      %Equal.sym(Bool, Pm.Ren.ok(r), True{}, h) : OkV(r, Some{b}, k, Pm.Fit.when(_, Pm.Fit{q, us, Pm.Ren.names(r, cs)}))
      ((%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu),
        (%hp : {Some{Pm.Term.ren(r, b)} == Some{G.tm(_, Con{Pm.Ren.name(r, k), Pm.Ren.names(r, Pm.Ren.names(r, cs))})} : Maybe<Bk.Term>};
          %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, cs)), cs, N.names.inv(r, h, cs)) : {Some{Pm.Term.ren(r, b)} == Some{G.tm(p, Con{Pm.Ren.name(r, k), _})} : Maybe<Bk.Term>};
          %Equal.sym(Bk.Term, Pm.Term.ren(r, b), Pm.Pat.term(G.Row.v(Pm.Prim.row(p)), Con{Pm.Ren.name(r, k), cs}, Pg.Program.name.unit()), hb) : {Some{_} == Some{G.tm(p, Con{Pm.Ren.name(r, k), cs})} : Maybe<Bk.Term>};
          {==}))

def us.when(ok: Bool, -q: Pm.Prim, -us: List<&2, Pm.Prim>, -cs: List<&2, List<&2, Word(8n)>>, hu: {us == G.us(q) : List<&2, Pm.Prim>}) -> Us(Pm.Fit.when(ok, Pm.Fit{q, us, cs})):
  match ok:
    case True{}:
      hu
    case False{}:
      Unit{}

def back.us(+r: Pm.Ren, m: Maybe<&2, Pm.Fit>, -p: Pm.Prim, -b: Bk.Term, -k: List<&2, Word(8n)>, hm: OkR(Pm.Prim.row(p), p, b, k, m)) -> Us(Pm.Fit.back(Pm.Ren.swap(r), m)):
  match m:
    case None{}:
      Unit{}
    case Some{Pm.Fit{+q, +us, +cs}}:
      (+hp, h2) = hm
      (hu, hb) = h2
      us.when(Pm.Ren.ok(r), q, us, Pm.Ren.names(r, cs), (%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu))

def guess.ok(+px: List<&2, Word(8n)>, g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term, +h: N.Ok(Pm.Px.ren(px))) -> OkV(Pm.Px.ren(px), Some{b}, k, Pm.Guess.fit(u => Pm.Ren.swap(Pm.Px.ren(px)), g, k, b)):
  match g:
    case None{}:
      Unit{}
    case Some{+p}:
      +r = Pm.Px.ren(px)
      +v = Pm.Term.ren(r, b)
      +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)])
      back.ok(r, h, Pm.Row.fit(Pm.Prim.row(p), p, ns, v), p, b, k, row.ok(Pm.Prim.row(p), p, ns, v, Pm.Ren.name(r, k), join.hd(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)], Pm.Ren.name(r, k), {==})))

def guess.us(+px: List<&2, Word(8n)>, g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term) -> Us(Pm.Guess.fit(u => Pm.Ren.swap(Pm.Px.ren(px)), g, k, b)):
  match g:
    case None{}:
      Unit{}
    case Some{+p}:
      +r = Pm.Px.ren(px)
      +v = Pm.Term.ren(r, b)
      +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)])
      back.us(r, Pm.Row.fit(Pm.Prim.row(p), p, ns, v), p, v, Pm.Ren.name(r, k), row.ok(Pm.Prim.row(p), p, ns, v, Pm.Ren.name(r, k), join.hd(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)], Pm.Ren.name(r, k), {==})))

def fit.ok(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: N.Ok(Pm.Px.ren(px))) -> OkV(Pm.Px.ren(px), L.bod(Sp.Defs.first(d)), k, Pm.Def.fit(px, d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      guess.ok(px, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), k, b, h)

def fit.us(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Us(Pm.Def.fit(px, d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      guess.us(px, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), k, b)
