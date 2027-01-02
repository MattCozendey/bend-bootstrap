# Prims: what Def.fit says
# ========================

import Base
import ../../../Book/Same/proof.bend as Smp
import ../../../Book/Same/impl.bend as Smi
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./same.bend as S
import ./call.bend as L
import ./good.bend as G
import ./rn_name.bend as N
import ./rn_term.bend as T
import ../../../Shared/proofs/split.bend as By

# Names
# -----

def hd(ns: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      None{}
    case Con{n, _}:
      Some{n}

def add.hd(ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, +h: {hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {hd(Pm.Names.add(ms, n)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      K.ns2(List<&2, Word(8n)>, k, {Some{n} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h)
    case Con{+m, +rest}:
      By.bool(Sd.Name.is_eq(m, n), same => {hd(Pm.Names.add.if(same, m, rest, u => Pm.Names.add(rest, n))) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, h, h)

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

def row.ok(r: Pm.Row, -p: Pm.Prim, +ns: List<&2, List<&2, Word(8n)>>, +b: Bk.Term, +k: List<&2, Word(8n)>, hk: {hd(ns) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> OkR(r, p, b, k, Pm.Row.fit(r, p, ns, b)):
  match r:
    case Pm.Row{+us, +v}:
      {\{False: \{Nil: hk2 => hb2 => Unit{}; \{Con: _ => _ => hk2 => hb2 => Unit{}; \{}}}; \{True: \{Nil: hk2 => hb2 => Unit{}; \{Con: +n => +cs => hk2 => hb2 => ({==}, ({==}, (%K.inj2(List<&2, Word(8n)>, n, k, hk2) : {b == Pm.Pat.term(v, Con{_, cs}, Pg.Program.name.unit()) : Bk.Term}; Smp.term.eq(b, Pm.Pat.term(v, Con{n, cs}, Pg.Program.name.unit()), hb2)))); \{}}}; \{}}} : @ok2: Bool -> @ns2: List<&2, List<&2, Word(8n)>> -> @hk2: {hd(ns2) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} -> @hb2: {Smi.Term.same(b, Pm.Pat.term(v, ns2, Pg.Program.name.unit())) == ok2 : Bool} -> OkR(Pm.Row{us, v}, p, b, k, Pm.Fit.if(ok2, p, us, ns2))}(Smi.Term.same(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())), ns, hk, {==})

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

def fit.ok(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: N.Ok(Pm.Px.ren(px))) -> OkV(Pm.Px.ren(px), L.bod(Sp.Defs.first(d)), k, Pm.Def.fit(px, d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      By.maybe(Pm.Prim, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), g => OkV(Pm.Px.ren(px), Some{b}, k, Pm.Guess.fit(px, g, k, b)), Unit{}, +p => (+r = Pm.Px.ren(px); +v = Pm.Term.ren(r, b); +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)]); {\{None: hm2 => Unit{}; \{Some: \{Pm.Fit: +q => +us => +cs => \{Tuple: +hp => \{Tuple: hu => hb => (%Equal.sym(Bool, Pm.Ren.ok(r), True{}, h) : OkV(r, Some{b}, k, Pm.Fit.when(_, Pm.Fit{q, us, Pm.Ren.names(r, cs)})); ((%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu), (%hp : {Some{Pm.Term.ren(r, b)} == Some{G.tm(_, Con{Pm.Ren.name(r, k), Pm.Ren.names(r, Pm.Ren.names(r, cs))})} : Maybe<Bk.Term>}; %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, cs)), cs, N.names.inv(r, h, cs)) : {Some{Pm.Term.ren(r, b)} == Some{G.tm(p, Con{Pm.Ren.name(r, k), _})} : Maybe<Bk.Term>}; %Equal.sym(Bk.Term, Pm.Term.ren(r, b), Pm.Pat.term(G.Row.v(Pm.Prim.row(p)), Con{Pm.Ren.name(r, k), cs}, Pg.Program.name.unit()), hb) : {Some{_} == Some{G.tm(p, Con{Pm.Ren.name(r, k), cs})} : Maybe<Bk.Term>}; {==}))); \{}}; \{}}; \{}}; \{}}} : @m2: Maybe<&2, Pm.Fit> -> @hm2: OkR(Pm.Prim.row(p), p, Pm.Term.ren(r, b), Pm.Ren.name(r, k), m2) -> OkV(r, Some{b}, k, Pm.Fit.back(r, m2))}(Pm.Row.fit(Pm.Prim.row(p), p, ns, v), row.ok(Pm.Prim.row(p), p, ns, v, Pm.Ren.name(r, k), join.hd(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)], Pm.Ren.name(r, k), {==})))))

def fit.us(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Us(Pm.Def.fit(px, d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      By.maybe(Pm.Prim, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), g => Us(Pm.Guess.fit(px, g, k, b)), Unit{}, +p => (+r = Pm.Px.ren(px); +v = Pm.Term.ren(r, b); +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)]); {\{None: hm2 => Unit{}; \{Some: \{Pm.Fit: +q => +us => +cs => \{Tuple: +hp => \{Tuple: hu => hb => By.bool(Pm.Ren.ok(r), ok => Us(Pm.Fit.when(ok, Pm.Fit{q, us, Pm.Ren.names(r, cs)})), (%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu), Unit{}); \{}}; \{}}; \{}}; \{}}} : @m2: Maybe<&2, Pm.Fit> -> @hm2: OkR(Pm.Prim.row(p), p, v, Pm.Ren.name(r, k), m2) -> Us(Pm.Fit.back(r, m2))}(Pm.Row.fit(Pm.Prim.row(p), p, ns, v), row.ok(Pm.Prim.row(p), p, ns, v, Pm.Ren.name(r, k), join.hd(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)], Pm.Ren.name(r, k), {==})))))
