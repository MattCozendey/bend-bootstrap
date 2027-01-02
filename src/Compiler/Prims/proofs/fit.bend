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
import ../../../Shared/proofs/kit.bend as K1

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
      K1.P2({p == q : Pm.Prim}, K1.P2({us == G.Row.us(r) : List<&2, Pm.Prim>}, {b == Pm.Pat.term(G.Row.v(r), Con{k, cs}, Pg.Program.name.unit()) : Bk.Term}))

def row.ok(r: Pm.Row, -p: Pm.Prim, +ns: List<&2, List<&2, Word(8n)>>, +b: Bk.Term, +k: List<&2, Word(8n)>, hk: {hd(ns) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> OkR(r, p, b, k, Pm.Row.fit(r, p, ns, b)):
  match r:
    case Pm.Row{+us, +v}:
      +t1 = Pg.Program.name.unit()
      {\{False: \{Nil: hk2 => hb2 => Unit{}; \{Con: _ => _ => hk2 => hb2 => Unit{}; \{}}}; \{True: \{Nil: hk2 => hb2 => Unit{}; \{Con: +n => +cs => hk2 => hb2 => ({==}, ({==}, (%K1.some.inj(List<&2, Word(8n)>, n, k, hk2) : {b == Pm.Pat.term(v, Con{_, cs}, t1) : Bk.Term}; Smp.term.eq(b, Pm.Pat.term(v, Con{n, cs}, t1), hb2)))); \{}}}; \{}}} : @ok2: Bool -> @ns2: List<&2, List<&2, Word(8n)>> -> @hk2: {hd(ns2) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} -> @hb2: {Smi.Term.same(b, Pm.Pat.term(v, ns2, t1)) == ok2 : Bool} -> OkR(Pm.Row{us, v}, p, b, k, Pm.Fit.if(ok2, p, us, ns2))}(Smi.Term.same(b, Pm.Pat.term(v, ns, t1)), ns, hk, {==})

# m is right for a def of the name k with the body o, read through r
def OkV(-r: Pm.Ren, -o: Maybe<Bk.Term>, -k: List<&2, Word(8n)>, m: Maybe<&2, Pm.Fit>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Pm.Fit{p, us, cs}}:
      K1.P2({us == G.us(p) : List<&2, Pm.Prim>}, {T.Mt.ren(r, o) == Some{G.tm(p, Con{Pm.Ren.name(r, k), Pm.Ren.names(r, cs)})} : Maybe<Bk.Term>})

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
      By.maybe(Pm.Prim, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), g => OkV(Pm.Px.ren(px), Some{b}, k, Pm.Guess.fit(px, g, k, b)), Unit{}, +p => (+r = Pm.Px.ren(px); +t2 = Pm.Term.ren(r, b); +t1 = Pm.Ren.name(r, k); +v = t2; +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [t1]); {\{None: hm2 => Unit{}; \{Some: \{Pm.Fit: q => +us => +cs => \{Tuple: +hp => \{Tuple: hu => hb => (%Equal.sym(Bool, Pm.Ren.ok(r), True{}, h) : OkV(r, Some{b}, k, Pm.Fit.when(_, Pm.Fit{q, us, Pm.Ren.names(r, cs)})); ((%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu), (%hp : {Some{t2} == Some{G.tm(_, Con{t1, Pm.Ren.names(r, Pm.Ren.names(r, cs))})} : Maybe<Bk.Term>}; %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, cs)), cs, N.names.inv(r, h, cs)) : {Some{t2} == Some{G.tm(p, Con{t1, _})} : Maybe<Bk.Term>}; %Equal.sym(Bk.Term, t2, Pm.Pat.term(G.Row.v(Pm.Prim.row(p)), Con{t1, cs}, Pg.Program.name.unit()), hb) : {Some{_} == Some{G.tm(p, Con{t1, cs})} : Maybe<Bk.Term>}; {==}))); \{}}; \{}}; \{}}; \{}}} : @m2: Maybe<&2, Pm.Fit> -> @hm2: OkR(Pm.Prim.row(p), p, t2, t1, m2) -> OkV(r, Some{b}, k, Pm.Fit.back(r, m2))}(Pm.Row.fit(Pm.Prim.row(p), p, ns, v), row.ok(Pm.Prim.row(p), p, ns, v, t1, join.hd(Pm.Term.names(v, Nil{}), [t1], t1, {==})))))

def fit.us(+px: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Us(Pm.Def.fit(px, d, k)):
  match d:
    case None{}:
      Unit{}
    case Some{Bk.Def{_, _, +b, _}}:
      By.maybe(Pm.Prim, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, k)), b), g => Us(Pm.Guess.fit(px, g, k, b)), Unit{}, +p => (+r = Pm.Px.ren(px); +t1 = Pm.Ren.name(r, k); +v = Pm.Term.ren(r, b); +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [t1]); {\{None: hm2 => Unit{}; \{Some: \{Pm.Fit: q => +us => cs => \{Tuple: hp => \{Tuple: hu => hb => By.bool(Pm.Ren.ok(r), ok => Us(Pm.Fit.when(ok, Pm.Fit{q, us, Pm.Ren.names(r, cs)})), (%hp : {us == G.us(_) : List<&2, Pm.Prim>}; hu), Unit{}); \{}}; \{}}; \{}}; \{}}} : @m2: Maybe<&2, Pm.Fit> -> @hm2: OkR(Pm.Prim.row(p), p, v, t1, m2) -> Us(Pm.Fit.back(r, m2))}(Pm.Row.fit(Pm.Prim.row(p), p, ns, v), row.ok(Pm.Prim.row(p), p, ns, v, t1, join.hd(Pm.Term.names(v, Nil{}), [t1], t1, {==})))))
