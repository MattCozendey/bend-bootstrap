# Naive: what the compiler and the machine find of a def
# ======================================================
#
# The signature of a name, and the code of a name, are those of the first def
# of that name.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Wasm/proofs/run_names.bend as Rn
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes4.bend as L
import ./ghost.bend as Gh

# Tries
# -----

def Tr(-V: Data) -> Data:
  Nm.Trie<V>

def down.empty(n: Nat, w: Word(n), -V: Data) -> {Nm.Trie.down(V, n, w, Nm.Trie.empty{}) == Nm.Trie.empty{} : Nm.Trie<V>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{True{}, u}:
          {==}
        case WCon{False{}, u}:
          {==}

def down.zero(w: Word(0n), -V: Data, t: Nm.Trie<V>) -> {Nm.Trie.down(V, 0n, w, t) == t : Nm.Trie<V>}:
  match w t:
    case WNil{} Nm.Trie.empty{}:
      {==}
    case WNil{} Nm.Trie.node{_, _, _}:
      {==}

def down.lo(p: Nat, +u: Word(p), -V: Data, t: Nm.Trie<V>) -> {Nm.Trie.down(V, p, u, Nm.Trie.lo(V, t)) == Nm.Trie.down(V, 1n+p, WCon{False{}, u}, t) : Nm.Trie<V>}:
  match t:
    case Nm.Trie.empty{}:
      down.empty(p, u, V)
    case Nm.Trie.node{_, _, _}:
      {==}

def down.hi(p: Nat, +u: Word(p), -V: Data, t: Nm.Trie<V>) -> {Nm.Trie.down(V, p, u, Nm.Trie.hi(V, t)) == Nm.Trie.down(V, 1n+p, WCon{True{}, u}, t) : Nm.Trie<V>}:
  match t:
    case Nm.Trie.empty{}:
      down.empty(p, u, V)
    case Nm.Trie.node{_, _, _}:
      {==}

# the same bits lead to the new trie
def graft.same(n: Nat, w: Word(n), -V: Data, -t: Nm.Trie<V>, +s: Nm.Trie<V>) -> {Nm.Trie.down(V, n, w, Nm.Trie.graft(V, n, w, t, s)) == s : Nm.Trie<V>}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          down.zero(WNil{}, V, s)
    case 1n+p:
      match w:
        case WCon{b, +u}:
          match b:
            case False{}:
              graft.same(p, u, V, Nm.Trie.lo(V, t), s)
            case True{}:
              graft.same(p, u, V, Nm.Trie.hi(V, t), s)

# two words are the same, or the bits of the one do not see a change at the other
type WD<-V: Data, -n: Nat, -w: Word(n), -u: Word(n), -t: Nm.Trie<V>, -s: Nm.Trie<V>> is Data:
  WD.same{e: {w == u : Word(n)}}
  WD.diff{e: {Nm.Trie.down(V, n, u, Nm.Trie.graft(V, n, w, t, s)) == Nm.Trie.down(V, n, u, t) : Nm.Trie<V>}}

def wd.f(-V: Data, -p: Nat, -w: Word(p), -u: Word(p), t: Nm.Trie<V>, -s: Nm.Trie<V>, r: WD<V, p, w, u, Nm.Trie.lo(V, t), s>, g: {Nm.Trie.down(V, p, u, Nm.Trie.lo(V, t)) == Nm.Trie.down(V, 1n+p, WCon{False{}, u}, t) : Nm.Trie<V>}) ->
  WD<V, 1n+p, WCon{False{}, w}, WCon{False{}, u}, t, s>:
  match r:
    case WD.same{e}:
      WD.same{(%e : {WCon{False{}, w} == WCon{False{}, _} : Word(1n+p)}; {==})}
    case WD.diff{e}:
      WD.diff{Equal.trans(Nm.Trie<V>, Nm.Trie.down(V, p, u, Nm.Trie.graft(V, p, w, Nm.Trie.lo(V, t), s)), Nm.Trie.down(V, p, u, Nm.Trie.lo(V, t)), Nm.Trie.down(V, 1n+p, WCon{False{}, u}, t), e, g)}

def wd.t(-V: Data, -p: Nat, -w: Word(p), -u: Word(p), t: Nm.Trie<V>, -s: Nm.Trie<V>, r: WD<V, p, w, u, Nm.Trie.hi(V, t), s>, g: {Nm.Trie.down(V, p, u, Nm.Trie.hi(V, t)) == Nm.Trie.down(V, 1n+p, WCon{True{}, u}, t) : Nm.Trie<V>}) ->
  WD<V, 1n+p, WCon{True{}, w}, WCon{True{}, u}, t, s>:
  match r:
    case WD.same{e}:
      WD.same{(%e : {WCon{True{}, w} == WCon{True{}, _} : Word(1n+p)}; {==})}
    case WD.diff{e}:
      WD.diff{Equal.trans(Nm.Trie<V>, Nm.Trie.down(V, p, u, Nm.Trie.graft(V, p, w, Nm.Trie.hi(V, t), s)), Nm.Trie.down(V, p, u, Nm.Trie.hi(V, t)), Nm.Trie.down(V, 1n+p, WCon{True{}, u}, t), e, g)}

def wd(n: Nat, w: Word(n), u: Word(n), -V: Data, +t: Nm.Trie<V>, -s: Nm.Trie<V>) -> WD<V, n, w, u, t, s>:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          WD.same{{==}}
    case 1n++p:
      match w u:
        case WCon{False{}, +w2} WCon{False{}, +u2}:
          wd.f(V, p, w2, u2, t, s, wd(p, w2, u2, V, Nm.Trie.lo(V, t), s), down.lo(p, u2, V, t))
        case WCon{True{}, +w2} WCon{True{}, +u2}:
          wd.t(V, p, w2, u2, t, s, wd(p, w2, u2, V, Nm.Trie.hi(V, t), s), down.hi(p, u2, V, t))
        case WCon{False{}, +w2} WCon{True{}, +u2}:
          WD.diff{down.hi(p, u2, V, t)}
        case WCon{True{}, +w2} WCon{False{}, +u2}:
          WD.diff{down.lo(p, u2, V, t)}

# the value that was set is found
def get.same(k: List<&2, Word(8n)>, -V: Data, +v: Maybe<&2, V>, +t: Nm.Trie<V>) -> {Nm.Trie.get(V, k, Nm.Trie.set(V, k, v, t)) == v : Maybe<&2, V>}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Nm.Trie<V>, Nm.Trie.down(V, 8n, b, Nm.Trie.graft(V, 8n, b, t, Nm.Trie.set(V, rest, v, Nm.Trie.down(V, 8n, b, t)))), Nm.Trie.set(V, rest, v, Nm.Trie.down(V, 8n, b, t)),
          graft.same(8n, b, V, t, Nm.Trie.set(V, rest, v, Nm.Trie.down(V, 8n, b, t)))) :
        {Nm.Trie.get(V, rest, _) == v : Maybe<&2, V>}
      get.same(rest, V, v, Nm.Trie.down(V, 8n, b, t))

# two names are the same, or the one does not see a change at the other
type LD<-V: Data, -k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -v: Maybe<&2, V>, -t: Nm.Trie<V>> is Data:
  LD.same{e: {k == j : List<&2, Word(8n)>}}
  LD.diff{e: {Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>}}

def value.graft(a: Word(8n), -V: Data, -t: Nm.Trie<V>, -s: Nm.Trie<V>) -> {Nm.Trie.value(V, Nm.Trie.graft(V, 8n, a, t, s)) == Nm.Trie.value(V, t) : Maybe<&2, V>}:
  match a:
    case WCon{True{}, _}:
      {==}
    case WCon{False{}, _}:
      {==}

def down.node(b: Word(8n), -V: Data, -v: Maybe<&2, V>, t: Nm.Trie<V>) -> {Nm.Trie.down(V, 8n, b, Nm.Trie.node{v, Nm.Trie.lo(V, t), Nm.Trie.hi(V, t)}) == Nm.Trie.down(V, 8n, b, t) : Nm.Trie<V>}:
  match b:
    case WCon{True{}, +u}:
      down.hi(7n, u, V, t)
    case WCon{False{}, +u}:
      down.lo(7n, u, V, t)

def ld.con(-V: Data, +b: Word(8n), +r2: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>,
  h: LD<V, r, r2, v, Nm.Trie.down(V, 8n, b, t)>) -> LD<V, Con{b, r}, Con{b, r2}, v, t>:
  match h:
    case LD.same{e}:
      LD.same{(%e : {Con{b, r} == Con{b, _} : List<&2, Word(8n)>}; {==})}
    case LD.diff{e}:
      LD.diff{(%Equal.sym(Nm.Trie<V>, Nm.Trie.down(V, 8n, b, Nm.Trie.graft(V, 8n, b, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t)))), Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t)),
            graft.same(8n, b, V, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t)))) :
          {Nm.Trie.get(V, r2, _) == Nm.Trie.get(V, r2, Nm.Trie.down(V, 8n, b, t)) : Maybe<&2, V>}; e
          : {Nm.Trie.get(V, Con{b, r2}, Nm.Trie.set(V, Con{b, r}, v, t)) == Nm.Trie.get(V, Con{b, r2}, t) : Maybe<&2, V>})}

def ld.of(-V: Data, +b: Word(8n), +c: Word(8n), +r: List<&2, Word(8n)>, +r2: List<&2, Word(8n)>, +v: Maybe<&2, V>, +t: Nm.Trie<V>,
  w: WD<V, 8n, b, c, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t))>, h: LD<V, r, r2, v, Nm.Trie.down(V, 8n, b, t)>) -> LD<V, Con{b, r}, Con{c, r2}, v, t>:
  match w:
    case WD.same{e}:
      %e : LD<V, Con{b, r}, Con{_, r2}, v, t>
      ld.con(V, b, r2, r, v, t, h)
    case WD.diff{e}:
      LD.diff{Equal.cong(Nm.Trie<V>, Maybe<&2, V>, z => Nm.Trie.get(V, r2, z), Nm.Trie.down(V, 8n, c, Nm.Trie.graft(V, 8n, b, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t)))), Nm.Trie.down(V, 8n, c, t), e)}

def ld(k: List<&2, Word(8n)>, j: List<&2, Word(8n)>, -V: Data, +v: Maybe<&2, V>, +t: Nm.Trie<V>) -> LD<V, k, j, v, t>:
  match k j:
    case Nil{} Nil{}:
      LD.same{{==}}
    case Nil{} Con{+c, +r2}:
      LD.diff{Equal.cong(Nm.Trie<V>, Maybe<&2, V>, z => Nm.Trie.get(V, r2, z), Nm.Trie.down(V, 8n, c, Nm.Trie.node{v, Nm.Trie.lo(V, t), Nm.Trie.hi(V, t)}), Nm.Trie.down(V, 8n, c, t), down.node(c, V, v, t))}
    case Con{+b, +r} Nil{}:
      LD.diff{value.graft(b, V, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t)))}
    case Con{+b, +r} Con{+c, +r2}:
      ld.of(V, b, c, r, r2, v, t, wd(8n, b, c, V, t, Nm.Trie.set(V, r, v, Nm.Trie.down(V, 8n, b, t))), ld(r, r2, V, v, Nm.Trie.down(V, 8n, b, t)))

def get.diff(-V: Data, +k: List<&2, Word(8n)>, -j: List<&2, Word(8n)>, -v: Maybe<&2, V>, -t: Nm.Trie<V>, h: LD<V, k, j, v, t>, n: {Sd.Name.is_eq(k, j) == False{} : Bool}) ->
  {Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>}:
  match h:
    case LD.same{e}:
      K.ft({Nm.Trie.get(V, j, Nm.Trie.set(V, k, v, t)) == Nm.Trie.get(V, j, t) : Maybe<&2, V>},
        Equal.trans(Bool, True{}, Sd.Name.is_eq(k, k), False{}, Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Rn.name.refl(k)),
          (%Equal.sym(List<&2, Word(8n)>, k, j, e) : {Sd.Name.is_eq(k, _) == False{} : Bool}; n : {Sd.Name.is_eq(k, k) == False{} : Bool})))
    case LD.diff{e}:
      e

# Signatures
# ----------

def sgm(m: Maybe<Bk.Term>) -> Maybe<&2, Nv.Sig>:
  match m:
    case Some{+v}:
      Some{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))}
    case None{}:
      None{}

def sig.get.go(b: Bool, +n: List<&2, Word(8n)>, -T: Bk.Term, +v: Bk.Term, -o: Bool, +k: List<&2, Word(8n)>, +t: Nm.Trie<Nv.Sig>, r: Maybe<Bk.Def>,
  +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Nm.Trie.get(Nv.Sig, k, t) == sgm(Gh.bod(r)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, n, Some{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))}, t)) == sgm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r))) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      +g = {Some{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}
      %Rn.name.eq(n, k, e) : {Nm.Trie.get(Nv.Sig, _, Nm.Trie.set(Nv.Sig, n, g, t)) == g : Maybe<&2, Nv.Sig>}
      get.same(n, Nv.Sig, g, t)
    case False{}:
      +g = {Some{Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v))} : Maybe<&2, Nv.Sig>}
      Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nm.Trie.set(Nv.Sig, n, g, t)), Nm.Trie.get(Nv.Sig, k, t), sgm(Gh.bod(r)),
        get.diff(Nv.Sig, n, k, g, t, ld(n, k, Nv.Sig, g, t), e), h)

def get.empty(k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Nm.Trie.empty{}) == None{} : Maybe<&2, Nv.Sig>}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      %Equal.sym(Nm.Trie<Nv.Sig>, Nm.Trie.down(Nv.Sig, 8n, b, Nm.Trie.empty{}), Nm.Trie.empty{}, down.empty(8n, b, Nv.Sig)) : {Nm.Trie.get(Nv.Sig, rest, _) == None{} : Maybe<&2, Nv.Sig>}
      get.empty(rest)

# the signature of k is that of its body
def sig.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) == sgm(Gh.bod(El.Book.get(ds, k))) : Maybe<&2, Nv.Sig>}:
  match ds:
    case Nil{}:
      get.empty(k)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      sig.get.go(Sd.Name.is_eq(n, k), n, T, v, o, k, Nv.Sigs.of(rest), El.Book.get(rest, k), {==}, sig.get(rest, k))

# Codes of defs
# -------------

def dfm(m: Maybe<Bk.Term>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> Maybe<&2, Cd.Def>:
  match m:
    case Some{+v}:
      Some{Nv.Def.code.of(Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)), sg, k, v)}
    case None{}:
      None{}

def is_at.of(g: Nv.Sig, -sg: Nm.Trie<Nv.Sig>, +n: List<&2, Word(8n)>, -v: Bk.Term, -k: List<&2, Word(8n)>, -b: Bool, e: {Sd.Name.is_eq(n, k) == b : Bool}) ->
  {Cd.Def.is_at(Nv.Def.code.of(g, sg, n, v), k, 0n) == Bool.and(b, True{}) : Bool}:
  match g:
    case Nv.Sig.fun{_}:
      %e : {Cd.Def.is_at(Nv.Def.code.of(Nv.Sig.fun{0n}, sg, n, v), k, 0n) == Bool.and(_, True{}) : Bool}
      {==}
    case Nv.Sig.run{}:
      %e : {Cd.Def.is_at(Nv.Def.code.of(Nv.Sig.run{}, sg, n, v), k, 0n) == Bool.and(_, True{}) : Bool}
      {==}

def find.end(b: Bool, +g: Nv.Sig, +n: List<&2, Word(8n)>, -T: Bk.Term, +v: Bk.Term, -o: Bool, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, r: Maybe<Bk.Def>, -rest: List<&2, Cd.Def>,
  eg: {Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)) == g : Nv.Sig}, +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Cd.Def.find(rest, k, 0n) == dfm(Gh.bod(r), sg, k) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(Bool.and(b, True{}), Nv.Def.code.of(g, sg, n, v), u => Cd.Def.find(rest, k, 0n)) == dfm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r)), sg, k) : Maybe<&2, Cd.Def>}:
  match b:
    case True{}:
      %Rn.name.eq(n, k, e) : {Some{Nv.Def.code.of(g, sg, n, v)} == Some{Nv.Def.code.of(Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)), sg, _, v)} : Maybe<&2, Cd.Def>}
      %eg : {Some{Nv.Def.code.of(_, sg, n, v)} == Some{Nv.Def.code.of(Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)), sg, n, v)} : Maybe<&2, Cd.Def>}
      {==}
    case False{}:
      h

def find.go(b: Bool, +g: Nv.Sig, +n: List<&2, Word(8n)>, -T: Bk.Term, +v: Bk.Term, -o: Bool, +k: List<&2, Word(8n)>, +sg: Nm.Trie<Nv.Sig>, r: Maybe<Bk.Def>, -rest: List<&2, Cd.Def>,
  eg: {Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)) == g : Nv.Sig}, +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Cd.Def.find(rest, k, 0n) == dfm(Gh.bod(r), sg, k) : Maybe<&2, Cd.Def>}) ->
  {Cd.Def.find.if(Cd.Def.is_at(Nv.Def.code.of(g, sg, n, v), k, 0n), Nv.Def.code.of(g, sg, n, v), u => Cd.Def.find(rest, k, 0n)) == dfm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r)), sg, k) : Maybe<&2, Cd.Def>}:
  %Equal.sym(Bool, Cd.Def.is_at(Nv.Def.code.of(g, sg, n, v), k, 0n), Bool.and(b, True{}), is_at.of(g, sg, n, v, k, b, e)) :
    {Cd.Def.find.if(_, Nv.Def.code.of(g, sg, n, v), u => Cd.Def.find(rest, k, 0n)) == dfm(Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v, o}, r)), sg, k) : Maybe<&2, Cd.Def>}
  find.end(b, g, n, T, v, o, k, sg, r, rest, eg, e, h)

# the code of k is that of its body
def find.code(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>) -> {Cd.Def.find(Nv.Book.code.go(ds, sg), k, 0n) == dfm(Gh.bod(El.Book.get(ds, k)), sg, k) : Maybe<&2, Cd.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      find.go(Sd.Name.is_eq(n, k), Nv.Sig.of(El.Term.takes(v), Nv.Term.arity(v)), n, T, v, o, k, sg, El.Book.get(rest, k), Nv.Book.code.go(rest, sg), {==}, {==}, find.code(rest, sg, k))

# A function and a code to run
# ----------------------------

def glo.end(n: Maybe<&2, Nat>, -sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, -v: Bk.Term) ->
  {Cd.Val.glo(Some{Nv.Def.code.of(Nv.Sig.of(True{}, n), sg, k, v)}) ==
    Some{Cd.Val.fun{Nv.Term.is_dead_fun(v), Cd.Code.mark{k, Gh.rest.of(Nv.Sig.of(True{}, n)), Nv.Fun.code(Nv.Term.is_dead_fun(v), Nv.Out.code(Nv.Term.out(sg, v, Nil{}, True{}, None{}, L.arg0())))}, P.en1(Cd.Val.nil{})}} : Maybe<&2, Cd.Val>}:
  match n:
    case Some{1n+m}:
      {==}
    case Some{0n}:
      {==}
    case None{}:
      {==}

def glo.fun(n: Maybe<&2, Nat>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Nv.Term.arity(v) == n : Maybe<&2, Nat>}) ->
  {Cd.Val.glo(Some{Nv.Def.code.of(Nv.Sig.of(True{}, Nv.Term.arity(v)), sg, k, v)}) == Some{Gh.val(sg, Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}:
  +dead = Nv.Term.is_dead_fun(v)
  +c = Nv.Fun.code(dead, Nv.Out.code(Nv.Term.out(sg, v, Nil{}, True{}, None{}, L.arg0())))
  %Equal.sym(Maybe<&2, Nat>, Nv.Term.arity(v), n, e) :
    {Cd.Val.glo(Some{Nv.Def.code.of(Nv.Sig.of(True{}, _), sg, k, v)}) == Some{Cd.Val.fun{dead, Cd.Code.mark{k, Gh.rest.of(Nv.Sig.of(True{}, _)), c}, P.en1(Cd.Val.nil{})}} : Maybe<&2, Cd.Val>}
  glo.end(n, sg, k, v)

# the value of the atom glo k
def glo.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {El.Term.takes(v) == True{} : Bool}) ->
  {Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k, 0n)) == Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}:
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k, 0n), dfm(Gh.bod(El.Book.get(ds, k)), sg, k), find.code(ds, sg, k)) :
    {Cd.Val.glo(_) == Some{Gh.val(sg, Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}
  %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, h) : {Cd.Val.glo(dfm(_, sg, k)) == Some{Gh.val(sg, Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}
  %Equal.sym(Bool, El.Term.takes(v), True{}, ht) : {Cd.Val.glo(Some{Nv.Def.code.of(Nv.Sig.of(_, Nv.Term.arity(v)), sg, k, v)}) == Some{Gh.val(sg, Gh.G.ref{k, v})} : Maybe<&2, Cd.Val>}
  glo.fun(Nv.Term.arity(v), sg, k, v, {==})

# the code of a def that is no function
def rcode(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Code:
  Cd.Code.mark{k, 0n, Nv.Out.code(Nv.Term.out(sg, v, Nil{}, True{}, None{}, Nil{}))}

def find.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, h: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, ht: {El.Term.takes(v) == False{} : Bool}) ->
  {Cd.Def.find(Nv.Book.code(ds), k, 0n) == Some{Cd.Def.run{k, 0n, rcode(Nv.Sigs.of(ds), k, v)}} : Maybe<&2, Cd.Def>}:
  +sg = Nv.Sigs.of(ds)
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Nv.Book.code(ds), k, 0n), dfm(Gh.bod(El.Book.get(ds, k)), sg, k), find.code(ds, sg, k)) :
    {_ == Some{Cd.Def.run{k, 0n, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  %Equal.sym(Maybe<Bk.Term>, Gh.bod(El.Book.get(ds, k)), Some{v}, h) : {dfm(_, sg, k) == Some{Cd.Def.run{k, 0n, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  %Equal.sym(Bool, El.Term.takes(v), False{}, ht) : {Some{Nv.Def.code.of(Nv.Sig.of(_, Nv.Term.arity(v)), sg, k, v)} == Some{Cd.Def.run{k, 0n, rcode(sg, k, v)}} : Maybe<&2, Cd.Def>}
  {==}
