import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../ones.bend as O
import ../shelf.bend as Sh
import ../small.bend as Q
import ../solver.bend as V
import ../rest.bend as Y
import ../laws.bend as L
import ../../../Shared/proofs/split.bend as By

# A 1 that stands stands
# ======================
#
# What the small books and the reads of the checks do with the ones never takes a 1 that stands from a def:
# so a question that is known stays known (solver_grow).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Ones() -> Data:
  Nm.Trie<O.One>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# a 1 that stands stands when the trie gets a new value at j that stands whenever the old one did
def set_kept(+ones: Ones(), +j: Name(), +k: Name(), +v: Maybe<&2, O.One>, hv: Is(O.Ones.has(ones, j)) -> Is(O.One.stands(v)), +h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)):
  By.bool.of(Sd.Name.is_eq(k, j), b => Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)), +eb => (+e : {k == j : Name()} = Np.name.eq(k, j, eb); %Equal.sym(Name(), k, j, e) : Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, v, ones)))); %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, v, ones)), v, Np.get.same(O.One, j, v, ones)) : Is(O.One.stands(_)); hv((%e : Is(O.Ones.has(ones, _)); h))), +eb => (%Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, v, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, v, ones, eb)) : Is(O.One.stands(_)); h))

# The reads of the checks
# -----------------------

def read_kept(xs: List<&2, V.Shown>, +ones: Ones(), +k: Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.read(xs, ones), k)):
  match xs:
    case Nil{}:
      h
    case Con{V.Shown{True{}, +j, +ks}, rest}:
      read_kept(rest, O.Ones.read(ones, j, ks), k,
        set_kept(ones, j, k, Some{O.One.read(Nm.Trie.get(O.One, j, ones), ks)}, a => {\{Some: \{O.One: _ => _ => _ => h2 => h2; \{O.One.kept: h2 => {==}; \{}}}; \{None: h2 => h2; \{}}} : @m2: Maybe<&2, O.One> -> @h2: Is(O.One.stands(m2)) -> Is(O.One.stands(Some{O.One.read(m2, ks)}))}(Nm.Trie.get(O.One, j, ones), a), h))
    case Con{V.Shown{False{}, _, _}, rest}:
      read_kept(rest, ones, k, h)

def take_kept(one: Bool, +j: Name(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Name(), +h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.One.take(one, j, real, x, ones), k)):
  match one:
    case True{}:
      By.maybe(Names(), Q.Small.names([j], real, x), m => Is(O.Ones.has(V.One.keep(m, j, real, ones), k)), h, +js => set_kept(ones, j, k, Some{O.One.stand(Nm.Trie.get(O.One, j, ones), Q.Small.marks(js, real))}, a => {\{Some: \{O.One: _ => _ => _ => {==}; \{O.One.kept: {==}; \{}}}; \{None: {==}; \{}}} : @m2: Maybe<&2, O.One> -> Is(O.One.stands(Some{O.One.stand(m2, Q.Small.marks(js, real))}))}(Nm.Trie.get(O.One, j, ones)), h))
    case False{}:
      h

def takes_kept(ks: Names(), +bad: Nm.Trie<Bool>, +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.take(ks, bad, real, x, ones), k)):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      take_kept(Bool.and(Bool.not(Y.Marks.has(j, bad)), V.Defs.is_one(Q.Shelf.names(x, [j]))), j, real, x, V.Ones.take(rest, bad, real, x, ones), k, takes_kept(rest, bad, real, x, ones, k, h))

def heard_kept(y: V.Heard, +ks: Names(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.heard(y, ks, real, x, ones), k)):
  match y:
    case V.Heard{why, True{}}:
      takes_kept(ks, V.Whys.marks(why), real, x, ones, k, h)
    case V.Heard{_, False{}}:
      h

def try_kept(n: Nat, ks: Names(), +sealed: Bool, +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.try(n, ks, sealed, real, x, ones), k)):
  match n ks:
    case 1n+m Con{_, _}:
      +ks : Names() = ks
      +y = V.Small.told(Q.Small.names(ks, real, x), ks, real, x)
      +miss = V.Told.miss(y, sealed, real, x)
      try_kept(m, V.Miss.ks(miss), sealed, V.Miss.real(miss), x, V.Ones.told(y, ks, real, x, ones), k, {\{V.Told: +y2 => shown => read_kept(shown, V.Ones.heard(y2, ks, real, x, ones), k, heard_kept(y2, ks, real, x, ones, k, h)); \{}} : @y3: V.Told -> Is(O.Ones.has(V.Ones.told(y3, ks, real, x, ones), k))}(y))
    case 0n _:
      h
    case 1n+m Nil{}:
      h

def small_kept(n: Nat, ks: Names(), +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +k: Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.small(n, ks, sealed, x, ones), k)):
  match n ks:
    case 1n+m Con{_, _}:
      +ks : Names() = ks
      small_kept(m, V.Names.after(V.GROUP(), ks), sealed, x, V.Ones.group(V.Names.first(V.GROUP(), ks), sealed, x, ones), k, (+real = V.Real.open(sealed, V.Real.types(V.Names.unread(V.Names.first(V.GROUP(), ks), ones), x, V.Real.of(V.Names.first(V.GROUP(), ks), x, ones, Nm.Trie.empty{})), x); try_kept(V.TRIES(), V.Names.first(V.GROUP(), ks), sealed, real, x, ones, k, h)))
    case 0n _:
      h
    case 1n+m Nil{}:
      h

# A question that is known stays known
# ------------------------------------

def or_kept(a: Bool, b: Bool, -c: Bool, f: Is(b) -> Is(c), h: Is(Bool.or(a, b))) -> Is(Bool.or(a, c)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      f({==})
    case False{} False{}:
      K.ff(Is(Bool.or(a, c)), h)

def known_read(ks: Names(), +ps: List<&2, V.Part>, +xs: List<&2, V.Shown>, +ones: Ones(), +h: Is(V.Known.all(ks, ps, ones))) -> Is(V.Known.all(ks, ps, V.Ones.read(xs, ones))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(V.Ones.read(xs, ones), k)), V.Known.all(rest, ps, V.Ones.read(xs, ones)),
        or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(V.Ones.read(xs, ones), k), y => read_kept(xs, ones, k, y), K.and.l(a, V.Known.all(rest, ps, ones), h)),
        known_read(rest, ps, xs, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))

def known_part(ks: Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +h: Is(V.Known.all(ks, ps, ones))) -> Is(V.Known.all(ks, ps, V.Ones.part(ds, sealed, x, ones))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      +n = V.Ones.part(ds, sealed, x, ones)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n),
        or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(n, k), y => (+ks2 = V.Defs.part(ds, sealed); small_kept(List.length(&2, Name(), ks2), ks2, sealed, x, ones, k, y)), K.and.l(a, V.Known.all(rest, ps, ones), h)),
        known_part(rest, ps, ds, sealed, x, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))

# the names of ks that a part has
def In.parts(ks: Names(), +ps: List<&2, V.Part>) -> Names():
  match ks:
    case Nil{}:
      ks
    case Con{+k, rest}:
      V.Names.known.if(V.Parts.has(ps, k), k, In.parts(rest, ps))

def in_all(ks: Names(), +ps: List<&2, V.Part>) -> Is(V.Parts.all(In.parts(ks, ps), ps)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      By.bool.of(V.Parts.has(ps, k), b => Is(V.Parts.all(V.Names.known.if(b, k, In.parts(rest, ps)), ps)), eb => K.and.i(V.Parts.has(ps, k), V.Parts.all(In.parts(rest, ps), ps), eb, in_all(rest, ps)), eb => in_all(rest, ps))

def or_right2(a: Bool, -b: Bool, h: Is(b)) -> Is(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def grow_go(ks: Names(), +ps: List<&2, V.Part>, +qs: List<&2, V.Part>, +os: Ones(), +h: Is(V.Known.all(ks, ps, os)), +g: Is(V.Parts.all(In.parts(ks, ps), qs))) -> Is(V.Known.all(ks, qs, os)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))
      By.bool.of(V.Parts.has(ps, k), b => @+h3: Is(Bool.or(b, O.Ones.has(os, k))) -> @+g2: Is(V.Parts.all(V.Names.known.if(b, k, In.parts(rest, ps)), qs)) -> Is(V.Known.all(Con{k, rest}, qs, os)), +eb => +h3 => +g2 => K.and.i(Bool.or(V.Parts.has(qs, k), O.Ones.has(os, k)), V.Known.all(rest, qs, os), By.bool(V.Parts.has(qs, k), a2 => @h2: Is(a2) -> Is(Bool.or(a2, O.Ones.has(os, k))), h2 => {==}, h2 => K.ff(Is(Bool.or(False{}, O.Ones.has(os, k))), h2))(K.and.l(V.Parts.has(qs, k), V.Parts.all(In.parts(rest, ps), qs), g2)), grow_go(rest, ps, qs, os, K.and.r(a, V.Known.all(rest, ps, os), h), K.and.r(V.Parts.has(qs, k), V.Parts.all(In.parts(rest, ps), qs), g2))), +eb => +h3 => +g2 => K.and.i(Bool.or(V.Parts.has(qs, k), O.Ones.has(os, k)), V.Known.all(rest, qs, os), or_right2(V.Parts.has(qs, k), O.Ones.has(os, k), h3), grow_go(rest, ps, qs, os, K.and.r(a, V.Known.all(rest, ps, os), h), g2)))(K.and.l(a, V.Known.all(rest, ps, os), h))(g)

# a question known when the parts were ps is known when they are qs, and qs has each part of ps
def known_grow(+ks: Names(), +ps: List<&2, V.Part>, +qs: List<&2, V.Part>, +os: Ones(), pg: @ks: Names() -> Is(V.Parts.all(ks, ps)) -> Is(V.Parts.all(ks, qs)), +h: Is(V.Known.all(ks, ps, os))) -> Is(V.Known.all(ks, qs, os)):
  grow_go(ks, ps, qs, os, h, pg(In.parts(ks, ps), in_all(ks, ps)))

# the 1s of the core that stays only add 1s that stand
def kept_kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: Name(), +h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +j = L.Def.name(d)
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      kept_kept(rest, more, old, V.One.kept.put(one, j, ones), k, By.bool(one, one2 => Is(O.Ones.has(V.One.kept.put(one2, j, ones), k)), set_kept(ones, j, k, Some{O.One.kept{}}, a => {==}, h), h))
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h
