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
import ./ctx.bend as Ctx

# A 1 that stands stands
# ======================
#
# What the small books and the reads of the checks do with the ones never takes a 1 that stands from a def:
# so a question that is known stays known (solver_grow).

def Ones() -> Data:
  Nm.Trie<O.One>

def set_if(b: Bool, +ones: Ones(), +j: Ctx.Name(), +k: Ctx.Name(), +v: Maybe<&2, O.One>, +eb: {Sd.Name.is_eq(k, j) == b : Bool}, hv: Ctx.Is(O.Ones.has(ones, j)) -> Ctx.Is(O.One.stands(v)), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)):
  match b:
    case True{}:
      +e : {k == j : Ctx.Name()} = Np.name.eq(k, j, eb)
      %Equal.sym(Ctx.Name(), k, j, e) : Ctx.Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, v, ones))))
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, v, ones)), v, Np.get.same(O.One, j, v, ones)) : Ctx.Is(O.One.stands(_))
      hv((%e : Ctx.Is(O.Ones.has(ones, _)); h))
    case False{}: %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, v, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, v, ones, eb)) : Ctx.Is(O.One.stands(_)); h

# a 1 that stands stands when the trie gets a new value at j that stands whenever the old one did
def set_kept(+ones: Ones(), +j: Ctx.Name(), +k: Ctx.Name(), +v: Maybe<&2, O.One>, hv: Ctx.Is(O.Ones.has(ones, j)) -> Ctx.Is(O.One.stands(v)), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(Nm.Trie.set(O.One, j, v, ones), k)):
  set_if(Sd.Name.is_eq(k, j), ones, j, k, v, {==}, hv, h)

def read_one(m: Maybe<&2, O.One>, -shown: Ctx.Names(), h: Ctx.Is(O.One.stands(m))) -> Ctx.Is(O.One.stands(Some{O.One.read(m, shown)})):
  match m:
    case Some{O.One{_, _, st}}: h
    case Some{O.One.kept{}}: {==}
    case None{}: h

def stand_one(m: Maybe<&2, O.One>, -s: Nm.Trie<Bool>) -> Ctx.Is(O.One.stands(Some{O.One.stand(m, s)})):
  match m:
    case Some{O.One{_, _, _}}: {==}
    case Some{O.One.kept{}}: {==}
    case None{}: {==}

# The reads of the checks
# -----------------------

def read_kept(xs: List<&2, V.Shown>, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.read(xs, ones), k)):
  match xs:
    case Nil{}: h
    case Con{V.Shown{True{}, +j, +ks}, rest}: read_kept(rest, O.Ones.read(ones, j, ks), k, set_kept(ones, j, k, Some{O.One.read(Nm.Trie.get(O.One, j, ones), ks)}, a => read_one(Nm.Trie.get(O.One, j, ones), ks, a), h))
    case Con{V.Shown{False{}, _, _}, rest}: read_kept(rest, ones, k, h)

# The small books
# ---------------

def keep_kept(m: Maybe<&2, Ctx.Names()>, +j: Ctx.Name(), +real: Nm.Trie<Bool>, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.One.keep(m, j, real, ones), k)):
  match m:
    case None{}: h
    case Some{+js}: set_kept(ones, j, k, Some{O.One.stand(Nm.Trie.get(O.One, j, ones), Q.Small.marks(js, real))}, a => stand_one(Nm.Trie.get(O.One, j, ones), Q.Small.marks(js, real)), h)

def take_kept(one: Bool, +j: Ctx.Name(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.One.take(one, j, real, x, ones), k)):
  match one:
    case True{}: keep_kept(Q.Small.names([j], real, x), j, real, ones, k, h)
    case False{}: h

def take_if_kept(bad: Bool, +j: Ctx.Name(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.One.take.if(bad, j, real, x, ones), k)):
  match bad:
    case True{}: h
    case False{}: take_kept(V.Defs.is_one(Q.Shelf.names(x, [j])), j, real, x, ones, k, h)

def takes_kept(ks: Ctx.Names(), +bad: Nm.Trie<Bool>, +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.take(ks, bad, real, x, ones), k)):
  match ks:
    case Nil{}: h
    case Con{+j, +rest}: take_if_kept(Y.Marks.has(j, bad), j, real, x, V.Ones.take(rest, bad, real, x, ones), k, takes_kept(rest, bad, real, x, ones, k, h))

def heard_kept(y: V.Heard, +ks: Ctx.Names(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.heard(y, ks, real, x, ones), k)):
  match y:
    case V.Heard{why, True{}}: takes_kept(ks, V.Whys.marks(why), real, x, ones, k, h)
    case V.Heard{_, False{}}: h

def told_kept(y: V.Told, +ks: Ctx.Names(), +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.told(y, ks, real, x, ones), k)):
  match y:
    case V.Told{+y, shown}: read_kept(shown, V.Ones.heard(y, ks, real, x, ones), k, heard_kept(y, ks, real, x, ones, k, h))

def try_kept(n: Nat, ks: Ctx.Names(), +sealed: Bool, +real: Nm.Trie<Bool>, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.try(n, ks, sealed, real, x, ones), k)):
  match n ks:
    case 1n+m Con{j, rest}:
      +ks : Ctx.Names() = Con{j, rest}
      +y = V.Small.told(Q.Small.names(ks, real, x), ks, real, x)
      +miss = V.Told.miss(y, sealed, real, x)
      try_kept(m, V.Miss.ks(miss), sealed, V.Miss.real(miss), x, V.Ones.told(y, ks, real, x, ones), k, told_kept(y, ks, real, x, ones, k, h))
    case 0n _: h
    case 1n+m Nil{}: h

def group_kept(+ks: Ctx.Names(), +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.group(ks, sealed, x, ones), k)):
  +real = V.Real.open(sealed, V.Real.types(V.Names.unread(ks, ones), x, V.Real.of(ks, x, ones, Nm.Trie.empty{})), x)
  try_kept(V.TRIES(), ks, sealed, real, x, ones, k, h)

def small_kept(n: Nat, ks: Ctx.Names(), +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.small(n, ks, sealed, x, ones), k)):
  match n ks:
    case 1n+m Con{j, rest}:
      +ks : Ctx.Names() = Con{j, rest}
      small_kept(m, V.Names.after(V.GROUP(), ks), sealed, x, V.Ones.group(V.Names.first(V.GROUP(), ks), sealed, x, ones), k, group_kept(V.Names.first(V.GROUP(), ks), sealed, x, ones, k, h))
    case 0n _: h
    case 1n+m Nil{}: h

# the small books of the defs ds take no 1 that stands away
def part_kept(+ds: List<&2, Bk.Def>, +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.part(ds, sealed, x, ones), k)):
  +ks = V.Defs.part(ds, sealed)
  small_kept(List.length(&2, Ctx.Name(), ks), ks, sealed, x, ones, k, h)

# A question that is known stays known
# ------------------------------------

def or_kept(a: Bool, b: Bool, -c: Bool, f: Ctx.Is(b) -> Ctx.Is(c), h: Ctx.Is(Bool.or(a, b))) -> Ctx.Is(Bool.or(a, c)):
  match a b:
    case True{} _: {==}
    case False{} True{}: f({==})
    case False{} False{}: K.ff(Ctx.Is(Bool.or(False{}, c)), h)

def known_read(ks: Ctx.Names(), +ps: List<&2, V.Part>, +xs: List<&2, V.Shown>, +ones: Ones(), +h: Ctx.Is(V.Known.all(ks, ps, ones))) -> Ctx.Is(V.Known.all(ks, ps, V.Ones.read(xs, ones))):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(V.Ones.read(xs, ones), k)), V.Known.all(rest, ps, V.Ones.read(xs, ones)), or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(V.Ones.read(xs, ones), k), y => read_kept(xs, ones, k, y), K.and.l(a, V.Known.all(rest, ps, ones), h)), known_read(rest, ps, xs, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))

def known_part(ks: Ctx.Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +sealed: Bool, +x: Sh.Shelf, +ones: Ones(), +h: Ctx.Is(V.Known.all(ks, ps, ones))) -> Ctx.Is(V.Known.all(ks, ps, V.Ones.part(ds, sealed, x, ones))):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      +n = V.Ones.part(ds, sealed, x, ones)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(n, k), y => part_kept(ds, sealed, x, ones, k, y), K.and.l(a, V.Known.all(rest, ps, ones), h)), known_part(rest, ps, ds, sealed, x, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))

# the names of ks that a part has
def In.parts(ks: Ctx.Names(), +ps: List<&2, V.Part>) -> Ctx.Names():
  match ks:
    case Nil{}: Nil{}
    case Con{+k, rest}: V.Names.known.if(V.Parts.has(ps, k), k, In.parts(rest, ps))

def in_if(b: Bool, +k: Ctx.Name(), -rest: Ctx.Names(), +ps: List<&2, V.Part>, eb: {V.Parts.has(ps, k) == b : Bool}, h: Ctx.Is(V.Parts.all(rest, ps))) -> Ctx.Is(V.Parts.all(V.Names.known.if(b, k, rest), ps)):
  match b:
    case True{}: K.and.i(V.Parts.has(ps, k), V.Parts.all(rest, ps), eb, h)
    case False{}: h

def in_all(ks: Ctx.Names(), +ps: List<&2, V.Part>) -> Ctx.Is(V.Parts.all(In.parts(ks, ps), ps)):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}: in_if(V.Parts.has(ps, k), k, In.parts(rest, ps), ps, {==}, in_all(rest, ps))

def or_right2(a: Bool, -b: Bool, h: Ctx.Is(b)) -> Ctx.Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: h

def or_kept2(a: Bool, -b: Bool, h: Ctx.Is(a)) -> Ctx.Is(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: K.ff(Ctx.Is(Bool.or(False{}, b)), h)

def grow_if(b: Bool, +k: Ctx.Name(), +rest: Ctx.Names(), +ps: List<&2, V.Part>, +qs: List<&2, V.Part>, +os: Ones(), +eb: {V.Parts.has(ps, k) == b : Bool}, +h: Ctx.Is(Bool.or(b, O.Ones.has(os, k))), +g: Ctx.Is(V.Parts.all(V.Names.known.if(b, k, In.parts(rest, ps)), qs)), go: Ctx.Is(V.Parts.all(In.parts(rest, ps), qs)) -> Ctx.Is(V.Known.all(rest, qs, os))) -> Ctx.Is(V.Known.all(Con{k, rest}, qs, os)):
  match b:
    case True{}: K.and.i(Bool.or(V.Parts.has(qs, k), O.Ones.has(os, k)), V.Known.all(rest, qs, os), or_kept2(V.Parts.has(qs, k), O.Ones.has(os, k), K.and.l(V.Parts.has(qs, k), V.Parts.all(In.parts(rest, ps), qs), g)), go(K.and.r(V.Parts.has(qs, k), V.Parts.all(In.parts(rest, ps), qs), g)))
    case False{}: K.and.i(Bool.or(V.Parts.has(qs, k), O.Ones.has(os, k)), V.Known.all(rest, qs, os), or_right2(V.Parts.has(qs, k), O.Ones.has(os, k), h), go(g))

def grow_go(ks: Ctx.Names(), +ps: List<&2, V.Part>, +qs: List<&2, V.Part>, +os: Ones(), +h: Ctx.Is(V.Known.all(ks, ps, os)), +g: Ctx.Is(V.Parts.all(In.parts(ks, ps), qs))) -> Ctx.Is(V.Known.all(ks, qs, os)):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))
      grow_if(V.Parts.has(ps, k), k, rest, ps, qs, os, {==}, K.and.l(a, V.Known.all(rest, ps, os), h), g, y => grow_go(rest, ps, qs, os, K.and.r(a, V.Known.all(rest, ps, os), h), y))

# a question known when the parts were ps is known when they are qs, and qs has each part of ps
def known_grow(+ks: Ctx.Names(), +ps: List<&2, V.Part>, +qs: List<&2, V.Part>, +os: Ones(), pg: @ks: Ctx.Names() -> Ctx.Is(V.Parts.all(ks, ps)) -> Ctx.Is(V.Parts.all(ks, qs)), +h: Ctx.Is(V.Known.all(ks, ps, os))) -> Ctx.Is(V.Known.all(ks, qs, os)):
  grow_go(ks, ps, qs, os, h, pg(In.parts(ks, ps), in_all(ks, ps)))

# The run of the core that stays
# ------------------------------

def put_kept(one: Bool, +j: Ctx.Name(), +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.One.kept.put(one, j, ones), k)):
  match one:
    case True{}: set_kept(ones, j, k, Some{O.One.kept{}}, a => {==}, h)
    case False{}: h

# the 1s of the core that stays only add 1s that stand
def kept_kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: Ctx.Name(), h: Ctx.Is(O.Ones.has(ones, k))) -> Ctx.Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +j = L.Def.name(d)
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      kept_kept(rest, more, old, V.One.kept.put(one, j, ones), k, put_kept(one, j, ones, k, h))
    case Nil{} _: h
    case Con{_, _} Nil{}: h

def known_kept(ks: Ctx.Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +h: Ctx.Is(V.Known.all(ks, ps, ones))) -> Ctx.Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, ones))):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      +n = V.Ones.kept(ds, bs, old, ones)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(n, k), y => kept_kept(ds, bs, old, ones, k, y), K.and.l(a, V.Known.all(rest, ps, ones), h)), known_kept(rest, ps, ds, bs, old, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))
