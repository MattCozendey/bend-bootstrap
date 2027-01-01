import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../ones.bend as O
import ../solver.bend as V
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ../laws.bend as L
import ./ones_kept.bend as Ok
import ./solver_every.bend as E
import ./solver_stay.bend as St
import ./solver_check.bend as Ck
import ./solver_letters.bend as Lt
import ../../../Shared/proofs/num.bend as Nu
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nms

# What a run of the core that stays makes known
# =============================================
#
# When the core that stays refused none of the defs of a run, gave a letter for each, and each index fits, each def
# that it was asked for has a 1 that stands.

def Is(b: Bool) -> Data:
  Bo.True(b)

def Ones() -> Data:
  Nm.Trie<O.One>

# each index of the defs ds from the index from on fits
def Fits.All(ds: Ctx.Defs(), +from: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, rest}:
      Sp.And<Is(V.Index.fits(from)), Fits.All(rest, 1n+from)>

# each letter of the defs ds is a 1
def Ones.All(ds: Ctx.Defs(), bs: Ctx.Name()) -> Data:
  match ds bs:
    case Con{_, rest} Con{b, more}:
      Sp.And<Is(V.Byte.is_one(b)), Ones.All(rest, more)>
    case _ _:
      Unit

def Why() -> Data:
  List<&2, V.Why>

def is_con(xs: Why()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def put_nil(bad: Bool, -k: Ctx.Name(), -j: Nat, -b: Word(8n), -why: Why(), h: {V.Why.put(bad, k, j, b, why) == Nil{} : Why()}) -> Sp.And<Bo.False(bad), {why == Nil{} : Why()}>:
  match bad:
    case True{}:
      K.ft(Sp.And<Bo.False(True{}), {why == Nil{} : Why()}>, Equal.cong(Why(), Bool, x => is_con(x), V.Why.put(True{}, k, j, b, why), Nil{}, h))
    case False{}:
      Sp.And{{==}, h}

# the core refused none of them only if none was refused before
def why_nil(ds: Ctx.Defs(), bs: Ctx.Name(), +from: Nat, +why: Why(), +sure: Bool, h: {Sp.Heard.why(V.Heard.of(ds, bs, from, why, sure)) == Nil{} : Why()}) -> {why == Nil{} : Why()}:
  match ds bs:
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h
    case Con{d, rest} Con{+b, more}:
      +bad = Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b)))
      E.And.r(Bo.False(bad), {why == Nil{} : Why()}, put_nil(bad, L.Def.name(d), from, b, why, why_nil(rest, more, 1n+from, V.Why.put(bad, L.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)), h)))

def one_if(fits: Bool, one: Bool, hf: Is(fits), h: Bo.False(Bool.and(fits, Bool.not(one)))) -> Is(one):
  match fits one:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ft(Is(False{}), h)
    case False{} _:
      K.ff(Is(one), hf)

# the core refused none of the defs, and each index fits: each letter is a 1
def heard_ones(ds: Ctx.Defs(), bs: Ctx.Name(), +from: Nat, +why: Why(), +sure: Bool, hf: Fits.All(ds, from), +h: {Sp.Heard.why(V.Heard.of(ds, bs, from, why, sure)) == Nil{} : Why()}) -> Ones.All(ds, bs):
  match ds bs hf:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{+d, +rest} Con{+b, +more} Sp.And{+f, hf}:
      +bad = Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b)))
      +sure2 = Bool.and(sure, V.Index.fits(from))
      +k = L.Def.name(d)
      +why2 = V.Why.put(bad, k, from, b, why)
      +hn = why_nil(rest, more, 1n+from, why2, sure2, h)
      Sp.And{one_if(V.Index.fits(from), V.Byte.is_one(b), f, E.And.l(Bo.False(bad), {why == Nil{} : Why()}, put_nil(bad, k, from, b, why, hn))),
        heard_ones(rest, more, 1n+from, why2, sure2, hf, h)}

def Len(ds: Ctx.Defs(), bs: Ctx.Name()) -> Data:
  {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, ds) : Nat}

def no_len(-A: Type, -n: Nat, h: {0n == 1n+n : Nat}) -> A:
  K.ft(A, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+n, h))

def no_len2(-A: Type, -n: Nat, h: {1n+n == 0n : Nat}) -> A:
  K.ff(A, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+n, 0n, h))

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def len_tail(-d: Bk.Def, -rest: Ctx.Defs(), -b: Word(8n), -more: Ctx.Name(), h: Len(Con{d, rest}, Con{b, more})) -> Len(rest, more):
  Equal.cong(Nat, Nat, x => pred(x), 1n+List.length(&2, Word(8n), more), 1n+List.length(&2, Bk.Def, rest), h)

# a kept 1 stands
def kept_stands(m: Maybe<&2, O.One>, h: Is(O.One.is_kept(m))) -> Is(O.One.stands(m)):
  match m:
    case Some{O.One.kept{}}:
      {==}
    case Some{O.One{s, shown, stands}}:
      K.ff(Is(O.One.stands(Some{O.One{s, shown, stands}})), h)
    case None{}:
      K.ff(Is(False{}), h)

def put_here(+one: Bool, +j: Ctx.Name(), +ones: Ones(), +k: Ctx.Name(), ho: Is(one), e: {j == k : Ctx.Name()}) -> Is(O.Ones.kept(V.One.kept.put(one, j, ones), k)):
  %Equal.sym(Bool, one, True{}, ho) : Is(O.Ones.kept(V.One.kept.put(_, j, ones), k))
  %e : Is(O.Ones.kept(V.One.kept.put(True{}, j, ones), _))
  Equal.cong(Maybe<&2, O.One>, Bool, m => O.One.is_kept(m), Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones))

def not_old(+j: Ctx.Name(), +k: Ctx.Name(), +old: Ctx.Marks(), e: {j == k : Ctx.Name()}, h: Bo.False(Y.Marks.has(k, old))) -> Bo.True(Bool.not(Y.Marks.has(j, old))):
  %Equal.sym(Ctx.Name(), j, k, e) : Bo.True(Bool.not(Y.Marks.has(_, old)))
  %Equal.sym(Bool, Y.Marks.has(k, old), False{}, h) : Bo.True(Bool.not(_))
  {==}

# the def j with the letter b comes first, and the defs rest with their letters more after it
def kept_go(rest: Ctx.Defs(), same: Bool, +j: Ctx.Name(), +b: Word(8n), more: Ctx.Name(), +old: Ctx.Marks(), +ones: Ones(), +k: Ctx.Name(), +es: {Sd.Name.is_eq(j, k) == same : Bool},
  hl: Len(rest, more), ha: Ones.All(rest, more), +h1: Is(V.Byte.is_one(b)), hk: Is(Bool.or(same, Th.Names.has(Sl.Defs.names(rest), k))), +hn: Bo.False(Y.Marks.has(k, old))) ->
  Is(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)):
  match rest same more ha:
    case rest True{} more _:
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      +e = Np.name.eq(j, k, es)
      Ok.kept_kept(rest, more, old, V.One.kept.put(one, j, ones), k, kept_stands(Nm.Trie.get(O.One, k, V.One.kept.put(one, j, ones)), put_here(one, j, ones, k, K.and.i(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)), h1, not_old(j, k, old, e, hn)), e)))
    case Nil{} False{} more _:
      K.ff(Is(O.Ones.has(V.Ones.kept(Nil{}, more, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)), hk)
    case Con{d, rest2} False{} Nil{} _:
      no_len2(Is(O.Ones.has(V.Ones.kept(Con{d, rest2}, Nil{}, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)), List.length(&2, Bk.Def, rest2), Equal.sym(Nat, 0n, 1n+List.length(&2, Bk.Def, rest2), hl))
    case Con{Bk.Def{+j2, +T, +v, +o}, +rest2} False{} Con{+b2, +more2} Sp.And{+h2, ha2}:
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      kept_go(rest2, Sd.Name.is_eq(j2, k), j2, b2, more2, old, V.One.kept.put(one, j, ones), k, {==}, len_tail(Bk.Def{j2, T, v, o}, rest2, b2, more2, hl), ha2, h2, hk, hn)

# a def that the core was asked for, said 1 of, and did not accept before has a 1 of the core that stays
def kept_mark(ds: Ctx.Defs(), bs: Ctx.Name(), +old: Ctx.Marks(), +ones: Ones(), +k: Ctx.Name(), hl: Len(ds, bs), ha: Ones.All(ds, bs), hk: Is(Th.Names.has(Sl.Defs.names(ds), k)),
  +hn: Bo.False(Y.Marks.has(k, old))) -> Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs ha:
    case Nil{} _ _:
      K.ff(Is(O.Ones.has(V.Ones.kept(Nil{}, bs, old, ones), k)), hk)
    case Con{d, rest} Nil{} _:
      no_len(Is(O.Ones.has(V.Ones.kept(Con{d, rest}, Nil{}, old, ones), k)), List.length(&2, Bk.Def, rest), hl)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Con{+b, +more} Sp.And{+h1, ha}:
      kept_go(rest, Sd.Name.is_eq(j, k), j, b, more, old, ones, k, {==}, len_tail(Bk.Def{j, T, v, o}, rest, b, more, hl), ha, h1, hk, hn)

def has_set_if(b: Bool, +ones: Ones(), +j: Ctx.Name(), +k: Ctx.Name(), +eb: {Sd.Name.is_eq(k, j) == b : Bool}, h: Is(O.Ones.has(ones, k))) ->
  Is(O.Ones.has(Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones), k)):
  match b:
    case True{}:
      +e : {k == j : Ctx.Name()} = Np.name.eq(k, j, eb)
      %Equal.sym(Ctx.Name(), k, j, e) : Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones))))
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones)) : Is(O.One.stands(_))
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{O.One.kept{}}, ones, eb)) : Is(O.One.stands(_))
      h

def has_put(one: Bool, +j: Ctx.Name(), +ones: Ones(), +k: Ctx.Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.One.kept.put(one, j, ones), k)):
  match one:
    case True{}:
      has_set_if(Sd.Name.is_eq(k, j), ones, j, k, {==}, h)
    case False{}:
      h

# the 1s of the core that stays keep each 1 that stands
def has_kept(ds: Ctx.Defs(), bs: Ctx.Name(), +old: Ctx.Marks(), +ones: Ones(), +k: Ctx.Name(), h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +j = L.Def.name(d)
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      has_kept(rest, more, old, V.One.kept.put(one, j, ones), k, has_put(one, j, ones, k, h))
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

# each name of ks is a def of ds that was not accepted before, or it is known already
def Cover(ks: Ctx.Names(), ds: Ctx.Defs(), old: Ctx.Marks(), ps: List<&2, V.Part>, os: Ones()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sp.And<Either<&2, &2, Sp.And<Is(Th.Names.has(Sl.Defs.names(ds), k)), Bo.False(Y.Marks.has(k, old))>, Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)))>, Cover(rest, ds, old, ps, os)>

def known_cover(ks: Ctx.Names(), +ps: List<&2, V.Part>, +ds: Ctx.Defs(), +bs: Ctx.Name(), +old: Ctx.Marks(), +os: Ones(), +hl: Len(ds, bs), +ha: Ones.All(ds, bs), hc: Cover(ks, ds, old, ps, os)) ->
  Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, os))):
  match ks hc:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Sp.And{Inl{Sp.And{hk, hn}}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), Bo.or.r(V.Parts.has(ps, k), O.Ones.has(n, k), kept_mark(ds, bs, old, os, k, hl, ha, hk, hn)),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))
    case Con{+k, +rest} Sp.And{Inr{h}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), Ok.or_kept(V.Parts.has(ps, k), O.Ones.has(os, k), O.Ones.has(n, k), e => has_kept(ds, bs, old, os, k, e), h),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))

# the core that stays refused none of the defs ds of a run: each name of ks is known after it
def kept_known(+ks: Ctx.Names(), +ps: List<&2, V.Part>, +ds: Ctx.Defs(), +bs: Ctx.Name(), +old: Ctx.Marks(), +os: Ones(), hl: Len(ds, bs), hf: Fits.All(ds, 0n),
  h: {Sp.Heard.why(V.Heard.of(ds, bs, 0n, Nil{}, True{})) == Nil{} : Why()}, hc: Cover(ks, ds, old, ps, os)) -> Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, os))):
  known_cover(ks, ps, ds, bs, old, os, hl, heard_ones(ds, bs, 0n, Nil{}, True{}, hf, h), hc)

# Each index fits
# ---------------

def fits_le(+n: Nat, +m: Nat, h: Is(Nat.is_le(n, m)), f: Is(V.Index.fits(m))) -> Is(V.Index.fits(n)):
  Lt.index_fits(n, Nu.fits.le(Nms.n32(), n, m, h, St.index_back(m, f)))

def le_add(a: Nat, +b: Nat) -> Is(Nat.is_le(a, Nat.add(a, b))):
  match a:
    case 0n:
      K.le.of_zero(b)
    case 1n+a:
      le_add(a, b)

# the defs ds from the index from on fit when the index after the last one fits
def fits_all_of(ds: Ctx.Defs(), +from: Nat, h: Is(V.Index.fits(Nat.add(from, List.length(&2, Bk.Def, ds))))) -> Fits.All(ds, from):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = List.length(&2, Bk.Def, rest)
      +h2 = {(%K.add.succ(from, n) : Is(V.Index.fits(_)); h) : Is(V.Index.fits(1n+Nat.add(from, n)))}
      Sp.And{fits_le(from, 1n+Nat.add(from, n), K.le.succ(from, Nat.add(from, n), le_add(from, n)), h2),
        fits_all_of(rest, 1n+from, h2)}

def keep_len_if(b: Bool, -d: Bk.Def, +rest: Ctx.Defs(), +ks: Ctx.Names(), h: Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep(rest, ks)), List.length(&2, Bk.Def, rest)))) ->
  Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep.if(b, d, D.Defs.keep(rest, ks))), 1n+List.length(&2, Bk.Def, rest))):
  match b:
    case True{}:
      h
    case False{}:
      K.le.succ(List.length(&2, Bk.Def, D.Defs.keep(rest, ks)), List.length(&2, Bk.Def, rest), h)

def keep_len(ds: Ctx.Defs(), +ks: Ctx.Names()) -> Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep(ds, ks)), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_len_if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, rest, ks, keep_len(rest, ks))

# each index of the defs of ds whose names are in ks fits, when the book ds fits
def keep_fits(+ds: Ctx.Defs(), +ks: Ctx.Names(), f: St.Fit(ds)) -> Fits.All(D.Defs.keep(ds, ks), 0n):
  fits_all_of(D.Defs.keep(ds, ks), 0n, fits_le(List.length(&2, Bk.Def, D.Defs.keep(ds, ks)), List.length(&2, Bk.Def, ds), keep_len(ds, ks), f))

# Each name of the question is covered
# ------------------------------------

def known_same(same: Bool, +j: Ctx.Name(), +rest: Ctx.Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: Ctx.Name(), +es: {Sd.Name.is_eq(j, k) == same : Bool}, +eb: Bo.True(Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j))),
  ih: Is(Th.Names.has(V.Names.known(rest, ps, os), k)) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h: Is(Bool.or(same, Th.Names.has(V.Names.known(rest, ps, os), k)))) ->
  Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match same:
    case True{}:
      %Np.name.eq(j, k, es) : Is(Bool.or(V.Parts.has(ps, _), O.Ones.has(os, _)))
      eb
    case False{}:
      ih(h)

def known_if(b: Bool, +j: Ctx.Name(), +rest: Ctx.Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: Ctx.Name(), +eb: {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == b : Bool},
  ih: Is(Th.Names.has(V.Names.known(rest, ps, os), k)) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h: Is(Th.Names.has(V.Names.known.if(b, j, V.Names.known(rest, ps, os)), k))) ->
  Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match b:
    case True{}:
      known_same(Sd.Name.is_eq(j, k), j, rest, ps, os, k, {==}, eb, ih, h)
    case False{}:
      ih(h)

# a name that is known by the job is known
def known_has(ks0: Ctx.Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: Ctx.Name(), h: Is(Th.Names.has(V.Names.known(ks0, ps, os), k))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match ks0:
    case Nil{}:
      K.ff(Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h)
    case Con{+j, +rest}:
      known_if(Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)), j, rest, ps, os, k, {==}, h2 => known_has(rest, ps, os, k, h2), h)

# the old part of a job made with what ps and os know: its names are known
def old_known(+step: Nat, +ps: List<&2, V.Part>, +os: Ones(), p: V.Part, +k: Ctx.Name(), h: Is(Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match step p:
    case 0n V.Part{+ks0, _}:
      known_has(ks0, ps, os, k, (%Ck.marks(V.Names.known(ks0, ps, os), k) : Is(_); h))
    case 1n+_ V.Part{_, _}:
      K.ff(Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h)

def keep_same(same: Bool, kept: Bool, +n: Ctx.Name(), +d: Bk.Def, +rest: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), +es: {Sd.Name.is_eq(n, k) == same : Bool}, +ek: {Th.Names.has(ks, n) == kept : Bool},
  +hk: Is(Th.Names.has(ks, k)), ih: Is(Th.Names.has(Sl.Defs.names(rest), k)) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)), en: {L.Def.name(d) == n : Ctx.Name()},
  h: Is(Bool.or(same, Th.Names.has(Sl.Defs.names(rest), k)))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep.if(kept, d, D.Defs.keep(rest, ks))), k)):
  match same kept:
    case True{} True{}:
      %Equal.sym(Ctx.Name(), L.Def.name(d), n, en) : Is(Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)))
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, es) : Is(Bool.or(_, Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)))
      {==}
    case True{} False{}:
      +e = Np.name.eq(n, k, es)
      K.ft(Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)), Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, Equal.sym(Bool, Th.Names.has(ks, n), True{}, (%Equal.sym(Ctx.Name(), n, k, e) : Is(Th.Names.has(ks, _)); hk)), ek))
    case False{} True{}:
      %Equal.sym(Ctx.Name(), L.Def.name(d), n, en) : Is(Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)))
      Bo.or.r(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k), ih(h))
    case False{} False{}:
      ih(h)

# a def of ds whose name is in ks is a def of the ones that ks keeps
def keep_has(ds: Ctx.Defs(), +ks: Ctx.Names(), +k: Ctx.Name(), hd: Is(Th.Names.has(Sl.Defs.names(ds), k)), +hk: Is(Th.Names.has(ks, k))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, ks)), k)):
  match ds:
    case Nil{}:
      K.ff(Is(False{}), hd)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_same(Sd.Name.is_eq(n, k), Th.Names.has(ks, n), n, Bk.Def{n, T, v, o}, rest, ks, k, {==}, {==}, hk, h2 => keep_has(rest, ks, k, h2, hk), {==}, hd)

def cover_one(b: Bool, +k: Ctx.Name(), +ds: Ctx.Defs(), +a: Ctx.Names(), +step: Nat, +ps: List<&2, V.Part>, +os: Ones(), +p: V.Part, +eb: {Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))) == b : Bool},
  +hd: Is(Th.Names.has(Sl.Defs.names(ds), k)), +hk: Is(Th.Names.has(a, k))) ->
  Either<&2, &2, Sp.And<Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, a)), k)), Bo.False(Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))))>, Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)))>:
  match b:
    case True{}:
      Inr{old_known(step, ps, os, p, k, eb)}
    case False{}:
      Inl{Sp.And{keep_has(ds, a, k, hd, hk), eb}}

# the names of a question that a job of the core that stays asked for, made with what ps and os know, are covered
def cover_of(ks: Ctx.Names(), +ds: Ctx.Defs(), +a: Ctx.Names(), +step: Nat, +ps: List<&2, V.Part>, +os: Ones(), +p: V.Part, hw: Is(Th.Names.within(ks, Sl.Defs.names(ds))), ha: Is(Th.Names.within(ks, a))) ->
  Cover(ks, D.Defs.keep(ds, a), V.Part.s(V.Part.known(step, ps, os, p)), ps, os):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +hw = hw
      +ha = ha
      Sp.And{cover_one(Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))), k, ds, a, step, ps, os, p, {==}, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hw), K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), ha)),
        cover_of(rest, ds, a, step, ps, os, p, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hw), K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), ha))}
