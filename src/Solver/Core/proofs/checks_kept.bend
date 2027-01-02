import Base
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
import ../../../Shared/proofs/split.bend as By

# What a run of the core that stays makes known
# =============================================
#
# When the core that stays refused none of the defs of a run, gave a letter for each, and each index fits, each def
# that it was asked for has a 1 that stands.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Ones() -> Data:
  Nm.Trie<O.One>

# each index of the defs ds from the index from on fits
def Fits.All(ds: List<&2, Bk.Def>, +from: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, rest}:
      Sp.And<Is(V.Index.fits(from)), Fits.All(rest, 1n+from)>

# each letter of the defs ds is a 1
def Ones.All(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Data:
  match ds bs:
    case Con{_, rest} Con{b, more}:
      Sp.And<Is(V.Byte.is_one(b)), Ones.All(rest, more)>
    case _ _:
      Unit

def Why() -> Data:
  List<&2, V.Why>

def put_nil(bad: Bool, -k: List<&2, Word(8n)>, -j: Nat, -b: Word(8n), -why: Why(), h: {V.Why.put(bad, k, j, b, why) == Nil{} : Why()}) -> Sp.And<{bad == False{} : Bool}, {why == Nil{} : Why()}>:
  match bad:
    case True{}:
      K.ft(Sp.And<{bad == False{} : Bool}, {why == Nil{} : Why()}>, Equal.cong(Why(), Bool, x => {\{Nil: False{}; \{Con: _ => _ => True{}; \{}}} : @xs2: Why() -> Bool}(x), V.Why.put(bad, k, j, b, why), Nil{}, h))
    case False{}:
      Sp.And{{==}, h}

# the core refused none of them only if none was refused before
def why_nil(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +from: Nat, +why: Why(), +sure: Bool, h: {Sp.Heard.why(V.Heard.of(ds, bs, from, why, sure)) == Nil{} : Why()}) -> {why == Nil{} : Why()}:
  match ds bs:
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h
    case Con{d, rest} Con{+b, more}:
      +bad = Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b)))
      E.And.r({bad == False{} : Bool}, {why == Nil{} : Why()}, put_nil(bad, L.Def.name(d), from, b, why, why_nil(rest, more, 1n+from, V.Why.put(bad, L.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)), h)))

def one_if(fits: Bool, one: Bool, hf: Is(fits), h: {Bool.and(fits, Bool.not(one)) == False{} : Bool}) -> Is(one):
  match fits one:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ft(Is(one), h)
    case False{} _:
      K.ff(Is(one), hf)

# the core refused none of the defs, and each index fits: each letter is a 1
def heard_ones(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +from: Nat, +why: Why(), +sure: Bool, hf: Fits.All(ds, from), +h: {Sp.Heard.why(V.Heard.of(ds, bs, from, why, sure)) == Nil{} : Why()}) -> Ones.All(ds, bs):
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
      Sp.And{one_if(V.Index.fits(from), V.Byte.is_one(b), f, E.And.l({bad == False{} : Bool}, {why == Nil{} : Why()}, put_nil(bad, k, from, b, why, hn))),
        heard_ones(rest, more, 1n+from, why2, sure2, hf, h)}

def Len(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Data:
  {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, ds) : Nat}

def len_tail(-d: Bk.Def, -rest: List<&2, Bk.Def>, -b: Word(8n), -more: List<&2, Word(8n)>, h: Len(Con{d, rest}, Con{b, more})) -> Len(rest, more):
  Equal.cong(Nat, Nat, x => By.nat(x, n => Nat, 0n, m => m), 1n+List.length(&2, Word(8n), more), 1n+List.length(&2, Bk.Def, rest), h)

# the def j with the letter b comes first, and the defs rest with their letters more after it
def kept_go(rest: List<&2, Bk.Def>, same: Bool, +j: List<&2, Word(8n)>, +b: Word(8n), more: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, +es: {Sd.Name.is_eq(j, k) == same : Bool},
  hl: Len(rest, more), ha: Ones.All(rest, more), +h1: Is(V.Byte.is_one(b)), hk: Is(Bool.or(same, Th.Names.has(Sl.Defs.names(rest), k))), +hn: {Y.Marks.has(k, old) == False{} : Bool}) ->
  Is(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)):
  match rest same more ha:
    case rest True{} more _:
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      +e = Np.name.eq(j, k, es)
      Ok.kept_kept(rest, more, old, V.One.kept.put(one, j, ones), k, {\{Some: \{O.One.kept: h3 => {==}; \{O.One: +w2895 => +w2896 => +w2897 => h3 => K.ff(Is(O.One.stands(Some{O.One{w2895, w2896, w2897}})), h3); \{}}}; \{None: h3 => K.ff(Is(False{}), h3); \{}}} : @m2: Maybe<&2, O.One> -> @h3: Is(O.One.is_kept(m2)) -> Is(O.One.stands(m2))}(Nm.Trie.get(O.One, k, V.One.kept.put(one, j, ones)), (%Equal.sym(Bool, one, True{}, K.and.i(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)), h1, (%Equal.sym(List<&2, Word(8n)>, j, k, e) : {Bool.not(Y.Marks.has(_, old)) == True{} : Bool}; %Equal.sym(Bool, Y.Marks.has(k, old), False{}, hn) : {Bool.not(_) == True{} : Bool}; {==}))) : Is(O.Ones.kept(V.One.kept.put(_, j, ones), k)); %e : Is(O.Ones.kept(V.One.kept.put(True{}, j, ones), _)); Equal.cong(Maybe<&2, O.One>, Bool, m => O.One.is_kept(m), Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones)))))
    case Nil{} False{} more _:
      K.ff(Is(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)), hk)
    case Con{_, rest2} False{} Nil{} _:
      K.ff(Is(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old))), j, ones)), k)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+List.length(&2, Bk.Def, rest2), 0n, Equal.sym(Nat, 0n, 1n+List.length(&2, Bk.Def, rest2), hl)))
    case Con{Bk.Def{+j2, +T, +v, +o}, +rest2} False{} Con{+b2, +more2} Sp.And{+h2, ha2}:
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      kept_go(rest2, Sd.Name.is_eq(j2, k), j2, b2, more2, old, V.One.kept.put(one, j, ones), k, {==}, len_tail(Bk.Def{j2, T, v, o}, rest2, b2, more2, hl), ha2, h2, hk, hn)

# a def that the core was asked for, said 1 of, and did not accept before has a 1 of the core that stays
def kept_mark(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, hl: Len(ds, bs), ha: Ones.All(ds, bs), hk: Is(Th.Names.has(Sl.Defs.names(ds), k)),
  +hn: {Y.Marks.has(k, old) == False{} : Bool}) -> Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs ha:
    case Nil{} _ _:
      K.ff(Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)), hk)
    case Con{_, rest} Nil{} _:
      K.ft(Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+List.length(&2, Bk.Def, rest), hl))
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Con{+b, +more} Sp.And{+h1, ha}:
      kept_go(rest, Sd.Name.is_eq(j, k), j, b, more, old, ones, k, {==}, len_tail(Bk.Def{j, T, v, o}, rest, b, more, hl), ha, h1, hk, hn)

# the 1s of the core that stays keep each 1 that stands
def has_kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, +h: Is(O.Ones.has(ones, k))) -> Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +j = L.Def.name(d)
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)))
      has_kept(rest, more, old, V.One.kept.put(one, j, ones), k, By.bool(one, one2 => Is(O.Ones.has(V.One.kept.put(one2, j, ones), k)), By.bool.of(Sd.Name.is_eq(k, j), b2 => Is(O.Ones.has(Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones), k)), +eb => (+e : {k == j : List<&2, Word(8n)>} = Np.name.eq(k, j, eb); %Equal.sym(List<&2, Word(8n)>, k, j, e) : Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)))); %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones)) : Is(O.One.stands(_)); {==}), +eb => (%Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{O.One.kept{}}, ones, eb)) : Is(O.One.stands(_)); h)), h))
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

# each name of ks is a def of ds that was not accepted before, or it is known already
def Cover(ks: Names(), ds: List<&2, Bk.Def>, old: Nm.Trie<Bool>, ps: List<&2, V.Part>, os: Ones()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sp.And<Either<&2, &2, Sp.And<Is(Th.Names.has(Sl.Defs.names(ds), k)), {Y.Marks.has(k, old) == False{} : Bool}>, Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)))>, Cover(rest, ds, old, ps, os)>

def known_cover(ks: Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +os: Ones(), +hl: Len(ds, bs), +ha: Ones.All(ds, bs), hc: Cover(ks, ds, old, ps, os)) ->
  Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, os))):
  match ks hc:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Sp.And{Inl{Sp.And{hk, hn}}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), Ok.or_right2(V.Parts.has(ps, k), O.Ones.has(n, k), kept_mark(ds, bs, old, os, k, hl, ha, hk, hn)),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))
    case Con{+k, +rest} Sp.And{Inr{h}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(n, k)), V.Known.all(rest, ps, n), Ok.or_kept(V.Parts.has(ps, k), O.Ones.has(os, k), O.Ones.has(n, k), e => has_kept(ds, bs, old, os, k, e), h),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))

# the core that stays refused none of the defs ds of a run: each name of ks is known after it
def kept_known(+ks: Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +os: Ones(), hl: Len(ds, bs), hf: Fits.All(ds, 0n),
  h: {Sp.Heard.why(V.Heard.of(ds, bs, 0n, Nil{}, True{})) == Nil{} : Why()}, hc: Cover(ks, ds, old, ps, os)) -> Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, os))):
  known_cover(ks, ps, ds, bs, old, os, hl, heard_ones(ds, bs, 0n, Nil{}, True{}, hf, h), hc)

# Each index fits
# ---------------

def fits_le(+n: Nat, +m: Nat, h: Is(Nat.is_le(n, m)), f: Is(V.Index.fits(m))) -> Is(V.Index.fits(n)):
  Lt.index_fits(n, Nu.fits.le(32n, n, m, h, St.index_back(m, f)))

def add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, 1n+b), 1n+Nat.add(a, b), add_succ(a, b))

def le_add(a: Nat, +b: Nat) -> Is(Nat.is_le(a, Nat.add(a, b))):
  match a:
    case 0n:
      K.le.of_zero(b)
    case 1n+a:
      le_add(a, b)

# the defs ds from the index from on fit when the index after the last one fits
def fits_all_of(ds: List<&2, Bk.Def>, +from: Nat, h: Is(V.Index.fits(Nat.add(from, List.length(&2, Bk.Def, ds))))) -> Fits.All(ds, from):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = List.length(&2, Bk.Def, rest)
      +h2 = {(%add_succ(from, n) : Is(V.Index.fits(_)); h) : Is(V.Index.fits(1n+Nat.add(from, n)))}
      Sp.And{fits_le(from, 1n+Nat.add(from, n), K.le.succ(from, Nat.add(from, n), le_add(from, n)), h2),
        fits_all_of(rest, 1n+from, h2)}

def keep_len(ds: List<&2, Bk.Def>, +ks: Names()) -> Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep(ds, ks)), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(ks, k), b => Is(Nat.is_le(List.length(&2, Bk.Def, D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks))), 1n+List.length(&2, Bk.Def, rest))), keep_len(rest, ks), K.le.succ(List.length(&2, Bk.Def, D.Defs.keep(rest, ks)), List.length(&2, Bk.Def, rest), keep_len(rest, ks)))

# each index of the defs of ds whose names are in ks fits, when the book ds fits
def keep_fits(+ds: List<&2, Bk.Def>, +ks: Names(), f: St.Fit(ds)) -> Fits.All(D.Defs.keep(ds, ks), 0n):
  fits_all_of(D.Defs.keep(ds, ks), 0n, fits_le(List.length(&2, Bk.Def, D.Defs.keep(ds, ks)), List.length(&2, Bk.Def, ds), keep_len(ds, ks), f))

# a name that is known by the job is known
def known_has(ks0: Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: List<&2, Word(8n)>, h: Is(Th.Names.has(V.Names.known(ks0, ps, os), k))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match ks0:
    case Nil{}:
      K.ff(Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h)
    case Con{+j, +rest}:
      By.bool.of(Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)), b => @h3: Is(Th.Names.has(V.Names.known.if(b, j, V.Names.known(rest, ps, os)), k)) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), +eb => h3 => By.bool.of(Sd.Name.is_eq(j, k), same => @h22: Is(Bool.or(same, Th.Names.has(V.Names.known(rest, ps, os), k))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), +es => h22 => (%Np.name.eq(j, k, es) : Is(Bool.or(V.Parts.has(ps, _), O.Ones.has(os, _))); eb), +es => h22 => known_has(rest, ps, os, k, h22))(h3), +eb => h3 => known_has(rest, ps, os, k, h3))(h)

# a def of ds whose name is in ks is a def of the ones that ks keeps
def keep_has(ds: List<&2, Bk.Def>, +ks: Names(), +k: List<&2, Word(8n)>, hd: Is(Th.Names.has(Sl.Defs.names(ds), k)), +hk: Is(Th.Names.has(ks, k))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, ks)), k)):
  match ds:
    case Nil{}:
      K.ff(Is(False{}), hd)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), same => @h: Is(Bool.or(same, Th.Names.has(Sl.Defs.names(rest), k))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep.if(Th.Names.has(ks, n), Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks))), k)), +es => By.bool.of(Th.Names.has(ks, n), kept => @h: Is(Bool.or(True{}, Th.Names.has(Sl.Defs.names(rest), k))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep.if(kept, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks))), k)), +ek => h => (%Equal.sym(List<&2, Word(8n)>, L.Def.name(Bk.Def{n, T, v, o}), n, {==}) : Is(Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k))); %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, es) : Is(Bool.or(_, Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k))); {==}), +ek => h => (+e = Np.name.eq(n, k, es); K.ft(Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k)), Equal.trans(Bool, True{}, Th.Names.has(ks, n), False{}, Equal.sym(Bool, Th.Names.has(ks, n), True{}, (%Equal.sym(List<&2, Word(8n)>, n, k, e) : Is(Th.Names.has(ks, _)); hk)), ek)))), +es => By.bool.of(Th.Names.has(ks, n), kept => @h: Is(Bool.or(False{}, Th.Names.has(Sl.Defs.names(rest), k))) -> Is(Th.Names.has(Sl.Defs.names(D.Defs.keep.if(kept, Bk.Def{n, T, v, o}, D.Defs.keep(rest, ks))), k)), +ek => h => (%Equal.sym(List<&2, Word(8n)>, L.Def.name(Bk.Def{n, T, v, o}), n, {==}) : Is(Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k))); Ok.or_right2(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, ks)), k), keep_has(rest, ks, k, h, hk))), +ek => h => keep_has(rest, ks, k, h, hk)))(hd)

# the names of a question that a job of the core that stays asked for, made with what ps and os know, are covered
def cover_of(ks: Names(), +ds: List<&2, Bk.Def>, +a: Names(), +step: Nat, +ps: List<&2, V.Part>, +os: Ones(), +p: V.Part, hw: Is(Th.Names.within(ks, Sl.Defs.names(ds))), ha: Is(Th.Names.within(ks, a))) ->
  Cover(ks, D.Defs.keep(ds, a), V.Part.s(V.Part.known(step, ps, os, p)), ps, os):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      +hw = hw
      +ha = ha
      Sp.And{By.bool.of(Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))), b => Either<&2, &2, Sp.And<Is(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, a)), k)), {Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p))) == False{} : Bool}>, Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)))>, +eb => Inr{{\{Zero: \{V.Part: +ks0 => _ => h2 => known_has(ks0, ps, os, k, (%Ck.marks(V.Names.known(ks0, ps, os), k) : Is(_); h2)); \{}}; \{Succ: _ => \{V.Part: _ => _ => h2 => K.ff(Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h2); \{}}; \{}}} : @+step2: Nat -> @p2: V.Part -> @h2: Is(Y.Marks.has(k, V.Part.s(V.Part.known(step2, ps, os, p2)))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)))}(step, p, eb)}, +eb => Inl{Sp.And{keep_has(ds, a, k, K.and.l(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hw), K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), ha)), eb}}),
        cover_of(rest, ds, a, step, ps, os, p, K.and.r(Th.Names.has(Sl.Defs.names(ds), k), Th.Names.within(rest, Sl.Defs.names(ds)), hw), K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), ha))}
