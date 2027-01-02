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
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What a run of the core that stays makes known
# =============================================
#
# When the core that stays refused none of the defs of a run, gave a letter for each, and each index fits, each def
# that it was asked for has a 1 that stands.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Ones() -> Data:
  Nm.Trie<O.One>

# each index of the defs ds from the index from on fits
def Fits.All(ds: List<&2, Bk.Def>, +from: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{_, rest}:
      Sp.And<K.Yes(V.Index.fits(from)), Fits.All(rest, 1n+from)>

# each letter of the defs ds is a 1
def Ones.All(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Data:
  match ds bs:
    case Con{_, rest} Con{b, more}:
      Sp.And<K.Yes(V.Byte.is_one(b)), Ones.All(rest, more)>
    case _ _:
      Unit

def Why() -> Data:
  List<&2, V.Why>

def put_nil(bad: Bool, -k: List<&2, Word(8n)>, -j: Nat, -b: Word(8n), -why: Why(), h: {V.Why.put(bad, k, j, b, why) == Nil{} : Why()}) -> Sp.And<K.No(bad), {why == Nil{} : Why()}>:
  match bad:
    case True{}:
      K.ft(Sp.And<K.No(bad), {why == Nil{} : Why()}>, Equal.cong(Why(), Bool, x => {\{Nil: False{}; \{Con: _ => _ => True{}; \{}}} : @xs2: Why() -> Bool}(x), V.Why.put(bad, k, j, b, why), Nil{}, h))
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
      +bad = Te.and.is_one(from, b)
      E.And.r(K.No(bad), {why == Nil{} : Why()}, put_nil(bad, L.Def.name(d), from, b, why, why_nil(rest, more, 1n+from, V.Why.put(bad, L.Def.name(d), from, b, why), Bool.and(sure, V.Index.fits(from)), h)))

# the core refused none of the defs, and each index fits: each letter is a 1
def heard_ones(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +from: Nat, +why: Why(), +sure: Bool, hf: Fits.All(ds, from), +h: {Sp.Heard.why(V.Heard.of(ds, bs, from, why, sure)) == Nil{} : Why()}) -> Ones.All(ds, bs):
  match ds bs hf:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nil{} _:
      Unit{}
    case Con{+d, +rest} Con{+b, +more} Sp.And{+f, hf}:
      +bad = Te.and.is_one(from, b)
      +sure2 = Bool.and(sure, V.Index.fits(from))
      +k = L.Def.name(d)
      +why2 = V.Why.put(bad, k, from, b, why)
      +hn = why_nil(rest, more, 1n+from, why2, sure2, h)
      Sp.And{K.nat.next(V.Index.fits(from), V.Byte.is_one(b), f, E.And.l(K.No(bad), {why == Nil{} : Why()}, put_nil(bad, k, from, b, why, hn))),
        heard_ones(rest, more, 1n+from, why2, sure2, hf, h)}

def Len(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Data:
  {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, ds) : Nat}

def len_tail(-d: Bk.Def, -rest: List<&2, Bk.Def>, -b: Word(8n), -more: List<&2, Word(8n)>, h: Len(Con{d, rest}, Con{b, more})) -> Len(rest, more):
  %h : {By.nat(1n+List.length(&2, Word(8n), more), n => Nat, 0n, m => m) == By.nat(_, n => Nat, 0n, m => m) : Nat}
  {==}

# the def j with the letter b comes first, and the defs rest with their letters more after it
def kept_go(rest: List<&2, Bk.Def>, same: Bool, +j: List<&2, Word(8n)>, +b: Word(8n), more: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, +es: {Sd.Name.is_eq(j, k) == same : Bool},
  hl: Len(rest, more), ha: Ones.All(rest, more), +h1: K.Yes(V.Byte.is_one(b)), hk: K.Yes(Bool.or(same, Te.has.names(rest, k))), +hn: K.No(Y.Marks.has(k, old))) ->
  K.Yes(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Te.and.has2(b, j, old), j, ones)), k)):
  match rest same more ha:
    case rest True{} more _:
      +one = Te.and.has2(b, j, old)
      +e = Np.name.eq(j, k, es)
      Ok.kept_kept(rest, more, old, V.One.kept.put(one, j, ones), k, {\{Some: \{O.One.kept: h3 => {==}; \{O.One: w2895 => w2896 => w2897 => h3 => K.ff(K.Yes(O.One.stands(Some{O.One{w2895, w2896, w2897}})), h3); \{}}}; \{None: h3 => K.ff(K.Yes(False{}), h3); \{}}} : @m2: Maybe<&2, O.One> -> @h3: K.Yes(O.One.is_kept(m2)) -> K.Yes(O.One.stands(m2))}(Nm.Trie.get(O.One, k, V.One.kept.put(one, j, ones)), (%Equal.sym(Bool, one, True{}, K.and.i(V.Byte.is_one(b), Bool.not(Y.Marks.has(j, old)), h1, (%Equal.sym(List<&2, Word(8n)>, j, k, e) : K.Yes(Bool.not(Y.Marks.has(_, old))); %Equal.sym(Bool, Y.Marks.has(k, old), False{}, hn) : K.Yes(Bool.not(_)); {==}))) : K.Yes(O.Ones.kept(V.One.kept.put(_, j, ones), k)); %e : K.Yes(O.Ones.kept(V.One.kept.put(True{}, j, ones), _)); (%Np.get.same(O.One, j, Some{O.One.kept{}}, ones) : {O.One.is_kept(Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones))) == O.One.is_kept(_) : Bool}; {==}))))
    case Nil{} False{} more _:
      K.ff(K.Yes(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Te.and.has2(b, j, old), j, ones)), k)), hk)
    case Con{_, rest2} False{} Nil{} _:
      K.ff(K.Yes(O.Ones.has(V.Ones.kept(rest, more, old, V.One.kept.put(Te.and.has2(b, j, old), j, ones)), k)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+List.length(&2, Bk.Def, rest2), 0n, Equal.sym(Nat, 0n, 1n+List.length(&2, Bk.Def, rest2), hl)))
    case Con{Bk.Def{+j2, +T, +v, +o}, +rest2} False{} Con{+b2, +more2} Sp.And{+h2, ha2}:
      +one = Te.and.has2(b, j, old)
      kept_go(rest2, Sd.Name.is_eq(j2, k), j2, b2, more2, old, V.One.kept.put(one, j, ones), k, {==}, len_tail(Bk.Def{j2, T, v, o}, rest2, b2, more2, hl), ha2, h2, hk, hn)

# a def that the core was asked for, said 1 of, and did not accept before has a 1 of the core that stays
def kept_mark(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, hl: Len(ds, bs), ha: Ones.All(ds, bs), hk: K.Yes(Te.has.names(ds, k)),
  +hn: K.No(Y.Marks.has(k, old))) -> K.Yes(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs ha:
    case Nil{} _ _:
      K.ff(K.Yes(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)), hk)
    case Con{_, rest} Nil{} _:
      K.ft(K.Yes(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)), (%hl : {Nat.is_eq(0n, 0n) == Nat.is_eq(_, 0n) : Bool}; {==}))
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Con{+b, +more} Sp.And{+h1, ha}:
      kept_go(rest, Sd.Name.is_eq(j, k), j, b, more, old, ones, k, {==}, len_tail(Bk.Def{j, T, v, o}, rest, b, more, hl), ha, h1, hk, hn)

# the 1s of the core that stays keep each 1 that stands
def has_kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Ones(), +k: List<&2, Word(8n)>, +h: K.Yes(O.Ones.has(ones, k))) -> K.Yes(O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)):
  match ds bs:
    case Con{d, rest} Con{b, more}:
      +j = L.Def.name(d)
      -t1 = Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)
      +one = Te.and.has2(b, j, old)
      has_kept(rest, more, old, V.One.kept.put(one, j, ones), k, By.bool(one, one2 => K.Yes(O.Ones.has(V.One.kept.put(one2, j, ones), k)), By.bool.of(Sd.Name.is_eq(k, j), b2 => K.Yes(O.Ones.has(t1, k)), +eb => (+e : {k == j : List<&2, Word(8n)>} = Np.name.eq(k, j, eb); %Equal.sym(List<&2, Word(8n)>, k, j, e) : K.Yes(O.One.stands(Nm.Trie.get(O.One, _, t1))); %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, t1), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones)) : K.Yes(O.One.stands(_)); {==}), eb => (%Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, t1), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{O.One.kept{}}, ones, eb)) : K.Yes(O.One.stands(_)); h)), h))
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
      Sp.And<Either<&2, &2, Sp.And<K.Yes(Te.has.names(ds, k)), K.No(Y.Marks.has(k, old))>, K.Yes(Te.or.has(ps, k, os))>, Cover(rest, ds, old, ps, os)>

def known_cover(ks: Names(), +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +os: Ones(), +hl: Len(ds, bs), +ha: Ones.All(ds, bs), hc: Cover(ks, ds, old, ps, os)) ->
  K.Yes(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, os))):
  match ks hc:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Sp.And{Inl{Sp.And{hk, hn}}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Te.or.has(ps, k, n), V.Known.all(rest, ps, n), Bo.or.r(V.Parts.has(ps, k), O.Ones.has(n, k), kept_mark(ds, bs, old, os, k, hl, ha, hk, hn)),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))
    case Con{+k, +rest} Sp.And{Inr{h}, hc}:
      +n = V.Ones.kept(ds, bs, old, os)
      K.and.i(Te.or.has(ps, k, n), V.Known.all(rest, ps, n), K.or_map(V.Parts.has(ps, k), O.Ones.has(os, k), O.Ones.has(n, k), h, e => has_kept(ds, bs, old, os, k, e)),
        known_cover(rest, ps, ds, bs, old, os, hl, ha, hc))

# Each index fits
# ---------------

def fits_le(+n: Nat, +m: Nat, h: K.Yes(Nat.is_le(n, m)), f: K.Yes(V.Index.fits(m))) -> K.Yes(V.Index.fits(n)):
  Lt.index_fits(n, Nu.fits.le(32n, n, m, h, St.index_back(m, f)))
# the defs ds from the index from on fit when the index after the last one fits
def fits_all_of(ds: List<&2, Bk.Def>, +from: Nat, h: K.Yes(V.Index.fits(Nat.add(from, List.length(&2, Bk.Def, ds))))) -> Fits.All(ds, from):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      +n = List.length(&2, Bk.Def, rest)
      +h2 = {(%K.add.succ(from, n) : K.Yes(V.Index.fits(_)); h) : K.Yes(V.Index.fits(1n+Nat.add(from, n)))}
      Sp.And{fits_le(from, 1n+Nat.add(from, n), K.le.succ(from, Nat.add(from, n), K.le.add(from, n)), h2),
        fits_all_of(rest, 1n+from, h2)}

def keep_len(ds: List<&2, Bk.Def>, +ks: Names()) -> K.Yes(Nat.is_le(Te.length.of2(ds, ks), List.length(&2, Bk.Def, ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Th.Names.has(ks, k), b => K.Yes(Nat.is_le(List.length(&2, Bk.Def, Te.if.Def(b, k, T, v, o, rest, ks)), 1n+List.length(&2, Bk.Def, rest))), keep_len(rest, ks), K.le.succ(Te.length.of2(rest, ks), List.length(&2, Bk.Def, rest), keep_len(rest, ks)))

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# Each name of the question is covered
# ------------------------------------

def known_same(same: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: List<&2, Word(8n)>, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +eb: {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == True{} : Bool},
  ih: Is(Th.Names.has(V.Names.known(rest, ps, os), k)) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h: Is(Bool.or(same, Th.Names.has(V.Names.known(rest, ps, os), k)))) ->
  Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match same:
    case True{}:
      %Np.name.eq(j, k, es) : Is(Bool.or(V.Parts.has(ps, _), O.Ones.has(os, _)))
      eb
    case False{}:
      ih(h)

def known_if(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: List<&2, Word(8n)>, +eb: {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == b : Bool},
  ih: Is(Th.Names.has(V.Names.known(rest, ps, os), k)) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h: Is(Th.Names.has(V.Names.known.if(b, j, V.Names.known(rest, ps, os)), k))) ->
  Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match b:
    case True{}:
      known_same(Sd.Name.is_eq(j, k), j, rest, ps, os, k, {==}, eb, ih, h)
    case False{}:
      ih(h)

# a name that is known by the job is known
def known_has(ks0: Names(), +ps: List<&2, V.Part>, +os: Ones(), +k: List<&2, Word(8n)>, h: Is(Th.Names.has(V.Names.known(ks0, ps, os), k))) -> Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))):
  match ks0:
    case Nil{}:
      K.ff(Is(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k))), h)
    case Con{+j, +rest}:
      known_if(Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)), j, rest, ps, os, k, {==}, h2 => known_has(rest, ps, os, k, h2), h)

# a def of ds whose name is in ks is a def of the ones that ks keeps
def keep_has(ds: List<&2, Bk.Def>, +ks: Names(), +k: List<&2, Word(8n)>, hd: K.Yes(Te.has.names(ds, k)), +hk: K.Yes(Th.Names.has(ks, k))) -> K.Yes(Th.Names.has(Te.names.keep(ds, ks), k)):
  match ds:
    case Nil{}:
      K.ff(K.Yes(False{}), hd)
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = Th.Names.has(Te.names.keep(rest, ks), k)
      By.bool.of(Sd.Name.is_eq(n, k), same => @h: K.Yes(Bool.or(same, Te.has.names(rest, k))) -> K.Yes(Th.Names.has(Sl.Defs.names(Te.if.has(ks, n, T, v, o, rest)), k)), +es => By.bool.of(Th.Names.has(ks, n), kept => @h: K.Yes(Bool.or(True{}, Te.has.names(rest, k))) -> K.Yes(Th.Names.has(Sl.Defs.names(Te.if.Def(kept, n, T, v, o, rest, ks)), k)), +ek => h => (%Equal.sym(List<&2, Word(8n)>, L.Def.name(Bk.Def{n, T, v, o}), n, {==}) : K.Yes(Bool.or(Sd.Name.is_eq(_, k), t1)); %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, es) : K.Yes(Bool.or(_, t1)); {==}), ek => h => (+e = Np.name.eq(n, k, es); K.ft(K.Yes(t1), (%ek : {True{} == _ : Bool}; Equal.sym(Bool, Th.Names.has(ks, n), True{}, (%Equal.sym(List<&2, Word(8n)>, n, k, e) : K.Yes(Th.Names.has(ks, _)); hk)))))), es => By.bool.of(Th.Names.has(ks, n), kept => @h: K.Yes(Bool.or(False{}, Te.has.names(rest, k))) -> K.Yes(Th.Names.has(Sl.Defs.names(Te.if.Def(kept, n, T, v, o, rest, ks)), k)), ek => h => (%Equal.sym(List<&2, Word(8n)>, L.Def.name(Bk.Def{n, T, v, o}), n, {==}) : K.Yes(Bool.or(Sd.Name.is_eq(_, k), t1)); Bo.or.r(Sd.Name.is_eq(n, k), t1, keep_has(rest, ks, k, h, hk))), ek => h => keep_has(rest, ks, k, h, hk)))(hd)

# the names of a question that a job of the core that stays asked for, made with what ps and os know, are covered
def cover_of(ks: Names(), +ds: List<&2, Bk.Def>, +a: Names(), +step: Nat, +ps: List<&2, V.Part>, +os: Ones(), +p: V.Part, hw: K.Yes(Te.within.names3(ks, ds)), ha: K.Yes(Th.Names.within(ks, a))) ->
  Cover(ks, D.Defs.keep(ds, a), V.Part.s(V.Part.known(step, ps, os, p)), ps, os):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      -t2 = K.Yes(Te.or.has(ps, k, os))
      +t1 = Y.Marks.has(k, V.Part.s(V.Part.known(step, ps, os, p)))
      +hw = hw
      +ha = ha
      Sp.And{By.bool.of(t1, b => Either<&2, &2, Sp.And<K.Yes(Th.Names.has(Te.names.keep(ds, a), k)), K.No(t1)>, t2>, +eb => Inr{{\{Zero: \{V.Part: +ks0 => _ => h2 => known_has(ks0, ps, os, k, (%Ck.marks(V.Names.known(ks0, ps, os), k) : K.Yes(_); h2)); \{}}; \{Succ: _ => \{V.Part: _ => _ => h2 => K.ff(t2, h2); \{}}; \{}}} : @+step2: Nat -> @p2: V.Part -> @h2: K.Yes(Y.Marks.has(k, V.Part.s(V.Part.known(step2, ps, os, p2)))) -> t2}(step, p, eb)}, eb => Inl{Sp.And{keep_has(ds, a, k, K.and.l(Te.has.names(ds, k), Te.within.names3(rest, ds), hw), K.and.l(Th.Names.has(a, k), Th.Names.within(rest, a), ha)), eb}}),
        cover_of(rest, ds, a, step, ps, os, p, K.and.r(Te.has.names(ds, k), Te.within.names3(rest, ds), hw), K.and.r(Th.Names.has(a, k), Th.Names.within(rest, a), ha))}
