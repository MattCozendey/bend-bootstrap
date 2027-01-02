# The engine: what differs after a move
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../impl.bend as Eg
import ./sets.bend as St
import ./same.bend as Sm
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# the names whose defs, and those whose signatures, are others
def Ds(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.defs(r))

def Ss(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.sigs(r))

def Goods(r: Eg.Diff) -> Data:
  K1.P2(St.Good(Eg.Diff.defs(r)), St.Good(Eg.Diff.sigs(r)))

def def.goods(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +h: Maybe<&2, Nv.Sig>, r: Eg.Diff, +g: Goods(r)) -> Goods(Eg.Diff.def(b, k, f, h, r)):
  match b r:
    case True{} r0:
      g
    case False{} Eg.Diff{+ks, +ss}:
      {\{True: r02 => g2 => g2; \{False: \{Eg.Diff: +ks2 => +ss2 => +g2 => Tuple{K1.p2.fst(St.Good(ks2), St.Good(ss2), g2), St.add.good(k, ss2, K1.p2.snd(St.Good(ks2), St.Good(ss2), g2))}; \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+g2: Goods(r2) -> Goods(Eg.Diff.sig(b2, k, r2))}(Eg.Sig.same(f, h), Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K1.p2.fst(St.Good(ks), St.Good(ss), g)), K1.p2.snd(St.Good(ks), St.Good(ss), g)})

def sig.ds(b: Bool, +k: List<&2, Word(8n)>, r: Eg.Diff, -j: List<&2, Word(8n)>, h: St.In(Ds(r), j)) -> St.In(Ds(Eg.Diff.sig(b, k, r)), j):
  match b r:
    case True{} r0:
      h
    case False{} Eg.Diff{_, _}:
      h

# All names
# ---------

def of.goods(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +g: Goods(r)) -> Goods(Eg.Diff.of(js, es, fg, ds, sg, r)):
  match js:
    case Nil{}:
      g
    case Con{+k, +rest}:
      of.goods(rest, es, fg, ds, sg, Te.def.same(k, es, ds, fg, sg, r),
        def.goods(Te.same.get(k, es, ds), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g))

def of.ds(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ds(r), j)) -> St.In(Ds(Eg.Diff.of(js, es, fg, ds, sg, r)), j):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      of.ds(rest, es, fg, ds, sg, Te.def.same(k, es, ds, fg, sg, r), j,
        {\{True: r0 => h2 => h2; \{False: \{Eg.Diff: +ks => ss => h2 => sig.ds(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, j, St.add.keep(k, ks, j, h2)); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @h2: St.In(Ds(r2), j) -> St.In(Ds(Eg.Diff.def(b2, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r2)), j)}(Te.same.get(k, es, ds), r, h))

def of.ss(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ss(r), j)) -> St.In(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      of.ss(rest, es, fg, ds, sg, Te.def.same(k, es, ds, fg, sg, r), j,
        {\{True: r0 => h3 => h3; \{False: \{Eg.Diff: ks => ss => h3 => {\{True: r02 => h2 => h2; \{False: \{Eg.Diff: _ => ss2 => h2 => St.add.keep(k, ss2, j, h2); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @h2: St.In(Ss(r2), j) -> St.In(Ss(Eg.Diff.sig(b2, k, r2)), j)}(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), Eg.Diff{Eg.Picked.add(k, ks), ss}, h3); \{}}; \{}}} : @b3: Bool -> @r3: Eg.Diff -> @h3: St.In(Ss(r3), j) -> St.In(Ss(Eg.Diff.def(b3, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r3)), j)}(Te.same.get(k, es, ds), r, h))

# FACT: a name of js that is not in the set has the same def in both maps
def of.def(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), +o: St.Out(Ds(Eg.Diff.of(js, es, fg, ds, sg, r)), j)) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}, i)
    case Con{+k, +rest}:
      +t6 = Nm.Trie.get(Nv.Sig, k, sg)
      +t5 = Nm.Trie.get(Nv.Sig, k, fg)
      +t4 = Nm.Trie.get(Bk.Def, k, ds)
      +t3 = Nm.Trie.get(Bk.Def, k, es)
      +t2 = Te.def.same(k, es, ds, fg, sg, r)
      -t1 = Ds(Eg.Diff.of(rest, es, fg, ds, sg, t2))
      By.bool.of(Sd.Name.is_eq(k, j), c => @i2: K1.Yes(Bool.or(c, Sd.Names.has(rest, j))) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}, +e => i2 => (%Np.name.eq(k, j, e) : {Nm.Trie.get(Bk.Def, _, es) == Nm.Trie.get(Bk.Def, _, ds) : Maybe<&2, Bk.Def>}; By.bool.of(Te.same.get(k, es, ds), b => {t3 == t4 : Maybe<&2, Bk.Def>}, +e2 => Sm.defs.eq(t3, t4, e2), e2 => K1.no.both({t3 == t4 : Maybe<&2, Bk.Def>}, Sd.Names.has(t1, k), of.ds(rest, es, fg, ds, sg, t2, k, {\{True: r0 => o2 => e3 => K1.ft(St.In(Ds(r0), k), e3); \{False: \{Eg.Diff: +ks => +ss => o2 => e3 => sig.ds(Eg.Sig.same(t5, t6), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, k, St.add.here(k, ks, K1.p2.fst(St.Good(ks), St.Good(ss), o2))); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+o2: Goods(r2) -> @e3: K1.No(b2) -> St.In(Ds(Eg.Diff.def(b2, k, t5, t6, r2)), k)}(Te.same.get(k, es, ds), r, g, e2)), (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)) : St.Out(t1, _); o : St.Out(t1, k))))), e => i2 => of.def(rest, es, fg, ds, sg, t2, j, def.goods(Te.same.get(k, es, ds), k, t5, t6, r, g), i2, o))(i)

# FACT: a name of js that is not in the set of signatures has the same one in both
def of.sig(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), +o: St.Out(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j),
  +h1: {Nm.Trie.get(Nv.Sig, j, fg) == Te.of.get(j, es) : Maybe<&2, Nv.Sig>}, +h2: {Nm.Trie.get(Nv.Sig, j, sg) == Te.of.get(j, ds) : Maybe<&2, Nv.Sig>}) -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      K1.ff({Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}, i)
    case Con{+k, +rest}:
      +t5 = Te.same.get(k, es, ds)
      +t4 = Te.def.same(k, es, ds, fg, sg, r)
      -t3 = Ss(Eg.Diff.of(rest, es, fg, ds, sg, t4))
      +t2 = Nm.Trie.get(Nv.Sig, k, sg)
      +t1 = Nm.Trie.get(Nv.Sig, k, fg)
      By.bool.of(Sd.Name.is_eq(k, j), c => @i2: K1.Yes(Bool.or(c, Sd.Names.has(rest, j))) -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}, +e => i2 => (+q = Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)); %Np.name.eq(k, j, e) : {Nm.Trie.get(Nv.Sig, _, fg) == Nm.Trie.get(Nv.Sig, _, sg) : Maybe<&2, Nv.Sig>}; {\{True: _ => e3 => f2 => (%Equal.sym(Maybe<&2, Nv.Sig>, t2, Te.of.get(k, ds), (%q : {Nm.Trie.get(Nv.Sig, _, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, ds)) : Maybe<&2, Nv.Sig>}; h2 : {t2 == Te.of.get(k, ds) : Maybe<&2, Nv.Sig>})) : {t1 == _ : Maybe<&2, Nv.Sig>}; %Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), e3) : {t1 == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; (%q : {Nm.Trie.get(Nv.Sig, _, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, es)) : Maybe<&2, Nv.Sig>}; h1 : {t1 == Te.of.get(k, es) : Maybe<&2, Nv.Sig>})); \{False: \{True: e3 => f2 => Sm.sigs.eq(t1, t2, f2); \{False: e3 => f2 => K1.no.both({t1 == t2 : Maybe<&2, Nv.Sig>}, Sd.Names.has(t3, k), of.ss(rest, es, fg, ds, sg, t4, k, {\{True: r0 => o3 => d2 => K1.ft(St.In(Ss(r0), k), d2); \{False: \{Eg.Diff: +ks => +ss => +o3 => d2 => {\{True: r02 => o2 => e2 => K1.ft(St.In(Ss(r02), k), e2); \{False: \{Eg.Diff: ks2 => +ss2 => o2 => e2 => St.add.here(k, ss2, K1.p2.snd(St.Good(ks2), St.Good(ss2), o2)); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+o2: Goods(r2) -> @e2: K1.No(b2) -> St.In(Ss(Eg.Diff.sig(b2, k, r2)), k)}(Eg.Sig.same(t1, t2), Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K1.p2.fst(St.Good(ks), St.Good(ss), o3)), K1.p2.snd(St.Good(ks), St.Good(ss), o3)}, f2); \{}}; \{}}} : @b3: Bool -> @r3: Eg.Diff -> @+o3: Goods(r3) -> @d2: K1.No(b3) -> St.In(Ss(Eg.Diff.def(b3, k, t1, t2, r3)), k)}(t5, r, g, e3)), (%q : St.Out(t3, _); o : St.Out(t3, k))); \{}}}; \{}}} : @b4: Bool -> @c2: Bool -> @+e3: {t5 == b4 : Bool} -> @+f2: {Eg.Sig.same(t1, t2) == c2 : Bool} -> {t1 == t2 : Maybe<&2, Nv.Sig>}}(t5, Eg.Sig.same(t1, t2), {==}, {==})), e => i2 => of.sig(rest, es, fg, ds, sg, t4, j, def.goods(t5, k, t1, t2, r, g), i2, o, h1, h2))(i)
