# The engine: what differs after a move
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./same.bend as Sm
import ../../../Shared/proofs/split.bend as By

# the names whose defs, and those whose signatures, are others
def Ds(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.defs(r))

def Ss(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.sigs(r))

def Goods(r: Eg.Diff) -> Data:
  K.P2(St.Good(Eg.Diff.defs(r)), St.Good(Eg.Diff.sigs(r)))

def def.goods(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +h: Maybe<&2, Nv.Sig>, r: Eg.Diff, +g: Goods(r)) -> Goods(Eg.Diff.def(b, k, f, h, r)):
  match b r:
    case True{} r0:
      g
    case False{} Eg.Diff{+ks, +ss}:
      {\{True: r02 => +g2 => g2; \{False: \{Eg.Diff: +ks2 => +ss2 => +g2 => Tuple{K.p2.fst(St.Good(ks2), St.Good(ss2), g2), St.add.good(k, ss2, K.p2.snd(St.Good(ks2), St.Good(ss2), g2))}; \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+g2: Goods(r2) -> Goods(Eg.Diff.sig(b2, k, r2))}(Eg.Sig.same(f, h), Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), g)), K.p2.snd(St.Good(ks), St.Good(ss), g)})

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
      of.goods(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r),
        def.goods(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g))

def of.ds(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ds(r), j)) -> St.In(Ds(Eg.Diff.of(js, es, fg, ds, sg, r)), j):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      of.ds(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j,
        {\{True: r0 => h2 => h2; \{False: \{Eg.Diff: +ks => +ss => h2 => sig.ds(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, j, St.add.keep(k, ks, j, h2)); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @h2: St.In(Ds(r2), j) -> St.In(Ds(Eg.Diff.def(b2, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r2)), j)}(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), r, h))

def of.ss(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ss(r), j)) -> St.In(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      of.ss(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j,
        {\{True: r0 => h3 => h3; \{False: \{Eg.Diff: +ks => +ss => h3 => {\{True: r02 => h2 => h2; \{False: \{Eg.Diff: _ => +ss2 => h2 => St.add.keep(k, ss2, j, h2); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @h2: St.In(Ss(r2), j) -> St.In(Ss(Eg.Diff.sig(b2, k, r2)), j)}(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), Eg.Diff{Eg.Picked.add(k, ks), ss}, h3); \{}}; \{}}} : @b3: Bool -> @r3: Eg.Diff -> @h3: St.In(Ss(r3), j) -> St.In(Ss(Eg.Diff.def(b3, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r3)), j)}(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), r, h))

def no.both(-X: Type, -b: Bool, h: {b == True{} : Bool}, o: {b == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), o))

# FACT: a name of js that is not in the set has the same def in both maps
def of.def(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), +o: St.Out(Ds(Eg.Diff.of(js, es, fg, ds, sg, r)), j)) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}, i)
    case Con{+k, +rest}:
      By.bool.of(Sd.Name.is_eq(k, j), c => @i2: {Bool.or(c, Eg.Names.has(rest, j)) == True{} : Bool} -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}, +e => i2 => (%Np.name.eq(k, j, e) : {Nm.Trie.get(Bk.Def, _, es) == Nm.Trie.get(Bk.Def, _, ds) : Maybe<&2, Bk.Def>}; By.bool.of(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), b => {Nm.Trie.get(Bk.Def, k, es) == Nm.Trie.get(Bk.Def, k, ds) : Maybe<&2, Bk.Def>}, +e2 => Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), e2), +e2 => no.both({Nm.Trie.get(Bk.Def, k, es) == Nm.Trie.get(Bk.Def, k, ds) : Maybe<&2, Bk.Def>}, Eg.Names.has(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k), of.ds(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k, {\{True: r0 => +o2 => e3 => K.ft(St.In(Ds(r0), k), e3); \{False: \{Eg.Diff: +ks => +ss => +o2 => e3 => sig.ds(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, k, St.add.here(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), o2))); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+o2: Goods(r2) -> @e3: {b2 == False{} : Bool} -> St.In(Ds(Eg.Diff.def(b2, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r2)), k)}(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), r, g, e2)), (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)) : St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), _); o : St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k))))), +e => i2 => of.def(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j, def.goods(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g), i2, o))(i)

# FACT: a name of js that is not in the set of signatures has the same one in both
def of.sig(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), +o: St.Out(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j),
  +h1: {Nm.Trie.get(Nv.Sig, j, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, es)) : Maybe<&2, Nv.Sig>}, +h2: {Nm.Trie.get(Nv.Sig, j, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, ds)) : Maybe<&2, Nv.Sig>}) -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}, i)
    case Con{+k, +rest}:
      By.bool.of(Sd.Name.is_eq(k, j), c => @i2: {Bool.or(c, Eg.Names.has(rest, j)) == True{} : Bool} -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}, +e => i2 => (+q = Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)); %Np.name.eq(k, j, e) : {Nm.Trie.get(Nv.Sig, _, fg) == Nm.Trie.get(Nv.Sig, _, sg) : Maybe<&2, Nv.Sig>}; {\{True: _ => +e3 => +f2 => (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)), (%q : {Nm.Trie.get(Nv.Sig, _, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, ds)) : Maybe<&2, Nv.Sig>}; h2 : {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>})) : {Nm.Trie.get(Nv.Sig, k, fg) == _ : Maybe<&2, Nv.Sig>}; %Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), e3) : {Nm.Trie.get(Nv.Sig, k, fg) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; (%q : {Nm.Trie.get(Nv.Sig, _, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, es)) : Maybe<&2, Nv.Sig>}; h1 : {Nm.Trie.get(Nv.Sig, k, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, es)) : Maybe<&2, Nv.Sig>})); \{False: \{True: +e3 => +f2 => Sm.sigs.eq(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), f2); \{False: +e3 => +f2 => no.both({Nm.Trie.get(Nv.Sig, k, fg) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}, Eg.Names.has(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k), of.ss(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k, {\{True: r0 => +o3 => d2 => K.ft(St.In(Ss(r0), k), d2); \{False: \{Eg.Diff: +ks => +ss => +o3 => d2 => {\{True: r02 => +o2 => e2 => K.ft(St.In(Ss(r02), k), e2); \{False: \{Eg.Diff: +ks2 => +ss2 => +o2 => e2 => St.add.here(k, ss2, K.p2.snd(St.Good(ks2), St.Good(ss2), o2)); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Diff -> @+o2: Goods(r2) -> @e2: {b2 == False{} : Bool} -> St.In(Ss(Eg.Diff.sig(b2, k, r2)), k)}(Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), o3)), K.p2.snd(St.Good(ks), St.Good(ss), o3)}, f2); \{}}; \{}}} : @b3: Bool -> @r3: Eg.Diff -> @+o3: Goods(r3) -> @d2: {b3 == False{} : Bool} -> St.In(Ss(Eg.Diff.def(b3, k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r3)), k)}(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), r, g, e3)), (%q : St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), _); o : St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k))); \{}}}; \{}}} : @b4: Bool -> @c2: Bool -> @+e3: {Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)) == b4 : Bool} -> @+f2: {Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)) == c2 : Bool} -> {Nm.Trie.get(Nv.Sig, k, fg) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}}(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), {==}, {==})), +e => i2 => of.sig(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j, def.goods(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g), i2, o, h1, h2))(i)
