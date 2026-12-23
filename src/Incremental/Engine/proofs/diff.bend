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

# the names whose defs, and those whose signatures, are others
def Ds(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.defs(r))

def Ss(r: Eg.Diff) -> List<&2, List<&2, Word(8n)>>:
  Eg.Picked.names(Eg.Diff.sigs(r))

def Goods(r: Eg.Diff) -> Data:
  K.P2(St.Good(Eg.Diff.defs(r)), St.Good(Eg.Diff.sigs(r)))

# One name
# --------

def sig.goods(b: Bool, +k: List<&2, Word(8n)>, r: Eg.Diff, +g: Goods(r)) -> Goods(Eg.Diff.sig(b, k, r)):
  match b r:
    case True{} r0:
      g
    case False{} Eg.Diff{+ks, +ss}:
      Tuple{K.p2.fst(St.Good(ks), St.Good(ss), g), St.add.good(k, ss, K.p2.snd(St.Good(ks), St.Good(ss), g))}

def def.goods(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +h: Maybe<&2, Nv.Sig>, r: Eg.Diff, +g: Goods(r)) -> Goods(Eg.Diff.def(b, k, f, h, r)):
  match b r:
    case True{} r0:
      g
    case False{} Eg.Diff{+ks, +ss}:
      sig.goods(Eg.Sig.same(f, h), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), g)), K.p2.snd(St.Good(ks), St.Good(ss), g)})

def sig.ds(b: Bool, +k: List<&2, Word(8n)>, r: Eg.Diff, -j: List<&2, Word(8n)>, h: St.In(Ds(r), j)) -> St.In(Ds(Eg.Diff.sig(b, k, r)), j):
  match b r:
    case True{} r0:
      h
    case False{} Eg.Diff{_, _}:
      h

def sig.ss(b: Bool, +k: List<&2, Word(8n)>, r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ss(r), j)) -> St.In(Ss(Eg.Diff.sig(b, k, r)), j):
  match b r:
    case True{} r0:
      h
    case False{} Eg.Diff{_, +ss}:
      St.add.keep(k, ss, j, h)

def def.ds(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +g: Maybe<&2, Nv.Sig>, r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ds(r), j)) -> St.In(Ds(Eg.Diff.def(b, k, f, g, r)), j):
  match b r:
    case True{} r0:
      h
    case False{} Eg.Diff{+ks, +ss}:
      sig.ds(Eg.Sig.same(f, g), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, j, St.add.keep(k, ks, j, h))

def def.ss(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +g: Maybe<&2, Nv.Sig>, r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ss(r), j)) -> St.In(Ss(Eg.Diff.def(b, k, f, g, r)), j):
  match b r:
    case True{} r0:
      h
    case False{} Eg.Diff{+ks, +ss}:
      sig.ss(Eg.Sig.same(f, g), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, j, h)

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
        def.ds(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, j, h))

def of.ss(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, h: St.In(Ss(r), j)) -> St.In(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      of.ss(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j,
        def.ss(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, j, h))

# What the test finds
# -------------------

# a name whose def is another one is in the set
def def.now(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +g: Maybe<&2, Nv.Sig>, r: Eg.Diff, +o: Goods(r), e: {b == False{} : Bool}) -> St.In(Ds(Eg.Diff.def(b, k, f, g, r)), k):
  match b r:
    case True{} r0:
      K.ft(St.In(Ds(r0), k), e)
    case False{} Eg.Diff{+ks, +ss}:
      sig.ds(Eg.Sig.same(f, g), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, k, St.add.here(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), o)))

def sig.now(b: Bool, +k: List<&2, Word(8n)>, r: Eg.Diff, +o: Goods(r), e: {b == False{} : Bool}) -> St.In(Ss(Eg.Diff.sig(b, k, r)), k):
  match b r:
    case True{} r0:
      K.ft(St.In(Ss(r0), k), e)
    case False{} Eg.Diff{+ks, +ss}:
      St.add.here(k, ss, K.p2.snd(St.Good(ks), St.Good(ss), o))

def def.sig(b: Bool, +k: List<&2, Word(8n)>, +f: Maybe<&2, Nv.Sig>, +g: Maybe<&2, Nv.Sig>, r: Eg.Diff, +o: Goods(r), d: {b == False{} : Bool}, e: {Eg.Sig.same(f, g) == False{} : Bool}) -> St.In(Ss(Eg.Diff.def(b, k, f, g, r)), k):
  match b r:
    case True{} r0:
      K.ft(St.In(Ss(r0), k), d)
    case False{} Eg.Diff{+ks, +ss}:
      sig.now(Eg.Sig.same(f, g), k, Eg.Diff{Eg.Picked.add(k, ks), ss}, Tuple{St.add.good(k, ks, K.p2.fst(St.Good(ks), St.Good(ss), o)), K.p2.snd(St.Good(ks), St.Good(ss), o)}, e)

def no.both(-X: Type, -b: Bool, h: {b == True{} : Bool}, o: {b == False{} : Bool}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), o))

def of.def.here(b: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +g: Goods(r), +e: {Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)) == b : Bool},
  o: St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k)) -> {Nm.Trie.get(Bk.Def, k, es) == Nm.Trie.get(Bk.Def, k, ds) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), e)
    case False{}:
      no.both({Nm.Trie.get(Bk.Def, k, es) == Nm.Trie.get(Bk.Def, k, ds) : Maybe<&2, Bk.Def>}, Eg.Names.has(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k),
        of.ds(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k, def.now(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g, e)), o)

def of.def.if(c: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), +e: {Sd.Name.is_eq(k, j) == c : Bool}, i: {Bool.or(c, Eg.Names.has(rest, j)) == True{} : Bool},
  o: St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), j),
  next: St.In(rest, j) -> St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), j) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}:
  match c:
    case True{}:
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Bk.Def, _, es) == Nm.Trie.get(Bk.Def, _, ds) : Maybe<&2, Bk.Def>}
      of.def.here(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, rest, es, fg, ds, sg, r, g, {==},
        (%Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e)) : St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), _); o : St.Out(Ds(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k)))
    case False{}:
      next(i, o)

# FACT: a name of js that is not in the set has the same def in both maps
def of.def(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), o: St.Out(Ds(Eg.Diff.of(js, es, fg, ds, sg, r)), j)) -> {Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, j, es) == Nm.Trie.get(Bk.Def, j, ds) : Maybe<&2, Bk.Def>}, i)
    case Con{+k, +rest}:
      of.def.if(Sd.Name.is_eq(k, j), k, rest, es, fg, ds, sg, r, j, g, {==}, i, o, x => y => of.def(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j,
        def.goods(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g), x, y))

def of.sig.here(b: Bool, c: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +g: Goods(r), +e: {Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)) == b : Bool}, +f: {Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)) == c : Bool},
  o: St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k), h1: {Nm.Trie.get(Nv.Sig, k, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, es)) : Maybe<&2, Nv.Sig>}, h2: {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, fg) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}:
  match b c:
    case True{} _:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, sg), Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)), h2) : {Nm.Trie.get(Nv.Sig, k, fg) == _ : Maybe<&2, Nv.Sig>}
      %Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), e) : {Nm.Trie.get(Nv.Sig, k, fg) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
      h1
    case False{} True{}:
      Sm.sigs.eq(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), f)
    case False{} False{}:
      no.both({Nm.Trie.get(Nv.Sig, k, fg) == Nm.Trie.get(Nv.Sig, k, sg) : Maybe<&2, Nv.Sig>}, Eg.Names.has(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k),
        of.ss(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), k, def.sig(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g, e, f)), o)

def of.sig.if(c: Bool, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), +e: {Sd.Name.is_eq(k, j) == c : Bool}, i: {Bool.or(c, Eg.Names.has(rest, j)) == True{} : Bool},
  o: St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), j), h1: {Nm.Trie.get(Nv.Sig, j, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, es)) : Maybe<&2, Nv.Sig>}, h2: {Nm.Trie.get(Nv.Sig, j, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, ds)) : Maybe<&2, Nv.Sig>},
  next: St.In(rest, j) -> St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), j) -> {Nm.Trie.get(Nv.Sig, j, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, es)) : Maybe<&2, Nv.Sig>} -> {Nm.Trie.get(Nv.Sig, j, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, ds)) : Maybe<&2, Nv.Sig>} ->
    {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}) -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}:
  match c:
    case True{}:
      +q = Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e))
      %Np.name.eq(k, j, e) : {Nm.Trie.get(Nv.Sig, _, fg) == Nm.Trie.get(Nv.Sig, _, sg) : Maybe<&2, Nv.Sig>}
      of.sig.here(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), Eg.Sig.same(Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg)), k, rest, es, fg, ds, sg, r, g, {==}, {==},
        (%q : St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), _); o : St.Out(Ss(Eg.Diff.of(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r))), k)),
        (%q : {Nm.Trie.get(Nv.Sig, _, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, es)) : Maybe<&2, Nv.Sig>}; h1 : {Nm.Trie.get(Nv.Sig, k, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, es)) : Maybe<&2, Nv.Sig>}),
        (%q : {Nm.Trie.get(Nv.Sig, _, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, _, ds)) : Maybe<&2, Nv.Sig>}; h2 : {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, ds)) : Maybe<&2, Nv.Sig>}))
    case False{}:
      next(i, o, h1, h2)

# FACT: a name of js that is not in the set of signatures has the same one in both
def of.sig(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +fg: Nm.Trie<Nv.Sig>, +ds: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +r: Eg.Diff, +j: List<&2, Word(8n)>, +g: Goods(r), i: St.In(js, j), o: St.Out(Ss(Eg.Diff.of(js, es, fg, ds, sg, r)), j),
  h1: {Nm.Trie.get(Nv.Sig, j, fg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, es)) : Maybe<&2, Nv.Sig>}, h2: {Nm.Trie.get(Nv.Sig, j, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, j, ds)) : Maybe<&2, Nv.Sig>}) -> {Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}:
  match js:
    case Nil{}:
      K.ff({Nm.Trie.get(Nv.Sig, j, fg) == Nm.Trie.get(Nv.Sig, j, sg) : Maybe<&2, Nv.Sig>}, i)
    case Con{+k, +rest}:
      of.sig.if(Sd.Name.is_eq(k, j), k, rest, es, fg, ds, sg, r, j, g, {==}, i, o, h1, h2, x => y => u => v => of.sig(rest, es, fg, ds, sg, Eg.Diff.def(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r), j,
        def.goods(Eg.Def.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds)), k, Nm.Trie.get(Nv.Sig, k, fg), Nm.Trie.get(Nv.Sig, k, sg), r, g), x, y, u, v))
