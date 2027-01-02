# The engine: the Iface that a move does again
# ============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Code/impl.bend as Cd
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/code.bend as Co
import ../impl.bend as Eg
import ./sets.bend as St
import ./same.bend as Sm
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# The test
# --------

# what a def does with numbers, for the ones that name it
def info.code(+d0: Bk.Def, fd: Bool, fg: Nm.Trie<Nv.Sig>, es: Nm.Trie<Bk.Def>) -> Fc.Info:
  Fc.Def.info(d0, u2 => Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)))

def same.get(+k: List<&2, Word(8n)>, es: Nm.Trie<(Bk.Def)>, ds: Nm.Trie<(Bk.Def)>, ss: Eg.Picked) -> Bool:
  Eg.Small.same(Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss)

def of.get(k: List<&2, Word(8n)>, +ds: Nm.Trie<(Bk.Def)>, fd: Bool, sg: Nm.Trie<Nv.Sig>) -> Maybe<&2, Bd.Iface>:
  Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), fd, sg, ds)

def Info.arith(i: Fc.Info) -> Maybe<&2, Fc.Arith>:
  match i:
    case Fc.Info{_, _, _, a, _}:
      a

def Iface.arith(i: Maybe<&2, Bd.Iface>) -> Maybe<&2, Fc.Arith>:
  match i:
    case Some{Bd.Iface{i0, _}}:
      Info.arith(i0)
    case None{}:
      i

# what the test takes for equal is equal, when that is so for small defs that are
# no primitives
def iface.eq(i: Maybe<&2, Bd.Iface>, j: Maybe<&2, Bd.Iface>, -s: Bool, +h: K1.Yes(Eg.Iface.same(i, j, u => s)),
  f: K1.Yes(s) -> {Iface.arith(i) == None{} : Maybe<&2, Fc.Arith>} -> {Iface.arith(j) == None{} : Maybe<&2, Fc.Arith>} -> {i == j : Maybe<&2, Bd.Iface>}) -> {i == j : Maybe<&2, Bd.Iface>}:
  match i j:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Nil{}}} None{}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{+xd, +xw, None{}, None{}, +xl}, Nil{}}} Some{Bd.Iface{Fc.Info{+yd, +yw, None{}, None{}, +yl}, Nil{}}}:
      +t2 = Eg.Flags.same(xd, yd)
      +t1 = K1.and.l(Bool.and(t2, Nat.is_eq(xw, yw)), Sd.Bool.is_eq(xl, yl), h)
      %Sm.flags.eq(xd, yd, K1.and.l(t2, Nat.is_eq(xw, yw), t1)) : {i == Some{Bd.Iface{Fc.Info{_, yw, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}
      %K1.eq.nat(xw, yw, K1.and.r(t2, Nat.is_eq(xw, yw), t1)) : {i == Some{Bd.Iface{Fc.Info{xd, _, None{}, None{}, yl}, Nil{}}} : Maybe<&2, Bd.Iface>}
      %Sm.bool.eq(xl, yl, K1.and.r(Bool.and(t2, Nat.is_eq(xw, yw)), Sd.Bool.is_eq(xl, yl), h)) : {i == Some{Bd.Iface{Fc.Info{xd, xw, None{}, None{}, _}, Nil{}}} : Maybe<&2, Bd.Iface>}
      {==}
    case Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Nil{}}} Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Con{_, _}}}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Nil{}}} Some{Bd.Iface{Fc.Info{_, _, None{}, Some{_}, _}, _}}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Nil{}}} Some{Bd.Iface{Fc.Info{_, _, Some{_}, _, _}, _}}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, None{}, None{}, _}, Con{_, _}}} _:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, None{}, Some{_}, _}, _}} _:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}} None{}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}} Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}}:
      f(h, {==}, {==})
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}} Some{Bd.Iface{Fc.Info{_, _, Some{_}, Some{_}, _}, _}}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, None{}, _}, _}} Some{Bd.Iface{Fc.Info{_, _, None{}, _, _}, _}}:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)
    case Some{Bd.Iface{Fc.Info{_, _, Some{_}, Some{_}, _}, _}} _:
      K1.ff({i == j : Maybe<&2, Bd.Iface>}, h)

def arith.info(i: Fc.Info, +d: Bk.Def) -> {Iface.arith(Some{Bd.Iface.of(i, d)}) == Info.arith(i) : Maybe<&2, Fc.Arith>}:
  match i:
    case Fc.Info{+ds, +w, +b, +a, +il}:
      match b:
        case Some{Fc.Body.rec{_, _}}:
          {==}
        case Some{Fc.Body{_, _}}:
          {==}
        case Some{Fc.Body.val{_}}:
          {==}
        case None{}:
          {==}

# only what a def does with numbers comes from what Prims says
def info.eq(d: Bk.Def, +c: Cd.Def, +p: Maybe<&2, Pm.Prim>, +q: Maybe<&2, Pm.Prim>, h: {Info.arith(Fc.Def.info(d, u => c, p)) == Info.arith(Fc.Def.info(d, u => c, q)) : Maybe<&2, Fc.Arith>}) -> {Fc.Def.info(d, u => c, p) == Fc.Def.info(d, u => c, q) : Fc.Info}:
  match d:
    case Bk.Def{_, _, _, _}:
      -t1 = Fc.Def.info(d, u => c, p)
      %h : {t1 == Fc.Info{{\{Fc.Info: ds => _ => _ => _ => _ => ds; \{}} : @i2: Fc.Info -> List<&2, Bool>}(t1), {\{Fc.Info: _ => w => _ => _ => _ => w; \{}} : @i3: Fc.Info -> Nat}(t1), {\{Fc.Info: _ => _ => b => _ => _ => b; \{}} : @i4: Fc.Info -> Maybe<&2, Fc.Body>}(t1), _, {\{Fc.Info: _ => _ => _ => _ => c2 => c2; \{}} : @i5: Fc.Info -> Bool}(t1)} : Fc.Info}
      {==}

# fe is fd, when the test says so
def fd.eq(a: Bool, b: Bool, h: K1.Yes(Sd.Bool.is_eq(a, b))) -> {b == a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K1.ff({b == a : Bool}, h)
    case False{} True{}:
      K1.ff({b == a : Bool}, h)

# The loop
# --------

def if.other(b: Bool, +k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Eg.Ifaces, +j: List<&2, Word(8n)>, n: K1.No(Sd.Name.is_eq(k, j))) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, i, r))) == Te.get.trie(j, r) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} r0:
      {==}
    case False{} Eg.Ifaces{+ifs, _}:
      Np.get.other(Bd.Iface, j, k, i, ifs, Np.name.sym(k, j, n))

def if.changed(b: Bool, +k: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Eg.Ifaces, +j: List<&2, Word(8n)>, o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.if(b, k, i, r)), j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, i, r))) == Te.get.trie(j, r) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} r0:
      {==}
    case False{} Eg.Ifaces{+ifs, +cs}:
      Np.get.other(Bd.Iface, j, k, i, ifs, Np.name.sym(k, j, K1.or.l(Sd.Name.is_eq(k, j), Sd.Names.has(cs, j), o)))

def redo.cs(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)), j)) -> St.Out(Eg.Ifaces.changed(r), j):
  match js:
    case Nil{}:
      o
    case Con{+k, +rest}:
      {\{True: r0 => o2 => o2; \{False: \{Eg.Ifaces: _ => cs => o2 => K1.or.r(Sd.Name.is_eq(k, j), Sd.Names.has(cs, j), o2); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Ifaces -> @o2: St.Out(Eg.Ifaces.changed(Eg.Ifaces.if(b2, k, of.get(k, ds, fd, sg), r2)), j) -> St.Out(Eg.Ifaces.changed(r2), j)}(Eg.Iface.same(Te.get.trie(k, r), of.get(k, ds, fd, sg), u => Bool.and(same, same.get(k, es, ds, ss))), r, redo.cs(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(k, of.get(k, ds, fd, sg), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r), j, o))

# FACT: a name that is not among the changed ones has the Iface that it had
def redo.changed(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, +o: St.Out(Eg.Ifaces.changed(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)), j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r))) == Te.get.trie(j, r) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Eg.Ifaces.step(k, of.get(k, ds, fd, sg), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r)
      %if.changed(Eg.Iface.same(Te.get.trie(k, r), of.get(k, ds, fd, sg), u => Bool.and(same, same.get(k, es, ds, ss))), k, of.get(k, ds, fd, sg), r, j, redo.cs(rest, es, ds, fd, same, sg, ss, t1, j, o)) : {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, same, sg, ss, t1))) == _ : Maybe<&2, Bd.Iface>}
      redo.changed(rest, es, ds, fd, same, sg, ss, t1, j, o)

# FACT: a name that is not done again has the Iface that it had
def redo.out(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, +o: St.Out(js, j)) -> {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r))) == Te.get.trie(j, r) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Eg.Ifaces.step(k, of.get(k, ds, fd, sg), Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, same, r)
      %if.other(Eg.Iface.same(Te.get.trie(k, r), of.get(k, ds, fd, sg), u => Bool.and(same, same.get(k, es, ds, ss))), k, of.get(k, ds, fd, sg), r, j, K1.or.l(Sd.Name.is_eq(k, j), Sd.Names.has(rest, j), o)) : {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, same, sg, ss, t1))) == _ : Maybe<&2, Bd.Iface>}
      redo.out(rest, es, ds, fd, same, sg, ss, t1, j, K1.or.r(Sd.Name.is_eq(k, j), Sd.Names.has(rest, j), o))

# the signatures of the names in the def of k are what they were, when the test of
# small defs says so
def Local(-k: List<&2, Word(8n)>, -ds: Nm.Trie<Bk.Def>, -fg: Nm.Trie<Nv.Sig>, -sg: Nm.Trie<Nv.Sig>, -ss: Eg.Picked) -> Type:
  K1.Yes(Eg.Picked.misses(Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds)), ss)) -> K.Same(Nv.Sig, Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds)), fg, sg)

def step.here(b: Bool, +k: List<&2, Word(8n)>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +fe: Bool, +fg: Nm.Trie<Nv.Sig>, r: Eg.Ifaces, e: {Eg.Iface.same(Te.get.trie(k, r), of.get(k, ds, fd, sg), u => Bool.and(Sd.Bool.is_eq(fd, fe), same.get(k, es, ds, ss))) == b : Bool}, +old: {Te.get.trie(k, r) == of.get(k, es, fe, fg) : Maybe<&2, Bd.Iface>}, l: Local(k, ds, fg, sg, ss)) ->
  {Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Eg.Ifaces.if(b, k, of.get(k, ds, fd, sg), r))) == of.get(k, ds, fd, sg) : Maybe<&2, Bd.Iface>}:
  match b r:
    case True{} +r0:
      +t6 = Sd.Bool.is_eq(fd, fe)
      -t5 = same.get(k, es, ds, ss)
      +t1 = Nm.Trie.get(Bk.Def, k, ds)
      iface.eq(Te.get.trie(k, r0), of.get(k, ds, fd, sg), Bool.and(t6, t5), e, +s => p => q =>
        +o = Equal.trans(Maybe<&2, Bd.Iface>, Te.get.trie(k, r0), of.get(k, es, fe, fg), of.get(k, es, fd, fg), old,
          Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => of.get(k, es, x, fg), fe, fd, fd.eq(fd, fe, K1.and.l(t6, t5, s))))
        Equal.trans(Maybe<&2, Bd.Iface>, Te.get.trie(k, r0), of.get(k, es, fd, fg), of.get(k, ds, fd, sg), o,
          (+x2 = Sm.defs.eq(Nm.Trie.get(Bk.Def, k, es), t1, K1.and.l(Te.same.get(k, es, ds), Eg.Picked.misses(Eg.Def.names(t1), ss), K1.and.r(t6, t5, s))); %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, es), t1, x2) : {Eg.Iface.of(_, fd, fg, es) == of.get(k, ds, fd, sg) : Maybe<&2, Bd.Iface>}; By.maybe(Bk.Def, t1, d2 => @h: K.Same(Nv.Sig, Eg.Def.names(d2), fg, sg) -> @p2: {Iface.arith(Eg.Iface.of(d2, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>} -> @q2: {Iface.arith(Eg.Iface.of(d2, fd, sg, ds)) == None{} : Maybe<&2, Fc.Arith>} -> {Eg.Iface.of(d2, fd, fg, es) == Eg.Iface.of(d2, fd, sg, ds) : Maybe<&2, Bd.Iface>}, h => p2 => q2 => {==}, +d0 => h => p2 => q2 => (+t4 = Pm.Prims.at(ds, Bd.Def.name(d0)); (-t3 = Iface.arith(Some{Bd.Def.iface(fd, sg, ds, d0)}); (-t2 = Info.arith(info.code(d0, fd, fg, ds)); (+c = Co.whole.same(fd, d0, fg, sg, h); %c : {Some{Bd.Def.iface(fd, fg, es, d0)} == Some{Bd.Iface.of(Fc.Def.info(d0, u2 => _, t4), d0)} : Maybe<&2, Bd.Iface>}; +i = Equal.trans(Maybe<&2, Fc.Arith>, Info.arith(info.code(d0, fd, fg, es)), None{}, t2, (%arith.info(info.code(d0, fd, fg, es), d0) : {_ == None{} : Maybe<&2, Fc.Arith>}; p2), Equal.sym(Maybe<&2, Fc.Arith>, t2, None{}, (%q2 : {t2 == _ : Maybe<&2, Fc.Arith>}; (%Equal.sym(Cd.Def, Bd.Def.code(fd, fg, d0), Bd.Def.code(fd, sg, d0), c) : {Info.arith(Fc.Def.info(d0, u2 => _, t4)) == t3 : Maybe<&2, Fc.Arith>}; Equal.sym(Maybe<&2, Fc.Arith>, t3, Info.arith(info.code(d0, fd, sg, ds)), arith.info(info.code(d0, fd, sg, ds), d0)) : {t2 == t3 : Maybe<&2, Fc.Arith>})))); %info.eq(d0, Bd.Def.code(fd, fg, d0), Pm.Prims.at(es, Bd.Def.name(d0)), t4, i) : {Some{Bd.Def.iface(fd, fg, es, d0)} == Some{Bd.Iface.of(_, d0)} : Maybe<&2, Bd.Iface>}; {==})))))(l(K1.and.r(Te.same.get(k, es, ds), Eg.Picked.misses(Eg.Def.names(t1), ss), K1.and.r(t6, t5, s))))((%x2 : {Iface.arith(Eg.Iface.of(_, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}; (%o : {Iface.arith(_) == None{} : Maybe<&2, Fc.Arith>}; p : {Iface.arith(of.get(k, es, fd, fg)) == None{} : Maybe<&2, Fc.Arith>}) : {Iface.arith(Eg.Iface.of(t1, fd, fg, es)) == None{} : Maybe<&2, Fc.Arith>}))(q))))
    case False{} Eg.Ifaces{+ifs, _}:
      Np.get.same(Bd.Iface, k, of.get(k, ds, fd, sg), ifs)

# FACT: a name that is done again gets the Iface of its def now. fg: the signatures
# before
def redo.in(js: List<&2, List<&2, Word(8n)>>, +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +fe: Bool, +fg: Nm.Trie<Nv.Sig>, +r: Eg.Ifaces, +j: List<&2, Word(8n)>, i: St.In(js, j), u: St.Once(js), +old: {Te.get.trie(j, r) == of.get(j, es, fe, fg) : Maybe<&2, Bd.Iface>}, l: Local(j, ds, fg, sg, ss)) ->
  {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Eg.Ifaces.redo(js, es, ds, fd, Sd.Bool.is_eq(fd, fe), sg, ss, r))) == of.get(j, ds, fd, sg) : Maybe<&2, Bd.Iface>}:
  match js:
    case Nil{}:
      K1.ff({Te.get.trie(j, r) == of.get(j, ds, fd, sg) : Maybe<&2, Bd.Iface>}, i)
    case Con{+k, +rest}:
      +t4 = of.get(k, ds, fd, sg)
      +t3 = Sd.Bool.is_eq(fd, fe)
      +t1 = Eg.Ifaces.step(k, t4, Nm.Trie.get(Bk.Def, k, es), Nm.Trie.get(Bk.Def, k, ds), ss, t3, r)
      -t2 = Eg.Ifaces.trie(Eg.Ifaces.redo(rest, es, ds, fd, t3, sg, ss, t1))
      {\{True: +e2 => i2 => (+q = Equal.sym(List<&2, Word(8n)>, k, j, Np.name.eq(k, j, e2)); %Np.name.eq(k, j, e2) : {Nm.Trie.get(Bd.Iface, _, t2) == Eg.Iface.of(Nm.Trie.get(Bk.Def, _, ds), fd, sg, ds) : Maybe<&2, Bd.Iface>}; (%step.here(Eg.Iface.same(Te.get.trie(k, r), t4, u2 => Bool.and(t3, same.get(k, es, ds, ss))), k, es, ds, fd, sg, ss, fe, fg, r, {==}, (%q : {Nm.Trie.get(Bd.Iface, _, Eg.Ifaces.trie(r)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, _, es), fe, fg, es) : Maybe<&2, Bd.Iface>}; old : {Te.get.trie(k, r) == of.get(k, es, fe, fg) : Maybe<&2, Bd.Iface>}), (%q : Local(_, ds, fg, sg, ss); l : Local(k, ds, fg, sg, ss))) : {Nm.Trie.get(Bd.Iface, k, t2) == _ : Maybe<&2, Bd.Iface>}; redo.out(rest, es, ds, fd, t3, sg, ss, t1, k, K1.p2.fst(St.Out(rest, k), St.Once(rest), u)))); \{False: e2 => i2 => redo.in(rest, es, ds, fd, sg, ss, fe, fg, t1, j, i2, K1.p2.snd(St.Out(rest, k), St.Once(rest), u), (%old : {Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(t1)) == _ : Maybe<&2, Bd.Iface>}; if.other(Eg.Iface.same(Te.get.trie(k, r), t4, u2 => Bool.and(t3, same.get(k, es, ds, ss))), k, t4, r, j, e2)), l); \{}}} : @c2: Bool -> @+e2: {Sd.Name.is_eq(k, j) == c2 : Bool} -> @i2: K1.Yes(Bool.or(c2, Sd.Names.has(rest, j))) -> {Nm.Trie.get(Bd.Iface, j, t2) == of.get(j, ds, fd, sg) : Maybe<&2, Bd.Iface>}}(Sd.Name.is_eq(k, j), {==}, i)
