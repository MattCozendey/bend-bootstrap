import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/impl.bend as Dr
import ../../../../Compiler/Drive/proofs/prog_homes.bend as Hm
import ../../../../Compiler/Drive/proofs/prog_whole.bend as W
import ../../../../Compiler/Drive/proofs/prog_bare.bend as Ba
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as So
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/start_funs.bend as Sf
import ../../../../Compiler/Build/proofs/fun_names.bend as Fun
import ../../../../Compiler/Build/proofs/walk_bare.bend as B
import ../../../../Compiler/Build/proofs/join_names.bend as Jn
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../impl.bend as Sb
import ../program.bend as Spb
import ../../Machine/impl.bend as Ma
import ./code_names.bend as Cn
import ./walk_ends.bend as We

# Build: Book.bodies produces the exact bodies of a closed Book.prog
# ==================================================================
#
# Proves that for any optimization fuel n and book ds, there exists a home list hs such that:
#   1. Bp.Homes.are_ok(n, ds, hs)  (distinct homes, closed program), and
#   2. Sb.Book.bodies(Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
#        Source.bodies(Ss.Prog.source(Bp.Book.prog(n, ds, hs))).

def Name() -> Data:
  List<&2, Word(8n)>

def Parts.bodies(ps: List<&2, Nt.Part>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match ps:
    case Nil{}:
      r
    case Con{Nt.Part{_, fs}, rest}:
      Sb.Funs.bodies(fs, Parts.bodies(rest, r))

def Source.bodies(c: Rup.Source) -> List<&2, Cd.Body>:
  match c:
    case Rup.Source{rs, ss, ps}:
      Parts.bodies(ps, Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})))

# Basic helpers: Home.key injectivity, Funs.bodies append, Def.funs == Sl.Home.funs
# ---------------------------------------------------------------------------------

def byte.head(xs: Name(), d: Word(8n)) -> Word(8n):
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def byte.tail(xs: Name()) -> Name():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def side.byte.inj(s1: Nt.Side, s2: Nt.Side, h: {Sd.Byte.from_u32(Lk.Side.byte(s1)) == Sd.Byte.from_u32(Lk.Side.byte(s2)) : Word(8n)}) -> {s1 == s2 : Nt.Side}:
  match s1 s2 h:
    case Nt.Side.call{} Nt.Side.call{} _:
      {==}
    case Nt.Side.value{} Nt.Side.value{} _:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} Nt.Side.value{} e:
      K.ft({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(1), e))
    case Nt.Side.call{} Nt.Side.tree{} e:
      K.ft({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(0)), Sd.Byte.from_u32(0), Sd.Byte.from_u32(2), e))
    case Nt.Side.value{} Nt.Side.call{} e:
      K.ft({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(0), e))
    case Nt.Side.value{} Nt.Side.tree{} e:
      K.ft({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(1)), Sd.Byte.from_u32(1), Sd.Byte.from_u32(2), e))
    case Nt.Side.tree{} Nt.Side.call{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(0), e))
    case Nt.Side.tree{} Nt.Side.value{} e:
      K.ft({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, Sd.Byte.from_u32(2)), Sd.Byte.from_u32(2), Sd.Byte.from_u32(1), e))

def home.key.inj(+s1: Nt.Side, +k1: Name(), +s2: Nt.Side, +k2: Name(),
  +h: {Sb.Home.key(s1, k1) == Sb.Home.key(s2, k2) : Name()}) -> {Nt.Home.def{s1, k1} == Nt.Home.def{s2, k2} : Nt.Home}:
  +eb = Equal.cong(Name(), Word(8n), xs => byte.head(xs, Sd.Byte.from_u32(Lk.Side.byte(s1))), Sb.Home.key(s1, k1), Sb.Home.key(s2, k2), h)
  +ek = Equal.cong(Name(), Name(), xs => byte.tail(xs), Sb.Home.key(s1, k1), Sb.Home.key(s2, k2), h)
  %side.byte.inj(s1, s2, eb) : {Nt.Home.def{s1, k1} == Nt.Home.def{_, k2} : Nt.Home}
  %ek : {Nt.Home.def{s1, k1} == Nt.Home.def{s1, _} : Nt.Home}
  {==}

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r1: List<&2, Cd.Body>, +r2: List<&2, Cd.Body>) ->
  {List.append(&2, Cd.Body, Sb.Funs.bodies(fs, r1), r2) == Sb.Funs.bodies(fs, List.append(&2, Cd.Body, r1, r2)) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs},
        List.append(&2, Cd.Body, Sb.Funs.bodies(rest, r1), r2), Sb.Funs.bodies(rest, List.append(&2, Cd.Body, r1, r2)),
        funs.bodies.app(rest, r1, r2))

def opt.funs.eq(o: Dr.Opt) -> {Sb.Opt.funs(o) == Sl.Home.funs(Bp.Opt.blocks(o)) : List<&2, Nt.Fun>}:
  match o:
    case Dr.Opt{_, _}:
      {==}

def def.funs.eq(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Sb.Def.funs(kn, s, d) == Sl.Home.funs(Bp.Def.blocks(kn, s, d)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      opt.funs.eq(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d))

def start.same(kn: Bd.Known) -> {Bd.Start.funs(kn) == Sl.Home.funs(Bp.Start.blocks(kn)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      Sf.funs.is(Bd.Known{n, sg, ifs, fd}, Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs)))

# Seen trie representation (pure Data witness for has)
# ----------------------------------------------------

def Seen.trie(seen: List<&2, Nt.Home>) -> Nm.Trie<Unit>:
  match seen:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Nt.Home.def{s, k}, rest}:
      Nm.Trie.set(Unit, Sb.Home.key(s, k), Some{Unit{}}, Seen.trie(rest))
    case Con{Nt.Home.rt{}, rest}:
      Seen.trie(rest)

def seen.get.if(eq: Bool, +s0: Nt.Side, +k0: Name(), +rest: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  heq: {Sd.Name.is_eq(Sb.Home.key(s, k), Sb.Home.key(s0, k0)) == eq : Bool},
  hg: Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Nm.Trie.set(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest))))),
  ih: Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(rest)))) -> Boo.True(Bp.Homes.has(rest, Nt.Home.def{s, k}))) ->
  Boo.True(Bool.or(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), Bp.Homes.has(rest, Nt.Home.def{s, k}))):
  match eq:
    case True{}:
      +eh = home.key.inj(s, k, s0, k0, Np.name.eq(Sb.Home.key(s, k), Sb.Home.key(s0, k0), heq))
      Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), Bp.Homes.has(rest, Nt.Home.def{s, k}),
        (%eh : Boo.True(Nt.Home.is_eq(_, Nt.Home.def{s, k})); We.home.refl(Nt.Home.def{s, k})))
    case False{}:
      +hg0 : Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(rest)))) =
        (%Np.get.other(Unit, Sb.Home.key(s, k), Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest), heq) : Boo.True(Maybe.is_some(&2, Unit, _)); hg)
      Boo.or.r(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), Bp.Homes.has(rest, Nt.Home.def{s, k}), ih(hg0))

def seen.get(seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  hg: Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen))))) ->
  Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})):
  match seen:
    case Nil{}:
      K.ff(Boo.True(False{}), hg)
    case Con{Nt.Home.def{+s0, +k0}, +rest}:
      seen.get.if(Sd.Name.is_eq(Sb.Home.key(s, k), Sb.Home.key(s0, k0)), s0, k0, rest, s, k, {==}, hg,
        hg0 => seen.get(rest, s, k, hg0))
    case Con{Nt.Home.rt{}, +rest}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.rt{}, Nt.Home.def{s, k}), Bp.Homes.has(rest, Nt.Home.def{s, k}), seen.get(rest, s, k, hg))

def Home.key.of(h: Nt.Home) -> Name():
  match h:
    case Nt.Home.def{a, b}:
      Sb.Home.key(a, b)
    case Nt.Home.rt{}:
      Nil{}

def seen.mem.if(eq: Bool, +s0: Nt.Side, +k0: Name(), +rest: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  heq: {Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}) == eq : Bool},
  hm: Boo.True(Bool.or(eq, Bp.Homes.has(rest, Nt.Home.def{s, k}))),
  ih: Boo.True(Bp.Homes.has(rest, Nt.Home.def{s, k})) -> Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(rest))))) ->
  Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Nm.Trie.set(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest))))):
  match eq:
    case True{}:
      +eh = We.home.eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, heq)
      +ek : {Sb.Home.key(s0, k0) == Sb.Home.key(s, k) : Name()} =
        Equal.cong(Nt.Home, Name(), h => Home.key.of(h), Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, eh)
      %ek :
        Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest)))))
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, Sb.Home.key(s0, k0), Nm.Trie.set(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest))), Some{Unit{}}, Np.get.same(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest))) :
        Boo.True(Maybe.is_some(&2, Unit, _))
      {==}
    case False{}:
      +hne : {Sd.Name.is_eq(Sb.Home.key(s, k), Sb.Home.key(s0, k0)) == False{} : Bool} =
        Np.name.ne(Sb.Home.key(s, k), Sb.Home.key(s0, k0), ek =>
          K.ft(Empty, Equal.trans(Bool, True{}, Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), False{},
            Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), True{},
              (%home.key.inj(s, k, s0, k0, ek) : Boo.True(Nt.Home.is_eq(_, Nt.Home.def{s, k})); We.home.refl(Nt.Home.def{s, k}))), heq)))
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, Sb.Home.key(s, k), Nm.Trie.set(Unit, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest))),
        Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(rest)),
        Np.get.other(Unit, Sb.Home.key(s, k), Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest), hne)) :
        Boo.True(Maybe.is_some(&2, Unit, _))
      ih(hm)

def seen.mem(seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  hm: Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k}))) ->
  Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)))):
  match seen:
    case Nil{}:
      K.ff(Boo.True(False{}), hm)
    case Con{Nt.Home.def{+s0, +k0}, +rest}:
      seen.mem.if(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), s0, k0, rest, s, k, {==}, hm,
        hm0 => seen.mem(rest, s, k, hm0))
    case Con{Nt.Home.rt{}, +rest}:
      seen.mem(rest, s, k, hm)

# Pure Data predicates for Walk invariant
# ---------------------------------------

# every home in a is in b
def HomesSub(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>) -> Data:
  match a:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Boo.True(Bp.Homes.has(b, h)), HomesSub(rest, b))

def homes.sub.weaken(a: List<&2, Nt.Home>, +x: Nt.Home, +b: List<&2, Nt.Home>,
  sub: HomesSub(a, b)) -> HomesSub(a, Con{x, b}):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(b, h), hh), homes.sub.weaken(rest, x, b, sr))

def homes.sub.mem.if(eq: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, +b: List<&2, Nt.Home>,
  heq: {Nt.Home.is_eq(x, h) == eq : Bool}, hm: Boo.True(Bool.or(eq, Bp.Homes.has(rest, h))),
  hx: Boo.True(Bp.Homes.has(b, x)), ih: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(Bp.Homes.has(b, h))) ->
  Boo.True(Bp.Homes.has(b, h)):
  match eq:
    case True{}:
      %We.home.eq(x, h, heq) : Boo.True(Bp.Homes.has(b, _))
      hx
    case False{}:
      ih(hm)

def homes.sub.mem(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +h: Nt.Home,
  sub: HomesSub(a, b), hm: Boo.True(Bp.Homes.has(a, h))) -> Boo.True(Bp.Homes.has(b, h)):
  match a sub:
    case Nil{} _:
      K.ff(Boo.True(Bp.Homes.has(b, h)), hm)
    case Con{+x, +rest} Tuple{hx, sr}:
      homes.sub.mem.if(Nt.Home.is_eq(x, h), x, rest, h, b, {==}, hm, hx, hm0 => homes.sub.mem(rest, b, h, sr, hm0))

# every home in seen that has a def in ds is in hs
def SeenInHs(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +hs: List<&2, Nt.Home>) -> Data:
  match seen:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Boo.True(Bool.or(Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(hs, h))), SeenInHs(rest, ds, hs))

def seen.in.hs.weaken(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +x: Nt.Home, +hs: List<&2, Nt.Home>,
  sh: SeenInHs(seen, ds, hs)) -> SeenInHs(seen, ds, Con{x, hs}):
  match seen sh:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Boo.or.map(Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(hs, h), Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(Con{x, hs}, h),
         hh, a => a, b => Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(hs, h), b)),
       seen.in.hs.weaken(rest, ds, x, hs, sr))

def seen.in.hs.get.if(eq: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home,
  heq: {Nt.Home.is_eq(x, h) == eq : Bool}, hm: Boo.True(Bool.or(eq, Bp.Homes.has(rest, h))),
  hx: Boo.True(Bool.or(Bool.not(Bp.Home.is_known(x, ds)), Bp.Homes.has(hs, x))),
  hk: Boo.True(Bp.Home.is_known(h, ds)),
  ih: Boo.True(Bp.Homes.has(rest, h)) -> Boo.True(Bp.Homes.has(hs, h))) -> Boo.True(Bp.Homes.has(hs, h)):
  match eq:
    case True{}:
      +hx2 : Boo.True(Bool.or(Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(hs, h))) =
        (%We.home.eq(x, h, heq) : Boo.True(Bool.or(Bool.not(Bp.Home.is_known(_, ds)), Bp.Homes.has(hs, _))); hx)
      +hx3 : Boo.True(Bool.or(Bool.not(True{}), Bp.Homes.has(hs, h))) =
        (%hk : Boo.True(Bool.or(Bool.not(_), Bp.Homes.has(hs, h))); hx2)
      hx3
    case False{}:
      ih(hm)

def seen.in.hs.get(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home,
  sh: SeenInHs(seen, ds, hs), hm: Boo.True(Bp.Homes.has(seen, h)), +hk: Boo.True(Bp.Home.is_known(h, ds))) ->
  Boo.True(Bp.Homes.has(hs, h)):
  match seen sh:
    case Nil{} _:
      K.ff(Boo.True(Bp.Homes.has(hs, h)), hm)
    case Con{+x, +rest} Tuple{hx, sr}:
      seen.in.hs.get.if(Nt.Home.is_eq(x, h), x, rest, ds, hs, h, {==}, hm, hx, hk, hm0 => seen.in.hs.get(rest, ds, hs, h, sr, hm0, hk))

# every home in a is either in seen or in ns (or is Nt.Home.rt)
def Pending(h: Nt.Home, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Data:
  match h:
    case Nt.Home.rt{}:
      Unit
    case Nt.Home.def{s, k}:
      Boo.True(Bool.or(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k})))

def AllPending(a: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Data:
  match a:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(Pending(h, seen, ns), AllPending(rest, seen, ns))

def pending.self(a: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  sub: HomesSub(a, ns)) -> AllPending(a, seen, ns):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{Nt.Home.rt{}, +rest} Tuple{_, sr}:
      (Unit{}, pending.self(rest, ns, seen, sr))
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{hh, sr}:
      (Boo.or.r(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}), hh), pending.self(rest, ns, seen, sr))

def homes.sub.refl(a: List<&2, Nt.Home>) -> HomesSub(a, a):
  match a:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h)), homes.sub.weaken(rest, h, rest, homes.sub.refl(rest)))

def words.homes.sub(+ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +a: List<&2, Nt.Home>,
  sub: HomesSub(a, r)) -> HomesSub(a, Sb.Words.homes(ws, r)):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Cn.words.homes.acc(ws, r, h, hh), words.homes.sub(ws, r, rest, sr))

def bodies.homes.sub(+bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>, +a: List<&2, Nt.Home>,
  sub: HomesSub(a, r)) -> HomesSub(a, Sb.Bodies.homes(bs, r)):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Cn.bodies.homes.acc(bs, r, h, hh), bodies.homes.sub(bs, r, rest, sr))

def words.homes.nil.sub(ws: List<&2, Cd.Word32>, +r: List<&2, Nt.Home>, +r0: List<&2, Nt.Home>,
  sub: HomesSub(r0, r)) -> HomesSub(Sb.Words.homes(ws, r0), Sb.Words.homes(ws, r)):
  match ws:
    case Nil{}:
      sub
    case Con{Cd.Word32.fn{Nt.Fn.def{+s, +k, _}}, +rest}:
      words.homes.nil.sub(rest, Con{Nt.Home.def{s, k}, r}, Con{Nt.Home.def{s, k}, r0},
        (Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(r, Nt.Home.def{s, k}), We.home.refl(Nt.Home.def{s, k})),
         homes.sub.weaken(r0, Nt.Home.def{s, k}, r, sub)))
    case Con{Cd.Word32.fn{Nt.Fn.rt{_}}, +rest}:
      words.homes.nil.sub(rest, r, r0, sub)
    case Con{Cd.Word32.k{_}, +rest}:
      words.homes.nil.sub(rest, r, r0, sub)
    case Con{Cd.Word32.label{_}, +rest}:
      words.homes.nil.sub(rest, r, r0, sub)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.homes.nil.sub(rest, r, r0, sub)

def bodies.homes.nil.sub(bs: List<&2, Cd.Body>, +r: List<&2, Nt.Home>, +r0: List<&2, Nt.Home>,
  sub: HomesSub(r0, r)) -> HomesSub(Sb.Bodies.homes(bs, r0), Sb.Bodies.homes(bs, r)):
  match bs:
    case Nil{}:
      sub
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      bodies.homes.nil.sub(rest, Sb.Words.homes(ws, r), Sb.Words.homes(ws, r0), words.homes.nil.sub(ws, r, r0, sub))

def pending.mono(a: List<&2, Nt.Home>, +seen1: List<&2, Nt.Home>, +ns1: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>,
  +hs_sub: HomesSub(seen1, seen2), +hn_sub: HomesSub(ns1, ns2), ap: AllPending(a, seen1, ns1)) -> AllPending(a, seen2, ns2):
  match a ap:
    case Nil{} _:
      Unit{}
    case Con{Nt.Home.rt{}, +rest} Tuple{_, ar}:
      (Unit{}, pending.mono(rest, seen1, ns1, seen2, ns2, hs_sub, hn_sub, ar))
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ah, ar}:
      (Boo.or.map(Bp.Homes.has(seen1, Nt.Home.def{s, k}), Bp.Homes.has(ns1, Nt.Home.def{s, k}),
         Bp.Homes.has(seen2, Nt.Home.def{s, k}), Bp.Homes.has(ns2, Nt.Home.def{s, k}), ah,
         h1 => homes.sub.mem(seen1, seen2, Nt.Home.def{s, k}, hs_sub, h1),
         h2 => homes.sub.mem(ns1, ns2, Nt.Home.def{s, k}, hn_sub, h2)),
       pending.mono(rest, seen1, ns1, seen2, ns2, hs_sub, hn_sub, ar))

# every def home in a is in b (Nt.Home.rt is ignored)
def DefsSub(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>) -> Data:
  match a:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{s, k}, rest}:
      K.P2(Boo.True(Bp.Homes.has(b, Nt.Home.def{s, k})), DefsSub(rest, b))
    case Con{Nt.Home.rt{}, rest}:
      DefsSub(rest, b)

def defs.sub.mem.if(eq: Bool, +s0: Nt.Side, +k0: Name(), +rest: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(), +b: List<&2, Nt.Home>,
  heq: {Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}) == eq : Bool},
  hm: Boo.True(Bool.or(eq, Bp.Homes.has(rest, Nt.Home.def{s, k}))),
  hx: Boo.True(Bp.Homes.has(b, Nt.Home.def{s0, k0})),
  ih: Boo.True(Bp.Homes.has(rest, Nt.Home.def{s, k})) -> Boo.True(Bp.Homes.has(b, Nt.Home.def{s, k}))) ->
  Boo.True(Bp.Homes.has(b, Nt.Home.def{s, k})):
  match eq:
    case True{}:
      %We.home.eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, heq) : Boo.True(Bp.Homes.has(b, _))
      hx
    case False{}:
      ih(hm)

def defs.sub.mem(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  sub: DefsSub(a, b), hm: Boo.True(Bp.Homes.has(a, Nt.Home.def{s, k}))) -> Boo.True(Bp.Homes.has(b, Nt.Home.def{s, k})):
  match a sub:
    case Nil{} _:
      K.ff(Boo.True(Bp.Homes.has(b, Nt.Home.def{s, k})), hm)
    case Con{Nt.Home.def{+s0, +k0}, +rest} Tuple{hx, sr}:
      defs.sub.mem.if(Nt.Home.is_eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}), s0, k0, rest, s, k, b, {==}, hm, hx,
        hm0 => defs.sub.mem(rest, b, s, k, sr, hm0))
    case Con{Nt.Home.rt{}, +rest} sr:
      defs.sub.mem(rest, b, s, k, sr, hm)

def pending.shift(a: List<&2, Nt.Home>, +seen1: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>,
  +hs_sub: HomesSub(seen1, seen2), +hq_sub: DefsSub(q, seen2), ap: AllPending(a, seen1, q)) -> AllPending(a, seen2, ns2):
  match a ap:
    case Nil{} _:
      Unit{}
    case Con{Nt.Home.rt{}, +rest} Tuple{_, ar}:
      (Unit{}, pending.shift(rest, seen1, q, seen2, ns2, hs_sub, hq_sub, ar))
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ah, ar}:
      (Boo.or.l(Bp.Homes.has(seen2, Nt.Home.def{s, k}), Bp.Homes.has(ns2, Nt.Home.def{s, k}),
         Boo.or.case(Bp.Homes.has(seen1, Nt.Home.def{s, k}), Bp.Homes.has(q, Nt.Home.def{s, k}),
           Boo.True(Bp.Homes.has(seen2, Nt.Home.def{s, k})), ah,
           h1 => homes.sub.mem(seen1, seen2, Nt.Home.def{s, k}, hs_sub, h1),
           h2 => defs.sub.mem(q, seen2, s, k, hq_sub, h2))),
       pending.shift(rest, seen1, q, seen2, ns2, hs_sub, hq_sub, ar))

def Home.bodies(h: Nt.Home, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Cd.Body>:
  match h:
    case Nt.Home.def{s, k}:
      Sb.Defs.bodies(Nm.Trie.get(Bk.Def, k, ds), kn, s)
    case Nt.Home.rt{}:
      Nil{}

def HsPending(hs: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(AllPending(Sb.Bodies.homes(Home.bodies(h, ds, kn), Nil{}), seen, ns), HsPending(rest, ds, kn, seen, ns))

def hs.pending.mono(hs: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known,
  +seen1: List<&2, Nt.Home>, +ns1: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>,
  +hs_sub: HomesSub(seen1, seen2), +hn_sub: HomesSub(ns1, ns2), hp: HsPending(hs, ds, kn, seen1, ns1)) ->
  HsPending(hs, ds, kn, seen2, ns2):
  match hs hp:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{ah, hr}:
      (pending.mono(Sb.Bodies.homes(Home.bodies(h, ds, kn), Nil{}), seen1, ns1, seen2, ns2, hs_sub, hn_sub, ah),
       hs.pending.mono(rest, ds, kn, seen1, ns1, seen2, ns2, hs_sub, hn_sub, hr))

def hs.pending.shift(hs: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known,
  +seen1: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>,
  +hs_sub: HomesSub(seen1, seen2), +hq_sub: DefsSub(q, seen2), hp: HsPending(hs, ds, kn, seen1, q)) ->
  HsPending(hs, ds, kn, seen2, ns2):
  match hs hp:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{ah, hr}:
      (pending.shift(Sb.Bodies.homes(Home.bodies(h, ds, kn), Nil{}), seen1, q, seen2, ns2, hs_sub, hq_sub, ah),
       hs.pending.shift(rest, ds, kn, seen1, q, seen2, ns2, hs_sub, hq_sub, hr))

# Full Walk invariant (pure Data!)
# --------------------------------

def Inv(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, w: Sb.Walk) -> Data:
  match w:
    case Sb.Walk{has, bs, ns}:
      K.P2({has == Seen.trie(seen) : Nm.Trie<Unit>},
        K.P2({bs == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
          K.P2(Boo.True(Bp.Homes.are_once(hs)),
            K.P2(We.AllKnown(hs, ds),
              K.P2(HomesSub(hs, seen),
                K.P2(SeenInHs(seen, ds, hs),
                  K.P2(AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, ns),
                    HsPending(hs, ds, kn, seen, ns))))))))

def app.has.l(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hx: Boo.True(Bp.Homes.has(xs, h))) -> Boo.True(Bp.Homes.has(List.append(&2, Nt.Home, xs, ys), h)):
  match xs:
    case Nil{}:
      K.ff(Boo.True(Bp.Homes.has(ys, h)), hx)
    case Con{+x, +rest}:
      Boo.or.map(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), Nt.Home.is_eq(x, h), Bp.Homes.has(List.append(&2, Nt.Home, rest, ys), h), hx,
        a => a, b => app.has.l(rest, ys, h, b))

def app.has.r(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hy: Boo.True(Bp.Homes.has(ys, h))) -> Boo.True(Bp.Homes.has(List.append(&2, Nt.Home, xs, ys), h)):
  match xs:
    case Nil{}:
      hy
    case Con{+x, +rest}:
      Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(List.append(&2, Nt.Home, rest, ys), h), app.has.r(rest, ys, h, hy))

def app.has.split(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hxy: Boo.True(Bp.Homes.has(List.append(&2, Nt.Home, xs, ys), h))) ->
  Boo.True(Bool.or(Bp.Homes.has(xs, h), Bp.Homes.has(ys, h))):
  match xs:
    case Nil{}:
      hxy
    case Con{+x, +rest}:
      Boo.or.case(Nt.Home.is_eq(x, h), Bp.Homes.has(List.append(&2, Nt.Home, rest, ys), h),
        Boo.True(Bool.or(Bool.or(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h)), Bp.Homes.has(ys, h))), hxy,
        a => Boo.or.l(Bool.or(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h)), Bp.Homes.has(ys, h), Boo.or.l(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), a)),
        b => Boo.or.case(Bp.Homes.has(rest, h), Bp.Homes.has(ys, h),
          Boo.True(Bool.or(Bool.or(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h)), Bp.Homes.has(ys, h))), app.has.split(rest, ys, h, b),
          c => Boo.or.l(Bool.or(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h)), Bp.Homes.has(ys, h), Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), c)),
          d => Boo.or.r(Bool.or(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h)), Bp.Homes.has(ys, h), d)))

def app.sub.l(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  sub: HomesSub(a, b)) -> HomesSub(a, List.append(&2, Nt.Home, b, q)):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (app.has.l(b, q, h, hh), app.sub.l(rest, b, q, sr))

def homes.sub.trans(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +c: List<&2, Nt.Home>,
  s1: HomesSub(a, b), +s2: HomesSub(b, c)) -> HomesSub(a, c):
  match a s1:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (homes.sub.mem(b, c, h, s2, hh), homes.sub.trans(rest, b, c, sr, s2))

def app.sub.r.weaken(b: List<&2, Nt.Home>, +y: Nt.Home, +xs: List<&2, Nt.Home>) ->
  HomesSub(List.append(&2, Nt.Home, b, xs), List.append(&2, Nt.Home, b, Con{y, xs})):
  match b:
    case Nil{}:
      homes.sub.weaken(xs, y, xs, homes.sub.refl(xs))
    case Con{+h, +rest}:
      (Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(List.append(&2, Nt.Home, rest, Con{y, xs}), h), We.home.refl(h)),
       homes.sub.weaken(List.append(&2, Nt.Home, rest, xs), h, List.append(&2, Nt.Home, rest, Con{y, xs}), app.sub.r.weaken(rest, y, xs)))

def app.sub.r.go(xs: List<&2, Nt.Home>, +y: Nt.Home, +b: List<&2, Nt.Home>) -> HomesSub(xs, List.append(&2, Nt.Home, b, Con{y, xs})):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (app.has.r(b, Con{y, Con{h, rest}}, h, Boo.or.r(Nt.Home.is_eq(y, h), Bp.Homes.has(Con{h, rest}, h),
         Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h)))),
       homes.sub.trans(rest, List.append(&2, Nt.Home, b, Con{h, rest}), List.append(&2, Nt.Home, b, Con{y, Con{h, rest}}),
         app.sub.r.go(rest, h, b),
         app.sub.r.weaken(b, y, Con{h, rest})))

def app.sub.r(q: List<&2, Nt.Home>, +b: List<&2, Nt.Home>) -> HomesSub(q, List.append(&2, Nt.Home, b, q)):
  match q:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (app.has.r(b, Con{h, rest}, h, Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h))),
       app.sub.r.go(rest, h, b))

def app.sub.both(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +c: List<&2, Nt.Home>,
  s1: HomesSub(xs, c), s2: HomesSub(ys, c)) -> HomesSub(List.append(&2, Nt.Home, xs, ys), c):
  match xs s1:
    case Nil{} _:
      s2
    case Con{+h, +rest} Tuple{hh, sr}:
      (hh, app.sub.both(rest, ys, c, sr, s2))

def pending.drop.q(a: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  +hq: DefsSub(q, seen), ap: AllPending(a, seen, List.append(&2, Nt.Home, ns, q))) -> AllPending(a, seen, ns):
  match a ap:
    case Nil{} _:
      Unit{}
    case Con{Nt.Home.rt{}, +rest} Tuple{_, ar}:
      (Unit{}, pending.drop.q(rest, seen, ns, q, hq, ar))
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ah, ar}:
      (Boo.or.case(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(List.append(&2, Nt.Home, ns, q), Nt.Home.def{s, k}),
         Boo.True(Bool.or(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}))), ah,
         h1 => Boo.or.l(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}), h1),
         h2 => Boo.or.case(Bp.Homes.has(ns, Nt.Home.def{s, k}), Bp.Homes.has(q, Nt.Home.def{s, k}),
           Boo.True(Bool.or(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}))),
           app.has.split(ns, q, Nt.Home.def{s, k}, h2),
           hn => Boo.or.r(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}), hn),
           hq0 => Boo.or.l(Bp.Homes.has(seen, Nt.Home.def{s, k}), Bp.Homes.has(ns, Nt.Home.def{s, k}), defs.sub.mem(q, seen, s, k, hq, hq0)))),
       pending.drop.q(rest, seen, ns, q, hq, ar))

def hs.pending.drop.q(hs: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known,
  +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  +hq: DefsSub(q, seen), hp: HsPending(hs, ds, kn, seen, List.append(&2, Nt.Home, ns, q))) ->
  HsPending(hs, ds, kn, seen, ns):
  match hs hp:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{ah, hr}:
      (pending.drop.q(Sb.Bodies.homes(Home.bodies(h, ds, kn), Nil{}), seen, ns, q, hq, ah),
       hs.pending.drop.q(rest, ds, kn, seen, ns, q, hq, hr))

# Note: In Walk.round, ns starts Nil while the previous round's queue q_all is processed.
def RoundInv(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, w: Sb.Walk) -> Data:
  match w:
    case Sb.Walk{has, bs, ns}:
      K.P2({has == Seen.trie(seen) : Nm.Trie<Unit>},
        K.P2({bs == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
          K.P2(Boo.True(Bp.Homes.are_once(hs)),
            K.P2(We.AllKnown(hs, ds),
              K.P2(HomesSub(hs, seen),
                K.P2(SeenInHs(seen, ds, hs),
                  HsPending(hs, ds, kn, seen, List.append(&2, Nt.Home, ns, q_all))))))))

def is.nil(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Walk.ns(w: Sb.Walk) -> List<&2, Nt.Home>:
  match w:
    case Sb.Walk{_, _, ns}:
      ns

def Grow(+hs1: List<&2, Nt.Home>, +seen1: List<&2, Nt.Home>, +ns1: List<&2, Nt.Home>,
  +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>) -> Data:
  K.P2(HomesSub(seen1, seen2),
    K.P2(HomesSub(ns1, ns2),
      K.P2({Nat.is_le(We.count(hs1), We.count(hs2)) == True{} : Bool},
        {Bool.or(is.nil(Nt.Home, ns2), Bool.or(Bool.not(is.nil(Nt.Home, ns1)), Nat.is_lt(We.count(hs1), We.count(hs2)))) == True{} : Bool})))

def not.in.hs.go(b: Bool, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  eb: {Bp.Homes.has(hs, Nt.Home.def{s, k}) == b : Bool},
  hsub: HomesSub(hs, seen), hnone: {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>}) ->
  {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +hm : Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})) = homes.sub.mem(hs, seen, Nt.Home.def{s, k}, hsub, eb)
      +hsm : Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)))) = seen.mem(seen, s, k, hm)
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, Maybe.is_some(&2, Unit, None{}), True{},
        (%hnone : Boo.True(Maybe.is_some(&2, Unit, _)); hsm)))

def not.in.hs(+hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  hsub: HomesSub(hs, seen), hnone: {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>}) ->
  {Bp.Homes.has(hs, Nt.Home.def{s, k}) == False{} : Bool}:
  not.in.hs.go(Bp.Homes.has(hs, Nt.Home.def{s, k}), hs, seen, s, k, {==}, hsub, hnone)

# Reflexivity and transitivity of Grow
# ------------------------------------

def or.nil.self(xs: List<&2, Nt.Home>, +a: Nat, +b: Nat) ->
  {Bool.or(is.nil(Nt.Home, xs), Bool.or(Bool.not(is.nil(Nt.Home, xs)), Nat.is_lt(a, b))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def grow.refl(+hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Grow(hs, seen, ns, hs, seen, ns):
  (homes.sub.refl(seen), (homes.sub.refl(ns), (K.le.refl(We.count(hs)), or.nil.self(ns, We.count(hs), We.count(hs)))))

def lt.le.lt(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c h1 h2:
    case 0n 0n _ h _:
      K.ff({Nat.is_lt(0n, c) == True{} : Bool}, h)
    case 0n 1n+_ 0n _ h:
      K.ff({False{} == True{} : Bool}, h)
    case 0n 1n+_ 1n+_ _ _:
      {==}
    case 1n++p 0n _ h _:
      K.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n _ h:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+p 1n+q 1n+r h10 h20:
      lt.le.lt(p, q, r, h10, h20)

def le.lt.lt(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c h1 h2:
    case 0n 0n 0n _ h:
      h
    case 0n 0n 1n+_ _ _:
      {==}
    case 0n 1n+_ 0n _ h:
      h
    case 0n 1n+_ 1n+_ _ _:
      {==}
    case 1n++p 0n _ h _:
      K.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n _ h:
      h
    case 1n+p 1n+q 1n+r h10 h20:
      le.lt.lt(p, q, r, h10, h20)

def grow.step.or(b1: Bool, b2: Bool, b3: Bool, +a: Nat, +b: Nat, +c: Nat,
  hle1: {Nat.is_le(a, b) == True{} : Bool}, hle2: {Nat.is_le(b, c) == True{} : Bool},
  h1: {Bool.or(b2, Bool.or(Bool.not(b1), Nat.is_lt(a, b))) == True{} : Bool},
  h2: {Bool.or(b3, Bool.or(Bool.not(b2), Nat.is_lt(b, c))) == True{} : Bool}) ->
  {Bool.or(b3, Bool.or(Bool.not(b1), Nat.is_lt(a, c))) == True{} : Bool}:
  match b1 b2 b3 h1 h2:
    case _ _ True{} _ _:
      {==}
    case False{} _ False{} _ _:
      {==}
    case True{} True{} False{} _ h20:
      le.lt.lt(a, b, c, hle1, h20)
    case True{} False{} False{} h10 _:
      lt.le.lt(a, b, c, h10, hle2)

def grow.trans(+hs1: List<&2, Nt.Home>, +seen1: List<&2, Nt.Home>, +ns1: List<&2, Nt.Home>,
  +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +ns2: List<&2, Nt.Home>,
  +hs3: List<&2, Nt.Home>, +seen3: List<&2, Nt.Home>, +ns3: List<&2, Nt.Home>,
  g1: Grow(hs1, seen1, ns1, hs2, seen2, ns2), g2: Grow(hs2, seen2, ns2, hs3, seen3, ns3)) ->
  Grow(hs1, seen1, ns1, hs3, seen3, ns3):
  (s12, (n12, (+le12, o12))) = g1
  (+s23, (+n23, (+le23, o23))) = g2
  (homes.sub.trans(seen1, seen2, seen3, s12, s23),
   (homes.sub.trans(ns1, ns2, ns3, n12, n23),
    (K.le.trans(We.count(hs1), We.count(hs2), We.count(hs3), le12, le23),
     grow.step.or(is.nil(Nt.Home, ns1), is.nil(Nt.Home, ns2), is.nil(Nt.Home, ns3),
       We.count(hs1), We.count(hs2), We.count(hs3), le12, le23, o12, o23))))

# Walk.add preserves RoundInv + Grow and marks (s, k) in seen'
# ------------------------------------------------------------

def AddRes(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +h: Nt.Home, w2: Sb.Walk) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs2 =>
    Sigma<&2, &2, List<&2, Nt.Home>, seen2 =>
      K.P2(RoundInv(ds, kn, bs0, q_all, hs2, seen2, w2),
        K.P2(Grow(hs, seen, ns, hs2, seen2, Walk.ns(w2)),
          Boo.True(Bp.Homes.has(seen2, h))))>>

def walk.add.none.def(d: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: Name(),
  +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +bs: List<&2, Cd.Body>, +ns: List<&2, Nt.Home>,
  +ed: {Nm.Trie.get(Bk.Def, k, ds) == d : Maybe<&2, Bk.Def>},
  +hnone: {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>},
  +ebs: {bs == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
  +once: Boo.True(Bp.Homes.are_once(hs)), +allk: We.AllKnown(hs, ds),
  +hsub: HomesSub(hs, seen), +sih: SeenInHs(seen, ds, hs), +hsp: HsPending(hs, ds, kn, seen, List.append(&2, Nt.Home, ns, q_all))) ->
  AddRes(ds, kn, bs0, q_all, hs, seen, ns, Nt.Home.def{s, k},
    Sb.Walk.with(Sb.Defs.bodies(d, kn, s), Nm.Trie.set(Unit, Sb.Home.key(s, k), Some{Unit{}}, Seen.trie(seen)), bs, ns)):
  match d ed:
    case None{} edn:
      +seen2 : List<&2, Nt.Home> = Con{Nt.Home.def{s, k}, seen}
      +sub_s : HomesSub(seen, seen2) = homes.sub.weaken(seen, Nt.Home.def{s, k}, seen, homes.sub.refl(seen))
      +h_in : Boo.True(Bp.Homes.has(seen2, Nt.Home.def{s, k})) =
        Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(seen, Nt.Home.def{s, k}), We.home.refl(Nt.Home.def{s, k}))
      +sih2 : SeenInHs(seen2, ds, hs) =
        ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), None{}, edn) :
           Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, _)), Bp.Homes.has(hs, Nt.Home.def{s, k}))); {==}),
         sih)
      (hs, (seen2,
        (({==}, (ebs, (once, (allk, (homes.sub.weaken(hs, Nt.Home.def{s, k}, seen, hsub),
          (sih2, hs.pending.mono(hs, ds, kn, seen, List.append(&2, Nt.Home, ns, q_all), seen2, List.append(&2, Nt.Home, ns, q_all), sub_s, homes.sub.refl(List.append(&2, Nt.Home, ns, q_all)), hsp))))))),
         ((sub_s, (homes.sub.refl(ns), (K.le.refl(We.count(hs)), or.nil.self(ns, We.count(hs), We.count(hs))))),
          h_in))))
    case Some{+d0} eds:
      +seen2 : List<&2, Nt.Home> = Con{Nt.Home.def{s, k}, seen}
      +sub_s : HomesSub(seen, seen2) = homes.sub.weaken(seen, Nt.Home.def{s, k}, seen, homes.sub.refl(seen))
      +h_in : Boo.True(Bp.Homes.has(seen2, Nt.Home.def{s, k})) =
        Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(seen, Nt.Home.def{s, k}), We.home.refl(Nt.Home.def{s, k}))
      +hs2 : List<&2, Nt.Home> = Con{Nt.Home.def{s, k}, hs}
      +bnew = Sb.Funs.bodies(Sb.Def.funs(kn, s, d0), Nil{})
      +ns2 = Sb.Bodies.homes(bnew, ns)
      +sub_n : HomesSub(ns, ns2) = bodies.homes.sub(bnew, ns, ns, homes.sub.refl(ns))
      +sub_nq : HomesSub(List.append(&2, Nt.Home, ns, q_all), List.append(&2, Nt.Home, ns2, q_all)) =
        app.sub.both(ns, q_all, List.append(&2, Nt.Home, ns2, q_all), app.sub.l(ns, ns2, q_all, sub_n), app.sub.r(q_all, ns2))
      +ebs2 : {List.append(&2, Cd.Body, bnew, bs) == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs2, ds, kn)), bs0) : List<&2, Cd.Body>} =
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d0}, eds) :
          {List.append(&2, Cd.Body, bnew, bs) == Parts.bodies(Ss.Parts.native(Bp.Part.con(_, Nt.Home.def{s, k}, s, kn, Bp.Homes.parts(hs, ds, kn))), bs0) : List<&2, Cd.Body>};
         Equal.trans(List<&2, Cd.Body>, List.append(&2, Cd.Body, bnew, bs), Sb.Funs.bodies(Sb.Def.funs(kn, s, d0), bs),
           Sb.Funs.bodies(Sl.Home.funs(Bp.Def.blocks(kn, s, d0)), Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0)),
           funs.bodies.app(Sb.Def.funs(kn, s, d0), Nil{}, bs),
           (%def.funs.eq(kn, s, d0) :
             {Sb.Funs.bodies(Sb.Def.funs(kn, s, d0), bs) == Sb.Funs.bodies(_, Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0)) : List<&2, Cd.Body>};
            Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Sb.Funs.bodies(Sb.Def.funs(kn, s, d0), r), bs, Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0), ebs))))
      +once2 : Boo.True(Bp.Homes.are_once(hs2)) =
        (%Equal.sym(Bool, Bp.Homes.has(hs, Nt.Home.def{s, k}), False{}, not.in.hs(hs, seen, s, k, hsub, hnone)) :
          Boo.True(Bool.and(Bool.not(_), Bp.Homes.are_once(hs))); once)
      +allk2 : We.AllKnown(hs2, ds) =
        ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d0}, eds) : Boo.True(Maybe.is_some(&2, Bk.Def, _)); {==}), allk)
      +sih2 : SeenInHs(seen2, ds, hs2) =
        (Boo.or.r(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, ds)), Bp.Homes.has(hs2, Nt.Home.def{s, k}),
           Boo.or.l(Nt.Home.is_eq(Nt.Home.def{s, k}, Nt.Home.def{s, k}), Bp.Homes.has(hs, Nt.Home.def{s, k}), We.home.refl(Nt.Home.def{s, k}))),
         seen.in.hs.weaken(seen, ds, Nt.Home.def{s, k}, hs, sih))
      +ap_new : AllPending(Sb.Bodies.homes(Home.bodies(Nt.Home.def{s, k}, ds, kn), Nil{}), seen2, List.append(&2, Nt.Home, ns2, q_all)) =
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d0}, eds) :
          AllPending(Sb.Bodies.homes(Sb.Defs.bodies(_, kn, s), Nil{}), seen2, List.append(&2, Nt.Home, ns2, q_all));
         pending.self(Sb.Bodies.homes(bnew, Nil{}), List.append(&2, Nt.Home, ns2, q_all), seen2,
           app.sub.l(Sb.Bodies.homes(bnew, Nil{}), ns2, q_all, bodies.homes.nil.sub(bnew, ns, Nil{}, Unit{}))))
      +hsp2 : HsPending(hs2, ds, kn, seen2, List.append(&2, Nt.Home, ns2, q_all)) =
        (ap_new, hs.pending.mono(hs, ds, kn, seen, List.append(&2, Nt.Home, ns, q_all), seen2, List.append(&2, Nt.Home, ns2, q_all), sub_s, sub_nq, hsp))
      +hgrow : Grow(hs, seen, ns, hs2, seen2, ns2) =
        (sub_s, (sub_n, (K.le.succ(We.count(hs), We.count(hs), K.le.refl(We.count(hs))),
          Boo.or.r(is.nil(Nt.Home, ns2), Bool.or(Bool.not(is.nil(Nt.Home, ns)), Nat.is_lt(We.count(hs), 1n+We.count(hs))),
            Boo.or.r(Bool.not(is.nil(Nt.Home, ns)), Nat.is_lt(We.count(hs), 1n+We.count(hs)), K.le.lt(We.count(hs), 1n+We.count(hs), K.le.refl(1n+We.count(hs))))))))
      (hs2, (seen2,
        (({==}, (ebs2, (once2, (allk2, ((h_in, homes.sub.weaken(hs, Nt.Home.def{s, k}, seen, hsub)), (sih2, hsp2)))))),
         (hgrow, h_in))))

def walk.add.ok(old: Maybe<&2, Unit>, +s: Nt.Side, +k: Name(),
  +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +has: Nm.Trie<Unit>, +bs: List<&2, Cd.Body>, +ns: List<&2, Nt.Home>,
  +eold: {Nm.Trie.get(Unit, Sb.Home.key(s, k), has) == old : Maybe<&2, Unit>},
  inv: RoundInv(ds, kn, bs0, q_all, hs, seen, Sb.Walk{has, bs, ns})) ->
  AddRes(ds, kn, bs0, q_all, hs, seen, ns, Nt.Home.def{s, k}, Sb.Walk.add(old, s, k, Sb.Walk{has, bs, ns}, ds, kn)):
  match old eold inv:
    case Some{Unit{}} esome Tuple{+ehas, Tuple{+ebs, Tuple{+once, Tuple{+allk, Tuple{+hsub, Tuple{+sih, hsp}}}}}}:
      +hsm : Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)))) =
        (%ehas : Boo.True(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), _)));
         %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, Sb.Home.key(s, k), has), Some{Unit{}}, esome) : Boo.True(Maybe.is_some(&2, Unit, _)); {==})
      (hs, (seen, ((ehas, (ebs, (once, (allk, (hsub, (sih, hsp)))))), (grow.refl(hs, seen, ns), seen.get(seen, s, k, hsm)))))
    case None{} enone Tuple{+ehas, Tuple{+ebs, Tuple{+once, Tuple{+allk, Tuple{+hsub, Tuple{+sih, hsp}}}}}}:
      +hnone : {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>} =
        (%ehas : {Nm.Trie.get(Unit, Sb.Home.key(s, k), _) == None{} : Maybe<&2, Unit>}; enone)
      %Equal.sym(Nm.Trie<Unit>, has, Seen.trie(seen), ehas) :
        AddRes(ds, kn, bs0, q_all, hs, seen, ns, Nt.Home.def{s, k}, Sb.Walk.with(Sb.Defs.bodies(Nm.Trie.get(Bk.Def, k, ds), kn, s), Nm.Trie.set(Unit, Sb.Home.key(s, k), Some{Unit{}}, _), bs, ns))
      walk.add.none.def(Nm.Trie.get(Bk.Def, k, ds), s, k, ds, kn, bs0, q_all, hs, seen, bs, ns, {==}, hnone, ebs, once, allk, hsub, sih, hsp)

# Walk.round preserves RoundInv + Grow and moves all of q into seen'
# ------------------------------------------------------------------

def RoundRes(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, w2: Sb.Walk) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs2 =>
    Sigma<&2, &2, List<&2, Nt.Home>, seen2 =>
      K.P2(RoundInv(ds, kn, bs0, q_all, hs2, seen2, w2),
        K.P2(Grow(hs, seen, ns, hs2, seen2, Walk.ns(w2)),
          DefsSub(q, seen2)))>>

def grow.seen(-hs: List<&2, Nt.Home>, -seen: List<&2, Nt.Home>, -ns: List<&2, Nt.Home>,
  -hs2: List<&2, Nt.Home>, -seen2: List<&2, Nt.Home>, -ns2: List<&2, Nt.Home>,
  g: Grow(hs, seen, ns, hs2, seen2, ns2)) -> HomesSub(seen, seen2):
  match g:
    case Tuple{s, _}:
      s

def grow.prog(-hs: List<&2, Nt.Home>, -seen: List<&2, Nt.Home>, -ns: List<&2, Nt.Home>,
  -hs2: List<&2, Nt.Home>, -seen2: List<&2, Nt.Home>, -ns2: List<&2, Nt.Home>,
  g: Grow(hs, seen, ns, hs2, seen2, ns2)) ->
  {Bool.or(is.nil(Nt.Home, ns2), Bool.or(Bool.not(is.nil(Nt.Home, ns)), Nat.is_lt(We.count(hs), We.count(hs2)))) == True{} : Bool}:
  match g:
    case Tuple{_, Tuple{_, Tuple{_, p}}}:
      p

def round.join(+s: Nt.Side, +k: Name(), +rest: List<&2, Nt.Home>,
  +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>,
  +hs1: List<&2, Nt.Home>, +seen1: List<&2, Nt.Home>, +ns1: List<&2, Nt.Home>, +w2: Sb.Walk,
  g1: Grow(hs, seen, ns, hs1, seen1, ns1), hh1: Boo.True(Bp.Homes.has(seen1, Nt.Home.def{s, k})),
  r2: RoundRes(ds, kn, bs0, q_all, hs1, seen1, ns1, rest, w2)) ->
  RoundRes(ds, kn, bs0, q_all, hs, seen, ns, Con{Nt.Home.def{s, k}, rest}, w2):
  (+hs2, (+seen2, (inv2, (+g2, sub2)))) = r2
  +s12 = grow.seen(hs1, seen1, ns1, hs2, seen2, Walk.ns(w2), g2)
  (hs2, (seen2, (inv2, (grow.trans(hs, seen, ns, hs1, seen1, ns1, hs2, seen2, Walk.ns(w2), g1, g2),
    (homes.sub.mem(seen1, seen2, Nt.Home.def{s, k}, s12, hh1), sub2)))))

def round.step(+s: Nt.Side, +k: Name(), +rest: List<&2, Nt.Home>,
  +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>,
  +w1: Sb.Walk, +w2: Sb.Walk,
  r1: AddRes(ds, kn, bs0, q_all, hs, seen, ns, Nt.Home.def{s, k}, w1),
  go: @+hs1: List<&2, Nt.Home> -> @+seen1: List<&2, Nt.Home> -> RoundInv(ds, kn, bs0, q_all, hs1, seen1, w1) -> RoundRes(ds, kn, bs0, q_all, hs1, seen1, Walk.ns(w1), rest, w2)) ->
  RoundRes(ds, kn, bs0, q_all, hs, seen, ns, Con{Nt.Home.def{s, k}, rest}, w2):
  (+hs1, (+seen1, (inv1, (g1, hh1)))) = r1
  round.join(s, k, rest, ds, kn, bs0, q_all, hs, seen, ns, hs1, seen1, Walk.ns(w1), w2, g1, hh1, go(hs1, seen1, inv1))

def walk.round.ok(q: List<&2, Nt.Home>, w: Sb.Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, inv: RoundInv(ds, kn, bs0, q_all, hs, seen, w)) ->
  RoundRes(ds, kn, bs0, q_all, hs, seen, Walk.ns(w), q, Sb.Walk.round(q, w, ds, kn)):
  match q w inv:
    case Nil{} Sb.Walk{+has, +bs, +ns} i:
      (hs, (seen, (i, (grow.refl(hs, seen, ns), Unit{}))))
    case Con{Nt.Home.def{+s, +k}, +rest} Sb.Walk{+has, +bs, +ns} i:
      +w1 = Sb.Walk.add(Nm.Trie.get(Unit, Sb.Home.key(s, k), has), s, k, Sb.Walk{has, bs, ns}, ds, kn)
      round.step(s, k, rest, ds, kn, bs0, q_all, hs, seen, ns, w1, Sb.Walk.round(rest, w1, ds, kn),
        walk.add.ok(Nm.Trie.get(Unit, Sb.Home.key(s, k), has), s, k, ds, kn, bs0, q_all, hs, seen, has, bs, ns, {==}, i),
        +hs1 => +seen1 => inv1 => walk.round.ok(rest, w1, ds, kn, bs0, q_all, hs1, seen1, inv1))
    case Con{Nt.Home.rt{}, +rest} Sb.Walk{+has, +bs, +ns} i:
      walk.round.ok(rest, Sb.Walk{has, bs, ns}, ds, kn, bs0, q_all, hs, seen, i)

# Full Walk.go: ends with ns == Nil!
# ----------------------------------

def DoneRes(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +out: List<&2, Cd.Body>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    Sigma<&2, &2, List<&2, Nt.Home>, seen =>
      K.P2({out == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
        K.P2(Boo.True(Bp.Homes.are_once(hs)),
          K.P2(SeenInHs(seen, ds, hs),
            K.P2(AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, Nil{}),
              HsPending(hs, ds, kn, seen, Nil{})))))>>

def not.le.lt(a: Nat, b: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, a) == True{} : Bool}) -> Empty:
  match a b h1 h2:
    case 0n 0n _ h:
      K.ff(Empty, h)
    case 0n 1n+_ _ h:
      K.ff(Empty, h)
    case 1n+_ 0n h _:
      K.ff(Empty, h)
    case 1n+p 1n+q h10 h20:
      not.le.lt(p, q, h10, h20)

def step.budget(+a: Nat, +b: Nat, +p: Nat, +lim: Nat,
  h1: {Nat.is_lt(lim, Nat.add(a, 1n+p)) == True{} : Bool},
  h2: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(lim, Nat.add(b, p)) == True{} : Bool}:
  +hl1 : {Nat.is_le(1n+a, b) == True{} : Bool} = K.lt.le(a, b, h2)
  +heq : {Nat.add(a, 1n+p) == Nat.add(1n+a, p) : Nat} = K.add.succ(a, p)
  +hl2 : {Nat.is_le(Nat.add(1n+a, p), Nat.add(b, p)) == True{} : Bool} =
    (%K.add.comm(p, 1n+a) : {Nat.is_le(_, Nat.add(b, p)) == True{} : Bool};
     %K.add.comm(p, b) : {Nat.is_le(Nat.add(p, 1n+a), _) == True{} : Bool};
     K.le.mono(p, 1n+a, b, hl1))
  lt.le.lt(lim, Nat.add(1n+a, p), Nat.add(b, p), (%heq : {Nat.is_lt(lim, _) == True{} : Bool}; h1), hl2)

def walk.go.nil(p: Nat, +has2: Nm.Trie<Unit>, +bs2: List<&2, Cd.Body>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>,
  ebs2: {bs2 == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs2, ds, kn)), bs0) : List<&2, Cd.Body>},
  once2: Boo.True(Bp.Homes.are_once(hs2)), sih2: SeenInHs(seen2, ds, hs2),
  ap2: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen2, Nil{}),
  hsp2: HsPending(hs2, ds, kn, seen2, Nil{})) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, Sb.Walk{has2, bs2, Nil{}}, ds, kn)):
  match p:
    case 0n:
      (hs2, (seen2, (ebs2, (once2, (sih2, (ap2, hsp2))))))
    case 1n+_:
      (hs2, (seen2, (ebs2, (once2, (sih2, (ap2, hsp2))))))

def walk.go.next(w2: Sb.Walk, +p: Nat, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>,
  +hb: {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs), 1n+p)) == True{} : Bool},
  +hprog: {Bool.or(is.nil(Nt.Home, Walk.ns(w2)), Bool.or(False{}, Nat.is_lt(We.count(hs), We.count(hs2)))) == True{} : Bool},
  +subq: DefsSub(q, seen2),
  rinv2: RoundInv(ds, kn, bs0, q, hs2, seen2, w2),
  ap02: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen2, Walk.ns(w2)),
  go: @+hs3: List<&2, Nt.Home> -> @+seen3: List<&2, Nt.Home> ->
    Inv(ds, kn, bs0, hs3, seen3, w2) ->
    {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs3), p)) == True{} : Bool} ->
    DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn)):
  match w2 hprog rinv2 ap02 go:
    case Sb.Walk{+has2, +bs2, Nil{}} _ Tuple{_, Tuple{ebs2, Tuple{once2, Tuple{_, Tuple{_, Tuple{sih2, hsp2}}}}}} ap2 _:
      +hsp_clean = hs.pending.drop.q(hs2, ds, kn, seen2, Nil{}, q, subq, hsp2)
      walk.go.nil(p, has2, bs2, ds, kn, bs0, hs2, seen2, ebs2, once2, sih2, ap2, hsp_clean)
    case Sb.Walk{+has2, +bs2, Con{+h2, +ns2}} hlt Tuple{ehas2, Tuple{ebs2, Tuple{once2, Tuple{allk2, Tuple{hsub2, Tuple{sih2, hsp2}}}}}} ap2 go0:
      +hsp_clean = hs.pending.drop.q(hs2, ds, kn, seen2, Con{h2, ns2}, q, subq, hsp2)
      +hb2 = step.budget(We.count(hs), We.count(hs2), p, Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), hb, hlt)
      go0(hs2, seen2, (ehas2, (ebs2, (once2, (allk2, (hsub2, (sih2, (ap2, hsp_clean))))))), hb2)

def walk.go.step.in(+p: Nat, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, +w2: Sb.Walk,
  +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>, +g2: Grow(hs, seen, Nil{}, hs2, seen2, Walk.ns(w2)), +subq: DefsSub(q, seen2),
  +hb: {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs), 1n+p)) == True{} : Bool},
  ap0: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, q),
  rinv2: RoundInv(ds, kn, bs0, q, hs2, seen2, w2),
  go: @+hs3: List<&2, Nt.Home> -> @+seen3: List<&2, Nt.Home> ->
    Inv(ds, kn, bs0, hs3, seen3, w2) ->
    {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs3), p)) == True{} : Bool} ->
    DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn)):
  +s_sub = grow.seen(hs, seen, Nil{}, hs2, seen2, Walk.ns(w2), g2)
  +hprog = grow.prog(hs, seen, Nil{}, hs2, seen2, Walk.ns(w2), g2)
  +ap02 : AllPending(Sb.Bodies.homes(bs0, Nil{}), seen2, Walk.ns(w2)) =
    pending.shift(Sb.Bodies.homes(bs0, Nil{}), seen, q, seen2, Walk.ns(w2), s_sub, subq, ap0)
  walk.go.next(w2, p, ds, kn, bs0, q, hs, hs2, seen2, hb, hprog, subq, rinv2, ap02, go)

def walk.go.step(+p: Nat, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, +w2: Sb.Walk,
  +hb: {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs), 1n+p)) == True{} : Bool},
  ap0: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, q),
  rr: RoundRes(ds, kn, bs0, q, hs, seen, Nil{}, q, w2),
  go: @+hs2: List<&2, Nt.Home> -> @+seen2: List<&2, Nt.Home> ->
    Inv(ds, kn, bs0, hs2, seen2, w2) ->
    {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs2), p)) == True{} : Bool} ->
    DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn)):
  match rr:
    case Tuple{+hs2, Tuple{+seen2, Tuple{rinv2, Tuple{g2, subq}}}}:
      walk.go.step.in(p, ds, kn, bs0, hs, seen, q, w2, hs2, seen2, g2, subq, hb, ap0, rinv2, go)

def walk.go.ok(r: Nat, w: Sb.Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  inv: Inv(ds, kn, bs0, hs, seen, w),
  +hb: {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), Nat.add(We.count(hs), r)) == True{} : Bool}) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(r, w, ds, kn)):
  match r w inv hb:
    case 0n Sb.Walk{_, +bs, Nil{}} Tuple{_, Tuple{ebs, Tuple{once, Tuple{_, Tuple{_, Tuple{sih, Tuple{ap0, hsp}}}}}}} _:
      (hs, (seen, (ebs, (once, (sih, (ap0, hsp))))))
    case 0n Sb.Walk{_, +bs, Con{_, _}} Tuple{_, Tuple{_, Tuple{once, Tuple{allk, _}}}} hb0:
      +hb1 : {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), We.count(hs)) == True{} : Bool} =
        (%K.add.zero(We.count(hs)) : {Nat.is_lt(Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), _) == True{} : Bool}; hb0)
      Empty.absurd(DoneRes(ds, kn, bs0, bs), not.le.lt(We.count(hs), Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n)), We.homes.few(hs, ds, once, allk), hb1))
    case 1n+_ Sb.Walk{_, +bs, Nil{}} Tuple{_, Tuple{ebs, Tuple{once, Tuple{_, Tuple{_, Tuple{sih, Tuple{ap0, hsp}}}}}}} _:
      (hs, (seen, (ebs, (once, (sih, (ap0, hsp))))))
    case 1n+(+p) Sb.Walk{+has, +bs, Con{+h, +ns}} Tuple{ehas, Tuple{ebs, Tuple{once, Tuple{allk, Tuple{hsub, Tuple{sih, Tuple{ap0, hsp}}}}}}} hb0:
      +q : List<&2, Nt.Home> = Con{h, ns}
      +w_in : Sb.Walk = Sb.Walk{has, bs, Nil{}}
      +w2 = Sb.Walk.round(q, w_in, ds, kn)
      walk.go.step(p, ds, kn, bs0, hs, seen, q, w2, hb0, ap0,
        walk.round.ok(q, w_in, ds, kn, bs0, q, hs, seen, (ehas, (ebs, (once, (allk, (hsub, (sih, hsp))))))),
        +hs2 => +seen2 => inv2 => hb2 => walk.go.ok(p, w2, ds, kn, bs0, hs2, seen2, inv2, hb2))

# From DoneRes (ns == Nil) to Bp.Homes.are_ok(n, ds, hs)
# -------------------------------------------------------

def or.f.end(b: Bool, h: Boo.True(Bool.or(b, False{}))) -> Boo.True(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def pending.nil.mem.if(eq: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  heq: {Nt.Home.is_eq(x, Nt.Home.def{s, k}) == eq : Bool},
  hm: Boo.True(Bool.or(eq, Bp.Homes.has(rest, Nt.Home.def{s, k}))),
  px: Pending(x, seen, Nil{}),
  ih: Boo.True(Bp.Homes.has(rest, Nt.Home.def{s, k})) -> Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k}))) ->
  Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})):
  match eq:
    case True{}:
      +px2 : Pending(Nt.Home.def{s, k}, seen, Nil{}) = (%We.home.eq(x, Nt.Home.def{s, k}, heq) : Pending(_, seen, Nil{}); px)
      or.f.end(Bp.Homes.has(seen, Nt.Home.def{s, k}), px2)
    case False{}:
      ih(hm)

def pending.nil.mem(a: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  ap: AllPending(a, seen, Nil{}), hm: Boo.True(Bp.Homes.has(a, Nt.Home.def{s, k}))) ->
  Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})):
  match a ap:
    case Nil{} _:
      K.ff(Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})), hm)
    case Con{+x, +rest} Tuple{px, ar}:
      pending.nil.mem.if(Nt.Home.is_eq(x, Nt.Home.def{s, k}), x, rest, seen, s, k, {==}, hm, px, hm0 => pending.nil.mem(rest, seen, s, k, ar, hm0))

def known.in.parts(m: Maybe<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Name(),
  +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>},
  hmem: Boo.True(Maybe.is_some(&2, Bk.Def, m)) -> Boo.True(Bp.Homes.has(hs, Nt.Home.def{s, k}))) ->
  Boo.True(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m)), Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}))):
  match m:
    case Some{+x}:
      Boo.or.r(False{}, Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k}),
        W.has.part(hs, n, ds, s, k, x, e, hmem({==})))
    case None{}:
      {==}

def sub.blocks.within(gs: List<&2, Nt.Home>, +bs: List<&2, Fl.Block>, +pre: List<&2, Nt.Fun>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>,
  +b: Boo.True(B.Blocks.are_bare(bs)), +sih: SeenInHs(seen, Bd.Defs.of(ds), hs),
  +ap: AllPending(Sb.Bodies.homes(Sb.Funs.bodies(pre, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{}),
  q: HomesSub(gs, Bp.Blocks.homes(bs))) ->
  Boo.True(Bp.Homes.within(gs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  match gs q:
    case Nil{} _:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{hx, qr}:
      +hfun : Boo.True(Fun.Funs.has(Sl.Home.funs(bs), s, k)) = Jn.obj.has(bs, s, k, b, hx)
      +hseen : Boo.True(Bp.Homes.has(seen, Nt.Home.def{s, k})) =
        pending.nil.mem(Sb.Bodies.homes(Sb.Funs.bodies(pre, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, s, k, ap,
          Cn.start.homes.has(pre, Sl.Home.funs(bs), Nil{}, s, k, hfun))
      Boo.and.i(Bool.or(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, Bd.Defs.of(ds))), Fs.Parts.has(W.Parts.of(hs, n, ds), Nt.Home.def{s, k})),
        Bp.Homes.within(rest, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)),
        known.in.parts(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), hs, n, ds, s, k, {==},
          hk => seen.in.hs.get(seen, Bd.Defs.of(ds), hs, Nt.Home.def{s, k}, sih, hseen, hk)),
        sub.blocks.within(rest, bs, pre, hs, seen, n, ds, b, sih, ap, qr))
    case Con{Nt.Home.rt{}, +rest} Tuple{_, qr}:
      sub.blocks.within(rest, bs, pre, hs, seen, n, ds, b, sih, ap, qr)

def blocks.in.of(+bs: List<&2, Fl.Block>, +pre: List<&2, Nt.Fun>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  +n: Nat, +ds: List<&2, Bk.Def>, +b: Boo.True(B.Blocks.are_bare(bs)),
  +sih: SeenInHs(seen, Bd.Defs.of(ds), hs),
  +ap: AllPending(Sb.Bodies.homes(Sb.Funs.bodies(pre, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{})) ->
  Boo.True(Hm.Blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)) : Boo.True(_)
  sub.blocks.within(Bp.Blocks.homes(bs), bs, pre, hs, seen, n, ds, b, sih, ap, homes.sub.refl(Bp.Blocks.homes(bs)))

def in.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  +a: Boo.True(Hm.Blocks.in(xs, t, ps)), b: Boo.True(Hm.Blocks.in(ys, t, ps))) ->
  Boo.True(Hm.Blocks.in(List.append(&2, Fl.Block, xs, ys), t, ps)):
  match xs:
    case Nil{}:
      b
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      Boo.and.i(Hm.Code.in(c, t, ps), Hm.Blocks.in(List.append(&2, Fl.Block, rest, ys), t, ps),
        K.and.l(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a),
        in.app(rest, ys, t, ps, K.and.r(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), b))

def part.in.of(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: Name(), +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  +n: Nat, +ds: List<&2, Bk.Def>, +ps: List<&2, Fs.Part>,
  +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>},
  +sih: SeenInHs(seen, Bd.Defs.of(ds), hs),
  +ap: AllPending(Sb.Bodies.homes(Sb.Defs.bodies(m, Bd.Known.of(n, ds), s), Nil{}), seen, Nil{}),
  a: Boo.True(Hm.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(hs, n, ds)))) ->
  Boo.True(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), ps)), Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  match m g ap:
    case Some{+d} eq ap0:
      +kn = Bd.Known.of(n, ds)
      +bs = Bp.Def.blocks(kn, s, d)
      +b = {(%eq : Boo.True(B.Blocks.are_bare(W.Side.blocks(_, s, kn))); Ba.home.bare(Nt.Home.def{s, k}, n, ds)) : Boo.True(B.Blocks.are_bare(bs))}
      +ap1 : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(Nil{}, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{}) =
        (%def.funs.eq(kn, s, d) : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(_, Nil{}), Nil{}), seen, Nil{}); ap0)
      in.app(bs, Fs.Parts.blocks(ps), Bd.Defs.of(ds), W.Parts.of(hs, n, ds),
        blocks.in.of(bs, Nil{}, hs, seen, n, ds, b, sih, ap1), a)
    case None{} _ _:
      a

def parts.in.of(ms: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>,
  +sih: SeenInHs(seen, Bd.Defs.of(ds), hs), hsp: HsPending(ms, Bd.Defs.of(ds), Bd.Known.of(n, ds), seen, Nil{})) ->
  Boo.True(Hm.Blocks.in(Fs.Parts.blocks(W.Parts.of(ms, n, ds)), Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  match ms hsp:
    case Nil{} _:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ap, hr}:
      part.in.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, hs, seen, n, ds, W.Parts.of(rest, n, ds), {==}, sih, ap,
        parts.in.of(rest, hs, seen, n, ds, sih, hr))
    case Con{Nt.Home.rt{}, +rest} Tuple{_, hr}:
      parts.in.of(rest, hs, seen, n, ds, sih, hr)

def done.ok(+n: Nat, +ds: List<&2, Bk.Def>, +rt: List<&2, Nt.Fun>,
  dr: DoneRes(Bd.Defs.of(ds), Bd.Known.of(n, ds), Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(Bd.Known.of(n, ds)), Nil{})),
    Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Defs.of(ds), 0n)),
      Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(Bd.Known.of(n, ds)), Nil{}))), Bd.Defs.of(ds), Bd.Known.of(n, ds)))) ->
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K.P2(Bp.Homes.are_ok(n, ds, hs),
      {Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Defs.of(ds), 0n)),
         Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(Bd.Known.of(n, ds)), Nil{}))), Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
       Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds))),
         Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Nil{}))) : List<&2, Cd.Body>})>:
  (+hs, (+seen, (ebs, (once, (+sih, (+ap0, hsp)))))) = dr
  +kn = Bd.Known.of(n, ds)
  +t = Bd.Defs.of(ds)
  +st = Bp.Start.blocks(kn)
  +ps = W.Parts.of(hs, n, ds)
  +bs = List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps))
  +ap_st : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(st), Nil{})), Nil{}), seen, Nil{}) =
    (%start.same(kn) : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(rt, Sb.Funs.bodies(_, Nil{})), Nil{}), seen, Nil{}); ap0)
  +hclosed : Boo.True(Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), t)) =
    (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), t, ps), Hm.Blocks.in(bs, t, ps), Hm.blocks.in(bs, t, ps)) : Boo.True(_);
     in.app(st, Fs.Parts.blocks(ps), t, ps,
       blocks.in.of(st, rt, hs, seen, n, ds, Ba.start.bare(n, ds), sih, ap_st),
       parts.in.of(hs, hs, seen, n, ds, sih, hsp)))
  +ebs2 : {Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, t, 0n)),
             Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn), Nil{}))), t, kn) ==
           Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, kn)),
             Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(st), Nil{}))) : List<&2, Cd.Body>} =
    (%start.same(kn) :
       {Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, t, 0n)),
          Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn), Nil{}))), t, kn) ==
        Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, t, kn)),
          Sb.Funs.bodies(rt, Sb.Funs.bodies(_, Nil{}))) : List<&2, Cd.Body>}; ebs)
  (hs, (Boo.and.i(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), t), once, hclosed), ebs2))

def prog.source(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Rup.Source{Rt.Runtime.funs(), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))} == Ss.Prog.source(Bp.Book.prog(n, ds, hs)) : Rup.Source}:
  So.source.same(Rup.Source{Rt.Runtime.funs(), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}, Ss.Prog.source(Bp.Book.prog(n, ds, hs)), ({==}, ({==}, {==})))

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Sb.Funs.bodies(fs, r) == Ls.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, xs => Con{Cd.Fun.body(f), xs}, Sb.Funs.bodies(rest, r), Ls.Funs.bodies(rest, r), funs.bodies.same(rest, r))

def parts.bodies.same(ps: List<&2, Nt.Part>, +r1: List<&2, Cd.Body>, +r2: List<&2, Cd.Body>, hr: {r1 == r2 : List<&2, Cd.Body>}) ->
  {Parts.bodies(ps, r1) == Ls.Parts.bodies(ps, r2) : List<&2, Cd.Body>}:
  match ps:
    case Nil{}:
      hr
    case Con{Nt.Part{_, +fs}, +rest}:
      Equal.trans(List<&2, Cd.Body>, Sb.Funs.bodies(fs, Parts.bodies(rest, r1)), Sb.Funs.bodies(fs, Ls.Parts.bodies(rest, r2)), Ls.Funs.bodies(fs, Ls.Parts.bodies(rest, r2)),
        Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Sb.Funs.bodies(fs, r), Parts.bodies(rest, r1), Ls.Parts.bodies(rest, r2), parts.bodies.same(rest, r1, r2, hr)),
        funs.bodies.same(fs, Ls.Parts.bodies(rest, r2)))

def source.bodies.same(c: Rup.Source) -> {Source.bodies(c) == Ls.Source.bodies(c) : List<&2, Cd.Body>}:
  match c:
    case Rup.Source{+rs, +ss, +ps}:
      parts.bodies.same(ps, Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})), Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})),
        Equal.trans(List<&2, Cd.Body>, Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})), Sb.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})), Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{})),
          Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, r => Sb.Funs.bodies(rs, r), Sb.Funs.bodies(ss, Nil{}), Ls.Funs.bodies(ss, Nil{}), funs.bodies.same(ss, Nil{})),
          funs.bodies.same(rs, Ls.Funs.bodies(ss, Nil{}))))

def WalkFrom(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K.P2(Bp.Homes.are_ok(n, ds, hs),
      {Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
       Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}) : List<&2, Cd.Body>})>

def walk.from.wrap(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>,
  r: Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K.P2(Bp.Homes.are_ok(n, ds, hs),
      {Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Defs.of(ds), 0n)),
         Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(Bd.Known.of(n, ds)), Nil{}))), Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
       Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds))),
         Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Nil{}))) : List<&2, Cd.Body>})>) -> WalkFrom(rt, n, ds):
  (+hs, (ok, e)) = r
  +kn = Bd.Known.of(n, ds)
  +t = Bd.Defs.of(ds)
  +bs0 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn), Nil{}))
  +m = Nat.mul(3n, Bd.Trie.size(Bk.Def, t, 0n))
  +c : Rup.Source = Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(kn)), Ss.Parts.native(Bp.Homes.parts(hs, t, kn))}
  (hs, (ok, Equal.trans(List<&2, Cd.Body>,
    Sb.Walk.go(1n+m, Sb.Start.walk(bs0), t, kn), Source.bodies(c), Ls.Source.bodies(c), e, source.bodies.same(c))))

# Keep Rt.Runtime.funs() abstract as rt so Bend does not evaluate the runtime
def walk.from(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> WalkFrom(rt, n, ds):
  +kn = Bd.Known.of(n, ds)
  +t = Bd.Defs.of(ds)
  +bs0 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn), Nil{}))
  +m = Nat.mul(3n, Bd.Trie.size(Bk.Def, t, 0n))
  +inv0 : Inv(t, kn, bs0, Nil{}, Nil{}, Sb.Start.walk(bs0)) =
    ({==}, ({==}, ({==}, (Unit{}, (Unit{}, (Unit{}, (pending.self(Sb.Bodies.homes(bs0, Nil{}), Sb.Bodies.homes(bs0, Nil{}), Nil{}, homes.sub.refl(Sb.Bodies.homes(bs0, Nil{}))), Unit{})))))))
  walk.from.wrap(rt, n, ds, done.ok(n, ds, rt, walk.go.ok(1n+m, Sb.Start.walk(bs0), t, kn, bs0, Nil{}, Nil{}, inv0, K.le.lt(m, 1n+m, K.le.refl(1n+m)))))

def u32.bytes.same(x: U32, +r: List<&2, Word(8n)>) ->
  {Sb.U32.bytes(x, r) == Ls.U32.bytes(x, r) : List<&2, Word(8n)>}:
  match x:
    case U32{_}:
      {==}

def words.bytes.same(ws: List<&2, U32>, +r: List<&2, Word(8n)>) ->
  {Sb.Words.bytes(ws, r) == Ls.Words.bytes(ws, r) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      {==}
    case Con{U32{+w}, +rest}:
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(U32{w}, t),
        Sb.Words.bytes(rest, r), Ls.Words.bytes(rest, r), words.bytes.same(rest, r))

def code.bytes.same(+ms: List<&2, U32>, ws: List<&2, U32>) ->
  {Sb.Code.bytes(ms, ws) == Ls.Code.bytes(ms, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +sw = Sb.Words.bytes(ms, Nil{})
      +lw = Ls.Words.bytes(ms, Nil{})
      Equal.trans(List<&2, Word(8n)>,
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, t),
          Sb.U32.bytes(n, sw), Ls.U32.bytes(n, sw), u32.bytes.same(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, Ls.U32.bytes(n, t)), sw, lw, words.bytes.same(ms, Nil{})))
    case Con{+x, +rest}:
      +n = U32.from_nat(List.length(&2, U32, ms))
      +st = Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{}))
      +lt = Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))
      +et : {st == lt : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, st, Ls.U32.bytes(x, Sb.Words.bytes(rest, Nil{})), lt,
          u32.bytes.same(x, Sb.Words.bytes(rest, Nil{})),
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(x, t),
            Sb.Words.bytes(rest, Nil{}), Ls.Words.bytes(rest, Nil{}), words.bytes.same(rest, Nil{})))
      +sw = Sb.Words.bytes(ms, st)
      +lw = Ls.Words.bytes(ms, lt)
      +ew : {sw == lw : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>, sw, Sb.Words.bytes(ms, lt), lw,
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Sb.Words.bytes(ms, t), st, lt, et),
          words.bytes.same(ms, lt))
      Equal.trans(List<&2, Word(8n)>,
        Sb.U32.bytes(1, Sb.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, sw)),
        Ls.U32.bytes(1, Ls.U32.bytes(n, lw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, t),
          Sb.U32.bytes(n, sw), Ls.U32.bytes(n, sw), u32.bytes.same(n, sw)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, t => Ls.U32.bytes(1, Ls.U32.bytes(n, t)), sw, lw, ew))

def code.bytes.box.same(+b: Lk.Box, ws: List<&2, U32>) ->
  {Sb.Code.bytes.box(b, ws) == Ls.Code.bytes.box(b, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      code.bytes.same(Lk.Box.words(b), Nil{})
    case Con{+x, +rest}:
      code.bytes.same(Lk.Box.words(b), Con{x, rest})

def map.code.bytes.eq(m: Maybe<&2, List<&2, U32>>, +b: Lk.Box) ->
  {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Sb.Code.bytes.box(b, ws), m) ==
   Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(b, ws), m) : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case None{}:
      {==}
    case Some{+ws}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t},
        Sb.Code.bytes.box(b, ws), Ls.Code.bytes.box(b, ws), code.bytes.box.same(b, ws))

def bodies.bytes.eq(+b: Lk.Box, +bs: List<&2, Cd.Body>, +most: U32) ->
  {Sb.Bodies.bytes.of(b, bs, most) == Ls.Bodies.bytes.of(b, bs, most) : Maybe<&2, List<&2, Word(8n)>>}:
  map.code.bytes.eq(Lk.Program.code.box(b, bs, most), b)

def walk.from.subst(+rt1: List<&2, Nt.Fun>, +rt2: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>,
  e: {rt1 == rt2 : List<&2, Nt.Fun>}, h: WalkFrom(rt2, n, ds)) -> WalkFrom(rt1, n, ds):
  %Equal.sym(List<&2, Nt.Fun>, rt1, rt2, e) : WalkFrom(_, n, ds)
  h

def from.law.of(+b: Lk.Box, +rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs),
  +most: U32, +w: List<&2, Word(8n)>,
  eb: {Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) == Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}) : List<&2, Cd.Body>},
  e: {Sb.Bodies.bytes.of(b, Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Ls.Bodies.bytes.of(b, Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}:
  +bs1 = Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds))
  +bs2 = Ls.Source.bodies(Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))})
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Ls.Bodies.bytes.of(b, bs2, most), Sb.Bodies.bytes.of(b, bs2, most), Some{w},
    Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes.of(b, bs2, most), Ls.Bodies.bytes.of(b, bs2, most), bodies.bytes.eq(b, bs2, most)),
    Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes.of(b, bs2, most), Sb.Bodies.bytes.of(b, bs1, most), Some{w},
      Equal.cong(List<&2, Cd.Body>, Maybe<&2, List<&2, Word(8n)>>, bs => Sb.Bodies.bytes.of(b, bs, most), bs2, bs1, Equal.sym(List<&2, Cd.Body>, bs1, bs2, eb)), e))

def source.bytes.def(+c: Rup.Source, +most: U32) ->
  {Ls.Source.bytes(c, most) == Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def bodies.bytes.def(+bs: List<&2, Cd.Body>, +most: U32) ->
  {Sb.Bodies.bytes(bs, most) == Sb.Bodies.bytes.of(Lk.Box{}, bs, most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def prog.of(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>,
  h: WalkFrom(Rt.Runtime.funs(), n, ds),
  e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Spb.Program.of(n, ds, most, w):
  (+hs, (+ok, eb)) = h
  +c : Rup.Source = Rup.Source{Rt.Runtime.funs(), Sl.Home.funs(Bp.Start.blocks(Bd.Known.of(n, ds))), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}
  +bs = Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds))
  (hs, (ok,
    (%prog.source(n, ds, hs) : {Ls.Source.bytes(_, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Ls.Source.bytes(c, most), Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most), source.bytes.def(c, most)) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     from.law.of(Lk.Box{}, Rt.Runtime.funs(), n, ds, hs, ok, most, w, eb,
       (%bodies.bytes.def(bs, most) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))

# LAW: a compiled SPIR-V program of the book ds is that of its program with some closed homes hs
def Spb.program.prog(n, ds, most, w, e):
  prog.of(n, ds, most, w, walk.from.subst(Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), n, ds, So.runtime.eq(), walk.from(Rt.Runtime.funs.of(Rt.Layout.main()), n, ds)), e)


