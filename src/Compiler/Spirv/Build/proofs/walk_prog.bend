import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Drive/impl.bend as Dr
import ../../../Drive/proofs/prog_homes.bend as Hm
import ../../../Drive/proofs/prog_whole.bend as W
import ../../../Drive/proofs/prog_bare.bend as Ba
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as So
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rup
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bp
import ../../../Build/proofs/start_funs.bend as Sf
import ../../../Build/proofs/fun_names.bend as Fun
import ../../../Build/proofs/walk_bare.bend as B
import ../../../Build/proofs/join_names.bend as Jn
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../impl.bend as Sb
import ../program.bend as Spb
import ./code_names.bend as Cn
import ./walk_ends.bend as We
import ../../../../Shared/proofs/split.bend as By
import ../../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3
import ../../../Wasm/Build/proofs/terms.bend as Te4
import ../../Link/proofs/terms.bend as Te5

# Build: Book.bodies produces the exact bodies of a closed Book.prog
# ==================================================================
#
# Proves that for any optimization fuel n and book ds, there exists a home list hs such that:
#   1. Bp.Homes.are_ok(n, ds, hs)  (distinct homes, closed program), and
#   2. Sb.Book.bodies(Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
#        Source.bodies(Ss.Prog.source(Bp.Book.prog(n, ds, hs))).

def go.size(+ds: List<&2, Bk.Def>, rt: List<&2, Nt.Fun>, +n: Nat) -> List<&2, Cd.Body>:
  Sb.Walk.go(1n+Nat.mul(3n, Bd.Trie.size(Bk.Def, Bd.Defs.of(ds), 0n)), Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(Bd.Known.of(n, ds)), Nil{}))), Bd.Defs.of(ds), Bd.Known.of(n, ds))

def mul.of2(ds: Nm.Trie<(Bk.Def)>) -> Nat:
  Nat.mul(3n, Bd.Trie.size(Bk.Def, ds, 0n))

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

def home.key.inj(+s1: Nt.Side, +k1: Name(), +s2: Nt.Side, +k2: Name(),
  +h: {Sb.Home.key(s1, k1) == Sb.Home.key(s2, k2) : Name()}) -> {Nt.Home.def{s1, k1} == Nt.Home.def{s2, k2} : Nt.Home}:
  -t3 = Sd.Byte.from_u32(2)
  -t2 = Sd.Byte.from_u32(1)
  -t1 = Sd.Byte.from_u32(0)
  +eb = Equal.cong(Name(), Word(8n), xs => {\{Nil: Sd.Byte.from_u32(Lk.Side.byte(s1)); \{Con: x => _ => x; \{}}} : @xs2: Name() -> Word(8n)}(xs), Sb.Home.key(s1, k1), Sb.Home.key(s2, k2), h)
  +ek = Equal.cong(Name(), Name(), xs => {\{Nil: Nil{}; \{Con: _ => rest => rest; \{}}} : @xs3: Name() -> Name()}(xs), Sb.Home.key(s1, k1), Sb.Home.key(s2, k2), h)
  %{\{Nt.Side.call: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: e => K.ft({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t1), t1, t2, e)); \{Nt.Side.tree: e => K.ft({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t1), t1, t3, e)); \{}}}}; \{Nt.Side.value: \{Nt.Side.value: _ => {==}; \{Nt.Side.call: e => K.ft({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t2), t2, t1, e)); \{Nt.Side.tree: e => K.ft({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t2), t2, t3, e)); \{}}}}; \{Nt.Side.tree: \{Nt.Side.tree: _ => {==}; \{Nt.Side.call: e => K.ft({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t3), t3, t1, e)); \{Nt.Side.value: e => K.ft({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, Equal.cong(Word(8n), Bool, w => Sd.Byte.is_eq(w, t3), t3, t2, e)); \{}}}}; \{}}}} : @s12: Nt.Side -> @s22: Nt.Side -> @h2: {Sd.Byte.from_u32(Lk.Side.byte(s12)) == Sd.Byte.from_u32(Lk.Side.byte(s22)) : Word(8n)} -> {s12 == s22 : Nt.Side}}(s1, s2, eb) : {Nt.Home.def{s1, k1} == Nt.Home.def{_, k2} : Nt.Home}
  %ek : {Nt.Home.def{s1, k1} == Nt.Home.def{s1, _} : Nt.Home}
  {==}

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r1: List<&2, Cd.Body>, +r2: List<&2, Cd.Body>) ->
  {List.append(&2, Cd.Body, Sb.Funs.bodies(fs, r1), r2) == Sb.Funs.bodies(fs, Te5.append.of2(r1, r2)) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %funs.bodies.app(rest, r1, r2) : {Con{Cd.Fun.body(f), List.append(&2, Cd.Body, Sb.Funs.bodies(rest, r1), r2)} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

def def.funs.eq(kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Sb.Def.funs(kn, s, d) == Sl.Home.funs(Bp.Def.blocks(kn, s, d)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      {\{Dr.Opt: _ => _ => {==}; \{}} : @o2: Dr.Opt -> {Sb.Opt.funs(o2) == Sl.Home.funs(Bp.Opt.blocks(o2)) : List<&2, Nt.Fun>}}(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d))

def start.same(kn: Bd.Known) -> {Bd.Start.funs(kn) == Sl.Home.funs(Bp.Start.blocks(kn)) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      Sf.funs.is(kn, Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs)))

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

def seen.get(seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  hg: K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen))))) ->
  K.Yes(Te2.has.def(seen, s, k)):
  match seen:
    case Nil{}:
      K.ff(K.Yes(False{}), hg)
    case Con{Nt.Home.def{+s0, +k0}, +rest}:
      -t3 = Te2.has.def(rest, s, k)
      +t2 = Sb.Home.key(s, k)
      +t1 = Te4.is_eq.def(s0, k0, s, k)
      By.bool.of(Sd.Name.is_eq(t2, Sb.Home.key(s0, k0)), eq => K.Yes(Bool.or(t1, t3)), heq => (+eh = home.key.inj(s, k, s0, k0, Np.name.eq(t2, Sb.Home.key(s0, k0), heq)); Boo.or.l(t1, t3, (%eh : K.Yes(Nt.Home.is_eq(_, Nt.Home.def{s, k})); We.home.refl(Nt.Home.def{s, k})))), heq => (+hg02 : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, t2, Seen.trie(rest)))) = (%Np.get.other(Unit, t2, Sb.Home.key(s0, k0), Some{Unit{}}, Seen.trie(rest), heq) : K.Yes(Maybe.is_some(&2, Unit, _)); hg); Boo.or.r(t1, t3, seen.get(rest, s, k, hg02))))
    case Con{Nt.Home.rt{}, +rest}:
      Boo.or.r(Nt.Home.is_eq(Nt.Home.rt{}, Nt.Home.def{s, k}), Te2.has.def(rest, s, k), seen.get(rest, s, k, hg))

def seen.mem(seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  hm: K.Yes(Te2.has.def(seen, s, k))) ->
  K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)))):
  match seen:
    case Nil{}:
      K.ff(K.Yes(False{}), hm)
    case Con{Nt.Home.def{+s0, +k0}, +rest}:
      +t3 = Sb.Home.key(s, k)
      +t2 = Sb.Home.key(s0, k0)
      -t1 = Nm.Trie.set(Unit, t2, Some{Unit{}}, Seen.trie(rest))
      By.bool.of(Te4.is_eq.def(s0, k0, s, k), eq => @hm2: K.Yes(Bool.or(eq, Te2.has.def(rest, s, k))) -> K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, t3, t1))), heq => hm2 => (+eh = We.home.eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, heq); +ek : {t2 == t3 : Name()} = Equal.cong(Nt.Home, Name(), h => {\{Nt.Home.def: a => b => Sb.Home.key(a, b); \{Nt.Home.rt: Nil{}; \{}}} : @h2: Nt.Home -> Name()}(h), Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, eh); %ek : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, t1))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, t2, t1), Some{Unit{}}, Np.get.same(Unit, t2, Some{Unit{}}, Seen.trie(rest))) : K.Yes(Maybe.is_some(&2, Unit, _)); {==}), heq => hm2 => (+hne : K.No(Sd.Name.is_eq(t3, t2)) = Np.name.ne(t3, t2, ek => K.ft(Empty, (%heq : {True{} == _ : Bool}; Equal.sym(Bool, Te4.is_eq.def(s0, k0, s, k), True{}, (%home.key.inj(s, k, s0, k0, ek) : K.Yes(Nt.Home.is_eq(_, Nt.Home.def{s, k})); We.home.refl(Nt.Home.def{s, k})))))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, t3, t1), Nm.Trie.get(Unit, t3, Seen.trie(rest)), Np.get.other(Unit, t3, t2, Some{Unit{}}, Seen.trie(rest), hne)) : K.Yes(Maybe.is_some(&2, Unit, _)); seen.mem(rest, s, k, hm2)))(hm)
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
      K.P2(K.Yes(Bp.Homes.has(b, h)), HomesSub(rest, b))

def homes.sub.weaken(a: List<&2, Nt.Home>, +x: Nt.Home, +b: List<&2, Nt.Home>,
  sub: HomesSub(a, b)) -> HomesSub(a, Con{x, b}):
  match a sub:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(b, h), hh), homes.sub.weaken(rest, x, b, sr))

def homes.sub.mem(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +h: Nt.Home,
  sub: HomesSub(a, b), hm: K.Yes(Bp.Homes.has(a, h))) -> K.Yes(Bp.Homes.has(b, h)):
  match a sub:
    case Nil{} _:
      K.ff(K.Yes(Bp.Homes.has(b, h)), hm)
    case Con{+x, +rest} Tuple{hx, sr}:
      By.bool.of(Nt.Home.is_eq(x, h), eq => @hm2: K.Yes(Bool.or(eq, Bp.Homes.has(rest, h))) -> K.Yes(Bp.Homes.has(b, h)), heq => hm2 => (%We.home.eq(x, h, heq) : K.Yes(Bp.Homes.has(b, _)); hx), heq => hm2 => homes.sub.mem(rest, b, h, sr, hm2))(hm)

# every home in seen that has a def in ds is in hs
def SeenInHs(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +hs: List<&2, Nt.Home>) -> Data:
  match seen:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2(K.Yes(Bool.or(Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(hs, h))), SeenInHs(rest, ds, hs))

def seen.in.hs.weaken(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +x: Nt.Home, +hs: List<&2, Nt.Home>,
  sh: SeenInHs(seen, ds, hs)) -> SeenInHs(seen, ds, Con{x, hs}):
  match seen sh:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Tuple{hh, sr}:
      (Boo.or.map(Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(hs, h), Bool.not(Bp.Home.is_known(h, ds)), Bp.Homes.has(Con{x, hs}, h),
         hh, a => a, b => Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(hs, h), b)),
       seen.in.hs.weaken(rest, ds, x, hs, sr))

def seen.in.hs.get(seen: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +hs: List<&2, Nt.Home>, +h: Nt.Home,
  sh: SeenInHs(seen, ds, hs), hm: K.Yes(Bp.Homes.has(seen, h)), +hk: K.Yes(Bp.Home.is_known(h, ds))) ->
  K.Yes(Bp.Homes.has(hs, h)):
  match seen sh:
    case Nil{} _:
      K.ff(K.Yes(Bp.Homes.has(hs, h)), hm)
    case Con{+x, +rest} Tuple{hx, sr}:
      -t1 = Bp.Homes.has(hs, h)
      By.bool.of(Nt.Home.is_eq(x, h), eq => @hm2: K.Yes(Bool.or(eq, Bp.Homes.has(rest, h))) -> K.Yes(t1), heq => hm2 => (+hx2 : K.Yes(Bool.or(Bool.not(Bp.Home.is_known(h, ds)), t1)) = (%We.home.eq(x, h, heq) : K.Yes(Bool.or(Bool.not(Bp.Home.is_known(_, ds)), Bp.Homes.has(hs, _))); hx); +hx3 : K.Yes(Bool.or(Bool.not(True{}), t1)) = (%hk : K.Yes(Bool.or(Bool.not(_), t1)); hx2); hx3), heq => hm2 => seen.in.hs.get(rest, ds, hs, h, sr, hm2, hk))(hm)

# every home in a is either in seen or in ns (or is Nt.Home.rt)
def Pending(h: Nt.Home, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Data:
  match h:
    case Nt.Home.rt{}:
      Unit
    case Nt.Home.def{_, _}:
      K.Yes(Bool.or(Bp.Homes.has(seen, h), Bp.Homes.has(ns, h)))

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
      (Boo.or.r(Te2.has.def(seen, s, k), Te2.has.def(ns, s, k), hh), pending.self(rest, ns, seen, sr))

def homes.sub.refl(a: List<&2, Nt.Home>) -> HomesSub(a, a):
  match a:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h)), homes.sub.weaken(rest, h, rest, homes.sub.refl(rest)))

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
        (Boo.or.l(Te2.is_eq.def(s, k), Te2.has.def(r, s, k), We.home.refl(Nt.Home.def{s, k})),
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
      (Boo.or.map(Te2.has.def(seen1, s, k), Te2.has.def(ns1, s, k),
         Te2.has.def(seen2, s, k), Te2.has.def(ns2, s, k), ah,
         h1 => homes.sub.mem(seen1, seen2, Nt.Home.def{s, k}, hs_sub, h1),
         h2 => homes.sub.mem(ns1, ns2, Nt.Home.def{s, k}, hn_sub, h2)),
       pending.mono(rest, seen1, ns1, seen2, ns2, hs_sub, hn_sub, ar))

# every def home in a is in b (Nt.Home.rt is ignored)
def DefsSub(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>) -> Data:
  match a:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{s, k}, rest}:
      K.P2(K.Yes(Te2.has.def(b, s, k)), DefsSub(rest, b))
    case Con{Nt.Home.rt{}, rest}:
      DefsSub(rest, b)

def defs.sub.mem(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  sub: DefsSub(a, b), hm: K.Yes(Te2.has.def(a, s, k))) -> K.Yes(Te2.has.def(b, s, k)):
  match a sub:
    case Nil{} _:
      K.ff(K.Yes(Te2.has.def(b, s, k)), hm)
    case Con{Nt.Home.def{+s0, +k0}, +rest} Tuple{hx, sr}:
      By.bool.of(Te4.is_eq.def(s0, k0, s, k), eq => @hm2: K.Yes(Bool.or(eq, Te2.has.def(rest, s, k))) -> K.Yes(Te2.has.def(b, s, k)), heq => hm2 => (%We.home.eq(Nt.Home.def{s0, k0}, Nt.Home.def{s, k}, heq) : K.Yes(Bp.Homes.has(b, _)); hx), heq => hm2 => defs.sub.mem(rest, b, s, k, sr, hm2))(hm)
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
      (Boo.or.l(Te2.has.def(seen2, s, k), Te2.has.def(ns2, s, k),
         Boo.or.case(Te2.has.def(seen1, s, k), Te2.has.def(q, s, k),
           K.Yes(Te2.has.def(seen2, s, k)), ah,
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

# Full Walk invariant (pure Data!)
# --------------------------------

def Inv(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, w: Sb.Walk) -> Data:
  match w:
    case Sb.Walk{has, bs, ns}:
      K.P2({has == Seen.trie(seen) : Nm.Trie<Unit>},
        K.P2({bs == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
          K.P2(K.Yes(Bp.Homes.are_once(hs)),
            K.P2(We.AllKnown(hs, ds),
              K.P2(HomesSub(hs, seen),
                K.P2(SeenInHs(seen, ds, hs),
                  K.P2(AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, ns),
                    HsPending(hs, ds, kn, seen, ns))))))))

def app.has.l(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hx: K.Yes(Bp.Homes.has(xs, h))) -> K.Yes(Bp.Homes.has(Te2.append.of2(xs, ys), h)):
  match xs:
    case Nil{}:
      K.ff(K.Yes(Bp.Homes.has(ys, h)), hx)
    case Con{+x, +rest}:
      Boo.or.map(Nt.Home.is_eq(x, h), Bp.Homes.has(rest, h), Nt.Home.is_eq(x, h), Bp.Homes.has(Te2.append.of2(rest, ys), h), hx,
        a => a, b => app.has.l(rest, ys, h, b))

def app.has.r(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hy: K.Yes(Bp.Homes.has(ys, h))) -> K.Yes(Bp.Homes.has(Te2.append.of2(xs, ys), h)):
  match xs:
    case Nil{}:
      hy
    case Con{+x, +rest}:
      Boo.or.r(Nt.Home.is_eq(x, h), Bp.Homes.has(Te2.append.of2(rest, ys), h), app.has.r(rest, ys, h, hy))

def app.has.split(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +h: Nt.Home,
  hxy: K.Yes(Bp.Homes.has(Te2.append.of2(xs, ys), h))) ->
  K.Yes(Bool.or(Bp.Homes.has(xs, h), Bp.Homes.has(ys, h))):
  match xs:
    case Nil{}:
      hxy
    case Con{+x, +rest}:
      -t3 = Bp.Homes.has(ys, h)
      +t2 = Nt.Home.is_eq(x, h)
      +t1 = Bp.Homes.has(rest, h)
      Boo.or.case(t2, Bp.Homes.has(Te2.append.of2(rest, ys), h),
        K.Yes(Bool.or(Bool.or(t2, t1), t3)), hxy,
        a => Boo.or.l(Bool.or(t2, t1), t3, Boo.or.l(t2, t1, a)),
        b => Boo.or.case(t1, t3,
          K.Yes(Bool.or(Bool.or(t2, t1), t3)), app.has.split(rest, ys, h, b),
          c => Boo.or.l(Bool.or(t2, t1), t3, Boo.or.r(t2, t1, c)),
          d => Boo.or.r(Bool.or(t2, t1), t3, d)))

def app.sub.l(a: List<&2, Nt.Home>, +b: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  sub: HomesSub(a, b)) -> HomesSub(a, Te2.append.of2(b, q)):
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
  HomesSub(Te2.append.of2(b, xs), List.append(&2, Nt.Home, b, Con{y, xs})):
  match b:
    case Nil{}:
      homes.sub.weaken(xs, y, xs, homes.sub.refl(xs))
    case Con{+h, +rest}:
      (Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(List.append(&2, Nt.Home, rest, Con{y, xs}), h), We.home.refl(h)),
       homes.sub.weaken(Te2.append.of2(rest, xs), h, List.append(&2, Nt.Home, rest, Con{y, xs}), app.sub.r.weaken(rest, y, xs)))

def app.sub.r.go(xs: List<&2, Nt.Home>, +y: Nt.Home, +b: List<&2, Nt.Home>) -> HomesSub(xs, List.append(&2, Nt.Home, b, Con{y, xs})):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (app.has.r(b, Con{y, xs}, h, Boo.or.r(Nt.Home.is_eq(y, h), Bp.Homes.has(xs, h),
         Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h)))),
       homes.sub.trans(rest, Te2.append.of2(b, xs), List.append(&2, Nt.Home, b, Con{y, xs}),
         app.sub.r.go(rest, h, b),
         app.sub.r.weaken(b, y, xs)))

def app.sub.both(xs: List<&2, Nt.Home>, +ys: List<&2, Nt.Home>, +c: List<&2, Nt.Home>,
  s1: HomesSub(xs, c), s2: HomesSub(ys, c)) -> HomesSub(Te2.append.of2(xs, ys), c):
  match xs s1:
    case Nil{} _:
      s2
    case Con{_, +rest} Tuple{hh, sr}:
      (hh, app.sub.both(rest, ys, c, sr, s2))

def pending.drop.q(a: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  +hq: DefsSub(q, seen), ap: AllPending(a, seen, Te2.append.of2(ns, q))) -> AllPending(a, seen, ns):
  match a ap:
    case Nil{} _:
      Unit{}
    case Con{Nt.Home.rt{}, +rest} Tuple{_, ar}:
      (Unit{}, pending.drop.q(rest, seen, ns, q, hq, ar))
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ah, ar}:
      +t2 = Te2.has.def(ns, s, k)
      +t1 = Te2.has.def(seen, s, k)
      (Boo.or.case(t1, Bp.Homes.has(Te2.append.of2(ns, q), Nt.Home.def{s, k}),
         K.Yes(Bool.or(t1, t2)), ah,
         h1 => Boo.or.l(t1, t2, h1),
         h2 => Boo.or.case(t2, Te2.has.def(q, s, k),
           K.Yes(Bool.or(t1, t2)),
           app.has.split(ns, q, Nt.Home.def{s, k}, h2),
           hn => Boo.or.r(t1, t2, hn),
           hq0 => Boo.or.l(t1, t2, defs.sub.mem(q, seen, s, k, hq, hq0)))),
       pending.drop.q(rest, seen, ns, q, hq, ar))

def hs.pending.drop.q(hs: List<&2, Nt.Home>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known,
  +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +q: List<&2, Nt.Home>,
  +hq: DefsSub(q, seen), hp: HsPending(hs, ds, kn, seen, Te2.append.of2(ns, q))) ->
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
          K.P2(K.Yes(Bp.Homes.are_once(hs)),
            K.P2(We.AllKnown(hs, ds),
              K.P2(HomesSub(hs, seen),
                K.P2(SeenInHs(seen, ds, hs),
                  HsPending(hs, ds, kn, seen, Te2.append.of2(ns, q_all))))))))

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
      K.P2(K.Yes(Nat.is_le(We.count(hs1), We.count(hs2))),
        K.Yes(Bool.or(is.nil(Nt.Home, ns2), Bool.or(Bool.not(is.nil(Nt.Home, ns1)), Nat.is_lt(We.count(hs1), We.count(hs2))))))))

def not.in.hs.go(b: Bool, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  eb: {Te2.has.def(hs, s, k) == b : Bool},
  hsub: HomesSub(hs, seen), hnone: {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>}) ->
  K.No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      +hm : K.Yes(Te2.has.def(seen, s, k)) = homes.sub.mem(hs, seen, Nt.Home.def{s, k}, hsub, eb)
      +hsm : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)))) = seen.mem(seen, s, k, hm)
      K.ft(K.No(b), Equal.sym(Bool, Maybe.is_some(&2, Unit, None{}), b,
        (%hnone : K.Yes(Maybe.is_some(&2, Unit, _)); hsm)))

# Reflexivity and transitivity of Grow
# ------------------------------------

def or.nil.self(xs: List<&2, Nt.Home>, +a: Nat, +b: Nat) ->
  K.Yes(Bool.or(is.nil(Nt.Home, xs), Bool.or(Bool.not(is.nil(Nt.Home, xs)), Nat.is_lt(a, b)))):
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def grow.refl(+hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>) -> Grow(hs, seen, ns, hs, seen, ns):
  (homes.sub.refl(seen), (homes.sub.refl(ns), (K.le.refl(We.count(hs)), or.nil.self(ns, We.count(hs), We.count(hs)))))

def grow.step.or(b1: Bool, b2: Bool, b3: Bool, +a: Nat, +b: Nat, +c: Nat,
  hle1: K.Yes(Nat.is_le(a, b)), hle2: K.Yes(Nat.is_le(b, c)),
  h1: K.Yes(Bool.or(b2, Bool.or(Bool.not(b1), Nat.is_lt(a, b)))),
  h2: K.Yes(Bool.or(b3, Bool.or(Bool.not(b2), Nat.is_lt(b, c))))) ->
  K.Yes(Bool.or(b3, Bool.or(Bool.not(b1), Nat.is_lt(a, c)))):
  match b1 b2 b3 h1 h2:
    case _ _ True{} _ _:
      {==}
    case False{} _ False{} _ _:
      {==}
    case True{} True{} False{} _ h20:
      K.le_lt(a, b, c, hle1, h20)
    case True{} False{} False{} h10 _:
      K.lt.le.lt(a, b, c, h10, hle2)

# Walk.add preserves RoundInv + Grow and marks (s, k) in seen'
# ------------------------------------------------------------

def AddRes(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +ns: List<&2, Nt.Home>, +h: Nt.Home, w2: Sb.Walk) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs2 =>
    Sigma<&2, &2, List<&2, Nt.Home>, seen2 =>
      K.P2(RoundInv(ds, kn, bs0, q_all, hs2, seen2, w2),
        K.P2(Grow(hs, seen, ns, hs2, seen2, Walk.ns(w2)),
          K.Yes(Bp.Homes.has(seen2, h))))>>

def walk.add.none.def(d: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: Name(),
  +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +bs: List<&2, Cd.Body>, +ns: List<&2, Nt.Home>,
  +ed: {Nm.Trie.get(Bk.Def, k, ds) == d : Maybe<&2, Bk.Def>},
  +hnone: {Nm.Trie.get(Unit, Sb.Home.key(s, k), Seen.trie(seen)) == None{} : Maybe<&2, Unit>},
  +ebs: {bs == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
  +once: K.Yes(Bp.Homes.are_once(hs)), +allk: We.AllKnown(hs, ds),
  +hsub: HomesSub(hs, seen), +sih: SeenInHs(seen, ds, hs), +hsp: HsPending(hs, ds, kn, seen, Te2.append.of2(ns, q_all))) ->
  AddRes(ds, kn, bs0, q_all, hs, seen, ns, Nt.Home.def{s, k},
    Sb.Walk.with(Sb.Defs.bodies(d, kn, s), Nm.Trie.set(Unit, Sb.Home.key(s, k), Some{Unit{}}, Seen.trie(seen)), bs, ns)):
  match d ed:
    case None{} edn:
      +t1 = Te2.append.of2(ns, q_all)
      +seen2 : List<&2, Nt.Home> = Con{Nt.Home.def{s, k}, seen}
      +sub_s : HomesSub(seen, seen2) = homes.sub.weaken(seen, Nt.Home.def{s, k}, seen, homes.sub.refl(seen))
      +h_in : K.Yes(Te2.has.def(seen2, s, k)) =
        Boo.or.l(Te2.is_eq.def(s, k), Te2.has.def(seen, s, k), We.home.refl(Nt.Home.def{s, k}))
      +sih2 : SeenInHs(seen2, ds, hs) =
        ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), d, edn) :
           K.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, _)), Te2.has.def(hs, s, k))); {==}),
         sih)
      (hs, (seen2,
        (({==}, (ebs, (once, (allk, (homes.sub.weaken(hs, Nt.Home.def{s, k}, seen, hsub),
          (sih2, hs.pending.mono(hs, ds, kn, seen, t1, seen2, t1, sub_s, homes.sub.refl(t1), hsp))))))),
         ((sub_s, (homes.sub.refl(ns), (K.le.refl(We.count(hs)), or.nil.self(ns, We.count(hs), We.count(hs))))),
          h_in))))
    case Some{+d0} eds:
      -t7 = Nm.Trie.get(Bk.Def, k, ds)
      -t5 = Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0)
      +t4 = Sb.Def.funs(kn, s, d0)
      -t8 = Sb.Funs.bodies(t4, bs)
      +t3: Nt.Home = Nt.Home.def{s, k}
      +seen2 : List<&2, Nt.Home> = Con{t3, seen}
      +sub_s : HomesSub(seen, seen2) = homes.sub.weaken(seen, t3, seen, homes.sub.refl(seen))
      +h_in : K.Yes(Te2.has.def(seen2, s, k)) =
        Boo.or.l(Te2.is_eq.def(s, k), Te2.has.def(seen, s, k), We.home.refl(t3))
      +hs2 : List<&2, Nt.Home> = Con{t3, hs}
      +bnew = Sb.Funs.bodies(t4, Nil{})
      -t6 = Te5.append.of2(bnew, bs)
      +ns2 = Sb.Bodies.homes(bnew, ns)
      +t2 = Te2.append.of2(ns2, q_all)
      +sub_n : HomesSub(ns, ns2) = bodies.homes.sub(bnew, ns, ns, homes.sub.refl(ns))
      +sub_nq : HomesSub(Te2.append.of2(ns, q_all), t2) =
        app.sub.both(ns, q_all, t2, app.sub.l(ns, ns2, q_all, sub_n), {\{Nil: Unit{}; \{Con: +h => +rest => (app.has.r(ns2, Con{h, rest}, h, Boo.or.l(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), We.home.refl(h))), app.sub.r.go(rest, h, ns2)); \{}}} : @q2: List<&2, Nt.Home> -> HomesSub(q2, Te2.append.of2(ns2, q2))}(q_all))
      +ebs2 : {t6 == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs2, ds, kn)), bs0) : List<&2, Cd.Body>} =
        (%Equal.sym(Maybe<&2, Bk.Def>, t7, d, eds) :
          {t6 == Parts.bodies(Ss.Parts.native(Bp.Part.con(_, t3, s, kn, Bp.Homes.parts(hs, ds, kn))), bs0) : List<&2, Cd.Body>};
         Equal.trans(List<&2, Cd.Body>, t6, t8,
           Sb.Funs.bodies(Sl.Home.funs(Bp.Def.blocks(kn, s, d0)), t5),
           funs.bodies.app(t4, Nil{}, bs),
           (%def.funs.eq(kn, s, d0) :
             {t8 == Sb.Funs.bodies(_, t5) : List<&2, Cd.Body>};
            (%ebs : {t8 == Sb.Funs.bodies(t4, _) : List<&2, Cd.Body>}; {==}))))
      +once2 : K.Yes(Bp.Homes.are_once(hs2)) =
        (%Equal.sym(Bool, Te2.has.def(hs, s, k), False{}, not.in.hs.go(Te2.has.def(hs, s, k), hs, seen, s, k, {==}, hsub, hnone)) :
          K.Yes(Bool.and(Bool.not(_), Bp.Homes.are_once(hs))); once)
      +allk2 : We.AllKnown(hs2, ds) =
        ((%Equal.sym(Maybe<&2, Bk.Def>, t7, d, eds) : K.Yes(Maybe.is_some(&2, Bk.Def, _)); {==}), allk)
      +sih2 : SeenInHs(seen2, ds, hs2) =
        (Boo.or.r(Bool.not(Bp.Home.is_known(t3, ds)), Te2.has.def(hs2, s, k),
           Boo.or.l(Te2.is_eq.def(s, k), Te2.has.def(hs, s, k), We.home.refl(t3))),
         seen.in.hs.weaken(seen, ds, t3, hs, sih))
      +ap_new : AllPending(Sb.Bodies.homes(Home.bodies(t3, ds, kn), Nil{}), seen2, t2) =
        (%Equal.sym(Maybe<&2, Bk.Def>, t7, d, eds) :
          AllPending(Sb.Bodies.homes(Sb.Defs.bodies(_, kn, s), Nil{}), seen2, t2);
         pending.self(Sb.Bodies.homes(bnew, Nil{}), t2, seen2,
           app.sub.l(Sb.Bodies.homes(bnew, Nil{}), ns2, q_all, bodies.homes.nil.sub(bnew, ns, Nil{}, Unit{}))))
      +hsp2 : HsPending(hs2, ds, kn, seen2, t2) =
        (ap_new, hs.pending.mono(hs, ds, kn, seen, Te2.append.of2(ns, q_all), seen2, t2, sub_s, sub_nq, hsp))
      +hgrow : Grow(hs, seen, ns, hs2, seen2, ns2) =
        (sub_s, (sub_n, (K.le.succ(We.count(hs), We.count(hs), K.le.refl(We.count(hs))),
          Boo.or.r(is.nil(Nt.Home, ns2), Bool.or(Bool.not(is.nil(Nt.Home, ns)), Nat.is_lt(We.count(hs), 1n+We.count(hs))),
            Boo.or.r(Bool.not(is.nil(Nt.Home, ns)), Nat.is_lt(We.count(hs), 1n+We.count(hs)), K.le.lt(We.count(hs), 1n+We.count(hs), K.le.refl(1n+We.count(hs))))))))
      (hs2, (seen2,
        (({==}, (ebs2, (once2, (allk2, ((h_in, homes.sub.weaken(hs, t3, seen, hsub)), (sih2, hsp2)))))),
         (hgrow, h_in))))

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

def walk.round.ok(q: List<&2, Nt.Home>, w: Sb.Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q_all: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, inv: RoundInv(ds, kn, bs0, q_all, hs, seen, w)) ->
  RoundRes(ds, kn, bs0, q_all, hs, seen, Walk.ns(w), q, Sb.Walk.round(q, w, ds, kn)):
  match q w inv:
    case Nil{} Sb.Walk{_, _, +ns} i:
      (hs, (seen, (i, (grow.refl(hs, seen, ns), Unit{}))))
    case Con{Nt.Home.def{+s, +k}, +rest} Sb.Walk{+has, +bs, +ns} i:
      +t4: Nt.Home = Nt.Home.def{s, k}
      +t2 = Sb.Home.key(s, k)
      +w1 = Sb.Walk.add(Nm.Trie.get(Unit, t2, has), s, k, w, ds, kn)
      +t1 = Sb.Walk.round(rest, w1, ds, kn)
      -t3 = RoundRes(ds, kn, bs0, q_all, hs, seen, ns, Con{t4, rest}, t1)
      {\{Tuple: +hs12 => \{Tuple: +seen12 => \{Tuple: inv12 => \{Tuple: g1 => hh1 => {\{Tuple: +hs2 => \{Tuple: +seen2 => \{Tuple: inv22 => \{Tuple: +g2 => sub2 => (+s12 = grow.seen(hs12, seen12, Walk.ns(w1), hs2, seen2, Walk.ns(t1), g2); (hs2, (seen2, (inv22, ({\{Tuple: s122 => \{Tuple: n12 => \{Tuple: +le12 => o12 => \{Tuple: s23 => \{Tuple: n23 => \{Tuple: +le23 => o23 => (homes.sub.trans(seen, seen12, seen2, s122, s23), (homes.sub.trans(ns, Walk.ns(w1), Walk.ns(t1), n12, n23), (K.le.trans(We.count(hs), We.count(hs12), We.count(hs2), le12, le23), grow.step.or(is.nil(Nt.Home, ns), is.nil(Nt.Home, Walk.ns(w1)), is.nil(Nt.Home, Walk.ns(t1)), We.count(hs), We.count(hs12), We.count(hs2), le12, le23, o12, o23)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @g12: Grow(hs, seen, ns, hs12, seen12, Walk.ns(w1)) -> @g22: Grow(hs12, seen12, Walk.ns(w1), hs2, seen2, Walk.ns(t1)) -> Grow(hs, seen, ns, hs2, seen2, Walk.ns(t1))}(g1, g2), (homes.sub.mem(seen12, seen2, t4, s12, hh1), sub2)))))); \{}}; \{}}; \{}}; \{}} : @r22: RoundRes(ds, kn, bs0, q_all, hs12, seen12, Walk.ns(w1), rest, t1) -> t3}(walk.round.ok(rest, w1, ds, kn, bs0, q_all, hs12, seen12, inv12)); \{}}; \{}}; \{}}; \{}} : @r12: AddRes(ds, kn, bs0, q_all, hs, seen, ns, t4, w1) -> t3}({\{Some: \{Unit: esome => \{Tuple: +ehas => \{Tuple: ebs => \{Tuple: once => \{Tuple: allk => \{Tuple: hsub => \{Tuple: sih => hsp => (+hsm : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, t2, Seen.trie(seen)))) = (%ehas : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, t2, _))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, t2, has), Some{Unit{}}, esome) : K.Yes(Maybe.is_some(&2, Unit, _)); {==}); (hs, (seen, ((ehas, (ebs, (once, (allk, (hsub, (sih, hsp)))))), (grow.refl(hs, seen, ns), seen.get(seen, s, k, hsm)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{None: enone => \{Tuple: +ehas => \{Tuple: ebs => \{Tuple: once => \{Tuple: allk => \{Tuple: hsub => \{Tuple: sih => hsp => (+hnone : {Nm.Trie.get(Unit, t2, Seen.trie(seen)) == None{} : Maybe<&2, Unit>} = (%ehas : {Nm.Trie.get(Unit, t2, _) == None{} : Maybe<&2, Unit>}; enone); %Equal.sym(Nm.Trie<Unit>, has, Seen.trie(seen), ehas) : AddRes(ds, kn, bs0, q_all, hs, seen, ns, t4, Sb.Walk.with(Sb.Defs.bodies(Nm.Trie.get(Bk.Def, k, ds), kn, s), Nm.Trie.set(Unit, t2, Some{Unit{}}, _), bs, ns)); walk.add.none.def(Nm.Trie.get(Bk.Def, k, ds), s, k, ds, kn, bs0, q_all, hs, seen, bs, ns, {==}, hnone, ebs, once, allk, hsub, sih, hsp)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @old2: Maybe<&2, Unit> -> @+eold2: {Nm.Trie.get(Unit, t2, has) == old2 : Maybe<&2, Unit>} -> @inv2: RoundInv(ds, kn, bs0, q_all, hs, seen, Sb.Walk{has, bs, ns}) -> AddRes(ds, kn, bs0, q_all, hs, seen, ns, t4, Sb.Walk.add(old2, s, k, Sb.Walk{has, bs, ns}, ds, kn))}(Nm.Trie.get(Unit, t2, has), {==}, i))
    case Con{Nt.Home.rt{}, +rest} Sb.Walk{+has, +bs, +ns} i:
      walk.round.ok(rest, w, ds, kn, bs0, q_all, hs, seen, i)

# Full Walk.go: ends with ns == Nil!
# ----------------------------------

def DoneRes(+ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +out: List<&2, Cd.Body>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    Sigma<&2, &2, List<&2, Nt.Home>, seen =>
      K.P2({out == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs, ds, kn)), bs0) : List<&2, Cd.Body>},
        K.P2(K.Yes(Bp.Homes.are_once(hs)),
          K.P2(SeenInHs(seen, ds, hs),
            K.P2(AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, Nil{}),
              HsPending(hs, ds, kn, seen, Nil{})))))>>

def not.le.lt(a: Nat, b: Nat, h1: K.Yes(Nat.is_le(a, b)), h2: K.Yes(Nat.is_lt(b, a))) -> Empty:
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
  h1: K.Yes(Nat.is_lt(lim, Nat.add(a, 1n+p))),
  h2: K.Yes(Nat.is_lt(a, b))) -> K.Yes(Nat.is_lt(lim, Nat.add(b, p))):
  +hl1 : K.Yes(Nat.is_le(1n+a, b)) = K.lt.le(a, b, h2)
  +heq : {Nat.add(a, 1n+p) == Nat.add(1n+a, p) : Nat} = K.add.succ(a, p)
  +hl2 : K.Yes(Nat.is_le(Nat.add(1n+a, p), Nat.add(b, p))) =
    (%K.add.comm(p, 1n+a) : K.Yes(Nat.is_le(_, Nat.add(b, p)));
     %K.add.comm(p, b) : K.Yes(Nat.is_le(Nat.add(p, 1n+a), _));
     K.le.mono(p, 1n+a, b, hl1))
  K.lt.le.lt(lim, Nat.add(1n+a, p), Nat.add(b, p), (%heq : K.Yes(Nat.is_lt(lim, _)); h1), hl2)

def walk.go.next(w2: Sb.Walk, +p: Nat, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>, +q: List<&2, Nt.Home>,
  +hs: List<&2, Nt.Home>, +hs2: List<&2, Nt.Home>, +seen2: List<&2, Nt.Home>,
  +hb: K.Yes(Nat.is_lt(mul.of2(ds), Nat.add(We.count(hs), 1n+p))),
  +hprog: K.Yes(Bool.or(is.nil(Nt.Home, Walk.ns(w2)), Bool.or(False{}, Nat.is_lt(We.count(hs), We.count(hs2))))),
  +subq: DefsSub(q, seen2),
  rinv2: RoundInv(ds, kn, bs0, q, hs2, seen2, w2),
  ap02: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen2, Walk.ns(w2)),
  go: @+hs3: List<&2, Nt.Home> -> @+seen3: List<&2, Nt.Home> ->
    Inv(ds, kn, bs0, hs3, seen3, w2) ->
    K.Yes(Nat.is_lt(mul.of2(ds), Nat.add(We.count(hs3), p))) ->
    DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn)):
  match w2 hprog rinv2 ap02 go:
    case Sb.Walk{+has2, +bs2, Nil{}} _ Tuple{_, Tuple{+ebs2, Tuple{+once2, Tuple{_, Tuple{_, Tuple{+sih2, hsp2}}}}}} +ap2 _:
      +hsp_clean = hs.pending.drop.q(hs2, ds, kn, seen2, Nil{}, q, subq, hsp2)
      By.nat(p, p2 => DoneRes(ds, kn, bs0, Sb.Walk.go(p2, Sb.Walk{has2, bs2, Nil{}}, ds, kn)), (hs2, (seen2, (ebs2, (once2, (sih2, (ap2, hsp_clean)))))), _ => (hs2, (seen2, (ebs2, (once2, (sih2, (ap2, hsp_clean)))))))
    case Sb.Walk{_, _, Con{+h2, +ns2}} hlt Tuple{ehas2, Tuple{+ebs2, Tuple{+once2, Tuple{allk2, Tuple{hsub2, Tuple{+sih2, hsp2}}}}}} +ap2 go0:
      +hsp_clean = hs.pending.drop.q(hs2, ds, kn, seen2, Con{h2, ns2}, q, subq, hsp2)
      +hb2 = step.budget(We.count(hs), We.count(hs2), p, mul.of2(ds), hb, hlt)
      go0(hs2, seen2, (ehas2, (ebs2, (once2, (allk2, (hsub2, (sih2, (ap2, hsp_clean))))))), hb2)

def walk.go.step(+p: Nat, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +q: List<&2, Nt.Home>, +w2: Sb.Walk,
  +hb: K.Yes(Nat.is_lt(mul.of2(ds), Nat.add(We.count(hs), 1n+p))),
  ap0: AllPending(Sb.Bodies.homes(bs0, Nil{}), seen, q),
  rr: RoundRes(ds, kn, bs0, q, hs, seen, Nil{}, q, w2),
  go: @+hs2: List<&2, Nt.Home> -> @+seen2: List<&2, Nt.Home> ->
    Inv(ds, kn, bs0, hs2, seen2, w2) ->
    K.Yes(Nat.is_lt(mul.of2(ds), Nat.add(We.count(hs2), p))) ->
    DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(p, w2, ds, kn)):
  match rr:
    case Tuple{+hs2, Tuple{+seen2, Tuple{rinv2, Tuple{+g2, subq_c}}}}:
      +subq = {subq_c : DefsSub(q, seen2)}
      +s_sub = grow.seen(hs, seen, Nil{}, hs2, seen2, Walk.ns(w2), g2)
      +hprog = {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => p2 => p2; \{}}; \{}}; \{}} : @g3: Grow(hs, seen, Nil{}, hs2, seen2, Walk.ns(w2)) -> K.Yes(Bool.or(is.nil(Nt.Home, Walk.ns(w2)), Bool.or(Bool.not(is.nil(Nt.Home, Nil{})), Nat.is_lt(We.count(hs), We.count(hs2)))))}(g2)
      +ap02 : AllPending(Sb.Bodies.homes(bs0, Nil{}), seen2, Walk.ns(w2)) = pending.shift(Sb.Bodies.homes(bs0, Nil{}), seen, q, seen2, Walk.ns(w2), s_sub, subq, ap0)
      walk.go.next(w2, p, ds, kn, bs0, q, hs, hs2, seen2, hb, hprog, subq, rinv2, ap02, go)

def walk.go.ok(r: Nat, w: Sb.Walk, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +bs0: List<&2, Cd.Body>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  inv: Inv(ds, kn, bs0, hs, seen, w),
  +hb: K.Yes(Nat.is_lt(mul.of2(ds), Nat.add(We.count(hs), r)))) ->
  DoneRes(ds, kn, bs0, Sb.Walk.go(r, w, ds, kn)):
  match r w inv hb:
    case _ Sb.Walk{_, _, Nil{}} Tuple{_, Tuple{ebs, Tuple{once, Tuple{_, Tuple{_, Tuple{sih, Tuple{ap0, hsp}}}}}}} _:
      (hs, (seen, (ebs, (once, (sih, (ap0, hsp))))))
    case 0n Sb.Walk{_, +bs, Con{_, _}} Tuple{_, Tuple{_, Tuple{once, Tuple{allk, _}}}} hb0:
      +hb1 : K.Yes(Nat.is_lt(mul.of2(ds), We.count(hs))) =
        (%K.add.zero(We.count(hs)) : K.Yes(Nat.is_lt(mul.of2(ds), _)); hb0)
      Empty.absurd(DoneRes(ds, kn, bs0, bs), not.le.lt(We.count(hs), mul.of2(ds), (+ks = We.Trie.names(Bk.Def, ds, Nil{}); -t1 = Nat.mul(3n, Sd.Names.len(ks)); %We.names.len(Bk.Def, ds, Nil{}) : K.Yes(Nat.is_le(We.count(hs), Nat.mul(3n, _))); %{(+c = We.Sides(Nt.Side.tree{}, ks, Nil{}); +b = We.Sides(Nt.Side.value{}, ks, c); %Equal.sym(Nat, We.count(We.Sides(Nt.Side.call{}, ks, b)), Nat.add(Sd.Names.len(ks), We.count(b)), We.sides.len(Nt.Side.call{}, ks, b)) : {_ == t1 : Nat}; %Equal.sym(Nat, We.count(b), Nat.add(Sd.Names.len(ks), We.count(c)), We.sides.len(Nt.Side.value{}, ks, c)) : {Nat.add(Sd.Names.len(ks), _) == t1 : Nat}; %Equal.sym(Nat, We.count(c), Nat.add(Sd.Names.len(ks), 0n), We.sides.len(Nt.Side.tree{}, ks, Nil{})) : {Nat.add(Sd.Names.len(ks), Nat.add(Sd.Names.len(ks), _)) == t1 : Nat}; {==}) : {We.count(We.All(ks)) == t1 : Nat}} : K.Yes(Nat.is_le(We.count(hs), _)); We.pigeon(hs, We.All(ks), once, We.known.each(hs, ds, allk))), hb1))
    case 1n+(+p) Sb.Walk{+has, +bs, Con{+h, +ns}} Tuple{ehas, Tuple{ebs, Tuple{once, Tuple{allk, Tuple{hsub, Tuple{sih, Tuple{ap0, hsp}}}}}}} hb0:
      +q : List<&2, Nt.Home> = Con{h, ns}
      +w_in : Sb.Walk = Sb.Walk{has, bs, Nil{}}
      +w2 = Sb.Walk.round(q, w_in, ds, kn)
      walk.go.step(p, ds, kn, bs0, hs, seen, q, w2, hb0, ap0,
        walk.round.ok(q, w_in, ds, kn, bs0, q, hs, seen, (ehas, (ebs, (once, (allk, (hsub, (sih, hsp))))))),
        hs2 => seen2 => inv2 => hb2 => walk.go.ok(p, w2, ds, kn, bs0, hs2, seen2, inv2, hb2))

def pending.nil.mem.if(eq: Bool, +x: Nt.Home, +rest: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  heq: {Nt.Home.is_eq(x, Nt.Home.def{s, k}) == eq : Bool},
  hm: K.Yes(Bool.or(eq, Te2.has.def(rest, s, k))),
  px: Pending(x, seen, Nil{}),
  ih: K.Yes(Te2.has.def(rest, s, k)) -> K.Yes(Te2.has.def(seen, s, k))) ->
  K.Yes(Te2.has.def(seen, s, k)):
  match eq:
    case True{}:
      +px2 : Pending(Nt.Home.def{s, k}, seen, Nil{}) = (%We.home.eq(x, Nt.Home.def{s, k}, heq) : Pending(_, seen, Nil{}); px)
      By.bool(Te2.has.def(seen, s, k), b => @h: K.Yes(Bool.or(b, False{})) -> K.Yes(b), h => {==}, h => h)(px2)
    case False{}:
      ih(hm)

def pending.nil.mem(a: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +s: Nt.Side, +k: Name(),
  ap: AllPending(a, seen, Nil{}), hm: K.Yes(Te2.has.def(a, s, k))) ->
  K.Yes(Te2.has.def(seen, s, k)):
  match a ap:
    case Nil{} _:
      K.ff(K.Yes(Te2.has.def(seen, s, k)), hm)
    case Con{+x, +rest} Tuple{px, ar}:
      pending.nil.mem.if(Nt.Home.is_eq(x, Nt.Home.def{s, k}), x, rest, seen, s, k, {==}, hm, px, hm0 => pending.nil.mem(rest, seen, s, k, ar, hm0))

def sub.blocks.within(gs: List<&2, Nt.Home>, +bs: List<&2, Fl.Block>, +pre: List<&2, Nt.Fun>,
  +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>,
  +b: K.Yes(B.Blocks.are_bare(bs)), +sih: SeenInHs(seen, Bd.Defs.of(ds), hs),
  +ap: AllPending(Sb.Bodies.homes(Sb.Funs.bodies(pre, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{}),
  q: HomesSub(gs, Bp.Blocks.homes(bs))) ->
  K.Yes(Bp.Homes.within(gs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  match gs q:
    case Nil{} _:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{hx, qr}:
      -t2 = W.has.of(hs, n, ds, s, k)
      +t1 = Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})
      +hfun : K.Yes(Fun.Funs.has(Sl.Home.funs(bs), s, k)) = Jn.obj.has(bs, s, k, b, hx)
      +hseen : K.Yes(Te2.has.def(seen, s, k)) =
        pending.nil.mem(Sb.Bodies.homes(Sb.Funs.bodies(pre, t1), Nil{}), seen, s, k, ap,
          Cn.bodies.homes.has(Sb.Funs.bodies(pre, t1), Nil{}, s, k, Cn.bodies.has.tail(pre, t1, s, k, Cn.funs.bodies.has(Sl.Home.funs(bs), Nil{}, s, k, hfun))))
      K.and.i(Bool.or(Bool.not(Bp.Home.is_known(Nt.Home.def{s, k}, Bd.Defs.of(ds))), t2), Bp.Homes.within(rest, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)), By.maybe.of(Bk.Def, Te.get.of(k, ds), m => @hmem: (K.Yes(Maybe.is_some(&2, Bk.Def, m)) -> K.Yes(Te2.has.def(hs, s, k))) -> K.Yes(Bool.or(Bool.not(Maybe.is_some(&2, Bk.Def, m)), t2)), +e => hmem => {==}, x => e => hmem => Boo.or.r(False{}, t2, W.has.part(hs, n, ds, s, k, x, e, hmem({==}))))(hk => seen.in.hs.get(seen, Bd.Defs.of(ds), hs, Nt.Home.def{s, k}, sih, hseen, hk)), sub.blocks.within(rest, bs, pre, hs, seen, n, ds, b, sih, ap, qr))
    case Con{Nt.Home.rt{}, +rest} Tuple{_, qr}:
      sub.blocks.within(rest, bs, pre, hs, seen, n, ds, b, sih, ap, qr)

def blocks.in.of(+bs: List<&2, Fl.Block>, +pre: List<&2, Nt.Fun>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>,
  +n: Nat, +ds: List<&2, Bk.Def>, +b: K.Yes(B.Blocks.are_bare(bs)),
  +sih: SeenInHs(seen, Bd.Defs.of(ds), hs),
  +ap: AllPending(Sb.Bodies.homes(Sb.Funs.bodies(pre, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{})) ->
  K.Yes(Hm.Blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  %Hm.blocks.in(bs, Bd.Defs.of(ds), W.Parts.of(hs, n, ds)) : K.Yes(_)
  sub.blocks.within(Bp.Blocks.homes(bs), bs, pre, hs, seen, n, ds, b, sih, ap, homes.sub.refl(Bp.Blocks.homes(bs)))

def in.app(xs: List<&2, Fl.Block>, +ys: List<&2, Fl.Block>, +t: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>,
  +a: K.Yes(Hm.Blocks.in(xs, t, ps)), b: K.Yes(Hm.Blocks.in(ys, t, ps))) ->
  K.Yes(Hm.Blocks.in(Te.append.of2(xs, ys), t, ps)):
  match xs:
    case Nil{}:
      b
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      K.and.i(Hm.Code.in(c, t, ps), Hm.Blocks.in(Te.append.of2(rest, ys), t, ps), K.and.l(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), in.app(rest, ys, t, ps, K.and.r(Hm.Code.in(c, t, ps), Hm.Blocks.in(rest, t, ps), a), b))

def parts.in.of(ms: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +seen: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>,
  +sih: SeenInHs(seen, Bd.Defs.of(ds), hs), hsp: HsPending(ms, Bd.Defs.of(ds), Bd.Known.of(n, ds), seen, Nil{})) ->
  K.Yes(Hm.Blocks.in(W.blocks.of(ms, n, ds), Bd.Defs.of(ds), W.Parts.of(hs, n, ds))):
  match ms hsp:
    case Nil{} _:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest} Tuple{ap, hr}:
      {\{Some: +d => eq => ap0 => (+kn = Bd.Known.of(n, ds); +bs = Bp.Def.blocks(kn, s, d); +b = {(%eq : K.Yes(B.Blocks.are_bare(W.Side.blocks(_, s, kn))); Ba.home.bare(Nt.Home.def{s, k}, n, ds)) : K.Yes(B.Blocks.are_bare(bs))}; +ap1 : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(Nil{}, Sb.Funs.bodies(Sl.Home.funs(bs), Nil{})), Nil{}), seen, Nil{}) = (%def.funs.eq(kn, s, d) : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(_, Nil{}), Nil{}), seen, Nil{}); ap0); in.app(bs, W.blocks.of(rest, n, ds), Bd.Defs.of(ds), W.Parts.of(hs, n, ds), blocks.in.of(bs, Nil{}, hs, seen, n, ds, b, sih, ap1), parts.in.of(rest, hs, seen, n, ds, sih, hr))); \{None: _ => _ => parts.in.of(rest, hs, seen, n, ds, sih, hr); \{}}} : @m2: Maybe<&2, Bk.Def> -> @+g2: {Te.get.of(k, ds) == m2 : Maybe<&2, Bk.Def>} -> @+ap2: AllPending(Sb.Bodies.homes(Sb.Defs.bodies(m2, Bd.Known.of(n, ds), s), Nil{}), seen, Nil{}) -> K.Yes(Hm.Blocks.in(Fs.Parts.blocks(Bp.Part.con(m2, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), W.Parts.of(rest, n, ds))), Bd.Defs.of(ds), W.Parts.of(hs, n, ds)))}(Te.get.of(k, ds), {==}, ap)
    case Con{Nt.Home.rt{}, +rest} Tuple{_, hr}:
      parts.in.of(rest, hs, seen, n, ds, sih, hr)

def funs.bodies.same(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) -> {Sb.Funs.bodies(fs, r) == Ls.Funs.bodies(fs, r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      %funs.bodies.same(rest, r) : {Con{Cd.Fun.body(f), Sb.Funs.bodies(rest, r)} == Con{Cd.Fun.body(f), _} : List<&2, Cd.Body>}
      {==}

def parts.bodies.same(ps: List<&2, Nt.Part>, +r1: List<&2, Cd.Body>, +r2: List<&2, Cd.Body>, hr: {r1 == r2 : List<&2, Cd.Body>}) ->
  {Parts.bodies(ps, r1) == Ls.Parts.bodies(ps, r2) : List<&2, Cd.Body>}:
  match ps:
    case Nil{}:
      hr
    case Con{Nt.Part{_, +fs}, +rest}:
      %funs.bodies.same(fs, Ls.Parts.bodies(rest, r2)) : {Sb.Funs.bodies(fs, Parts.bodies(rest, r1)) == _ : List<&2, Cd.Body>}
      %parts.bodies.same(rest, r1, r2, hr) : {Sb.Funs.bodies(fs, Parts.bodies(rest, r1)) == Sb.Funs.bodies(fs, _) : List<&2, Cd.Body>}
      {==}

def WalkFrom(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    K.P2(Bp.Homes.are_ok(n, ds, hs),
      {Sb.Book.bodies.of(rt, Bd.Defs.of(ds), Bd.Known.of(n, ds)) ==
       Ls.Source.bodies(Rup.Source{rt, Te4.funs.blocks(n, ds), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}) : List<&2, Cd.Body>})>

# Keep Rt.Runtime.funs() abstract as rt so Bend does not evaluate the runtime
def walk.from(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> WalkFrom(rt, n, ds):
  +t7 = Bd.Defs.of(ds)
  -t6 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Te4.funs.blocks(n, ds), Nil{}))
  +t4 = Bd.Known.of(n, ds)
  +kn = t4
  +t = t7
  +bs0 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn), Nil{}))
  +t9 = Sb.Bodies.homes(bs0, Nil{})
  +m = mul.of2(t)
  +inv0 : Inv(t, kn, bs0, Nil{}, Nil{}, Sb.Start.walk(bs0)) =
    ({==}, ({==}, ({==}, (Unit{}, (Unit{}, (Unit{}, (pending.self(t9, t9, Nil{}, homes.sub.refl(t9)), Unit{})))))))
  {\{Tuple: +hs3 => \{Tuple: ok => e => (+kn3 = t4; +t3 = t7; +bs02 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn3), Nil{})); +m2 = mul.of2(t3); +c : Rup.Source = Rup.Source{rt, Sl.Home.funs(Bp.Start.blocks(kn3)), Ss.Parts.native(Bp.Homes.parts(hs3, t3, kn3))}; (hs3, (ok, Equal.trans(List<&2, Cd.Body>, Sb.Walk.go(1n+m2, Sb.Start.walk(bs02), t3, kn3), Source.bodies(c), Ls.Source.bodies(c), e, {\{Rup.Source: +rs => +ss => ps2 => (+t5 = Sb.Funs.bodies(rs, Sb.Funs.bodies(ss, Nil{})); parts.bodies.same(ps2, t5, Te2.bodies.bodies(rs, ss), (%funs.bodies.same(rs, Ls.Funs.bodies(ss, Nil{})) : {t5 == _ : List<&2, Cd.Body>}; %funs.bodies.same(ss, Nil{}) : {t5 == Sb.Funs.bodies(rs, _) : List<&2, Cd.Body>}; {==}))); \{}} : @c2: Rup.Source -> {Source.bodies(c2) == Ls.Source.bodies(c2) : List<&2, Cd.Body>}}(c))))); \{}}; \{}} : @r3: Sigma<&2, &2, List<&2, Nt.Home>, hs4 => K.P2(Bp.Homes.are_ok(n, ds, hs4), {go.size(ds, rt, n) == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs4, t7, t4)), t6) : List<&2, Cd.Body>})> -> WalkFrom(rt, n, ds)}({\{Tuple: +hs => \{Tuple: +seen => \{Tuple: ebs => \{Tuple: once => \{Tuple: +sih => \{Tuple: ap0 => hsp => (+kn2 = t4; +t2 = t7; -t11 = Ss.Parts.native(Bp.Homes.parts(hs, t2, kn2)); -t10 = Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), t2); -t1 = Sb.Walk.go(1n+mul.of2(t2), Sb.Start.walk(Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(kn2), Nil{}))), t2, kn2); +st = Bp.Start.blocks(kn2); -t8 = Sb.Funs.bodies(rt, Sb.Funs.bodies(Sl.Home.funs(st), Nil{})); +ps = W.Parts.of(hs, n, ds); +bs = Te3.append.of2(st, ps); +ap_st : AllPending(Sb.Bodies.homes(t8, Nil{}), seen, Nil{}) = (%start.same(kn2) : AllPending(Sb.Bodies.homes(Sb.Funs.bodies(rt, Sb.Funs.bodies(_, Nil{})), Nil{}), seen, Nil{}); ap0); +hclosed : K.Yes(t10) = (%Equal.sym(Bool, Bp.Homes.within(Bp.Blocks.homes(bs), t2, ps), Hm.Blocks.in(bs, t2, ps), Hm.blocks.in(bs, t2, ps)) : K.Yes(_); in.app(st, Fs.Parts.blocks(ps), t2, ps, blocks.in.of(st, rt, hs, seen, n, ds, Ba.start.bare(n, ds), sih, ap_st), parts.in.of(hs, hs, seen, n, ds, sih, hsp))); +ebs2 : {t1 == Parts.bodies(t11, t8) : List<&2, Cd.Body>} = (%start.same(kn2) : {t1 == Parts.bodies(t11, Sb.Funs.bodies(rt, Sb.Funs.bodies(_, Nil{}))) : List<&2, Cd.Body>}; ebs); (hs, (K.and.i(Bp.Homes.are_once(hs), t10, once, hclosed), ebs2))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @dr2: DoneRes(t7, t4, Sb.Funs.bodies(rt, Sb.Funs.bodies(Bd.Start.funs(t4), Nil{})), go.size(ds, rt, n)) -> Sigma<&2, &2, List<&2, Nt.Home>, hs2 => K.P2(Bp.Homes.are_ok(n, ds, hs2), {go.size(ds, rt, n) == Parts.bodies(Ss.Parts.native(Bp.Homes.parts(hs2, t7, t4)), t6) : List<&2, Cd.Body>})>}(walk.go.ok(1n+m, Sb.Start.walk(bs0), t, kn, bs0, Nil{}, Nil{}, inv0, K.lt.refl(m))))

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
      %words.bytes.same(rest, r) : {Ls.U32.bytes(U32{w}, Sb.Words.bytes(rest, r)) == Ls.U32.bytes(U32{w}, _) : List<&2, Word(8n)>}
      {==}

def code.bytes.same(+ms: List<&2, U32>, ws: List<&2, U32>) ->
  {Sb.Code.bytes(ms, ws) == Ls.Code.bytes(ms, ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      +n = Te5.from_nat.of5(ms)
      +sw = Sb.Words.bytes(ms, ws)
      +lw = Ls.Words.bytes(ms, ws)
      %words.bytes.same(ms, ws) : {Sb.U32.bytes(1, Sb.U32.bytes(n, sw)) == Ls.U32.bytes(1, Ls.U32.bytes(n, _)) : List<&2, Word(8n)>}
      %u32.bytes.same(n, sw) : {Ls.U32.bytes(1, Sb.U32.bytes(n, sw)) == Ls.U32.bytes(1, _) : List<&2, Word(8n)>}
      {==}
    case Con{+x, +rest}:
      +n = Te5.from_nat.of5(ms)
      +st = Sb.U32.bytes(x, Sb.Words.bytes(rest, Nil{}))
      +lt = Ls.U32.bytes(x, Ls.Words.bytes(rest, Nil{}))
      +et : {st == lt : List<&2, Word(8n)>} =
        %words.bytes.same(rest, Nil{}) : {st == Ls.U32.bytes(x, _) : List<&2, Word(8n)>}
        u32.bytes.same(x, Sb.Words.bytes(rest, Nil{}))
      +sw = Sb.Words.bytes(ms, st)
      +lw = Ls.Words.bytes(ms, lt)
      +ew : {sw == lw : List<&2, Word(8n)>} =
        %words.bytes.same(ms, lt) : {sw == _ : List<&2, Word(8n)>}
        %et : {Sb.Words.bytes(ms, st) == Sb.Words.bytes(ms, _) : List<&2, Word(8n)>}
        {==}
      %ew : {Sb.U32.bytes(1, Sb.U32.bytes(n, sw)) == Ls.U32.bytes(1, Ls.U32.bytes(n, _)) : List<&2, Word(8n)>}
      %u32.bytes.same(n, sw) : {Ls.U32.bytes(1, Sb.U32.bytes(n, sw)) == Ls.U32.bytes(1, _) : List<&2, Word(8n)>}
      {==}

def walk.from.subst(+rt1: List<&2, Nt.Fun>, +rt2: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>,
  e: {rt1 == rt2 : List<&2, Nt.Fun>}, h: WalkFrom(rt2, n, ds)) -> WalkFrom(rt1, n, ds):
  %Equal.sym(List<&2, Nt.Fun>, rt1, rt2, e) : WalkFrom(_, n, ds)
  h

def bodies.bytes.def(+bs: List<&2, Cd.Body>, +most: U32) ->
  {Sb.Bodies.bytes(bs, most) == Sb.Bodies.bytes.of(Lk.Box{}, bs, most) : Maybe<&2, List<&2, Word(8n)>>}:
  {==}

def prog.of(+n: Nat, +ds: List<&2, Bk.Def>, +most: U32, +w: List<&2, Word(8n)>,
  h: WalkFrom(Rt.Runtime.funs(), n, ds),
  e: {Sb.Bodies.bytes(Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds)), most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Spb.Program.of(n, ds, most, w):
  (+hs, (+ok, eb)) = h
  +t2 = Sb.Book.bodies.of(Rt.Runtime.funs(), Bd.Defs.of(ds), Bd.Known.of(n, ds))
  +t1: Rup.Source = Rup.Source{Rt.Runtime.funs(), Te4.funs.blocks(n, ds), Ss.Parts.native(Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds)))}
  +c : Rup.Source = t1
  +bs = t2
  (hs, (ok,
    (%So.source.same(t1, Ss.Prog.source(Bp.Book.prog(n, ds, hs)), ({==}, ({==}, {==}))) : {Ls.Source.bytes(_, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Ls.Source.bytes(c, most), Ls.Bodies.bytes.of(Lk.Box{}, Ls.Source.bodies(c), most), {==}) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>};
     (+bs1 = t2; +bs2 = Ls.Source.bodies(t1); (%By.maybe(List<&2, U32>, Lk.Program.code.box(Lk.Box{}, bs2, most), m => {Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Sb.Code.bytes.box(Lk.Box{}, ws), m) == Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Ls.Code.bytes.box(Lk.Box{}, ws), m) : Maybe<&2, List<&2, Word(8n)>>}, {==}, +ws => Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, t => Some{t}, Sb.Code.bytes.box(Lk.Box{}, ws), Ls.Code.bytes.box(Lk.Box{}, ws), {\{Nil: code.bytes.same(Lk.Box.words(Lk.Box{}), Nil{}); \{Con: x => rest => code.bytes.same(Lk.Box.words(Lk.Box{}), Con{x, rest}); \{}}} : @ws2: List<&2, U32> -> {Sb.Code.bytes.box(Lk.Box{}, ws2) == Ls.Code.bytes.box(Lk.Box{}, ws2) : List<&2, Word(8n)>}}(ws))) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Sb.Bodies.bytes.of(Lk.Box{}, bs2, most), Sb.Bodies.bytes.of(Lk.Box{}, bs1, most), Some{w}, Equal.cong(List<&2, Cd.Body>, Maybe<&2, List<&2, Word(8n)>>, bs3 => Sb.Bodies.bytes.of(Lk.Box{}, bs3, most), bs2, bs1, Equal.sym(List<&2, Cd.Body>, bs1, bs2, eb)), (%bodies.bytes.def(bs, most) : {_ == Some{w} : Maybe<&2, List<&2, Word(8n)>>}; e)))))))

# LAW: a compiled SPIR-V program of the book ds is that of its program with some closed homes hs
def Spb.program.prog(n, ds, most, w, e):
  prog.of(n, ds, most, w, walk.from.subst(Rt.Runtime.funs(), Rt.Runtime.funs.of(Rt.Layout.main()), n, ds, So.runtime.eq(), walk.from(Rt.Runtime.funs.of(Rt.Layout.main()), n, ds)), e)
