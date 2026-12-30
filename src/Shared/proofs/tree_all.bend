import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./tree_key.bend as Tb
import ../tree.bend as Tr
import ./order_inc.bend as Oi

# Exact enumeration of all reachable entries in a finite the tables of src/Shared/tree.bend
# ============================================================
#
# Tab.entries lists every (k, v) entry reachable by Tr.Tree.get(~t, k) == Some{v}, allowing any
# linear universal hypothesis over the tables of src/Shared/tree.bend to be reified into an unrestricted Data equality.

type Entry<-V: Data> is Data:
  Entry{k: U32, v: V}

type Both<-A: Data, -B: Data> is Data:
  Both{+a: A, +b: B}

def entry.k(-V: Data, e: Entry<V>) -> U32:
  match e:
    case Entry{k, _}:
      k

def entry.v(-V: Data, e: Entry<V>) -> V:
  match e:
    case Entry{_, v}:
      v

def none_ne_some(-A: Data, -G: Type, +x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  K.none.some(A, G, x, h)

def some_inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  K.some.inj(A, x, y, h)

def word.msb(w: Nat, x: Word(1n+w)) -> Bool:
  match w x:
    case 0n WCon{b, WNil{}}:
      b
    case 1n+p WCon{_, t}:
      word.msb(p, t)

def word.init(w: Nat, x: Word(1n+w)) -> Word(w):
  match w x:
    case 0n WCon{_, WNil{}}:
      WNil{}
    case 1n+p WCon{b, t}:
      WCon{b, word.init(p, t)}

def u32.unstep(odd: Bool, m: U32) -> Maybe<&2, U32>:
  match m:
    case U32{+x}:
      +j : Word(32n) = WCon{odd, word.init(31n, x)}
      Bool.pick(Maybe<&2, U32>, Bool.and(Bool.not(word.msb(31n, x)), Bool.not(N.full(32n, j))),
        Some{U32{Word.inc(32n, j)}}, None{})

def Path.key.step(mu: Maybe<&2, U32>, go: U32 -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match mu:
    case None{}:
      None{}
    case Some{k}:
      go(k)

def Path.key(p: List<&2, Bool>, +m: U32) -> Maybe<&2, U32>:
  match p:
    case Nil{}:
      Some{m}
    case Con{b, r}:
      Path.key.step(u32.unstep(b, m), kk => Path.key(r, kk))

def Maybe.entry(-V: Data, m: Maybe<&2, V>, mk: Maybe<&2, U32>) -> List<&2, Entry<V>>:
  match m mk:
    case Some{v} Some{k}:
      Con{Entry{k, v}, Nil{}}
    case _ _:
      Nil{}

def Tab.entries(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>) -> List<&2, Entry<V>>:
  match t:
    case Tr.Tree.none{}:
      Nil{}
    case Tr.Tree.node{v, l, r}:
      List.append(&2, Entry<V>, Maybe.entry(V, v, Path.key(p, 0)),
        List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})))

# List membership
# ---------------

def In(-A: Data, +x: A, xs: List<&2, A>) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{h, t}:
      Either<{x == h : A}, In(A, x, t)>

def in.append.l(-A: Data, +x: A, xs: List<&2, A>, +ys: List<&2, A>, h: In(A, x, xs)) -> In(A, x, List.append(&2, A, xs, ys)):
  match xs:
    case Nil{}:
      Empty.absurd(In(A, x, ys), h)
    case Con{_, t}:
      match h:
        case Inl{e}:
          Inl{e}
        case Inr{hr}:
          Inr{in.append.l(A, x, t, ys, hr)}

def in.append.r(-A: Data, +x: A, xs: List<&2, A>, +ys: List<&2, A>, h: In(A, x, ys)) -> In(A, x, List.append(&2, A, xs, ys)):
  match xs:
    case Nil{}:
      h
    case Con{_, t}:
      Inr{in.append.r(A, x, t, ys, h)}

def in.append.split.go(-A: Data, +x: A, +h: A, +t: List<&2, A>, +ys: List<&2, A>, r: Either<In(A, x, t), In(A, x, ys)>) -> Either<In(A, x, Con{h, t}), In(A, x, ys)>:
  match r:
    case Inl{hl}:
      Inl{Inr{hl}}
    case Inr{hy}:
      Inr{hy}

def in.append.split(-A: Data, +x: A, xs: List<&2, A>, +ys: List<&2, A>, h: In(A, x, List.append(&2, A, xs, ys))) -> Either<In(A, x, xs), In(A, x, ys)>:
  match xs:
    case Nil{}:
      Inr{h}
    case Con{+hd, +t}:
      match h:
        case Inl{e}:
          Inl{Inl{e}}
        case Inr{hr}:
          in.append.split.go(A, x, hd, t, ys, in.append.split(A, x, t, ys, hr))

# Bit round-trip for u32.unstep
# -----------------------------

def word.msb_pad(w: Nat, t: Word(w)) -> {word.msb(w, Word.shr.pad(w, t)) == False{} : Bool}:
  match w t:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, r}:
      word.msb_pad(p, r)

def word.init_pad(w: Nat, t: Word(w)) -> {word.init(w, Word.shr.pad(w, t)) == t : Word(w)}:
  match w t:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +r}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{b, y}, word.init(p, Word.shr.pad(p, r)), r, word.init_pad(p, r))

def word.pad_init(w: Nat, x: Word(1n+w), hm: {word.msb(w, x) == False{} : Bool}) -> {Word.shr.pad(w, word.init(w, x)) == x : Word(1n+w)}:
  match w x:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      K.ff({Word.shr.pad(0n, WNil{}) == WCon{True{}, WNil{}} : Word(1n)}, Equal.sym(Bool, True{}, False{}, hm))
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(1n+p), Word(2n+p), y => WCon{b, y}, Word.shr.pad(p, word.init(p, t)), t, word.pad_init(p, t, hm))

def word.inc_not_zero(w: Nat, x: Word(w), hf: {N.full(w, x) == False{} : Bool}) -> {Tb.word.is_z(w, Word.inc(w, x)) == False{} : Bool}:
  match w x:
    case 0n WNil{}:
      K.ff({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hf))
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+p WCon{True{}, t}:
      word.inc_not_zero(p, t, hf)

def word.inc_full_zero(w: Nat, x: Word(w), hf: {N.full(w, x) == True{} : Bool}) -> {Word.inc(w, x) == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      K.ff({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, hf)
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), y => WCon{False{}, y}, Word.inc(p, t), Word.zero(p), word.inc_full_zero(p, t, hf))

def u32.not_z_zero.go(b: Bool, +x: Word(32n), e: {U32.is_zero(U32{x}) == b : Bool}, hz: {Tb.word.is_z(32n, x) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = Equal.cong(U32, Word(32n), u => Tb.u32.val(u), U32{x}, 0, Q.eq.of(U32{x}, 0, e))
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Tb.word.is_z(32n, Word.zero(32n)), True{},
        Equal.sym(Bool, Tb.word.is_z(32n, Word.zero(32n)), False{}, (%eq : {Tb.word.is_z(32n, _) == False{} : Bool}; hz)),
        Tb.word.is_z.zero(32n)))

def u32.sub_inc(+j: Word(32n)) -> {U32.sub(U32{Word.inc(32n, j)}, 1) == U32{j} : U32}:
  %Oi.word.inc_add(32n, j) : {U32.sub(U32{_}, 1) == U32{j} : U32}
  Equal.cong(Word(32n), U32, y => U32{y}, Word.sub(32n, Word.add(32n, j, N.from(32n, 1n)), N.from(32n, 1n)), j, N.add.sub(32n, j, N.from(32n, 1n), False{}))

def u32.inc_sub(+x: Word(32n)) -> {Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))) == x : Word(32n)}:
  Equal.trans(Word(32n), Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))), Word.add(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n)), x,
    Equal.sym(Word(32n), Word.add(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n)), Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))), Oi.word.inc_add(32n, Word.sub(32n, x, N.from(32n, 1n)))),
    N.sub.add(32n, x, N.from(32n, 1n), True{}))

def bool.not_t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  K.not.t(b, h)

def unstep.inv.go(c: Bool, +odd: Bool, +x: Word(32n), +k: U32,
  +ec: {Bool.and(Bool.not(word.msb(31n, x)), Bool.not(N.full(32n, WCon{odd, word.init(31n, x)}))) == c : Bool},
  hs: {Bool.pick(Maybe<&2, U32>, c, Some{U32{Word.inc(32n, WCon{odd, word.init(31n, x)})}}, None{}) == Some{k} : Maybe<&2, U32>})
  -> {U32.is_zero(k) == False{} : Bool} &
     ({U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == odd : Bool} &
       {U32.shr(U32.sub(k, 1)) == U32{x} : U32}):
  match c:
    case False{}:
      K.none.some(U32, {U32.is_zero(k) == False{} : Bool} & ({U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == odd : Bool} & {U32.shr(U32.sub(k, 1)) == U32{x} : U32}), k, hs)
    case True{}:
      +j : Word(32n) = WCon{odd, word.init(31n, x)}
      +ek = K.some.inj(U32, U32{Word.inc(32n, j)}, k, hs)
      +hm = K.not.t(word.msb(31n, x), K.and.l(Bool.not(word.msb(31n, x)), Bool.not(N.full(32n, j)), ec))
      +hf = K.not.t(N.full(32n, j), K.and.r(Bool.not(word.msb(31n, x)), Bool.not(N.full(32n, j)), ec))
      %ek : {U32.is_zero(_) == False{} : Bool} & ({U32.is_eq(U32.and(U32.sub(_, 1), 1), 1) == odd : Bool} & {U32.shr(U32.sub(_, 1)) == U32{x} : U32})
      +esub = u32.sub_inc(j)
      (u32.not_z_zero.go(U32.is_zero(U32{Word.inc(32n, j)}), Word.inc(32n, j), {==}, word.inc_not_zero(32n, j, hf)),
        ((%Equal.sym(U32, U32.sub(U32{Word.inc(32n, j)}, 1), U32{j}, esub) : {U32.is_eq(U32.and(_, 1), 1) == odd : Bool};
            Tb.u32.odd_bit(odd, word.init(31n, x))),
          (%Equal.sym(U32, U32.sub(U32{Word.inc(32n, j)}, 1), U32{j}, esub) : {U32.shr(_) == U32{x} : U32};
            Equal.cong(Word(32n), U32, y => U32{y}, Word.shr.pad(31n, word.init(31n, x)), x, word.pad_init(31n, x, hm)))))

def unstep.inv(+odd: Bool, m: U32, +k: U32, hs: {u32.unstep(odd, m) == Some{k} : Maybe<&2, U32>})
  -> {U32.is_zero(k) == False{} : Bool} &
     ({U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == odd : Bool} &
       {U32.shr(U32.sub(k, 1)) == m : U32}):
  match m:
    case U32{+x}:
      unstep.inv.go(Bool.and(Bool.not(word.msb(31n, x)), Bool.not(N.full(32n, WCon{odd, word.init(31n, x)}))), odd, x, k, {==}, hs)

def step.not_full.go(b: Bool, +x: Word(32n), ef: {N.full(32n, Word.sub(32n, x, N.from(32n, 1n))) == b : Bool}, hz: {U32.is_zero(U32{x}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +ez = Equal.trans(Word(32n), x, Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))), Word.zero(32n),
        Equal.sym(Word(32n), Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))), x, u32.inc_sub(x)),
        word.inc_full_zero(32n, Word.sub(32n, x, N.from(32n, 1n)), ef))
      K.ft({True{} == False{} : Bool}, (%ez : {U32.is_zero(U32{_}) == False{} : Bool}; hz))

def step.unstep.sub(j: Word(32n), +x: Word(32n), +ej: {Word.sub(32n, x, N.from(32n, 1n)) == j : Word(32n)}, hz: {U32.is_zero(U32{x}) == False{} : Bool})
  -> {u32.unstep(U32.is_eq(U32.and(U32{j}, 1), 1), U32.shr(U32{j})) == Some{U32{x}} : Maybe<&2, U32>}:
  match j:
    case WCon{+b, +t}:
      %Equal.sym(Bool, U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, Tb.u32.odd_bit(b, t)) : {u32.unstep(_, U32{Word.shr.pad(31n, t)}) == Some{U32{x}} : Maybe<&2, U32>}
      %Equal.sym(Bool, word.msb(31n, Word.shr.pad(31n, t)), False{}, word.msb_pad(31n, t)) : {Bool.pick(Maybe<&2, U32>, Bool.and(Bool.not(_), Bool.not(N.full(32n, WCon{b, word.init(31n, Word.shr.pad(31n, t))}))), Some{U32{Word.inc(32n, WCon{b, word.init(31n, Word.shr.pad(31n, t))})}}, None{}) == Some{U32{x}} : Maybe<&2, U32>}
      %Equal.sym(Word(31n), word.init(31n, Word.shr.pad(31n, t)), t, word.init_pad(31n, t)) : {Bool.pick(Maybe<&2, U32>, Bool.not(N.full(32n, WCon{b, _})), Some{U32{Word.inc(32n, WCon{b, _})}}, None{}) == Some{U32{x}} : Maybe<&2, U32>}
      +hf : {N.full(32n, WCon{b, t}) == False{} : Bool} = (%ej : {N.full(32n, _) == False{} : Bool}; step.not_full.go(N.full(32n, Word.sub(32n, x, N.from(32n, 1n))), x, {==}, hz))
      %Equal.sym(Bool, N.full(32n, WCon{b, t}), False{}, hf) : {Bool.pick(Maybe<&2, U32>, Bool.not(_), Some{U32{Word.inc(32n, WCon{b, t})}}, None{}) == Some{U32{x}} : Maybe<&2, U32>}
      +einc = Equal.trans(Word(32n), Word.inc(32n, WCon{b, t}), Word.inc(32n, Word.sub(32n, x, N.from(32n, 1n))), x,
        Equal.cong(Word(32n), Word(32n), y => Word.inc(32n, y), WCon{b, t}, Word.sub(32n, x, N.from(32n, 1n)), Equal.sym(Word(32n), Word.sub(32n, x, N.from(32n, 1n)), WCon{b, t}, ej)),
        u32.inc_sub(x))
      Equal.cong(Word(32n), Maybe<&2, U32>, y => Some{U32{y}}, Word.inc(32n, WCon{b, t}), x, einc)

def step.unstep(k: U32, hz: {U32.is_zero(k) == False{} : Bool})
  -> {u32.unstep(U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), U32.shr(U32.sub(k, 1))) == Some{k} : Maybe<&2, U32>}:
  match k:
    case U32{+x}:
      step.unstep.sub(Word.sub(32n, x, N.from(32n, 1n)), x, {==}, hz)

# Soundness: Tab.get == Some{v} -> Entry{k, v} in Tab.entries
# -----------------------------------------------------------

def get.in.eq(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +k: U32) ->
  {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, t, U32.is_zero(k), Tr.Key.is_odd(U32.sub(k, 1)), U32.shr(U32.sub(k, 1))) == Tr.Tree.get(~V, t, k) : Maybe<&2, V>}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{_, _, _}:
      {==}

def path.cons.eq(+b: Bool, +p: List<&2, Bool>, +m: U32, +k: U32, +kr: U32,
  hu: {u32.unstep(b, m) == Some{k} : Maybe<&2, U32>},
  hpk: {Path.key(p, k) == Some{kr} : Maybe<&2, U32>})
  -> {Path.key(Con{b, p}, m) == Some{kr} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, u32.unstep(b, m), Some{k}, hu) : {Path.key.step(_, kk => Path.key(p, kk)) == Some{kr} : Maybe<&2, U32>}
  hpk

def tab.entries.in.if(-V: Data, z: Bool, o: Bool, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +k: U32, +kr: U32, +v: V,
  ez: {U32.is_zero(k) == z : Bool}, eo: {U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == o : Bool},
  +hpk: {Path.key(p, k) == Some{kr} : Maybe<&2, U32>},
  +hget: {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, Tr.Tree.node{mv, l, r}, z, o, U32.shr(U32.sub(k, 1))) == Some{v} : Maybe<&2, V>},
  ihl: @+m: U32 -> @+pm: {Path.key(Con{False{}, p}, m) == Some{kr} : Maybe<&2, U32>} -> @+gm: {Tr.Tree.get(~V, l, m) == Some{v} : Maybe<&2, V>} -> In(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p})),
  ihr: @+m: U32 -> @+pm: {Path.key(Con{True{}, p}, m) == Some{kr} : Maybe<&2, U32>} -> @+gm: {Tr.Tree.get(~V, r, m) == Some{v} : Maybe<&2, V>} -> In(Entry<V>, Entry{kr, v}, Tab.entries(V, r, Con{True{}, p})))
  -> In(Entry<V>, Entry{kr, v}, Tab.entries(V, Tr.Tree.node{mv, l, r}, p)):
  match z o:
    case True{} _:
      +ek0 = Q.eq.of(k, 0, ez)
      +hpk0 : {Path.key(p, 0) == Some{kr} : Maybe<&2, U32>} = (%ek0 : {Path.key(p, _) == Some{kr} : Maybe<&2, U32>}; hpk)
      in.append.l(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, Path.key(p, 0)),
        List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})),
        (%Equal.sym(Maybe<&2, V>, mv, Some{v}, hget) : In(Entry<V>, Entry{kr, v}, Maybe.entry(V, _, Path.key(p, 0)));
         %Equal.sym(Maybe<&2, U32>, Path.key(p, 0), Some{kr}, hpk0) : In(Entry<V>, Entry{kr, v}, Maybe.entry(V, Some{v}, _));
         Inl{{==}}))
    case False{} False{}:
      +s = U32.shr(U32.sub(k, 1))
      +hu : {u32.unstep(False{}, s) == Some{k} : Maybe<&2, U32>} =
        (%eo : {u32.unstep(_, s) == Some{k} : Maybe<&2, U32>}; step.unstep(k, ez))
      +hgl : {Tr.Tree.get(~V, l, s) == Some{v} : Maybe<&2, V>} =
        (%get.in.eq(V, l, s) : {_ == Some{v} : Maybe<&2, V>}; hget)
      in.append.r(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, Path.key(p, 0)),
        List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})),
        in.append.l(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p}),
          ihl(s, path.cons.eq(False{}, p, s, k, kr, hu, hpk), hgl)))
    case False{} True{}:
      +s = U32.shr(U32.sub(k, 1))
      +hu : {u32.unstep(True{}, s) == Some{k} : Maybe<&2, U32>} =
        (%eo : {u32.unstep(_, s) == Some{k} : Maybe<&2, U32>}; step.unstep(k, ez))
      +hgr : {Tr.Tree.get(~V, r, s) == Some{v} : Maybe<&2, V>} =
        (%get.in.eq(V, r, s) : {_ == Some{v} : Maybe<&2, V>}; hget)
      in.append.r(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, Path.key(p, 0)),
        List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})),
        in.append.r(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p}),
          ihr(s, path.cons.eq(True{}, p, s, k, kr, hu, hpk), hgr)))

def tab.entries.in.go(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +k: U32, +kr: U32, +v: V,
  +hpk: {Path.key(p, k) == Some{kr} : Maybe<&2, U32>},
  +hget: {Tr.Tree.get(~V, t, k) == Some{v} : Maybe<&2, V>})
  -> In(Entry<V>, Entry{kr, v}, Tab.entries(V, t, p)):
  match t:
    case Tr.Tree.none{}:
      K.none.some(V, In(Entry<V>, Entry{kr, v}, Nil{}), v, hget)
    case Tr.Tree.node{+mv, +l, +r}:
      tab.entries.in.if(V, U32.is_zero(k), U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), mv, l, r, p, k, kr, v, {==}, {==}, hpk, hget,
        +m => +pm => +gm => tab.entries.in.go(V, l, Con{False{}, p}, m, kr, v, pm, gm),
        +m => +pm => +gm => tab.entries.in.go(V, r, Con{True{}, p}, m, kr, v, pm, gm))

def tab.entries.in(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +k: U32, +v: V,
  +hget: {Tr.Tree.get(~V, t, k) == Some{v} : Maybe<&2, V>})
  -> In(Entry<V>, Entry{k, v}, Tab.entries(V, t, Nil{})):
  tab.entries.in.go(V, t, Nil{}, k, k, v, {==}, hget)

# Completeness: Entry{kr, v} in Tab.entries -> Tab.get(t, k) == Some{v}
# ---------------------------------------------------------------------

def Hit(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V) -> Data:
  Sigma<&2, &2, U32, +k => Both<{Path.key(p, k) == Some{kr} : Maybe<&2, U32>}, {Tr.Tree.get(~V, t, k) == Some{v} : Maybe<&2, V>}>>

def maybe.entry.out(-V: Data, mv: Maybe<&2, V>, mk: Maybe<&2, U32>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V,
  emk: {Path.key(p, 0) == mk : Maybe<&2, U32>},
  hin: In(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, mk)))
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  match mv mk:
    case Some{+v0} Some{+k0}:
      match hin:
        case Inl{+ep}:
          +ek = Equal.cong(Entry<V>, U32, z => entry.k(V, z), Entry{kr, v}, Entry{k0, v0}, ep)
          +ev = Equal.cong(Entry<V>, V, z => entry.v(V, z), Entry{kr, v}, Entry{k0, v0}, ep)
          (0, Both{(%Equal.sym(U32, kr, k0, ek) : {Path.key(p, 0) == Some{_} : Maybe<&2, U32>}; emk), Equal.cong(V, Maybe<&2, V>, y => Some{y}, v0, v, Equal.sym(V, v, v0, ev))})
        case Inr{he}:
          Empty.absurd(Hit(V, Tr.Tree.node{Some{v0}, l, r}, p, kr, v), he)
    case None{} _:
      Empty.absurd(Hit(V, Tr.Tree.node{None{}, l, r}, p, kr, v), hin)
    case Some{+v0} None{}:
      Empty.absurd(Hit(V, Tr.Tree.node{Some{v0}, l, r}, p, kr, v), hin)

def path.cons.some(mu: Maybe<&2, U32>, +b: Bool, +p: List<&2, Bool>, +m: U32, +kr: U32,
  eu: {u32.unstep(b, m) == mu : Maybe<&2, U32>},
  hpk: {Path.key.step(mu, kk => Path.key(p, kk)) == Some{kr} : Maybe<&2, U32>})
  -> Sigma<&2, &2, U32, +k => Both<{u32.unstep(b, m) == Some{k} : Maybe<&2, U32>}, {Path.key(p, k) == Some{kr} : Maybe<&2, U32>}>>:
  match mu:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, +k => Both<{u32.unstep(b, m) == Some{k} : Maybe<&2, U32>}, {Path.key(p, k) == Some{kr} : Maybe<&2, U32>}>>, kr, hpk)
    case Some{+k}:
      (k, Both{eu, hpk})

def hit.lift.go(-V: Data, b: Bool, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +m: U32, +k: U32, +kr: U32, +v: V,
  hpk: {Path.key(p, k) == Some{kr} : Maybe<&2, U32>},
  hgm: {Tr.Tree.get(~V, Bool.pick(Tr.Tree<Maybe<&2, V>>, b, r, l), m) == Some{v} : Maybe<&2, V>},
  inv: {U32.is_zero(k) == False{} : Bool} & ({U32.is_eq(U32.and(U32.sub(k, 1), 1), 1) == b : Bool} & {U32.shr(U32.sub(k, 1)) == m : U32}))
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  match b:
    case False{}:
      (hz, (ho, hshr)) = inv
      +hg : {Tr.Tree.get(~V, Tr.Tree.node{mv, l, r}, k) == Some{v} : Maybe<&2, V>} =
        (%Equal.sym(Bool, U32.is_zero(k), False{}, hz) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, Tr.Tree.node{mv, l, r}, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), U32.shr(U32.sub(k, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), False{}, ho) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, Tr.Tree.node{mv, l, r}, False{}, _, U32.shr(U32.sub(k, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(U32, U32.shr(U32.sub(k, 1)), m, hshr) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, l, U32.is_zero(_), Tr.Key.is_odd(U32.sub(_, 1)), U32.shr(U32.sub(_, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(Maybe<&2, V>, Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, l, U32.is_zero(m), Tr.Key.is_odd(U32.sub(m, 1)), U32.shr(U32.sub(m, 1))), Tr.Tree.get(~V, l, m), get.in.eq(V, l, m)) : {_ == Some{v} : Maybe<&2, V>}; hgm)
      (k, Both{hpk, hg})
    case True{}:
      (hz, (ho, hshr)) = inv
      +hg : {Tr.Tree.get(~V, Tr.Tree.node{mv, l, r}, k) == Some{v} : Maybe<&2, V>} =
        (%Equal.sym(Bool, U32.is_zero(k), False{}, hz) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, Tr.Tree.node{mv, l, r}, _, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), U32.shr(U32.sub(k, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(Bool, U32.is_eq(U32.and(U32.sub(k, 1), 1), 1), True{}, ho) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, Tr.Tree.node{mv, l, r}, False{}, _, U32.shr(U32.sub(k, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(U32, U32.shr(U32.sub(k, 1)), m, hshr) : {Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, r, U32.is_zero(_), Tr.Key.is_odd(U32.sub(_, 1)), U32.shr(U32.sub(_, 1))) == Some{v} : Maybe<&2, V>};
         %Equal.sym(Maybe<&2, V>, Tr.Tree.at.in(~Maybe<&2, V>, ~None{}, r, U32.is_zero(m), Tr.Key.is_odd(U32.sub(m, 1)), U32.shr(U32.sub(m, 1))), Tr.Tree.get(~V, r, m), get.in.eq(V, r, m)) : {_ == Some{v} : Maybe<&2, V>}; hgm)
      (k, Both{hpk, hg})

def hit.lift.k(-V: Data, +b: Bool, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +m: U32, +kr: U32, +v: V,
  hgm: {Tr.Tree.get(~V, Bool.pick(Tr.Tree<Maybe<&2, V>>, b, r, l), m) == Some{v} : Maybe<&2, V>},
  uk: Sigma<&2, &2, U32, +k => Both<{u32.unstep(b, m) == Some{k} : Maybe<&2, U32>}, {Path.key(p, k) == Some{kr} : Maybe<&2, U32>}>>)
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  (+k, Both{hu, hpk}) = uk
  hit.lift.go(V, b, mv, l, r, p, m, k, kr, v, hpk, hgm, unstep.inv(b, m, k, hu))

def hit.lift(-V: Data, +b: Bool, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V,
  h: Hit(V, Bool.pick(Tr.Tree<Maybe<&2, V>>, b, r, l), Con{b, p}, kr, v))
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  (+m, Both{hpm, hgm}) = h
  hit.lift.k(V, b, mv, l, r, p, m, kr, v, hgm, path.cons.some(u32.unstep(b, m), b, p, m, kr, {==}, hpm))

def tab.entries.out.lr(-V: Data, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V,
  sp: Either<In(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p})), In(Entry<V>, Entry{kr, v}, Tab.entries(V, r, Con{True{}, p}))>,
  ihl: In(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p})) -> Hit(V, l, Con{False{}, p}, kr, v),
  ihr: In(Entry<V>, Entry{kr, v}, Tab.entries(V, r, Con{True{}, p})) -> Hit(V, r, Con{True{}, p}, kr, v))
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  match sp:
    case Inl{hl}: hit.lift(V, False{}, mv, l, r, p, kr, v, ihl(hl))
    case Inr{hr}: hit.lift(V, True{}, mv, l, r, p, kr, v, ihr(hr))

def tab.entries.out.bin(-V: Data, +mv: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V,
  sp: Either<In(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, Path.key(p, 0))), In(Entry<V>, Entry{kr, v}, List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})))>,
  ihl: In(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p})) -> Hit(V, l, Con{False{}, p}, kr, v),
  ihr: In(Entry<V>, Entry{kr, v}, Tab.entries(V, r, Con{True{}, p})) -> Hit(V, r, Con{True{}, p}, kr, v))
  -> Hit(V, Tr.Tree.node{mv, l, r}, p, kr, v):
  match sp:
    case Inl{h0}: maybe.entry.out(V, mv, Path.key(p, 0), l, r, p, kr, v, {==}, h0)
    case Inr{hlr}: tab.entries.out.lr(V, mv, l, r, p, kr, v, in.append.split(Entry<V>, Entry{kr, v}, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p}), hlr), ihl, ihr)

def tab.entries.out.go(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +p: List<&2, Bool>, +kr: U32, +v: V,
  hin: In(Entry<V>, Entry{kr, v}, Tab.entries(V, t, p)))
  -> Hit(V, t, p, kr, v):
  match t:
    case Tr.Tree.none{}: Empty.absurd(Hit(V, Tr.Tree.none{}, p, kr, v), hin)
    case Tr.Tree.node{+mv, +l, +r}:
      tab.entries.out.bin(V, mv, l, r, p, kr, v,
        in.append.split(Entry<V>, Entry{kr, v}, Maybe.entry(V, mv, Path.key(p, 0)),
          List.append(&2, Entry<V>, Tab.entries(V, l, Con{False{}, p}), Tab.entries(V, r, Con{True{}, p})), hin),
        hl => tab.entries.out.go(V, l, Con{False{}, p}, kr, v, hl),
        hr => tab.entries.out.go(V, r, Con{True{}, p}, kr, v, hr))

def tab.entries.out.fin(-V: Data, t: Tr.Tree<Maybe<&2, V>>, +k: U32, +v: V, h: Hit(V, t, Nil{}, k, v))
  -> {Tr.Tree.get(~V, t, k) == Some{v} : Maybe<&2, V>}:
  (+k0, Both{hpk, hget}) = h
  %K.some.inj(U32, k0, k, hpk) : {Tr.Tree.get(~V, t, _) == Some{v} : Maybe<&2, V>}
  hget

def tab.entries.out(-V: Data, +t: Tr.Tree<Maybe<&2, V>>, +k: U32, +v: V,
  hin: In(Entry<V>, Entry{k, v}, Tab.entries(V, t, Nil{})))
  -> {Tr.Tree.get(~V, t, k) == Some{v} : Maybe<&2, V>}:
  tab.entries.out.fin(V, t, k, v, tab.entries.out.go(V, t, Nil{}, k, v, hin))
