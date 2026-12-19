import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/impl.bend as Wa
import ../../Machine/impl.bend as M
import ../../Machine/image/impl.bend as T
import ../../Machine/prims/impl.bend as R
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../Slots/impl.bend as S
import ../Vector/code.bend as C
import ../Index/directory.bend as D
import ../../../Eval/impl.bend as El
import ../Index/spec.bend as IS
import ../Index/impl.bend as I
import ../Names/impl.bend as P
import ../Names/spec.bend as PS
import ../Names/proof.bend as NP
import ./impl.bend as B
import ./spec.bend as L

def valid(+d: Nat, +t: M.Img.Trie, +a: U32, +n: U32, +m: Wa.Wasm.Bytes, +q: List<&2, Word(8n)>) -> Type:
  @+id: U32 -> {P.find(d, t, D.hash(q), q) == Some{id} : Maybe<&2, U32>} -> NP.live(d, t, a, n, m, id, q)

def good(r: Maybe<P.Pool>, +end: U32, +q: List<&2, Word(8n)>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{P.Pool{d, t, S.Slots{+a, n, cap, m}}}:
      Sigma<&2, &1, {U32.is_le(a, end) == True{} : Bool}, _ => Sigma<&2, &1, {cap == S.capacity(a, end) : U32}, _ => valid(d, t, a, n, m, q)>>

def start(dir: D.Directory, +end: U32, +q: List<&2, Word(8n)>) ->
  good(Some{P.empty(dir, end)}, end, q):
  match dir:
    case D.Directory{+bits}:
      +d = P.levels(bits)
      +h = D.hash(q)
      (Z.le.to(0, end, N.le_zero(U32.to_nat(end))), ({==}, +id => hit =>
        Empty.absurd(NP.live(d, M.Img.Trie.none{}, 0, 0, Wa.Wasm.Bytes.zero{}, id, q),
          NP.conflict(id, (%T.st.tr.at.none(d, h) : {M.Img.bucket.get(_, q) == Some{id} : Maybe<&2, U32>}; hit)))))

def fresh(+d: Nat, +t: M.Img.Trie, +a: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes, +k: List<&2, Word(8n)>,
  +room: {U32.is_lt(n, cap) == True{} : Bool}, +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>}) ->
  valid(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), a, U32.inc(n), Wa.Wasm.write32(m, C.address(a, n), D.hash(k)), k):
  +h = D.hash(k)
  +u = M.Img.trie.put_at(d, h, t, k, n)
  +w = Wa.Wasm.write32(m, C.address(a, n), h)
  +same = T.st.tr.at.put_at.same(d, h, t, k, n)
  +id => hit =>
    (%T.st.mb.some_inj(U32, n, id, Equal.trans(Maybe<&2, U32>, Some{n}, P.find(d, u, h, k), Some{id},
      Equal.sym(Maybe<&2, U32>, P.find(d, u, h, k), Some{n}, same), hit)) :
      NP.live(d, u, a, U32.inc(n), w, _, k);
      (NP.next(n, cap, room), (same, (NP.new_reverse(d, t, k, n, miss), Y.V32.same(m, C.address(a, n), h)))))

def choose(b: Bool, +d: Nat, +t: M.Img.Trie, +a: U32, +end: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes,
  +q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +ordered: {U32.is_le(a, end) == True{} : Bool}, +ec: {cap == S.capacity(a, end) : U32},
  +room: {U32.is_lt(n, cap) == True{} : Bool}, +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>},
  +eq: {Sd.Name.is_eq(k, q) == b : Bool}) ->
  valid(d, t, a, n, m, q) ->
  valid(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), a, U32.inc(n), Wa.Wasm.write32(m, C.address(a, n), D.hash(k)), q):
  match b:
    case True{}:
      _ => (%R.p.name_eq_ok(k, q, eq) :
        valid(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), a, U32.inc(n), Wa.Wasm.write32(m, C.address(a, n), D.hash(k)), _);
        fresh(d, t, a, n, cap, m, k, room, miss))
    case False{}:
      +u = M.Img.trie.put_at(d, D.hash(k), t, k, n)
      +same = T.st.tr.at.put_at.other(d, D.hash(k), D.hash(q), t, k, q, n, eq)
      prev => +id => hit =>
        (T.st.p2.snd({cap == S.capacity(a, end) : U32},
          NP.live(d, u, a, U32.inc(n), Wa.Wasm.write32(m, C.address(a, n), D.hash(k)), id, q),
          T.st.p2.snd({U32.is_le(a, end) == True{} : Bool},
            T.st.P2({cap == S.capacity(a, end) : U32}, NP.live(d, u, a, U32.inc(n), Wa.Wasm.write32(m, C.address(a, n), D.hash(k)), id, q)),
            NP.grow(True{}, d, t, a, end, n, cap, m, id, q, k, ordered, ec,
              prev(id, (%same : {_ == Some{id} : Maybe<&2, U32>}; hit)), miss, room))))

def add(b: Bool, +d: Nat, +t: M.Img.Trie, +a: U32, +end: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes,
  +q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +ordered: {U32.is_le(a, end) == True{} : Bool}, +ec: {cap == S.capacity(a, end) : U32},
  +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>}, +room: {U32.is_lt(n, cap) == b : Bool}) ->
  valid(d, t, a, n, m, q) ->
  good(P.current(P.publish(S.add(b, a, n, cap, m, D.hash(k)), d, t, D.hash(k), k)), end, q):
  match b:
    case False{}:
      _ => Unit{}
    case True{}:
      h => (ordered, (ec, choose(Sd.Name.is_eq(k, q), d, t, a, end, n, cap, m, q, k, ordered, ec, room, miss, {==}, h)))

def advance(r: Maybe<&2, U32>, +d: Nat, +t: M.Img.Trie, +a: U32, +end: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes,
  +q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +e: {P.find(d, t, D.hash(k), k) == r : Maybe<&2, U32>},
  h: good(Some{P.Pool{d, t, S.Slots{a, n, cap, m}}}, end, q)) ->
  good(P.current(P.reuse(r, d, t, S.Slots{a, n, cap, m}, D.hash(k), k)), end, q):
  match r:
    case Some{_}:
      h
    case None{}:
      (+ordered, rest) = h
      (+ec, old) = rest
      add(U32.is_lt(n, cap), d, t, a, end, n, cap, m, q, k, ordered, ec, e, {==}, old)

def all(ds: List<&2, Bk.Def>, r: Maybe<P.Pool>, +end: U32, +q: List<&2, Word(8n)>) ->
  good(r, end, q) -> good(P.seed(ds, r), end, q):
  match ds r:
    case _ None{}:
      h => h
    case Nil{} Some{_}:
      h => h
    case Con{defn, rest} Some{P.Pool{+d, +t, S.Slots{+a, +n, +cap, +m}}}:
      +k = I.name(defn)
      +s : S.Slots = S.Slots{a, n, cap, m}
      h => all(rest, P.current(P.Pool.intern(P.Pool{d, t, s}, k)), end, q,
        advance(P.find(d, t, D.hash(k), k), d, t, a, end, n, cap, m, q, k, {==}, h))

def resolved(p: P.Pool, +end: U32, +id: U32, +q: List<&2, Word(8n)>,
  h: good(Some{p}, end, q), hit: {P.Pool.id(p, q) == Some{id} : Maybe<&2, U32>}) ->
  {P.Pool.resolve(p, id) == Some{P.Cached{D.hash(q), q}} : Maybe<P.Cached>}:
  match p:
    case P.Pool{+d, +t, S.Slots{+a, +n, +cap, +m}}:
      (_, rest) = h
      (_, prev) = rest
      Pair.snd({P.find(d, t, D.hash(q), q) == Some{id} : Maybe<&2, U32>},
        {P.Pool.resolve(P.Pool{d, t, S.Slots{a, n, cap, m}}, id) == Some{P.Cached{D.hash(q), q}} : Maybe<P.Cached>},
        NP.finish(d, t, a, n, cap, m, id, q, prev(id, hit)))

def reads(+token: P.Cached, r: Maybe<Bk.Def>) ->
  {B.Binding.read(Some{B.save(token, r)}) == r : Maybe<Bk.Def>}:
  match r:
    case None{}:
      {==}
    case Some{value}:
      {==}

def refresh(+token: P.Cached, r: Maybe<Bk.Def>, +ix: I.Index) ->
  {B.Binding.refresh(Some{B.save(token, r)}, ix) == B.resolve(Some{token}, ix) : Maybe<&2, B.Binding>}:
  match r:
    case None{}:
      {==}
    case Some{value}:
      {==}

def again(r: Maybe<P.Cached>, +old: I.Index, +new: I.Index) ->
  {B.Binding.refresh(B.resolve(r, old), new) == B.resolve(r, new) : Maybe<&2, B.Binding>}:
  match r:
    case None{}:
      {==}
    case Some{+token}:
      refresh(token, P.lookup(Some{token}, old), new)

def L.refresh_snapshot(old, new, pool, id):
  again(P.Pool.resolve(pool, id), old, new)

def L.read_snapshot(source, end, pool, key, id, ds, edits, built, hit):
  +dir = D.build(source)
  +ix = I.Index.batch(edits, I.Index.from(ds))
  +e = resolved(pool, end, id, key,
    (%built : good(_, end, key); all(source, Some{P.empty(dir, end)}, end, key, start(dir, end, key))), hit)
  +r : P.Cached = P.Cached{D.hash(key), key}
  Equal.trans(Maybe<Bk.Def>, B.Binding.read(B.Binding.prepare(pool, id, ix)), P.Pool.get(pool, id, ix),
    El.Book.get(IS.edited(edits, ds), key),
    (%Equal.sym(Maybe<P.Cached>, P.Pool.resolve(pool, id), Some{r}, e) :
      {B.Binding.read(B.resolve(_, ix)) == P.lookup(_, ix) : Maybe<Bk.Def>}; reads(r, P.lookup(Some{r}, ix))),
    PS.get_after_edits(pool, id, key, ds, edits, e))
