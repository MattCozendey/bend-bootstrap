import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/impl.bend as Wa
import ../../Machine/impl.bend as M
import ../../Machine/prims/impl.bend as R
import ../../Machine/image/impl.bend as T
import ../../Machine/heap/view.bend as H
import ../../need_big.bend as N
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y
import ../Vector/impl.bend as V
import ../Vector/code.bend as C
import ../Vector/proof.bend as VP
import ../Slots/impl.bend as S
import ../Slots/proof.bend as SP
import ../Index/directory.bend as D
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../Index/proof.bend as IP
import ./impl.bend as P
import ./spec.bend as L

def L.reuse_id(p, k, id, hit):
  match p:
    case P.Pool{+d, +t, +s}:
      +a = P.find(d, t, D.hash(k), k)
      Equal.cong(Maybe<&2, U32>, Maybe<P.Interned>, x => P.reuse(x, d, t, s, D.hash(k), k), a, Some{id}, hit)

def known(index: I.Index, +k: List<&2, Word(8n)>) ->
  {P.lookup(Some{P.Cached{D.hash(k), k}}, index) == I.Index.get(index, k) : Maybe<Bk.Def>}:
  match index:
    case I.Index{directory, tree}:
      match directory:
        case D.Directory{bits}:
          {==}

def L.get_after_edits(p, id, k, ds, es, resolved):
  +index = I.Index.batch(es, I.Index.from(ds))
  Equal.trans(Maybe<Bk.Def>, P.Pool.get(p, id, index), I.Index.get(index, k), El.Book.get(IS.edited(es, ds), k),
    Equal.trans(Maybe<Bk.Def>, P.Pool.get(p, id, index), P.lookup(Some{P.Cached{D.hash(k), k}}, index), I.Index.get(index, k),
      Equal.cong(Maybe<P.Cached>, Maybe<Bk.Def>, r => P.lookup(r, index),
        P.Pool.resolve(p, id), Some{P.Cached{D.hash(k), k}}, resolved), known(index, k)),
    IS.lookup_after_edits(ds, es, k))

def unequal(c: Cmp, e: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Equal.sym(Bool, False{}, True{}, e)
    case GT{}:
      {==}

def conflict(+id: U32, e: {None{} == Some{id} : Maybe<&2, U32>}) -> Empty:
  T.st.mb.none_ne_some(U32, id, e)

def new_reverse(+d: Nat, +t: M.Img.Trie, +k: List<&2, Word(8n)>, +n: U32,
  +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>}) ->
  {P.reverse(M.Img.trie.at(d, D.hash(k), M.Img.trie.put_at(d, D.hash(k), t, k, n)), n) ==
    Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  +h = D.hash(k)
  +es = M.Img.trie.at(d, h, t)
  +ys = M.Img.trie.at(d, h, M.Img.trie.put_at(d, h, t, k, n))
  +bs : List<&2, M.Img.Entry> = M.Img.Entry{k, n} <> es
  R.p.or_elim({ys == es : List<&2, M.Img.Entry>}, {ys == bs : List<&2, M.Img.Entry>},
    {P.reverse(ys, n) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
    R.p.trie_at_put(d, h, h, t, k, n),
    e => Empty.absurd({P.reverse(ys, n) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
      conflict(n, Equal.trans(Maybe<&2, U32>, None{}, M.Img.bucket.get(es, k), Some{n},
        Equal.sym(Maybe<&2, U32>, M.Img.bucket.get(es, k), None{}, miss),
        (%e : {M.Img.bucket.get(_, k) == Some{n} : Maybe<&2, U32>}; T.st.tr.at.put_at.same(d, h, t, k, n))))),
    e => Equal.trans(Maybe<&2, List<&2, Word(8n)>>, P.reverse(ys, n), P.reverse(bs, n), Some{k},
      Equal.cong(List<&2, M.Img.Entry>, Maybe<&2, List<&2, Word(8n)>>, xs => P.reverse(xs, n), ys, bs, e),
      Equal.cong(Bool, Maybe<&2, List<&2, Word(8n)>>, b => P.select(b, k, u => P.reverse(es, n)),
        U32.is_eq(n, n), True{}, Y.U32.is_eq.refl(n))))

def old_reverse(+d: Nat, +t: M.Img.Trie, +k: List<&2, Word(8n)>, +n: U32, +id: U32,
  +q: List<&2, Word(8n)>, +lt: {U32.is_lt(id, n) == True{} : Bool},
  +old: {P.reverse(M.Img.trie.at(d, D.hash(q), t), id) == Some{q} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {P.reverse(M.Img.trie.at(d, D.hash(q), M.Img.trie.put_at(d, D.hash(k), t, k, n)), id) ==
    Some{q} : Maybe<&2, List<&2, Word(8n)>>}:
  +a = D.hash(k)
  +b = D.hash(q)
  +es = M.Img.trie.at(d, b, t)
  +ys = M.Img.trie.at(d, b, M.Img.trie.put_at(d, a, t, k, n))
  +bs : List<&2, M.Img.Entry> = M.Img.Entry{k, n} <> es
  R.p.or_elim({ys == es : List<&2, M.Img.Entry>}, {ys == bs : List<&2, M.Img.Entry>},
    {P.reverse(ys, id) == Some{q} : Maybe<&2, List<&2, Word(8n)>>},
    R.p.trie_at_put(d, a, b, t, k, n),
    e => Equal.trans(Maybe<&2, List<&2, Word(8n)>>, P.reverse(ys, id), P.reverse(es, id), Some{q},
      Equal.cong(List<&2, M.Img.Entry>, Maybe<&2, List<&2, Word(8n)>>, xs => P.reverse(xs, id), ys, es, e), old),
    e => Equal.trans(Maybe<&2, List<&2, Word(8n)>>, P.reverse(ys, id), P.reverse(bs, id), Some{q},
      Equal.cong(List<&2, M.Img.Entry>, Maybe<&2, List<&2, Word(8n)>>, xs => P.reverse(xs, id), ys, bs, e),
      Equal.trans(Maybe<&2, List<&2, Word(8n)>>, P.reverse(bs, id), P.reverse(es, id), Some{q},
        Equal.cong(Bool, Maybe<&2, List<&2, Word(8n)>>, x => P.select(x, k, u => P.reverse(es, id)),
          U32.is_eq(id, n), False{}, unequal(U32.cmp(id, n), lt)), old)))

def old_find(b: Bool, +d: Nat, +t: M.Img.Trie, +k: List<&2, Word(8n)>, +n: U32, +id: U32,
  +q: List<&2, Word(8n)>, +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>},
  +old: {P.find(d, t, D.hash(q), q) == Some{id} : Maybe<&2, U32>},
  +e: {Sd.Name.is_eq(k, q) == b : Bool}) ->
  {P.find(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), D.hash(q), q) == Some{id} : Maybe<&2, U32>}:
  match b:
    case False{}:
      Equal.trans(Maybe<&2, U32>, P.find(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), D.hash(q), q),
        P.find(d, t, D.hash(q), q), Some{id}, T.st.tr.at.put_at.other(d, D.hash(k), D.hash(q), t, k, q, n, e), old)
    case True{}:
      Empty.absurd({P.find(d, M.Img.trie.put_at(d, D.hash(k), t, k, n), D.hash(q), q) == Some{id} : Maybe<&2, U32>},
        conflict(id, Equal.trans(Maybe<&2, U32>, None{}, P.find(d, t, D.hash(q), q), Some{id},
          (%R.p.name_eq_ok(k, q, e) : {None{} == P.find(d, t, D.hash(_), _) : Maybe<&2, U32>};
            Equal.sym(Maybe<&2, U32>, P.find(d, t, D.hash(k), k), None{}, miss)), old)))

def old_hash(+base: U32, +end: U32, +n: U32, +id: U32, +m: Wa.Wasm.Bytes, +v: U32,
  +lt: {U32.is_lt(id, n) == True{} : Bool},
  +fits: N.Le(V.Vec.pos(1n+U32.to_nat(n), U32.to_nat(base)), U32.to_nat(end))) ->
  {Y.V32(Wa.Wasm.write32(m, C.address(base, n), v), C.address(base, id)) ==
    Y.V32(m, C.address(base, id)) : U32}:
  +a = U32.to_nat(base)
  +x = U32.to_nat(id)
  +y = U32.to_nat(n)
  +b = U32.to_nat(end)
  +u = V.Vec.pos(x, a)
  +w = V.Vec.pos(y, a)
  +sep = VP.mono(1n+x, y, a, Z.lt.of(id, n, lt))
  +hp = N.le_rw_l(V.Vec.pos(1n+y, a), 4n+w, b, VP.stride(y, a), fits)
  +hu = N.le_trans(V.Vec.pos(1n+x, a), w, b, sep, N.le_trans(w, 4n+w, b, N.le_add_l(4n, w), hp))
  +dis = VP.apart(u, w, end, N.le_rw_l(V.Vec.pos(1n+x, a), 4n+u, b, VP.stride(x, a), hu), hp,
    Inl{N.le_rw_l(V.Vec.pos(1n+x, a), 4n+u, w, VP.stride(x, a), sep)})
  Y.V32.out32(m, C.address(base, n), v, C.address(base, id),
    (%Equal.sym(U32, C.address(base, id), U32.from_nat(u), SP.addr(base, id, end, hu)) :
      Y.Disj4(_, C.address(base, n));
     %Equal.sym(U32, C.address(base, n), U32.from_nat(w), SP.addr(base, n, end, fits)) :
      Y.Disj4(U32.from_nat(u), _); dis))

def live(+d: Nat, +t: M.Img.Trie, +a: U32, +n: U32, +m: Wa.Wasm.Bytes, +id: U32, +q: List<&2, Word(8n)>) -> Data:
  T.st.P2({U32.is_lt(id, n) == True{} : Bool},
    T.st.P2({P.find(d, t, D.hash(q), q) == Some{id} : Maybe<&2, U32>},
    T.st.P2({P.reverse(M.Img.trie.at(d, D.hash(q), t), id) == Some{q} : Maybe<&2, List<&2, Word(8n)>>},
    {Y.V32(m, C.address(a, id)) == D.hash(q) : U32})))

def ready(r: Maybe<P.Pool>, +end: U32, +id: U32, +q: List<&2, Word(8n)>) -> Data:
  match r:
    case None{}:
      Unit
    case Some{P.Pool{d, t, S.Slots{+a, n, cap, m}}}:
      T.st.P2({U32.is_le(a, end) == True{} : Bool}, T.st.P2({cap == S.capacity(a, end) : U32}, live(d, t, a, n, m, id, q)))

def finish(+d: Nat, +t: M.Img.Trie, +a: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes, +id: U32, +q: List<&2, Word(8n)>,
  +h: live(d, t, a, n, m, id, q)) ->
  L.resolves(P.Pool{d, t, S.Slots{a, n, cap, m}}, id, q):
  (lt, pair) = h
  (forward, rest) = pair
  (back, word) = rest
  +x = C.address(a, id)
  +hash = D.hash(q)
  +same = Equal.trans(U32, V.Vec.peek(Wa.Wasm.read32(m, x)), Y.V32(m, x), hash,
    Equal.cong(Wa.Wasm.Peek<U32>, U32, r => V.Vec.peek(r), Wa.Wasm.read32(m, x), Wa.Wasm.Peek{Y.V32(m, x), m}, Y.read32.eq(m, x)), word)
  +read = Equal.trans(Maybe<&2, U32>, S.read(U32.is_lt(id, n), a, m, id), S.read(True{}, a, m, id), Some{hash},
    Equal.cong(Bool, Maybe<&2, U32>, b => S.read(b, a, m, id), U32.is_lt(id, n), True{}, lt),
    Equal.cong(U32, Maybe<&2, U32>, v => Some{v}, V.Vec.peek(Wa.Wasm.read32(m, x)), hash, same))
  (forward, Equal.trans(Maybe<P.Cached>, P.recover(S.read(U32.is_lt(id, n), a, m, id), d, t, id),
    P.recover(Some{hash}, d, t, id), Some{P.Cached{hash, q}},
    Equal.cong(Maybe<&2, U32>, Maybe<P.Cached>, r => P.recover(r, d, t, id), S.read(U32.is_lt(id, n), a, m, id), Some{hash}, read),
    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Maybe<P.Cached>, r => P.cached(r, hash),
      P.reverse(M.Img.trie.at(d, hash, t), id), Some{q}, back)))

def next(+n: U32, +cap: U32, +room: {U32.is_lt(n, cap) == True{} : Bool}) ->
  {U32.is_lt(n, U32.inc(n)) == True{} : Bool}:
  +x : Nat = 1n+U32.to_nat(n)
  +y = U32.to_nat(U32.inc(n))
  Z.lt.to(n, U32.inc(n), N.le_rw_r(x, x, y, Equal.sym(Nat, y, x, H.view.u32.inc_exact(n, cap, room)), N.le_refl(x)))

def grow(room: Bool, +d: Nat, +t: M.Img.Trie, +a: U32, +end: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes,
  +id: U32, +q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +ordered: {U32.is_le(a, end) == True{} : Bool}, +ec: {cap == S.capacity(a, end) : U32},
  +h: live(d, t, a, n, m, id, q), +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>},
  +e: {U32.is_lt(n, cap) == room : Bool}) ->
  ready(P.current(P.publish(S.add(room, a, n, cap, m, D.hash(k)), d, t, D.hash(k), k)), end, id, q):
  match room:
    case False{}:
      Unit{}
    case True{}:
      (+lt, pair) = h
      (+forward, rest) = pair
      (+back, word) = rest
      +x = U32.to_nat(id)
      +y = U32.to_nat(n)
      +z = U32.to_nat(U32.inc(n))
      +a0 = U32.to_nat(a)
      +b = U32.to_nat(end)
      +c = S.capacity(a, end)
      +fit = N.le_trans(V.Vec.pos(1n+y, a0), V.Vec.pos(U32.to_nat(c), a0), b,
        VP.mono(1n+y, U32.to_nat(c), a0, Z.lt.of(n, c, (%ec : {U32.is_lt(n, _) == True{} : Bool}; e))),
        SP.bound(a, end, ordered))
      +later = Z.lt.to(id, U32.inc(n), N.le_rw_r(1n+x, 1n+y, z,
        Equal.sym(Nat, z, 1n+y, H.view.u32.inc_exact(n, cap, e)), N.le_succ(1n+x, y, Z.lt.of(id, n, lt))))
      +v = D.hash(k)
      +w = C.address(a, id)
      +stored = Equal.trans(U32, Y.V32(Wa.Wasm.write32(m, C.address(a, n), v), w), Y.V32(m, w), D.hash(q),
        old_hash(a, end, n, id, m, v, lt, fit), word)
      (ordered, (ec, (later, (old_find(Sd.Name.is_eq(k, q), d, t, k, n, id, q, miss, forward, {==}),
        (old_reverse(d, t, k, n, id, q, lt, back), stored)))))

def step(prior: Maybe<&2, U32>, +d: Nat, +t: M.Img.Trie, +a: U32, +end: U32, +n: U32, +cap: U32, +m: Wa.Wasm.Bytes,
  +id: U32, +q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +ordered: {U32.is_le(a, end) == True{} : Bool}, +ec: {cap == S.capacity(a, end) : U32},
  +h: live(d, t, a, n, m, id, q), +e: {P.find(d, t, D.hash(k), k) == prior : Maybe<&2, U32>}) ->
  ready(P.current(P.reuse(prior, d, t, S.Slots{a, n, cap, m}, D.hash(k), k)), end, id, q):
  match prior:
    case None{}:
      grow(U32.is_lt(n, cap), d, t, a, end, n, cap, m, id, q, k, ordered, ec, h, e, {==})
    case Some{_}:
      (ordered, (ec, h))

def keep(ds: List<&2, Bk.Def>, r: Maybe<P.Pool>, +end: U32, +id: U32, +q: List<&2, Word(8n)>,
  +h: ready(r, end, id, q)) -> L.retained(P.seed(ds, r), id, q):
  match ds r:
    case _ None{}:
      Unit{}
    case Nil{} Some{P.Pool{+d, +t, S.Slots{+a, +n, +cap, +m}}}:
      (_, pair) = h
      (_, +ok) = pair
      finish(d, t, a, n, cap, m, id, q, ok)
    case Con{defn, rest} Some{P.Pool{+d, +t, S.Slots{+a, +n, +cap, +m}}}:
      (+ord, pair) = h
      (+ec, +ok) = pair
      +k = I.name(defn)
      +s : S.Slots = S.Slots{a, n, cap, m}
      keep(rest, P.current(P.Pool.intern(P.Pool{d, t, s}, k)), end, id, q,
        step(P.find(d, t, D.hash(k), k), d, t, a, end, n, cap, m, id, q, k, ord, ec, ok, {==}))

def L.stable_id(d, t, base, end, n, m, k, more, ordered, room, miss):
  +c = S.capacity(base, end)
  +s : S.Slots = S.Slots{base, n, c, m}
  +h = D.hash(k)
  +u = M.Img.trie.put_at(d, h, t, k, n)
  +w = Wa.Wasm.write32(m, C.address(base, n), h)
  +j = U32.inc(n)
  +ok : live(d, u, base, j, w, n, k) =
    (next(n, c, room), (T.st.tr.at.put_at.same(d, h, t, k, n),
      (new_reverse(d, t, k, n, miss), Y.V32.same(m, C.address(base, n), h))))
  %Equal.sym(Maybe<&2, U32>, P.find(d, t, h, k), None{}, miss) :
    L.issued(P.reuse(_, d, t, s, h, k), n, k, more)
  %Equal.sym(Bool, U32.is_lt(n, c), True{}, room) :
    L.issued(P.publish(S.add(_, base, n, c, m, h), d, t, h, k), n, k, more)
  ({==}, (finish(d, u, base, j, c, w, n, k, ok),
    keep(more, Some{P.Pool{d, u, S.Slots{base, j, c, w}}}, end, n, k, (ordered, ({==}, ok)))))
