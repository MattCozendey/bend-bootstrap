import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Backend/impl.bend as BkEnd
import ../../Backend/Lower/impl.bend as Lw
import ../impl.bend as Inc
import ../Trie/impl.bend as Tr
import ../../Supercompiler/impl.bend as Opt
import ./impl.bend as Eng

# Incremental.Engine Proofs
# =========================
#
# Proves the public incremental cache invariants AND full delta-equivalence
# on `Engine.apply_delta`, `Engine.apply_deltas`, and `Engine.sync_units`:
#   1. `EPr.apply_delta_early_cutoff`: applying `DefDelta.upsert{d}` via the
#      public `Engine.apply_delta` entry point when `d` is already indexed with
#      matching raw def leaves `EngineState` bit-for-bit identical (zero
#      invalidation, zero revision bump, zero unit eviction, zero hash-collision risk).
#   2. `EPr.clean_unit_reused`: syncing a clean CachedDef with a cached
#      CompiledUnit under matching tables reuses that unit without re-lowering.
#   3. `EPr.sync_units_eq_from_scratch`: for any valid EngineState, incremental
#      `Engine.sync_units` produces the EXACT bit-for-bit same `CompiledUnit`s
#      as lowering every def from scratch with zero caching.
#   4. `EPr.apply_deltas_sync_eq_from_scratch`: applying ANY sequence of
#      `DefDelta`s produces bit-for-bit identical `CompiledUnit`s to a
#      from-scratch compile of the resulting book.

# ==============================================================================
# 1. Equality Helpers (Refl & Soundness)
# ==============================================================================

def EPr.T(b: Bool) -> Data:
  match b:
    case True{}: Unit
    case False{}: Empty

def EPr.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  e : Empty = (%Equal.sym(Bool, False{}, True{}, h) : EPr.T(_); Unit{})
  Empty.absurd(G, e)

def EPr.and_split(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) ->
  {a == True{} : Bool} & {b == True{} : Bool}:
  match a:
    case True{}: ({==}, h)
    case False{}: EPr.ft({False{} == True{} : Bool} & {b == True{} : Bool}, h)

def EPr.and_tt(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def EPr.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, EPr.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, EPr.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def EPr.word_cmp_fin_same(c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: {==}
    case GT{}: h

def EPr.word_cmp_fin_same_t(c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: {==}
    case GT{}: h

def EPr.word_cmp_fin_ft(c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == True{} : Bool}) ->
  {False{} == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: h
    case GT{}: h

def EPr.word_cmp_fin_tf(c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == True{} : Bool}) ->
  {False{} == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: h
    case GT{}: h

def EPr.word_cmp_eq.bit(
  +p: Nat, x: Bool, y: Bool, +ta: Word(p), +tb: Word(p),
  ih: {Cmp.is_eq(Word.cmp(p, ta, tb)) == True{} : Bool} -> {ta == tb : Word(p)},
  h: {Cmp.is_eq(Word.cmp.fin(x, y, Word.cmp(p, ta, tb))) == True{} : Bool}
) -> {WCon{x, ta} == WCon{y, tb} : Word(1n+p)}:
  match x y:
    case False{} False{}:
      Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, ta, tb,
        ih(EPr.word_cmp_fin_same(Word.cmp(p, ta, tb), h)))
    case True{} True{}:
      Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, ta, tb,
        ih(EPr.word_cmp_fin_same_t(Word.cmp(p, ta, tb), h)))
    case False{} True{}:
      EPr.ft({WCon{False{}, ta} == WCon{True{}, tb} : Word(1n+p)},
        EPr.word_cmp_fin_ft(Word.cmp(p, ta, tb), h))
    case True{} False{}:
      EPr.ft({WCon{True{}, ta} == WCon{False{}, tb} : Word(1n+p)},
        EPr.word_cmp_fin_tf(Word.cmp(p, ta, tb), h))

def EPr.word_cmp_eq(n: Nat, a: Word(n), b: Word(n), h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{x, +ta} WCon{y, +tb}:
      EPr.word_cmp_eq.bit(p, x, y, ta, tb, h2 => EPr.word_cmp_eq(p, ta, tb, h2), h)

def EPr.nat_eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: EPr.nat_eq_refl(p)

def EPr.nat_eq_sound(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: EPr.ft({0n == 1n+q : Nat}, h)
    case 1n+p 0n: EPr.ft({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q: Equal.cong(Nat, Nat, k => 1n+k, p, q, EPr.nat_eq_sound(p, q, h))

def EPr.u32_eq_refl(id: U32) -> {U32.is_eq(id, id) == True{} : Bool}:
  match id:
    case U32{wi}:
      Equal.cong(Cmp, Bool, cm => Cmp.is_eq(cm), Word.cmp(32n, wi, wi), EQ{}, EPr.word_cmp_refl(32n, wi))

def EPr.u32_eq_sound(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, EPr.word_cmp_eq(32n, wa, wb, h))

def EPr.name_eq_refl(k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  match k:
    case Nil{}: {==}
    case Con{b, rest}:
      %Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, EPr.word_cmp_refl(8n, b)) :
        {Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(rest, rest)) == True{} : Bool}
      EPr.name_eq_refl(rest)

def EPr.name_eq_sound.cons(
  +x: Word(8n), +rx: List<&2, Word(8n)>, +y: Word(8n), +ry: List<&2, Word(8n)>,
  p: {Cmp.is_eq(Word.cmp(8n, x, y)) == True{} : Bool} & {Sd.Name.is_eq(rx, ry) == True{} : Bool},
  ih: {Sd.Name.is_eq(rx, ry) == True{} : Bool} -> {rx == ry : List<&2, Word(8n)>}
) -> {Con{x, rx} == Con{y, ry} : List<&2, Word(8n)>}:
  (hx, hr) = p
  %Equal.sym(Word(8n), x, y, EPr.word_cmp_eq(8n, x, y, hx)) : {Con{_, rx} == Con{y, ry} : List<&2, Word(8n)>}
  Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => Con{y, r}, rx, ry, ih(hr))

def EPr.name_eq_sound(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y, ry}: EPr.ft({Nil{} == Con{y, ry} : List<&2, Word(8n)>}, h)
    case Con{x, rx} Nil{}: EPr.ft({Con{x, rx} == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +rx} Con{+y, +ry}:
      EPr.name_eq_sound.cons(x, rx, y, ry,
        EPr.and_split(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(rx, ry), h),
        hr => EPr.name_eq_sound(rx, ry, hr))

def EPr.quan_eq_refl(q: Bk.Quan) -> {Eng.Engine.quan_eq(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def EPr.bool_eq_refl(b: Bool) -> {Eng.Engine.bool_eq(b, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def EPr.names_eq_refl(ks: List<&2, List<&2, Word(8n)>>) -> {Eng.Engine.names_eq(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}: {==}
    case Con{k, rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, EPr.name_eq_refl(k)) :
        {Bool.and(_, Eng.Engine.names_eq(rest, rest)) == True{} : Bool}
      EPr.names_eq_refl(rest)

def EPr.term_eq_refl(t: Bk.Term) -> {Eng.Engine.term_eq(t, t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{i}: EPr.nat_eq_refl(i)
    case Bk.Term.Ref{k}: EPr.name_eq_refl(k)
    case Bk.Term.Ann{+x, +T}:
      EPr.and_tt(Eng.Engine.term_eq(x, x), Eng.Engine.term_eq(T, T), EPr.term_eq_refl(x), EPr.term_eq_refl(T))
    case Bk.Term.Let{+p, +v, +f}:
      EPr.and_tt(Bool.and(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(v, v)), Eng.Engine.term_eq(f, f),
        EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(v, v), EPr.quan_eq_refl(p), EPr.term_eq_refl(v)),
        EPr.term_eq_refl(f))
    case Bk.Term.Typ{x}: EPr.term_eq_refl(x)
    case Bk.Term.Min{+x, +y}:
      EPr.and_tt(Eng.Engine.term_eq(x, x), Eng.Engine.term_eq(y, y), EPr.term_eq_refl(x), EPr.term_eq_refl(y))
    case Bk.Term.All{+p, +A, +B}:
      EPr.and_tt(Bool.and(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(A, A)), Eng.Engine.term_eq(B, B),
        EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(A, A), EPr.quan_eq_refl(p), EPr.term_eq_refl(A)),
        EPr.term_eq_refl(B))
    case Bk.Term.Lam{+p, +f}:
      EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(f, f), EPr.quan_eq_refl(p), EPr.term_eq_refl(f))
    case Bk.Term.App{+p, +f, +x}:
      EPr.and_tt(Bool.and(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(f, f)), Eng.Engine.term_eq(x, x),
        EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(f, f), EPr.quan_eq_refl(p), EPr.term_eq_refl(f)),
        EPr.term_eq_refl(x))
    case Bk.Term.Sig{+p, +A, +B}:
      EPr.and_tt(Bool.and(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(A, A)), Eng.Engine.term_eq(B, B),
        EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(A, A), EPr.quan_eq_refl(p), EPr.term_eq_refl(A)),
        EPr.term_eq_refl(B))
    case Bk.Term.Tup{+p, +x, +y}:
      EPr.and_tt(Bool.and(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(x, x)), Eng.Engine.term_eq(y, y),
        EPr.and_tt(Eng.Engine.quan_eq(p, p), Eng.Engine.term_eq(x, x), EPr.quan_eq_refl(p), EPr.term_eq_refl(x)),
        EPr.term_eq_refl(y))
    case Bk.Term.Prj{f}: EPr.term_eq_refl(f)
    case Bk.Term.Enu{ks}: EPr.names_eq_refl(ks)
    case Bk.Term.Lab{k}: EPr.name_eq_refl(k)
    case Bk.Term.Mat{+k, +h, +m}:
      EPr.and_tt(Bool.and(Sd.Name.is_eq(k, k), Eng.Engine.term_eq(h, h)), Eng.Engine.term_eq(m, m),
        EPr.and_tt(Sd.Name.is_eq(k, k), Eng.Engine.term_eq(h, h), EPr.name_eq_refl(k), EPr.term_eq_refl(h)),
        EPr.term_eq_refl(m))
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{+x, +y, +T}:
      EPr.and_tt(Bool.and(Eng.Engine.term_eq(x, x), Eng.Engine.term_eq(y, y)), Eng.Engine.term_eq(T, T),
        EPr.and_tt(Eng.Engine.term_eq(x, x), Eng.Engine.term_eq(y, y), EPr.term_eq_refl(x), EPr.term_eq_refl(y)),
        EPr.term_eq_refl(T))
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      EPr.and_tt(Bool.and(Eng.Engine.term_eq(e, e), Eng.Engine.term_eq(P, P)), Eng.Engine.term_eq(f, f),
        EPr.and_tt(Eng.Engine.term_eq(e, e), Eng.Engine.term_eq(P, P), EPr.term_eq_refl(e), EPr.term_eq_refl(P)),
        EPr.term_eq_refl(f))

def EPr.def_eq_refl(d: Bk.Def) -> {Eng.Engine.def_eq(d, d) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      EPr.and_tt(
        Bool.and(Bool.and(Sd.Name.is_eq(k, k), Eng.Engine.term_eq(T, T)), Eng.Engine.term_eq(v, v)),
        Eng.Engine.bool_eq(o, o),
        EPr.and_tt(
          Bool.and(Sd.Name.is_eq(k, k), Eng.Engine.term_eq(T, T)),
          Eng.Engine.term_eq(v, v),
          EPr.and_tt(Sd.Name.is_eq(k, k), Eng.Engine.term_eq(T, T), EPr.name_eq_refl(k), EPr.term_eq_refl(T)),
          EPr.term_eq_refl(v)),
        EPr.bool_eq_refl(o))

def EPr.sig_eq_sound.fin(
  +k1: List<&2, Word(8n)>, +f1: U32, +a1: Nat, +q1: U32,
  +k2: List<&2, Word(8n)>, +f2: U32, +a2: Nat, +q2: U32,
  p1: {Sd.Name.is_eq(k1, k2) == True{} : Bool} & {U32.is_eq(f1, f2) == True{} : Bool},
  ha: {Nat.is_eq(a1, a2) == True{} : Bool},
  hq: {U32.is_eq(q1, q2) == True{} : Bool}
) -> {Lw.DefSig{k1, f1, a1, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}:
  (hk, hf) = p1
  %Equal.sym(List<&2, Word(8n)>, k1, k2, EPr.name_eq_sound(k1, k2, hk)) : {Lw.DefSig{_, f1, a1, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}
  %Equal.sym(U32, f1, f2, EPr.u32_eq_sound(f1, f2, hf)) : {Lw.DefSig{k2, _, a1, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}
  %Equal.sym(Nat, a1, a2, EPr.nat_eq_sound(a1, a2, ha)) : {Lw.DefSig{k2, f2, _, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}
  %Equal.sym(U32, q1, q2, EPr.u32_eq_sound(q1, q2, hq)) : {Lw.DefSig{k2, f2, a2, _} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}
  {==}

def EPr.sig_eq_sound.p2(
  +k1: List<&2, Word(8n)>, +f1: U32, +a1: Nat, +q1: U32,
  +k2: List<&2, Word(8n)>, +f2: U32, +a2: Nat, +q2: U32,
  p: {Bool.and(Sd.Name.is_eq(k1, k2), U32.is_eq(f1, f2)) == True{} : Bool} & {Nat.is_eq(a1, a2) == True{} : Bool},
  hq: {U32.is_eq(q1, q2) == True{} : Bool}
) -> {Lw.DefSig{k1, f1, a1, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}:
  (h12, ha) = p
  EPr.sig_eq_sound.fin(k1, f1, a1, q1, k2, f2, a2, q2,
    EPr.and_split(Sd.Name.is_eq(k1, k2), U32.is_eq(f1, f2), h12), ha, hq)

def EPr.sig_eq_sound.p1(
  +k1: List<&2, Word(8n)>, +f1: U32, +a1: Nat, +q1: U32,
  +k2: List<&2, Word(8n)>, +f2: U32, +a2: Nat, +q2: U32,
  p: {Bool.and(Bool.and(Sd.Name.is_eq(k1, k2), U32.is_eq(f1, f2)), Nat.is_eq(a1, a2)) == True{} : Bool} & {U32.is_eq(q1, q2) == True{} : Bool}
) -> {Lw.DefSig{k1, f1, a1, q1} == Lw.DefSig{k2, f2, a2, q2} : Lw.DefSig}:
  (h123, hq) = p
  EPr.sig_eq_sound.p2(k1, f1, a1, q1, k2, f2, a2, q2,
    EPr.and_split(Bool.and(Sd.Name.is_eq(k1, k2), U32.is_eq(f1, f2)), Nat.is_eq(a1, a2), h123), hq)

def EPr.sig_eq_sound(a: Lw.DefSig, b: Lw.DefSig, h: {Eng.Engine.sig_eq(a, b) == True{} : Bool}) ->
  {a == b : Lw.DefSig}:
  match a b:
    case Lw.DefSig{+k1, +f1, +a1, +q1} Lw.DefSig{+k2, +f2, +a2, +q2}:
      EPr.sig_eq_sound.p1(k1, f1, a1, q1, k2, f2, a2, q2,
        EPr.and_split(Bool.and(Bool.and(Sd.Name.is_eq(k1, k2), U32.is_eq(f1, f2)), Nat.is_eq(a1, a2)), U32.is_eq(q1, q2), h))

def EPr.sigs_eq_sound.cons(
  +x: Lw.DefSig, +rx: List<&2, Lw.DefSig>, +y: Lw.DefSig, +ry: List<&2, Lw.DefSig>,
  p: {Eng.Engine.sig_eq(x, y) == True{} : Bool} & {Eng.Engine.sigs_eq(rx, ry) == True{} : Bool},
  ih: {Eng.Engine.sigs_eq(rx, ry) == True{} : Bool} -> {rx == ry : List<&2, Lw.DefSig>}
) -> {Con{x, rx} == Con{y, ry} : List<&2, Lw.DefSig>}:
  (hx, hr) = p
  %Equal.sym(Lw.DefSig, x, y, EPr.sig_eq_sound(x, y, hx)) : {Con{_, rx} == Con{y, ry} : List<&2, Lw.DefSig>}
  Equal.cong(List<&2, Lw.DefSig>, List<&2, Lw.DefSig>, r => Con{y, r}, rx, ry, ih(hr))

def EPr.sigs_eq_sound(xs: List<&2, Lw.DefSig>, ys: List<&2, Lw.DefSig>, h: {Eng.Engine.sigs_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Lw.DefSig>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y, ry}: EPr.ft({Nil{} == Con{y, ry} : List<&2, Lw.DefSig>}, h)
    case Con{x, rx} Nil{}: EPr.ft({Con{x, rx} == Nil{} : List<&2, Lw.DefSig>}, h)
    case Con{+x, +rx} Con{+y, +ry}:
      EPr.sigs_eq_sound.cons(x, rx, y, ry,
        EPr.and_split(Eng.Engine.sig_eq(x, y), Eng.Engine.sigs_eq(rx, ry), h),
        hr => EPr.sigs_eq_sound(rx, ry, hr))

def EPr.lab_eq_sound.of(
  +k1: List<&2, Word(8n)>, +i1: U32, +k2: List<&2, Word(8n)>, +i2: U32,
  p: {Sd.Name.is_eq(k1, k2) == True{} : Bool} & {U32.is_eq(i1, i2) == True{} : Bool}
) -> {Lw.NameEntry{k1, i1} == Lw.NameEntry{k2, i2} : Lw.NameEntry}:
  (hk, hi) = p
  %Equal.sym(List<&2, Word(8n)>, k1, k2, EPr.name_eq_sound(k1, k2, hk)) : {Lw.NameEntry{_, i1} == Lw.NameEntry{k2, i2} : Lw.NameEntry}
  %Equal.sym(U32, i1, i2, EPr.u32_eq_sound(i1, i2, hi)) : {Lw.NameEntry{k2, _} == Lw.NameEntry{k2, i2} : Lw.NameEntry}
  {==}

def EPr.lab_eq_sound(a: Lw.NameEntry, b: Lw.NameEntry, h: {Eng.Engine.lab_eq(a, b) == True{} : Bool}) ->
  {a == b : Lw.NameEntry}:
  match a b:
    case Lw.NameEntry{+k1, +i1} Lw.NameEntry{+k2, +i2}:
      EPr.lab_eq_sound.of(k1, i1, k2, i2, EPr.and_split(Sd.Name.is_eq(k1, k2), U32.is_eq(i1, i2), h))

def EPr.labs_eq_sound.cons(
  +x: Lw.NameEntry, +rx: List<&2, Lw.NameEntry>, +y: Lw.NameEntry, +ry: List<&2, Lw.NameEntry>,
  p: {Eng.Engine.lab_eq(x, y) == True{} : Bool} & {Eng.Engine.labs_eq(rx, ry) == True{} : Bool},
  ih: {Eng.Engine.labs_eq(rx, ry) == True{} : Bool} -> {rx == ry : List<&2, Lw.NameEntry>}
) -> {Con{x, rx} == Con{y, ry} : List<&2, Lw.NameEntry>}:
  (hx, hr) = p
  %Equal.sym(Lw.NameEntry, x, y, EPr.lab_eq_sound(x, y, hx)) : {Con{_, rx} == Con{y, ry} : List<&2, Lw.NameEntry>}
  Equal.cong(List<&2, Lw.NameEntry>, List<&2, Lw.NameEntry>, r => Con{y, r}, rx, ry, ih(hr))

def EPr.labs_eq_sound(xs: List<&2, Lw.NameEntry>, ys: List<&2, Lw.NameEntry>, h: {Eng.Engine.labs_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Lw.NameEntry>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} Con{y, ry}: EPr.ft({Nil{} == Con{y, ry} : List<&2, Lw.NameEntry>}, h)
    case Con{x, rx} Nil{}: EPr.ft({Con{x, rx} == Nil{} : List<&2, Lw.NameEntry>}, h)
    case Con{+x, +rx} Con{+y, +ry}:
      EPr.labs_eq_sound.cons(x, rx, y, ry,
        EPr.and_split(Eng.Engine.lab_eq(x, y), Eng.Engine.labs_eq(rx, ry), h),
        hr => EPr.labs_eq_sound(rx, ry, hr))

# ==============================================================================
# 2. Early Cutoff & Clean Unit Reuse
# ==============================================================================

def EPr.apply_delta_early_cutoff(
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +next_id: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  +id: U32, +d: Bk.Def,
  +c_id: U32, +c_nm: List<&2, Word(8n)>,
  +opt: Bk.Term, +st: Inc.FuelStatus, +used: U32,
  +rs: List<&2, List<&2, Word(8n)>>, +orig: Inc.Origin, +unit: Maybe<&2, BkEnd.CompiledUnit>, +dirty: Bool,
  hfind: {Eng.Engine.find_id(ids, defs, Inc.Def.name(d)) == Some{id} : Maybe<&2, U32>},
  hget: {Tr.Trie.get(Eng.CachedDef, id, defs) ==
         Some{Eng.CachedDef{c_id, c_nm, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), d, opt, st, used, rs, orig, unit, dirty}} : Maybe<&2, Eng.CachedDef>}
) ->
  {Eng.Engine.apply_delta(Eng.EngineState{defs, ids, next_id, rev, csigs, clabs}, Inc.DefDelta.upsert{d})
    == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}:
  %Equal.sym(Maybe<&2, U32>, Eng.Engine.find_id(ids, defs, Inc.Def.name(d)), Some{id}, hfind) :
    {Eng.Engine.upsert.found(_, d, Inc.Def.name(d), Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), defs, ids, next_id, rev, csigs, clabs)
      == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}
  %Equal.sym(Maybe<&2, Eng.CachedDef>, Tr.Trie.get(Eng.CachedDef, id, defs),
    Some{Eng.CachedDef{c_id, c_nm, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), d, opt, st, used, rs, orig, unit, dirty}}, hget) :
    {Eng.Engine.upsert.check(_, id, d, Inc.Def.name(d), Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), defs, ids, next_id, rev, csigs, clabs)
      == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}
  %Equal.sym(Cmp, Word.cmp(64n, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_iface(d)), EQ{},
    EPr.word_cmp_refl(64n, Eng.Engine.hash_def_iface(d))) :
    {Eng.Engine.upsert.existing(
      Bool.and(Bool.and(Cmp.is_eq(_), Eng.Engine.w64_eq(Eng.Engine.hash_def_body(d), Eng.Engine.hash_def_body(d))), Eng.Engine.def_eq(d, d)),
      id, d, Inc.Def.name(d), defs, ids, next_id, rev, csigs, clabs)
      == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}
  %Equal.sym(Cmp, Word.cmp(64n, Eng.Engine.hash_def_body(d), Eng.Engine.hash_def_body(d)), EQ{},
    EPr.word_cmp_refl(64n, Eng.Engine.hash_def_body(d))) :
    {Eng.Engine.upsert.existing(
      Bool.and(Cmp.is_eq(_), Eng.Engine.def_eq(d, d)),
      id, d, Inc.Def.name(d), defs, ids, next_id, rev, csigs, clabs)
      == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}
  %Equal.sym(Bool, Eng.Engine.def_eq(d, d), True{}, EPr.def_eq_refl(d)) :
    {Eng.Engine.upsert.existing(_, id, d, Inc.Def.name(d), defs, ids, next_id, rev, csigs, clabs)
      == Eng.EngineState{defs, ids, next_id, rev, csigs, clabs} : Eng.EngineState}
  {==}

def EPr.clean_unit_reused(
  +id: U32,
  +nm: List<&2, Word(8n)>,
  +ih: Word(64n),
  +bh: Word(64n),
  rd: Bk.Def,
  +os: Bk.Term,
  +st: Inc.FuelStatus,
  +sp: U32,
  +rs: List<&2, List<&2, Word(8n)>>,
  +orig: Inc.Origin,
  +unit: BkEnd.CompiledUnit,
  +sigs: List<&2, Lw.DefSig>,
  +labs: List<&2, Lw.NameEntry>
) ->
  {Eng.Engine.sync_unit.one(
      True{},
      Eng.CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, Some{unit}, False{}},
      sigs, labs)
    == Eng.CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, Some{unit}, False{}} : Eng.CachedDef}:
  match rd:
    case Bk.Def{_, _, _, _}:
      {==}

# ==============================================================================
# 3. Delta-Equivalence: Incremental `sync_units` == From-Scratch Lowering
# ==============================================================================

type EPr.Pair<A: Data, B: Data> is Data:
  EPr.Pair.mk{fst: A, snd: B}

# Cache validity for one CachedDef against global (sigs, labs):
# any clean entry with a cached CompiledUnit matches `Lower.def_to_unit` exactly.
def EPr.CachedValid(sigs: List<&2, Lw.DefSig>, labs: List<&2, Lw.NameEntry>, c: Eng.CachedDef) -> Data:
  match c:
    case Eng.CachedDef{id, _, _, bh, Bk.Def{k, T, _, o}, os, _, _, _, _, Some{u}, False{}}:
      {Some{u} == Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id) : Maybe<&2, BkEnd.CompiledUnit>}
    case _:
      Unit

def EPr.MaybeValid(sigs: List<&2, Lw.DefSig>, labs: List<&2, Lw.NameEntry>, m: Maybe<&2, Eng.CachedDef>) -> Data:
  match m:
    case None{}: Unit
    case Some{c}: EPr.CachedValid(sigs, labs, c)

def EPr.TrieValid(+sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>, defs: Tr.Trie<Eng.CachedDef>) -> Data:
  match defs:
    case Tr.Trie.empty{}: Unit
    case Tr.Trie.leaf{c}: EPr.CachedValid(sigs, labs, c)
    case Tr.Trie.node{lo, hi}:
      EPr.Pair<EPr.TrieValid(sigs, labs, lo), EPr.TrieValid(sigs, labs, hi)>

def EPr.UnitsValid(st: Eng.EngineState) -> Data:
  match st:
    case Eng.EngineState{defs, _, _, _, csigs, clabs}:
      EPr.TrieValid(csigs, clabs, defs)

def EPr.trie_get_valid_w(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  n: Nat, w: Word(n), defs: Tr.Trie<Eng.CachedDef>,
  hv: EPr.TrieValid(sigs, labs, defs)
) -> EPr.MaybeValid(sigs, labs, Tr.Trie.get_w(Eng.CachedDef, n, w, defs)):
  match n w defs:
    case _ _ Tr.Trie.empty{}: Unit{}
    case 0n WNil{} Tr.Trie.leaf{c}: hv
    case 0n WNil{} Tr.Trie.node{_, _}: Unit{}
    case 1n+_ WCon{_, _} Tr.Trie.leaf{_}: Unit{}
    case 1n+p WCon{False{}, rest} Tr.Trie.node{lo, hi}:
      match hv:
        case EPr.Pair.mk{hlo, _}: EPr.trie_get_valid_w(sigs, labs, p, rest, lo, hlo)
    case 1n+p WCon{True{}, rest} Tr.Trie.node{lo, hi}:
      match hv:
        case EPr.Pair.mk{_, hhi}: EPr.trie_get_valid_w(sigs, labs, p, rest, hi, hhi)

def EPr.trie_get_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  k: U32, defs: Tr.Trie<Eng.CachedDef>,
  hv: EPr.TrieValid(sigs, labs, defs)
) -> EPr.MaybeValid(sigs, labs, Tr.Trie.get(Eng.CachedDef, k, defs)):
  match k:
    case U32{w}: EPr.trie_get_valid_w(sigs, labs, 32n, w, defs, hv)

def EPr.trie_set_valid_w(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  n: Nat, w: Word(n), +c: Eng.CachedDef, defs: Tr.Trie<Eng.CachedDef>,
  hc: EPr.CachedValid(sigs, labs, c),
  hv: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Tr.Trie.set_w(Eng.CachedDef, n, w, c, defs)):
  match n w:
    case 0n WNil{}:
      hc
    case 1n+p WCon{False{}, rest}:
      match defs:
        case Tr.Trie.node{lo, hi}:
          match hv:
            case EPr.Pair.mk{hlo, hhi}:
              EPr.Pair.mk{EPr.trie_set_valid_w(sigs, labs, p, rest, c, lo, hc, hlo), hhi}
        case Tr.Trie.empty{}:
          EPr.Pair.mk{EPr.trie_set_valid_w(sigs, labs, p, rest, c, Tr.Trie.empty{}, hc, Unit{}), Unit{}}
        case Tr.Trie.leaf{_}:
          EPr.Pair.mk{EPr.trie_set_valid_w(sigs, labs, p, rest, c, Tr.Trie.empty{}, hc, Unit{}), Unit{}}
    case 1n+p WCon{True{}, rest}:
      match defs:
        case Tr.Trie.node{lo, hi}:
          match hv:
            case EPr.Pair.mk{hlo, hhi}:
              EPr.Pair.mk{hlo, EPr.trie_set_valid_w(sigs, labs, p, rest, c, hi, hc, hhi)}
        case Tr.Trie.empty{}:
          EPr.Pair.mk{Unit{}, EPr.trie_set_valid_w(sigs, labs, p, rest, c, Tr.Trie.empty{}, hc, Unit{})}
        case Tr.Trie.leaf{_}:
          EPr.Pair.mk{Unit{}, EPr.trie_set_valid_w(sigs, labs, p, rest, c, Tr.Trie.empty{}, hc, Unit{})}

def EPr.trie_set_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  id: U32, +c: Eng.CachedDef, +defs: Tr.Trie<Eng.CachedDef>,
  hc: EPr.CachedValid(sigs, labs, c),
  hd: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Tr.Trie.set(Eng.CachedDef, id, c, defs)):
  match id:
    case U32{w}: EPr.trie_set_valid_w(sigs, labs, 32n, w, c, defs, hc, hd)

def EPr.trie_node_prune_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  lo: Tr.Trie<Eng.CachedDef>, hi: Tr.Trie<Eng.CachedDef>,
  hlo: EPr.TrieValid(sigs, labs, lo), hhi: EPr.TrieValid(sigs, labs, hi)
) -> EPr.TrieValid(sigs, labs, Tr.Trie.node_prune(Eng.CachedDef, lo, hi)):
  match lo hi:
    case Tr.Trie.empty{} Tr.Trie.empty{}: Unit{}
    case Tr.Trie.empty{} Tr.Trie.leaf{_}: EPr.Pair.mk{hlo, hhi}
    case Tr.Trie.empty{} Tr.Trie.node{_, _}: EPr.Pair.mk{hlo, hhi}
    case Tr.Trie.leaf{_} _: EPr.Pair.mk{hlo, hhi}
    case Tr.Trie.node{_, _} _: EPr.Pair.mk{hlo, hhi}

def EPr.trie_del_valid_w(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  n: Nat, w: Word(n), defs: Tr.Trie<Eng.CachedDef>,
  hv: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Tr.Trie.del_w(Eng.CachedDef, n, w, defs)):
  match n w defs:
    case _ _ Tr.Trie.empty{}: Unit{}
    case 0n WNil{} Tr.Trie.leaf{_}: Unit{}
    case 0n WNil{} Tr.Trie.node{_, _}: Unit{}
    case 1n+_ WCon{_, _} Tr.Trie.leaf{_}: Unit{}
    case 1n+(+p) WCon{False{}, +rest} Tr.Trie.node{+lo, +hi}:
      match hv:
        case EPr.Pair.mk{hlo, hhi}:
          EPr.trie_node_prune_valid(sigs, labs,
            Tr.Trie.del_w(Eng.CachedDef, p, rest, lo), hi,
            EPr.trie_del_valid_w(sigs, labs, p, rest, lo, hlo), hhi)
    case 1n+(+p) WCon{True{}, +rest} Tr.Trie.node{+lo, +hi}:
      match hv:
        case EPr.Pair.mk{hlo, hhi}:
          EPr.trie_node_prune_valid(sigs, labs,
            lo, Tr.Trie.del_w(Eng.CachedDef, p, rest, hi),
            hlo, EPr.trie_del_valid_w(sigs, labs, p, rest, hi, hhi))

def EPr.trie_del_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  id: U32, +defs: Tr.Trie<Eng.CachedDef>,
  hd: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Tr.Trie.del(Eng.CachedDef, id, defs)):
  match id:
    case U32{w}: EPr.trie_del_valid_w(sigs, labs, 32n, w, defs, hd)

def EPr.make_cached_valid(+sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>, +id: U32, d: Bk.Def) ->
  EPr.CachedValid(sigs, labs, Eng.Engine.make_cached(id, d)):
  match d:
    case Bk.Def{_, _, _, _}:
      Unit{}

def EPr.mark_dirty_valid(
  hit: Bool, +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>, c: Eng.CachedDef,
  hc: EPr.CachedValid(sigs, labs, c)
) -> EPr.CachedValid(sigs, labs, Eng.Engine.mark_dirty.one(hit, c)):
  match hit c:
    case False{} _: hc
    case True{} Eng.CachedDef{_, _, _, _, rd, _, _, _, _, _, _, _}:
      match rd:
        case Bk.Def{_, _, _, _}: Unit{}

def EPr.invalidate_one_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  +changed: List<&2, Word(8n)>, +id: U32, +defs: Tr.Trie<Eng.CachedDef>,
  m: Maybe<&2, Eng.CachedDef>, hm: {Tr.Trie.get(Eng.CachedDef, id, defs) == m : Maybe<&2, Eng.CachedDef>},
  +hd: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Eng.Engine.invalidate.one(changed, id, defs, m)):
  match m:
    case None{}: hd
    case Some{Eng.CachedDef{+cid, +nm, +ih, +bh, +rd, +os, +st, +sp, +rs, +orig, +u, +dr}}:
      +c0 = {Eng.CachedDef{cid, nm, ih, bh, rd, os, st, sp, rs, orig, u, dr} : Eng.CachedDef}
      +c1 = Eng.Engine.mark_dirty.one(Opt.Opt.has_name(rs, changed), c0)
      hc0 : EPr.CachedValid(sigs, labs, c0) =
        (%hm : EPr.MaybeValid(sigs, labs, _); EPr.trie_get_valid(sigs, labs, id, defs, hd))
      EPr.trie_set_valid(sigs, labs, id, c1, defs,
        EPr.mark_dirty_valid(Opt.Opt.has_name(rs, changed), sigs, labs, c0, hc0), hd)

def EPr.invalidate_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  ids: List<&2, U32>, +changed: List<&2, Word(8n)>, +defs: Tr.Trie<Eng.CachedDef>,
  +hd: EPr.TrieValid(sigs, labs, defs)
) -> EPr.TrieValid(sigs, labs, Eng.Engine.invalidate(ids, changed, defs)):
  match ids:
    case Nil{}: hd
    case Con{+id, rest}:
      EPr.invalidate_valid(sigs, labs, rest, changed,
        Eng.Engine.invalidate.one(changed, id, defs, Tr.Trie.get(Eng.CachedDef, id, defs)),
        EPr.invalidate_one_valid(sigs, labs, changed, id, defs,
          Tr.Trie.get(Eng.CachedDef, id, defs), {==}, hd))

def EPr.empty_valid() -> EPr.UnitsValid(Eng.Engine.empty()):
  Unit{}

def EPr.upsert_existing_valid(
  same: Bool, +id: U32, +d: Bk.Def, +k: List<&2, Word(8n)>,
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +nid: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  hd: EPr.TrieValid(csigs, clabs, defs)
) -> EPr.UnitsValid(Eng.Engine.upsert.existing(same, id, d, k, defs, ids, nid, rev, csigs, clabs)):
  match same:
    case True{}: hd
    case False{}:
      EPr.invalidate_valid(csigs, clabs, ids, k,
        Tr.Trie.set(Eng.CachedDef, id, Eng.Engine.make_cached(id, d), defs),
        EPr.trie_set_valid(csigs, clabs, id, Eng.Engine.make_cached(id, d), defs,
          EPr.make_cached_valid(csigs, clabs, id, d), hd))

def EPr.upsert_check_valid(
  prev: Maybe<&2, Eng.CachedDef>, +id: U32, +d: Bk.Def, +k: List<&2, Word(8n)>,
  +ih: Word(64n), +bh: Word(64n), +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>,
  +nid: U32, +rev: U32, +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  hd: EPr.TrieValid(csigs, clabs, defs)
) -> EPr.UnitsValid(Eng.Engine.upsert.check(prev, id, d, k, ih, bh, defs, ids, nid, rev, csigs, clabs)):
  match prev:
    case None{}:
      EPr.upsert_existing_valid(False{}, id, d, k, defs, ids, nid, rev, csigs, clabs, hd)
    case Some{Eng.CachedDef{_, _, pih, pbh, prd, _, _, _, _, _, _, _}}:
      EPr.upsert_existing_valid(
        Eng.Engine.w64_eq(pih, ih) && Eng.Engine.w64_eq(pbh, bh) && Eng.Engine.def_eq(prd, d),
        id, d, k, defs, ids, nid, rev, csigs, clabs, hd)

def EPr.upsert_found_valid(
  mid: Maybe<&2, U32>, +d: Bk.Def, +k: List<&2, Word(8n)>,
  +ih: Word(64n), +bh: Word(64n), +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>,
  +nid: U32, +rev: U32, +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  hd: EPr.TrieValid(csigs, clabs, defs)
) -> EPr.UnitsValid(Eng.Engine.upsert.found(mid, d, k, ih, bh, defs, ids, nid, rev, csigs, clabs)):
  match mid:
    case None{}:
      EPr.invalidate_valid(csigs, clabs, ids, k,
        Tr.Trie.set(Eng.CachedDef, nid, Eng.Engine.make_cached(nid, d), defs),
        EPr.trie_set_valid(csigs, clabs, nid, Eng.Engine.make_cached(nid, d), defs,
          EPr.make_cached_valid(csigs, clabs, nid, d), hd))
    case Some{+id}:
      EPr.upsert_check_valid(Tr.Trie.get(Eng.CachedDef, id, defs), id, d, k, ih, bh, defs, ids, nid, rev, csigs, clabs, hd)

def EPr.remove_found_valid(
  mid: Maybe<&2, U32>, +k: List<&2, Word(8n)>,
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +nid: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  hd: EPr.TrieValid(csigs, clabs, defs)
) -> EPr.UnitsValid(Eng.Engine.remove.found(mid, k, defs, ids, nid, rev, csigs, clabs)):
  match mid:
    case None{}: hd
    case Some{+id}:
      EPr.invalidate_valid(csigs, clabs, Eng.Engine.remove_id(ids, id), k,
        Tr.Trie.del(Eng.CachedDef, id, defs),
        EPr.trie_del_valid(csigs, clabs, id, defs, hd))

# Every DefDelta preserves `EPr.UnitsValid`.
def EPr.apply_delta_valid(
  st: Eng.EngineState, delta: Inc.DefDelta, hv: EPr.UnitsValid(st)
) -> EPr.UnitsValid(Eng.Engine.apply_delta(st, delta)):
  match st delta:
    case Eng.EngineState{+defs, +ids, nid, rev, csigs, clabs} Inc.DefDelta.upsert{+d}:
      EPr.upsert_found_valid(
        Eng.Engine.find_id(ids, defs, Inc.Def.name(d)), d, Inc.Def.name(d),
        Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), defs, ids, nid, rev, csigs, clabs, hv)
    case Eng.EngineState{+defs, +ids, nid, rev, csigs, clabs} Inc.DefDelta.remove{+k}:
      EPr.remove_found_valid(
        Eng.Engine.find_id(ids, defs, k), k, defs, ids, nid, rev, csigs, clabs, hv)

# Any list of DefDeltas preserves `EPr.UnitsValid`.
def EPr.apply_deltas_valid(
  deltas: List<&2, Inc.DefDelta>, +st: Eng.EngineState, hv: EPr.UnitsValid(st)
) -> EPr.UnitsValid(Eng.Engine.apply_deltas(st, deltas)):
  match deltas:
    case Nil{}: hv
    case Con{+delta, rest}:
      EPr.apply_deltas_valid(rest, Eng.Engine.apply_delta(st, delta), EPr.apply_delta_valid(st, delta, hv))

# Single-entry equivalence: when `tables_ok == True` and `c` is `CachedValid(sigs, labs, c)`,
# incremental `sync_unit.one` equals from-scratch `relower_def` bit-for-bit!
def EPr.sync_unit_one_eq_relower(
  tables_ok: Bool, +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  c: Eng.CachedDef, hc: EPr.CachedValid(sigs, labs, c)
) -> {Eng.Engine.sync_unit.one(tables_ok, c, sigs, labs) == Eng.Engine.relower_def(c, sigs, labs) : Eng.CachedDef}:
  match tables_ok c:
    case False{} _: {==}
    case True{} Eng.CachedDef{id, nm, ih, bh, rd, os, st, sp, rs, orig, u, True{}}:
      {==}
    case True{} Eng.CachedDef{id, nm, ih, bh, Bk.Def{k, T, rv, o}, os, st, sp, rs, orig, None{}, False{}}:
      {==}
    case True{} Eng.CachedDef{+id, nm, ih, +bh, Bk.Def{+k, +T, rv, +o}, +os, st, sp, rs, orig, Some{+unit}, False{}}:
      %Equal.sym(Maybe<&2, BkEnd.CompiledUnit>,
        Some{unit}, Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id), hc) :
        {Eng.CachedDef{id, nm, ih, bh, Bk.Def{k, T, rv, o}, os, st, sp, rs, orig, _, False{}} ==
         Eng.CachedDef{id, nm, ih, bh, Bk.Def{k, T, rv, o}, os, st, sp, rs, orig,
           Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id), False{}} : Eng.CachedDef}
      {==}

def EPr.relower_def_valid.mu(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  +id: U32, +nm: List<&2, Word(8n)>, +ih: Word(64n), +bh: Word(64n),
  +k: List<&2, Word(8n)>, +T: Bk.Term, +rv: Bk.Term, +o: Bool, +os: Bk.Term,
  +st: Inc.FuelStatus, +sp: U32, +rs: List<&2, List<&2, Word(8n)>>, +orig: Inc.Origin,
  mu: Maybe<&2, BkEnd.CompiledUnit>,
  hmu: {Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id) == mu : Maybe<&2, BkEnd.CompiledUnit>}
) -> EPr.CachedValid(sigs, labs, Eng.CachedDef{id, nm, ih, bh, Bk.Def{k, T, rv, o}, os, st, sp, rs, orig, mu, False{}}):
  match mu:
    case None{}: Unit{}
    case Some{u}: Equal.sym(Maybe<&2, BkEnd.CompiledUnit>, Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id), Some{u}, hmu)

def EPr.relower_def_valid(
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>, c: Eng.CachedDef
) -> EPr.CachedValid(sigs, labs, Eng.Engine.relower_def(c, sigs, labs)):
  match c:
    case Eng.CachedDef{+id, +nm, +ih, +bh, Bk.Def{+k, +T, +rv, +o}, +os, +st, +sp, +rs, +orig, _, _}:
      EPr.relower_def_valid.mu(sigs, labs, id, nm, ih, bh, k, T, rv, o, os, st, sp, rs, orig,
        Lw.Lower.def_to_unit(sigs, labs, Bk.Def{k, T, os, o}, id, bh, id), {==})

# Reference from-scratch unit lowering for a book state (no cached reuse: `tables_ok = False`).
def EPr.sync_units_scratch(+st: Eng.EngineState) -> Eng.EngineUnitsOut:
  match st:
    case Eng.EngineState{defs, +ids, nid, rev, _, _}:
      +ds = Eng.Engine.collect_defs.go(ids, defs)
      +sigs = Lw.Lower.collect_sigs(ds)
      +labs = Lw.Lower.build_labs(ds)
      Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})

def EPr.out_units(o: Eng.EngineUnitsOut) -> List<&2, BkEnd.CompiledUnit>:
  match o:
    case Eng.EngineUnitsOut{_, us, _, _}: us

def EPr.out_state(o: Eng.EngineUnitsOut) -> Eng.EngineState:
  match o:
    case Eng.EngineUnitsOut{st, _, _, _}: st

def EPr.SyncGoGoal(
  +ids: List<&2, U32>, +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  +defs: Tr.Trie<Eng.CachedDef>, +all_ids: List<&2, U32>, +nid: U32, +rev: U32,
  +us: List<&2, BkEnd.CompiledUnit>, +rc1: U32, +ru1: U32, +rc2: U32, +ru2: U32
) -> Type:
  {EPr.out_units(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1})) ==
   EPr.out_units(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc2, ru2})) : List<&2, BkEnd.CompiledUnit>} &
  {EPr.out_state(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1})) ==
   EPr.out_state(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc2, ru2})) : Eng.EngineState} &
  EPr.UnitsValid(EPr.out_state(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1})))

def EPr.sync_go_eq_scratch.step(
  +id: U32, +rest: List<&2, U32>,
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  +defs: Tr.Trie<Eng.CachedDef>, +all_ids: List<&2, U32>, +nid: U32, +rev: U32,
  +us: List<&2, BkEnd.CompiledUnit>, +rc1: U32, +ru1: U32, +rc2: U32, +ru2: U32,
  m: Maybe<&2, Eng.CachedDef>, hm_eq: {Tr.Trie.get(Eng.CachedDef, id, defs) == m : Maybe<&2, Eng.CachedDef>},
  +hv: EPr.TrieValid(sigs, labs, defs),
  ih: @+defs2: Tr.Trie<Eng.CachedDef> -> @+us2: List<&2, BkEnd.CompiledUnit> -> @+rc1b: U32 -> @+ru1b: U32 -> @+rc2b: U32 -> @+ru2b: U32 ->
    EPr.TrieValid(sigs, labs, defs2) -> EPr.SyncGoGoal(rest, sigs, labs, defs2, all_ids, nid, rev, us2, rc1b, ru1b, rc2b, ru2b)
) ->
  {EPr.out_units(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
      Eng.Engine.sync_units.step(True{}, id, m, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1}))) ==
   EPr.out_units(Eng.Engine.sync_units.go(False{}, rest, sigs, labs,
      Eng.Engine.sync_units.step(False{}, id, m, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc2, ru2}))) : List<&2, BkEnd.CompiledUnit>} &
  {EPr.out_state(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
      Eng.Engine.sync_units.step(True{}, id, m, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1}))) ==
   EPr.out_state(Eng.Engine.sync_units.go(False{}, rest, sigs, labs,
      Eng.Engine.sync_units.step(False{}, id, m, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc2, ru2}))) : Eng.EngineState} &
  EPr.UnitsValid(EPr.out_state(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
      Eng.Engine.sync_units.step(True{}, id, m, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, all_ids, nid, rev, sigs, labs}, us, rc1, ru1})))):
  match m:
    case None{}:
      ih(defs, us, rc1, ru1, rc2, ru2, hv)
    case Some{+c}:
      +c_scr = Eng.Engine.relower_def(c, sigs, labs)
      +defs2 = Tr.Trie.set(Eng.CachedDef, id, c_scr, defs)
      +us2 = Eng.Engine.cons_maybe_unit(Eng.Engine.cached_unit(c_scr), us)
      +was1 = Eng.Engine.is_clean_with_unit(True{}, c)
      +rc1b = Bool.pick(U32, was1, rc1, U32.add(rc1, 1))
      +ru1b = Bool.pick(U32, was1, U32.add(ru1, 1), ru1)
      +rc2b = U32.add(rc2, 1)
      hc_val : EPr.CachedValid(sigs, labs, c) = (%hm_eq : EPr.MaybeValid(sigs, labs, _); EPr.trie_get_valid(sigs, labs, id, defs, hv))
      hc2 = EPr.sync_unit_one_eq_relower(True{}, sigs, labs, c, hc_val)
      hv2 = EPr.trie_set_valid(sigs, labs, id, c_scr, defs, EPr.relower_def_valid(sigs, labs, c), hv)
      %Equal.sym(Eng.CachedDef, Eng.Engine.sync_unit.one(True{}, c, sigs, labs), c_scr, hc2) :
        {EPr.out_units(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
            Eng.EngineUnitsOut{Eng.EngineState{Tr.Trie.set(Eng.CachedDef, id, _, defs), all_ids, nid, rev, sigs, labs},
              Eng.Engine.cons_maybe_unit(Eng.Engine.cached_unit(_), us), rc1b, ru1b})) ==
         EPr.out_units(Eng.Engine.sync_units.go(False{}, rest, sigs, labs,
            Eng.EngineUnitsOut{Eng.EngineState{defs2, all_ids, nid, rev, sigs, labs}, us2, rc2b, ru2})) : List<&2, BkEnd.CompiledUnit>} &
        {EPr.out_state(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
            Eng.EngineUnitsOut{Eng.EngineState{Tr.Trie.set(Eng.CachedDef, id, _, defs), all_ids, nid, rev, sigs, labs},
              Eng.Engine.cons_maybe_unit(Eng.Engine.cached_unit(_), us), rc1b, ru1b})) ==
         EPr.out_state(Eng.Engine.sync_units.go(False{}, rest, sigs, labs,
            Eng.EngineUnitsOut{Eng.EngineState{defs2, all_ids, nid, rev, sigs, labs}, us2, rc2b, ru2})) : Eng.EngineState} &
        EPr.UnitsValid(EPr.out_state(Eng.Engine.sync_units.go(True{}, rest, sigs, labs,
            Eng.EngineUnitsOut{Eng.EngineState{Tr.Trie.set(Eng.CachedDef, id, _, defs), all_ids, nid, rev, sigs, labs},
              Eng.Engine.cons_maybe_unit(Eng.Engine.cached_unit(_), us), rc1b, ru1b})))
      ih(defs2, us2, rc1b, ru1b, rc2b, ru2, hv2)

# Loop invariant: running `sync_units.go(True, ...)` under `TrieValid(sigs, labs, defs)`
# produces the exact same `(defs, units)` as `sync_units.go(False, ...)` AND preserves `TrieValid`!
def EPr.sync_go_eq_scratch(
  ids: List<&2, U32>,
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  +defs: Tr.Trie<Eng.CachedDef>, +all_ids: List<&2, U32>, +nid: U32, +rev: U32,
  +us: List<&2, BkEnd.CompiledUnit>, +rc1: U32, +ru1: U32, +rc2: U32, +ru2: U32,
  hv: EPr.TrieValid(sigs, labs, defs)
) -> EPr.SyncGoGoal(ids, sigs, labs, defs, all_ids, nid, rev, us, rc1, ru1, rc2, ru2):
  match ids:
    case Nil{}:
      ({==}, ({==}, hv))
    case Con{+id, +rest}:
      EPr.sync_go_eq_scratch.step(id, rest, sigs, labs, defs, all_ids, nid, rev, us, rc1, ru1, rc2, ru2,
        Tr.Trie.get(Eng.CachedDef, id, defs), {==}, hv,
        +defs2 => +us2 => +rc1b => +ru1b => +rc2b => +ru2b => hv2 =>
          EPr.sync_go_eq_scratch(rest, sigs, labs, defs2, all_ids, nid, rev, us2, rc1b, ru1b, rc2b, ru2b, hv2))

def EPr.drop_valid(-A: Type, -B: Type, -C: Type, p: A & (B & C)) -> A & B:
  (a, bc) = p
  (b, _) = bc
  (a, b)

def EPr.fst(-A: Type, -B: Type, p: A & B) -> A:
  (a, _) = p
  a

def EPr.sync_units_eq_from_scratch.true(
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +nid: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  hv: EPr.TrieValid(csigs, clabs, defs),
  p: {Eng.Engine.sigs_eq(csigs, sigs) == True{} : Bool} & {Eng.Engine.labs_eq(clabs, labs) == True{} : Bool}
) ->
  {EPr.out_units(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
   EPr.out_units(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : List<&2, BkEnd.CompiledUnit>} &
  {EPr.out_state(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
   EPr.out_state(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : Eng.EngineState}:
  (hs0, hl0) = p
  hv_new : EPr.TrieValid(sigs, labs, defs) =
    (%EPr.sigs_eq_sound(csigs, sigs, hs0) : EPr.TrieValid(_, labs, defs);
     %EPr.labs_eq_sound(clabs, labs, hl0) : EPr.TrieValid(csigs, _, defs);
     hv)
  EPr.drop_valid(
    {EPr.out_units(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
     EPr.out_units(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : List<&2, BkEnd.CompiledUnit>},
    {EPr.out_state(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
     EPr.out_state(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : Eng.EngineState},
    EPr.UnitsValid(EPr.out_state(Eng.Engine.sync_units.go(True{}, ids, sigs, labs,
        Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0}))),
    EPr.sync_go_eq_scratch(ids, sigs, labs, defs, ids, nid, rev, [], 0, 0, 0, 0, hv_new))

def EPr.sync_units_eq_from_scratch.of(
  tok: Bool,
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +nid: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  +sigs: List<&2, Lw.DefSig>, +labs: List<&2, Lw.NameEntry>,
  hv: EPr.TrieValid(csigs, clabs, defs),
  htok: {Bool.and(Eng.Engine.sigs_eq(csigs, sigs), Eng.Engine.labs_eq(clabs, labs)) == tok : Bool}
) ->
  {EPr.out_units(Eng.Engine.sync_units.go(tok, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
   EPr.out_units(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : List<&2, BkEnd.CompiledUnit>} &
  {EPr.out_state(Eng.Engine.sync_units.go(tok, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) ==
   EPr.out_state(Eng.Engine.sync_units.go(False{}, ids, sigs, labs,
      Eng.EngineUnitsOut{Eng.EngineState{defs, ids, nid, rev, sigs, labs}, [], 0, 0})) : Eng.EngineState}:
  match tok:
    case False{}:
      ({==}, {==})
    case True{}:
      EPr.sync_units_eq_from_scratch.true(defs, ids, nid, rev, csigs, clabs, sigs, labs, hv,
        EPr.and_split(Eng.Engine.sigs_eq(csigs, sigs), Eng.Engine.labs_eq(clabs, labs), htok))

# Main Delta-Equivalence Theorem 1:
# For ANY valid EngineState `st`, incremental `Engine.sync_units(st)` produces
# the EXACT bit-for-bit same `CompiledUnit`s (and updated `EngineState`) as
# lowering every def from scratch with zero caching!
def EPr.sync_units_eq_from_scratch(st: Eng.EngineState, hv: EPr.UnitsValid(st)) ->
  {EPr.out_units(Eng.Engine.sync_units(st)) == EPr.out_units(EPr.sync_units_scratch(st)) : List<&2, BkEnd.CompiledUnit>} &
  {EPr.out_state(Eng.Engine.sync_units(st)) == EPr.out_state(EPr.sync_units_scratch(st)) : Eng.EngineState}:
  match st:
    case Eng.EngineState{+defs, +ids, nid, rev, +csigs, +clabs}:
      +ds = Eng.Engine.collect_defs.go(ids, defs)
      +sigs = Lw.Lower.collect_sigs(ds)
      +labs = Lw.Lower.build_labs(ds)
      EPr.sync_units_eq_from_scratch.of(
        Eng.Engine.sigs_eq(csigs, sigs) && Eng.Engine.labs_eq(clabs, labs),
        defs, ids, nid, rev, csigs, clabs, sigs, labs, hv, {==})

# Main Delta-Equivalence Theorem 2:
# Starting from `Engine.empty()` and applying ANY arbitrary sequence of `DefDelta`s,
# incremental `Engine.sync_units` produces the EXACT bit-for-bit same `CompiledUnit`s
# as lowering the resulting book from scratch!
def EPr.apply_deltas_sync_eq_from_scratch(+deltas: List<&2, Inc.DefDelta>) ->
  {EPr.out_units(Eng.Engine.sync_units(Eng.Engine.apply_deltas(Eng.Engine.empty(), deltas))) ==
   EPr.out_units(EPr.sync_units_scratch(Eng.Engine.apply_deltas(Eng.Engine.empty(), deltas))) : List<&2, BkEnd.CompiledUnit>}:
  +st = Eng.Engine.apply_deltas(Eng.Engine.empty(), deltas)
  EPr.fst(
    {EPr.out_units(Eng.Engine.sync_units(st)) == EPr.out_units(EPr.sync_units_scratch(st)) : List<&2, BkEnd.CompiledUnit>},
    {EPr.out_state(Eng.Engine.sync_units(st)) == EPr.out_state(EPr.sync_units_scratch(st)) : Eng.EngineState},
    EPr.sync_units_eq_from_scratch(st, EPr.apply_deltas_valid(deltas, Eng.Engine.empty(), EPr.empty_valid())))
