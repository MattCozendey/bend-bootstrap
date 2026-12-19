import Base
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as T
import ../../Cir/simulation_start_memory.bend as B
import ../../Cir/simulation_write_frame.bend as F
import ../../Cir/module_round_trip.bend as M
import ../../Machine/image/impl.bend as I
import ../../need_big.bend as N
import ../Retrieval/spec.bend as R
import ./compare.bend as C
import ./mismatch.bend as D

def scratch(im: R.Epoch) -> U32:
  match im:
    case R.Epoch{_, _, _, s, _, _, _}: s

def temp(+im: R.Epoch, k: List<&2, Word(8n)>) -> W.Wasm.Bytes:
  W.Wasm.write.bytes(k, scratch(im), R.bytes(im))

def room(im: R.Epoch, k: List<&2, Word(8n)>, w: Nat) -> Data:
  N.Le(1n+Nat.add(List.length(&2, Word(8n), k), U32.to_nat(scratch(im))), w)

def before(+im: R.Epoch, k: List<&2, Word(8n)>, id: U32) -> Data:
  N.Le(Nat.add(List.length(&2, Word(8n), k), U32.to_nat(R.cell(im, 2, id))), U32.to_nat(scratch(im)))

def length(im: R.Epoch, k: List<&2, Word(8n)>, id: U32) -> Bool:
  U32.is_ne(R.cell(im, 3, id), U32.from_nat(List.length(&2, Word(8n), k)))

def hit(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32) -> Data:
  T.P2({length(im, k, id) == False{} : Bool}, T.P2(before(im, k, id),
    C.covered(List.length(&2, Word(8n), k), temp(im, k), scratch(im), R.cell(im, 2, id))))

def skip(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32) -> Data:
  Either<&2, &2, {length(im, k, id) == True{} : Bool}, T.P2(before(im, k, id),
    D.mismatch(List.length(&2, Word(8n), k), temp(im, k), scratch(im), R.cell(im, 2, id)))>

# A bounded path in the physical directory. Each successor is read at
# the previous handle in column 1. Exhaustion cannot stand for absence.
def path(n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +answer: U32) -> Data:
  match n:
    case 0n: Empty
    case 1n+t:
      Either<&2, &2,
        T.P2({id == 0 : U32}, {answer == 0 : U32}),
        T.P2({U32.is_eq(id, 0) == False{} : Bool},
          Either<&2, &2, T.P2({id == answer : U32}, hit(im, k, id)),
            T.P2(skip(im, k, id), path(t, im, k, R.cell(im, 1, id), answer))>)>

# The reference search compares complete spellings, in chain order.
def exact(n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32) -> Maybe<&2, U32>:
  match n:
    case 0n: None{}
    case 1n+t:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(id, 0), Some{0},
        Bool.pick(Maybe<&2, U32>, S.Name.is_eq(R.spelling(im, id), k),
          Some{id}, exact(t, im, k, R.cell(im, 1, id))))

def positive(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, fit: room(im, k, w), h: hit(im, k, id)) ->
  {R.spelling(im, id) == k : List<&2, Word(8n)>}:
  (len, (+safe, reads)) = h
  +n = List.length(&2, Word(8n), k)
  +a = U32.to_nat(R.cell(im, 2, id))
  +i = R.cell(im, 3, id)
  +p = scratch(im)
  +bounded = N.le_trans(n, Nat.add(n, a), U32.to_nat(p), N.le_add_r(n, a), safe)
  C.spelling(im, id, k, p, w, hw,
    Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U32.from_nat(n)), n,
      Equal.cong(U32, Nat, x => U32.to_nat(x), i, U32.from_nat(n), C.eq(i, U32.from_nat(n), len)),
      M.tofrom(n, p, bounded)), safe, fit, reads)

def equal_length(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, e: {R.spelling(im, id) == k : List<&2, Word(8n)>}) ->
  {U32.to_nat(R.cell(im, 3, id)) == List.length(&2, Word(8n), k) : Nat}:
  +n = U32.to_nat(R.cell(im, 3, id))
  +a = R.cell(im, 2, id)
  +m = R.bytes(im)
  %D.size(n, m, a) : {_ == List.length(&2, Word(8n), k) : Nat}
  %F.rb.read(n, m, a) : {List.length(&2, Word(8n), _) == List.length(&2, Word(8n), k) : Nat}
  Equal.cong(List<&2, Word(8n)>, Nat, xs => List.length(&2, Word(8n), xs), R.spelling(im, id), k, e)

def refute(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: room(im, k, w), h: skip(im, k, id), +e: {R.spelling(im, id) == k : List<&2, Word(8n)>}) -> Empty:
  match h:
    case Inl{ne}:
      +i = R.cell(im, 3, id)
      +n = List.length(&2, Word(8n), k)
      D.contradict(i, U32.from_nat(n), ne,
        (%equal_length(im, k, id, e) : {i == U32.from_nat(_) : U32};
         Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Z.from.to(i))))
    case Inr{pair}:
      (safe, bad) = pair
      +i = R.cell(im, 3, id)
      +n = List.length(&2, Word(8n), k)
      +m = R.bytes(im)
      +v = temp(im, k)
      +a = R.cell(im, 2, id)
      +p = scratch(im)
      D.different(n, v, p, a, bad,
        (%Equal.sym(List<&2, Word(8n)>, Q.RB(n, v, p), k, B.rb.wb(k, p, m, U32.to_nat(p), {==}, w, hw, fit)) :
           {_ == Q.RB(n, v, a) : List<&2, Word(8n)>}
         %Equal.sym(List<&2, Word(8n)>, Q.RB(n, v, a), Q.RB(n, m, a), C.intact(n, m, a, k, p, w, hw, safe, fit)) :
           {k == _ : List<&2, Word(8n)>}
         %equal_length(im, k, id, e) : {k == Q.RB(_, m, a) : List<&2, Word(8n)>}
         %F.rb.read(U32.to_nat(i), m, a) : {k == _ : List<&2, Word(8n)>}
         Equal.sym(List<&2, Word(8n)>, R.spelling(im, id), k, e)))

def negative(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: room(im, k, w), h: skip(im, k, id)) -> {S.Name.is_eq(R.spelling(im, id), k) == False{} : Bool}:
  +q = R.spelling(im, id)
  +test = S.Name.is_eq(q, k)
  I.st.tr.name.split(q, k, test, {==}, {test == False{} : Bool},
    e => _ => Empty.absurd({test == False{} : Bool}, refute(im, k, id, w, hw, fit, h, e)),
    _ => z => z)

def result(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32) -> Data:
  T.P2({exact(n, im, k, id) == Some{R.slot(im, k)} : Maybe<&2, U32>}, R.identity(im, k))

def resumed(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32,
  nz: {U32.is_eq(id, 0) == False{} : Bool}, ne: {S.Name.is_eq(R.spelling(im, id), k) == False{} : Bool},
  rest: result(n, im, k, R.cell(im, 1, id))) -> result(1n+n, im, k, id):
  (answer, owner) = rest
  +q = exact(n, im, k, R.cell(im, 1, id))
  +test = S.Name.is_eq(R.spelling(im, id), k)
  +r = R.slot(im, k)
  ((%Equal.sym(Bool, U32.is_eq(id, 0), False{}, nz) :
      {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, test, Some{id}, q)) == Some{r} : Maybe<&2, U32>}
    %Equal.sym(Bool, test, False{}, ne) :
      {Bool.pick(Maybe<&2, U32>, _, Some{id}, q) == Some{r} : Maybe<&2, U32>}
    answer), owner)

def finish(-A: Data, -B: Data, -C0: Data, pair: T.P2(A, C0), b: B) -> T.P2(A, T.P2(B, C0)):
  (a, c) = pair
  (a, (b, c))

def walk(+n: Nat, +im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: room(im, k, w), h: path(n, im, k, id, R.slot(im, k))) -> result(n, im, k, id):
  match n:
    case 0n: Empty.absurd(result(0n, im, k, id), h)
    case 1n++t:
      match h:
        case Inl{p}:
          (zero, +miss) = p
          +eq = I.img.u32.eq_of(id, 0, zero)
          +r = R.slot(im, k)
          +q = exact(t, im, k, R.cell(im, 1, id))
          +test = S.Name.is_eq(R.spelling(im, id), k)
          ((%Equal.sym(Bool, U32.is_eq(id, 0), True{}, eq) :
             {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, test, Some{id}, q)) == Some{r} : Maybe<&2, U32>}
            %Equal.sym(U32, r, 0, miss) : {Some{0} == Some{_} : Maybe<&2, U32>}
            {==}), Inl{miss})
        case Inr{p}:
          (nz, choice) = p
          match choice:
            case Inl{pair}:
              (+same, yes) = pair
              +e = positive(im, k, id, w, hw, fit, yes)
              +test = S.Name.is_eq(R.spelling(im, id), k)
              +q = exact(t, im, k, R.cell(im, 1, id))
              +r = R.slot(im, k)
              ((%Equal.sym(Bool, U32.is_eq(id, 0), False{}, nz) :
                 {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, test, Some{id}, q)) == Some{r} : Maybe<&2, U32>}
                %Equal.sym(Bool, test, True{}, I.st.tr.name.is_eq.true(R.spelling(im, id), k, e)) :
                 {Bool.pick(Maybe<&2, U32>, _, Some{id}, q) == Some{r} : Maybe<&2, U32>}
                %same : {Some{id} == Some{_} : Maybe<&2, U32>}
                {==}), Inr{(%same : {R.spelling(im, _) == k : List<&2, Word(8n)>}; e)})
            case Inr{pair}:
              (no, tail) = pair
              resumed(t, im, k, id, nz, negative(im, k, id, w, hw, fit, no),
                walk(t, im, k, R.cell(im, 1, id), w, hw, fit, tail))

def prepared(+im: R.Epoch, +k: List<&2, Word(8n)>, +bucket: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: room(im, k, w), +id: U32, +mem: W.Wasm.Memory, +steps: Nat,
  call: {R.probe(im, k) == W.Wasm.Call.done{[id], mem, steps} : W.Wasm.Call},
  accepted: {U32.is_eq(id, 4294967295) == False{} : Bool},
  h: path(32n, im, k, R.cell(im, 0, bucket), id)) ->
  T.P2({exact(32n, im, k, R.cell(im, 0, bucket)) == Some{R.slot(im, k)} : Maybe<&2, U32>}, R.prepared(im, k)):
  +out = R.outcome(R.probe(im, k))
  +r = R.slot(im, k)
  +start = R.cell(im, 0, bucket)
  +done : {out == Some{id} : Maybe<&2, U32>} =
    (%Equal.sym(W.Wasm.Call, R.probe(im, k), W.Wasm.Call.done{[id], mem, steps}, call) :
       {R.outcome(_) == Some{id} : Maybe<&2, U32>}
     %Equal.sym(Bool, U32.is_eq(id, 4294967295), False{}, accepted) :
       {R.accept(_, id) == Some{id} : Maybe<&2, U32>}
     {==})
  +same = Equal.cong(Maybe<&2, U32>, U32, answer => R.handle(answer), out, Some{id}, done)
  +to = Equal.sym(U32, r, id, same)
  finish({exact(32n, im, k, start) == Some{r} : Maybe<&2, U32>},
    {out == Some{r} : Maybe<&2, U32>}, R.identity(im, k),
    walk(32n, im, k, start, w, hw, fit, (%to : path(32n, im, k, start, _); h)),
    (%to : {out == Some{_} : Maybe<&2, U32>}; done))
