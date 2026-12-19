import Base
import ../../Cir/module_valid.bend as V
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as J
import ../../../Shared/shared.bend as H
import ../../../Wasm/impl.bend as W
import ../Writer/allocator.bend as A
import ../Retrieval/spec.bend as R
import ../Hash/entry.bend as E
import ./proof.bend as L
import ./probe.bend as P
import ./ready.bend as B

def pending(call: W.Wasm.Call) -> Bool:
  match call:
    case W.Wasm.Call.not_done{}: True{}
    case _: False{}

def resident(+im: R.Epoch, +id: U32) -> Data:
  Either<&2, &2, {id == 0 : U32},
    S.P2({U32.is_eq(id, 0) == False{} : Bool},
      S.P2(A.valid(R.stride(im), id), {R.cell(im, 1, id) == 0 : U32}))>

def impossible(hit: Bool, +id: U32,
  e: {Bool.pick(Maybe<&2, U32>, hit, Some{id}, Some{0}) == None{} : Maybe<&2, U32>}) -> Empty:
  match hit:
    case True{}: V.none.ne.some(U32, id, Equal.sym(Maybe<&2, U32>, Some{id}, None{}, e))
    case False{}: V.none.ne.some(U32, 0, Equal.sym(Maybe<&2, U32>, Some{0}, None{}, e))

def finite(+n: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32, h: resident(im, id),
  e: {L.exact(2n+n, im, key, id) == None{} : Maybe<&2, U32>}) -> Empty:
  match h:
    case Inl{z}:
      V.none.ne.some(U32, 0, Equal.sym(Maybe<&2, U32>, Some{0}, None{},
        (%z : {L.exact(2n+n, im, key, _) == None{} : Maybe<&2, U32>}; e)))
    case Inr{(nz, (_, end))}:
      +hit = H.Name.is_eq(R.spelling(im, id), key)
      +rest = L.exact(1n+n, im, key, R.cell(im, 1, id))
      impossible(hit, id,
        (%end : {Bool.pick(Maybe<&2, U32>, hit, Some{id}, L.exact(1n+n, im, key, _)) == None{} : Maybe<&2, U32>}
         %nz : {Bool.pick(Maybe<&2, U32>, _, Some{0}, Bool.pick(Maybe<&2, U32>, hit, Some{id}, rest)) == None{} : Maybe<&2, U32>}
         e))

def short(+im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32, one: resident(im, id),
  enough: {pending(R.probe(im, key)) == False{} : Bool}, h: P.verdict(im, key, id)) -> P.accepted(im, key, id):
  match h:
    case Inl{wait}:
      Empty.absurd(P.accepted(im, key, id), J.true_ne_false((%wait : {pending(_) == False{} : Bool}; enough)))
    case Inr{choice}:
      match choice:
        case Inl{refusal}:
          (none, _) = refusal
          Empty.absurd(P.accepted(im, key, id), finite(30n, im, key, id, one, none))
        case Inr{yes}: yes

# An empty or singleton bucket cannot trigger the collision limit.
def singleton(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: B.geometry(route, im, key, w), enough: {pending(R.probe(im, key)) == False{} : Bool},
  one: resident(im, B.start(route, im, key))) -> P.accepted(im, key, B.start(route, im, key)):
  short(im, key, B.start(route, im, key), one, enough, B.test(route, im, key, w, hw, h))
