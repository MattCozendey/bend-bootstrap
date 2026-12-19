import Base
import ./impl.bend as O
import ./spec.bend as L
import ./proof.bend as J
import ../State/impl.bend as S
import ../Index/impl.bend as I
import ../../../Book/impl.bend as B
import ../../../Shared/shared.bend as D
import ../../Machine/prims/impl.bend as P
import ../../Cir/simulation_steps.bend as T
import ../../need_big.bend as N

# Edits enter in publication order. The stack holds the reduced prefix
# newest first. The only unexamined adjacency crosses the stack boundary.
def clear(+stack: List<&2, S.Edit>, e: S.Edit) -> Data:
  match stack:
    case Nil{}: Unit
    case Con{old, _}: {O.eligible(old, e) == False{} : Bool}

def settled(stack: List<&2, S.Edit>) -> Data:
  match stack:
    case Nil{}: Unit
    case Con{e, +tail}: T.P2(clear(tail, e), settled(tail))

def follows(e: S.Edit, es: List<&2, S.Edit>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{x, _}: {O.eligible(e, x) == False{} : Bool}

def normal(es: List<&2, S.Edit>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{e, +tail}: T.P2(follows(e, tail), normal(tail))

def seam(stack: List<&2, S.Edit>, es: List<&2, S.Edit>) -> Data:
  match stack:
    case Nil{}: Unit
    case Con{e, _}: follows(e, es)

def insert(+stack: List<&2, S.Edit>, d: B.Def) -> clear(stack, S.Edit.insert{d}):
  match stack:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case S.Edit.insert{d1}:
          {==}
        case S.Edit.replace{d2}:
          {==}
        case S.Edit.delete{key}:
          {==}

def retarget(+old: S.Edit, +d: B.Def, +x: S.Edit,
  possible: {O.eligible(S.Edit.replace{d}, x) == True{} : Bool},
  h: {O.eligible(old, S.Edit.replace{d}) == False{} : Bool}) ->
  {O.eligible(old, x) == False{} : Bool}:
  match old:
    case S.Edit.insert{d1}:
      match x:
        case S.Edit.insert{d2}:
          {==}
        case S.Edit.replace{d3}:
          Equal.trans(Bool, D.Name.is_eq(I.name(d1), I.name(d3)), D.Name.is_eq(I.name(d1), I.name(d)), False{}, (%Equal.sym(List<&2, Word(8n)>, I.name(d), I.name(d3), P.p.name_eq_ok(I.name(d), I.name(d3), possible)) : {D.Name.is_eq(I.name(d1), I.name(d3)) == D.Name.is_eq(I.name(d1), _) : Bool}; {==}), h)
        case S.Edit.delete{key}:
          Equal.trans(Bool, D.Name.is_eq(I.name(d1), key), D.Name.is_eq(I.name(d1), I.name(d)), False{}, (%Equal.sym(List<&2, Word(8n)>, I.name(d), key, P.p.name_eq_ok(I.name(d), key, possible)) : {D.Name.is_eq(I.name(d1), key) == D.Name.is_eq(I.name(d1), _) : Bool}; {==}), h)
    case S.Edit.replace{d2}:
      match x:
        case S.Edit.insert{d1}:
          {==}
        case S.Edit.replace{d3}:
          Equal.trans(Bool, D.Name.is_eq(I.name(d2), I.name(d3)), D.Name.is_eq(I.name(d2), I.name(d)), False{}, (%Equal.sym(List<&2, Word(8n)>, I.name(d), I.name(d3), P.p.name_eq_ok(I.name(d), I.name(d3), possible)) : {D.Name.is_eq(I.name(d2), I.name(d3)) == D.Name.is_eq(I.name(d2), _) : Bool}; {==}), h)
        case S.Edit.delete{key}:
          Equal.trans(Bool, D.Name.is_eq(I.name(d2), key), D.Name.is_eq(I.name(d2), I.name(d)), False{}, (%Equal.sym(List<&2, Word(8n)>, I.name(d), key, P.p.name_eq_ok(I.name(d), key, possible)) : {D.Name.is_eq(I.name(d2), key) == D.Name.is_eq(I.name(d2), _) : Bool}; {==}), h)
    case S.Edit.delete{key}:
      match x:
        case S.Edit.insert{d1}:
          {==}
        case S.Edit.replace{d2}:
          {==}
        case S.Edit.delete{key1}:
          {==}

def update(+stack: List<&2, S.Edit>, +d: B.Def, +x: S.Edit,
  hit: {O.eligible(S.Edit.replace{d}, x) == True{} : Bool}, h: clear(stack, S.Edit.replace{d})) ->
  clear(stack, x):
  match stack:
    case Nil{}: Unit{}
    case Con{old, _}: retarget(old, d, x, hit, h)

def merged(+old: S.Edit, +e: S.Edit, +tail: List<&2, S.Edit>,
  ok: {O.eligible(old, e) == True{} : Bool}, h: settled(old <> tail)) ->
  settled(O.merge(True{}, old <> tail, e)):
  match old e:
    case S.Edit.insert{+d} S.Edit.insert{+x}:
      Empty.absurd(settled(S.Edit.insert{x} <> S.Edit.insert{d} <> tail), N.false_ne_true(ok))
    case S.Edit.insert{d} S.Edit.replace{+x}:
      (_, rest) = h
      (insert(tail, x), rest)
    case S.Edit.insert{d} S.Edit.delete{k}:
      (_, rest) = h
      rest
    case S.Edit.replace{+d} S.Edit.insert{+x}:
      Empty.absurd(settled(S.Edit.insert{x} <> S.Edit.replace{d} <> tail), N.false_ne_true(ok))
    case S.Edit.replace{+d} S.Edit.replace{+x}:
      (prev, rest) = h
      (update(tail, d, S.Edit.replace{x}, ok, prev), rest)
    case S.Edit.replace{+d} S.Edit.delete{+k}:
      (prev, rest) = h
      (update(tail, d, S.Edit.delete{k}, ok, prev), rest)
    case S.Edit.delete{+k} S.Edit.insert{+y}:
      Empty.absurd(settled(S.Edit.insert{y} <> S.Edit.delete{k} <> tail), N.false_ne_true(ok))
    case S.Edit.delete{+k} S.Edit.replace{+y}:
      Empty.absurd(settled(S.Edit.replace{y} <> S.Edit.delete{k} <> tail), N.false_ne_true(ok))
    case S.Edit.delete{+k} S.Edit.delete{+y}:
      Empty.absurd(settled(S.Edit.delete{y} <> S.Edit.delete{k} <> tail), N.false_ne_true(ok))

def step(hit: Bool, +old: S.Edit, +e: S.Edit, +tail: List<&2, S.Edit>,
  ok: {O.eligible(old, e) == hit : Bool}, h: settled(old <> tail)) ->
  settled(O.merge(hit, old <> tail, e)):
  match hit:
    case False{}: (ok, h)
    case True{}: merged(old, e, tail, ok, h)

def advance(+stack: List<&2, S.Edit>, +e: S.Edit, h: settled(stack)) ->
  settled(O.push(stack, e)):
  match stack:
    case Nil{}: (Unit{}, Unit{})
    case Con{+old, +tail}:
      %Equal.sym(List<&2, S.Edit>, O.push(old <> tail, e), O.push_spec(old <> tail, e), J.push_fast(old <> tail, e)) :
        settled(_)
      step(O.eligible(old, e), old, e, tail, {==}, h)

def adjacent(+stack: List<&2, S.Edit>, +e: S.Edit, +es: List<&2, S.Edit>,
  h: clear(stack, e)) -> seam(stack, e <> es):
  match stack:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      h

def finish(+stack: List<&2, S.Edit>, +es: List<&2, S.Edit>, h: settled(stack),
  a: seam(stack, es), b: normal(es)) -> normal(List.reverse.go(&2, S.Edit, stack, es)):
  match stack:
    case Nil{}: b
    case Con{+e, +tail}:
      (prev, rest) = h
      finish(tail, e <> es, rest, adjacent(tail, e, es, prev), (a, b))

def empty(stack: List<&2, S.Edit>) -> seam(stack, []):
  match stack:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      Unit{}

def each(+es: List<&2, S.Edit>, +extra: Nat, +stack: List<&2, S.Edit>, h: settled(stack)) ->
  normal(O.run(Nat.add(List.length(&2, S.Edit, es), extra), stack, es)):
  match es:
    case Nil{}:
      match extra:
        case 0n: finish(stack, [], h, empty(stack), Unit{})
        case 1n+k: finish(stack, [], h, empty(stack), Unit{})
    case Con{+e, +tail}: each(tail, extra, O.push(stack, e), advance(stack, e, h))

def unchanged(+stack: List<&2, S.Edit>, +e: S.Edit, +es: List<&2, S.Edit>, h: seam(stack, e <> es)) ->
  {O.push(stack, e) == e <> stack : List<&2, S.Edit>}:
  match stack:
    case Nil{}: {==}
    case Con{+old, +tail}:
      %Equal.sym(List<&2, S.Edit>, O.push(old <> tail, e), O.push_spec(old <> tail, e), J.push_fast(old <> tail, e)) :
        {_ == e <> old <> tail : List<&2, S.Edit>}
      %Equal.sym(Bool, O.eligible(old, e), False{}, h) :
        {O.merge(_, old <> tail, e) == e <> old <> tail : List<&2, S.Edit>}
      {==}

def repeat(fuel: Nat, +stack: List<&2, S.Edit>, +es: List<&2, S.Edit>,
  h: seam(stack, es), b: normal(es)) ->
  {O.run(fuel, stack, es) == List.reverse.go(&2, S.Edit, stack, es) : List<&2, S.Edit>}:
  match fuel es:
    case 0n _: {==}
    case 1n+k Nil{}: {==}
    case 1n++k Con{+e, +tail}:
      (ok, rest) = b
      %Equal.sym(List<&2, S.Edit>, O.push(stack, e), e <> stack, unchanged(stack, e, tail, h)) :
        {O.run(k, _, tail) == List.reverse.go(&2, S.Edit, e <> stack, tail) : List<&2, S.Edit>}
      repeat(k, e <> stack, tail, ok, rest)

def L.fixed(es, extra, again):
  repeat(again, [], O.reduce(Nat.add(List.length(&2, S.Edit, es), extra), es), Unit{}, each(es, extra, [], Unit{}))
