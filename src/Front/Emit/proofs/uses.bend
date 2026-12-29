import Base
import ../../Term/impl.bend as T
import ../kernel.bend as Kr
import ../../../Shared/tree.bend as Tr

# Uses: the shortcuts give what the plain defs give
# =================================================

def Tab() -> Data:
  Tr.Tree<Maybe<&2, U32>>

# Uses.join as it was: it walks all of us, also when vs has nothing to add
def Uses.join.spec(us: Tr.Tree<Maybe<&2, U32>>, +live: Bool, vs: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match us vs:
    case Tr.Tree.none{} vs:
      vs
    case Tr.Tree.node{x, l, r} Tr.Tree.none{}:
      Tr.Tree.node{Kr.Maybe.sum(live, x, None{}), Uses.join.spec(l, live, Tr.Tree.none{}), Uses.join.spec(r, live, Tr.Tree.none{})}
    case Tr.Tree.node{x, l, r} Tr.Tree.node{y, m, s}:
      Tr.Tree.node{Kr.Maybe.sum(live, x, y), Uses.join.spec(l, live, m), Uses.join.spec(r, live, s)}

def sum.live(x: Maybe<&2, U32>) -> {Kr.Maybe.sum(True{}, x, None{}) == x : Maybe<&2, U32>}:
  match x:
    case None{}:
      {==}
    case Some{value}:
      {==}

# a live join with nothing gives us back
def join.none(us: Tr.Tree<Maybe<&2, U32>>) -> {Uses.join.spec(us, True{}, Tr.Tree.none{}) == us : Tab()}:
  match us:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{v, l, r}:
      %Equal.sym(Tab(), Uses.join.spec(l, True{}, Tr.Tree.none{}), l, join.none(l)) :
        {Tr.Tree.node{Kr.Maybe.sum(True{}, v, None{}), _, Uses.join.spec(r, True{}, Tr.Tree.none{})} == Tr.Tree.node{v, l, r} : Tab()}
      %Equal.sym(Tab(), Uses.join.spec(r, True{}, Tr.Tree.none{}), r, join.none(r)) :
        {Tr.Tree.node{Kr.Maybe.sum(True{}, v, None{}), l, _} == Tr.Tree.node{v, l, r} : Tab()}
      %Equal.sym(Maybe<&2, U32>, Kr.Maybe.sum(True{}, v, None{}), v, sum.live(v)) :
        {Tr.Tree.node{_, l, r} == Tr.Tree.node{v, l, r} : Tab()}
      {==}

# Uses.join gives what it gave
def join.same(us: Tr.Tree<Maybe<&2, U32>>, live: Bool, vs: Tr.Tree<Maybe<&2, U32>>) -> {Kr.Uses.join(us, live, vs) == Uses.join.spec(us, live, vs) : Tab()}:
  match us:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{v, l, r}:
      match live:
        case False{}:
          match vs:
            case Tr.Tree.none{}:
              %Equal.sym(Tab(), Kr.Uses.join(l, False{}, Tr.Tree.none{}), Uses.join.spec(l, False{}, Tr.Tree.none{}), join.same(l, False{}, Tr.Tree.none{})) :
                {Tr.Tree.node{Kr.Maybe.sum(False{}, v, None{}), _, Kr.Uses.join(r, False{}, Tr.Tree.none{})} == Uses.join.spec(Tr.Tree.node{v, l, r}, False{}, Tr.Tree.none{}) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, False{}, Tr.Tree.none{}), Uses.join.spec(r, False{}, Tr.Tree.none{}), join.same(r, False{}, Tr.Tree.none{})) :
                {Tr.Tree.node{Kr.Maybe.sum(False{}, v, None{}), Uses.join.spec(l, False{}, Tr.Tree.none{}), _} == Uses.join.spec(Tr.Tree.node{v, l, r}, False{}, Tr.Tree.none{}) : Tab()}
              {==}
            case Tr.Tree.node{v1, l1, r1}:
              %Equal.sym(Tab(), Kr.Uses.join(l, False{}, l1), Uses.join.spec(l, False{}, l1), join.same(l, False{}, l1)) :
                {Tr.Tree.node{Kr.Maybe.sum(False{}, v, v1), _, Kr.Uses.join(r, False{}, r1)} == Uses.join.spec(Tr.Tree.node{v, l, r}, False{}, Tr.Tree.node{v1, l1, r1}) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, False{}, r1), Uses.join.spec(r, False{}, r1), join.same(r, False{}, r1)) :
                {Tr.Tree.node{Kr.Maybe.sum(False{}, v, v1), Uses.join.spec(l, False{}, l1), _} == Uses.join.spec(Tr.Tree.node{v, l, r}, False{}, Tr.Tree.node{v1, l1, r1}) : Tab()}
              {==}
        case True{}:
          match vs:
            case Tr.Tree.none{}:
              %Equal.sym(Tab(), Uses.join.spec(Tr.Tree.node{v, l, r}, True{}, Tr.Tree.none{}), Tr.Tree.node{v, l, r}, join.none(Tr.Tree.node{v, l, r})) :
                {Kr.Uses.join(Tr.Tree.node{v, l, r}, True{}, Tr.Tree.none{}) == _ : Tab()}
              {==}
            case Tr.Tree.node{v1, l1, r1}:
              %Equal.sym(Tab(), Kr.Uses.join(l, True{}, l1), Uses.join.spec(l, True{}, l1), join.same(l, True{}, l1)) :
                {Tr.Tree.node{Kr.Maybe.sum(True{}, v, v1), _, Kr.Uses.join(r, True{}, r1)} == Uses.join.spec(Tr.Tree.node{v, l, r}, True{}, Tr.Tree.node{v1, l1, r1}) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, True{}, r1), Uses.join.spec(r, True{}, r1), join.same(r, True{}, r1)) :
                {Tr.Tree.node{Kr.Maybe.sum(True{}, v, v1), Uses.join.spec(l, True{}, l1), _} == Uses.join.spec(Tr.Tree.node{v, l, r}, True{}, Tr.Tree.node{v1, l1, r1}) : Tab()}
              {==}
