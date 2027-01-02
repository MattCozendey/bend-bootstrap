import Base
import ../../Term/impl.bend as T
import ../kernel.bend as Kr
import ../../../Shared/proofs/split.bend as By

# Uses: the shortcuts give what the plain defs give
# =================================================

def Tab() -> Data:
  T.Tab<U32>

# Uses.join as it was: it walks all of us, also when vs has nothing to add
def Uses.join.spec(us: T.Tab<U32>, +live: Bool, vs: T.Tab<U32>) -> T.Tab<U32>:
  match us vs:
    case T.Tip{} vs:
      vs
    case T.Bin{x, l, r} T.Tip{}:
      T.Bin{Kr.Maybe.sum(live, x, None{}), Uses.join.spec(l, live, vs), Uses.join.spec(r, live, vs)}
    case T.Bin{x, l, r} T.Bin{y, m, s}:
      T.Bin{Kr.Maybe.sum(live, x, y), Uses.join.spec(l, live, m), Uses.join.spec(r, live, s)}

# a live join with nothing gives us back
def join.none(us: T.Tab<U32>) -> {Uses.join.spec(us, True{}, T.Tip{}) == us : Tab()}:
  match us:
    case T.Tip{}:
      {==}
    case T.Bin{v, l, r}:
      -t1 = Kr.Maybe.sum(True{}, v, None{})
      %Equal.sym(Tab(), Uses.join.spec(l, True{}, T.Tip{}), l, join.none(l)) :
        {T.Bin{t1, _, Uses.join.spec(r, True{}, T.Tip{})} == us : Tab()}
      %Equal.sym(Tab(), Uses.join.spec(r, True{}, T.Tip{}), r, join.none(r)) :
        {T.Bin{t1, l, _} == us : Tab()}
      %Equal.sym(Maybe<&2, U32>, t1, v, By.maybe(U32, v, x => {Kr.Maybe.sum(True{}, x, None{}) == x : Maybe<&2, U32>}, {==}, _ => {==})) :
        {T.Bin{_, l, r} == us : Tab()}
      {==}
