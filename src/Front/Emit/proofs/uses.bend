import Base
import ../../Term/impl.bend as T
import ../kernel.bend as Kr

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

def sum.live(x: Maybe<&2, U32>) -> {Kr.Maybe.sum(True{}, x, None{}) == x : Maybe<&2, U32>}:
  match x:
    case None{}:
      {==}
    case Some{_}:
      {==}

# a live join with nothing gives us back
def join.none(us: T.Tab<U32>) -> {Uses.join.spec(us, True{}, T.Tip{}) == us : Tab()}:
  match us:
    case T.Tip{}:
      {==}
    case T.Bin{v, l, r}:
      %Equal.sym(Tab(), Uses.join.spec(l, True{}, T.Tip{}), l, join.none(l)) :
        {T.Bin{Kr.Maybe.sum(True{}, v, None{}), _, Uses.join.spec(r, True{}, T.Tip{})} == us : Tab()}
      %Equal.sym(Tab(), Uses.join.spec(r, True{}, T.Tip{}), r, join.none(r)) :
        {T.Bin{Kr.Maybe.sum(True{}, v, None{}), l, _} == us : Tab()}
      %Equal.sym(Maybe<&2, U32>, Kr.Maybe.sum(True{}, v, None{}), v, sum.live(v)) :
        {T.Bin{_, l, r} == us : Tab()}
      {==}

# Uses.join gives what it gave
def join.same(us: T.Tab<U32>, live: Bool, vs: T.Tab<U32>) -> {Kr.Uses.join(us, live, vs) == Uses.join.spec(us, live, vs) : Tab()}:
  match us:
    case T.Tip{}:
      {==}
    case T.Bin{v, l, r}:
      match live:
        case False{}:
          match vs:
            case T.Tip{}:
              %Equal.sym(Tab(), Kr.Uses.join(l, live, vs), Uses.join.spec(l, live, vs), join.same(l, live, vs)) :
                {T.Bin{Kr.Maybe.sum(live, v, None{}), _, Kr.Uses.join(r, live, vs)} == Uses.join.spec(us, live, vs) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, live, vs), Uses.join.spec(r, live, vs), join.same(r, live, vs)) :
                {T.Bin{Kr.Maybe.sum(live, v, None{}), Uses.join.spec(l, live, vs), _} == Uses.join.spec(us, live, vs) : Tab()}
              {==}
            case T.Bin{v1, l1, r1}:
              %Equal.sym(Tab(), Kr.Uses.join(l, live, l1), Uses.join.spec(l, live, l1), join.same(l, live, l1)) :
                {T.Bin{Kr.Maybe.sum(live, v, v1), _, Kr.Uses.join(r, live, r1)} == Uses.join.spec(us, live, vs) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, live, r1), Uses.join.spec(r, live, r1), join.same(r, live, r1)) :
                {T.Bin{Kr.Maybe.sum(live, v, v1), Uses.join.spec(l, live, l1), _} == Uses.join.spec(us, live, vs) : Tab()}
              {==}
        case True{}:
          match vs:
            case T.Tip{}:
              %Equal.sym(Tab(), Uses.join.spec(us, live, vs), us, join.none(us)) :
                {Kr.Uses.join(us, live, vs) == _ : Tab()}
              {==}
            case T.Bin{v1, l1, r1}:
              %Equal.sym(Tab(), Kr.Uses.join(l, live, l1), Uses.join.spec(l, live, l1), join.same(l, live, l1)) :
                {T.Bin{Kr.Maybe.sum(live, v, v1), _, Kr.Uses.join(r, live, r1)} == Uses.join.spec(us, live, vs) : Tab()}
              %Equal.sym(Tab(), Kr.Uses.join(r, live, r1), Uses.join.spec(r, live, r1), join.same(r, live, r1)) :
                {T.Bin{Kr.Maybe.sum(live, v, v1), Uses.join.spec(l, live, l1), _} == Uses.join.spec(us, live, vs) : Tab()}
              {==}
