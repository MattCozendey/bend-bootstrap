import Base
import ../../shared/target.bend as T
import ../link.bend as L
import ./top_text.bend as X
import ./top_state.bend as S

def use(+c: S.Ctx) -> @+rs: List<&2, T.Bytes()> -> @+x: X.P() -> @+w: L.Who -> @+is_lost: Bool -> S.F(c)(rs)(x) -> S.Fact(c, rs, x, w, is_lost):
  S.one(~stub(), c)
