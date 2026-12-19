import Base
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as P
import ../State/impl.bend as S
import ../Index/impl.bend as I
import ../Optimize/impl.bend as O

# A suffix starting at the visible main, or [] on a miss. Only
# main bindings in the suffix are live. Skip unrelated edits entirely.
def Index() -> Data:
  List<&2, B.Def>

def matches(key: List<&2, Word(8n)>) -> Bool:
  O.compare(key, P.Program.name.main(), True{})

def test(ds: List<&2, B.Def>) -> Bool:
  match ds:
    case Nil{}: False{}
    case Con{d, _}: matches(I.name(d))

# Each source cell is visited at most once along a revision history.
# Reuse the source spine up to the first insertion or replacement.
def seek(+ds: List<&2, B.Def>, hit: Bool) -> Index:
  match ds hit:
    case Con{d, rest} True{}: ds
    case Nil{} _: []
    case Con{_, +rest} False{}: seek(rest, test(rest))

def from(+ds: List<&2, B.Def>) -> Index:
  seek(ds, test(ds))

def get(index: Index) -> Maybe<B.Def>:
  match index:
    case Nil{}: None{}
    case Con{d, _}: Some{d}

def apply(hit: Bool, e: S.Edit, index: Index) -> Index:
  match hit:
    case False{}: index
    case True{}:
      match e index:
        case S.Edit.insert{d} xs: d <> xs
        case S.Edit.replace{d} Con{_, tail}: d <> tail
        case S.Edit.delete{_} Con{_, tail}: from(tail)
        case _ _: []

def batch(es: List<&2, S.Edit>, index: Index) -> Index:
  match es:
    case Nil{}: index
    case Con{+e, rest}: batch(rest, apply(matches(I.target(e)), e, index))
