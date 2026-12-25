import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../run.bend as R

# The cut of a book's bytes into the bytes of its defs
# ====================================================

type Both<-A: Data, -B: Data> is Data:
  Both{a: A, b: B}

def fst(-A: Data, -B: Data, x: Both<A, B>) -> A:
  match x:
    case Both{a, b}:
      a

def snd(-A: Data, -B: Data, x: Both<A, B>) -> B:
  match x:
    case Both{a, b}:
      b

# Two readers
# -----------

# a stack above the defs X
def On(us: List<&2, Bk.Item>, X: List<&2, Bk.Def>) -> List<&2, Bk.Item>:
  match us:
    case Nil{}:
      Con{Bk.Item.defs{X}, Nil{}}
    case Con{u, rest}:
      Con{u, On(rest, X)}

def On.maybe(m: Maybe<List<&2, Bk.Item>>, X: List<&2, Bk.Def>) -> Maybe<List<&2, Bk.Item>>:
  match m:
    case None{}:
      None{}
    case Some{us}:
      Some{On(us, X)}

# no defs are in the stack
def Clean(us: List<&2, Bk.Item>) -> Bool:
  match us:
    case Nil{}:
      True{}
    case Con{Bk.Item.defs{_}, _}:
      False{}
    case Con{_, rest}:
      Clean(rest)

def Clean.maybe(m: Maybe<List<&2, Bk.Item>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{us}:
      Clean(us)

def Framed(m: Maybe<List<&2, Bk.Item>>, n: Maybe<List<&2, Bk.Item>>, X: List<&2, Bk.Def>) -> Data:
  Both<{m == On.maybe(n, X) : Maybe<List<&2, Bk.Item>>}, {Clean.maybe(n) == True{} : Bool}>

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def on_succ(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.succ(On(us, X)), Bk.Book.read.succ(us), X):
  match us c:
    case Con{Bk.Item.nat{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_byte(us: List<&2, Bk.Item>, -b: Word(8n), -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.byte(On(us, X), b), Bk.Book.read.byte(us, b), X):
  match us c:
    case Con{Bk.Item.name{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_names(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.names(On(us, X)), Bk.Book.read.names(us), X):
  match us c:
    case Con{Bk.Item.name{x0}, Con{Bk.Item.names{x1}, rest}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.term{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}

def on_def(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.def(On(us, X)), Bk.Book.read.def(us), X):
  match us c:
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.name{x3}, rest}}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Nil{}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.quan{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.nat{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.names{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.bool{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.term{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.def{y}, rest}}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, Con{Bk.Item.defs{y}, rest}}}} c:
      Both{{==}, {==}}

def on_var(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.var(On(us, X)), Bk.Book.read.var(us), X):
  match us c:
    case Con{Bk.Item.nat{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_ref(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.ref(On(us, X)), Bk.Book.read.ref(us), X):
  match us c:
    case Con{Bk.Item.name{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_ann(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.ann(On(us, X)), Bk.Book.read.ann(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, rest}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}

def on_let(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.let(On(us, X)), Bk.Book.read.let(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_typ(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.typ(On(us, X)), Bk.Book.read.typ(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_min(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.min(On(us, X)), Bk.Book.read.min(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, rest}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}

def on_all(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.all(On(us, X)), Bk.Book.read.all(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_lam(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.lam(On(us, X)), Bk.Book.read.lam(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{x1}, rest}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}

def on_app(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.app(On(us, X)), Bk.Book.read.app(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_sig(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.sig(On(us, X)), Bk.Book.read.sig(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_tup(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.tup(On(us, X)), Bk.Book.read.tup(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_prj(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.prj(On(us, X)), Bk.Book.read.prj(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_enu(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.enu(On(us, X)), Bk.Book.read.enu(us), X):
  match us c:
    case Con{Bk.Item.names{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_lab(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.lab(On(us, X)), Bk.Book.read.lab(us), X):
  match us c:
    case Con{Bk.Item.name{x0}, rest} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}

def on_mat(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.mat(On(us, X)), Bk.Book.read.mat(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_eql(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.eql(On(us, X)), Bk.Book.read.eql(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def on_rwt(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, c: Tr(Clean(us))) -> Framed(Bk.Book.read.rwt(On(us, X)), Bk.Book.read.rwt(us), X):
  match us c:
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.term{x2}, rest}}} c:
      Both{{==}, c}
    case Nil{} c:
      Both{{==}, {==}}
    case Con{Bk.Item.quan{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.nat{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.name{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.names{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.bool{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.def{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.defs{y}, rest} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Nil{}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.quan{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.nat{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.name{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.names{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.bool{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.def{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.defs{y}, rest}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Nil{}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.quan{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.nat{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.name{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.names{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.bool{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.def{y}, rest}}} c:
      Both{{==}, {==}}
    case Con{Bk.Item.term{x0}, Con{Bk.Item.term{x1}, Con{Bk.Item.defs{y}, rest}}} c:
      Both{{==}, {==}}

def Two(n: Nat) -> Maybe<&2, Nat>:
  match n:
    case 0n:
      Some{0n}
    case 1n+_:
      None{}

def on_token(n: Nat, +us: List<&2, Bk.Item>, -b: Word(8n), -X: List<&2, Bk.Def>, +c: Tr(Clean(us)), w: {R.Tag.way(n) == 0n : Nat}) -> Framed(Bk.Book.read.token(n, On(us, X), b), Bk.Book.read.token(n, us, b), X):
  match n:
    case 0n:
      Both{{==}, c}
    case 1n:
      Both{{==}, c}
    case 2n:
      Both{{==}, c}
    case 3n:
      Both{{==}, c}
    case 4n:
      on_succ(us, X, c)
    case 5n:
      Both{{==}, c}
    case 6n:
      on_byte(us, b, X, c)
    case 7n:
      Both{{==}, c}
    case 8n:
      on_names(us, X, c)
    case 9n:
      Both{{==}, c}
    case 10n:
      Both{{==}, c}
    case 11n:
      K.none.some(Nat, Framed(Bk.Book.read.token(11n, On(us, X), b), Bk.Book.read.token(11n, us, b), X), 0n, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 2n, 0n, w))
    case 12n:
      K.none.some(Nat, Framed(Bk.Book.read.token(12n, On(us, X), b), Bk.Book.read.token(12n, us, b), X), 0n, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 1n, 0n, w))
    case 13n:
      on_def(us, X, c)
    case 14n:
      on_var(us, X, c)
    case 15n:
      on_ref(us, X, c)
    case 16n:
      on_ann(us, X, c)
    case 17n:
      on_let(us, X, c)
    case 18n:
      on_typ(us, X, c)
    case 19n:
      on_min(us, X, c)
    case 20n:
      on_all(us, X, c)
    case 21n:
      on_lam(us, X, c)
    case 22n:
      on_app(us, X, c)
    case 23n:
      on_sig(us, X, c)
    case 24n:
      on_tup(us, X, c)
    case 25n:
      on_prj(us, X, c)
    case 26n:
      on_enu(us, X, c)
    case 27n:
      on_lab(us, X, c)
    case 28n:
      on_mat(us, X, c)
    case 29n:
      Both{{==}, c}
    case 30n:
      on_eql(us, X, c)
    case 31n:
      Both{{==}, c}
    case 32n:
      on_rwt(us, X, c)
    case 33n+_:
      Both{{==}, {==}}

# The bytes of a def
# ------------------

def Step(m: Maybe<List<&2, Bk.Item>>, t: Word(8n), b: Word(8n)) -> Maybe<List<&2, Bk.Item>>:
  Bk.Book.read.step(m, t, b)

# the stack after the tokens xs
def Run(xs: List<&2, Word(8n)>, m: Maybe<List<&2, Bk.Item>>) -> Maybe<List<&2, Bk.Item>>:
  match xs:
    case Nil{}:
      m
    case Con{_, Nil{}}:
      None{}
    case Con{t, Con{b, rest}}:
      Run(rest, Bk.Book.read.step(m, t, b))

def run_done(xs: List<&2, Word(8n)>, -m: Maybe<List<&2, Bk.Item>>) -> {Bk.Book.read.go(xs, m) == Bk.Book.read.done(Run(xs, m)) : Maybe<List<&2, Bk.Def>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      run_done(rest, Bk.Book.read.step(m, t, b))

def run_onto(ts: R.Toks, -r: List<&2, Word(8n)>, -m: Maybe<List<&2, Bk.Item>>) -> {Run(R.Toks.onto(ts, r), m) == Run(r, Run(R.Toks.onto(ts, Nil{}), m)) : Maybe<List<&2, Bk.Item>>}:
  match ts:
    case R.Toks.none{}:
      {==}
    case R.Toks.tok{t, b, +more}:
      Equal.trans(Maybe<List<&2, Bk.Item>>, Run(R.Toks.onto(more, Con{t, Con{b, r}}), m), Run(r, Bk.Book.read.step(Run(R.Toks.onto(more, Nil{}), m), t, b)), Run(r, Run(R.Toks.onto(more, Con{t, Con{b, Nil{}}}), m)),
        run_onto(more, Con{t, Con{b, r}}, m),
        Equal.cong(Maybe<List<&2, Bk.Item>>, Maybe<List<&2, Bk.Item>>, x => Run(r, x), Bk.Book.read.step(Run(R.Toks.onto(more, Nil{}), m), t, b), Run(R.Toks.onto(more, Con{t, Con{b, Nil{}}}), m),
          Equal.sym(Maybe<List<&2, Bk.Item>>, Run(R.Toks.onto(more, Con{t, Con{b, Nil{}}}), m), Bk.Book.read.step(Run(R.Toks.onto(more, Nil{}), m), t, b), run_onto(more, Con{t, Con{b, Nil{}}}, m))))

def Solid.if(way: Nat, last: Bool, rest: Bool) -> Bool:
  match way:
    case 0n:
      rest
    case 1n:
      last
    case 2n+_:
      False{}

# the tokens end with the end of a def, and no other one starts or ends one
def Solid(s: List<&2, Word(8n)>) -> Bool:
  match s:
    case Con{t, Con{_, +rest}}:
      Solid.if(R.Tag.way(Word.to_nat(8n, t)), List.is_empty(&2, Word(8n), rest), Solid(rest))
    case _:
      False{}

# each token is one in a def
def Loose(ts: R.Toks) -> Bool:
  match ts:
    case R.Toks.none{}:
      True{}
    case R.Toks.tok{t, _, more}:
      Bool.and(Nat.is_eq(R.Tag.way(Word.to_nat(8n, t)), 0n), Loose(more))

def solid_onto(ts: R.Toks, -s: List<&2, Word(8n)>, l: Tr(Loose(ts)), +h: Tr(Solid(s))) -> Tr(Solid(R.Toks.onto(ts, s))):
  match ts:
    case R.Toks.none{}:
      h
    case R.Toks.tok{+t, +b, +more}:
      +l2 = l
      solid_onto(more, Con{t, Con{b, s}}, K.and.r(Nat.is_eq(R.Tag.way(Word.to_nat(8n, t)), 0n), Loose(more), l2),
        (%Equal.sym(Nat, R.Tag.way(Word.to_nat(8n, t)), 0n, K.eq.nat(R.Tag.way(Word.to_nat(8n, t)), 0n, K.and.l(Nat.is_eq(R.Tag.way(Word.to_nat(8n, t)), 0n), Loose(more), l2))) :
          Tr(Solid.if(_, List.is_empty(&2, Word(8n), s), Solid(s))); h))

# the bytes s are those of the def d
def One(s: List<&2, Word(8n)>, d: Bk.Def) -> Data:
  Both<{Bk.Book.read.go(s, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}, Tr(Solid(s))>

# the bytes ss are those of the defs ds, each one of its own
def Each(ss: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>) -> Data:
  match ss ds:
    case Nil{} Nil{}:
      Unit
    case Con{s, ss} Con{d, ds}:
      Both<One(s, d), Each(ss, ds)>
    case _ _:
      Empty

def Each.maybe(ss: Maybe<&2, List<&2, List<&2, Word(8n)>>>, ds: List<&2, Bk.Def>) -> Data:
  match ss:
    case None{}:
      Unit
    case Some{ss}:
      Each(ss, ds)

# The end of a def
# ----------------

def Has(-A: Data, m: Maybe<A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def no_some(-A: Data, -G: Data, -x: A, h: {None{} == Some{x} : Maybe<A>}) -> G:
  K.ff(G, Equal.cong(Maybe<A>, Bool, m => Has(A, m), None{}, Some{x}, h))

def go_none(xs: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, -G: Data, h: {Bk.Book.read.go(xs, None{}) == Some{es} : Maybe<List<&2, Bk.Def>>}) -> G:
  match xs:
    case Nil{}:
      no_some(List<&2, Bk.Def>, G, es, h)
    case Con{_, Nil{}}:
      no_some(List<&2, Bk.Def>, G, es, h)
    case Con{_, Con{_, rest}}:
      go_none(rest, es, G, h)

type Sole<-us: List<&2, Bk.Item>> is Data:
  Sole{d: Bk.Def, e: {us == Con{Bk.Item.def{d}, Nil{}} : List<&2, Bk.Item>}}

def sole(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, -rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, xs: List<&2, Word(8n)>, c: Tr(Clean(us)),
  h: {Bk.Book.read.go(xs, Bk.Book.read.defs(On(us, X))) == Some{es} : Maybe<List<&2, Bk.Def>>}) -> Sole<us>:
  match us c h:
    case Nil{} c h:
      go_none(xs, es, Sole<Nil{}>, h)
    case Con{Bk.Item.def{+d}, Nil{}} c h:
      Sole{d, {==}}
    case Con{Bk.Item.quan{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.quan{x}, r}>, h)
    case Con{Bk.Item.nat{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.nat{x}, r}>, h)
    case Con{Bk.Item.name{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.name{x}, r}>, h)
    case Con{Bk.Item.names{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.names{x}, r}>, h)
    case Con{Bk.Item.bool{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.bool{x}, r}>, h)
    case Con{Bk.Item.term{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.term{x}, r}>, h)
    case Con{Bk.Item.defs{x}, r} c h:
      go_none(xs, es, Sole<Con{Bk.Item.defs{x}, r}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.quan{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.quan{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.nat{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.nat{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.name{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.name{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.names{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.names{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.bool{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.bool{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.term{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.term{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.def{y}, r}} c h:
      go_none(xs, es, Sole<Con{Bk.Item.def{x}, Con{Bk.Item.def{y}, r}}>, h)
    case Con{Bk.Item.def{x}, Con{Bk.Item.defs{y}, r}} c h:
      K.ff(Sole<Con{Bk.Item.def{x}, Con{Bk.Item.defs{y}, r}}>, c)

def Get(-A: Data, m: Maybe<A>, x: A) -> A:
  match m:
    case None{}:
      x
    case Some{y}:
      y

def same(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => Get(A, m, x), Some{x}, Some{y}, h)

# at the end nothing is above the defs
def done_is(us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, -es: List<&2, Bk.Def>, h: {Bk.Book.read.done(Some{On(us, X)}) == Some{es} : Maybe<List<&2, Bk.Def>>}) -> {X == es : List<&2, Bk.Def>}:
  match us h:
    case Nil{} h:
      same(List<&2, Bk.Def>, X, es, h)
    case Con{Bk.Item.quan{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.nat{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.name{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.names{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.bool{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.term{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.def{x}, r} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.defs{x}, Nil{}} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)
    case Con{Bk.Item.defs{x}, Con{y, r}} h:
      no_some(List<&2, Bk.Def>, {X == es : List<&2, Bk.Def>}, es, h)

# The cut
# -------

def Acc(ts: R.Toks, us: List<&2, Bk.Item>) -> Data:
  Both<{Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{On(us, Nil{})} : Maybe<List<&2, Bk.Item>>}, Tr(Loose(ts))>

# one more token
def acc_next(+ts: R.Toks, -us: List<&2, Bk.Item>, -t: Word(8n), -b: Word(8n), a: Acc(ts, us)) ->
  {Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Bk.Book.read.token(Word.to_nat(8n, t), On(us, Nil{}), b) : Maybe<List<&2, Bk.Item>>}:
  Equal.trans(Maybe<List<&2, Bk.Item>>, Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}),
    Bk.Book.read.step(Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), t, b), Bk.Book.read.step(Some{On(us, Nil{})}, t, b),
    run_onto(ts, Con{t, Con{b, Nil{}}}, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}),
    Equal.cong(Maybe<List<&2, Bk.Item>>, Maybe<List<&2, Bk.Item>>, m => Bk.Book.read.step(m, t, b), Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), Some{On(us, Nil{})}, fst({Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{On(us, Nil{})} : Maybe<List<&2, Bk.Item>>}, Tr(Loose(ts)), a)))

def two_no(-G: Data, h: {Some{0n} == None{} : Maybe<&2, Nat>}) -> G:
  K.none.some(Nat, G, 0n, Equal.sym(Maybe<&2, Nat>, Some{0n}, None{}, h))

def way_end(n: Nat, w: {R.Tag.way(n) == 1n : Nat}) -> {n == 12n : Nat}:
  match n:
    case 12n:
      {==}
    case 0n:
      two_no({0n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 1n:
      two_no({1n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 2n:
      two_no({2n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 3n:
      two_no({3n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 4n:
      two_no({4n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 5n:
      two_no({5n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 6n:
      two_no({6n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 7n:
      two_no({7n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 8n:
      two_no({8n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 9n:
      two_no({9n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 10n:
      two_no({10n == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))
    case 11n:
      two_no({11n == 12n : Nat}, Equal.sym(Maybe<&2, Nat>, None{}, Some{0n}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 2n, 1n, w)))
    case 13n+p:
      two_no({13n+p == 12n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(x), 0n, 1n, w))

def next_none(way: Nat, -t: Word(8n), -b: Word(8n), -ts: R.Toks, out: Maybe<&2, List<&2, List<&2, Word(8n)>>>, e: {out == None{} : Maybe<&2, List<&2, List<&2, Word(8n)>>>}) ->
  {R.Cut.out(R.Cut.next(way, t, b, R.Cut{ts, out})) == None{} : Maybe<&2, List<&2, List<&2, Word(8n)>>>}:
  match way out:
    case 0n out:
      e
    case 1n None{}:
      {==}
    case 1n Some{x}:
      K.none.some(List<&2, List<&2, Word(8n)>>, {R.Cut.out(R.Cut.next(1n, t, b, R.Cut{ts, Some{x}})) == None{} : Maybe<&2, List<&2, List<&2, Word(8n)>>>}, x, Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Some{x}, None{}, e))
    case 2n+_ _:
      {==}

def cut_none(xs: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, c: R.Cut, e: {R.Cut.out(c) == None{} : Maybe<&2, List<&2, List<&2, Word(8n)>>>}) -> Each.maybe(R.Cut.go(xs, c), es):
  match xs c:
    case Nil{} R.Cut{ts, out}:
      %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, out, None{}, e) : Each.maybe(_, es)
      Unit{}
    case Con{_, Nil{}} c:
      Unit{}
    case Con{+t, Con{b, rest}} R.Cut{ts, +out}:
      cut_none(rest, es, R.Cut.next(R.Tag.way(Word.to_nat(8n, t)), t, b, R.Cut{ts, out}), next_none(R.Tag.way(Word.to_nat(8n, t)), t, b, ts, out, e))

def loose_tok(+t: Word(8n), -b: Word(8n), -ts: R.Toks, w: {R.Tag.way(Word.to_nat(8n, t)) == 0n : Nat}, l: Tr(Loose(ts))) -> Tr(Loose(R.Toks.tok{t, b, ts})):
  %Equal.sym(Nat, R.Tag.way(Word.to_nat(8n, t)), 0n, w) : Tr(Bool.and(Nat.is_eq(_, 0n), Loose(ts)))
  l

def cut_in(m: Maybe<List<&2, Bk.Item>>, -us: List<&2, Bk.Item>, +rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, +t: Word(8n), +b: Word(8n), +ts: R.Toks, +X: List<&2, Bk.Def>, +out: List<&2, List<&2, Word(8n)>>, +o: Each(out, X),
  e: {Bk.Book.read.token(Word.to_nat(8n, t), On(us, X), b) == On.maybe(m, X) : Maybe<List<&2, Bk.Item>>}, f: {Bk.Book.read.token(Word.to_nat(8n, t), On(us, Nil{}), b) == On.maybe(m, Nil{}) : Maybe<List<&2, Bk.Item>>}, c: Tr(Clean.maybe(m)), +a: Acc(ts, us), w: {R.Tag.way(Word.to_nat(8n, t)) == 0n : Nat},
  h: {Bk.Book.read.go(rest, Bk.Book.read.token(Word.to_nat(8n, t), On(us, X), b)) == Some{es} : Maybe<List<&2, Bk.Def>>},
  rec: @us: List<&2, Bk.Item> -> @ts: R.Toks -> @X: List<&2, Bk.Def> -> @out: List<&2, List<&2, Word(8n)>> ->
    @h: {Bk.Book.read.go(rest, Some{On(us, X)}) == Some{es} : Maybe<List<&2, Bk.Def>>} -> @a: Acc(ts, us) -> @c: Tr(Clean(us)) -> @o: Each(out, X) ->
      Each.maybe(R.Cut.go(rest, R.Cut{ts, Some{out}}), es)) -> Each.maybe(R.Cut.go(rest, R.Cut.next(0n, t, b, R.Cut{ts, Some{out}})), es):
  match m e f c:
    case None{} e f c:
      go_none(rest, es, Each.maybe(R.Cut.go(rest, R.Cut.next(0n, t, b, R.Cut{ts, Some{out}})), es), (%e : {Bk.Book.read.go(rest, _) == Some{es} : Maybe<List<&2, Bk.Def>>}; h))
    case Some{+u} e f c:
      rec(u, R.Toks.tok{t, b, ts}, X, out, (%e : {Bk.Book.read.go(rest, _) == Some{es} : Maybe<List<&2, Bk.Def>>}; h),
        Both{Equal.trans(Maybe<List<&2, Bk.Item>>, Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), Bk.Book.read.token(Word.to_nat(8n, t), On(us, Nil{}), b), Some{On(u, Nil{})}, acc_next(ts, us, t, b, a), f), loose_tok(t, b, ts, w, snd({Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{On(us, Nil{})} : Maybe<List<&2, Bk.Item>>}, Tr(Loose(ts)), a))}, c, o)

def one_end(+ts: R.Toks, -us: List<&2, Bk.Item>, -d: Bk.Def, +t: Word(8n), +b: Word(8n), +n: {Word.to_nat(8n, t) == 12n : Nat}, e: {us == Con{Bk.Item.def{d}, Nil{}} : List<&2, Bk.Item>}, +a: Acc(ts, us)) ->
  One(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), d):
  Both{Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), Bk.Book.read.done(Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}})), Some{Con{d, Nil{}}},
    run_done(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}),
    Equal.cong(Maybe<List<&2, Bk.Item>>, Maybe<List<&2, Bk.Def>>, m => Bk.Book.read.done(m), Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}), Some{Con{Bk.Item.defs{Con{d, Nil{}}}, Nil{}}},
      (%n : {Run(R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Bk.Book.read.token(_, On(Con{Bk.Item.def{d}, Nil{}}, Nil{}), b) : Maybe<List<&2, Bk.Item>>};
       acc_next(ts, Con{Bk.Item.def{d}, Nil{}}, t, b, (%e : Acc(ts, _); a))))),
    solid_onto(ts, Con{t, Con{b, Nil{}}}, snd({Run(R.Toks.onto(ts, Nil{}), Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{On(us, Nil{})} : Maybe<List<&2, Bk.Item>>}, Tr(Loose(ts)), a), (%Equal.sym(Nat, Word.to_nat(8n, t), 12n, n) : Tr(Solid.if(R.Tag.way(_), True{}, False{})); {==}))}

def cut_end(-us: List<&2, Bk.Item>, z: Sole<us>, +rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, +t: Word(8n), +b: Word(8n), +ts: R.Toks, +X: List<&2, Bk.Def>, +out: List<&2, List<&2, Word(8n)>>, +o: Each(out, X), +n: {Word.to_nat(8n, t) == 12n : Nat}, a: Acc(ts, us),
  h: {Bk.Book.read.go(rest, Bk.Book.read.defs(On(us, X))) == Some{es} : Maybe<List<&2, Bk.Def>>},
  rec: @us: List<&2, Bk.Item> -> @ts: R.Toks -> @X: List<&2, Bk.Def> -> @out: List<&2, List<&2, Word(8n)>> ->
    @h: {Bk.Book.read.go(rest, Some{On(us, X)}) == Some{es} : Maybe<List<&2, Bk.Def>>} -> @a: Acc(ts, us) -> @c: Tr(Clean(us)) -> @o: Each(out, X) ->
      Each.maybe(R.Cut.go(rest, R.Cut{ts, Some{out}}), es)) -> Each.maybe(R.Cut.go(rest, R.Cut.next(1n, t, b, R.Cut{ts, Some{out}})), es):
  match z:
    case Sole{+d, +e}:
      rec(Nil{}, R.Toks.none{}, Con{d, X}, Con{R.Toks.onto(ts, Con{t, Con{b, Nil{}}}), out}, (%e : {Bk.Book.read.go(rest, Bk.Book.read.defs(On(_, X))) == Some{es} : Maybe<List<&2, Bk.Def>>}; h),
        Both{{==}, {==}}, {==}, Both{one_end(ts, us, d, t, b, n, e, a), o})

def at_end(-us: List<&2, Bk.Item>, -X: List<&2, Bk.Def>, +rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, -b: Word(8n), -n: Nat, e: {n == 12n : Nat},
  h: {Bk.Book.read.go(rest, Bk.Book.read.token(n, On(us, X), b)) == Some{es} : Maybe<List<&2, Bk.Def>>}) -> {Bk.Book.read.go(rest, Bk.Book.read.defs(On(us, X))) == Some{es} : Maybe<List<&2, Bk.Def>>}:
  %e : {Bk.Book.read.go(rest, Bk.Book.read.token(_, On(us, X), b)) == Some{es} : Maybe<List<&2, Bk.Def>>}
  h

def cut_way(w: Nat, +us: List<&2, Bk.Item>, +rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, +t: Word(8n), +b: Word(8n), +ts: R.Toks, +X: List<&2, Bk.Def>, +out: List<&2, List<&2, Word(8n)>>, +o: Each(out, X), +ew: {R.Tag.way(Word.to_nat(8n, t)) == w : Nat}, +a: Acc(ts, us), +c: Tr(Clean(us)),
  +h: {Bk.Book.read.go(rest, Bk.Book.read.token(Word.to_nat(8n, t), On(us, X), b)) == Some{es} : Maybe<List<&2, Bk.Def>>},
  rec: @us: List<&2, Bk.Item> -> @ts: R.Toks -> @X: List<&2, Bk.Def> -> @out: List<&2, List<&2, Word(8n)>> ->
    @h: {Bk.Book.read.go(rest, Some{On(us, X)}) == Some{es} : Maybe<List<&2, Bk.Def>>} -> @a: Acc(ts, us) -> @c: Tr(Clean(us)) -> @o: Each(out, X) ->
      Each.maybe(R.Cut.go(rest, R.Cut{ts, Some{out}}), es)) -> Each.maybe(R.Cut.go(rest, R.Cut.next(w, t, b, R.Cut{ts, Some{out}})), es):
  match w:
    case 0n:
      cut_in(Bk.Book.read.token(Word.to_nat(8n, t), us, b), us, rest, es, t, b, ts, X, out, o, fst({Bk.Book.read.token(Word.to_nat(8n, t), On(us, X), b) == On.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b), X) : Maybe<List<&2, Bk.Item>>}, {Clean.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b)) == True{} : Bool}, on_token(Word.to_nat(8n, t), us, b, X, c, ew)), fst({Bk.Book.read.token(Word.to_nat(8n, t), On(us, Nil{}), b) == On.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b), Nil{}) : Maybe<List<&2, Bk.Item>>}, {Clean.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b)) == True{} : Bool}, on_token(Word.to_nat(8n, t), us, b, Nil{}, c, ew)),
        snd({Bk.Book.read.token(Word.to_nat(8n, t), On(us, X), b) == On.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b), X) : Maybe<List<&2, Bk.Item>>}, {Clean.maybe(Bk.Book.read.token(Word.to_nat(8n, t), us, b)) == True{} : Bool}, on_token(Word.to_nat(8n, t), us, b, X, c, ew)), a, ew, h, rec)
    case 1n:
      +n = way_end(Word.to_nat(8n, t), ew)
      +g = at_end(us, X, rest, es, b, Word.to_nat(8n, t), n, h)
      cut_end(us, sole(us, X, rest, es, rest, c, g), rest, es, t, b, ts, X, out, o, n, a, g, rec)
    case 2n+_:
      cut_none(rest, es, R.Cut{R.Toks.none{}, None{}}, {==})

def cut_go(xs: List<&2, Word(8n)>, +us: List<&2, Bk.Item>, +ts: R.Toks, +X: List<&2, Bk.Def>, +out: List<&2, List<&2, Word(8n)>>, -es: List<&2, Bk.Def>,
  +h: {Bk.Book.read.go(xs, Some{On(us, X)}) == Some{es} : Maybe<List<&2, Bk.Def>>}, a: Acc(ts, us), c: Tr(Clean(us)), o: Each(out, X)) -> Each.maybe(R.Cut.go(xs, R.Cut{ts, Some{out}}), es):
  match xs:
    case Nil{}:
      %done_is(us, X, es, h) : Each(out, _)
      o
    case Con{_, Nil{}}:
      Unit{}
    case Con{+t, Con{+b, +rest}}:
      cut_way(R.Tag.way(Word.to_nat(8n, t)), us, rest, es, t, b, ts, X, out, o, {==}, a, c, h, us2 => ts2 => X2 => out2 => h2 => a2 => c2 => o2 => cut_go(rest, us2, ts2, X2, out2, es, h2, a2, c2, o2))

def way_start(n: Nat, w: {R.Tag.way(n) == 2n : Nat}) -> {n == 11n : Nat}:
  match n:
    case 11n:
      {==}
    case 0n:
      two_no({0n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 1n:
      two_no({1n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 2n:
      two_no({2n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 3n:
      two_no({3n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 4n:
      two_no({4n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 5n:
      two_no({5n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 6n:
      two_no({6n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 7n:
      two_no({7n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 8n:
      two_no({8n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 9n:
      two_no({9n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 10n:
      two_no({10n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))
    case 12n:
      two_no({12n == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 1n, 2n, w))
    case 13n+p:
      two_no({13n+p == 11n : Nat}, Equal.cong(Nat, Maybe<&2, Nat>, x => Two(K.pred(x)), 0n, 2n, w))

def start_is(w: Nat, +n: Nat, -b: Word(8n), +rest: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, ew: {R.Tag.way(n) == w : Nat}, h: {Bk.Book.read.go(rest, Bk.Book.read.token(n, Nil{}, b)) == Some{es} : Maybe<List<&2, Bk.Def>>}) ->
  Each.maybe(R.Cut.start(w, rest), es):
  match w:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      cut_go(rest, Nil{}, R.Toks.none{}, Nil{}, Nil{}, es, (%way_start(n, ew) : {Bk.Book.read.go(rest, Bk.Book.read.token(_, Nil{}, b)) == Some{es} : Maybe<List<&2, Bk.Def>>}; h), Both{{==}, {==}}, {==}, Unit{})
    case 3n+_:
      Unit{}

# the cut of a book's bytes gives the bytes of its defs
def cut_is(bs: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, h: {Bk.Book.read(bs) == Some{es} : Maybe<List<&2, Bk.Def>>}) -> Each.maybe(R.Cut.of(bs), es):
  match bs h:
    case Nil{} h:
      Unit{}
    case Con{_, Nil{}} h:
      Unit{}
    case Con{+t, Con{b, +rest}} h:
      start_is(R.Tag.way(Word.to_nat(8n, t)), Word.to_nat(8n, t), b, rest, es, {==}, h)
