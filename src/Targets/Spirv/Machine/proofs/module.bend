import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./raws.bend as Rw
import ./tree.bend as Tf
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K

# The decoder and the raw instruction stream already have independent proofs.
# Keep them symbolic while checking the header, and reduce only the validator
# on the decoded machine. This keeps word emission out of the conversion.
def valid.header(+bound: U32, +rest: List<&2, U32>, +rs: List<&2, De.Raw>, +m: Sx.Module,
  hb: {U32.is_lt(bound, 4194304) == True{} : Bool},
  hr: {De.Module.raws(rest) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}} : Maybe<&2, List<&2, De.Raw>>},
  hd: {De.Module.decode(Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>},
  hc: {Va.Module.check(rs, 66816, bound, m) == True{} : Bool}) ->
  {Va.Module.is_valid(Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}, [1852399981, 0]) == True{} : Bool}:
  +ws : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{bound, Con{0, rest}}}}}
  %Equal.sym(Bool, U32.is_lt(bound, 4194304), True{}, hb) :
    {Bool.and(_, Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, De.Module.raws(rest), rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0]))))) == True{} : Bool}
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(rest), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}}, hr) :
    {Va.Maybe.holds(Maybe.bind(&2, List<&2, De.Raw>, Bool, _, rs0 => Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(Va.Raws.tail(rs0), 66816, bound, x), De.Module.decode(ws, [1852399981, 0])))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Module>, De.Module.decode(ws, [1852399981, 0]), Some{m}, hd) :
    {Va.Maybe.holds(Maybe.map(&2, Sx.Module, Bool, x => Va.Module.check(rs, 66816, bound, x), _)) == True{} : Bool}
  hc

def valid.ws.eq(+ws: List<&2, U32>, +o: Sh.Out, ew: {ws == Sh.Out.words(o) : List<&2, U32>}, ebound: {Rw.Out.n(o) == 2722 : U32}) ->
  {ws == Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}:
  +rhs : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{2722, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}
  %Equal.sym(List<&2, U32>, ws, Sh.Out.words(o), ew) : {_ == rhs : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Sh.Out.words(o), Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}, Tf.out.words.eq(o)) : {_ == rhs : List<&2, U32>}
  %Equal.sym(U32, Rw.Out.n(o), 2722, ebound) : {Con{119734787, Con{66816, Con{0, Con{_, Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} == rhs : List<&2, U32>}
  {==}

def valid.of(+ws: List<&2, U32>, +o: Sh.Out, +rs: List<&2, De.Raw>, +m: Sx.Module,
  ew: {ws == Sh.Out.words(o) : List<&2, U32>},
  eb: {Rw.Out.n(o) == 2722 : U32},
  hr: {De.Module.raws(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}} : Maybe<&2, List<&2, De.Raw>>},
  hd: {De.Module.decode(ws, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>},
  hc: {Va.Module.check(rs, 66816, 2722, m) == True{} : Bool}) ->
  {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool}:
  +rest = List.reverse(&2, U32, Rw.Out.ws(o))
  +words : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{2722, Con{0, rest}}}}}
  +e = valid.ws.eq(ws, o, ew, eb)
  %Equal.sym(List<&2, U32>, ws, words, e) : {Va.Module.is_valid(_, [1852399981, 0]) == True{} : Bool}
  valid.header(2722, rest, rs, m, {==}, hr,
    (%e : {De.Module.decode(_, [1852399981, 0]) == Some{m} : Maybe<&2, Sx.Module>}; hd), hc)

# The check of the machine, one part in each def: a checker has a limit for the steps of one comparison
# -----------------------------------------------------------------------------------------------------

def Raws() -> List<&2, De.Raw>:
  Rw.Shader.raws(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))

def Mod() -> Sx.Module:
  Tt.Shader.module(List.length(&2, U32, Ma.Machine.words()), Ma.Machine.shader())

def Head.get(m: Maybe<&2, De.Head>) -> De.Head:
  Maybe.default(&2, De.Head, m, De.Head{De.Env.new(), Nil{}, Nil{}})

def Ids(+rs: List<&2, De.Raw>, +bound: U32) -> Maybe<&2, Va.Order>:
  Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, bound)

def Order.get(m: Maybe<&2, Va.Order>) -> Va.Order:
  Maybe.default(&2, Va.Order, m, Va.Order{0, Tr.Tree.none{}})

def Mod.size(m: Sx.Module) -> Sx.Three:
  match m:
    case Sx.Module{_, _, size, _, _, _, _}:
      size

def Mod.globals(m: Sx.Module) -> List<&2, Sx.Global>:
  match m:
    case Sx.Module{_, _, _, _, _, gs, _}:
      gs

def Mod.funs(m: Sx.Module) -> List<&2, Sx.Fun>:
  match m:
    case Sx.Module{_, _, _, _, _, _, fs}:
      fs

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def some.get.head(m: Maybe<&2, De.Head>, h: Yes(Maybe.is_some(&2, De.Head, m))) -> {m == Some{Head.get(m)} : Maybe<&2, De.Head>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{Head.get(None{})} : Maybe<&2, De.Head>}, h)

def some.get.order(m: Maybe<&2, Va.Order>, h: Yes(Maybe.is_some(&2, Va.Order, m))) -> {m == Some{Order.get(m)} : Maybe<&2, Va.Order>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({None{} == Some{Order.get(None{})} : Maybe<&2, Va.Order>}, h)

def whole.of(+w: Va.Whole, +rs: List<&2, De.Raw>, m: Sx.Module,
  h1: Yes(Va.Raws.are_valid(rs, w)), h2: Yes(Nat.is_eq(Va.Raws.models(rs, 0n), 1n)), h3: Yes(Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Va.Whole.env(w)))),
  h4: Yes(Va.Whole.has_globals(w, Mod.globals(m))), h5: Yes(Va.Whole.has_modes(w, Va.Module.entry(m), Va.Raws.capabilities(rs), Mod.size(m))), h6: Yes(Va.Whole.has_funs(w, Va.Module.entry(m), Mod.funs(m)))) ->
  Yes(Va.Whole.is_valid(w, rs, m)):
  match m:
    case Sx.Module{_, +f, +size, _, _, +gs, +fs}:
      +a = Va.Raws.are_valid(rs, w)
      +b = Nat.is_eq(Va.Raws.models(rs, 0n), 1n)
      +c = Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Va.Whole.env(w)))
      +d = Va.Whole.has_globals(w, gs)
      +e = Va.Whole.has_modes(w, f, Va.Raws.capabilities(rs), size)
      K.and.i(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), Va.Whole.has_funs(w, f, fs),
        K.and.i(Bool.and(Bool.and(Bool.and(a, b), c), d), e, K.and.i(Bool.and(Bool.and(a, b), c), d, K.and.i(Bool.and(a, b), c, K.and.i(a, b, h1, h2), h3), h4), h5), h6)

def check.of(+rs: List<&2, De.Raw>, +v: U32, +bound: U32, +m: Sx.Module, +h: De.Head, +o: Va.Order, eh: {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{h} : Maybe<&2, De.Head>},
  eo: {Ids(rs, bound) == Some{o} : Maybe<&2, Va.Order>}, w: Yes(Va.Whole.is_valid(Va.Whole{v, Va.Head.env(h), Va.Order.ids(o), Va.Module.entry(m)}, rs, m))) -> Yes(Va.Module.check(rs, v, bound, m)):
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(rs, Some{De.Env.new()}, Nil{}), Some{h}, eh) :
    Yes(Va.Maybe.holds(Maybe.bind(&2, De.Head, Bool, _, x => Maybe.map(&2, Va.Order, Bool,
      y => Va.Whole.is_valid(Va.Whole{v, Va.Head.env(x), Va.Order.ids(y), Va.Module.entry(m)}, rs, m), Va.Order.go(rs, Some{Va.Order{0, Tr.Tree.none{}}}, bound)))))
  %Equal.sym(Maybe<&2, Va.Order>, Ids(rs, bound), Some{o}, eo) :
    Yes(Va.Maybe.holds(Maybe.map(&2, Va.Order, Bool, y => Va.Whole.is_valid(Va.Whole{v, Va.Head.env(h), Va.Order.ids(y), Va.Module.entry(m)}, rs, m), _)))
  w

def part.head() -> Yes(Maybe.is_some(&2, De.Head, De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))):
  {==}

def part.order() -> Yes(Maybe.is_some(&2, Va.Order, Ids(Raws(), 2722))):
  {==}

def part.raws() -> Yes(Va.Raws.are_valid(Raws(), Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())})):
  {==}

def part.models() -> Yes(Nat.is_eq(Va.Raws.models(Raws(), 0n), 1n)):
  {==}

def part.types() -> Yes(Va.Whole.has_types(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())}, Va.Raws.capabilities(Raws()), Va.Env.types_list(Va.Whole.env(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())})))):
  {==}

def part.globals() -> Yes(Va.Whole.has_globals(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())}, Mod.globals(Mod()))):
  {==}

def part.modes() -> Yes(Va.Whole.has_modes(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())}, Va.Module.entry(Mod()), Va.Raws.capabilities(Raws()), Mod.size(Mod()))):
  {==}

def part.funs() -> Yes(Va.Whole.has_funs(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())}, Va.Module.entry(Mod()), Mod.funs(Mod()))):
  {==}

def bound.is() -> {Rw.Out.n(Rw.Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()))) == 2722 : U32}:
  {==}

# u: with a variable in its context a checker compares by name
def valid.at(-u: Unit) -> {Va.Module.is_valid(Ma.Machine.words(), [1852399981, 0]) == True{} : Bool}:
  valid.of(Ma.Machine.words(), Rw.Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())), Raws(), Mod(),
    Rw.machine.words.eq(), bound.is(), Rw.machine.raws(), Tf.tree(),
    check.of(Raws(), 66816, 2722, Mod(), Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{})), Order.get(Ids(Raws(), 2722)), some.get.head(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}), part.head()), some.get.order(Ids(Raws(), 2722), part.order()),
      whole.of(Va.Whole{66816, Va.Head.env(Head.get(De.Head.go(Raws(), Some{De.Env.new()}, Nil{}))), Va.Order.ids(Order.get(Ids(Raws(), 2722))), Va.Module.entry(Mod())}, Raws(), Mod(), part.raws(), part.models(), part.types(), part.globals(), part.modes(), part.funs())))

# The words of the machine are a valid SPIR-V module
def valid() -> {Va.Module.is_valid(Ma.Machine.words(), [1852399981, 0]) == True{} : Bool}:
  valid.at(Unit{})
