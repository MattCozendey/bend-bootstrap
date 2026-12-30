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

# The words of the machine are a valid SPIR-V module
def valid() -> {Va.Module.is_valid(Ma.Machine.words(), [1852399981, 0]) == True{} : Bool}:
  +s = Ma.Machine.shader()
  +a = Ks.A(s)
  +t = Ks.T(s)
  +z = Ks.Z(s)
  valid.of(Ma.Machine.words(), Rw.Shader.out(a, t, Ma.Turn(), z),
    Rw.Shader.raws(a, t, Ma.Turn(), z), Tt.Shader.module(List.length(&2, U32, Ma.Machine.words()), s),
    Rw.machine.words.eq(), {==}, Rw.machine.raws(), Tf.tree(), {==})
