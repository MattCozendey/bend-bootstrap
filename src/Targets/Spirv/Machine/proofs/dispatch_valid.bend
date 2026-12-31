import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ./raws.bend as Rw
import ./tree.bend as Td
import ./dispatch_tree.bend as Dt
import ./module.bend as Mo

# The words of a dispatch are a valid module
# ==========================================
#
# ./dispatch_tree.bend says which instructions the words of a shader are. So the checks of the host are checks on these instructions, and not on the words. They are three
# parts here, so that our solver may compute each one alone.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# a shader with its constants, and the variable with the number of groups
type Whole is Data:
  Whole{n: U32, a: Sh.Code, t: Sh.Exp, b: Sh.Code, c: Sh.Code, ks: List<&2, U32>, id: U32}

# its instructions
def Raws(+s: Whole) -> List<&2, De.Raw>:
  match s:
    case Whole{+n, +a, +t, +b, +c, +ks, +id}:
      Dt.All.raws(n, a, t, b, c, ks, id)

# the id behind the last one
def Bound(+s: Whole) -> U32:
  match s:
    case Whole{n, +a, +t, +b, +c, ks, +id}:
      Tt.Code.next(c, Tt.Code.next(b, U32.inc(Tt.Exp.next(t, U32.add(Tt.Code.next(a, U32.inc(Dt.Last(U32.inc(id)))), 4)))))

def Module(+words: Nat, +s: Whole) -> Sx.Module:
  match s:
    case Whole{+n, +a, +t, +b, +c, +ks, +id}:
      Dt.Module(words, n, a, t, b, c, ks, id)

def Head(+s: Whole) -> Maybe<&2, De.Head>:
  De.Head.go(Raws(s), Some{De.Env.new()}, Nil{})

def Order(+s: Whole) -> Maybe<&2, Va.Order>:
  Va.Order.go(Raws(s), Some{Va.Order{0, Tr.Tree.none{}}}, Bound(s))

def Env(+s: Whole) -> De.Env:
  Va.Head.env(Maybe.default(&2, De.Head, Head(s), De.Head{De.Env.new(), Nil{}, Nil{}}))

def Ids(+s: Whole) -> Tr.Tree<Sx.Opc>:
  Va.Order.ids(Maybe.default(&2, Va.Order, Order(s), Va.Order{0, Tr.Tree.none{}}))

def All(+s: Whole) -> Va.Whole:
  Va.Whole{66816, Env(s), Ids(s), 13}

# The checks
# ----------

def is_ordered(+s: Whole) -> Bool:
  Bool.and(U32.is_lt(Bound(s), 4194304), Bool.and(Maybe.is_some(&2, De.Head, Head(s)), Maybe.is_some(&2, Va.Order, Order(s))))

def are_right(+s: Whole) -> Bool:
  Va.Raws.are_valid(Raws(s), All(s))

def has_globals(m: Sx.Module, +w: Va.Whole) -> Bool:
  match m:
    case Sx.Module{_, _, _, _, _, gs, _}:
      Va.Whole.has_globals(w, gs)

def has_funs(m: Sx.Module, +w: Va.Whole) -> Bool:
  match m:
    case Sx.Module{_, _, _, _, _, _, fs}:
      Va.Whole.has_funs(w, 13, fs)

def has_head(+s: Whole) -> Bool:
  +w = All(s)
  +rs = Raws(s)
  Bool.and(Nat.is_eq(Va.Raws.models(rs, 0n), 1n), Bool.and(Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Env(s))), Bool.and(has_globals(Module(0n, s), w), Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1}))))

def is_run(+s: Whole) -> Bool:
  has_funs(Module(0n, s), All(s))

# what is computed for a shader
def Checked(+s: Whole) -> Data:
  K.P2(Yes(is_ordered(s)), K.P2(Yes(are_right(s)), K.P2(Yes(has_head(s)), Yes(is_run(s)))))

# From the checks to the module
# -----------------------------

def six(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, x: Yes(a), y: Yes(Bool.and(b, Bool.and(c, Bool.and(d, e)))), z: Yes(f)) -> Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f)):
  match a b c d e f x y z:
    case True{} True{} True{} True{} True{} True{} _ _ _:
      {==}
    case False{} +b0 +c0 +d0 +e0 +f0 x0 _ _:
      K.ff(Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(False{}, b0), c0), d0), e0), f0)), x0)
    case True{} False{} +c0 +d0 +e0 +f0 _ y0 _:
      K.ff(Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(True{}, False{}), c0), d0), e0), f0)), y0)
    case True{} True{} False{} +d0 +e0 +f0 _ y0 _:
      K.ff(Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), False{}), d0), e0), f0)), y0)
    case True{} True{} True{} False{} +e0 +f0 _ y0 _:
      K.ff(Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), True{}), False{}), e0), f0)), y0)
    case True{} True{} True{} True{} False{} +f0 _ y0 _:
      K.ff(Yes(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(True{}, True{}), True{}), True{}), False{}), f0)), y0)
    case True{} True{} True{} True{} True{} False{} _ _ z0:
      z0

def whole(s: Whole, +words: Nat, +h: Checked(s)) -> Yes(Va.Whole.is_valid(All(s), Raws(s), Module(words, s))):
  match s h:
    case Whole{+n, +a, +t, +b, +c, +ks, +id} Tuple{_, Tuple{r, Tuple{g, f}}}:
      +s0 = {Whole{n, a, t, b, c, ks, id} : Whole}
      +w = All(s0)
      +rs = Raws(s0)
      six(are_right(s0), Nat.is_eq(Va.Raws.models(rs, 0n), 1n), Va.Whole.has_types(w, Va.Raws.capabilities(rs), Va.Env.types_list(Env(s0))), has_globals(Module(0n, s0), w), Va.Whole.has_modes(w, 13, Va.Raws.capabilities(rs), Sx.Three{1, 1, 1}), is_run(s0), r, g, f)

def head.is(m: Maybe<&2, De.Head>, h: Yes(Maybe.is_some(&2, De.Head, m))) -> {m == Some{Maybe.default(&2, De.Head, m, De.Head{De.Env.new(), Nil{}, Nil{}})} : Maybe<&2, De.Head>}:
  match m h:
    case Some{+x} _:
      {==}
    case None{} h0:
      K.ff({None{} == Some{De.Head{De.Env.new(), Nil{}, Nil{}}} : Maybe<&2, De.Head>}, h0)

def order.is(m: Maybe<&2, Va.Order>, h: Yes(Maybe.is_some(&2, Va.Order, m))) -> {m == Some{Maybe.default(&2, Va.Order, m, Va.Order{0, Tr.Tree.none{}})} : Maybe<&2, Va.Order>}:
  match m h:
    case Some{+x} _:
      {==}
    case None{} h0:
      K.ff({None{} == Some{Va.Order{0, Tr.Tree.none{}}} : Maybe<&2, Va.Order>}, h0)

def ok.of(+s: Whole, +h: Checked(s)) -> K.P2(Yes(U32.is_lt(Bound(s), 4194304)), Yes(Bool.and(Maybe.is_some(&2, De.Head, Head(s)), Maybe.is_some(&2, Va.Order, Order(s))))):
  +o = K.p2.fst(Yes(is_ordered(s)), K.P2(Yes(are_right(s)), K.P2(Yes(has_head(s)), Yes(is_run(s)))), h)
  +y = Bool.and(Maybe.is_some(&2, De.Head, Head(s)), Maybe.is_some(&2, Va.Order, Order(s)))
  (K.and.l(U32.is_lt(Bound(s), 4194304), y, o), K.and.r(U32.is_lt(Bound(s), 4194304), y, o))

def check(s: Whole, +words: Nat, +h: Checked(s)) -> Yes(Va.Module.check(Raws(s), 66816, Bound(s), Module(words, s))):
  match s h:
    case Whole{+n, +a, +t, +b, +c, +ks, +id} +h0:
      +s0 = {Whole{n, a, t, b, c, ks, id} : Whole}
      +ho = K.p2.snd(Yes(U32.is_lt(Bound(s0), 4194304)), Yes(Bool.and(Maybe.is_some(&2, De.Head, Head(s0)), Maybe.is_some(&2, Va.Order, Order(s0)))), ok.of(s0, h0))
      Mo.module.check.step(Raws(s0), 66816, Bound(s0), Module(words, s0), Maybe.default(&2, De.Head, Head(s0), De.Head{De.Env.new(), Nil{}, Nil{}}), Maybe.default(&2, Va.Order, Order(s0), Va.Order{0, Tr.Tree.none{}}),
        head.is(Head(s0), K.and.l(Maybe.is_some(&2, De.Head, Head(s0)), Maybe.is_some(&2, Va.Order, Order(s0)), ho)), order.is(Order(s0), K.and.r(Maybe.is_some(&2, De.Head, Head(s0)), Maybe.is_some(&2, Va.Order, Order(s0)), ho)), whole(s0, words, h0))

# the words w of the shader, whose instructions are those of s
def Reads(+w: List<&2, U32>, +s: Whole) -> Data:
  {De.Module.decode(w, [1852399981, 0]) == Some{Module(List.length(&2, U32, w), s)} : Maybe<&2, Sx.Module>}

def Words(+o: Sh.Out) -> List<&2, U32>:
  Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}

def valid.out(+o: Sh.Out, +s: Whole, +en: {Rw.Out.n(o) == Bound(s) : U32}, +hb: Yes(U32.is_lt(Bound(s), 4194304)), +hc: Yes(Va.Module.check(Raws(s), 66816, Bound(s), Module(List.length(&2, U32, Words(o)), s))), +hr: {De.Module.raws(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Raws(s)}} : Maybe<&2, List<&2, De.Raw>>}, +hd: Reads(Words(o), s)) ->
  Yes(Va.Module.is_valid(Words(o), [1852399981, 0])):
  +rest = List.reverse(&2, U32, Rw.Out.ws(o))
  +m = Module(List.length(&2, U32, Words(o)), s)
  Mo.valid.header(Rw.Out.n(o), rest, Raws(s), m,
    (%Equal.sym(U32, Rw.Out.n(o), Bound(s), en) : Yes(U32.is_lt(_, 4194304)); hb),
    hr, hd, (%Equal.sym(U32, Rw.Out.n(o), Bound(s), en) : Yes(Va.Module.check(Raws(s), 66816, _, m)); hc))

def bound.is(-o: Sh.Out, -n: U32, -out: List<&2, De.Raw> -> List<&2, De.Raw>, h: Rw.Out.ok(o, n, out)) -> {Rw.Out.n(o) == n : U32}:
  (e, _) = h
  e

# LEMMA: the words w of a shader are a valid module when the host's check of its instructions holds
def valid.by(+w: List<&2, U32>, +n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32, +ew: {w == Sh.Dispatch.put(n, a, t, b, c, ks) : List<&2, U32>},
  +ei: {U32.add(U32.add(U32.add(18, U32.from_nat(List.length(&2, U32, ks))), n), 2) == id : U32}, +wa: Yes(Rw.SwOk(a)), +wb: Yes(Rw.SwOk(b)), +wc: Yes(Rw.SwOk(c)), +hd: Reads(w, Whole{n, a, t, b, c, ks, id}),
  +hb: Yes(U32.is_lt(Bound(Whole{n, a, t, b, c, ks, id}), 4194304)), +hc: Yes(Va.Module.check(Raws(Whole{n, a, t, b, c, ks, id}), 66816, Bound(Whole{n, a, t, b, c, ks, id}), Module(List.length(&2, U32, w), Whole{n, a, t, b, c, ks, id})))) -> Yes(Va.Module.is_valid(w, [1852399981, 0])):
  +o = Dt.Made(n, a, t, b, c, ks, id)
  +s = {Whole{n, a, t, b, c, ks, id} : Whole}
  +ids = Tt.Ids.of(ks)
  +l = U32.inc(id)
  +e = Equal.trans(List<&2, U32>, w, Sh.Dispatch.put(n, a, t, b, c, ks), Words(o), ew,
    Equal.trans(List<&2, U32>, Sh.Dispatch.put(n, a, t, b, c, ks), Sh.Out.words(o), Words(o), (%ei : {Sh.Dispatch.put(n, a, t, b, c, ks) == Sh.Out.words(Dt.Made(n, a, t, b, c, ks, _)) : List<&2, U32>}; {==}), Td.out.words.eq(o)))
  %Equal.sym(List<&2, U32>, w, Words(o), e) : Yes(Va.Module.is_valid(_, [1852399981, 0]))
  valid.out(o, s,
    bound.is(o, Bound(s), r => Dt.Front.raws(id, Rw.Consts.raws(ks, 18, Dt.Inputs.raws(id, Dt.Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, id, l,
      Rw.Code.raws(a, ids, U32.inc(Dt.Last(l)), 0, 0, Rw.Loop.raws(Tt.Code.next(a, U32.inc(Dt.Last(l))), t, b, c, ids, r)))))), Dt.made.ok(n, a, t, b, c, ks, id, wa, wb, wc)),
    hb, (%e : Yes(Va.Module.check(Raws(s), 66816, Bound(s), Module(List.length(&2, U32, _), s))); hc),
    Dt.raws(o, Bound(s), r => Dt.Front.raws(id, Rw.Consts.raws(ks, 18, Dt.Inputs.raws(id, Dt.Start.raws(U32.to_nat(U32.add(n, 2)), U32.to_nat(n), n, ids, id, l,
      Rw.Code.raws(a, ids, U32.inc(Dt.Last(l)), 0, 0, Rw.Loop.raws(Tt.Code.next(a, U32.inc(Dt.Last(l))), t, b, c, ids, r)))))), Raws(s), {==}, Dt.made.ok(n, a, t, b, c, ks, id, wa, wb, wc)),
    (%e : Reads(_, s); hd))

# LAW: and so when the checks above are computed
def valid(+w: List<&2, U32>, +n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ks: List<&2, U32>, +id: U32, +ew: {w == Sh.Dispatch.put(n, a, t, b, c, ks) : List<&2, U32>},
  +ei: {U32.add(U32.add(U32.add(18, U32.from_nat(List.length(&2, U32, ks))), n), 2) == id : U32}, +wa: Yes(Rw.SwOk(a)), +wb: Yes(Rw.SwOk(b)), +wc: Yes(Rw.SwOk(c)), +hd: Reads(w, Whole{n, a, t, b, c, ks, id}),
  +h: Checked(Whole{n, a, t, b, c, ks, id})) -> Yes(Va.Module.is_valid(w, [1852399981, 0])):
  +s = {Whole{n, a, t, b, c, ks, id} : Whole}
  valid.by(w, n, a, t, b, c, ks, id, ew, ei, wa, wb, wc, hd, K.p2.fst(Yes(U32.is_lt(Bound(s), 4194304)), Yes(Bool.and(Maybe.is_some(&2, De.Head, Head(s)), Maybe.is_some(&2, Va.Order, Order(s)))), ok.of(s, h)), check(s, List.length(&2, U32, w), h))
