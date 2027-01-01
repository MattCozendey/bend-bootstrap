import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./slice.bend as Sc
import ./slice_touched.bend as Sl
import ./slice_zones.bend as Zn
import ./together.bend as T
import ./together_marks.bend as Ma
import ./touched.bend as To
import ./touched_there.bend as Th
import ./zones.bend as Zo

# A turn of a lane stays in the zones of the lane
# ===============================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# whether each site is in a buffer that there is, and writes no word of the program: the text of a code says it, so the solver computes it
def Sites.fair(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, +b, _}, rest}:
      (Sc.Buffer.is_known(b) && (Bool.not(w) || Bool.not(U32.is_eq(b, 3)))) && Sites.fair(rest)

def fair.one(ss: To.Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +o: Yes(Sites.fair(ss)), h: To.One.of(ss, t, n, ws, ds)) -> Yes(Zn.Fair(t)):
  match ss t h:
    case Nil{} T.Touch{+w, +b, +i} z:
      Empty.absurd(Yes(Zn.Fair(T.Touch{w, b, i})), z)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+w, +b, +i} Inl{((ew, eb), _)}:
      %Equal.sym(Bool, w, v, ew) : Yes(Sc.Buffer.is_known(b) && (Bool.not(_) || Bool.not(U32.is_eq(b, 3))))
      %Equal.sym(U32, b, c, eb) : Yes(Sc.Buffer.is_known(_) && (Bool.not(v) || Bool.not(U32.is_eq(_, 3))))
      K.and.l(Sc.Buffer.is_known(c) && (Bool.not(v) || Bool.not(U32.is_eq(c, 3))), Sites.fair(rest), o)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+w, +b, +i} Inr{z}:
      fair.one(rest, T.Touch{w, b, i}, n, ws, ds, K.and.r(Sc.Buffer.is_known(c) && (Bool.not(v) || Bool.not(U32.is_eq(c, 3))), Sites.fair(rest), o), z)

def fair(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, +o: Yes(Sites.fair(ss)), h: To.All.reached(ts, ss, fs, n, vs)) -> Zn.All.fair(ts):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{(+ws, (+ds, (_, a))), r}:
      (fair.one(ss, t, n, ws, ds, o, a), fair(rest, ss, fs, n, vs, o, r))

# a code leaves each of no variables
def leaves.none(c: Sh.Code) -> Yes(To.Code.leaves(c, Nil{})):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, _, d}:
      leaves.none(d)
    case Sh.Code.put{_, _, _, d}:
      leaves.none(d)
    case Sh.Code.if{_, +a, +b, +d}:
      K.and.i(To.Code.leaves(a, Nil{}), To.Code.leaves(b, Nil{}) && To.Code.leaves(d, Nil{}), leaves.none(a), K.and.i(To.Code.leaves(b, Nil{}), To.Code.leaves(d, Nil{}), leaves.none(b), leaves.none(d)))
    case Sh.Code.switch{_, +a, +d}:
      K.and.i(To.Code.leaves(a, Nil{}), To.Code.leaves(d, Nil{}), leaves.none(a), leaves.none(d))
    case Sh.Code.case{+a, +d}:
      K.and.i(To.Code.leaves(a, Nil{}), To.Code.leaves(d, Nil{}), leaves.none(a), leaves.none(d))

# LAW: when c means something on the view v of the lane l, all that its slice touches is in the slice, or a read of the program, or in the zones hs for the memory and the arrays. So hs
# is all that is left to say of c. size: the words of the slice, code: those of the program
def lane(+c: Sh.Code, +l: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +code: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +hs: Zo.Zones(),
  +fits: Yes(N.fits(Nu.n32(), size)), +end: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(start), U32.to_nat(Gr.U(size))))), +local: Yes(Sc.Code.is_local(c)), +o: Yes(Sites.fair(To.Code.sites(c, Nil{}))),
  +base: Sc.Based(vs, start), +view: Sc.View(v, bs, start, size), +e0: {Tr.Tree.get(U32, Ma.Sizes(v), 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, Ma.Sizes(v), 3) == Some{code} : Maybe<&2, U32>},
  +run: {Me.Code.run(c, n, k, i, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, h: Zn.Heap(T.Code.touches(c, n, k, i, vs, v), hs)) ->
  Zo.Inside(T.Code.touches(G.Group.slice(c), l, k, i, vs, bs), Zn.Zones(start, Gr.U(size), code, hs)):
  %Equal.sym(T.Touches(), T.Code.touches(G.Group.slice(c), l, k, i, vs, bs), Sl.Moved(T.Code.touches(c, n, k, i, vs, v), start),
    Sl.code(c, l, n, k, i, vs, v, bs, start, size, ws, u, fits, local, base, view, run)) : Zo.Inside(_, Zn.Zones(start, Gr.U(size), code, hs))
  Zn.moved(T.Code.touches(c, n, k, i, vs, v), start, Gr.U(size), code, hs, Ma.Sizes(v), end, e0, e3, Th.code(c, n, k, i, vs, v, Ma.Sizes(v), Me.St{ws, u}, run, {==}),
    fair(T.Code.touches(c, n, k, i, vs, v), To.Code.sites(c, Nil{}), Nil{}, n, vs, o, To.code(c, Nil{}, n, k, i, Nil{}, vs, vs, v, leaves.none(c), Unit{})), h)
