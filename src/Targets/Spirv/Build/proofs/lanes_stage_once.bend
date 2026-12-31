# A lane decides once
# ===================
#
# From the stage 9, in which it decides, a lane never comes to the stage 9 again in the same dispatch: the code of ../../Machine/group.bend behind the boards gives the variable Stage only 0, 10, 11 and 12, and with one of these no
# pass reads the boards. So the passes from one state to the one in which the lane decides have only one end (ends).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_facts.bend as Kf
import ../../Machine/proofs/constants_set.bend as Cs
import ../../Machine/proofs/areas_eval.bend as V
import ./lanes_lane.bend as L
import ./lanes_owner_pass.bend as Po

# the stages behind the boards
def Late() -> List<&2, U32>:
  [0, 10, 11, 12]

def Is.late(+x: Me.St) -> Data:
  Cs.One(C.St.vs(x), G.Stage(), Late())

def Runs(+c: Sh.Code, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  {T.Code(c, n, C.St.vs(x), C.St.bs(x)) == Some{y} : Maybe<&2, Me.St>}

def turns() -> {Cs.Sets(G.Group.slice(G.Group.turn()), G.Stage(), Late()) == True{} : Bool}:
  {==}

def decides() -> {Cs.Sets(G.Group.slice(Po.Decides()), G.Stage(), Late()) == True{} : Bool}:
  {==}

# from a stage behind the boards
# ------------------------------

def stage.at(+s: U32, +vs: List<&2, U32>, +n: U32, +bs: Mm.Buffers, +h: Bt.Vars.has(vs, G.Stage(), s)) -> {V.Num(Ma.Lt(G.V(G.Stage()), G.K(9)), n, vs, bs) == Some{Me.Bit(U32.is_lt(s, 9))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{s}, h) : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.lt{}, y, 9)) == Some{Me.Bit(U32.is_lt(s, 9))} : Maybe<&2, U32>}
  {==}

# with the stage 0 the pass is a turn
def zero(+n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), 0), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, +o: Is.late(x)) -> Is.late(y):
  +vs = C.St.vs(x)
  +bs = C.St.bs(x)
  Cs.sets(G.Group.slice(G.Group.turn()), G.Stage(), Late(), n, 0, 0, vs, bs, y, turns(), Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.turn(), n, vs, bs), T.Code(G.Group.pass(), n, vs, bs), Some{y},
    Equal.sym(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(G.Group.turn(), n, vs, bs), Po.choose(0, G.V(G.Stage()), Po.Stages(), G.Group.turn(), n, vs, bs, False{}, h, {==})), run), o)

# with another one it neither turns nor reads the boards
def other(+s: U32, +n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), s), +a: {U32.is_ne(s, 0) == True{} : Bool}, +b: {U32.is_ne(Me.Bit(U32.is_lt(s, 9)), 0) == False{} : Bool}, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, +o: Is.late(x)) -> Is.late(y):
  +vs = C.St.vs(x)
  +bs = C.St.bs(x)
  +e1 = {Po.choose(s, G.V(G.Stage()), Po.Stages(), G.Group.turn(), n, vs, bs, True{}, h, a) : {T.Code(G.Group.pass(), n, vs, bs) == T.Code(Po.Stages(), n, vs, bs) : Maybe<&2, Me.St>}}
  +e2 = {Po.choose(Me.Bit(U32.is_lt(s, 9)), Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Po.Decides(), n, vs, bs, False{}, stage.at(s, vs, n, bs, h), b) : {T.Code(Po.Stages(), n, vs, bs) == T.Code(Po.Decides(), n, vs, bs) : Maybe<&2, Me.St>}}
  Cs.sets(G.Group.slice(Po.Decides()), G.Stage(), Late(), n, 0, 0, vs, bs, y, decides(), Equal.trans(Maybe<&2, Me.St>, T.Code(Po.Decides(), n, vs, bs), T.Code(G.Group.pass(), n, vs, bs), Some{y},
    Equal.sym(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(Po.Decides(), n, vs, bs), Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(Po.Stages(), n, vs, bs), T.Code(Po.Decides(), n, vs, bs), e1, e2)), run), o)

def by.stage(+s: U32, +n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), s), g: Kn.Has(Late(), s, 0), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, +o: Is.late(x)) -> Is.late(y):
  match g:
    case Inl{+e}:
      zero(n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), run, o)
    case Inr{Inl{+e}}:
      other(10, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case Inr{Inr{Inl{+e}}}:
      other(11, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case Inr{Inr{Inr{Inl{+e}}}}:
      other(12, n, x, y, (%e : Bt.Vars.has(C.St.vs(x), G.Stage(), _); h), {==}, {==}, run, o)
    case Inr{Inr{Inr{Inr{z}}}}:
      Empty.absurd(Is.late(y), z)

def late.of(+n: U32, +x: Me.St, +y: Me.St, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, +o: Is.late(x), h: Is.late(x)) -> Is.late(y):
  match h:
    case (+s, (+e, +a)):
      by.stage(s, n, x, y, e, Kf.among(Late(), s, s, 0, a, Equal.sym(U32, U32.add(0, s), s, Gr.zero.l(s))), run, o)

# LEMMA. One pass
def late(+n: U32, +x: Me.St, +y: Me.St, +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}, +o: Is.late(x)) -> Is.late(y):
  late.of(n, x, y, run, o, o)

# The pass in which it decides
# ----------------------------

# what comes after the first assignment
def Behind(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.set{_, _, d}:
      d
    case d:
      d

def behind() -> {Cs.Sets(Behind(G.Group.slice(G.Group.decide())), G.Stage(), Late()) == True{} : Bool}:
  {==}

def begun(+vs: List<&2, U32>, +h: Bt.Vars.has(vs, G.Stage(), 9)) -> Cs.One(Bs.W(vs, G.Stage(), 0), G.Stage(), Late()):
  (0, (Bs.with.same(vs, G.Stage(), 0, 0, 9, h), {==}))

# LEMMA
def decided(+n: U32, +x: Me.St, +y: Me.St, +h: Bt.Vars.has(C.St.vs(x), G.Stage(), 9), +run: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}) -> Is.late(y):
  +vs = C.St.vs(x)
  +bs = C.St.bs(x)
  Cs.sets(Behind(G.Group.slice(G.Group.decide())), G.Stage(), Late(), n, 0, 0, Bs.W(vs, G.Stage(), 0), bs, y, behind(), Equal.trans(Maybe<&2, Me.St>, T.Code(G.Group.decide(), n, vs, bs), T.Code(G.Group.pass(), n, vs, bs), Some{y},
    Equal.sym(Maybe<&2, Me.St>, T.Code(G.Group.pass(), n, vs, bs), T.Code(G.Group.decide(), n, vs, bs), Po.pass(n, vs, bs, h)), run), begun(vs, h))

# All passes
# ----------

def lates(j: Nat, +n: U32, +x: Me.St, +y: Me.St, o: Is.late(x), h: L.Passes(j, n, x, y)) -> Is.late(y):
  match j h:
    case 0n +e:
      %e : Is.late(_)
      o
    case 1n+(+i) Tuple{+z, Tuple{Tuple{_, +run}, ps}}:
      lates(i, n, z, y, late(n, x, z, run, o), ps)

def no.nine(-G: Type, +y: Me.St, +h: Bt.Vars.has(C.St.vs(y), G.Stage(), 9), o: Is.late(y)) -> G:
  match o:
    case (+s, (+e, +a)):
      K.ff(G, (%K.some.inj(U32, s, 9, Equal.trans(Maybe<&2, U32>, Some{s}, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{9}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{s}, e), h)) : {Kn.Among(Late(), _) == True{} : Bool}; a))

# LEMMA. After its decision a lane does not decide again
def once(-G: Type, +j: Nat, +n: U32, +x: Me.St, +y: Me.St, +hx: Bt.Vars.has(C.St.vs(x), G.Stage(), 9), +hy: Bt.Vars.has(C.St.vs(y), G.Stage(), 9), h: L.Passes(1n+j, n, x, y)) -> G:
  match h:
    case (+z, ((_, +run), ps)):
      no.nine(G, y, hy, lates(j, n, z, y, decided(n, x, z, hx, run), ps))

def one.end(+m: Maybe<&2, Me.St>, +y: Me.St, +z: Me.St, +a: {m == Some{y} : Maybe<&2, Me.St>}, +b: {m == Some{z} : Maybe<&2, Me.St>}) -> {y == z : Me.St}:
  K.some.inj(Me.St, y, z, Equal.trans(Maybe<&2, Me.St>, Some{y}, m, Some{z}, Equal.sym(Maybe<&2, Me.St>, m, Some{y}, a), b))

# LAW. From x a lane comes to one state in which it decides
def ends(i: Nat, j: Nat, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +hy: Bt.Vars.has(C.St.vs(y), G.Stage(), 9), +hz: Bt.Vars.has(C.St.vs(z), G.Stage(), 9), a: L.Passes(i, n, x, y), b: L.Passes(j, n, x, z)) -> {y == z : Me.St}:
  match i j a b:
    case 0n 0n +e +f:
      Equal.trans(Me.St, y, x, z, Equal.sym(Me.St, x, y, e), f)
    case 0n 1n+(+q) +e +p:
      once({y == z : Me.St}, q, n, x, z, (%Equal.sym(Me.St, x, y, e) : Bt.Vars.has(C.St.vs(_), G.Stage(), 9); hy), hz, p)
    case 1n+(+q) 0n +p +e:
      once({y == z : Me.St}, q, n, x, y, (%Equal.sym(Me.St, x, z, e) : Bt.Vars.has(C.St.vs(_), G.Stage(), 9); hz), hy, p)
    case 1n+(+q) 1n+(+r) Tuple{+u, Tuple{Tuple{_, +ra}, pa}} Tuple{+w, Tuple{Tuple{_, +rb}, pb}}:
      ends(q, r, n, u, y, z, hy, hz, pa, (%Equal.sym(Me.St, u, w, one.end(L.Run(Pa.Pass(), n, x), u, w, ra, rb)) : L.Passes(r, n, _, z); pb))
