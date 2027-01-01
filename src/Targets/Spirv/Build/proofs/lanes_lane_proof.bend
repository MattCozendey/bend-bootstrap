# A lane that has its turn: Lane.law from the laws of its passes
# ==============================================================
#
# The proof of L.Lane.law (lanes_lane.bend) from L.Start.law, L.Decide.laws, L.Back.law and L.Turn.laws. Every kind of pass takes a state of the lane to a state of the lane. So each pass that the loop comes to has a
# meaning, and Pa.Ends.law says that the loop ends. It can end only in Over, and there Rests gives the state after this lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_start.bend as Ps
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L

# One law of many
# ---------------

def way(q: L.Way, laws: L.Decide.laws()) -> L.Decide.law(q):
  match q laws:
    case L.Way.owner{} Tuple{a, _}:
      a
    case L.Way.away{} Tuple{_, Tuple{a, _}}:
      a
    case L.Way.enters{} Tuple{_, Tuple{_, Tuple{a, _}}}:
      a
    case L.Way.leaves{} Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a
    case L.Way.ended{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a
    case L.Way.works{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a
    case L.Way.idle{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}:
      a

def deed(q: L.Deed, laws: L.Turn.laws()) -> L.Turn.law(q):
  match q laws:
    case L.Deed.fails{} Tuple{a, _}:
      a
    case L.Deed.plain{} Tuple{_, Tuple{a, _}}:
      a
    case L.Deed.arrays{} Tuple{_, Tuple{_, Tuple{a, _}}}:
      a
    case L.Deed.bulk{} Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a
    case L.Deed.pushes{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a
    case L.Deed.asks{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a
    case L.Deed.again{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      a
    case L.Deed.returns{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}:
      a
    case L.Deed.inner{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}:
      a
    case L.Deed.collected{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}:
      a
    case L.Deed.last{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}:
      a
    case L.Deed.calls{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}:
      a
    case L.Deed.notes{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}:
      a
    case L.Deed.skips{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}:
      a
    case L.Deed.joins{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}:
      a
    case L.Deed.says{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}:
      a
    case L.Deed.adopts{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.pops{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.gets{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.leaves{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.parks{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.beside{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.learns{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.lates{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.halts{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.wants{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      a
    case L.Deed.shows{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}}}}}:
      a

# The loop
# --------

def Loop(+k: Nat, +n: U32, +x: Me.St) -> Maybe<&2, Me.St>:
  Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, C.St.vs(x), C.St.bs(x))

def Fine(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Pa.Fine(k, Pa.Test(), Pa.Pass(), n, C.St.vs(x), C.St.bs(x))

# the loop ends in a state where the lane may end, or it needs more passes, and each one so far had a meaning
def Out(+k: Nat, +h: L.Here, +x: Me.St) -> Type:
  L.OneOf(Sigma<&2, &1, Me.St, y => {Loop(k, L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & L.Saved(True{}, h, y)>, Gc.And(Fine(k, L.Here.n(h), x), {Loop(k, L.Here.n(h), x) == None{} : Maybe<&2, Me.St>}))

def loop.ends(k: Nat, +n: U32, x: Me.St, +e: L.Stopped(n, x)) -> {Loop(k, n, x) == Some{x} : Maybe<&2, Me.St>}:
  match k x e:
    case 0n Me.St{+vs, +bs} +e:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Pa.Test(), n, vs, bs), Some{0}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      {==}
    case 1n++p Me.St{+vs, +bs} +e:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Pa.Test(), n, vs, bs), Some{0}, e) :
        {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)), Some{Me.St{vs, bs}})) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
      {==}

def loop.none(+n: U32, x: Me.St, z: Me.St, h: L.Pass(n, x, z)) -> Gc.And(Fine(0n, n, x), {Loop(0n, n, x) == None{} : Maybe<&2, Me.St>}):
  match x z h:
    case Me.St{+vs, +bs} Me.St{_, _} Tuple{Tuple{+a, Tuple{+e, +ne}}, _}:
      +s = Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Pa.Test(), n, vs, bs), Some{a}, e)
      ((%s : Pa.Then(U32, _, x => Unit); Unit{}),
        (%s : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}})) == None{} : Maybe<&2, Me.St>};
          %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : {Bool.pick(Maybe<&2, Me.St>, _, None{}, Some{Me.St{vs, bs}}) == None{} : Maybe<&2, Me.St>}; {==}))

def loop.more(+p: Nat, +n: U32, x: Me.St, z: Me.St, h: L.Pass(n, x, z)) -> {Loop(1n+p, n, x) == Loop(p, n, z) : Maybe<&2, Me.St>}:
  match x z h:
    case Me.St{+vs, +bs} Me.St{+ws, +ds} Tuple{Tuple{+a, Tuple{+e, +ne}}, +r}:
      +go = Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, ws, ds)
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Pa.Test(), n, vs, bs), Some{a}, e) :
        {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs)), Some{Me.St{vs, bs}})) == go : Maybe<&2, Me.St>}
      %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : {Bool.pick(Maybe<&2, Me.St>, _, Me.St.then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs)), Some{Me.St{vs, bs}}) == go : Maybe<&2, Me.St>}
      %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, r) : {Me.St.then(_, us => cs => Lo.Loop.run(p, Pa.Test(), Pa.Pass(), n, us, cs)) == go : Maybe<&2, Me.St>}
      {==}

def fine.more(+p: Nat, +n: U32, x: Me.St, z: Me.St, h: L.Pass(n, x, z), +f: Fine(p, n, z)) -> Fine(1n+p, n, x):
  match x z h f:
    case Me.St{+vs, +bs} Me.St{+ws, +ds} Tuple{Tuple{+a, Tuple{+e, +ne}}, +r} +f:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Pa.Test(), n, vs, bs), Some{a}, e) :
        Pa.Then(U32, _, x => Pa.When(U32.is_ne(x, 0), u => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), s => Pa.After(s, us => cs => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, us, cs)))))
      %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : Pa.When(_, u => Pa.Then(Me.St, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), s => Pa.After(s, us => cs => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, us, cs))))
      %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, r) : Pa.Then(Me.St, _, s => Pa.After(s, us => cs => Pa.Fine(p, Pa.Test(), Pa.Pass(), n, us, cs)))
      f

def out.more(+p: Nat, +h: L.Here, +x: Me.St, +z: Me.St, +g: L.Pass(L.Here.n(h), x, z), o: Out(p, h, z)) -> Out(1n+p, h, x):
  match o:
    case Inl{Tuple{+y, Tuple{+e, r}}}:
      Inl{(y, (Equal.trans(Maybe<&2, Me.St>, Loop(1n+p, L.Here.n(h), x), Loop(p, L.Here.n(h), z), Some{y}, loop.more(p, L.Here.n(h), x, z, g), e), r))}
    case Inr{Tuple{+f, +e}}:
      Inr{(fine.more(p, L.Here.n(h), x, z, g, f), Equal.trans(Maybe<&2, Me.St>, Loop(1n+p, L.Here.n(h), x), Loop(p, L.Here.n(h), z), None{}, loop.more(p, L.Here.n(h), x, z, g), e))}

# The passes of the lane
# ----------------------

# passes of which none is a turn, or only the first one, are passes
def between(j: Nat, +n: U32, +x: Me.St, +y: Me.St, h: L.Between(j, n, x, y)) -> L.Passes(j, n, x, y):
  match j h:
    case 0n e:
      e
    case 1n++i Tuple{+z, Tuple{Tuple{_, p}, r}}:
      (z, (p, between(i, n, z, y, r)))

def turns(j: Nat, +n: U32, +x: Me.St, +y: Me.St, h: L.Turns(j, n, x, y)) -> L.Passes(j, n, x, y):
  match j h:
    case 0n e:
      e
    case 1n++i Tuple{+z, Tuple{p, r}}:
      (z, (p, between(i, n, z, y, r)))

# as L.Goes, whatever the passes are
def Goes(+h: L.Here, +x: Me.St) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(1n+j, L.Here.n(h), x, y) & L.Goal(h, y)>>

def goes(+h: L.Here, +x: Me.St, g: L.Goes(h, x)) -> Goes(h, x):
  match g:
    case (+j, (+y, (+ps, goal))):
      (j, (y, (turns(1n+j, L.Here.n(h), x, y, ps), goal)))

# the lane is done at x, or it goes on from there
def Next(+h: L.Here, +x: Me.St) -> Type:
  L.OneOf(L.Over(h, x), Goes(h, x))

def In(+h: L.Here) -> Data:
  Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h)))

def step(+h: L.Here, +x: Me.St, laws: L.Turn.laws(), right: M.Right(L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), w: L.Works(h, x)) -> Goes(h, x):
  goes(h, x, deed(L.Deed.of(L.Here.n(h), x), laws)(h)(x)(right)(i)(bo)({==})(w))

def next.at(+h: L.Here, +x: Me.St, laws: L.Turn.laws(), right: M.Right(L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), g: L.Goal(h, x)) -> Next(h, x):
  match g:
    case Inl{w}:
      Inr{step(h, x, laws, right, i, bo, w)}
    case Inr{o}:
      Inl{o}

def next(j: Nat, +h: L.Here, +x: Me.St, +y: Me.St, +ps: L.Passes(j, L.Here.n(h), x, y), laws: L.Turn.laws(), right: M.Right(L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), g: L.Goal(h, y)) -> Next(h, x):
  match j ps:
    case 0n +e:
      next.at(h, x, laws, right, i, bo, (%Equal.sym(Me.St, x, y, e) : L.Goal(h, _); g))
    case 1n++j +ps:
      Inr{(j, (y, (ps, g)))}

def walk(k: Nat, +h: L.Here, +x: Me.St, laws: L.Turn.copies(k), rights: L.Rights(k, L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), o: Next(h, x)) -> Out(k, h, x):
  match k laws rights o:
    case 0n _ _ Inl{Tuple{+s, r}}:
      Inl{(x, (loop.ends(0n, L.Here.n(h), x, s), r))}
    case 1n++p _ _ Inl{Tuple{+s, r}}:
      Inl{(x, (loop.ends(1n+p, L.Here.n(h), x, s), r))}
    case 0n _ _ Inr{Tuple{_, Tuple{_, Tuple{Tuple{+z, Tuple{+g, _}}, _}}}}:
      Inr{loop.none(L.Here.n(h), x, z, g)}
    case 1n++p Tuple{one, laws} Tuple{right, rights} Inr{Tuple{+j, Tuple{+y, Tuple{Tuple{+z, Tuple{+g, +ps}}, goal}}}}:
      out.more(p, h, x, z, g, walk(p, h, z, laws, rights, i, bo, next(j, h, z, y, ps, one, right, i, bo, goal)))

# The loop ends
# -------------

def ended(+k: Nat, +h: L.Here, +x: Me.St, ends: Fine(k, L.Here.n(h), x) -> S.Yes(Maybe.is_some(&2, Me.St, Loop(k, L.Here.n(h), x))), o: Out(k, h, x)) -> Sigma<&2, &1, Me.St, y => {Loop(k, L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & L.Saved(True{}, h, y)>:
  match o:
    case Inl{r}:
      r
    case Inr{Tuple{+f, +e}}:
      Empty.absurd(Sigma<&2, &1, Me.St, y => {Loop(k, L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & L.Saved(True{}, h, y)>, K.ff(Empty, (%e : S.Yes(Maybe.is_some(&2, Me.St, _)); ends(f))))

# Pa.Ends.law with what the host gives
def fits.ends(+t: N.Turn, d: M.Disp, +l: Nat, +bs: Mm.Buffers, +x: Me.St, +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), +e: {Me.Code.run(Pa.Start(), Gr.U(l), 0, 0, M.Vars(d), bs) == Some{x} : Maybe<&2, Me.St>}, +g: Fine(M.Disp.k(d), Gr.U(l), x)) -> S.Yes(Maybe.is_some(&2, Me.St, Loop(M.Disp.k(d), Gr.U(l), x))):
  match d x f e g:
    case M.Disp{+n, +size, +k} Me.St{+vs, +ds} Tuple{_, Tuple{_, Tuple{_, Tuple{+room, Tuple{+two, Tuple{Tuple{+turns, Tuple{+tu, +le}}, _}}}}}} +e +g:
      Ps.ends()(Gr.U(l))(Gr.U(n))(size)(turns)(M.Turn.two(t))(k)(bs)(vs)(ds)(tu)(two)(room)(le)(e)(g)

# The whole lane
# --------------

def run.then(+n: U32, +k: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, x: Me.St, y: Me.St, +z: Me.St, +e1: {Me.Code.run(Pa.Start(), n, 0, 0, vs, bs) == Some{x} : Maybe<&2, Me.St>}, +e2: {Loop(k, n, x) == Some{y} : Maybe<&2, Me.St>}, +e3: {L.Run(L.End(), n, y) == Some{z} : Maybe<&2, Me.St>}) ->
  {T.Run(G.Group.shader(), vs, k, n, bs) == Some{z} : Maybe<&2, Me.St>}:
  match x y e1 e2 e3:
    case Me.St{+us, +cs} Me.St{+ws, +ds} +e1 +e2 +e3:
      %Equal.sym(Sh.Shader, G.Group.shader(), Sh.Shader{G.Vars(), Pa.Start(), Pa.Test(), Pa.Pass(), L.End()}, Pa.shader()) : {T.Run(_, vs, k, n, bs) == Some{z} : Maybe<&2, Me.St>}
      %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Pa.Start(), n, 0, 0, vs, bs), Some{Me.St{us, cs}}, e1) :
        {Me.St.then(Me.St.then(_, ws => bs => Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, ws, bs)), ws => bs => Me.Code.run(L.End(), n, 0, 0, ws, bs)) == Some{z} : Maybe<&2, Me.St>}
      %Equal.sym(Maybe<&2, Me.St>, Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, us, cs), Some{Me.St{ws, ds}}, e2) : {Me.St.then(_, ws => bs => Me.Code.run(L.End(), n, 0, 0, ws, bs)) == Some{z} : Maybe<&2, Me.St>}
      e3

def Began(+h: L.Here, +x: Me.St) -> Data:
  {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}

def Whole(+h: L.Here) -> Type:
  Sigma<&2, &1, Me.St, x => {M.Run(L.Here.d(h), L.Here.l(h), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & L.After(h, C.St.bs(x))>

def rested(+h: L.Here, +x: Me.St, +y: Me.St, +e: Began(h, x), +e2: {Loop(M.Disp.k(L.Here.d(h)), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, r: L.Rests(h, y)) -> Whole(h):
  match r:
    case (+z, (+e3, r)):
      (z, (run.then(L.Here.n(h), M.Disp.k(L.Here.d(h)), M.Vars(L.Here.d(h)), L.Here.bs(h), x, y, z, e, e2, e3), r))

def after(+h: L.Here, +x: Me.St, end: L.End.law(), +i: In(h), +e: Began(h, x), o: Sigma<&2, &1, Me.St, y => {Loop(M.Disp.k(L.Here.d(h)), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & L.Saved(True{}, h, y)>) -> Whole(h):
  match o:
    case (+y, (+e2, r)):
      rested(h, x, y, e, e2, end(h)(y)(i)(r))

def append(a: Nat, +b: Nat, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +p: L.Passes(a, n, x, y), +q: L.Passes(b, n, y, z)) -> L.Passes(Nat.add(a, b), n, x, z):
  match a p:
    case 0n +e:
      %Equal.sym(Me.St, x, y, e) : L.Passes(b, n, _, z)
      q
    case 1n++a Tuple{+u, Tuple{+g, +p}}:
      (u, (g, append(a, b, n, u, y, z, p, q)))

# the lane is at x, and works on from some later state, or it is done there
def Then(+h: L.Here, +x: Me.St) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(j, L.Here.n(h), x, y) & L.Goal(h, y)>>

def went(+h: L.Here, +j: Nat, +x: Me.St, +y: Me.St, +ps: L.Passes(j, L.Here.n(h), x, y), g: Goes(h, y)) -> Then(h, x):
  match g:
    case (+i, (+z, (+qs, goal))):
      (Nat.add(j, 1n+i), (z, (append(j, 1n+i, L.Here.n(h), x, y, z, ps, qs), goal)))

# the lane decided, and takes its place back when it is to
def decided(+h: L.Here, +j: Nat, +x: Me.St, +y: Me.St, +ps: L.Passes(j, L.Here.n(h), x, y), back: L.Back.law(), resume: L.Resume.law(), right: M.Right(L.Here.t(h)), +i: In(h), g: L.Decided(h, y)) -> Then(h, x):
  match g:
    case Tuple{+z, Tuple{+p, Inl{goal}}}:
      (Nat.add(j, 1n), (z, (append(j, 1n, L.Here.n(h), x, y, z, ps, (z, (p, {==}))), goal)))
    case Tuple{+z, Tuple{+p, Inr{Inl{b}}}}:
      went(h, Nat.add(j, 1n), x, z, append(j, 1n, L.Here.n(h), x, y, z, ps, (z, (p, {==}))), goes(h, z, back(h)(z)(right)(i)(b)))
    case Tuple{+z, Tuple{+p, Inr{Inr{b}}}}:
      went(h, Nat.add(j, 1n), x, z, append(j, 1n, L.Here.n(h), x, y, z, ps, (z, (p, {==}))), goes(h, z, resume(h)(z)(right)(i)(b)))

def begins(+h: L.Here, +x: Me.St, laws: L.Turn.laws(), right: M.Right(L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), g: Then(h, x)) -> Next(h, x):
  match g:
    case (+j, (+y, (+ps, goal))):
      next(j, h, x, y, ps, laws, right, i, bo, goal)

# the laws that a lane needs, for a loop of k passes
def Laws(k: Nat) -> Type:
  L.Start.law() & L.End.law() & L.Decide.laws() & L.Back.law() & L.Resume.law() & L.Turn.copies(1n+k)

def decides(+h: L.Here, +y: Me.St, laws: L.Decide.laws(), right: M.Right(L.Here.t(h)), +i: In(h), g: L.Decides(h, y)) -> L.Decided(h, y):
  way(L.Way.of(h, y), laws)(h)(y)(right)(i)({==})(g)

def Fits(+h: L.Here) -> Data:
  M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h))

def from.start(+h: L.Here, end: L.End.law(), decide: L.Decide.laws(), back: L.Back.law(), resume: L.Resume.law(), turns: L.Turn.copies(1n+M.Disp.k(L.Here.d(h))), rights: L.Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), +f: Fits(h),
  o: Sigma<&2, &1, Me.St, x => Began(h, x) & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => L.Passes(j, L.Here.n(h), x, y) & L.Decides(h, y)>>>) -> Whole(h):
  match turns rights o:
    case Tuple{one, laws} Tuple{r1, Tuple{r2, Tuple{r3, rights}}} Tuple{+x, Tuple{+e, Tuple{+j, Tuple{+y, Tuple{+ps, g}}}}}:
      after(h, x, end, i, e, ended(M.Disp.k(L.Here.d(h)), h, x, +g => fits.ends(L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.bs(h), x, f, e, g),
        walk(M.Disp.k(L.Here.d(h)), h, x, laws, rights, i, bo, begins(h, x, one, r3, i, bo, decided(h, j, x, y, ps, back, resume, r2, i, decides(h, y, decide, r1, i, g))))))

def lane.at(+h: L.Here, laws: Laws(M.Disp.k(L.Here.d(h))), rights: L.Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)), +i: In(h), +bo: L.Bounds(h), +f: Fits(h), +y: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), mid: L.Before(h, L.Here.bs(h))) -> Whole(h):
  match laws:
    case (start, (end, (decide, (back, (resume, turns))))):
      from.start(h, end, decide, back, resume, turns, rights, i, bo, f, start(h)(i)(f)(y)(mid))

# THE JOIN
def lane(laws: @+k: Nat -> Laws(k)) -> L.Lane.law():
  +h => rights => +i => +bo => +f => +y => mid => lane.at(h, laws(M.Disp.k(L.Here.d(h))), rights, i, bo, f, y, mid)
