# collector of a lane: the sweep of the arrays
# ============================================
#
# Rt.tidy.sweep and all that it calls name one place only, where the old space starts, and Reg.old has it. So the sweep of a lane is that of one
# lane in a layout whose old space starts there (Layout.at): Swept says what it does. No array is shown, so no word of one is outside of the old
# space of this lane.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/u32.bend as U
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_does.bend as D
import ./gc_funs.bend as Fu
import ./gc_core.bend as Cr
import ./gc_list.bend as Li
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_tidy.bend as Ti
import ./gc_write.bend as Wr
import ./arr_spec.bend as A
import ./arr_heap.bend as Ah
import ./arr_heal.bend as He
import ./arr_sweep.bend as Sw
import ./lane_regs.bend as Lr
import ./lane_base.bend as Lb
import ./lane_low.bend as Lo

# A program that has each function
# --------------------------------

def Names.none(ps: List<&2, Nt.Fun>, +f: Nt.Fn) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+g, _, _}, rest}:
      Bool.and(Bool.not(Nt.Fn.is_eq(g, f)), Names.none(rest, f))

# no function of ds has the name of one before it, or of one of ps
def Names.once(ds: List<&2, Nt.Fun>, +ps: List<&2, Nt.Fun>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Nt.Fun{+f, +n, +c}, rest}:
      Bool.and(Names.none(ps, f), Bool.and(Nt.Fn.is_eq(f, f), Names.once(rest, Con{Nt.Fun{f, n, c}, ps})))

# ps, the last one first, and then ds
def Onto(ps: List<&2, Nt.Fun>, ds: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match ps:
    case Nil{}:
      ds
    case Con{p, rest}:
      Onto(rest, Con{p, ds})

def find.skip(b: Bool, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, h: {Bool.not(b) == True{} : Bool}) -> {Nt.Fun.find.if(b, d, u => Nt.Fun.find(fs, f)) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}:
  match b:
    case True{}:
      K.ff({Nt.Fun.find.if(True{}, d, u => Nt.Fun.find(fs, f)) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}, h)
    case False{}:
      {==}

def find.onto(ps: List<&2, Nt.Fun>, +ds: List<&2, Nt.Fun>, +f: Nt.Fn, +h: {Names.none(ps, f) == True{} : Bool}) -> {Nt.Fun.find(Onto(ps, ds), f) == Nt.Fun.find(ds, f) : Maybe<&2, Nt.Fun>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+g, +n, +c}, +rest}:
      +d = {Nt.Fun{g, n, c} : Nt.Fun}
      Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(Onto(rest, Con{d, ds}), f), Nt.Fun.find(Con{d, ds}, f), Nt.Fun.find(ds, f), find.onto(rest, Con{d, ds}, f, K.and.r(Bool.not(Nt.Fn.is_eq(g, f)), Names.none(rest, f), h)),
        find.skip(Nt.Fn.is_eq(g, f), d, ds, f, K.and.l(Bool.not(Nt.Fn.is_eq(g, f)), Names.none(rest, f), h)))

def find.here(b: Bool, +d: Nt.Fun, -r: Unit -> Maybe<&2, Nt.Fun>, h: {b == True{} : Bool}) -> {Nt.Fun.find.if(b, d, r) == Some{d} : Maybe<&2, Nt.Fun>}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Nt.Fun.find.if(False{}, d, r) == Some{d} : Maybe<&2, Nt.Fun>}, h)

def in.onto(ds: List<&2, Nt.Fun>, +ps: List<&2, Nt.Fun>, +h: {Names.once(ds, ps) == True{} : Bool}) -> Sp.Funs.in(ds, Onto(ps, ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +d = {Nt.Fun{f, n, c} : Nt.Fun}
      +more = Bool.and(Nt.Fn.is_eq(f, f), Names.once(rest, Con{d, ps}))
      +h2 = K.and.r(Names.none(ps, f), more, h)
      (Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(Onto(ps, Con{d, rest}), f), Nt.Fun.find(Con{d, rest}, f), Some{d}, find.onto(ps, Con{d, rest}, f, K.and.l(Names.none(ps, f), more, h)),
          find.here(Nt.Fn.is_eq(f, f), d, u => Nt.Fun.find(rest, f), K.and.l(Nt.Fn.is_eq(f, f), Names.once(rest, Con{d, ps}), h2))),
        in.onto(rest, Con{d, ps}, K.and.r(Nt.Fn.is_eq(f, f), Names.once(rest, Con{d, ps}), h2)))

# the functions of the runtime are a program with each of them
def funs.self(+y: Rt.Layout) -> Sp.Funs.in(Rt.Runtime.funs.of(y), Rt.Runtime.funs.of(y)):
  in.onto(Rt.Runtime.funs.of(y), Nil{}, {==})

# The layout with another old space
# ---------------------------------

def Layout.at(y: Rt.Layout, o: Nat) -> Rt.Layout:
  match y:
    case Rt.Layout{_, _, spare, slack, pages, grow, input, extra}:
      Rt.Layout{0, U32.from_nat(o), spare, slack, pages, grow, input, extra}

def layout.old(y: Rt.Layout, +o: Nat, fit: {N.fits(Nu.n32(), o) == True{} : Bool}) -> {Rt.Layout.old(Layout.at(y, o)) == o : Nat}:
  match y:
    case Rt.Layout{_, _, _, _, _, _, _, _}:
      U.to.from(o, fit)

def Old(q: Lr.Places) -> Nat:
  match q:
    case Lr.Places{_, _, old}:
      old

def eq.not.if(b: Bool, +a: Nat, +x: Nat, e: {b == True{} : Bool} -> {a == x : Nat}, +lt: Sp.Le(1n+x, a)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, L.le.cycle(x, x, (%e({==}) : Sp.Le(1n+x, _); lt), K.le.refl(x)))
    case False{}:
      {==}

def eq.not(+a: Nat, +x: Nat, +lt: Sp.Le(1n+x, a)) -> {Nat.is_eq(a, x) == False{} : Bool}:
  eq.not.if(Nat.is_eq(a, x), a, x, e => K.eq.nat(a, x, e), lt)

def last(q: Lr.Places, +a: Nat) -> {Lr.Adr.if(False{}, False{}, True{}, a, q) == Old(q) : Nat}:
  match q:
    case Lr.Places{_, _, _}:
      {==}

def old.start(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(1n+Rt.Layout.start(y), Rt.Layout.old(y)):
  (_, (+sp, (+sn, _))) = fine
  L.lin([Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{1n}}], (K.le.trans(1n, Nu.n32(), Rt.Layout.spare(y), {==}, sp), (sn, Unit{})), {==})

# the number of the old space is no other place of the layout
def old.put(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Lr.Places) -> {Lr.Adr.put(Rt.Layout.old(y), y, q) == Old(q) : Nat}:
  +o = Rt.Layout.old(y)
  +so = old.start(y, fine)
  %Equal.sym(Bool, Nat.is_eq(o, Rt.Layout.start(y)), False{}, eq.not(o, Rt.Layout.start(y), so)) : {Lr.Adr.if(_, Nat.is_eq(o, Rt.Layout.lim(y)), Nat.is_eq(o, o), o, q) == Old(q) : Nat}
  %Equal.sym(Bool, Nat.is_eq(o, Rt.Layout.lim(y)), False{}, eq.not(o, Rt.Layout.lim(y), Wr.lim.lt(y, fine))) : {Lr.Adr.if(False{}, _, Nat.is_eq(o, o), o, q) == Old(q) : Nat}
  %Equal.sym(Bool, Nat.is_eq(o, o), True{}, K.eq.refl(o)) : {Lr.Adr.if(False{}, False{}, _, o, q) == Old(q) : Nat}
  last(q, o)

# The code
# --------

def Num(+c0: Nat, e: Nt.Exp) -> Nt.Exp:
  Rt.Span(Rt.A(c0), e)

def Half(x: Nt.Exp) -> Nt.Exp:
  Rt.Op1(Nt.Op.half{}, x)

def Group(+c0: Nat, x: Nt.Exp) -> Nt.Exp:
  Half(Half(Half(Half(Half(Half(Num(c0, x)))))))

# Rt.tidy.sweep, with a name for each address
def Sweep.code(+z: Nat, +o: Nat, +c0: Nat, +c2: Nat, +c3: Nat, +c4: Nat, +c5: Nat, +c8: Nat) -> Nt.Ins:
  +e = Rt.Plus(Rt.A(c0), Rt.L(1n))
  +marks = Rt.Add(Group(c0, e), Rt.N(1n))
  +old = Rt.A(o)
  +top = Rt.Reg(Nt.Reg.top())
  Rt.Put(Rt.A(c4), Rt.Exp.pages(z), Nt.Ins.call{Rt.Rt.tidy.heal(), [old, top], Rt.If1(Nt.Test.none{}, Rt.L(0n), Rt.Ret(Nt.Wd.num{0n}), Rt.Get(Rt.A(c0), Nt.Ins.call{Rt.Rt.array.high(), [marks],
    Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), Rt.Put(Rt.A(c2), Rt.N(0n), Rt.Put(Rt.A(c3), Rt.N(0n), Rt.Put(Rt.A(c5), Rt.N(0n), Nt.Ins.call{Rt.Rt.tidy.clear(), [e, Rt.Plus(e, marks)],
      Nt.Ins.call{Rt.Rt.tidy.scan(), [old, top, e], Rt.Go(Rt.Rt.tidy.walk(), [Rt.A(c8), Rt.A(c8), e, Rt.N(0n), Rt.N(0n)])}}))))}))})

# and Rt.tidy.walk
def Walk.code(+z: Nat, +o: Nat, +c0: Nat, +c1: Nat, +c2: Nat, +c3: Nat, +c4: Nat, +c6: Nat) -> Nt.Ins:
  +b = Rt.L(0n)
  +g = Rt.L(1n)
  +e = Rt.L(2n)
  +f = Rt.L(3n)
  +k = Rt.L(4n)
  +c = Rt.L(5n)
  +end = {Rt.Put(Rt.A(c0), Num(c0, g), Rt.Put(Rt.A(c2), f, Rt.Get(Rt.Plus(Rt.A(c1), f), Rt.Put(Rt.A(c3), Nt.Exp.if{Nt.Test.eq{}, f, Rt.N(0n), Rt.N(0n), Rt.Add(f, Rt.L(5n))}, Rt.Put(Rt.A(c6), Rt.L(4n),
    Rt.Put(Rt.A(c4), Rt.Exp.most(Rt.Exp.pages(z), Rt.Exp.most(Rt.Span(Rt.A(o), Rt.Reg(Nt.Reg.top())), Half(Num(c0, g)))), Rt.Ret(Nt.Wd.num{0n}))))))) : Nt.Ins}
  Rt.Eq(b, e, end, Nt.Ins.call{Rt.Rt.tidy.next(), [b], Nt.Ins.call{Rt.Rt.tidy.live(), [Rt.Plus(e, Group(c0, b)), Rt.Plus(e, Group(c0, Nt.Exp.op{Nt.Op.minus{}, c, Rt.N(1n)}))],
    Rt.Eq(Rt.L(6n), Rt.N(0n), Rt.Go(Rt.Rt.tidy.walk(), [c, g, e, f, k]), Rt.Get(b, Rt.Put(b, Nt.Exp.if{Nt.Test.lt{}, Rt.L(7n), Rt.N(2n), Rt.L(7n), Num(c0, Rt.Plus(b, Rt.N(2n)))}, Rt.Eq(g, b, Rt.Go(Rt.Rt.tidy.walk(), [c, c, e, f, k]),
      Rt.Put(g, Rt.N(0n), Rt.Put(Rt.Plus(g, Rt.N(1n)), Rt.Span(g, b), Rt.Go(Rt.Rt.tidy.walk(), [c, c, e, Nt.Exp.if{Nt.Test.eq{}, f, Rt.N(0n), Num(c0, g), f}, Rt.Exp.most(k, Rt.Span(g, b))])))))))}})

def sweep.put(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Lr.Places, +fit: {N.fits(Nu.n32(), Old(q)) == True{} : Bool}, +z: Nat) -> {Lr.Ins.put(D.Fun.body(Rt.Fun.tidy.sweep(y, z)), y, q) == D.Fun.body(Rt.Fun.tidy.sweep(Layout.at(y, Old(q)), z)) : Nt.Ins}:
  +y2 = Layout.at(y, Old(q))
  +hi = Lo.fine.high(y, fine)
  %Equal.sym(Nat, Lr.Adr.put(Rt.Layout.old(y), y, q), Rt.Layout.old(Layout.at(y, Old(q))), Equal.trans(Nat, Lr.Adr.put(Rt.Layout.old(y), y, q), Old(q), Rt.Layout.old(Layout.at(y, Old(q))), old.put(y, fine, q), Equal.sym(Nat, Rt.Layout.old(Layout.at(y, Old(q))), Old(q), layout.old(y, Old(q), fit)))) : {Sweep.code(z, _, Lr.Adr.put(0n, y, q), Lr.Adr.put(2n, y, q), Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(5n, y, q), Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(0n, y, q), 0n, Lo.adr.low(0n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), _, Lr.Adr.put(2n, y, q), Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(5n, y, q), Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(2n, y, q), 2n, Lo.adr.low(2n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, _, Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(5n, y, q), Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(3n, y, q), 3n, Lo.adr.low(3n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, _, Lr.Adr.put(4n, y, q), Lr.Adr.put(5n, y, q), Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(4n, y, q), 4n, Lo.adr.low(4n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, _, Lr.Adr.put(5n, y, q), Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(5n, y, q), 5n, Lo.adr.low(5n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, _, Lr.Adr.put(8n, y, q)) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(8n, y, q), 8n, Lo.adr.low(8n, y, q, 9n, {==}, hi)) : {Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, _) == Sweep.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 2n, 3n, 4n, 5n, 8n) : Nt.Ins}
  {==}

def walk.put(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Lr.Places, +fit: {N.fits(Nu.n32(), Old(q)) == True{} : Bool}, +z: Nat) -> {Lr.Ins.put(D.Fun.body(Rt.Fun.tidy.walk(y, z)), y, q) == D.Fun.body(Rt.Fun.tidy.walk(Layout.at(y, Old(q)), z)) : Nt.Ins}:
  +y2 = Layout.at(y, Old(q))
  +hi = Lo.fine.high(y, fine)
  %Equal.sym(Nat, Lr.Adr.put(Rt.Layout.old(y), y, q), Rt.Layout.old(Layout.at(y, Old(q))), Equal.trans(Nat, Lr.Adr.put(Rt.Layout.old(y), y, q), Old(q), Rt.Layout.old(Layout.at(y, Old(q))), old.put(y, fine, q), Equal.sym(Nat, Rt.Layout.old(Layout.at(y, Old(q))), Old(q), layout.old(y, Old(q), fit)))) : {Walk.code(z, _, Lr.Adr.put(0n, y, q), Lr.Adr.put(1n, y, q), Lr.Adr.put(2n, y, q), Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(0n, y, q), 0n, Lo.adr.low(0n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), _, Lr.Adr.put(1n, y, q), Lr.Adr.put(2n, y, q), Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(1n, y, q), 1n, Lo.adr.low(1n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, _, Lr.Adr.put(2n, y, q), Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(2n, y, q), 2n, Lo.adr.low(2n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, _, Lr.Adr.put(3n, y, q), Lr.Adr.put(4n, y, q), Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(3n, y, q), 3n, Lo.adr.low(3n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, _, Lr.Adr.put(4n, y, q), Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(4n, y, q), 4n, Lo.adr.low(4n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, _, Lr.Adr.put(6n, y, q)) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  %Equal.sym(Nat, Lr.Adr.put(6n, y, q), 6n, Lo.adr.low(6n, y, q, 9n, {==}, hi)) : {Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, _) == Walk.code(z, Rt.Layout.old(Layout.at(y, Old(q))), 0n, 1n, 2n, 3n, 4n, 6n) : Nt.Ins}
  {==}

# The functions
# -------------

def Sweep.funs() -> List<&2, Nat>:
  [Nu.n74(), Nu.n76(), Nu.n77(), Nu.n78(), Nu.n79(), Nu.n84(), Nu.n87(), Nu.n88(), Nu.n90(), Nu.n91(), Nu.n93(), Nu.n94(), Nu.n95(), Nu.n96(), Nu.n97(), Nu.n98(), Nu.n99(), Nu.n101()]

# a function whose addresses are low
def low.entry(+u: Nat, +n: Nat, +c: Nt.Ins, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Lr.Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, new: {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}} : Maybe<&2, Nt.Fun>},
  old: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, c}} : Maybe<&2, Nt.Fun>}, +low: {Lo.Ins.is_low(c, 9n) == True{} : Bool}, ok: {Lr.Ins.is_old(c, us) == True{} : Bool}) -> Lr.Entry(u, y, q, us, fs, gs):
  (n, (c, (new, ((%Equal.sym(Nt.Ins, Lr.Ins.put(c, y, q), c, Lo.ins.put(c, y, q, 9n, low, Lo.fine.high(y, fine))) : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, _}} : Maybe<&2, Nt.Fun>}; old
    : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Lr.Ins.put(c, y, q)}} : Maybe<&2, Nt.Fun>}), ok))))

# one that the lemma e says the code of
def put.entry(+u: Nat, +n: Nat, +c: Nt.Ins, +c2: Nt.Ins, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nat>, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, new: {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Rl.Ins.at(c, y)}} : Maybe<&2, Nt.Fun>},
  old: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, c2}} : Maybe<&2, Nt.Fun>}, e: {Lr.Ins.put(c, y, q) == c2 : Nt.Ins}, ok: {Lr.Ins.is_old(c, us) == True{} : Bool}) -> Lr.Entry(u, y, q, us, fs, gs):
  (n, (c, (new, ((%Equal.sym(Nt.Ins, Lr.Ins.put(c, y, q), c2, e) : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, _}} : Maybe<&2, Nt.Fun>}; old
    : {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, Lr.Ins.put(c, y, q)}} : Maybe<&2, Nt.Fun>}), ok))))

def entries(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Lr.Places, +fit: {N.fits(Nu.n32(), Old(q)) == True{} : Bool}, +fs: List<&2, Nt.Fun>, +gs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +old: Sp.Funs.in(Rt.Runtime.funs.of(Layout.at(y, Old(q))), fs), +new: Sp.Funs.in(Lb.Lane.funs(y, room, major), gs)) ->
  Lr.Entries(Sweep.funs(), y, q, Sweep.funs(), fs, gs):
  +y2 = Layout.at(y, Old(q))
  +ds = Lb.Lane.funs(y, room, major)
  +us = Sweep.funs()
  +z = Rt.Sweep.pages()
  (low.entry(Nu.n74(), D.Fun.takes(Rt.Fun.array.old()), D.Fun.body(Rt.Fun.array.old()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n74(), Rl.Fun.of(Rt.Fun.array.old(), y), gs, new, {==}), Fu.array.old(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n76(), D.Fun.takes(Rt.Fun.array.room()), D.Fun.body(Rt.Fun.array.room()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n76(), Rl.Fun.of(Rt.Fun.array.room(), y), gs, new, {==}), Fu.array.room(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n77(), D.Fun.takes(Rt.Fun.array.copy()), D.Fun.body(Rt.Fun.array.copy()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n77(), Rl.Fun.of(Rt.Fun.array.copy(), y), gs, new, {==}), Fu.array.copy(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n78(), D.Fun.takes(Rt.Fun.array.all()), D.Fun.body(Rt.Fun.array.all()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n78(), Rl.Fun.of(Rt.Fun.array.all(), y), gs, new, {==}), Fu.array.all(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n79(), D.Fun.takes(Rt.Fun.array.seal()), D.Fun.body(Rt.Fun.array.seal()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n79(), Rl.Fun.of(Rt.Fun.array.seal(), y), gs, new, {==}), Fu.array.seal(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n84(), D.Fun.takes(Rt.Fun.array.find()), D.Fun.body(Rt.Fun.array.find()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n84(), Rl.Fun.of(Rt.Fun.array.find(), y), gs, new, {==}), Fu.array.find(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n87(), D.Fun.takes(Rt.Fun.array.put()), D.Fun.body(Rt.Fun.array.put()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n87(), Rl.Fun.of(Rt.Fun.array.put(), y), gs, new, {==}), Fu.array.put(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n88(), D.Fun.takes(Rt.Fun.array.move()), D.Fun.body(Rt.Fun.array.move()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n88(), Rl.Fun.of(Rt.Fun.array.move(), y), gs, new, {==}), Fu.array.move(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n90(), D.Fun.takes(Rt.Fun.array.high()), D.Fun.body(Rt.Fun.array.high()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n90(), Rl.Fun.of(Rt.Fun.array.high(), y), gs, new, {==}), Fu.high(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n91(), D.Fun.takes(Rt.Fun.array.find.gap()), D.Fun.body(Rt.Fun.array.find.gap()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n91(), Rl.Fun.of(Rt.Fun.array.find.gap(), y), gs, new, {==}), Fu.array.find.gap(y2, fs, old), {==}, {==}),
    (put.entry(Nu.n93(), D.Fun.takes(Rt.Fun.tidy.sweep(y, z)), D.Fun.body(Rt.Fun.tidy.sweep(y, z)), D.Fun.body(Rt.Fun.tidy.sweep(y2, z)), y, q, us, fs, gs, Fu.find(ds, Nu.n93(), Rl.Fun.of(Rt.Fun.tidy.sweep(y, z), y), gs, new, {==}), Fu.tidy.sweep.of(y2, z, fs, old), sweep.put(y, fine, q, fit, z), {==}),
    (low.entry(Nu.n94(), D.Fun.takes(Rt.Fun.tidy.clear()), D.Fun.body(Rt.Fun.tidy.clear()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n94(), Rl.Fun.of(Rt.Fun.tidy.clear(), y), gs, new, {==}), Fu.tidy.clear(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n95(), D.Fun.takes(Rt.Fun.tidy.scan()), D.Fun.body(Rt.Fun.tidy.scan()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n95(), Rl.Fun.of(Rt.Fun.tidy.scan(), y), gs, new, {==}), Fu.tidy.scan(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n96(), D.Fun.takes(Rt.Fun.tidy.next()), D.Fun.body(Rt.Fun.tidy.next()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n96(), Rl.Fun.of(Rt.Fun.tidy.next(), y), gs, new, {==}), Fu.tidy.next(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n97(), D.Fun.takes(Rt.Fun.tidy.live()), D.Fun.body(Rt.Fun.tidy.live()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n97(), Rl.Fun.of(Rt.Fun.tidy.live(), y), gs, new, {==}), Fu.tidy.live(y2, fs, old), {==}, {==}),
    (put.entry(Nu.n98(), D.Fun.takes(Rt.Fun.tidy.walk(y, z)), D.Fun.body(Rt.Fun.tidy.walk(y, z)), D.Fun.body(Rt.Fun.tidy.walk(y2, z)), y, q, us, fs, gs, Fu.find(ds, Nu.n98(), Rl.Fun.of(Rt.Fun.tidy.walk(y, z), y), gs, new, {==}), Fu.tidy.walk.of(y2, z, fs, old), walk.put(y, fine, q, fit, z), {==}),
    (low.entry(Nu.n99(), D.Fun.takes(Rt.Fun.array.take()), D.Fun.body(Rt.Fun.array.take()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n99(), Rl.Fun.of(Rt.Fun.array.take(), y), gs, new, {==}), Fu.array.take(y2, fs, old), {==}, {==}),
    (low.entry(Nu.n101(), D.Fun.takes(Rt.Fun.tidy.heal()), D.Fun.body(Rt.Fun.tidy.heal()), y, fine, q, us, fs, gs, Fu.find(ds, Nu.n101(), Rl.Fun.of(Rt.Fun.tidy.heal(), y), gs, new, {==}), Fu.tidy.heal(y2, fs, old), {==}, {==}),
    Unit{}))))))))))))))))))

# The sweep
# ---------

# how it ends: the words vs of ds, from 2 + o on, are ns, which stand for the same in es; and nothing before them changed
def Swept(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +max: Nat, +s: Nt.State, +xs: List<&2, Nt.Wd>, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, es => Hp.Ex(List<&2, Nt.Wd>, ns => Sp.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(t, xs)} : Nt.Res}, Sp.And(Ah.Shift(o, tp, s, t), Sp.And(A.Flat.is(Nt.State.flat(t), es, max),
    Sp.And({Hp.Mem.words(M.len(vs), Sp.State.mem(t), 2n+o) == ns : List<&2, Nt.Wd>}, He.Sames(ds, es, vs, ns))))))))

def swept.of(+ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +o: Nat, +tp: Nat, +max: Nat, +s: Nt.State, +xs: List<&2, Nt.Wd>, +a: Nt.Res, +b: Nt.Res, e: {a == Lr.Res.wide(b, xs) : Nt.Res}, h: Sw.Tidied(ds, vs, o, tp, max, s, b)) -> Swept(ds, vs, o, tp, max, s, xs, a):
  (+t, (+es, (+ns, (r, rest)))) = h
  (t, (es, (ns, (Equal.trans(Nt.Res, a, Lr.Res.wide(b, xs), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(t, xs)}, e, Equal.cong(Nt.Res, Nt.Res, x => Lr.Res.wide(x, xs), b, Nt.Res.ret{Nt.Wd.num{0n}, t}, r)), rest))))

# the sweep of a lane whose places are ps, in the state s with the registers xs behind its own. Sure says what it needs: the words vs are all words from the
# start of the old space of this lane to top
def sweep.lane(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +ps: Lr.Places, +fit: {N.fits(Nu.n32(), Old(ps)) == True{} : Bool}, +xs: List<&2, Nt.Wd>, +placed: Lr.Placed(xs, ps), +gs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +new: Sp.Funs.in(Lb.Lane.funs(y, room, major), gs),
  +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +eight: Lr.Eight(s), +ws: List<&2, Nt.Wd>, +pg: Nat, +sure: Sw.Sure(Layout.at(y, Old(ps)), Rt.Sweep.pages(), k, o, tp, pages, max, ds, vs, s, ws, pg)) ->
  Swept(ds, vs, o, tp, max, s, xs, Sw.Sweep.run(1n+k, Lr.State.wide(s, xs), gs)):
  +y2 = Layout.at(y, Old(ps))
  +fs = Rt.Runtime.funs.of(y2)
  +self = funs.self(y2)
  swept.of(ds, vs, o, tp, max, s, xs, Sw.Sweep.run(1n+k, Lr.State.wide(s, xs), gs), Sw.Sweep.run(1n+k, s, fs), Lr.same(Nu.n93(), 1n+k, Nil{}, s, eight, y, ps, xs, placed, Sweep.funs(), fs, gs, entries(y, fine, ps, fit, fs, gs, room, major, self, new), {==}),
    Sw.sweep.run(y2, Rt.Sweep.pages(), k, o, tp, pages, max, ds, vs, s, ws, pg, fs, Ti.sweep.found(y2, Rt.Sweep.pages(), fs, Cr.core(y2, fs, self), Cr.core.of(y2, fs, Rt.Sweep.pages(), self, self)), sure))
