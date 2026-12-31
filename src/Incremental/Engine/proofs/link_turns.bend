# The engine: its turns in the words of the WASM linker
# =====================================================
#
# The engine speaks of any linker (told.bend). Here its turns are those of turns.bend: the same
# program, patches and homes to look at again, and turns that are right.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
# the proof of a law that is used here
import ./tab_laws.bend as Ta
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ./told.bend as Tt
import ./turn_next.bend as Ne
import ../../../Targets/shared/proofs/turns.bend as Tu

# Hidden functions
# ----------------

def One(+h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>) -> Data:
  {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}

def or.more(a: Bool, b: Bool, -c: Bool, e: {Bool.or(a, c) == True{} : Bool}) -> {Bool.or(a, Bool.or(b, c)) == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      e

def odd.more(g: G.Reg(Ob.Obj), +i: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(g, Con{i, os}):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = q
      %Po.homes.or(i, os, h) :
        K.P2({Bool.or(Lk.Home.keeps(h, o), _) == True{} : Bool}, Tn.Odd(rest, Con{i, os}))
      (or.more(Lk.Home.keeps(h, o), Nt.Home.is_eq(i, h), En.Homes.are_in(os, h), a), odd.more(rest, i, os, b))

def odd.if(b: Bool, +h: Nt.Home, +os: List<&2, Nt.Home>, +g: G.Reg(Ob.Obj), q: Tn.Odd(g, os)) -> Tn.Odd(g, En.Home.odd.if(b, h, os)):
  match b:
    case True{}:
      q
    case False{}:
      odd.more(g, h, os, q)

def one.new(b: Bool, +h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>, e: {Lk.Home.keeps(h, o) == b : Bool}) -> One(h, o, En.Home.odd.if(b, h, os)):
  match b:
    case True{}:
      %Equal.sym(Bool, Lk.Home.keeps(h, o), True{}, e) : {Bool.or(_, En.Homes.are_in(os, h)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Lk.Home.keeps(h, o), False{}, e) : {Bool.or(_, En.Homes.are_in(Con{h, os}, h)) == True{} : Bool}
      Po.homes.head(h, os, h, Same.home.refl(h))

def odd.set.if(c: Cmp, +h: Nt.Home, +o: Ob.Obj, +i: Nt.Home, +p: Ob.Obj, +rest: G.Reg(Ob.Obj), -s: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, n: One(h, o, os), a: One(i, p, os), b: Tn.Odd(rest, os), ih: Tn.Odd(s, os)) ->
  Tn.Odd(Lb.Sorted.set.if(Nb.Part, c, Pt.Part{h, o}, Pt.Part{i, p}, rest, u => s), os):
  match c:
    case LT{}:
      (n, (a, b))
    case EQ{}:
      (n, b)
    case GT{}:
      (a, ih)

def odd.set(g: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>, +n: One(h, o, os), q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.set(Ob.Obj, g, h, o), os):
  match g:
    case Nil{}:
      (n, Unit{})
    case Con{Pt.Part{+i, +p}, +rest}:
      (a, +b) = q
      odd.set.if(Hm.Home.cmp(h, i), h, o, i, p, rest, G.Reg.set(Ob.Obj, rest, h, o), os, n, a, b, odd.set(rest, h, o, os, n, b))

def odd.cut.if(c: Cmp, +i: Nt.Home, +p: Ob.Obj, +rest: G.Reg(Ob.Obj), -s: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, a: One(i, p, os), b: Tn.Odd(rest, os), ih: Tn.Odd(s, os)) -> Tn.Odd(Lb.Sorted.cut.if(Nb.Part, c, Pt.Part{i, p}, rest, u => s), os):
  match c:
    case LT{}:
      (a, b)
    case EQ{}:
      b
    case GT{}:
      (a, ih)

def odd.cut(g: G.Reg(Ob.Obj), +h: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.cut(Ob.Obj, g, h), os):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +p}, +rest}:
      (a, +b) = q
      odd.cut.if(Hm.Home.cmp(h, i), i, p, rest, G.Reg.cut(Ob.Obj, rest, h), os, a, b, odd.cut(rest, h, os, b))

# FACT: after the edits es the list has the homes that it needs
def odd(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, +q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.edits(Ob.Obj, es, g), En.Edits.odd(es, os)):
  match es:
    case Nil{}:
      q
    case Con{Be.Edit{+h, _, Some{+o}}, +rest}:
      +b = Lk.Home.keeps(h, o)
      +os2 = En.Home.odd.if(b, h, os)
      odd(rest, G.Reg.set(Ob.Obj, g, h, o), os2, odd.set(g, h, o, os2, one.new(b, h, o, os, {==}), odd.if(b, h, os, g, q)))
    case Con{Be.Edit{+h, _, None{}}, +rest}:
      odd(rest, G.Reg.cut(Ob.Obj, g, h), os, odd.cut(g, h, os, q))

# The same program
# ----------------

def linked.is(ts: Tn.Turns(), +rt: Ob.Obj) -> {Tt.Linked(ts, rt) == Tn.Turns.linked(ts) : Lk.Linked}:
  match ts:
    case Nil{}:
      {==}
    case Con{Tu.Turn{+r, +es, +us, +os}, +rest}:
      Equal.cong(Lk.Linked, Lk.Linked, l => Lk.Step.linked(Lk.Linked.step(l, r, es)), Tt.Linked(rest, rt), Tn.Turns.linked(rest), linked.is(rest, rt))

def fits.is(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj) -> {Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}:
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      Equal.cong(Lk.Linked, Bool, l => Lk.Linked.fits(Lk.Step.linked(Lk.Linked.step(l, r, es))), Tt.Linked(us, rt), Tn.Turns.linked(us), linked.is(us, rt))

def patches.is(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj) -> {Tu.Out.patches(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)) == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>}:
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      Equal.cong(Lk.Linked, List<&2, Lk.Patch>, l => Tn.Step.patches(Lk.Linked.step(l, r, es), ws, En.Edits.odd(es, os)), Tt.Linked(us, rt), Tn.Turns.linked(us), linked.is(us, rt))

# Homes that name hidden functions
# --------------------------------

# after the turns ts, each home that names one is among those to look at again
def odd.all(ts: Tn.Turns(), +rt: Ob.Obj, told: Tt.Told(ts, rt)) -> Tn.Odd(Tn.Turns.homes(ts), Tt.Odd(ts, rt)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{Tu.Turn{+r, +es, +ws, +os}, +rest}:
      (eo, (_, more)) = told
      odd(es, Tn.Turns.homes(rest), os, (%Equal.sym(List<&2, Nt.Home>, os, Tt.Odd(rest, rt), eo) : Tn.Odd(Tn.Turns.homes(rest), _); odd.all(rest, rt, more)))

def odd.of(t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, o: Tn.Odd(Tn.Turns.homes(Con{t, us}), Tt.Odd(Con{t, us}, rt))) -> Tn.Odd(Tn.Turns.homes(Con{t, us}), Tn.Turn.odd(t)):
  match t:
    case Tu.Turn{+r, +es, +ws, +os}:
      o

# Turns that are right
# --------------------

def chosen(+t: Tn.Turn(), us: Tn.Turns(), k: Tt.Known(t, us), o: Tn.Odd(Tn.Turns.homes(Con{t, us}), Tn.Turn.odd(t))) -> Tn.Chosen(t, us):
  match us:
    case Nil{}:
      Unit{}
    case Con{u, rest}:
      (k, o)

def told.chosen(+t: Tn.Turn(), +us: Tn.Turns(), +rt: Ob.Obj, +told: Tt.Told(Con{t, us}, rt)) -> Tn.Chosen(t, us):
  (_, (k, _)) = told
  chosen(t, us, k, odd.of(t, us, rt, odd.all(Con{t, us}, rt, told)))

# FACT: turns that are right for the engine are right for this linker
def right.is(ts: Tn.Turns(), +rt: Ob.Obj, r: Tt.Right(ts, rt), +told: Tt.Told(ts, rt)) -> Tn.Right(ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +us}:
      ((fair, _), (fits, more)) = r
      (_, (_, told2)) = told
      (fair, ((%fits.is(t, us, rt) : {_ == True{} : Bool}; fits), (told.chosen(t, us, rt, told), right.is(us, rt, more, told2))))

def asked.fair(-t: Tn.Turn(), -us: Tn.Turns(), -rt: Ob.Obj, a: Tt.Asked(t, us, rt)) -> Tu.Fair(Ob.Obj, Tn.Turn.edits(t), Tn.Turns.homes(us)):
  (fair, _) = a
  fair

def told.rest(-t: Tn.Turn(), -us: Tn.Turns(), -rt: Ob.Obj, told: Tt.Told(Con{t, us}, rt)) -> Tt.Told(us, rt):
  (_, (_, more)) = told
  more

# A compile
# ---------

# the turn t after the turns us, which gives the patches qs, and the engine with the last
# program la after the operations g
def Turned(+qs: List<&2, Lk.Patch>, +st: En.Engine, +ok: Bool, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), +g: Op.Ops(Ob.Obj, Lk.Linked), +la: Co.Last<Ob.Obj, Lk.Linked>, +t: Tn.Turn(), +us: Tn.Turns()) -> Data:
  K.P2({st == En.Engine.with(Op.run(g, n), la) : En.Engine}, K.P2({Op.book(Ob.Obj, Lk.Linked, g) == Op.book(Ob.Obj, Lk.Linked, h) : List<&2, Bk.Def>}, K.P2(La.After(us, ts), K.P2({qs == Tn.Turn.patches(t, us) : List<&2, Lk.Patch>},
    K.P2({ok == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool}, K.P2(Tu.Fair(Ob.Obj, Tn.Turn.edits(t), Tn.Turns.homes(us)), K.P2(Tn.Chosen(t, us), K.P2(Tn.Right(us),
      K.P2({Tn.Turn.runtime(t) == La.Start(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : Ob.Obj}, K.P2({Tn.Turns.homes(Con{t, us}) == La.Fresh.homes(Op.Seed.runtime(Ob.Obj, n), Op.Seed.fuel(Ob.Obj, n), ds) : G.Reg(Ob.Obj)},
        K.P2(La.Asked(n, h, ds, g), La.Unless(Bool.not(ok), La.Kept(n, Con{Op.Op.last{False{}, la}, g}, Con{t, us})))))))))))))

def Ends(c: La.Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns()) -> Data:
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      Sigma<&2, &2, Op.Ops(Ob.Obj, Lk.Linked), g => Sigma<&2, &2, Co.Last<Ob.Obj, Lk.Linked>, la => Sigma<&2, &2, Tn.Turn(), t => Sigma<&2, &2, Tn.Turns(), us => Turned(qs, st, ok, n, h, ds, ts, g, la, t, us)>>>>

def ends(c: La.Tried(), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +ts: Tn.Turns(), e: La.Ends(c, n, h, ds, ts)) -> Ends(c, n, h, ds, ts):
  match c:
    case Co.Compiled{+qs, +st, +ok}:
      (+g, (+la, (+t, (+us, (e1, (ek, (a, (eq, (eo, (asked, (right, (+told, (er, (eh, (ew, kept))))))))))))))) = e
      +rt = Op.Seed.runtime(Ob.Obj, n)
      (g, (la, (t, (us, (e1, (ek, (a, (Equal.trans(List<&2, Lk.Patch>, qs, Tu.Out.patches(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)), Tn.Turn.patches(t, us), eq, patches.is(t, us, rt)),
        (Equal.trans(Bool, ok, Tu.Out.fits(Lk.Linked, Lk.Patch, Tt.Out(t, us, rt)), Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo, fits.is(t, us, rt)),
          (asked.fair(t, us, rt, asked), (told.chosen(t, us, rt, told), (right.is(us, rt, right, told.rest(t, us, rt, told)), (er, (eh, (ew, kept)))))))))))))))

# FACT: a compile is one turn more, or the first one of a program from nothing
def compile.turn(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +ts: Tn.Turns(), kept: La.Kept(n, h, ts)) -> Ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts):
  ends(En.Engine.try(Op.run(h, n)), n, h, ds, ts, La.a_compile_is_a_turn(n, h, ds, same, ts, kept))
