# Link: a program uses the labels of its functions
# =================================================
#
# labels: in the program that the linker makes of some homes, each label that the code of a
# function names is in the table of the object of its home. So the program uses it
# (Nu.Used), as the simulation asks (Wo.Labs).

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./uses.bend as Us
import ./object.bend as Oj
import ./bodies.bend as Bo
import ./source.bend as So
import ./world_of.bend as Wo
import ./labels_there.bend as Th
import ./labels_obj.bend as Lb
import ./labels_ins.bend as Li
import ../../../Runtime/program.bend as Rup
import ./locals.bend as Loc
import ../../../../Shared/proofs/split.bend as Spl
import ../../../../Shared/proofs/kit.bend as Kit

# One home
# --------

# the object o of the home h has the labels of the code xs: the program uses them
def knows(xs: List<&2, Em.Instr>, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +h: Nt.Home, +o: Ob.Obj, +there: {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>}, g: Lb.Names(xs, Lk.Obj.labels(o))) -> Us.Knows(xs, Nu.Nums{rt, ps, l}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Em.Instr.ctor{_, _, _}, +rest}:
      (a, b) = g
      ((h, (o, (there, a))), knows(rest, rt, ps, l, h, o, there, b))
    case Con{Em.Instr.kind{_}, +rest}:
      (a, b) = g
      ((h, (o, (there, a))), knows(rest, rt, ps, l, h, o, there, b))
    case Con{Em.Instr.lab{_}, +rest}:
      (a, b) = g
      ((h, (o, (there, a))), knows(rest, rt, ps, l, h, o, there, b))
    case Con{Em.Instr.if{+c, +d}, +rest}:
      (a, r) = g
      (b, e) = r
      (knows(c, rt, ps, l, h, o, there, a), (knows(d, rt, ps, l, h, o, there, b), knows(rest, rt, ps, l, h, o, there, e)))
    case Con{Em.Instr.when{+c}, +rest}:
      (a, b) = g
      (knows(c, rt, ps, l, h, o, there, a), knows(rest, rt, ps, l, h, o, there, b))
    case Con{Em.Instr.loop{+c}, +rest}:
      (a, b) = g
      (knows(c, rt, ps, l, h, o, there, a), knows(rest, rt, ps, l, h, o, there, b))
    case Con{Em.Instr.op{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.i64{_, _}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.mask{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.ref{_, _, _, _}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.i32{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.get{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.set{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.tee{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.reg{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.reg_set{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.load{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.store{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.load8{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.store8{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.grow{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.call{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.br{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.jump{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.goto{_}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.flo{_, _}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.flat_grow{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.flat_store{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)
    case Con{Em.Instr.flat_load{}, +rest}:
      knows(rest, rt, ps, l, h, o, there, g)

def codes(fs: List<&2, Nt.Fun>, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +h: Nt.Home, +o: Ob.Obj, +there: {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>}, g: Lb.Codes(Oj.Funs.put(fs), Lk.Obj.labels(o))) -> Wo.Labs(fs, Nu.Nums{rt, ps, l}):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +k, +c}, +rest}:
      (a, b) = g
      ((+i = U32.from_nat(k); +r = Em.Ins.seen(c, i, Em.Seen{0, False{}}); +b = Bo.IsLoop(f, k, c); +me = Bo.Me(b, f, k); -t1 = Us.Knows(Bo.Inner(r, i, c, me), Nu.Nums{rt, ps, l}); Li.body(r, i, c, me, Nu.Nums{rt, ps, l}, Loc.seen.cells(c, i, Em.Seen{0, False{}}), Spl.bool(b, b2 => @h2: Us.Knows(Bo.Wrap(b2, Bo.Inner(r, i, c, me)), Nu.Nums{rt, ps, l}) -> t1, h2 => Kit.p2.fst(t1, Unit, h2), h2 => h2)((%Bo.shape(f, k, c) : Us.Knows(Bo.Body.xs(_), Nu.Nums{rt, ps, l}); knows(Bo.Body.xs(Em.Fun.put(Nt.Fun{f, k, c})), rt, ps, l, h, o, there, a))))), codes(rest, rt, ps, l, h, o, there, b))

# All homes
# ---------

def app(fs: List<&2, Nt.Fun>, -gs: List<&2, Nt.Fun>, -n: Nu.Nums, a: Wo.Labs(fs, n), b: Wo.Labs(gs, n)) -> Wo.Labs(List.append(&2, Nt.Fun, fs, gs), n):
  match fs:
    case Nil{}:
      b
    case Con{Nt.Fun{_, _, _}, +rest}:
      (c, d) = a
      (c, app(rest, gs, n, d, b))

def homes(ps: List<&2, Nt.Part>, +rt: Ob.Obj, +qs: List<&2, Nb.Part>, +l: Lk.Linked, e: Th.Each(ps, Nu.Homes(rt, qs))) -> Wo.Labs(Nt.Parts.funs(ps), Nu.Nums{rt, qs, l}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +rest}:
      (a, b) = e
      app(fs, Nt.Parts.funs(rest), Nu.Nums{rt, qs, l}, codes(fs, rt, qs, l, h, Ob.Obj.of(fs), a, (%Equal.sym(Ob.Obj, Ob.Obj.of(fs), Oj.adds(Oj.Funs.put(fs), Ob.Obj.empty()), Oj.funs(fs, Ob.Obj.empty())) : Lb.Codes(Oj.Funs.put(fs), Lk.Obj.labels(_)); Lb.adds.it(Oj.Funs.put(fs), Nil{}, Ob.Obj.empty()))), homes(rest, rt, qs, l, b))
