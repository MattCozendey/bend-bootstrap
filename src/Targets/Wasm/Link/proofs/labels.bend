# Link: a program uses the labels of its functions
# =================================================
#
# labels: in the program that the linker makes of some homes, each label that the code of a
# function names is in the table of the object of its home. So the program uses it
# (Nu.Used), as the simulation asks (Wo.Labs).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../shared/parts.bend as Pt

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
      (Li.fun(f, k, c, Nu.Nums{rt, ps, l}, knows(Bo.Body.xs(Em.Fun.put(Nt.Fun{f, k, c})), rt, ps, l, h, o, there, a)), codes(rest, rt, ps, l, h, o, there, b))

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
      app(fs, Nt.Parts.funs(rest), Nu.Nums{rt, qs, l}, codes(fs, rt, qs, l, h, Ob.Obj.of(fs), a, Lb.home(fs)), homes(rest, rt, qs, l, b))

# FACT: the program of the source Source{rs, ss, ps} uses the labels of its functions
def labels(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>, +l: Lk.Linked, +new: {Nb.Parts.are_new(Ls.Parts.objs(ps), [Pt.Part{Nt.Home.rt{}, Lk.Runtime.with(Ob.Obj.of(rs), ss)}]) == True{} : Bool}) ->
  Wo.Labs(So.Funs(Rup.Source{rs, ss, ps}), Nu.Nums{Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps), l}):
  +rt = Lk.Runtime.with(Ob.Obj.of(rs), ss)
  +qs = Ls.Parts.objs(ps)
  +n = {Nu.Nums{rt, qs, l} : Nu.Nums}
  +e = {Th.first(rt, qs) : {Nb.Parts.find(Nu.Homes(rt, qs), Nt.Home.rt{}) == Some{rt} : Maybe<&2, Ob.Obj>}}
  app(List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps), n,
    app(rs, ss, n, codes(rs, rt, qs, l, Nt.Home.rt{}, rt, e, Lb.helpers(rs, ss)), codes(ss, rt, qs, l, Nt.Home.rt{}, rt, e, Lb.starts(rs, ss))),
    homes(ps, rt, qs, l, Th.there(ps, rt, new)))
