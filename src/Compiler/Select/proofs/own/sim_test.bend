# sim_test.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_val.bend as Sv
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../rel.bend as Re
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_env.bend as SeQ
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ./sim_end.bend as SnQ
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ./sim_pt.bend as SpQ

def Has(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a)))

def has.at(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w),
  +a: Sv.Ad, +q: {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd}) -> Has(own9, h, ls, e, v, a):
  ((%q : {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), (%q : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds))

def has.eq(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w),
  i: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) -> Hp.Ex(Sv.Ad, a => Has(own9, h, ls, e, v, a)):
  (+a, q) = i
  (a, has.at(own9, h, ls, e, v, w, g, holds, a, q))

def has.of(+own9: Ow.Own, +h: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +v: Fl.Val, evals: SeQ.Evals(own9, e, Re.Tree.of(v), ls, h)) -> Hp.Ex(Sv.Ad, a => Has(own9, h, ls, e, v, a)):
  (+w, (g, +holds)) = evals
  has.eq(own9, h, ls, e, v, w, g, holds, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def Given(+own9: Ow.Own, +p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, +a: Sv.Ad) -> Data:
  Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.value{})), Has(own9, Sp.Pt.h(p), Sp.Pt.ls(p), Sp.Pt.exp(p, b), v, a))

def given.has(+own9: Ow.Own, +p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), h: Hp.Ex(Sv.Ad, a => Has(own9, Sp.Pt.h(p), Sp.Pt.ls(p), Sp.Pt.exp(p, b), v, a))) -> Hp.Ex(Sv.Ad, a => Given(own9, p, b, v, a)):
  (+a, g) = h
  (a, (good, g))

def given.word(+own9: Ow.Own, p: Sp.Pt, +b: Fl.Atom, +v: Fl.Val, w: SnQ.Atom.word(own9, p, b, v)) -> Hp.Ex(Sv.Ad, a => Given(own9, p, b, v, a)):
  match p w:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{evals, good}:
      given.has(own9, Sp.Pt{env, k, m, ls, h, e, fs}, b, v, good, has.of(own9, h, ls, Sl.Atom.exp(env, b), v, evals))

def given.use(+own9: Ow.Own, -p: Sp.Pt, -b: Fl.Atom, -v: Fl.Val, -g: Data, i: Hp.Ex(Sv.Ad, a => Given(own9, p, b, v, a)), f: @+a: Sv.Ad -> Given(own9, p, b, v, a) -> g) -> g:
  (+a, h) = i
  f(a, h)

def stuck.run(+own9: Ow.Own, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Nt.Ins.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{Nt.Status.none(), SsQ.Here.state(own9, h)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Status.none()}, ls, SsQ.Here.state(own9, h), fs, Nt.Status.none(), SeQ.exp.imm(own9, h, Nt.Status.none(), ls))

def run.one(+own9: Ow.Own, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, SsQ.Here.state(own9, h), fs) == Nt.Ins.run(n, Sr.Pick(b, i, j), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  Sr.run.if(n, b, o, e, Sl.Exp.any(), i, j, ls, SsQ.Here.state(own9, h), fs, SnQ.test.one(own9, h, o, e, ls, w, b, g, t))
