# selection: the label that two labels meet at, in Flow
# ====================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp

# with frames and without, the step is the same
def Meet(+s: Fl.Step, +t: Fl.Step, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>) -> Data:
  Gc.Alt(Hp.Ex(List<&2, Word(8n)>, j => Gc.And({s == Fl.Step.done{Fl.Val.lab{j}} : Fl.Step}, {t == Fl.Step.ret(bs, Fl.Val.lab{j}, fs) : Fl.Step})), Gc.And({s == Fl.Step.stuck{} : Fl.Step}, {t == Fl.Step.stuck{} : Fl.Step}))

def meet.of(m: Maybe<Bk.Term>, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>) -> Meet(Fl.Step.min.of(m, Nil{}, Nil{}), Fl.Step.min.of(m, bs, fs), bs, fs):
  match m:
    case None{}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Var{_}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Ref{_}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Ann{_, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Let{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Typ{_}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Min{_, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.All{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Lam{_, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.App{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Sig{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Tup{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Prj{_}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Enu{_}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Lab{+j}}:
      Inl{(j, ({==}, {==}))}
    case Some{Bk.Term.Mat{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Efq{}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Eql{_, _, _}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Rfl{}}:
      Inr{({==}, {==})}
    case Some{Bk.Term.Rwt{_, _, _}}:
      Inr{({==}, {==})}

def meet(u: Fl.Val, v: Fl.Val, +bs: List<&2, Fl.Block>, +fs: List<&2, Fl.Frame>) -> Meet(Fl.Step.min(u, v, Nil{}, Nil{}), Fl.Step.min(u, v, bs, fs), bs, fs):
  match u v:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      meet.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs)
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      Inr{({==}, {==})}
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      Inr{({==}, {==})}
    case Fl.Val.rfl{} _:
      Inr{({==}, {==})}
    case Fl.Val.opq{} _:
      Inr{({==}, {==})}
    case Fl.Val.tup{_, _, _} _:
      Inr{({==}, {==})}
    case Fl.Val.ctor{_, _} _:
      Inr{({==}, {==})}
    case Fl.Val.nat{_} _:
      Inr{({==}, {==})}
    case Fl.Val.u32{_} _:
      Inr{({==}, {==})}
    case Fl.Val.word{_, _} _:
      Inr{({==}, {==})}
    case Fl.Val.odd{_} _:
      Inr{({==}, {==})}
    case Fl.Val.fun{_, _} _:
      Inr{({==}, {==})}
    case Fl.Val.exp{_, _} _:
      Inr{({==}, {==})}
    case Fl.Val.nil{} _:
      Inr{({==}, {==})}
    case Fl.Val.con{_, _} _:
      Inr{({==}, {==})}
