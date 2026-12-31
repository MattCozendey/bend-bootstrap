import Base
import ../Book/impl.bend as Bk
import ../Program/impl.bend as Pg
import ./Build/impl.bend as Bd
import ./Build/program.bend as Pr
import ./Native/impl.bend as Nt
import ./Native/calls.bend as Nc
import ./Flow/impl.bend as Fl
import ./Flow/spec.bend as Fs
import ../Targets/Wasm/tuning.bend as Tune
import ../Targets/Pair/partner.bend as Pa
import ../Targets/shared/roles/cut.bend as Cu
import ../Targets/shared/roles/proofs/never.bend as Nv
import ../Targets/shared/roles/proofs/cut_ok.bend as Ck

def Two() -> Bk.Quan:
  Bk.Quan.Q2{}

def Nest(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Bk.Term.Var{0n}
    case 1n+m:
      Bk.Term.App{Two(), Nest(m), Bk.Term.Var{0n}}

# main applies its input to itself; the other def has the empty name
def Main() -> Bk.Def:
  Bk.Def{Pg.Program.name.main(), Bk.Term.Efq{}, Bk.Term.Lam{Two(), Nest(4n)}, True{}}

def Bare() -> Bk.Def:
  Bk.Def{Nil{}, Bk.Term.Efq{}, Bk.Term.Lam{Two(), Bk.Term.Var{0n}}, True{}}

def Home(s: Nt.Side, k: List<&2, Word(8n)>) -> Nt.Home:
  Nt.Home.def{s, k}

def Base.homes() -> List<&2, Nt.Home>:
  [Home(Nt.Side.call{}, Pg.Program.name.main()), Home(Nt.Side.value{}, Pg.Program.name.main()), Home(Nt.Side.tree{}, Pg.Program.name.main())]

def Bare.homes() -> List<&2, Nt.Home>:
  [Home(Nt.Side.call{}, Nil{}), Home(Nt.Side.value{}, Nil{}), Home(Nt.Side.tree{}, Nil{})]

def Bit(b: Bool) -> Word(8n):
  WCon{b, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}

def Step.is_wrong(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case _:
      False{}

# the helper at the first cut, with as many values as its frame has
def Fill(n: Nat) -> Fl.Val:
  match n:
    case 0n:
      Fl.Val.nil{}
    case 1n+p:
      Fl.Val.con{Fl.Val.rfl{}, Fill(p)}

def First(cs: List<&2, Cu.Cut>, +q: Fs.Prog, +m: Nat) -> Word(8n):
  match cs:
    case Nil{}:
      WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}
    case Con{Cu.Cut{f, n, _, Fl.Block{g, _, _, _}}, _}:
      Bit(Step.is_wrong(Nv.Helper.at(~Tune.limits(), q, g, Pa.Offer{f, Fill(Nat.sub(n, 1n)), [0n]}, m)))

def Show(+ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> List<&2, Word(8n)>:
  +q = Pr.Book.prog(~Tune.limits(), 0n, ds, hs)
  [Bit(Pr.Homes.are_once(hs) && Pr.Prog.is_closed(q, Bd.Defs.of(ds))), Bit(Fs.Prog.is_ok(q)), Bit(Ck.Apart(q)), First(Nv.Prog.cuts(q), q, 0n)]

def Homes(ds: List<&2, Bk.Def>) -> List<&2, Nt.Home>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Con{Home(Nt.Side.call{}, k), Con{Home(Nt.Side.value{}, k), Con{Home(Nt.Side.tree{}, k), Homes(rest)}}}

def Both.of(+ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), Show(ds, Homes(ds)), Show(Con{Bare(), ds}, Homes(Con{Bare(), ds})))

def Both(m: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match m:
    case None{}:
      Nil{}
    case Some{ds}:
      Both.of(ds)

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Both(Bk.Book.read(p))
