# The engine: the homes of a tested program
# =========================================
#
# The engine tests only the homes that it looked at (Us). Of the other ones it knows that they
# were right in the last program (Kept). Here both give, for each home of the new table (Hs):
# its object is the one of the engine now (object), it is there for the start or for a home
# that names it (held), and each home that it names is there or has no def (there).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/ctrl.bend as Ct
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ../spec.bend as Sp
import ./sets.bend as St
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
import ./prog_one.bend as Po
import ../../../Shared/proofs/bools.bend as Bo
import ./prog_looked.bend as Pl
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Compiler/shared.bend as Cfg
import ./owed.bend as Ow
import ./tab_laws.bend as Pf

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

# What the law is about
# ---------------------

# n, h, ds, t, ts: the engine, its book and its turns; as: what it was asked for since then;
# js, ps: what the search proposes; ss: the homes that the start names now
type Cx<-R: Data, -TO: Data, -L: Data> is Data:
  Cx{n: Op.Seed<R>, h: Op.Ops(TO, L), ds: List<&2, Bk.Def>, t: Tn.Turn(R, TO), ts: Tn.Turns(R, TO), as: List<&2, Nt.Home>, js: List<&2, Nt.Home>, ps: Hm.Homes<Wk.Seen<TO>>, ss: List<&2, Nt.Home>}

def Seed(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> Op.Seed<R>:
  match c:
    case Cx{n, _, _, _, _, _, _, _, _}:
      n

def Ops(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> Op.Ops(TO, L):
  match c:
    case Cx{_, h, _, _, _, _, _, _, _}:
      h

def Ds(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> List<&2, Bk.Def>:
  match c:
    case Cx{_, _, ds, _, _, _, _, _, _}:
      ds

def One(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> Tn.Turn(R, TO):
  match c:
    case Cx{_, _, _, t, _, _, _, _, _}:
      t

def Rest(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> Tn.Turns(R, TO):
  match c:
    case Cx{_, _, _, _, ts, _, _, _, _}:
      ts

def Asks(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, as, _, _, _}:
      as

def Js(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, _, js, _, _}:
      js

def Ps(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> Hm.Homes<Wk.Seen<TO>>:
  match c:
    case Cx{_, _, _, _, _, _, _, ps, _}:
      ps

def Ss(-R: Data, -TO: Data, -L: Data, c: Cx<R, TO, L>) -> List<&2, Nt.Home>:
  match c:
    case Cx{_, _, _, _, _, _, _, _, ss}:
      ss

# the engine with its last program, and the engine now
def Old(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Co.Engine<R, TO, L>:
  Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Ops(R, TO, L, c), Seed(R, TO, L, c))

def New(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Co.Engine<R, TO, L>:
  Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c)), Seed(R, TO, L, c))

def Last(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Co.Last<TO, L>:
  Co.Engine.last(R, TO, L, Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))

def Marks(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Co.Picked:
  Co.Last.changes(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))

# the homes that were looked at, and the tables before and now
def Us(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> List<&2, Nt.Home>:
  La.Looked(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Js(R, TO, L, c))

def Was(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Hm.Homes<Wk.Seen<TO>>:
  Co.Last.homes(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))

def Hs(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>) -> Hm.Homes<Wk.Seen<TO>>:
  Co.Homes.renew(~Co.Engine<R, TO, L>, ~TO, ~(h => s => Co.Engine.object(R, TO, L, h, s)), Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))

# the last program
def Reg(-R: Data, -TO: Data, -L: Data, +c: Cx<R, TO, L>) -> G.Reg(TO):
  Tn.Turns.homes(R, TO, Con{One(R, TO, L, c), Rest(R, TO, L, c)})

def Obj(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, +c: Cx<R, TO, L>, +i: Nt.Home) -> Maybe<&2, TO>:
  La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(R, Seed(R, TO, L, c)), Ds(R, TO, L, c), i)

def Given(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>) -> Data:
  K.P2(Op.Same(TO, L, Ds(R, TO, L, c), Ops(R, TO, L, c)), K.P2(La.Kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Seed(R, TO, L, c), Ops(R, TO, L, c), Con{One(R, TO, L, c), Rest(R, TO, L, c)}), T(Co.Homes.are_program(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))))

# The parts of what is given
# --------------------------

def given.same(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> Op.Same(TO, L, Ds(R, TO, L, c), Ops(R, TO, L, c)):
  (a, _) = g
  a

def given.kept(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> La.Kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Seed(R, TO, L, c), Ops(R, TO, L, c), Con{One(R, TO, L, c), Rest(R, TO, L, c)}):
  (_, (a, _)) = g
  a

def given.fine(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> T(Co.Homes.are_program(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  (_, (_, a)) = g
  a

def kept.good(~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, -t: Tn.Turn(R, TO), -r: Tn.Turns(R, TO), -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, -rt: R, k: La.Kept.in(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, r}, la, st, rt)) -> St.Good(Co.Last.changes(TO, L, la)):
  (_, (_, (_, (_, (_, (a, _)))))) = k
  a

def kept.table(~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, -t: Tn.Turn(R, TO), -r: Tn.Turns(R, TO), -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, -rt: R, k: La.Kept.in(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, r}, la, st, rt)) -> La.Table(TO, Co.Last.homes(TO, L, la), Tn.Turns.homes(R, TO, Con{t, r})):
  (_, (_, (_, (_, (_, (_, (a, _))))))) = k
  a

def kept.stay(~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, -t: Tn.Turn(R, TO), -r: Tn.Turns(R, TO), -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, -rt: R, k: La.Kept.in(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Con{t, r}, la, st, rt)) -> La.Stay(~R, ~TO, ~L, ~hom, ~nam, Tn.Turns.homes(R, TO, Con{t, r}), la, st):
  (_, (_, (_, (_, (_, (_, (_, a))))))) = k
  a

def good(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> St.Good(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  kept.good(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, One(R, TO, L, c), Rest(R, TO, L, c), Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Op.Seed.runtime(R, Seed(R, TO, L, c)), given.kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))

def table(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> La.Table(TO, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Reg(R, TO, L, c)):
  kept.table(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, One(R, TO, L, c), Rest(R, TO, L, c), Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Op.Seed.runtime(R, Seed(R, TO, L, c)), given.kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))

def stay(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> La.Stay(~R, ~TO, ~L, ~hom, ~nam, Reg(R, TO, L, c), Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  kept.stay(~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, One(R, TO, L, c), Rest(R, TO, L, c), Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Op.Seed.runtime(R, Seed(R, TO, L, c)), given.kept(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))

# the three parts of the test
def starts.held(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> T(Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  +a = Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))
  +b = Co.Homes.are_there(TO, Ss(R, TO, L, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
  K.and.l(a, b, K.and.l(Bool.and(a, b), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), given.fine(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)))

def starts.there(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> T(Co.Homes.are_there(TO, Ss(R, TO, L, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  +a = Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))
  +b = Co.Homes.are_there(TO, Ss(R, TO, L, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
  K.and.r(a, b, K.and.l(Bool.and(a, b), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), given.fine(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)))

def looked.fine(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> T(Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  +a = Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))
  +b = Co.Homes.are_there(TO, Ss(R, TO, L, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
  K.and.r(Bool.and(a, b), Co.Homes.are_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), given.fine(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))

# A home of the last program
# --------------------------

def stay.if(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: TO, +o: TO, -m: Maybe<&2, Nb.Part>, +la: Co.Last<TO, L>, +st: Co.Engine<R, TO, L>, ec: {Hm.Home.cmp(h, i) == c : Cmp}, e: {G.Its(TO, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, TO>},
  a: La.Stays(~R, ~TO, ~L, ~hom, ~nam, i, q, la, st), more: ({G.Its(TO, m) == Some{o} : Maybe<&2, TO>} -> La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, o, la, st))) -> La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, o, la, st):
  match c:
    case LT{}:
      K.none.some(TO, La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, o, la, st), o, e)
    case EQ{}:
      %K.some.inj(TO, q, o, e) : La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, _, la, st)
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : La.Stays(~R, ~TO, ~L, ~hom, ~nam, _, q, la, st)
      a
    case GT{}:
      more(e)

def stay.at(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, gs: G.Reg(TO), +h: Nt.Home, +o: TO, e: {G.Get(TO, gs, h) == Some{o} : Maybe<&2, TO>}, +la: Co.Last<TO, L>, +st: Co.Engine<R, TO, L>, s: La.Stay(~R, ~TO, ~L, ~hom, ~nam, gs, la, st)) -> La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, o, la, st):
  match gs:
    case Nil{}:
      K.none.some(TO, La.Stays(~R, ~TO, ~L, ~hom, ~nam, h, o, la, st), o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, b) = s
      stay.if(~R, ~TO, ~L, ~hom, ~nam, Hm.Home.cmp(h, i), h, i, q, o, G.Find(TO, rest, h), la, st, {==}, e, a, x => stay.at(~R, ~TO, ~L, ~hom, ~nam, rest, h, o, x, la, st, b))

def stays.seen(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -i: Nt.Home, -o: TO, -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, s: La.Stays(~R, ~TO, ~L, ~hom, ~nam, i, o, la, st)) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, Co.Last.homes(TO, L, la))) == Some{o} : Maybe<&2, TO>}:
  (a, _) = s
  a

def stays.held(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -i: Nt.Home, -o: TO, -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, s: La.Stays(~R, ~TO, ~L, ~hom, ~nam, i, o, la, st)) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Co.Last.homes(TO, L, la)), i, Co.Last.homes(TO, L, la), Co.Last.start(TO, L, la))):
  (_, (a, _)) = s
  a

# what a home without a mark has
def Quiet(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, +i: Nt.Home, +o: TO, +la: Co.Last<TO, L>, +st: Co.Engine<R, TO, L>) -> Data:
  K.P2({Co.Engine.object(R, TO, L, i, st) == Some{o} : Maybe<&2, TO>}, T(Co.Homes.are_there(TO, hom(o), Co.Last.homes(TO, L, la), Co.Engine.defs(R, TO, L, st))))

def unless.no(b: Bool, -p: Data, e: F(b), h: La.Unless(b, p)) -> p:
  match b:
    case True{}:
      K.ft(p, e)
    case False{}:
      h

def stays.quiet(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +i: Nt.Home, +o: TO, +la: Co.Last<TO, L>, +st: Co.Engine<R, TO, L>, q: F(Co.Picked.has(Co.Last.changes(TO, L, la), Be.Home.name(i))), s: La.Stays(~R, ~TO, ~L, ~hom, ~nam, i, o, la, st)) -> Quiet(~R, ~TO, ~L, ~hom, i, o, la, st):
  (_, (_, a)) = s
  unless.no(Co.Picked.has(Co.Last.changes(TO, L, la), Be.Home.name(i)), Quiet(~R, ~TO, ~L, ~hom, i, o, la, st), q, a)

def was.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, m: Maybe<&2, Wk.Seen<TO>>, x: Maybe<&2, TO>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +em: {Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == m : Maybe<&2, Wk.Seen<TO>>}, +ex: {G.Get(TO, Reg(R, TO, L, c), i) == x : Maybe<&2, TO>}) -> {Wk.Seen.obj(TO, m) == x : Maybe<&2, TO>}:
  match m x:
    case _ Some{+q}:
      %em : {Wk.Seen.obj(TO, _) == Some{q} : Maybe<&2, TO>}
      stays.seen(~R, ~TO, ~L, ~hom, ~nam, i, q, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), stay.at(~R, ~TO, ~L, ~hom, ~nam, Reg(R, TO, L, c), i, q, ex, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), stay(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)))
    case None{} None{}:
      {==}
    case Some{+s} None{}:
      +has = {(%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{s}, em) : T(Maybe.is_some(&2, Wk.Seen<TO>, _)); {==}) : T(Wk.Homes.has(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))}
      K.ff({Wk.Seen.obj(TO, Some{s}) == None{} : Maybe<&2, TO>}, (%ex : T(Maybe.is_some(&2, TO, _)); Po.table.at(TO, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Reg(R, TO, L, c), has, table(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))))

# FACT: the old table has the objects of the last program
def was(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) == G.Get(TO, Reg(R, TO, L, c), i) : Maybe<&2, TO>}:
  was.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), G.Get(TO, Reg(R, TO, L, c), i), c, i, g, {==}, {==})

# what is known of a home of the old table
def was.stays(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +s: Wk.Seen<TO>, +o: TO, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{s} : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, Some{s}) == Some{o} : Maybe<&2, TO>}) -> La.Stays(~R, ~TO, ~L, ~hom, ~nam, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  stay.at(~R, ~TO, ~L, ~hom, ~nam, Reg(R, TO, L, c), i, o, Equal.trans(Maybe<&2, TO>, G.Get(TO, Reg(R, TO, L, c), i), Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Some{o}, Equal.sym(Maybe<&2, TO>, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), G.Get(TO, Reg(R, TO, L, c), i), was(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g)),
    (%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{s}, e) : {Wk.Seen.obj(TO, _) == Some{o} : Maybe<&2, TO>}; eo)), Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), stay(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g))

# Marks
# -----

def not.by(b: Bool, -a: Bool, f: (T(b) -> T(a)), n: F(a)) -> F(b):
  match b:
    case True{}:
      Pl.not.both(a, f({==}), n, F(True{}))
    case False{}:
      {==}

# a home whose def has a mark was looked at
def marked(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), d: T(Tu.Home.is_def(i)), e: T(Co.Picked.has(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i)))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i)):
  match i:
    case Nt.Home.rt{}:
      K.ff(T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Nt.Home.rt{})), d)
    case Nt.Home.def{+s, +k}:
      +ks = Co.Picked.names(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))
      Pl.once.has(Be.Names.homes(ks, Js(R, TO, L, c)), Nt.Home.def{s, k}, {==}, Pl.names.homes(ks, Js(R, TO, L, c), s, k, Bo.or.l(Co.Names.has(ks, k), Be.Homes.are_in.by(~Nt.Home.is_eq, Js(R, TO, L, c), Nt.Home.def{s, k}), (%St.picked.has(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), k, good(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)) : T(_); e))))

def quiet(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +d: T(Tu.Home.is_def(i)), n: F(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> F(Co.Picked.has(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i))):
  not.by(Co.Picked.has(Marks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Be.Home.name(i)), Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), x => marked(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, d, x), n)

# The new table
# -------------

def some.def(-TO: Data, i: Nt.Home, -hs: Hm.Homes<Wk.Seen<TO>>, e: T(Wk.Homes.has(Wk.Seen<TO>, i, hs))) -> T(Tu.Home.is_def(i)):
  match i:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      e

def has.some(-TO: Data, +i: Nt.Home, +hs: Hm.Homes<Wk.Seen<TO>>, -s: Wk.Seen<TO>, e: {Hm.Homes.get(Wk.Seen<TO>, i, hs) == Some{s} : Maybe<&2, Wk.Seen<TO>>}) -> T(Wk.Homes.has(Wk.Seen<TO>, i, hs)):
  %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, hs), Some{s}, e) : T(Maybe.is_some(&2, Wk.Seen<TO>, _))
  {==}

# a home that was looked at is as the search proposes, with its object now; the others stay
def new.in(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>, +i: Nt.Home, d: T(Tu.Home.is_def(i)), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Pl.Now(R, TO, L, i, Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) : Maybe<&2, Wk.Seen<TO>>}:
  (%e : {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Bool.pick(Maybe<&2, Wk.Seen<TO>>, _, Pl.Now(R, TO, L, i, Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, Wk.Seen<TO>>}; Pl.renew.get(~R, ~TO, ~L, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, d))

def new.out(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, +c: Cx<R, TO, L>, +i: Nt.Home, d: T(Tu.Home.is_def(i)), e: F(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) : Maybe<&2, Wk.Seen<TO>>}:
  (%e : {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Bool.pick(Maybe<&2, Wk.Seen<TO>>, _, Pl.Now(R, TO, L, i, Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))) : Maybe<&2, Wk.Seen<TO>>}; Pl.renew.get(~R, ~TO, ~L, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, d))

def now.object(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, x: Maybe<&2, TO>, +s: Wk.Seen<TO>, +o: TO, e: {Co.Seen.with(TO, m, x) == Some{s} : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, Some{s}) == Some{o} : Maybe<&2, TO>}) -> {x == Some{o} : Maybe<&2, TO>}:
  match m x:
    case Some{Wk.Seen{_, +k, +q}} Some{+o0}:
      Equal.trans(Maybe<&2, TO>, Some{o0}, Wk.Seen.obj(TO, Some{s}), Some{o}, Equal.cong(Maybe<&2, Wk.Seen<TO>>, Maybe<&2, TO>, y => Wk.Seen.obj(TO, y), Some{Wk.Seen{o0, k, q}}, Some{s}, e), eo)
    case Some{Wk.Seen{_, _, _}} None{}:
      K.none.some(Wk.Seen<TO>, {None{} == Some{o} : Maybe<&2, TO>}, s, e)
    case None{} Some{+o0}:
      K.none.some(Wk.Seen<TO>, {Some{o0} == Some{o} : Maybe<&2, TO>}, s, e)
    case None{} None{}:
      K.none.some(Wk.Seen<TO>, {None{} == Some{o} : Maybe<&2, TO>}, s, e)

# an object is there after more questions
def object.asks(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, as: List<&2, Nt.Home>, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +i: Nt.Home, +o: TO, has: {Co.Engine.object(R, TO, L, i, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n)) == Some{o} : Maybe<&2, TO>}) -> {Co.Engine.object(R, TO, L, i, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Op.asks(TO, L, as, h), n)) == Some{o} : Maybe<&2, TO>}:
  match as:
    case Nil{}:
      has
    case Con{Nt.Home.def{+s, +k}, +rest}:
      La.an_object_stays(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, n, Op.asks(TO, L, rest, h), s, k, i, o, object.asks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, rest, n, h, i, o, has))
    case Con{Nt.Home.rt{}, +rest}:
      object.asks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, rest, n, h, i, o, has)

# what is known of a home that was not looked at
def old.quiet(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +d: T(Tu.Home.is_def(i)), +n: F(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i)), +s: Wk.Seen<TO>, +o: TO, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{s} : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, Some{s}) == Some{o} : Maybe<&2, TO>}) -> Quiet(~R, ~TO, ~L, ~hom, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)):
  stays.quiet(~R, ~TO, ~L, ~hom, ~nam, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), quiet(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, d, n), was.stays(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, s, o, Equal.trans(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{s}, Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), new.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i, d, n)), e), eo))

def quiet.object(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, -i: Nt.Home, -o: TO, -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, q: Quiet(~R, ~TO, ~L, ~hom, i, o, la, st)) -> {Co.Engine.object(R, TO, L, i, st) == Some{o} : Maybe<&2, TO>}:
  (a, _) = q
  a

def quiet.there(~R: Data, ~TO: Data, ~L: Data, ~hom: TO -> List<&2, Nt.Home>, -i: Nt.Home, -o: TO, -la: Co.Last<TO, L>, -st: Co.Engine<R, TO, L>, q: Quiet(~R, ~TO, ~L, ~hom, i, o, la, st)) -> T(Co.Homes.are_there(TO, hom(o), Co.Last.homes(TO, L, la), Co.Engine.defs(R, TO, L, st))):
  (_, a) = q
  a

def object.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +d: T(Tu.Home.is_def(i)), +s: Wk.Seen<TO>, +o: TO, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{s} : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, Some{s}) == Some{o} : Maybe<&2, TO>}, +eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == b : Bool}) -> {Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}:
  match b:
    case True{}:
      now.object(TO, Hm.Homes.get(Wk.Seen<TO>, i, Ps(R, TO, L, c)), Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), s, o, Equal.trans(Maybe<&2, Wk.Seen<TO>>, Pl.Now(R, TO, L, i, Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{s}, Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Pl.Now(R, TO, L, i, Ps(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), new.in(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i, d, eb)), e), eo)
    case False{}:
      object.asks(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Asks(R, TO, L, c), Seed(R, TO, L, c), Ops(R, TO, L, c), i, o, quiet.object(~R, ~TO, ~L, ~hom, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), old.quiet(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, d, eb, s, o, e, eo)))

# FACT: a home of the new table has the object that the engine has now
def object(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +s: Wk.Seen<TO>, +o: TO, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{s} : Maybe<&2, Wk.Seen<TO>>}, eo: {Wk.Seen.obj(TO, Some{s}) == Some{o} : Maybe<&2, TO>}) -> {Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}:
  object.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), c, i, g, some.def(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), has.some(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), s, e)), s, o, e, eo, {==})

# A compile of the book
# ---------------------

def same.now(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c)) -> Op.Same(TO, L, Ds(R, TO, L, c), Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c))):
  %Equal.sym(List<&2, Bk.Def>, Op.book(TO, L, Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c))), Op.book(TO, L, Ops(R, TO, L, c)), Op.asks.book(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c))) : Sp.Books.same(Ds(R, TO, L, c), _)
  given.same(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g)

def got.object.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, m: Maybe<&2, Wk.Out<TO>>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Co.Engine<R, TO, L>, +o: TO, e: {Maybe.map(&2, Wk.Out<TO>, TO, x => Wk.Out.obj(TO, x), m) == Some{o} : Maybe<&2, TO>}) -> {La.Got.obj(TO, Co.Engine<R, TO, L>, Co.Engine.look(~lim, ~R, ~TO, ~L, ~mk, ~hom, m, s, k, st)) == Some{o} : Maybe<&2, TO>}:
  match m:
    case Some{Wk.Out{_, _, _}}:
      e
    case None{}:
      K.none.some(TO, {La.Got.obj(TO, Co.Engine<R, TO, L>, Co.Engine.look(~lim, ~R, ~TO, ~L, ~mk, ~hom, None{}, s, k, st)) == Some{o} : Maybe<&2, TO>}, o, e)

def got.object(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, i: Nt.Home, +st: Co.Engine<R, TO, L>, +o: TO, e: {Co.Engine.object(R, TO, L, i, st) == Some{o} : Maybe<&2, TO>}) -> {La.Got.obj(TO, Co.Engine<R, TO, L>, Co.Engine.get(~lim, ~R, ~TO, ~L, ~mk, ~hom, st, i)) == Some{o} : Maybe<&2, TO>}:
  match i:
    case Nt.Home.rt{}:
      e
    case Nt.Home.def{+s, +k}:
      got.object.if(~lim, ~R, ~TO, ~L, ~mk, ~hom, Co.Entry.out(TO, Nm.Trie.get(Co.Entry<TO>, k, Co.Engine.entries(R, TO, L, st)), s), s, k, st, o, e)

# FACT: this object is the one of a fresh compile
def compiled(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, e: {Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}) -> {Obj(~lim, ~R, ~TO, ~L, ~mk, c, i) == Some{o} : Maybe<&2, TO>}:
  Equal.trans(Maybe<&2, TO>, Obj(~lim, ~R, ~TO, ~L, ~mk, c, i), La.Got.obj(TO, Co.Engine<R, TO, L>, Co.Engine.get(~lim, ~R, ~TO, ~L, ~mk, ~hom, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i)), Some{o}, Equal.sym(Maybe<&2, TO>, La.Got.obj(TO, Co.Engine<R, TO, L>, Co.Engine.get(~lim, ~R, ~TO, ~L, ~mk, ~hom, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i)), Obj(~lim, ~R, ~TO, ~L, ~mk, c, i), La.an_object(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Seed(R, TO, L, c), Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c)), Ds(R, TO, L, c), same.now(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), i)), got.object(~lim, ~R, ~TO, ~L, ~mk, ~hom, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), o, e))

# an object of some functions
def Made(~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +o: TO) -> Data:
  Sigma<&2, &2, List<&2, Nt.Fun>, fs => {o == mk(fs) : TO}>

def made.opt(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>, -b: Bd.Book, +ob: TO, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Some{Wk.Out.of(~lim, ~TO, ~mk, o, ks)}, b}) == Some{ob} : Maybe<&2, TO>}) -> Made(~TO, ~mk, ob):
  match o:
    case Dr.Opt{+bs, _}:
      (Sl.Home.funs(~lim, bs), Equal.sym(TO, mk(Sl.Home.funs(~lim, bs)), ob, K.some.inj(TO, mk(Sl.Home.funs(~lim, bs)), ob, e)))

def made.known(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, -b: Bd.Book, +ob: TO, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Some{Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)}, b}) == Some{ob} : Maybe<&2, TO>}) -> Made(~TO, ~mk, ob):
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      +r = Bd.Scope.of(~lim, Bd.Def.names(d), ifs)
      made.opt(~lim, ~TO, ~mk, Bd.Def.opt(~lim, s, n, fd, sg, r, Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(r), b, ob, e)

def made.def(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, m: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, +ob: TO, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, m, kn, s), b}) == Some{ob} : Maybe<&2, TO>}) -> Made(~TO, ~mk, ob):
  match m:
    case Some{+d}:
      made.known(~lim, ~TO, ~mk, kn, s, d, b, ob, e)
    case None{}:
      K.none.some(TO, Made(~TO, ~mk, ob), ob, e)

def made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +f: Nat, +ds: List<&2, Bk.Def>, i: Nt.Home, +ob: TO, e: {La.Object(~lim, ~TO, ~mk, f, ds, i) == Some{ob} : Maybe<&2, TO>}) -> Made(~TO, ~mk, ob):
  match i:
    case Nt.Home.rt{}:
      K.none.some(TO, Made(~TO, ~mk, ob), ob, e)
    case Nt.Home.def{+s, +k}:
      made.def(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, f, ds), s, Op.Fresh.book(~lim, f, ds), ob, e)

def names.made(~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +o: TO, m: Made(~TO, ~mk, o), +j: Nt.Home, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j))) -> T(nam(o, j)):
  (+fs, +eo) = m
  %Equal.sym(TO, o, mk(fs), eo) : T(nam(_, j))
  namof(fs, j, (%eo : T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(_), j)); e))

# Homes without a def
# -------------------

def free.if(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -b: Bd.Book, e: T(Bool.not(Maybe.is_some(&2, Bk.Def, m)))) -> {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, m, kn, s), b}) == None{} : Maybe<&2, TO>}:
  match m:
    case Some{+d}:
      K.ff({La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, Some{d}, kn, s), b}) == None{} : Maybe<&2, TO>}, e)
    case None{}:
      {==}

# FACT: a compile makes nothing of a home without a def
def free.none(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, j: Nt.Home, g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), e: T(Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))) -> {Obj(~lim, ~R, ~TO, ~L, ~mk, c, j) == None{} : Maybe<&2, TO>}:
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      free.if(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(R, TO, L, c))), Op.Fresh(~lim, Op.Seed.fuel(R, Seed(R, TO, L, c)), Ds(R, TO, L, c)), s, Op.Fresh.book(~lim, Op.Seed.fuel(R, Seed(R, TO, L, c)), Ds(R, TO, L, c)), (%La.the_defs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Seed(R, TO, L, c), Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c)), Ds(R, TO, L, c), same.now(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), k) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e))

def free.now(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, j: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), e: T(Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))) -> T(Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{_, +k}:
      +old = Nm.Trie.get(Bk.Def, k, Co.Engine.defs(R, TO, L, Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
      +now = Nm.Trie.get(Bk.Def, k, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
      +all = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Ds(R, TO, L, c)))
      %Equal.sym(Maybe<&2, Bk.Def>, now, all, La.the_defs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Seed(R, TO, L, c), Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c)), Ds(R, TO, L, c), same.now(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), k)) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _)))
      (%La.the_defs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, Seed(R, TO, L, c), Ops(R, TO, L, c), Ds(R, TO, L, c), given.same(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), k) : T(Bool.not(Maybe.is_some(&2, Bk.Def, _))); e)

# The users of a home
# -------------------

# FACT: a home that names j is among the homes of the users of j
def user(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), +c: Cx<R, TO, L>, i: Nt.Home, +o: TO, +e: {Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}, +j: Nt.Home, in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Be.Names.homes(Co.Home.users(j, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Nil{}), i)):
  match i:
    case Nt.Home.rt{}:
      K.none.some(TO, T(Be.Homes.are_in.by(~Nt.Home.is_eq, Be.Names.homes(Co.Home.users(j, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Nil{}), Nt.Home.rt{})), o, e)
    case Nt.Home.def{+s, +k}:
      +ks = Co.Home.users(j, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))
      Pl.names.homes(ks, Nil{}, s, k, Bo.or.l(Co.Names.has(ks, k), False{}, Po.uses.at(hom(o), k, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), j, La.the_users(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, ~hdefs, Seed(R, TO, L, c), Op.asks(TO, L, Asks(R, TO, L, c), Ops(R, TO, L, c)), Nt.Home.def{s, k}, o, e), in)))

# Each home is there for another one
# ----------------------------------

# the test of a home that was looked at, and of those that its old object names
def tested(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> T(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  K.and.l(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Seen.homes(~TO, ~hom, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)), Pl.fine.at(~R, ~TO, ~L, ~hom, ~nam, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, looked.fine(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), e))

def tested.old(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> T(Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Seen.homes(~TO, ~hom, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  K.and.r(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Seen.homes(~TO, ~hom, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)), Pl.fine.at(~R, ~TO, ~L, ~hom, ~nam, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, looked.fine(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), e))

def held.in(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, b: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i))) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  +all = {(%e : T(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, _, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))); tested(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, b)) : T(Bool.and(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Some{Wk.Seen{o, r, p}}, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)), Co.Homes.are_there(TO, hom(o), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))))}
  %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{Wk.Seen{o, r, p}}, e) : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)))
  K.and.l(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Some{Wk.Seen{o, r, p}}, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)), Co.Homes.are_there(TO, hom(o), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), all)

# h: the home that i is there for. b: h was looked at
def held.by(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +h: Nt.Home, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, Some{h}}} : Maybe<&2, Wk.Seen<TO>>}, +q: TO, +r1: Nat, +p1: Maybe<&2, Nt.Home>, +em: {Hm.Homes.get(Wk.Seen<TO>, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{q, r1, p1}} : Maybe<&2, Wk.Seen<TO>>}, +a: T(Bool.and(Nat.is_lt(r1, r), nam(q, i))),
  eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), h) == b : Bool}) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  match b:
    case True{}:
      Pl.held.at(~TO, ~nam, hom(q), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), i, (%em : T(Co.Homes.are_held(~TO, ~nam, ~Nt.Home.is_eq, Co.Seen.homes(~TO, ~hom, _), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))); tested.old(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, h, g, eb)), namin(q, i, K.and.r(Nat.is_lt(r1, r), nam(q, i), a)))
    case False{}:
      %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{Wk.Seen{o, r, Some{h}}}, e) : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)))
      %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), new.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, h, some.def(TO, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), has.some(TO, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Wk.Seen{q, r1, p1}, em)), eb)) : T(Co.Seen.is_over(~TO, ~nam, _, i, r))
      %Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{Wk.Seen{q, r1, p1}}, em) : T(Co.Seen.is_over(~TO, ~nam, _, i, r))
      a

def held.for(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, m: Maybe<&2, Wk.Seen<TO>>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +h: Nt.Home, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, Some{h}}} : Maybe<&2, Wk.Seen<TO>>}, +em: {Hm.Homes.get(Wk.Seen<TO>, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == m : Maybe<&2, Wk.Seen<TO>>}, +a: T(Co.Seen.is_over(~TO, ~nam, m, i, r))) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  match m:
    case None{}:
      K.ff(T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))), a)
    case Some{Wk.Seen{+q, +r1, +p1}}:
      held.by(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), h), c, i, g, o, r, h, e, q, r1, p1, em, a, {==})

# a home that was not looked at: it was there for p before
def held.out(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, p: Maybe<&2, Nt.Home>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, a: T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Some{Wk.Seen{o, r, p}}, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))))) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  match p:
    case None{}:
      Pl.held.at(~TO, ~nam, Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), i, starts.held(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, g), a)
    case Some{+h}:
      held.for(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, Hm.Homes.get(Wk.Seen<TO>, h, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), c, i, g, o, r, h, e, {==}, a)

def held.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == b : Bool}) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  match b:
    case True{}:
      held.in(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, o, r, p, e, eb)
    case False{}:
      +ew = {Equal.trans(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Some{Wk.Seen{o, r, p}}, Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), new.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, i, some.def(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), has.some(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Wk.Seen{o, r, p}, e)), eb)), e) : {Hm.Homes.get(Wk.Seen<TO>, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}}
      held.out(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, p, c, i, g, o, r, e, (%ew : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, i, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Last.start(TO, L, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))); stays.held(~R, ~TO, ~L, ~hom, ~nam, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), was.stays(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, Wk.Seen{o, r, p}, o, ew, {==}))))

# FACT: each home of the new table is there for the start, or for a home that names it
def held(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))):
  held.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~namin, Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), c, i, g, o, r, p, e, {==})

# No home is missed
# -----------------

def missed.apart(start: Bool, +apart: Bool, h: T(Bool.not(Ct.Or.then(start, u => Bool.not(apart))))) -> T(apart):
  match start:
    case True{}:
      K.ff(T(apart), h)
    case False{}:
      %Bo.not.not(apart) : T(_)
      h

def none.of(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, e: F(Maybe.is_some(&2, Wk.Seen<TO>, m))) -> {m == None{} : Maybe<&2, Wk.Seen<TO>>}:
  match m:
    case Some{+s}:
      K.ft({Some{s} == None{} : Maybe<&2, Wk.Seen<TO>>}, e)
    case None{}:
      {==}

# the home j is gone, but i names it. f: j has no def
def missed.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, f: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +j: Nt.Home, +in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j)), a: T(Bool.not(Co.Home.is_missed(~TO, ~nam, ~Nt.Home.is_eq, f, Co.Home.users(j, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c))))) -> T(f):
  match f:
    case True{}:
      {==}
    case False{}:
      +start = Be.Homes.are_in.by(~Nt.Home.is_eq, Ss(R, TO, L, c), j)
      +us = Be.Names.homes(Co.Home.users(j, Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Nil{})
      +m = Co.Homes.are_apart(~TO, ~nam, us, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))
      +ob = {object(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, Wk.Seen{o, r, p}, o, e, {==}) : {Co.Engine.object(R, TO, L, i, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{o} : Maybe<&2, TO>}}
      Pl.not.both(nam(o, j), names.made(~TO, ~mk, ~hom, ~nam, ~namof, o, made(~lim, ~TO, ~mk, Op.Seed.fuel(R, Seed(R, TO, L, c)), Ds(R, TO, L, c), i, o, compiled(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, o, ob)), j, in), K.not.t(nam(o, j), (%e : T(Bool.not(Co.Seen.names(~TO, ~nam, _, j))); Pl.apart.at(~TO, ~nam, us, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i, missed.apart(start, m, a), user(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, ~hdefs, c, i, o, ob, j, in)))), T(False{}))

# b: j was looked at
def gone.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +j: Nt.Home, +in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j)), +w: T(Wk.Homes.has(Wk.Seen<TO>, j, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), +n: F(Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), +eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j) == b : Bool}) -> T(Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  match b:
    case True{}:
      missed.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), c, i, g, o, r, p, e, j, in, (%none.of(TO, Hm.Homes.get(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), n) : T(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, _, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))); tested(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, j, g, eb)))
    case False{}:
      Pl.not.both(Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), (%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Hm.Homes.get(Wk.Seen<TO>, j, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), new.out(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c, j, some.def(TO, j, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), w), eb)) : T(Maybe.is_some(&2, Wk.Seen<TO>, _)); w), n, T(Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))))

# b: j is there now
def fits.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +j: Nt.Home, +in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j)), +w: T(Wk.Homes.has(Wk.Seen<TO>, j, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), +eb: {Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == b : Bool}) -> T(Pl.Fits(TO, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  match b:
    case True{}:
      Bo.or.l(Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), eb)
    case False{}:
      Bo.or.r(Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), gone.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), j), c, i, g, o, r, p, e, j, in, w, eb, {==}))

# a home that i names, when i was not looked at
def fits(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +q: Quiet(~R, ~TO, ~L, ~hom, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), +j: Nt.Home, +in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), j))) -> T(Pl.Fits(TO, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  Bo.or.case(Wk.Homes.has(Wk.Seen<TO>, j, Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), T(Pl.Fits(TO, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))), Pl.there.at(TO, hom(o), Was(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), j, quiet.there(~R, ~TO, ~L, ~hom, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), q), in), x => fits.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), c, i, g, o, r, p, e, j, in, x, {==}), x => Bo.or.r(Wk.Homes.has(Wk.Seen<TO>, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), free.now(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, j, g, x)))

# js are homes of ls
def Sub(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2(T(Be.Homes.are_in.by(~Nt.Home.is_eq, ls, j)), Sub(rest, ls))

def sub.con(js: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>, +h: Nt.Home, s: Sub(js, ls)) -> Sub(js, Con{h, ls}):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, b) = s
      (Po.homes.tail(h, ls, j, a), sub.con(rest, ls, h, b))

def sub.refl(js: List<&2, Nt.Home>) -> Sub(js, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (Po.homes.head(j, rest, j, Same.home.refl(j)), sub.con(rest, rest, j, sub.refl(rest)))

def there.out(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, js: List<&2, Nt.Home>, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +q: Quiet(~R, ~TO, ~L, ~hom, i, o, Last(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Old(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), s: Sub(js, hom(o))) -> T(Co.Homes.are_there(TO, js, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (a, b) = s
      K.and.i(Pl.Fits(TO, j, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), Co.Homes.are_there(TO, rest, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), fits(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, c, i, g, o, r, p, e, q, j, a), there.out(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, rest, c, i, g, o, r, p, e, q, b))

def there.if(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, b: Bool, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}, +eb: {Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i) == b : Bool}) -> T(Co.Homes.are_there(TO, hom(o), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  match b:
    case True{}:
      K.and.r(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Some{Wk.Seen{o, r, p}}, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c)), Co.Homes.are_there(TO, hom(o), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c))), (%e : T(Co.Seen.is_fine(~TO, ~hom, ~nam, ~Nt.Home.is_eq, _, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Ss(R, TO, L, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)), Co.Engine.users(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))); tested(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, eb)))
    case False{}:
      there.out(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, hom(o), c, i, g, o, r, p, e, old.quiet(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c, i, g, some.def(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), has.some(TO, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Wk.Seen{o, r, p}, e)), eb, Wk.Seen{o, r, p}, o, e, {==}), sub.refl(hom(o)))

# FACT: each home that a home of the new table names is there, or has no def
def there(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~sth: R -> List<&2, Nt.Home>, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<TO>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ~hdefs: @o: TO -> Ow.All.defs(hom(o)), ~namof: @+fs: List<&2, Nt.Fun> -> @+h: Nt.Home -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(mk(fs)), h) == True{} : Bool} -> {nam(mk(fs), h) == True{} : Bool}, +c: Cx<R, TO, L>, +i: Nt.Home, +g: Given(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, c), +o: TO, +r: Nat, +p: Maybe<&2, Nt.Home>, +e: {Hm.Homes.get(Wk.Seen<TO>, i, Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)) == Some{Wk.Seen{o, r, p}} : Maybe<&2, Wk.Seen<TO>>}) -> T(Co.Homes.are_there(TO, hom(o), Hs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), Co.Engine.defs(R, TO, L, New(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c)))):
  there.if(~lim, ~R, ~TO, ~L, ~P, ~mk, ~hom, ~nam, ~sth, ~str, ~emp, ~lnk, ~hdefs, ~namof, Be.Homes.are_in.by(~Nt.Home.is_eq, Us(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, c), i), c, i, g, o, r, p, e, {==})
