# Replay the optimizer log for one side of a definition.
# ====================================================

import Base
import ../../Compiler/shared.bend as Cfg
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Code/impl.bend as Cd
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Flow/impl.bend as Fl
import ../../Compiler/Face/impl.bend as Fc
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Select/impl.bend as Sl
import ../../Compiler/Build/impl.bend as Bd
import ./walk.bend as Wk

def Opt.blocks(o: Dr.Opt) -> List<&2, Fl.Block>:
  match o:
    case Dr.Opt{bs, _}:
      bs

# the blocks of the side s of the def with the code d, when the optimizer takes all
# its decisions from the log lg: Some{} when these are the ones that it asks for, no
# more and no less. A log None{} says that the def has its plain code
def Side.replay(~limits: Cfg.Limits, s: Nt.Side, lg: Maybe<&2, List<&2, Dr.Choice>>, ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Maybe<&2, List<&2, Fl.Block>>:
  match s lg:
    case Nt.Side.call{} Some{cs}:
      Dr.Blocks.replayed(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{cs}, Dr.Acts.of(~limits, Fc.Def.size(d))))
    case Nt.Side.value{} Some{cs}:
      Dr.Blocks.replayed(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{cs}, Dr.Acts.of(~limits, Fc.Def.size(d))))
    case s0 _:
      Some{Opt.blocks(Bd.Side.opt(~limits, s0, 0n, ns, i, d))}

# the object of the side s of the def d that the log lg gives
def Known.replay(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +kn: Bd.Known, s: Nt.Side, lg: Maybe<&2, List<&2, Dr.Choice>>, +d: Bk.Def) -> Maybe<&2, O>:
  Maybe.map(&2, List<&2, Fl.Block>, O, bs => of(Sl.Blocks.funs(~limits, bs)),
    Side.replay(~limits, s, lg, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), Bd.Known.ifaces(kn))),
      Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), Bd.Known.ifaces(kn))), Bd.Def.code(Bd.Known.found(kn), Bd.Known.sigs(kn), d)))

# Permutations of optimizer choice logs
type Choices.Perm<-xs: List<&2, Dr.Choice>, -ys: List<&2, Dr.Choice>> is Data:
  Choices.Perm.refl{e: {xs == ys : List<&2, Dr.Choice>}}
  Choices.Perm.skip{x: Dr.Choice, a: List<&2, Dr.Choice>, b: List<&2, Dr.Choice>, ex: {xs == Con{x, a} : List<&2, Dr.Choice>}, ey: {ys == Con{x, b} : List<&2, Dr.Choice>}, p: Choices.Perm<a, b>}
  Choices.Perm.swap{x: Dr.Choice, y: Dr.Choice, a: List<&2, Dr.Choice>, ex: {xs == Con{x, Con{y, a}} : List<&2, Dr.Choice>}, ey: {ys == Con{y, Con{x, a}} : List<&2, Dr.Choice>}}
  Choices.Perm.trans{mid: List<&2, Dr.Choice>, p: Choices.Perm<xs, mid>, q: Choices.Perm<mid, ys>}

def Log.Perm(a: Maybe<&2, List<&2, Dr.Choice>>, b: Maybe<&2, List<&2, Dr.Choice>>) -> Data:
  match a b:
    case None{} None{}:
      Unit
    case Some{xs} Some{ys}:
      Choices.Perm<xs, ys>
    case _ _:
      Empty

# Replaying the choices with zero fuel gives the object of the original compile.
def Truth(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O) -> Type:
  @+n: Nat -> @+ds: List<&2, Bk.Def> -> @+s: Nt.Side -> @+d: Bk.Def ->
  Sigma<Maybe<&2, List<&2, Dr.Choice>>, lg =>
    Log.Perm(Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d)), lg) &
      {Known.replay(~limits, ~O, ~of, Bd.Known.of(~limits, 0n, ds), s, lg, d) ==
        Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d))} : Maybe<&2, O>}>
