# build: the proof that the log is the truth
# =========================================
#
# Compiler/Build/proofs/replay.bend says why a run that follows the log of another one is the same.
# ../Facts/proof.bend says what the answer of our solver in Known means.

import Base
import ../tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Code/impl.bend as Cd
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Face/impl.bend as Fc
import ../../../Compiler/Flat/impl.bend as Fa
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Drive/proofs/prog_opt.bend as Po
import ../../../Compiler/Select/impl.bend as Sl
import ../Object/impl.bend as Ob
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Facts/proofs/both.bend as Fb
import ../../../Compiler/Build/impl.bend as Bd
import ./spec.bend as Sp
import ../../../Compiler/Build/proofs/replay.bend as Re
import ../../../Compiler/Facts/proof.bend as Fp
import ./impl.bend as Bui
import ../../shared/walk.bend as Wk

def Log() -> Data:
  Maybe<&2, List<&2, Dr.Choice>>

def Opt.log(o: Dr.Opt) -> Log():
  match o:
    case Dr.Opt{_, lg}:
      lg

# what the log lg gives: the blocks of a run that follows it, or else the plain ones
def Again(lg: Log(), run: List<&2, Dr.Choice> -> Maybe<&2, List<&2, Fl.Block>>, plain: List<&2, Fl.Block>) -> Maybe<&2, List<&2, Fl.Block>>:
  match lg:
    case Some{cs}:
      run(cs)
    case None{}:
      Some{plain}

# The end of a run
# ----------------

# whether the blocks of the run are taken or not
def fit.at(fit: Bool, +bs: List<&2, Fl.Block>, +lg: Re.Choices(), +plain: List<&2, Fl.Block>, -run: List<&2, Dr.Choice> -> Maybe<&2, List<&2, Fl.Block>>, e: {run(Dr.Choices.rev(lg, Nil{})) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}) ->
  {Again(Opt.log(Dr.Opt.if(fit, bs, lg, u => plain)), run, plain) == Some{Sp.Opt.blocks(Dr.Opt.if(fit, bs, lg, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  match fit:
    case True{}:
      e
    case False{}:
      {==}

# the run that follows the choices of another one ends with its blocks
def end.run(+bs: List<&2, Fl.Block>, +w: Dr.World, +cs: Re.Choices(), -g: Dr.Chooser -> Dr.Blocks,
  t: @+rest: Re.Choices() -> {g(Re.Told(Re.then(cs, rest), Nil{})) == Dr.Blocks{Some{bs}, w, Re.Told(rest, Dr.Choices.rev(cs, Nil{}))} : Dr.Blocks}) ->
  {Dr.Blocks.replayed(g(Re.Told(Dr.Choices.rev(Dr.Choices.rev(cs, Nil{}), Nil{}), Nil{}))) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}:
  %Equal.sym(Re.Choices(), Dr.Choices.rev(Dr.Choices.rev(cs, Nil{}), Nil{}), Re.then(cs, Nil{}), Re.rev.rev(cs, Nil{}, Nil{})) : {Dr.Blocks.replayed(g(Re.Told(_, Nil{}))) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}
  %Equal.sym(Dr.Blocks, g(Re.Told(Re.then(cs, Nil{}), Nil{})), Dr.Blocks{Some{bs}, w, Re.Told(Nil{}, Dr.Choices.rev(cs, Nil{}))}, t(Nil{})) : {Dr.Blocks.replayed(_) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}
  {==}

def end.at(b: Maybe<&2, List<&2, Fl.Block>>, -r: Dr.Blocks, +w: Dr.World, +n: Nat, +z: Nat, +cs: Re.Choices(), +plain: List<&2, Fl.Block>, -g: Dr.Chooser -> Dr.Blocks, e: {r == Dr.Blocks{b, w, Re.With(n, z, Dr.Choices.rev(cs, Nil{}))} : Dr.Blocks},
  t: @+rest: Re.Choices() -> {g(Re.Told(Re.then(cs, rest), Nil{})) == Dr.Blocks{b, w, Re.Told(rest, Dr.Choices.rev(cs, Nil{}))} : Dr.Blocks}) ->
  {Again(Opt.log(Dr.Blocks.opt(r, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  match b:
    case Some{+bs}:
      %Equal.sym(Dr.Blocks, r, Dr.Blocks{Some{bs}, w, Re.With(n, z, Dr.Choices.rev(cs, Nil{}))}, e) : {Again(Opt.log(Dr.Blocks.opt(_, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(_, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}
      fit.at(Dr.Blocks.fit(bs), bs, Dr.Choices.rev(cs, Nil{}), plain, c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), end.run(bs, w, cs, g, t))
    case None{}:
      %Equal.sym(Dr.Blocks, r, Dr.Blocks{None{}, w, Re.With(n, z, Dr.Choices.rev(cs, Nil{}))}, e) : {Again(Opt.log(Dr.Blocks.opt(_, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(_, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}
      {==}

def end.ok(-r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +plain: List<&2, Fl.Block>, f: Re.Builds(r, Nil{}, g)) -> {Again(Opt.log(Dr.Blocks.opt(r, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  Re.use(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r, Nil{}, g, {Again(Opt.log(Dr.Blocks.opt(r, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}, f,
    +cs => +b => +w => +n => +z => +e => t => end.at(b, r, w, n, z, cs, plain, g, e, t))

# The calls and the value of a def
# --------------------------------

# plain: the plain code for the calls
def calls.plain(+d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(~Tune.limits(), False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(~Tune.limits(), False{}, None{}, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~Tune.limits(), False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  end.ok(Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~Tune.limits(), i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~Tune.limits(), i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), h)), plain,
    Re.rounds.ok(~Tune.limits(), Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~Tune.limits(), i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), Re.With(m, a, Nil{})), h => Dr.Worker.run(~Tune.limits(), i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), h), Nil{},
      Re.worker.ok(~Tune.limits(), i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), m, a, Nil{})))

# ks: the kinds of the loop. The log does not have them: the look at the code of d finds them again
def calls.split(fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(~Tune.limits(), fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(~Tune.limits(), fits, ks, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~Tune.limits(), fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  match fits ks:
    case True{} Some{+js}:
      +cy = Dr.Ctx.with(cx, Dr.Loop.at{js})
      end.ok(Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~Tune.limits(), Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~Tune.limits(), Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), h)), plain,
        Re.rounds.ok(~Tune.limits(), Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~Tune.limits(), Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), Re.With(m, a, Nil{})), h => Dr.Loop.first(~Tune.limits(), Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), h), Nil{},
          Re.loop.ok(~Tune.limits(), Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), m, a, Nil{})))
    case True{} None{}:
      calls.plain(d, i, cx, m, a, z, plain)
    case False{} _:
      calls.plain(d, i, cx, m, a, z, plain)

def calls.ok(+d: Cd.Def, +i: Fc.Info, +ns: Dr.Infos, +m: Nat, +a: Nat, +z: Nat) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.log{c}, z)), Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)))} : Maybe<&2, List<&2, Fl.Block>>}:
  +ks = Dr.Loop.find(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, ns})
  calls.split(Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, m, a, z, Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))

def values.ok(+d: Cd.Def, +i: Fc.Info, +ns: Dr.Infos, +m: Nat, +a: Nat, +z: Nat) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.value(Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.log{c}, z)), Fa.Def.value(Dr.Info.ds(i), d)) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.value(Dr.Info.ds(i), d)))} : Maybe<&2, List<&2, Fl.Block>>}:
  end.ok(Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~Tune.limits(), Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~Tune.limits(), Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~Tune.limits(), Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), h)), Fa.Def.value(Dr.Info.ds(i), d),
    Re.rounds.ok(~Tune.limits(), Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~Tune.limits(), Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), Re.With(m, a, Nil{})), h => Dr.Vals.run(~Tune.limits(), Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), h), Nil{},
      Re.vals.ok(~Tune.limits(), Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), m, a, Nil{})))

# The sides of a def
# ------------------

def call.again(lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(Nt.Side.call{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))), Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{cs}:
      {==}
    case None{}:
      {==}

def value.again(lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(Nt.Side.value{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))), Fa.Def.value(Dr.Info.ds(i), d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{cs}:
      {==}
    case None{}:
      {==}

# the side s of a def, whose log is replayed on what is known of the def
def Told.right(s: Nt.Side, -o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Data:
  {Sp.Side.replay(s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}

# over variables: with the numbers of a side Bend would count up to the acts that it may take
def told(+s: Nt.Side, +o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, h: {Sp.Side.replay(s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}) -> Told.right(s, o, ns, i, d):
  h

def call.ok(+m: Nat, +a: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d):
  told(Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d,
    Equal.trans(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(Nt.Side.call{}, Opt.log(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), ns, i, d),
    Again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))), Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)))},
    call.again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), ns, i, d), calls.ok(d, i, Dr.Info.own(ns, i, d), m, a, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))))

def value.ok(+m: Nat, +a: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d):
  told(Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d,
    Equal.trans(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(Nt.Side.value{}, Opt.log(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), ns, i, d),
    Again(Opt.log(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))), Fa.Def.value(Dr.Info.ds(i), d)), Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)))},
    value.again(Opt.log(Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), ns, i, d), values.ok(d, i, Dr.Info.own(ns, i, d), m, a, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d)))))

# the side of n defs is that of the optimizer; Bend counts to no number while n is unknown
def side.call(+n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Dr.Call.opt(~Tune.limits(), n, Dr.Info.own(ns, i, d), i, d) == Bd.Side.opt(~Tune.limits(), Nt.Side.call{}, n, ns, i, d) : Dr.Opt}:
  {==}

def side.value(+n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Dr.Value.opt(~Tune.limits(), n, Dr.Info.own(ns, i, d), i, d) == Bd.Side.opt(~Tune.limits(), Nt.Side.value{}, n, ns, i, d) : Dr.Opt}:
  {==}

def oracle.is(+n: Nat, +z: Nat) -> {Dr.Oracle.fuel{n, Dr.Growth.of(~Tune.limits(), z)} == Dr.Oracle.of(~Tune.limits(), n, z) : Dr.Oracle}:
  {==}

# FACT: the log of each side of a def gives the blocks of this side again
def side.ok(s: Nt.Side, n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(s, Bd.Side.opt(~Tune.limits(), s, n, ns, i, d), ns, i, d):
  match s n:
    case Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} 0n:
      {==}
    case Nt.Side.value{} 0n:
      {==}
    case Nt.Side.call{} 1n+(+p):
      %side.call(1n+p, ns, i, d) : Told.right(Nt.Side.call{}, _, ns, i, d)
      %Equal.sym(Dr.Opt, Dr.Call.opt(~Tune.limits(), 1n+p, Dr.Info.own(ns, i, d), i, d), Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.of(~Tune.limits(), 1n+p, Fc.Def.size(d)), Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), Po.call.eq(~Tune.limits(), p, Dr.Info.own(ns, i, d), i, d)) : Told.right(Nt.Side.call{}, _, ns, i, d)
      %oracle.is(1n+p, Fc.Def.size(d)) : Told.right(Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~Tune.limits(), d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, _, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d)
      call.ok(1n+p, Dr.Growth.of(~Tune.limits(), Fc.Def.size(d)), ns, i, d)
    case Nt.Side.value{} 1n+(+p):
      %side.value(1n+p, ns, i, d) : Told.right(Nt.Side.value{}, _, ns, i, d)
      %Equal.sym(Dr.Opt, Dr.Value.opt(~Tune.limits(), 1n+p, Dr.Info.own(ns, i, d), i, d), Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.of(~Tune.limits(), 1n+p, Fc.Def.size(d)), Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), Po.value.eq(~Tune.limits(), p, Dr.Info.own(ns, i, d), i, d)) : Told.right(Nt.Side.value{}, _, ns, i, d)
      %oracle.is(1n+p, Fc.Def.size(d)) : Told.right(Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~Tune.limits(), d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, _, Dr.Acts.of(~Tune.limits(), Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d)
      value.ok(1n+p, Dr.Growth.of(~Tune.limits(), Fc.Def.size(d)), ns, i, d)

# The object of a def
# -------------------

def funs.same(bs: List<&2, Fl.Block>) -> {Sl.Blocks.funs(~Tune.limits(), bs) == Sl.Home.funs(~Tune.limits(), bs) : List<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def out.ok(o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>, -s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -i: Fc.Info, -d: Cd.Def, e: Told.right(s, o, ns, i, d)) ->
  {Maybe.map(&2, List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Blocks.funs(~Tune.limits(), bs)), Sp.Side.replay(s, Wk.Out.log(Ob.Obj, Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks)), ns, i, d)) == Some{Wk.Out.obj(Ob.Obj, Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks))} : Maybe<&2, Ob.Obj>}:
  match o:
    case Dr.Opt{+bs, +lg}:
      %Equal.sym(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(s, lg, ns, i, d), Some{bs}, e) : {Maybe.map(&2, List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Blocks.funs(~Tune.limits(), bs)), _) == Some{Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs))} : Maybe<&2, Ob.Obj>}
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.funs(~Tune.limits(), bs), Sl.Home.funs(~Tune.limits(), bs), funs.same(bs)) : {Some{Ob.Obj.of(_)} == Some{Ob.Obj.of(Sl.Home.funs(~Tune.limits(), bs))} : Maybe<&2, Ob.Obj>}
      {==}

# FACT: the same for all that is known of a book
def known.ok(+n: Nat, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, +d: Bk.Def) ->
  {Sp.Known.replay(Bd.Known{0n, sg, ifs, fd}, s, Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d)), d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d))} : Maybe<&2, Ob.Obj>}:
  out.ok(Bd.Side.opt(~Tune.limits(), s, n, Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d)), Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)), s, Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d), side.ok(s, n, Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d)))

def log_perm_refl(lg: Log()) -> Sp.Log.Perm(lg, lg):
  match lg:
    case None{}:
      Unit{}
    case Some{_}:
      Sp.Choices.Perm.refl{{==}}

# The law
# -------

def Sp.the_log_is_the_truth(n, ds, s, d):
  (Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known.of(~Tune.limits(), n, ds), s, d)),
    (log_perm_refl(Wk.Out.log(Ob.Obj, Bui.Known.out(Bd.Known.of(~Tune.limits(), n, ds), s, d))),
      known.ok(n, Nv.Sigs.of(ds), Bd.Defs.ifaces(~Tune.limits(), ds, Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)), s, d)))

# What the answer of our solver means
# -----------------------------------

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# FACT: when it found the book ds, it checked a book in which each program does what it does in ds
def found.checked(+n: Nat, +ds: List<&2, Bk.Def>, h: {Bd.Known.found(Bd.Known.of(~Tune.limits(), n, ds)) == True{} : Bool}) -> Sigma<List<&2, Bk.Def>, es => Fp.Checked(ds, es)>:
  +k = Bd.Known.work(Bd.Defs.of(ds))
  Fp.book.checked(ds, k, and.l(Fx.Book.is_found(k, ds), Fx.Book.is_whole(ds),
    (%Fb.book.found_whole.eq(k, ds) : {_ == True{} : Bool}; h)))
