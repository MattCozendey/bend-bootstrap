# Replay of the choices of a side.
# ================================
#
# Build/proofs/replay.bend gives the same blocks when following a run's log.
# Object construction uses Home.funs. Replay uses Blocks.funs.

import Base
import ../../../Compiler/shared.bend as Cfg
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
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/replay.bend as Re
import ../walk.bend as Wk
import ../log.bend as Sp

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
def calls.plain(~limits: Cfg.Limits, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(~limits, False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(~limits, False{}, None{}, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~limits, False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  end.ok(Dr.Rounds.run(~limits, Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~limits, Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), h)), plain,
    Re.rounds.ok(~limits, Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), Re.With(m, a, Nil{})), h => Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), h), Nil{},
      Re.worker.ok(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), cx, Dr.Def.world(1n, z), m, a, Nil{})))

# ks: the kinds of the loop. The log does not have them: the look at the code of d finds them again
def calls.split(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(~limits, fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(~limits, fits, ks, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~limits, fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  match fits ks:
    case True{} Some{+js}:
      +cy = Dr.Ctx.with(cx, Dr.Loop.at{js})
      end.ok(Dr.Rounds.run(~limits, Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~limits, Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), h)), plain,
        Re.rounds.ok(~limits, Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), Re.With(m, a, Nil{})), h => Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), h), Nil{},
          Re.loop.ok(~limits, Cd.Def.name(d), Dr.Info.ds(i), js, cy, Dr.Def.world(1n, z), m, a, Nil{})))
    case True{} None{}:
      calls.plain(~limits, d, i, cx, m, a, z, plain)
    case False{} _:
      calls.plain(~limits, d, i, cx, m, a, z, plain)

def calls.ok(~limits: Cfg.Limits, +d: Cd.Def, +i: Fc.Info, +ns: Dr.Infos, +m: Nat, +a: Nat, +z: Nat) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.log{c}, z)), Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)))} : Maybe<&2, List<&2, Fl.Block>>}:
  +ks = Dr.Loop.find(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns})
  calls.split(~limits, Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, m, a, z, Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))

def values.ok(~limits: Cfg.Limits, +d: Cd.Def, +i: Fc.Info, +ns: Dr.Infos, +m: Nat, +a: Nat, +z: Nat) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.value(Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.log{c}, z)), Fa.Def.value(Dr.Info.ds(i), d)) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Fa.Def.value(Dr.Info.ds(i), d)))} : Maybe<&2, List<&2, Fl.Block>>}:
  end.ok(Dr.Rounds.run(~limits, Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), Re.With(m, a, Nil{}))), h => Dr.Rounds.run(~limits, Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), h)), Fa.Def.value(Dr.Info.ds(i), d),
    Re.rounds.ok(~limits, Dr.Drive.depth(z), Dr.Ctx{Dr.Val.home(d), d, ns}, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Vals.run(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), Re.With(m, a, Nil{})), h => Dr.Vals.run(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), h), Nil{},
      Re.vals.ok(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(List.length(&2, Bool, Dr.Info.ds(i)), z), m, a, Nil{})))

# The sides of a def
# ------------------

def call.again(~limits: Cfg.Limits, lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(~limits, Nt.Side.call{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~limits, Fc.Def.size(d)))), Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{cs}:
      {==}
    case None{}:
      {==}

def value.again(~limits: Cfg.Limits, lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(~limits, Nt.Side.value{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~limits, Fc.Def.size(d)))), Fa.Def.value(Dr.Info.ds(i), d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{cs}:
      {==}
    case None{}:
      {==}

# the side s of a def, whose log is replayed on what is known of the def
def Told.right(~limits: Cfg.Limits, s: Nt.Side, -o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Data:
  {Sp.Side.replay(~limits, s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}

# over variables: with the numbers of a side Bend would count up to the acts that it may take
def told(~limits: Cfg.Limits, +s: Nt.Side, +o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, h: {Sp.Side.replay(~limits, s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}) -> Told.right(~limits, s, o, ns, i, d):
  h

def call.ok(~limits: Cfg.Limits, +m: Nat, +a: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(~limits, Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d):
  told(~limits, Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d,
    Equal.trans(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(~limits, Nt.Side.call{}, Opt.log(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), ns, i, d),
    Again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~limits, Fc.Def.size(d)))), Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)))},
    call.again(~limits, Opt.log(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))), ns, i, d), calls.ok(~limits, d, i, Dr.Info.own(ns, i, d), m, a, Dr.Acts.of(~limits, Fc.Def.size(d)))))

def value.ok(~limits: Cfg.Limits, +m: Nat, +a: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(~limits, Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d):
  told(~limits, Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d,
    Equal.trans(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(~limits, Nt.Side.value{}, Opt.log(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), ns, i, d),
    Again(Opt.log(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), c => Dr.Blocks.replayed(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(~limits, Fc.Def.size(d)))), Fa.Def.value(Dr.Info.ds(i), d)), Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)))},
    value.again(~limits, Opt.log(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{m, a}, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d))), ns, i, d), values.ok(~limits, d, i, Dr.Info.own(ns, i, d), m, a, Dr.Acts.of(~limits, Fc.Def.size(d)))))

# the side of n defs is that of the optimizer; Bend counts to no number while n is unknown
def side.call(~limits: Cfg.Limits, +n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Dr.Call.opt(~limits, n, Dr.Info.own(ns, i, d), i, d) == Bd.Side.opt(~limits, Nt.Side.call{}, n, ns, i, d) : Dr.Opt}:
  {==}

def side.value(~limits: Cfg.Limits, +n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Dr.Value.opt(~limits, n, Dr.Info.own(ns, i, d), i, d) == Bd.Side.opt(~limits, Nt.Side.value{}, n, ns, i, d) : Dr.Opt}:
  {==}

def oracle.is(~limits: Cfg.Limits, +n: Nat, +z: Nat) -> {Dr.Oracle.fuel{n, Dr.Growth.of(~limits, z)} == Dr.Oracle.of(~limits, n, z) : Dr.Oracle}:
  {==}

# FACT: the log of each side of a def gives the blocks of this side again
def side.ok(~limits: Cfg.Limits, s: Nt.Side, n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(~limits, s, Bd.Side.opt(~limits, s, n, ns, i, d), ns, i, d):
  match s n:
    case Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} 0n:
      {==}
    case Nt.Side.value{} 0n:
      {==}
    case Nt.Side.call{} 1n+(+p):
      %side.call(~limits, 1n+p, ns, i, d) : Told.right(~limits, Nt.Side.call{}, _, ns, i, d)
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, Dr.Info.own(ns, i, d), i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), Po.call.eq(~limits, p, Dr.Info.own(ns, i, d), i, d)) : Told.right(~limits, Nt.Side.call{}, _, ns, i, d)
      %oracle.is(~limits, 1n+p, Fc.Def.size(d)) : Told.right(~limits, Nt.Side.call{}, Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, _, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)), ns, i, d)
      call.ok(~limits, 1n+p, Dr.Growth.of(~limits, Fc.Def.size(d)), ns, i, d)
    case Nt.Side.value{} 1n+(+p):
      %side.value(~limits, 1n+p, ns, i, d) : Told.right(~limits, Nt.Side.value{}, _, ns, i, d)
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, Dr.Info.own(ns, i, d), i, d), Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), Po.value.eq(~limits, p, Dr.Info.own(ns, i, d), i, d)) : Told.right(~limits, Nt.Side.value{}, _, ns, i, d)
      %oracle.is(~limits, 1n+p, Fc.Def.size(d)) : Told.right(~limits, Nt.Side.value{}, Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}, _, Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), ns, i, d)
      value.ok(~limits, 1n+p, Dr.Growth.of(~limits, Fc.Def.size(d)), ns, i, d)

# The object of a def
# -------------------

def funs.same(~limits: Cfg.Limits, bs: List<&2, Fl.Block>) -> {Sl.Blocks.funs(~limits, bs) == Sl.Home.funs(~limits, bs) : List<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def out.ok(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>, -s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -i: Fc.Info, -d: Cd.Def, e: Told.right(~limits, s, o, ns, i, d)) ->
  {Maybe.map(&2, List<&2, Fl.Block>, O, bs => of(Sl.Blocks.funs(~limits, bs)), Sp.Side.replay(~limits, s, Wk.Out.log(O, Wk.Out.of(~limits, ~O, ~of, o, ks)), ns, i, d)) == Some{Wk.Out.obj(O, Wk.Out.of(~limits, ~O, ~of, o, ks))} : Maybe<&2, O>}:
  match o:
    case Dr.Opt{+bs, +lg}:
      %Equal.sym(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(~limits, s, lg, ns, i, d), Some{bs}, e) : {Maybe.map(&2, List<&2, Fl.Block>, O, bs => of(Sl.Blocks.funs(~limits, bs)), _) == Some{of(Sl.Home.funs(~limits, bs))} : Maybe<&2, O>}
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.funs(~limits, bs), Sl.Home.funs(~limits, bs), funs.same(~limits, bs)) : {Some{of(_)} == Some{of(Sl.Home.funs(~limits, bs))} : Maybe<&2, O>}
      {==}

# FACT: the same for all that is known of a book
def known.ok(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +n: Nat, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, +d: Bk.Def) ->
  {Sp.Known.replay(~limits, ~O, ~of, Bd.Known{0n, sg, ifs, fd}, s, Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known{n, sg, ifs, fd}, s, d)), d) == Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known{n, sg, ifs, fd}, s, d))} : Maybe<&2, O>}:
  out.ok(~limits, ~O, ~of, Bd.Side.opt(~limits, s, n, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d)), Bd.Scope.names(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)), s, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d), side.ok(~limits, s, n, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), Bd.Def.code(fd, sg, d)))

def log_perm_refl(lg: Log()) -> Sp.Log.Perm(lg, lg):
  match lg:
    case None{}:
      Unit{}
    case Some{_}:
      Sp.Choices.Perm.refl{{==}}

# The actual choices already form a witness. The server reuses the
# stronger equality on that log when it answers an individual request.
def fresh.replays(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +d: Bk.Def) ->
  {Sp.Known.replay(~limits, ~O, ~of, Bd.Known.of(~limits, 0n, ds), s,
    Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d)), d) ==
      Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d))} : Maybe<&2, O>}:
  known.ok(~limits, ~O, ~of, n, Nv.Sigs.of(ds), Bd.Defs.ifaces(~limits, ds, Bd.Known.found(Bd.Known.of(~limits, n, ds)),
    Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(~limits, n, ds)), s, d)

def truth(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O) -> Sp.Truth(~limits, ~O, ~of):
  +n => +ds => +s => +d =>
    (Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d)),
      (log_perm_refl(Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, Bd.Known.of(~limits, n, ds), s, d))),
        fresh.replays(~limits, ~O, ~of, n, ds, s, d)))
