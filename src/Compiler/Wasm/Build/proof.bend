# build: the proof that the log is the truth
# =========================================
#
# Compiler/Build/proofs/replay.bend says why a run that follows the log of another one is the same.
# ../Facts/proof.bend says what the answer of our solver in Known means.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/prog_opt.bend as Po
import ../../Select/impl.bend as Sl
import ../Object/impl.bend as Ob
import ../../Facts/impl.bend as Fx
import ../../Facts/proofs/both.bend as Fb
import ../../Build/impl.bend as Bd
import ./spec.bend as Sp
import ../../Build/proofs/replay.bend as Re
import ../../Facts/proof.bend as Fp
import ./impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../Drive/proofs/terms.bend as Te

def Ctx.home(+d: Cd.Def, ns: Nm.Trie<Fc.Info>, i: Fc.Info) -> Dr.Ctx:
  Dr.Ctx{Dr.Val.home(d), d, Dr.Info.own(ns, i, d)}

def opt.calls(+d: Cd.Def, +i: Fc.Info, +ns: Nm.Trie<Fc.Info>, p: Nat) -> Dr.Opt:
  Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.fuel{1n+p, Dr.Growth.of(Fc.Def.size(d))}, Dr.Acts.of(Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d))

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

def end.ok(-r: Dr.Blocks, -g: Dr.Chooser -> Dr.Blocks, +plain: List<&2, Fl.Block>, f: Re.Builds(r, Nil{}, g)) -> {Again(Opt.log(Dr.Blocks.opt(r, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  Re.use(Maybe<&2, List<&2, Fl.Block>>, Dr.Blocks, b => w => h => Dr.Blocks{b, w, h}, r, Nil{}, g, {Again(Opt.log(Dr.Blocks.opt(r, u => plain)), c => Dr.Blocks.replayed(g(Re.Told(c, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u => plain))} : Maybe<&2, List<&2, Fl.Block>>}, f,
    +cs => b => +w => +n => +z => e => t => (-t1 = Dr.Choices.rev(cs, Nil{}); By.maybe(List<&2, Fl.Block>, b, b2 => @e2: {r == Dr.Blocks{b2, w, Re.With(n, z, t1)} : Dr.Blocks} -> @t2: (@+rest: Re.Choices() -> {g(Re.Told(Re.then(cs, rest), Nil{})) == Dr.Blocks{b2, w, Re.Told(rest, t1)} : Dr.Blocks}) -> {Again(Opt.log(Dr.Blocks.opt(r, u3 => plain)), c2 => Dr.Blocks.replayed(g(Re.Told(c2, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(r, u3 => plain))} : Maybe<&2, List<&2, Fl.Block>>}, e2 => t2 => (%Equal.sym(Dr.Blocks, r, Dr.Blocks{None{}, w, Re.With(n, z, t1)}, e2) : {Again(Opt.log(Dr.Blocks.opt(_, u3 => plain)), c2 => Dr.Blocks.replayed(g(Re.Told(c2, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(_, u3 => plain))} : Maybe<&2, List<&2, Fl.Block>>}; {==}), +bs => e2 => t2 => (%Equal.sym(Dr.Blocks, r, Dr.Blocks{Some{bs}, w, Re.With(n, z, t1)}, e2) : {Again(Opt.log(Dr.Blocks.opt(_, u3 => plain)), c2 => Dr.Blocks.replayed(g(Re.Told(c2, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(_, u3 => plain))} : Maybe<&2, List<&2, Fl.Block>>}; By.bool(Dr.Blocks.fit(bs), fit => {Again(Opt.log(Dr.Opt.if(fit, bs, t1, u2 => plain)), c2 => Dr.Blocks.replayed(g(Re.Told(c2, Nil{}))), plain) == Some{Sp.Opt.blocks(Dr.Opt.if(fit, bs, t1, u2 => plain))} : Maybe<&2, List<&2, Fl.Block>>}, (%Equal.sym(Re.Choices(), Dr.Choices.rev(t1, Nil{}), Re.then(cs, Nil{}), Re.rev.rev(cs, Nil{}, Nil{})) : {Dr.Blocks.replayed(g(Re.Told(_, Nil{}))) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}; %Equal.sym(Dr.Blocks, g(Re.Told(Re.then(cs, Nil{}), Nil{})), Dr.Blocks{Some{bs}, w, Re.Told(Nil{}, t1)}, t2(Nil{})) : {Dr.Blocks.replayed(_) == Some{Fa.Blocks.rev(bs, Nil{})} : Maybe<&2, List<&2, Fl.Block>>}; {==}), {==})))(e)(t)))

# The calls and the value of a def
# --------------------------------

# plain: the plain code for the calls
def calls.plain(+d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(False{}, None{}, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(False{}, None{}, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  +t3 = Te.entry.ds(i, d)
  +t2 = Dr.Def.world(1n, z)
  -t1 = Dr.Worker.run(i, t3, cx, t2, Re.With(m, a, Nil{}))
  end.ok(Dr.Rounds.run(Dr.Drive.depth(z), cx, 1n, t1), h => Dr.Rounds.run(Dr.Drive.depth(z), cx, 1n, Dr.Worker.run(i, t3, cx, t2, h)), plain,
    Re.rounds.ok(Dr.Drive.depth(z), cx, 1n, t1, h => Dr.Worker.run(i, t3, cx, t2, h), Nil{},
      Re.worker.ok(i, t3, cx, t2, m, a, Nil{})))

# ks: the kinds of the loop. The log does not have them: the look at the code of d finds them again
def calls.split(fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +d: Cd.Def, +i: Fc.Info, +cx: Dr.Ctx, +m: Nat, +a: Nat, +z: Nat, +plain: List<&2, Fl.Block>) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Loop.calls(fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain)), c => Dr.Blocks.replayed(Dr.Loop.calls(fits, ks, d, i, cx, Dr.Oracle.log{c}, z)), plain) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(fits, ks, d, i, cx, Dr.Oracle.fuel{m, a}, z), u => plain))} : Maybe<&2, List<&2, Fl.Block>>}:
  match fits ks:
    case True{} Some{+js}:
      +t3 = Cd.Def.name(d)
      +t2 = Dr.Def.world(1n, z)
      +cy = Dr.Ctx.with(cx, Dr.Loop.at{js})
      -t1 = Dr.Loop.first(t3, Dr.Info.ds(i), js, cy, t2, Re.With(m, a, Nil{}))
      end.ok(Dr.Rounds.run(Dr.Drive.depth(z), cy, 1n, t1), h => Dr.Rounds.run(Dr.Drive.depth(z), cy, 1n, Dr.Loop.first(t3, Dr.Info.ds(i), js, cy, t2, h)), plain,
        Re.rounds.ok(Dr.Drive.depth(z), cy, 1n, t1, h => Dr.Loop.first(t3, Dr.Info.ds(i), js, cy, t2, h), Nil{},
          Re.loop.placed.ok(Dr.World.place(t2, Dr.Loop.tpl(t3, Dr.Info.ds(i), js)), Dr.Loop.plain(t3, Dr.Info.ds(i)), js, cy, Te.length.of3(i), m, a, Nil{})))
    case True{} None{}:
      calls.plain(d, i, cx, m, a, z, plain)
    case False{} _:
      calls.plain(d, i, cx, m, a, z, plain)

def calls.ok(+d: Cd.Def, +i: Fc.Info, +ns: Dr.Infos, +m: Nat, +a: Nat, +z: Nat) ->
  {Again(Opt.log(Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Te.call.defs(ns, i, d))), c => Dr.Blocks.replayed(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.log{c}, z)), Te.call.defs(ns, i, d)) == Some{Sp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.fuel{m, a}, z), u => Te.call.defs(ns, i, d)))} : Maybe<&2, List<&2, Fl.Block>>}:
  +ks = Dr.Loop.find(d, i, Dr.Ctx{Dr.Def.home(d), d, ns})
  calls.split(Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, m, a, z, Te.call.defs(ns, i, d))

# The sides of a def
# ------------------

def call.again(lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(Nt.Side.call{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Info.own(ns, i, d)}, Dr.Oracle.log{c}, Dr.Acts.of(Fc.Def.size(d)))), Fa.Def.call(Dr.Infos.defs(Dr.Info.own(ns, i, d)), Dr.Info.ds(i), d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{_}:
      {==}
    case None{}:
      {==}

def value.again(lg: Log(), +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> {Sp.Side.replay(Nt.Side.value{}, lg, ns, i, d) == Again(lg, c => Dr.Blocks.replayed(Dr.Def.values(d, i, Ctx.home(d, ns, i), Dr.Oracle.log{c}, Dr.Acts.of(Fc.Def.size(d)))), Te.value.ds(i, d)) : Maybe<&2, List<&2, Fl.Block>>}:
  match lg:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the side s of a def, whose log is replayed on what is known of the def
def Told.right(s: Nt.Side, -o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Data:
  {Sp.Side.replay(s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}

# over variables: with the numbers of a side Bend would count up to the acts that it may take
def told(+s: Nt.Side, +o: Dr.Opt, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def, h: {Sp.Side.replay(s, Opt.log(o), ns, i, d) == Some{Sp.Opt.blocks(o)} : Maybe<&2, List<&2, Fl.Block>>}) -> Told.right(s, o, ns, i, d):
  h

def oracle.is(+n: Nat, +z: Nat) -> {Dr.Oracle.fuel{n, Dr.Growth.of(z)} == Dr.Oracle.of(n, z) : Dr.Oracle}:
  {==}

# FACT: the log of each side of a def gives the blocks of this side again
def side.ok(s: Nt.Side, n: Nat, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Told.right(s, Bd.Side.opt(s, n, ns, i, d), ns, i, d):
  match s n:
    case Nt.Side.tree{} _:
      {==}
    case Nt.Side.call{} 0n:
      {==}
    case Nt.Side.value{} 0n:
      {==}
    case Nt.Side.call{} 1n+(+p):
      +t1 = Dr.Info.own(ns, i, d)
      -t2 = Fa.Def.call(Dr.Infos.defs(t1), Dr.Info.ds(i), d)
      %{{==} : {Dr.Call.opt(1n+p, t1, i, d) == Bd.Side.opt(Nt.Side.call{}, 1n+p, ns, i, d) : Dr.Opt}} : Told.right(s, _, ns, i, d)
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, t1, i, d), Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, t1}, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => t2), Po.call.eq(p, t1, i, d)) : Told.right(s, _, ns, i, d)
      %oracle.is(1n+p, Fc.Def.size(d)) : Told.right(s, Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, t1}, _, Dr.Acts.of(Fc.Def.size(d))), u => t2), ns, i, d)
      told(Nt.Side.call{}, opt.calls(d, i, ns, p), ns, i, d, (%calls.ok(d, i, t1, 1n+p, Dr.Growth.of(Fc.Def.size(d)), Dr.Acts.of(Fc.Def.size(d))) : {Sp.Side.replay(Nt.Side.call{}, Opt.log(opt.calls(d, i, ns, p)), ns, i, d) == _ : Maybe<&2, List<&2, Fl.Block>>}; call.again(Opt.log(opt.calls(d, i, ns, p)), ns, i, d)))
    case Nt.Side.value{} 1n+(+p):
      -t8 = Dr.Value.opt(1n+p, Dr.Info.own(ns, i, d), i, d)
      +t7 = Te.value.ds(i, d)
      +t5 = Ctx.home(d, ns, i)
      +t4 = Dr.Def.world(Te.length.of3(i), Dr.Acts.of(Fc.Def.size(d)))
      -t6 = Dr.Vals.run(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), t5, Nil{}, t4, Re.With(1n+p, Dr.Growth.of(Fc.Def.size(d)), Nil{}))
      +t3 = Dr.Def.values(d, i, t5, Dr.Oracle.fuel{1n+p, Dr.Growth.of(Fc.Def.size(d))}, Dr.Acts.of(Fc.Def.size(d)))
      %{{==} : {t8 == Bd.Side.opt(Nt.Side.value{}, 1n+p, ns, i, d) : Dr.Opt}} : Told.right(s, _, ns, i, d)
      %Equal.sym(Dr.Opt, t8, Dr.Blocks.opt(Dr.Def.values(d, i, t5, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => t7), Po.value.eq(p, Dr.Info.own(ns, i, d), i, d)) : Told.right(s, _, ns, i, d)
      %oracle.is(1n+p, Fc.Def.size(d)) : Told.right(s, Dr.Blocks.opt(Dr.Def.values(d, i, t5, _, Dr.Acts.of(Fc.Def.size(d))), u => t7), ns, i, d)
      told(Nt.Side.value{}, Dr.Blocks.opt(t3, u => t7), ns, i, d, (%end.ok(Dr.Rounds.run(Dr.Drive.depth(Dr.Acts.of(Fc.Def.size(d))), t5, Te.length.of3(i), t6), h => Dr.Rounds.run(Dr.Drive.depth(Dr.Acts.of(Fc.Def.size(d))), t5, Te.length.of3(i), Dr.Vals.run(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), t5, Nil{}, t4, h)), t7, Re.rounds.ok(Dr.Drive.depth(Dr.Acts.of(Fc.Def.size(d))), t5, Te.length.of3(i), t6, h => Dr.Vals.run(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), t5, Nil{}, t4, h), Nil{}, Re.vals.ok(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), t5, Nil{}, t4, 1n+p, Dr.Growth.of(Fc.Def.size(d)), Nil{}))) : {Sp.Side.replay(Nt.Side.value{}, Opt.log(Dr.Blocks.opt(t3, u => t7)), ns, i, d) == _ : Maybe<&2, List<&2, Fl.Block>>}; value.again(Opt.log(Dr.Blocks.opt(t3, u => t7)), ns, i, d)))

def funs.same(bs: List<&2, Fl.Block>) -> {Sl.Blocks.funs(bs) == Sl.Home.funs(bs) : List<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def out.ok(o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>, -s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -i: Fc.Info, -d: Cd.Def, e: Told.right(s, o, ns, i, d)) ->
  {Maybe.map(&2, List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Blocks.funs(bs)), Sp.Side.replay(s, Bui.Out.log(Bui.Out.of(o, ks)), ns, i, d)) == Some{Bui.Out.obj(Bui.Out.of(o, ks))} : Maybe<&2, Ob.Obj>}:
  match o:
    case Dr.Opt{+bs, +lg}:
      %Equal.sym(Maybe<&2, List<&2, Fl.Block>>, Sp.Side.replay(s, lg, ns, i, d), Some{bs}, e) : {Maybe.map(&2, List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Blocks.funs(bs)), _) == Some{Ob.Obj.of(Sl.Home.funs(bs))} : Maybe<&2, Ob.Obj>}
      %Equal.sym(List<&2, Nt.Fun>, Sl.Blocks.funs(bs), Sl.Home.funs(bs), funs.same(bs)) : {Some{Ob.Obj.of(_)} == Some{Ob.Obj.of(Sl.Home.funs(bs))} : Maybe<&2, Ob.Obj>}
      {==}

# FACT: the same for all that is known of a book
def known.ok(+n: Nat, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +s: Nt.Side, +d: Bk.Def) ->
  {Sp.Known.replay(Bd.Known{0n, sg, ifs, fd}, s, Bui.Out.log(Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d)), d) == Some{Bui.Out.obj(Bui.Known.out(Bd.Known{n, sg, ifs, fd}, s, d))} : Maybe<&2, Ob.Obj>}:
  +t3 = Bd.Def.code(fd, sg, d)
  +t2 = Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), ifs))
  +t1 = Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs))
  out.ok(Bd.Side.opt(s, n, t2, t1, t3), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), ifs)), s, t2, t1, t3, side.ok(s, n, t2, t1, t3))

def log_perm_refl(lg: Log()) -> Sp.Log.Perm(lg, lg):
  match lg:
    case None{}:
      Unit{}
    case Some{_}:
      Sp.Choices.Perm.refl{{==}}

# The law
# -------

def Sp.the_log_is_the_truth(n, ds, s, d):
  (Bui.Out.log(Bui.Known.out(Bd.Known.of(n, ds), s, d)),
    (log_perm_refl(Bui.Out.log(Bui.Known.out(Bd.Known.of(n, ds), s, d))),
      known.ok(n, Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Bd.Known.found(Bd.Known.of(n, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(n, ds)), s, d)))
