# The compile server: what its engine knows of a side
# ===================================================
#
# After a compile the engine has the objects of the whole program, and each one is that of a
# fresh compile, with its log. So it knows a log, or the program has no such side (tells).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Incremental/Engine/impl.bend as En
import ../../../Incremental/Engine/proofs/ops.bend as Op
import ../../../Incremental/Engine/proofs/turns.bend as Tn
import ../../../Incremental/Engine/proofs/laws.bend as La
import ../../../Incremental/Engine/proofs/session.bend as Se
import ../../../Incremental/Engine/proofs/tab_history.bend as Hi
import ../../../Incremental/Engine/proofs/tab_objects.bend as Oj
import ../../../Incremental/Engine/proofs/tab_laws.bend as Tl
import ../../../Incremental/Engine/proofs/again.bend as Ag
import ../../../Incremental/Engine/proofs/prog_one.bend as Po
import ../../../Incremental/Engine/proofs/prog_held.bend as Ph
import ../../../Incremental/Engine/proofs/law_compile.bend as Lc
import ../impl.bend as Sv
import ../spec.bend as Sp
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Compiler/Wasm/Build/spec.bend as BuiSpec
import ../../../Compiler/Wasm/Build/proof.bend as BuiProof
import ../../../Shared/proofs/split.bend as By

# A compile leaves no changes
# ---------------------------

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}:
      st

def Calm(st: En.Engine) -> Data:
  {En.Last.changes(En.Engine.last(st)) == En.Picked.empty() : En.Picked}

# A pair, so that Bend compares the engines as they are written, and does not evaluate them
def Quiet(c: En.Compiled) -> Data:
  match c:
    case En.Compiled{_, st, _}:
      K.P2(Unit, Calm(st))

def with.last(st: En.Engine, -la: En.Last) -> {En.Engine.last(En.Engine.with(st, la)) == la : En.Last}:
  match st:
    case En.Engine{_, _, _, _, _, _, _, _, _}:
      {==}

def with.calm(+st: En.Engine, +la: En.Last, e: {En.Last.changes(la) == En.Picked.empty() : En.Picked}) -> Calm(En.Engine.with(st, la)):
  %Equal.sym(En.Last, En.Engine.last(En.Engine.with(st, la)), la, with.last(st, la)) : {En.Last.changes(_) == En.Picked.empty() : En.Picked}
  e

def fresh.quiet(+st: En.Engine, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.fresh(st, rt, ss)):
  {\{Bui.Walk: _ => +hs => +k => +ts => +st2 => (Unit{}, with.calm(st2, En.Last{Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, Bui.Edits.new(ts, hs, Nil{}))), hs, k, ss, En.Edits.odd(Bui.Edits.new(ts, hs, Nil{}), Nil{}), En.Picked.empty()}, {==})); \{}} : @w2: Bui.Walk<En.Engine> -> Quiet(En.Compiled.walked(w2, rt, ss))}(Bui.Program.walk(~En.Engine, ~En.Engine.get, En.Engine.defs(st), ss, st))

def reach.quiet(r: Bui.Walk<En.Engine>, +la: En.Last, +rt: Ob.Obj, +ss: List<&2, Nt.Home>) -> Quiet(En.Compiled.reach(r, la, rt, ss)):
  match r:
    case Bui.Walk{_, +ns, +k, +ts, +st}:
      +us = Lk.Homes.once(En.Names.homes(En.Picked.names(En.Last.changes(la)), ts), Lk.Homes.none(Unit))
      +hs = En.Homes.renew(us, ns, st, En.Last.homes(la))
      By.bool(En.Homes.are_program(us, hs, En.Last.homes(la), En.Last.start(la), ss, st), fine => Quiet(En.Compiled.if(fine, us, hs, k, st, la, rt, ss)), (+es = En.Edits.of(us, En.Last.homes(la), hs, En.Last.changes(la), Nil{}); (Unit{}, with.calm(st, En.Last{Lk.Step.linked(Lk.Linked.step(En.Last.linked(la), rt, es)), hs, k, ss, En.Edits.odd(es, En.Last.odd(la)), En.Picked.empty()}, {==}))), fresh.quiet(st, rt, ss))

# What the engine keeps of a compile
# ----------------------------------

# fits: whether the program of the book ds is not too large with the optimizer
def Keeps(fits: Bool, +st: En.Engine, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  match fits:
    case True{}:
      K.P2({En.Engine.is_plain(st) == False{} : Bool}, K.P2({En.Last.changes(En.Engine.last(st)) == En.Picked.empty() : En.Picked}, La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(st), st)))
    case False{}:
      {En.Engine.is_plain(st) == True{} : Bool}

# the engine st has made the program of the book ds, and nothing changed since then
def Has(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book()) -> Data:
  Sigma<&2, &2, Op.Ops(), g => K.P2({st == Op.run(g, n) : En.Engine}, K.P2(Op.Same(ds, g), Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), st, n, ds)))>

def linked.plain(st: En.Engine, -pl: Bool) -> {En.Engine.is_plain(En.Engine.linked(st, pl)) == pl : Bool}:
  match st:
    case En.Engine{_, _, _, _, _, _, En.Notes{_, _, _, _}, _, _}:
      {==}

# the engine after the last operation, with its two names
def run.last(+b: Bool, +la: En.Last, +g: Op.Ops(), +n: Op.Seed) -> {En.Engine.linked(En.Engine.with(Op.run(g, n), la), b) == Op.run(Lc.Last(b, la, g), n) : En.Engine}:
  {==}

# FACT: a compile of the book ds
def compile.has(+n: Op.Seed, +h: Op.Ops(), +ds: Sp.Book(), +ts: Tn.Turns(), +same: Op.Same(ds, h), kept: La.Kept(n, h, ts)) -> Has(Compiled.engine(En.Engine.compile(Op.run(h, n))), n, ds):
  %Lc.compile.is(Op.run(h, n)) : Has(Compiled.engine(_), n, ds)
  {\{En.Compiled: +qs => +st => +ok => \{Tuple: +g => \{Tuple: +la => \{Tuple: +t => \{Tuple: +us => \{Tuple: +e1 => \{Tuple: +ek => \{Tuple: _ => \{Tuple: _ => \{Tuple: +eo => \{Tuple: +fr => \{Tuple: _ => \{Tuple: +r => \{Tuple: +er => \{Tuple: +eh => \{Tuple: _ => kept3 => q3 => By.bool(ok, ok2 => @eo2: {ok2 == Lk.Linked.fits(Tn.Turns.linked(Con{t, us})) : Bool} -> @kept2: La.Unless(Bool.not(ok2), La.Kept(n, Lc.Last(False{}, la, g), Con{t, us})) -> @q2: Quiet(En.Compiled{qs, st, ok2}) -> Has(Compiled.engine(En.Compiled.end(En.Compiled{qs, st, ok2})), n, ds), eo2 => kept2 => q2 => (%Lc.end.true(qs, st) : Has(Compiled.engine(_), n, ds); %{{==} : {En.Engine.linked(st, False{}) == Compiled.engine(En.Compiled{qs, En.Engine.linked(st, False{}), True{}}) : En.Engine}} : Has(_, n, ds); %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : Has(En.Engine.linked(_, False{}), n, ds); %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(g, n), la), False{}), Op.run(Lc.Last(False{}, la, g), n), run.last(False{}, la, g, n)) : Has(_, n, ds); (+st2 = Op.run(Lc.Last(False{}, la, g), n); (Lc.Last(False{}, la, g), ({==}, (Lc.same.book(ds, g, h, ek, same), (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), True{}, (%Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Some{Lk.Linked.bytes(Tn.Turns.linked(Con{t, us}))}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Lk.Linked.module(Tn.Turns.linked(Con{t, us})), Some{Lk.Linked.bytes(Tn.Turns.linked(Con{t, us}))}, Lc.turn.module(t, us, Op.Seed.runtime(n), Op.Seed.fuel(n), ds, r, fr, er, eh), Se.module.some(Tn.Turns.linked(Con{t, us}), Equal.sym(Bool, True{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo2)))) : {Maybe.is_some(&2, Sp.Bytes(), _) == True{} : Bool}; {==})) : Keeps(_, st2, n, ds); ((%run.last(False{}, la, g, n) : {En.Engine.is_plain(_) == False{} : Bool}; linked.plain(En.Engine.with(Op.run(g, n), la), False{})), ((%run.last(False{}, la, g, n) : {En.Last.changes(En.Engine.last(_)) == En.Picked.empty() : En.Picked}; %Equal.sym(En.Last, En.Engine.last(En.Engine.linked(En.Engine.with(Op.run(g, n), la), False{})), la, Se.with.last(Op.run(g, n), la, False{})) : {En.Last.changes(_) == En.Picked.empty() : En.Picked}; (%with.last(Op.run(g, n), la) : {En.Last.changes(_) == En.Picked.empty() : En.Picked}; (%e1 : Calm(_); K.p2.snd(Unit, Calm(st), q2)))), (%eh : La.Stay(_, En.Engine.last(st2), st2); Ph.kept.stay(t, us, En.Engine.last(st2), st2, kept2)))))))))), eo2 => kept2 => q2 => (%Lc.end.false(qs, st) : Has(Compiled.engine(_), n, ds); %Equal.sym(En.Engine, Compiled.engine(En.Compiled.plain(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), Se.Bare(st), st)), En.Engine.linked(En.Engine.with(st, En.Last.none()), True{}), By.bool(Lk.Linked.fits(Lk.Step.linked(Se.Bare(st))), b => {Compiled.engine(En.Compiled.plain(b, Se.Bare(st), st)) == En.Engine.linked(En.Engine.with(st, En.Last.none()), True{}) : En.Engine}, {==}, {==})) : Has(_, n, ds); %Equal.sym(En.Engine, st, En.Engine.with(Op.run(g, n), la), e1) : Has(En.Engine.linked(En.Engine.with(_, En.Last.none()), True{}), n, ds); %Equal.sym(En.Engine, En.Engine.with(En.Engine.with(Op.run(g, n), la), En.Last.none()), En.Engine.with(Op.run(g, n), En.Last.none()), Se.with.with(Op.run(g, n), la, En.Last.none())) : Has(En.Engine.linked(_, True{}), n, ds); %Equal.sym(En.Engine, En.Engine.linked(En.Engine.with(Op.run(g, n), En.Last.none()), True{}), Op.run(Lc.Last(True{}, En.Last.none(), g), n), run.last(True{}, En.Last.none(), g, n)) : Has(_, n, ds); (+st3 = Op.run(Lc.Last(True{}, En.Last.none(), g), n); (Lc.Last(True{}, En.Last.none(), g), ({==}, (Lc.same.book(ds, g, h, ek, same), (%Equal.sym(Bool, Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), False{}, (%Equal.sym(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), None{}, Equal.trans(Se.Mod(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds)), Lk.Linked.module(Tn.Turns.linked(Con{t, us})), None{}, Lc.turn.module(t, us, Op.Seed.runtime(n), Op.Seed.fuel(n), ds, r, fr, er, eh), Se.module.none(Tn.Turns.linked(Con{t, us}), Equal.sym(Bool, False{}, Lk.Linked.fits(Tn.Turns.linked(Con{t, us})), eo2)))) : {Maybe.is_some(&2, Sp.Bytes(), _) == False{} : Bool}; {==})) : Keeps(_, st3, n, ds); linked.plain(En.Engine.with(Op.run(g, n), En.Last.none()), True{}))))))))(eo)(kept3)(q3); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c2: En.Compiled -> @e2: La.Ends(c2, n, h, ds, ts) -> @q3: Quiet(c2) -> Has(Compiled.engine(En.Compiled.end(c2)), n, ds)}(En.Engine.try(Op.run(h, n)), La.a_compile_is_a_turn(n, h, ds, same, ts, kept), (+rt = Lk.Runtime.with(En.Engine.runtime(Op.run(h, n)), Bd.Start.funs(En.Engine.known(Op.run(h, n)))); By.nat(En.Last.rank(En.Engine.last(Op.run(h, n))), k => Quiet(En.Compiled.start(k, Op.run(h, n), rt, Ob.Obj.homes(rt, Nil{}))), fresh.quiet(Op.run(h, n), rt, Ob.Obj.homes(rt, Nil{})), _ => reach.quiet(En.Engine.reach(Op.run(h, n), Ob.Obj.homes(rt, Nil{})), En.Engine.last(Op.run(h, n)), rt, Ob.Obj.homes(rt, Nil{})))))

def Prog.walk(+rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book()) -> Bui.Walk<Bd.Book>:
  Bui.Program.walk(~Bd.Book, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{Bd.Defs.of(ds), kn})

# FACT: a home of the program has the object of a fresh compile. f: its fuel
def has.object(+n: Op.Seed, +f: Nat, +ds: Sp.Book(), +h: Nt.Home, -G: Type, has: {Sp.Program.has(h, Op.Seed.runtime(n), Op.Fresh(f, ds), ds) == True{} : Bool},
  go: @+o: Ob.Obj -> {G.Get(La.Fresh.homes(Op.Seed.runtime(n), f, ds), h) == Some{o} : G.Obj()} -> G) -> G:
  +rt = Op.Seed.runtime(n)
  +t = La.Walk.table(Bd.Book, La.Fresh.walk(rt, f, ds))
  {\{Some: +o2 => has2 => f2 => f2(o2, {==}); \{None: has2 => f2 => K.ff(G, has2); \{}}} : @m2: G.Obj() -> @has2: {Maybe.is_some(&2, Ob.Obj, m2) == True{} : Bool} -> @f2: (@+o3: Ob.Obj -> {m2 == Some{o3} : G.Obj()} -> G) -> G}(G.Get(La.Fresh.homes(Op.Seed.runtime(n), f, ds), h), Po.table.at(h, t, La.Fresh.homes(Op.Seed.runtime(n), f, ds), (%{\{Bui.Walk: _ => _ => _ => _ => _ => {==}; \{}} : @w2: Bui.Walk<Bd.Book> -> {Sp.Walk.has(w2, h) == Bui.Homes.has(Bui.Seen, h, La.Walk.table(Bd.Book, w2)) : Bool}}(La.Fresh.walk(Op.Seed.runtime(n), f, ds)) : {_ == True{} : Bool}; %{{==} : {Prog.walk(Op.Seed.runtime(n), Op.Fresh(f, ds), ds) == La.Fresh.walk(Op.Seed.runtime(n), f, ds) : Bui.Walk<Bd.Book>}} : {Sp.Walk.has(_, h) == True{} : Bool}; %{{==} : {Sp.Program.has(h, Op.Seed.runtime(n), Op.Fresh(f, ds), ds) == Sp.Walk.has(Prog.walk(Op.Seed.runtime(n), Op.Fresh(f, ds), ds), h) : Bool}} : {_ == True{} : Bool}; has), {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @p2: La.Program(La.Fresh.homes(Op.Seed.runtime(n), f, ds), t, Ob.Obj.homes(La.Start(rt, f, ds), Nil{}), f, ds) -> La.Table(t, La.Fresh.homes(Op.Seed.runtime(n), f, ds))}(La.the_fresh_program(rt, f, ds))), go)

# Logs
# ----

def Side(s: Nt.Side) -> Bool:
  match s:
    case Nt.Side.tree{}:
      False{}
    case _:
      True{}

# what the server says when it knows x
def Says(x: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Sp.Bytes():
  Sv.Reply.put(Sv.Reply.of(x))

def Log() -> Data:
  Maybe<&2, List<&2, Dr.Choice>>

# what Tells says of a side that is not in the program, for a variable kn
def not.tells(+r: Sp.Bytes(), -rt: Ob.Obj, +kn: Bd.Known, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, e: {r == Sv.Reply.put(Sv.Reply.unknown{}) : Sp.Bytes()}, h: {Sp.Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}) -> Sp.Tells(r, rt, kn, ds, s, k):
  Inr{(e, h)}

def fresh.replays(+f: Nat, +ds: Sp.Book(), +s: Nt.Side, +d: Bk.Def) ->
  {BuiSpec.Known.replay(Bd.Known.of(0n, ds), s, Bui.Out.log(Bui.Known.out(Op.Fresh(f, ds), s, d)), d) == Some{Bui.Out.obj(Bui.Known.out(Op.Fresh(f, ds), s, d))} : Maybe<&2, Ob.Obj>}:
  BuiProof.known.ok(f, Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Bd.Known.found(Bd.Known.of(f, ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Bd.Known.of(f, ds)), s, d)

def some.log(+o: Bui.Out) -> {Some{Bui.Out.log(o)} == Maybe.map(&2, Bui.Out, Log(), o => Bui.Out.log(o), Some{o}) : Maybe<&2, Log()>}:
  {==}

# whether the program fits, as the law asks it
def Kn(fits: Bool, +n: Op.Seed, +ds: Sp.Book()) -> Bd.Known:
  Sp.Used.if(fits, Op.Seed.fuel(n), ds)

# FACT: what the engine says after a compile of the book ds
def tells(+st: En.Engine, +n: Op.Seed, +ds: Sp.Book(), +s: Nt.Side, +k: List<&2, Word(8n)>, side: {Side(s) == True{} : Bool}, h: Has(st, n, ds)) -> Sp.Tells(Says(En.Engine.log(st, s, k)), Op.Seed.runtime(n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, ds), ds, s, k):
  (+g, x) = h
  (+e, y) = x
  (+same, r) = y
  %Equal.sym(En.Engine, st, Op.run(g, n), e) : Sp.Tells(Says(En.Engine.log(_, s, k)), Op.Seed.runtime(n), Kn(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), n, ds), ds, s, k)
  By.bool(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), fits => @r2: Keeps(fits, Op.run(g, n), n, ds) -> Sp.Tells(Says(En.Engine.log(Op.run(g, n), s, k)), Op.Seed.runtime(n), Kn(fits, n, ds), ds, s, k), +r2 => (%{{==} : {Op.Fresh(Op.Seed.fuel(n), ds) == Kn(True{}, n, ds) : Bd.Known}} : Sp.Tells(Says(En.Engine.log(Op.run(g, n), s, k)), Op.Seed.runtime(n), _, ds, s, k); (+st3 = Op.run(g, n); %{(%Equal.sym(Bool, En.Engine.is_plain(st3), False{}, {\{Tuple: a2 => _ => a2; \{}} : @r3: Keeps(True{}, st3, n, ds) -> {En.Engine.is_plain(st3) == False{} : Bool}}(r2)) : {Maybe.map(&2, Bui.Out, Log(), o5 => Bui.Out.log(o5), En.Entry.out(Ag.Entry.at(st3, k), s)) == En.Engine.log.of(_, s, k, st3) : Maybe<&2, Log()>}; {==}) : {Maybe.map(&2, Bui.Out, Log(), o6 => Bui.Out.log(o6), En.Entry.out(Ag.Entry.at(st3, k), s)) == En.Engine.log(st3, s, k) : Maybe<&2, Log()>}} : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k); {\{Some: +o7 => e3 => \{Tuple: a5 => _ => (%some.log(o7) : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k); By.maybe.of(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m2 => @e22: {Some{o7} == Bui.Known.made(m2, Op.Fresh(Op.Seed.fuel(n), ds), s) : Maybe<&2, Bui.Out>} -> Sp.Tells(Says(Some{Bui.Out.log(o7)}), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k), em => e22 => K.none.some(Bui.Out, Sp.Tells(Says(Some{Bui.Out.log(o7)}), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k), o7, Equal.sym(Maybe<&2, Bui.Out>, Some{o7}, None{}, e22)), +d5 => em => e22 => (%Equal.sym(Bui.Out, o7, Bui.Known.out(Op.Fresh(Op.Seed.fuel(n), ds), s, d5), K.some.inj(Bui.Out, o7, Bui.Known.out(Op.Fresh(Op.Seed.fuel(n), ds), s, d5), e22)) : Sp.Tells(Says(Some{Bui.Out.log(_)}), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k); Inl{(d5, (em, (Bui.Out.log(Bui.Known.out(Op.Fresh(Op.Seed.fuel(n), ds), s, d5)), ({\{None: Unit{}; \{Some: _ => BuiSpec.Choices.Perm.refl{{==}}; \{}}} : @lg2: Log() -> BuiSpec.Log.Perm(lg2, lg2)}(Bui.Out.log(Bui.Known.out(Op.Fresh(Op.Seed.fuel(n), ds), s, d5))), (fresh.replays(Op.Seed.fuel(n), ds, s, d5), {==})))))}))(Equal.trans(Maybe<&2, Bui.Out>, Some{o7}, Hi.Made(Op.run(g, n), s, k), Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(n), ds), s), a5, Tl.made.fresh(n, g, ds, same, s, k)))); \{}}; \{None: e3 => r22 => not.tells(Says(Maybe.map(&2, Bui.Out, Log(), o7 => Bui.Out.log(o7), None{})), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k, {==}, By.bool.of(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds), b2 => {b2 == False{} : Bool}, eb2 => (+h3 = {Nt.Home.def{s, k} : Nt.Home}; +st22 = Op.run(g, n); +la = En.Engine.last(st22); has.object(n, Op.Seed.fuel(n), ds, h3, {True{} == False{} : Bool}, eb2, o2 => i2 => K.none.some(Ob.Obj, {True{} == False{} : Bool}, o2, Equal.trans(G.Obj(), None{}, En.Engine.object(h3, st22), Some{o2}, Equal.sym(G.Obj(), En.Engine.object(h3, st22), None{}, (%Equal.sym(Maybe<&2, Bui.Out>, En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s), None{}, e3) : {Maybe.map(&2, Bui.Out, Ob.Obj, o3 => Bui.Out.obj(o3), _) == None{} : G.Obj()}; {==})), K.p2.fst({En.Engine.object(h3, st22) == Some{o2} : G.Obj()}, {En.Homes.are_there(Ob.Obj.homes(o2, Nil{}), En.Last.homes(la), En.Engine.defs(st22)) == True{} : Bool}, Ph.stays.quiet(h3, o2, la, st22, (%Equal.sym(En.Picked, En.Last.changes(la), En.Picked.empty(), {\{Tuple: _ => \{Tuple: a3 => _ => a3; \{}}; \{}} : @r4: Keeps(True{}, st3, n, ds) -> Calm(st3)}(r2)) : {En.Picked.has(_, k) == False{} : Bool}; {==}), Ph.stay.at(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), h3, o2, i2, la, st22, {\{Tuple: _ => \{Tuple: _ => a4 => a4; \{}}; \{}} : @r5: Keeps(True{}, st3, n, ds) -> La.Stay(La.Fresh.homes(Op.Seed.runtime(n), Op.Seed.fuel(n), ds), En.Engine.last(st3), st3)}(r2)))))))), eb2 => {==})); \{}}} : @x2: Maybe<&2, Bui.Out> -> @e3: {En.Entry.out(Ag.Entry.at(Op.run(g, n), k), s) == x2 : Maybe<&2, Bui.Out>} -> @r22: Oj.Right(x2, Hi.Made(Op.run(g, n), s, k), En.Entry.names(Ag.Entry.at(Op.run(g, n), k))) -> Sp.Tells(Says(Maybe.map(&2, Bui.Out, Log(), o4 => Bui.Out.log(o4), x2)), Op.Seed.runtime(n), Op.Fresh(Op.Seed.fuel(n), ds), ds, s, k)}(En.Entry.out(Ag.Entry.at(st3, k), s), {==}, Oj.objects.ok(g, n, k, s)))), r2 => (+st2 = Op.run(g, n); %{{==} : {Op.Fresh(0n, ds) == Kn(False{}, n, ds) : Bd.Known}} : Sp.Tells(Says(En.Engine.log(st2, s, k)), Op.Seed.runtime(n), _, ds, s, k); %{(%Equal.sym(Bool, En.Engine.is_plain(st2), True{}, r2) : {Maybe.map(&2, Bk.Def, Log(), d3 => None{}, Ag.Def.at(st2, k)) == En.Engine.log.of(_, s, k, st2) : Maybe<&2, Log()>}; {==}) : {Maybe.map(&2, Bk.Def, Log(), d4 => None{}, Ag.Def.at(st2, k)) == En.Engine.log(st2, s, k) : Maybe<&2, Log()>}} : Sp.Tells(Says(_), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k); %Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(st2, k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(n, g, ds, same, k)) : Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d => None{}, _)), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k); By.maybe.of(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => Sp.Tells(Says(Maybe.map(&2, Bk.Def, Log(), d2 => None{}, m)), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k), +e2 => not.tells(Says(Maybe.map(&2, Bk.Def, Log(), d2 => None{}, None{})), Op.Seed.runtime(n), Op.Fresh(0n, ds), ds, s, k, {==}, By.bool.of(Sp.Program.has(Nt.Home.def{s, k}, Op.Seed.runtime(n), Op.Fresh(0n, ds), ds), b => {b == False{} : Bool}, eb => (+h2 = {Nt.Home.def{s, k} : Nt.Home}; +rt = Op.Seed.runtime(n); +g2 = La.Fresh.homes(Op.Seed.runtime(n), 0n, ds); +t = La.Walk.table(Bd.Book, La.Fresh.walk(rt, 0n, ds)); +ss = Ob.Obj.homes(La.Start(rt, 0n, ds), Nil{}); has.object(n, 0n, ds, h2, {True{} == False{} : Bool}, eb, o => i => K.none.some(Ob.Obj, {True{} == False{} : Bool}, o, Equal.trans(G.Obj(), None{}, La.Object(0n, ds, h2), Some{o}, Equal.sym(G.Obj(), La.Object(0n, ds, h2), None{}, (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, e2) : {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(_, Op.Fresh(0n, ds), s), Op.Fresh.book(0n, ds)}) == None{} : G.Obj()}; {==})), Po.home.made(h2, o, g2, t, ss, 0n, ds, Po.reached.at(g2, h2, o, i, g2, t, ss, 0n, ds, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => a => a; \{}}; \{}}; \{}} : @p2: La.Program(g2, t, ss, 0n, ds) -> La.Reached(g2, g2, t, ss, 0n, ds)}(La.the_fresh_program(rt, 0n, ds)))))))), eb => {==})), +d2 => +e2 => (+pl = {\{Nt.Side.call: side2 => {==}; \{Nt.Side.value: side2 => {==}; \{Nt.Side.tree: side2 => K.ff({Bui.Out.log(Bui.Known.out(Op.Fresh(0n, ds), Nt.Side.tree{}, d2)) == None{} : Log()}, side2); \{}}}} : @s2: Nt.Side -> @side2: {Side(s2) == True{} : Bool} -> {Bui.Out.log(Bui.Known.out(Op.Fresh(0n, ds), s2, d2)) == None{} : Log()}}(s, side); Inl{(d2, (e2, (None{}, ((%Equal.sym(Log(), Bui.Out.log(Bui.Known.out(Op.Fresh(0n, ds), s, d2)), None{}, pl) : BuiSpec.Log.Perm(_, None{}); Unit{}), ((%pl : {BuiSpec.Known.replay(Bd.Known.of(0n, ds), s, _, d2) == Some{Bui.Out.obj(Bui.Known.out(Op.Fresh(0n, ds), s, d2))} : Maybe<&2, Ob.Obj>}; fresh.replays(0n, ds, s, d2)), {==})))))}))))((%e : Keeps(Maybe.is_some(&2, Sp.Bytes(), Bui.Book.module(Op.Seed.runtime(n), Bd.Defs.of(ds), Op.Fresh(Op.Seed.fuel(n), ds))), _, n, ds); r))
