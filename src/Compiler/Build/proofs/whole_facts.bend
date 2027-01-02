# Build: what the solver's answer gives bytes.found (O3b)
# =======================================================
#
# When our solver finds ds, it checked the book es of the walk from main and the defs of the start (F.Used.book): typed
# and live (Facts/proofs/bridge.bend), with each name once, so the defs of the start are the defs of their names there,
# and a program runs in es as in ds (Facts/proofs/used_walk.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/live.bend as Lv
import ../../../Theory/claims.bend as Cl
import ../../../Theory/impl.bend as Th
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/proofs/run_live_alive.bend as Al
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Solver/Core/laws.bend as La
import ../../Names/impl.bend as Nm
import ../../Facts/proofs/both.bend as Fb
import ../../../Shared/proofs/kit.bend as K
import ./kit.bend as Kb
import ../../Facts/impl.bend as F
import ../../Facts/proofs/links.bend as Li
import ../../Facts/proofs/used_walk.bend as Wk
import ../../Facts/proofs/used_run.bend as R
import ../../Facts/proofs/used_names.bend as Nn
import ../../Facts/proofs/groups.bend as Gr
import ../../Facts/proofs/bridge.bend as Br
import ../impl.bend as Bd
import ./whole_bytes.bend as B
import ../../../Shared/proofs/split.bend as By

# What the solver's answer gives
# ------------------------------

# the defs of the end of the start (F.Ends.defs, F.Type.ends): of a list main, of a session main whose halts hold pairs
# of Q1 (F.Halt.ok), of no function
type Main<-es: List<&2, Bk.Def>> is Data:
  Main.list{q: Bk.Quan, hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, F.Type.bytes())} : Maybe<Bk.Def>},
    hn: {F.List.no_do(es) == True{} : Bool}}
  Main.session{q: Bk.Quan, C: Bk.Term, hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(q, C)} : Maybe<Bk.Def>},
    ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, hc: {Th.Term.is_closed(C, 0n) == True{} : Bool},
    hk: {F.Halt.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C)) == True{} : Bool},
    ha: {F.Ask.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C)) == True{} : Bool}}
  Main.efq{hm: {Ev.Book.get(es, F.Name.own(Pg.Program.name.main())) == Some{F.Def.main(Bk.Quan.Q1{}, Bk.Term.Efq{})} : Maybe<Bk.Def>}}

# the book es that the solver checked for ds: typed and live, with the defs of the start, main, and the runs of ds
type Found<-ds: List<&2, Bk.Def>> is Type:
  Found{
    es: List<&2, Bk.Def>,
    typed: Cl.Defs.Typed(es, es),
    live: {Cl.Book.is_live(es) == True{} : Bool},
    st: B.Starts<es>,
    main: Main<es>,
    has: {Al.Book.has(es, Pg.Program.name.main()) == True{} : Bool},
    runs: @+m: Nat -> @+i: List<&2, Word(8n)> -> {Ev.Eval.steps(m, ds, Pg.Program.start(i)) == Ev.Eval.steps(m, es, Pg.Program.start(i)) : Maybe<Bk.Term>},
    N: List<&2, List<&2, Word(8n)>>,
    a: R.Agree(N, N, ds, es),
    hm: {Nn.has(N, Pg.Program.name.main()) == True{} : Bool}
  }

# The walk
# --------

# what the walk from main put down, and that the solver finds the book of it (Facts/proof.bend's Used, with the answer)
type Use2<-t: Nm.Trie<Bk.Def>, -n: Nat> is Data:
  Use2{
    k: U32,
    ls: F.Links,
    j: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    seen: Nm.Trie<Unit>,
    out: List<&2, Bk.Def>,
    more: List<&2, List<&2, Word(8n)>>,
    main: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{j, T, v, o}} : Maybe<&2, Bk.Def>},
    walk: {F.Used.walk(n, t) == F.Walk{seen, out, more, True{}} : F.Walk},
    af: {F.Defs.are_found(k, F.Used.book(T, out), ls) == True{} : Bool},
    hw: {F.Book.whole(F.Used.book(T, out)) == True{} : Bool}}

def walk.af(w: F.Walk, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, +j: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == Some{Bk.Def{j, T, v, o}} : Maybe<&2, Bk.Def>}, ew: {F.Used.walk(n, t) == w : F.Walk}, +ls: F.Links, h: {F.Question.is_found(k, F.Walk.question(T, w, ls)) == True{} : Bool}, hw: {F.Question.whole(F.Walk.question(T, w, ls)) == True{} : Bool}) -> Use2<t, n>:
  match w:
    case F.Walk{+seen, +out, +more, True{}}:
      Use2{k, ls, j, T, v, o, seen, out, more, em, ew, h, hw}
    case F.Walk{_, _, _, False{}}:
      K.ff(Use2<t, n>, h)

def main.af(m: Maybe<&2, Bk.Def>, +k: U32, +n: Nat, +t: Nm.Trie<Bk.Def>, em: {Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t) == m : Maybe<&2, Bk.Def>}, +en: {F.Walk.room() == n : Nat}, +on: F.Links,
  h: {F.Question.is_found(k, F.Main.question(F.Link.may(m), F.Trie.links(t), on)) == True{} : Bool}, hw: {F.Question.whole(F.Main.question(F.Link.may(m), F.Trie.links(t), on)) == True{} : Bool}) -> Use2<t, n>:
  match m:
    case None{}:
      K.ff(Use2<t, n>, h)
    case Some{Bk.Def{+j, +T, +v, +o}}:
      +ls = F.Trie.links(t)
      walk.af(F.Used.walk(n, t), k, n, t, j, T, v, o, em, {==}, on,
        (%Li.walk(n, t) : {F.Question.is_found(k, F.Walk.question(T, _, on)) == True{} : Bool};
          (%en : {F.Question.is_found(k, F.Walk.question(T, F.Links.walk(_, ls), on)) == True{} : Bool}; h : {F.Question.is_found(k, F.Walk.question(T, F.Links.walk(n, ls), on)) == True{} : Bool})),
        (%Li.walk(n, t) : {F.Question.whole(F.Walk.question(T, _, on)) == True{} : Bool};
          (%en : {F.Question.whole(F.Walk.question(T, F.Links.walk(_, ls), on)) == True{} : Bool}; hw : {F.Question.whole(F.Walk.question(T, F.Links.walk(n, ls), on)) == True{} : Bool})))

def back.get(out: List<&2, Bk.Def>, +xs: List<&2, Bk.Def>, +j: Nat) -> {List.get(&2, Bk.Def, F.Defs.back(out, xs), Nat.add(K.len(Bk.Def, out), j)) == List.get(&2, Bk.Def, xs, j) : Maybe<&2, Bk.Def>}:
  match out:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      %K.add.succ(K.len(Bk.Def, r), j) : {List.get(&2, Bk.Def, F.Defs.back(r, Con{d, xs}), _) == List.get(&2, Bk.Def, xs, j) : Maybe<&2, Bk.Def>}
      back.get(r, Con{d, xs}, 1n+j)

# the first def of a name is the def at its index
def idx.get(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +i: Nat, -d: Bk.Def, hi: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, +hg: {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}) ->
  {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      K.none.some(Nat, {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}, i, hi)
    case Con{Bk.Def{+n, +T0, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @hi3: {Lv.Book.index.if(b, Lv.Book.index(rest, k)) == Some{i} : Maybe<&2, Nat>} -> {Ev.Book.get.if(b, Bk.Def{n, T0, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}, +eb => hi3 => Equal.cong(Maybe<&2, Bk.Def>, Maybe<Bk.Def>, x => {\{Some: +w2654 => Some{w2654}; \{None: None{}; \{}}} : @m2: Maybe<&2, Bk.Def> -> Maybe<Bk.Def>}(x), Some{Bk.Def{n, T0, v, o}}, Some{d}, (%Equal.sym(Nat, 0n, i, K.some.inj(Nat, 0n, i, hi3)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T0, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; hg)), +eb => hi3 => (By.maybe.of(Nat, Lv.Book.index(rest, k), m => @hi2: {Lv.Book.index.if(False{}, m) == Some{i} : Maybe<&2, Nat>} -> {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}, +em => hi2 => K.none.some(Nat, {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}, i, hi2), +i02 => +em => hi2 => idx.get(rest, k, i02, d, em, (%Equal.sym(Nat, 1n+i02, i, K.some.inj(Nat, 1n+i02, i, hi2)) : {List.get(&2, Bk.Def, Con{Bk.Def{n, T0, v, o}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; hg)))(hi3) : {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}))(hi)

# a def of the start of es is the def of its name there
def start.at(+out: List<&2, Bk.Def>, +T: Bk.Term, +j: Nat, +d: Bk.Def, hj: {List.get(&2, Bk.Def, F.Start.defs(T), j) == Some{d} : Maybe<&2, Bk.Def>}, +hn: {F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}) == True{} : Bool}) ->
  {Ev.Book.get(F.Used.book(T, out), La.Def.name(d)) == Some{d} : Maybe<Bk.Def>}:
  +g = {Equal.trans(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, F.Used.book(T, out), Nat.add(K.len(Bk.Def, out), j)), List.get(&2, Bk.Def, F.Start.defs(T), j), Some{d}, back.get(out, F.Start.defs(T), j), hj) : {List.get(&2, Bk.Def, F.Used.book(T, out), Nat.add(K.len(Bk.Def, out), j)) == Some{d} : Maybe<&2, Bk.Def>}}
  idx.get(F.Used.book(T, out), La.Def.name(d), Nat.add(K.len(Bk.Def, out), j), d, Gr.distinct(F.Used.book(T, out), hn)(Nat.add(K.len(Bk.Def, out), j), d, g), g)

def main.efq(+T: Bk.Term, +out: List<&2, Bk.Def>, e: {List.get(&2, Bk.Def, F.Type.ends(T), 0n) == Some{F.Def.main(Bk.Quan.Q1{}, Bk.Term.Efq{})} : Maybe<&2, Bk.Def>},
  +hn: {F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}) == True{} : Bool}) -> Main<F.Used.book(T, out)>:
  Main.efq{start.at(out, T, 6n, F.Def.main(Bk.Quan.Q1{}, Bk.Term.Efq{}), e, hn)}

def main.of(T: Bk.Term, +out: List<&2, Bk.Def>, +hn: {F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}) == True{} : Bool}, +hw: {F.Whole.type(F.Used.book(T, out), T) == True{} : Bool}) -> Main<F.Used.book(T, out)>:
  match T:
    case Bk.Term.All{+q, +A, +C}:
      By.bool.of(F.Term.is_list(C), b => @+hw2: {F.Whole.ends(b, F.Used.book(Bk.Term.All{q, A, C}, out), C) == True{} : Bool} -> Main<F.Used.book(Bk.Term.All{q, A, C}, out)>, +eb => +hw2 => Main.list{q, start.at(out, Bk.Term.All{q, A, C}, 6n, F.Def.main(q, F.Type.bytes()), (%Equal.sym(Bool, F.Term.is_list(C), True{}, eb) : {List.get(&2, Bk.Def, F.Ends.defs(_, q, C), 0n) == Some{F.Def.main(q, F.Type.bytes())} : Maybe<&2, Bk.Def>}; {==}), hn), hw2}, +eb => +hw2 => (+es = F.Used.book(Bk.Term.All{q, A, C}, out); +bk = Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}); +hha = K.and.r(Th.Term.is_closed(C, 0n), Bool.and(F.Halt.is_type(bk, Sw.Type.form(bk, C)), F.Ask.is_type(bk, Sw.Type.form(bk, C))), hw2); Main.session{q, C, start.at(out, Bk.Term.All{q, A, C}, 6n, F.Def.main(q, C), (%Equal.sym(Bool, F.Term.is_list(C), False{}, eb) : {List.get(&2, Bk.Def, F.Ends.defs(_, q, C), 0n) == Some{F.Def.main(q, C)} : Maybe<&2, Bk.Def>}; {==}), hn), start.at(out, Bk.Term.All{q, A, C}, 7n, F.Def.turn(C), (%Equal.sym(Bool, F.Term.is_list(C), False{}, eb) : {List.get(&2, Bk.Def, F.Ends.defs(_, q, C), 1n) == Some{F.Def.turn(C)} : Maybe<&2, Bk.Def>}; {==}), hn), K.and.l(Th.Term.is_closed(C, 0n), Bool.and(F.Halt.is_type(bk, Sw.Type.form(bk, C)), F.Ask.is_type(bk, Sw.Type.form(bk, C))), hw2), K.and.l(F.Halt.is_type(bk, Sw.Type.form(bk, C)), F.Ask.is_type(bk, Sw.Type.form(bk, C)), hha), K.and.r(F.Halt.is_type(bk, Sw.Type.form(bk, C)), F.Ask.is_type(bk, Sw.Type.form(bk, C)), hha)}))(hw)
    case Bk.Term.Var{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Ref{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Ann{+z0, +z1}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Let{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Typ{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Min{+z0, +z1}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Lam{+z0, +z1}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.App{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Prj{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Enu{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Lab{+z0}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Efq{}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Rfl{}:
      main.efq(T, out, {==}, hn)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      main.efq(T, out, {==}, hn)

# What the answer gives
# ---------------------

def found.typed(+ds: List<&2, Bk.Def>, +T: Bk.Term, +out: List<&2, Bk.Def>, +hn: {F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}) == True{} : Bool},
  +j: List<&2, Word(8n)>, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(F.Used.book(T, out), Pg.Program.name.main()) == Some{Bk.Def{j, T, v, o}} : Maybe<Bk.Def>}, +hw: {F.Book.whole(F.Used.book(T, out)) == True{} : Bool}, runs: @+m: Nat -> @+i: List<&2, Word(8n)> -> {Ev.Eval.steps(m, ds, Pg.Program.start(i)) == Ev.Eval.steps(m, F.Used.book(T, out), Pg.Program.start(i)) : Maybe<Bk.Term>},
  a: R.Agree(Wk.names(out), Wk.names(out), ds, F.Used.book(T, out)), hm: {Nn.has(Wk.names(out), Pg.Program.name.main()) == True{} : Bool},
  x: Sigma<&2, &2, Cl.Defs.Typed(F.Used.book(T, out), F.Used.book(T, out)), _ => {Cl.Book.is_live(F.Used.book(T, out)) == True{} : Bool}>) -> Found<ds>:
  (+typed, +live) = x
  Found{F.Used.book(T, out), typed, live, B.Starts{ start.at(out, T, 0n, F.Def.own(Pg.Program.name.nil(), F.Type.bytes(), Pg.Program.ctor(Pg.Program.name.nil(), [])), {==}, hn), start.at(out, T, 1n, F.Def.own(Pg.Program.name.true(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(True{})), {==}, hn), start.at(out, T, 2n, F.Def.own(Pg.Program.name.false(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(False{})), {==}, hn), start.at(out, T, 3n, F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), [])), {==}, hn), start.at(out, T, 4n, F.Def.wcon(), {==}, hn), start.at(out, T, 5n, F.Def.con(), {==}, hn)}, main.of(T, out, hn, (%eg : {F.Whole.def(F.Used.book(T, out), _) == True{} : Bool}; hw)), SM.got_has(F.Used.book(T, out), Pg.Program.name.main(), Bk.Def{j, T, v, o}, eg), runs, Wk.names(out), a, hm}

def found.use(+ds: List<&2, Bk.Def>, u: Use2<F.Defs.of(ds), F.Walk.room()>) -> Found<ds>:
  match u:
    case Use2{+k, +ls, +j, +T, +v, +o, +seen, +out, +more, +em, +ew, +af, +hw}:
      {\{Tuple: +hm => +all => (+hn = {By.bool(F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}), a => @h: {F.And.then(a, u0 => F.Groups.are_found(k, F.Groups.of(F.Used.book(T, out)), F.Defs.shelf(F.Used.book(T, out)), ls)) == True{} : Bool} -> {a == True{} : Bool}, h => {==}, h => h)(af) : {F.Defs.are_new(F.Used.book(T, out), Nm.Trie.empty{}) == True{} : Bool}}; found.typed(ds, T, out, hn, j, v, o, {\{Tuple: +hm2 => +all2 => ( Equal.trans(Maybe<Bk.Def>, Ev.Book.get(F.Used.book(T, out), Pg.Program.name.main()), Ev.Book.get(ds, Pg.Program.name.main()), Some{Bk.Def{j, T, v, o}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, Pg.Program.name.main()), Ev.Book.get(F.Used.book(T, out), Pg.Program.name.main()), R.same(Pg.Program.name.main(), Wk.names(out), ds, F.Used.book(T, out), R.at(Wk.names(out), Pg.Program.name.main(), Wk.names(out), ds, F.Used.book(T, out), Wk.agree(out, out, F.Start.defs(T), ds, all2, all2, Nn.sub.refl(Wk.names(out))), hm2))), Equal.trans(Maybe<Bk.Def>, Ev.Book.get(ds, Pg.Program.name.main()), Wk.first(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds))), Some{Bk.Def{j, T, v, o}}, Equal.sym(Maybe<Bk.Def>, Wk.first(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds))), Ev.Book.get(ds, Pg.Program.name.main()), Wk.gets(ds, Pg.Program.name.main())), Equal.cong(Maybe<&2, Bk.Def>, Maybe<Bk.Def>, x => Wk.first(x), Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds)), Some{Bk.Def{j, T, v, o}}, em)))); \{}} : @+h2: Kb.P2({Nn.has(Wk.names(out), Pg.Program.name.main()) == True{} : Bool}, Wk.Wholes(out, ds, Wk.names(out))) -> {Ev.Book.get(F.Used.book(T, out), Pg.Program.name.main()) == Some{Bk.Def{j, T, v, o}} : Maybe<Bk.Def>}}((hm, all)), hw, +m => +i => Wk.runs(F.Walk.room(), ds, seen, out, more, ew, T, m, i), Wk.agree(out, out, F.Start.defs(T), ds, all, all, Nn.sub.refl(Wk.names(out))), hm, Br.found.typed(k, F.Used.book(T, out), ls, af))); \{}} : @+wh2: Kb.P2({Nn.has(Wk.names(out), Pg.Program.name.main()) == True{} : Bool}, Wk.Wholes(out, ds, Wk.names(out))) -> Found<ds>}(Wk.whole.used(F.Walk.room(), ds, seen, out, more, ew))

def found.of(+m: Nat, +ds: List<&2, Bk.Def>, fd: {Bd.Known.found(Bd.Known.of(m, ds)) == True{} : Bool}, hw: {F.Book.is_whole(ds) == True{} : Bool}) -> Found<ds>:
  +k = Bd.Known.work(Bd.Defs.of(ds))
  found.use(ds, By.nat(k, k2 => @h: {F.Found.if(k2, u => F.Defs.of(ds)) == True{} : Bool} -> Use2<F.Defs.of(ds), F.Walk.room()>, h => K.ff(Use2<F.Defs.of(ds), F.Walk.room()>, h), +p => h => main.af(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds)), U32.from_nat(1n+p), F.Walk.room(), F.Defs.of(ds), {==}, {==}, F.Links.on(F.Link.starts(F.Link.may(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), F.Defs.of(ds)))), F.Trie.links(F.Defs.of(ds))), (%Li.get.links(F.Defs.of(ds), Pg.Program.name.main()) : {F.Question.is_found(U32.from_nat(1n+p), F.Main.question(_, F.Trie.links(F.Defs.of(ds)), F.Links.on(F.Link.starts(_), F.Trie.links(F.Defs.of(ds))))) == True{} : Bool}; h), (%Li.get.links(F.Defs.of(ds), Pg.Program.name.main()) : {F.Question.whole(F.Main.question(_, F.Trie.links(F.Defs.of(ds)), F.Links.on(F.Link.starts(_), F.Trie.links(F.Defs.of(ds))))) == True{} : Bool}; hw)))(K.and.l(F.Book.is_found(k, ds), F.Book.is_whole(ds), (%Fb.book.found_whole.eq(k, ds) : {_ == True{} : Bool}; fd))))
