import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/Wasm/impl.bend as C
import ../../../Compiler/Spirv/impl.bend as Cs
import ../../../Compiler/Spirv/Link/impl.bend as Slk
import ../../../Compiler/Spirv/Build/impl.bend as Sb
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/Facts/proofs/links.bend as Lk
import ../../../Compiler/Facts/proofs/used_names.bend as N
import ../../../Compiler/Facts/proofs/used_walk.bend as Wk
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Shared/proofs/kit.bend as K
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/heads.bend as He
import ../../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../../Solver/Core/proofs/impl.bend as I
import ../fast.bend as Fa
import ../impl.bend as G
import ../size.bend as Z
import ../spec.bend as S
import ./fast_groups.bend as Fg
import ./fast_live.bend as Fl
import ./fast_typed.bend as Ft
import ./seals.bend as Se
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Fast single-pass gate proof
# ===========================
#
# When Fa.Book.fast(k, ds) == True:
# 1. F.Book.is_found_whole(k, ds) == True, so G.Module.build.in(ds, Bd.Defs.of(ds), True) == G.Module.build(ds).
# 2. Gr.Good(ds) holds (D.Defs.Good(ds, 0n, ds) & La.Defs.Distinct(ds)).
# 3. Law.Module.Seals holds on ds (for any resealing es with good opaques, D.Defs.Good(es, 0n, es)).

def Bs() -> Data:
  List<&2, Word(8n)>

def Name() -> Data:
  List<&2, Word(8n)>

def Defs() -> Data:
  List<&2, Bk.Def>

def fast_found_whole(k: Nat, +ds: Defs(), h: {Fa.Book.fast(k, ds) == True{} : Bool}) -> {F.Book.is_found_whole(k, ds) == True{} : Bool}:
  match k:
    case 0n:
      K.ff({False{} == True{} : Bool}, h)
    case 1n++p:
      +q = F.Links.question(F.Trie.links(F.Defs.of(ds)))
      Gr.and.then(Fa.Defs.order(ds, Nm.Trie.empty{}), u => Fa.Question.fast(U32.from_nat(1n+p), ds, q),
        {F.Question.both(U32.from_nat(1n+p), q) == True{} : Bool},
        _ => hq => {\{None: h3 => K.ff({F.Question.both(U32.from_nat(1n+p), None{}) == True{} : Bool}, h3); \{Some: \{F.Question: +used => +ls => h3 => Gr.and.then(Fa.Defs.in_marks(ds, Fa.Defs.marks(used, Nm.Trie.empty{})), u2 => F.And.then(F.Book.whole(used), u2 => F.Defs.are_found(U32.from_nat(1n+p), used, ls)), {F.And.then(F.Book.whole(used), u2 => F.Defs.are_found(U32.from_nat(1n+p), used, ls)) == True{} : Bool}, _ => h2 => h2, h3); \{}}; \{}}} : @q2: Maybe<&2, F.Question> -> @h3: {Fa.Question.fast(U32.from_nat(1n+p), ds, q2) == True{} : Bool} -> {F.Question.both(U32.from_nat(1n+p), q2) == True{} : Bool}}(q, hq), h)

def fast_build(+ds: Defs(), +t: Nm.Trie<Bk.Def>, +et: {t == Bd.Defs.of(ds) : Nm.Trie<Bk.Def>}, h: {Fa.Book.fast(Bd.Known.work(t), ds) == True{} : Bool}) ->
  {G.Module.build.in(ds, t, True{}) == G.Module.build(ds) : Bs()}:
  By.bool(Z.Size.is_under(ds, 67108864), few => {Bui.Bytes.build.in(Bd.Own{}, few, C.Compiler.fuel(), ds, t, True{}) == Bui.Bytes.build.of(Bd.Own{}, few, C.Compiler.fuel(), Some{ds}) : Bs()}, (+hf2 = {(%et : {F.Book.is_found_whole(Bd.Known.work(_), ds) == True{} : Bool}; fast_found_whole(Bd.Known.work(t), ds, h)) : {F.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds) == True{} : Bool}}; %Equal.sym(Nm.Trie<Bk.Def>, t, Bd.Defs.of(ds), et) : {Bui.Book.build.in(Bui.Own.runtime(Bd.Own{}), C.Compiler.fuel(), ds, _, True{}) == Bui.Book.build(Bui.Own.runtime(Bd.Own{}), C.Compiler.fuel(), ds) : Bs()}; %hf2 : {Bui.Book.build.in(Bui.Own.runtime(Bd.Own{}), C.Compiler.fuel(), ds, Bd.Defs.of(ds), _) == Bui.Book.build(Bui.Own.runtime(Bd.Own{}), C.Compiler.fuel(), ds) : Bs()}; {==}), {==})

def spirv_build_in_eq(+b: Slk.Box, +o: Bd.Own, few: Bool, +n: Nat, +ds: Defs(), +t: Nm.Trie<Bk.Def>, +et: {t == Bd.Defs.of(ds) : Nm.Trie<Bk.Def>},
  hf: {F.Book.is_found_whole(Bd.Known.work(t), ds) == True{} : Bool}) ->
  {Sb.Bytes.build.in(b, o, few, n, ds, t, True{}) == Sb.Bytes.build.of(b, o, few, n, Some{ds}) : Bs()}:
  match few:
    case False{}:
      {==}
    case True{}:
      +hf2 = {(%et : {F.Book.is_found_whole(Bd.Known.work(_), ds) == few : Bool}; hf) : {F.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds) == few : Bool}}
      %Equal.sym(Nm.Trie<Bk.Def>, t, Bd.Defs.of(ds), et) : {Sb.Book.build.of(b, o, _, Bd.Known.of.with(n, ds, _, few)) == Sb.Book.build(b, o, n, ds) : Bs()}
      %hf2 : {Sb.Book.build.of(b, o, Bd.Defs.of(ds), Bd.Known.of.with(n, ds, Bd.Defs.of(ds), _)) == Sb.Book.build(b, o, n, ds) : Bs()}
      {==}

def fast_spirv_build(+ds: Defs(), +t: Nm.Trie<Bk.Def>, et: {t == Bd.Defs.of(ds) : Nm.Trie<Bk.Def>}, h: {Fa.Book.fast(Bd.Known.work(t), ds) == True{} : Bool}) ->
  {G.Spirv.build.in(ds, t, True{}) == G.Spirv.build(ds) : Bs()}:
  spirv_build_in_eq(Slk.Box{}, Bd.Own{}, Z.Size.is_under(ds, 67108864), Cs.Compiler.fuel(), ds, t, et, fast_found_whole(Bd.Known.work(t), ds, h))

# 2. Unpacking Fa.Book.fast
# -------------------------

type FastData<-ds: Defs()> is Data:
  FastData{
    k: U32,
    T0: Bk.Term,
    out: Defs(),
    ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool},
    hi: {Fa.Defs.in_marks(ds, Fa.Defs.marks(F.Used.book(T0, out), Nm.Trie.empty{})) == True{} : Bool},
    wh: Wk.Wholes(out, ds, Wk.names(out)),
    hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool},
    af: {F.Groups.are_found(k, F.Groups.of(F.Used.book(T0, out)), F.Defs.shelf(F.Used.book(T0, out)), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == True{} : Bool}
  }

def unpack_walk(w: F.Walk, +k: U32, +n: Nat, +ds: Defs(), +T0: Bk.Term,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool},
  ew: {F.Used.walk(n, F.Defs.of(ds)) == w : F.Walk},
  hq: {Fa.Question.fast(k, ds, F.Walk.question(T0, w, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))))) == True{} : Bool}) -> FastData<ds>:
  match w:
    case F.Walk{_, _, _, False{}}:
      K.ff(FastData<ds>, hq)
    case F.Walk{+seen, +out, +more, True{}}:
      +u = F.Used.book(T0, out)
      +on = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +wh = K.p2.snd({N.has(Wk.names(out), Pg.Program.name.main()) == True{} : Bool}, Wk.Wholes(out, ds, Wk.names(out)), Wk.whole.used(n, ds, seen, out, more, ew))
      Gr.and.then(Fa.Defs.in_marks(ds, Fa.Defs.marks(u, Nm.Trie.empty{})),
        u0 => F.And.then(F.Book.whole(u), u1 => F.Defs.are_found(k, u, on)),
        FastData<ds>,
        hi => h1 => Gr.and.then(F.Book.whole(u), u1 => F.Defs.are_found(k, u, on), FastData<ds>,
          _ => h2 => Gr.and.then(F.Defs.are_new(u, Nm.Trie.empty{}), u2 => F.Groups.are_found(k, F.Groups.of(u), F.Defs.shelf(u), on), FastData<ds>,
            hn => af => FastData{k, T0, out, ho, hi, wh, hn, af}, h2), h1), hq)

def unpack_main(m: Maybe<&2, Bk.Def>, +k: U32, +n: Nat, +ds: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool},
  +en: {F.Walk.room() == n : Nat},
  hq: {Fa.Question.fast(k, ds, F.Main.question(F.Link.may(m), F.Trie.links(F.Defs.of(ds)), F.Links.on(F.Link.starts(F.Link.may(m)), F.Trie.links(F.Defs.of(ds))))) == True{} : Bool}) -> FastData<ds>:
  match m:
    case None{}:
      K.ff(FastData<ds>, hq)
    case Some{Bk.Def{_, +T0, _, _}}:
      +t = F.Defs.of(ds)
      +ls = F.Trie.links(t)
      +on = F.Links.on(F.Start.defs(T0), ls)
      unpack_walk(F.Used.walk(n, t), k, n, ds, T0, ho, {==},
        (%Lk.walk(n, t) : {Fa.Question.fast(k, ds, F.Walk.question(T0, _, on)) == True{} : Bool};
         (%en : {Fa.Question.fast(k, ds, F.Walk.question(T0, F.Links.walk(_, ls), on)) == True{} : Bool}; hq)))

def unpack_fast(k: Nat, +ds: Defs(), h: {Fa.Book.fast(k, ds) == True{} : Bool}) -> FastData<ds>:
  match k:
    case 0n:
      K.ff(FastData<ds>, h)
    case 1n++p:
      +t = F.Defs.of(ds)
      +q = F.Links.question(F.Trie.links(t))
      Gr.and.then(Fa.Defs.order(ds, Nm.Trie.empty{}), u => Fa.Question.fast(U32.from_nat(1n+p), ds, q), FastData<ds>,
        ho => hq => unpack_main(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t), U32.from_nat(1n+p), F.Walk.room(), ds, ho, {==},
          (%Lk.get.links(t, Pg.Program.name.main()) : {Fa.Question.fast(U32.from_nat(1n+p), ds, F.Main.question(_, F.Trie.links(t), F.Links.on(F.Link.starts(_), F.Trie.links(t)))) == True{} : Bool}; hq)), h)

def index_get(ds: Defs(), +j: Nat, +k: Name(), +d: Bk.Def, hi: {Lv.Book.index(ds, k) == Some{j} : Maybe<&2, Nat>}, +hg: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}) ->
  {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      K.none.some(Nat, {None{} == Some{d} : Maybe<Bk.Def>}, j, hi)
    case Con{Bk.Def{+k0, +T0, +v0, +o0}, +rest}:
      By.bool(Sd.Name.is_eq(k0, k), b => @hi2: {Lv.Book.index.if(b, Lv.Book.index(rest, k)) == Some{j} : Maybe<&2, Nat>} -> {Ev.Book.get.if(b, Bk.Def{k0, T0, v0, o0}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}, hi2 => (+ej = K.some.inj(Nat, 0n, j, hi2); +ed = K.some.inj(Bk.Def, Bk.Def{k0, T0, v0, o0}, d, (%Equal.sym(Nat, 0n, j, ej) : {List.get(&2, Bk.Def, Con{Bk.Def{k0, T0, v0, o0}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; hg)); %ed : {Some{Bk.Def{k0, T0, v0, o0}} == Some{_} : Maybe<Bk.Def>}; {==}), hi2 => By.maybe(Nat, Lv.Book.index(rest, k), m => @h: {Lv.Book.index.if(False{}, m) == Some{j} : Maybe<&2, Nat>} -> @cont: (@+p2: Nat -> {j == 1n+p2 : Nat} -> {m == Some{p2} : Maybe<&2, Nat>} -> {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}) -> {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}, h => cont => K.none.some(Nat, {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}, j, h), +p2 => h => cont => cont(p2, Equal.sym(Nat, 1n+p2, j, K.some.inj(Nat, 1n+p2, j, h)), {==}))(hi2)(+p3 => ej => em2 => index_get(rest, p3, k, d, em2, (%ej : {List.get(&2, Bk.Def, Con{Bk.Def{k0, T0, v0, o0}, rest}, _) == Some{d} : Maybe<&2, Bk.Def>}; hg))))(hi)

# 4. Turning FoundIn into D.Def.Good
# ----------------------------------

def found_in_body(+S: Defs(), +j: Nat, +es: Defs(), +i: Nat, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +seen: Nm.Trie<Bool>, +cov: Ft.Covers(S, es), +pr: Fl.Prefix<es, i, seen>,
  +egE: {Ev.Book.get(es, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  +fiE: {Lv.Book.index(es, k) == Some{i} : Maybe<&2, Nat>},
  +hb: {Fa.Term.before(v, k, seen) == True{} : Bool},
  +k1: Name(), +T1: Bk.Term, +v1: Bk.Term, +fi1: {Lv.Book.index(S, k1) == Some{j} : Maybe<&2, Nat>},
  +pT1: TD.TypedD<S, Nil{}, T1, Th.Term.T1()>, +pv1: TD.TypedD<S, Nil{}, v1, T1>,
  +ec1: {Th.Term.is_closed(v1, 0n) == True{} : Bool}, +lv1: {Lv.Def.is_live(S, j, v1) == True{} : Bool},
  g: Hd.Got<es, k, k1, T1, v1>) -> D.Def.Good(es, i, Bk.Def{k, T, v, o}):
  match g:
    case Hd.Got{_, _, _, _, Hd.BodyOf.head{+eb}}:
      K.ff(D.Def.Good(es, i, Bk.Def{k, T, v, o}),
        Equal.trans(Bool, False{}, Lv.Def.is_live(S, j, Bk.Term.Ref{k1}), True{},
          Equal.sym(Bool, Lv.Def.is_live(S, j, Bk.Term.Ref{k1}), False{}, He.head_dead(S, j, k1, fi1)),
          (%eb : {Lv.Def.is_live(S, j, _) == True{} : Bool}; lv1)))
    case Hd.Got{+v2, +o2, +eg2, +ek, Hd.BodyOf.same{+eb}}:
      +em = Equal.trans(Maybe<Bk.Def>, Some{Bk.Def{k1, T1, v2, o2}}, Ev.Book.get(es, k), Some{Bk.Def{k, T, v, o}},
        Equal.sym(Maybe<Bk.Def>, Ev.Book.get(es, k), Some{Bk.Def{k1, T1, v2, o2}}, eg2), egE)
      +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, x => Hd.Def.or(x, Bk.Def{k, T, v, o}), Some{Bk.Def{k1, T1, v2, o2}}, Some{Bk.Def{k, T, v, o}}, em)
      +eT = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.type(d), Bk.Def{k1, T1, v2, o2}, Bk.Def{k, T, v, o}, ed)
      +ev2 = Equal.cong(Bk.Def, Bk.Term, d => Hd.Def.body(d), Bk.Def{k1, T1, v2, o2}, Bk.Def{k, T, v, o}, ed)
      +ev = Equal.trans(Bk.Term, v1, v2, v, eb, ev2)
      pT = TD.TypedD.th(es, Nil{}, T, Th.Term.T1(), (%eT : TD.TypedD<es, Nil{}, _, Th.Term.T1()>; Ft.typed(S, es, cov, Nil{}, T1, Th.Term.T1(), pT1)))
      pv = TD.TypedD.th(es, Nil{}, v, T, (%eT : TD.TypedD<es, Nil{}, v, _>; %ev : TD.TypedD<es, Nil{}, _, T1>; Ft.typed(S, es, cov, Nil{}, v1, T1, pv1)))
      +ec = {(%ev : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec1) : {Th.Term.is_closed(v, 0n) == True{} : Bool}}
      +lv = Fl.is_live(S, j, es, i, k, seen, v, (%ek : {Lv.Book.index(S, _) == Some{j} : Maybe<&2, Nat>}; fi1), fiE, pr, hb, (%ev : {Lv.Def.is_live(S, j, _) == True{} : Bool}; lv1))
      (Th.Def.Typed{k, T, v, o, pT, pv, ec, {==}}, lv)

def found_in_good(+es: Defs(), +i: Nat, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +seen: Nm.Trie<Bool>,
  +atE: {List.get(&2, Bk.Def, es, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +fiE: {Lv.Book.index(es, k) == Some{i} : Maybe<&2, Nat>},
  +pr: Fl.Prefix<es, i, seen>,
  +hb: {Fa.Term.before(v, k, seen) == True{} : Bool},
  fi: Fg.FoundIn<es, k>) -> D.Def.Good(es, i, Bk.Def{k, T, v, o}):
  match fi:
    case Fg.FoundIn{+S, +j, +cov, I.Good{k1, +T1, +v1, +o1, +at1, +fi1, +pT1, +pv1, +ec1, +lv1}, +atS}:
      +n = He.Name.at(List.get(&2, Bk.Def, S, j))
      +en = {Equal.cong(Maybe<&2, Bk.Def>, Name(), m => He.Name.at(m), Some{Bk.Def{k1, T1, v1, o1}}, List.get(&2, Bk.Def, S, j),
               Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, S, j), Some{Bk.Def{k1, T1, v1, o1}}, at1)) : {k1 == n : Name()}}
      +at1n = {(%en : {List.get(&2, Bk.Def, S, j) == Some{Bk.Def{_, T1, v1, o1}} : Maybe<&2, Bk.Def>}; at1) : {List.get(&2, Bk.Def, S, j) == Some{Bk.Def{n, T1, v1, o1}} : Maybe<&2, Bk.Def>}}
      +fi1n = {(%en : {Lv.Book.index(S, _) == Some{j} : Maybe<&2, Nat>}; fi1) : {Lv.Book.index(S, n) == Some{j} : Maybe<&2, Nat>}}
      +egS = index_get(S, j, k, Bk.Def{n, T1, v1, o1}, atS, at1n)
      +egE = index_get(es, i, k, Bk.Def{k, T, v, o}, fiE, atE)
      found_in_body(S, j, es, i, k, T, v, o, seen, cov, pr, egE, fiE, hb, n, T1, v1, fi1n, pT1, pv1, ec1, lv1, Ft.got(S, es, cov, k, n, T1, v1, o1, egS))

# 5. Prefix walking helpers
# -------------------------

def app_get(pre: Defs(), +d: Bk.Def, +rest: Defs()) -> {List.get(&2, Bk.Def, List.append(&2, Bk.Def, pre, Con{d, rest}), List.length(&2, Bk.Def, pre)) == Some{d} : Maybe<&2, Bk.Def>}:
  match pre:
    case Nil{}:
      {==}
    case Con{_, r}:
      app_get(r, d, rest)

def app_snoc(pre: Defs(), +d: Bk.Def, +rest: Defs()) -> {List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d]), rest) == List.append(&2, Bk.Def, pre, Con{d, rest}) : Defs()}:
  match pre:
    case Nil{}:
      {==}
    case Con{+x, r}:
      Equal.cong(Defs(), Defs(), l => Con{x, l}, List.append(&2, Bk.Def, List.append(&2, Bk.Def, r, [d]), rest), List.append(&2, Bk.Def, r, Con{d, rest}), app_snoc(r, d, rest))

def len_snoc(pre: Defs(), +d: Bk.Def) -> {List.length(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d])) == 1n+List.length(&2, Bk.Def, pre) : Nat}:
  match pre:
    case Nil{}:
      {==}
    case Con{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, List.append(&2, Bk.Def, r, [d])), 1n+List.length(&2, Bk.Def, r), len_snoc(r, d))

def marks_snoc(pre: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +s: Nm.Trie<Bool>) ->
  {Fa.Defs.marks(List.append(&2, Bk.Def, pre, [Bk.Def{k, T, v, o}]), s) == Y.Marks.put(k, Fa.Defs.marks(pre, s)) : Nm.Trie<Bool>}:
  match pre:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, r}:
      marks_snoc(r, k, T, v, o, Y.Marks.put(j, s))

# 6. Gr.Good(ds) from Fa.Book.fast(k, ds) == True
# -----------------------------------------------

def good_walk(rest: Defs(), +pre: Defs(), +ds: Defs(), +u: Defs(), +p: Nat, +seen: Nm.Trie<Bool>,
  +eE: {List.append(&2, Bk.Def, pre, rest) == ds : Defs()},
  +ei: {List.length(&2, Bk.Def, pre) == p : Nat},
  +es_m: {Fa.Defs.marks(pre, Nm.Trie.empty{}) == seen : Nm.Trie<Bool>},
  ho: {Fa.Defs.order(rest, seen) == True{} : Bool},
  hi: {Fa.Defs.in_marks(rest, Fa.Defs.marks(u, Nm.Trie.empty{})) == True{} : Bool},
  +ag: Fg.AllGood(Sl.Defs.names(u), ds),
  +hnew: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}) -> D.Defs.Good(ds, p, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      +d = {Bk.Def{k, T, v, o} : Bk.Def}
      Gr.and.then(Bool.not(Y.Marks.has(k, seen)),
        u0 => F.And.then(Bool.not(F.Name.is_own(k)), u1 => F.And.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(r, Y.Marks.put(k, seen)))),
        D.Defs.Good(ds, p, Con{d, r}),
        _ => h1 => Gr.and.then(Bool.not(F.Name.is_own(k)), u1 => F.And.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(r, Y.Marks.put(k, seen))),
          D.Defs.Good(ds, p, Con{d, r}),
          nk0 => h2 => Gr.and.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(r, Y.Marks.put(k, seen)),
            D.Defs.Good(ds, p, Con{d, r}),
            hb => ho_r => Gr.and.then(Y.Marks.has(k, Fa.Defs.marks(u, Nm.Trie.empty{})), u3 => Fa.Defs.in_marks(r, Fa.Defs.marks(u, Nm.Trie.empty{})),
              D.Defs.Good(ds, p, Con{d, r}),
              hm => hi_r =>
                +nk = K.not.t(F.Name.is_own(k), nk0)
                +has_u = Fg.in_marks_has(u, Nm.Trie.empty{}, k, hm, {==})
                +fi = Fg.lookup_good(Sl.Defs.names(u), ds, k, ag, nk, has_u)
                +at = {(%eE : {List.get(&2, Bk.Def, _, p) == Some{d} : Maybe<&2, Bk.Def>};
                        %ei : {List.get(&2, Bk.Def, List.append(&2, Bk.Def, pre, Con{d, r}), _) == Some{d} : Maybe<&2, Bk.Def>};
                        app_get(pre, d, r)) : {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}}
                +fiE = Gr.distinct(ds, hnew)(p, d, at)
                +pr = {Fl.Prefix{pre, Con{d, r}, eE, ei, es_m} : Fl.Prefix<ds, p, seen>}
                +pre2 = List.append(&2, Bk.Def, pre, [d])
                +eE2 = Equal.trans(Defs(), List.append(&2, Bk.Def, pre2, r), List.append(&2, Bk.Def, pre, Con{d, r}), ds, app_snoc(pre, d, r), eE)
                +ei2 = Equal.trans(Nat, List.length(&2, Bk.Def, pre2), 1n+List.length(&2, Bk.Def, pre), 1n+p, len_snoc(pre, d), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, pre), p, ei))
                +esm2 = Equal.trans(Nm.Trie<Bool>, Fa.Defs.marks(pre2, Nm.Trie.empty{}), Y.Marks.put(k, Fa.Defs.marks(pre, Nm.Trie.empty{})), Y.Marks.put(k, seen),
                  marks_snoc(pre, k, T, v, o, Nm.Trie.empty{}), Equal.cong(Nm.Trie<Bool>, Nm.Trie<Bool>, s => Y.Marks.put(k, s), Fa.Defs.marks(pre, Nm.Trie.empty{}), seen, es_m))
                (found_in_good(ds, p, k, T, v, o, seen, at, fiE, pr, hb, fi), good_walk(r, pre2, ds, u, 1n+p, Y.Marks.put(k, seen), eE2, ei2, esm2, ho_r, hi_r, ag, hnew)), hi), h2), h1), ho)

def fast_good_data(+ds: Defs(), fd: FastData<ds>) -> Gr.Good(ds):
  match fd:
    case FastData{+k0, +T0, +out, +ho, +hi, +wh, +hn, +af}:
      +u = F.Used.book(T0, out)
      +gs = F.Groups.of(u)
      +gh = K.p2.fst(Fg.GroupsHomo(gs, ds, Wk.names(out)), Fg.HeadFlag(u, gs, ds, Wk.names(out)), Fg.groups_of_homo(u, ds, Wk.names(out), Fg.used_defs_ok(ds, T0, out, ho, wh)))
      +ag = {(%Gr.named(u) : Fg.AllGood(_, ds); Fg.groups_all_good(gs, k0, ds, T0, out, ho, wh, hn, gh, af)) : Fg.AllGood(Sl.Defs.names(u), ds)}
      +hnew = Fg.order_new(ds, Nm.Trie.empty{}, ho)
      (good_walk(ds, Nil{}, ds, u, 0n, Nm.Trie.empty{}, {==}, {==}, {==}, ho, hi, ag, hnew), Gr.distinct(ds, hnew))

def fast_good(+k: Nat, +ds: Defs(), h: {Fa.Book.fast(k, ds) == True{} : Bool}) -> Gr.Good(ds):
  fast_good_data(ds, unpack_fast(k, ds, h))

def seal_walk(rd: Defs(), re: Defs(), +pre_d: Defs(), +pre_e: Defs(), +ds: Defs(), +es: Defs(), +T0: Bk.Term, +u: Defs(), +p: Nat, +seen: Nm.Trie<Bool>,
  +eD: {List.append(&2, Bk.Def, pre_d, rd) == ds : Defs()},
  +eE: {List.append(&2, Bk.Def, pre_e, re) == es : Defs()},
  +eiD: {List.length(&2, Bk.Def, pre_d) == p : Nat},
  +eiE: {List.length(&2, Bk.Def, pre_e) == p : Nat},
  +esE: {Fa.Defs.marks(pre_e, Nm.Trie.empty{}) == seen : Nm.Trie<Bool>},
  r_rest: La.Defs.Resealed(rd, re),
  ho: {Fa.Defs.order(rd, seen) == True{} : Bool},
  hi: {Fa.Defs.in_marks(rd, Fa.Defs.marks(u, Nm.Trie.empty{})) == True{} : Bool},
  +as: Fg.AllSeal(Sl.Defs.names(u), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es),
  +hnew_d: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool},
  +hnew_e: {F.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool},
  op_rest: S.Opaques.Good(es, p, re)) -> D.Defs.Good(es, p, re):
  match rd re r_rest:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{_, _} r_rest:
      Empty.absurd(D.Defs.Good(es, p, re), r_rest)
    case Con{_, _} Nil{} r_rest:
      Empty.absurd(D.Defs.Good(es, p, re), r_rest)
    case Con{Bk.Def{+k, +T, +v, +o}, +rd2} Con{Bk.Def{+j, +U, +w, +q}, +re2} Tuple{+ek, Tuple{_, Tuple{+eo, Tuple{bk, r2}}}}:
      (op1, op2) = op_rest
      +dd = {Bk.Def{k, T, v, o} : Bk.Def}
      +de = {Bk.Def{j, U, w, q} : Bk.Def}
      Gr.and.then(Bool.not(Y.Marks.has(k, seen)),
        u0 => F.And.then(Bool.not(F.Name.is_own(k)), u1 => F.And.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(rd2, Y.Marks.put(k, seen)))),
        D.Defs.Good(es, p, Con{de, re2}),
        _ => h1 => Gr.and.then(Bool.not(F.Name.is_own(k)), u1 => F.And.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(rd2, Y.Marks.put(k, seen))),
          D.Defs.Good(es, p, Con{de, re2}),
          nk0 => h2 => Gr.and.then(Fa.Term.before(v, k, seen), u2 => Fa.Defs.order(rd2, Y.Marks.put(k, seen)),
            D.Defs.Good(es, p, Con{de, re2}),
            hb => ho_r => Gr.and.then(Y.Marks.has(k, Fa.Defs.marks(u, Nm.Trie.empty{})), u3 => Fa.Defs.in_marks(rd2, Fa.Defs.marks(u, Nm.Trie.empty{})),
              D.Defs.Good(es, p, Con{de, re2}),
              hm => hi_r =>
                +nk = K.not.t(F.Name.is_own(k), nk0)
                +atD = {(%eD : {List.get(&2, Bk.Def, _, p) == Some{dd} : Maybe<&2, Bk.Def>};
                         %eiD : {List.get(&2, Bk.Def, List.append(&2, Bk.Def, pre_d, Con{dd, rd2}), _) == Some{dd} : Maybe<&2, Bk.Def>};
                         app_get(pre_d, dd, rd2)) : {List.get(&2, Bk.Def, ds, p) == Some{dd} : Maybe<&2, Bk.Def>}}
                +atE = {(%eE : {List.get(&2, Bk.Def, _, p) == Some{de} : Maybe<&2, Bk.Def>};
                         %eiE : {List.get(&2, Bk.Def, List.append(&2, Bk.Def, pre_e, Con{de, re2}), _) == Some{de} : Maybe<&2, Bk.Def>};
                         app_get(pre_e, de, re2)) : {List.get(&2, Bk.Def, es, p) == Some{de} : Maybe<&2, Bk.Def>}}
                +prE = {Fl.Prefix{pre_e, Con{de, re2}, eE, eiE, esE} : Fl.Prefix<es, p, seen>}
                +pre_d2 = List.append(&2, Bk.Def, pre_d, [dd])
                +pre_e2 = List.append(&2, Bk.Def, pre_e, [de])
                +eD2 = Equal.trans(Defs(), List.append(&2, Bk.Def, pre_d2, rd2), List.append(&2, Bk.Def, pre_d, Con{dd, rd2}), ds, app_snoc(pre_d, dd, rd2), eD)
                +eE2 = Equal.trans(Defs(), List.append(&2, Bk.Def, pre_e2, re2), List.append(&2, Bk.Def, pre_e, Con{de, re2}), es, app_snoc(pre_e, de, re2), eE)
                +eiD2 = Equal.trans(Nat, List.length(&2, Bk.Def, pre_d2), 1n+List.length(&2, Bk.Def, pre_d), 1n+p, len_snoc(pre_d, dd), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, pre_d), p, eiD))
                +eiE2 = Equal.trans(Nat, List.length(&2, Bk.Def, pre_e2), 1n+List.length(&2, Bk.Def, pre_e), 1n+p, len_snoc(pre_e, de), Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Def, pre_e), p, eiE))
                +esE2 = Equal.trans(Nm.Trie<Bool>, Fa.Defs.marks(pre_e2, Nm.Trie.empty{}), Y.Marks.put(j, Fa.Defs.marks(pre_e, Nm.Trie.empty{})), Y.Marks.put(k, seen),
                  marks_snoc(pre_e, j, U, w, q, Nm.Trie.empty{}),
                  (%ek : {Y.Marks.put(_, Fa.Defs.marks(pre_e, Nm.Trie.empty{})) == Y.Marks.put(k, seen) : Nm.Trie<Bool>};
                   Equal.cong(Nm.Trie<Bool>, Nm.Trie<Bool>, s => Y.Marks.put(k, s), Fa.Defs.marks(pre_e, Nm.Trie.empty{}), seen, esE)))
                (By.bool(o, o2 => @+eo2: {o2 == q : Bool} -> @bk2: La.Body.Kept(o2, v, w) -> @+atD2: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o2}} : Maybe<&2, Bk.Def>} -> @+atE2: {List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q}} : Maybe<&2, Bk.Def>} -> @op12: S.Opaque.Good(q, es, p, Bk.Def{j, U, w, q}) -> D.Def.Good(es, p, Bk.Def{j, U, w, q}), By.bool(q, q2 => @+eo2: {True{} == q2 : Bool} -> @bk2: La.Body.Kept(True{}, v, w) -> @+atD2: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, True{}}} : Maybe<&2, Bk.Def>} -> @+atE2: {List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q2}} : Maybe<&2, Bk.Def>} -> @op12: S.Opaque.Good(q2, es, p, Bk.Def{j, U, w, q2}) -> D.Def.Good(es, p, Bk.Def{j, U, w, q2}), +eo2 => bk2 => +atD2 => +atE2 => op12 => op12, +eo2 => bk2 => +atD2 => +atE2 => op12 => K.ft(D.Def.Good(es, p, Bk.Def{j, U, w, False{}}), eo2)), By.bool(q, q2 => @+eo2: {False{} == q2 : Bool} -> @bk2: La.Body.Kept(False{}, v, w) -> @+atD2: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>} -> @+atE2: {List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q2}} : Maybe<&2, Bk.Def>} -> @op12: S.Opaque.Good(q2, es, p, Bk.Def{j, U, w, q2}) -> D.Def.Good(es, p, Bk.Def{j, U, w, q2}), +eo2 => bk2 => +atD2 => +atE2 => op12 => K.ff(D.Def.Good(es, p, Bk.Def{j, U, w, True{}}), eo2), +eo2 => bk2 => +atD2 => +atE2 => op12 => (+ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))); +fiD = Gr.distinct(ds, hnew_d)(p, Bk.Def{k, T, v, False{}}, atD2); +egD = index_get(ds, p, k, Bk.Def{k, T, v, False{}}, fiD, atD2); +el = Fg.links_get_non_own(ds, T0, k, Bk.Def{k, T, v, False{}}, nk, egD); +ns = {Equal.cong(Maybe<&2, F.Link>, Bool, m => F.Link.is_sealed(m), F.Links.get(k, ls), Some{F.Link.of(Bk.Def{k, T, v, False{}})}, el) : {F.Link.is_sealed(F.Links.get(k, ls)) == False{} : Bool}}; +has_u = Fg.in_marks_has(u, Nm.Trie.empty{}, k, hm, {==}); +fi_k = Fg.lookup_seal(Sl.Defs.names(u), ls, es, k, as, nk, ns, has_u); +fi_j = {(%ek : Fg.FoundIn<es, _>; fi_k) : Fg.FoundIn<es, j>}; +fiE = Gr.distinct(es, hnew_e)(p, Bk.Def{j, U, w, False{}}, atE2); +hb_w = {(%ek : {Fa.Term.before(w, _, seen) == True{} : Bool}; %bk2 : {Fa.Term.before(_, k, seen) == True{} : Bool}; hb) : {Fa.Term.before(w, j, seen) == True{} : Bool}}; found_in_good(es, p, j, U, w, False{}, seen, atE2, fiE, prE, hb_w, fi_j))))(eo)(bk)(atD)(atE)(op1),
                 seal_walk(rd2, re2, pre_d2, pre_e2, ds, es, T0, u, 1n+p, Y.Marks.put(k, seen), eD2, eE2, eiD2, eiE2, esE2, r2, ho_r, hi_r, as, hnew_d, hnew_e, op2)), hi), h2), h1), ho)

def fast_seals_data(+ds: Defs(), +es: Defs(), +r: La.Defs.Resealed(ds, es), fd: FastData<ds>, op: S.Opaques.Good(es, 0n, es)) -> D.Defs.Good(es, 0n, es):
  match fd:
    case FastData{+k0, +T0, +out, +ho, +hi, +wh, +hn, +af}:
      +u = F.Used.book(T0, out)
      +gs = F.Groups.of(u)
      +gh = K.p2.fst(Fg.GroupsHomo(gs, ds, Wk.names(out)), Fg.HeadFlag(u, gs, ds, Wk.names(out)), Fg.groups_of_homo(u, ds, Wk.names(out), Fg.used_defs_ok(ds, T0, out, ho, wh)))
      +as = {(%Gr.named(u) : Fg.AllSeal(_, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es); Fg.groups_all_seal(gs, k0, ds, es, T0, out, ho, wh, hn, r, gh, af)) : Fg.AllSeal(Sl.Defs.names(u), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es)}
      +hnew_d = Fg.order_new(ds, Nm.Trie.empty{}, ho)
      +hnew_e = {(%Se.new.same(ds, es, Nm.Trie.empty{}, r) : {_ == True{} : Bool}; hnew_d) : {F.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool}}
      seal_walk(ds, es, Nil{}, Nil{}, ds, es, T0, u, 0n, Nm.Trie.empty{}, {==}, {==}, {==}, {==}, {==}, r, ho, hi, as, hnew_d, hnew_e, op)

def fast_seals(+k: Nat, +ds: Defs(), +es: Defs(), r: La.Defs.Resealed(ds, es), h: {Fa.Book.fast(k, ds) == True{} : Bool}, op: S.Opaques.Good(es, 0n, es)) -> D.Defs.Good(es, 0n, es):
  fast_seals_data(ds, es, r, unpack_fast(k, ds, h), op)
