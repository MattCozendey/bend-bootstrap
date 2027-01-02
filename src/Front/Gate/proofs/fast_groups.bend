import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/ask.bend as As
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/Facts/proofs/links.bend as Lk
import ../../../Compiler/Facts/proofs/seals.bend as Fs
import ../../../Compiler/Facts/proofs/used_names.bend as N
import ../../../Compiler/Facts/proofs/used_run.bend as R
import ../../../Compiler/Facts/proofs/used_walk.bend as Wk
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Shared/proofs/kit.bend as K
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/shelf.bend as Sh
import ../../../Solver/Core/small.bend as Sb
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../../Solver/Core/proofs/impl.bend as I
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../../Solver/Core/proofs/small_made.bend as Sm
import ../fast.bend as Fa
import ./fast_typed.bend as Ft
import ../../../Shared/proofs/split.bend as By
import ../../../Solver/Core/proofs/terms.bend as Te
import ../../../Incremental/Engine/proofs/terms.bend as Te2
import ./terms.bend as Te3

# Fast gate: unpacking Groups.of(Used.book) into FoundIn witnesses
# ================================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# A def found in some small book S that covers es
type FoundIn<-es: Defs(), -k: Name()> is Data:
  FoundIn{
    S: Defs(),
    j: Nat,
    cov: Ft.Covers(S, es),
    g: I.Good<S, j>,
    at: {Lv.Book.index(S, k) == Some{j} : Maybe<&2, Nat>}
  }

# Basic helpers on Defs.order
# ---------------------------

def order_new(ds: Defs(), +s: Nm.Trie<Bool>, h: K.Yes(Fa.Defs.order(ds, s))) -> K.Yes(F.Defs.are_new(ds, s)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, +v, _}, +rest}:
      +t4 = Fa.Term.before(v, k, s)
      +t2 = Y.Marks.put(k, s)
      -t3 = Fa.Defs.order(rest, t2)
      -t1 = Sd.Bool.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, t2))
      Gr.and.then(Bool.not(Y.Marks.has(k, s)),
        u => Sd.Bool.then(Bool.not(F.Name.is_own(k)), u => Sd.Bool.then(t4, u => t3)),
        {t1 == True{} : Bool},
        hn => h1 => Gr.and.then(Bool.not(F.Name.is_own(k)), u => Sd.Bool.then(t4, u => t3),
          {t1 == True{} : Bool},
          _ => h2 => Gr.and.then(t4, u => t3,
            {t1 == True{} : Bool},
            _ => h3 => (%Equal.sym(Bool, Bool.not(Y.Marks.has(k, s)), True{}, hn) : {Sd.Bool.then(_, u => F.Defs.are_new(rest, t2)) == True{} : Bool};
              order_new(rest, t2, h3)), h2), h1), h)

def order_no_own(ds: Defs(), +s: Nm.Trie<Bool>, +k: Name(), -d: Bk.Def, h: K.Yes(Fa.Defs.order(ds, s)), eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> K.No(F.Name.is_own(k)):
  match ds:
    case Nil{}:
      Hd.none_some(K.No(F.Name.is_own(k)), d, eg)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      +t3 = Fa.Term.before(v, j, s)
      -t2 = K.No(F.Name.is_own(k))
      -t1 = Fa.Defs.order(rest, Y.Marks.put(j, s))
      Gr.and.then(Bool.not(Y.Marks.has(j, s)),
        u => Sd.Bool.then(Bool.not(F.Name.is_own(j)), u => Sd.Bool.then(t3, u => t1)),
        t2,
        _ => h1 => Gr.and.then(Bool.not(F.Name.is_own(j)), u => Sd.Bool.then(t3, u => t1),
          t2,
          nj => h2 => Gr.and.then(t3, u => t1,
            t2,
            _ => h3 => By.bool.of(Sd.Name.is_eq(j, k), b => @eg2: {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>} -> t2, eb => eg2 => (%Nr.name.eq(j, k, eb) : K.No(F.Name.is_own(_)); K.not.t(F.Name.is_own(j), nj)), eb => eg2 => order_no_own(rest, Y.Marks.put(j, s), k, d, h3, eg2))(eg), h2), h1), h)

# Start.defs are all own (%-prefixed)
# -----------------------------------

def AllOwn(ds: Defs()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, rest}:
      K.P2(K.Yes(F.Name.is_own(k)), AllOwn(rest))

def type_ends_own(T: Bk.Term) -> AllOwn(F.Type.ends(T)):
  match T:
    case Bk.Term.All{+q, _, +C}:
      By.bool(F.Term.is_list(C), b => AllOwn(F.Ends.defs(b, q, C)), ({==}, Unit{}), ({==}, ({==}, Unit{})))
    case Bk.Term.Var{_}:
      ({==}, Unit{})
    case Bk.Term.Ref{_}:
      ({==}, Unit{})
    case Bk.Term.Ann{_, _}:
      ({==}, Unit{})
    case Bk.Term.Let{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Typ{_}:
      ({==}, Unit{})
    case Bk.Term.Min{_, _}:
      ({==}, Unit{})
    case Bk.Term.Lam{_, _}:
      ({==}, Unit{})
    case Bk.Term.App{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Sig{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Tup{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Prj{_}:
      ({==}, Unit{})
    case Bk.Term.Enu{_}:
      ({==}, Unit{})
    case Bk.Term.Lab{_}:
      ({==}, Unit{})
    case Bk.Term.Mat{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Efq{}:
      ({==}, Unit{})
    case Bk.Term.Eql{_, _, _}:
      ({==}, Unit{})
    case Bk.Term.Rfl{}:
      ({==}, Unit{})
    case Bk.Term.Rwt{_, _, _}:
      ({==}, Unit{})

def start_own(T: Bk.Term) -> AllOwn(F.Start.defs(T)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, type_ends_own(T)))))))

def links_put_skip(xs: Defs(), +ls0: Nm.Trie<F.Link>, +k: Name(), ao: AllOwn(xs), +nk: K.No(F.Name.is_own(k))) ->
  {Nm.Trie.get(F.Link, k, F.Links.put(xs, ls0)) == Nm.Trie.get(F.Link, k, ls0) : Maybe<&2, F.Link>}:
  match xs ao:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Tuple{oj, aor}:
      %links_put_skip(rest, ls0, k, aor, nk) : {Nm.Trie.get(F.Link, k, Nm.Trie.set(F.Link, j, Some{F.Link.of(Bk.Def{j, T, v, o})}, F.Links.put(rest, ls0))) == _ : Maybe<&2, F.Link>}
      Np.get.other(F.Link, k, j, Some{F.Link.of(Bk.Def{j, T, v, o})}, F.Links.put(rest, ls0), By.bool.of(Sd.Name.is_eq(k, j), b => K.No(Sd.Name.is_eq(k, j)), eb => K.ft(K.No(Sd.Name.is_eq(k, j)), (%oj : {_ == False{} : Bool}; (%Nr.name.eq(k, j, eb) : K.No(F.Name.is_own(_)); nk))), eb => eb))

def trie_of_get(ds: Defs(), +k: Name(), +d: Bk.Def, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) ->
  {Te2.get.of(k, ds) == Some{d} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      Hd.none_some({Nm.Trie.get(Bk.Def, k, Nm.Trie.empty{}) == Some{d} : Maybe<&2, Bk.Def>}, d, eg)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      +t2: Bk.Def = Bk.Def{j, T, v, o}
      -t1 = Nm.Trie.set(Bk.Def, j, Some{t2}, F.Defs.of(rest))
      By.bool.of(Sd.Name.is_eq(j, k), b => @eg2: {Ev.Book.get.if(b, t2, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>} -> {Nm.Trie.get(Bk.Def, k, t1) == Some{d} : Maybe<&2, Bk.Def>}, eb => eg2 => (+ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, t2), Some{t2}, Some{d}, eg2); %Nr.name.eq(j, k, eb) : {Nm.Trie.get(Bk.Def, _, t1) == Some{d} : Maybe<&2, Bk.Def>}; %ed : {Nm.Trie.get(Bk.Def, j, t1) == Some{_} : Maybe<&2, Bk.Def>}; Np.get.same(Bk.Def, j, Some{t2}, F.Defs.of(rest))), eb => eg2 => (%trie_of_get(rest, k, d, eg2) : {Nm.Trie.get(Bk.Def, k, t1) == _ : Maybe<&2, Bk.Def>}; Np.get.other(Bk.Def, k, j, Some{t2}, F.Defs.of(rest), Np.name.sym(j, k, eb))))(eg)

def links_get_non_own(+ds: Defs(), +T0: Bk.Term, +k: Name(), +d: Bk.Def,
  nk: K.No(F.Name.is_own(k)), eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) ->
  {F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == Some{F.Link.of(d)} : Maybe<&2, F.Link>}:
  +ls0 = F.Trie.links(F.Defs.of(ds))
  -t1 = Nm.Trie.get(F.Link, k, F.Links.put(F.Start.defs(T0), ls0))
  %trie_of_get(ds, k, d, eg) : {t1 == F.Link.may(_) : Maybe<&2, F.Link>}
  %Lk.get.links(F.Defs.of(ds), k) : {t1 == _ : Maybe<&2, F.Link>}
  links_put_skip(F.Start.defs(T0), ls0, k, start_own(T0), nk)

def term_seen_sub(t: Bk.Term, +x: Y.Seen, +M: Names(), +ht: K.Yes(N.known(t, M)), hx: K.Yes(Sd.Names.within(Y.Seen.ks(x), M))) ->
  K.Yes(Sd.Names.within(Y.Seen.ks(Y.Term.seen(t, x)), M)):
  match t:
    case Bk.Term.Ref{+k}:
      {\{True: \{Y.Seen: _ => _ => hx2 => hx2; \{}}; \{False: \{Y.Seen: ks => _ => hx2 => K.and.i(Sd.Names.has(M, k), Sd.Names.within(ks, M), ht, hx2); \{}}; \{}}} : @b2: Bool -> @x2: Y.Seen -> @hx2: K.Yes(Sd.Names.within(Y.Seen.ks(x2), M)) -> K.Yes(Sd.Names.within(Y.Seen.ks(Y.Seen.if(b2, k, x2)), M))}(Y.Seen.has(x, k), x, hx)
    case Bk.Term.Ann{+a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Let{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Typ{+a}:
      term_seen_sub(a, x, M, ht, hx)
    case Bk.Term.Min{+a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.All{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Lam{_, +a}:
      term_seen_sub(a, x, M, ht, hx)
    case Bk.Term.App{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Sig{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Tup{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Prj{+a}:
      term_seen_sub(a, x, M, ht, hx)
    case Bk.Term.Mat{_, +a, +b}:
      term_seen_sub(a, Y.Term.seen(b, x), M, K.and.l(N.known(a, M), N.known(b, M), ht), term_seen_sub(b, x, M, K.and.r(N.known(a, M), N.known(b, M), ht), hx))
    case Bk.Term.Eql{+a, +b, +c}:
      +hbc = K.and.r(N.known(a, M), Bool.and(N.known(b, M), N.known(c, M)), ht)
      term_seen_sub(a, Y.Term.seen(b, Y.Term.seen(c, x)), M, K.and.l(N.known(a, M), Bool.and(N.known(b, M), N.known(c, M)), ht),
        term_seen_sub(b, Y.Term.seen(c, x), M, K.and.l(N.known(b, M), N.known(c, M), hbc), term_seen_sub(c, x, M, K.and.r(N.known(b, M), N.known(c, M), hbc), hx)))
    case Bk.Term.Rwt{+a, +b, +c}:
      +hbc = K.and.r(N.known(a, M), Bool.and(N.known(b, M), N.known(c, M)), ht)
      term_seen_sub(a, Y.Term.seen(b, Y.Term.seen(c, x)), M, K.and.l(N.known(a, M), Bool.and(N.known(b, M), N.known(c, M)), ht),
        term_seen_sub(b, Y.Term.seen(c, x), M, K.and.l(N.known(b, M), N.known(c, M), hbc), term_seen_sub(c, x, M, K.and.r(N.known(b, M), N.known(c, M), hbc), hx)))
    case Bk.Term.Var{_}:
      hx
    case Bk.Term.Enu{_}:
      hx
    case Bk.Term.Lab{_}:
      hx
    case Bk.Term.Efq{}:
      hx
    case Bk.Term.Rfl{}:
      hx

def join_sub(a: Names(), +b: Names(), +M: Names(), +ha: K.Yes(Sd.Names.within(a, M)), hb: K.Yes(Sd.Names.within(b, M))) -> K.Yes(Sd.Names.within(F.Names.join(a, b), M)):
  match a:
    case Nil{}:
      hb
    case Con{+k, +r}:
      K.and.i(Sd.Names.has(M, k), Sd.Names.within(F.Names.join(r, b), M), K.and.l(Sd.Names.has(M, k), Sd.Names.within(r, M), ha), join_sub(r, b, M, K.and.r(Sd.Names.has(M, k), Sd.Names.within(r, M), ha), hb))

# Lookup a name of out in Wholes(out, ds, M)
type InOut<-ds: Defs(), -M: Names(), -k: Name()> is Data:
  InOut{T: Bk.Term, v: Bk.Term, o: Bool, g: Wk.Gives(ds, k, Bk.Def{k, T, v, o}), w: K.Yes(R.defs(Some{Bk.Def{k, T, v, o}}, M))}

def in_out(out: Defs(), +ds: Defs(), +M: Names(), +k: Name(), whs: Wk.Wholes(out, ds, M), h: K.Yes(Sd.Names.has(Wk.names(out), k))) -> InOut<ds, M, k>:
  match out whs:
    case Nil{} _:
      K.ff(InOut<ds, M, k>, h)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Tuple{wh, whr}:
      {\{True: eb2 => \{Tuple: g => w => h2 => (+eq = Nr.name.eq(j, k, eb2); InOut{T, v, o, (%eq : Wk.Gives(ds, _, Bk.Def{_, T, v, o}); g), (%eq : K.Yes(R.defs(Some{Bk.Def{_, T, v, o}}, M)); w)}); \{}}; \{False: eb2 => wh2 => h2 => in_out(rest, ds, M, k, whr, h2); \{}}} : @b2: Bool -> @eb2: {Sd.Name.is_eq(j, k) == b2 : Bool} -> @wh2: Wk.Whole(ds, Bk.Def{j, T, v, o}, M) -> @h2: K.Yes(Bool.or(b2, Sd.Names.has(Wk.names(rest), k))) -> InOut<ds, M, k>}(Sd.Name.is_eq(j, k), {==}, wh, h)

def Need.ks(x: F.Need) -> Names():
  match x:
    case F.Need{ks, _, _}:
      ks

def Next.sub(nx: F.Next, +M: Names()) -> Data:
  match nx:
    case F.Next{x, ks}:
      K.P2(K.Yes(Sd.Names.within(Need.ks(x), M)), K.Yes(Sd.Names.within(ks, M)))

def need_step_in(+ds: Defs(), +T0: Bk.Term, +out: Defs(), +k: Name(), io: InOut<ds, Wk.names(out), k>, +old: Bool, +r: F.Rule, +ks: Names(), +x: F.Need,
  +ho: K.Yes(Te3.order.empty(ds)),
  +hk: K.Yes(Sd.Names.has(Wk.names(out), k)), +hks: K.Yes(Sd.Names.within(ks, Wk.names(out))), hx: K.Yes(Sd.Names.within(Need.ks(x), Wk.names(out)))) ->
  Next.sub(F.Need.look(old, F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))), k, r, ks, x), Wk.names(out)):
  match io:
    case InOut{+T, +v, +o, g, +w}:
      +t2: Bk.Def = Bk.Def{k, T, v, o}
      +t1 = Y.Seen.ks(Y.Term.seen(v, Y.Term.seen(T, F.Seen.none())))
      +eg = Wk.gives.book(ds, k, t2, g)
      +el = links_get_non_own(ds, T0, k, t2, order_no_own(ds, Nm.Trie.empty{}, k, t2, ho, eg), eg)
      %Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))), Some{F.Link.of(t2)}, el) :
        Next.sub(F.Need.look(old, _, k, r, ks, x), Wk.names(out))
      {\{True: \{F.Need: _ => _ => _ => hx3 => (hx3, hks); \{}}; \{False: \{F.Need: js => real => seen => hx3 => (+hT = K.and.l(N.known(T, Wk.names(out)), N.known(v, Wk.names(out)), w); +hv = K.and.r(N.known(T, Wk.names(out)), N.known(v, Wk.names(out)), w); {\{True: \{F.Need: js2 => _ => _ => hx2 => (K.and.i(Sd.Names.has(Wk.names(out), k), Sd.Names.within(js2, Wk.names(out)), hk, hx2), join_sub(t1, ks, Wk.names(out), term_seen_sub(v, Y.Term.seen(T, F.Seen.none()), Wk.names(out), hv, term_seen_sub(T, F.Seen.none(), Wk.names(out), hT, {==})), hks)); \{}}; \{False: \{F.Need: js2 => _ => _ => hx2 => (K.and.i(Sd.Names.has(Wk.names(out), k), Sd.Names.within(js2, Wk.names(out)), hk, hx2), join_sub(Y.Term.refs(T), ks, Wk.names(out), term_seen_sub(T, Y.Seen{Nil{}, Nm.Trie.empty{}}, Wk.names(out), hT, {==}), hks)); \{}}; \{}}} : @b2: Bool -> @x2: F.Need -> @hx2: K.Yes(Sd.Names.within(Need.ks(x2), Wk.names(out))) -> Next.sub(F.Need.put(b2, Y.Term.refs(T), t1, k, ks, x2), Wk.names(out))}(F.Rule.is_open(r, F.Type.is_last(T), Y.Seen.ks(F.Term.labels(v, F.Seen.none())), k), F.Need{js, real, Y.Marks.put(k, seen)}, hx3)); \{}}; \{}}} : @old2: Bool -> @x3: F.Need -> @hx3: K.Yes(Sd.Names.within(Need.ks(x3), Wk.names(out))) -> Next.sub(F.Need.look(old2, Some{F.Link.of(t2)}, k, r, ks, x3), Wk.names(out))}(old, x, hx)

def need_go_sub(n: Nat, l: F.Next, +r: F.Rule, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  hs: Next.sub(l, Wk.names(out))) ->
  K.Yes(Sd.Names.within(Need.ks(F.Need.go(n, l, r, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))))), Wk.names(out))):
  match n l hs:
    case _ F.Next{_, Nil{}} Tuple{hx, _}:
      hx
    case 0n F.Next{_, Con{_, _}} Tuple{hx, _}:
      hx
    case 1n+m F.Next{+x, Con{+k, +ks}} Tuple{hx, +hks}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +hk = K.and.l(Sd.Names.has(Wk.names(out), k), Sd.Names.within(ks, Wk.names(out)), hks)
      +hkr = K.and.r(Sd.Names.has(Wk.names(out), k), Sd.Names.within(ks, Wk.names(out)), hks)
      need_go_sub(m, F.Need.look(F.Need.has(x, k), F.Links.get(k, ls), k, r, ks, x), r, ds, T0, out, ho, wh,
        need_step_in(ds, T0, out, k, in_out(out, ds, Wk.names(out), k, wh, hk), F.Need.has(x, k), r, ks, x, ho, hk, hkr, hx))

def need_sealed_ks(b: Bool, need: F.Need, +ls: F.Links) -> {Need.ks(F.Need.sealed(b, need, ls)) == Need.ks(need) : Names()}:
  match b need:
    case True{} _:
      {==}
    case False{} F.Need{_, _, _}:
      {==}

def need_group_sub(+js: Names(), +w: F.Width, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  hjs: K.Yes(Sd.Names.within(js, Wk.names(out)))) ->
  K.Yes(Sd.Names.within(Need.ks(F.Need.group(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), w)), Wk.names(out))):
  +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
  %Equal.sym(Names(), Need.ks(F.Need.sealed(F.Names.are_sealed(js, ls), F.Need.of(js, ls, w), ls)), Need.ks(F.Need.of(js, ls, w)), need_sealed_ks(F.Names.are_sealed(js, ls), F.Need.of(js, ls, w), ls)) :
    K.Yes(Sd.Names.within(_, Wk.names(out)))
  need_go_sub(F.Links.room(ls), F.Next{F.Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js},
    F.Rule{Sb.Names.all(js, F.Links.types(js, ls, F.Width.near(w, js, ls))), F.Links.labels(js, ls), w}, ds, T0, out, ho, wh, ({==}, hjs))

# Building Ft.Covers(As.Kept(used, ks, real), es)
# -----------------------------------------------

def has_same(ks: Names(), +k: Name()) -> {Th.Names.has(ks, k) == Sd.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), Th.Names.has(r, k), Sd.Names.has(r, k), has_same(r, k))

def used_def_in_ds_go(+ds: Defs(), +T0: Bk.Term, +out: Defs(), +k: Name(), io: InOut<ds, Wk.names(out), k>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  wh: Wk.Wholes(out, ds, Wk.names(out)), hk: K.Yes(Sd.Names.has(Wk.names(out), k)),
  eu: {Ev.Book.get(F.Used.book(T0, out), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}:
  match io:
    case InOut{+T2, +v2, +o2, +g, _}:
      +eh = Wk.hit(out, F.Start.defs(T0), ds, Wk.names(out), k, Bk.Def{k, T2, v2, o2}, wh, g, hk)
      +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, Bk.Def{k, T, v, o}), Some{Bk.Def{k, T2, v2, o2}}, Some{Bk.Def{k, T, v, o}},
        (%eh : {_ == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}; eu))
      %ed : {Ev.Book.get(ds, k) == Some{_} : Maybe<Bk.Def>}
      Wk.gives.book(ds, k, Bk.Def{k, T2, v2, o2}, g)

def idx_get(ds: Defs(), p: Nat, +k: Name(), +d: Bk.Def, g: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, fi: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}) ->
  {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match ds p:
    case Nil{} +p:
      K.none.some(Bk.Def, {None{} == Some{d} : Maybe<Bk.Def>}, d, g)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, {\{True: _ => h2 => {==}; \{False: \{None: h2 => K.none.some(Nat, K.Yes(False{}), 0n, h2); \{Some: i => h2 => K.ff(K.Yes(False{}), (%h2 : {Fs.is_later(Some{1n+i}) == Fs.is_later(_) : Bool}; {==})); \{}}}; \{}}} : @b2: Bool -> @m2: Maybe<&2, Nat> -> @h2: {Lv.Book.index.if(b2, m2) == Some{0n} : Maybe<&2, Nat>} -> K.Yes(b2)}(Sd.Name.is_eq(j, k), Lv.Book.index(rest, k), fi)) : {Ev.Book.get.if(_, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}
      %K.some.inj(Bk.Def, Bk.Def{j, T, v, o}, d, g) : {Some{Bk.Def{j, T, v, o}} == Some{_} : Maybe<Bk.Def>}
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} 1n++q:
      By.bool.of(Sd.Name.is_eq(j, k), b => @fi2: {Lv.Book.index.if(b, Lv.Book.index(rest, k)) == Some{1n+q} : Maybe<&2, Nat>} -> {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}, eb => fi2 => K.ft({Some{Bk.Def{j, T, v, o}} == Some{d} : Maybe<Bk.Def>}, Fs.index_head(True{}, Lv.Book.index(rest, k), q, fi2)), eb => fi2 => idx_get(rest, q, k, d, g, Fs.index_tail(False{}, Lv.Book.index(rest, k), q, fi2)))(fi)

# Ev.Book.get across La.Defs.Resealed
type ResGot<-es: Defs(), -k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool> is Data:
  ResGot{w: Bk.Term, eg: {Ev.Book.get(es, k) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}, bk: La.Body.Kept(o, v, w)}

def res_get(ds: Defs(), es: Defs(), r: La.Defs.Resealed(ds, es), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  eg: {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) -> ResGot<es, k, T, v, o>:
  match ds es r:
    case Nil{} Nil{} _:
      Hd.none_some(ResGot<ds, k, T, v, o>, Bk.Def{k, T, v, o}, eg)
    case Nil{} Con{_, _} r:
      Empty.absurd(ResGot<es, k, T, v, o>, r)
    case Con{_, _} Nil{} r:
      Empty.absurd(ResGot<es, k, T, v, o>, r)
    case Con{Bk.Def{+j, +T1, +v1, +o1}, +rest} Con{Bk.Def{_, +T2, +w1, +o2}, +more} Tuple{ej, Tuple{eT, Tuple{eo, Tuple{bk, r2}}}}:
      -t3: Bk.Def = Bk.Def{k, T, v, o}
      -t2: Bk.Def = Bk.Def{j, T1, w1, o1}
      -t1: Bk.Def = Bk.Def{j, T1, v1, o1}
      %ej : ResGot<Con{Bk.Def{_, T2, w1, o2}, more}, k, T, v, o>
      %eT : ResGot<Con{Bk.Def{j, _, w1, o2}, more}, k, T, v, o>
      %eo : ResGot<Con{Bk.Def{j, T1, w1, _}, more}, k, T, v, o>
      By.bool.of(Sd.Name.is_eq(j, k), b => @eg2: {Ev.Book.get.if(b, t1, Ev.Book.get(rest, k)) == Some{t3} : Maybe<Bk.Def>} -> ResGot<Con{t2, more}, k, T, v, o>, eb => eg2 => (+ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, t1), Some{t1}, Some{t3}, eg2); +ek = Equal.cong(Bk.Def, Name(), x => Hd.Def.name(x), t1, t3, ed); +eT2 = Equal.cong(Bk.Def, Bk.Term, x => Hd.Def.type(x), t1, t3, ed); +ev = Equal.cong(Bk.Def, Bk.Term, x => Hd.Def.body(x), t1, t3, ed); +eo2 = Equal.cong(Bk.Def, Bool, x => {\{Bk.Def: _ => _ => _ => o3 => o3; \{}} : @d2: Bk.Def -> Bool}(x), t1, t3, ed); ResGot{w1, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Ev.Book.get.if(_, t2, Ev.Book.get(more, k)) == Some{Bk.Def{k, T, w1, o}} : Maybe<Bk.Def>}; %ek : {Some{t2} == Some{Bk.Def{_, T, w1, o}} : Maybe<Bk.Def>}; %eT2 : {Some{t2} == Some{Bk.Def{j, _, w1, o}} : Maybe<Bk.Def>}; %eo2 : {Some{t2} == Some{Bk.Def{j, T1, w1, _}} : Maybe<Bk.Def>}; {==}), (%eo2 : La.Body.Kept(_, v, w1); %ev : La.Body.Kept(o1, _, w1); bk)}), eb => eg2 => {\{ResGot: w => eg22 => bk2 => ResGot{w, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Ev.Book.get.if(_, t2, Ev.Book.get(more, k)) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}; eg22), bk2}; \{}} : @rg2: ResGot<more, k, T, v, o> -> ResGot<Con{t2, more}, k, T, v, o>}(res_get(rest, more, r2, k, T, v, o, eg2)))(eg)

def cover_one_seal_go(b: Bool, o: Bool, -plain: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +w: Bk.Term, +es: Defs(),
  eg: {Ev.Book.get(es, k) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}, bk: La.Body.Kept(o, v, w),
  ho: K.Yes(o) -> K.Yes(b)) ->
  Hd.Got<es, k, k, T, Hd.Def.body(Sl.Def.headed(b, plain, k, T, v, o))>:
  match b o:
    case True{} _:
      Hd.Got{w, o, eg, {==}, Hd.BodyOf.head{{==}}}
    case False{} False{}:
      Hd.Got{w, b, eg, {==}, Hd.BodyOf.same{bk}}
    case False{} True{}:
      K.ff(Hd.Got<es, k, k, T, v>, ho({==}))

# Mode for building Ft.Covers(As.Kept(used, ks, real), es)
type Mode<-ds: Defs(), -es: Defs(), -T0: Bk.Term, -ks: Names(), -real: Nm.Trie<Bool>> is Data:
  Mode.same{e: {es == ds : Defs()}}
  Mode.seals{r: La.Defs.Resealed(ds, es), real0: Nm.Trie<Bool>, er: {real == F.Marks.sealed(ks, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), real0) : Nm.Trie<Bool>}}

def covers_go(rest: Defs(), +p: Nat, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +ks: Names(), +real: Nm.Trie<Bool>, +plain: Bool,
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +hsub: K.Yes(Sd.Names.within(ks, Wk.names(out))),
  +ep: {Lp.drop(p, F.Used.book(T0, out)) == rest : Defs()}, +m: Mode<ds, es, T0, ks, real>) ->
  Ft.Covers(Sb.Defs.small(D.Defs.keep(rest, ks), real, plain), es):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +t}:
      +t4 = Y.Marks.has(k, real)
      +t3: Bk.Def = Bk.Def{k, T, v, o}
      -t2 = Hd.Def.body(Sl.Def.headed(Bool.not(t4), plain, k, T, v, o))
      +u = F.Used.book(T0, out)
      +z = Gr.get.drop(p, u, t3, t, ep)
      +gd = K.p2.fst({List.get(&2, Bk.Def, u, p) == Some{t3} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, u) == t : Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, u, p) == Some{t3} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, u) == t : Defs()}, z)
      +t1 = covers_go(t, 1n+p, ds, es, T0, out, ks, real, plain, ho, wh, hn, hsub, et, m)
      +eu = idx_get(u, p, k, t3, gd, Gr.distinct(u, hn)(p, t3, gd))
      By.bool.of(Th.Names.has(ks, k), b => Ft.Covers(Sb.Defs.small(Te.if.Def(b, k, T, v, o, t, ks), real, plain), es), +eb => (+hk = N.sub.at(ks, Wk.names(out), k, hsub, (%has_same(ks, k) : K.Yes(_); eb)); +eg = used_def_in_ds_go(ds, T0, out, k, in_out(out, ds, Wk.names(out), k, wh, hk), T, v, o, wh, hk, eu); By.bool(Bool.not(t4), b2 => @g: Hd.Got<es, k, k, T, Hd.Def.body(Sl.Def.headed(b2, plain, k, T, v, o))> -> Ft.Covers(Con{Sl.Def.headed(b2, plain, k, T, v, o), Sb.Defs.small(D.Defs.keep(t, ks), real, plain)}, es), g => (g, t1), g => (g, t1))({\{Mode.same: e => (%Equal.sym(Defs(), es, ds, e) : Hd.Got<_, k, k, T, t2>; By.bool(Bool.not(t4), b3 => Hd.Got<ds, k, k, T, Hd.Def.body(Sl.Def.headed(b3, plain, k, T, v, o))>, Hd.Got{v, o, eg, {==}, Hd.BodyOf.head{{==}}}, Hd.Got{v, o, eg, {==}, Hd.BodyOf.same{{==}}})); \{Mode.seals: r => +real0 => er => (+ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))); {\{ResGot: w => eg2 => bk => cover_one_seal_go(Bool.not(t4), o, plain, k, T, v, w, es, eg2, bk, eo => (%Equal.sym(Nm.Trie<Bool>, real, F.Marks.sealed(ks, ls, real0), er) : K.Yes(Bool.not(Y.Marks.has(k, _))); %Equal.sym(Bool, Y.Marks.has(k, F.Marks.sealed(ks, ls, real0)), False{}, Fs.gone(ks, ls, k, real0, (%Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, ls), Some{F.Link.of(t3)}, links_get_non_own(ds, T0, k, t3, order_no_own(ds, Nm.Trie.empty{}, k, t3, ho, eg), eg)) : K.Yes(F.Link.is_sealed(_)); eo), eb)) : K.Yes(Bool.not(_)); {==})); \{}} : @rg2: ResGot<es, k, T, v, o> -> Hd.Got<es, k, k, T, t2>}(res_get(ds, es, r, k, T, v, o, eg))); \{}}} : @m2: Mode<ds, es, T0, ks, real> -> Hd.Got<es, k, k, T, t2>}(m))), eb => t1)

def covers_kept(+ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +ks: Names(), +real: Nm.Trie<Bool>,
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +hsub: K.Yes(Sd.Names.within(ks, Wk.names(out))),
  m: Mode<ds, es, T0, ks, real>) -> Ft.Covers(As.Kept(F.Used.book(T0, out), ks, real), es):
  +u = F.Used.book(T0, out)
  covers_go(u, 0n, ds, es, T0, out, ks, real, Sb.Defs.is_open(D.Defs.keep(u, ks), real), ho, wh, hn, hsub, {==}, m)

# From Placed to AllFound
# -----------------------

def AllFound(js: Names(), +es: Defs()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{k, r}:
      K.P2(FoundIn<es, k>, AllFound(r, es))

def placed_found(js: Names(), +S: Defs(), +es: Defs(), +cov: Ft.Covers(S, es), p: As.Placed(js, S)) -> AllFound(js, es):
  match js:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      (x, p) = p
      (+i, x) = x
      (f, at) = x
      (FoundIn{S, i, cov, Lp.found_fact(S, i, f), at}, placed_found(r, S, es, cov, p))

def widths_found_same(ws: List<&2, F.Width>, +js: Names(), +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(), +x: Sh.Shelf, +ls: F.Links,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +els: {ls == F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))) : F.Links},
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +hjs: K.Yes(Sd.Names.within(js, Wk.names(out))),
  h: K.Yes(F.Widths.are_found(ws, k, x, js, ls))) -> AllFound(js, ds):
  match ws:
    case Nil{}:
      K.ff(AllFound(js, ds), h)
    case Con{+w, +rest}:
      +n = F.Need.group(js, ls, w)
      Gr.or.else(F.Need.is_found(k, x, js, n),
        u => F.Widths.are_found(rest, k, x, js, ls), AllFound(js, ds),
        y => {\{F.Need: +ks => +real => _ => hsub2 => h2 => (+u2 = F.Used.book(T0, out); +S = As.Kept(u2, ks, real); +h1 = {(%ex : K.Yes(F.Small.is_found(k, js, Sb.Small.book(ks, real, _))); h2) : K.Yes(F.Small.is_found(k, js, Sb.Small.book(ks, real, F.Defs.shelf(u2))))}; placed_found(js, S, ds, covers_kept(ds, ds, T0, out, ks, real, ho, wh, hn, hsub2, Mode.same{{==}}), As.asked(F.Defs.at(S, js, 0n), k, S, js, {==}, (%Sm.book_is(u2, ks, real) : K.Yes(F.Small.is_found(k, js, _)); h1)))); \{}} : @need2: F.Need -> @hsub2: K.Yes(Sd.Names.within(Need.ks(need2), Wk.names(out))) -> @h2: K.Yes(F.Need.is_found(k, x, js, need2)) -> AllFound(js, ds)}(n, (%Equal.sym(F.Links, ls, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), els) : K.Yes(Sd.Names.within(Need.ks(F.Need.group(js, _, w)), Wk.names(out))); need_group_sub(js, w, ds, T0, out, ho, wh, hjs)), y),
        z => widths_found_same(rest, js, k, ds, T0, out, x, ls, ex, els, ho, wh, hn, hjs, z), h)

def widths_found_seal(ws: List<&2, F.Width>, +js: Names(), +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +x: Sh.Shelf, +ls: F.Links,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +els: {ls == F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))) : F.Links},
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +r: La.Defs.Resealed(ds, es),
  +hjs: K.Yes(Sd.Names.within(js, Wk.names(out))),
  +ns: K.No(F.Names.are_sealed(js, ls)),
  h: K.Yes(F.Widths.are_found(ws, k, x, js, ls))) -> AllFound(js, es):
  match ws:
    case Nil{}:
      K.ff(AllFound(js, es), h)
    case Con{+w, +rest}:
      +n0 = F.Need.of(js, ls, w)
      +n = F.Need.group(js, ls, w)
      Gr.or.else(F.Need.is_found(k, x, js, n),
        u => F.Widths.are_found(rest, k, x, js, ls), AllFound(js, es),
        y => {\{F.Need: +ks => +real0 => _ => hsub2 => h2 => (+rl = F.Marks.sealed(ks, ls, real0); +u2 = F.Used.book(T0, out); +S = As.Kept(u2, ks, rl); +h1 = {(%ex : K.Yes(F.Small.is_found(k, js, Sb.Small.book(ks, rl, _))); h2) : K.Yes(F.Small.is_found(k, js, Sb.Small.book(ks, rl, F.Defs.shelf(u2))))}; placed_found(js, S, es, covers_kept(ds, es, T0, out, ks, rl, ho, wh, hn, hsub2, Mode.seals{r, real0, (%els : {F.Marks.sealed(ks, ls, real0) == F.Marks.sealed(ks, _, real0) : Nm.Trie<Bool>}; {==})}), As.asked(F.Defs.at(S, js, 0n), k, S, js, {==}, (%Sm.book_is(u2, ks, rl) : K.Yes(F.Small.is_found(k, js, _)); h1)))); \{}} : @need02: F.Need -> @hsub2: K.Yes(Sd.Names.within(Need.ks(need02), Wk.names(out))) -> @h2: K.Yes(F.Need.is_found(k, x, js, F.Need.sealed(False{}, need02, ls))) -> AllFound(js, es)}(n0, (%need_sealed_ks(F.Names.are_sealed(js, ls), n0, ls) : K.Yes(Sd.Names.within(_, Wk.names(out))); %Equal.sym(F.Links, ls, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), els) : K.Yes(Sd.Names.within(Need.ks(F.Need.group(js, _, w)), Wk.names(out))); need_group_sub(js, w, ds, T0, out, ho, wh, hjs)), (%ns : K.Yes(F.Need.is_found(k, x, js, F.Need.sealed(_, n0, ls))); y)),
        z => widths_found_seal(rest, js, k, ds, es, T0, out, x, ls, ex, els, ho, wh, hn, r, hjs, ns, z), h)

# Homogeneity of Groups.of(used)
# ------------------------------

def Entry(own: Bool, +k: Name(), +o: Bool, +ds: Defs(), +M: Names()) -> Data:
  match own:
    case True{}:
      Unit
    case False{}:
      K.P2(K.Yes(Sd.Names.has(M, k)), Sigma<&2, &2, Bk.Term, T => Sigma<&2, &2, Bk.Term, v => {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}>>)

def SameFlags(js: Names(), +ds: Defs(), +own: Bool, +o0: Bool, +M: Names()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+k, r}:
      K.P2(K.P2({F.Name.is_own(k) == own : Bool}, Entry(own, k, o0, ds, M)), SameFlags(r, ds, own, o0, M))

def GroupHomo(js: Names(), +ds: Defs(), +M: Names()) -> Data:
  match js:
    case Nil{}:
      Empty
    case Con{+k, +r}:
      Sigma<&2, &2, Bool, own => Sigma<&2, &2, Bool, o0 => SameFlags(js, ds, own, o0, M)>>

def GroupsHomo(gs: List<&2, F.Group>, +ds: Defs(), +M: Names()) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{F.Group{_, js}, rest}:
      K.P2(GroupHomo(js, ds, M), GroupsHomo(rest, ds, M))

def HeadFlag(xs: Defs(), gs: List<&2, F.Group>, +ds: Defs(), +M: Names()) -> Data:
  match xs gs:
    case Nil{} Nil{}:
      Unit
    case Con{Bk.Def{+k, _, _, +o}, _} Con{F.Group{_, js}, _}:
      SameFlags(js, ds, F.Name.is_own(k), o, M)
    case _ _:
      Empty

def DefsOK(xs: Defs(), +ds: Defs(), +M: Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, _, _, +o}, rest}:
      K.P2(Entry(F.Name.is_own(k), k, o, ds, M), DefsOK(rest, ds, M))

def groups_step_homo(rest: Defs(), gs: List<&2, F.Group>, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: Defs(), +M: Names(),
  +ek: Entry(F.Name.is_own(k), k, o, ds, M), p: K.P2(GroupsHomo(gs, ds, M), HeadFlag(rest, gs, ds, M))) ->
  K.P2(GroupsHomo(F.Groups.put(Te3.or.turn(k, rest, o), k, gs), ds, M),
       HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, F.Groups.put(Te3.or.turn(k, rest, o), k, gs), ds, M)):
  match rest gs p:
    case Nil{} Nil{} _:
      (((F.Name.is_own(k), (o, (({==}, ek), Unit{}))), Unit{}), (({==}, ek), Unit{}))
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +r} Con{F.Group{+n, +js}, +grest} Tuple{gh, hf}:
      +t6 = F.Name.is_own(k1)
      +t5 = F.Name.ends(k)
      +t4: Bk.Def = Bk.Def{k1, T1, v1, o1}
      +t3 = F.Name.is_own(k)
      +t2 = F.Defs.turn(Con{t4, r}, o)
      +t1 = F.Defs.own_turn(Con{t4, r}, t3)
      +e = Te3.or.turn(k, rest, o)
      {\{True: eb3 => gh2 => (((t3, (o, (({==}, ek), Unit{}))), gh2), (({==}, ek), Unit{})); \{False: eb3 => \{Tuple: _ => gr => (+z1 = K.or.false(Bool.or(t5, Bool.or(t2, t1)), U32.is_ge(n, F.Group.most()), eb3); +z2 = K.or.false(t5, Bool.or(t2, t1), K.p2.fst(K.No(Bool.or(t5, Bool.or(t2, t1))), K.No(U32.is_ge(n, F.Group.most())), z1)); +z3 = K.or.false(t2, t1, K.p2.snd(K.No(t5), K.No(Bool.or(t2, t1)), z2)); +eo = {\{True: \{True: h2 => {==}; \{False: h2 => K.ft(K.No(True{}), h2); \{}}}; \{False: \{False: h2 => {==}; \{True: h2 => K.ft(K.Yes(False{}), h2); \{}}}; \{}}} : @o2: Bool -> @p2: Bool -> @h2: K.No(F.Defs.turn(Con{Bk.Def{k1, T1, v1, p2}, r}, o2)) -> {o2 == p2 : Bool}}(o, o1, K.p2.fst(K.No(t2), K.No(t1), z3)); +ew = {\{True: \{True: eb2 => h3 => {==}; \{False: eb2 => h3 => K.ft(K.No(True{}), (%eb2 : K.No(Bool.not(_)); h3)); \{}}}; \{False: \{False: eb2 => h3 => {==}; \{True: eb2 => h3 => K.ft(K.Yes(False{}), (%eb2 : K.No(_); h3)); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @eb2: {t6 == b2 : Bool} -> @h3: K.No(F.Defs.own_turn(Con{t4, r}, a2)) -> {a2 == b2 : Bool}}(t3, t6, {==}, K.p2.snd(K.No(t2), K.No(t1), z3)); +sf = {((({==}, ek), (%Equal.sym(Bool, t3, t6, ew) : SameFlags(js, ds, _, o, M); %Equal.sym(Bool, o, o1, eo) : SameFlags(js, ds, t6, _, M); hf))) : SameFlags(Con{k, js}, ds, t3, o, M)}; (((t3, (o, sf)), gr), sf)); \{}}; \{}}} : @ends2: Bool -> @+eb3: {Bool.or(Bool.or(t5, Bool.or(t2, t1)), U32.is_ge(n, F.Group.most())) == ends2 : Bool} -> @gh3: GroupsHomo(Con{F.Group{n, js}, grest}, ds, M) -> K.P2(GroupsHomo(F.Groups.new(ends2, k, n, js, grest), ds, M), HeadFlag(Con{Bk.Def{k, T, v, o}, Con{t4, r}}, F.Groups.new(ends2, k, n, js, grest), ds, M))}(Bool.or(e, U32.is_ge(n, F.Group.most())), {==}, gh)
    case Nil{} Con{_, _} Tuple{_, hf}:
      -t7 = F.Groups.put(Te3.or.turn(k, rest, o), k, gs)
      Empty.absurd(K.P2(GroupsHomo(t7, ds, M),
        HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, t7, ds, M)), hf)
    case Con{_, _} Nil{} Tuple{_, hf}:
      -t8 = F.Groups.put(Te3.or.turn(k, rest, o), k, gs)
      Empty.absurd(K.P2(GroupsHomo(t8, ds, M),
        HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, t8, ds, M)), hf)

def groups_of_homo(xs: Defs(), +ds: Defs(), +M: Names(), ok: DefsOK(xs, ds, M)) -> K.P2(GroupsHomo(F.Groups.of(xs), ds, M), HeadFlag(xs, F.Groups.of(xs), ds, M)):
  match xs ok:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{ek, okr}:
      groups_step_homo(rest, F.Groups.of(rest), k, T, v, o, ds, M, ek, groups_of_homo(rest, ds, M, okr))

# DefsOK(F.Used.book(T0, out), ds, Wk.names(out))
def own_defs_ok(xs: Defs(), +ds: Defs(), +M: Names(), ao: AllOwn(xs)) -> DefsOK(xs, ds, M):
  match xs ao:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, _, _, +o}, +rest} Tuple{ok, aor}:
      ((%Equal.sym(Bool, F.Name.is_own(k), True{}, ok) : Entry(_, k, o, ds, M); Unit{}), own_defs_ok(rest, ds, M, aor))

def out_defs_ok(rs: Defs(), +xs: Defs(), +ds: Defs(), +M: Names(),
  +ho: K.Yes(Te3.order.empty(ds)),
  wh: Wk.Wholes(rs, ds, M), +hsub: K.Yes(Sd.Names.within(Wk.names(rs), M)), xok: DefsOK(xs, ds, M)) -> DefsOK(F.Defs.back(rs, xs), ds, M):
  match rs wh:
    case Nil{} _:
      xok
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{Tuple{g, _}, whr}:
      +eg = Wk.gives.book(ds, k, Bk.Def{k, T, v, o}, g)
      +nk = order_no_own(ds, Nm.Trie.empty{}, k, Bk.Def{k, T, v, o}, ho, eg)
      +hk = K.and.l(Sd.Names.has(M, k), Sd.Names.within(Wk.names(rest), M), hsub)
      +hr = K.and.r(Sd.Names.has(M, k), Sd.Names.within(Wk.names(rest), M), hsub)
      +ek = {(%Equal.sym(Bool, F.Name.is_own(k), False{}, nk) : Entry(_, k, o, ds, M); (hk, (T, (v, eg)))) : Entry(F.Name.is_own(k), k, o, ds, M)}
      out_defs_ok(rest, Con{Bk.Def{k, T, v, o}, xs}, ds, M, ho, whr, hr, (ek, xok))

def used_defs_ok(+ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), wh: Wk.Wholes(out, ds, Wk.names(out))) ->
  DefsOK(F.Used.book(T0, out), ds, Wk.names(out)):
  out_defs_ok(out, F.Start.defs(T0), ds, Wk.names(out), ho, wh, N.sub.refl(Wk.names(out)), own_defs_ok(F.Start.defs(T0), ds, Wk.names(out), start_own(T0)))

# Collecting FoundIn across Groups.of(used)
# -----------------------------------------

def HasGood(own: Bool, k: Name(), ds: Defs()) -> Data:
  match own:
    case True{}:
      Unit
    case False{}:
      FoundIn<ds, k>

def AllGood(ks: Names(), +ds: Defs()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, r}:
      K.P2(HasGood(F.Name.is_own(k), k, ds), AllGood(r, ds))

def all_good_join(js: Names(), +ks: Names(), +ds: Defs(), a: AllGood(js, ds), b: AllGood(ks, ds)) -> AllGood(List.append(&2, Name(), js, ks), ds):
  match js:
    case Nil{}:
      b
    case Con{_, r}:
      (x, a) = a
      (x, all_good_join(r, ks, ds, a, b))

def same_flags_sub(js: Names(), +ds: Defs(), +o0: Bool, +M: Names(), sf: SameFlags(js, ds, False{}, o0, M)) -> K.Yes(Sd.Names.within(js, M)):
  match js sf:
    case Nil{} _:
      {==}
    case Con{+k, +r} Tuple{Tuple{_, Tuple{hk, _}}, sfr}:
      K.and.i(Sd.Names.has(M, k), Sd.Names.within(r, M), hk, same_flags_sub(r, ds, o0, M, sfr))

def own_all_good(js: Names(), +ds: Defs(), +o0: Bool, +M: Names(), sf: SameFlags(js, ds, True{}, o0, M)) -> AllGood(js, ds):
  match js sf:
    case Nil{} _:
      Unit{}
    case Con{+k, +r} Tuple{Tuple{eo, _}, sfr}:
      ((%Equal.sym(Bool, F.Name.is_own(k), True{}, eo) : HasGood(_, k, ds); Unit{}), own_all_good(r, ds, o0, M, sfr))

def non_own_all_good(js: Names(), +ds: Defs(), +o0: Bool, +M: Names(), sf: SameFlags(js, ds, False{}, o0, M), af: AllFound(js, ds)) -> AllGood(js, ds):
  match js sf af:
    case Nil{} _ _:
      Unit{}
    case Con{+k, +r} Tuple{Tuple{eo, _}, sfr} Tuple{fi, afr}:
      ((%Equal.sym(Bool, F.Name.is_own(k), False{}, eo) : HasGood(_, k, ds); fi), non_own_all_good(r, ds, o0, M, sfr, afr))

def groups_all_good(gs: List<&2, F.Group>, +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})),
  gh: GroupsHomo(gs, ds, Wk.names(out)),
  h: K.Yes(F.Groups.are_found(k, gs, F.Defs.shelf(F.Used.book(T0, out)), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))))) -> AllGood(Gr.Named(gs), ds):
  match gs gh:
    case Nil{} _:
      Unit{}
    case Con{F.Group{_, Nil{}}, _} Tuple{gh1, _}:
      Empty.absurd(AllGood(Gr.Named(gs), ds), gh1)
    case Con{F.Group{_, Con{+j0, +jr}}, +rest} Tuple{Tuple{+own, Tuple{+o0, sf}}, ghr}:
      +t2 = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +t1 = F.Defs.shelf(F.Used.book(T0, out))
      +js = {Con{j0, jr} : Names()}
      +ls = t2
      Gr.and.then(F.Group.is_found(k, t1, js, ls),
        u => F.Groups.are_found(k, rest, t1, ls),
        AllGood(List.append(&2, Name(), js, Gr.Named(rest)), ds),
        g => r => all_good_join(js, Gr.Named(rest), ds, By.bool(own, own2 => @sf2: SameFlags(js, ds, own2, o0, Wk.names(out)) -> AllGood(js, ds), sf2 => own_all_good(js, ds, o0, Wk.names(out), sf2), sf2 => (+sf0 = sf2; +x = t1; +ls2 = t2; non_own_all_good(js, ds, o0, Wk.names(out), sf0, widths_found_same(F.Widths.for(js), js, k, ds, T0, out, x, ls2, {==}, {==}, ho, wh, hn, same_flags_sub(js, ds, o0, Wk.names(out), sf0), g))))(sf), groups_all_good(rest, k, ds, T0, out, ho, wh, hn, ghr, r)), h)

# Same for non-sealed groups (Law.Module.Seals)
def HasSeal(own: Bool, sealed: Bool, k: Name(), es: Defs()) -> Data:
  match own sealed:
    case False{} False{}:
      FoundIn<es, k>
    case _ _:
      Unit

def AllSeal(ks: Names(), +ls: F.Links, +es: Defs()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, r}:
      K.P2(HasSeal(F.Name.is_own(k), F.Link.is_sealed(F.Links.get(k, ls)), k, es), AllSeal(r, ls, es))

def all_seal_join(js: Names(), +ks: Names(), +ls: F.Links, +es: Defs(), a: AllSeal(js, ls, es), b: AllSeal(ks, ls, es)) -> AllSeal(List.append(&2, Name(), js, ks), ls, es):
  match js:
    case Nil{}:
      b
    case Con{_, r}:
      (x, a) = a
      (x, all_seal_join(r, ks, ls, es, a, b))

def own_all_seal(js: Names(), +ds: Defs(), +T0: Bk.Term, +es: Defs(), +o0: Bool, +M: Names(), sf: SameFlags(js, ds, True{}, o0, M)) ->
  AllSeal(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match js sf:
    case Nil{} _:
      Unit{}
    case Con{+k, +r} Tuple{Tuple{eo, _}, sfr}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      ((%Equal.sym(Bool, F.Name.is_own(k), True{}, eo) : HasSeal(_, F.Link.is_sealed(F.Links.get(k, ls)), k, es); Unit{}), own_all_seal(r, ds, T0, es, o0, M, sfr))

def sealed_all_seal(js: Names(), +ds: Defs(), +T0: Bk.Term, +es: Defs(), +M: Names(), sf: SameFlags(js, ds, False{}, True{}, M)) ->
  AllSeal(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match js sf:
    case Nil{} _:
      Unit{}
    case Con{+k, +r} Tuple{Tuple{+eo, Tuple{_, Tuple{+T, Tuple{+v, eg}}}}, sfr}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +el = links_get_non_own(ds, T0, k, Bk.Def{k, T, v, True{}}, eo, eg)
      ((%Equal.sym(Bool, F.Name.is_own(k), False{}, eo) : HasSeal(_, F.Link.is_sealed(F.Links.get(k, ls)), k, es);
        %Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, ls), Some{F.Link.of(Bk.Def{k, T, v, True{}})}, el) : HasSeal(False{}, F.Link.is_sealed(_), k, es); Unit{}),
        sealed_all_seal(r, ds, T0, es, M, sfr))

def open_all_seal(js: Names(), +ds: Defs(), +T0: Bk.Term, +es: Defs(), +M: Names(), sf: SameFlags(js, ds, False{}, False{}, M), af: AllFound(js, es)) ->
  AllSeal(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match js sf af:
    case Nil{} _ _:
      Unit{}
    case Con{+k, +r} Tuple{Tuple{+eo, Tuple{_, Tuple{+T, Tuple{+v, eg}}}}, sfr} Tuple{fi, afr}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +el = links_get_non_own(ds, T0, k, Bk.Def{k, T, v, False{}}, eo, eg)
      ((%Equal.sym(Bool, F.Name.is_own(k), False{}, eo) : HasSeal(_, F.Link.is_sealed(F.Links.get(k, ls)), k, es);
        %Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, ls), Some{F.Link.of(Bk.Def{k, T, v, False{}})}, el) : HasSeal(False{}, F.Link.is_sealed(_), k, es); fi),
        open_all_seal(r, ds, T0, es, M, sfr, afr))

def group_all_seal(own: Bool, o0: Bool, +j0: Name(), +jr: Names(), +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +r: La.Defs.Resealed(ds, es),
  sf: SameFlags(Con{j0, jr}, ds, own, o0, Wk.names(out)),
  hg: K.Yes(F.Group.is_found(k, F.Defs.shelf(F.Used.book(T0, out)), Con{j0, jr}, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))))) ->
  AllSeal(Con{j0, jr}, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match own o0 sf:
    case True{} _ sf:
      own_all_seal(Con{j0, jr}, ds, T0, es, o0, Wk.names(out), sf)
    case False{} True{} sf:
      sealed_all_seal(Con{j0, jr}, ds, T0, es, Wk.names(out), sf)
    case False{} False{} Tuple{Tuple{+eo, Tuple{+hk, Tuple{+T, Tuple{+v, +eg}}}}, +sfr}:
      +sf0 = {((eo, (hk, (T, (v, eg)))), sfr) : SameFlags(Con{j0, jr}, ds, own, own, Wk.names(out))}
      +x = F.Defs.shelf(F.Used.book(T0, out))
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +el = links_get_non_own(ds, T0, j0, Bk.Def{j0, T, v, own}, eo, eg)
      +ns = {Equal.cong(Maybe<&2, F.Link>, Bool, m => F.Link.is_sealed(m), F.Links.get(j0, ls), Some{F.Link.of(Bk.Def{j0, T, v, own})}, el) : {F.Names.are_sealed(Con{j0, jr}, ls) == own : Bool}}
      open_all_seal(Con{j0, jr}, ds, T0, es, Wk.names(out), sf0,
        widths_found_seal(F.Widths.for(Con{j0, jr}), Con{j0, jr}, k, ds, es, T0, out, x, ls, {==}, {==}, ho, wh, hn, r, same_flags_sub(Con{j0, jr}, ds, own, Wk.names(out), sf0), ns, hg))

def groups_all_seal(gs: List<&2, F.Group>, +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: K.Yes(Te3.order.empty(ds)), +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: K.Yes(F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{})), +r: La.Defs.Resealed(ds, es),
  gh: GroupsHomo(gs, ds, Wk.names(out)),
  h: K.Yes(F.Groups.are_found(k, gs, F.Defs.shelf(F.Used.book(T0, out)), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))))) ->
  AllSeal(Gr.Named(gs), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match gs gh:
    case Nil{} _:
      Unit{}
    case Con{F.Group{_, Nil{}}, _} Tuple{gh1, _}:
      Empty.absurd(AllSeal(Gr.Named(gs), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es), gh1)
    case Con{F.Group{_, Con{+j0, +jr}}, +rest} Tuple{Tuple{+own, Tuple{+o0, sf}}, ghr}:
      +js = {Con{j0, jr} : Names()}
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      Gr.and.then(F.Group.is_found(k, F.Defs.shelf(F.Used.book(T0, out)), js, ls),
        u => F.Groups.are_found(k, rest, F.Defs.shelf(F.Used.book(T0, out)), ls),
        AllSeal(List.append(&2, Name(), js, Gr.Named(rest)), ls, es),
        g => rr => all_seal_join(js, Gr.Named(rest), ls, es, group_all_seal(own, o0, j0, jr, k, ds, es, T0, out, ho, wh, hn, r, sf, g), groups_all_seal(rest, k, ds, es, T0, out, ho, wh, hn, r, ghr, rr)), h)

def in_marks_has(xs: Defs(), +s: Nm.Trie<Bool>, +k: Name(), h: K.Yes(Y.Marks.has(k, Fa.Defs.marks(xs, s))), nos: K.No(Y.Marks.has(k, s))) ->
  K.Yes(Sd.Names.has(Sl.Defs.names(xs), k)):
  match xs:
    case Nil{}:
      K.ft(K.Yes(False{}), (%h : {_ == False{} : Bool}; nos))
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +t1 = Sd.Name.is_eq(j, k)
      By.bool.of(t1, b => K.Yes(Bool.or(b, Sd.Names.has(Sl.Defs.names(rest), k))), eb => {==}, eb => in_marks_has(rest, Y.Marks.put(j, s), k, h, Equal.trans(Bool, Y.Marks.has(k, Y.Marks.put(j, s)), Bool.or(t1, Y.Marks.has(k, s)), False{}, Tr.marks_put(t1, j, k, s, Y.Marks.has(k, s), {==}, {==}), (%Equal.sym(Bool, t1, False{}, eb) : K.No(Bool.or(_, Y.Marks.has(k, s))); nos))))

def lookup_good(ks: Names(), +ds: Defs(), +k: Name(), ag: AllGood(ks, ds), +nk: K.No(F.Name.is_own(k)), h: K.Yes(Sd.Names.has(ks, k))) -> FoundIn<ds, k>:
  match ks ag:
    case Nil{} _:
      K.ff(FoundIn<ds, k>, h)
    case Con{+j, +r} Tuple{hj, agr}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Bool.or(b, Sd.Names.has(r, k))) -> FoundIn<ds, k>, eb => h2 => (+eq = Nr.name.eq(j, k, eb); %nk : HasGood(_, k, ds); %eq : HasGood(F.Name.is_own(_), _, ds); hj), eb => h2 => lookup_good(r, ds, k, agr, nk, h2))(h)

def lookup_seal(ks: Names(), +ls: F.Links, +es: Defs(), +k: Name(), ag: AllSeal(ks, ls, es), +nk: K.No(F.Name.is_own(k)), +ns: K.No(F.Link.is_sealed(F.Links.get(k, ls))),
  h: K.Yes(Sd.Names.has(ks, k))) -> FoundIn<es, k>:
  match ks ag:
    case Nil{} _:
      K.ff(FoundIn<es, k>, h)
    case Con{+j, +r} Tuple{hj, agr}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Bool.or(b, Sd.Names.has(r, k))) -> FoundIn<es, k>, eb => h2 => (+eq = Nr.name.eq(j, k, eb); %nk : HasSeal(_, False{}, k, es); %ns : HasSeal(F.Name.is_own(k), _, k, es); %eq : HasSeal(F.Name.is_own(_), F.Link.is_sealed(F.Links.get(_, ls)), _, es); hj), eb => h2 => lookup_seal(r, ls, es, k, agr, nk, ns, h2))(h)
