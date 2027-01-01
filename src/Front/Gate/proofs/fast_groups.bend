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

def order_new(ds: Defs(), +s: Nm.Trie<Bool>, h: {Fa.Defs.order(ds, s) == True{} : Bool}) -> {F.Defs.are_new(ds, s) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, +v, _}, +rest}:
      Gr.and.then(Bool.not(Y.Marks.has(k, s)),
        u => F.And.then(Bool.not(F.Name.is_own(k)), u => F.And.then(Fa.Term.before(v, k, s), u => Fa.Defs.order(rest, Y.Marks.put(k, s)))),
        {F.And.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == True{} : Bool},
        hn => h1 => Gr.and.then(Bool.not(F.Name.is_own(k)), u => F.And.then(Fa.Term.before(v, k, s), u => Fa.Defs.order(rest, Y.Marks.put(k, s))),
          {F.And.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == True{} : Bool},
          _ => h2 => Gr.and.then(Fa.Term.before(v, k, s), u => Fa.Defs.order(rest, Y.Marks.put(k, s)),
            {F.And.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == True{} : Bool},
            _ => h3 => (%Equal.sym(Bool, Bool.not(Y.Marks.has(k, s)), True{}, hn) : {F.And.then(_, u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == True{} : Bool};
              order_new(rest, Y.Marks.put(k, s), h3)), h2), h1), h)

def order_no_own_at(b: Bool, +j: Name(), +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -m: Maybe<Bk.Def>, -d: Bk.Def,
  eb: {Sd.Name.is_eq(j, k) == b : Bool}, nj: {F.Name.is_own(j) == False{} : Bool},
  eg: {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, m) == Some{d} : Maybe<Bk.Def>},
  later: @e: {m == Some{d} : Maybe<Bk.Def>} -> {F.Name.is_own(k) == False{} : Bool}) -> {F.Name.is_own(k) == False{} : Bool}:
  match b:
    case True{}:
      %Nr.name.eq(j, k, eb) : {F.Name.is_own(_) == False{} : Bool}
      nj
    case False{}:
      later(eg)

def order_no_own(ds: Defs(), +s: Nm.Trie<Bool>, +k: Name(), -d: Bk.Def, h: {Fa.Defs.order(ds, s) == True{} : Bool}, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {F.Name.is_own(k) == False{} : Bool}:
  match ds:
    case Nil{}:
      Hd.none_some({F.Name.is_own(k) == False{} : Bool}, d, eg)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      Gr.and.then(Bool.not(Y.Marks.has(j, s)),
        u => F.And.then(Bool.not(F.Name.is_own(j)), u => F.And.then(Fa.Term.before(v, j, s), u => Fa.Defs.order(rest, Y.Marks.put(j, s)))),
        {F.Name.is_own(k) == False{} : Bool},
        _ => h1 => Gr.and.then(Bool.not(F.Name.is_own(j)), u => F.And.then(Fa.Term.before(v, j, s), u => Fa.Defs.order(rest, Y.Marks.put(j, s))),
          {F.Name.is_own(k) == False{} : Bool},
          nj => h2 => Gr.and.then(Fa.Term.before(v, j, s), u => Fa.Defs.order(rest, Y.Marks.put(j, s)),
            {F.Name.is_own(k) == False{} : Bool},
            _ => h3 => order_no_own_at(Sd.Name.is_eq(j, k), j, k, T, v, o, Ev.Book.get(rest, k), d, {==}, K.not.t(F.Name.is_own(j), nj), eg,
              e => order_no_own(rest, Y.Marks.put(j, s), k, d, h3, e)), h2), h1), h)

# Start.defs are all own (%-prefixed)
# -----------------------------------

def AllOwn(ds: Defs()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, _, _}, rest}:
      K.P2({F.Name.is_own(k) == True{} : Bool}, AllOwn(rest))

def ends_own(b: Bool, +q: Bk.Quan, +C: Bk.Term) -> AllOwn(F.Ends.defs(b, q, C)):
  match b:
    case True{}:
      ({==}, Unit{})
    case False{}:
      ({==}, ({==}, Unit{}))

def type_ends_own(T: Bk.Term) -> AllOwn(F.Type.ends(T)):
  match T:
    case Bk.Term.All{+q, _, +C}:
      ends_own(F.Term.is_list(C), q, C)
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

def own_ne(b: Bool, +j: Name(), +k: Name(), eb: {Sd.Name.is_eq(k, j) == b : Bool}, oj: {F.Name.is_own(j) == True{} : Bool}, nk: {F.Name.is_own(k) == False{} : Bool}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      K.ft({Sd.Name.is_eq(k, j) == False{} : Bool},
        Equal.trans(Bool, True{}, F.Name.is_own(j), False{},
          Equal.sym(Bool, F.Name.is_own(j), True{}, oj),
          (%Nr.name.eq(k, j, eb) : {F.Name.is_own(_) == False{} : Bool}; nk)))

def links_put_skip(xs: Defs(), +ls0: Nm.Trie<F.Link>, +k: Name(), ao: AllOwn(xs), +nk: {F.Name.is_own(k) == False{} : Bool}) ->
  {Nm.Trie.get(F.Link, k, F.Links.put(xs, ls0)) == Nm.Trie.get(F.Link, k, ls0) : Maybe<&2, F.Link>}:
  match xs ao:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Tuple{oj, aor}:
      Equal.trans(Maybe<&2, F.Link>,
        Nm.Trie.get(F.Link, k, Nm.Trie.set(F.Link, j, Some{F.Link.of(Bk.Def{j, T, v, o})}, F.Links.put(rest, ls0))),
        Nm.Trie.get(F.Link, k, F.Links.put(rest, ls0)),
        Nm.Trie.get(F.Link, k, ls0),
        Np.get.other(F.Link, k, j, Some{F.Link.of(Bk.Def{j, T, v, o})}, F.Links.put(rest, ls0), own_ne(Sd.Name.is_eq(k, j), j, k, {==}, oj, nk)),
        links_put_skip(rest, ls0, k, aor, nk))

# Bridge Ev.Book.get(ds, k) == Some{d} -> Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)) == Some{d}
def trie_of_get_at(b: Bool, +j: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +k: Name(), +d: Bk.Def,
  eb: {Sd.Name.is_eq(j, k) == b : Bool},
  eg: {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>},
  ih: @e: {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>} -> {Nm.Trie.get(Bk.Def, k, F.Defs.of(rest)) == Some{d} : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest))) == Some{d} : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, Bk.Def{j, T, v, o}), Some{Bk.Def{j, T, v, o}}, Some{d}, eg)
      %Nr.name.eq(j, k, eb) : {Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest))) == Some{d} : Maybe<&2, Bk.Def>}
      %ed : {Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest))) == Some{_} : Maybe<&2, Bk.Def>}
      Np.get.same(Bk.Def, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest))
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>,
        Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest))),
        Nm.Trie.get(Bk.Def, k, F.Defs.of(rest)),
        Some{d},
        Np.get.other(Bk.Def, k, j, Some{Bk.Def{j, T, v, o}}, F.Defs.of(rest), Np.name.sym(j, k, eb)),
        ih(eg))

def trie_of_get(ds: Defs(), +k: Name(), +d: Bk.Def, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      Hd.none_some({Nm.Trie.get(Bk.Def, k, Nm.Trie.empty{}) == Some{d} : Maybe<&2, Bk.Def>}, d, eg)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      trie_of_get_at(Sd.Name.is_eq(j, k), j, T, v, o, rest, k, d, {==}, eg, e => trie_of_get(rest, k, d, e))

def links_get_non_own(+ds: Defs(), +T0: Bk.Term, +k: Name(), +d: Bk.Def,
  nk: {F.Name.is_own(k) == False{} : Bool}, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) ->
  {F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == Some{F.Link.of(d)} : Maybe<&2, F.Link>}:
  +ls0 = F.Trie.links(F.Defs.of(ds))
  Equal.trans(Maybe<&2, F.Link>,
    Nm.Trie.get(F.Link, k, F.Links.put(F.Start.defs(T0), ls0)),
    Nm.Trie.get(F.Link, k, ls0),
    Some{F.Link.of(d)},
    links_put_skip(F.Start.defs(T0), ls0, k, start_own(T0), nk),
    Equal.trans(Maybe<&2, F.Link>,
      Nm.Trie.get(F.Link, k, ls0),
      F.Link.may(Nm.Trie.get(Bk.Def, k, F.Defs.of(ds))),
      Some{F.Link.of(d)},
      Lk.get.links(F.Defs.of(ds), k),
      Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, F.Link>, m => F.Link.may(m), Nm.Trie.get(Bk.Def, k, F.Defs.of(ds)), Some{d}, trie_of_get(ds, k, d, eg))))

# Need.of closure within names(out)
# ---------------------------------

def seen_put_sub(b: Bool, +k: Name(), x: Y.Seen, +M: Names(), hk: {N.has(M, k) == True{} : Bool}, hx: {N.sub(Y.Seen.ks(x), M) == True{} : Bool}) ->
  {N.sub(Y.Seen.ks(Y.Seen.if(b, k, x)), M) == True{} : Bool}:
  match b x:
    case True{} Y.Seen{_, _}:
      hx
    case False{} Y.Seen{ks, _}:
      N.both(N.has(M, k), N.sub(ks, M), hk, hx)

def term_seen_sub(t: Bk.Term, +x: Y.Seen, +M: Names(), +ht: {N.known(t, M) == True{} : Bool}, hx: {N.sub(Y.Seen.ks(x), M) == True{} : Bool}) ->
  {N.sub(Y.Seen.ks(Y.Term.seen(t, x)), M) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      seen_put_sub(Y.Seen.has(x, k), k, x, M, ht, hx)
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

def join_sub(a: Names(), +b: Names(), +M: Names(), +ha: {N.sub(a, M) == True{} : Bool}, hb: {N.sub(b, M) == True{} : Bool}) -> {N.sub(F.Names.join(a, b), M) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+k, +r}:
      N.both(N.has(M, k), N.sub(F.Names.join(r, b), M), K.and.l(N.has(M, k), N.sub(r, M), ha), join_sub(r, b, M, K.and.r(N.has(M, k), N.sub(r, M), ha), hb))

# Lookup a name of out in Wholes(out, ds, M)
type InOut<-ds: Defs(), -M: Names(), -k: Name()> is Data:
  InOut{T: Bk.Term, v: Bk.Term, o: Bool, g: Wk.Gives(ds, k, Bk.Def{k, T, v, o}), w: {R.defs(Some{Bk.Def{k, T, v, o}}, M) == True{} : Bool}}

def in_out_at(b: Bool, -c: Bool, +ds: Defs(), +M: Names(), +j: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k: Name(),
  eb: {Sd.Name.is_eq(j, k) == b : Bool}, wh: Wk.Whole(ds, Bk.Def{j, T, v, o}, M), h: {Bool.or(b, c) == True{} : Bool},
  later: @e: {c == True{} : Bool} -> InOut<ds, M, k>) -> InOut<ds, M, k>:
  match b:
    case True{}:
      (g, w) = wh
      +eq = Nr.name.eq(j, k, eb)
      InOut{T, v, o, (%eq : Wk.Gives(ds, _, Bk.Def{_, T, v, o}); g), (%eq : {R.defs(Some{Bk.Def{_, T, v, o}}, M) == True{} : Bool}; w)}
    case False{}:
      later(h)

def in_out(out: Defs(), +ds: Defs(), +M: Names(), +k: Name(), whs: Wk.Wholes(out, ds, M), h: {N.has(Wk.names(out), k) == True{} : Bool}) -> InOut<ds, M, k>:
  match out whs:
    case Nil{} _:
      K.ff(InOut<ds, M, k>, h)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} Tuple{wh, whr}:
      in_out_at(Sd.Name.is_eq(j, k), N.has(Wk.names(rest), k), ds, M, j, T, v, o, k, {==}, wh, h, e => in_out(rest, ds, M, k, whr, e))

def Need.ks(x: F.Need) -> Names():
  match x:
    case F.Need{ks, _, _}:
      ks

def Next.sub(nx: F.Next, +M: Names()) -> Data:
  match nx:
    case F.Next{x, ks}:
      K.P2({N.sub(Need.ks(x), M) == True{} : Bool}, {N.sub(ks, M) == True{} : Bool})

def need_put_ok(b: Bool, +T: Names(), +refs: Names(), +k: Name(), +ks: Names(), x: F.Need, +M: Names(),
  hk: {N.has(M, k) == True{} : Bool}, hT: {N.sub(T, M) == True{} : Bool}, hr: {N.sub(refs, M) == True{} : Bool},
  hks: {N.sub(ks, M) == True{} : Bool}, hx: {N.sub(Need.ks(x), M) == True{} : Bool}) -> Next.sub(F.Need.put(b, T, refs, k, ks, x), M):
  match b x:
    case True{} F.Need{js, _, _}:
      (N.both(N.has(M, k), N.sub(js, M), hk, hx), join_sub(refs, ks, M, hr, hks))
    case False{} F.Need{js, _, _}:
      (N.both(N.has(M, k), N.sub(js, M), hk, hx), join_sub(T, ks, M, hT, hks))

def need_look_ok(old: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: F.Rule, +ks: Names(), x: F.Need, +M: Names(),
  +hk: {N.has(M, k) == True{} : Bool}, +hw: {R.defs(Some{Bk.Def{k, T, v, o}}, M) == True{} : Bool},
  +hks: {N.sub(ks, M) == True{} : Bool}, hx: {N.sub(Need.ks(x), M) == True{} : Bool}) ->
  Next.sub(F.Need.look(old, Some{F.Link.of(Bk.Def{k, T, v, o})}, k, r, ks, x), M):
  match old x:
    case True{} F.Need{_, _, _}:
      (hx, hks)
    case False{} F.Need{js, real, seen}:
      +hT = K.and.l(N.known(T, M), N.known(v, M), hw)
      +hv = K.and.r(N.known(T, M), N.known(v, M), hw)
      need_put_ok(F.Rule.is_open(r, F.Type.is_last(T), Y.Seen.ks(F.Term.labels(v, F.Seen.none())), k),
        Y.Term.refs(T), Y.Seen.ks(Y.Term.seen(v, Y.Term.seen(T, F.Seen.none()))), k, ks, F.Need{js, real, Y.Marks.put(k, seen)}, M,
        hk, term_seen_sub(T, Y.Seen{Nil{}, Nm.Trie.empty{}}, M, hT, {==}),
        term_seen_sub(v, Y.Term.seen(T, F.Seen.none()), M, hv, term_seen_sub(T, F.Seen.none(), M, hT, {==})), hks, hx)

def need_step_in(+ds: Defs(), +T0: Bk.Term, +out: Defs(), +k: Name(), io: InOut<ds, Wk.names(out), k>, +old: Bool, +r: F.Rule, +ks: Names(), +x: F.Need,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool},
  +hk: {N.has(Wk.names(out), k) == True{} : Bool}, +hks: {N.sub(ks, Wk.names(out)) == True{} : Bool}, hx: {N.sub(Need.ks(x), Wk.names(out)) == True{} : Bool}) ->
  Next.sub(F.Need.look(old, F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))), k, r, ks, x), Wk.names(out)):
  match io:
    case InOut{+T, +v, +o, g, w}:
      +eg = Wk.gives.book(ds, k, Bk.Def{k, T, v, o}, g)
      +el = links_get_non_own(ds, T0, k, Bk.Def{k, T, v, o}, order_no_own(ds, Nm.Trie.empty{}, k, Bk.Def{k, T, v, o}, ho, eg), eg)
      %Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))), Some{F.Link.of(Bk.Def{k, T, v, o})}, el) :
        Next.sub(F.Need.look(old, _, k, r, ks, x), Wk.names(out))
      need_look_ok(old, k, T, v, o, r, ks, x, Wk.names(out), hk, w, hks, hx)

def need_go_sub(n: Nat, l: F.Next, +r: F.Rule, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  hs: Next.sub(l, Wk.names(out))) ->
  {N.sub(Need.ks(F.Need.go(n, l, r, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))))), Wk.names(out)) == True{} : Bool}:
  match n l hs:
    case _ F.Next{x, Nil{}} Tuple{hx, _}:
      hx
    case 0n F.Next{x, Con{_, _}} Tuple{hx, _}:
      hx
    case 1n+m F.Next{+x, Con{+k, +ks}} Tuple{hx, +hks}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +hk = K.and.l(N.has(Wk.names(out), k), N.sub(ks, Wk.names(out)), hks)
      +hkr = K.and.r(N.has(Wk.names(out), k), N.sub(ks, Wk.names(out)), hks)
      need_go_sub(m, F.Need.look(F.Need.has(x, k), F.Links.get(k, ls), k, r, ks, x), r, ds, T0, out, ho, wh,
        need_step_in(ds, T0, out, k, in_out(out, ds, Wk.names(out), k, wh, hk), F.Need.has(x, k), r, ks, x, ho, hk, hkr, hx))

def need_sealed_ks(b: Bool, need: F.Need, +ls: F.Links) -> {Need.ks(F.Need.sealed(b, need, ls)) == Need.ks(need) : Names()}:
  match b need:
    case True{} _:
      {==}
    case False{} F.Need{_, _, _}:
      {==}

# Keep the links abstract here to avoid reducing a whole book during the rewrite.
def need_group_from(+js: Names(), +ls: F.Links, +w: F.Width, +M: Names(), hjs: {N.sub(js, M) == True{} : Bool},
  go: @+n: Nat -> @+l: F.Next -> @+r: F.Rule -> Next.sub(l, M) -> {N.sub(Need.ks(F.Need.go(n, l, r, ls)), M) == True{} : Bool}) ->
  {N.sub(Need.ks(F.Need.group(js, ls, w)), M) == True{} : Bool}:
  +need = F.Need.of(js, ls, w)
  +sealed = F.Names.are_sealed(js, ls)
  %Equal.sym(Names(), Need.ks(F.Need.sealed(sealed, need, ls)), Need.ks(need), need_sealed_ks(sealed, need, ls)) :
    {N.sub(_, M) == True{} : Bool}
  go(F.Links.room(ls), F.Next{F.Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js},
    F.Rule{Sb.Names.all(js, F.Links.types(js, ls, F.Width.near(w, js, ls))), F.Links.labels(js, ls), w}, ({==}, hjs))

def need_group_sub(+js: Names(), +w: F.Width, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  hjs: {N.sub(js, Wk.names(out)) == True{} : Bool}) ->
  {N.sub(Need.ks(F.Need.group(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), w)), Wk.names(out)) == True{} : Bool}:
  need_group_from(js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), w, Wk.names(out), hjs,
    n => l => r => h => need_go_sub(n, l, r, ds, T0, out, ho, wh, h))

# Building Ft.Covers(As.Kept(used, ks, real), es)
# -----------------------------------------------

def has_same(ks: Names(), +k: Name()) -> {Th.Names.has(ks, k) == N.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +r}:
      Equal.cong(Bool, Bool, x => Bool.or(Sd.Name.is_eq(j, k), x), Th.Names.has(r, k), N.has(r, k), has_same(r, k))

def used_def_in_ds_go(+ds: Defs(), +T0: Bk.Term, +out: Defs(), +k: Name(), io: InOut<ds, Wk.names(out), k>, +T: Bk.Term, +v: Bk.Term, +o: Bool,
  wh: Wk.Wholes(out, ds, Wk.names(out)), hk: {N.has(Wk.names(out), k) == True{} : Bool},
  eu: {Ev.Book.get(F.Used.book(T0, out), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}:
  match io:
    case InOut{+T2, +v2, +o2, +g, _}:
      +eh = Wk.hit(out, F.Start.defs(T0), ds, Wk.names(out), k, Bk.Def{k, T2, v2, o2}, wh, g, hk)
      +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, Bk.Def{k, T, v, o}), Some{Bk.Def{k, T2, v2, o2}}, Some{Bk.Def{k, T, v, o}},
        Equal.trans(Maybe<Bk.Def>, Some{Bk.Def{k, T2, v2, o2}}, Ev.Book.get(F.Used.book(T0, out), k), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(F.Used.book(T0, out), k), Some{Bk.Def{k, T2, v2, o2}}, eh), eu))
      %ed : {Ev.Book.get(ds, k) == Some{_} : Maybe<Bk.Def>}
      Wk.gives.book(ds, k, Bk.Def{k, T2, v2, o2}, g)

def used_def_in_ds(+ds: Defs(), +T0: Bk.Term, +out: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +wh: Wk.Wholes(out, ds, Wk.names(out)), +hk: {N.has(Wk.names(out), k) == True{} : Bool},
  eu: {Ev.Book.get(F.Used.book(T0, out), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}:
  used_def_in_ds_go(ds, T0, out, k, in_out(out, ds, Wk.names(out), k, wh, hk), T, v, o, wh, hk, eu)

# Index + List.get -> Ev.Book.get
def idx_zero_eq(b: Bool, m: Maybe<&2, Nat>, h: {Lv.Book.index.if(b, m) == Some{0n} : Maybe<&2, Nat>}) -> {b == True{} : Bool}:
  match b m:
    case True{} _:
      {==}
    case False{} None{}:
      K.none.some(Nat, {False{} == True{} : Bool}, 0n, h)
    case False{} Some{+i}:
      K.ff({False{} == True{} : Bool}, Equal.cong(Maybe<&2, Nat>, Bool, x => Fs.is_later(x), Some{1n+i}, Some{0n}, h))

def idx_get_at(b: Bool, +j: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +k: Name(), +p: Nat, +d: Bk.Def,
  eb: {Sd.Name.is_eq(j, k) == b : Bool}, fi: {Lv.Book.index.if(b, Lv.Book.index(rest, k)) == Some{1n+p} : Maybe<&2, Nat>},
  ih: @e: {Lv.Book.index(rest, k) == Some{p} : Maybe<&2, Nat>} -> {Ev.Book.get(rest, k) == Some{d} : Maybe<Bk.Def>}) ->
  {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}:
  match b:
    case True{}:
      K.ft({Some{Bk.Def{j, T, v, o}} == Some{d} : Maybe<Bk.Def>}, Fs.index_head(True{}, Lv.Book.index(rest, k), p, fi))
    case False{}:
      ih(Fs.index_tail(False{}, Lv.Book.index(rest, k), p, fi))

def idx_get(ds: Defs(), p: Nat, +k: Name(), +d: Bk.Def, g: {List.get(&2, Bk.Def, ds, p) == Some{d} : Maybe<&2, Bk.Def>}, fi: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}) ->
  {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}:
  match ds p:
    case Nil{} +p:
      K.none.some(Bk.Def, {None{} == Some{d} : Maybe<Bk.Def>}, d, g)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, idx_zero_eq(Sd.Name.is_eq(j, k), Lv.Book.index(rest, k), fi)) : {Ev.Book.get.if(_, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}
      Equal.cong(Bk.Def, Maybe<Bk.Def>, x => Some{x}, Bk.Def{j, T, v, o}, d, K.some.inj(Bk.Def, Bk.Def{j, T, v, o}, d, g))
    case Con{Bk.Def{+j, +T, +v, +o}, +rest} 1n++q:
      idx_get_at(Sd.Name.is_eq(j, k), j, T, v, o, rest, k, q, d, {==}, fi, e => idx_get(rest, q, k, d, g, e))

# Ev.Book.get across La.Defs.Resealed
type ResGot<-es: Defs(), -k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool> is Data:
  ResGot{w: Bk.Term, eg: {Ev.Book.get(es, k) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}, bk: La.Body.Kept(o, v, w)}

def def_opaque(d: Bk.Def) -> Bool:
  match d:
    case Bk.Def{_, _, _, o}:
      o

def res_get_next(+j: Name(), +T1: Bk.Term, +w1: Bk.Term, +o1: Bool, +more: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  eb: {Sd.Name.is_eq(j, k) == False{} : Bool}, rg: ResGot<more, k, T, v, o>) -> ResGot<Con{Bk.Def{j, T1, w1, o1}, more}, k, T, v, o>:
  match rg:
    case ResGot{w, eg2, bk2}:
      ResGot{w, (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Ev.Book.get.if(_, Bk.Def{j, T1, w1, o1}, Ev.Book.get(more, k)) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}; eg2), bk2}

def res_get_at(b: Bool, +j: Name(), +T1: Bk.Term, +v1: Bk.Term, +w1: Bk.Term, +o1: Bool, +rest: Defs(), +more: Defs(),
  +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, eb: {Sd.Name.is_eq(j, k) == b : Bool}, bk1: La.Body.Kept(o1, v1, w1),
  eg: {Ev.Book.get.if(b, Bk.Def{j, T1, v1, o1}, Ev.Book.get(rest, k)) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  ih: @e: {Ev.Book.get(rest, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>} -> ResGot<more, k, T, v, o>) ->
  ResGot<Con{Bk.Def{j, T1, w1, o1}, more}, k, T, v, o>:
  match b:
    case True{}:
      +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, Bk.Def{j, T1, v1, o1}), Some{Bk.Def{j, T1, v1, o1}}, Some{Bk.Def{k, T, v, o}}, eg)
      +ek = Equal.cong(Bk.Def, Name(), x => Hd.Def.name(x), Bk.Def{j, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
      +eT = Equal.cong(Bk.Def, Bk.Term, x => Hd.Def.type(x), Bk.Def{j, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
      +ev = Equal.cong(Bk.Def, Bk.Term, x => Hd.Def.body(x), Bk.Def{j, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
      +eo = Equal.cong(Bk.Def, Bool, x => def_opaque(x), Bk.Def{j, T1, v1, o1}, Bk.Def{k, T, v, o}, ed)
      ResGot{w1,
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Ev.Book.get.if(_, Bk.Def{j, T1, w1, o1}, Ev.Book.get(more, k)) == Some{Bk.Def{k, T, w1, o}} : Maybe<Bk.Def>};
         %ek : {Some{Bk.Def{j, T1, w1, o1}} == Some{Bk.Def{_, T, w1, o}} : Maybe<Bk.Def>};
         %eT : {Some{Bk.Def{j, T1, w1, o1}} == Some{Bk.Def{j, _, w1, o}} : Maybe<Bk.Def>};
         %eo : {Some{Bk.Def{j, T1, w1, o1}} == Some{Bk.Def{j, T1, w1, _}} : Maybe<Bk.Def>};
         {==}),
        (%eo : La.Body.Kept(_, v, w1); %ev : La.Body.Kept(o1, _, w1); bk1)}
    case False{}:
      res_get_next(j, T1, w1, o1, more, k, T, v, o, eb, ih(eg))

def res_get(ds: Defs(), es: Defs(), r: La.Defs.Resealed(ds, es), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  eg: {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) -> ResGot<es, k, T, v, o>:
  match ds es r:
    case Nil{} Nil{} _:
      Hd.none_some(ResGot<Nil{}, k, T, v, o>, Bk.Def{k, T, v, o}, eg)
    case Nil{} Con{d, more} r:
      Empty.absurd(ResGot<Con{d, more}, k, T, v, o>, r)
    case Con{d, rest} Nil{} r:
      Empty.absurd(ResGot<Nil{}, k, T, v, o>, r)
    case Con{Bk.Def{+j, +T1, +v1, +o1}, +rest} Con{Bk.Def{+j2, +T2, +w1, +o2}, +more} Tuple{ej, Tuple{eT, Tuple{eo, Tuple{bk, r2}}}}:
      %ej : ResGot<Con{Bk.Def{_, T2, w1, o2}, more}, k, T, v, o>
      %eT : ResGot<Con{Bk.Def{j, _, w1, o2}, more}, k, T, v, o>
      %eo : ResGot<Con{Bk.Def{j, T1, w1, _}, more}, k, T, v, o>
      res_get_at(Sd.Name.is_eq(j, k), j, T1, v1, w1, o1, rest, more, k, T, v, o, {==}, bk, eg, e => res_get(rest, more, r2, k, T, v, o, e))

# One def of Sb.Defs.small is covered by ds or resealed es
def cover_one_same(b: Bool, -plain: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: Defs(),
  eg: {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}) ->
  Hd.Got<ds, k, k, T, Hd.Def.body(Sl.Def.headed(b, plain, k, T, v, o))>:
  match b:
    case True{}:
      Hd.Got{v, o, eg, {==}, Hd.BodyOf.head{{==}}}
    case False{}:
      Hd.Got{v, o, eg, {==}, Hd.BodyOf.same{{==}}}

def cover_one_seal_go(b: Bool, o: Bool, -plain: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +w: Bk.Term, +es: Defs(),
  eg: {Ev.Book.get(es, k) == Some{Bk.Def{k, T, w, o}} : Maybe<Bk.Def>}, bk: La.Body.Kept(o, v, w),
  ho: {o == True{} : Bool} -> {b == True{} : Bool}) ->
  Hd.Got<es, k, k, T, Hd.Def.body(Sl.Def.headed(b, plain, k, T, v, o))>:
  match b o:
    case True{} _:
      Hd.Got{w, o, eg, {==}, Hd.BodyOf.head{{==}}}
    case False{} False{}:
      Hd.Got{w, False{}, eg, {==}, Hd.BodyOf.same{bk}}
    case False{} True{}:
      K.ff(Hd.Got<es, k, k, T, v>, ho({==}))

def cover_one_seal(+es: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, rg: ResGot<es, k, T, v, o>, +b: Bool, -plain: Bool,
  ho: {o == True{} : Bool} -> {b == True{} : Bool}) ->
  Hd.Got<es, k, k, T, Hd.Def.body(Sl.Def.headed(b, plain, k, T, v, o))>:
  match rg:
    case ResGot{+w, eg, bk}:
      cover_one_seal_go(b, o, plain, k, T, v, w, es, eg, bk, ho)

def headed_def_eq(b: Bool, -plain: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds2: Defs(), -rest: Defs(),
  g: Hd.Got<ds2, k, k, T, Hd.Def.body(Sl.Def.headed(b, plain, k, T, v, o))>, cr: Ft.Covers(rest, ds2)) ->
  Ft.Covers(Con{Sl.Def.headed(b, plain, k, T, v, o), rest}, ds2):
  match b:
    case True{}:
      (g, cr)
    case False{}:
      (g, cr)

# Mode for building Ft.Covers(As.Kept(used, ks, real), es)
type Mode<-ds: Defs(), -es: Defs(), -T0: Bk.Term, -ks: Names(), -real: Nm.Trie<Bool>> is Data:
  Mode.same{e: {es == ds : Defs()}}
  Mode.seals{r: La.Defs.Resealed(ds, es), real0: Nm.Trie<Bool>, er: {real == F.Marks.sealed(ks, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), real0) : Nm.Trie<Bool>}}

def cover_def(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +ks: Names(), +real: Nm.Trie<Bool>, -plain: Bool,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  m: Mode<ds, es, T0, ks, real>) ->
  Hd.Got<es, k, k, T, Hd.Def.body(Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o))>:
  match m:
    case Mode.same{e}:
      %Equal.sym(Defs(), es, ds, e) : Hd.Got<_, k, k, T, Hd.Def.body(Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o))>
      cover_one_same(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o, ds, eg)
    case Mode.seals{r, +real0, er}:
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      cover_one_seal(es, k, T, v, o, res_get(ds, es, r, k, T, v, o, eg), Bool.not(Y.Marks.has(k, real)), plain,
        eo => (%Equal.sym(Nm.Trie<Bool>, real, F.Marks.sealed(ks, ls, real0), er) : {Bool.not(Y.Marks.has(k, _)) == True{} : Bool};
          %Equal.sym(Bool, Y.Marks.has(k, F.Marks.sealed(ks, ls, real0)), False{},
            Fs.gone(ks, ls, k, real0,
              (%Equal.sym(Maybe<&2, F.Link>, F.Links.get(k, ls), Some{F.Link.of(Bk.Def{k, T, v, o})}, links_get_non_own(ds, T0, k, Bk.Def{k, T, v, o}, order_no_own(ds, Nm.Trie.empty{}, k, Bk.Def{k, T, v, o}, ho, eg), eg)) : {F.Link.is_sealed(_) == True{} : Bool}; eo),
              hk)) : {Bool.not(_) == True{} : Bool};
          {==}))

def covers_if(b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +ks: Names(), +real: Nm.Trie<Bool>, +plain: Bool,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)), +hsub: {N.sub(ks, Wk.names(out)) == True{} : Bool},
  +eb: {Th.Names.has(ks, k) == b : Bool}, eu: {Ev.Book.get(F.Used.book(T0, out), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
  m: Mode<ds, es, T0, ks, real>, cr: Ft.Covers(Sb.Defs.small(D.Defs.keep(rest, ks), real, plain), es)) ->
  Ft.Covers(Sb.Defs.small(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), real, plain), es):
  match b:
    case False{}:
      cr
    case True{}:
      +hk = N.sub.at(ks, Wk.names(out), k, hsub, (%has_same(ks, k) : {_ == True{} : Bool}; eb))
      +eg = used_def_in_ds(ds, T0, out, k, T, v, o, wh, hk, eu)
      headed_def_eq(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o, es, Sb.Defs.small(D.Defs.keep(rest, ks), real, plain),
        cover_def(k, T, v, o, ds, es, T0, ks, real, plain, ho, eb, eg, m), cr)

def covers_go(rest: Defs(), +p: Nat, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +ks: Names(), +real: Nm.Trie<Bool>, +plain: Bool,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +hsub: {N.sub(ks, Wk.names(out)) == True{} : Bool},
  +ep: {Lp.drop(p, F.Used.book(T0, out)) == rest : Defs()}, +m: Mode<ds, es, T0, ks, real>) ->
  Ft.Covers(Sb.Defs.small(D.Defs.keep(rest, ks), real, plain), es):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +t}:
      +u = F.Used.book(T0, out)
      +z = Gr.get.drop(p, u, Bk.Def{k, T, v, o}, t, ep)
      +gd = K.p2.fst({List.get(&2, Bk.Def, u, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, u) == t : Defs()}, z)
      +et = K.p2.snd({List.get(&2, Bk.Def, u, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, u) == t : Defs()}, z)
      +eu = idx_get(u, p, k, Bk.Def{k, T, v, o}, gd, Gr.distinct(u, hn)(p, Bk.Def{k, T, v, o}, gd))
      covers_if(Th.Names.has(ks, k), k, T, v, o, t, ds, es, T0, out, ks, real, plain, ho, wh, hsub, {==}, eu, m,
        covers_go(t, 1n+p, ds, es, T0, out, ks, real, plain, ho, wh, hn, hsub, et, m))

def covers_kept(+ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +ks: Names(), +real: Nm.Trie<Bool>,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +hsub: {N.sub(ks, Wk.names(out)) == True{} : Bool},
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
    case Con{+k, +r}:
      (x, p) = p
      (+i, x) = x
      (f, at) = x
      (FoundIn{S, i, cov, Lp.found_fact(S, i, f), at}, placed_found(r, S, es, cov, p))

def need_found_same(need: F.Need, +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(), +js: Names(), +x: Sh.Shelf,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool},
  hsub: {N.sub(Need.ks(need), Wk.names(out)) == True{} : Bool},
  h: {F.Need.is_found(k, x, js, need) == True{} : Bool}) -> AllFound(js, ds):
  match need:
    case F.Need{+ks, +real, _}:
      +u = F.Used.book(T0, out)
      +S = As.Kept(u, ks, real)
      +h1 = {(%ex : {F.Small.is_found(k, js, Sb.Small.book(ks, real, _)) == True{} : Bool}; h) : {F.Small.is_found(k, js, Sb.Small.book(ks, real, F.Defs.shelf(u))) == True{} : Bool}}
      placed_found(js, S, ds, covers_kept(ds, ds, T0, out, ks, real, ho, wh, hn, hsub, Mode.same{{==}}),
        As.asked(F.Defs.at(S, js, 0n), k, S, js, {==}, (%Sm.book_is(u, ks, real) : {F.Small.is_found(k, js, _) == True{} : Bool}; h1)))

def widths_found_same(ws: List<&2, F.Width>, +js: Names(), +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(), +x: Sh.Shelf, +ls: F.Links,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +els: {ls == F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))) : F.Links},
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +hjs: {N.sub(js, Wk.names(out)) == True{} : Bool},
  h: {F.Widths.are_found(ws, k, x, js, ls) == True{} : Bool}) -> AllFound(js, ds):
  match ws:
    case Nil{}:
      K.ff(AllFound(js, ds), h)
    case Con{+w, +rest}:
      +n = F.Need.group(js, ls, w)
      Gr.or.else(F.Need.is_found(k, x, js, n),
        u => F.Widths.are_found(rest, k, x, js, ls), AllFound(js, ds),
        y => need_found_same(n, k, ds, T0, out, js, x, ex, ho, wh, hn,
          (%Equal.sym(F.Links, ls, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), els) : {N.sub(Need.ks(F.Need.group(js, _, w)), Wk.names(out)) == True{} : Bool}; need_group_sub(js, w, ds, T0, out, ho, wh, hjs)), y),
        z => widths_found_same(rest, js, k, ds, T0, out, x, ls, ex, els, ho, wh, hn, hjs, z), h)

def need_found_seal(need0: F.Need, +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +js: Names(), +x: Sh.Shelf, +ls: F.Links,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +els: {ls == F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))) : F.Links},
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +r: La.Defs.Resealed(ds, es),
  hsub: {N.sub(Need.ks(need0), Wk.names(out)) == True{} : Bool},
  h: {F.Need.is_found(k, x, js, F.Need.sealed(False{}, need0, ls)) == True{} : Bool}) -> AllFound(js, es):
  match need0:
    case F.Need{+ks, +real0, _}:
      +rl = F.Marks.sealed(ks, ls, real0)
      +u = F.Used.book(T0, out)
      +S = As.Kept(u, ks, rl)
      +h1 = {(%ex : {F.Small.is_found(k, js, Sb.Small.book(ks, rl, _)) == True{} : Bool}; h) : {F.Small.is_found(k, js, Sb.Small.book(ks, rl, F.Defs.shelf(u))) == True{} : Bool}}
      placed_found(js, S, es, covers_kept(ds, es, T0, out, ks, rl, ho, wh, hn, hsub,
          Mode.seals{r, real0, Equal.cong(F.Links, Nm.Trie<Bool>, l => F.Marks.sealed(ks, l, real0), ls, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), els)}),
        As.asked(F.Defs.at(S, js, 0n), k, S, js, {==}, (%Sm.book_is(u, ks, rl) : {F.Small.is_found(k, js, _) == True{} : Bool}; h1)))

def widths_found_seal(ws: List<&2, F.Width>, +js: Names(), +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(), +x: Sh.Shelf, +ls: F.Links,
  +ex: {x == F.Defs.shelf(F.Used.book(T0, out)) : Sh.Shelf},
  +els: {ls == F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))) : F.Links},
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +r: La.Defs.Resealed(ds, es),
  +hjs: {N.sub(js, Wk.names(out)) == True{} : Bool},
  +ns: {F.Names.are_sealed(js, ls) == False{} : Bool},
  h: {F.Widths.are_found(ws, k, x, js, ls) == True{} : Bool}) -> AllFound(js, es):
  match ws:
    case Nil{}:
      K.ff(AllFound(js, es), h)
    case Con{+w, +rest}:
      +n0 = F.Need.of(js, ls, w)
      +n = F.Need.group(js, ls, w)
      Gr.or.else(F.Need.is_found(k, x, js, n),
        u => F.Widths.are_found(rest, k, x, js, ls), AllFound(js, es),
        y => need_found_seal(n0, k, ds, es, T0, out, js, x, ls, ex, els, ho, wh, hn, r,
          (%need_sealed_ks(F.Names.are_sealed(js, ls), n0, ls) : {N.sub(_, Wk.names(out)) == True{} : Bool};
           %Equal.sym(F.Links, ls, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), els) : {N.sub(Need.ks(F.Need.group(js, _, w)), Wk.names(out)) == True{} : Bool};
           need_group_sub(js, w, ds, T0, out, ho, wh, hjs)),
          (%ns : {F.Need.is_found(k, x, js, F.Need.sealed(_, n0, ls)) == True{} : Bool}; y)),
        z => widths_found_seal(rest, js, k, ds, es, T0, out, x, ls, ex, els, ho, wh, hn, r, hjs, ns, z), h)

# Homogeneity of Groups.of(used)
# ------------------------------

def Entry(own: Bool, +k: Name(), +o: Bool, +ds: Defs(), +M: Names()) -> Data:
  match own:
    case True{}:
      Unit
    case False{}:
      K.P2({N.has(M, k) == True{} : Bool}, Sigma<&2, &2, Bk.Term, T => Sigma<&2, &2, Bk.Term, v => {Ev.Book.get(ds, k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>}>>)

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
      Sigma<&2, &2, Bool, own => Sigma<&2, &2, Bool, o0 => SameFlags(Con{k, r}, ds, own, o0, M)>>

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

def turn_false(o: Bool, p: Bool, -k: Name(), -T: Bk.Term, -v: Bk.Term, -rest: Defs(), h: {F.Defs.turn(Con{Bk.Def{k, T, v, p}, rest}, o) == False{} : Bool}) -> {o == p : Bool}:
  match o p:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ft({False{} == True{} : Bool}, h)

def own_turn_false(a: Bool, b: Bool, +j: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: Defs(), eb: {F.Name.is_own(j) == b : Bool},
  h: {F.Defs.own_turn(Con{Bk.Def{j, T, v, o}, rest}, a) == False{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ft({True{} == False{} : Bool}, (%eb : {Bool.not(_) == False{} : Bool}; h))
    case False{} True{}:
      K.ft({False{} == True{} : Bool}, (%eb : {_ == False{} : Bool}; h))

def groups_new_homo(ends: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +k1: Name(), +T1: Bk.Term, +v1: Bk.Term, +o1: Bool, +rest: Defs(),
  +n: U32, +js: Names(), +gs: List<&2, F.Group>, +ds: Defs(), +M: Names(),
  +eb: {Bool.or(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)))), U32.is_ge(n, F.Group.most())) == ends : Bool},
  +ek: Entry(F.Name.is_own(k), k, o, ds, M), hf: SameFlags(js, ds, F.Name.is_own(k1), o1, M), gh: GroupsHomo(Con{F.Group{n, js}, gs}, ds, M)) ->
  K.P2(GroupsHomo(F.Groups.new(ends, k, n, js, gs), ds, M), HeadFlag(Con{Bk.Def{k, T, v, o}, Con{Bk.Def{k1, T1, v1, o1}, rest}}, F.Groups.new(ends, k, n, js, gs), ds, M)):
  match ends gh:
    case True{} gh:
      (((F.Name.is_own(k), (o, (({==}, ek), Unit{}))), gh), (({==}, ek), Unit{}))
    case False{} Tuple{_, gr}:
      +z1 = Gr.or.no(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)))), U32.is_ge(n, F.Group.most()), eb)
      +z2 = Gr.or.no(F.Name.ends(k), Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k))),
        K.p2.fst({Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)))) == False{} : Bool}, {U32.is_ge(n, F.Group.most()) == False{} : Bool}, z1))
      +z3 = Gr.or.no(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)),
        K.p2.snd({F.Name.ends(k) == False{} : Bool}, {Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k))) == False{} : Bool}, z2))
      +eo = turn_false(o, o1, k1, T1, v1, rest, K.p2.fst({F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o) == False{} : Bool}, {F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)) == False{} : Bool}, z3))
      +ew = own_turn_false(F.Name.is_own(k), F.Name.is_own(k1), k1, T1, v1, o1, rest, {==}, K.p2.snd({F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, o) == False{} : Bool}, {F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, rest}, F.Name.is_own(k)) == False{} : Bool}, z3))
      +sf = {((({==}, ek), (%Equal.sym(Bool, F.Name.is_own(k), F.Name.is_own(k1), ew) : SameFlags(js, ds, _, o, M); %Equal.sym(Bool, o, o1, eo) : SameFlags(js, ds, F.Name.is_own(k1), _, M); hf))) : SameFlags(Con{k, js}, ds, F.Name.is_own(k), o, M)}
      (((F.Name.is_own(k), (o, sf)), gr), sf)

def groups_step_homo(rest: Defs(), gs: List<&2, F.Group>, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: Defs(), +M: Names(),
  +ek: Entry(F.Name.is_own(k), k, o, ds, M), p: K.P2(GroupsHomo(gs, ds, M), HeadFlag(rest, gs, ds, M))) ->
  K.P2(GroupsHomo(F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k)))), k, gs), ds, M),
       HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k)))), k, gs), ds, M)):
  match rest gs p:
    case Nil{} Nil{} _:
      (((F.Name.is_own(k), (o, (({==}, ek), Unit{}))), Unit{}), (({==}, ek), Unit{}))
    case Con{Bk.Def{+k1, +T1, +v1, +o1}, +r} Con{F.Group{+n, +js}, +grest} Tuple{gh, hf}:
      +e = Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Con{Bk.Def{k1, T1, v1, o1}, r}, o), F.Defs.own_turn(Con{Bk.Def{k1, T1, v1, o1}, r}, F.Name.is_own(k))))
      groups_new_homo(Bool.or(e, U32.is_ge(n, F.Group.most())), k, T, v, o, k1, T1, v1, o1, r, n, js, grest, ds, M, {==}, ek, hf, gh)
    case Nil{} Con{_, _} Tuple{_, hf}:
      Empty.absurd(K.P2(GroupsHomo(F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Nil{}, o), F.Defs.own_turn(Nil{}, F.Name.is_own(k)))), k, gs), ds, M),
        HeadFlag(Con{Bk.Def{k, T, v, o}, Nil{}}, F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(Nil{}, o), F.Defs.own_turn(Nil{}, F.Name.is_own(k)))), k, gs), ds, M)), hf)
    case Con{_, _} Nil{} Tuple{_, hf}:
      Empty.absurd(K.P2(GroupsHomo(F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k)))), k, Nil{}), ds, M),
        HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, F.Groups.put(Bool.or(F.Name.ends(k), Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k)))), k, Nil{}), ds, M)), hf)

def turn_or(turn: Bool, -rest: Defs(), -k: Name()) -> {F.Groups.of.turn(turn, rest, k) == Bool.or(turn, F.Defs.own_turn(rest, F.Name.is_own(k))) : Bool}:
  match turn:
    case True{}:
      {==}
    case False{}:
      {==}

def ends_or(ends: Bool, +rest: Defs(), +o: Bool, +k: Name()) ->
  {F.Groups.of.ends(ends, rest, o, k) == Bool.or(ends, Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k)))) : Bool}:
  match ends:
    case True{}:
      {==}
    case False{}:
      turn_or(F.Defs.turn(rest, o), rest, k)

def groups_of_homo(xs: Defs(), +ds: Defs(), +M: Names(), ok: DefsOK(xs, ds, M)) -> K.P2(GroupsHomo(F.Groups.of(xs), ds, M), HeadFlag(xs, F.Groups.of(xs), ds, M)):
  match xs ok:
    case Nil{} _:
      (Unit{}, Unit{})
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{ek, okr}:
      +ends = F.Name.ends(k)
      +cut = Bool.or(ends, Bool.or(F.Defs.turn(rest, o), F.Defs.own_turn(rest, F.Name.is_own(k))))
      %Equal.sym(Bool, F.Groups.of.ends(ends, rest, o, k), cut, ends_or(ends, rest, o, k)) :
        K.P2(GroupsHomo(F.Groups.put(_, k, F.Groups.of(rest)), ds, M),
          HeadFlag(Con{Bk.Def{k, T, v, o}, rest}, F.Groups.put(_, k, F.Groups.of(rest)), ds, M))
      groups_step_homo(rest, F.Groups.of(rest), k, T, v, o, ds, M, ek, groups_of_homo(rest, ds, M, okr))

# DefsOK(F.Used.book(T0, out), ds, Wk.names(out))
def own_defs_ok(xs: Defs(), +ds: Defs(), +M: Names(), ao: AllOwn(xs)) -> DefsOK(xs, ds, M):
  match xs ao:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, _, _, +o}, +rest} Tuple{ok, aor}:
      ((%Equal.sym(Bool, F.Name.is_own(k), True{}, ok) : Entry(_, k, o, ds, M); Unit{}), own_defs_ok(rest, ds, M, aor))

def out_defs_ok(rs: Defs(), +xs: Defs(), +ds: Defs(), +M: Names(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool},
  wh: Wk.Wholes(rs, ds, M), +hsub: {N.sub(Wk.names(rs), M) == True{} : Bool}, xok: DefsOK(xs, ds, M)) -> DefsOK(F.Defs.back(rs, xs), ds, M):
  match rs wh:
    case Nil{} _:
      xok
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{Tuple{g, _}, whr}:
      +eg = Wk.gives.book(ds, k, Bk.Def{k, T, v, o}, g)
      +nk = order_no_own(ds, Nm.Trie.empty{}, k, Bk.Def{k, T, v, o}, ho, eg)
      +hk = K.and.l(N.has(M, k), N.sub(Wk.names(rest), M), hsub)
      +hr = K.and.r(N.has(M, k), N.sub(Wk.names(rest), M), hsub)
      +ek = {(%Equal.sym(Bool, F.Name.is_own(k), False{}, nk) : Entry(_, k, o, ds, M); (hk, (T, (v, eg)))) : Entry(F.Name.is_own(k), k, o, ds, M)}
      out_defs_ok(rest, Con{Bk.Def{k, T, v, o}, xs}, ds, M, ho, whr, hr, (ek, xok))

def used_defs_ok(+ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, wh: Wk.Wholes(out, ds, Wk.names(out))) ->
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

def same_flags_sub(js: Names(), +ds: Defs(), +o0: Bool, +M: Names(), sf: SameFlags(js, ds, False{}, o0, M)) -> {N.sub(js, M) == True{} : Bool}:
  match js sf:
    case Nil{} _:
      {==}
    case Con{+k, +r} Tuple{Tuple{_, Tuple{hk, _}}, sfr}:
      N.both(N.has(M, k), N.sub(r, M), hk, same_flags_sub(r, ds, o0, M, sfr))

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

def group_all_good(own: Bool, +js: Names(), +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(), +o0: Bool,
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool},
  sf: SameFlags(js, ds, own, o0, Wk.names(out)),
  hg: {F.Group.is_found(k, F.Defs.shelf(F.Used.book(T0, out)), js, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == True{} : Bool}) -> AllGood(js, ds):
  match own:
    case True{}:
      own_all_good(js, ds, o0, Wk.names(out), sf)
    case False{}:
      +sf0 = sf
      +x = F.Defs.shelf(F.Used.book(T0, out))
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      non_own_all_good(js, ds, o0, Wk.names(out), sf0, widths_found_same(F.Widths.for(js), js, k, ds, T0, out, x, ls, {==}, {==}, ho, wh, hn, same_flags_sub(js, ds, o0, Wk.names(out), sf0), hg))

def groups_all_good(gs: List<&2, F.Group>, +k: U32, +ds: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool},
  gh: GroupsHomo(gs, ds, Wk.names(out)),
  h: {F.Groups.are_found(k, gs, F.Defs.shelf(F.Used.book(T0, out)), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == True{} : Bool}) -> AllGood(Gr.Named(gs), ds):
  match gs gh:
    case Nil{} _:
      Unit{}
    case Con{F.Group{_, Nil{}}, _} Tuple{gh1, _}:
      Empty.absurd(AllGood(Gr.Named(gs), ds), gh1)
    case Con{F.Group{_, Con{+j0, +jr}}, +rest} Tuple{Tuple{+own, Tuple{+o0, sf}}, ghr}:
      +js = {Con{j0, jr} : Names()}
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      Gr.and.then(F.Group.is_found(k, F.Defs.shelf(F.Used.book(T0, out)), js, ls),
        u => F.Groups.are_found(k, rest, F.Defs.shelf(F.Used.book(T0, out)), ls),
        AllGood(List.append(&2, Name(), js, Gr.Named(rest)), ds),
        g => r => all_good_join(js, Gr.Named(rest), ds, group_all_good(own, js, k, ds, T0, out, o0, ho, wh, hn, sf, g), groups_all_good(rest, k, ds, T0, out, ho, wh, hn, ghr, r)), h)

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
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +r: La.Defs.Resealed(ds, es),
  sf: SameFlags(Con{j0, jr}, ds, own, o0, Wk.names(out)),
  hg: {F.Group.is_found(k, F.Defs.shelf(F.Used.book(T0, out)), Con{j0, jr}, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == True{} : Bool}) ->
  AllSeal(Con{j0, jr}, F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds))), es):
  match own o0 sf:
    case True{} _ sf:
      own_all_seal(Con{j0, jr}, ds, T0, es, o0, Wk.names(out), sf)
    case False{} True{} sf:
      sealed_all_seal(Con{j0, jr}, ds, T0, es, Wk.names(out), sf)
    case False{} False{} Tuple{Tuple{+eo, Tuple{+hk, Tuple{+T, Tuple{+v, +eg}}}}, +sfr}:
      +sf0 = {((eo, (hk, (T, (v, eg)))), sfr) : SameFlags(Con{j0, jr}, ds, False{}, False{}, Wk.names(out))}
      +x = F.Defs.shelf(F.Used.book(T0, out))
      +ls = F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))
      +el = links_get_non_own(ds, T0, j0, Bk.Def{j0, T, v, False{}}, eo, eg)
      +ns = {Equal.cong(Maybe<&2, F.Link>, Bool, m => F.Link.is_sealed(m), F.Links.get(j0, ls), Some{F.Link.of(Bk.Def{j0, T, v, False{}})}, el) : {F.Names.are_sealed(Con{j0, jr}, ls) == False{} : Bool}}
      open_all_seal(Con{j0, jr}, ds, T0, es, Wk.names(out), sf0,
        widths_found_seal(F.Widths.for(Con{j0, jr}), Con{j0, jr}, k, ds, es, T0, out, x, ls, {==}, {==}, ho, wh, hn, r, same_flags_sub(Con{j0, jr}, ds, False{}, Wk.names(out), sf0), ns, hg))

def groups_all_seal(gs: List<&2, F.Group>, +k: U32, +ds: Defs(), +es: Defs(), +T0: Bk.Term, +out: Defs(),
  +ho: {Fa.Defs.order(ds, Nm.Trie.empty{}) == True{} : Bool}, +wh: Wk.Wholes(out, ds, Wk.names(out)),
  +hn: {F.Defs.are_new(F.Used.book(T0, out), Nm.Trie.empty{}) == True{} : Bool}, +r: La.Defs.Resealed(ds, es),
  gh: GroupsHomo(gs, ds, Wk.names(out)),
  h: {F.Groups.are_found(k, gs, F.Defs.shelf(F.Used.book(T0, out)), F.Links.on(F.Start.defs(T0), F.Trie.links(F.Defs.of(ds)))) == True{} : Bool}) ->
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

# Lookup in AllGood / AllSeal by membership in Fa.Defs.marks(used, empty)
# ----------------------------------------------------------------------

def in_marks_has_at(b: Bool, +j: Name(), +rest: Defs(), +s: Nm.Trie<Bool>, +k: Name(), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  nos: {Y.Marks.has(k, s) == False{} : Bool},
  ih: {Y.Marks.has(k, Y.Marks.put(j, s)) == False{} : Bool} -> {N.has(Sl.Defs.names(rest), k) == True{} : Bool}) ->
  {Bool.or(b, N.has(Sl.Defs.names(rest), k)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih(Equal.trans(Bool, Y.Marks.has(k, Y.Marks.put(j, s)), Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(k, s)), False{},
        Tr.marks_put(Sd.Name.is_eq(j, k), j, k, s, Y.Marks.has(k, s), {==}, {==}),
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {Bool.or(_, Y.Marks.has(k, s)) == False{} : Bool}; nos)))

def in_marks_has(xs: Defs(), +s: Nm.Trie<Bool>, +k: Name(), h: {Y.Marks.has(k, Fa.Defs.marks(xs, s)) == True{} : Bool}, nos: {Y.Marks.has(k, s) == False{} : Bool}) ->
  {N.has(Sl.Defs.names(xs), k) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.ft({False{} == True{} : Bool}, Equal.trans(Bool, True{}, Y.Marks.has(k, s), False{}, Equal.sym(Bool, Y.Marks.has(k, s), True{}, h), nos))
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      in_marks_has_at(Sd.Name.is_eq(j, k), j, rest, s, k, {==}, nos, n2 => in_marks_has(rest, Y.Marks.put(j, s), k, h, n2))

def lookup_good_at(b: Bool, -c: Bool, +j: Name(), +k: Name(), +ds: Defs(), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  hj: HasGood(F.Name.is_own(j), j, ds), nk: {F.Name.is_own(k) == False{} : Bool}, h: {Bool.or(b, c) == True{} : Bool},
  later: @e: {c == True{} : Bool} -> FoundIn<ds, k>) -> FoundIn<ds, k>:
  match b:
    case True{}:
      +eq = Nr.name.eq(j, k, eb)
      %nk : HasGood(_, k, ds)
      %eq : HasGood(F.Name.is_own(_), _, ds)
      hj
    case False{}:
      later(h)

def lookup_good(ks: Names(), +ds: Defs(), +k: Name(), ag: AllGood(ks, ds), +nk: {F.Name.is_own(k) == False{} : Bool}, h: {N.has(ks, k) == True{} : Bool}) -> FoundIn<ds, k>:
  match ks ag:
    case Nil{} _:
      K.ff(FoundIn<ds, k>, h)
    case Con{+j, +r} Tuple{hj, agr}:
      lookup_good_at(Sd.Name.is_eq(j, k), N.has(r, k), j, k, ds, {==}, hj, nk, h, e => lookup_good(r, ds, k, agr, nk, e))

def lookup_seal_at(b: Bool, -c: Bool, +j: Name(), +k: Name(), +ls: F.Links, +es: Defs(), eb: {Sd.Name.is_eq(j, k) == b : Bool},
  hj: HasSeal(F.Name.is_own(j), F.Link.is_sealed(F.Links.get(j, ls)), j, es), nk: {F.Name.is_own(k) == False{} : Bool}, ns: {F.Link.is_sealed(F.Links.get(k, ls)) == False{} : Bool},
  h: {Bool.or(b, c) == True{} : Bool}, later: @e: {c == True{} : Bool} -> FoundIn<es, k>) -> FoundIn<es, k>:
  match b:
    case True{}:
      +eq = Nr.name.eq(j, k, eb)
      %nk : HasSeal(_, False{}, k, es)
      %ns : HasSeal(F.Name.is_own(k), _, k, es)
      %eq : HasSeal(F.Name.is_own(_), F.Link.is_sealed(F.Links.get(_, ls)), _, es)
      hj
    case False{}:
      later(h)

def lookup_seal(ks: Names(), +ls: F.Links, +es: Defs(), +k: Name(), ag: AllSeal(ks, ls, es), +nk: {F.Name.is_own(k) == False{} : Bool}, +ns: {F.Link.is_sealed(F.Links.get(k, ls)) == False{} : Bool},
  h: {N.has(ks, k) == True{} : Bool}) -> FoundIn<es, k>:
  match ks ag:
    case Nil{} _:
      K.ff(FoundIn<es, k>, h)
    case Con{+j, +r} Tuple{hj, agr}:
      lookup_seal_at(Sd.Name.is_eq(j, k), N.has(r, k), j, k, ls, es, {==}, hj, nk, ns, h, e => lookup_seal(r, ls, es, k, agr, nk, ns, e))
