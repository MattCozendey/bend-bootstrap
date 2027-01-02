import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Shared/proofs/kit.bend as K
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/proofs/heads_live.bend as Hl
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../fast.bend as Fa
import ../../../Shared/proofs/split.bend as By

# Liveness transport under Defs.order
# ===================================
#
# When a def at index j in S passes Lv.Def.is_live(S, j, v) and in E (at index i) every live Ref in v
# is either self (at index i) or in the prefix pre of E before index i, then Lv.Def.is_live(E, i, v) == True.

def Defs() -> Data:
  List<&2, Bk.Def>

def Name() -> Data:
  List<&2, Word(8n)>

# pre is a prefix of E of length i, and seen has the names of pre
type Prefix<-E: Defs(), -i: Nat, -seen: Nm.Trie<Bool>> is Data:
  Prefix{
    pre: Defs(),
    suf: Defs(),
    eE: {List.append(&2, Bk.Def, pre, suf) == E : Defs()},
    ei: {List.length(&2, Bk.Def, pre) == i : Nat},
    es: {Fa.Defs.marks(pre, Nm.Trie.empty{}) == seen : Nm.Trie<Bool>}
  }

# Index of a name in pre
# ----------------------

type Earlier<-E: Defs(), -i: Nat, -m: Name()> is Data:
  Earlier{idx: Nat, at: {Lv.Book.index(E, m) == Some{idx} : Maybe<&2, Nat>}, lt: {Nat.is_lt(idx, i) == True{} : Bool}}

def marks_early(pre: Defs(), +s: Nm.Trie<Bool>, +suf: Defs(), +m: Name(),
  h: {Y.Marks.has(m, Fa.Defs.marks(pre, s)) == True{} : Bool},
  nos: {Y.Marks.has(m, s) == False{} : Bool}) -> Earlier<List.append(&2, Bk.Def, pre, suf), List.length(&2, Bk.Def, pre), m>:
  match pre:
    case Nil{}:
      K.ft(Earlier<suf, 0n, m>, Equal.trans(Bool, True{}, Y.Marks.has(m, s), False{}, Equal.sym(Bool, Y.Marks.has(m, s), True{}, h), nos))
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(k, m), b => @later: (@e: {b == False{} : Bool} -> Earlier<List.append(&2, Bk.Def, rest, suf), List.length(&2, Bk.Def, rest), m>) -> Earlier<Con{Bk.Def{k, T, v, o}, List.append(&2, Bk.Def, rest, suf)}, 1n+List.length(&2, Bk.Def, rest), m>, +eb2 => later => Earlier{0n, (%Equal.sym(Bool, Sd.Name.is_eq(k, m), True{}, eb2) : {Lv.Book.index.if(_, Lv.Book.index(List.append(&2, Bk.Def, rest, suf), m)) == Some{0n} : Maybe<&2, Nat>}; {==}), {==}}, +eb2 => later => {\{Earlier: +idx => at => lt => Earlier{1n+idx, (%Equal.sym(Bool, Sd.Name.is_eq(k, m), False{}, eb2) : {Lv.Book.index.if(_, Lv.Book.index(List.append(&2, Bk.Def, rest, suf), m)) == Some{1n+idx} : Maybe<&2, Nat>}; %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(List.append(&2, Bk.Def, rest, suf), m), Some{idx}, at) : {Lv.Book.index.if(False{}, _) == Some{1n+idx} : Maybe<&2, Nat>}; {==}), lt}; \{}} : @e2: Earlier<List.append(&2, Bk.Def, rest, suf), List.length(&2, Bk.Def, rest), m> -> Earlier<Con{Bk.Def{k, T, v, o}, List.append(&2, Bk.Def, rest, suf)}, 1n+List.length(&2, Bk.Def, rest), m>}(later({==})))(eb => marks_early(rest, Y.Marks.put(k, s), suf, m, h, Equal.trans(Bool, Y.Marks.has(m, Y.Marks.put(k, s)), Bool.or(Sd.Name.is_eq(k, m), Y.Marks.has(m, s)), False{}, Tr.marks_put(Sd.Name.is_eq(k, m), k, m, s, Y.Marks.has(m, s), {==}, {==}), (%Equal.sym(Bool, Sd.Name.is_eq(k, m), False{}, eb) : {Bool.or(_, Y.Marks.has(m, s)) == False{} : Bool}; nos))))

# Monotone calls
# --------------

def before_head(t: Bk.Term, +self: Name(), +seen: Nm.Trie<Bool>, h: {Fa.Term.before(t, self, seen) == True{} : Bool}) -> {Fa.Term.before(Ev.Term.head(t), self, seen) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      Gr.and.then(Fa.Term.before(f, self, seen), u => F.Or.else(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(x, self, seen)),
        {Fa.Term.before(Ev.Term.head(f), self, seen) == True{} : Bool}, hf => _ => before_head(f, self, seen, hf), h)
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

def lt_self(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt_self(p)

def eq_self(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq_self(p)

def called(+t: Bk.Term, +S: Defs(), +j: Nat, +E: Defs(), +i: Nat, +self: Name(), +seen: Nm.Trie<Bool>,
  +fiS: {Lv.Book.index(S, self) == Some{j} : Maybe<&2, Nat>}, +fiE: {Lv.Book.index(E, self) == Some{i} : Maybe<&2, Nat>},
  +pr: Prefix<E, i, seen>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>,
  hb: {Fa.Term.before(t, self, seen) == True{} : Bool},
  h: {Lv.Term.called(Lv.Guard{S, j, cols, tags, hits}, t) == True{} : Bool}) ->
  {Lv.Term.called(Lv.Guard{E, i, cols, tags, hits}, t) == True{} : Bool}:
  {\{Bk.Term.Ref: +m => hb2 => h4 => Gr.or.else(Sd.Name.is_eq(m, self), u => Y.Marks.has(m, seen), {Lv.Term.called.at(Lv.Book.index(E, m), i, u => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}, +es => (%Equal.sym(Name(), m, self, Nr.name.eq(m, self, es)) : {Lv.Term.called.at(Lv.Book.index(E, _), i, u => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}; (+h1 = {(%fiS : {Lv.Term.called.at(_, j, u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n)) == True{} : Bool}; (%Nr.name.eq(m, self, es) : {Lv.Term.called.at(Lv.Book.index(S, _), j, u => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n)) == True{} : Bool}; h4)) : {Lv.Bool.or_else(Nat.is_lt(j, j), u2 => Lv.Term.called.own(Nat.is_eq(j, j), u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n))) == True{} : Bool}}; +h2 = {(%lt_self(j) : {Lv.Bool.or_else(_, u2 => Lv.Term.called.own(Nat.is_eq(j, j), u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n))) == True{} : Bool}; h1) : {Lv.Term.called.own(Nat.is_eq(j, j), u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n)) == True{} : Bool}}; +h3 = {(%eq_self(j) : {Lv.Term.called.own(_, u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n)) == True{} : Bool}; h2) : {Cmp.is_lt(Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}, 0n)) == True{} : Bool}}; %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(E, self), Some{i}, fiE) : {Lv.Term.called.at(_, i, u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}; %Equal.sym(Bool, Nat.is_lt(i, i), False{}, lt_self(i)) : {Lv.Bool.or_else(_, u2 => Lv.Term.called.own(Nat.is_eq(i, i), u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n))) == True{} : Bool}; %Equal.sym(Bool, Nat.is_eq(i, i), True{}, eq_self(i)) : {Lv.Term.called.own(_, u2 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}; %Hl.descend(Ev.Term.args(t, Nil{}), S, j, E, i, cols, tags, hits, 0n) : {Cmp.is_lt(_) == True{} : Bool}; h3)), hm => {\{Earlier: +idx => at => lt => (%Equal.sym(Maybe<&2, Nat>, Lv.Book.index(E, m), Some{idx}, at) : {Lv.Term.called.at(_, i, u3 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}; %Equal.sym(Bool, Nat.is_lt(idx, i), True{}, lt) : {Lv.Bool.or_else(_, u3 => Lv.Term.called.own(Nat.is_eq(idx, i), u3 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n))) == True{} : Bool}; {==}); \{}} : @er2: Earlier<E, i, m> -> {Lv.Term.called.at(Lv.Book.index(E, m), i, u4 => Lv.Arg.descend(Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}, 0n)) == True{} : Bool}}({\{Prefix: +pre => +suf => eE => ei => es2 => (%eE : Earlier<_, i, m>; %ei : Earlier<List.append(&2, Bk.Def, pre, suf), _, m>; marks_early(pre, Nm.Trie.empty{}, suf, m, (%Equal.sym(Nm.Trie<Bool>, Fa.Defs.marks(pre, Nm.Trie.empty{}), seen, es2) : {Y.Marks.has(m, _) == True{} : Bool}; hm), {==})); \{}} : @pr2: Prefix<E, i, seen> -> Earlier<E, i, m>}(pr)), hb2); \{Bk.Term.Var: _ => hb2 => h4 => {==}; \{Bk.Term.Ann: _ => _ => hb2 => h4 => {==}; \{Bk.Term.Let: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Typ: _ => hb2 => h4 => {==}; \{Bk.Term.Min: _ => _ => hb2 => h4 => {==}; \{Bk.Term.All: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Lam: _ => _ => hb2 => h4 => {==}; \{Bk.Term.App: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Sig: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Tup: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Prj: _ => hb2 => h4 => {==}; \{Bk.Term.Enu: _ => hb2 => h4 => {==}; \{Bk.Term.Lab: _ => hb2 => h4 => {==}; \{Bk.Term.Mat: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Efq: hb2 => h4 => {==}; \{Bk.Term.Eql: _ => _ => _ => hb2 => h4 => {==}; \{Bk.Term.Rfl: hb2 => h4 => {==}; \{Bk.Term.Rwt: _ => _ => _ => hb2 => h4 => {==}; \{}}}}}}}}}}}}}}}}}}}} : @t2: Bk.Term -> @hb2: {Fa.Term.before(t2, self, seen) == True{} : Bool} -> @h4: {Lv.Term.called.head(t2, Ev.Term.args(t, Nil{}), Lv.Guard{S, j, cols, tags, hits}) == True{} : Bool} -> {Lv.Term.called.head(t2, Ev.Term.args(t, Nil{}), Lv.Guard{E, i, cols, tags, hits}) == True{} : Bool}}(Ev.Term.head(t), before_head(t, self, seen, hb), h)

# Monotone live and tree
# ----------------------

def or_else_mono(a: Bool, -b1: Unit -> Bool, -b2: Unit -> Bool, f: {a == False{} : Bool} -> {b1(Unit{}) == True{} : Bool} -> {b2(Unit{}) == True{} : Bool}, h: {Lv.Bool.or_else(a, b1) == True{} : Bool}) -> {Lv.Bool.or_else(a, b2) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f({==}, h)

def or_else_opt(a: Bool, -b: Unit -> Bool, -c1: Unit -> Bool, -c2: Unit -> Bool,
  f: {b(Unit{}) == True{} : Bool} -> {c1(Unit{}) == True{} : Bool} -> {c2(Unit{}) == True{} : Bool},
  hb: {F.Or.else(a, b) == True{} : Bool}, h: {Lv.Bool.or_else(a, c1) == True{} : Bool}) -> {Lv.Bool.or_else(a, c2) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(hb, h)

def live(t: Bk.Term, +S: Defs(), +j: Nat, +E: Defs(), +i: Nat, +self: Name(), +seen: Nm.Trie<Bool>,
  +fiS: {Lv.Book.index(S, self) == Some{j} : Maybe<&2, Nat>}, +fiE: {Lv.Book.index(E, self) == Some{i} : Maybe<&2, Nat>},
  +pr: Prefix<E, i, seen>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +top: Bool,
  hb: {Fa.Term.before(t, self, seen) == True{} : Bool},
  +h: {Lv.Term.live(t, Lv.Guard{S, j, cols, tags, hits}, top) == True{} : Bool}) ->
  {Lv.Term.live(t, Lv.Guard{E, i, cols, tags, hits}, top) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h12 = K.and.l(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gS, t)), Lv.Term.live(f, gS, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, gS, True{})), h)
      +h1 = K.and.l(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gS, t)), Lv.Term.live(f, gS, False{}), h12)
      +h2 = K.and.r(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gS, t)), Lv.Term.live(f, gS, False{}), h12)
      +h3 = K.and.r(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gS, t)), Lv.Term.live(f, gS, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, gS, True{})), h)
      +hb0 = hb
      Gr.and.then(Fa.Term.before(f, self, seen), u => F.Or.else(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(x, self, seen)),
        {Bool.and(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gE, t)), Lv.Term.live(f, gE, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, gE, True{}))) == True{} : Bool},
        hbf => hbx => K.and.i(Bool.and(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gE, t)), Lv.Term.live(f, gE, False{})), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, gE, True{})),
          K.and.i(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(gE, t)), Lv.Term.live(f, gE, False{}),
            or_else_mono(Bool.not(top), u => Lv.Term.called(gS, t), u => Lv.Term.called(gE, t), _ => hc => called(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, hb0, hc), h1),
            live(f, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, False{}, hbf, h2)),
          or_else_opt(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(x, self, seen), u => Lv.Term.live(x, gS, True{}), u => Lv.Term.live(x, gE, True{}),
            bx => lx => live(x, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, bx, lx), hbx, h3)), hb0)
    case Bk.Term.Ref{+k}:
      or_else_mono(Bool.not(top), u => Lv.Term.called(Lv.Guard{S, j, cols, tags, hits}, t), u => Lv.Term.called(Lv.Guard{E, i, cols, tags, hits}, t),
        _ => hc => called(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, hb, hc), h)
    case Bk.Term.Ann{+x, _}:
      live(x, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Let{+q, +v, +f}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h12 = K.and.l(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gS, True{}))), Lv.Term.live(f, Lv.Guard.bind(gS, None{}), True{}), h)
      +h1 = K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gS, True{})), h12)
      +h2 = K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gS, True{})), h12)
      +h3 = K.and.r(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gS, True{}))), Lv.Term.live(f, Lv.Guard.bind(gS, None{}), True{}), h)
      Gr.and.then(F.Or.else(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(v, self, seen)), u => Fa.Term.before(f, self, seen),
        {Bool.and(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gE, True{}))), Lv.Term.live(f, Lv.Guard.bind(gE, None{}), True{})) == True{} : Bool},
        hbv => hbf => K.and.i(Bool.and(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gE, True{}))), Lv.Term.live(f, Lv.Guard.bind(gE, None{}), True{}),
          K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(v, gE, True{})),
            h1,
            or_else_opt(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(v, self, seen), u => Lv.Term.live(v, gS, True{}), u => Lv.Term.live(v, gE, True{}),
              bv => lv => live(v, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, bv, lv), hbv, h2)),
          live(f, S, j, E, i, self, seen, fiS, fiE, pr, cols, Con{None{}, tags}, hits, True{}, hbf, h3)), hb)
    case Bk.Term.Lam{+q, +f}:
      +h1 = K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{S, j, cols, Con{None{}, tags}, hits}, True{}), h)
      +h2 = K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{S, j, cols, Con{None{}, tags}, hits}, True{}), h)
      K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard{E, i, cols, Con{None{}, tags}, hits}, True{}),
        h1, live(f, S, j, E, i, self, seen, fiS, fiE, pr, cols, Con{None{}, tags}, hits, True{}, hb, h2))
    case Bk.Term.Tup{+q, +a, +b}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h1 = K.and.l(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, gS, True{})), Lv.Term.live(b, gS, True{}), h)
      +h2 = K.and.r(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, gS, True{})), Lv.Term.live(b, gS, True{}), h)
      Gr.and.then(F.Or.else(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(a, self, seen)), u => Fa.Term.before(b, self, seen),
        {Bool.and(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, gE, True{})), Lv.Term.live(b, gE, True{})) == True{} : Bool},
        hba => hbb => K.and.i(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, gE, True{})), Lv.Term.live(b, gE, True{}),
          or_else_opt(Bool.not(Ev.Quan.live(q)), u => Fa.Term.before(a, self, seen), u => Lv.Term.live(a, gS, True{}), u => Lv.Term.live(a, gE, True{}),
            ba => la => live(a, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, ba, la), hba, h1),
          live(b, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbb, h2)), hb)
    case Bk.Term.Prj{+h0}:
      live(h0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Mat{_, +h0, +m0}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h1 = K.and.l(Lv.Term.live(h0, gS, True{}), Lv.Term.live(m0, gS, True{}), h)
      +h2 = K.and.r(Lv.Term.live(h0, gS, True{}), Lv.Term.live(m0, gS, True{}), h)
      Gr.and.then(Fa.Term.before(h0, self, seen), u => Fa.Term.before(m0, self, seen),
        {Bool.and(Lv.Term.live(h0, gE, True{}), Lv.Term.live(m0, gE, True{})) == True{} : Bool},
        hbh => hbm => K.and.i(Lv.Term.live(h0, gE, True{}), Lv.Term.live(m0, gE, True{}),
          live(h0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbh, h1),
          live(m0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbm, h2)), hb)
    case Bk.Term.Rwt{+e0, _, +f0}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h1 = K.and.l(Lv.Term.live(e0, gS, True{}), Lv.Term.live(f0, gS, True{}), h)
      +h2 = K.and.r(Lv.Term.live(e0, gS, True{}), Lv.Term.live(f0, gS, True{}), h)
      Gr.and.then(Fa.Term.before(e0, self, seen), u => Fa.Term.before(f0, self, seen),
        {Bool.and(Lv.Term.live(e0, gE, True{}), Lv.Term.live(f0, gE, True{})) == True{} : Bool},
        hbe => hbf => K.and.i(Lv.Term.live(e0, gE, True{}), Lv.Term.live(f0, gE, True{}),
          live(e0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbe, h1),
          live(f0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbf, h2)), hb)
    case Bk.Term.Min{+a, +b}:
      +gS = {Lv.Guard{S, j, cols, tags, hits} : Lv.Guard}
      +gE = {Lv.Guard{E, i, cols, tags, hits} : Lv.Guard}
      +h1 = K.and.l(Lv.Term.live(a, gS, True{}), Lv.Term.live(b, gS, True{}), h)
      +h2 = K.and.r(Lv.Term.live(a, gS, True{}), Lv.Term.live(b, gS, True{}), h)
      Gr.and.then(Fa.Term.before(a, self, seen), u => Fa.Term.before(b, self, seen),
        {Bool.and(Lv.Term.live(a, gE, True{}), Lv.Term.live(b, gE, True{})) == True{} : Bool},
        hba => hbb => K.and.i(Lv.Term.live(a, gE, True{}), Lv.Term.live(b, gE, True{}),
          live(a, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hba, h1),
          live(b, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hbb, h2)), hb)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def tree(+t: Bk.Term, +S: Defs(), +j: Nat, +E: Defs(), +i: Nat, +self: Name(), +seen: Nm.Trie<Bool>,
  +fiS: {Lv.Book.index(S, self) == Some{j} : Maybe<&2, Nat>}, +fiE: {Lv.Book.index(E, self) == Some{i} : Maybe<&2, Nat>},
  +pr: Prefix<E, i, seen>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, Lv.Piece>>, +hits: List<&2, Lv.Hit>, +ps: List<&2, Maybe<&2, Lv.Piece>>,
  hb: {Fa.Term.before(t, self, seen) == True{} : Bool},
  +h: {Lv.Term.tree(t, Lv.Guard{S, j, cols, tags, hits}, ps) == True{} : Bool}) ->
  {Lv.Term.tree(t, Lv.Guard{E, i, cols, tags, hits}, ps) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+q, +f}:
      match ps:
        case Nil{}:
          +c2 = Lv.Cols.add(cols, Ev.Quan.live(q))
          +t2 = {Con{Some{Lv.Piece{List.length(&2, Bool, cols), ps}}, tags} : List<&2, Maybe<&2, Lv.Piece>>}
          +h1 = K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{S, j, c2, t2, hits}, ps), h)
          +h2 = K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{S, j, c2, t2, hits}, ps), h)
          K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{E, i, c2, t2, hits}, ps), h1,
            tree(f, S, j, E, i, self, seen, fiS, fiE, pr, c2, t2, hits, ps, hb, h2))
        case Con{+p, +rest}:
          +t2 = {Con{p, tags} : List<&2, Maybe<&2, Lv.Piece>>}
          +h1 = K.and.l(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{S, j, cols, t2, hits}, rest), h)
          +h2 = K.and.r(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{S, j, cols, t2, hits}, rest), h)
          K.and.i(Lv.Quan.allows(q, Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard{E, i, cols, t2, hits}, rest), h1,
            tree(f, S, j, E, i, self, seen, fiS, fiE, pr, cols, t2, hits, rest, hb, h2))
    case Bk.Term.Prj{+h0}:
      match ps:
        case Nil{}:
          +c2 = Lv.Cols.add(cols, True{})
          +tg = {Some{Lv.Piece{List.length(&2, Bool, cols), ps}} : Maybe<&2, Lv.Piece>}
          tree(h0, S, j, E, i, self, seen, fiS, fiE, pr, c2, tags, hits, Con{Lv.Piece.field(tg, False{}), Con{Lv.Piece.field(tg, True{}), ps}}, hb, h)
        case Con{+p, +rest}:
          tree(h0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, Con{Lv.Piece.field(p, False{}), Con{Lv.Piece.field(p, True{}), rest}}, hb, h)
    case Bk.Term.Mat{+k, +h0, +m0}:
      match ps:
        case Nil{}:
          +c2 = Lv.Cols.add(cols, True{})
          +tg = {Some{Lv.Piece{List.length(&2, Bool, cols), ps}} : Maybe<&2, Lv.Piece>}
          +ht2 = {Con{Lv.Hit{List.length(&2, Bool, cols), ps, k}, hits} : List<&2, Lv.Hit>}
          +h1 = K.and.l(Lv.Term.tree(h0, Lv.Guard{S, j, c2, tags, ht2}, ps), Lv.Term.tree(m0, Lv.Guard{S, j, c2, tags, hits}, Con{tg, ps}), h)
          +h2 = K.and.r(Lv.Term.tree(h0, Lv.Guard{S, j, c2, tags, ht2}, ps), Lv.Term.tree(m0, Lv.Guard{S, j, c2, tags, hits}, Con{tg, ps}), h)
          Gr.and.then(Fa.Term.before(h0, self, seen), u => Fa.Term.before(m0, self, seen),
            {Bool.and(Lv.Term.tree(h0, Lv.Guard{E, i, c2, tags, ht2}, ps), Lv.Term.tree(m0, Lv.Guard{E, i, c2, tags, hits}, Con{tg, ps})) == True{} : Bool},
            hbh => hbm => K.and.i(Lv.Term.tree(h0, Lv.Guard{E, i, c2, tags, ht2}, ps), Lv.Term.tree(m0, Lv.Guard{E, i, c2, tags, hits}, Con{tg, ps}),
              tree(h0, S, j, E, i, self, seen, fiS, fiE, pr, c2, tags, ht2, ps, hbh, h1),
              tree(m0, S, j, E, i, self, seen, fiS, fiE, pr, c2, tags, hits, Con{tg, ps}, hbm, h2)), hb)
        case Con{None{}, +rest}:
          +h1 = K.and.l(Lv.Term.tree(h0, Lv.Guard{S, j, cols, tags, hits}, rest), Lv.Term.tree(m0, Lv.Guard{S, j, cols, tags, hits}, ps), h)
          +h2 = K.and.r(Lv.Term.tree(h0, Lv.Guard{S, j, cols, tags, hits}, rest), Lv.Term.tree(m0, Lv.Guard{S, j, cols, tags, hits}, ps), h)
          Gr.and.then(Fa.Term.before(h0, self, seen), u => Fa.Term.before(m0, self, seen),
            {Bool.and(Lv.Term.tree(h0, Lv.Guard{E, i, cols, tags, hits}, rest), Lv.Term.tree(m0, Lv.Guard{E, i, cols, tags, hits}, ps)) == True{} : Bool},
            hbh => hbm => K.and.i(Lv.Term.tree(h0, Lv.Guard{E, i, cols, tags, hits}, rest), Lv.Term.tree(m0, Lv.Guard{E, i, cols, tags, hits}, ps),
              tree(h0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, rest, hbh, h1),
              tree(m0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, ps, hbm, h2)), hb)
        case Con{Some{Lv.Piece{+c0, +pt0}}, +rest}:
          +tg = {Some{Lv.Piece{c0, pt0}} : Maybe<&2, Lv.Piece>}
          +ht2 = {Con{Lv.Hit{c0, pt0, k}, hits} : List<&2, Lv.Hit>}
          +h1 = K.and.l(Lv.Term.tree(h0, Lv.Guard{S, j, cols, tags, ht2}, rest), Lv.Term.tree(m0, Lv.Guard{S, j, cols, tags, hits}, Con{tg, rest}), h)
          +h2 = K.and.r(Lv.Term.tree(h0, Lv.Guard{S, j, cols, tags, ht2}, rest), Lv.Term.tree(m0, Lv.Guard{S, j, cols, tags, hits}, Con{tg, rest}), h)
          Gr.and.then(Fa.Term.before(h0, self, seen), u => Fa.Term.before(m0, self, seen),
            {Bool.and(Lv.Term.tree(h0, Lv.Guard{E, i, cols, tags, ht2}, rest), Lv.Term.tree(m0, Lv.Guard{E, i, cols, tags, hits}, Con{tg, rest})) == True{} : Bool},
            hbh => hbm => K.and.i(Lv.Term.tree(h0, Lv.Guard{E, i, cols, tags, ht2}, rest), Lv.Term.tree(m0, Lv.Guard{E, i, cols, tags, hits}, Con{tg, rest}),
              tree(h0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, ht2, rest, hbh, h1),
              tree(m0, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, Con{tg, rest}, hbm, h2)), hb)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}}:
      +hb0 = hb
      Gr.and.then(Fa.Term.before(f, self, seen), u => F.Or.else(Bool.not(Ev.Quan.live(q)), u => True{}),
        {Lv.Term.tree.app(Lv.Term.node(t), u => Lv.Term.tree(f, Lv.Guard{E, i, cols, tags, hits}, Con{Lv.Tags.at(tags, v), ps}), u => Lv.Term.live(t, Lv.Guard{E, i, cols, tags, hits}, True{})) == True{} : Bool},
        hbf => _ => By.bool(Lv.Term.node(t), b2 => @h3: {Lv.Term.tree.app(b2, u => Lv.Term.tree(f, Lv.Guard{S, j, cols, tags, hits}, Con{Lv.Tags.at(tags, v), ps}), u => Lv.Term.live(t, Lv.Guard{S, j, cols, tags, hits}, True{})) == True{} : Bool} -> {Lv.Term.tree.app(b2, u => Lv.Term.tree(f, Lv.Guard{E, i, cols, tags, hits}, Con{Lv.Tags.at(tags, v), ps}), u => Lv.Term.live(t, Lv.Guard{E, i, cols, tags, hits}, True{})) == True{} : Bool}, h3 => tree(f, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, Con{Lv.Tags.at(tags, v), ps}, hbf, h3), h3 => live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb0, h3))(h), hb0)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+k}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+a, +b}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+a}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+a, +b}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.All{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+a, +b}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.App{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+a}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+a}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+a}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+a, +b, +c}}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Var{+a}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Ref{+a}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Ann{+a, +b}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Let{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Typ{+a}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Min{+a, +b}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.All{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Sig{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Tup{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Enu{+a}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Lab{+a}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Eql{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Rfl{}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)
    case Bk.Term.Rwt{+a, +b, +c}:
      live(t, S, j, E, i, self, seen, fiS, fiE, pr, cols, tags, hits, True{}, hb, h)

def is_live(+S: Defs(), +j: Nat, +E: Defs(), +i: Nat, +self: Name(), +seen: Nm.Trie<Bool>, +v: Bk.Term,
  fiS: {Lv.Book.index(S, self) == Some{j} : Maybe<&2, Nat>}, fiE: {Lv.Book.index(E, self) == Some{i} : Maybe<&2, Nat>},
  pr: Prefix<E, i, seen>, hb: {Fa.Term.before(v, self, seen) == True{} : Bool}, lv: {Lv.Def.is_live(S, j, v) == True{} : Bool}) ->
  {Lv.Def.is_live(E, i, v) == True{} : Bool}:
  tree(v, S, j, E, i, self, seen, fiS, fiE, pr, Nil{}, Nil{}, Nil{}, Nil{}, hb, lv)
