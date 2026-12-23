import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../live.bend as L
import ../show.bend as Sh
import ../meaning.bend as Mn

# Live: what it means
# ===================
#
# The live check of ../live.bend gives what the live check of the theory
# (../../../Theory/live.bend) gives on the meaning (../meaning.bend) of the def's body:
# live_back, the last def here. Its hypotheses are the predicates of the first section.
# A def x_back says the same of the def x of the two files, with the solver's values in
# the theory's form (Pat.back, Guard.back, ...). The proofs are generated: one case for each
# constructor of T.Tm, and one rewrite for each call in the body of the def.

# What the names must give
# ------------------------

# the labels a and b are one number exactly when their names are one name
def Label.Same(ns: Sh.Names, a: T.Label, b: T.Label) -> Data:
  {T.Label.is_eq(a, b) == Sd.Name.is_eq(Mn.Label.back(ns, a), Mn.Label.back(ns, b)) : Bool}

# Label.Same of k and each label of ks, in the two orders
def Label.Apart(+ns: Sh.Names, +k: T.Label, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(Label.Same(ns, k, x), K.P2(Label.Same(ns, x, k), Label.Apart(ns, k, rest)))

# the names of the labels ks are distinct: Label.Same of each two of them, and of each one
# and itself
def Labels.Distinct(+ns: Sh.Names, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, +rest}:
      K.P2(Label.Same(ns, k, k), K.P2(Label.Apart(ns, k, rest), Labels.Distinct(ns, rest)))

# the label k is one of ks
def Label.In(+k: T.Label, ks: List<&2, T.Label>) -> Data:
  match ks:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Either<&2, &2, {x == k : T.Label}, Label.In(k, rest)>

# m is no index, or an index after i
def Index.After(m: Maybe<&2, Nat>, +i: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+j}:
      K.P2({Nat.is_lt(j, i) == False{} : Bool}, {Nat.is_eq(j, i) == False{} : Bool})

# the term t, as the body of the def at the index i, agrees with the names ns and the book
# ds, in each part that the live check reads:
# - Ref{d}: the name that ns gives to the index d is the name of a def of ds, and the first
#   def of that name is at the index d;
# - Out{k}: k is the name of no def of ds, or the first def of that name is after i;
# - Lab{k} and Mat{k, _, _}: the label k is one of ks.
# The live check does not read a type (the T of Ann, the P of Rwt, Typ, All, Sig, Enu, Eql)
def Tm.Agrees(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm) -> Data:
  match t:
    case T.Tm.Ref{+d}:
      {Lv.Book.index(ds, Sh.Names.def(ns, d)) == Some{d} : Maybe<&2, Nat>}
    case T.Tm.Out{k}:
      Index.After(Lv.Book.index(ds, k), i)
    case T.Tm.Ann{x, _}:
      Tm.Agrees(ns, ds, ks, i, x)
    case T.Tm.Let{_, v, f}:
      K.P2(Tm.Agrees(ns, ds, ks, i, v), Tm.Agrees(ns, ds, ks, i, f))
    case T.Tm.Min{a, b}:
      K.P2(Tm.Agrees(ns, ds, ks, i, a), Tm.Agrees(ns, ds, ks, i, b))
    case T.Tm.Lam{_, f}:
      Tm.Agrees(ns, ds, ks, i, f)
    case T.Tm.App{_, f, x}:
      K.P2(Tm.Agrees(ns, ds, ks, i, f), Tm.Agrees(ns, ds, ks, i, x))
    case T.Tm.Tup{_, a, b}:
      K.P2(Tm.Agrees(ns, ds, ks, i, a), Tm.Agrees(ns, ds, ks, i, b))
    case T.Tm.Prj{h}:
      Tm.Agrees(ns, ds, ks, i, h)
    case T.Tm.Lab{k}:
      Label.In(k, ks)
    case T.Tm.Mat{k, h, m}:
      K.P2(Label.In(k, ks), K.P2(Tm.Agrees(ns, ds, ks, i, h), Tm.Agrees(ns, ds, ks, i, m)))
    case T.Tm.Rwt{e, _, f}:
      K.P2(Tm.Agrees(ns, ds, ks, i, e), Tm.Agrees(ns, ds, ks, i, f))
    case _:
      Unit

# no Out{k} of t is read by the live check as a whole term: each one is the function of an
# App (top is False there). On an Out{k} that is not, L.Term.live gives True, and the
# theory's live check gives False (out_differs)
def Tm.Applied(t: T.Tm, top: Bool) -> Data:
  match t:
    case T.Tm.Out{_}:
      {top == False{} : Bool}
    case T.Tm.Ann{x, _}:
      Tm.Applied(x, True{})
    case T.Tm.Let{_, v, f}:
      K.P2(Tm.Applied(v, True{}), Tm.Applied(f, True{}))
    case T.Tm.Min{a, b}:
      K.P2(Tm.Applied(a, True{}), Tm.Applied(b, True{}))
    case T.Tm.Lam{_, f}:
      Tm.Applied(f, True{})
    case T.Tm.App{_, f, x}:
      K.P2(Tm.Applied(f, False{}), Tm.Applied(x, True{}))
    case T.Tm.Tup{_, a, b}:
      K.P2(Tm.Applied(a, True{}), Tm.Applied(b, True{}))
    case T.Tm.Prj{h}:
      Tm.Applied(h, True{})
    case T.Tm.Mat{_, h, m}:
      K.P2(Tm.Applied(h, True{}), Tm.Applied(m, True{}))
    case T.Tm.Rwt{e, _, f}:
      K.P2(Tm.Applied(e, True{}), Tm.Applied(f, True{}))
    case _:
      Unit

# The theory's form of what the solver's live check holds
# -------------------------------------------------------

def Pat.back(p: L.Pat) -> Lv.Pat:
  match p:
    case L.Pat.hole{}:
      Lv.Pat.hole{}
    case L.Pat.pair{a, b}:
      Lv.Pat.pair{Pat.back(a), Pat.back(b)}

def Tag.back(m: Maybe<&2, L.Piece>) -> Maybe<&2, Lv.Piece>:
  match m:
    case None{}:
      None{}
    case Some{L.Piece{j, path}}:
      Some{Lv.Piece{j, path}}

def Tags.back(tags: List<&2, Maybe<&2, L.Piece>>) -> List<&2, Maybe<&2, Lv.Piece>>:
  match tags:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Tag.back(t), Tags.back(rest)}

def Hits.back(+ns: Sh.Names, hits: List<&2, L.Hit>) -> List<&2, Lv.Hit>:
  match hits:
    case Nil{}:
      Nil{}
    case Con{L.Hit{j, path, k}, rest}:
      Con{Lv.Hit{j, path, Mn.Label.back(ns, k)}, Hits.back(ns, rest)}

def Guard.back(ns: Sh.Names, ds: List<&2, Bk.Def>, g: L.Guard) -> Lv.Guard:
  match g:
    case L.Guard{self, cols, tags, hits}:
      Lv.Guard{ds, self, cols, Tags.back(tags), Hits.back(ns, hits)}

def Walk.back(w: L.Walk) -> Lv.Walk:
  match w:
    case L.Walk.cmp{}:
      Lv.Walk.cmp{}
    case L.Walk.fields{}:
      Lv.Walk.fields{}
    case L.Walk.visit{bad}:
      Lv.Walk.visit{bad}

def Walked.back(w: L.Walked) -> Lv.Walked:
  match w:
    case L.Walked.cmp{o}:
      Lv.Walked.cmp{o}
    case L.Walked.bad{path}:
      Lv.Walked.bad{path}
    case L.Walked.bool{b}:
      Lv.Walked.bool{b}

def Arg.back(ns: Sh.Names, a: L.Arg) -> Ev.Arg:
  match a:
    case L.Arg{q, x}:
      Ev.Arg{q, Mn.Tm.back(ns, x)}

def Args.back(+ns: Sh.Names, xs: List<&2, L.Arg>) -> List<&2, Ev.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Arg.back(ns, x), Args.back(ns, rest)}

# each label that a match hit is one of ks
def Hits.In(hits: List<&2, L.Hit>, +ks: List<&2, T.Label>) -> Data:
  match hits:
    case Nil{}:
      Unit
    case Con{L.Hit{_, _, k}, rest}:
      K.P2(Label.In(k, ks), Hits.In(rest, ks))

def Guard.In(g: L.Guard, ks: List<&2, T.Label>) -> Data:
  match g:
    case L.Guard{_, _, _, hits}:
      Hits.In(hits, ks)

def Arg.Agrees(ns: Sh.Names, ds: List<&2, Bk.Def>, ks: List<&2, T.Label>, i: Nat, a: L.Arg) -> Data:
  match a:
    case L.Arg{_, x}:
      Tm.Agrees(ns, ds, ks, i, x)

def Args.Agree(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, xs: List<&2, L.Arg>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(Arg.Agrees(ns, ds, ks, i, x), Args.Agree(ns, ds, ks, i, rest))

# Labels
# ------

def apart_at(+ns: Sh.Names, +k: T.Label, ks: List<&2, T.Label>, +b: T.Label, hb: Label.In(b, ks), ha: Label.Apart(ns, k, ks)) -> K.P2(Label.Same(ns, k, b), Label.Same(ns, b, k)):
  match ks hb:
    case Nil{} e:
      Empty.absurd(K.P2(Label.Same(ns, k, b), Label.Same(ns, b, k)), e)
    case Con{x, rest} Inl{e}:
      (kx, (xk, more)) = ha
      %e : K.P2(Label.Same(ns, k, _), Label.Same(ns, _, k))
      (kx, xk)
    case Con{x, rest} Inr{m}:
      (kx, (xk, more)) = ha
      apart_at(ns, k, rest, b, m, more)

# two labels of ks are one number exactly when their names are one name
def labels_same(+ns: Sh.Names, ks: List<&2, T.Label>, +a: T.Label, +b: T.Label, ha: Label.In(a, ks), hb: Label.In(b, ks), hd: Labels.Distinct(ns, ks)) -> Label.Same(ns, a, b):
  match ks ha hb:
    case Nil{} e _:
      Empty.absurd(Label.Same(ns, a, b), e)
    case Con{+x, +rest} Inl{ea} Inl{eb}:
      (xx, (ap, more)) = hd
      %ea : Label.Same(ns, _, b)
      %eb : Label.Same(ns, x, _)
      xx
    case Con{+x, +rest} Inl{ea} Inr{mb}:
      (xx, (ap, more)) = hd
      %ea : Label.Same(ns, _, b)
      K.p2.fst(Label.Same(ns, x, b), Label.Same(ns, b, x), apart_at(ns, x, rest, b, mb, ap))
    case Con{+x, +rest} Inr{ma} Inl{eb}:
      (xx, (ap, more)) = hd
      %eb : Label.Same(ns, a, _)
      K.p2.snd(Label.Same(ns, x, a), Label.Same(ns, a, x), apart_at(ns, x, rest, a, ma, ap))
    case Con{+x, +rest} Inr{ma} Inr{mb}:
      (xx, (ap, more)) = hd
      labels_same(ns, rest, a, b, ma, mb, more)

# The defs of the two files that are one def
# -------------------------------------------

def when_back(b: Bool, -n: Nat) -> {L.Nat.when(b, u => n) == Lv.Nat.when(b, u => n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def or_else_back(a: Bool, -b: Bool) -> {L.Bool.or_else(a, u => b) == Lv.Bool.or_else(a, u => b) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def uses_var_back(b: Bool) -> {L.Term.uses.var(b) == Lv.Term.uses.var(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def allows_back(q: Bk.Quan, -n: Nat) -> {L.Quan.allows(q, n) == Lv.Quan.allows(q, n) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def path_is_eq_if_back(a: Bool, b: Bool, -r: Bool) -> {L.Path.is_eq.if(a, b, r) == Lv.Path.is_eq.if(a, b, r) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def path_is_eq_back(a: List<&2, Bool>, b: List<&2, Bool>) -> {L.Path.is_eq(a, b) == Lv.Path.is_eq(a, b) : Bool}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      {==}
    case Con{x, xs} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %path_is_eq_back(xs, ys) : {L.Path.is_eq(Con{x, xs}, Con{y, ys}) == Lv.Path.is_eq.if(x, y, _) : Bool}
      path_is_eq_if_back(x, y, L.Path.is_eq(xs, ys))

def reverse_back(path: List<&2, Bool>, acc: List<&2, Bool>) -> {L.Path.reverse(path, acc) == Lv.Path.reverse(path, acc) : List<&2, Bool>}:
  match path:
    case Nil{}:
      {==}
    case Con{b, rest}:
      reverse_back(rest, Con{b, acc})

def cols_at_back(cols: List<&2, Bool>, j: Nat) -> {L.Cols.at(cols, j) == Lv.Cols.at(cols, j) : Maybe<&2, Bool>}:
  match cols j:
    case Nil{} _:
      {==}
    case Con{l, rest} 0n:
      {==}
    case Con{l, rest} 1n+m:
      cols_at_back(rest, m)

def cols_add_back(cols: List<&2, Bool>, +l: Bool) -> {L.Cols.add(cols, l) == Lv.Cols.add(cols, l) : List<&2, Bool>}:
  match cols:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %cols_add_back(rest, l) : {L.Cols.add(Con{c, rest}, l) == Con{c, _} : List<&2, Bool>}
      {==}

def cmp_then_back(o: Cmp, -r: Cmp) -> {L.Cmp.then(o, r) == Lv.Cmp.then(o, r) : Cmp}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def called_own_back(b: Bool, -c: Cmp) -> {L.Term.called.own(b, u => c) == Lv.Term.called.own(b, u => c) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def arg_cmp_of_back(col: Maybe<&2, Bool>, live: Bool, -c: Cmp) -> {L.Arg.cmp.of(col, live, u => c) == Lv.Arg.cmp.of(col, live, u => c) : Cmp}:
  match col live:
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}
    case Some{True{}} True{}:
      {==}
    case Some{True{}} False{}:
      {==}
    case Some{False{}} True{}:
      {==}
    case Some{False{}} False{}:
      {==}

def descend_pick_back(o: Cmp, -c: Cmp) -> {L.Arg.descend.pick(o, u => c) == Lv.Arg.descend.pick(o, u => c) : Cmp}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# Patterns
# --------

def left_back(p: L.Pat) -> {Pat.back(L.Pat.left(p)) == Lv.Pat.left(Pat.back(p)) : Lv.Pat}:
  match p:
    case L.Pat.hole{}:
      {==}
    case L.Pat.pair{a, b}:
      {==}

def right_back(p: L.Pat) -> {Pat.back(L.Pat.right(p)) == Lv.Pat.right(Pat.back(p)) : Lv.Pat}:
  match p:
    case L.Pat.hole{}:
      {==}
    case L.Pat.pair{a, b}:
      {==}

def ins_back(path: List<&2, Bool>, +p: L.Pat) -> {Pat.back(L.Pat.ins(path, p)) == Lv.Pat.ins(path, Pat.back(p)) : Lv.Pat}:
  match path:
    case Nil{}:
      {==}
    case Con{True{}, +rest}:
      %right_back(p) : {Pat.back(L.Pat.ins(Con{True{}, rest}, p)) == Lv.Pat.pair{Lv.Pat.left(Pat.back(p)), Lv.Pat.ins(rest, _)} : Lv.Pat}
      %ins_back(rest, L.Pat.right(p)) : {Pat.back(L.Pat.ins(Con{True{}, rest}, p)) == Lv.Pat.pair{Lv.Pat.left(Pat.back(p)), _} : Lv.Pat}
      %left_back(p) : {Pat.back(L.Pat.ins(Con{True{}, rest}, p)) == Lv.Pat.pair{_, Pat.back(L.Pat.ins(rest, L.Pat.right(p)))} : Lv.Pat}
      {==}
    case Con{False{}, +rest}:
      %left_back(p) : {Pat.back(L.Pat.ins(Con{False{}, rest}, p)) == Lv.Pat.pair{Lv.Pat.ins(rest, _), Lv.Pat.right(Pat.back(p))} : Lv.Pat}
      %ins_back(rest, L.Pat.left(p)) : {Pat.back(L.Pat.ins(Con{False{}, rest}, p)) == Lv.Pat.pair{_, Lv.Pat.right(Pat.back(p))} : Lv.Pat}
      %right_back(p) : {Pat.back(L.Pat.ins(Con{False{}, rest}, p)) == Lv.Pat.pair{Pat.back(L.Pat.ins(rest, L.Pat.left(p))), _} : Lv.Pat}
      {==}

def ins_if_back(b: Bool, +path: List<&2, Bool>, +p: L.Pat) -> {Pat.back(L.Pat.ins.if(b, path, p)) == Lv.Pat.ins.if(b, path, Pat.back(p)) : Lv.Pat}:
  match b:
    case True{}:
      %reverse_back(path, Nil{}) : {Pat.back(L.Pat.ins.if(True{}, path, p)) == Lv.Pat.ins(_, Pat.back(p)) : Lv.Pat}
      ins_back(L.Path.reverse(path, Nil{}), p)
    case False{}:
      {==}

def of_tags_back(tags: List<&2, Maybe<&2, L.Piece>>, +j: Nat, +p: L.Pat) -> {Pat.back(L.Pat.of_tags(tags, j, p)) == Lv.Pat.of_tags(Tags.back(tags), j, Pat.back(p)) : Lv.Pat}:
  match tags:
    case Nil{}:
      {==}
    case Con{None{}, rest}:
      of_tags_back(rest, j, p)
    case Con{Some{L.Piece{+c, +path}}, +rest}:
      %ins_if_back(Nat.is_eq(c, j), path, p) : {Pat.back(L.Pat.of_tags(Con{Some{L.Piece{c, path}}, rest}, j, p)) == Lv.Pat.of_tags(Tags.back(rest), j, _) : Lv.Pat}
      of_tags_back(rest, j, L.Pat.ins.if(Nat.is_eq(c, j), path, p))

def of_hits_back(+ns: Sh.Names, hits: List<&2, L.Hit>, +j: Nat, +p: L.Pat) -> {Pat.back(L.Pat.of_hits(hits, j, p)) == Lv.Pat.of_hits(Hits.back(ns, hits), j, Pat.back(p)) : Lv.Pat}:
  match hits:
    case Nil{}:
      {==}
    case Con{L.Hit{+c, +path, +k}, +rest}:
      %ins_if_back(Nat.is_eq(c, j), path, p) : {Pat.back(L.Pat.of_hits(Con{L.Hit{c, path, k}, rest}, j, p)) == Lv.Pat.of_hits(Hits.back(ns, rest), j, _) : Lv.Pat}
      of_hits_back(ns, rest, j, L.Pat.ins.if(Nat.is_eq(c, j), path, p))

def guard_pat_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, g: L.Guard, +j: Nat) -> {Pat.back(L.Guard.pat(g, j)) == Lv.Guard.pat(Guard.back(ns, ds, g), j) : Lv.Pat}:
  match g:
    case L.Guard{+self, +cols, +tags, +hits}:
      %of_tags_back(tags, j, L.Pat.hole{}) : {Pat.back(L.Guard.pat(L.Guard{self, cols, tags, hits}, j)) == Lv.Pat.of_hits(Hits.back(ns, hits), j, _) : Lv.Pat}
      of_hits_back(ns, hits, j, L.Pat.of_tags(tags, j, L.Pat.hole{}))

def tags_at_back(tags: List<&2, Maybe<&2, L.Piece>>, v: Nat) -> {Tag.back(L.Tags.at(tags, v)) == Lv.Tags.at(Tags.back(tags), v) : Maybe<&2, Lv.Piece>}:
  match tags v:
    case Nil{} _:
      {==}
    case Con{p, rest} 0n:
      {==}
    case Con{p, rest} 1n+w:
      tags_at_back(rest, w)

def piece_is_back(m: Maybe<&2, L.Piece>, +j: Nat, +path: List<&2, Bool>) -> {L.Piece.is(m, j, path) == Lv.Piece.is(Tag.back(m), j, path) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Piece{+c, +at}}:
      %path_is_eq_back(at, path) : {L.Piece.is(Some{L.Piece{c, at}}, j, path) == Nat.is_eq(c, j) && _ : Bool}
      {==}

def hits_has_back(+ns: Sh.Names, +ks: List<&2, T.Label>, hits: List<&2, L.Hit>, +j: Nat, +path: List<&2, Bool>, +k: T.Label, +hd: Labels.Distinct(ns, ks), hh: Hits.In(hits, ks), +hk: Label.In(k, ks)) -> {L.Hits.has(hits, j, path, k) == Lv.Hits.has(Hits.back(ns, hits), j, path, Mn.Label.back(ns, k)) : Bool}:
  match hits:
    case Nil{}:
      {==}
    case Con{L.Hit{+c, +at, +l}, +rest}:
      (hl, hr) = hh
      %hits_has_back(ns, ks, rest, j, path, k, hd, hr, hk) : {L.Hits.has(Con{L.Hit{c, at, l}, rest}, j, path, k) == (Nat.is_eq(c, j) && Lv.Path.is_eq(at, path) && Sd.Name.is_eq(Mn.Label.back(ns, l), Mn.Label.back(ns, k))) || _ : Bool}
      %labels_same(ns, ks, l, k, hl, hk, hd) : {L.Hits.has(Con{L.Hit{c, at, l}, rest}, j, path, k) == (Nat.is_eq(c, j) && Lv.Path.is_eq(at, path) && _) || L.Hits.has(rest, j, path, k) : Bool}
      %path_is_eq_back(at, path) : {L.Hits.has(Con{L.Hit{c, at, l}, rest}, j, path, k) == (Nat.is_eq(c, j) && _ && T.Label.is_eq(l, k)) || L.Hits.has(rest, j, path, k) : Bool}
      {==}

def guard_at_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, g: L.Guard, +j: Nat, +path: List<&2, Bool>, x: T.Tm, +hd: Labels.Distinct(ns, ks), hg: Guard.In(g, ks), hx: Tm.Agrees(ns, ds, ks, i, x)) -> {L.Guard.at(g, j, path, x) == Lv.Guard.at(Guard.back(ns, ds, g), j, path, Mn.Tm.back(ns, x)) : Bool}:
  match g x:
    case L.Guard{self, cols, +tags, hits} T.Tm.Var{+v}:
      %tags_at_back(tags, v) : {L.Guard.at(L.Guard{self, cols, tags, hits}, j, path, T.Tm.Var{v}) == Lv.Piece.is(_, j, path) : Bool}
      piece_is_back(L.Tags.at(tags, v), j, path)
    case L.Guard{self, cols, +tags, hits} T.Tm.Ref{d}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Out{k}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Ann{x, A}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Let{q, v, f}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Typ{q}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Min{a, b}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.All{q, A, B}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Lam{q, f}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.App{q, f, x}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Sig{q, A, B}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Tup{q, a, b}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Prj{h}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Enu{es}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Lab{k}:
      hits_has_back(ns, ks, hits, j, path, k, hd, hg, hx)
    case L.Guard{self, cols, +tags, hits} T.Tm.Mat{k, h, m}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Efq{}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Eql{a, b, A}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Rfl{}:
      {==}
    case L.Guard{self, cols, +tags, hits} T.Tm.Rwt{e, P, f}:
      {==}

# Descent
# -------

def walked_cmp_back(w: L.Walked) -> {L.Walked.cmp(w) == Lv.Walked.cmp(Walked.back(w)) : Cmp}:
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}

def visited_back(w: L.Walked) -> {Walked.back(L.Pat.walk.visited(w)) == Lv.Pat.walk.visited(Walked.back(w)) : Lv.Walked}:
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{True{}}:
      {==}
    case L.Walked.bool{False{}}:
      {==}

def walk_cmp_back(w: L.Walked, fa: List<&2, Bool> -> L.Walked, -fb: List<&2, Bool> -> Lv.Walked, h: @bad: List<&2, Bool> -> {Walked.back(fa(bad)) == fb(bad) : Lv.Walked}) -> {Walked.back(L.Pat.walk.cmp(w, fa)) == Lv.Pat.walk.cmp(Walked.back(w), fb) : Lv.Walked}:
  match w:
    case L.Walked.cmp{o}:
      {==}
    case L.Walked.bad{+bad}:
      %h(bad) : {Walked.back(L.Pat.walk.visited(fa(bad))) == Lv.Pat.walk.visited(_) : Lv.Walked}
      visited_back(fa(bad))
    case L.Walked.bool{b}:
      {==}

def first_back(live: Bool, -c: L.Walked, -a: Bool) -> {Walked.back(L.Pat.walk.first(live, v => c, v => a)) == Lv.Pat.walk.first(live, v => Walked.back(c), v => a) : Lv.Walked}:
  match live:
    case True{}:
      {==}
    case False{}:
      {==}

def then_back(+o: Cmp, w: L.Walked) -> {Walked.back(L.Pat.walk.then(o, w)) == Lv.Pat.walk.then(o, Walked.back(w)) : Lv.Walked}:
  match w:
    case L.Walked.cmp{+r}:
      %cmp_then_back(o, r) : {Walked.back(L.Pat.walk.then(o, L.Walked.cmp{r})) == Lv.Walked.cmp{_} : Lv.Walked}
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}

def pair_back(first: L.Walked, -path: List<&2, Bool>, -fa: Cmp -> L.Walked, -fb: Cmp -> Lv.Walked, h: @o: Cmp -> {Walked.back(fa(o)) == fb(o) : Lv.Walked}) -> {Walked.back(L.Pat.walk.pair(first, path, fa)) == Lv.Pat.walk.pair(Walked.back(first), path, fb) : Lv.Walked}:
  match first:
    case L.Walked.cmp{LT{}}:
      h(LT{})
    case L.Walked.cmp{EQ{}}:
      h(EQ{})
    case L.Walked.cmp{GT{}}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{True{}}:
      h(EQ{})
    case L.Walked.bool{False{}}:
      {==}

def fields_back(at: Bool, -w: L.Walked) -> {Walked.back(L.Pat.walk.fields(at, u => w)) == Lv.Pat.walk.fields(at, u => Walked.back(w)) : Lv.Walked}:
  match at:
    case True{}:
      {==}
    case False{}:
      {==}

def found_back(c: L.Walked, -r: L.Walked) -> {Walked.back(L.Pat.walk.found(c, u => r)) == Lv.Pat.walk.found(Walked.back(c), u => Walked.back(r)) : Lv.Walked}:
  match c:
    case L.Walked.cmp{LT{}}:
      {==}
    case L.Walked.cmp{EQ{}}:
      {==}
    case L.Walked.cmp{GT{}}:
      {==}
    case L.Walked.bad{p}:
      {==}
    case L.Walked.bool{b}:
      {==}

def visit_back(is_bad: Bool, c: L.Walked, -r: L.Walked) -> {Walked.back(L.Pat.walk.visit(is_bad, u => c, u => r)) == Lv.Pat.walk.visit(is_bad, u => Walked.back(c), u => Walked.back(r)) : Lv.Walked}:
  match is_bad:
    case True{}:
      {==}
    case False{}:
      found_back(c, r)

def walk_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, p: L.Pat, step: Nat, mode: L.Walk, +g: L.Guard, +j: Nat, +path: List<&2, Bool>, +x: T.Tm, +hd: Labels.Distinct(ns, ks), +hg: Guard.In(g, ks), +hx: Tm.Agrees(ns, ds, ks, i, x)) -> {Walked.back(L.Pat.walk(p, step, mode, g, j, path, x)) == Lv.Pat.walk(Pat.back(p), step, Walk.back(mode), Guard.back(ns, ds, g), j, path, Mn.Tm.back(ns, x)) : Lv.Walked}:
  match p step mode x:
    case L.Pat.hole{} 1n+(+z) L.Walk.cmp{} _:
      %walk_back(ns, ds, ks, i, L.Pat.hole{}, z, L.Walk.fields{}, g, j, path, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.hole{}, 1n+z, L.Walk.cmp{}, g, j, path, x)) == Lv.Pat.walk.cmp(_, bad => Lv.Walked.bool{False{}}) : Lv.Walked}
      walk_cmp_back(L.Pat.walk(L.Pat.hole{}, z, L.Walk.fields{}, g, j, path, x), bad => L.Walked.bool{False{}}, bad => Lv.Walked.bool{False{}}, bad => {==})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.cmp{} _:
      %walk_back(ns, ds, ks, i, L.Pat.pair{pa, pb}, z, L.Walk.fields{}, g, j, path, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.cmp{}, g, j, path, x)) == Lv.Pat.walk.cmp(_, bad => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x))) : Lv.Walked}
      walk_cmp_back(L.Pat.walk(L.Pat.pair{pa, pb}, z, L.Walk.fields{}, g, j, path, x), bad => L.Pat.walk(pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x), bad => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x)), bad => walk_back(ns, ds, ks, i, pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x, hd, hg, hx))
    case L.Pat.hole{} 0n L.Walk.cmp{} _:
      {==}
    case L.Pat.pair{pa, pb} 0n L.Walk.cmp{} _:
      {==}
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Var{vi}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Var{vi}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Var{vi})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Var{vi}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Ref{d}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Ref{d}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Ref{d})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Ref{d}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Out{k}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Out{k}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Out{k})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Out{k}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Ann{x, A}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Ann{x, A}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Ann{x, A})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Ann{x, A}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Let{q, v, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Let{q, v, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Let{q, v, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Let{q, v, f}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Typ{q}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Typ{q}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Typ{q})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Typ{q}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Min{a, b}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Min{a, b}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Min{a, b})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Min{a, b}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.All{q, A, B}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.All{q, A, B}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.All{q, A, B})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.All{q, A, B}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Lam{q, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Lam{q, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Lam{q, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Lam{q, f}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.App{q, f, x}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.App{q, f, x}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.App{q, f, x})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.App{q, f, x}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Sig{q, A, B}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Sig{q, A, B}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Sig{q, A, B})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Sig{q, A, B}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Tup{+q, +xa, +xb}:
      (ha, hb) = hx
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Tup{q, xa, xb}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(_, u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(Pat.back(pa), 1n, Lv.Walk.cmp{}, Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa)), v => Lv.Guard.at(Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa))), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa, hd, hg, ha) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => _, v => Lv.Guard.at(Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa))), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %guard_at_back(ns, ds, ks, i, g, j, Con{False{}, path}, xa, hd, hg, ha) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa)), v => _), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb, hd, hg, hb) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa)), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => Lv.Pat.walk.then(o, _))) : Lv.Walked}
      %first_back(Ev.Quan.live(q), L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), L.Guard.at(g, j, Con{False{}, path}, xa)) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(_, Con{False{}, path}, o => Lv.Pat.walk.then(o, Walked.back(L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))))) : Lv.Walked}
      %pair_back(L.Pat.walk.first(Ev.Quan.live(q), v => L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => L.Pat.walk.then(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb)), o => Lv.Pat.walk.then(o, Walked.back(L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))), o => then_back(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => _) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), L.Pat.walk.pair(L.Pat.walk.first(Ev.Quan.live(q), v => L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => L.Pat.walk.then(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))))
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Prj{h}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Prj{h}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Prj{h})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Prj{h}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Enu{es}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Enu{es}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Enu{es})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Enu{es}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Lab{k}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Lab{k}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Lab{k})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Lab{k}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Mat{k, h, m}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Mat{k, h, m}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Mat{k, h, m})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Mat{k, h, m}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Efq{}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Efq{}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Efq{})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Efq{}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Eql{a, b, A}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Eql{a, b, A}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Eql{a, b, A})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Eql{a, b, A}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Rfl{}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Rfl{}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Rfl{})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Rfl{}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.fields{} T.Tm.Rwt{e, P, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Rwt{e, P, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.fields{}, g, j, path, T.Tm.Rwt{e, P, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Rwt{e, P, f}), L.Walked.bad{path})
    case L.Pat.hole{} 0n L.Walk.fields{} _:
      %guard_at_back(ns, ds, ks, i, g, j, path, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.hole{}, 0n, L.Walk.fields{}, g, j, path, x)) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, x), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 0n L.Walk.visit{+bad} _:
      %path_is_eq_back(bad, Con{False{}, path}) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(_, u => Lv.Pat.walk(Pat.back(pa), 1n, Lv.Walk.cmp{}, Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, x)), u => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(L.Path.is_eq(bad, Con{False{}, path}), u => _, u => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 0n, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(L.Path.is_eq(bad, Con{False{}, path}), u => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x)), u => _) : Lv.Walked}
      visit_back(L.Path.is_eq(bad, Con{False{}, path}), L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x), L.Pat.walk(pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x))
    case L.Pat.hole{} 0n L.Walk.visit{bad} _:
      {==}
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Var{vi}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Var{vi}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Var{vi})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Var{vi}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Ref{d}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Ref{d}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Ref{d})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Ref{d}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Out{k}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Out{k}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Out{k})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Out{k}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Ann{x, A}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Ann{x, A}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Ann{x, A})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Ann{x, A}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Let{q, v, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Let{q, v, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Let{q, v, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Let{q, v, f}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Typ{q}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Typ{q}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Typ{q})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Typ{q}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Min{a, b}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Min{a, b}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Min{a, b})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Min{a, b}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.All{q, A, B}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.All{q, A, B}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.All{q, A, B})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.All{q, A, B}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Lam{q, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Lam{q, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Lam{q, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Lam{q, f}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.App{q, f, x}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.App{q, f, x}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.App{q, f, x})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.App{q, f, x}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Sig{q, A, B}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Sig{q, A, B}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Sig{q, A, B})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Sig{q, A, B}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Tup{+q, +xa, +xb}:
      (ha, hb) = hx
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Tup{q, xa, xb}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(_, u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Lv.Pat.walk(Pat.back(pa), 1n, Lv.Walk.cmp{}, Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa)), v => Lv.Guard.at(Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa))), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa, hd, hg, ha) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => _, v => Lv.Guard.at(Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, xa))), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %guard_at_back(ns, ds, ks, i, g, j, Con{False{}, path}, xa, hd, hg, ha) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa)), v => _), Con{False{}, path}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.fields{}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, xb))))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb, hd, hg, hb) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(Lv.Pat.walk.first(Ev.Quan.live(q), v => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa)), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => Lv.Pat.walk.then(o, _))) : Lv.Walked}
      %first_back(Ev.Quan.live(q), L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), L.Guard.at(g, j, Con{False{}, path}, xa)) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => Lv.Pat.walk.pair(_, Con{False{}, path}, o => Lv.Pat.walk.then(o, Walked.back(L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))))) : Lv.Walked}
      %pair_back(L.Pat.walk.first(Ev.Quan.live(q), v => L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => L.Pat.walk.then(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb)), o => Lv.Pat.walk.then(o, Walked.back(L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))), o => then_back(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Tup{q, xa, xb})) == Lv.Pat.walk.fields(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), u => _) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Tup{q, xa, xb}), L.Pat.walk.pair(L.Pat.walk.first(Ev.Quan.live(q), v => L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, xa), v => L.Guard.at(g, j, Con{False{}, path}, xa)), Con{False{}, path}, o => L.Pat.walk.then(o, L.Pat.walk(pb, 0n, L.Walk.fields{}, g, j, Con{True{}, path}, xb))))
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Prj{h}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Prj{h}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Prj{h})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Prj{h}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Enu{es}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Enu{es}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Enu{es})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Enu{es}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Lab{k}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Lab{k}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Lab{k})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Lab{k}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Mat{k, h, m}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Mat{k, h, m}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Mat{k, h, m})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Mat{k, h, m}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Efq{}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Efq{}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Efq{})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Efq{}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Eql{a, b, A}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Eql{a, b, A}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Eql{a, b, A})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Eql{a, b, A}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Rfl{}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Rfl{}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Rfl{})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Rfl{}), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.fields{} T.Tm.Rwt{e, P, f}:
      %guard_at_back(ns, ds, ks, i, g, j, path, T.Tm.Rwt{e, P, f}, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.fields{}, g, j, path, T.Tm.Rwt{e, P, f})) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, T.Tm.Rwt{e, P, f}), L.Walked.bad{path})
    case L.Pat.hole{} 1n+(+z) L.Walk.fields{} _:
      %guard_at_back(ns, ds, ks, i, g, j, path, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.hole{}, 1n+z, L.Walk.fields{}, g, j, path, x)) == Lv.Pat.walk.fields(_, u => Lv.Walked.bad{path}) : Lv.Walked}
      fields_back(L.Guard.at(g, j, path, x), L.Walked.bad{path})
    case L.Pat.pair{+pa, +pb} 1n+(+z) L.Walk.visit{+bad} _:
      %path_is_eq_back(bad, Con{False{}, path}) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(_, u => Lv.Pat.walk(Pat.back(pa), 1n, Lv.Walk.cmp{}, Guard.back(ns, ds, g), j, Con{False{}, path}, Mn.Tm.back(ns, x)), u => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(L.Path.is_eq(bad, Con{False{}, path}), u => _, u => Lv.Pat.walk(Pat.back(pb), 0n, Lv.Walk.visit{bad}, Guard.back(ns, ds, g), j, Con{True{}, path}, Mn.Tm.back(ns, x))) : Lv.Walked}
      %walk_back(ns, ds, ks, i, pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x, hd, hg, hx) : {Walked.back(L.Pat.walk(L.Pat.pair{pa, pb}, 1n+z, L.Walk.visit{bad}, g, j, path, x)) == Lv.Pat.walk.visit(L.Path.is_eq(bad, Con{False{}, path}), u => Walked.back(L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x)), u => _) : Lv.Walked}
      visit_back(L.Path.is_eq(bad, Con{False{}, path}), L.Pat.walk(pa, 1n, L.Walk.cmp{}, g, j, Con{False{}, path}, x), L.Pat.walk(pb, 0n, L.Walk.visit{bad}, g, j, Con{True{}, path}, x))
    case L.Pat.hole{} 1n+z L.Walk.visit{bad} _:
      {==}

def pat_cmp_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, +p: L.Pat, +g: L.Guard, +j: Nat, +path: List<&2, Bool>, +x: T.Tm, +hd: Labels.Distinct(ns, ks), +hg: Guard.In(g, ks), +hx: Tm.Agrees(ns, ds, ks, i, x)) -> {L.Pat.cmp(p, g, j, path, x) == Lv.Pat.cmp(Pat.back(p), Guard.back(ns, ds, g), j, path, Mn.Tm.back(ns, x)) : Cmp}:
  %walk_back(ns, ds, ks, i, p, 1n, L.Walk.cmp{}, g, j, path, x, hd, hg, hx) : {L.Pat.cmp(p, g, j, path, x) == Lv.Walked.cmp(_) : Cmp}
  walked_cmp_back(L.Pat.walk(p, 1n, L.Walk.cmp{}, g, j, path, x))

def arg_cmp_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, g: L.Guard, +j: Nat, a: L.Arg, +hd: Labels.Distinct(ns, ks), hg: Guard.In(g, ks), ha: Arg.Agrees(ns, ds, ks, i, a)) -> {L.Arg.cmp(g, j, a) == Lv.Arg.cmp(Guard.back(ns, ds, g), j, Arg.back(ns, a)) : Cmp}:
  match g a:
    case L.Guard{+self, +cols, +tags, +hits} L.Arg{+q, +x}:
      %guard_pat_back(ns, ds, L.Guard{self, cols, tags, hits}, j) : {L.Arg.cmp(L.Guard{self, cols, tags, hits}, j, L.Arg{q, x}) == Lv.Arg.cmp.of(Lv.Cols.at(cols, j), Ev.Quan.live(q), u => Lv.Pat.cmp(_, Lv.Guard{ds, self, cols, Tags.back(tags), Hits.back(ns, hits)}, j, Nil{}, Mn.Tm.back(ns, x))) : Cmp}
      %pat_cmp_back(ns, ds, ks, i, L.Guard.pat(L.Guard{self, cols, tags, hits}, j), L.Guard{self, cols, tags, hits}, j, Nil{}, x, hd, hg, ha) : {L.Arg.cmp(L.Guard{self, cols, tags, hits}, j, L.Arg{q, x}) == Lv.Arg.cmp.of(Lv.Cols.at(cols, j), Ev.Quan.live(q), u => _) : Cmp}
      %cols_at_back(cols, j) : {L.Arg.cmp(L.Guard{self, cols, tags, hits}, j, L.Arg{q, x}) == Lv.Arg.cmp.of(_, Ev.Quan.live(q), u => L.Pat.cmp(L.Guard.pat(L.Guard{self, cols, tags, hits}, j), L.Guard{self, cols, tags, hits}, j, Nil{}, x)) : Cmp}
      arg_cmp_of_back(L.Cols.at(cols, j), Ev.Quan.live(q), L.Pat.cmp(L.Guard.pat(L.Guard{self, cols, tags, hits}, j), L.Guard{self, cols, tags, hits}, j, Nil{}, x))

def descend_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, xs: List<&2, L.Arg>, +g: L.Guard, +j: Nat, +hd: Labels.Distinct(ns, ks), +hg: Guard.In(g, ks), hxs: Args.Agree(ns, ds, ks, i, xs)) -> {L.Arg.descend(xs, g, j) == Lv.Arg.descend(Args.back(ns, xs), Guard.back(ns, ds, g), j) : Cmp}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      (hy, hr) = hxs
      %arg_cmp_back(ns, ds, ks, i, g, j, y, hd, hg, hy) : {L.Arg.descend(Con{y, rest}, g, j) == Lv.Arg.descend.pick(_, u => Lv.Arg.descend(Args.back(ns, rest), Guard.back(ns, ds, g), 1n+j)) : Cmp}
      %descend_back(ns, ds, ks, i, rest, g, 1n+j, hd, hg, hr) : {L.Arg.descend(Con{y, rest}, g, j) == Lv.Arg.descend.pick(L.Arg.cmp(g, j, y), u => _) : Cmp}
      descend_pick_back(L.Arg.cmp(g, j, y), L.Arg.descend(rest, g, 1n+j))

# Calls
# -----

def takes_back(ns: Sh.Names, t: T.Tm) -> {L.Term.takes(t) == Ev.Term.takes(Mn.Tm.back(ns, t)) : Bool}:
  match t:
    case T.Tm.Var{+vi}:
      {==}
    case T.Tm.Ref{+d}:
      {==}
    case T.Tm.Out{+k}:
      {==}
    case T.Tm.Ann{+x, +A}:
      {==}
    case T.Tm.Let{+q, +v, +f}:
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      {==}
    case T.Tm.App{+q, +f, +x}:
      {==}
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      {==}
    case T.Tm.Prj{+h}:
      {==}
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      {==}

def head_back(+ns: Sh.Names, t: T.Tm) -> {Mn.Tm.back(ns, L.Term.head(t)) == Ev.Term.head(Mn.Tm.back(ns, t)) : Bk.Term}:
  match t:
    case T.Tm.Var{+vi}:
      {==}
    case T.Tm.Ref{+d}:
      {==}
    case T.Tm.Out{+k}:
      {==}
    case T.Tm.Ann{+x, +A}:
      {==}
    case T.Tm.Let{+q, +v, +f}:
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      {==}
    case T.Tm.App{+q, +f, +x}:
      head_back(ns, f)
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      {==}
    case T.Tm.Prj{+h}:
      {==}
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      {==}

def args_back(+ns: Sh.Names, t: T.Tm, xs: List<&2, L.Arg>) -> {Args.back(ns, L.Term.args(t, xs)) == Ev.Term.args(Mn.Tm.back(ns, t), Args.back(ns, xs)) : List<&2, Ev.Arg>}:
  match t:
    case T.Tm.Var{+vi}:
      {==}
    case T.Tm.Ref{+d}:
      {==}
    case T.Tm.Out{+k}:
      {==}
    case T.Tm.Ann{+x, +A}:
      {==}
    case T.Tm.Let{+q, +v, +f}:
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      {==}
    case T.Tm.App{+q, +f, +x}:
      args_back(ns, f, Con{L.Arg{q, x}, xs})
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      {==}
    case T.Tm.Prj{+h}:
      {==}
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      {==}

def head_agrees(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm, ht: Tm.Agrees(ns, ds, ks, i, t)) -> Tm.Agrees(ns, ds, ks, i, L.Term.head(t)):
  match t:
    case T.Tm.Var{+vi}:
      ht
    case T.Tm.Ref{+d}:
      ht
    case T.Tm.Out{+k}:
      ht
    case T.Tm.Ann{+x, +A}:
      ht
    case T.Tm.Let{+q, +v, +f}:
      ht
    case T.Tm.Typ{+q}:
      ht
    case T.Tm.Min{+a, +b}:
      ht
    case T.Tm.All{+q, +A, +B}:
      ht
    case T.Tm.Lam{+q, +f}:
      ht
    case T.Tm.App{+q, +f, +x}:
      (hf, hx) = ht
      head_agrees(ns, ds, ks, i, f, hf)
    case T.Tm.Sig{+q, +A, +B}:
      ht
    case T.Tm.Tup{+q, +a, +b}:
      ht
    case T.Tm.Prj{+h}:
      ht
    case T.Tm.Enu{+es}:
      ht
    case T.Tm.Lab{+k}:
      ht
    case T.Tm.Mat{+k, +h, +m}:
      ht
    case T.Tm.Efq{}:
      ht
    case T.Tm.Eql{+a, +b, +A}:
      ht
    case T.Tm.Rfl{}:
      ht
    case T.Tm.Rwt{+e, +P, +f}:
      ht

def args_agree(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm, xs: List<&2, L.Arg>, ht: Tm.Agrees(ns, ds, ks, i, t), hxs: Args.Agree(ns, ds, ks, i, xs)) -> Args.Agree(ns, ds, ks, i, L.Term.args(t, xs)):
  match t:
    case T.Tm.Var{+vi}:
      hxs
    case T.Tm.Ref{+d}:
      hxs
    case T.Tm.Out{+k}:
      hxs
    case T.Tm.Ann{+x, +A}:
      hxs
    case T.Tm.Let{+q, +v, +f}:
      hxs
    case T.Tm.Typ{+q}:
      hxs
    case T.Tm.Min{+a, +b}:
      hxs
    case T.Tm.All{+q, +A, +B}:
      hxs
    case T.Tm.Lam{+q, +f}:
      hxs
    case T.Tm.App{+q, +f, +x}:
      (hf, hx) = ht
      args_agree(ns, ds, ks, i, f, Con{L.Arg{q, x}, xs}, hf, (hx, hxs))
    case T.Tm.Sig{+q, +A, +B}:
      hxs
    case T.Tm.Tup{+q, +a, +b}:
      hxs
    case T.Tm.Prj{+h}:
      hxs
    case T.Tm.Enu{+es}:
      hxs
    case T.Tm.Lab{+k}:
      hxs
    case T.Tm.Mat{+k, +h, +m}:
      hxs
    case T.Tm.Efq{}:
      hxs
    case T.Tm.Eql{+a, +b, +A}:
      hxs
    case T.Tm.Rfl{}:
      hxs
    case T.Tm.Rwt{+e, +P, +f}:
      hxs

# a name that is no def of the book up to the def itself is no live call
def out_called(m: Maybe<&2, Nat>, +i: Nat, -c: Cmp, h: Index.After(m, i)) -> {False{} == Lv.Term.called.at(m, i, u => c) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      (lt, eq) = h
      %Equal.sym(Bool, Nat.is_lt(j, i), False{}, lt) : {False{} == Lv.Bool.or_else(_, u => Lv.Term.called.own(Nat.is_eq(j, i), u => c)) : Bool}
      %Equal.sym(Bool, Nat.is_eq(j, i), False{}, eq) : {False{} == Lv.Term.called.own(_, u => c) : Bool}
      {==}

def called_head_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm, +xs: List<&2, L.Arg>, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, L.Piece>>, +hits: List<&2, L.Hit>, +hd: Labels.Distinct(ns, ks), +hh: Hits.In(hits, ks), ht: Tm.Agrees(ns, ds, ks, i, t), hxs: Args.Agree(ns, ds, ks, i, xs)) -> {L.Term.called.head(t, xs, L.Guard{i, cols, tags, hits}) == Lv.Term.called.head(Mn.Tm.back(ns, t), Args.back(ns, xs), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}) : Bool}:
  match t:
    case T.Tm.Var{+vi}:
      {==}
    case T.Tm.Ref{+d}:
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(ds, Sh.Names.def(ns, d)), Some{d}, ht) : {L.Term.called.head(T.Tm.Ref{d}, xs, L.Guard{i, cols, tags, hits}) == Lv.Term.called.at(_, i, u => Lv.Arg.descend(Args.back(ns, xs), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, 0n)) : Bool}
      %descend_back(ns, ds, ks, i, xs, L.Guard{i, cols, tags, hits}, 0n, hd, hh, hxs) : {L.Term.called.head(T.Tm.Ref{d}, xs, L.Guard{i, cols, tags, hits}) == Lv.Term.called.at(Some{d}, i, u => _) : Bool}
      %called_own_back(Nat.is_eq(d, i), L.Arg.descend(xs, L.Guard{i, cols, tags, hits}, 0n)) : {L.Term.called.head(T.Tm.Ref{d}, xs, L.Guard{i, cols, tags, hits}) == Lv.Bool.or_else(Nat.is_lt(d, i), u => _) : Bool}
      or_else_back(Nat.is_lt(d, i), L.Term.called.own(Nat.is_eq(d, i), u => L.Arg.descend(xs, L.Guard{i, cols, tags, hits}, 0n)))
    case T.Tm.Out{+k}:
      out_called(Lv.Book.index(ds, k), i, Lv.Arg.descend(Args.back(ns, xs), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, 0n), ht)
    case T.Tm.Ann{+x, +A}:
      {==}
    case T.Tm.Let{+q, +v, +f}:
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      {==}
    case T.Tm.App{+q, +f, +x}:
      {==}
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      {==}
    case T.Tm.Prj{+h}:
      {==}
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      {==}

def called_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, +t: T.Tm, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, L.Piece>>, +hits: List<&2, L.Hit>, +hd: Labels.Distinct(ns, ks), +hh: Hits.In(hits, ks), +ht: Tm.Agrees(ns, ds, ks, i, t)) -> {L.Term.called(L.Guard{i, cols, tags, hits}, t) == Lv.Term.called(Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Mn.Tm.back(ns, t)) : Bool}:
  %head_back(ns, t) : {L.Term.called(L.Guard{i, cols, tags, hits}, t) == Lv.Term.called.head(_, Ev.Term.args(Mn.Tm.back(ns, t), Nil{}), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}) : Bool}
  %args_back(ns, t, Nil{}) : {L.Term.called(L.Guard{i, cols, tags, hits}, t) == Lv.Term.called.head(Mn.Tm.back(ns, L.Term.head(t)), _, Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}) : Bool}
  called_head_back(ns, ds, ks, i, L.Term.head(t), L.Term.args(t, Nil{}), cols, tags, hits, hd, hh, head_agrees(ns, ds, ks, i, t, ht), args_agree(ns, ds, ks, i, t, Nil{}, ht, Unit{}))

def node_back(+ns: Sh.Names, t: T.Tm) -> {L.Term.node(t) == Lv.Term.node(Mn.Tm.back(ns, t)) : Bool}:
  match t:
    case T.Tm.Var{vi}:
      {==}
    case T.Tm.Ref{d}:
      {==}
    case T.Tm.Out{k}:
      {==}
    case T.Tm.Ann{x, A}:
      {==}
    case T.Tm.Let{q, v, f}:
      {==}
    case T.Tm.Typ{q}:
      {==}
    case T.Tm.Min{a, b}:
      {==}
    case T.Tm.All{q, A, B}:
      {==}
    case T.Tm.Lam{q, f}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Var{vi2}}:
      %head_back(ns, f) : {L.Term.node(T.Tm.App{q, f, T.Tm.Var{vi2}}) == Ev.Term.takes(_) : Bool}
      takes_back(ns, L.Term.head(f))
    case T.Tm.App{q, +f, T.Tm.Ref{d2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Out{k2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Ann{x2, A2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Let{q2, v2, f2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Typ{q2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Min{a2, b2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.All{q2, A2, B2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Lam{q2, f2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.App{q2, f2, x2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Sig{q2, A2, B2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Tup{q2, a2, b2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Prj{h2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Enu{es2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Lab{k2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Mat{k2, h2, m2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Efq{}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Eql{a2, b2, A2}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Rfl{}}:
      {==}
    case T.Tm.App{q, +f, T.Tm.Rwt{e2, P2, f2}}:
      {==}
    case T.Tm.Sig{q, A, B}:
      {==}
    case T.Tm.Tup{q, a, b}:
      {==}
    case T.Tm.Prj{h}:
      {==}
    case T.Tm.Enu{es}:
      {==}
    case T.Tm.Lab{k}:
      {==}
    case T.Tm.Mat{k, h, m}:
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{a, b, A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{e, P, f}:
      {==}

# Uses
# ----

def uses_back(+ns: Sh.Names, t: T.Tm, +n: Nat) -> {L.Term.uses(t, n) == Lv.Term.uses(Mn.Tm.back(ns, t), n) : Nat}:
  match t:
    case T.Tm.Var{+vi}:
      uses_var_back(Nat.is_eq(n, vi))
    case T.Tm.Ref{+d}:
      {==}
    case T.Tm.Out{+k}:
      {==}
    case T.Tm.Ann{+x, +A}:
      uses_back(ns, x, n)
    case T.Tm.Let{+q, +v, +f}:
      %uses_back(ns, v, n) : {L.Term.uses(T.Tm.Let{q, v, f}, n) == Nat.add(Lv.Nat.when(Ev.Quan.live(q), u => _), Lv.Term.uses(Mn.Tm.back(ns, f), 1n+n)) : Nat}
      %when_back(Ev.Quan.live(q), L.Term.uses(v, n)) : {L.Term.uses(T.Tm.Let{q, v, f}, n) == Nat.add(_, Lv.Term.uses(Mn.Tm.back(ns, f), 1n+n)) : Nat}
      %uses_back(ns, f, 1n+n) : {L.Term.uses(T.Tm.Let{q, v, f}, n) == Nat.add(L.Nat.when(Ev.Quan.live(q), u => L.Term.uses(v, n)), _) : Nat}
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      %uses_back(ns, a, n) : {L.Term.uses(T.Tm.Min{a, b}, n) == Nat.add(_, Lv.Term.uses(Mn.Tm.back(ns, b), n)) : Nat}
      %uses_back(ns, b, n) : {L.Term.uses(T.Tm.Min{a, b}, n) == Nat.add(L.Term.uses(a, n), _) : Nat}
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      uses_back(ns, f, 1n+n)
    case T.Tm.App{+q, +f, +x}:
      %uses_back(ns, f, n) : {L.Term.uses(T.Tm.App{q, f, x}, n) == Nat.add(_, Lv.Nat.when(Ev.Quan.live(q), u => Lv.Term.uses(Mn.Tm.back(ns, x), n))) : Nat}
      %uses_back(ns, x, n) : {L.Term.uses(T.Tm.App{q, f, x}, n) == Nat.add(L.Term.uses(f, n), Lv.Nat.when(Ev.Quan.live(q), u => _)) : Nat}
      %when_back(Ev.Quan.live(q), L.Term.uses(x, n)) : {L.Term.uses(T.Tm.App{q, f, x}, n) == Nat.add(L.Term.uses(f, n), _) : Nat}
      {==}
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      %uses_back(ns, a, n) : {L.Term.uses(T.Tm.Tup{q, a, b}, n) == Nat.add(Lv.Nat.when(Ev.Quan.live(q), u => _), Lv.Term.uses(Mn.Tm.back(ns, b), n)) : Nat}
      %when_back(Ev.Quan.live(q), L.Term.uses(a, n)) : {L.Term.uses(T.Tm.Tup{q, a, b}, n) == Nat.add(_, Lv.Term.uses(Mn.Tm.back(ns, b), n)) : Nat}
      %uses_back(ns, b, n) : {L.Term.uses(T.Tm.Tup{q, a, b}, n) == Nat.add(L.Nat.when(Ev.Quan.live(q), u => L.Term.uses(a, n)), _) : Nat}
      {==}
    case T.Tm.Prj{+h}:
      uses_back(ns, h, n)
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      %uses_back(ns, h, n) : {L.Term.uses(T.Tm.Mat{k, h, m}, n) == Nat.add(_, Lv.Term.uses(Mn.Tm.back(ns, m), n)) : Nat}
      %uses_back(ns, m, n) : {L.Term.uses(T.Tm.Mat{k, h, m}, n) == Nat.add(L.Term.uses(h, n), _) : Nat}
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      %uses_back(ns, e, n) : {L.Term.uses(T.Tm.Rwt{e, P, f}, n) == Nat.add(_, Lv.Term.uses(Mn.Tm.back(ns, f), n)) : Nat}
      %uses_back(ns, f, n) : {L.Term.uses(T.Tm.Rwt{e, P, f}, n) == Nat.add(L.Term.uses(e, n), _) : Nat}
      {==}

# The live check
# --------------

def term_live_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, L.Piece>>, +hits: List<&2, L.Hit>, +top: Bool, +hd: Labels.Distinct(ns, ks), +hh: Hits.In(hits, ks), +ht: Tm.Agrees(ns, ds, ks, i, t), +ha: Tm.Applied(t, top)) -> {L.Term.live(t, L.Guard{i, cols, tags, hits}, top) == Lv.Term.live(Mn.Tm.back(ns, t), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, top) : Bool}:
  match t:
    case T.Tm.Var{+vi}:
      {==}
    case T.Tm.Ref{+d}:
      %called_back(ns, ds, ks, i, T.Tm.Ref{d}, cols, tags, hits, hd, hh, ht) : {L.Term.live(T.Tm.Ref{d}, L.Guard{i, cols, tags, hits}, top) == Lv.Bool.or_else(Bool.not(top), u => _) : Bool}
      or_else_back(Bool.not(top), L.Term.called(L.Guard{i, cols, tags, hits}, T.Tm.Ref{d}))
    case T.Tm.Out{+k}:
      %Equal.sym(Bool, top, False{}, ha) : {L.Term.live(T.Tm.Out{k}, L.Guard{i, cols, tags, hits}, top) == Lv.Bool.or_else(Bool.not(_), u => Lv.Term.called(Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Bk.Term.Ref{k})) : Bool}
      {==}
    case T.Tm.Ann{+x, +A}:
      term_live_back(ns, ds, ks, i, x, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Let{+q, +v, +f}:
      (t1, t2) = ht
      (p1, p2) = ha
      %uses_back(ns, f, 0n) : {L.Term.live(T.Tm.Let{q, v, f}, L.Guard{i, cols, tags, hits}, top) == Lv.Quan.allows(q, _) && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(Mn.Tm.back(ns, v), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %allows_back(q, L.Term.uses(f, 0n)) : {L.Term.live(T.Tm.Let{q, v, f}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(Mn.Tm.back(ns, v), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, v, cols, tags, hits, True{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.Let{q, v, f}, L.Guard{i, cols, tags, hits}, top) == L.Quan.allows(q, L.Term.uses(f, 0n)) && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => _) && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %or_else_back(Bool.not(Ev.Quan.live(q)), L.Term.live(v, L.Guard{i, cols, tags, hits}, True{})) : {L.Term.live(T.Tm.Let{q, v, f}, L.Guard{i, cols, tags, hits}, top) == L.Quan.allows(q, L.Term.uses(f, 0n)) && _ && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, f, cols, Con{None{}, tags}, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.Let{q, v, f}, L.Guard{i, cols, tags, hits}, top) == L.Quan.allows(q, L.Term.uses(f, 0n)) && L.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => L.Term.live(v, L.Guard{i, cols, tags, hits}, True{})) && _ : Bool}
      {==}
    case T.Tm.Typ{+q}:
      {==}
    case T.Tm.Min{+a, +b}:
      (t1, t2) = ht
      (p1, p2) = ha
      %term_live_back(ns, ds, ks, i, a, cols, tags, hits, True{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.Min{a, b}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, b), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, b, cols, tags, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.Min{a, b}, L.Guard{i, cols, tags, hits}, top) == L.Term.live(a, L.Guard{i, cols, tags, hits}, True{}) && _ : Bool}
      {==}
    case T.Tm.All{+q, +A, +B}:
      {==}
    case T.Tm.Lam{+q, +f}:
      %uses_back(ns, f, 0n) : {L.Term.live(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, top) == Lv.Quan.allows(q, _) && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %allows_back(q, L.Term.uses(f, 0n)) : {L.Term.live(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{None{}, tags}), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, f, cols, Con{None{}, tags}, hits, True{}, hd, hh, ht, ha) : {L.Term.live(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, top) == L.Quan.allows(q, L.Term.uses(f, 0n)) && _ : Bool}
      {==}
    case T.Tm.App{+q, +f, +x}:
      (t1, t2) = ht
      (p1, p2) = ha
      %called_back(ns, ds, ks, i, T.Tm.App{q, f, x}, cols, tags, hits, hd, hh, ht) : {L.Term.live(T.Tm.App{q, f, x}, L.Guard{i, cols, tags, hits}, top) == Lv.Bool.or_else(Bool.not(top), u => _) && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, False{}) && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(Mn.Tm.back(ns, x), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      %or_else_back(Bool.not(top), L.Term.called(L.Guard{i, cols, tags, hits}, T.Tm.App{q, f, x})) : {L.Term.live(T.Tm.App{q, f, x}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, False{}) && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(Mn.Tm.back(ns, x), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      %term_live_back(ns, ds, ks, i, f, cols, tags, hits, False{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.App{q, f, x}, L.Guard{i, cols, tags, hits}, top) == L.Bool.or_else(Bool.not(top), u => L.Term.called(L.Guard{i, cols, tags, hits}, T.Tm.App{q, f, x})) && _ && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(Mn.Tm.back(ns, x), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      %term_live_back(ns, ds, ks, i, x, cols, tags, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.App{q, f, x}, L.Guard{i, cols, tags, hits}, top) == L.Bool.or_else(Bool.not(top), u => L.Term.called(L.Guard{i, cols, tags, hits}, T.Tm.App{q, f, x})) && L.Term.live(f, L.Guard{i, cols, tags, hits}, False{}) && Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => _) : Bool}
      %or_else_back(Bool.not(Ev.Quan.live(q)), L.Term.live(x, L.Guard{i, cols, tags, hits}, True{})) : {L.Term.live(T.Tm.App{q, f, x}, L.Guard{i, cols, tags, hits}, top) == L.Bool.or_else(Bool.not(top), u => L.Term.called(L.Guard{i, cols, tags, hits}, T.Tm.App{q, f, x})) && L.Term.live(f, L.Guard{i, cols, tags, hits}, False{}) && _ : Bool}
      {==}
    case T.Tm.Sig{+q, +A, +B}:
      {==}
    case T.Tm.Tup{+q, +a, +b}:
      (t1, t2) = ht
      (p1, p2) = ha
      %term_live_back(ns, ds, ks, i, a, cols, tags, hits, True{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.Tup{q, a, b}, L.Guard{i, cols, tags, hits}, top) == Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => _) && Lv.Term.live(Mn.Tm.back(ns, b), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}) : Bool}
      %or_else_back(Bool.not(Ev.Quan.live(q)), L.Term.live(a, L.Guard{i, cols, tags, hits}, True{})) : {L.Term.live(T.Tm.Tup{q, a, b}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, b), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, b, cols, tags, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.Tup{q, a, b}, L.Guard{i, cols, tags, hits}, top) == L.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => L.Term.live(a, L.Guard{i, cols, tags, hits}, True{})) && _ : Bool}
      {==}
    case T.Tm.Prj{+h}:
      term_live_back(ns, ds, ks, i, h, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Enu{+es}:
      {==}
    case T.Tm.Lab{+k}:
      {==}
    case T.Tm.Mat{+k, +h, +m}:
      (hk, (t1, t2)) = ht
      (p1, p2) = ha
      %term_live_back(ns, ds, ks, i, h, cols, tags, hits, True{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, m), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, m, cols, tags, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, top) == L.Term.live(h, L.Guard{i, cols, tags, hits}, True{}) && _ : Bool}
      {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      {==}
    case T.Tm.Rfl{}:
      {==}
    case T.Tm.Rwt{+e, +P, +f}:
      (t1, t2) = ht
      (p1, p2) = ha
      %term_live_back(ns, ds, ks, i, e, cols, tags, hits, True{}, hd, hh, t1, p1) : {L.Term.live(T.Tm.Rwt{e, P, f}, L.Guard{i, cols, tags, hits}, top) == _ && Lv.Term.live(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}) : Bool}
      %term_live_back(ns, ds, ks, i, f, cols, tags, hits, True{}, hd, hh, t2, p2) : {L.Term.live(T.Tm.Rwt{e, P, f}, L.Guard{i, cols, tags, hits}, top) == L.Term.live(e, L.Guard{i, cols, tags, hits}, True{}) && _ : Bool}
      {==}

def applied_top(t: T.Tm, hp: Tm.Applied(t, False{}), e: {L.Term.takes(L.Term.head(t)) == True{} : Bool}) -> Tm.Applied(t, True{}):
  match t:
    case T.Tm.Var{+vi}:
      hp
    case T.Tm.Ref{+d}:
      hp
    case T.Tm.Out{+k}:
      K.ff(Tm.Applied(T.Tm.Out{k}, True{}), e)
    case T.Tm.Ann{+x, +A}:
      hp
    case T.Tm.Let{+q, +v, +f}:
      hp
    case T.Tm.Typ{+q}:
      hp
    case T.Tm.Min{+a, +b}:
      hp
    case T.Tm.All{+q, +A, +B}:
      hp
    case T.Tm.Lam{+q, +f}:
      hp
    case T.Tm.App{+q, +f, +x}:
      hp
    case T.Tm.Sig{+q, +A, +B}:
      hp
    case T.Tm.Tup{+q, +a, +b}:
      hp
    case T.Tm.Prj{+h}:
      hp
    case T.Tm.Enu{+es}:
      hp
    case T.Tm.Lab{+k}:
      hp
    case T.Tm.Mat{+k, +h, +m}:
      hp
    case T.Tm.Efq{}:
      hp
    case T.Tm.Eql{+a, +b, +A}:
      hp
    case T.Tm.Rfl{}:
      hp
    case T.Tm.Rwt{+e, +P, +f}:
      hp

def tree_app_cong(n: Bool, -a: Bool, -a2: Bool, -b: Bool, -b2: Bool, ea: {n == True{} : Bool} -> {a == a2 : Bool}, eb: {b == b2 : Bool}) -> {L.Term.tree.app(n, u => a, u => b) == Lv.Term.tree.app(n, u => a2, u => b2) : Bool}:
  match n:
    case True{}:
      ea({==})
    case False{}:
      eb

def tree_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, t: T.Tm, +cols: List<&2, Bool>, +tags: List<&2, Maybe<&2, L.Piece>>, +hits: List<&2, L.Hit>, +ps: List<&2, Maybe<&2, L.Piece>>, +hd: Labels.Distinct(ns, ks), +hh: Hits.In(hits, ks), +ht: Tm.Agrees(ns, ds, ks, i, t), +ha: Tm.Applied(t, True{})) -> {L.Term.tree(t, L.Guard{i, cols, tags, hits}, ps) == Lv.Term.tree(Mn.Tm.back(ns, t), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(ps)) : Bool}:
  match t:
    case T.Tm.Var{+vi}:
      term_live_back(ns, ds, ks, i, T.Tm.Var{vi}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Ref{+d}:
      term_live_back(ns, ds, ks, i, T.Tm.Ref{d}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Out{+k}:
      term_live_back(ns, ds, ks, i, T.Tm.Out{k}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Ann{+x, +A}:
      term_live_back(ns, ds, ks, i, T.Tm.Ann{x, A}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Let{+q, +v, +f}:
      term_live_back(ns, ds, ks, i, T.Tm.Let{q, v, f}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Typ{+q}:
      term_live_back(ns, ds, ks, i, T.Tm.Typ{q}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Min{+a, +b}:
      term_live_back(ns, ds, ks, i, T.Tm.Min{a, b}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.All{+q, +A, +B}:
      term_live_back(ns, ds, ks, i, T.Tm.All{q, A, B}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Lam{+q, +f}:
      match ps:
        case Nil{}:
          %uses_back(ns, f, 0n) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Nil{}) == Lv.Quan.allows(q, _) && Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}), Hits.back(ns, hits)}, Tags.back(Nil{})) : Bool}
          %allows_back(q, L.Term.uses(f, 0n)) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Nil{}) == _ && Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, Lv.Cols.add(cols, Ev.Quan.live(q)), Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}), Hits.back(ns, hits)}, Tags.back(Nil{})) : Bool}
          %cols_add_back(cols, Ev.Quan.live(q)) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Nil{}) == L.Quan.allows(q, L.Term.uses(f, 0n)) && Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, _, Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}), Hits.back(ns, hits)}, Tags.back(Nil{})) : Bool}
          %tree_back(ns, ds, ks, i, f, L.Cols.add(cols, Ev.Quan.live(q)), Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, tags}, hits, Nil{}, hd, hh, ht, ha) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Nil{}) == L.Quan.allows(q, L.Term.uses(f, 0n)) && _ : Bool}
          {==}
        case Con{+p, +rest}:
          %uses_back(ns, f, 0n) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Con{p, rest}) == Lv.Quan.allows(q, _) && Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{p, tags}), Hits.back(ns, hits)}, Tags.back(rest)) : Bool}
          %allows_back(q, L.Term.uses(f, 0n)) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Con{p, rest}) == _ && Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(Con{p, tags}), Hits.back(ns, hits)}, Tags.back(rest)) : Bool}
          %tree_back(ns, ds, ks, i, f, cols, Con{p, tags}, hits, rest, hd, hh, ht, ha) : {L.Term.tree(T.Tm.Lam{q, f}, L.Guard{i, cols, tags, hits}, Con{p, rest}) == L.Quan.allows(q, L.Term.uses(f, 0n)) && _ : Bool}
          {==}
    case T.Tm.App{+q, +f, T.Tm.Var{+v}}:
      (t1, t2) = ht
      (p1, p2) = ha
      %head_back(ns, f) : {L.Term.tree(T.Tm.App{q, f, T.Tm.Var{v}}, L.Guard{i, cols, tags, hits}, ps) == Lv.Term.tree.app(Ev.Term.takes(_), u => Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Con{Lv.Tags.at(Tags.back(tags), v), Tags.back(ps)}), u => Lv.Term.live(Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Var{v}}), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      %takes_back(ns, L.Term.head(f)) : {L.Term.tree(T.Tm.App{q, f, T.Tm.Var{v}}, L.Guard{i, cols, tags, hits}, ps) == Lv.Term.tree.app(_, u => Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Con{Lv.Tags.at(Tags.back(tags), v), Tags.back(ps)}), u => Lv.Term.live(Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Var{v}}), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      %tags_at_back(tags, v) : {L.Term.tree(T.Tm.App{q, f, T.Tm.Var{v}}, L.Guard{i, cols, tags, hits}, ps) == Lv.Term.tree.app(L.Term.takes(L.Term.head(f)), u => Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Con{_, Tags.back(ps)}), u => Lv.Term.live(Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Var{v}}), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{})) : Bool}
      tree_app_cong(L.Term.takes(L.Term.head(f)), L.Term.tree(f, L.Guard{i, cols, tags, hits}, Con{L.Tags.at(tags, v), ps}), Lv.Term.tree(Mn.Tm.back(ns, f), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{L.Tags.at(tags, v), ps})), L.Term.live(T.Tm.App{q, f, T.Tm.Var{v}}, L.Guard{i, cols, tags, hits}, True{}), Lv.Term.live(Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Var{v}}), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, True{}), w => tree_back(ns, ds, ks, i, f, cols, tags, hits, Con{L.Tags.at(tags, v), ps}, hd, hh, t1, applied_top(f, p1, w)), term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Var{v}}, cols, tags, hits, True{}, hd, hh, ht, ha))
    case T.Tm.App{+q, +f, T.Tm.Ref{+d2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Ref{d2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Out{+k2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Out{k2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Ann{+x2, +A2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Ann{x2, A2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Let{+q2, +v2, +f2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Let{q2, v2, f2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Typ{+q2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Typ{q2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Min{+a2, +b2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Min{a2, b2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.All{+q2, +A2, +B2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.All{q2, A2, B2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Lam{+q2, +f2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Lam{q2, f2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.App{+q2, +f2, +x2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.App{q2, f2, x2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Sig{+q2, +A2, +B2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Sig{q2, A2, B2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Tup{+q2, +a2, +b2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Tup{q2, a2, b2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Prj{+h2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Prj{h2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Enu{+es2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Enu{es2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Lab{+k2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Lab{k2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Mat{+k2, +h2, +m2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Mat{k2, h2, m2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Efq{}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Efq{}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Eql{+a2, +b2, +A2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Eql{a2, b2, A2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Rfl{}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Rfl{}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.App{+q, +f, T.Tm.Rwt{+e2, +P2, +f2}}:
      term_live_back(ns, ds, ks, i, T.Tm.App{q, f, T.Tm.Rwt{e2, P2, f2}}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Sig{+q, +A, +B}:
      term_live_back(ns, ds, ks, i, T.Tm.Sig{q, A, B}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Tup{+q, +a, +b}:
      term_live_back(ns, ds, ks, i, T.Tm.Tup{q, a, b}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Prj{+h}:
      match ps:
        case Nil{}:
          %cols_add_back(cols, True{}) : {L.Term.tree(T.Tm.Prj{h}, L.Guard{i, cols, tags, hits}, Nil{}) == Lv.Term.tree(Mn.Tm.back(ns, h), Lv.Guard{ds, i, _, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Con{False{}, Nil{}}}}, Con{Some{L.Piece{List.length(&2, Bool, cols), Con{True{}, Nil{}}}}, Nil{}}})) : Bool}
          tree_back(ns, ds, ks, i, h, L.Cols.add(cols, True{}), tags, hits, Con{Some{L.Piece{List.length(&2, Bool, cols), Con{False{}, Nil{}}}}, Con{Some{L.Piece{List.length(&2, Bool, cols), Con{True{}, Nil{}}}}, Nil{}}}, hd, hh, ht, ha)
        case Con{None{}, +rest}:
          tree_back(ns, ds, ks, i, h, cols, tags, hits, Con{None{}, Con{None{}, rest}}, hd, hh, ht, ha)
        case Con{Some{L.Piece{+c, +at}}, +rest}:
          tree_back(ns, ds, ks, i, h, cols, tags, hits, Con{Some{L.Piece{c, Con{False{}, at}}}, Con{Some{L.Piece{c, Con{True{}, at}}}, rest}}, hd, hh, ht, ha)
    case T.Tm.Enu{+es}:
      term_live_back(ns, ds, ks, i, T.Tm.Enu{es}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Lab{+k}:
      term_live_back(ns, ds, ks, i, T.Tm.Lab{k}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Mat{+k, +h, +m}:
      match ps:
        case Nil{}:
          (hk, (t1, t2)) = ht
          (p1, p2) = ha
          %cols_add_back(cols, True{}) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Nil{}) == Lv.Term.tree(Mn.Tm.back(ns, h), Lv.Guard{ds, i, _, Tags.back(tags), Hits.back(ns, Con{L.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits})}, Tags.back(Nil{})) && Lv.Term.tree(Mn.Tm.back(ns, m), Lv.Guard{ds, i, _, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}})) : Bool}
          %tree_back(ns, ds, ks, i, h, L.Cols.add(cols, True{}), tags, Con{L.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}, Nil{}, hd, (hk, hh), t1, p1) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Nil{}) == _ && Lv.Term.tree(Mn.Tm.back(ns, m), Lv.Guard{ds, i, L.Cols.add(cols, True{}), Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}})) : Bool}
          %tree_back(ns, ds, ks, i, m, L.Cols.add(cols, True{}), tags, hits, Con{Some{L.Piece{List.length(&2, Bool, cols), Nil{}}}, Nil{}}, hd, hh, t2, p2) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Nil{}) == L.Term.tree(h, L.Guard{i, L.Cols.add(cols, True{}), tags, Con{L.Hit{List.length(&2, Bool, cols), Nil{}, k}, hits}}, Nil{}) && _ : Bool}
          {==}
        case Con{None{}, +rest}:
          (hk, (t1, t2)) = ht
          (p1, p2) = ha
          %tree_back(ns, ds, ks, i, h, cols, tags, hits, rest, hd, hh, t1, p1) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Con{None{}, rest}) == _ && Lv.Term.tree(Mn.Tm.back(ns, m), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{None{}, rest})) : Bool}
          %tree_back(ns, ds, ks, i, m, cols, tags, hits, Con{None{}, rest}, hd, hh, t2, p2) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Con{None{}, rest}) == L.Term.tree(h, L.Guard{i, cols, tags, hits}, rest) && _ : Bool}
          {==}
        case Con{Some{L.Piece{+c, +at}}, +rest}:
          (hk, (t1, t2)) = ht
          (p1, p2) = ha
          %tree_back(ns, ds, ks, i, h, cols, tags, Con{L.Hit{c, at, k}, hits}, rest, hd, (hk, hh), t1, p1) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Con{Some{L.Piece{c, at}}, rest}) == _ && Lv.Term.tree(Mn.Tm.back(ns, m), Lv.Guard{ds, i, cols, Tags.back(tags), Hits.back(ns, hits)}, Tags.back(Con{Some{L.Piece{c, at}}, rest})) : Bool}
          %tree_back(ns, ds, ks, i, m, cols, tags, hits, Con{Some{L.Piece{c, at}}, rest}, hd, hh, t2, p2) : {L.Term.tree(T.Tm.Mat{k, h, m}, L.Guard{i, cols, tags, hits}, Con{Some{L.Piece{c, at}}, rest}) == L.Term.tree(h, L.Guard{i, cols, tags, Con{L.Hit{c, at, k}, hits}}, rest) && _ : Bool}
          {==}
    case T.Tm.Efq{}:
      {==}
    case T.Tm.Eql{+a, +b, +A}:
      term_live_back(ns, ds, ks, i, T.Tm.Eql{a, b, A}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Rfl{}:
      term_live_back(ns, ds, ks, i, T.Tm.Rfl{}, cols, tags, hits, True{}, hd, hh, ht, ha)
    case T.Tm.Rwt{+e, +P, +f}:
      term_live_back(ns, ds, ks, i, T.Tm.Rwt{e, P, f}, cols, tags, hits, True{}, hd, hh, ht, ha)

# The theorem
# -----------

# where the two checks differ: on a body that is Out{k} alone, for a name k of no def of the
# book up to the def itself, the solver's check gives True and the theory's gives False
def out_differs(ns: Sh.Names, +ds: List<&2, Bk.Def>, +i: Nat, +k: List<&2, Word(8n)>, h: Index.After(Lv.Book.index(ds, k), i)) -> K.P2({L.Def.is_live(i, T.Tm.Out{k}) == True{} : Bool}, {Lv.Def.is_live(ds, i, Mn.Tm.back(ns, T.Tm.Out{k})) == False{} : Bool}):
  ({==}, Equal.sym(Bool, False{}, Lv.Def.is_live(ds, i, Bk.Term.Ref{k}), out_called(Lv.Book.index(ds, k), i, Lv.Arg.descend(Nil{}, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, 0n), h)))

# The solver's live check of the body v of the def at the index i gives what the theory's
# live check gives on the meaning of v in the book ds, when:
# - hd: the names of the labels ks are distinct (Labels.Distinct);
# - hv: v agrees with the names ns and the book ds (Tm.Agrees);
# - ha: no Out{k} of v is read as a whole term (Tm.Applied). Without ha the two checks
#   differ (out_differs)
def live_back(+ns: Sh.Names, +ds: List<&2, Bk.Def>, +ks: List<&2, T.Label>, +i: Nat, v: T.Tm, +hd: Labels.Distinct(ns, ks), +hv: Tm.Agrees(ns, ds, ks, i, v), +ha: Tm.Applied(v, True{})) -> {L.Def.is_live(i, v) == Lv.Def.is_live(ds, i, Mn.Tm.back(ns, v)) : Bool}:
  tree_back(ns, ds, ks, i, v, Nil{}, Nil{}, Nil{}, Nil{}, hd, Unit{}, hv, ha)
