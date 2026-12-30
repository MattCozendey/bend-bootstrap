# Prims: a Ren on terms and books
# ===============================
#
# Term.ren goes into each part of a term the same way, so it commutes with what
# Eval builds terms with. Only Book.get looks at names, and there r must be a
# swap.

import Base
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../impl.bend as Pm
import ./rn_name.bend as N

# What a Ren does to the parts of Eval
# ------------------------------------

def Env.ren(+r: Pm.Ren, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{Pm.Term.ren(r, t), Env.ren(r, rest)}

def Args.ren(+r: Pm.Ren, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, Pm.Term.ren(r, x)}, Args.ren(r, rest)}

def Def.ren(+r: Pm.Ren, d: Bk.Def) -> Bk.Def:
  match d:
    case Bk.Def{k, T, v, o}:
      Bk.Def{Pm.Ren.name(r, k), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}

def Defs.ren(+r: Pm.Ren, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.ren(r, d), Defs.ren(r, rest)}

def Mdef.ren(+r: Pm.Ren, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case Some{d}:
      Some{Def.ren(r, d)}
    case None{}:
      None{}

def Mt.ren(+r: Pm.Ren, m: Maybe<Bk.Term>) -> Maybe<Bk.Term>:
  match m:
    case Some{t}:
      Some{Pm.Term.ren(r, t)}
    case None{}:
      None{}

def Mmt.ren(+r: Pm.Ren, m: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match m:
    case Some{n}:
      Some{Mt.ren(r, n)}
    case None{}:
      None{}

# Terms
# -----

type ShiftC is Data:
  ShiftC{r: Pm.Ren, d: Nat}

def ShiftC.r(c: ShiftC) -> Pm.Ren:
  match c:
    case ShiftC{r, _}:
      r

def ShiftC.d(c: ShiftC) -> Nat:
  match c:
    case ShiftC{_, d}:
      d

# FACT
def shift(+r: Pm.Ren, t: Bk.Term, +d: Nat, +c: Nat) -> {Pm.Term.ren(r, El.Term.shift(t, d, c)) == El.Term.shift(Pm.Term.ren(r, t), d, c) : Bk.Term}:
  Vt.term.hom_eq_n(~ShiftC, ~Nat, ~(+n => +k => Nat.add(n, k)),
    ~(+x => +k => u => Pm.Term.ren(ShiftC.r(x), El.Term.shift(u, ShiftC.d(x), k))),
    ~(+x => +k => u => El.Term.shift(Pm.Term.ren(ShiftC.r(x), u), ShiftC.d(x), k)),
    ~(+x => +k => +i => Pm.Term.ren(ShiftC.r(x), El.Term.shift(Bk.Term.Var{i}, ShiftC.d(x), k))),
    ~(+x => +k => +i => El.Term.shift(Bk.Term.Var{i}, ShiftC.d(x), k)),
    ~(+x => _ => +j => Bk.Term.Ref{Pm.Ren.name(ShiftC.r(x), j)}),
    ~(+x => _ => +j => Bk.Term.Ref{Pm.Ren.name(ShiftC.r(x), j)}),
    ~(+x => +j => Pm.Ren.name(ShiftC.r(x), j)), ~(+x => +j => Pm.Ren.name(ShiftC.r(x), j)),
    ~(+x => +js => Pm.Ren.names(ShiftC.r(x), js)), ~(+x => +js => Pm.Ren.names(ShiftC.r(x), js)),
    ~(+_ => +_ => +_ => {==}), ~(+_ => +_ => +_ => {==}),
    ~(+_ => +_ => {==}), ~(+_ => +_ => {==}),
    t, ShiftC{r, d}, c, {==}, {==})

# FACT
def sub(+r: Pm.Ren, e: List<&2, Bk.Term>, i: Nat) -> {Pm.Term.ren(r, El.Env.sub(e, i)) == El.Env.sub(Env.ren(r, e), i) : Bk.Term}:
  match e i:
    case Nil{} j:
      {==}
    case Con{x, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      sub(r, rest, j)

def lift.at.ren(lt: Bool, +r: Pm.Ren, +i: Nat, v: Bk.Term) -> {Pm.Term.ren(r, El.Term.lift.at(lt, i, v)) == El.Term.lift.at(lt, i, Pm.Term.ren(r, v)) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def lift(+r: Pm.Ren, +e: List<&2, Bk.Term>, d: Nat, +i: Nat) -> {Pm.Term.ren(r, El.Term.lift(e, d, i)) == El.Term.lift(Env.ren(r, e), d, i) : Bk.Term}:
  match d:
    case 0n:
      sub(r, e, i)
    case 1n+(+p):
      +j = Nat.sub(i, 1n+p)
      +x = El.Env.sub(e, j)
      +lt = Nat.is_lt(i, 1n+p)
      %sub(r, e, j) : {Pm.Term.ren(r, El.Term.lift.at(lt, i, El.Term.shift(x, 1n+p, 0n))) == El.Term.lift.at(lt, i, El.Term.shift(_, 1n+p, 0n)) : Bk.Term}
      %shift(r, x, 1n+p, 0n) : {Pm.Term.ren(r, El.Term.lift.at(lt, i, El.Term.shift(x, 1n+p, 0n))) == El.Term.lift.at(lt, i, _) : Bk.Term}
      lift.at.ren(lt, r, i, El.Term.shift(x, 1n+p, 0n))

type SubstC is Data:
  SubstC{r: Pm.Ren, e: List<&2, Bk.Term>}

def SubstC.r(c: SubstC) -> Pm.Ren:
  match c:
    case SubstC{r, _}:
      r

def SubstC.e(c: SubstC) -> List<&2, Bk.Term>:
  match c:
    case SubstC{_, e}:
      e

# FACT
def subst(+r: Pm.Ren, t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> {Pm.Term.ren(r, El.Term.subst(t, e, d)) == El.Term.subst(Pm.Term.ren(r, t), Env.ren(r, e), d) : Bk.Term}:
  Vt.term.hom_eq_n(~SubstC, ~Nat, ~(+n => +k => Nat.add(n, k)),
    ~(+x => +k => u => Pm.Term.ren(SubstC.r(x), El.Term.subst(u, SubstC.e(x), k))),
    ~(+x => +k => u => El.Term.subst(Pm.Term.ren(SubstC.r(x), u), Env.ren(SubstC.r(x), SubstC.e(x)), k)),
    ~(+x => +k => +i => Pm.Term.ren(SubstC.r(x), El.Term.lift(SubstC.e(x), k, i))),
    ~(+x => +k => +i => El.Term.lift(Env.ren(SubstC.r(x), SubstC.e(x)), k, i)),
    ~(+x => _ => +j => Bk.Term.Ref{Pm.Ren.name(SubstC.r(x), j)}),
    ~(+x => _ => +j => Bk.Term.Ref{Pm.Ren.name(SubstC.r(x), j)}),
    ~(+x => +j => Pm.Ren.name(SubstC.r(x), j)), ~(+x => +j => Pm.Ren.name(SubstC.r(x), j)),
    ~(+x => +js => Pm.Ren.names(SubstC.r(x), js)), ~(+x => +js => Pm.Ren.names(SubstC.r(x), js)),
    ~(+x => +k => +i => lift(SubstC.r(x), SubstC.e(x), k, i)), ~(+_ => +_ => +_ => {==}),
    ~(+_ => +_ => {==}), ~(+_ => +_ => {==}),
    t, SubstC{r, e}, d, {==}, {==})

# FACT
def inst(+r: Pm.Ren, f: Bk.Term, +v: Bk.Term) -> {Pm.Term.ren(r, El.Term.inst(f, v)) == El.Term.inst(Pm.Term.ren(r, f), Pm.Term.ren(r, v)) : Bk.Term}:
  subst(r, f, [v], 0n)

# FACT
def head(+r: Pm.Ren, t: Bk.Term) -> {Pm.Term.ren(r, El.Term.head(t)) == El.Term.head(Pm.Term.ren(r, t)) : Bk.Term}:
  Vt.term.app_ind(~(@+r0: Pm.Ren -> Sk.P2(Bk.Term, Bk.Term)),
    ~(u => +r0 => (Pm.Term.ren(r0, El.Term.head(u)), El.Term.head(Pm.Term.ren(r0, u)))),
    ~(u => +r0 => (Pm.Term.ren(r0, u), Pm.Term.ren(r0, u))),
    ~(_ => p => @+r0: Pm.Ren -> {Sk.p2.fst(Bk.Term, Bk.Term, p(r0)) == Sk.p2.snd(Bk.Term, Bk.Term, p(r0)) : Bk.Term}),
    ~(_ => _ => {==}), ~(_ => _ => _ => ih => +r0 => ih(r0)), {==}, t)(r)

# FACT
def args(+r: Pm.Ren, t: Bk.Term, +xs: List<&2, El.Arg>) -> {Args.ren(r, El.Term.args(t, xs)) == El.Term.args(Pm.Term.ren(r, t), Args.ren(r, xs)) : List<&2, El.Arg>}:
  Vt.term.app_ind(~(@+r0: Pm.Ren -> @+ys: List<&2, El.Arg> -> Sk.P2(List<&2, El.Arg>, List<&2, El.Arg>)),
    ~(u => +r0 => +ys => (Args.ren(r0, El.Term.args(u, ys)), El.Term.args(Pm.Term.ren(r0, u), Args.ren(r0, ys)))),
    ~(_ => +r0 => +ys => (Args.ren(r0, ys), Args.ren(r0, ys))),
    ~(_ => p => @+r0: Pm.Ren -> @+ys: List<&2, El.Arg> -> {Sk.p2.fst(List<&2, El.Arg>, List<&2, El.Arg>, p(r0, ys)) == Sk.p2.snd(List<&2, El.Arg>, List<&2, El.Arg>, p(r0, ys)) : List<&2, El.Arg>}),
    ~(_ => _ => _ => {==}), ~(+q => _ => +x => ih => +r0 => +ys => ih(r0, Con{El.Arg{q, x}, ys})), {==}, t)(r, xs)

# FACT
def spine(+r: Pm.Ren, xs: List<&2, El.Arg>, +t: Bk.Term) -> {Pm.Term.ren(r, El.Term.spine(xs, t)) == El.Term.spine(Args.ren(r, xs), Pm.Term.ren(r, t)) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{El.Arg{+q, +x}, +rest}:
      spine(r, rest, Bk.Term.App{q, t, x})

def is_data.tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  iha: @+r: Pm.Ren -> {El.Term.is_data(Pm.Term.ren(r, a)) == El.Term.is_data(a) : Bool},
  ihb: @+r: Pm.Ren -> {El.Term.is_data(Pm.Term.ren(r, b)) == El.Term.is_data(b) : Bool},
  +r: Pm.Ren) -> {El.Term.is_data(Pm.Term.ren(r, Bk.Term.Tup{q, a, b})) == El.Term.is_data(Bk.Term.Tup{q, a, b}) : Bool}:
  Sk.cong2(Bool, Bool, Bool, u => v => Bool.and(Bool.or(Bool.not(El.Quan.live(q)), u), v),
    El.Term.is_data(Pm.Term.ren(r, a)), El.Term.is_data(a), El.Term.is_data(Pm.Term.ren(r, b)), El.Term.is_data(b), iha(r), ihb(r))

# FACT
def is_data(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_data(Pm.Term.ren(r, t)) == El.Term.is_data(t) : Bool}:
  Vt.term.tup_ind(~(@+r0: Pm.Ren -> Sk.P2(Bool, Bool)),
    ~(u => +r0 => (El.Term.is_data(Pm.Term.ren(r0, u)), El.Term.is_data(u))),
    ~(u => _ => (El.Term.is_data(u), El.Term.is_data(u))),
    ~(_ => p => @+r0: Pm.Ren -> {Sk.p2.fst(Bool, Bool, p(r0)) == Sk.p2.snd(Bool, Bool, p(r0)) : Bool}),
    ~(_ => _ => {==}),
    ~is_data.tup, {==}, t)(r)

# FACT
def is_former(+r: Pm.Ren, t: Bk.Term) -> {El.Term.is_former(Pm.Term.ren(r, t)) == El.Term.is_former(t) : Bool}:
  Vt.term.app_ind(~(@+r0: Pm.Ren -> Sk.P2(Bool, Bool)),
    ~(u => +r0 => (El.Term.is_former(Pm.Term.ren(r0, u)), El.Term.is_former(u))),
    ~(u => _ => (El.Term.is_former(u), El.Term.is_former(u))),
    ~(_ => p => @+r0: Pm.Ren -> {Sk.p2.fst(Bool, Bool, p(r0)) == Sk.p2.snd(Bool, Bool, p(r0)) : Bool}),
    ~(_ => _ => {==}), ~(_ => _ => _ => _ => _ => {==}), {==}, t)(r)

# FACT
def takes(+r: Pm.Ren, t: Bk.Term) -> {El.Term.takes(Pm.Term.ren(r, t)) == El.Term.takes(t) : Bool}:
  Vt.term.app_ind(~(@+r0: Pm.Ren -> Sk.P2(Bool, Bool)),
    ~(u => +r0 => (El.Term.takes(Pm.Term.ren(r0, u)), El.Term.takes(u))),
    ~(u => _ => (El.Term.takes(u), El.Term.takes(u))),
    ~(_ => p => @+r0: Pm.Ren -> {Sk.p2.fst(Bool, Bool, p(r0)) == Sk.p2.snd(Bool, Bool, p(r0)) : Bool}),
    ~(_ => _ => {==}), ~(_ => _ => _ => _ => _ => {==}), {==}, t)(r)

# Books
# -----

def get.if.ren(b: Bool, +r: Pm.Ren, d: Bk.Def, m: Maybe<Bk.Def>) -> {El.Book.get.if(b, Def.ren(r, d), Mdef.ren(r, m)) == Mdef.ren(r, El.Book.get.if(b, d, m)) : Maybe<Bk.Def>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT
def get(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> {El.Book.get(Defs.ren(r, ds), Pm.Ren.name(r, k)) == Mdef.ren(r, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(Pm.Ren.name(r, n), Pm.Ren.name(r, k)), Sd.Name.is_eq(n, k), N.inj(r, h, n, k)) :
        {El.Book.get.if(_, Bk.Def{Pm.Ren.name(r, n), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}, El.Book.get(Defs.ren(r, rest), Pm.Ren.name(r, k))) == Mdef.ren(r, El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, El.Book.get(rest, k))) : Maybe<Bk.Def>}
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(Defs.ren(r, rest), Pm.Ren.name(r, k)), Mdef.ren(r, El.Book.get(rest, k)), get(r, h, rest, k)) :
        {El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{Pm.Ren.name(r, n), Pm.Term.ren(r, T), Pm.Term.ren(r, v), o}, _) == Mdef.ren(r, El.Book.get.if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, El.Book.get(rest, k))) : Maybe<Bk.Def>}
      get.if.ren(Sd.Name.is_eq(n, k), r, Bk.Def{n, T, v, o}, El.Book.get(rest, k))

type InvC is Data:
  InvC{r: Pm.Ren, ok: N.Ok(r)}

def InvC.r(c: InvC) -> Pm.Ren:
  match c:
    case InvC{r, _}:
      r

def InvC.ok(c: InvC) -> N.Ok(InvC.r(c)):
  match c:
    case InvC{_, ok}:
      ok

# FACT: r undoes itself on a term
def term.inv(+r: Pm.Ren, +ok: N.Ok(r), t: Bk.Term) -> {Pm.Term.ren(r, Pm.Term.ren(r, t)) == t : Bk.Term}:
  Vt.term.hom_eq_n(~InvC, ~Unit, ~(_ => _ => Unit{}),
    ~(+c => _ => u => Pm.Term.ren(InvC.r(c), Pm.Term.ren(InvC.r(c), u))),
    ~(_ => _ => u => u),
    ~(_ => _ => +i => Bk.Term.Var{i}), ~(_ => _ => +i => Bk.Term.Var{i}),
    ~(+c => _ => +j => Bk.Term.Ref{Pm.Ren.name(InvC.r(c), Pm.Ren.name(InvC.r(c), j))}), ~(_ => _ => +j => Bk.Term.Ref{j}),
    ~(+c => +j => Pm.Ren.name(InvC.r(c), Pm.Ren.name(InvC.r(c), j))), ~(_ => +j => j),
    ~(+c => +js => Pm.Ren.names(InvC.r(c), Pm.Ren.names(InvC.r(c), js))), ~(_ => +js => js),
    ~(+_ => +_ => +_ => {==}),
    ~(+c => _ => +j => Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Ref{z}, Pm.Ren.name(InvC.r(c), Pm.Ren.name(InvC.r(c), j)), j, N.inv(InvC.r(c), InvC.ok(c), j))),
    ~(+c => +j => N.inv(InvC.r(c), InvC.ok(c), j)),
    ~(+c => +js => N.names.inv(InvC.r(c), InvC.ok(c), js)),
    t, InvC{r, ok}, Unit{}, {==}, {==})

# FACT: r undoes itself on a book
def defs.inv(+r: Pm.Ren, +h: N.Ok(r), ds: List<&2, Bk.Def>) -> {Defs.ren(r, Defs.ren(r, ds)) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      %Equal.sym(List<&2, Word(8n)>, Pm.Ren.name(r, Pm.Ren.name(r, n)), n, N.inv(r, h, n)) : {Con{Bk.Def{_, Pm.Term.ren(r, Pm.Term.ren(r, T)), Pm.Term.ren(r, Pm.Term.ren(r, v)), o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, T)), T, term.inv(r, h, T)) : {Con{Bk.Def{n, _, Pm.Term.ren(r, Pm.Term.ren(r, v)), o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(Bk.Term, Pm.Term.ren(r, Pm.Term.ren(r, v)), v, term.inv(r, h, v)) : {Con{Bk.Def{n, T, _, o}, Defs.ren(r, Defs.ren(r, rest))} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      %Equal.sym(List<&2, Bk.Def>, Defs.ren(r, Defs.ren(r, rest)), rest, defs.inv(r, h, rest)) : {Con{Bk.Def{n, T, v, o}, _} == Con{Bk.Def{n, T, v, o}, rest} : List<&2, Bk.Def>}
      {==}

# Names
# -----

# FACT: the names of the swap of t are the swaps of its names
def names(+r: Pm.Ren, t: Bk.Term, +ns: List<&2, List<&2, Word(8n)>>) -> {Pm.Term.names(Pm.Term.ren(r, t), Pm.Ren.names(r, ns)) == Pm.Ren.names(r, Pm.Term.names(t, ns)) : List<&2, List<&2, Word(8n)>>}:
  match t:
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      names(r, x, ns)
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, v), _) == Pm.Ren.names(r, Pm.Term.names(v, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, v, Pm.Term.names(f, ns))
    case Bk.Term.Typ{+q}:
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.All{+q, +A, +B}:
      {==}
    case Bk.Term.Lam{+q, +f}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q0{}, +f, +x}:
      names(r, f, ns)
    case Bk.Term.App{Bk.Quan.Q1{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.App{Bk.Quan.Q2{}, +f, +x}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, x), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(x, ns)), names(r, x, ns)) : {Pm.Term.names(Pm.Term.ren(r, f), _) == Pm.Ren.names(r, Pm.Term.names(f, Pm.Term.names(x, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, f, Pm.Term.names(x, ns))
    case Bk.Term.Sig{+q, +A, +B}:
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, b), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(b, ns)), names(r, b, ns)) : {Pm.Term.names(Pm.Term.ren(r, a), _) == Pm.Ren.names(r, Pm.Term.names(a, Pm.Term.names(b, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, a, Pm.Term.names(b, ns))
    case Bk.Term.Prj{+h}:
      names(r, h, ns)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, m), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(m, ns)), names(r, m, ns)) : {Pm.Term.names(Pm.Term.ren(r, h), _) == Pm.Ren.names(r, Pm.Term.names(h, Pm.Term.names(m, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, h, Pm.Term.names(m, ns))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(Pm.Term.ren(r, f), Pm.Ren.names(r, ns)), Pm.Ren.names(r, Pm.Term.names(f, ns)), names(r, f, ns)) : {Pm.Term.names(Pm.Term.ren(r, e), _) == Pm.Ren.names(r, Pm.Term.names(e, Pm.Term.names(f, ns))) : List<&2, List<&2, Word(8n)>>}
      names(r, e, Pm.Term.names(f, ns))

def add.if.ren(b: Bool, +r: Pm.Ren, +m: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>,
  ih: {Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(rest, n)) : List<&2, List<&2, Word(8n)>>}) ->
  {Pm.Names.add.if(b, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add.if(b, m, rest, u => Pm.Names.add(rest, n))) : List<&2, List<&2, Word(8n)>>}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(rest, n)), ih) :
        {Con{Pm.Ren.name(r, m), _} == Pm.Ren.names(r, Con{m, Pm.Names.add(rest, n)}) : List<&2, List<&2, Word(8n)>>}
      {==}

# FACT
def add.ren(+r: Pm.Ren, +h: N.Ok(r), ms: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>) ->
  {Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)) == Pm.Ren.names(r, Pm.Names.add(ms, n)) : List<&2, List<&2, Word(8n)>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +rest}:
      +x = Pm.Ren.name(r, m)
      +y = Pm.Ren.name(r, n)
      +eq = Equal.trans(Bool, Sd.Name.same(x, y), Sd.Name.is_eq(x, y), Sd.Name.is_eq(m, n), Np.name.and(x, True{}, y), N.inj(r, h, m, n))
      %Equal.trans(Bool, Sd.Name.same(m, n), Sd.Name.is_eq(m, n), Sd.Name.same(x, y), Np.name.and(m, True{}, n),
        Equal.sym(Bool, Sd.Name.same(x, y), Sd.Name.is_eq(m, n), eq)) :
        {Pm.Names.add.if(_, Pm.Ren.name(r, m), Pm.Ren.names(r, rest), u => Pm.Names.add(Pm.Ren.names(r, rest), Pm.Ren.name(r, n))) == Pm.Ren.names(r, Pm.Names.add(Con{m, rest}, n)) : List<&2, List<&2, Word(8n)>>}
      add.if.ren(Sd.Name.same(m, n), r, m, rest, n, add.ren(r, h, rest, n))

# FACT
def join.ren(+r: Pm.Ren, +h: N.Ok(r), ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>) ->
  {Pm.Names.join(Pm.Ren.names(r, ns), Pm.Ren.names(r, ms)) == Pm.Ren.names(r, Pm.Names.join(ns, ms)) : List<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.add(Pm.Ren.names(r, ms), Pm.Ren.name(r, n)), Pm.Ren.names(r, Pm.Names.add(ms, n)), add.ren(r, h, ms, n)) : {Pm.Names.join(Pm.Ren.names(r, rest), _) == Pm.Ren.names(r, Pm.Names.join(rest, Pm.Names.add(ms, n))) : List<&2, List<&2, Word(8n)>>}
      join.ren(r, h, rest, Pm.Names.add(ms, n))
