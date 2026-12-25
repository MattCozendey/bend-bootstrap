import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ./meta_subst.bend as MS
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ../ends.bend as En
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./meta_fits.bend as MF
import ./meta_diamond.bend as MD
import ./subst.bend as S
import ./run_type.bend as RT
import ./run_live.bend as RL
import ./run_live_steps.bend as St
import ./run_reduces.bend as RR
import ./run_rewrite.bend as RW
import ./swap_keeps.bend as SK
import ./swap_rule.bend as SR

# Moves of a term: runs and flips
# ===============================
#
# A move takes a closed term of the book to one that it converts with, at each type that it has.

# Moves
# -----

type Moves<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Moves.done{e: {t == u : Bk.Term}}
  Moves.run{m: Bk.Term, r: MF.Run<ds, t, m>, rest: Moves<ds, m, u>}
  Moves.flip{f: Bk.Term, a: Bk.Term, b: Bk.Term, P: Bk.Term, w: SK.Flip<ds, a, b, P>, et: {t == Ev.Term.inst(f, a) : Bk.Term}, rest: Moves<ds, Ev.Term.inst(f, b), u>}

def then(-ds: List<&2, Bk.Def>, -t: Bk.Term, +m: Bk.Term, -u: Bk.Term, x: Moves<ds, t, m>, y: Moves<ds, m, u>) -> Moves<ds, t, u>:
  match x:
    case Moves.done{e}:
      %Equal.sym(Bk.Term, t, m, e) : Moves<ds, _, u>
      y
    case Moves.run{+n, r, rest}:
      Moves.run{n, r, then(ds, n, m, u, rest, y)}
    case Moves.flip{+f, +a, +b, +P, w, et, rest}:
      Moves.flip{f, a, b, P, w, et, then(ds, Ev.Term.inst(f, b), m, u, rest, y)}

def moves_type(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -t: Bk.Term, -u: Bk.Term, x: Moves<ds, t, u>, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, Nil{}, u, T>:
  match x:
    case Moves.done{e}:
      %e : TD.TypedD<ds, Nil{}, _, T>
      p
    case Moves.run{+n, r, rest}:
      moves_type(ds, book, n, u, rest, T, RW.run_typed(ds, book, t, n, r, T, p))
    case Moves.flip{+f, +a, +b, +P, w, +et, rest}:
      moves_type(ds, book, Ev.Term.inst(f, b), u, rest, T, SK.keeps(ds, a, b, P, w, Nil{}, t, T, p, T, {==}, f, 0n, Equal.sym(Bk.Term, t, Ev.Term.inst(f, a), et)))

def conv_then(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: TD.ConvD<ds, a, b>, y: TD.ConvD<ds, b, c>) -> TD.ConvD<ds, a, c>:
  TD.ConvD.of(ds, a, c, MD.conv_trans(ds, a, b, c, TD.ConvD.th(ds, a, b, x), TD.ConvD.th(ds, b, c, y)))

def moves_conv(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, x: Moves<ds, t, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}) -> TD.ConvD<ds, t1, u>:
  match x:
    case Moves.done{+e}:
      %e : TD.ConvD<ds, t1, _>
      %Equal.sym(Bk.Term, t, t1, e1) : TD.ConvD<ds, t1, _>
      TD.ConvD.refl(ds, t1)
    case Moves.run{+n, +r, rest}:
      conv_then(ds, t1, n, u, TD.ConvD{n, (%e1 : MF.Run<ds, _, n>; r), MF.Run.refl{{==}}}, moves_conv(ds, n, u, rest, n, {==}))
    case Moves.flip{+f, +a, +b, +P, +w, +et, rest}:
      conv_then(ds, t1, Ev.Term.inst(f, b), u, (%e1 : TD.ConvD<ds, _, Ev.Term.inst(f, b)>; %Equal.sym(Bk.Term, t, Ev.Term.inst(f, a), et) : TD.ConvD<ds, _, Ev.Term.inst(f, b)>; SK.conv_hole(ds, a, b, P, w, f, 0n)), moves_conv(ds, Ev.Term.inst(f, b), u, rest, Ev.Term.inst(f, b), {==}))

def in_in(+g: Bk.Term, +f: Bk.Term, +a: Bk.Term) -> {Ev.Term.inst(g, Ev.Term.inst(f, a)) == Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(g, 1n, 1n), f), a) : Bk.Term}:
  %Equal.sym(Bk.Term, Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(g, 1n, 1n), f), a), Ev.Term.inst(Ev.Term.subst(Ev.Term.shift(g, 1n, 1n), Con{a, Nil{}}, 1n), Ev.Term.inst(f, a)), MS.inst_subst(Ev.Term.shift(g, 1n, 1n), f, Con{a, Nil{}}, 0n)) : {Ev.Term.inst(g, Ev.Term.inst(f, a)) == _ : Bk.Term}
  %Equal.sym(Bk.Term, Ev.Term.subst(Ev.Term.shift(g, 1n, 1n), Con{a, Nil{}}, 1n), g, TO.under_one(g, a)) : {Ev.Term.inst(g, Ev.Term.inst(f, a)) == Ev.Term.inst(_, Ev.Term.inst(f, a)) : Bk.Term}
  {==}

# a move of a part is one of the whole
def moves_in(+ds: List<&2, Bk.Def>, +g: Bk.Term, -t: Bk.Term, -u: Bk.Term, x: Moves<ds, t, u>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}) -> Moves<ds, Ev.Term.inst(g, t1), Ev.Term.inst(g, u)>:
  match x:
    case Moves.done{+e}:
      %e : Moves<ds, Ev.Term.inst(g, t1), Ev.Term.inst(g, _)>
      %Equal.sym(Bk.Term, t, t1, e1) : Moves<ds, Ev.Term.inst(g, t1), Ev.Term.inst(g, _)>
      Moves.done{{==}}
    case Moves.run{+n, +r, rest}:
      Moves.run{Ev.Term.inst(g, n), RT.run_inst(ds, g, t, n, r, t1, e1), moves_in(ds, g, n, u, rest, n, {==})}
    case Moves.flip{+f, +a, +b, +P, +w, +et, rest}:
      Moves.flip{Ev.Term.inst(Ev.Term.shift(g, 1n, 1n), f), a, b, P, w, (%e1 : {Ev.Term.inst(g, _) == Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(g, 1n, 1n), f), a) : Bk.Term}; %Equal.sym(Bk.Term, t, Ev.Term.inst(f, a), et) : {Ev.Term.inst(g, _) == Ev.Term.inst(Ev.Term.inst(Ev.Term.shift(g, 1n, 1n), f), a) : Bk.Term}; in_in(g, f, a)),
        (%in_in(g, f, b) : Moves<ds, _, Ev.Term.inst(g, u)>; moves_in(ds, g, Ev.Term.inst(f, b), u, rest, Ev.Term.inst(f, b), {==}))}

def shut_in(+t: Bk.Term, +a: Bk.Term, +k: Nat, h: {Th.Term.is_closed(t, k) == True{} : Bool}) -> {t == Ev.Term.subst(t, Con{a, Nil{}}, k) : Bk.Term}:
  %K.add.zero(k) : {t == Ev.Term.subst(t, Con{a, Nil{}}, _) : Bk.Term}
  MS.closed_subst(t, k, Con{a, Nil{}}, 0n, h)

def moves_fun(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +x: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cx: {Th.Term.is_closed(x, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.App{q, t, x}, Bk.Term.App{q, u, x}>:
  %Equal.sym(Bk.Term, x, Ev.Term.subst(x, Con{t, Nil{}}, 0n), shut_in(x, t, 0n, cx)) : Moves<ds, Bk.Term.App{q, t, _}, Bk.Term.App{q, u, x}>
  %Equal.sym(Bk.Term, x, Ev.Term.subst(x, Con{u, Nil{}}, 0n), shut_in(x, u, 0n, cx)) : Moves<ds, Bk.Term.App{q, t, Ev.Term.subst(x, Con{t, Nil{}}, 0n)}, Bk.Term.App{q, u, _}>
  moves_in(ds, Bk.Term.App{q, Bk.Term.Var{0n}, x}, t, u, mv, t, {==})

def moves_arg(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cf: {Th.Term.is_closed(f, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.App{q, f, t}, Bk.Term.App{q, f, u}>:
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{t, Nil{}}, 0n), shut_in(f, t, 0n, cf)) : Moves<ds, Bk.Term.App{q, _, t}, Bk.Term.App{q, f, u}>
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{u, Nil{}}, 0n), shut_in(f, u, 0n, cf)) : Moves<ds, Bk.Term.App{q, Ev.Term.subst(f, Con{t, Nil{}}, 0n), t}, Bk.Term.App{q, _, u}>
  moves_in(ds, Bk.Term.App{q, f, Bk.Term.Var{0n}}, t, u, mv, t, {==})

def moves_lett(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cf: {Th.Term.is_closed(f, 1n) == True{} : Bool}) -> Moves<ds, Bk.Term.Let{q, t, f}, Bk.Term.Let{q, u, f}>:
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{t, Nil{}}, 1n), shut_in(f, t, 1n, cf)) : Moves<ds, Bk.Term.Let{q, t, _}, Bk.Term.Let{q, u, f}>
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{u, Nil{}}, 1n), shut_in(f, u, 1n, cf)) : Moves<ds, Bk.Term.Let{q, t, Ev.Term.subst(f, Con{t, Nil{}}, 1n)}, Bk.Term.Let{q, u, _}>
  moves_in(ds, Bk.Term.Let{q, Bk.Term.Var{0n}, f}, t, u, mv, t, {==})

def moves_fst(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +b: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.Tup{q, t, b}, Bk.Term.Tup{q, u, b}>:
  %Equal.sym(Bk.Term, b, Ev.Term.subst(b, Con{t, Nil{}}, 0n), shut_in(b, t, 0n, cb)) : Moves<ds, Bk.Term.Tup{q, t, _}, Bk.Term.Tup{q, u, b}>
  %Equal.sym(Bk.Term, b, Ev.Term.subst(b, Con{u, Nil{}}, 0n), shut_in(b, u, 0n, cb)) : Moves<ds, Bk.Term.Tup{q, t, Ev.Term.subst(b, Con{t, Nil{}}, 0n)}, Bk.Term.Tup{q, u, _}>
  moves_in(ds, Bk.Term.Tup{q, Bk.Term.Var{0n}, b}, t, u, mv, t, {==})

def moves_snd(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.Tup{q, a, t}, Bk.Term.Tup{q, a, u}>:
  %Equal.sym(Bk.Term, a, Ev.Term.subst(a, Con{t, Nil{}}, 0n), shut_in(a, t, 0n, ca)) : Moves<ds, Bk.Term.Tup{q, _, t}, Bk.Term.Tup{q, a, u}>
  %Equal.sym(Bk.Term, a, Ev.Term.subst(a, Con{u, Nil{}}, 0n), shut_in(a, u, 0n, ca)) : Moves<ds, Bk.Term.Tup{q, Ev.Term.subst(a, Con{t, Nil{}}, 0n), t}, Bk.Term.Tup{q, _, u}>
  moves_in(ds, Bk.Term.Tup{q, a, Bk.Term.Var{0n}}, t, u, mv, t, {==})

def moves_minl(+ds: List<&2, Bk.Def>, +b: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cb: {Th.Term.is_closed(b, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.Min{t, b}, Bk.Term.Min{u, b}>:
  %Equal.sym(Bk.Term, b, Ev.Term.subst(b, Con{t, Nil{}}, 0n), shut_in(b, t, 0n, cb)) : Moves<ds, Bk.Term.Min{t, _}, Bk.Term.Min{u, b}>
  %Equal.sym(Bk.Term, b, Ev.Term.subst(b, Con{u, Nil{}}, 0n), shut_in(b, u, 0n, cb)) : Moves<ds, Bk.Term.Min{t, Ev.Term.subst(b, Con{t, Nil{}}, 0n)}, Bk.Term.Min{u, _}>
  moves_in(ds, Bk.Term.Min{Bk.Term.Var{0n}, b}, t, u, mv, t, {==})

def moves_minr(+ds: List<&2, Bk.Def>, +a: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +ca: {Th.Term.is_closed(a, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.Min{a, t}, Bk.Term.Min{a, u}>:
  %Equal.sym(Bk.Term, a, Ev.Term.subst(a, Con{t, Nil{}}, 0n), shut_in(a, t, 0n, ca)) : Moves<ds, Bk.Term.Min{_, t}, Bk.Term.Min{a, u}>
  %Equal.sym(Bk.Term, a, Ev.Term.subst(a, Con{u, Nil{}}, 0n), shut_in(a, u, 0n, ca)) : Moves<ds, Bk.Term.Min{Ev.Term.subst(a, Con{t, Nil{}}, 0n), t}, Bk.Term.Min{_, u}>
  moves_in(ds, Bk.Term.Min{a, Bk.Term.Var{0n}}, t, u, mv, t, {==})

def moves_rwt(+ds: List<&2, Bk.Def>, +P: Bk.Term, +f: Bk.Term, +t: Bk.Term, +u: Bk.Term, mv: Moves<ds, t, u>, +cP: {Th.Term.is_closed(P, 2n) == True{} : Bool}, +cf: {Th.Term.is_closed(f, 0n) == True{} : Bool}) -> Moves<ds, Bk.Term.Rwt{t, P, f}, Bk.Term.Rwt{u, P, f}>:
  %Equal.sym(Bk.Term, P, Ev.Term.subst(P, Con{t, Nil{}}, 2n), shut_in(P, t, 2n, cP)) : Moves<ds, Bk.Term.Rwt{t, _, f}, Bk.Term.Rwt{u, P, f}>
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{t, Nil{}}, 0n), shut_in(f, t, 0n, cf)) : Moves<ds, Bk.Term.Rwt{t, Ev.Term.subst(P, Con{t, Nil{}}, 2n), _}, Bk.Term.Rwt{u, P, f}>
  %Equal.sym(Bk.Term, P, Ev.Term.subst(P, Con{u, Nil{}}, 2n), shut_in(P, u, 2n, cP)) : Moves<ds, Bk.Term.Rwt{t, Ev.Term.subst(P, Con{t, Nil{}}, 2n), Ev.Term.subst(f, Con{t, Nil{}}, 0n)}, Bk.Term.Rwt{u, _, f}>
  %Equal.sym(Bk.Term, f, Ev.Term.subst(f, Con{u, Nil{}}, 0n), shut_in(f, u, 0n, cf)) : Moves<ds, Bk.Term.Rwt{t, Ev.Term.subst(P, Con{t, Nil{}}, 2n), Ev.Term.subst(f, Con{t, Nil{}}, 0n)}, Bk.Term.Rwt{u, Ev.Term.subst(P, Con{u, Nil{}}, 2n), _}>
  moves_in(ds, Bk.Term.Rwt{Bk.Term.Var{0n}, P, f}, t, u, mv, t, {==})

# a step of Eval is a move
def one(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +u: Bk.Term, s: St.Step<ds, t, u>) -> Moves<ds, t, u>:
  Moves.run{u, MF.Run.of(ds, t, u, RR.step_pars(ds, live, t, u, s, t, {==})), Moves.done{{==}}}

# The form of the swapped term
# ----------------------------

# s has the form of u, and its parts go to those of u
def Front(-rs: List<&2, Sw.Rule>, s: Bk.Term, u: Bk.Term) -> Data:
  match u:
    case Bk.Term.Var{+i}:
      {s == Bk.Term.Var{i} : Bk.Term}
    case Bk.Term.Ref{+k}:
      {s == Bk.Term.Ref{k} : Bk.Term}
    case Bk.Term.Ann{+x2, +T2}:
      Sigma<&2, &2, Bk.Term, x => Sigma<&2, &2, Bk.Term, T => K.P2({s == Bk.Term.Ann{x, T} : Bk.Term}, Sw.Swap<rs, x, x2>)>>
    case Bk.Term.Let{+q, +v2, +f2}:
      Sigma<&2, &2, Bk.Term, v => Sigma<&2, &2, Bk.Term, f => K.P2({s == Bk.Term.Let{q, v, f} : Bk.Term}, K.P2(Sw.Swap<rs, v, v2>, Sw.Swap<rs, f, f2>))>>
    case Bk.Term.Typ{_}:
      {Sw.Term.is_type(s) == True{} : Bool}
    case Bk.Term.Min{+a2, +b2}:
      Sigma<&2, &2, Bk.Term, a => Sigma<&2, &2, Bk.Term, b => K.P2({s == Bk.Term.Min{a, b} : Bk.Term}, K.P2(Sw.Swap<rs, a, a2>, Sw.Swap<rs, b, b2>))>>
    case Bk.Term.All{_, _, _}:
      {Sw.Term.is_type(s) == True{} : Bool}
    case Bk.Term.Lam{+q, +f2}:
      Sigma<&2, &2, Bk.Term, f => K.P2({s == Bk.Term.Lam{q, f} : Bk.Term}, Sw.Swap<rs, f, f2>)>
    case Bk.Term.App{+q, +f2, +x2}:
      Sigma<&2, &2, Bk.Term, f => Sigma<&2, &2, Bk.Term, x => K.P2({s == Bk.Term.App{q, f, x} : Bk.Term}, K.P2(Sw.Swap<rs, f, f2>, Sw.Swap<rs, x, x2>))>>
    case Bk.Term.Sig{_, _, _}:
      {Sw.Term.is_type(s) == True{} : Bool}
    case Bk.Term.Tup{+q, +a2, +b2}:
      Sigma<&2, &2, Bk.Term, a => Sigma<&2, &2, Bk.Term, b => K.P2({s == Bk.Term.Tup{q, a, b} : Bk.Term}, K.P2(Sw.Swap<rs, a, a2>, Sw.Swap<rs, b, b2>))>>
    case Bk.Term.Prj{+h2}:
      Sigma<&2, &2, Bk.Term, h => K.P2({s == Bk.Term.Prj{h} : Bk.Term}, Sw.Swap<rs, h, h2>)>
    case Bk.Term.Enu{_}:
      {Sw.Term.is_type(s) == True{} : Bool}
    case Bk.Term.Lab{+k}:
      {s == Bk.Term.Lab{k} : Bk.Term}
    case Bk.Term.Mat{+k, +h2, +m2}:
      Sigma<&2, &2, Bk.Term, h => Sigma<&2, &2, Bk.Term, m => K.P2({s == Bk.Term.Mat{k, h, m} : Bk.Term}, K.P2(Sw.Swap<rs, h, h2>, Sw.Swap<rs, m, m2>))>>
    case Bk.Term.Efq{}:
      {s == Bk.Term.Efq{} : Bk.Term}
    case Bk.Term.Eql{_, _, _}:
      {Sw.Term.is_type(s) == True{} : Bool}
    case Bk.Term.Rfl{}:
      {s == Bk.Term.Rfl{} : Bk.Term}
    case Bk.Term.Rwt{+e2, +P2, +f2}:
      Sigma<&2, &2, Bk.Term, e => Sigma<&2, &2, Bk.Term, P => Sigma<&2, &2, Bk.Term, f => K.P2({s == Bk.Term.Rwt{e, P, f} : Bk.Term}, K.P2(Sw.Swap<rs, e, e2>, Sw.Swap<rs, f, f2>))>>>

type Pushed<-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, -s: Bk.Term, -u: Bk.Term> is Data:
  Pushed{s2: Bk.Term, m: Moves<ds, s, s2>, g: {RL.Term.good(s2, ds) == True{} : Bool}, h: Front(rs, s2, u)}

def flipped(-ds: List<&2, Bk.Def>, +s: Bk.Term, +b: Bk.Term, +P: Bk.Term, w: SK.Flip<ds, s, b, P>, -u: Bk.Term, x: Moves<ds, b, u>) -> Moves<ds, s, u>:
  Moves.flip{Bk.Term.Var{0n}, s, b, P, w, {==}, x}

def pushed.then(-ds: List<&2, Bk.Def>, -rs: List<&2, Sw.Rule>, +s: Bk.Term, +b: Bk.Term, +P: Bk.Term, w: SK.Flip<ds, s, b, P>, -u: Bk.Term, x: Pushed<ds, rs, b, u>) -> Pushed<ds, rs, s, u>:
  match x:
    case Pushed{+s2, m, g, h}:
      Pushed{s2, flipped(ds, s, b, P, w, s2, m), g, h}

# the call Ev.Term.spine(xs, Bk.Term.Ref{k}) of a rule, at its other side
def turned(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), +i: Nat, +o: Bool, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +bs: List<&2, Sw.Bind>, +b: Bk.Term, +A1: Bk.Term, +R: Bk.Term, +xs: List<&2, Ev.Arg>, at: {Sw.Rules.at(rs, i) == Some{Sw.Rule{o, k, n, bs, b, A1, R}} : Maybe<&2, Sw.Rule>}, +full: {Sw.Binds.take(bs, xs) == True{} : Bool}, +s: Bk.Term, +es: {s == Ev.Term.spine(xs, Bk.Term.Ref{k}) : Bk.Term}, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}) -> SR.Turn<ds, s, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)>:
  %Equal.sym(Bk.Term, s, Ev.Term.spine(xs, Bk.Term.Ref{k}), es) : SR.Turn<ds, _, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)>
  SR.turn(ds, book, live, short, o, k, n, bs, b, A1, R, xs, full, (%at : SR.Holds.or(ds, _); SR.hold_at(ds, rs, i, hold)), T, (%es : TD.TypedD<ds, Nil{}, _, T>; p), (%es : {RL.Term.good(_, ds) == True{} : Bool}; g))

def push.rule(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), -t: Bk.Term, +s: Bk.Term, +b: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, s, T>, x: SR.Turn<ds, s, b>, f: @+p: TD.TypedD<ds, Nil{}, b, T> -> @+g: {RL.Term.good(b, ds) == True{} : Bool} -> Pushed<ds, rs, b, t>) -> Pushed<ds, rs, s, t>:
  match x:
    case SR.Turn{+P, +w, +g}:
      pushed.then(ds, rs, s, b, P, w, t, f(SK.flip.type(ds, Nil{}, s, b, P, w, T, p), g))

# after the flips at its front, s has the form of t
def type_front.at(-rs: List<&2, Sw.Rule>, -s: Bk.Term, b: Bk.Term, hb: {Sw.Term.is_type(b) == True{} : Bool}, hs: {Sw.Term.is_type(s) == True{} : Bool}) -> Front(rs, s, b):
  match b:
    case Bk.Term.Var{+z0}:
      K.ff(Front(rs, s, Bk.Term.Var{z0}), hb)
    case Bk.Term.Ref{+z0}:
      K.ff(Front(rs, s, Bk.Term.Ref{z0}), hb)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Front(rs, s, Bk.Term.Ann{z0, z1}), hb)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Front(rs, s, Bk.Term.Let{z0, z1, z2}), hb)
    case Bk.Term.Typ{+z0}:
      hs
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Front(rs, s, Bk.Term.Min{z0, z1}), hb)
    case Bk.Term.All{+z0, +z1, +z2}:
      hs
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(Front(rs, s, Bk.Term.Lam{z0, z1}), hb)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Front(rs, s, Bk.Term.App{z0, z1, z2}), hb)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      hs
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Front(rs, s, Bk.Term.Tup{z0, z1, z2}), hb)
    case Bk.Term.Prj{+z0}:
      K.ff(Front(rs, s, Bk.Term.Prj{z0}), hb)
    case Bk.Term.Enu{+z0}:
      hs
    case Bk.Term.Lab{+z0}:
      K.ff(Front(rs, s, Bk.Term.Lab{z0}), hb)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(Front(rs, s, Bk.Term.Mat{z0, z1, z2}), hb)
    case Bk.Term.Efq{}:
      K.ff(Front(rs, s, Bk.Term.Efq{}), hb)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      hs
    case Bk.Term.Rfl{}:
      K.ff(Front(rs, s, Bk.Term.Rfl{}), hb)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Front(rs, s, Bk.Term.Rwt{z0, z1, z2}), hb)

def type_front(-rs: List<&2, Sw.Rule>, -s: Bk.Term, +b: Bk.Term, -t: Bk.Term, hb: {Sw.Term.is_type(b) == True{} : Bool}, eu: {t == b : Bk.Term}, hs: {Sw.Term.is_type(s) == True{} : Bool}) -> Front(rs, s, t):
  %Equal.sym(Bk.Term, t, b, eu) : Front(rs, s, _)
  type_front.at(rs, s, b, hb, hs)

def push(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +short: {En.Book.is_short(ds) == True{} : Bool}, +rs: List<&2, Sw.Rule>, +hold: Sw.Rules.Hold(ds, rs), -s0: Bk.Term, -t: Bk.Term, w: Sw.Swap<rs, s0, t>, +s: Bk.Term, +e0: {s == s0 : Bk.Term}, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, s, T>, +g: {RL.Term.good(s, ds) == True{} : Bool}) -> Pushed<ds, rs, s, t>:
  match w:
    case Sw.Swap.rule{+i, +o, +k, +n, +bs, +b, +A1, +R, +xs, +at, +full, +et, +sb}:
      push.rule(ds, book, live, short, rs, hold, t, s, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), T, p, turned(ds, book, live, short, rs, hold, i, o, k, n, bs, b, A1, R, xs, at, full, s, Equal.trans(Bk.Term, s, s0, Ev.Term.spine(xs, Bk.Term.Ref{k}), e0, et), T, p, g),
        (p1 => g1 => push(ds, book, live, short, rs, hold, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), t, sb, Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n), {==}, T, p1, g1)))
    case Sw.Swap.type{+a, +b, +ha, +hb, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, type_front(rs, s, b, t, hb, eu, (%Equal.sym(Bk.Term, s, a, Equal.trans(Bk.Term, s, s0, a, e0, et)) : {Sw.Term.is_type(_) == True{} : Bool}; ha))}
    case Sw.Swap.var{+i, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Var{i}, eu) : Front(rs, s, _); Equal.trans(Bk.Term, s, s0, Bk.Term.Var{i}, e0, et))}
    case Sw.Swap.ref{+k, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, eu) : Front(rs, s, _); Equal.trans(Bk.Term, s, s0, Bk.Term.Ref{k}, e0, et))}
    case Sw.Swap.lab{+k, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, eu) : Front(rs, s, _); Equal.trans(Bk.Term, s, s0, Bk.Term.Lab{k}, e0, et))}
    case Sw.Swap.rfl{+et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, eu) : Front(rs, s, _); Equal.trans(Bk.Term, s, s0, Bk.Term.Rfl{}, e0, et))}
    case Sw.Swap.efq{+et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Efq{}, eu) : Front(rs, s, _); Equal.trans(Bk.Term, s, s0, Bk.Term.Efq{}, e0, et))}
    case Sw.Swap.ann{+x, +x2, +T, +T2, +sx, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Ann{x2, T2}, eu) : Front(rs, s, _); (x, (T, (Equal.trans(Bk.Term, s, s0, Bk.Term.Ann{x, T}, e0, et), sx))))}
    case Sw.Swap.lett{+q, +v, +v2, +f, +f2, +sv, +sf, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Let{q, v2, f2}, eu) : Front(rs, s, _); (v, (f, (Equal.trans(Bk.Term, s, s0, Bk.Term.Let{q, v, f}, e0, et), (sv, sf)))))}
    case Sw.Swap.min{+a, +a2, +b, +b2, +sa, +sb, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Min{a2, b2}, eu) : Front(rs, s, _); (a, (b, (Equal.trans(Bk.Term, s, s0, Bk.Term.Min{a, b}, e0, et), (sa, sb)))))}
    case Sw.Swap.lam{+q, +f, +f2, +sf, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f2}, eu) : Front(rs, s, _); (f, (Equal.trans(Bk.Term, s, s0, Bk.Term.Lam{q, f}, e0, et), sf)))}
    case Sw.Swap.app{+q, +f, +f2, +x, +x2, +sf, +sx, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.App{q, f2, x2}, eu) : Front(rs, s, _); (f, (x, (Equal.trans(Bk.Term, s, s0, Bk.Term.App{q, f, x}, e0, et), (sf, sx)))))}
    case Sw.Swap.tup{+q, +a, +a2, +b, +b2, +sa, +sb, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a2, b2}, eu) : Front(rs, s, _); (a, (b, (Equal.trans(Bk.Term, s, s0, Bk.Term.Tup{q, a, b}, e0, et), (sa, sb)))))}
    case Sw.Swap.prj{+h, +h2, +sh, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Prj{h2}, eu) : Front(rs, s, _); (h, (Equal.trans(Bk.Term, s, s0, Bk.Term.Prj{h}, e0, et), sh)))}
    case Sw.Swap.mat{+k, +h, +h2, +m, +m2, +sh, +sm, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h2, m2}, eu) : Front(rs, s, _); (h, (m, (Equal.trans(Bk.Term, s, s0, Bk.Term.Mat{k, h, m}, e0, et), (sh, sm)))))}
    case Sw.Swap.rwt{+e, +e2, +P, +P2, +f, +f2, +se, +sf, +et, +eu}:
      Pushed{s, Moves.done{{==}}, g, (%Equal.sym(Bk.Term, t, Bk.Term.Rwt{e2, P2, f2}, eu) : Front(rs, s, _); (e, (P, (f, (Equal.trans(Bk.Term, s, s0, Bk.Term.Rwt{e, P, f}, e0, et), (se, sf))))))}
