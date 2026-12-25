import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ./meaning.bend as Mg

# Runs of steps
# =============
#
# The rules of the kernel as runs of one step (MF.Run), and runs of a part of a term. Closed terms.

def Ds() -> Data:
  List<&2, Bk.Def>

def Name() -> Data:
  List<&2, Word(8n)>

def Run(-ds: Ds, -t: Bk.Term, -u: Bk.Term) -> Data:
  MF.Run<ds, t, u>

# Runs
# ----

def same(-ds: Ds, -t: Bk.Term) -> Run(ds, t, t):
  MF.Run.refl{{==}}

def trans(-ds: Ds, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Run(ds, a, b), q: Run(ds, b, c)) -> Run(ds, a, c):
  match p:
    case MF.Run.refl{e}:
      %Equal.sym(Bk.Term, a, b, e) : Run(ds, _, c)
      q
    case MF.Run.step{m, s, rest}:
      MF.Run.step{m, s, trans(ds, m, b, c, rest, q)}

def one(-ds: Ds, -t: Bk.Term, u: Bk.Term, p: Th.Par<ds, t, u>) -> Run(ds, t, u):
  MF.Run.step{u, MP.Step.of(ds, t, u, p), MF.Run.refl{{==}}}

# Parts
# -----

def app_f(-ds: Ds, +q: Bk.Quan, +f: Bk.Term, -f2: Bk.Term, +x: Bk.Term, r: Run(ds, f, f2)) -> Run(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}):
  MF.Run.of(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}, Ps.app_f(ds, q, x, f, f2, MF.Run.pars(ds, f, f2, r), f, {==}))

def app_x(-ds: Ds, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, -x2: Bk.Term, r: Run(ds, x, x2)) -> Run(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}):
  MF.Run.of(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}, Ps.app_x(ds, q, f, x, x2, MF.Run.pars(ds, x, x2, r), x, {==}))

def tup_a(-ds: Ds, +q: Bk.Quan, +a: Bk.Term, -a2: Bk.Term, +b: Bk.Term, r: Run(ds, a, a2)) -> Run(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}):
  MF.Run.of(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}, Ps.tup_a(ds, q, b, a, a2, MF.Run.pars(ds, a, a2, r), a, {==}))

def tup_b(-ds: Ds, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -b2: Bk.Term, r: Run(ds, b, b2)) -> Run(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}):
  MF.Run.of(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}, Ps.tup_b(ds, q, a, b, b2, MF.Run.pars(ds, b, b2, r), b, {==}))

def min_a(-ds: Ds, +a: Bk.Term, -a2: Bk.Term, +b: Bk.Term, r: Run(ds, a, a2)) -> Run(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}):
  MF.Run.of(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}, Ps.min_a(ds, b, a, a2, MF.Run.pars(ds, a, a2, r), a, {==}))

def min_b(-ds: Ds, +a: Bk.Term, +b: Bk.Term, -b2: Bk.Term, r: Run(ds, b, b2)) -> Run(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}):
  MF.Run.of(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}, Ps.min_b(ds, a, b, b2, MF.Run.pars(ds, b, b2, r), b, {==}))

def rwt_e(-ds: Ds, +e: Bk.Term, -e2: Bk.Term, +p: Bk.Term, +f: Bk.Term, r: Run(ds, e, e2)) -> Run(ds, Bk.Term.Rwt{e, p, f}, Bk.Term.Rwt{e2, p, f}):
  MF.Run.of(ds, Bk.Term.Rwt{e, p, f}, Bk.Term.Rwt{e2, p, f}, Ps.rwt_e(ds, p, f, e, e2, MF.Run.pars(ds, e, e2, r), e, {==}))

# Rules
# -----

def delta(-ds: Ds, +k: Name, +n: Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, g: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, h: {Th.Term.is_closed(v, 0n) == True{} : Bool}) -> Run(ds, Bk.Term.Ref{k}, v):
  one(ds, Bk.Term.Ref{k}, v, Th.Par.delta{k, n, T, o, g, h, {==}})

def unann(-ds: Ds, +x: Bk.Term, +T: Bk.Term) -> Run(ds, Bk.Term.Ann{x, T}, x):
  one(ds, Bk.Term.Ann{x, T}, x, Th.Par.unann{x, T, P.refl(ds, x), {==}})

def unlet(-ds: Ds, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term) -> Run(ds, Bk.Term.Let{q, v, f}, Ev.Term.inst(f, v)):
  one(ds, Bk.Term.Let{q, v, f}, Ev.Term.inst(f, v), Th.Par.unlet{q, v, v, f, f, P.refl(ds, v), P.refl(ds, f), {==}, {==}})

def beta(-ds: Ds, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +x: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x)):
  one(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x), Th.Par.beta{q, p, f, f, x, x, P.refl(ds, f), P.refl(ds, x), {==}, {==}})

def split(-ds: Ds, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}):
  one(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Th.Par.split{q, r, h, h, a, a, b, b, P.refl(ds, h), P.refl(ds, a), P.refl(ds, b), {==}, {==}})

def hit(-ds: Ds, +q: Bk.Quan, +k: Name, +h: Bk.Term, +m: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, h):
  one(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, h, Th.Par.hit{q, k, h, m, P.refl(ds, h), {==}})

def miss(-ds: Ds, +q: Bk.Quan, +j: Name, +k: Name, +h: Bk.Term, +m: Bk.Term, ne: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> Run(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}}):
  one(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, h, m, m, P.refl(ds, m), ne, {==}, {==}})

def cast(-ds: Ds, +p: Bk.Term, +f: Bk.Term) -> Run(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, p, f}, f):
  one(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, p, f}, f, Th.Par.cast{p, f, P.refl(ds, f), {==}})

def meet(-ds: Ds, +a: Bk.Term, +b: Bk.Term) -> Run(ds, Bk.Term.Min{a, b}, Th.Term.qmin(a, b)):
  one(ds, Bk.Term.Min{a, b}, Th.Term.qmin(a, b), Th.Par.meet{a, a, b, b, P.refl(ds, a), P.refl(ds, b), {==}, {==}})

# Terms that need no index
# ------------------------

def most_l(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(a, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      Kt.le.of_zero(d)
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_l(a, b, d, h)

def most_r(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}) -> {Nat.is_le(b, d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      h
    case 1n+a 0n d:
      Kt.le.of_zero(d)
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_r(a, b, d, h)

def most_i(a: Nat, b: Nat, d: Nat, h: {Nat.is_le(a, d) == True{} : Bool}, g: {Nat.is_le(b, d) == True{} : Bool}) -> {Nat.is_le(Mg.Most(a, b), d) == True{} : Bool}:
  match a b d:
    case 0n b d:
      g
    case 1n+a 0n d:
      h
    case 1n+a 1n+b 0n:
      h
    case 1n+a 1n+b 1n+d:
      most_i(a, b, d, h, g)

def less_up(a: Nat, d: Nat, h: {Nat.is_le(Nat.sub(a, 1n), d) == True{} : Bool}) -> {Nat.is_le(a, 1n+d) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++a:
      (%Kt.sub.zero(a) : {Nat.is_le(_, d) == True{} : Bool}; h)

def less_two(a: Nat, d: Nat, h: {Nat.is_le(Nat.sub(a, 2n), d) == True{} : Bool}) -> {Nat.is_le(a, 2n+d) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++a:
      (%Kt.sub.zero(a) : {Nat.is_le(_, d) == True{} : Bool}; h)

def le_lt(a: Nat, d: Nat, h: {Nat.is_le(1n+a, d) == True{} : Bool}) -> {Nat.is_lt(a, d) == True{} : Bool}:
  match a d:
    case 0n 0n:
      h
    case 0n 1n+d:
      {==}
    case 1n+a 0n:
      h
    case 1n+a 1n+d:
      le_lt(a, d, h)

def loose_closed(+T: Bk.Term, +d: Nat, +h: {Nat.is_le(Mg.Term.loose(T), d) == True{} : Bool}) -> {Th.Term.is_closed(T, d) == True{} : Bool}:
  match T:
    case Bk.Term.Var{i}:
      le_lt(i, d, h)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +A}:
      Kt.and.i(Th.Term.is_closed(x, d), Th.Term.is_closed(A, d), loose_closed(x, d, most_l(Mg.Term.loose(x), Mg.Term.loose(A), d, h)), loose_closed(A, d, most_r(Mg.Term.loose(x), Mg.Term.loose(A), d, h)))
    case Bk.Term.Let{_, +v, +f}:
      Kt.and.i(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), loose_closed(v, d, most_l(Mg.Term.loose(v), Nat.sub(Mg.Term.loose(f), 1n), d, h)), loose_closed(f, 1n+d, less_up(Mg.Term.loose(f), d, most_r(Mg.Term.loose(v), Nat.sub(Mg.Term.loose(f), 1n), d, h))))
    case Bk.Term.Typ{+q}:
      loose_closed(q, d, h)
    case Bk.Term.Min{+a, +b}:
      Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), loose_closed(a, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)), loose_closed(b, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)))
    case Bk.Term.All{_, +A, +B}:
      Kt.and.i(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), loose_closed(A, d, most_l(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), d, h)), loose_closed(B, 1n+d, less_up(Mg.Term.loose(B), d, most_r(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), d, h))))
    case Bk.Term.Lam{_, +f}:
      loose_closed(f, 1n+d, less_up(Mg.Term.loose(f), d, h))
    case Bk.Term.App{_, +a, +b}:
      Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), loose_closed(a, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)), loose_closed(b, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)))
    case Bk.Term.Sig{_, +A, +B}:
      Kt.and.i(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), loose_closed(A, d, most_l(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), d, h)), loose_closed(B, 1n+d, less_up(Mg.Term.loose(B), d, most_r(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n), d, h))))
    case Bk.Term.Tup{_, +a, +b}:
      Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), loose_closed(a, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)), loose_closed(b, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)))
    case Bk.Term.Prj{+a}:
      loose_closed(a, d, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +a, +b}:
      Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), loose_closed(a, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, h)), loose_closed(b, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +A}:
      +hab = most_l(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(A), d, h)
      Kt.and.i(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(A, d),
        Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), loose_closed(a, d, most_l(Mg.Term.loose(a), Mg.Term.loose(b), d, hab)), loose_closed(b, d, most_r(Mg.Term.loose(a), Mg.Term.loose(b), d, hab))),
        loose_closed(A, d, most_r(Mg.Most(Mg.Term.loose(a), Mg.Term.loose(b)), Mg.Term.loose(A), d, h)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +A}:
      +hab = most_l(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(A), d, h)
      Kt.and.i(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, 2n+d)), Th.Term.is_closed(A, d),
        Kt.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, 2n+d), loose_closed(a, d, most_l(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), d, hab)), loose_closed(b, 2n+d, less_two(Mg.Term.loose(b), d, most_r(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n), d, hab)))),
        loose_closed(A, d, most_r(Mg.Most(Mg.Term.loose(a), Nat.sub(Mg.Term.loose(b), 2n)), Mg.Term.loose(A), d, h)))

def tight_closed(+T: Bk.Term, h: {Mg.Term.loose(T) == 0n : Nat}) -> {Th.Term.is_closed(T, 0n) == True{} : Bool}:
  loose_closed(T, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))

# values in place of indexes that a term has not
def tight_subst(+T: Bk.Term, +e: List<&2, Bk.Term>, h: {Mg.Term.loose(T) == 0n : Nat}) -> {Ev.Term.subst(T, e, 0n) == T : Bk.Term}:
  Equal.sym(Bk.Term, T, Ev.Term.subst(T, e, 0n), MS.closed_any(T, e, 0n, tight_closed(T, h)))

# the variable under one more binder, and back
def back(+x: Bk.Term, +y: Bk.Term) -> {Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n) == x : Bk.Term}:
  Equal.trans(Bk.Term, Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n), Ev.Term.shift(x, 0n, 0n), x,
    Equal.sym(Bk.Term, Ev.Term.shift(x, 0n, 0n), Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n), Sb.unshift(x, y, 0n, 0n)),
    Equal.sym(Bk.Term, x, Ev.Term.shift(x, 0n, 0n), Sb.shift_zero(x, 0n)))
