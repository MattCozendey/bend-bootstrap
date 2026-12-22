# flat: what a variable as an argument costs
# ==========================================
#
# A case tree that gets a variable: the code opens the environment list up to the variable, puts
# it in front of the arguments that wait, and cuts the list down to what the tree needs
# (Nv.Call.arg.code). All of this is one run of steps (weight_ops.bend).

import Base
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_kit.bend as Kw
import ./weight_ops.bend as Os
import ./weight_trim.bend as Tr

def Le(a: Nat, b: Nat) -> Data:
  Pc.Le(a, b)

# States
# ------

# where a run of steps stands (Tr.At)
type Sx is Data:
  Sx{ops: Tr.Steps(), n: Nat, x: Nat, env: Os.Env(), l: Bool, more: Os.Env()}

def Sx.ops(s: Sx) -> Tr.Steps():
  match s:
    case Sx{ops, _, _, _, _, _}:
      ops

def Sx.n(s: Sx) -> Nat:
  match s:
    case Sx{_, n, _, _, _, _}:
      n

def Sx.env(s: Sx) -> Os.Env():
  match s:
    case Sx{_, _, _, env, _, _}:
      env

def Run(+z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx) -> Data:
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      Tr.At(z, env0, late, ops, n, x, env, l, more)

# the bytes so far, with those that the new cells will take
def Spent(+z: Pc.Size, s: Sx) -> Nat:
  match s:
    case Sx{_, _, x, _, l, _}:
      Nat.add(x, Tr.Late(l, z))

# a can be the entry of a list; a is a list
def Entry(+a: Cd.Atom, +env: Os.Env(), +z: Pc.Size) -> Data:
  K.P2(Pc.Ok(Ws.Atom.is_old(a, Os.size(env))), Le(By.Atom.price(a, env, Tr.R(z)), Tr.Most(z)))

def Listed(+a: Cd.Atom, +env: Os.Env(), +z: Pc.Size) -> Data:
  K.P2(Pc.Ok(Ws.Atom.is_old(a, Os.size(env))), Pc.Is.list(By.Atom.know(a, env), z))

def entry.with(+a: Cd.Atom, +env: Os.Env(), +more: Os.Env(), +z: Pc.Size, h: Entry(a, env, z)) -> Entry(a, Os.with(env, more), z):
  (+u, v) = h
  (Tr.old.with(a, env, more, u), (%Equal.sym(By.Know, By.Atom.know(a, Os.with(env, more)), By.Atom.know(a, env), Os.know.old(a, env, more, u)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); v))

def listed.with(+a: Cd.Atom, +env: Os.Env(), +more: Os.Env(), +z: Pc.Size, h: Listed(a, env, z)) -> Listed(a, Os.with(env, more), z):
  (+u, v) = h
  (Tr.old.with(a, env, more, u), (%Equal.sym(By.Know, By.Atom.know(a, Os.with(env, more)), By.Atom.know(a, env), Os.know.old(a, env, more, u)) : Pc.Is.list(_, z); v))

# Steps
# -----

# the list with a before b
def Sx.con(+a: Cd.Atom, +b: Cd.Atom, +z: Pc.Size, s: Sx) -> Sx:
  match s:
    case Sx{ops, n, x, +env, l, more}:
      +new = {[By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}] : Os.Env()}
      Sx{Con{Nv.Op.con{a, b}, ops}, 1n+n, Nat.add(x, Nat.add(Nat.add(6n, Nat.mul(2n, Tr.R(z))), Nat.add(Tr.Late(l, z), Nat.add(By.Atom.price(a, env, Tr.R(z)), By.Atom.price(b, env, Tr.R(z)))))), Os.with(env, new), False{}, Os.with(more, new)}

def Made(+a: Cd.Atom, +b: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +s: Sx) -> Data:
  K.P2(Run(z, env0, late, Sx.con(a, b, z, s)), K.P2(Listed(Cd.Atom.loc{Sx.n(s)}, Sx.env(Sx.con(a, b, z, s)), z), Le(Spent(z, Sx.con(a, b, z, s)), Nat.add(Spent(z, s), Nat.add(23n, Nat.mul(2n, Tr.R(z)))))))

def con(+a: Cd.Atom, +b: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, h: Run(z, env0, late, s), ea: Entry(a, Sx.env(s), z), lb: Listed(b, Sx.env(s), z)) -> Made(a, b, z, env0, late, s):
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      (_, +pa) = ea
      (_, +ib) = lb
      +h0 = {h : Tr.At(z, env0, late, ops, n, x, env, l, more)}
      +u = {By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)} : By.Know}
      +py = By.Atom.price(a, env, Tr.R(z))
      +pb = By.Atom.price(b, env, Tr.R(z))
      +sz = Tr.at.size(z, env0, late, ops, n, x, env, l, more, h0)
      (Tr.at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.con{a, b}, Nat.add(x, Nat.add(Nat.add(6n, Nat.mul(2n, Tr.R(z))), Nat.add(Tr.Late(l, z), Nat.add(py, pb)))), [u], False{}, h0, {==}, {==}),
        ((Tr.new.old(env, u, Nil{}, n, sz), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{n}, Os.with(env, [u])), u, Os.know.here(env, u, Nil{}, n, sz)) : Pc.Is.list(_, z); (pa, ib))),
          Li.lin([py, Tr.Most(z), pb, x, Tr.R(z), Tr.Late(l, z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{7n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}}, {==}, (pa, (Tr.most.small(z), (Tr.list.seven(By.Atom.know(b, env), z, ib), {==}))))))

def con.entry(+a: Cd.Atom, +b: Cd.Atom, +z: Pc.Size, +c: Cd.Atom, s: Sx, h: Entry(c, Sx.env(s), z)) -> Entry(c, Sx.env(Sx.con(a, b, z, s)), z):
  match s:
    case Sx{_, _, _, +env, _, _}:
      entry.with(c, env, [By.Know.list{By.Atom.know(a, env), By.Atom.know(b, env)}], z, h)

# the list e opened: its head and its tail are the values n and n + 1
def Sx.open(+e: Cd.Atom, +u: By.Know, +v: By.Know, +x2: Nat, +l2: Bool, s: Sx) -> Sx:
  match s:
    case Sx{ops, n, _, env, _, more}:
      Sx{Con{Nv.Op.open{e}, ops}, 2n+n, x2, Os.with(env, [u, v]), l2, Os.with(more, [u, v])}

def Open(-P: Type, +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +s: Sx) -> Type:
  @+u: By.Know -> @+v: By.Know -> @+x2: Nat -> @+l2: Bool -> @+h: Run(z, env0, late, Sx.open(e, u, v, x2, l2, s)) -> @+ea: Entry(Cd.Atom.loc{Sx.n(s)}, Sx.env(Sx.open(e, u, v, x2, l2, s)), z) -> @+lb: Listed(Cd.Atom.loc{1n+Sx.n(s)}, Sx.env(Sx.open(e, u, v, x2, l2, s)), z) ->
    @+t: Le(Spent(z, Sx.open(e, u, v, x2, l2, s)), Nat.add(Spent(z, s), Nat.add(27n, Nat.mul(5n, Tr.R(z))))) -> P

def next.old(+env: Os.Env(), +u: By.Know, +v: By.Know, +n: Nat, e: {Os.size(env) == n : Nat}) -> Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{1n+n}, Os.size(Os.with(env, [u, v])))):
  %e : {Nat.is_lt(1n+_, Os.size(Os.with(env, [u, v]))) == True{} : Bool}
  %Equal.sym(Nat, Os.size(Os.with(env, [u, v])), Nat.add(Os.size(env), 2n), Os.size.with(env, [u, v])) : {Nat.is_lt(1n+Os.size(env), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Os.size(env), 2n), 1n+Nat.add(Os.size(env), 1n), K.add.succ(Os.size(env), 1n)) : {Nat.is_lt(1n+Os.size(env), _) == True{} : Bool}
  Tr.lt.more(Os.size(env), 0n)

def open(-P: Type, +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, h: Run(z, env0, late, s), ie: Pc.Is.list(By.Atom.know(e, Sx.env(s)), z), next: Open(P, e, z, env0, late, s)) -> P:
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      +h0 = {h : Tr.At(z, env0, late, ops, n, x, env, l, more)}
      +sz = Tr.at.size(z, env0, late, ops, n, x, env, l, more, h0)
      Tr.opened(P, By.Atom.know(e, env), z, late, x, env, l, ie, Tr.at.late(z, env0, late, ops, n, x, env, l, more, h0),
        +u => +v => +x2 => +l2 => +eq => +pu => +iv => +i => +g => next(u, v, x2, l2, Tr.at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.open{e}, x2, [u, v], l2, h0, eq, i),
          (Tr.new.old(env, u, [v], n, sz), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{n}, Os.with(env, [u, v])), u, Os.know.here(env, u, [v], n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); pu)),
          (next.old(env, u, v, n, sz), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{1n+n}, Os.with(env, [u, v])), v, Os.know.next(env, u, v, Nil{}, n, sz)) : Pc.Is.list(_, z); iv)),
          Li.lin([x2, Tr.Late(l2, z), By.Price(u, Tr.R(z)), x, Tr.Late(l, z), Tr.R(z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.mul{5n, Li.Ex.v{5n}}}}, {==}, (g, {==}))))

# The variable
# ------------

# the entry q of the list e
def entry(-P: Nv.Ops -> Type, q: Nat, +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +top: Nat, +h: Run(z, env0, late, s), +ie: Pc.Is.list(By.Atom.know(e, Sx.env(s)), z), +t: Le(Nat.add(Spent(z, s), Nat.mul(52n, 1n+q)), top),
  next: @+a: Cd.Atom -> @+s2: Sx -> @+h2: Run(z, env0, late, s2) -> @+ea: Entry(a, Sx.env(s2), z) -> @+t2: Le(Spent(z, s2), top) -> P(Nv.Ops{Sx.ops(s2), a, Sx.n(s2)})) -> P(Nv.Ops.entry(q, e, Sx.n(s), Sx.ops(s))):
  match q s:
    case 0n Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Ops{Con{Nv.Op.open{e}, ops}, Cd.Atom.loc{n}, 2n+n}), e, z, env0, late, s0, h, ie, +u => +v => +x2 => +l2 => +h2 => +ea => +lb => +g => next(Cd.Atom.loc{n}, Sx.open(e, u, v, x2, l2, s0), h2, ea,
        Li.lin([x2, Tr.Late(l2, z), x, Tr.Late(l, z), Tr.R(z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.mul{Nu.n52(), Li.Ex.k{1n}}}, Li.Ex.v{5n}}, Li.Hy{5n, Li.Ex.v{4n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{5n}, {==}, (g, (t, (Tr.r.small(z), {==}))))))
    case 1n+(+q2) Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Ops.entry(q2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops})), e, z, env0, late, s0, h, ie, +u => +v => +x2 => +l2 => +h2 => +ea => +lb => +g => entry(P, q2, Cd.Atom.loc{1n+n}, z, env0, late, Sx.open(e, u, v, x2, l2, s0), top, h2, K.p2.snd(Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{1n+n}, Os.size(Os.with(env, [u, v])))), Pc.Is.list(By.Atom.know(Cd.Atom.loc{1n+n}, Os.with(env, [u, v])), z), lb),
        Li.lin([x2, Tr.Late(l2, z), x, Tr.Late(l, z), Tr.R(z), q2, top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, Li.Hy{5n, Li.Ex.v{4n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}, {==}, (g, (t, (Tr.r.small(z), {==})))), next))

# The arguments that wait
# -----------------------

# the pair of the entry a taken apart: a label and two parts
def Sx.unpair(+a: Cd.Atom, +z: Pc.Size, s: Sx) -> Sx:
  match s:
    case Sx{ops, n, x, +env, _, more}:
      +new = {[By.Know.loc(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z))] : Os.Env()}
      Sx{Con{Nv.Op.unpair{a}, ops}, 3n+n, Nat.add(x, Nat.add(Nat.add(56n, Nat.mul(6n, Tr.R(z))), Nat.mul(3n, By.Atom.price(a, env, Tr.R(z))))), Os.with(env, new), False{}, Os.with(more, new)}

def lt.off(n: Nat, +j: Nat, +m: Nat, h: {Nat.is_lt(j, m) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j, n), Nat.add(n, m)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : {Nat.is_lt(_, m) == True{} : Bool}
      h
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)) : {Nat.is_lt(_, 1n+Nat.add(p, m)) == True{} : Bool}
      lt.off(p, j, m, h)

# the value j places after env, when there are more than j new ones
def at.old(+env: Os.Env(), +xs: Os.Env(), +j: Nat, +n: Nat, e: {Os.size(env) == n : Nat}, h: {Nat.is_lt(j, Os.size(xs)) == True{} : Bool}) -> Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{Nat.add(j, n)}, Os.size(Os.with(env, xs)))):
  %e : {Nat.is_lt(Nat.add(j, _), Os.size(Os.with(env, xs))) == True{} : Bool}
  %Equal.sym(Nat, Os.size(Os.with(env, xs)), Nat.add(Os.size(env), Os.size(xs)), Os.size.with(env, xs)) : {Nat.is_lt(Nat.add(j, Os.size(env)), _) == True{} : Bool}
  lt.off(Os.size(env), j, Os.size(xs), h)

def Three(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +a: Cd.Atom, +s: Sx) -> Data:
  +t = Sx.unpair(a, z, s)
  K.P2(Run(z, env0, late, t), K.P2(K.P2(Entry(Cd.Atom.loc{Sx.n(s)}, Sx.env(t), z), K.P2(Entry(Cd.Atom.loc{1n+Sx.n(s)}, Sx.env(t), z), Entry(Cd.Atom.loc{2n+Sx.n(s)}, Sx.env(t), z))), Le(Spent(z, t), Nat.add(Spent(z, s), Nat.add(86n, Nat.mul(6n, Tr.R(z)))))))

def unpair(+a: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, h: Run(z, env0, late, s), ea: Entry(a, Sx.env(s), z)) -> Three(z, env0, late, a, s):
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      (_, +pa) = ea
      +h0 = {h : Tr.At(z, env0, late, ops, n, x, env, l, more)}
      +new = {[By.Know.loc(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z))] : Os.Env()}
      +sz = Tr.at.size(z, env0, late, ops, n, x, env, l, more, h0)
      (Tr.at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.unpair{a}, Nat.add(x, Nat.add(Nat.add(56n, Nat.mul(6n, Tr.R(z))), Nat.mul(3n, By.Atom.price(a, env, Tr.R(z))))), new, False{}, h0, {==}, {==}),
        (((at.old(env, new, 0n, n, sz, {==}), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{Nat.add(0n, n)}, Os.with(env, new)), By.Know.loc(Tr.R(z)), Os.know.at(env, new, 0n, n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); Tr.loc.most(z))),
           ((at.old(env, new, 1n, n, sz, {==}), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{Nat.add(1n, n)}, Os.with(env, new)), By.Know.load(Tr.R(z)), Os.know.at(env, new, 1n, n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); Tr.load.most(z))),
            (at.old(env, new, 2n, n, sz, {==}), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{Nat.add(2n, n)}, Os.with(env, new)), By.Know.load(Tr.R(z)), Os.know.at(env, new, 2n, n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); Tr.load.most(z))))),
          Li.lin([By.Atom.price(a, env, Tr.R(z)), Tr.Most(z), x, Tr.R(z), Tr.Late(l, z)], [Li.Hy{3n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{3n, Li.Ex.v{1n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n56()}, Li.Ex.mul{6n, Li.Ex.v{3n}}}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n86()}, Li.Ex.mul{6n, Li.Ex.v{3n}}}}, {==}, (pa, (Tr.most.small(z), {==})))))

def unpair.entry(+a: Cd.Atom, +z: Pc.Size, +c: Cd.Atom, s: Sx, h: Entry(c, Sx.env(s), z)) -> Entry(c, Sx.env(Sx.unpair(a, z, s)), z):
  match s:
    case Sx{_, _, _, +env, _, _}:
      entry.with(c, env, [By.Know.loc(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z))], z, h)

def unpair.listed(+a: Cd.Atom, +z: Pc.Size, +c: Cd.Atom, s: Sx, h: Listed(c, Sx.env(s), z)) -> Listed(c, Sx.env(Sx.unpair(a, z, s)), z):
  match s:
    case Sx{_, _, _, +env, _, _}:
      listed.with(c, env, [By.Know.loc(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z))], z, h)

def made.run(-a: Cd.Atom, -b: Cd.Atom, -z: Pc.Size, -env0: Os.Env(), -late: Bool, -s: Sx, m: Made(a, b, z, env0, late, s)) -> Run(z, env0, late, Sx.con(a, b, z, s)):
  (x, _) = m
  x

def made.listed(-a: Cd.Atom, -b: Cd.Atom, -z: Pc.Size, -env0: Os.Env(), -late: Bool, -s: Sx, m: Made(a, b, z, env0, late, s)) -> Listed(Cd.Atom.loc{Sx.n(s)}, Sx.env(Sx.con(a, b, z, s)), z):
  (_, x) = m
  (y, _) = x
  y

def made.spent(-a: Cd.Atom, -b: Cd.Atom, -z: Pc.Size, -env0: Os.Env(), -late: Bool, -s: Sx, m: Made(a, b, z, env0, late, s)) -> Le(Spent(z, Sx.con(a, b, z, s)), Nat.add(Spent(z, s), Nat.add(23n, Nat.mul(2n, Tr.R(z))))):
  (_, x) = m
  (_, y) = x
  y

# what comes behind the list b of the arguments; a is still an entry
def Then(-P: Nv.Ops -> Type, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +a: Cd.Atom, +top: Nat) -> Type:
  @+b: Cd.Atom -> @+s2: Sx -> @+h2: Run(z, env0, late, s2) -> @+lb: Listed(b, Sx.env(s2), z) -> @+ea: Entry(a, Sx.env(s2), z) -> @+t2: Le(Spent(z, s2), top) -> P(Nv.Ops{Sx.ops(s2), b, Sx.n(s2)})

# the four lists that a pair becomes. m: its entry; the arguments after it are m + 1
def pair.lists(-P: Nv.Ops -> Type, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +a: Cd.Atom, +m: Nat, s1: Sx, +top: Nat, u: Three(z, env0, late, Cd.Atom.loc{m}, s1), +lb: Listed(Cd.Atom.loc{1n+m}, Sx.env(s1), z), +ea: Entry(a, Sx.env(s1), z), +t: Le(Nat.add(Spent(z, s1), 248n), top), next: Then(P, z, env0, late, a, top)) ->
  P(Nv.Ops{Con{Nv.Op.con{Cd.Atom.loc{Sx.n(s1)}, Cd.Atom.loc{5n+Sx.n(s1)}}, Con{Nv.Op.con{Cd.Atom.loc{1n+Sx.n(s1)}, Cd.Atom.loc{4n+Sx.n(s1)}}, Con{Nv.Op.con{Nv.Atom.flag(False{}), Cd.Atom.loc{3n+Sx.n(s1)}}, Con{Nv.Op.con{Cd.Atom.loc{2n+Sx.n(s1)}, Cd.Atom.loc{1n+m}}, Con{Nv.Op.unpair{Cd.Atom.loc{m}}, Sx.ops(s1)}}}}}, Cd.Atom.loc{6n+Sx.n(s1)}, 7n+Sx.n(s1)}):
  match s1:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      (h2, w) = u
      (e, t2) = w
      (e0, ee) = e
      (e1, e2) = ee
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      +s2 = Sx.unpair(Cd.Atom.loc{m}, z, s0)
      +l2 = unpair.listed(Cd.Atom.loc{m}, z, Cd.Atom.loc{1n+m}, s0, lb)
      +a2 = unpair.entry(Cd.Atom.loc{m}, z, a, s0, ea)
      +m3 = con(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, h2, e2, l2)
      +s3 = Sx.con(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, s2)
      +e13 = con.entry(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, Cd.Atom.loc{1n+n}, s2, e1)
      +e03 = con.entry(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, Cd.Atom.loc{n}, s2, e0)
      +a3 = con.entry(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, a, s2, a2)
      +m4 = con(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, made.run(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3), ({==}, Tr.seven.most(z)), made.listed(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3))
      +s4 = Sx.con(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, s3)
      +e14 = con.entry(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, Cd.Atom.loc{1n+n}, s3, e13)
      +e04 = con.entry(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, Cd.Atom.loc{n}, s3, e03)
      +a4 = con.entry(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, a, s3, a3)
      +m5 = con(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, env0, late, s4, made.run(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, m4), e14, made.listed(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, m4))
      +s5 = Sx.con(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, s4)
      +e05 = con.entry(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, Cd.Atom.loc{n}, s4, e04)
      +a5 = con.entry(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, a, s4, a4)
      +m6 = con(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, env0, late, s5, made.run(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, env0, late, s4, m5), e05, made.listed(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, env0, late, s4, m5))
      +s6 = Sx.con(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, s5)
      next(Cd.Atom.loc{Sx.n(s5)}, s6, made.run(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, env0, late, s5, m6), made.listed(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, env0, late, s5, m6), con.entry(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, a, s5, a5),
        Li.lin([Spent(z, s6), Spent(z, s5), Tr.R(z), Spent(z, s4), Spent(z, s3), Spent(z, s2), Spent(z, s0), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{Nu.n86()}, Li.Ex.mul{6n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{Nu.n248()}}, Li.Ex.v{7n}}, Li.Hy{14n, Li.Ex.v{2n}, Li.Ex.k{5n}}], Li.Ex.v{0n}, Li.Ex.v{7n}, {==}, (made.spent(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, env0, late, s5, m6), (made.spent(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, env0, late, s4, m5), (made.spent(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, m4), (made.spent(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3), (t2, (t, (Tr.r.small(z), {==})))))))))

# FACT: the list of the arguments ds, with no pair in one entry
def args(-P: Nv.Ops -> Type, ds: List<&2, Nv.Pend>, +p: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +a: Cd.Atom, +top: Nat, +ok: Pc.Ok(Pc.Pends.ok(ds)), +h: Run(z, env0, late, s), +lp: Listed(p, Sx.env(s), z), +ea: Entry(a, Sx.env(s), z), +t: Le(Nat.add(Spent(z, s), 300n), top),
  next: Then(P, z, env0, late, a, top)) -> P(Nv.Pend.args.ops(ds, p, Sx.n(s), Sx.ops(s))):
  match ds s:
    case Nil{} +s0:
      next(p, s0, h, lp, ea, Li.lin([Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n300()}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})))
    case Con{Nv.Pend.arg{_}, _} +s0:
      next(p, s0, h, lp, ea, Li.lin([Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n300()}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})))
    case Con{Nv.Pend.two{+q}, +rest} Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Pend.args.ops(Con{Nv.Pend.two{q}, rest}, p, n, ops)), p, z, env0, late, s0, h, K.p2.snd(Pc.Ok(Ws.Atom.is_old(p, Os.size(env))), Pc.Is.list(By.Atom.know(p, env), z), lp),
        +u => +v => +x2 => +l2 => +h1 => +e1 => +l1 => +g => pair.lists(P, z, env0, late, a, n, Sx.open(p, u, v, x2, l2, s0), top, unpair(Cd.Atom.loc{n}, z, env0, late, Sx.open(p, u, v, x2, l2, s0), h1, e1), l1, entry.with(a, env, [u, v], z, ea),
          Li.lin([Spent(z, Sx.open(p, u, v, x2, l2, s0)), Spent(z, s0), Tr.R(z), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.mul{5n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n300()}}, Li.Ex.v{3n}}, Li.Hy{5n, Li.Ex.v{2n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n248()}}, Li.Ex.v{3n}, {==}, (g, (t, (Tr.r.small(z), {==})))), next))
    case Con{Nv.Pend.field{+q}, +rest} +s0:
      K.ff(P(Nv.Pend.args.ops(Con{Nv.Pend.field{q}, rest}, p, Sx.n(s0), Sx.ops(s0))), ok)
    case Con{Nv.Pend.fields{+j, +q}, +rest} +s0:
      K.ff(P(Nv.Pend.args.ops(Con{Nv.Pend.fields{j, q}, rest}, p, Sx.n(s0), Sx.ops(s0))), ok)

# In front of the arguments
# -------------------------

def Sx.x(s: Sx) -> Nat:
  match s:
    case Sx{_, _, x, _, _, _}:
      x

def Sx.l(s: Sx) -> Bool:
  match s:
    case Sx{_, _, _, _, l, _}:
      l

def Sx.more(s: Sx) -> Os.Env():
  match s:
    case Sx{_, _, _, _, _, more}:
      more

def run.cost(+z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +h: Run(z, env0, late, s), +d: Cd.Code, +k: Nat) -> {Pc.Cost(Nv.Ops.code(Sx.ops(s), d), z, env0, k, late) == Nat.add(Sx.x(s), Pc.Cost(d, z, Sx.env(s), k, Sx.l(s))) : Nat}:
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      Tr.at.cost(z, env0, late, ops, n, x, env, l, more, h, d, k)

def run.size(+z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +h: Run(z, env0, late, s)) -> {Os.size(Sx.env(s)) == Sx.n(s) : Nat}:
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      Tr.at.size(z, env0, late, ops, n, x, env, l, more, h)

def run.env(+z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +h: Run(z, env0, late, s)) -> {Sx.env(s) == Os.with(env0, Sx.more(s)) : Os.Env()}:
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      Tr.at.env(z, env0, late, ops, n, x, env, l, more, h)

def lt.self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

# the first three values stay
def first.lt(+j: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +env: Os.Env(), +more: Os.Env(), +n: Nat, s: {Os.size(env) == n : Nat}, h: {env == Os.with([e, p, a], more) : Os.Env()}, i: {Nat.is_lt(j, 3n+Os.size(more)) == True{} : Bool}) -> {Nat.is_lt(j, n) == True{} : Bool}:
  %s : {Nat.is_lt(j, _) == True{} : Bool}
  %Equal.sym(Os.Env(), env, Os.with([e, p, a], more), h) : {Nat.is_lt(j, Os.size(_)) == True{} : Bool}
  i

# what the code of the function costs behind its arguments
def Own(+q: Nat, +z: Pc.Size, +sm: Pc.Mask(), +c: Cd.Code, +a: By.Know, +k: Nat, +most: Nat) -> Type:
  @+y: By.Know -> @+g: By.Know -> Pc.Is.env(sm, y, z) -> Pc.Is.list(g, z) -> Le(Nat.add(q, Pc.Cost(c, z, [y, g, a], k, False{})), most)

def own.at(l: Bool, +q: Nat, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: List<&2, Nv.Pend>, +sm: Pc.Mask(), +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +most: Nat, +env: Os.Env(), +more: Os.Env(), +b: Cd.Atom, +y: By.Know, h: {env == Os.with([e, p, a], more) : Os.Env()}, i: Pc.Ok(Bool.or(Bool.not(l), False{})),
  iy: Pc.Is.env(sm, y, z), ib: Pc.Is.list(By.Atom.know(b, env), z), own: Own(q, z, sm, c, a, k, most)) -> Le(Nat.add(q, Pc.Cost(c, z, Pc.Env.of(Con{Nv.Pend.arg{t}, rest}, me, y, By.Atom.know(b, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, l)), most):
  match l:
    case True{}:
      K.ff(Le(Nat.add(q, Pc.Cost(c, z, Pc.Env.of(Con{Nv.Pend.arg{t}, rest}, me, y, By.Atom.know(b, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, True{})), most), i)
    case False{}:
      +ha = {(%Equal.sym(Os.Env(), env, Os.with([e, p, a], more), h) : {By.Atom.know(Cd.Atom.loc{2n}, _) == a : By.Know}; {==}) : {By.Atom.know(Cd.Atom.loc{2n}, env) == a : By.Know}}
      %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{2n}, env), a, ha) : Le(Nat.add(q, Pc.Cost(c, z, [y, By.Atom.know(b, env), _], k, False{})), most)
      own(y, By.Atom.know(b, env), iy, ib)

# FACT: the variable x before the list b, and then the function with its part of the environment list
def put(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +t: Bool, +rest: List<&2, Nv.Pend>, +dead: Bool, +sm: Pc.Mask(), +v: Pc.Mask(), +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +most: Nat, +top: Nat, s: Sx, +b: Cd.Atom, +xv: Cd.Atom,
  +h: Run(z, [e, p, a], late, s), +lb: Listed(b, Sx.env(s), z), +ex: Entry(xv, Sx.env(s), z), +ts: Le(Nat.add(Spent(z, s), 66n), top), +list: Pc.Is.env(Nv.Mask.or(sm, v), e, z), own: Own(q, z, sm, c, a, k, most)) ->
  Le(Nat.add(q, Pc.Cost(Nv.Call.arg.enter(me, Nv.Ops{Sx.ops(s), b, Sx.n(s)}, dead, sm, v, xv, Con{Nv.Pend.arg{t}, rest}, c), z, [e, p, a], k, late)), Nat.add(top, Nat.add(Pc.Cut(z, sm, v), most))):
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      +fl = Nv.Atom.flag(dead)
      +m4 = con(xv, b, z, [e, p, a], late, s0, h, ex, lb)
      +s4 = Sx.con(xv, b, z, s0)
      +m5 = con(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, made.run(xv, b, z, [e, p, a], late, s0, m4), ({==}, Tr.seven.most(z)), made.listed(xv, b, z, [e, p, a], late, s0, m4))
      +s5 = Sx.con(fl, Cd.Atom.loc{n}, z, s4)
      +h5 = made.run(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5)
      +tr = Nv.Code.trim(me, sm, v, Cd.Atom.loc{0n}, 2n+n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n+n}, c)
      +es = run.env(z, [e, p, a], late, s5, h5)
      +sz = {run.size(z, [e, p, a], late, s5, h5) : {Os.size(Sx.env(s5)) == 2n+n : Nat}}
      %Equal.sym(Nat, Pc.Cost(Nv.Ops.code(Sx.ops(s5), tr), z, [e, p, a], k, late), Nat.add(Sx.x(s5), Pc.Cost(tr, z, Sx.env(s5), k, False{})), run.cost(z, [e, p, a], late, s5, h5, tr, k)) : Le(Nat.add(q, _), Nat.add(top, Nat.add(Pc.Cut(z, sm, v), most)))
      Li.lin([q, Pc.Cost(tr, z, Sx.env(s5), k, False{}), Pc.Cut(z, sm, v), most, Sx.x(s5), Spent(z, s4), Tr.R(z), Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{Nu.n66()}}, Li.Ex.v{8n}}, Li.Hy{4n, Li.Ex.v{6n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (Tr.trim.sum(q, z, me, sm, v, Cd.Atom.loc{0n}, 2n+n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n+n}, c, Sx.env(s5), k, False{}, most, sz,
            K.and.i(Nat.is_lt(1n+n, 2n+n), Nat.is_lt(2n, 2n+n), lt.self(n), first.lt(2n, e, p, a, Sx.env(s5), Sx.more(s5), 2n+n, sz, es, {==})),
            (%Equal.sym(Os.Env(), Sx.env(s5), Os.with([e, p, a], Sx.more(s5)), es) : Pc.Is.env(Nv.Mask.or(sm, v), By.Atom.know(Cd.Atom.loc{0n}, _), z); list),
            y => l5 => iy => i => own.at(l5, q, z, me, t, rest, sm, c, e, p, a, k, most, Sx.env(s5), Sx.more(s5), Cd.Atom.loc{1n+n}, y, es, i, iy, K.p2.snd(Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{1n+n}, Os.size(Sx.env(s5)))), Pc.Is.list(By.Atom.know(Cd.Atom.loc{1n+n}, Sx.env(s5)), z), made.listed(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5)), own)), (made.spent(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5), (made.spent(xv, b, z, [e, p, a], late, s0, m4), (ts, (Tr.r.small(z), {==}))))))

# Masks
# -----

def or.nil(a: Pc.Mask()) -> {Nv.Mask.or(a, Nil{}) == a : Pc.Mask()}:
  match a:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def min.right(a: Nat, b: Nat) -> Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.right(p, q)

def one.len(i: Nat) -> {Pc.Len(Nv.Mask.one(i)) == 1n+i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Pc.Len(Nv.Mask.one(p)), 1n+p, one.len(p))

# the entries to open, those to cut, and the new variables
def masks(s: Pc.Mask(), i: Nat) -> Le(Nat.add(Nat.add(Nat.mul(52n, Nv.Mask.rank(s, i)), Nat.mul(128n, Nat.min(Pc.Len(s), Pc.Len(Nv.Mask.one(i))))), Nat.mul(256n, Pc.Len(Nv.Mask.or(s, Nv.Mask.one(i))))), Nat.add(Nat.mul(256n, Pc.Len(s)), Nat.add(256n, Nat.mul(256n, i)))):
  match s i:
    case Nil{} +i0:
      %Equal.sym(Nat, Pc.Len(Nv.Mask.one(i0)), 1n+i0, one.len(i0)) : Le(Nat.add(0n, Nat.mul(256n, _)), Nat.add(0n, Nat.add(256n, Nat.mul(256n, i0))))
      Li.lin([i0], Nil{}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}}, {==}, {==})
    case Con{True{}, +xs} 0n:
      %Equal.sym(Pc.Mask(), Nv.Mask.or(xs, Nil{}), xs, or.nil(xs)) : Le(Nat.add(Nat.add(0n, Nat.mul(128n, 1n+Nat.min(Pc.Len(xs), 0n))), Nat.mul(256n, 1n+Pc.Len(_))), Nat.add(Nat.mul(256n, 1n+Pc.Len(xs)), Nat.add(256n, 0n)))
      Li.lin([Nat.min(Pc.Len(xs), 0n), Pc.Len(xs)], [Li.Hy{Nu.n128(), Li.Ex.v{0n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.k{0n}}}, {==}, (min.right(Pc.Len(xs), 0n), {==}))
    case Con{True{}, +xs} 1n+(+p):
      +one = Nv.Mask.one(p)
      Li.lin([Nv.Mask.rank(xs, p), Nat.min(Pc.Len(xs), Pc.Len(one)), Pc.Len(Nv.Mask.or(xs, one)), Pc.Len(xs), p], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}, {==}, (masks(xs, p), {==}))
    case Con{False{}, +xs} 0n:
      %Equal.sym(Pc.Mask(), Nv.Mask.or(xs, Nil{}), xs, or.nil(xs)) : Le(Nat.add(Nat.add(0n, Nat.mul(128n, 1n+Nat.min(Pc.Len(xs), 0n))), Nat.mul(256n, 1n+Pc.Len(_))), Nat.add(Nat.mul(256n, 1n+Pc.Len(xs)), Nat.add(256n, 0n)))
      Li.lin([Nat.min(Pc.Len(xs), 0n), Pc.Len(xs)], [Li.Hy{Nu.n128(), Li.Ex.v{0n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.k{0n}}}, {==}, (min.right(Pc.Len(xs), 0n), {==}))
    case Con{False{}, +xs} 1n+(+p):
      +one = Nv.Mask.one(p)
      Li.lin([Nv.Mask.rank(xs, p), Nat.min(Pc.Len(xs), Pc.Len(one)), Pc.Len(Nv.Mask.or(xs, one)), Pc.Len(xs), p], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}}}}, {==}, (masks(xs, p), {==}))

def charge.up(s: Pc.Mask()) -> Le(Nat.mul(256n, Pc.Len(s)), Nat.add(256n, Pc.Charge(s))):
  match s:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Li.lin([Pc.Len(rest)], Nil{}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, {==}, {==})

def charge.of(s: Pc.Mask(), i: Nat) -> Le(Nat.add(256n, Pc.Charge(Nv.Mask.or(s, Nv.Mask.one(i)))), Nat.mul(256n, Pc.Len(Nv.Mask.or(s, Nv.Mask.one(i))))):
  match s i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      Li.lin([Pc.Len(Nv.Mask.one(p))], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Con{+x, +xs} 0n:
      Li.lin([Pc.Len(Nv.Mask.or(xs, Nil{}))], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})
    case Con{+x, +xs} 1n+(+p):
      Li.lin([Pc.Len(Nv.Mask.or(xs, Nv.Mask.one(p)))], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==})

def first.small(z: Pc.Size) -> Le(Pc.Size.pick(z, 55n, 64n, 90n), 90n):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def cut.small(m: Nat, +z: Pc.Size) -> Le(Pc.Cut.of(z, m), Nat.mul(128n, m)):
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([Pc.Size.pick(z, 55n, 64n, 90n), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nu.n90()}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (first.small(z), {==}))

def cut.none(a: Pc.Mask(), +z: Pc.Size) -> Le(Pc.Cut(z, a, Nil{}), 0n):
  match a:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the mask of the variable, and its index
def Var.mask(v: Maybe<&2, Nat>) -> Pc.Mask():
  match v:
    case Some{i}:
      Nv.Mask.one(i)
    case None{}:
      Nil{}

def Var.index(v: Maybe<&2, Nat>) -> Nat:
  match v:
    case Some{i}:
      i
    case None{}:
      0n

# what the steps before the function cost
def Over(v: Maybe<&2, Nat>, +sm: Pc.Mask(), +z: Pc.Size) -> Nat:
  match v:
    case Some{+i}:
      Nat.add(433n, Nat.add(Nat.mul(52n, Nv.Mask.rank(sm, i)), Pc.Cut(z, sm, Nv.Mask.one(i))))
    case None{}:
      381n

def over(v: Maybe<&2, Nat>, +sm: Pc.Mask(), +z: Pc.Size) -> Le(Nat.add(Over(v, sm, z), Pc.Charge(Nv.Call.arg.needs(v, sm))), Nat.add(Pc.Charge(sm), Nat.add(689n, Nat.mul(256n, Var.index(v))))):
  match v:
    case Some{+i}:
      +m = Nat.min(Pc.Len(sm), Pc.Len(Nv.Mask.one(i)))
      Li.lin([Nv.Mask.rank(sm, i), m, Pc.Len(Nv.Mask.or(sm, Nv.Mask.one(i))), Pc.Len(sm), i, Pc.Cut(z, sm, Nv.Mask.one(i)), Pc.Charge(sm), Pc.Charge(Nv.Mask.or(sm, Nv.Mask.one(i)))], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.v{6n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n256()}, Li.Ex.v{7n}}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n433()}, Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.v{5n}}}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{4n}}}}, {==}, (masks(sm, i), (cut.small(m, z), (charge.up(sm), (charge.of(sm, i), {==})))))
    case None{}:
      Li.lin([Pc.Charge(sm)], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n381()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.k{0n}}}, {==}, {==})

# The code of the call
# --------------------

def late.small(z: Pc.Size, late: Bool) -> Le(Tr.Late(late, z), 15n):
  match z late:
    case Pc.Size.small{} True{}:
      {==}
    case Pc.Size.small{} False{}:
      {==}
    case Pc.Size.mid{} True{}:
      {==}
    case Pc.Size.mid{} False{}:
      {==}
    case Pc.Size.large{} True{}:
      {==}
    case Pc.Size.large{} False{}:
      {==}

# the list e holds a variable, so it is a list
def some.list(s: Pc.Mask(), i: Nat, +e: By.Know, +z: Pc.Size, h: Pc.Is.env(Nv.Mask.or(s, Nv.Mask.one(i)), e, z)) -> Pc.Is.list(e, z):
  match s i:
    case Nil{} 0n:
      h
    case Nil{} 1n+_:
      h
    case Con{_, _} 0n:
      h
    case Con{_, _} 1n+_:
      h

# the list of the arguments is there from the start
def pending(+z: Pc.Size, +e: By.Know, +p: By.Know, +a: By.Know, +late: Bool, s: Sx, +h: Run(z, [e, p, a], late, s), +ip: Pc.Is.list(p, z)) -> Listed(Cd.Atom.loc{1n}, Sx.env(s), z):
  match s:
    case Sx{+ops, +n, +x, +env, +l, +more}:
      +sz = Tr.at.size(z, [e, p, a], late, ops, n, x, env, l, more, h)
      +es = Tr.at.env(z, [e, p, a], late, ops, n, x, env, l, more, h)
      ((%Equal.sym(Nat, Os.size(env), n, sz) : {Nat.is_lt(1n, _) == True{} : Bool}; first.lt(1n, e, p, a, env, more, n, sz, es, {==})), (%Equal.sym(Os.Env(), env, Os.with([e, p, a], more), es) : Pc.Is.list(By.Atom.know(Cd.Atom.loc{1n}, _), z); ip))

# from the variable xv on: the arguments, and the function
def found(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +ds: List<&2, Nv.Pend>, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +v: Pc.Mask(), +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +most: Nat, +top: Nat, +ok: Pc.Ok(Pc.Pends.ok(ds)), +s: Sx, +xv: Cd.Atom,
  +h: Run(z, [e, p, a], late, s), +ex: Entry(xv, Sx.env(s), z), +ts: Le(Nat.add(Spent(z, s), 366n), top), +list: Pc.Is.env(Nv.Mask.or(sm, v), e, z), +ip: Pc.Is.list(p, z), own: Own(q, z, sm, c, a, k, most)) ->
  Le(Nat.add(q, Pc.Cost(Nv.Call.arg.found(me, Nv.Ops{Sx.ops(s), xv, Sx.n(s)}, dead, sm, v, t, ds, c), z, [e, p, a], k, late)), Nat.add(top, Nat.add(Pc.Cut(z, sm, v), most))):
  args(o => Le(Nat.add(q, Pc.Cost(Nv.Call.arg.enter(me, o, dead, sm, v, xv, Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, c), z, [e, p, a], k, late)), Nat.add(top, Nat.add(Pc.Cut(z, sm, v), most))), ds, Cd.Atom.loc{1n}, z, [e, p, a], late, s, xv, Nat.add(Spent(z, s), 300n), ok, h, pending(z, e, p, a, late, s, h, ip), ex, K.le.refl(Nat.add(Spent(z, s), 300n)),
    +b => +s2 => +h2 => +lb => +e2 => +t2 => put(q, z, me, t, Nv.Pend.args(ds), dead, sm, v, c, e, p, a, k, late, most, top, s2, b, xv, h2, lb, e2, Li.lin([Spent(z, s2), Spent(z, s), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n300()}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n366()}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n66()}}, Li.Ex.v{2n}, {==}, (t2, (ts, {==}))), list, own))

def Start(+e: By.Know, +p: By.Know, +a: By.Know, late: Bool) -> Sx:
  Sx{Nil{}, 3n, 0n, [e, p, a], late, Nil{}}

# FACT: what comes before the function costs at most Over
def core(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +ds: List<&2, Nv.Pend>, +t: Bool, +dead: Bool, +sm: Pc.Mask(), v: Maybe<&2, Nat>, +c: Cd.Code, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +most: Nat, +ok: Pc.Ok(Pc.Pends.ok(ds)), list: Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), +ip: Pc.Is.list(p, z), own: Own(q, z, sm, c, a, k, most)) ->
  Le(Nat.add(q, Pc.Cost(Nv.Call.arg.code(me, v, dead, sm, t, ds, c), z, [e, p, a], k, late)), Nat.add(Over(v, sm, z), most)):
  match v:
    case Some{+i}:
      +li = {list : Pc.Is.env(Nv.Mask.or(sm, Nv.Mask.one(i)), e, z)}
      +one = Nv.Mask.one(i)
      +s0 = Start(e, p, a, late)
      +top = Nat.add(15n, Nat.mul(52n, 1n+Nv.Mask.rank(sm, i)))
      entry(o => Le(Nat.add(q, Pc.Cost(Nv.Call.arg.found(me, o, dead, sm, one, t, ds, c), z, [e, p, a], k, late)), Nat.add(Nat.add(433n, Nat.add(Nat.mul(52n, Nv.Mask.rank(sm, i)), Pc.Cut(z, sm, one))), most)), Nv.Mask.rank(sm, i), Cd.Atom.loc{0n}, z, [e, p, a], late, s0, top, Tr.at.first(z, [e, p, a], late, 3n, {==}), some.list(sm, i, e, z, li),
        Li.lin([Tr.Late(late, z), Nv.Mask.rank(sm, i)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, {==}, (late.small(z, late), {==})),
        +xv => +s2 => +h2 => +ex => +t2 => K.le.trans(Nat.add(q, Pc.Cost(Nv.Call.arg.found(me, Nv.Ops{Sx.ops(s2), xv, Sx.n(s2)}, dead, sm, one, t, ds, c), z, [e, p, a], k, late)), Nat.add(Nat.add(top, 366n), Nat.add(Pc.Cut(z, sm, one), most)), Nat.add(Nat.add(433n, Nat.add(Nat.mul(52n, Nv.Mask.rank(sm, i)), Pc.Cut(z, sm, one))), most),
          found(q, z, me, ds, t, dead, sm, one, c, e, p, a, k, late, most, Nat.add(top, 366n), ok, s2, xv, h2, ex, Li.lin([Spent(z, s2), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n366()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n366()}}, {==}, (t2, {==})), li, ip, own),
          Li.lin([Nv.Mask.rank(sm, i), Pc.Cut(z, sm, one), most], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{15n}, Li.Ex.mul{Nu.n52(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.k{Nu.n366()}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n433()}, Li.Ex.add{Li.Ex.mul{Nu.n52(), Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, {==}, {==})))
    case None{}:
      +s0 = Start(e, p, a, late)
      K.le.trans(Nat.add(q, Pc.Cost(Nv.Call.arg.found(me, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, sm, Nil{}, t, ds, c), z, [e, p, a], k, late)), Nat.add(381n, Nat.add(Pc.Cut(z, sm, Nil{}), most)), Nat.add(381n, most),
        found(q, z, me, ds, t, dead, sm, Nil{}, c, e, p, a, k, late, most, 381n, ok, s0, Cd.Atom.bad{}, Tr.at.first(z, [e, p, a], late, 3n, {==}), ({==}, Tr.eight.most(z)), Li.lin([Tr.Late(late, z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.k{Nu.n366()}}, Li.Ex.k{Nu.n381()}, {==}, (late.small(z, late), {==})),
          (%Equal.sym(Pc.Mask(), Nv.Mask.or(sm, Nil{}), sm, or.nil(sm)) : Pc.Is.env(_, e, z); list), ip, own),
        Li.lin([Pc.Cut(z, sm, Nil{}), most], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{0n}}], Li.Ex.add{Li.Ex.k{Nu.n381()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n381()}, Li.Ex.v{1n}}, {==}, (cut.none(sm, z), {==})))

# The claim
# ---------

def Code(+ds: List<&2, Nv.Pend>, +me: Pc.Me(), +v: Maybe<&2, Nat>, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code) -> Cd.Code:
  Nv.Call.arg.code(me, v, dead, sm, t, ds, c)

# FACT: with the claim for the function f, in any environment
def claim(+z: Pc.Size, +ds: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +v: Maybe<&2, Nat>, +i: Nat, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +ok: Pc.Ok(Pc.Pends.ok(ds)), +le: Le(Var.index(v), i), +list: Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), +ip: Pc.Is.list(p, z), +ha: Le(By.Price(a, Tr.R(z)), 7n), +hk: Le(k, 6n),
  fun: Pc.Claim(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, n, sm, c, w, z)) ->
  Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Code(ds, me, v, t, dead, sm, c), z, [e, p, a], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(689n, Nat.mul(256n, i)), w), Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z))):
  +q = Nat.add(320n, Nat.add(Pc.Path.pay(path, n, z), Pc.Charge(sm)))
  +most = Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z))
  Li.lin([Pc.Path.pay(path, n, z), Pc.Charge(sm), Pc.Cost(Code(ds, me, v, t, dead, sm, c), z, [e, p, a], k, late), Over(v, sm, z), w, Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z), Pc.Charge(Nv.Call.arg.needs(v, sm)), Var.index(v), i], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{7n}}}}}, Li.Hy{Nu.n256(), Li.Ex.v{7n}, Li.Ex.v{8n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{6n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{8n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, {==}, (core(q, z, me, ds, t, dead, sm, v, c, e, p, a, k, late, most, ok, list, ip,
        y => g => iy => ig => Li.lin([Pc.Path.pay(path, n, z), Pc.Cost(c, z, [y, g, a], k, False{}), Pc.Charge(sm), w, Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (fun(y, g, a, k, False{}, ((iy, ig), ((ha, hk), {==}))), {==}))), (over(v, sm, z), (le, {==}))))

def var.le(v: Maybe<&2, Nat>, +i: Nat, h: Pc.Ok(Ws.Var.is(v, i))) -> Le(Var.index(v), i):
  match v:
    case Some{+j}:
      %K.eq.nat(j, i, h) : Le(j, _)
      K.le.refl(j)
    case None{}:
      K.le.of_zero(i)

# With arguments that wait
# ------------------------

# the claim is with 1,024 for the node: pay is what is left of them
def waits(+z: Pc.Size, +ds: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +v: Maybe<&2, Nat>, +i: Nat, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, late: Bool, +own: Nat, +ok: Pc.Ok(Pc.Pends.ok(ds)), +le: Le(Var.index(v), i), pl: K.P2(K.P2(Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), Pc.Is.list(p, z)), K.P2(K.P2(Le(By.Price(a, Tr.R(z)), 7n), Le(k, 6n)), {late == False{} : Bool})),
  pay: Le(Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z), Nat.add(335n, own)), fun: Pc.Claim(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, n, sm, c, w, z)) ->
  Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(path, n, z), 0n), Nat.add(Pc.Cost(Code(ds, me, v, t, dead, sm, c), z, [e, p, a], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), own)):
  (x, y) = pl
  (li, ip) = x
  (u, _) = y
  (ha, hk) = u
  +lt = late
  Li.lin([Pc.Path.pay(path, n, z), Pc.Cost(Code(ds, me, v, t, dead, sm, c), z, [e, p, a], k, lt), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot(Con{Nv.Pend.arg{t}, Nv.Pend.args(ds)}, me, path, sm, z), own], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{Nu.n335()}, Li.Ex.v{6n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1024()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{3n}}}, Li.Ex.v{4n}}, Li.Ex.v{6n}}, {==}, (claim(z, ds, me, path, n, v, i, t, dead, sm, c, w, e, p, a, k, lt, ok, le, li, ip, ha, hk, fun), (pay, {==})))

def pot.tree(z: Pc.Size, path: Bool, +t: Bool, +sm: Pc.Mask(), +k0: List<&2, Word(8n)>, +s: Pc.Mask()) -> Le(Pc.Pot([Nv.Pend.arg{t}], Some{k0}, path, sm, z), Nat.add(335n, Pc.Pot(Nil{}, Some{k0}, path, s, z))):
  match z path:
    case Pc.Size.small{} True{}:
      {==}
    case Pc.Size.small{} False{}:
      {==}
    case Pc.Size.mid{} True{}:
      {==}
    case Pc.Size.mid{} False{}:
      {==}
    case Pc.Size.large{} True{}:
      {==}
    case Pc.Size.large{} False{}:
      {==}

def pot.arg(z: Pc.Size, path: Bool, +t: Bool, +j: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +sm: Pc.Mask(), +s: Pc.Mask()) -> Le(Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{j}, rest}}, me, path, sm, z), Nat.add(335n, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, me, path, s, z))):
  match z path:
    case Pc.Size.small{} True{}:
      {==}
    case Pc.Size.small{} False{}:
      {==}
    case Pc.Size.mid{} True{}:
      {==}
    case Pc.Size.mid{} False{}:
      {==}
    case Pc.Size.large{} True{}:
      {==}
    case Pc.Size.large{} False{}:
      {==}

def pot.two(z: Pc.Size, path: Bool, s: Pc.Mask(), +t: Bool, +j: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +sm: Pc.Mask()) -> Le(Pc.Pot(Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{j}, Con{Nv.Pend.arg{j}, rest}}}, me, path, sm, z), Nat.add(335n, Pc.Pot(Con{Nv.Pend.two{j}, rest}, me, path, s, z))):
  match z path s:
    case Pc.Size.small{} True{} Nil{}:
      {==}
    case Pc.Size.small{} True{} Con{_, _}:
      {==}
    case Pc.Size.small{} False{} Nil{}:
      {==}
    case Pc.Size.small{} False{} Con{_, _}:
      {==}
    case Pc.Size.mid{} True{} Nil{}:
      {==}
    case Pc.Size.mid{} True{} Con{_, _}:
      {==}
    case Pc.Size.mid{} False{} Nil{}:
      {==}
    case Pc.Size.mid{} False{} Con{_, _}:
      {==}
    case Pc.Size.large{} True{} Nil{}:
      {==}
    case Pc.Size.large{} True{} Con{_, _}:
      {==}
    case Pc.Size.large{} False{} Nil{}:
      {==}
    case Pc.Size.large{} False{} Con{_, _}:
      {==}

def pot.value(z: Pc.Size, s: Pc.Mask(), +t: Bool, +sm: Pc.Mask()) -> Le(Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, z), Nat.add(335n, Pc.Pot(Nil{}, None{}, False{}, s, z))):
  match z s:
    case Pc.Size.small{} Nil{}:
      {==}
    case Pc.Size.small{} Con{_, _}:
      {==}
    case Pc.Size.mid{} Nil{}:
      {==}
    case Pc.Size.mid{} Con{_, _}:
      {==}
    case Pc.Size.large{} Nil{}:
      {==}
    case Pc.Size.large{} Con{_, _}:
      {==}

def value.most(z: Pc.Size, s: Pc.Mask()) -> Le(118n, Pc.Pot(Nil{}, None{}, False{}, s, z)):
  match z s:
    case Pc.Size.small{} Nil{}:
      {==}
    case Pc.Size.small{} Con{_, _}:
      {==}
    case Pc.Size.mid{} Nil{}:
      {==}
    case Pc.Size.mid{} Con{_, _}:
      {==}
    case Pc.Size.large{} Nil{}:
      {==}
    case Pc.Size.large{} Con{_, _}:
      {==}

# As a value
# ----------

def Cut3(+c: Cd.Code) -> Cd.Code:
  Cd.Code.cut{[Cd.Atom.loc{0n}, Cd.Atom.nil{}, Cd.Atom.nil{}], c}

def Thunk(+c: Cd.Code) -> Cd.Code:
  Cd.Code.exp{Cut3(c), [Cd.Atom.loc{0n}], Cd.Code.ret{Cd.Atom.loc{1n}}}

def six(late: Bool, +k: Nat, +z: Pc.Size, h: Pc.State(k, late, z)) -> Le(k, 6n):
  match late:
    case False{}:
      h
    case True{}:
      Li.lin([k, Tr.R(z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{5n}}], Li.Ex.v{0n}, Li.Ex.k{6n}, {==}, (h, (Tr.r.small(z), {==})))

def o.small(z: Pc.Size) -> Le(Pc.Size.o(z), 5n):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def env.list(s: Pc.Mask(), +e: By.Know, +z: Pc.Size, h: Pc.Is.env(s, e, z)) -> Pc.Is.list(e, z):
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, h) : Pc.Is.list(_, z)
      {==}
    case Con{_, _}:
      h

# the list as a thunk finds it
def Held(e: By.Know) -> By.Know:
  match e:
    case By.Know.at{_}:
      By.Know.at{6n}
    case By.Know.list{_, _}:
      By.Know.at{6n}
    case e0:
      e0

def held.list(e: By.Know, +z: Pc.Size, +y: Pc.Size, h: Pc.Is.list(e, z)) -> Pc.Is.list(Held(e), y):
  match e:
    case By.Know.at{_}:
      {==}
    case By.Know.list{_, _}:
      {==}
    case By.Know.lab{}:
      h
    case By.Know.nil{}:
      {==}
    case By.Know.imm{}:
      h

def held.env(s: Pc.Mask(), +e: By.Know, +z: Pc.Size, +y: Pc.Size, h: Pc.Is.env(s, e, z)) -> Pc.Is.env(s, Held(e), y):
  match s:
    case Nil{}:
      %Equal.sym(By.Know, e, By.Know.nil{}, h) : {Held(_) == By.Know.nil{} : By.Know}
      {==}
    case Con{_, _}:
      held.list(e, z, y, h)

# a thunk with the code c, whose three forms cost x, y and u
def thunk.sum(+q: Nat, +h: Nat, +rt: Nat, +x: Nat, +y: Nat, +u: Nat, +ch: Nat, +m: Nat, +sum: Le(Nat.add(h, rt), 107n), +one: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(x, ch))), Nat.add(q, 300n)), +two: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(y, ch))), Nat.add(q, 300n)), +three: Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(u, ch))), Nat.add(q, 500n)), +mo: Le(Nat.add(q, 453n), m)) ->
  Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Nat.add(h, Nat.add(By.Fun.cost(2n, x, y, u), rt)), ch))), m):
  +q2 = Nat.add(Nat.add(320n, ch), Nat.add(h, rt))
  Li.lin([ch, h, rt, By.Fun.cost(2n, x, y, u), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}}}, Li.Ex.v{4n}, {==}, (Kw.with.near(q2, 2n, x, y, u, m,
    Li.lin([h, rt, x, ch, q, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n107()}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n453()}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{2n}}}}, Li.Ex.v{5n}, {==}, (sum, (one, (mo, {==})))),
    Li.lin([h, rt, y, ch, q, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n107()}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n453()}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.v{5n}}, {==}, (sum, (two, (mo, {==})))),
    Li.lin([h, rt, u, ch, q, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n107()}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n500()}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{Nu.n453()}}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.k{2n}}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.k{Nu.n400()}, Li.Ex.v{5n}}, {==}, (sum, (three, (mo, {==}))))), {==}))

# what the thunk itself costs, with the list e and with none
def hold.some(+z: Pc.Size, +b: Nat, +k: Nat, +hb: Le(b, 7n), +hk: Le(k, 6n)) -> Le(Nat.add(Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Tr.R(z)), Pc.Size.o(z))), Nat.add(Nat.add(4n, Nat.add(Tr.R(z), Pc.Size.o(z))), Nat.add(b, 0n))), Nat.add(8n, Nat.add(Tr.Late(True{}, z), Nat.add(Nat.mul(2n, k), 1n+Tr.R(z))))), 107n):
  Li.lin([b, k, Tr.R(z), Pc.Size.o(z), Tr.Late(True{}, z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{7n}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{5n, Li.Ex.v{2n}, Li.Ex.k{5n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.k{5n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{23n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}}}, Li.Ex.k{Nu.n107()}, {==}, (hb, (hk, (Tr.r.small(z), (o.small(z), (late.small(z, True{}), {==}))))))

def hold.none(+z: Pc.Size, +k: Nat, +late: Bool, +hk: Le(k, 6n)) -> Le(Nat.add(0n, Nat.add(8n, Nat.add(Tr.Late(late, z), Nat.add(Nat.mul(2n, k), 8n)))), 107n):
  Li.lin([k, Tr.Late(late, z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{8n}}}}}, Li.Ex.k{Nu.n107()}, {==}, (hk, (late.small(z, late), {==})))

# FACT: the thunk of a call
def thunk(e: By.Know, +z: Pc.Size, +n: Nat, +v: Maybe<&2, Nat>, +i: Nat, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code, +w: Nat, +k: Nat, +late: Bool, +le: Le(Var.index(v), i), +list: Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), +hk: Le(k, 6n),
  f1: Pc.Claim([Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w, Pc.Size.small{}), f2: Pc.Claim([Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w, Pc.Size.mid{}), f3: Pc.Claim([Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w, Pc.Size.large{})) ->
  Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Pc.Cost(Thunk(Code(Nil{}, None{}, v, t, dead, sm, c)), z, [e], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z))):
  match e:
    case By.Know.at{+b}:
      thunk.sum(Nat.add(Nat.add(689n, Nat.mul(256n, i)), w), Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Tr.R(z)), Pc.Size.o(z))), Nat.add(Nat.add(4n, Nat.add(Tr.R(z), Pc.Size.o(z))), Nat.add(b, 0n))), Nat.add(8n, Nat.add(Tr.Late(True{}, z), Nat.add(Nat.mul(2n, k), 1n+Tr.R(z)))), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z)), hold.some(z, b, k, env.list(Nv.Call.arg.needs(v, sm), By.Know.at{b}, z, list), hk),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.small{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.small{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.at{b}, z, Pc.Size.small{}, list), {==}, {==}, {==}, f1), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.mid{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.mid{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.at{b}, z, Pc.Size.mid{}, list), {==}, {==}, {==}, f2), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.large{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n500()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n500()}}, {==}, (claim(Pc.Size.large{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.at{b}, z, Pc.Size.large{}, list), {==}, {==}, {==}, f3), ({==}, {==}))),
        Li.lin([Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z), i, w], [Li.Hy{1n, Li.Ex.k{Nu.n118()}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n453()}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1024()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{0n}}, {==}, (value.most(z, Nv.Call.arg.needs(v, sm)), {==})))
    case By.Know.list{+g, +j}:
      thunk.sum(Nat.add(Nat.add(689n, Nat.mul(256n, i)), w), Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, Tr.R(z)), Pc.Size.o(z))), Nat.add(Nat.add(4n, Nat.add(Tr.R(z), Pc.Size.o(z))), Nat.add(1n+Tr.R(z), 0n))), Nat.add(8n, Nat.add(Tr.Late(True{}, z), Nat.add(Nat.mul(2n, k), 1n+Tr.R(z)))), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z)), hold.some(z, 1n+Tr.R(z), k, Tr.loc.seven(z), hk),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.small{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.small{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.list{g, j}, z, Pc.Size.small{}, list), {==}, {==}, {==}, f1), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.mid{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.mid{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.list{g, j}, z, Pc.Size.mid{}, list), {==}, {==}, {==}, f2), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.large{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n500()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n500()}}, {==}, (claim(Pc.Size.large{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.list{g, j}, z, Pc.Size.large{}, list), {==}, {==}, {==}, f3), ({==}, {==}))),
        Li.lin([Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z), i, w], [Li.Hy{1n, Li.Ex.k{Nu.n118()}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n453()}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1024()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{0n}}, {==}, (value.most(z, Nv.Call.arg.needs(v, sm)), {==})))
    case By.Know.lab{}:
      K.ff(Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Pc.Cost(Thunk(Code(Nil{}, None{}, v, t, dead, sm, c)), z, [By.Know.lab{}], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z))), env.list(Nv.Call.arg.needs(v, sm), By.Know.lab{}, z, list))
    case By.Know.nil{}:
      thunk.sum(Nat.add(Nat.add(689n, Nat.mul(256n, i)), w), 0n, Nat.add(8n, Nat.add(Tr.Late(late, z), Nat.add(Nat.mul(2n, k), 8n))), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z)), hold.none(z, k, late, hk),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.small{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.small{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.small{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.nil{}, z, Pc.Size.small{}, list), {==}, {==}, {==}, f1), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.mid{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.mid{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n300()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n300()}}, {==}, (claim(Pc.Size.mid{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.nil{}, z, Pc.Size.mid{}, list), {==}, {==}, {==}, f2), ({==}, {==}))),
        Li.lin([Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), Pc.Size.large{}, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, Pc.Size.large{})], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{Nu.n500()}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.k{Nu.n500()}}, {==}, (claim(Pc.Size.large{}, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, {==}, le, held.env(Nv.Call.arg.needs(v, sm), By.Know.nil{}, z, Pc.Size.large{}, list), {==}, {==}, {==}, f3), ({==}, {==}))),
        Li.lin([Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z), i, w], [Li.Hy{1n, Li.Ex.k{Nu.n118()}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.k{Nu.n453()}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1024()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{0n}}, {==}, (value.most(z, Nv.Call.arg.needs(v, sm)), {==})))
    case By.Know.imm{}:
      K.ff(Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Pc.Cost(Thunk(Code(Nil{}, None{}, v, t, dead, sm, c)), z, [By.Know.imm{}], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z))), env.list(Nv.Call.arg.needs(v, sm), By.Know.imm{}, z, list))

# FACT: the call as a value that runs at once
def direct(+z: Pc.Size, +n: Nat, +v: Maybe<&2, Nat>, +i: Nat, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code, +w: Nat, +e: By.Know, +k: Nat, +late: Bool, +le: Le(Var.index(v), i), +list: Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), +hk: Le(k, 6n), fun: Pc.Claim([Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w, z)) ->
  Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Pc.Cost(Cut3(Code(Nil{}, None{}, v, t, dead, sm, c)), z, [e], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z))):
  +x = Pc.Cost(Code(Nil{}, None{}, v, t, dead, sm, c), z, [e, By.Know.nil{}, By.Know.nil{}], k, late)
  Li.lin([x, Pc.Charge(Nv.Call.arg.needs(v, sm)), i, w, Pc.Pot([Nv.Pend.arg{t}], None{}, False{}, sm, z), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n689()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{Nu.n335()}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n1024()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{5n}}, {==}, (claim(z, Nil{}, None{}, False{}, n, v, i, t, dead, sm, c, w, e, By.Know.nil{}, By.Know.nil{}, k, late, {==}, le, list, {==}, {==}, hk, fun), (pot.value(z, Nv.Call.arg.needs(v, sm), t, sm), {==})))

# The law
# -------

def pick(z: Pc.Size, +ds: List<&2, Nv.Pend>, +me: Pc.Me(), +path: Bool, +n: Nat, +s: Pc.Mask(), +c: Cd.Code, +w: Nat, h: Pc.Claims(ds, me, path, n, s, c, w)) -> Pc.Claim(ds, me, path, n, s, c, w, z):
  match z:
    case Pc.Size.small{}:
      (a, _) = h
      a
    case Pc.Size.mid{}:
      (_, b) = h
      (a, _) = b
      a
    case Pc.Size.large{}:
      (_, b) = h
      (_, a) = b
      a

def value.of(raw: Bool, +z: Pc.Size, +n: Nat, +v: Maybe<&2, Nat>, +i: Nat, +t: Bool, +dead: Bool, +sm: Pc.Mask(), +c: Cd.Code, +w: Nat, +e: By.Know, +k: Nat, +late: Bool, +le: Le(Var.index(v), i), pl: K.P2(Pc.Is.env(Nv.Call.arg.needs(v, sm), e, z), Pc.State(k, late, z)), fun: Pc.Claims([Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w)) ->
  Le(Nat.add(320n, Nat.add(Nat.add(0n, 0n), Nat.add(Pc.Cost(Pc.Out.of(raw, Nv.Out.run(Nv.Call.arg.needs(v, sm), Cut3(Code(Nil{}, None{}, v, t, dead, sm, c)))), z, [e], k, late), Pc.Charge(Nv.Call.arg.needs(v, sm))))), Nat.add(Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), Pc.Pot(Nil{}, None{}, False{}, Nv.Call.arg.needs(v, sm), z))):
  match raw:
    case False{}:
      (li, st) = pl
      direct(z, n, v, i, t, dead, sm, c, w, e, k, late, le, li, six(late, k, z, st), pick(z, [Nv.Pend.arg{t}], None{}, False{}, n, sm, c, w, fun))
    case True{}:
      (li, st) = pl
      (f1, g) = fun
      (f2, f3) = g
      thunk(e, z, n, v, i, t, dead, sm, c, w, k, late, le, li, six(late, k, z, st), f1, f2, f3)

# LAW
def Ws.arg(z, ds, me, path, n, v, i, t, dead, raw, f, x, w, pends, tree, var, fun):
  match ds me path raw f:
    case Nil{} None{} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), tree)
    case Nil{} None{} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Nil{}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Nil{}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), tree)
    case Nil{} None{} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => _ => _ => +k => +late => pl => value.of(True{}, z, n, v, i, t, dead, s, c, w, e, k, late, var.le(v, i, var), pl, fun)
    case Nil{} None{} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => _ => _ => +k => +late => pl => value.of(False{}, z, n, v, i, t, dead, s, c, w, e, k, late, var.le(v, i, var), pl, fun)
    case Nil{} Some{+k0} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Nil{}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Nil{}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), {==}, var.le(v, i, var), pl, pot.tree(z, True{}, t, s, k0, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Nil{})}, Some{k0}, True{}, n, s, c, w, fun))
    case Nil{} Some{+k0} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Nil{}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Nil{}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), {==}, var.le(v, i, var), pl, pot.tree(z, True{}, t, s, k0, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Nil{})}, Some{k0}, True{}, n, s, c, w, fun))
    case Nil{} Some{+k0} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Nil{}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Nil{}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), {==}, var.le(v, i, var), pl, pot.tree(z, False{}, t, s, k0, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Nil{})}, Some{k0}, False{}, n, s, c, w, fun))
    case Nil{} Some{+k0} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Nil{}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Nil{}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), {==}, var.le(v, i, var), pl, pot.tree(z, False{}, t, s, k0, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Nil{})}, Some{k0}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} None{} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, None{}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, None{}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, True{}, t, j, rest, None{}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, None{}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} None{} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, None{}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, None{}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, True{}, t, j, rest, None{}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, None{}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} None{} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, None{}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, None{}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, False{}, t, j, rest, None{}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, None{}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} None{} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, None{}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, None{}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, False{}, t, j, rest, None{}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, None{}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} Some{+k0} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, True{}, t, j, rest, Some{k0}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, Some{k0}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} Some{+k0} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, True{}, t, j, rest, Some{k0}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, Some{k0}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} Some{+k0} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, False{}, t, j, rest, Some{k0}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, Some{k0}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.arg{+j}, +rest} Some{+k0} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.arg{j}, rest}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.arg{j}, rest}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.arg(z, False{}, t, j, rest, Some{k0}, s, Nv.Call.arg.needs(v, s)), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.arg{j}, rest})}, Some{k0}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} None{} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, None{}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, None{}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, True{}, Nv.Call.arg.needs(v, s), t, j, rest, None{}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, None{}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} None{} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, None{}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, None{}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, True{}, Nv.Call.arg.needs(v, s), t, j, rest, None{}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, None{}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} None{} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, None{}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, None{}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, False{}, Nv.Call.arg.needs(v, s), t, j, rest, None{}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, None{}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} None{} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, None{}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, None{}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, False{}, Nv.Call.arg.needs(v, s), t, j, rest, None{}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, None{}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} Some{+k0} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, True{}, Nv.Call.arg.needs(v, s), t, j, rest, Some{k0}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, Some{k0}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} Some{+k0} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, Some{k0}, True{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, Some{k0}, True{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, True{}, Nv.Call.arg.needs(v, s), t, j, rest, Some{k0}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, Some{k0}, True{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} Some{+k0} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, False{}, Nv.Call.arg.needs(v, s), t, j, rest, Some{k0}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, Some{k0}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.two{+j}, +rest} Some{+k0} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      +e => +p => +a => +k => +late => pl => waits(z, Con{Nv.Pend.two{j}, rest}, Some{k0}, False{}, n, v, i, t, dead, s, c, w, e, p, a, k, late, Pc.Pot(Con{Nv.Pend.two{j}, rest}, Some{k0}, False{}, Nv.Call.arg.needs(v, s), z), pends, var.le(v, i, var), pl, pot.two(z, False{}, Nv.Call.arg.needs(v, s), t, j, rest, Some{k0}, s), pick(z, Con{Nv.Pend.arg{t}, Nv.Pend.args(Con{Nv.Pend.two{j}, rest})}, Some{k0}, False{}, n, s, c, w, fun))
    case Con{Nv.Pend.field{+j}, +rest} None{} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} None{} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} None{} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, None{}, False{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} None{} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, None{}, False{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} Some{+k0} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, Some{k0}, True{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} Some{+k0} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, Some{k0}, True{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} Some{+k0} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, Some{k0}, False{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.field{+j}, +rest} Some{+k0} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.field{j}, rest}, Some{k0}, False{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.field{j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} None{} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} None{} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, None{}, True{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} None{} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, None{}, False{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} None{} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, None{}, False{}, n, Pc.Out.needs(Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(None{}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} Some{+k0} True{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, Some{k0}, True{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} Some{+k0} True{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, Some{k0}, True{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} Some{+k0} False{} True{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, Some{k0}, False{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(True{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
    case Con{Nv.Pend.fields{+m, +j}, +rest} Some{+k0} False{} False{} Nv.Out{+s, +c, +c1, +c2, +p2}:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{m, j}, rest}, Some{k0}, False{}, n, Pc.Out.needs(Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Pc.Out.of(False{}, Nv.App.out(Some{k0}, Nv.Call.arg{v, t}, dead, Con{Nv.Pend.fields{m, j}, rest}, Nv.Out{s, c, c1, c2, p2}, x)), Nat.add(Nat.add(1024n, Nat.mul(256n, i)), w), z), pends)
