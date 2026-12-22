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
          Li.lin([x2, Tr.Late(l2, z), By.Price(u, Tr.R(z)), x, Tr.Late(l, z), Tr.R(z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{5n, Li.Ex.v{5n}}}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{5n, Li.Ex.v{5n}}}}, {==}, (g, {==}))))

# The variable
# ------------

# the entry q of the list e
def entry(-P: Nv.Ops -> Type, q: Nat, +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +top: Nat, +h: Run(z, env0, late, s), +ie: Pc.Is.list(By.Atom.know(e, Sx.env(s)), z), +t: Le(Nat.add(Spent(z, s), Nat.mul(52n, 1n+q)), top),
  next: @+a: Cd.Atom -> @+s2: Sx -> @+h2: Run(z, env0, late, s2) -> @+ea: Entry(a, Sx.env(s2), z) -> @+t2: Le(Spent(z, s2), top) -> P(Nv.Ops{Sx.ops(s2), a, Sx.n(s2)})) -> P(Nv.Ops.entry(q, e, Sx.n(s), Sx.ops(s))):
  match q s:
    case 0n Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Ops{Con{Nv.Op.open{e}, ops}, Cd.Atom.loc{n}, 2n+n}), e, z, env0, late, s0, h, ie, +u => +v => +x2 => +l2 => +h2 => +ea => +lb => +g => next(Cd.Atom.loc{n}, Sx.open(e, u, v, x2, l2, s0), h2, ea,
        Li.lin([x2, Tr.Late(l2, z), x, Tr.Late(l, z), Tr.R(z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.mul{52n, Li.Ex.k{1n}}}, Li.Ex.v{5n}}, Li.Hy{5n, Li.Ex.v{4n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{5n}, {==}, (g, (t, (Tr.r.small(z), {==}))))))
    case 1n+(+q2) Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Ops.entry(q2, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops})), e, z, env0, late, s0, h, ie, +u => +v => +x2 => +l2 => +h2 => +ea => +lb => +g => entry(P, q2, Cd.Atom.loc{1n+n}, z, env0, late, Sx.open(e, u, v, x2, l2, s0), top, h2, K.p2.snd(Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{1n+n}, Os.size(Os.with(env, [u, v])))), Pc.Is.list(By.Atom.know(Cd.Atom.loc{1n+n}, Os.with(env, [u, v])), z), lb),
        Li.lin([x2, Tr.Late(l2, z), x, Tr.Late(l, z), Tr.R(z), q2, top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.mul{52n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}}, Li.Ex.v{6n}}, Li.Hy{5n, Li.Ex.v{4n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.mul{52n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{5n}}}}, Li.Ex.v{6n}, {==}, (g, (t, (Tr.r.small(z), {==})))), next))

# The arguments that wait
# -----------------------

# the pair of the entry a taken apart: a label and two parts
def Sx.unpair(+a: Cd.Atom, +z: Pc.Size, s: Sx) -> Sx:
  match s:
    case Sx{ops, n, x, +env, _, more}:
      +new = {[By.Know.loc(Tr.R(z)), By.Know.load(Tr.R(z)), By.Know.load(Tr.R(z))] : Os.Env()}
      Sx{Con{Nv.Op.unpair{a}, ops}, 3n+n, Nat.add(x, Nat.add(Nat.add(56n, Nat.mul(6n, Tr.R(z))), Nat.mul(3n, By.Atom.price(a, env, Tr.R(z))))), Os.with(env, new), False{}, Os.with(more, new)}

def load.most(z: Pc.Size) -> Le(5n+Tr.R(z), Tr.Most(z)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def seven.most(z: Pc.Size) -> Le(7n, Tr.Most(z)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def eight.most(z: Pc.Size) -> Le(8n, Tr.Most(z)):
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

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
           ((at.old(env, new, 1n, n, sz, {==}), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{Nat.add(1n, n)}, Os.with(env, new)), By.Know.load(Tr.R(z)), Os.know.at(env, new, 1n, n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); load.most(z))),
            (at.old(env, new, 2n, n, sz, {==}), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{Nat.add(2n, n)}, Os.with(env, new)), By.Know.load(Tr.R(z)), Os.know.at(env, new, 2n, n, sz)) : Le(By.Price(_, Tr.R(z)), Tr.Most(z)); load.most(z))))),
          Li.lin([By.Atom.price(a, env, Tr.R(z)), Tr.Most(z), x, Tr.R(z), Tr.Late(l, z)], [Li.Hy{3n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{3n, Li.Ex.v{1n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{56n}, Li.Ex.mul{6n, Li.Ex.v{3n}}}, Li.Ex.mul{3n, Li.Ex.v{0n}}}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.mul{6n, Li.Ex.v{3n}}}}, {==}, (pa, (Tr.most.small(z), {==})))))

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
      +m4 = con(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, made.run(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3), ({==}, seven.most(z)), made.listed(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3))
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
        Li.lin([Spent(z, s6), Spent(z, s5), Tr.R(z), Spent(z, s4), Spent(z, s3), Spent(z, s2), Spent(z, s0), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.mul{6n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.k{248n}}, Li.Ex.v{7n}}, Li.Hy{14n, Li.Ex.v{2n}, Li.Ex.k{5n}}], Li.Ex.v{0n}, Li.Ex.v{7n}, {==}, (made.spent(Cd.Atom.loc{n}, Cd.Atom.loc{5n+n}, z, env0, late, s5, m6), (made.spent(Cd.Atom.loc{1n+n}, Cd.Atom.loc{4n+n}, z, env0, late, s4, m5), (made.spent(Nv.Atom.flag(False{}), Cd.Atom.loc{3n+n}, z, env0, late, s3, m4), (made.spent(Cd.Atom.loc{2n+n}, Cd.Atom.loc{1n+m}, z, env0, late, s2, m3), (t2, (t, (Tr.r.small(z), {==})))))))))

# FACT: the list of the arguments ds, with no pair in one entry
def args(-P: Nv.Ops -> Type, ds: List<&2, Nv.Pend>, +p: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, s: Sx, +a: Cd.Atom, +top: Nat, +ok: Pc.Ok(Pc.Pends.ok(ds)), +h: Run(z, env0, late, s), +lp: Listed(p, Sx.env(s), z), +ea: Entry(a, Sx.env(s), z), +t: Le(Nat.add(Spent(z, s), 300n), top),
  next: Then(P, z, env0, late, a, top)) -> P(Nv.Pend.args.ops(ds, p, Sx.n(s), Sx.ops(s))):
  match ds s:
    case Nil{} +s0:
      next(p, s0, h, lp, ea, Li.lin([Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{300n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})))
    case Con{Nv.Pend.arg{_}, _} +s0:
      next(p, s0, h, lp, ea, Li.lin([Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{300n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})))
    case Con{Nv.Pend.two{+q}, +rest} Sx{+ops, +n, +x, +env, +l, +more}:
      +s0 = {Sx{ops, n, x, env, l, more} : Sx}
      open(P(Nv.Pend.args.ops(Con{Nv.Pend.two{q}, rest}, p, n, ops)), p, z, env0, late, s0, h, K.p2.snd(Pc.Ok(Ws.Atom.is_old(p, Os.size(env))), Pc.Is.list(By.Atom.know(p, env), z), lp),
        +u => +v => +x2 => +l2 => +h1 => +e1 => +l1 => +g => pair.lists(P, z, env0, late, a, n, Sx.open(p, u, v, x2, l2, s0), top, unpair(Cd.Atom.loc{n}, z, env0, late, Sx.open(p, u, v, x2, l2, s0), h1, e1), l1, entry.with(a, env, [u, v], z, ea),
          Li.lin([Spent(z, Sx.open(p, u, v, x2, l2, s0)), Spent(z, s0), Tr.R(z), top], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{27n}, Li.Ex.mul{5n, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{300n}}, Li.Ex.v{3n}}, Li.Hy{5n, Li.Ex.v{2n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{248n}}, Li.Ex.v{3n}, {==}, (g, (t, (Tr.r.small(z), {==})))), next))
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
      +m5 = con(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, made.run(xv, b, z, [e, p, a], late, s0, m4), ({==}, seven.most(z)), made.listed(xv, b, z, [e, p, a], late, s0, m4))
      +s5 = Sx.con(fl, Cd.Atom.loc{n}, z, s4)
      +h5 = made.run(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5)
      +tr = Nv.Code.trim(me, sm, v, Cd.Atom.loc{0n}, 2n+n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n+n}, c)
      +es = run.env(z, [e, p, a], late, s5, h5)
      +sz = {run.size(z, [e, p, a], late, s5, h5) : {Os.size(Sx.env(s5)) == 2n+n : Nat}}
      %Equal.sym(Nat, Pc.Cost(Nv.Ops.code(Sx.ops(s5), tr), z, [e, p, a], k, late), Nat.add(Sx.x(s5), Pc.Cost(tr, z, Sx.env(s5), k, False{})), run.cost(z, [e, p, a], late, s5, h5, tr, k)) : Le(Nat.add(q, _), Nat.add(top, Nat.add(Pc.Cut(z, sm, v), most)))
      Li.lin([q, Pc.Cost(tr, z, Sx.env(s5), k, False{}), Pc.Cut(z, sm, v), most, Sx.x(s5), Spent(z, s4), Tr.R(z), Spent(z, s0), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.add{Li.Ex.k{23n}, Li.Ex.mul{2n, Li.Ex.v{6n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.k{66n}}, Li.Ex.v{8n}}, Li.Hy{4n, Li.Ex.v{6n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (Tr.trim.sum(q, z, me, sm, v, Cd.Atom.loc{0n}, 2n+n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{1n+n}, c, Sx.env(s5), k, False{}, most, sz,
            K.and.i(Nat.is_lt(1n+n, 2n+n), Nat.is_lt(2n, 2n+n), lt.self(n), first.lt(2n, e, p, a, Sx.env(s5), Sx.more(s5), 2n+n, sz, es, {==})),
            (%Equal.sym(Os.Env(), Sx.env(s5), Os.with([e, p, a], Sx.more(s5)), es) : Pc.Is.env(Nv.Mask.or(sm, v), By.Atom.know(Cd.Atom.loc{0n}, _), z); list),
            y => l5 => iy => i => own.at(l5, q, z, me, t, rest, sm, c, e, p, a, k, most, Sx.env(s5), Sx.more(s5), Cd.Atom.loc{1n+n}, y, es, i, iy, K.p2.snd(Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{1n+n}, Os.size(Sx.env(s5)))), Pc.Is.list(By.Atom.know(Cd.Atom.loc{1n+n}, Sx.env(s5)), z), made.listed(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5)), own)), (made.spent(fl, Cd.Atom.loc{n}, z, [e, p, a], late, s4, m5), (made.spent(xv, b, z, [e, p, a], late, s0, m4), (ts, (Tr.r.small(z), {==}))))))
