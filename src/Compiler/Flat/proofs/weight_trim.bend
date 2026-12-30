# flat: what a cut costs
# ======================
#
# A cut opens the list of the variables of two terms up to the last entry that has to go, and
# builds the entries before it that stay (Nv.Ops.trim). The proof goes along both masks and
# keeps a bound for the bytes so far and for the entries that must be built again (Base). At the
# end comes any code (next), so the law of a frame can use it too.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./weight_nums.bend as Nu
import ./bytes.bend as By
import ./weight_place.bend as Pc
import ./weight_spec.bend as Ws
import ./weight_ops.bend as Os

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Atoms() -> Data:
  List<&2, Cd.Atom>

def Steps() -> Data:
  List<&2, Nv.Op>

# Prices
# ------

def R(z: Pc.Size) -> Nat:
  Pc.Size.r(z)

def Late(l: Bool, +z: Pc.Size) -> Nat:
  By.Late(l, R(z), Pc.Size.o(z))

# the most that an entry of a list takes
def Most(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, 8n, 8n, 10n)

def r.small(z: Pc.Size) -> {Nat.is_le(R(z), 5n) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def most.small(z: Pc.Size) -> {Nat.is_le(Most(z), 10n) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def loc.most(z: Pc.Size) -> {Nat.is_le(1n+R(z), Most(z)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def loc.seven(z: Pc.Size) -> {Nat.is_le(1n+R(z), 7n) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def load.most(z: Pc.Size) -> {Nat.is_le(5n+R(z), Most(z)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def seven.most(z: Pc.Size) -> {Nat.is_le(7n, Most(z)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

def eight.most(z: Pc.Size) -> {Nat.is_le(8n, Most(z)) == True{} : Bool}:
  match z:
    case Pc.Size.small{}:
      {==}
    case Pc.Size.mid{}:
      {==}
    case Pc.Size.large{}:
      {==}

# the claims in all three sizes give the one in this size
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

# a list takes at most 8 bytes
def list.seven(y: By.Know, +z: Pc.Size, h: Pc.Is.list(y, z)) -> {Nat.is_le(By.Price(y, R(z)), 8n) == True{} : Bool}:
  match y:
    case By.Know.at{+w}:
      K.le.trans(w, 7n, 8n, h, {==})
    case By.Know.list{_, _}:
      K.le.trans(1n+R(z), 7n, 8n, loc.seven(z), {==})
    case By.Know.lab{}:
      K.ff({Nat.is_le(8n, 8n) == True{} : Bool}, h)
    case By.Know.nil{}:
      {==}
    case By.Know.imm{}:
      K.ff({Nat.is_le(8n, 8n) == True{} : Bool}, h)

def not.or(l: Bool) -> Pc.Ok(Bool.or(Bool.not(l), l)):
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# Entries that stay
# -----------------

# each atom of xs is a value of env that a list can have as its entry
def Kept(xs: Atoms(), +env: Os.Env(), +z: Pc.Size) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(K.P2(Pc.Ok(Ws.Atom.is_old(x, Os.size(env))), {Nat.is_le(By.Atom.price(x, env, R(z)), Most(z)) == True{} : Bool}), Kept(rest, env, z))

# what it takes to build them
def Built(xs: Atoms(), +env: Os.Env(), +r: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, r)), By.Atom.price(x, env, r)), Built(rest, env, r))

def lt.with(i: Nat, n: Nat, +m: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> {Nat.is_lt(i, Nat.add(n, m)) == True{} : Bool}:
  match i n:
    case 0n 0n:
      K.ff({Nat.is_lt(0n, m) == True{} : Bool}, h)
    case 1n+(+j) 0n:
      K.ff({Nat.is_lt(1n+j, m) == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+j 1n+p:
      lt.with(j, p, m, h)

def old.with(x: Cd.Atom, +env: Os.Env(), +more: Os.Env(), h: Pc.Ok(Ws.Atom.is_old(x, Os.size(env)))) -> Pc.Ok(Ws.Atom.is_old(x, Os.size(Os.with(env, more)))):
  match x:
    case Cd.Atom.loc{+i}:
      %Equal.sym(Nat, Os.size(Os.with(env, more)), Nat.add(Os.size(env), Os.size(more)), Os.size.with(env, more)) : {Nat.is_lt(i, _) == True{} : Bool}
      lt.with(i, Os.size(env), Os.size(more), h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

def kept.with(xs: Atoms(), +env: Os.Env(), +more: Os.Env(), +z: Pc.Size, h: Kept(xs, env, z)) -> Kept(xs, Os.with(env, more), z):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (+u, v) = a
      ((old.with(x, env, more, u), (%Equal.sym(By.Know, By.Atom.know(x, Os.with(env, more)), By.Atom.know(x, env), Os.know.old(x, env, more, u)) : {Nat.is_le(By.Price(_, R(z)), Most(z)) == True{} : Bool}; v)), kept.with(rest, env, more, z, b))

def built.with(xs: Atoms(), +env: Os.Env(), +more: Os.Env(), +z: Pc.Size, h: Kept(xs, env, z)) -> {Built(xs, Os.with(env, more), R(z)) == Built(xs, env, R(z)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (a, b) = h
      (u, _) = a
      %Equal.sym(By.Know, By.Atom.know(x, Os.with(env, more)), By.Atom.know(x, env), Os.know.old(x, env, more, u)) :
        {Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, R(z))), By.Price(_, R(z))), Built(rest, Os.with(env, more), R(z))) == Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, R(z))), By.Atom.price(x, env, R(z))), Built(rest, env, R(z))) : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, R(z))), By.Atom.price(x, env, R(z))), n), Built(rest, Os.with(env, more), R(z)), Built(rest, env, R(z)), built.with(rest, env, more, z, b))

# Where a cut stands
# ------------------

# from the environment env0 on, the steps ops lead to env with x bytes, where the last value has
# the number n - 1; more: what is new in it
def At(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env()) -> Data:
  K.P2(K.P2({Os.Ops.st(ops, R(z), Pc.Size.o(z), Os.St{0n, env0, late}) == Os.St{x, env, l} : Os.St}, {Os.size(env) == n : Nat}), K.P2({env == Os.with(env0, more) : Os.Env()}, Pc.Ok(Bool.or(Bool.not(l), late))))

# the end of a cut: y is the list that it gives
def Done(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +y: Cd.Atom, +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +top: Nat) -> Data:
  K.P2(At(z, env0, late, ops, n, x, env, l, more), K.P2(Pc.Is.list(By.Atom.know(y, env), z), {Nat.is_le(Nat.add(x, Late(l, z)), top) == True{} : Bool}))

# what comes behind it
def Next(-P: Nv.Ops -> Type, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +top: Nat) -> Type:
  @+ops: Steps() -> @+y: Cd.Atom -> @+n: Nat -> @+x: Nat -> @+env: Os.Env() -> @+l: Bool -> @+more: Os.Env() -> Done(z, env0, late, ops, y, n, x, env, l, more, top) -> P(Nv.Ops{ops, y, n})

def at.st(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), h: At(z, env0, late, ops, n, x, env, l, more)) -> {Os.Ops.st(ops, R(z), Pc.Size.o(z), Os.St{0n, env0, late}) == Os.St{x, env, l} : Os.St}:
  (a, _) = h
  (b, _) = a
  b

def at.size(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), h: At(z, env0, late, ops, n, x, env, l, more)) -> {Os.size(env) == n : Nat}:
  (a, _) = h
  (_, b) = a
  b

def at.env(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), h: At(z, env0, late, ops, n, x, env, l, more)) -> {env == Os.with(env0, more) : Os.Env()}:
  (_, a) = h
  (b, _) = a
  b

def at.late(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), h: At(z, env0, late, ops, n, x, env, l, more)) -> Pc.Ok(Bool.or(Bool.not(l), late)):
  (_, a) = h
  (_, b) = a
  b

# one step more, which adds the values new
def at.step(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +op: Nv.Op, +x2: Nat, +new: Os.Env(), +l2: Bool, +h: At(z, env0, late, ops, n, x, env, l, more),
  e: {Os.Op.st(op, R(z), Pc.Size.o(z), Os.St{x, env, l}) == Os.St{x2, Os.with(env, new), l2} : Os.St}, i: Pc.Ok(Bool.or(Bool.not(l2), late))) -> At(z, env0, late, Con{op, ops}, Nat.add(Os.size(new), n), x2, Os.with(env, new), l2, Os.with(more, new)):
  (((%Equal.sym(Os.St, Os.Ops.st(ops, R(z), Pc.Size.o(z), Os.St{0n, env0, late}), Os.St{x, env, l}, at.st(z, env0, late, ops, n, x, env, l, more, h)) : {Os.Op.st(op, R(z), Pc.Size.o(z), _) == Os.St{x2, Os.with(env, new), l2} : Os.St}; e),
      Equal.trans(Nat, Os.size(Os.with(env, new)), Nat.add(Os.size(env), Os.size(new)), Nat.add(Os.size(new), n), Os.size.with(env, new), (%at.size(z, env0, late, ops, n, x, env, l, more, h) : {Nat.add(Os.size(env), Os.size(new)) == Nat.add(Os.size(new), _) : Nat}; K.add.comm(Os.size(env), Os.size(new))))),
    (Equal.trans(Os.Env(), Os.with(env, new), Os.with(Os.with(env0, more), new), Os.with(env0, Os.with(more, new)), Equal.cong(Os.Env(), Os.Env(), t => Os.with(t, new), env, Os.with(env0, more), at.env(z, env0, late, ops, n, x, env, l, more, h)), Os.with.with(env0, more, new)), i))

# Building
# --------

# the bytes so far, and those that are sure to come
def Base(+x: Nat, +l: Bool, +xs: Atoms(), +env: Os.Env(), +z: Pc.Size) -> Nat:
  Nat.add(Nat.add(x, Late(l, z)), Built(xs, env, R(z)))

# FACT: the entries xs before the list b
def rebuild(-P: Nv.Ops -> Type, xs: Atoms(), +b: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +top: Nat, +h: At(z, env0, late, ops, n, x, env, l, more), +kx: Kept(xs, env, z), +ib: Pc.Is.list(By.Atom.know(b, env), z), +t: {Nat.is_le(Base(x, l, xs, env, z), top) == True{} : Bool},
  next: Next(P, z, env0, late, top)) -> P(Nv.Ops.rebuild(xs, b, n, ops)):
  match xs:
    case Nil{}:
      next(ops, b, n, x, env, l, more, (h, (ib, Li.lin([x, Late(l, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (t, {==})))))
    case Con{+y, +rest}:
      +new = {[By.Know.list{By.Atom.know(y, env), By.Atom.know(b, env)}] : Os.Env()}
      +py = By.Atom.price(y, env, R(z))
      +pb = By.Atom.price(b, env, R(z))
      +x2 = Nat.add(x, Nat.add(Nat.add(6n, Nat.mul(2n, R(z))), Nat.add(Late(l, z), Nat.add(py, pb))))
      +env2 = Os.with(env, new)
      +ky = K.p2.fst(K.P2(Pc.Ok(Ws.Atom.is_old(y, Os.size(env))), {Nat.is_le(py, Most(z)) == True{} : Bool}), Kept(rest, env, z), kx)
      +kr = K.p2.snd(K.P2(Pc.Ok(Ws.Atom.is_old(y, Os.size(env))), {Nat.is_le(py, Most(z)) == True{} : Bool}), Kept(rest, env, z), kx)
      rebuild(P, rest, Cd.Atom.loc{n}, z, env0, late, Con{Nv.Op.con{y, b}, ops}, 1n+n, x2, env2, False{}, Os.with(more, new), top,
        at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.con{y, b}, x2, new, False{}, h, {==}, {==}),
        kept.with(rest, env, new, z, kr),
        (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{n}, env2), By.Know.list{By.Atom.know(y, env), By.Atom.know(b, env)}, Os.know.here(env, By.Know.list{By.Atom.know(y, env), By.Atom.know(b, env)}, Nil{}, n, at.size(z, env0, late, ops, n, x, env, l, more, h))) : Pc.Is.list(_, z);
          (K.p2.snd(Pc.Ok(Ws.Atom.is_old(y, Os.size(env))), {Nat.is_le(py, Most(z)) == True{} : Bool}, ky), ib)),
        (%Equal.sym(Nat, Built(rest, env2, R(z)), Built(rest, env, R(z)), built.with(rest, env, new, z, kr)) : {Nat.is_le(Nat.add(Nat.add(x2, 0n), _), top) == True{} : Bool};
          Li.lin([x, Late(l, z), R(z), py, Built(rest, env, R(z)), top, pb], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}}}}}, Li.Ex.k{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (t, (list.seven(By.Atom.know(b, env), z, ib), {==})))),
        next)

# One list opened
# ---------------

# what comes behind it: its head u and its tail v are new values
def Opened(-P: Type, y: By.Know, +z: Pc.Size, +late: Bool, +x: Nat, +env: Os.Env(), +l: Bool) -> Type:
  +y0 = y
  @+u: By.Know -> @+v: By.Know -> @+x2: Nat -> @+l2: Bool -> @+e: {Os.St.open(y0, R(z), Pc.Size.o(z), Os.St{x, env, l}) == Os.St{x2, Os.with(env, [u, v]), l2} : Os.St} -> @+pu: {Nat.is_le(By.Price(u, R(z)), Most(z)) == True{} : Bool} -> @+iv: Pc.Is.list(v, z) -> @+i: Pc.Ok(Bool.or(Bool.not(l2), late)) ->
    @+t: {Nat.is_le(Nat.add(Nat.add(x2, Late(l2, z)), By.Price(u, R(z))), Nat.add(Nat.add(x, Late(l, z)), Nat.add(29n, Nat.mul(5n, R(z))))) == True{} : Bool} -> P

def open.unknown(-P: Type, +w: Nat, +z: Pc.Size, +late: Bool, +x: Nat, +env: Os.Env(), +l: Bool, +h: {Nat.is_le(w, 8n) == True{} : Bool},
  next: @+u: By.Know -> @+v: By.Know -> @+x2: Nat -> @+l2: Bool -> @+e: {Os.St{Nat.add(x, Nat.add(Nat.add(12n, Nat.mul(4n, R(z))), Nat.add(Late(l, z), Nat.mul(2n, w)))), Os.with(env, [By.Know.loc(R(z)), By.Know.loc(R(z))]), False{}} == Os.St{x2, Os.with(env, [u, v]), l2} : Os.St} -> @+pu: {Nat.is_le(By.Price(u, R(z)), Most(z)) == True{} : Bool} -> @+iv: Pc.Is.list(v, z) -> @+i: Pc.Ok(Bool.or(Bool.not(l2), late)) ->
    @+t: {Nat.is_le(Nat.add(Nat.add(x2, Late(l2, z)), By.Price(u, R(z))), Nat.add(Nat.add(x, Late(l, z)), Nat.add(29n, Nat.mul(5n, R(z))))) == True{} : Bool} -> P) -> P:
  next(By.Know.loc(R(z)), By.Know.loc(R(z)), Nat.add(x, Nat.add(Nat.add(12n, Nat.mul(4n, R(z))), Nat.add(Late(l, z), Nat.mul(2n, w)))), False{}, {==}, loc.most(z), loc.seven(z), {==},
    Li.lin([w, x, R(z), Late(l, z)], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{5n, Li.Ex.v{2n}}}}, {==}, (h, {==})))

def opened(-P: Type, y: By.Know, +z: Pc.Size, +late: Bool, +x: Nat, +env: Os.Env(), +l: Bool, iy: Pc.Is.list(y, z), +i: Pc.Ok(Bool.or(Bool.not(l), late)), next: Opened(P, y, z, late, x, env, l)) -> P:
  match y:
    case By.Know.at{+w}:
      open.unknown(P, w, z, late, x, env, l, K.le.trans(w, 7n, 8n, iy, {==}), next)
    case By.Know.list{+u, +v}:
      (+pu, iv) = iy
      next(u, v, x, l, {==}, pu, iv, i, Li.lin([By.Price(u, R(z)), Most(z), x, Late(l, z), R(z)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{5n, Li.Ex.v{4n}}}}, {==}, (pu, (most.small(z), {==}))))
    case By.Know.lab{}:
      K.ff(P, iy)
    case By.Know.nil{}:
      open.unknown(P, 8n, z, late, x, env, l, {==}, next)
    case By.Know.imm{}:
      K.ff(P, iy)

# Along both masks
# ----------------

# m entries: each of them can be opened and built again
def Way(m: Nat, +z: Pc.Size) -> Nat:
  match m:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Nat.add(43n, Nat.mul(7n, R(z))), Nat.mul(128n, p))

def way.small(m: Nat, +z: Pc.Size) -> {Nat.is_le(Way(m, z), Nat.mul(128n, m)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([R(z), p], [Li.Hy{7n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (r.small(z), {==}))

def Both(a: Pc.Mask(), b: Pc.Mask()) -> Nat:
  Nat.min(Pc.Len(a), Pc.Len(b))

# the rest of a cut from the masks a and b on, in any state
def Rest(-P: Nv.Ops -> Type, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +top: Nat, +a: Pc.Mask(), +b: Pc.Mask()) -> Type:
  @+e: Cd.Atom -> @+ops: Steps() -> @+n: Nat -> @+xs: Atoms() -> @+x: Nat -> @+env: Os.Env() -> @+l: Bool -> @+more: Os.Env() -> @+h: At(z, env0, late, ops, n, x, env, l, more) -> @+kx: Kept(xs, env, z) -> @+ie: Pc.Is.list(By.Atom.know(e, env), z) ->
    @+t: {Nat.is_le(Nat.add(Base(x, l, xs, env, z), Way(Both(a, b), z)), top) == True{} : Bool} -> P(Nv.Ops.trim.go(a, b, Nv.Mask.gone(a, b), e, n, ops, xs))

def Kept.with(keep: Bool, y: Cd.Atom, xs: Atoms()) -> Atoms():
  match keep:
    case True{}:
      Con{y, xs}
    case False{}:
      xs

def lt.more(n: Nat, +m: Nat) -> {Nat.is_lt(n, Nat.add(n, 1n+m)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.more(p, m)

# the first new value is one of env with it
def new.old(+env: Os.Env(), +u: By.Know, +more: Os.Env(), +n: Nat, e: {Os.size(env) == n : Nat}) -> Pc.Ok(Ws.Atom.is_old(Cd.Atom.loc{n}, Os.size(Os.with(env, Con{u, more})))):
  %e : {Nat.is_lt(_, Os.size(Os.with(env, Con{u, more}))) == True{} : Bool}
  %Equal.sym(Nat, Os.size(Os.with(env, Con{u, more})), Nat.add(Os.size(env), 1n+Os.size(more)), Os.size.with(env, Con{u, more})) : {Nat.is_lt(Os.size(env), _) == True{} : Bool}
  lt.more(Os.size(env), Os.size(more))

# the entry of e is opened. keep: it stays
def pass(-P: Nv.Ops -> Type, keep: Bool, +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +xs: Atoms(), +top: Nat, +a: Pc.Mask(), +b: Pc.Mask(), +h: At(z, env0, late, ops, n, x, env, l, more), +kx: Kept(xs, env, z), +ie: Pc.Is.list(By.Atom.know(e, env), z),
  +t: {Nat.is_le(Nat.add(Base(x, l, xs, env, z), Nat.add(Nat.add(43n, Nat.mul(7n, R(z))), Nat.mul(128n, Both(a, b)))), top) == True{} : Bool}, rest: Rest(P, z, env0, late, top, a, b)) ->
  P(Nv.Ops.trim.go(a, b, Nv.Mask.gone(a, b), Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Kept.with(keep, Cd.Atom.loc{n}, xs))):
  match keep:
    case True{}:
      opened(P(Nv.Ops.trim.go(a, b, Nv.Mask.gone(a, b), Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs})), By.Atom.know(e, env), z, late, x, env, l, ie, at.late(z, env0, late, ops, n, x, env, l, more, h),
        +u => +v => +x2 => +l2 => +eq => +pu => +iv => +i => +g => rest(Cd.Atom.loc{1n+n}, Con{Nv.Op.open{e}, ops}, 2n+n, Con{Cd.Atom.loc{n}, xs}, x2, Os.with(env, [u, v]), l2, Os.with(more, [u, v]),
          at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.open{e}, x2, [u, v], l2, h, eq, i),
          ((new.old(env, u, [v], n, at.size(z, env0, late, ops, n, x, env, l, more, h)), (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{n}, Os.with(env, [u, v])), u, Os.know.here(env, u, [v], n, at.size(z, env0, late, ops, n, x, env, l, more, h))) : {Nat.is_le(By.Price(_, R(z)), Most(z)) == True{} : Bool}; pu)), kept.with(xs, env, [u, v], z, kx)),
          (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{1n+n}, Os.with(env, [u, v])), v, Os.know.next(env, u, v, Nil{}, n, at.size(z, env0, late, ops, n, x, env, l, more, h))) : Pc.Is.list(_, z); iv),
          (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{n}, Os.with(env, [u, v])), u, Os.know.here(env, u, [v], n, at.size(z, env0, late, ops, n, x, env, l, more, h))) :
              {Nat.is_le(Nat.add(Nat.add(Nat.add(x2, Late(l2, z)), Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, R(z))), By.Price(_, R(z))), Built(xs, Os.with(env, [u, v]), R(z)))), Way(Both(a, b), z)), top) == True{} : Bool};
            %Equal.sym(Nat, Built(xs, Os.with(env, [u, v]), R(z)), Built(xs, env, R(z)), built.with(xs, env, [u, v], z, kx)) :
              {Nat.is_le(Nat.add(Nat.add(Nat.add(x2, Late(l2, z)), Nat.add(Nat.add(Nat.add(14n, Nat.mul(2n, R(z))), By.Price(u, R(z))), _)), Way(Both(a, b), z)), top) == True{} : Bool};
            Li.lin([x, Late(l, z), Built(xs, env, R(z)), R(z), Both(a, b), top, x2, Late(l2, z), By.Price(u, R(z)), Way(Both(a, b), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{3n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{5n, Li.Ex.v{3n}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}, Li.Ex.v{8n}}, Li.Ex.v{2n}}}, Li.Ex.v{9n}}, Li.Ex.v{5n}, {==}, (t, (g, (way.small(Both(a, b), z), {==})))))))
    case False{}:
      opened(P(Nv.Ops.trim.go(a, b, Nv.Mask.gone(a, b), Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, xs)), By.Atom.know(e, env), z, late, x, env, l, ie, at.late(z, env0, late, ops, n, x, env, l, more, h),
        +u => +v => +x2 => +l2 => +eq => +pu => +iv => +i => +g => rest(Cd.Atom.loc{1n+n}, Con{Nv.Op.open{e}, ops}, 2n+n, xs, x2, Os.with(env, [u, v]), l2, Os.with(more, [u, v]),
          at.step(z, env0, late, ops, n, x, env, l, more, Nv.Op.open{e}, x2, [u, v], l2, h, eq, i),
          kept.with(xs, env, [u, v], z, kx),
          (%Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{1n+n}, Os.with(env, [u, v])), v, Os.know.next(env, u, v, Nil{}, n, at.size(z, env0, late, ops, n, x, env, l, more, h))) : Pc.Is.list(_, z); iv),
          (%Equal.sym(Nat, Built(xs, Os.with(env, [u, v]), R(z)), Built(xs, env, R(z)), built.with(xs, env, [u, v], z, kx)) : {Nat.is_le(Nat.add(Nat.add(Nat.add(x2, Late(l2, z)), _), Way(Both(a, b), z)), top) == True{} : Bool};
            Li.lin([x, Late(l, z), Built(xs, env, R(z)), R(z), Both(a, b), top, x2, Late(l2, z), By.Price(u, R(z)), Way(Both(a, b), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{3n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{8n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{29n}, Li.Ex.mul{5n, Li.Ex.v{3n}}}}}, Li.Hy{1n, Li.Ex.v{9n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{7n}}, Li.Ex.v{2n}}, Li.Ex.v{9n}}, Li.Ex.v{5n}, {==}, (t, (g, (way.small(Both(a, b), z), {==})))))))

# FACT: the cut from here on
def go.con(-P: Nv.Ops -> Type, u: Bool, v: Bool, g: Nat, +a: Pc.Mask(), +b: Pc.Mask(), +e: Cd.Atom, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +xs: Atoms(), +top: Nat, +h: At(z, env0, late, ops, n, x, env, l, more), +kx: Kept(xs, env, z), +ie: Pc.Is.list(By.Atom.know(e, env), z),
  +t: {Nat.is_le(Nat.add(Base(x, l, xs, env, z), Nat.add(Nat.add(43n, Nat.mul(7n, R(z))), Nat.mul(128n, Both(a, b)))), top) == True{} : Bool}, +eg: {Nv.Mask.gone(a, b) == g : Nat}, next: Next(P, z, env0, late, top), ih: Next(P, z, env0, late, top) -> Rest(P, z, env0, late, top, a, b)) ->
  P(Nv.Ops.trim.go(Con{u, a}, Con{v, b}, Nv.Mask.gone(Con{u, a}, Con{v, b}), e, n, ops, xs)):
  match u v g:
    case True{} True{} 0n:
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 0n, eg) : P(Nv.Ops.trim.go(Con{True{}, a}, Con{True{}, b}, _, e, n, ops, xs))
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), R(z), Both(a, b), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (t, {==})), next)
    case True{} True{} 1n+(+g2):
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 1n+g2, eg) : P(Nv.Ops.trim.go(Con{True{}, a}, Con{True{}, b}, _, e, n, ops, xs))
      %eg : P(Nv.Ops.trim.go(a, b, _, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}))
      pass(P, True{}, e, z, env0, late, ops, n, x, env, l, more, xs, top, a, b, h, kx, ie, t, ih(next))
    case True{} False{} 0n:
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 0n, eg) : P(Nv.Ops.trim.go(Con{True{}, a}, Con{False{}, b}, _, e, n, ops, xs))
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), R(z), Both(a, b), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (t, {==})), next)
    case True{} False{} 1n+(+g2):
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 1n+g2, eg) : P(Nv.Ops.trim.go(Con{True{}, a}, Con{False{}, b}, _, e, n, ops, xs))
      %eg : P(Nv.Ops.trim.go(a, b, _, Cd.Atom.loc{1n+n}, 2n+n, Con{Nv.Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs}))
      pass(P, True{}, e, z, env0, late, ops, n, x, env, l, more, xs, top, a, b, h, kx, ie, t, ih(next))
    case False{} True{} 0n:
      pass(P, False{}, e, z, env0, late, ops, n, x, env, l, more, xs, top, a, b, h, kx, ie, t, ih(next))
    case False{} True{} 1n+(+g2):
      pass(P, False{}, e, z, env0, late, ops, n, x, env, l, more, xs, top, a, b, h, kx, ie, t, ih(next))
    case False{} False{} 0n:
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 0n, eg) : P(Nv.Ops.trim.go(Con{False{}, a}, Con{False{}, b}, _, e, n, ops, xs))
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), R(z), Both(a, b), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (t, {==})), next)
    case False{} False{} 1n+(+g2):
      %Equal.sym(Nat, Nv.Mask.gone(a, b), 1n+g2, eg) : P(Nv.Ops.trim.go(Con{False{}, a}, Con{False{}, b}, _, e, n, ops, xs))
      %eg : P(Nv.Ops.trim.go(a, b, _, e, n, ops, xs))
      ih(next)(e, ops, n, xs, x, env, l, more, h, kx, ie,
        Li.lin([Base(x, l, xs, env, z), R(z), Both(a, b), top, Way(Both(a, b), z)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.v{3n}, {==}, (t, (way.small(Both(a, b), z), {==}))))

def go(-P: Nv.Ops -> Type, a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size, +env0: Os.Env(), +late: Bool, +top: Nat, +e: Cd.Atom, +ops: Steps(), +n: Nat, +xs: Atoms(), +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +h: At(z, env0, late, ops, n, x, env, l, more), +kx: Kept(xs, env, z), +ie: Pc.Is.list(By.Atom.know(e, env), z),
  +t: {Nat.is_le(Nat.add(Base(x, l, xs, env, z), Way(Both(a, b), z)), top) == True{} : Bool}, next: Next(P, z, env0, late, top)) -> P(Nv.Ops.trim.go(a, b, Nv.Mask.gone(a, b), e, n, ops, xs)):
  match a b:
    case Nil{} Nil{}:
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})), next)
    case Nil{} Con{_, _}:
      rebuild(P, xs, Cd.Atom.nil{}, z, env0, late, ops, n, x, env, l, more, top, h, kx, {==}, Li.lin([Base(x, l, xs, env, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})), next)
    case Con{True{}, _} Nil{}:
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})), next)
    case Con{False{}, _} Nil{}:
      rebuild(P, xs, e, z, env0, late, ops, n, x, env, l, more, top, h, kx, ie, Li.lin([Base(x, l, xs, env, z), top], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (t, {==})), next)
    case Con{+u, +a2} Con{+v, +b2}:
      go.con(P, u, v, Nv.Mask.gone(a2, b2), a2, b2, e, z, env0, late, ops, n, x, env, l, more, xs, top, h, kx, ie, t, {==}, next,
        nx => +e2 => +ops2 => +n2 => +xs2 => +x2 => +env2 => +l2 => +more2 => +h2 => +kx2 => +ie2 => +t2 => go(P, a2, b2, z, env0, late, top, e2, ops2, n2, xs2, x2, env2, l2, more2, h2, kx2, ie2, t2, nx))

# A whole cut
# -----------

def done.at(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -y: Cd.Atom, -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), -top: Nat, h: Done(z, env0, late, ops, y, n, x, env, l, more, top)) -> At(z, env0, late, ops, n, x, env, l, more):
  (a, _) = h
  a

def done.list(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -y: Cd.Atom, -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), -top: Nat, h: Done(z, env0, late, ops, y, n, x, env, l, more, top)) -> Pc.Is.list(By.Atom.know(y, env), z):
  (_, a) = h
  (b, _) = a
  b

def done.top(-z: Pc.Size, -env0: Os.Env(), -late: Bool, -ops: Steps(), -y: Cd.Atom, -n: Nat, -x: Nat, -env: Os.Env(), -l: Bool, -more: Os.Env(), -top: Nat, h: Done(z, env0, late, ops, y, n, x, env, l, more, top)) -> {Nat.is_le(Nat.add(x, Late(l, z)), top) == True{} : Bool}:
  (_, a) = h
  (_, b) = a
  b

def first(z: Pc.Size, late: Bool) -> {Nat.is_le(Nat.add(Late(late, z), Nat.add(43n, Nat.mul(7n, R(z)))), Pc.Size.pick(z, 58n, 67n, 93n)) == True{} : Bool}:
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

def with.nil(env: Os.Env()) -> {env == Os.with(env, Nil{}) : Os.Env()}:
  match env:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Os.Env(), Os.Env(), t => Con{x, t}, rest, Os.with(rest, Nil{}), with.nil(rest))

# no step yet
def at.first(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +n: Nat, e: {Os.size(env0) == n : Nat}) -> At(z, env0, late, Nil{}, n, 0n, env0, late, Nil{}):
  (({==}, e), (with.nil(env0), not.or(late)))

# what comes behind a cut that keeps the variables a: y is their list
def Then(-P: Nv.Ops -> Type, +z: Pc.Size, +env0: Os.Env(), +late: Bool, +a: Pc.Mask(), +b: Pc.Mask()) -> Type:
  @+ops: Steps() -> @+y: Cd.Atom -> @+n: Nat -> @+x: Nat -> @+env: Os.Env() -> @+l: Bool -> @+more: Os.Env() -> @+h: At(z, env0, late, ops, n, x, env, l, more) -> @+iy: Pc.Is.env(a, By.Atom.know(y, env), z) -> @+t: {Nat.is_le(x, Pc.Cut(z, a, b)) == True{} : Bool} -> P(Nv.Ops{ops, y, n})

# FACT: a cut costs at most Cut, whatever comes behind it
def cut(-P: Nv.Ops -> Type, a: Pc.Mask(), b: Pc.Mask(), +z: Pc.Size, +env0: Os.Env(), +late: Bool, +e: Cd.Atom, +n: Nat, +size: {Os.size(env0) == n : Nat}, +list: Pc.Is.env(Nv.Mask.or(a, b), By.Atom.know(e, env0), z), next: Then(P, z, env0, late, a, b)) -> P(Nv.Ops.trim(a, b, e, n, Nil{})):
  match a b:
    case Nil{} Nil{}:
      next(Nil{}, e, n, 0n, env0, late, Nil{}, at.first(z, env0, late, n, size), list, {==})
    case Nil{} Con{_, _}:
      next(Nil{}, Cd.Atom.nil{}, n, 0n, env0, late, Nil{}, at.first(z, env0, late, n, size), {==}, {==})
    case Con{True{}, _} Nil{}:
      next(Nil{}, e, n, 0n, env0, late, Nil{}, at.first(z, env0, late, n, size), list, {==})
    case Con{False{}, _} Nil{}:
      next(Nil{}, e, n, 0n, env0, late, Nil{}, at.first(z, env0, late, n, size), list, {==})
    case Con{+u, +a2} Con{+v, +b2}:
      go(P, Con{u, a2}, Con{v, b2}, z, env0, late, Pc.Cut(z, Con{u, a2}, Con{v, b2}), e, Nil{}, n, Nil{}, 0n, env0, late, Nil{}, at.first(z, env0, late, n, size), Unit{}, list,
        Li.lin([Late(late, z), R(z), Pc.Size.pick(z, 58n, 67n, 93n), Both(a2, b2)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.mul{7n, Li.Ex.v{1n}}}, Li.Ex.mul{Nu.n128(), Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{Nu.n128(), Li.Ex.v{3n}}}, {==}, (first(z, late), {==})),
        +ops => +y => +m => +x => +env => +l => +more => +d => next(ops, y, m, x, env, l, more, done.at(z, env0, late, ops, y, m, x, env, l, more, Pc.Cut(z, Con{u, a2}, Con{v, b2}), d), done.list(z, env0, late, ops, y, m, x, env, l, more, Pc.Cut(z, Con{u, a2}, Con{v, b2}), d),
          Li.lin([x, Late(l, z), Pc.Cut(z, Con{u, a2}, Con{v, b2})], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (done.top(z, env0, late, ops, y, m, x, env, l, more, Pc.Cut(z, Con{u, a2}, Con{v, b2}), d), {==}))))

# The law
# -------

def enter.three(+a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +r: Nat, +o: Nat, +env: Os.Env(), +more: Os.Env(), +k: Nat, +l: Bool, +old: Pc.Ok(Bool.and(Ws.Atom.is_old(p, Os.size(env)), Nat.is_lt(2n, Os.size(env))))) ->
  {By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, Os.with(env, more)), By.Atom.know(Cd.Atom.loc{2n}, Os.with(env, more))], k, l) == By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)], k, l) : Nat}:
  %Equal.sym(By.Know, By.Atom.know(p, Os.with(env, more)), By.Atom.know(p, env), Os.know.old(p, env, more, K.and.l(Ws.Atom.is_old(p, Os.size(env)), Nat.is_lt(2n, Os.size(env)), old))) :
    {By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), _, By.Atom.know(Cd.Atom.loc{2n}, Os.with(env, more))], k, l) == By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)], k, l) : Nat}
  %Equal.sym(By.Know, By.Atom.know(Cd.Atom.loc{2n}, Os.with(env, more)), By.Atom.know(Cd.Atom.loc{2n}, env), Os.know.old(Cd.Atom.loc{2n}, env, more, K.and.r(Ws.Atom.is_old(p, Os.size(env)), Nat.is_lt(2n, Os.size(env)), old))) :
    {By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, env), _], k, l) == By.Code.cost(c, r, o, [By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)], k, l) : Nat}
  {==}

def enter.cost(ds: List<&2, Nv.Pend>, me: Pc.Me(), +a: Cd.Atom, +p: Cd.Atom, +c: Cd.Code, +r: Nat, +o: Nat, +env: Os.Env(), +more: Os.Env(), +k: Nat, +l: Bool, +old: Pc.Ok(Ws.Olds(ds, me, p, Os.size(env)))) ->
  {By.Code.cost(Nv.Code.enter(ds, me, a, p, c), r, o, Os.with(env, more), k, l) == By.Code.cost(c, r, o, Pc.Env.of(ds, me, By.Atom.know(a, Os.with(env, more)), By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, l) : Nat}:
  match ds me:
    case Nil{} None{}:
      {==}
    case Nil{} Some{_}:
      enter.three(a, p, c, r, o, env, more, k, l, old)
    case Con{_, _} None{}:
      enter.three(a, p, c, r, o, env, more, k, l, old)
    case Con{_, _} Some{_}:
      enter.three(a, p, c, r, o, env, more, k, l, old)

# FACT: a code d behind the steps ops
def at.cost(+z: Pc.Size, +env0: Os.Env(), +late: Bool, +ops: Steps(), +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), h: At(z, env0, late, ops, n, x, env, l, more), +d: Cd.Code, +k: Nat) -> {Pc.Cost(Nv.Ops.code(ops, d), z, env0, k, late) == Nat.add(x, Pc.Cost(d, z, env, k, l)) : Nat}:
  +s0 = {Os.St{0n, env0, late} : Os.St}
  %at.st(z, env0, late, ops, n, x, env, l, more, h) : {Pc.Cost(Nv.Ops.code(ops, d), z, env0, k, late) == Os.St.cost(_, d, R(z), Pc.Size.o(z), k) : Nat}
  Os.ops.cost(ops, d, R(z), Pc.Size.o(z), k, s0)

# the code c behind the steps of a cut: y is the list that it gets
def finish(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +env0: Os.Env(), +k: Nat, +late: Bool, +most: Nat, +top: Nat, +ops: Steps(), +y: Cd.Atom, +n: Nat, +x: Nat, +env: Os.Env(), +l: Bool, +more: Os.Env(), +h: At(z, env0, late, ops, n, x, env, l, more),
  +old: Pc.Ok(Ws.Olds(ds, me, p, Os.size(env0))), +t: {Nat.is_le(x, top) == True{} : Bool}, +g: {Nat.is_le(Nat.add(q, Pc.Cost(c, z, Pc.Env.of(ds, me, By.Atom.know(y, env), By.Atom.know(p, env0), By.Atom.know(Cd.Atom.loc{2n}, env0)), k, l)), most) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Ops.enter(me, Nv.Ops{ops, y, n}, ds, p, c), z, env0, k, late)), Nat.add(top, most)) == True{} : Bool}:
  +d = Nv.Code.enter(ds, me, y, p, c)
  +w = Pc.Cost(c, z, Pc.Env.of(ds, me, By.Atom.know(y, env), By.Atom.know(p, env0), By.Atom.know(Cd.Atom.loc{2n}, env0)), k, l)
  +ew = {(%Equal.sym(Os.Env(), env, Os.with(env0, more), at.env(z, env0, late, ops, n, x, env, l, more, h)) : {By.Code.cost(d, R(z), Pc.Size.o(z), _, k, l) == Pc.Cost(c, z, Pc.Env.of(ds, me, By.Atom.know(y, _), By.Atom.know(p, env0), By.Atom.know(Cd.Atom.loc{2n}, env0)), k, l) : Nat};
      enter.cost(ds, me, y, p, c, R(z), Pc.Size.o(z), env0, more, k, l, old)) : {By.Code.cost(d, R(z), Pc.Size.o(z), env, k, l) == w : Nat}}
  %Equal.sym(Nat, Pc.Cost(Nv.Ops.code(ops, d), z, env0, k, late), Nat.add(x, Pc.Cost(d, z, env, k, l)), at.cost(z, env0, late, ops, n, x, env, l, more, h, d, k)) : {Nat.is_le(Nat.add(q, _), Nat.add(top, most)) == True{} : Bool}
  %Equal.sym(Nat, By.Code.cost(d, R(z), Pc.Size.o(z), env, k, l), w, ew) : {Nat.is_le(Nat.add(q, Nat.add(x, _)), Nat.add(top, most)) == True{} : Bool}
  Li.lin([x, top, q, w, most], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}, {==}, (t, (g, {==})))

# FACT: the law with q more on both sides
def trim.sum(+q: Nat, +z: Pc.Size, +me: Pc.Me(), +a: Pc.Mask(), +b: Pc.Mask(), +e: Cd.Atom, +n: Nat, +ds: List<&2, Nv.Pend>, +p: Cd.Atom, +c: Cd.Code, +env: Os.Env(), +k: Nat, +late: Bool, +most: Nat, +size: {Os.size(env) == n : Nat}, olds: Pc.Ok(Ws.Olds(ds, me, p, n)), +list: Pc.Is.env(Nv.Mask.or(a, b), By.Atom.know(e, env), z),
  go: @+x: By.Know -> @+l: Bool -> Pc.Is.env(a, x, z) -> Pc.Ok(Bool.or(Bool.not(l), late)) -> {Nat.is_le(Nat.add(q, Pc.Cost(c, z, Pc.Env.of(ds, me, x, By.Atom.know(p, env), By.Atom.know(Cd.Atom.loc{2n}, env)), k, l)), most) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Code.trim(me, a, b, e, n, ds, p, c), z, env, k, late)), Nat.add(Pc.Cut(z, a, b), most)) == True{} : Bool}:
  +od = {(%Equal.sym(Nat, Os.size(env), n, size) : Pc.Ok(Ws.Olds(ds, me, p, _)); olds) : Pc.Ok(Ws.Olds(ds, me, p, Os.size(env)))}
  cut(o => {Nat.is_le(Nat.add(q, Pc.Cost(Nv.Ops.enter(me, o, ds, p, c), z, env, k, late)), Nat.add(Pc.Cut(z, a, b), most)) == True{} : Bool}, a, b, z, env, late, e, n, size, list,
    +ops => +y => +m => +x => +env2 => +l => +more => +h => +iy => +t => finish(q, z, me, ds, p, c, env, k, late, most, Pc.Cut(z, a, b), ops, y, m, x, env2, l, more, h, od, t, go(By.Atom.know(y, env2), l, iy, at.late(z, env, late, ops, m, x, env2, l, more, h))))

# LAW
def Ws.trim(z, me, a, b, e, n, ds, p, c, env, k, late, most, size, old, olds, list, go):
  trim.sum(0n, z, me, a, b, e, n, ds, p, c, env, k, late, most, size, olds, list, go)
