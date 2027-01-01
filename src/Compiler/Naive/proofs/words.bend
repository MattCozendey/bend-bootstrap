# Naive: the words of a value and the size of its term
# ====================================================
#
# A value holds at most 5/2 of a word for each node of Eval's term, and a node
# of the term stays free (Vb).

import Base
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Vc
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./kit.bend as K
import ./ghost.bend as Gh
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz

def w(v: Cd.Val) -> Nat:
  Sp.Val.words(v, False{})

# the words of an environment
def ew(v: Cd.Val) -> Nat:
  Sp.Val.words(v, True{})

def Vb(-v: Cd.Val, -t: Bk.Term) -> Data:
  Li.Le(Nat.add(Nat.mul(2n, w(v)), 5n), Nat.mul(5n, Sz.sz(t)))

# an environment of one value
def ew.one(v: Cd.Val) -> Li.Le(ew(P.en1(v)), 1n+w(v)):
  Vc.val.at.f(7n, Nat, v, u => ew(P.en1(u)), u => 1n+Nat.add(w(u), 0n), u => n => Li.Le(n, 1n+w(u)),
    +u => Li.lin([w(u)], Nil{}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==}, {==}),
    {==}, {==})

# Lists of values
# ---------------

# the list b holds at most 5/2 of a word for each of m nodes, and one node stays free
def Lb(b: Cd.Val, -m: Nat) -> Data:
  match b:
    case Cd.Val.nil{}:
      Gh.Tt()
    case _:
      Li.Le(Nat.add(Nat.mul(2n, w(b)), 5n), Nat.mul(5n, m))

def lb.G(P: Nat -> Type, r: Sigma<Nat, _ => Data>) -> Type:
  match r:
    case Tuple{n, Q}:
      Q -> P(n)

def lb.con(+h: Cd.Val, r: Cd.Val, +z: Nat, +m: Nat, p: Li.Le(Nat.add(Nat.mul(2n, w(h)), 5n), Nat.mul(5n, z)), q: Lb(r, m)) -> Lb(Cd.Val.con{h, r}, Nat.add(z, m)):
  Vc.val.at.f(7n, Sigma<Nat, _ => Data>, r, u => Tuple{w(Cd.Val.con{h, u}), Lb(u, m)}, u => Tuple{2n+Nat.add(w(h), w(u)), Li.Le(Nat.add(Nat.mul(2n, w(u)), 5n), Nat.mul(5n, m))},
    _ => lb.G(n => Li.Le(Nat.add(Nat.mul(2n, w(h)), 5n), Nat.mul(5n, z)) -> Li.Le(Nat.add(Nat.mul(2n, n), 5n), Nat.mul(5n, Nat.add(z, m)))),
    +u => q0 => p0 => Li.lin([w(h), w(u), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==}, (p0, q0, {==})),
    {==},
    _ => p0 => Li.lin([w(h), z, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (p0, {==})))(q, p)

def lb.if(b: Bool, +h: Cd.Val, +r: Cd.Val, +z: Nat, +m: Nat, p: Li.Le(Nat.add(Nat.mul(2n, w(h)), 5n), Nat.mul(5n, z)), q: Lb(r, m)) -> Lb(P.pick.if(b, h, r), Nat.add(Sz.bz(b, z), m)):
  match b:
    case True{}:
      lb.con(h, r, z, m, p, q)
    case False{}:
      q

# the words of a cell, and of a frame, that hold the list b
def lb.cell(b: Cd.Val, +m: Nat, q: Lb(b, m)) -> Li.Le(Nat.mul(2n, Sp.Cell.words(ew(P.en1(b)))), Nat.mul(5n, m)):
  Vc.val.at.f(7n, Sigma<Nat, _ => Data>, b, u => Tuple{Sp.Cell.words(ew(P.en1(u))), Lb(u, m)}, u => Tuple{2n+Nat.add(w(u), 0n), Li.Le(Nat.add(Nat.mul(2n, w(u)), 5n), Nat.mul(5n, m))},
    _ => lb.G(n => Li.Le(Nat.mul(2n, n), Nat.mul(5n, m))),
    +u => q0 => Li.lin([w(u), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q0, {==})),
    {==}, _ => Li.le.zero(Nat.mul(5n, m)))(q)

def lb.env(b: Cd.Val, +m: Nat, q: Lb(b, m)) -> Li.Le(Nat.mul(2n, ew(P.en1(b))), Nat.mul(5n, m)):
  Vc.val.at.f(7n, Sigma<Nat, _ => Data>, b, u => Tuple{ew(P.en1(u)), Lb(u, m)}, u => Tuple{1n+Nat.add(w(u), 0n), Li.Le(Nat.add(Nat.mul(2n, w(u)), 5n), Nat.mul(5n, m))},
    _ => lb.G(n => Li.Le(Nat.mul(2n, n), Nat.mul(5n, m))),
    +u => q0 => Li.lin([w(u), m], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}], Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.mul{5n, Li.Ex.v{1n}}, {==}, (q0, {==})),
    {==}, _ => Li.le.zero(Nat.mul(5n, m)))(q)

# Environments
# ------------

# the values of the environment es
def En(es: Gh.G, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match es:
    case Gh.G.con{_, a, b}:
      K.P2(Vb(Gh.val(sg, a), Gh.tm(a)), En(b, sg))
    case _:
      Gh.Tt()

# the arguments xs
def An(xs: Gh.G, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match xs:
    case Gh.G.arg{_, a, b}:
      K.P2(Vb(Gh.val(sg, a), Gh.tm(a)), An(b, sg))
    case _:
      Gh.Tt()

def pick.lb(s: List<&2, Bool>, es: Gh.G, +sg: Nm.Trie<Nv.Sig>, h: En(es, sg)) -> Lb(P.pick(s, Gh.val(sg, es)), Sz.msum(s, Sz.szs(Gh.te(es)))):
  match s es:
    case Nil{} _:
      {==}
    case Con{+b, +r} Gh.G.con{+t, +a, +c}:
      (h1, h2) = h
      lb.if(b, Gh.val(sg, a), P.pick(r, Gh.val(sg, c)), Sz.sz(Gh.tm(a)), Sz.msum(r, Sz.szs(Gh.te(c))), h1, pick.lb(r, c, sg, h2))
    case Con{+b, +r} Gh.G.lab{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.rfl{}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.opq{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.tup{_, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.bad{_}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.ref{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.fun{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.par{_, _, _, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.thk{_, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.nil{}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))
    case Con{+b, +r} Gh.G.arg{_, _, _}:
      lb.if(b, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, P.pick(r, Cd.Val.nil{}), 1n, Sz.msum(r, Nil{}), {==}, pick.lb(r, Gh.G.nil{}, sg, {==}))

# Lists of arguments
# ------------------

# the words of a partial application of the arguments l
def pw(+l: Cd.Val) -> Nat:
  Sp.List.words(l, 0n, w(l))

def two(+a: Nat, +b: Nat) -> {Nat.add(2n+a, 2n+b) == 4n+Nat.add(a, b) : Nat}:
  Equal.cong(Nat, Nat, n => 2n+n, Nat.add(a, 2n+b), 2n+Nat.add(a, b), Equal.trans(Nat, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), 2n+Nat.add(a, b), K.add_succ(a, 1n+b), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add_succ(a, b))))

def pw.G(+z: Cd.Val, p: Sigma<Nat, _ => Nat>) -> Type:
  match p:
    case Tuple{a, b}:
      {a == Nat.add(2n+w(z), b) : Nat}

def pw.con(+z: Cd.Val, r: Cd.Val) -> {pw(Cd.Val.con{z, r}) == Nat.add(2n+w(z), pw(r)) : Nat}:
  Vc.val.at.f(7n, Sigma<Nat, _ => Nat>, r,
    u => Tuple{pw(Cd.Val.con{z, u}), pw(u)}, u => Tuple{4n+Nat.add(w(z), w(u)), 2n+w(u)},
    _ => pw.G(z),
    +u => Equal.sym(Nat, Nat.add(2n+w(z), 2n+w(u)), 4n+Nat.add(w(z), w(u)), two(w(z), w(u))),
    {==}, Equal.sym(Nat, Nat.add(2n+w(z), 0n), 2n+w(z), K.add_zero(2n+w(z))))

# a list that is not empty
def w.app(+z: Cd.Val, r: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> {w(Cd.Val.con{z, Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})}) == 2n+Nat.add(w(z), w(Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}}))) : Nat}:
  Vc.val.at.f(8n, Nat, r,
    u => w(Cd.Val.con{z, Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})}),
    u => 2n+Nat.add(w(z), w(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}}))),
    u => n => {n == 2n+Nat.add(w(z), w(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}}))) : Nat},
    _ => {==}, {==}, _ => _ => {==})

def app.w.con(+z: Cd.Val, +r: Cd.Val, +f: Cd.Val, +x: Cd.Val, ih: Li.Le(w(Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})), Nat.add(pw(r), 2n+Nat.add(w(f), w(x))))) ->
  Li.Le(w(Cd.Val.con{z, Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})}), Nat.add(pw(Cd.Val.con{z, r}), 2n+Nat.add(w(f), w(x)))):
  +a = Cd.Val.append(r, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})
  %Equal.sym(Nat, w(Cd.Val.con{z, a}), 2n+Nat.add(w(z), w(a)), w.app(z, r, f, x)) : Li.Le(_, Nat.add(pw(Cd.Val.con{z, r}), 2n+Nat.add(w(f), w(x))))
  %Equal.sym(Nat, pw(Cd.Val.con{z, r}), Nat.add(2n+w(z), pw(r)), pw.con(z, r)) : Li.Le(2n+Nat.add(w(z), w(a)), Nat.add(_, 2n+Nat.add(w(f), w(x))))
  Li.lin([w(z), w(a), pw(r), w(f), w(x)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (ih, {==}))

type Fx is Data:
  Fx{f: Cd.Val, x: Cd.Val}

def Fx.words(c: Fx, u: Cd.Val) -> Nat:
  match c:
    case Fx{f, x}:
      w(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}}))

def Fx.tail(c: Fx, u: Cd.Val) -> Nat:
  match c:
    case Fx{f, x}:
      2n+Nat.add(w(f), w(x))

def Fx.bound(c: Fx, u: Cd.Val, n: Nat) -> Type:
  +u = u
  Li.Le(n, Nat.add(pw(u), Fx.tail(c, u)))

def Fx.empty(+c: Fx, +u: Cd.Val) -> Fx.bound(c, u, Fx.tail(c, u)):
  Sk.le.right(pw(u), Fx.tail(c, u))

def Fx.step(+c: Fx, +z: Cd.Val, +r: Cd.Val, ih: Fx.bound(c, r, Fx.words(c, r))) ->
  Fx.bound(c, Cd.Val.con{z, r}, Fx.words(c, Cd.Val.con{z, r})):
  match c:
    case Fx{+f, +x}:
      app.w.con(z, r, f, x, ih)

def Fx.other(+c: Fx) -> {Vc.val.sees(Nat, Vc.val.mask_f(8n, Nat, u => Fx.words(c, u), u => Fx.tail(c, u))) == Vc.val.sees(Nat, Vc.val.def_f(Nat, u => Fx.tail(c, u))) : Cd.Val -> Nat -> Type}:
  match c:
    case Fx{+f, +x}:
      {==}

def app.w(l: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> Li.Le(w(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})), Nat.add(pw(l), 2n+Nat.add(w(f), w(x)))):
  Vc.val.con.rec(~Fx, ~Nat, ~Fx.words, ~Fx.tail, ~Fx.bound, ~Fx.empty, ~Fx.step, ~Fx.other, Fx{f, x}, l)

def pw.app(l: Cd.Val, +f: Cd.Val, +x: Cd.Val) -> {pw(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})) == 2n+w(Cd.Val.append(l, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})) : Nat}:
  Vc.val.at.f(8n, Nat, l,
    u => pw(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})),
    u => 2n+w(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})),
    u => n => {n == 2n+w(Cd.Val.append(u, Cd.Val.con{f, Cd.Val.con{x, Cd.Val.nil{}}})) : Nat},
    _ => {==}, {==}, _ => _ => {==})

# one argument more
def args.go(+d: Bool, +l: Cd.Val, +x: Cd.Val, +s: Nat, +z: Nat, ih: Li.Le(Nat.add(Nat.mul(2n, pw(l)), 5n), Nat.mul(5n, s)), h: Li.Le(Nat.add(Nat.mul(2n, w(x)), 5n), Nat.mul(5n, z))) ->
  Li.Le(Nat.add(Nat.mul(2n, pw(Cd.Val.append(l, N.ar(d, x, Cd.Val.nil{})))), 5n), Nat.mul(5n, 1n+Nat.add(s, z))):
  +a = Cd.Val.append(l, N.ar(d, x, Cd.Val.nil{}))
  %Equal.sym(Nat, pw(a), 2n+w(a), pw.app(l, N.fl(d), x)) : Li.Le(Nat.add(Nat.mul(2n, _), 5n), Nat.mul(5n, 1n+Nat.add(s, z)))
  Li.lin([w(a), pw(l), w(x), s, z], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{2n}}}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{4n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (app.w(l, N.fl(d), x), ih, h, {==}))

# a partial application of k
def args.pw(xs: Gh.G, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, h: An(xs, sg)) -> Li.Le(Nat.add(Nat.mul(2n, pw(Gh.vl(sg, xs))), 5n), Nat.mul(5n, Sz.sz(Gh.rt(Gh.xa(xs), k)))):
  match xs:
    case Gh.G.arg{+q, +a, +b}:
      (h1, h2) = h
      args.go(Cd.Quan.is_dead(q), Gh.vl(sg, b), Gh.val(sg, a), Sz.sz(Gh.rt(Gh.xa(b), k)), Sz.sz(Gh.tm(a)), args.pw(b, sg, k, h2), h1)
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.opq{_}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

# the list itself
def list.pw(l: Cd.Val) -> Li.Le(w(l), pw(l)):
  Vc.val.at.f(7n, Nat, l, u => pw(u), u => 2n+w(u), u => n => Li.Le(w(u), n),
    +u => Li.lin([w(u)], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==}),
    {==}, {==})

# Values
# ------

def sz.pos(t: Bk.Term) -> Li.Le(1n, Sz.sz(t)):
  match t:
    case Bk.Term.Var{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Ref{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Ann{+z0, +z1}:
      Li.le.zero(Nat.add(Sz.sz(z0), Sz.sz(z1)))
    case Bk.Term.Let{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Typ{+z0}:
      Li.le.zero(Sz.sz(z0))
    case Bk.Term.Min{+z0, +z1}:
      Li.le.zero(Nat.add(Sz.sz(z0), Sz.sz(z1)))
    case Bk.Term.All{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Lam{+z0, +z1}:
      Li.le.zero(Sz.sz(z1))
    case Bk.Term.App{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Prj{+z0}:
      Li.le.zero(Sz.sz(z0))
    case Bk.Term.Enu{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Lab{+z0}:
      Li.le.zero(0n)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z1), Sz.sz(z2)))
    case Bk.Term.Efq{}:
      Li.le.zero(0n)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z0), Nat.add(Sz.sz(z1), Sz.sz(z2))))
    case Bk.Term.Rfl{}:
      Li.le.zero(0n)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Li.le.zero(Nat.add(Sz.sz(z0), Nat.add(Sz.sz(z1), Sz.sz(z2))))

def nv.takes(u: Bk.Term, h: {El.Term.takes(u) == True{} : Bool}) -> {Sz.nv(u) == 1n : Nat}:
  Vt.term.at.f(0n, Nat, u, Sz.nv, _ => 1n, t => n => {El.Term.takes(t) == True{} : Bool} -> {n == 1n : Nat},
    _ => _ => {==}, {==}, _ => h0 => K.ff({0n == 1n : Nat}, h0))(h)

def nv.runs(u: Bk.Term, h: {Gh.runs(u) == True{} : Bool}) -> {Sz.nv(u) == 1n : Nat}:
  Vt.term.at.f(0n, Nat, u, Sz.nv, _ => 1n, t => n => {Gh.runs(t) == True{} : Bool} -> {n == 1n : Nat},
    _ => _ => {==}, {==}, _ => h0 => K.ff({0n == 1n : Nat}, h0))(h)

# what the code of u captures, for a term u that is no variable
def cap(+u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +es: Gh.G, +me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Nv.Pend>, h: En(es, sg), e: {Sz.nv(u) == 1n : Nat}) ->
  Li.Le(Nat.add(Nat.mul(2n, Sp.Cell.words(ew(P.en1(P.pick(N.ms(Nv.Term.out(sg, u, Gh.tns(es), me, None{}, ds)), Gh.val(sg, es)))))), 5n), Nat.mul(5n, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))):
  +s = N.ms(Nv.Term.out(sg, u, Gh.tns(es), me, None{}, ds))
  +m = Sz.msum(s, Sz.szs(Gh.te(es)))
  +b = P.pick(s, Gh.val(sg, es))
  +nd = {(%e : Li.Le(Nat.add(_, m), Sz.sz(El.Term.subst(u, Gh.te(es), 0n))); Sz.out.sz(u, sg, Gh.tns(es), me, None{}, ds, Gh.te(es), 0n) : Li.Le(1n+m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))) : Li.Le(1n+m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n)))}
  Li.lin([Sp.Cell.words(ew(P.en1(b))), m, Sz.sz(El.Term.subst(u, Gh.te(es), 0n))], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.mul{5n, Li.Ex.v{1n}}}, Li.Hy{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}, {==}, (lb.cell(b, m, pick.lb(s, es, sg, h)), nd, {==}))

def Wg(g: Gh.G, m: Gh.Md, +sg: Nm.Trie<Nv.Sig>) -> Data:
  match m:
    case Gh.Md.val{}:
      Vb(Gh.val(sg, g), Gh.tm(g))
    case Gh.Md.env{}:
      En(g, sg)
    case Gh.Md.args{}:
      An(g, sg)

def wg(g: Gh.G, m: Gh.Md, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wfm(g, m, ds)) -> Wg(g, m, sg):
  match g m:
    case Gh.G.opq{+t} Gh.Md.val{}:
      Li.lin([Sz.sz(t)], [Li.Hy{5n, Li.Ex.k{1n}, Li.Ex.v{0n}}], Li.Ex.k{5n}, Li.Ex.mul{5n, Li.Ex.v{0n}}, {==}, (sz.pos(t), {==}))
    case Gh.G.tup{+q, +a, +b} Gh.Md.val{}:
      (ha, hb) = h
      Li.lin([w(Gh.val(sg, a)), w(Gh.val(sg, b)), Sz.sz(Gh.tm(a)), Sz.sz(Gh.tm(b))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, {==}, (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.val{}, ds, sg, hb), {==}))
    case Gh.G.fun{+u, +es} Gh.Md.val{}:
      (hu, hs) = h
      cap(u, sg, es, None{}, L.arg0(), wg(es, Gh.Md.env{}, ds, sg, hs), nv.takes(u, hu))
    case Gh.G.thk{+u, +es} Gh.Md.val{}:
      (hu, hs) = h
      cap(u, sg, es, None{}, Nil{}, wg(es, Gh.Md.env{}, ds, sg, hs), nv.runs(u, hu))
    case Gh.G.par{+k, +v, +xs, +u, +e} Gh.Md.val{}:
      (_, _, _, hx) = h
      args.pw(xs, sg, k, wg(xs, Gh.Md.args{}, ds, sg, hx))
    case Gh.G.con{+t, +a, +b} Gh.Md.env{}:
      (_, ha, hb) = h
      (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.env{}, ds, sg, hb))
    case Gh.G.arg{+q, +a, +b} Gh.Md.args{}:
      (_, ha, hb) = h
      (wg(a, Gh.Md.val{}, ds, sg, ha), wg(b, Gh.Md.args{}, ds, sg, hb))
    case Gh.G.nil{} Gh.Md.val{}:
      Empty.absurd(Vb(Cd.Val.nil{}, Gh.tm(Gh.G.nil{})), h)
    case Gh.G.con{+t, +a, +b} Gh.Md.val{}:
      Empty.absurd(Vb(Gh.val(sg, Gh.G.con{t, a, b}), Gh.tm(Gh.G.con{t, a, b})), h)
    case Gh.G.arg{+t, +a, +b} Gh.Md.val{}:
      Empty.absurd(Vb(Gh.val(sg, Gh.G.arg{t, a, b}), Gh.tm(Gh.G.arg{t, a, b})), h)
    case Gh.G.lab{_} Gh.Md.val{}:
      {==}
    case Gh.G.lab{_} Gh.Md.env{}:
      {==}
    case Gh.G.lab{_} Gh.Md.args{}:
      {==}
    case Gh.G.rfl{} Gh.Md.val{}:
      {==}
    case Gh.G.rfl{} Gh.Md.env{}:
      {==}
    case Gh.G.rfl{} Gh.Md.args{}:
      {==}
    case Gh.G.opq{_} Gh.Md.env{}:
      {==}
    case Gh.G.opq{_} Gh.Md.args{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.tup{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.bad{_} Gh.Md.val{}:
      {==}
    case Gh.G.bad{_} Gh.Md.env{}:
      {==}
    case Gh.G.bad{_} Gh.Md.args{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.val{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.ref{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.fun{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.env{}:
      {==}
    case Gh.G.par{_, _, _, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.env{}:
      {==}
    case Gh.G.thk{_, _} Gh.Md.args{}:
      {==}
    case Gh.G.nil{} Gh.Md.env{}:
      {==}
    case Gh.G.nil{} Gh.Md.args{}:
      {==}
    case Gh.G.con{_, _, _} Gh.Md.args{}:
      {==}
    case Gh.G.arg{_, _, _} Gh.Md.env{}:
      {==}

# the value g
def val(+g: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wf(g, ds)) -> Vb(Gh.val(sg, g), Gh.tm(g)):
  wg(g, Gh.Md.val{}, ds, sg, h)

def env(+es: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.we(es, ds)) -> En(es, sg):
  wg(es, Gh.Md.env{}, ds, sg, h)

def args(+xs: Gh.G, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, h: Gh.wa(xs, ds)) -> An(xs, sg):
  wg(xs, Gh.Md.args{}, ds, sg, h)
