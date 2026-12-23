# The cases
# ---------
#
# One lemma for each pair of weak heads of one form: when the pairs that C.Todo.parts gives
# for it convert, the two heads convert. A binder asks ua and ub: its body on the new
# variable, one level up, is its body as its term has it.

def typ_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, rest})) -> Done(ds, ns, l, M.Val.Typ{x}, M.Val.Typ{y}, rest):
  match c:
    case (c1, cr):
      (conv_typ(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), c1), cr)

def min_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, +z: M.Val, +w: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, rest}})) -> Done(ds, ns, l, M.Val.Min{x, y}, M.Val.Min{z, w}, rest):
  match c:
    case (c1, (c2, cr)):
      (conv_min(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, z), V.Val.back(ns, l, w), c1, c2), cr)

def tup_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +y: M.Val, +p: Bk.Quan, +z: M.Val, +w: M.Val, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, rest}})) -> Done(ds, ns, l, M.Val.Tup{q, x, y}, M.Val.Tup{p, z, w}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.Tup{q, x, y}, M.Val.Tup{_, z, w}, rest)
      (conv_tup(ds, q, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, z), V.Val.back(ns, l, w), c1, c2), cr)

def eql_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +y: M.Val, +u: M.Val, +z: M.Val, +w: M.Val, +v: M.Val, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, z}, Con{C.Todo.pair{l, y, w}, Con{C.Todo.pair{l, u, v}, rest}}})) -> Done(ds, ns, l, M.Val.Eql{x, y, u}, M.Val.Eql{z, w, v}, rest):
  match c:
    case (c1, (c2, (c3, cr))):
      (conv_eql(ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y), V.Val.back(ns, l, u), V.Val.back(ns, l, z), V.Val.back(ns, l, w), V.Val.back(ns, l, v), c1, c2, c3), cr)

def prj_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +h: T.Tm, +env: List<&2, M.Val>, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}}, rest})) -> Done(ds, ns, l, M.Val.Prj{h, env}, M.Val.Prj{g, enw}, rest):
  match c:
    case (c1, cr):
      (conv_prj(ds, V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, g, enw, 0n), c1), cr)

def mat_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +k: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +j: T.Label, +g: T.Tm, +n: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {T.Label.is_eq(k, j) == True{} : Bool}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, M.Val.Lazy{h, env}, M.Val.Lazy{g, enw}}, Con{C.Todo.pair{l, M.Val.Lazy{m, env}, M.Val.Lazy{n, enw}}, rest}})) -> Done(ds, ns, l, M.Val.Mat{k, h, m, env}, M.Val.Mat{j, g, n, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.label_same(k, j, e) : Done(ds, ns, l, M.Val.Mat{k, h, m, env}, M.Val.Mat{_, g, n, enw}, rest)
      (conv_mat(ds, Mn.Label.back(ns, k), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), V.Tm.close(ns, l, g, enw, 0n), V.Tm.close(ns, l, n, enw, 0n), c1, c2), cr)

def lam_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(Th.Quan.lin(q), Th.Quan.lin(p)) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest})) -> Done(ds, ns, l, M.Val.Lam{q, f, env}, M.Val.Lam{p, g, enw}, rest):
  match c:
    case (c1, cr):
      (conv_lam(ds, q, p, V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, g, enw, 1n), e, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c1)), cr)

def all_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +y: M.Val, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest}})) -> Done(ds, ns, l, M.Val.All{q, x, f, env}, M.Val.All{p, y, g, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.All{q, x, f, env}, M.Val.All{_, y, g, enw}, rest)
      (conv_all(ds, q, V.Val.back(ns, l, x), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, y), V.Tm.close(ns, l, g, enw, 1n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c2)), cr)

def sig_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +x: M.Val, +f: T.Tm, +env: List<&2, M.Val>, +p: Bk.Quan, +y: M.Val, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, ua: {V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}) == V.Tm.close(ns, l, f, env, 1n) : Bk.Term}, ub: {V.Val.back(ns, 1n+l, M.Val.Lazy{g, Con{C.Val.var(l), enw}}) == V.Tm.close(ns, l, g, enw, 1n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}, M.Val.Lazy{g, Con{C.Val.var(l), enw}}}, rest}})) -> Done(ds, ns, l, M.Val.Sig{q, x, f, env}, M.Val.Sig{p, y, g, enw}, rest):
  match c:
    case (c1, (c2, cr)):
      %Sp.quan_same(q, p, e) : Done(ds, ns, l, M.Val.Sig{q, x, f, env}, M.Val.Sig{_, y, g, enw}, rest)
      (conv_sig(ds, q, V.Val.back(ns, l, x), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, y), V.Tm.close(ns, l, g, enw, 1n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, g, enw, 1n)>; %ub : Th.Conv<ds, V.Val.back(ns, 1n+l, M.Val.Lazy{f, Con{C.Val.var(l), env}}), _>; c2)), cr)

def rwt_done(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +x: M.Val, +t: T.Tm, +f: T.Tm, +env: List<&2, M.Val>, +y: M.Val, +s: T.Tm, +g: T.Tm, +enw: List<&2, M.Val>, -rest: List<&2, C.Todo>, ua: {V.Val.back(ns, 2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}) == V.Tm.close(ns, l, t, env, 2n) : Bk.Term}, ub: {V.Val.back(ns, 2n+l, M.Val.Lazy{s, Con{C.Val.var(1n+l), Con{C.Val.var(l), enw}}}) == V.Tm.close(ns, l, s, enw, 2n) : Bk.Term}, c: Todo.Conv(ds, ns, Con{C.Todo.pair{l, x, y}, Con{C.Todo.pair{2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}, M.Val.Lazy{s, Con{C.Val.var(1n+l), Con{C.Val.var(l), enw}}}}, Con{C.Todo.pair{l, M.Val.Lazy{f, env}, M.Val.Lazy{g, enw}}, rest}}})) -> Done(ds, ns, l, M.Val.Rigid{M.Head.Rwt{x, t, f, env}, Nil{}}, M.Val.Rigid{M.Head.Rwt{y, s, g, enw}, Nil{}}, rest):
  match c:
    case (c1, (c2, (c3, cr))):
      (conv_rwt(ds, V.Val.back(ns, l, x), V.Tm.close(ns, l, t, env, 2n), V.Tm.close(ns, l, f, env, 0n), V.Val.back(ns, l, y), V.Tm.close(ns, l, s, enw, 2n), V.Tm.close(ns, l, g, enw, 0n), c1, (%ua : Th.Conv<ds, _, V.Tm.close(ns, l, s, enw, 2n)>; %ub : Th.Conv<ds, V.Val.back(ns, 2n+l, M.Val.Lazy{t, Con{C.Val.var(1n+l), Con{C.Val.var(l), env}}}), _>; c2), c3), cr)

def var_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: Nat, +j: Nat, +e: {Nat.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{j}, Nil{}})>:
  %K.eq.nat(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Var{i}, Nil{}}))

def def_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: Nat, +j: Nat, +e: {Nat.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{j}, Nil{}})>:
  %K.eq.nat(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{i}, Nil{}}))

def out_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +e: {Nm.Name.same(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{j}, Nil{}})>:
  %Sp.name_same(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{_}, Nil{}})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Out{i}, Nil{}}))

def lab_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +i: T.Label, +j: T.Label, +e: {T.Label.is_eq(i, j) == True{} : Bool}) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Lab{i}), V.Val.back(ns, l, M.Val.Lab{j})>:
  %Sp.label_same(i, j, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Lab{i}), V.Val.back(ns, l, M.Val.Lab{_})>
  P.conv_refl(ds, V.Val.back(ns, l, M.Val.Lab{i}))

# the term of a call with one argument more
def back_app(-ns: Sh.Names, -l: Nat, g: M.Head, -q: Bk.Quan, -x: M.Val, -xt: List<&2, M.Arg>) -> {V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}) == Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)} : Bk.Term}:
  match g:
    case M.Head.Var{i}:
      {==}
    case M.Head.Def{d}:
      {==}
    case M.Head.Out{k}:
      {==}
    case M.Head.Cut{f}:
      {==}
    case M.Head.Rwt{e, P, f, env}:
      {==}

# an argument more on two calls that stay
def app_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +g: M.Head, +h: M.Head, +q: Bk.Quan, +p: Bk.Quan, +x: M.Val, +y: M.Val, +xt: List<&2, M.Arg>, +yt: List<&2, M.Arg>, e: {Th.Quan.is_eq(q, p) == True{} : Bool}, cx: Th.Conv<ds, V.Val.back(ns, l, x), V.Val.back(ns, l, y)>, cf: Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, M.Val.Rigid{h, yt})>) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{p, y}, yt}})>:
  %Sp.quan_same(q, p, e) : Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{_, y}, yt}})>
  %Equal.sym(Bk.Term, V.Val.back(ns, l, M.Val.Rigid{g, Con{M.Arg{q, x}, xt}}), Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)}, back_app(ns, l, g, q, x, xt)) : Th.Conv<ds, _, V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, y}, yt}})>
  %Equal.sym(Bk.Term, V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, y}, yt}}), Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{h, yt}), V.Val.back(ns, l, y)}, back_app(ns, l, h, q, y, yt)) : Th.Conv<ds, Bk.Term.App{q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x)}, _>
  conv_app(ds, q, V.Val.back(ns, l, M.Val.Rigid{g, xt}), V.Val.back(ns, l, x), V.Val.back(ns, l, M.Val.Rigid{h, yt}), V.Val.back(ns, l, y), cf, cx)

# a value that cannot take its argument is the head of its call
def cut_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +f: M.Val, +g: M.Val, c: Th.Conv<ds, V.Val.back(ns, l, f), V.Val.back(ns, l, g)>) -> Th.Conv<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Cut{f}, Nil{}}), V.Val.back(ns, l, M.Val.Rigid{M.Head.Cut{g}, Nil{}})>:
  c

# the pairs of a C.Todo.if convert only when its test passed
def if_conv(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Bool, -pairs: List<&2, C.Todo>, -rest: List<&2, C.Todo>, x: Todo.Conv(ds, ns, C.Todo.if(c, pairs, rest))) -> Sigma<{c == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>:
  match c:
    case True{}:
      ({==}, x)
    case False{}:
      Empty.absurd(Sigma<{False{} == True{} : Bool}, _ => Todo.Conv(ds, ns, pairs)>, x)

