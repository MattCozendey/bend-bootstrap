# What an offer costs
# ===================
#
# FACT cost: a call has k steps left for the frames gs, and above them the frame F waits for a value. b is the call beside that is found in F with a hole. Then b takes fewer than k steps, on any frames: the call comes to b itself later,
# after the value for F, and b takes the same number of steps with holes (left_beside.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./acts.bend as Ac
import ./alike.bend as A
import ./below.bend as Bl
import ./calls.bend as Cc
import ./left.bend as L
import ./left_beside.bend as Lb
import ./over_run.bend as Ov
import ./reach.bend as Re
import ./terms.bend as Te
import ./walk.bend as Wa

def Costs(+bs: L.Bs(), +b: Nc.Beside, +fs: L.Fs(), +k: Nat) -> Data:
  Sigma<&2, &2, Nat, c => K.P2(L.Le(1n+c, k), K.P2(L.Starts(bs, Nc.Beside.frames(b, fs)), L.Left(bs, Nc.Beside.frames(b, fs), Wa.Start(b, fs), c)))>

# The way with an error is no way
# -------------------------------

def dies.if(b: Bool, -G: Type, +i: Nat, +bs: L.Bs(), +gs: L.Fs(), +s: Fl.Step, +o: L.Starts(bs, gs), -Y: Data, d: Wa.Dies.if(b, {s == Fl.Step.wrong{} : Fl.Step}, Y), h: L.Left(bs, gs, s, i), f: Y -> L.Left(bs, gs, s, i) -> G) -> G:
  match b:
    case True{}:
      L.other.left(G, i, Fl.Step.wrong{}, bs, gs, {==}, o, (%d : L.Left(bs, gs, _, i); h))
    case False{}:
      f(d)(h)

def dies.no(k: Nat, j: Nat, s: Fl.Step, -G: Type, +bs: L.Bs(), +gs: L.Fs(), +fs: L.Fs(), +o: L.Starts(bs, gs), +l: L.Le(L.Len(gs), L.Len(fs)), d: Wa.Dies(k, bs, s, fs), h: L.Left(bs, gs, s, j)) -> G:
  match k j s:
    case 1n+(+p) 1n+(+i) Fl.Step.next{Fl.State{+c, +e, +js}}:
      (_, (+b, q)) = d
      (_, m) = h
      dies.if(b, G, i, bs, gs, Fl.State.step(bs, Fl.State{c, e, js}), o, Wa.Dies(p, bs, Fl.State.step(bs, Fl.State{c, e, js}), fs), q, m,
        d2 => h2 => dies.no(p, i, Fl.State.step(bs, Fl.State{c, e, js}), G, bs, gs, fs, o, l, d2, h2))
    case 1n+(+p) 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      ((+us, u), _) = d
      (+y, q) = h
      L.not.given(G, bs, y, gs, fs, Fl.State{c, e, js}, o, l, (us, u), q)
    case 1n+_ _ Fl.Step.done{_}:
      K.ff(G, d)
    case 1n+_ _ Fl.Step.stuck{}:
      K.ff(G, d)
    case 1n+_ _ Fl.Step.wrong{}:
      K.ff(G, d)
    case 0n _ _:
      K.ff(G, d)

# The block of a frame that gets a value
# --------------------------------------

# the block g starts with n values
def Begins(+bs: L.Bs(), +g: Nt.Fn, +n: Nat) -> Data:
  Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, Fl.Way, w => Sigma<&2, &2, Nat, m => Sigma<&2, &2, Fl.Code, c =>
    K.P2({Fl.Block.find(bs, g) == Some{Fl.Block{f, w, m, c}} : Maybe<&2, Fl.Block>}, {Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(m, n)) == True{} : Bool})>>>>

def begins.ok(ok: Bool, +j: Nat, +bs: L.Bs(), +gs: L.Fs(), +g: Nt.Fn, +f: Nt.Fn, +w: Fl.Way, +m: Nat, +c: Fl.Code, +vs: Fl.Val, +rest: L.Fs(), o: L.Starts(bs, gs), q: {Fl.Block.find(bs, g) == Some{Fl.Block{f, w, m, c}} : Maybe<&2, Fl.Block>},
  p: {Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(m, Fl.Val.length(vs))) == ok : Bool}, h: L.Left(bs, gs, Fl.Step.start(ok, c, vs, rest), j)) -> Begins(bs, g, Fl.Val.length(vs)):
  match ok:
    case True{}:
      (f, (w, (m, (c, (q, p)))))
    case False{}:
      L.other.left(Begins(bs, g, Fl.Val.length(vs)), j, Fl.Step.wrong{}, bs, gs, {==}, o, h)

def begins.of(b: Maybe<&2, Fl.Block>, +j: Nat, +bs: L.Bs(), +gs: L.Fs(), +g: Nt.Fn, +vs: Fl.Val, +rest: L.Fs(), o: L.Starts(bs, gs), q: {Fl.Block.find(bs, g) == b : Maybe<&2, Fl.Block>},
  h: L.Left(bs, gs, Fl.Step.enter(b, Fl.Way.frame{}, vs, rest), j)) -> Begins(bs, g, Fl.Val.length(vs)):
  match b:
    case Some{Fl.Block{+f, +w, +m, +c}}:
      begins.ok(Bool.and(Fl.Way.is_eq(w, Fl.Way.frame{}), Nat.is_eq(m, Fl.Val.length(vs))), j, bs, gs, g, f, w, m, c, vs, rest, o, q, {==}, h)
    case None{}:
      L.other.left(Begins(bs, g, Fl.Val.length(vs)), j, Fl.Step.wrong{}, bs, gs, {==}, o, h)

def on.len(+us: L.Fs(), +gs: L.Fs()) -> L.Le(L.Len(gs), L.Len(L.On(us, gs))):
  %Equal.sym(Nat, L.Len(L.On(us, gs)), Nat.add(L.Len(us), L.Len(gs)), L.len.on(us, gs)) : L.Le(L.Len(gs), _)
  L.le.right(L.Len(us), L.Len(gs))

def on.assoc(xs: L.Fs(), +ys: L.Fs(), +zs: L.Fs()) -> {L.On(L.On(xs, ys), zs) == L.On(xs, L.On(ys, zs)) : L.Fs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(L.Fs(), L.Fs(), l => Con{x, l}, L.On(L.On(r, ys), zs), L.On(r, L.On(ys, zs)), on.assoc(r, ys, zs))

# The call that is found
# ----------------------

def shift.le(+i: Nat, +j2: Nat, +n: Nat) -> L.Le(2n+i, Nat.add(n, 1n+Nat.add(i, 1n+j2))):
  K.le.trans(2n+i, 1n+Nat.add(i, 1n+j2), Nat.add(n, 1n+Nat.add(i, 1n+j2)), (%Equal.sym(Nat, Nat.add(i, 1n+j2), 1n+Nat.add(i, j2), K.add.succ(i, j2)) : L.Le(1n+i, _); K.le.add(i, j2)), L.le.right(n, 1n+Nat.add(i, 1n+j2)))

# a value for a frame above gs is none for gs yet
def More(+j: Nat) -> Data:
  Sigma<&2, &2, Nat, i => {j == 1n+i : Nat}>

def more.begun(-G: Type, +bs: L.Bs(), +gs: L.Fs(), +x: Fl.Val, +y: Fl.Val, +g: Fl.Frame, +rest: L.Fs(), o: L.Starts(bs, gs), l: L.Le(L.Len(gs), L.Len(rest)), b: L.Begun(bs, x, Con{g, rest}), e: {Fl.Step.ret(bs, x, Con{g, rest}) == Fl.Step.ret(bs, y, gs) : Fl.Step}) -> G:
  (+c, (+v, +q)) = b
  L.not.given(G, bs, y, gs, rest, Fl.State{c, v, rest}, o, l, (Nil{}, {==}), (%q : {_ == Fl.Step.ret(bs, y, gs) : Fl.Step}; e))

def more.left(j: Nat, +bs: L.Bs(), +gs: L.Fs(), +x: Fl.Val, +g: Nt.Fn, +ws: Fl.Val, +rest: L.Fs(), o: L.Starts(bs, gs), l: L.Le(L.Len(gs), L.Len(rest)), st: L.Starts(bs, Con{Fl.Frame{g, ws}, rest}), h: L.Left(bs, gs, Fl.Step.ret(bs, x, Con{Fl.Frame{g, ws}, rest}), j)) -> More(j):
  match j:
    case 0n:
      (+y, e) = h
      more.begun(More(0n), bs, gs, x, y, Fl.Frame{g, ws}, rest, o, l, L.begun(bs, x, g, ws, rest, st), e)
    case 1n+(+i):
      (i, {==})

def same.len(-hs: Nc.Holes(), -vs: Fl.Val, -ws: Fl.Val, s: A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws})) -> {1n+Fl.Val.length(ws) == 1n+Fl.Val.length(vs) : Nat}:
  Equal.sym(Nat, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(ws), A.same.length(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, s))

def cost.more(+k: Nat, +i: Nat, +n: Nat, +i2: Nat, +j2: Nat, +bs: L.Bs(), +b: Nc.Beside, +fs: L.Fs(), ek: {k == Nat.add(n, i) : Nat}, ei: {i == 1n+Nat.add(i2, j2) : Nat}, w: More(j2),
  st: L.Starts(bs, Nc.Beside.frames(b, fs)), h: L.Left(bs, Nc.Beside.frames(b, fs), Wa.Start(b, fs), 1n+i2)) -> Costs(bs, b, fs, k):
  (+j3, ej) = w
  (1n+i2, ((%Equal.sym(Nat, k, Nat.add(n, i), ek) : L.Le(2n+i2, _); %Equal.sym(Nat, i, 1n+Nat.add(i2, j2), ei) : L.Le(2n+i2, Nat.add(n, _)); %Equal.sym(Nat, j2, 1n+j3, ej) : L.Le(2n+i2, Nat.add(n, 1n+Nat.add(i2, _))); shift.le(i2, j3, n)), (st, h)))

# the frame that waits for the call r
def Its.frame(r: Nc.Beside) -> Fl.Frame:
  match r:
    case Nc.Beside{_, _, _, g, _, _}:
      g

# i steps are left when the call r comes, and x is what it gives to its frame
def cost.like(+k: Nat, +i: Nat, +n: Nat, +bs: L.Bs(), +gs: L.Fs(), +o: L.Starts(bs, gs), b: Nc.Beside, r: Nc.Beside, +rest: L.Fs(), +fs: L.Fs(), +q: Cc.Free(b), l: Wa.Like(b, r), +ek: {k == Nat.add(n, i) : Nat}, +lr: L.Le(L.Len(gs), L.Len(rest)),
  g: L.Gets(bs, gs, Con{Its.frame(r), rest}, Nc.Beside.start(r, Nc.Beside.values(r), Con{Its.frame(r), rest}), i)) -> Costs(bs, b, fs, k):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g0, +vs}, +hs1, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, +js2}:
      (+cd, (_, (+gh, (_, (+s, +s2))))) = l
      (+i2, (+j2, (+x, (+ei, (_, (+m, +v)))))) = g
      +st = {begins.of(Fl.Block.find(bs, h), j2, bs, gs, h, Fl.Val.con{x, ws}, rest, o, {==}, v) : Begins(bs, h, 1n+Fl.Val.length(ws))}
      +st2 = {(%Equal.sym(Nt.Fn, g0, h, gh) : Begins(bs, _, 1n+Fl.Val.length(vs)); %same.len(hs1, vs, ws, s2) : Begins(bs, h, _); st) : Begins(bs, g0, 1n+Fl.Val.length(vs))}
      cost.more(k, i, n, i2, j2, bs, Nc.Beside{c, e, hs, Fl.Frame{g0, vs}, hs1, js}, fs, ek, ei, more.left(j2, bs, gs, x, h, ws, rest, o, lr, st, v), st2,
        Lb.other(1n+i2, bs, c, e, hs, q, u, e, s, A.same.refl(hs, e), Fl.Frame{h, ws}, rest, Fl.Frame{g0, vs}, L.On(js, fs), st, (%Equal.sym(Fl.Code, c, d, cd) : L.Left(bs, Con{Fl.Frame{h, ws}, rest}, Lb.Start(_, u, Con{Fl.Frame{h, ws}, rest}), 1n+i2); m)))

# n steps go from the state t on the frames us to the call r. k steps are left there with gs below, and i after them
def cost.moved(+k: Nat, +n: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, r: Nc.Beside, +c: Fl.Code, +e: Fl.Val, +fs: L.Fs(), +q: Cc.Free(b), l: Wa.Like(b, r),
  +z: {Fl.State.run(n, bs, Wa.St(c, e, us)) == Wa.Start(r, us) : Fl.Step}, mv: L.Moved(bs, gs, Wa.St(c, e, L.On(us, gs)), n, k)) -> Costs(bs, b, fs, k):
  match r:
    case Nc.Beside{+d, +u, +hs2, +g, +gs2, +js2}:
      (+i, (+ej, +v)) = mv
      +t2 = {Fl.State{d, u, Con{g, L.On(js2, us)}} : Fl.State}
      +v2 = {(%Bl.run.next(n, bs, Fl.State{c, e, us}, gs, t2, z) : L.Left(bs, gs, _, i); v) : L.Left(bs, gs, Wa.St(d, u, Con{g, L.On(L.On(js2, us), gs)}), i)}
      cost.like(k, i, n, bs, gs, o, b, Nc.Beside{d, u, hs2, g, gs2, js2}, L.On(L.On(js2, us), gs), fs, q, l, ej, on.len(L.On(js2, us), gs),
        L.inner(i, Fl.State{d, u, Con{g, L.On(L.On(js2, us), gs)}}, bs, gs, g, L.On(L.On(js2, us), gs), o, on.len(Con{g, L.On(js2, us)}, gs), (Nil{}, {==}), v2))

def stays(+n: Nat, +bs: L.Bs(), +c: Fl.Code, +e: Fl.Val, +us: L.Fs(), +gs: L.Fs(), r: Nc.Beside, z: {Fl.State.run(n, bs, Wa.St(c, e, us)) == Wa.Start(r, us) : Fl.Step}) -> L.Stays(bs, gs, Wa.St(c, e, L.On(us, gs)), n):
  match r:
    case Nc.Beside{+d, +u, _, +g, _, +js2}:
      L.cut(n, bs, Fl.State{c, e, us}, gs, Fl.State{d, u, Con{g, L.On(js2, us)}}, z)

def cost.reached(+k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, +r: Nc.Beside, +c: Fl.Code, +e: Fl.Val, +fs: L.Fs(), +q: Cc.Free(b), l: Wa.Like(b, r),
  y: A.Ex(Nat, n => {Fl.State.run(n, bs, Wa.St(c, e, us)) == Wa.Start(r, us) : Fl.Step}), +h: L.Left(bs, gs, Wa.St(c, e, L.On(us, gs)), k)) -> Costs(bs, b, fs, k):
  (+n, +z) = y
  cost.moved(k, n, bs, gs, us, o, b, r, c, e, fs, q, l, z, L.move(n, k, Wa.St(c, e, L.On(us, gs)), bs, gs, o, h, stays(n, bs, c, e, us, gs, r, z)))

def cost.walked(+k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +hs: Nc.Holes(), +g: Bool, +b: Nc.Beside, +c: Fl.Code, +e: Fl.Val, +fs: L.Fs(), +q: Cc.Free(b),
  w: Wa.Walks(k0, bs, hs, g, c, e, Nil{}, b), +h: L.Left(bs, gs, Wa.St(c, e, L.On(us, gs)), k)) -> Costs(bs, b, fs, k):
  match w:
    case Inl{gone}:
      (_, d) = gone
      dies.no(k0, k, Wa.St(c, e, L.On(us, gs)), Costs(bs, b, fs, k), bs, gs, L.On(us, gs), o, on.len(us, gs), d(L.On(us, gs)), h)
    case Inr{r}:
      (+z, (_, (+l, f))) = r
      cost.reached(k, bs, gs, us, o, b, z, c, e, fs, q, l, f(us), h)

# x comes to the frame F = f, ws
def cost.entered(+k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +y: Fl.Val, +ws: Fl.Val, +x: Fl.Val, +fs: L.Fs(), +q: Cc.Free(b),
  +found: {Nc.Frame.beside(k0, bs, hs, Fl.Frame{f, vs}, y) == Some{b} : Wa.MB()}, +s: A.Same(hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}), en: Cc.Entry(Fl.Block.find(bs, f), Fl.Val.con{y, vs}, Fl.Val.con{x, ws}),
  +h: L.Left(bs, gs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, L.On(us, gs)}), k)) -> Costs(bs, b, fs, k):
  (+c, (+ee, (_, ev))) = en
  cost.walked(k0, k, bs, gs, us, o, hs, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), b, c, Fl.Val.con{x, ws}, fs, q,
    Re.walks(k0, bs, Nc.Holes.are_terms(hs, Fl.Val.con{x, ws}), b, c, hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}, Nil{}, Nil{}, s, Te.terms.start(hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}, s), (%ee : {Nc.Beside.find(k0, bs, _, hs) == Some{b} : Wa.MB()}; found)),
    (%ev(L.On(us, gs)) : L.Left(bs, gs, _, k); h))

def cost.later(+k: Nat, +i: Nat, +j: Nat, +bs: L.Bs(), +b: Nc.Beside, +fs: L.Fs(), +ek: {k == 1n+Nat.add(i, j) : Nat}, h: Costs(bs, b, fs, j)) -> Costs(bs, b, fs, k):
  (+c, (+l, m)) = h
  (c, ((%Equal.sym(Nat, k, 1n+Nat.add(i, j), ek) : L.Le(1n+c, _); K.le.trans(1n+c, j, 1n+Nat.add(i, j), l, L.le.right(1n+i, j))), m))

def cost.gets(+k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +hs: Nc.Holes(), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +y: Fl.Val, +ws: Fl.Val, +fs: L.Fs(), +t: Fl.State,
  +found: {Nc.Frame.beside(k0, bs, hs, Fl.Frame{f, vs}, y) == Some{b} : Wa.MB()}, s: @+x: Fl.Val -> A.Same(hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}), g: L.Gets(bs, gs, Con{Fl.Frame{f, ws}, L.On(us, gs)}, Fl.Step.next{t}, k)) -> Costs(bs, b, fs, k):
  (+i, (+j, (+x, (+ek, (_, (_, +m)))))) = g
  +sx = {s(x) : A.Same(hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws})}
  cost.later(k, i, j, bs, b, fs, ek, cost.entered(k0, j, bs, gs, us, o, hs, b, f, vs, y, ws, x, fs, Cc.find.free(k0, bs, Fl.Step.ret(bs, y, Con{Fl.Frame{f, vs}, Nil{}}), hs, b, found), found, sx,
    Cc.entry(Fl.Block.find(bs, f), k0, bs, hs, b, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}, A.same.length(hs, Fl.Val.con{y, vs}, Fl.Val.con{x, ws}, sx), found), m))

# the values of a frame that waits, but for the one that it waits for
def hole.at(i: Nat, +vs: Fl.Val, +y: Fl.Val, +x: Fl.Val, h: A.F(Nc.Holes.has(Con{0n, Nil{}}, i))) -> {Fl.Val.at(Fl.Val.con{y, vs}, i) == Fl.Val.at(Fl.Val.con{x, vs}, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{y, vs}, 0n) == Fl.Val.at(Fl.Val.con{x, vs}, 0n) : A.MV()}, h)
    case 1n+_:
      {==}

def hole.same(+vs: Fl.Val, +y: Fl.Val, +x: Fl.Val) -> A.Same(Con{0n, Nil{}}, Fl.Val.con{y, vs}, Fl.Val.con{x, vs}):
  A.same.of(Con{0n, Nil{}}, Fl.Val.con{y, vs}, Fl.Val.con{x, vs}, ({==}, +i => h => hole.at(i, vs, y, x, h)))

# FACT
def cost(+k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +fs: L.Fs(), +t: Fl.State,
  +found: {Nc.Frame.beside(k0, bs, Con{0n, Nil{}}, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Wa.MB()}, +u: L.Up(t, Con{Fl.Frame{f, vs}, L.On(us, gs)}), +h: L.Left(bs, gs, Fl.Step.next{t}, k)) -> Costs(bs, b, fs, k):
  cost.gets(k0, k, bs, gs, us, o, Con{0n, Nil{}}, b, f, vs, Fl.Val.opq{}, vs, fs, t, found, +x => hole.same(vs, Fl.Val.opq{}, x), L.inner(k, t, bs, gs, Fl.Frame{f, vs}, L.On(us, gs), o, on.len(Con{Fl.Frame{f, vs}, us}, gs), u, h))

# x comes to the frame g0 and the ones after it
def cost.begun(+k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +fs: L.Fs(), +x: Fl.Val, +g0: Fl.Frame, +js: L.Fs(),
  +found: {Nc.Frame.beside(k0, bs, Con{0n, Nil{}}, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Wa.MB()}, w: L.Begun(bs, x, Con{g0, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})}), h: L.Left(bs, gs, Fl.Step.ret(bs, x, Con{g0, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})}), k)) -> Costs(bs, b, fs, k):
  (+c, (+e, +q)) = w
  cost(k0, k, bs, gs, us, o, b, f, vs, fs, Fl.State{c, e, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})}, found, (js, {==}), (%q : L.Left(bs, gs, _, k); h))

def cost.ret(js: L.Fs(), +k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +fs: L.Fs(), +x: Fl.Val,
  +found: {Nc.Frame.beside(k0, bs, Con{0n, Nil{}}, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Wa.MB()}, +h: L.Left(bs, gs, Fl.Step.ret(bs, x, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})), k)) -> Costs(bs, b, fs, k):
  match js:
    case Nil{}:
      +sx = {hole.same(vs, Fl.Val.opq{}, x) : A.Same(Con{0n, Nil{}}, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs})}
      cost.entered(k0, k, bs, gs, us, o, Con{0n, Nil{}}, b, f, vs, Fl.Val.opq{}, vs, x, fs, Cc.find.free(k0, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, Nil{}}), Con{0n, Nil{}}, b, found), found, sx,
        Cc.entry(Fl.Block.find(bs, f), k0, bs, Con{0n, Nil{}}, b, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}, A.same.length(Con{0n, Nil{}}, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, vs}, sx), found), h)
    case Con{Fl.Frame{+g, +ws}, +r}:
      +all = {L.On(r, Con{Fl.Frame{f, vs}, L.On(us, gs)}) : L.Fs()}
      cost.begun(k0, k, bs, gs, us, o, b, f, vs, fs, x, Fl.Frame{g, ws}, r, found,
        L.begun(bs, x, g, ws, all, begins.of(Fl.Block.find(bs, g), k, bs, gs, g, Fl.Val.con{x, ws}, all, o, {==}, h)), h)

# FACT: the same for a step that gives a value to the frames js, or goes on above them
def cost.over(s: Fl.Step, +js: L.Fs(), +k0: Nat, +k: Nat, +bs: L.Bs(), +gs: L.Fs(), +us: L.Fs(), +o: L.Starts(bs, gs), +b: Nc.Beside, +f: Nt.Fn, +vs: Fl.Val, +fs: L.Fs(),
  +found: {Nc.Frame.beside(k0, bs, Con{0n, Nil{}}, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{b} : Wa.MB()}, +h: L.Left(bs, gs, Ov.Over(bs, s, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})), k)) -> Costs(bs, b, fs, k):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +ks}}:
      +all = {L.On(ks, L.On(js, Con{Fl.Frame{f, vs}, L.On(us, gs)})) : L.Fs()}
      cost(k0, k, bs, gs, us, o, b, f, vs, fs, Fl.State{c, e, all}, found, (L.On(ks, js), Equal.sym(L.Fs(), L.On(L.On(ks, js), Con{Fl.Frame{f, vs}, L.On(us, gs)}), all, on.assoc(ks, js, Con{Fl.Frame{f, vs}, L.On(us, gs)}))), h)
    case Fl.Step.done{+x}:
      cost.ret(js, k0, k, bs, gs, us, o, b, f, vs, fs, x, found, h)
    case Fl.Step.stuck{}:
      L.other.left(Costs(bs, b, fs, k), k, Fl.Step.stuck{}, bs, gs, {==}, o, h)
    case Fl.Step.wrong{}:
      L.other.left(Costs(bs, b, fs, k), k, Fl.Step.wrong{}, bs, gs, {==}, o, h)
