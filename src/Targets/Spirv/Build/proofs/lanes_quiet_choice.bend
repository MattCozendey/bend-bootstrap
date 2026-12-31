# When a frame is quiet, its offer is one for good or for nobody
# ==============================================================
#
# The owner makes an offer of each frame with the flag 1. A block has only so many steps, so it is settled at this moment if they come to a call beside.
# If so, this is an offer of the state of the lanes. If not, a helper that takes it comes to the end of the block like the owner and gives up, so the state
# of the lanes needs no word about it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as T
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ../../../../Compiler/Select/forks.bend as Fk
import ./lanes_quiet.bend as S
import ./lanes_quiet_next.bend as N
import ./lanes_quiet_proof.bend as Qp

# STATEMENT: a frame f with the values vs, whose block a is quiet
def Quiet.choice() -> Type:
  @+bs: P.Bls() -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+a: Fl.Block -> {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>} -> A.T(Fk.Block.is_quiet(a)) ->
    Either<Sigma<Nc.Beside, b => T.Offer.fine(bs, T.Offer{Fl.Frame{f, vs}, b})>,
      (@+k: Nat -> {Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()}) &
        (@+x: Fl.Val -> @+js: P.Fs() -> @+j: Nat -> @+t: Fl.State -> Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) ->
          Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v),
            Gc.And({W.Code.of(v) == W.Code.of(t) : Fl.Code}, Gc.And(A.T(S.Frames.are_like(B.frames.of(t), B.frames.of(v))), S.Next.fine(bs, t, v))))))>

def swap(+a: Nat, +k: Nat, +q: Nat) -> {Nat.add(a, Nat.add(k, q)) == Nat.add(k, Nat.add(a, q)) : Nat}:
  K.trans3(Nat, Nat.add(a, Nat.add(k, q)), Nat.add(Nat.add(a, k), q), Nat.add(Nat.add(k, a), q), Nat.add(k, Nat.add(a, q)), Equal.sym(Nat, Nat.add(Nat.add(a, k), q), Nat.add(a, Nat.add(k, q)), K.add.assoc(a, k, q)),
    Equal.cong(Nat, Nat, z => Nat.add(z, q), Nat.add(a, k), Nat.add(k, a), K.add.comm(a, k)), K.add.assoc(k, a, q))

# More steps than a block has
# ---------------------------

def Code.size(c: Fl.Code) -> Nat:
  match c:
    case Fl.Code.op{_, d}:
      1n+Code.size(d)
    case Fl.Code.push{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.open{_, d}:
      1n+Code.size(d)
    case Fl.Code.split{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.unpair{_, d}:
      1n+Code.size(d)
    case Fl.Code.pair{_, _, d}:
      1n+Code.size(d)
    case Fl.Code.data{_, d}:
      1n+Code.size(d)
    case Fl.Code.rfl{_, d}:
      1n+Code.size(d)
    case Fl.Code.mat{_, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.norm{_, d}:
      1n+Code.size(d)
    case Fl.Code.arm{_, _, _, h, o, m}:
      1n+Nat.add(Code.size(h), Nat.add(Code.size(o), Code.size(m)))
    case Fl.Code.more{_, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.num{_, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.test{_, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.len{_, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.at{_, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.put{_, _, _, _, h, m}:
      1n+Nat.add(Code.size(h), Code.size(m))
    case Fl.Code.ret{_}:
      1n
    case Fl.Code.eval{_}:
      1n
    case Fl.Code.app{_, _, _}:
      1n
    case Fl.Code.apply{_, _, _}:
      1n
    case Fl.Code.jump{_, _}:
      1n
    case Fl.Code.min{_, _}:
      1n
    case Fl.Code.stuck{}:
      1n

def Kid.size(y: Ac.Kid) -> Nat:
  match y:
    case Ac.Kid{c, _}:
      Code.size(c)

def Less(+k: Nat, +n: Nat) -> Data:
  Hp.Ex(Nat, q => {n == 1n+Nat.add(k, q) : Nat})

def less.kid(+x: Ac.Kid, +y: Ac.Kid, +n: Nat, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Less(Kid.size(x), n)) -> Less(Kid.size(y), n):
  %K.some.inj(Ac.Kid, x, y, e) : Less(Kid.size(_), n)
  h

def less.one(+k: Nat) -> Less(k, 1n+k):
  (0n, Equal.cong(Nat, Nat, z => 1n+z, k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k))))

def less.left(+k: Nat, +m: Nat) -> Less(k, 1n+Nat.add(k, m)):
  (m, {==})

def before(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def less.right(+k: Nat, +m: Nat, h: Less(k, 1n+m), +a: Nat) -> Less(k, 1n+Nat.add(a, m)):
  (+q, +e) = h
  (Nat.add(a, q), Equal.trans(Nat, 1n+Nat.add(a, m), 1n+Nat.add(a, Nat.add(k, q)), 1n+Nat.add(k, Nat.add(a, q)), Equal.cong(Nat, Nat, z => 1n+Nat.add(a, before(z)), 1n+m, 1n+Nat.add(k, q), e) , Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, Nat.add(k, q)), Nat.add(k, Nat.add(a, q)), swap(a, k, q))))

def kid.less(c: Fl.Code, i: Nat, +y: Ac.Kid, e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}) -> Less(Kid.size(y), Code.size(c)):
  match c i:
    case Fl.Code.op{+o, +d} 0n:
      less.kid(Ac.Kid{d, 1n}, y, Code.size(Fl.Code.op{o, d}), e, less.one(Code.size(d)))
    case Fl.Code.op{+o, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.op{o, d})), y, e)
    case Fl.Code.push{+g, +as, +d} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.push{g, as, d})), y, e)
    case Fl.Code.open{+a, +d} 0n:
      less.kid(Ac.Kid{d, 2n}, y, Code.size(Fl.Code.open{a, d}), e, less.one(Code.size(d)))
    case Fl.Code.open{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.open{a, d})), y, e)
    case Fl.Code.split{+z, +a, +d} 0n:
      less.kid(Ac.Kid{d, 2n}, y, Code.size(Fl.Code.split{z, a, d}), e, less.one(Code.size(d)))
    case Fl.Code.split{+z, +a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.split{z, a, d})), y, e)
    case Fl.Code.unpair{+a, +d} 0n:
      less.kid(Ac.Kid{d, 3n}, y, Code.size(Fl.Code.unpair{a, d}), e, less.one(Code.size(d)))
    case Fl.Code.unpair{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.unpair{a, d})), y, e)
    case Fl.Code.pair{+z, +a, +d} 0n:
      less.kid(Ac.Kid{d, 2n}, y, Code.size(Fl.Code.pair{z, a, d}), e, less.one(Code.size(d)))
    case Fl.Code.pair{+z, +a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.pair{z, a, d})), y, e)
    case Fl.Code.data{+a, +d} 0n:
      less.kid(Ac.Kid{d, 0n}, y, Code.size(Fl.Code.data{a, d}), e, less.one(Code.size(d)))
    case Fl.Code.data{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.data{a, d})), y, e)
    case Fl.Code.rfl{+a, +d} 0n:
      less.kid(Ac.Kid{d, 0n}, y, Code.size(Fl.Code.rfl{a, d}), e, less.one(Code.size(d)))
    case Fl.Code.rfl{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.rfl{a, d})), y, e)
    case Fl.Code.mat{+a, +z, +h, +m} 0n:
      less.kid(Ac.Kid{h, 0n}, y, Code.size(Fl.Code.mat{a, z, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.mat{+a, +z, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.mat{a, z, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.mat{+a, +z, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.mat{a, z, h, m})), y, e)
    case Fl.Code.norm{+a, +d} 0n:
      less.kid(Ac.Kid{d, 1n}, y, Code.size(Fl.Code.norm{a, d}), e, less.one(Code.size(d)))
    case Fl.Code.norm{+a, +d} 1n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.norm{a, d})), y, e)
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 0n:
      less.kid(Ac.Kid{h, k}, y, Code.size(Fl.Code.arm{a, z, k, h, o, m}), e, less.left(Code.size(h), Nat.add(Code.size(o), Code.size(m))))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 1n:
      less.kid(Ac.Kid{o, 0n}, y, Code.size(Fl.Code.arm{a, z, k, h, o, m}), e, less.right(Code.size(o), Nat.add(Code.size(o), Code.size(m)), less.left(Code.size(o), Code.size(m)), Code.size(h)))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 2n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.arm{a, z, k, h, o, m}), e, less.right(Code.size(m), Nat.add(Code.size(o), Code.size(m)), less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(o)), Code.size(h)))
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m} 3n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.arm{a, z, k, h, o, m})), y, e)
    case Fl.Code.more{+a, +h, +m} 0n:
      less.kid(Ac.Kid{h, 0n}, y, Code.size(Fl.Code.more{a, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.more{+a, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.more{a, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.more{+a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.more{a, h, m})), y, e)
    case Fl.Code.num{+z, +a, +h, +m} 0n:
      less.kid(Ac.Kid{h, 0n}, y, Code.size(Fl.Code.num{z, a, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.num{+z, +a, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.num{z, a, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.num{+z, +a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.num{z, a, h, m})), y, e)
    case Fl.Code.test{+z, +a, +b, +h, +m} 0n:
      less.kid(Ac.Kid{h, 0n}, y, Code.size(Fl.Code.test{z, a, b, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.test{+z, +a, +b, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.test{z, a, b, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.test{+z, +a, +b, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.test{z, a, b, h, m})), y, e)
    case Fl.Code.len{+a, +h, +m} 0n:
      less.kid(Ac.Kid{h, 1n}, y, Code.size(Fl.Code.len{a, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.len{+a, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.len{a, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.len{+a, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.len{a, h, m})), y, e)
    case Fl.Code.at{+a, +k, +i, +h, +m} 0n:
      less.kid(Ac.Kid{h, 1n}, y, Code.size(Fl.Code.at{a, k, i, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.at{+a, +k, +i, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.at{a, k, i, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.at{+a, +k, +i, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.at{a, k, i, h, m})), y, e)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 0n:
      less.kid(Ac.Kid{h, 1n}, y, Code.size(Fl.Code.put{a, k, i, x, h, m}), e, less.left(Code.size(h), Code.size(m)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 1n:
      less.kid(Ac.Kid{m, 0n}, y, Code.size(Fl.Code.put{a, k, i, x, h, m}), e, less.right(Code.size(m), Code.size(m), less.one(Code.size(m)), Code.size(h)))
    case Fl.Code.put{+a, +k, +i, +x, +h, +m} 2n+_:
      K.none.some(Ac.Kid, Less(Kid.size(y), Code.size(Fl.Code.put{a, k, i, x, h, m})), y, e)
    case Fl.Code.ret{+a} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.eval{+a} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.app{+z, +a, +b} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.apply{+z, +a, +b} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.jump{+f, +as} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.min{+a, +b} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
    case Fl.Code.stuck{} _:
      K.none.some(Ac.Kid, Less(Kid.size(y), 1n), y, e)
# A call beside that is found at all is found in as many steps as the code has instructions
# -----------------------------------------------------------------------------------------

def Found(+j: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside) -> Data:
  {Nc.Beside.find(j, bs, Wa.St(c, e, js), hs) == Some{r} : W.MB()}

def Ends(+m: Nat, +bs: P.Bls(), +r: Nc.Beside) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+js: P.Fs() -> @+w: Nat -> Found(m, bs, c, hs, e, js, r) -> Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r)

# d comes after c
def ends.up(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +d: Fl.Code, +hs2: Nc.Holes(), +e2: Fl.Val, +js2: P.Fs(), l: Less(Code.size(d), Code.size(c)),
  f: @+n: Nat -> {Nc.Beside.find(1n+n, bs, Wa.St(c, e, js), hs) == Nc.Beside.find(n, bs, Wa.St(d, e2, js2), hs2) : W.MB()}, h: @+x: Nat -> Found(Nat.add(Code.size(d), x), bs, d, hs2, e2, js2, r)) -> Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r):
  (+q, +z) = l
  %Equal.sym(Nat, Code.size(c), 1n+Nat.add(Code.size(d), q), z) : Found(Nat.add(_, w), bs, c, hs, e, js, r)
  Equal.trans(W.MB(), Nc.Beside.find(1n+Nat.add(Nat.add(Code.size(d), q), w), bs, Wa.St(c, e, js), hs), Nc.Beside.find(Nat.add(Nat.add(Code.size(d), q), w), bs, Wa.St(d, e2, js2), hs2), Some{r}, f(Nat.add(Nat.add(Code.size(d), q), w)),
    (%Equal.sym(Nat, Nat.add(Nat.add(Code.size(d), q), w), Nat.add(Code.size(d), Nat.add(q, w)), K.add.assoc(Code.size(d), q, w)) : Found(_, bs, d, hs2, e2, js2, r); h(Nat.add(q, w))))

def kid.of(+c: Fl.Code, +d: Fl.Code, +k: Nat, h: Ac.Good(Ac.Want.kid{c}, d, k)) -> Less(Code.size(d), Code.size(c)):
  (+i, q) = h
  kid.less(c, i, Ac.Kid{d, k}, q)

def act.ends(o: Ac.Act, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +t: A.T(Ac.Head(c, hs)), +q: {N.Does(bs, c, hs, e, t) == o : Ac.Act},
  h: Found(1n+m, bs, c, hs, e, js, r), ih: Ends(m, bs, r)) -> Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r):
  match o:
    case Ac.Act.stay{+d}:
      +g = Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Wa.St(d, e, js), hs), r, Qp.find.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, e, A.same.refl(hs, e), js), h)
      ends.up(bs, c, hs, e, js, r, w, d, hs, e, js, kid.of(c, d, 0n, N.does.kid(bs, c, hs, e, t, Ac.Act.stay{d}, q)), +n => Qp.find.act(n, bs, c, hs, e, t, Ac.Act.stay{d}, q, e, A.same.refl(hs, e), js), +x => ih(d, hs, e, js, x, g))
    case Ac.Act.bind{+d, +vs}:
      +g = Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Wa.St(d, Fl.Val.append(e, vs), js), hs), r, Qp.find.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, e, A.same.refl(hs, e), js), h)
      ends.up(bs, c, hs, e, js, r, w, d, hs, Fl.Val.append(e, vs), js, kid.of(c, d, Fl.Val.length(vs), N.does.kid(bs, c, hs, e, t, Ac.Act.bind{d, vs}, q)),
        +n => Qp.find.act(n, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, e, A.same.refl(hs, e), js), +x => ih(d, hs, Fl.Val.append(e, vs), js, x, g))
    case Ac.Act.stuck{}:
      Wa.not.found(Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Fl.Step.stuck{}, hs), r, Qp.find.act(m, bs, c, hs, e, t, Ac.Act.stuck{}, q, e, A.same.refl(hs, e), js), Wa.find.stuck(m, bs, hs), h)
    case Ac.Act.wrong{}:
      Wa.not.found(Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), r, Qp.find.act(m, bs, c, hs, e, t, Ac.Act.wrong{}, q, e, A.same.refl(hs, e), js), Wa.find.wrong(m, bs, hs), h)

def plain.ends(t: Bool, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +q: {Ac.Head(c, hs) == t : Bool}, n: A.T(Re.Stops(c)),
  h: Found(1n+m, bs, c, hs, e, js, r), ih: Ends(m, bs, r)) -> Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r):
  match t:
    case True{}:
      act.ends(N.Does(bs, c, hs, e, q), m, bs, c, hs, e, js, r, w, q, {==}, h, ih)
    case False{}:
      Wa.not.found(Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), r, {==}, Re.stops(c, m, bs, hs, e, js, q, n), h)

# a hole in a cell
def cell.eq(+n: Nat, +bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: P.Fs(), +b: Bool, +v: A.MV(), +p: A.F(Nc.Op.is_there(o, hs)), +z: A.T(Nc.Op.is_cell(o)), +q: {Fl.Op.is_fine(o, e) == b : Bool}, +y: {Fl.Op.run(o, e) == v : A.MV()}) ->
  {Nc.Beside.find(1n+n, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Nc.Beside.find(n, bs, Re.Cell(b, v, d, e, js), Con{Fl.Val.length(e), hs}) : W.MB()}:
  Re.cell.find(n, bs, o, d, e, hs, js, Fl.Val.length(e), Re.Cell(b, v, d, e, js), {==}, p, z, Re.cell.step(bs, o, d, e, js, b, v, q, y))

def cell.ends(b: Bool, v: A.MV(), +m: Nat, +bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +p: A.F(Nc.Op.is_there(o, hs)), +z: A.T(Nc.Op.is_cell(o)), +q: {Fl.Op.is_fine(o, e) == b : Bool},
  +y: {Fl.Op.run(o, e) == v : A.MV()}, h: {Nc.Beside.find(m, bs, Re.Cell(b, v, d, e, js), Con{Fl.Val.length(e), hs}) == Some{r} : W.MB()}, ih: Ends(m, bs, r)) -> Found(Nat.add(Code.size(Fl.Code.op{o, d}), w), bs, Fl.Code.op{o, d}, hs, e, js, r):
  match b v:
    case True{} Some{+x}:
      +g = h
      ends.up(bs, Fl.Code.op{o, d}, hs, e, js, r, w, d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(x)), js, less.one(Code.size(d)), +n => cell.eq(n, bs, o, d, e, hs, js, True{}, Some{x}, p, z, q, y), +k => ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(x)), js, k, g))
    case True{} None{}:
      Wa.not.found(Found(Nat.add(Code.size(Fl.Code.op{o, d}), w), bs, Fl.Code.op{o, d}, hs, e, js, r), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), r, {==}, Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} _:
      Wa.not.found(Found(Nat.add(Code.size(Fl.Code.op{o, d}), w), bs, Fl.Code.op{o, d}, hs, e, js, r), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), r, {==}, Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)

def op.ends(t: Bool, z: Bool, +m: Nat, +bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +p: {Nc.Op.is_there(o, hs) == t : Bool}, +c: {Nc.Op.is_cell(o) == z : Bool},
  h: Found(1n+m, bs, Fl.Code.op{o, d}, hs, e, js, r), ih: Ends(m, bs, r)) -> Found(Nat.add(Code.size(Fl.Code.op{o, d}), w), bs, Fl.Code.op{o, d}, hs, e, js, r):
  match t z:
    case True{} _:
      act.ends(N.Does(bs, Fl.Code.op{o, d}, hs, e, p), m, bs, Fl.Code.op{o, d}, hs, e, js, r, w, p, {==}, h, ih)
    case False{} True{}:
      cell.ends(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, o, d, hs, e, js, r, w, p, c, {==}, {==},
        Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(m, bs, Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), Con{Fl.Val.length(e), hs}), r, cell.eq(m, bs, o, d, e, hs, js, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), p, c, {==}, {==}), h), ih)
    case False{} False{}:
      Wa.not.found(Found(Nat.add(Code.size(Fl.Code.op{o, d}), w), bs, Fl.Code.op{o, d}, hs, e, js, r), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), r, {==},
        Re.stops(Fl.Code.op{o, d}, m, bs, hs, e, js, p, (%Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : A.T(Bool.not(_)); {==})), h)

def push.ends(b: Bool, v: A.MV(), +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, +p: {Re.Is.b(d, e, hs) == b : Bool}, +q: {Fl.Atom.vals(e, as) == v : A.MV()},
  h: {Re.Pushed(b, v, m, bs, g, as, d, e, hs, js) == Some{r} : W.MB()}, ih: Ends(m, bs, r)) -> Found(Nat.add(Code.size(Fl.Code.push{g, as, d}), w), bs, Fl.Code.push{g, as, d}, hs, e, js, r):
  match b v:
    case True{} Some{+ws}:
      Equal.trans(W.MB(), Nc.Beside.find(1n+Nat.add(Code.size(d), w), bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs), Re.Pushed(True{}, Some{ws}, Nat.add(Code.size(d), w), bs, g, as, d, e, hs, js), Some{r},
        Re.pushed(Nat.add(Code.size(d), w), bs, g, as, d, e, hs, js, True{}, Some{ws}, p, q), h)
    case False{} Some{+ws}:
      +g2 = h
      ends.up(bs, Fl.Code.push{g, as, d}, hs, e, js, r, w, d, hs, e, Con{Fl.Frame{g, ws}, js}, less.one(Code.size(d)), +n => Re.pushed(n, bs, g, as, d, e, hs, js, False{}, Some{ws}, p, q), +x => ih(d, hs, e, Con{Fl.Frame{g, ws}, js}, x, g2))
    case True{} None{}:
      Wa.not.found(Found(Nat.add(Code.size(Fl.Code.push{g, as, d}), w), bs, Fl.Code.push{g, as, d}, hs, e, js, r), Re.Pushed(True{}, None{}, m, bs, g, as, d, e, hs, js), Re.Pushed(True{}, None{}, m, bs, g, as, d, e, hs, js), r, {==}, Re.pushed.none(True{}, m, bs, g, as, d, e, hs, js), h)
    case False{} None{}:
      Wa.not.found(Found(Nat.add(Code.size(Fl.Code.push{g, as, d}), w), bs, Fl.Code.push{g, as, d}, hs, e, js, r), Re.Pushed(False{}, None{}, m, bs, g, as, d, e, hs, js), Re.Pushed(False{}, None{}, m, bs, g, as, d, e, hs, js), r, {==}, Re.pushed.none(False{}, m, bs, g, as, d, e, hs, js), h)

def code.ends(c: Fl.Code, +j0: Nat, +bs: P.Bls(), +hs: Nc.Holes(), +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +w: Nat, got: Found(1n+j0, bs, c, hs, e, js, r), ih: Ends(j0, bs, r)) -> Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r):
  match c:
    case Fl.Code.op{+o, +d}:
      op.ends(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), j0, bs, o, d, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.push{+g, +as, +d}:
      push.ends(Re.Is.b(d, e, hs), Fl.Atom.vals(e, as), j0, bs, g, as, d, hs, e, js, r, w, {==}, {==}, got, ih)

    case Fl.Code.open{+a, +d}:
      plain.ends(Ac.Head(Fl.Code.open{a, d}, hs), j0, bs, Fl.Code.open{a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.split{+z, +a, +d}:
      plain.ends(Ac.Head(Fl.Code.split{z, a, d}, hs), j0, bs, Fl.Code.split{z, a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.unpair{+a, +d}:
      plain.ends(Ac.Head(Fl.Code.unpair{a, d}, hs), j0, bs, Fl.Code.unpair{a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.pair{+z, +a, +d}:
      plain.ends(Ac.Head(Fl.Code.pair{z, a, d}, hs), j0, bs, Fl.Code.pair{z, a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.data{+a, +d}:
      plain.ends(Ac.Head(Fl.Code.data{a, d}, hs), j0, bs, Fl.Code.data{a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.rfl{+a, +d}:
      plain.ends(Ac.Head(Fl.Code.rfl{a, d}, hs), j0, bs, Fl.Code.rfl{a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.mat{+a, +z, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.mat{a, z, h, m}, hs), j0, bs, Fl.Code.mat{a, z, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.norm{+a, +d}:
      plain.ends(Ac.Head(Fl.Code.norm{a, d}, hs), j0, bs, Fl.Code.norm{a, d}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.arm{+a, +z, +k, +h, +o, +m}:
      plain.ends(Ac.Head(Fl.Code.arm{a, z, k, h, o, m}, hs), j0, bs, Fl.Code.arm{a, z, k, h, o, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.more{+a, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.more{a, h, m}, hs), j0, bs, Fl.Code.more{a, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.num{+z, +a, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.num{z, a, h, m}, hs), j0, bs, Fl.Code.num{z, a, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.test{+z, +a, +b, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.test{z, a, b, h, m}, hs), j0, bs, Fl.Code.test{z, a, b, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.len{+a, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.len{a, h, m}, hs), j0, bs, Fl.Code.len{a, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.at{+a, +k, +i, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.at{a, k, i, h, m}, hs), j0, bs, Fl.Code.at{a, k, i, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.put{+a, +k, +i, +x, +h, +m}:
      plain.ends(Ac.Head(Fl.Code.put{a, k, i, x, h, m}, hs), j0, bs, Fl.Code.put{a, k, i, x, h, m}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.ret{+a}:
      plain.ends(Ac.Head(Fl.Code.ret{a}, hs), j0, bs, Fl.Code.ret{a}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.eval{+a}:
      plain.ends(Ac.Head(Fl.Code.eval{a}, hs), j0, bs, Fl.Code.eval{a}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.app{+z, +a, +b}:
      plain.ends(Ac.Head(Fl.Code.app{z, a, b}, hs), j0, bs, Fl.Code.app{z, a, b}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.apply{+z, +a, +b}:
      plain.ends(Ac.Head(Fl.Code.apply{z, a, b}, hs), j0, bs, Fl.Code.apply{z, a, b}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.jump{+f, +as}:
      plain.ends(Ac.Head(Fl.Code.jump{f, as}, hs), j0, bs, Fl.Code.jump{f, as}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.min{+a, +b}:
      plain.ends(Ac.Head(Fl.Code.min{a, b}, hs), j0, bs, Fl.Code.min{a, b}, hs, e, js, r, w, {==}, {==}, got, ih)
    case Fl.Code.stuck{}:
      plain.ends(Ac.Head(Fl.Code.stuck{}, hs), j0, bs, Fl.Code.stuck{}, hs, e, js, r, w, {==}, {==}, got, ih)

def ends(m: Nat, +bs: P.Bls(), +r: Nc.Beside) -> Ends(m, bs, r):
  match m:
    case 0n:
      +c => +hs => +e => +js => +w => h => K.none.some(Nc.Beside, Found(Nat.add(Code.size(c), w), bs, c, hs, e, js, r), r, h)
    case 1n+(+k):
      +c => +hs => +e => +js => +w => h => code.ends(c, k, bs, hs, e, js, r, w, h, ends(k, bs, r))

# The choice
# ----------

def Block.size(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.size(c)

# the walk of the helper in the block m, which starts with the values u
def Ask(+m: Maybe<&2, Fl.Block>, +bs: P.Bls(), +u: Fl.Val, +k: Nat) -> W.MB():
  Nc.Beside.find(k, bs, Fl.Step.enter(m, Fl.Way.frame{}, u, Nil{}), [0n])

def start.none(b: Bool, +bs: P.Bls(), +c: Fl.Code, +u: Fl.Val, +k: Nat, +r: Nc.Beside, h: {Nc.Beside.find(Code.size(c), bs, Fl.Step.start(b, c, u, Nil{}), [0n]) == None{} : W.MB()},
  g: {Nc.Beside.find(k, bs, Fl.Step.start(b, c, u, Nil{}), [0n]) == Some{r} : W.MB()}) -> Empty:
  match b:
    case True{}:
      Wa.not.found(Empty, Nc.Beside.find(Nat.add(Code.size(c), 0n), bs, Wa.St(c, u, Nil{}), [0n]), Nc.Beside.find(Code.size(c), bs, Wa.St(c, u, Nil{}), [0n]), r,
        Equal.cong(Nat, W.MB(), z => Nc.Beside.find(z, bs, Wa.St(c, u, Nil{}), [0n]), Nat.add(Code.size(c), 0n), Code.size(c), K.add.zero(Code.size(c))), h, ends(k, bs, r)(c, [0n], u, Nil{}, 0n, g))
    case False{}:
      Wa.not.found(Empty, Nc.Beside.find(k, bs, Fl.Step.wrong{}, [0n]), Nc.Beside.find(k, bs, Fl.Step.wrong{}, [0n]), r, {==}, Wa.find.wrong(k, bs, [0n]), g)

def ask.none(m: Maybe<&2, Fl.Block>, +a: Fl.Block, +bs: P.Bls(), +u: Fl.Val, +k: Nat, +r: Nc.Beside, e: {m == Some{a} : Maybe<&2, Fl.Block>}, h: {Ask(m, bs, u, Block.size(a)) == None{} : W.MB()}, g: {Ask(m, bs, u, k) == Some{r} : W.MB()}) -> Empty:
  match m:
    case Some{Fl.Block{+f, +w, +n, +c}}:
      start.none(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(u)), bs, c, u, k, r,
        (%Equal.sym(Fl.Block, Fl.Block{f, w, n, c}, a, K.some.inj(Fl.Block, Fl.Block{f, w, n, c}, a, e)) : {Ask(Some{Fl.Block{f, w, n, c}}, bs, u, Block.size(_)) == None{} : W.MB()}; h), g)
    case None{}:
      K.none.some(Fl.Block, Empty, a, e)

def none.of(m: W.MB(), f: @+r: Nc.Beside -> {m == Some{r} : W.MB()} -> Empty) -> {m == None{} : W.MB()}:
  match m:
    case Some{+r}:
      Empty.absurd({Some{r} == None{} : W.MB()}, f(r, {==}))
    case None{}:
      {==}

def Twin(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State) -> Data:
  Hp.Ex(Fl.State, v => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), Gc.And({W.Code.of(v) == W.Code.of(t) : Fl.Code}, Gc.And(A.T(S.Frames.are_like(B.frames.of(t), B.frames.of(v))), S.Next.fine(bs, t, v)))))

def left.out(-G: Data, -m: W.MB(), h: Gc.Alt(Hp.Ex(Nc.Beside, r => {m == Some{r} : W.MB()}), G), n: {m == None{} : W.MB()}) -> G:
  match h:
    case Inl{Tuple{+r, +e}}:
      K.none.some(Nc.Beside, G, r, Equal.trans(W.MB(), None{}, m, Some{r}, Equal.sym(W.MB(), m, None{}, n), e))
    case Inr{g}:
      g

def never(+k: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +a: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>},
  +h: {Nc.Frame.beside(Block.size(a), bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()}) -> {Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()}:
  none.of(Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), +r => g => ask.none(Fl.Block.find(bs, f), a, bs, Fl.Val.con{Fl.Val.opq{}, vs}, k, r, e, h, g))

def chosen(m: W.MB(), +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +a: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +q: A.T(Fk.Block.is_quiet(a)),
  +h: {Nc.Frame.beside(Block.size(a), bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == m : W.MB()}) -> Either<Sigma<Nc.Beside, b => T.Offer.fine(bs, T.Offer{Fl.Frame{f, vs}, b})>,
    (@+k: Nat -> {Nc.Frame.beside(k, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()}) &
      (@+x: Fl.Val -> @+js: P.Fs() -> @+j: Nat -> @+t: Fl.State -> Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) -> Twin(bs, f, vs, js, j, t))>:
  match m:
    case Some{+b}:
      Inl{(b, (Block.size(a), h))}
    case None{}:
      Inr{(+k => never(k, bs, f, vs, a, e, h),
        +x => +js => +j => +t => g => left.out(Twin(bs, f, vs, js, j, t), Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), Qp.quiet()(bs, f, vs, x, a, js, j, t, e, q, g), never(j, bs, f, vs, a, e, h)))}

def choice() -> Quiet.choice():
  +bs => +f => +vs => +a => +e => +q => chosen(Nc.Frame.beside(Block.size(a), bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), bs, f, vs, a, e, q, {==})

# An offer that is given up
# -------------------------

# STATEMENT: the frame f has the flag 1 and no call beside. When the owner makes the call d at the end of the block, a helper that took the offer comes to a
# call too, after as many steps. There the machine gives the offer up. No task, entry or value of the state of the lanes speaks of this work, so the
# state is the same before and after
def Gives.up() -> Type:
  @+bs: P.Bls() -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+a: Fl.Block -> {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>} -> A.T(Fk.Block.is_quiet(a)) -> {Nc.Frame.beside(Block.size(a), bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()} ->
    @+x: Fl.Val -> @+js: P.Fs() -> @+j: Nat -> @+t: Fl.State -> @+d: Ss.Call -> Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) -> {Ss.Tail.call(t) == Some{d} : Maybe<&2, Ss.Call>} ->
      Hp.Ex(Fl.State, v => Hp.Ex(Ss.Call, e => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), {Ss.Tail.call(v) == Some{e} : Maybe<&2, Ss.Call>})))

def some.of(m: Maybe<&2, Ss.Call>, n: Maybe<&2, Ss.Call>, +d: Ss.Call, h: {Maybe.is_some(&2, Ss.Call, m) == Maybe.is_some(&2, Ss.Call, n) : Bool}, q: {n == Some{d} : Maybe<&2, Ss.Call>}) -> Hp.Ex(Ss.Call, e => {m == Some{e} : Maybe<&2, Ss.Call>}):
  match m n:
    case Some{+e} _:
      (e, {==})
    case None{} Some{_}:
      K.ff(Hp.Ex(Ss.Call, e => {None{} == Some{e} : Maybe<&2, Ss.Call>}), h)
    case None{} None{}:
      K.none.some(Ss.Call, Hp.Ex(Ss.Call, e => {None{} == Some{e} : Maybe<&2, Ss.Call>}), d, q)

def call.put(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +v: Fl.State, +g: Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), h: Hp.Ex(Ss.Call, e => {Ss.Tail.call(v) == Some{e} : Maybe<&2, Ss.Call>})) ->
  Hp.Ex(Fl.State, v => Hp.Ex(Ss.Call, e => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), {Ss.Tail.call(v) == Some{e} : Maybe<&2, Ss.Call>}))):
  (+e, p) = h
  (v, (e, (g, p)))

def call.of(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +j: Nat, +t: Fl.State, +d: Ss.Call, w: Twin(bs, f, vs, js, j, t), q: {Ss.Tail.call(t) == Some{d} : Maybe<&2, Ss.Call>}) ->
  Hp.Ex(Fl.State, v => Hp.Ex(Ss.Call, e => Gc.And(Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), {Ss.Tail.call(v) == Some{e} : Maybe<&2, Ss.Call>}))):
  (+v, (+g, (_, (_, (_, h))))) = w
  call.put(bs, f, vs, js, j, v, g, some.of(Ss.Tail.call(v), Ss.Tail.call(t), d, h, q))

def gives.up() -> Gives.up():
  +bs => +f => +vs => +a => +e => +q => +n => +x => +js => +j => +t => +d => g => c =>
    call.of(bs, f, vs, js, j, t, d, left.out(Twin(bs, f, vs, js, j, t), Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), Qp.quiet()(bs, f, vs, x, a, js, j, t, e, q, g), never(j, bs, f, vs, a, e, n)), c)
