# Naive: the call of a def, when all its arguments have run
# =========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ../spec.bend as Sp
import ./kit.bend as K
import ./calm.bend as Ca
import ./vals.bend as V
import ./ops.bend as O
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./walk.bend as W
import ./arity.bend as Ar
import ./ctx.bend as Cx
import ./evn.bend as Ev
import ./pend.bend as Pd
import ./kwt.bend as Kt
import ./state.bend as S
import ./state2.bend as S2
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./state3.bend as S3
import ./enter.bend as En
import ./simc.bend as Sc

# The machine
# -----------

# the atoms as have the values that the list Z holds
def VS(as: List<&2, Cd.Atom>, -kd: List<&2, Cd.Def>, -X: Cd.Val, -Z: Cd.Val) -> Data:
  match as:
    case Nil{}:
      {Z == Cd.Val.nil{} : Cd.Val}
    case Con{a, rest}:
      Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, Cd.Val, r => K.P2({Cd.Atom.val(kd, X, a) == Some{v} : Maybe<&2, Cd.Val>}, K.P2({Z == Cd.Val.con{v, r} : Cd.Val}, VS(rest, kd, X, r)))>>

def vs.ext(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +z: Cd.Val, -Z: Cd.Val, h: VS(as, kd, X, Z)) -> VS(as, kd, Cd.Val.snoc(X, z), Z):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      (+v, +r, ha, hz, hr) = h
      (v, r, V.atom.old(kd, X, a, z, v, ha), hz, vs.ext(rest, kd, X, z, r, hr))

def vs.vals(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +X: Cd.Val, -Z: Cd.Val, h: VS(as, kd, X, Z)) -> {Cd.Atom.vals(kd, X, as) == Some{Z} : Maybe<&2, Cd.Val>}:
  match as:
    case Nil{}:
      %Equal.sym(Cd.Val, Z, Cd.Val.nil{}, h) : {Some{Cd.Val.nil{}} == Some{_} : Maybe<&2, Cd.Val>}
      {==}
    case Con{+a, +rest}:
      (+v, +r, ha, hz, hr) = h
      %Equal.sym(Cd.Val, Z, Cd.Val.con{v, r}, hz) : {Cd.Atom.vals.con(Cd.Atom.val(kd, X, a), Cd.Atom.vals(kd, X, rest)) == Some{_} : Maybe<&2, Cd.Val>}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X, a), Some{v}, ha) : {Cd.Atom.vals.con(_, Cd.Atom.vals(kd, X, rest)) == Some{Cd.Val.con{v, r}} : Maybe<&2, Cd.Val>}
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.vals(kd, X, rest), Some{r}, vs.vals(rest, kd, X, r, hr)) : {Cd.Atom.vals.con(Some{v}, _) == Some{Cd.Val.con{v, r}} : Maybe<&2, Cd.Val>}
      {==}

# the block ends with the call
def call.end(-kd: List<&2, Cd.Def>, -X: Cd.Val, -as: List<&2, Cd.Atom>, +Z: Cd.Val, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: {Cd.Atom.vals(kd, X, as) == Some{Z} : Maybe<&2, Cd.Val>}) ->
  K.KE(kd, N.St(Cd.Code.call{k, as}, X, kf), Cd.Step.call(Cd.Def.find(kd, k), Z, kf), K.rw(Z, kf)):
  (0n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.vals(kd, X, as), Some{Z}, h) :
      {K.At.add(Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(kf))}, K.At{Cd.Step.with(_, vs => Cd.Step.call(Cd.Def.find(kd, k), vs, kf)), 0n}) == K.At{Cd.Step.call(Cd.Def.find(kd, k), Z, kf), K.rw(Z, kf)} : K.At}; {==}))

# Spine.call takes the values out of the list l, the last one first, and calls k
# with them and then with those of as
def sc(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +l: Cd.Atom, +n: Nat, +as: List<&2, Cd.Atom>, +Z: Cd.Val, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +hn: {V.len(X) == n : Nat},
  hl: {Cd.Atom.val(kd, X, l) == Some{S.lst(sg, R)} : Maybe<&2, Cd.Val>}, ha: VS(as, kd, X, Z)) ->
  K.KE(kd, N.St(Nv.Spine.call(S.dl(R), l, n, k, as), X, kf), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(Gh.vl(sg, R), Z), kf), K.rw(Cd.Val.append(Gh.vl(sg, R), Z), kf)):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      +va = Gh.val(sg, a)
      +lb = S.lst(sg, b)
      +f = N.fl(Cd.Quan.is_dead(q))
      +X1 = Cd.Val.snoc(X, va)
      +X2 = Cd.Val.snoc(X1, lb)
      +n1 = {V.len.snoc2(X, va, n, hn) : {V.len(X1) == 1n+n : Nat}}
      +as2 = {Con{Nv.Atom.flag(Cd.Quan.is_dead(q)), Con{Cd.Atom.loc{n}, as}} : List<&2, Cd.Atom>}
      +Z2 = {Cd.Val.con{f, Cd.Val.con{va, Z}} : Cd.Val}
      +c2 = Nv.Spine.call(S.dl(b), Cd.Atom.loc{1n+n}, 2n+n, k, as2)
      %Equal.sym(Cd.Val, Cd.Val.append(Cd.Val.append(Gh.vl(sg, b), N.ar(Cd.Quan.is_dead(q), va, Cd.Val.nil{})), Z), Cd.Val.append(Gh.vl(sg, b), Z2), En.app.assoc(Gh.vl(sg, b), f, va, Z)) :
        K.KE(kd, N.St(Cd.Code.open{l, c2}, X, kf), Cd.Step.call(Cd.Def.find(kd, k), _, kf), K.rw(_, kf))
      K.ke.pre(kd, N.St(Cd.Code.open{l, c2}, X, kf), N.St(c2, X2, kf), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(Gh.vl(sg, b), Z2), kf), K.rw(Cd.Val.append(Gh.vl(sg, b), Z2), kf),
        (1n, O.op.run(kd, Nv.Op.open{l}, X, X2, c2, kf, (va, lb, hl, {==}))),
        sc(b, sg, kd, X2, Cd.Atom.loc{1n+n}, 2n+n, as2, Z2, k, kf, V.len.snoc2(X1, lb, 1n+n, n1), V.at.new2(X1, lb, 1n+n, n1),
          (f, Cd.Val.con{va, Z}, {==}, {==}, va, Z, V.atom.old(kd, X1, Cd.Atom.loc{n}, lb, va, V.at.new2(X, va, n, hn)), {==}, vs.ext(as, kd, X1, lb, Z, vs.ext(as, kd, X, va, Z, ha)))))
    case Gh.G.lab{_}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.rfl{}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.opq{_}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.tup{_, _, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.bad{_}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.ref{_, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.fun{_, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.par{_, _, _, _, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.thk{_, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.nil{}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.con{_, _, _}:
      call.end(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))

def app.nil(+l: Cd.Val, +x: Cd.Val, +y: Cd.Val) -> {Cd.Val.append(Cd.Val.append(l, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}), Cd.Val.nil{}) == Cd.Val.append(l, Cd.Val.con{x, Cd.Val.con{y, Cd.Val.nil{}}}) : Cd.Val}:
  En.app.assoc(l, x, y, Cd.Val.nil{})

# the frame of the call gets the list
def sp.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +kf: List<&2, Cd.Frame>) ->
  K.KE(Nv.Book.code(ds), Cd.Step.ret(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), a), S.lst(Nv.Sigs.of(ds), R)}, Con{Cd.Frame{Nv.Spine.call(Con{Cd.Quan.is_dead(q), S.dl(R)}, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}, kf}),
    Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), kf), K.rw(Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), kf)):
  +sg = Nv.Sigs.of(ds)
  +A = {Gh.G.arg{q, a, R} : Gh.G}
  %app.nil(Gh.vl(sg, R), N.fl(Cd.Quan.is_dead(q)), Gh.val(sg, a)) :
    K.KE(Nv.Book.code(ds), N.St(Nv.Spine.call(S.dl(A), Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.con{S.lst(sg, A), Cd.Val.nil{}}, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), _, kf), K.rw(_, kf))
  sc(A, sg, Nv.Book.code(ds), Cd.Val.con{S.lst(sg, A), Cd.Val.nil{}}, Nv.Atom.e(), 1n, Nil{}, Cd.Val.nil{}, k, kf, {==}, {==}, {==})

# the same, and no frame gets a value on the way
def call.end.g(-kd: List<&2, Cd.Def>, -X: Cd.Val, -as: List<&2, Cd.Atom>, +Z: Cd.Val, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, h: {Cd.Atom.vals(kd, X, as) == Some{Z} : Maybe<&2, Cd.Val>}) -> Ca.Stays(kd, N.St(Cd.Code.call{k, as}, X, kf), Cd.Step.call(Cd.Def.find(kd, k), Z, kf)):
  (1n, ({==}, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.vals(kd, X, as), Some{Z}, h) : {Cd.Step.with(_, vs => Cd.Step.call(Cd.Def.find(kd, k), vs, kf)) == Cd.Step.call(Cd.Def.find(kd, k), Z, kf) : Cd.Step}; {==})))

def sc.g(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +X: Cd.Val, +l: Cd.Atom, +n: Nat, +as: List<&2, Cd.Atom>, +Z: Cd.Val, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +hn: {V.len(X) == n : Nat},
  hl: {Cd.Atom.val(kd, X, l) == Some{S.lst(sg, R)} : Maybe<&2, Cd.Val>}, ha: VS(as, kd, X, Z)) ->
  Ca.Stays(kd, N.St(Nv.Spine.call(S.dl(R), l, n, k, as), X, kf), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(Gh.vl(sg, R), Z), kf)):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      +va = Gh.val(sg, a)
      +lb = S.lst(sg, b)
      +f = N.fl(Cd.Quan.is_dead(q))
      +X1 = Cd.Val.snoc(X, va)
      +X2 = Cd.Val.snoc(X1, lb)
      +n1 = {V.len.snoc2(X, va, n, hn) : {V.len(X1) == 1n+n : Nat}}
      +as2 = {Con{Nv.Atom.flag(Cd.Quan.is_dead(q)), Con{Cd.Atom.loc{n}, as}} : List<&2, Cd.Atom>}
      +Z2 = {Cd.Val.con{f, Cd.Val.con{va, Z}} : Cd.Val}
      +c2 = Nv.Spine.call(S.dl(b), Cd.Atom.loc{1n+n}, 2n+n, k, as2)
      %Equal.sym(Cd.Val, Cd.Val.append(Cd.Val.append(Gh.vl(sg, b), N.ar(Cd.Quan.is_dead(q), va, Cd.Val.nil{})), Z), Cd.Val.append(Gh.vl(sg, b), Z2), En.app.assoc(Gh.vl(sg, b), f, va, Z)) :
        Ca.Stays(kd, N.St(Cd.Code.open{l, c2}, X, kf), Cd.Step.call(Cd.Def.find(kd, k), _, kf))
      Ca.stays.trans(kd, N.St(Cd.Code.open{l, c2}, X, kf), N.St(c2, X2, kf), Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(Gh.vl(sg, b), Z2), kf),
        Ca.stays.kr(kd, N.St(Cd.Code.open{l, c2}, X, kf), N.St(c2, X2, kf), (1n, O.op.run(kd, Nv.Op.open{l}, X, X2, c2, kf, (va, lb, hl, {==})))),
        sc.g(b, sg, kd, X2, Cd.Atom.loc{1n+n}, 2n+n, as2, Z2, k, kf, V.len.snoc2(X1, lb, 1n+n, n1), V.at.new2(X1, lb, 1n+n, n1),
          (f, Cd.Val.con{va, Z}, {==}, {==}, va, Z, V.atom.old(kd, X1, Cd.Atom.loc{n}, lb, va, V.at.new2(X, va, n, hn)), {==}, vs.ext(as, kd, X1, lb, Z, vs.ext(as, kd, X, va, Z, ha)))))
    case Gh.G.lab{_}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.rfl{}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.opq{_}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.tup{_, _, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.bad{_}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.ref{_, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.fun{_, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.par{_, _, _, _, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.thk{_, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.nil{}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))
    case Gh.G.con{_, _, _}:
      call.end.g(kd, X, as, Z, k, kf, vs.vals(as, kd, X, Z, ha))

def sp.g(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +kf: List<&2, Cd.Frame>) ->
  Ca.Stays(Nv.Book.code(ds), Cd.Step.ret(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), a), S.lst(Nv.Sigs.of(ds), R)}, Con{Cd.Frame{Nv.Spine.call(Con{Cd.Quan.is_dead(q), S.dl(R)}, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}, kf}),
    Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), kf)):
  +sg = Nv.Sigs.of(ds)
  +A = {Gh.G.arg{q, a, R} : Gh.G}
  %app.nil(Gh.vl(sg, R), N.fl(Cd.Quan.is_dead(q)), Gh.val(sg, a)) :
    Ca.Stays(Nv.Book.code(ds), N.St(Nv.Spine.call(S.dl(A), Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.con{S.lst(sg, A), Cd.Val.nil{}}, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), _, kf))
  sc.g(A, sg, Nv.Book.code(ds), Cd.Val.con{S.lst(sg, A), Cd.Val.nil{}}, Nv.Atom.e(), 1n, Nil{}, Cd.Val.nil{}, k, kf, {==}, {==}, {==})

# Eval
# ----

# the walk finds no case for the first arguments, and so for all of them
def none.wp(+v: Bk.Term, +R: Gh.G, +q: Bk.Quan, +x: Gh.G, h: {S2.rwp(v, R) == W.WR.none{} : W.WR}) -> {S2.rwp(v, Gh.G.arg{q, x, R}) == W.WR.none{} : W.WR}:
  +A = {[El.Arg{q, Gh.tm(x)}] : List<&2, El.Arg>}
  Equal.trans(W.WR, W.WP(v, Nil{}, Gh.rapp(Gh.xa(R), A)), W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(R), Nil{}), A)), W.WR.none{},
    Equal.cong(List<&2, El.Arg>, W.WR, z => W.WP(v, Nil{}, z), Gh.rapp(Gh.xa(R), A), W.app(Gh.rapp(Gh.xa(R), Nil{}), A), Sc.rapp.app(Gh.xa(R), Nil{}, A)),
    Equal.trans(W.WR, W.WP(v, Nil{}, W.app(Gh.rapp(Gh.xa(R), Nil{}), A)), W.cont(S2.rwp(v, R), A), W.WR.none{}, W.wp.app(v, Nil{}, Gh.rapp(Gh.xa(R), Nil{}), A),
      Equal.cong(W.WR, W.WR, z => W.cont(z, A), S2.rwp(v, R), W.WR.none{}, h)))

# The machine is stuck in the walk
def no.k(-R: W.WR, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, -k: List<&2, Word(8n)>, -Z: Cd.Val, +s0: Cd.Step, -t0: Bk.Term, -w0: Nat, -F: Nat, +w: Nat, +k0: K.KE(Nv.Book.code(ds), s, s0, w), en: {R == W.WR.none{} : W.WR},
  r: Kt.KW<ds, Nv.Sigs.of(ds), Nv.Book.code(ds), Some{k}, Z, s0, t0, w0, R, kf, F>, g0: Ca.Stays(Nv.Book.code(ds), s, s0)) -> K.P2(K.KP(Nv.Book.code(ds), s, Cd.Step.stuck{}, w), K.P2(K.KG(Nv.Book.code(ds), s, kf), Ca.Last(Nv.Book.code(ds), s, Cd.Step.stuck{}, kf))):
  match r:
    case Kt.KW.leaf{+u, +es, +xs, _, _, _, e}:
      K.ff(K.P2(K.KP(Nv.Book.code(ds), s, Cd.Step.stuck{}, w), K.P2(K.KG(Nv.Book.code(ds), s, kf), Ca.Last(Nv.Book.code(ds), s, Cd.Step.stuck{}, kf))), Equal.cong(W.WR, Bool, z => Ar.is_leaf(z), W.WR.none{}, W.WR.leaf{u, Gh.te(es), Pd.agx(xs)}, Equal.trans(W.WR, W.WR.none{}, R, W.WR.leaf{u, Gh.te(es), Pd.agx(xs)}, Equal.sym(W.WR, R, W.WR.none{}, en), e)))
    case Kt.KW.wait{+u, +es, _, _, _, e}:
      K.ff(K.P2(K.KP(Nv.Book.code(ds), s, Cd.Step.stuck{}, w), K.P2(K.KG(Nv.Book.code(ds), s, kf), Ca.Last(Nv.Book.code(ds), s, Cd.Step.stuck{}, kf))), Equal.cong(W.WR, Bool, z => Ar.is_wait(z), W.WR.none{}, W.WR.waits{u, Gh.te(es)}, Equal.trans(W.WR, W.WR.none{}, R, W.WR.waits{u, Gh.te(es)}, Equal.sym(W.WR, R, W.WR.none{}, en), e)))
    case Kt.KW.none{+k1, _}:
      (K.kp.trans(Nv.Book.code(ds), s, s0, Cd.Step.stuck{}, w, 0n, K.ke.kp(Nv.Book.code(ds), s, s0, w, k0), K.kh.kr(Nv.Book.code(ds), s0, kf, k1)),
        (K.kg.trans(Nv.Book.code(ds), s, s0, kf, w, K.ke.kp(Nv.Book.code(ds), s, s0, w, k0), K.kh.kg(Nv.Book.code(ds), s0, kf, k1)), Ca.last.trans(Nv.Book.code(ds), s, s0, Cd.Step.stuck{}, kf, g0, Ca.last.kh(Nv.Book.code(ds), s0, kf, k1))))

def no.ck(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: Cd.Step, +k: List<&2, Word(8n)>, -v: Bk.Term, +A: Gh.G, -F: Nat, +w: Nat, k0: K.KP(Nv.Book.code(ds), s, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), w),
  en: {S2.rwp(v, A) == W.WR.none{} : W.WR}, c: En.CK<ds, k, v, A, kf, F>, g0: Ca.Stays(Nv.Book.code(ds), s, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf))) -> K.P2(K.KP(Nv.Book.code(ds), s, Cd.Step.stuck{}, w), K.P2(K.KG(Nv.Book.code(ds), s, kf), Ca.Last(Nv.Book.code(ds), s, Cd.Step.stuck{}, kf))):
  match c:
    case En.CK{+s0, t0, w0, +k1, r}:
      no.k(S2.rwp(v, A), ds, kf, s, k, Gh.vl(Nv.Sigs.of(ds), A), s0, t0, w0, F, w,
        K.kp.ke(Nv.Book.code(ds), s, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), s0, w, 0n, k0, k1), en, r, Ca.stays.trans(Nv.Book.code(ds), s, Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), s0, g0, Ca.stays.kr(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), s0, K.kr.of1(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf), s0, k1))))

def stuck.at(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, +hf: S.FsOk(fs, ds), +w: Nat, k: K.P2(K.KP(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{}, w), K.P2(K.KG(Nv.Book.code(ds), S.kst(ds, s, kf), S.kfs(Nv.Sigs.of(ds), fs, kf)), Ca.Last(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.stuck{}, S.kfs(Nv.Sigs.of(ds), fs, kf)))),
  r: Gh.Imp(S.als(s), Ev.Stk(ds, S.tms(s)))) -> S.Res<ds, kf, s>:
  (k0, (h, l)) = k
  S.Res.stuck{w, k0, r, S.Halts.on{fs, hf, h}, S.mid.fr(ds, kf, S.kst(ds, s, kf), Cd.Step.stuck{}, fs, hf, l)}

# All arguments have run
# ----------------------

def sp.end.go(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +es: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hf: S.FsOk(fs, ds),
  +hc: S.Few(S.rln(R), v), +eb: {S.isw(v, R) == b : Bool}) -> S.Res<ds, kf, S.Cf.sp{k, v, q, a, R, Nil{}, es, fs}>:
  match b:
    case True{}:
      (_, _, +hR) = hr
      +A = {Gh.G.arg{q, a, R} : Gh.G}
      +sg = Nv.Sigs.of(ds)
      +kd = Nv.Book.code(ds)
      +kf2 = S.kfs(sg, fs, kf)
      +s = {S.Cf.sp{k, v, q, a, R, Nil{}, es, fs} : S.Cf}
      Sc.cal.k(ds, kf, s, k, v, A, fs, En.call(ds, k, v, q, a, R, kf2, S.fw(fs), hd, hr, S2.nl(R, v, S2.df.f(ds, k, v, hd), hc)), {==}, hf, hd, hr, S2.rt.val(ds, k, v, R, hd, hR, eb),
        K.rw(Gh.vl(sg, A), kf2), Bd.call(fs, ds, kf, A, k, hf, hr), K.ke.kp(kd, S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(kd, k), Gh.vl(sg, A), kf2), K.rw(Gh.vl(sg, A), kf2), sp.k(ds, k, q, a, R, kf2)), {==}, {==}, 2n+S.lw(R), {==}, S.Pre.stays{sp.g(ds, k, q, a, R, kf2)})
    case False{}:
      (_, _, +hR) = hr
      +A = {Gh.G.arg{q, a, R} : Gh.G}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +s = {S.Cf.sp{k, v, q, a, R, Nil{}, es, fs} : S.Cf}
      +t = Gh.rt(Gh.xa(A), k)
      stuck.at(ds, kf, s, fs, hf, K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2),
        no.ck(ds, kf2, S.kst(ds, s, kf), k, v, A, S.fw(fs), K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), K.ke.kp(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), A), kf2), K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), sp.k(ds, k, q, a, R, kf2)), none.wp(v, R, q, a, S2.rwp.none(v, R, S2.df.f(ds, k, v, hd), hc, eb)),
          En.call(ds, k, v, q, a, R, kf2, S.fw(fs), hd, hr, S2.nl(R, v, S2.df.f(ds, k, v, hd), hc)), sp.g(ds, k, q, a, R, kf2)),
        S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, Cx.args.no([El.Arg{q, Gh.tm(a)}], ds, Gh.rt(Gh.xa(R), k), S2.rt.no(R, ds, k, v, hd, hR, hc, eb)))))

# a call of a def
def dc.go(b: Bool, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hc: S.Few(S.rln(R), v), +hf: S.FsOk(fs, ds),
  +eb: {S.isw(v, R) == b : Bool}) -> S.Res<ds, kf, S.Cf.dc{k, v, q, a, R, fs}>:
  match b:
    case True{}:
      (_, _, +hR) = hr
      +s = {S.Cf.dc{k, v, q, a, R, fs} : S.Cf}
      Sc.cal.k(ds, kf, s, k, v, Gh.G.arg{q, a, R}, fs, En.call(ds, k, v, q, a, R, S.kfs(Nv.Sigs.of(ds), fs, kf), S.fw(fs), hd, hr, S2.nl(R, v, S2.df.f(ds, k, v, hd), hc)), {==}, hf, hd, hr, S2.rt.val(ds, k, v, R, hd, hR, eb),
        0n, Pk.hw.zero(S.Bo(S.tms(s), kf)), K.kr.refl(Nv.Book.code(ds), S.kst(ds, s, kf)), {==}, {==}, 0n, {==}, S.Pre.stays{(0n, ({==}, {==}))})
    case False{}:
      (_, _, +hR) = hr
      +A = {Gh.G.arg{q, a, R} : Gh.G}
      +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
      +s = {S.Cf.dc{k, v, q, a, R, fs} : S.Cf}
      +t = Gh.rt(Gh.xa(A), k)
      stuck.at(ds, kf, s, fs, hf, 0n,
        no.ck(ds, kf2, S.kst(ds, s, kf), k, v, A, S.fw(fs), 0n, K.kr.refl(Nv.Book.code(ds), S.kst(ds, s, kf)), none.wp(v, R, q, a, S2.rwp.none(v, R, S2.df.f(ds, k, v, hd), hc, eb)),
          En.call(ds, k, v, q, a, R, kf2, S.fw(fs), hd, hr, S2.nl(R, v, S2.df.f(ds, k, v, hd), hc)), (0n, ({==}, {==}))),
        S3.st.lift(ds, fs, hf, t, S3.no.stk(ds, t, Cx.args.no([El.Arg{q, Gh.tm(a)}], ds, Gh.rt(Gh.xa(R), k), S2.rt.no(R, ds, k, v, hd, hR, hc, eb)))))

def dc(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hc: S.Few(S.rln(R), v), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.dc{k, v, q, a, R, fs}>:
  dc.go(S.isw(v, R), ds, kf, k, v, q, a, R, fs, hd, hr, hc, hf, {==})
