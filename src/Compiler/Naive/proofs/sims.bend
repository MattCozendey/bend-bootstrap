# Naive: calls of a def that run their arguments first
# ====================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./vals.bend as V
import ./ops.bend as O
import ./sigs.bend as Sg
import ./state.bend as S
import ./simk.bend as Sk
import ./sima.bend as Sa

# The arguments, the first one first
# ----------------------------------

def rais(R: Gh.G, ys: List<&2, Pd.AI>) -> List<&2, Pd.AI>:
  match R:
    case Gh.G.arg{q, a, b}:
      rais(b, Con{Pd.AI{False{}, q, a}, ys})
    case _:
      ys

def rais.tm(R: Gh.G, +ys: List<&2, Pd.AI>, -k: List<&2, Word(8n)>) -> {El.Term.spine(Pd.agx(rais(R, ys)), Bk.Term.Ref{k}) == El.Term.spine(Pd.agx(ys), Gh.rt(Gh.xa(R), k)) : Bk.Term}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      rais.tm(b, Con{Pd.AI{False{}, q, a}, ys}, k)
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

def rais.w(R: Gh.G, +ys: List<&2, Pd.AI>, +F: Nat) -> {S.wN(rais(R, ys), F) == Nat.add(S.lw(R), S.wN(ys, F)) : Nat}:
  match R:
    case Gh.G.arg{+q, +a, +b}:
      Equal.trans(Nat, S.wN(rais(b, Con{Pd.AI{False{}, q, a}, ys}), F), Nat.add(S.lw(b), 3n+S.wN(ys, F)), 3n+Nat.add(S.lw(b), S.wN(ys, F)), rais.w(b, Con{Pd.AI{False{}, q, a}, ys}, F), Sk.add3(S.lw(b), S.wN(ys, F)))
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

def rais.ok(R: Gh.G, +ys: List<&2, Pd.AI>, -ds: List<&2, Bk.Def>, h: Gh.wf(R, ds), hy: S.AOk(ys, False{}, ds)) -> S.AOk(rais(R, ys), False{}, ds):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      (ha, hw, hb) = h
      rais.ok(b, Con{Pd.AI{False{}, q, a}, ys}, ds, hb, ((ha, hw), hy))
    case Gh.G.lab{_}:
      hy
    case Gh.G.rfl{}:
      hy
    case Gh.G.opq{_}:
      hy
    case Gh.G.tup{_, _, _}:
      hy
    case Gh.G.bad{_}:
      hy
    case Gh.G.ref{_, _}:
      hy
    case Gh.G.fun{_, _}:
      hy
    case Gh.G.par{_, _, _, _, _}:
      hy
    case Gh.G.thk{_, _}:
      hy
    case Gh.G.nil{}:
      hy
    case Gh.G.con{_, _, _}:
      hy

def RC(-xs: List<&2, Pd.AI>) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Gh.G, x => Sigma<&2, &2, List<&2, Pd.AI>, zs => {xs == Con{Pd.AI{False{}, q, x}, zs} : List<&2, Pd.AI>}>>>

def rais.con(R: Gh.G, +q: Bk.Quan, +a: Gh.G, +ys: List<&2, Pd.AI>) -> RC(rais(R, Con{Pd.AI{False{}, q, a}, ys})):
  match R:
    case Gh.G.arg{+q2, +a2, +b}:
      rais.con(b, q2, a2, Con{Pd.AI{False{}, q, a}, ys})
    case Gh.G.lab{_}:
      (q, a, ys, {==})
    case Gh.G.rfl{}:
      (q, a, ys, {==})
    case Gh.G.opq{_}:
      (q, a, ys, {==})
    case Gh.G.tup{_, _, _}:
      (q, a, ys, {==})
    case Gh.G.bad{_}:
      (q, a, ys, {==})
    case Gh.G.ref{_, _}:
      (q, a, ys, {==})
    case Gh.G.fun{_, _}:
      (q, a, ys, {==})
    case Gh.G.par{_, _, _, _, _}:
      (q, a, ys, {==})
    case Gh.G.thk{_, _}:
      (q, a, ys, {==})
    case Gh.G.nil{}:
      (q, a, ys, {==})
    case Gh.G.con{_, _, _}:
      (q, a, ys, {==})

# the instructions of Spine.call give the list with the first one first
def sc(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, +kd: List<&2, Cd.Def>, +X0: Cd.Val, +X: Cd.Val, +l: Cd.Atom, +p: Cd.Atom, +ys: List<&2, Pd.AI>, +n: Nat, +ops: List<&2, Nv.Op>, he: O.Ex(ops, kd, X0, X), +hn: {V.len(X) == n : Nat},
  +hl: {Cd.Atom.val(kd, X, l) == Some{S.lst(sg, R)} : Maybe<&2, Cd.Val>}, +hp: {Cd.Atom.val(kd, X, p) == Some{Pd.plx(sg, ys)} : Maybe<&2, Cd.Val>}) ->
  O.Tr(kd, X0, X, Nv.Spine.ops(S.rln(R), l, p, n, ops), Pd.plx(sg, rais(R, ys))):
  match R:
    case Gh.G.arg{+q, +a, +b}:
      +va = Gh.val(sg, a)
      +lb = S.lst(sg, b)
      +P0 = Pd.plx(sg, ys)
      +f = N.fl(Cd.Quan.is_dead(q))
      +t1 = {Cd.Val.con{va, lb} : Cd.Val}
      +c1 = {Cd.Val.con{va, P0} : Cd.Val}
      +c2 = {Cd.Val.con{f, c1} : Cd.Val}
      +A1 = Cd.Val.snoc(X, f)
      +A2 = Cd.Val.snoc(A1, t1)
      +A3 = Cd.Val.snoc(A2, va)
      +A4 = Cd.Val.snoc(A3, lb)
      +A5 = Cd.Val.snoc(A4, c1)
      +A6 = Cd.Val.snoc(A5, c2)
      +n1 = {V.len.snoc2(X, f, n, hn) : {V.len(A1) == 1n+n : Nat}}
      +n2 = {V.len.snoc2(A1, t1, 1n+n, n1) : {V.len(A2) == 2n+n : Nat}}
      +n3 = {V.len.snoc2(A2, va, 2n+n, n2) : {V.len(A3) == 3n+n : Nat}}
      +n4 = {V.len.snoc2(A3, lb, 3n+n, n3) : {V.len(A4) == 4n+n : Nat}}
      +n5 = {V.len.snoc2(A4, c1, 4n+n, n4) : {V.len(A5) == 5n+n : Nat}}
      +n6 = {V.len.snoc2(A5, c2, 5n+n, n5) : {V.len(A6) == 6n+n : Nat}}
      +e1 = {V.at.new2(X, f, n, hn) : {Cd.Atom.val(kd, A1, Cd.Atom.loc{n}) == Some{f} : Maybe<&2, Cd.Val>}}
      +e2 = {V.at.new2(A1, t1, 1n+n, n1) : {Cd.Atom.val(kd, A2, Cd.Atom.loc{1n+n}) == Some{t1} : Maybe<&2, Cd.Val>}}
      +e3 = {V.at.new2(A2, va, 2n+n, n2) : {Cd.Atom.val(kd, A3, Cd.Atom.loc{2n+n}) == Some{va} : Maybe<&2, Cd.Val>}}
      +e4 = {V.at.new2(A3, lb, 3n+n, n3) : {Cd.Atom.val(kd, A4, Cd.Atom.loc{3n+n}) == Some{lb} : Maybe<&2, Cd.Val>}}
      +e5 = {V.at.new2(A4, c1, 4n+n, n4) : {Cd.Atom.val(kd, A5, Cd.Atom.loc{4n+n}) == Some{c1} : Maybe<&2, Cd.Val>}}
      +e6 = {V.at.new2(A5, c2, 5n+n, n5) : {Cd.Atom.val(kd, A6, Cd.Atom.loc{5n+n}) == Some{c2} : Maybe<&2, Cd.Val>}}
      +p1 = {V.atom.old(kd, X, p, f, P0, hp) : {Cd.Atom.val(kd, A1, p) == Some{P0} : Maybe<&2, Cd.Val>}}
      +p2 = {V.atom.old(kd, A1, p, t1, P0, p1) : {Cd.Atom.val(kd, A2, p) == Some{P0} : Maybe<&2, Cd.Val>}}
      +p3 = {V.atom.old(kd, A2, p, va, P0, p2) : {Cd.Atom.val(kd, A3, p) == Some{P0} : Maybe<&2, Cd.Val>}}
      +p4 = {V.atom.old(kd, A3, p, lb, P0, p3) : {Cd.Atom.val(kd, A4, p) == Some{P0} : Maybe<&2, Cd.Val>}}
      +v4 = {V.atom.old(kd, A3, Cd.Atom.loc{2n+n}, lb, va, e3) : {Cd.Atom.val(kd, A4, Cd.Atom.loc{2n+n}) == Some{va} : Maybe<&2, Cd.Val>}}
      +f2 = {V.atom.old(kd, A1, Cd.Atom.loc{n}, t1, f, e1) : {Cd.Atom.val(kd, A2, Cd.Atom.loc{n}) == Some{f} : Maybe<&2, Cd.Val>}}
      +f3 = {V.atom.old(kd, A2, Cd.Atom.loc{n}, va, f, f2) : {Cd.Atom.val(kd, A3, Cd.Atom.loc{n}) == Some{f} : Maybe<&2, Cd.Val>}}
      +f4 = {V.atom.old(kd, A3, Cd.Atom.loc{n}, lb, f, f3) : {Cd.Atom.val(kd, A4, Cd.Atom.loc{n}) == Some{f} : Maybe<&2, Cd.Val>}}
      +f5 = {V.atom.old(kd, A4, Cd.Atom.loc{n}, c1, f, f4) : {Cd.Atom.val(kd, A5, Cd.Atom.loc{n}) == Some{f} : Maybe<&2, Cd.Val>}}
      +b5 = {V.atom.old(kd, A4, Cd.Atom.loc{3n+n}, c1, lb, e4) : {Cd.Atom.val(kd, A5, Cd.Atom.loc{3n+n}) == Some{lb} : Maybe<&2, Cd.Val>}}
      +b6 = {V.atom.old(kd, A5, Cd.Atom.loc{3n+n}, c2, lb, b5) : {Cd.Atom.val(kd, A6, Cd.Atom.loc{3n+n}) == Some{lb} : Maybe<&2, Cd.Val>}}
      +o1 = {Con{Nv.Op.open{l}, ops} : List<&2, Nv.Op>}
      +o2 = {Con{Nv.Op.open{Cd.Atom.loc{1n+n}}, o1} : List<&2, Nv.Op>}
      +o3 = {Con{Nv.Op.con{Cd.Atom.loc{2n+n}, p}, o2} : List<&2, Nv.Op>}
      +o4 = {Con{Nv.Op.con{Cd.Atom.loc{n}, Cd.Atom.loc{4n+n}}, o3} : List<&2, Nv.Op>}
      +o = Nv.Spine.ops(S.rln(b), Cd.Atom.loc{3n+n}, Cd.Atom.loc{5n+n}, 6n+n, o4)
      +r = Pd.plx(sg, rais(b, Con{Pd.AI{False{}, q, a}, ys}))
      O.tr.ext2(kd, X0, X, f, t1, o, r, O.tr.ext2(kd, X0, A2, va, lb, o, r, O.tr.ext2(kd, X0, A4, c1, c2, o, r,
        sc(b, sg, kd, X0, A6, Cd.Atom.loc{3n+n}, Cd.Atom.loc{5n+n}, Con{Pd.AI{False{}, q, a}, ys}, 6n+n, o4,
          (A5, (A4, (A2, (X, he, (f, t1, hl, {==})), (va, lb, e2, {==})), (va, P0, v4, p4, {==})), (f, c1, f5, e5, {==})), n6, b6, e6))))
    case Gh.G.lab{_}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.rfl{}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.opq{_}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.tup{_, _, _}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.bad{_}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.ref{_, _}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.fun{_, _}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.par{_, _, _, _, _}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.thk{_, _}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.nil{}:
      (X, he, V.ext.refl(X), hp, hn)
    case Gh.G.con{_, _, _}:
      (X, he, V.ext.refl(X), hp, hn)

def glo.ap(+kd: List<&2, Cd.Def>, +Y: Cd.Val, +k: List<&2, Word(8n)>, -a: Cd.Atom, -g: Cd.Val, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, eg: {Cd.Val.glo(Cd.Def.find(kd, k, 0n)) == Some{g} : Maybe<&2, Cd.Val>}, ha: {Cd.Atom.val(kd, Y, a) == Some{xs} : Maybe<&2, Cd.Val>}) ->
  {Cd.State.run(1n, kd, N.St(Cd.Code.apply{False{}, Cd.Atom.glo{k}, a}, Y, kf)) == Cd.Step.apply(False{}, g, xs, kf) : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(kd, k, 0n)), Some{g}, eg) : {Cd.Step.with2(_, Cd.Atom.val(kd, Y, a), z => w => Cd.Step.apply(False{}, z, w, kf)) == Cd.Step.apply(False{}, g, xs, kf) : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, Y, a), Some{xs}, ha) : {Cd.Step.with2(Some{g}, _, z => w => Cd.Step.apply(False{}, z, w, kf)) == Cd.Step.apply(False{}, g, xs, kf) : Cd.Step}
  {==}

def sc.end(o: Nv.Ops, +kd: List<&2, Cd.Def>, +X: Cd.Val, +k: List<&2, Word(8n)>, +g: Cd.Val, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, eg: {Cd.Val.glo(Cd.Def.find(kd, k, 0n)) == Some{g} : Maybe<&2, Cd.Val>}, h: O.Tr(kd, X, X, o, xs)) ->
  K.KR1(kd, N.St(Nv.Spine.call.of(o, k), X, kf), Cd.Step.apply(False{}, g, xs, kf)):
  match o:
    case Nv.Ops{+ops, +a, +n}:
      (+Y, he, hx, ha, hn) = h
      +c = {Cd.Code.apply{False{}, Cd.Atom.glo{k}, a} : Cd.Code}
      K.kr.trans2(kd, N.St(Nv.Ops.code(ops, c), X, kf), N.St(c, Y, kf), Cd.Step.apply(False{}, g, xs, kf), O.ex.run(ops, kd, X, Y, c, kf, he), (0n, glo.ap(kd, Y, k, a, g, xs, kf, eg, ha)))

# the machine calls k with the arguments
def sc.k(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v), +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +n: Nat, +kf: List<&2, Cd.Frame>, e: {S.rln(R) == n : Nat}) ->
  K.KR1(Nv.Book.code(ds), Cd.Step.ret(N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), a), S.lst(Nv.Sigs.of(ds), R)), Con{Cd.Frame{Nv.Spine.call(1n+n, k), Cd.Val.nil{}}, kf}), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Pd.plx(Nv.Sigs.of(ds), rais(Gh.G.arg{q, a, R}, Nil{})), kf)):
  (hb, ht) = hd
  +L0 = N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), a), S.lst(Nv.Sigs.of(ds), R))
  +X = {Cd.Val.con{L0, Cd.Val.nil{}} : Cd.Val}
  %e : K.KR1(Nv.Book.code(ds), Cd.Step.ret(L0, Con{Cd.Frame{Nv.Spine.call(1n+_, k), Cd.Val.nil{}}, kf}), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Pd.plx(Nv.Sigs.of(ds), rais(Gh.G.arg{q, a, R}, Nil{})), kf))
  sc.end(Nv.Spine.ops(1n+S.rln(R), Nv.Atom.e(), Cd.Atom.nil{}, 1n, Nil{}), Nv.Book.code(ds), X, k, Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v}), Pd.plx(Nv.Sigs.of(ds), rais(Gh.G.arg{q, a, R}, Nil{})), kf, Sg.glo.val(ds, k, v, hb, ht),
    sc(Gh.G.arg{q, a, R}, Nv.Sigs.of(ds), Nv.Book.code(ds), X, X, Nv.Atom.e(), Cd.Atom.nil{}, Nil{}, 1n, Nil{}, {==}, {==}, {==}, {==}))

# All arguments have run
# ----------------------

def cnt.end(+R: Gh.G, -n: Nat, -v: Bk.Term, h: S.CntOk(S.rln(R), Nil{}, n, v)) -> {S.rln(R) == n : Nat}:
  (e, _) = h
  Equal.trans(Nat, S.rln(R), Nat.add(S.rln(R), 0n), n, Equal.sym(Nat, Nat.add(S.rln(R), 0n), S.rln(R), K.add_zero(S.rln(R))), e)

def sp.end.go(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +es: Gh.G, +n: Nat, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wf(Gh.G.arg{q, a, R}, ds), +hf: S.FsOk(fs, ds), e: {S.rln(R) == n : Nat},
  c: RC(rais(Gh.G.arg{q, a, R}, Nil{}))) -> S.Res<ds, kf, S.Cf.sp{k, v, q, a, R, Nil{}, es, n, fs}>:
  (+q1, +x1, +xs, +ec) = c
  +R0 = {Gh.G.arg{q, a, R} : Gh.G}
  +ys = {Con{Pd.AI{False{}, q1, x1}, xs} : List<&2, Pd.AI>}
  +s = {S.Cf.sp{k, v, q, a, R, Nil{}, es, n, fs} : S.Cf}
  +g = {Gh.G.ref{k, v} : Gh.G}
  Sa.ap(False{}, q1, ds, kf, s, fs, {==}, hf, g, {==}, hd, x1, xs,
    (%ec : S.AOk(_, False{}, ds); rais.ok(R0, Nil{}, ds, hr, {==}) : S.AOk(ys, False{}, ds)),
    (%ec : K.KR1(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), s, kf), Cd.Step.apply(False{}, Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), _), S.kfs(Nv.Sigs.of(ds), fs, kf))); sc.k(ds, k, v, hd, q, a, R, n, S.kfs(Nv.Sigs.of(ds), fs, kf), e) : Sa.PA(ds, kf, s, g, False{}, q1, x1, xs, fs)),
    {==},
    Equal.cong(Bk.Term, Bk.Term, z => Cx.plugs(S.cx(fs), z), El.Term.spine(Pd.agx(ys), Bk.Term.Ref{k}), Gh.rt(Gh.xa(R0), k),
      (%ec : {El.Term.spine(Pd.agx(_), Bk.Term.Ref{k}) == Gh.rt(Gh.xa(R0), k) : Bk.Term}; rais.tm(R0, Nil{}, k) : {El.Term.spine(Pd.agx(ys), Bk.Term.Ref{k}) == Gh.rt(Gh.xa(R0), k) : Bk.Term})),
    (%ec : {S.mw(s) == S.wN(_, S.fw(fs)) : Nat}; Equal.sym(Nat, S.wN(rais(R0, Nil{}), S.fw(fs)), S.mw(s), rais.w(R0, Nil{}, S.fw(fs))) : {S.mw(s) == S.wN(ys, S.fw(fs)) : Nat}))
