# Naive: the arguments of a call, one after another
# =================================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
import ./pick.bend as P
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./ctx.bend as Cx
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./state.bend as S
import ./state2.bend as S2
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./state3.bend as S3
import ./simk.bend as Sk
import ./sims.bend as Ss

def add2(+e: Nat, +c: Nat) -> {Nat.add(e, 2n+c) == 2n+Nat.add(e, c) : Nat}:
  Equal.trans(Nat, Nat.add(e, 2n+c), 1n+Nat.add(e, 1n+c), 2n+Nat.add(e, c), K.add_succ(e, 1n+c), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(e, 1n+c), 1n+Nat.add(e, c), K.add_succ(e, c)))

def add4(+e: Nat, +c: Nat) -> {Nat.add(e, 4n+c) == 4n+Nat.add(e, c) : Nat}:
  Equal.trans(Nat, Nat.add(e, 4n+c), 2n+Nat.add(e, 2n+c), 4n+Nat.add(e, c), add2(e, 2n+c), Equal.cong(Nat, Nat, n => 2n+n, Nat.add(e, 2n+c), 2n+Nat.add(e, c), add2(e, c)))

def cnt.s(+R: Gh.G, +r: List<&2, S.SI>, +v: Bk.Term, h: S.Few(Nat.add(S.rln(R), 1n+S.sln(r)), v)) -> S.Few(1n+Nat.add(S.rln(R), S.sln(r)), v):
  %K.add_succ(S.rln(R), S.sln(r)) : S.Few(_, v)
  h

# The next argument
# -----------------

def sp.w1(+l: Nat, +x: Bk.Term, +ws: List<&2, Nat>, +b: Nat) -> {3n+Nat.add(l, 2n+Wt.uw(x, ws, 3n+b)) == 1n+Wt.uw(x, ws, 4n+Nat.add(l, 3n+b)) : Nat}:
  Equal.trans(Nat, 3n+Nat.add(l, 2n+Wt.uw(x, ws, 3n+b)), 5n+Nat.add(l, Wt.uw(x, ws, 3n+b)), 1n+Wt.uw(x, ws, 4n+Nat.add(l, 3n+b)),
    Equal.cong(Nat, Nat, n => 3n+n, Nat.add(l, 2n+Wt.uw(x, ws, 3n+b)), 2n+Nat.add(l, Wt.uw(x, ws, 3n+b)), add2(l, Wt.uw(x, ws, 3n+b))),
    Equal.cong(Nat, Nat, n => 1n+n, 4n+Nat.add(l, Wt.uw(x, ws, 3n+b)), Wt.uw(x, ws, 4n+Nat.add(l, 3n+b)), Equal.sym(Nat, Wt.uw(x, ws, 4n+Nat.add(l, 3n+b)), 4n+Nat.add(l, Wt.uw(x, ws, 3n+b)), Wt.uw.add(4n+l, x, ws, 3n+b))))

def sp.dead(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, +x2: Bk.Term, +r: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hc: S.CntOk(S.rln(R), Con{S.SI{Bk.Quan.Q0{}, x2}, r}, v)) -> S.Res<ds, kf, S.Cf.sp{k, v, q, a, R, Con{S.SI{Bk.Quan.Q0{}, x2}, r}, es, fs}>:
  +g = Rw.RAW(ds, x2, es)
  +c1 = {cnt.s(R, r, v, hc) : S.CntOk(1n+S.rln(R), r, v)}
  +R1 = {Gh.G.arg{q, a, R} : Gh.G}
  +s = {S.Cf.sp{k, v, q, a, R, Con{S.SI{Bk.Quan.Q0{}, x2}, r}, es, fs} : S.Cf}
  +s2 = {S.Cf.sp{k, v, Bk.Quan.Q0{}, g, R1, r, es, fs} : S.Cf}
  +K1 = S.spf(Nv.Sigs.of(ds), r, es, k, Con{True{}, S.dl(R1)}, S.kfs(Nv.Sigs.of(ds), fs, kf))
  +F1 = {Con{Cd.Frame{Nv.Spine.next(), P.en1(S.lst(Nv.Sigs.of(ds), R1))}, K1} : List<&2, Cd.Frame>}
  +ts = S.agS(r, Gh.te(es))
  +h0 = Gh.rt(Gh.xa(R1), k)
  +x0 = El.Term.subst(x2, Gh.te(es), 0n)
  +b = S.spw(r, Wt.gws(es), S.fw(fs))
  +l2 = {Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), S.lst(Nv.Sigs.of(ds), R1)} : Cd.Val}
  +tt = {Bk.Term.App{Bk.Quan.Q0{}, h0, x0} : Bk.Term}
  +dd = {Con{True{}, S.dl(R1)} : List<&2, Bool>}
  +B = S.Bo(S.tms(s), kf)
  +sg = Nv.Sigs.of(ds)
  +kd = Nv.Book.code(ds)
  +W = Wd.w(S.lst(sg, R1))
  S3.go.x(ds, kf, s, s2, {==}, (hd, ({==}, Rw.raw.wf(x2, ds, es, hs), hr), hs, hf, cnt.s(R, r, v, hc)),
    Pk.kb.pre(kd, S.kst(ds, s, kf), Rk.RS(ds, x2, es, F1), S.kst(ds, s2, kf), B, (2n, {==}),
      Pk.kb.trans(kd, Rk.RS(ds, x2, es, F1), Cd.Step.ret(Gh.val(sg, g), F1), S.kst(ds, s2, kf), B,
        Pk.kb.mono(kd, Rk.RS(ds, x2, es, F1), Cd.Step.ret(Gh.val(sg, g), F1), Rk.RB(x2, es, F1), B, Bd.sp.raw(fs, ds, kf, r, es, k, dd, Sz.sz(x0), Wd.ew(P.en1(S.lst(sg, R1))), tt, hf, hs, Li.lin([W, Sz.sz(x0), Sz.sz(h0)], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.k{5n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}}}, Li.Ex.k{4n}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, {==}, (Bd.lst.b(R1, sg, k, Wd.args(R1, ds, sg, hr)), {==}))), Rk.raw.k(x2, ds, es, F1, hs)),
        (K.rw(l2, K1), (1n, {==}), Bd.sp.end(fs, ds, kf, r, es, k, dd, Wd.w(l2), tt, hf, hs, (%Rw.raw.tm(x2, ds, es) : Li.Le(Nat.add(Nat.mul(2n, Wd.w(l2)), 4n), Nat.mul(5n, 1n+Nat.add(Sz.sz(h0), Sz.sz(_))));
            Bd.lst.end(Bk.Quan.Q0{}, g, R1, ds, k, (Wd.val(g, ds, sg, Rw.raw.wf(x2, ds, es, hs)), Wd.args(R1, ds, sg, hr))) : Li.Le(Nat.add(Nat.mul(2n, Wd.w(l2)), 4n), Nat.mul(5n, Sz.sz(tt)))))))),
    S3.rv.lift(ds, fs, hf, El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, h0, x0}), S.mw(s), El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, h0, Gh.tm(g)}), S.mw(s2),
      Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => El.Term.spine(ts, Bk.Term.App{Bk.Quan.Q0{}, h0, z}), x0, Gh.tm(g), Equal.sym(Bk.Term, Gh.tm(g), x0, Rw.raw.tm(x2, ds, es))), 0n,
        Equal.cong(Nat, Nat, n1 => 3n+n1, Nat.add(S.lw(R), 4n+b), 4n+Nat.add(S.lw(R), b), add4(S.lw(R), b))}), {==}, S.Mid.raw{S.Raws.of{x2, es, S.Fr.sl{k, v, R1, Bk.Quan.Q0{}, r, es}, fs, hs, (hd, (hr, (hs, c1))), hf, Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x2, es, F1), (2n, {==}))}})

def sp.next(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, q2: Bk.Quan, +x2: Bk.Term, +r: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hc: S.CntOk(S.rln(R), Con{S.SI{q2, x2}, r}, v)) -> S.Res<ds, kf, S.Cf.sp{k, v, q, a, R, Con{S.SI{q2, x2}, r}, es, fs}>:
  match q2:
    case Bk.Quan.Q0{}:
      sp.dead(ds, kf, k, v, q, a, R, x2, r, es, fs, hd, hr, hs, hf, hc)
    case Bk.Quan.Q1{}:
      +R1 = {Gh.G.arg{q, a, R} : Gh.G}
      +c1 = {cnt.s(R, r, v, hc) : S.CntOk(S.rln(R1), r, v)}
      +b = S.spw(r, Wt.gws(es), S.fw(fs))
      S.Res.go{S.Cf.ev{x2, es, Con{S.Fr.sl{k, v, R1, Bk.Quan.Q1{}, r, es}, fs}}, {==}, (hs, ({==}, hd, hr, hs, c1), hf), 0n, Bd.bz(ds, S.Cf.sp{k, v, q, a, R, Con{S.SI{q2, x2}, r}, es, fs}, S.Cf.ev{x2, es, Con{S.Fr.sl{k, v, R1, Bk.Quan.Q1{}, r, es}, fs}}, kf), (1n, {==}),
        S3.rv.push(ds, fs, hf, k, v, R1, hd, hr, S2.cnt.few(S.rln(R1), r, v, c1), Con{El.Arg{Bk.Quan.Q1{}, El.Term.subst(x2, Gh.te(es), 0n)}, S.agS(r, Gh.te(es))},
          3n+Nat.add(S.lw(R), 2n+Wt.uw(x2, Wt.gws(es), 3n+b)), Wt.uw(x2, Wt.gws(es), 4n+Nat.add(S.lw(R), 3n+b)), 0n, sp.w1(S.lw(R), x2, Wt.gws(es), b)), {==}, S.Mid.goes{(1n, ({==}, {==}))}}
    case Bk.Quan.Q2{}:
      +R1 = {Gh.G.arg{q, a, R} : Gh.G}
      +c1 = {cnt.s(R, r, v, hc) : S.CntOk(S.rln(R1), r, v)}
      +b = S.spw(r, Wt.gws(es), S.fw(fs))
      S.Res.go{S.Cf.ev{x2, es, Con{S.Fr.sl{k, v, R1, Bk.Quan.Q2{}, r, es}, fs}}, {==}, (hs, ({==}, hd, hr, hs, c1), hf), 0n, Bd.bz(ds, S.Cf.sp{k, v, q, a, R, Con{S.SI{q2, x2}, r}, es, fs}, S.Cf.ev{x2, es, Con{S.Fr.sl{k, v, R1, Bk.Quan.Q2{}, r, es}, fs}}, kf), (1n, {==}),
        S3.rv.push(ds, fs, hf, k, v, R1, hd, hr, S2.cnt.few(S.rln(R1), r, v, c1), Con{El.Arg{Bk.Quan.Q2{}, El.Term.subst(x2, Gh.te(es), 0n)}, S.agS(r, Gh.te(es))},
          3n+Nat.add(S.lw(R), 2n+Wt.uw(x2, Wt.gws(es), 3n+b)), Wt.uw(x2, Wt.gws(es), 4n+Nat.add(S.lw(R), 3n+b)), 0n, sp.w1(S.lw(R), x2, Wt.gws(es), b)), {==}, S.Mid.goes{(1n, ({==}, {==}))}}

# the arguments R and then a are values
def sp(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +k: List<&2, Word(8n)>, +v: Bk.Term, +q: Bk.Quan, +a: Gh.G, +R: Gh.G, rest: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(Gh.G.arg{q, a, R}, ds), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hc: S.CntOk(S.rln(R), rest, v)) ->
  S.Res<ds, kf, S.Cf.sp{k, v, q, a, R, rest, es, fs}>:
  match rest:
    case Nil{}:
      Ss.sp.end.go(S.isw(v, R), ds, kf, k, v, q, a, R, es, fs, hd, hr, hf, S2.cnt.few(S.rln(R), Nil{}, v, hc), {==})
    case Con{S.SI{+q2, +x2}, +r}:
      sp.next(ds, kf, k, v, q, a, R, q2, x2, r, es, fs, hd, hr, hs, hf, hc)

def sl.k(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, +g: Cd.Val, +K2: List<&2, Cd.Frame>) -> K.KE(kd, Cd.Step.ret(g, Con{S.kf.slot(R, sg), K2}), Cd.Step.ret(Cd.Val.con{g, S.lst(sg, R)}, K2), K.rw(Cd.Val.con{g, S.lst(sg, R)}, K2)):
  match R:
    case Gh.G.lab{_}:
      (1n, {==})
    case Gh.G.rfl{}:
      (1n, {==})
    case Gh.G.opq{_}:
      (1n, {==})
    case Gh.G.tup{_, _, _}:
      (1n, {==})
    case Gh.G.bad{_}:
      (1n, {==})
    case Gh.G.ref{_, _}:
      (1n, {==})
    case Gh.G.fun{_, _}:
      (1n, {==})
    case Gh.G.par{_, _, _, _, _}:
      (1n, {==})
    case Gh.G.thk{_, _}:
      (1n, {==})
    case Gh.G.nil{}:
      (1n, {==})
    case Gh.G.con{_, _, _}:
      (1n, {==})
    case Gh.G.arg{_, _, _}:
      (1n, {==})

def sl.l(R: Gh.G, +sg: Nm.Trie<Nv.Sig>, -kd: List<&2, Cd.Def>, +g: Cd.Val, +K2: List<&2, Cd.Frame>) -> Ca.Last(kd, Cd.Step.ret(g, Con{S.kf.slot(R, sg), K2}), Cd.Step.ret(Cd.Val.con{g, S.lst(sg, R)}, K2), K2):
  match R:
    case Gh.G.lab{_}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.rfl{}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.opq{_}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.tup{_, _, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.bad{_}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.ref{_, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.fun{_, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.par{_, _, _, _, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.thk{_, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.nil{}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.con{_, _, _}:
      (1n, ({==}, ({==}, {==})))
    case Gh.G.arg{_, _, _}:
      (1n, ({==}, ({==}, {==})))

def r.sl(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +k: List<&2, Word(8n)>, +v: Bk.Term, +R: Gh.G, +q: Bk.Quan, +rest: List<&2, S.SI>, +es: Gh.G, +hd: S.DefOk(ds, k, v), +hr: Gh.wa(R, ds), +hs: Gh.we(es, ds), +hc: S.CntOk(S.rln(R), rest, v)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.sl{k, v, R, q, rest, es}, fs}}>:
  +b = S.spw(rest, Wt.gws(es), S.fw(fs))
  +K2 = S.spf(Nv.Sigs.of(ds), rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, kf))
  S.Res.go{S.Cf.sp{k, v, q, g, R, rest, es, fs}, {==}, (hd, (Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw, hr), hs, hf, hc), K.rw(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), S.lst(Nv.Sigs.of(ds), R)}, K2), Bd.bl(K.rw(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), S.lst(Nv.Sigs.of(ds), R)}, K2), ds, S.Cf.ret{g, Con{S.Fr.sl{k, v, R, q, rest, es}, fs}}, S.Cf.sp{k, v, q, g, R, rest, es, fs}, kf, Bd.sp.end(fs, ds, kf, rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, Wd.w(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), S.lst(Nv.Sigs.of(ds), R)}), Bk.Term.App{q, Gh.rt(Gh.xa(R), k), Gh.tm(g)}, hf, hs, Bd.lst.end(q, g, R, ds, k, (Wd.val(g, ds, Nv.Sigs.of(ds), hw), Wd.args(R, ds, Nv.Sigs.of(ds), hr))))), sl.k(R, Nv.Sigs.of(ds), Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), g), K2),
    S3.rv.pop(ds, fs, hf, k, v, R, hd, hr, S2.cnt.few(S.rln(R), rest, v, hc), Con{El.Arg{q, Gh.tm(g)}, S.agS(rest, Gh.te(es))}, 1n+Nat.add(S.lw(R), 3n+b), 3n+Nat.add(S.lw(R), b), 0n,
      Equal.cong(Nat, Nat, n1 => 1n+n1, Nat.add(S.lw(R), 3n+b), 3n+Nat.add(S.lw(R), b), Sk.add3(S.lw(R), b))), {==}, S.Mid.last{K2, S.Lf.sp{k, v, Cd.Quan.is_dead(q), S.dl(R), rest, es, fs, hd, hs, hf, (%Equal.sym(Nat, S.bln(S.dl(R)), S.rln(R), S.dl.bln(R)) : S.CntOk(_, rest, v); hc), {==}}, sl.l(R, Nv.Sigs.of(ds), Nv.Book.code(ds), Gh.val(Nv.Sigs.of(ds), g), K2)}}

# Raw pairs, and variables without a binder
# -----------------------------------------

def tp.wa(+x: Nat, +y: Nat, +F: Nat) -> {Nat.add(3n+Nat.add(x, y), F) == 1n+Nat.add(x, 2n+Nat.add(y, F)) : Nat}:
  Equal.cong(Nat, Nat, n => 1n+n, 2n+Nat.add(Nat.add(x, y), F), Nat.add(x, 2n+Nat.add(y, F)), Equal.trans(Nat, 2n+Nat.add(Nat.add(x, y), F), 2n+Nat.add(x, Nat.add(y, F)), Nat.add(x, 2n+Nat.add(y, F)),
    Equal.cong(Nat, Nat, n => 2n+n, Nat.add(Nat.add(x, y), F), Nat.add(x, Nat.add(y, F)), Cx.add_assoc(x, y, F)), Equal.sym(Nat, Nat.add(x, 2n+Nat.add(y, F)), 2n+Nat.add(x, Nat.add(y, F)), add2(x, Nat.add(y, F)))))

def tp.wb(+x: Nat, +y: Nat, +F: Nat) -> {Nat.add(3n+Nat.add(x, y), F) == 1n+Nat.add(1n+x, Nat.add(y, 1n+F)) : Nat}:
  Equal.cong(Nat, Nat, n => 2n+n, 1n+Nat.add(Nat.add(x, y), F), Nat.add(x, Nat.add(y, 1n+F)), Equal.trans(Nat, 1n+Nat.add(Nat.add(x, y), F), 1n+Nat.add(x, Nat.add(y, F)), Nat.add(x, Nat.add(y, 1n+F)),
    Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(x, y), F), Nat.add(x, Nat.add(y, F)), Cx.add_assoc(x, y, F)),
    Equal.trans(Nat, 1n+Nat.add(x, Nat.add(y, F)), Nat.add(x, 1n+Nat.add(y, F)), Nat.add(x, Nat.add(y, 1n+F)), Equal.sym(Nat, Nat.add(x, 1n+Nat.add(y, F)), 1n+Nat.add(x, Nat.add(y, F)), K.add_succ(x, Nat.add(y, F))),
      Equal.cong(Nat, Nat, n => Nat.add(x, n), 1n+Nat.add(y, F), Nat.add(y, 1n+F), Equal.sym(Nat, Nat.add(y, 1n+F), 1n+Nat.add(y, F), K.add_succ(y, F))))))

def tp(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, q: Bk.Quan, +a: Gh.G, +b: Gh.G, +fs: List<&2, S.Fr>, +ha: Gh.wf(a, ds), +hb: Gh.wf(b, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.tp{q, a, b, fs}>:
  match q:
    case Bk.Quan.Q0{}:
      S3.go.raw(ds, kf, S.Cf.tp{Bk.Quan.Q0{}, a, b, fs}, b, Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, {==}, hb, (({==}, ha), hf), K.rw(Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, kf)), Bd.ret(Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, ds, kf, Gh.val(Nv.Sigs.of(ds), b), Gh.tm(b), (({==}, ha), hf), Wd.val(b, ds, Nv.Sigs.of(ds), hb)), (0n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{Bk.Quan.Q0{}, Gh.tm(a), Gh.tm(b)}, Nat.add(3n+Nat.add(Wt.gw(a), Wt.gw(b)), S.fw(fs)), Bk.Term.Tup{Bk.Quan.Q0{}, Gh.tm(a), Gh.tm(b)}, Nat.add(Wt.gw(b), 1n+S.fw(fs)),
          Cx.Pg.same{{==}, 1n+Wt.gw(a), tp.wb(Wt.gw(a), Wt.gw(b), S.fw(fs))}), S.mid.fr(ds, kf, S.kst(ds, S.Cf.tp{Bk.Quan.Q0{}, a, b, fs}, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, kf)), Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, (({==}, ha), hf), (0n, ({==}, ({==}, {==})))))
    case Bk.Quan.Q1{}:
      S3.go.raw(ds, kf, S.Cf.tp{Bk.Quan.Q1{}, a, b, fs}, a, Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, {==}, ha, (({==}, hb), hf), K.rw(Gh.val(Nv.Sigs.of(ds), a), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, kf)), Bd.ret(Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, ds, kf, Gh.val(Nv.Sigs.of(ds), a), Gh.tm(a), (({==}, hb), hf), Wd.val(a, ds, Nv.Sigs.of(ds), ha)), (0n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{Bk.Quan.Q1{}, Gh.tm(a), Gh.tm(b)}, Nat.add(3n+Nat.add(Wt.gw(a), Wt.gw(b)), S.fw(fs)), Bk.Term.Tup{Bk.Quan.Q1{}, Gh.tm(a), Gh.tm(b)}, Nat.add(Wt.gw(a), 2n+Nat.add(Wt.gw(b), S.fw(fs))),
          Cx.Pg.same{{==}, 0n, tp.wa(Wt.gw(a), Wt.gw(b), S.fw(fs))}), S.mid.fr(ds, kf, S.kst(ds, S.Cf.tp{Bk.Quan.Q1{}, a, b, fs}, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), a), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, kf)), Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, (({==}, hb), hf), (0n, ({==}, ({==}, {==})))))
    case Bk.Quan.Q2{}:
      S3.go.raw(ds, kf, S.Cf.tp{Bk.Quan.Q2{}, a, b, fs}, a, Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, {==}, ha, (({==}, hb), hf), K.rw(Gh.val(Nv.Sigs.of(ds), a), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, kf)), Bd.ret(Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, ds, kf, Gh.val(Nv.Sigs.of(ds), a), Gh.tm(a), (({==}, hb), hf), Wd.val(a, ds, Nv.Sigs.of(ds), ha)), (0n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.Tup{Bk.Quan.Q2{}, Gh.tm(a), Gh.tm(b)}, Nat.add(3n+Nat.add(Wt.gw(a), Wt.gw(b)), S.fw(fs)), Bk.Term.Tup{Bk.Quan.Q2{}, Gh.tm(a), Gh.tm(b)}, Nat.add(Wt.gw(a), 2n+Nat.add(Wt.gw(b), S.fw(fs))),
          Cx.Pg.same{{==}, 0n, tp.wa(Wt.gw(a), Wt.gw(b), S.fw(fs))}), S.mid.fr(ds, kf, S.kst(ds, S.Cf.tp{Bk.Quan.Q2{}, a, b, fs}, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), a), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, kf)), Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, (({==}, hb), hf), (0n, ({==}, ({==}, {==})))))

def bd(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +i: Nat, +fs: List<&2, S.Fr>, +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.bd{i, fs}>:
  S.res.stuck(ds, kf, S.Cf.bd{i, fs}, fs, hf, (1n, ({==}, {==})), S3.st.lift(ds, fs, hf, Bk.Term.Var{i}, S3.no.stk(ds, Bk.Term.Var{i}, ({==}, {==}))))
