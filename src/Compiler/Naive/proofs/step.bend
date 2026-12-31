# Naive: every state goes on, is stuck, or is a value
# ===================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./nodes.bend as N
import ../../../Shared/proofs/bools.bend as Bo
import ./ghost.bend as Gh
import ./mask.bend as Mk
import ./raw.bend as Rw
import ./state.bend as S
import ./sima.bend as Sa
import ./simr2.bend as Sr2
import ./sime.bend as Se
import ./simf.bend as Sf
import ./simh.bend as Sh
import ./simsa.bend as Sz
import ./simr.bend as Sr
import ./simc.bend as Sc
import ./sims.bend as Ss
import ./simq.bend as Sq

# the term u runs
def ev(u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  match u:
    case Bk.Term.Var{+i}:
      Se.ev.var(List.get(&2, Bool, Gh.tns(es), i), i, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Ref{+k}:
      Se.ev.ref(Gh.bod(El.Book.get(ds, k)), k, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Ann{+x, +T}:
      Sf.ev.ann(x, T, ds, kf, es, fs, hs, hf, ev(x, ds, kf, es, fs, hs, hf))
    case Bk.Term.Let{Bk.Quan.Q0{}, +v, +f}:
      +g = Rw.RAW(ds, v, es)
      Sf.ev.let0(Nv.Mask.head(N.ms(S.xo(Nv.Sigs.of(ds), f, Gh.G.con{True{}, g, es}))), v, f, ds, kf, es, fs, hs, hf, {==}, ev(f, ds, kf, Gh.G.con{True{}, g, es}, fs, ({==}, Rw.raw.wf(v, ds, es, hs), hs), hf))
    case Bk.Term.Let{Bk.Quan.Q1{}, +v, +f}:
      Sf.ev.let(Bk.Quan.Q1{}, v, f, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Let{Bk.Quan.Q2{}, +v, +f}:
      Sf.ev.let(Bk.Quan.Q2{}, v, f, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Min{+a, +b}:
      Sf.ev.min(a, b, ds, kf, es, fs, hs, hf)
    case Bk.Term.Rwt{+a, +P0, +b}:
      Sf.ev.rwt(a, P0, b, ds, kf, es, fs, hs, hf)
    case Bk.Term.Tup{+q, +a, +b}:
      Sf.ev.tup(q, a, b, ds, kf, es, fs, hs, hf)
    case Bk.Term.App{+q, +f, +x}:
      Sh.ev.app(q, f, x, ds, kf, es, fs, hs, hf, Mk.cv(El.Term.takes(El.Term.head(f)), Cd.Quan.is_dead(q), x, Gh.tns(es)))
    case Bk.Term.Lam{+q, +b}:
      Sf.ev.node(Bk.Term.Lam{q, b}, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Prj{+h}:
      Sf.ev.node(Bk.Term.Prj{h}, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Mat{+k, +a, +b}:
      Sf.ev.node(Bk.Term.Mat{k, a, b}, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Efq{}:
      Sf.ev.node(Bk.Term.Efq{}, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Lab{+k}:
      Sf.ev.val(Bk.Term.Lab{k}, ds, kf, es, fs, hs, hf, Gh.G.lab{k}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.Rfl{}:
      Sf.ev.val(Bk.Term.Rfl{}, ds, kf, es, fs, hs, hf, Gh.G.rfl{}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.Typ{+q}:
      Sf.ev.val(Bk.Term.Typ{q}, ds, kf, es, fs, hs, hf, Gh.G.opq{El.Term.subst(Bk.Term.Typ{q}, Gh.te(es), 0n)}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.All{+q, +A, +B}:
      Sf.ev.val(Bk.Term.All{q, A, B}, ds, kf, es, fs, hs, hf, Gh.G.opq{El.Term.subst(Bk.Term.All{q, A, B}, Gh.te(es), 0n)}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.Sig{+q, +A, +B}:
      Sf.ev.val(Bk.Term.Sig{q, A, B}, ds, kf, es, fs, hs, hf, Gh.G.opq{El.Term.subst(Bk.Term.Sig{q, A, B}, Gh.te(es), 0n)}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.Enu{+ks}:
      Sf.ev.val(Bk.Term.Enu{ks}, ds, kf, es, fs, hs, hf, Gh.G.opq{El.Term.subst(Bk.Term.Enu{ks}, Gh.te(es), 0n)}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))
    case Bk.Term.Eql{+a, +b, +T}:
      Sf.ev.val(Bk.Term.Eql{a, b, T}, ds, kf, es, fs, hs, hf, Gh.G.opq{El.Term.subst(Bk.Term.Eql{a, b, T}, Gh.te(es), 0n)}, {==}, {==}, {==}, {==}, ((0n, {==}), (0n, ({==}, ({==}, {==})))))

# the value g goes to the frame f
def ret(f: S.Fr, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), h: S.FrOk(f, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{f, fs}}>:
  match f:
    case S.Fr.arg{+q, +x, +es}:
      Sr.r.arg(ds, kf, g, fs, hg, hw, hf, q, x, es, h)
    case S.Fr.fun{+q, +f0}:
      (_, h1, h2) = h
      Sr.r.fun(ds, kf, g, fs, hw, hf, q, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), f0, h1, h2)
    case S.Fr.fun0{+q, +k, +v}:
      (_, h1) = h
      Sr.r.fun0(ds, kf, g, fs, hw, hf, q, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), k, v, h1)
    case S.Fr.app{+t, +q, +x, +xs}:
      Sa.r.app(ds, kf, g, fs, hg, hw, hf, t, q, x, xs, h)
    case S.Fr.sl{+k, +v, +R, +q, +rest, +es}:
      (h0, h1, h2, h3, h4) = h
      Sq.r.sl(ds, kf, g, fs, hw, hf, k, v, R, q, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), rest, es, h1, h2, h3, h4)
    case S.Fr.let{+q, +f0, +es}:
      (h0, h1) = h
      Sr2.r.let(ds, kf, g, fs, hg, hw, hf, q, f0, es, h0, h1)
    case S.Fr.tupb{+q, +b, +es}:
      (_, h1) = h
      Sr.r.tupb(ds, kf, g, fs, hw, hf, q, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), b, es, h1)
    case S.Fr.tupa{+q, +a}:
      (h0, h1) = h
      Sr.r.tupa(ds, kf, g, fs, hg, hw, hf, q, a, h0, h1)
    case S.Fr.rawb{+q, +b}:
      (_, h1) = h
      Sr.r.rawb(ds, kf, g, fs, hg, hw, hf, q, b, h1)
    case S.Fr.rwt{+P0, +f0, +es}:
      Sr2.r.rwt(ds, kf, g, fs, hg, hw, hf, P0, f0, es, h)
    case S.Fr.minb{+b, +es}:
      Sr.r.minb(ds, kf, g, fs, hg, hw, hf, b, es, h)
    case S.Fr.mina{+a}:
      (h0, h1) = h
      Sr2.r.mina(ds, kf, g, fs, hg, hw, hf, a, h0, h1)
    case S.Fr.start{+x}:
      (h0, h1) = h
      Sr.r.start(ds, kf, g, fs, hg, hw, hf, x, h0, h1)

def rets(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), h: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ret{g, fs}>:
  match fs:
    case Nil{}:
      S.Res.fin{g, hg, hw, {==}}
    case Con{+f, +rest}:
      (h0, h1) = h
      ret(f, ds, kf, g, rest, hg, hw, h1, h0)

# the state s goes on, is stuck, or is a value with no frame
def step(s: S.Cf, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, h: S.Ok(s, ds)) -> S.Res<ds, kf, s>:
  match s:
    case S.Cf.ev{+u, +es, +fs}:
      (h0, h1) = h
      ev(u, ds, kf, es, fs, h0, h1)
    case S.Cf.sa{+u, +es, +k, +v, +rest, +fs}:
      (h0, h1, h2, h3) = h
      Sz.sa(ds, kf, u, es, k, v, rest, fs, h0, h1, h2, h3)
    case S.Cf.sp{+k, +v, +q, +a, +R, +rest, +es, +fs}:
      (h0, h1, h2, h3, h4) = h
      Sq.sp(ds, kf, k, v, q, a, R, rest, es, fs, h0, h1, h2, h3, h4)
    case S.Cf.ret{+g, +fs}:
      (h0, h1, h2) = h
      rets(fs, ds, kf, g, h0, h1, h2)
    case S.Cf.tp{+q, +a, +b, +fs}:
      (h0, h1, h2) = h
      Sq.tp(ds, kf, q, a, b, fs, h0, h1, h2)
    case S.Cf.bd{+i, +fs}:
      Sq.bd(ds, kf, i, fs, h)
    case S.Cf.cal{+f, +q, +x, +fs}:
      (h0, h1, h2, h3, h4) = h
      Sc.cal(ds, kf, q, x, fs, h2, h3, h4, f, h0, h1)
    case S.Cf.dc{+k, +v, +q, +a, +R, +fs}:
      (h0, h1, h2, h3) = h
      Ss.dc(ds, kf, k, v, q, a, R, fs, h0, h1, h2, h3)
