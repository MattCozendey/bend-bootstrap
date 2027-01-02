# Naive: every state goes on, is stuck, or is a value
# ===================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./nodes.bend as N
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
import ../../../Shared/proofs/split.bend as Spl
import ./bound.bend as Bou
import ../../../Shared/proofs/kit.bend as Kit
import ./kit.bend as Kit2
import ./pick.bend as Pic
import ./state3.bend as Sta
import ./weight.bend as Wei
import ./ctx.bend as Ctx
import ../../../Theory/proofs/subst.bend as Sub
import ./ghost2.bend as Gho
import ./nodes2.bend as Nod
import ../../../Shared/proofs/bools.bend as Boo
import ./words.bend as Wor
import ./state2.bend as Sta2
import ../../../Shared/proofs/arith.bend as Ari
import ./size.bend as Siz
import ./pend.bend as Pen
import ../../../Shared/proofs/lin.bend as Lin
import ./enter.bend as Ent
import ./terms.bend as Te

# the term u runs
def ev(u: Bk.Term, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +es: Gh.G, +fs: List<&2, S.Fr>, +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds)) -> S.Res<ds, kf, S.Cf.ev{u, es, fs}>:
  match u:
    case Bk.Term.Var{+i}:
      Se.ev.var(List.get(&2, Bool, Gh.tns(es), i), i, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Ref{+k}:
      Se.ev.ref(Gh.bod(El.Book.get(ds, k)), k, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Ann{+x, +T}:
      +t1 = Nv.Sigs.of(ds)
      +s = {S.Cf.ev{Bk.Term.Ann{x, T}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{x, es, fs} : S.Cf}
      +x0 = Gh.subst.te(x, es)
      Se.res.pre(ds, kf, s, s2, {==}, {==}, {\{Nv.Out: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Nv.Out -> {Sf.ST(o2, Gh.val(t1, es), S.kfs(t1, fs, kf)) == Sf.ST(Nv.Ann.out(o2), Gh.val(t1, es), S.kfs(t1, fs, kf)) : Cd.Step}}(S.xo(t1, x, es)), {==}, Sta.rv.lift(ds, fs, hf, El.Term.subst(Bk.Term.Ann{x, T}, Gh.te(es), 0n), S.mw(s), x0, S.mw(s2), Ctx.Pg.steps{0n, {==}}), ev(x, ds, kf, es, fs, hs, hf))
    case Bk.Term.Let{Bk.Quan.Q0{}, +v, +f}:
      +g = Rw.RAW(ds, v, es)
      Sf.ev.let0(Nv.Mask.head(N.ms(S.xo(Nv.Sigs.of(ds), f, Gh.G.con{True{}, g, es}))), v, f, ds, kf, es, fs, hs, hf, {==}, ev(f, ds, kf, Gh.G.con{True{}, g, es}, fs, ({==}, Rw.raw.wf(v, ds, es, hs), hs), hf))
    case Bk.Term.Let{Bk.Quan.Q1{}, +v, +f}:
      Sf.ev.let(Bk.Quan.Q1{}, v, f, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Let{Bk.Quan.Q2{}, +v, +f}:
      Sf.ev.let(Bk.Quan.Q2{}, v, f, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Min{+a, +b}:
      +s = {S.Cf.ev{Bk.Term.Min{a, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.minb{b, es}, fs}} : S.Cf}
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Min{a, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), Sf.min.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})
    case Bk.Term.Rwt{+a, +P0, +b}:
      +s = {S.Cf.ev{Bk.Term.Rwt{a, P0, b}, es, fs} : S.Cf}
      +s2 = {S.Cf.ev{a, es, Con{S.Fr.rwt{P0, b, es}, fs}} : S.Cf}
      Sf.go.same(ds, kf, s, s2, fs, hf, El.Term.subst(Bk.Term.Rwt{a, P0, b}, Gh.te(es), 0n), {==}, (hs, (hs, hf)), Sf.rwt.k(S.xo(Nv.Sigs.of(ds), a, es), S.xo(Nv.Sigs.of(ds), b, es), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), S.kfs(Nv.Sigs.of(ds), fs, kf)), {==}, {==}, 0n, {==}, {==}, {==})
    case Bk.Term.Tup{+q, +a, +b}:
      Sf.ev.tup(q, a, b, ds, kf, es, fs, hs, hf)
    case Bk.Term.App{+q, +f, +x}:
      Sh.ev.app(q, f, x, ds, kf, es, fs, hs, hf, Mk.cv(Te.takes.head(f), Cd.Quan.is_dead(q), x, Gh.tns(es)))
    case Bk.Term.Lam{+q, +b}:
      Sf.ev.node(u, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Prj{+h}:
      Sf.ev.node(u, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Mat{+k, +a, +b}:
      Sf.ev.node(u, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Efq{}:
      Sf.ev.node(u, ds, kf, es, fs, hs, hf, {==})
    case Bk.Term.Lab{+k}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.lab{k}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.Rfl{}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.rfl{}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.Typ{+q}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.opq{Gh.subst.te(u, es)}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.All{+q, +A, +B}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.opq{Gh.subst.te(u, es)}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.Sig{+q, +A, +B}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.opq{Gh.subst.te(u, es)}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.Enu{+ks}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.opq{Gh.subst.te(u, es)}, {==}, {==}, {==}, {==}, (0n, {==}))
    case Bk.Term.Eql{+a, +b, +T}:
      Sf.ev.val(u, ds, kf, es, fs, hs, hf, Gh.G.opq{Gh.subst.te(u, es)}, {==}, {==}, {==}, {==}, (0n, {==}))

# the value g goes to the frame f
def ret(f: S.Fr, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), h: S.FrOk(f, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{f, fs}}>:
  match f:
    case S.Fr.arg{+q, +x, +es}:
      Sr.r.arg(ds, kf, g, fs, hg, hw, hf, q, x, es, h)
    case S.Fr.fun{+q, +f0}:
      (_, h1, h2) = h
      Sr.r.fun(ds, kf, g, fs, hg, hw, hf, q, f0, h1, h2)
    case S.Fr.fun0{+q, +k, +v}:
      (_, h1) = h
      Sr.r.fun0(ds, kf, g, fs, hg, hw, hf, q, k, v, h1)
    case S.Fr.app{+t, +q, +x, +xs}:
      Sa.r.app(ds, kf, g, fs, hg, hw, hf, t, q, x, xs, h)
    case S.Fr.sl{+k, +v, +R, +q, +rest, +es}:
      (h0, h1, h2, h3, h4) = h
      Sq.r.sl(ds, kf, g, fs, hg, hw, hf, k, v, R, q, rest, es, h1, h2, h3, h4)
    case S.Fr.let{+q, +f0, +es}:
      (h0, h1) = h
      Sr2.r.let(ds, kf, g, fs, hg, hw, hf, q, f0, es, h0, h1)
    case S.Fr.tupb{+q, +b, +es}:
      (_, h1) = h
      Sr.r.tupb(ds, kf, g, fs, hg, hw, hf, q, b, es, h1)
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
      (+h0, +h1, h2) = h
      {\{Nil: h5 => S.Res.fin{g, h0, h1, {==}}; \{Con: +f2 => +rest2 => \{Tuple: h02 => h12 => ret(f2, ds, kf, g, rest2, h0, h1, h12, h02); \{}}; \{}}} : @fs2: List<&2, S.Fr> -> @h5: S.FsOk(fs2, ds) -> S.Res<ds, kf, S.Cf.ret{g, fs2}>}(fs, h2)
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
