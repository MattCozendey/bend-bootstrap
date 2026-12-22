# Naive: a value goes back to the frame that waits for it
# ========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./raw.bend as Rw
import ./rawk.bend as Rk
import ./sigs.bend as Sg
import ./state.bend as S
import ./state3.bend as S3

# Calls
# -----

def r.fun(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +f: Gh.G, hff: {Gh.full(f) == True{} : Bool}, hfw: Gh.wf(f, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.fun{q, f}, fs}}>:
  S.Res.go{S.Cf.cal{f, q, g, fs}, {==}, (hff, hfw, Pd.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw, hf), (0n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{q, Gh.tm(f), Gh.tm(g)}, 2n+S.fw(fs), Bk.Term.App{q, Gh.tm(f), Gh.tm(g)}, 1n+S.fw(fs), Cx.Pg.same{{==}, 0n, {==}})}

def r.fun0(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.fun0{q, k, v}, fs}}>:
  S.Res.go{S.Cf.cal{Gh.G.ref{k, v}, q, g, fs}, {==}, ({==}, hd, Pd.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw, hf),
    (0n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.glo(Cd.Def.find(Nv.Book.code(ds), k, 0n)), Some{Gh.val(Nv.Sigs.of(ds), Gh.G.ref{k, v})}, Sg.glo.val(ds, k, v, K.p2.fst({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {El.Term.takes(v) == True{} : Bool}, hd), K.p2.snd({Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, {El.Term.takes(v) == True{} : Bool}, hd))) :
        {Cd.Step.with2(_, Some{Gh.val(Nv.Sigs.of(ds), g)}, a => b => Cd.Step.app(Cd.Quan.is_dead(q), a, b, S.kfs(Nv.Sigs.of(ds), fs, kf))) == S.kst(Nv.Sigs.of(ds), S.Cf.cal{Gh.G.ref{k, v}, q, g, fs}, kf) : Cd.Step}; {==}
        : {Cd.State.run(1n, Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), S.Cf.ret{g, Con{S.Fr.fun0{q, k, v}, fs}}, kf)) == S.kst(Nv.Sigs.of(ds), S.Cf.cal{Gh.G.ref{k, v}, q, g, fs}, kf) : Cd.Step})),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{q, Bk.Term.Ref{k}, Gh.tm(g)}, 2n+S.fw(fs), Bk.Term.App{q, Bk.Term.Ref{k}, Gh.tm(g)}, 1n+S.fw(fs), Cx.Pg.same{{==}, 0n, {==}})}

def r.start(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +x: Gh.G, hxf: {Gh.full(x) == True{} : Bool}, hxw: Gh.wf(x, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.start{x}, fs}}>:
  S.Res.go{S.Cf.cal{g, Bk.Quan.Q1{}, x, fs}, {==}, (hg, hw, hxf, hxw, hf), (0n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(x)}, 2n+S.fw(fs), Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(x)}, 1n+S.fw(fs), Cx.Pg.same{{==}, 0n, {==}})}

# the argument is dead: it stays raw
def r.arg.dead(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +x: Bk.Term, +es: Gh.G, +hs: Gh.wf(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.arg{Bk.Quan.Q0{}, x, es}, fs}}>:
  +r = Rw.RAW(ds, x, es)
  +F1 = {Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(Nv.Sigs.of(ds), g))}, S.kfs(Nv.Sigs.of(ds), fs, kf)} : List<&2, Cd.Frame>}
  S.Res.go{S.Cf.cal{g, Bk.Quan.Q0{}, r, fs}, {==}, (hg, hw, {==}, Rw.raw.wf(x, ds, es, hs), hf),
    K.kr.trans2(Nv.Book.code(ds), S.kst(Nv.Sigs.of(ds), S.Cf.ret{g, Con{S.Fr.arg{Bk.Quan.Q0{}, x, es}, fs}}, kf), Rk.RS(ds, x, es, F1), S.kst(Nv.Sigs.of(ds), S.Cf.cal{g, Bk.Quan.Q0{}, r, fs}, kf), (2n, {==}),
      K.kr.trans1(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(Gh.val(Nv.Sigs.of(ds), r), F1), S.kst(Nv.Sigs.of(ds), S.Cf.cal{g, Bk.Quan.Q0{}, r, fs}, kf), Rk.raw.k(x, ds, es, F1), (1n, {==}))),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 2n+S.fw(fs), Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), Gh.tm(r)}, 1n+S.fw(fs), Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), z}, El.Term.subst(x, Gh.te(es), 0n), Gh.tm(r), Equal.sym(Bk.Term, Gh.tm(r), El.Term.subst(x, Gh.te(es), 0n), Rw.raw.tm(x, ds, es))), 0n, {==}})}

def r.arg(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), q: Bk.Quan, +x: Bk.Term, +es: Gh.G, +hs: Gh.wf(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.arg{q, x, es}, fs}}>:
  match q:
    case Bk.Quan.Q0{}:
      r.arg.dead(ds, kf, g, fs, hg, hw, hf, x, es, hs)
    case Bk.Quan.Q1{}:
      S.Res.go{S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q1{}, g}, fs}}, {==}, (hs, ({==}, hg, hw), hf), (1n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 1n+Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}})}
    case Bk.Quan.Q2{}:
      S.Res.go{S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q2{}, g}, fs}}, {==}, (hs, ({==}, hg, hw), hf), (1n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q2{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 1n+Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Bk.Term.App{Bk.Quan.Q2{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}})}

# Pairs
# -----

def r.tupa(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +a: Gh.G, haf: {Bool.or(Cd.Quan.is_dead(q), Gh.full(a)) == True{} : Bool}, haw: Gh.wf(a, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.tupa{q, a}, fs}}>:
  S.Res.go{S.Cf.ret{Gh.G.tup{q, a, g}, fs}, {==}, (K.and.i(Bool.or(Cd.Quan.is_dead(q), Gh.full(a)), Gh.full(g), haf, hg), (haw, hw), hf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(a), Gh.tm(g)}, 1n+S.fw(fs), Bk.Term.Tup{q, Gh.tm(a), Gh.tm(g)}, S.fw(fs), Cx.Pg.same{{==}, 0n, {==}})}

def r.tupb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +b: Bk.Term, +es: Gh.G, hs: Gh.wf(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.tupb{q, b, es}, fs}}>:
  S.Res.go{S.Cf.ev{b, es, Con{S.Fr.tupa{q, g}, fs}}, {==}, (hs, (Pd.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)), Bk.Term.Tup{q, Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}})}

def r.rawb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +b: Gh.G, +hb: Gh.wf(b, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.rawb{q, b}, fs}}>:
  S3.go.raw(ds, kf, S.Cf.ret{g, Con{S.Fr.rawb{q, b}, fs}}, b, Con{S.Fr.tupa{q, g}, fs}, {==}, hb, ((Pd.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(g), Gh.tm(b)}, 2n+Nat.add(Wt.gw(b), S.fw(fs)), Bk.Term.Tup{q, Gh.tm(g), Gh.tm(b)}, Nat.add(Wt.gw(b), 1n+S.fw(fs)), Cx.Pg.same{{==}, 0n, Equal.cong(Nat, Nat, n => 1n+n, 1n+Nat.add(Wt.gw(b), S.fw(fs)), Nat.add(Wt.gw(b), 1n+S.fw(fs)), Equal.sym(Nat, Nat.add(Wt.gw(b), 1n+S.fw(fs)), 1n+Nat.add(Wt.gw(b), S.fw(fs)), K.add_succ(Wt.gw(b), S.fw(fs))))}))

def r.minb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +b: Bk.Term, +es: Gh.G, hs: Gh.wf(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.minb{b, es}, fs}}>:
  S.Res.go{S.Cf.ev{b, es, Con{S.Fr.mina{g}, fs}}, {==}, (hs, (hg, hw), hf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Min{Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, 1n+Wt.uw(b, Wt.gws(es), S.fw(fs)), Bk.Term.Min{Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, Wt.uw(b, Wt.gws(es), S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}})}
