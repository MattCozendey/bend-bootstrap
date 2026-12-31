# Naive: a value goes back to the frame that waits for it
# ========================================================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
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
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ../../../Shared/proofs/lin.bend as Li
import ./size.bend as Sz
import ./state3.bend as S3
import ./state2.bend as S2
import ./enter.bend as En
import ./simc.bend as Sc

# Calls
# -----

def r.fun(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +f: Gh.G, hff: {Gh.full(f) == True{} : Bool}, +hfw: Gh.wf(f, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.fun{q, f}, fs}}>:
  S.Res.go{S.Cf.cal{f, q, g, fs}, {==}, (hff, hfw, Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw, hf), K.rw2(Gh.val(Nv.Sigs.of(ds), f), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), Bd.bl(K.rw2(Gh.val(Nv.Sigs.of(ds), f), Gh.val(Nv.Sigs.of(ds), g), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, S.Cf.ret{g, Con{S.Fr.fun{q, f}, fs}}, S.Cf.cal{f, q, g, fs}, kf, Bd.ret2(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), f), Gh.val(Nv.Sigs.of(ds), g), Gh.tm(f), Gh.tm(g), Bk.Term.App{q, Gh.tm(f), Gh.tm(g)}, hf, Wd.val(f, ds, Nv.Sigs.of(ds), hfw), Wd.val(g, ds, Nv.Sigs.of(ds), hw), Bd.up(Nat.add(Sz.sz(Gh.tm(f)), Sz.sz(Gh.tm(g)))))), (0n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{q, Gh.tm(f), Gh.tm(g)}, 2n+S.fw(fs), Bk.Term.App{q, Gh.tm(f), Gh.tm(g)}, 1n+S.fw(fs), Cx.Pg.same{{==}, 0n, {==}}), (fs, (hf, (0n, ({==}, {==})))), S.mid.fr(ds, kf, S.kst(ds, S.Cf.ret{g, Con{S.Fr.fun{q, f}, fs}}, kf), S.kst(ds, S.Cf.cal{f, q, g, fs}, kf), fs, hf, (0n, ({==}, ({==}, {==}))))}

def r.fun0(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +k: List<&2, Word(8n)>, +v: Bk.Term, +hd: S.DefOk(ds, k, v)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.fun0{q, k, v}, fs}}>:
  (_, ht) = hd
  +A = {Gh.G.arg{q, g, Gh.G.nil{}} : Gh.G}
  +kf2 = S.kfs(Nv.Sigs.of(ds), fs, kf)
  +hr = {(Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw, {==}) : Gh.wa(A, ds)}
  Sc.cal.k(ds, kf, S.Cf.ret{g, Con{S.Fr.fun0{q, k, v}, fs}}, k, v, A, fs, En.call(ds, k, v, q, g, Gh.G.nil{}, kf2, S.fw(fs), hd, hr, S2.nl(Gh.G.nil{}, v, ht, {==})), {==}, hf, hd, hr, S3.ref.vl(k, v, ds, hd),
    K.rw(Gh.vl(Nv.Sigs.of(ds), A), kf2), Bd.call(fs, ds, kf, A, k, hf, hr), (1n, {==}), {==}, {==}, 1n, {==}, S.Pre.stays{(1n, ({==}, {==}))})

def r.start(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +x: Gh.G, hxf: {Gh.full(x) == True{} : Bool}, +hxw: Gh.wf(x, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.start{x}, fs}}>:
  S.Res.go{S.Cf.cal{g, Bk.Quan.Q1{}, x, fs}, {==}, (hg, hw, hxf, hxw, hf), K.rw2(Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)), Bd.bl(K.rw2(Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, S.Cf.ret{g, Con{S.Fr.start{x}, fs}}, S.Cf.cal{g, Bk.Quan.Q1{}, x, fs}, kf, Bd.ret2(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), Gh.tm(g), Gh.tm(x), Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(x)}, hf, Wd.val(g, ds, Nv.Sigs.of(ds), hw), Wd.val(x, ds, Nv.Sigs.of(ds), hxw), Bd.up(Nat.add(Sz.sz(Gh.tm(g)), Sz.sz(Gh.tm(x)))))), (0n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(x)}, 2n+S.fw(fs), Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), Gh.tm(x)}, 1n+S.fw(fs), Cx.Pg.same{{==}, 0n, {==}}), (fs, (hf, (0n, ({==}, {==})))), S.mid.fr(ds, kf, S.kst(ds, S.Cf.ret{g, Con{S.Fr.start{x}, fs}}, kf), S.kst(ds, S.Cf.cal{g, Bk.Quan.Q1{}, x, fs}, kf), fs, hf, (0n, ({==}, ({==}, {==}))))}

def r.arg.near(-B: Nat, +ds: List<&2, Bk.Def>, +s: Cd.Step, +s0: Cd.Step, +e: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, k: K.KR(Nv.Book.code(ds), s, s0),
  h: Pk.KB(Nv.Book.code(ds), s0, Cd.Step.ret(v, Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, e}, kf}), B)) -> S.Near(Nv.Book.code(ds), s, Cd.State.step(Nv.Book.code(ds), Cd.State{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.snoc(e, v), kf}), kf):
  (+w, k1, _) = h
  S.near.of(Nv.Book.code(ds), s, Cd.State{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.snoc(e, v), kf}, Nat.max(w, 0n),
    K.kp.trans(Nv.Book.code(ds), s, s0, Cd.Step.ret(v, Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, e}, kf}), 0n, w, k, K.ke.kp(Nv.Book.code(ds), s0, Cd.Step.ret(v, Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, e}, kf}), w, k1)))

# the argument is dead: it stays raw
def r.arg.dead(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +x: Bk.Term, +es: Gh.G, +hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.arg{Bk.Quan.Q0{}, x, es}, fs}}>:
  +r = Rw.RAW(ds, x, es)
  +F1 = {Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(Nv.Sigs.of(ds), g))}, S.kfs(Nv.Sigs.of(ds), fs, kf)} : List<&2, Cd.Frame>}
  +s = {S.Cf.ret{g, Con{S.Fr.arg{Bk.Quan.Q0{}, x, es}, fs}} : S.Cf}
  +s2 = {S.Cf.cal{g, Bk.Quan.Q0{}, r, fs} : S.Cf}
  +B = S.Bo(S.tms(s), kf)
  +x0 = El.Term.subst(x, Gh.te(es), 0n)
  +vg = Gh.val(Nv.Sigs.of(ds), g)
  +vr = Gh.val(Nv.Sigs.of(ds), r)
  +t = {Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), x0} : Bk.Term}
  S3.go.x(ds, kf, s, s2, {==}, (hg, hw, {==}, Rw.raw.wf(x, ds, es, hs), hf),
    Pk.kb.pre(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), S.kst(ds, s2, kf), B, (2n, {==}),
      Pk.kb.trans(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(vr, F1), S.kst(ds, s2, kf), B,
        Pk.kb.mono(Nv.Book.code(ds), Rk.RS(ds, x, es, F1), Cd.Step.ret(vr, F1), Rk.RB(x, es, F1), B, Bd.under(fs, ds, kf, Sz.sz(x0), Wd.ew(P.en1(vg)), t, hf, Li.lin([Wd.ew(P.en1(vg)), Sz.sz(x0), Sz.sz(Gh.tm(g))], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{3n}}, Li.Ex.mul{5n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{1n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}, Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, {==}, (Bd.one.b(vg, Gh.tm(g), Wd.val(g, ds, Nv.Sigs.of(ds), hw)), {==}))), Rk.raw.k(x, ds, es, F1, hs)),
        (K.rw2(vg, vr, S.kfs(Nv.Sigs.of(ds), fs, kf)), (0n, {==}), Bd.ret2(fs, ds, kf, vg, vr, Gh.tm(g), x0, t, hf, Wd.val(g, ds, Nv.Sigs.of(ds), hw), Rk.raw.vb(x, ds, es, hs), Bd.up(Nat.add(Sz.sz(Gh.tm(g)), Sz.sz(x0))))))),
    S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 2n+S.fw(fs), Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), Gh.tm(r)}, 1n+S.fw(fs), Cx.Pg.same{Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{Bk.Quan.Q0{}, Gh.tm(g), z}, El.Term.subst(x, Gh.te(es), 0n), Gh.tm(r), Equal.sym(Bk.Term, Gh.tm(r), El.Term.subst(x, Gh.te(es), 0n), Rw.raw.tm(x, ds, es))), 0n, {==}}), (fs, (hf, r.arg.near(Rk.RB(x, es, F1), ds, S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), P.en1(vg), vr, S.kfs(Nv.Sigs.of(ds), fs, kf), (2n, {==}), Rk.raw.k(x, ds, es, F1, hs)))), S.Mid.raw{S.Raws.of{x, es, S.Fr.fun{Bk.Quan.Q0{}, g}, fs, hs, (hg, hw), hf, Ca.stays.kr(Nv.Book.code(ds), S.kst(ds, s, kf), Rk.RS(ds, x, es, F1), (2n, {==}))}})

def r.arg(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), q: Bk.Quan, +x: Bk.Term, +es: Gh.G, +hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.arg{q, x, es}, fs}}>:
  match q:
    case Bk.Quan.Q0{}:
      r.arg.dead(ds, kf, g, fs, hg, hw, hf, x, es, hs)
    case Bk.Quan.Q1{}:
      S.Res.go{S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q1{}, g}, fs}}, {==}, (hs, ({==}, hg, hw), hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.arg{q, x, es}, fs}}, S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q1{}, g}, fs}}, kf), (1n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 1n+Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Bk.Term.App{Bk.Quan.Q1{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.Mid.goes{(1n, ({==}, {==}))}}
    case Bk.Quan.Q2{}:
      S.Res.go{S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q2{}, g}, fs}}, {==}, (hs, ({==}, hg, hw), hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.arg{q, x, es}, fs}}, S.Cf.ev{x, es, Con{S.Fr.fun{Bk.Quan.Q2{}, g}, fs}}, kf), (1n, {==}),
        S3.rv.lift(ds, fs, hf, Bk.Term.App{Bk.Quan.Q2{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, 1n+Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Bk.Term.App{Bk.Quan.Q2{}, Gh.tm(g), El.Term.subst(x, Gh.te(es), 0n)}, Wt.uw(x, Wt.gws(es), 2n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.Mid.goes{(1n, ({==}, {==}))}}

# Pairs
# -----

def r.tupa(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +a: Gh.G, haf: {Bool.or(Cd.Quan.is_dead(q), Gh.full(a)) == True{} : Bool}, +haw: Gh.wf(a, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.tupa{q, a}, fs}}>:
  S.Res.go{S.Cf.ret{Gh.G.tup{q, a, g}, fs}, {==}, (K.and.i(Bool.or(Cd.Quan.is_dead(q), Gh.full(a)), Gh.full(g), haf, hg), (haw, hw), hf), K.rw(Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, a, g}), S.kfs(Nv.Sigs.of(ds), fs, kf)), Bd.bl(K.rw(Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, a, g}), S.kfs(Nv.Sigs.of(ds), fs, kf)), ds, S.Cf.ret{g, Con{S.Fr.tupa{q, a}, fs}}, S.Cf.ret{Gh.G.tup{q, a, g}, fs}, kf, Bd.ret(fs, ds, kf, Gh.val(Nv.Sigs.of(ds), Gh.G.tup{q, a, g}), Gh.tm(Gh.G.tup{q, a, g}), hf, Wd.val(Gh.G.tup{q, a, g}, ds, Nv.Sigs.of(ds), (haw, hw)))), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(a), Gh.tm(g)}, 1n+S.fw(fs), Bk.Term.Tup{q, Gh.tm(a), Gh.tm(g)}, S.fw(fs), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.mid.fr(ds, kf, S.kst(ds, S.Cf.ret{g, Con{S.Fr.tupa{q, a}, fs}}, kf), S.kst(ds, S.Cf.ret{Gh.G.tup{q, a, g}, fs}, kf), fs, hf, (1n, ({==}, ({==}, {==}))))}

def r.tupb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +b: Bk.Term, +es: Gh.G, hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.tupb{q, b, es}, fs}}>:
  S.Res.go{S.Cf.ev{b, es, Con{S.Fr.tupa{q, g}, fs}}, {==}, (hs, (Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.tupb{q, b, es}, fs}}, S.Cf.ev{b, es, Con{S.Fr.tupa{q, g}, fs}}, kf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, 1n+Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)), Bk.Term.Tup{q, Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, Wt.uw(b, Wt.gws(es), 1n+S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.Mid.goes{(1n, ({==}, {==}))}}

def r.rawb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +q: Bk.Quan, +b: Gh.G, +hb: Gh.wf(b, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.rawb{q, b}, fs}}>:
  S3.go.raw(ds, kf, S.Cf.ret{g, Con{S.Fr.rawb{q, b}, fs}}, b, Con{S.Fr.tupa{q, g}, fs}, {==}, hb, ((Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), K.rw(Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.tupa{q, g}, fs}, kf)), Bd.ret(Con{S.Fr.tupa{q, g}, fs}, ds, kf, Gh.val(Nv.Sigs.of(ds), b), Gh.tm(b), ((Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), Wd.val(b, ds, Nv.Sigs.of(ds), hb)), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Tup{q, Gh.tm(g), Gh.tm(b)}, 2n+Nat.add(Wt.gw(b), S.fw(fs)), Bk.Term.Tup{q, Gh.tm(g), Gh.tm(b)}, Nat.add(Wt.gw(b), 1n+S.fw(fs)), Cx.Pg.same{{==}, 0n, Equal.cong(Nat, Nat, n => 1n+n, 1n+Nat.add(Wt.gw(b), S.fw(fs)), Nat.add(Wt.gw(b), 1n+S.fw(fs)), Equal.sym(Nat, Nat.add(Wt.gw(b), 1n+S.fw(fs)), 1n+Nat.add(Wt.gw(b), S.fw(fs)), K.add_succ(Wt.gw(b), S.fw(fs))))}), S.mid.fr(ds, kf, S.kst(ds, S.Cf.ret{g, Con{S.Fr.rawb{q, b}, fs}}, kf), Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), b), S.kfs(Nv.Sigs.of(ds), Con{S.Fr.tupa{q, g}, fs}, kf)), Con{S.Fr.tupa{q, g}, fs}, ((Bo.or.r(Cd.Quan.is_dead(q), Gh.full(g), hg), hw), hf), (1n, ({==}, ({==}, {==})))))

def r.minb(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +b: Bk.Term, +es: Gh.G, hs: Gh.we(es, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.minb{b, es}, fs}}>:
  S.Res.go{S.Cf.ev{b, es, Con{S.Fr.mina{g}, fs}}, {==}, (hs, (hg, hw), hf), 0n, Bd.bz(ds, S.Cf.ret{g, Con{S.Fr.minb{b, es}, fs}}, S.Cf.ev{b, es, Con{S.Fr.mina{g}, fs}}, kf), (1n, {==}),
    S3.rv.lift(ds, fs, hf, Bk.Term.Min{Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, 1n+Wt.uw(b, Wt.gws(es), S.fw(fs)), Bk.Term.Min{Gh.tm(g), El.Term.subst(b, Gh.te(es), 0n)}, Wt.uw(b, Wt.gws(es), S.fw(fs)), Cx.Pg.same{{==}, 0n, {==}}), {==}, S.Mid.goes{(1n, ({==}, {==}))}}
