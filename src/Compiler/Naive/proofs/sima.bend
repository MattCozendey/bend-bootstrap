# Naive: lists of arguments
# =========================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./weight.bend as Wt
import ./ctx.bend as Cx
import ./pend.bend as Pd
import ./state.bend as S
import ./peak.bend as Pk
import ./bound.bend as Bd
import ./words.bend as Wd
import ./state3.bend as S3
import ./simk.bend as Sk
import ../../../Shared/proofs/kit.bend as Ki
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as Lin
import ./size.bend as Siz
import ../../Flat/proofs/terms.bend as Te

# the same term, with a smaller measure
def rv.same(+ds: List<&2, Bk.Def>, +s: S.Cf, +fs: List<&2, S.Fr>, hf: S.FsOk(fs, ds), +t: Bk.Term, ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), t) == S.tms(s) : Bk.Term}, -m: Nat, d: Nat, ew: {S.mw(s) == 1n+Nat.add(d, m) : Nat},
  -b: Bool, eb: {S.al(fs) == b : Bool}, -T: Bk.Term, eT: {Cx.plugs(S.cx(fs), t) == T : Bk.Term}) -> S.Rv(S.als(s), b, ds, S.tms(s), S.mw(s), T, m):
  %eb : S.Rv(S.als(s), _, ds, S.tms(s), S.mw(s), T, m)
  %eT : S.Rv(S.als(s), S.al(fs), ds, S.tms(s), S.mw(s), _, m)
  Sk.rv.from(S.als(s), S.al(fs), ds, S.tms(s), Cx.plugs(S.cx(fs), t), S.mw(s), Cx.plugs(S.cx(fs), t), m, S.al(fs), ea, et, S3.rv.lift(ds, fs, hf, t, S.mw(s), t, m, Cx.Pg.same{{==}, d, ew}))

# A function with a list of arguments
# -----------------------------------

# the frames of the arguments xs
def apfs(t: Bool, xs: List<&2, Pd.AI>, fs: List<&2, S.Fr>) -> List<&2, S.Fr>:
  match xs:
    case Nil{}:
      fs
    case Con{Pd.AI{_, q, x}, rest}:
      Con{S.Fr.app{t, q, x, rest}, fs}

def apfs.k(-t: Bool, xs: List<&2, Pd.AI>, +sg: Nm.Trie<Nv.Sig>, -fs: List<&2, S.Fr>, -kf: List<&2, Cd.Frame>) -> {Cd.Step.apply.rest(t, Pd.plx(sg, xs), S.kfs(sg, fs, kf)) == S.kfs(sg, apfs(t, xs, fs), kf) : List<&2, Cd.Frame>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, _, _}, _}:
      {==}

def apfs.tm(-t: Bool, xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>, -u: Bk.Term) -> {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), u)) == Cx.plugs(S.cx(apfs(t, xs, fs)), u) : Bk.Term}:
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, _, _}, _}:
      {==}

def apfs.al(-t: Bool, xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>) -> {S.al(fs) == S.al(apfs(t, xs, fs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Pd.AI{_, _, _}, _}:
      {==}

def apfs.fw(t: Bool, xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>) -> {S.aw(t, xs, S.fw(fs)) == S.fw(apfs(t, xs, fs)) : Nat}:
  match t xs:
    case True{} Nil{}:
      {==}
    case False{} Nil{}:
      {==}
    case _ Con{Pd.AI{_, _, _}, _}:
      {==}
def apfs.ok(-t: Bool, xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>, -ds: List<&2, Bk.Def>, h: S.AOk(xs, t, ds), hf: S.FsOk(fs, ds)) -> S.FsOk(apfs(t, xs, fs), ds):
  match xs:
    case Nil{}:
      hf
    case Con{Pd.AI{_, _, _}, _}:
      (h, hf)

def ap.step(-kd: List<&2, Cd.Def>, q: Bk.Quan, t: Bool, h: Ki.Yes(Bool.or(Cd.Quan.is_dead(q), Bool.not(t))), -f: Cd.Val, -x: Cd.Val, -r: Cd.Val, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(kd, t, f, N.ar(Cd.Quan.is_dead(q), x, r), kf) == Cd.Step.app(kd, Cd.Quan.is_dead(q), f, x, Cd.Step.apply.rest(t, r, kf)) : Cd.Step}:
  match q t:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      Ki.ff({Cd.Step.apply(kd, t, f, N.ar(False{}, x, r), kf) == Cd.Step.app(kd, False{}, f, x, Cd.Step.apply.rest(t, r, kf)) : Cd.Step}, h)
    case Bk.Quan.Q2{} True{}:
      Ki.ff({Cd.Step.apply(kd, t, f, N.ar(False{}, x, r), kf) == Cd.Step.app(kd, False{}, f, x, Cd.Step.apply.rest(t, r, kf)) : Cd.Step}, h)

def ap.raw(-kd: List<&2, Cd.Def>, d: Bool, h: Ki.No(d), -f: Cd.Val, -x: Cd.Val, -r: Cd.Val, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(kd, True{}, f, N.ar(d, x, r), kf) ==
    Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Te.app.loc(d), Cd.Val.con{f, Cd.Val.nil{}}}, Cd.Step.apply.rest(True{}, r, kf)}}} : Cd.Step}:
  match d:
    case False{}:
      {==}
    case True{}:
      Ki.ft({Cd.Step.apply(kd, d, f, N.ar(d, x, r), kf) ==
        Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Te.app.loc(d), Cd.Val.con{f, Cd.Val.nil{}}}, Cd.Step.apply.rest(d, r, kf)}}} : Cd.Step}, h)

def ap.w2(d: Bool, h: Ki.No(d), +g: Nat, +b: Nat) -> {3n+Sd.Nat.if(d, b, Nat.add(g, b)) == 1n+Nat.add(g, 2n+b) : Nat}:
  match d:
    case True{}:
      Ki.ft({3n+b == 1n+Nat.add(g, 2n+b) : Nat}, h)
    case False{}:
      Equal.sym(Nat, 1n+Nat.add(g, 2n+b), 3n+Nat.add(g, b), (%Ki.add.succ(g, b) : {1n+Nat.add(g, 2n+b) == 1n+1n+_ : Nat}; %Ki.add.succ(g, 1n+b) : {1n+Nat.add(g, 2n+b) == 1n+_ : Nat}; {==}))

def ap.ok1(q: Bk.Quan, t: Bool, -fx: Bool, h: Ki.Yes(Bool.or(Cd.Quan.is_dead(q), Bool.not(t))), i: Ki.Yes(Bool.or(True{} && t, Bool.or(Cd.Quan.is_dead(q), fx)))) -> Ki.Yes(Bool.or(Cd.Quan.is_dead(q), fx)):
  match q t:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} False{}:
      i
    case Bk.Quan.Q2{} False{}:
      i
    case Bk.Quan.Q1{} True{}:
      Ki.ff({fx == t : Bool}, h)
    case Bk.Quan.Q2{} True{}:
      Ki.ff({fx == t : Bool}, h)

def PA(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: S.Cf, -g: Gh.G, -t: Bool, -q: Bk.Quan, -x: Gh.G, -xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>, -w: Nat) -> Data:
  K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)), w)

# the call of g with x, which is dead or no raw value
def ap.cal(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds), +g: Gh.G, hg: Ki.Yes(Gh.full(g)), hw: Gh.wf(g, ds), +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, t, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)) : Nat}, +h: Ki.Yes(Bool.or(Cd.Quan.is_dead(q), Bool.not(t)))) -> S.Res<ds, kf, s>:
  ((hx, hxw), hxs) = ha
  -t5 = Nv.Book.code(ds)
  +t1 = Nv.Sigs.of(ds)
  -t4 = Cd.Step.apply(t5, t, Gh.val(t1, g), N.ar(Cd.Quan.is_dead(q), Gh.val(t1, x), Pd.plx(t1, xs)), S.kfs(t1, fs, kf))
  +fs2 = apfs(t, xs, fs)
  +t2 = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  S.Res.go{S.Cf.cal{g, q, x, fs2}, nf, (hg, hw, ap.ok1(q, t, Gh.full(x), h, hx), hxw, apfs.ok(t, xs, fs, ds, hxs, hf)), w, Bd.bl(w, ds, s, S.Cf.cal{g, q, x, fs2}, kf, b0),
    K.ke.eq(t5, S.kst(ds, s, kf), t4, Cd.Step.app(t5, Cd.Quan.is_dead(q), Gh.val(t1, g), Gh.val(t1, x), S.kfs(t1, fs2, kf)), w,
      (%apfs.k(t, xs, t1, fs, kf) : {t4 == Cd.Step.app(t5, Cd.Quan.is_dead(q), Gh.val(t1, g), Gh.val(t1, x), _) : Cd.Step}; ap.step(t5, q, t, h, Gh.val(t1, g), Gh.val(t1, x), Pd.plx(t1, xs), S.kfs(t1, fs, kf))), k0),
    rv.same(ds, s, fs, hf, El.Term.spine(Pd.agx(xs), t2), ea, et, 1n+S.fw(fs2), 1n,
      (%Equal.trans(Nat, S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)), 3n+S.aw(t, xs, S.fw(fs)), 3n+S.fw(fs2), {\{Bk.Quan.Q0: \{True: h2 => {==}; \{False: h2 => {==}; \{}}}; \{Bk.Quan.Q1: \{False: h2 => {==}; \{True: h2 => Ki.ff({S.aw(True{}, Con{Pd.AI{t, Bk.Quan.Q1{}, x}, xs}, S.fw(fs)) == 3n+S.aw(True{}, xs, S.fw(fs)) : Nat}, h2); \{}}}; \{Bk.Quan.Q2: \{False: h2 => {==}; \{True: h2 => Ki.ff({S.aw(True{}, Con{Pd.AI{t, Bk.Quan.Q2{}, x}, xs}, S.fw(fs)) == 3n+S.aw(True{}, xs, S.fw(fs)) : Nat}, h2); \{}}}; \{}}}} : @q2: Bk.Quan -> @t3: Bool -> @h2: Ki.Yes(Bool.or(Cd.Quan.is_dead(q2), Bool.not(t3))) -> {S.aw(t3, Con{Pd.AI{t, q2, x}, xs}, S.fw(fs)) == 3n+S.aw(t3, xs, S.fw(fs)) : Nat}}(q, t, h),
        (%apfs.fw(t, xs, fs) : {3n+S.aw(t, xs, S.fw(fs)) == 3n+_ : Nat}; {==})) : {S.mw(s) == _ : Nat}; ew),
      S.al(fs2), apfs.al(t, xs, fs), Cx.plugs(S.cx(fs2), t2), apfs.tm(t, xs, fs, t2))}

# x is raw, and runs
def ap.run(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds), +g: Gh.G, +hg: Ki.Yes(Gh.full(g)), +hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +ha: S.AOk(Con{Pd.AI{True{}, q, x}, xs}, True{}, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, True{}, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(True{}, Con{Pd.AI{True{}, q, x}, xs}, S.fw(fs)) : Nat}, +h: Ki.No(Cd.Quan.is_dead(q))) -> S.Res<ds, kf, s>:
  ((hx, +hxw), +hxs) = ha
  +t7: Cd.Code = Cd.Code.eval{Cd.Atom.loc{0n}}
  +t6 = Cd.Quan.is_dead(q)
  +t4 = Nv.Book.code(ds)
  +t1 = Nv.Sigs.of(ds)
  +t3: Cd.Val = Cd.Val.con{Gh.val(t1, x), Cd.Val.nil{}}
  +fs2 = apfs(True{}, xs, fs)
  +t2 = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  +t5 = El.Term.spine(Pd.agx(xs), t2)
  +A = {Cd.Step.apply(t4, True{}, Gh.val(t1, g), N.ar(t6, Gh.val(t1, x), Pd.plx(t1, xs)), S.kfs(t1, fs, kf)) : Cd.Step}
  +F0 = {Cd.Frame{Cd.Code.app{t6, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{Gh.val(t1, g), Cd.Val.nil{}}} : Cd.Frame}
  +B = {Cd.Step.next{Cd.State{t7, t3, Con{F0, Cd.Step.apply.rest(True{}, Pd.plx(t1, xs), S.kfs(t1, fs, kf))}}} : Cd.Step}
  +C = {Cd.Step.next{Cd.State{t7, t3, Con{F0, S.kfs(t1, fs2, kf)}}} : Cd.Step}
  +K2 = {Con{F0, S.kfs(t1, fs2, kf)} : List<&2, Cd.Frame>}
  +E = {Cd.Step.eval(Gh.val(t1, x), K2) : Cd.Step}
  +v = K.rw(Gh.val(t1, x), K2)
  S3.go.raw(ds, kf, s, x, Con{S.Fr.fun{q, g}, fs2}, nf, hxw, ((h, hg, hw), apfs.ok(True{}, xs, fs, ds, hxs, hf)), Nat.max(v, w),
    Pk.hw.max(v, w, S.Bo(S.tms(s), kf), (%et : Pk.Hw(v, S.Bo(_, kf)); (%Equal.sym(Bk.Term, Cx.plugs(S.cx(fs), t5), Cx.plugs(S.cx(fs2), t2), apfs.tm(True{}, xs, fs, t2)) : Pk.Hw(v, S.Bo(_, kf));
          Bd.ret(Con{S.Fr.fun{q, g}, fs2}, ds, kf, Gh.val(t1, x), Gh.tm(x), ((h, hg, hw), apfs.ok(True{}, xs, fs, ds, hxs, hf)), Wd.val(x, ds, t1, hxw)) : Pk.Hw(v, S.Bo(Cx.plugs(S.cx(fs), t5), kf))) : Pk.Hw(v, S.Bo(S.tms(s), kf))), b0),
    K.ke.trans(t4, S.kst(ds, s, kf), A, E, w, v, k0,
      (%Equal.sym(Cd.Step, A, C, (%apfs.k(True{}, xs, t1, fs, kf) : {A == Cd.Step.next{Cd.State{t7, t3, Con{F0, _}}} : Cd.Step}; ap.raw(t4, t6, h, Gh.val(t1, g), Gh.val(t1, x), Pd.plx(t1, xs), S.kfs(t1, fs, kf)))) :
          K.KP(t4, _, E, v); (1n, {==}) : K.KP(t4, A, E, v))),
    rv.same(ds, s, fs, hf, t5, ea, et, Nat.add(Wt.gw(x), 2n+S.fw(fs2)), 0n,
      (%apfs.fw(True{}, xs, fs) : {S.mw(s) == 1n+Nat.add(Wt.gw(x), 2n+_) : Nat}; %ap.w2(t6, h, Wt.gw(x), Pd.wX(xs, S.fw(fs))) : {S.mw(s) == _ : Nat}; ew),
      S.al(fs2), apfs.al(True{}, xs, fs), Cx.plugs(S.cx(fs2), t2), apfs.tm(True{}, xs, fs, t2)))

# g takes the arguments x and xs
def ap(t: Bool, q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: Ki.No(S.isfin(s)), +hf: S.FsOk(fs, ds), +g: Gh.G, hg: Ki.Yes(Gh.full(g)), hw: Gh.wf(g, ds), +x: Gh.G, +xs: List<&2, Pd.AI>,
  ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, t, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)) : Nat}) -> S.Res<ds, kf, s>:
  match t q:
    case False{} +q0:
      ap.cal(ds, kf, s, fs, nf, hf, g, hg, hw, t, q0, x, xs, ha, w, b0, k0, ea, et, ew, Bo.or.r(Cd.Quan.is_dead(q0), True{}, {==}))
    case True{} Bk.Quan.Q0{}:
      ap.cal(ds, kf, s, fs, nf, hf, g, hg, hw, t, q, x, xs, ha, w, b0, k0, ea, et, ew, {==})
    case True{} Bk.Quan.Q1{}:
      ap.run(ds, kf, s, fs, nf, hf, g, hg, hw, q, x, xs, ha, w, b0, k0, ea, et, ew, {==})
    case True{} Bk.Quan.Q2{}:
      ap.run(ds, kf, s, fs, nf, hf, g, hg, hw, q, x, xs, ha, w, b0, k0, ea, et, ew, {==})

def r.app(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: Ki.Yes(Gh.full(g)), +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.app{t, q, x, xs}, fs}}>:
  ap(t, q, ds, kf, S.Cf.ret{g, Con{S.Fr.app{t, q, x, xs}, fs}}, fs, {==}, hf, g, hg, hw, x, xs, ha, K.rw2(Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{t, q, x}, xs}), S.kfs(Nv.Sigs.of(ds), fs, kf)),
    (+sg = Nv.Sigs.of(ds); +l = Pd.plx(sg, Con{Pd.AI{t, q, x}, xs}); +t2 = El.Term.spine(Pd.agx(Con{Pd.AI{t, q, x}, xs}), Gh.tm(g)); Bd.room(fs, ds, sg, kf, Nat.add(Wd.w(Gh.val(sg, g)), Wd.w(l)), t2, hf, Lin.le([Wd.w(Gh.val(sg, g)), Wd.w(l), Wd.pw(l), Siz.sz(Gh.tm(g)), Bd.asz(Pd.agx(Con{Pd.AI{t, q, x}, xs})), Siz.sz(t2)], [Lin.F{Lin.P{Lin.M{2n, Lin.V{0n}}, Lin.C{5n}}, Lin.M{5n, Lin.V{3n}}}, Lin.W{2n, Lin.V{1n}, Lin.V{2n}}, Lin.F{Lin.M{2n, Lin.V{2n}}, Lin.M{5n, Lin.V{4n}}}, Lin.W{5n, Lin.P{Lin.V{4n}, Lin.V{3n}}, Lin.V{5n}}], Lin.M{2n, Lin.P{Lin.V{0n}, Lin.V{1n}}}, Lin.M{5n, Lin.V{5n}}, (Wd.val(g, ds, Nv.Sigs.of(ds), hw), Wd.list.pw(l), Bd.plx.b(Con{Pd.AI{t, q, x}, xs}, sg, Bd.av.of(Con{Pd.AI{t, q, x}, xs}, t, ds, Nv.Sigs.of(ds), ha)), Siz.le.eq(Nat.add(Bd.asz(Pd.agx(Con{Pd.AI{t, q, x}, xs})), Siz.sz(Gh.tm(g))), Siz.sz(t2), Equal.sym(Nat, Siz.sz(t2), Nat.add(Bd.asz(Pd.agx(Con{Pd.AI{t, q, x}, xs})), Siz.sz(Gh.tm(g))), Bd.spine.sz(Pd.agx(Con{Pd.AI{t, q, x}, xs}), Gh.tm(g)))), {==})))), (0n, {==}), {==}, {==}, {==})

