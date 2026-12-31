# Naive: lists of arguments
# =========================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./calm.bend as Ca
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
    case True{} Con{Pd.AI{_, _, _}, _}:
      {==}
    case False{} Con{Pd.AI{_, _, _}, _}:
      {==}

def apfs.ok(-t: Bool, xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>, -ds: List<&2, Bk.Def>, h: S.AOk(xs, t, ds), hf: S.FsOk(fs, ds)) -> S.FsOk(apfs(t, xs, fs), ds):
  match xs:
    case Nil{}:
      hf
    case Con{Pd.AI{_, _, _}, _}:
      (h, hf)

def ap.step(-kd: List<&2, Cd.Def>, q: Bk.Quan, t: Bool, h: {Bool.or(Cd.Quan.is_dead(q), Bool.not(t)) == True{} : Bool}, -f: Cd.Val, -x: Cd.Val, -r: Cd.Val, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(kd, t, f, N.ar(Cd.Quan.is_dead(q), x, r), kf) == Cd.Step.app(kd, Cd.Quan.is_dead(q), f, x, Cd.Step.apply.rest(t, r, kf)) : Cd.Step}:
  match q t:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      K.ff({Cd.Step.apply(kd, True{}, f, N.ar(False{}, x, r), kf) == Cd.Step.app(kd, False{}, f, x, Cd.Step.apply.rest(True{}, r, kf)) : Cd.Step}, h)
    case Bk.Quan.Q2{} True{}:
      K.ff({Cd.Step.apply(kd, True{}, f, N.ar(False{}, x, r), kf) == Cd.Step.app(kd, False{}, f, x, Cd.Step.apply.rest(True{}, r, kf)) : Cd.Step}, h)

def ap.raw(-kd: List<&2, Cd.Def>, d: Bool, h: {d == False{} : Bool}, -f: Cd.Val, -x: Cd.Val, -r: Cd.Val, -kf: List<&2, Cd.Frame>) ->
  {Cd.Step.apply(kd, True{}, f, N.ar(d, x, r), kf) ==
    Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.app{d, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{f, Cd.Val.nil{}}}, Cd.Step.apply.rest(True{}, r, kf)}}} : Cd.Step}:
  match d:
    case False{}:
      {==}
    case True{}:
      K.ft({Cd.Step.apply(kd, True{}, f, N.ar(True{}, x, r), kf) ==
        Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.app{True{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{f, Cd.Val.nil{}}}, Cd.Step.apply.rest(True{}, r, kf)}}} : Cd.Step}, h)

def ap.w1(q: Bk.Quan, t: Bool, h: {Bool.or(Cd.Quan.is_dead(q), Bool.not(t)) == True{} : Bool}, -t0: Bool, +x: Gh.G, -xs: List<&2, Pd.AI>, -F: Nat) -> {S.aw(t, Con{Pd.AI{t0, q, x}, xs}, F) == 3n+S.aw(t, xs, F) : Nat}:
  match q t:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      K.ff({S.aw(True{}, Con{Pd.AI{t0, Bk.Quan.Q1{}, x}, xs}, F) == 3n+S.aw(True{}, xs, F) : Nat}, h)
    case Bk.Quan.Q2{} True{}:
      K.ff({S.aw(True{}, Con{Pd.AI{t0, Bk.Quan.Q2{}, x}, xs}, F) == 3n+S.aw(True{}, xs, F) : Nat}, h)

def ap.w2(d: Bool, h: {d == False{} : Bool}, +g: Nat, +b: Nat) -> {3n+Wt.ifw(d, b, Nat.add(g, b)) == 1n+Nat.add(g, 2n+b) : Nat}:
  match d:
    case True{}:
      K.ft({3n+b == 1n+Nat.add(g, 2n+b) : Nat}, h)
    case False{}:
      Equal.sym(Nat, 1n+Nat.add(g, 2n+b), 3n+Nat.add(g, b), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(g, 2n+b), 2n+Nat.add(g, b),
        Equal.trans(Nat, Nat.add(g, 2n+b), 1n+Nat.add(g, 1n+b), 2n+Nat.add(g, b), K.add_succ(g, 1n+b), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(g, 1n+b), 1n+Nat.add(g, b), K.add_succ(g, b)))))

def ap.ok1(q: Bk.Quan, t: Bool, -fx: Bool, h: {Bool.or(Cd.Quan.is_dead(q), Bool.not(t)) == True{} : Bool}, i: {Bool.or(True{} && t, Bool.or(Cd.Quan.is_dead(q), fx)) == True{} : Bool}) -> {Bool.or(Cd.Quan.is_dead(q), fx) == True{} : Bool}:
  match q t:
    case Bk.Quan.Q0{} _:
      {==}
    case Bk.Quan.Q1{} False{}:
      i
    case Bk.Quan.Q2{} False{}:
      i
    case Bk.Quan.Q1{} True{}:
      K.ff({fx == True{} : Bool}, h)
    case Bk.Quan.Q2{} True{}:
      K.ff({fx == True{} : Bool}, h)

def PA(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: S.Cf, -g: Gh.G, -t: Bool, -q: Bk.Quan, -x: Gh.G, -xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>, -w: Nat) -> Data:
  K.KE(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)), w)

# the same, with the frames before the last step
def PN(-ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -s: S.Cf, -g: Gh.G, -t: Bool, -q: Bk.Quan, -x: Gh.G, -xs: List<&2, Pd.AI>, -fs: List<&2, S.Fr>) -> Data:
  Ca.Last(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.apply.rest(t, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)))

# the call of g with x, which is dead or no raw value
def ap.cal(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, t, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)) : Nat}, +h: {Bool.or(Cd.Quan.is_dead(q), Bool.not(t)) == True{} : Bool}, +n1: PN(ds, kf, s, g, t, q, x, xs, fs)) -> S.Res<ds, kf, s>:
  ((hx, hxw), hxs) = ha
  +fs2 = apfs(t, xs, fs)
  +t2 = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  +ee = {Equal.trans(Cd.Step, Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), Cd.Step.apply.rest(t, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf))),
        Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs2, kf)), ap.step(Nv.Book.code(ds), q, t, h, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)),
        Equal.cong(List<&2, Cd.Frame>, Cd.Step, z => Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), z), Cd.Step.apply.rest(t, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs2, kf), apfs.k(t, xs, Nv.Sigs.of(ds), fs, kf))) : {Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)) == Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs2, kf)) : Cd.Step}}
  +hf2 = {apfs.ok(t, xs, fs, ds, hxs, hf) : S.FsOk(fs2, ds)}
  +n3 = {(%apfs.k(t, xs, Nv.Sigs.of(ds), fs, kf) : Ca.Last(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, S.Cf.cal{g, q, x, fs2}, kf), _); (%ee : Ca.Last(Nv.Book.code(ds), S.kst(ds, s, kf), _, Cd.Step.apply.rest(t, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf))); n1)) : Ca.Last(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, S.Cf.cal{g, q, x, fs2}, kf), S.kfs(Nv.Sigs.of(ds), fs2, kf))}
  S.Res.go{S.Cf.cal{g, q, x, fs2}, nf, (hg, hw, ap.ok1(q, t, Gh.full(x), h, hx), hxw, hf2), w, Bd.bl(w, ds, s, S.Cf.cal{g, q, x, fs2}, kf, b0),
    K.ke.eq(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)), Cd.Step.app(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs2, kf)), w,
      ee, k0),
    rv.same(ds, s, fs, hf, El.Term.spine(Pd.agx(xs), t2), ea, et, 1n+S.fw(fs2), 1n,
      Equal.trans(Nat, S.mw(s), S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)), 3n+S.fw(fs2), ew, Equal.trans(Nat, S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)), 3n+S.aw(t, xs, S.fw(fs)), 3n+S.fw(fs2), ap.w1(q, t, h, t, x, xs, S.fw(fs)),
        Equal.cong(Nat, Nat, n => 3n+n, S.aw(t, xs, S.fw(fs)), S.fw(fs2), apfs.fw(t, xs, fs)))),
      S.al(fs2), apfs.al(t, xs, fs), Cx.plugs(S.cx(fs2), t2), apfs.tm(t, xs, fs, t2)), (fs2, (hf2, S.near.last(Nv.Book.code(ds), S.kst(ds, s, kf), S.kst(ds, S.Cf.cal{g, q, x, fs2}, kf), S.kfs(Nv.Sigs.of(ds), fs2, kf), n3))),
    S.mid.fr(ds, kf, S.kst(ds, s, kf), S.kst(ds, S.Cf.cal{g, q, x, fs2}, kf), fs2, hf2, n3)}

# x is raw, and runs
def ap.run(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +g: Gh.G, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>,
  +ha: S.AOk(Con{Pd.AI{True{}, q, x}, xs}, True{}, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, True{}, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, +et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(True{}, Con{Pd.AI{True{}, q, x}, xs}, S.fw(fs)) : Nat}, +h: {Cd.Quan.is_dead(q) == False{} : Bool}, n2: Ca.Stays(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), True{}, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)))) -> S.Res<ds, kf, s>:
  ((hx, +hxw), +hxs) = ha
  +fs2 = apfs(True{}, xs, fs)
  +t2 = {Bk.Term.App{q, Gh.tm(g), Gh.tm(x)} : Bk.Term}
  +A = {Cd.Step.apply(Nv.Book.code(ds), True{}, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)) : Cd.Step}
  +F0 = {Cd.Frame{Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), g), Cd.Val.nil{}}} : Cd.Frame}
  +B = {Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), x), Cd.Val.nil{}}, Con{F0, Cd.Step.apply.rest(True{}, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf))}}} : Cd.Step}
  +C = {Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), x), Cd.Val.nil{}}, Con{F0, S.kfs(Nv.Sigs.of(ds), fs2, kf)}}} : Cd.Step}
  +K2 = {Con{F0, S.kfs(Nv.Sigs.of(ds), fs2, kf)} : List<&2, Cd.Frame>}
  +E = {Cd.Step.eval(Gh.val(Nv.Sigs.of(ds), x), K2) : Cd.Step}
  +v = K.rw(Gh.val(Nv.Sigs.of(ds), x), K2)
  S3.go.raw(ds, kf, s, x, Con{S.Fr.fun{q, g}, fs2}, nf, hxw, ((h, hg, hw), apfs.ok(True{}, xs, fs, ds, hxs, hf)), Nat.max(v, w),
    Pk.hw.max(v, w, S.Bo(S.tms(s), kf), (%et : Pk.Hw(v, S.Bo(_, kf)); (%Equal.sym(Bk.Term, Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), t2)), Cx.plugs(S.cx(fs2), t2), apfs.tm(True{}, xs, fs, t2)) : Pk.Hw(v, S.Bo(_, kf));
          Bd.ret(Con{S.Fr.fun{q, g}, fs2}, ds, kf, Gh.val(Nv.Sigs.of(ds), x), Gh.tm(x), ((h, hg, hw), apfs.ok(True{}, xs, fs, ds, hxs, hf)), Wd.val(x, ds, Nv.Sigs.of(ds), hxw)) : Pk.Hw(v, S.Bo(Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), t2)), kf))) : Pk.Hw(v, S.Bo(S.tms(s), kf))), b0),
    K.ke.trans(Nv.Book.code(ds), S.kst(ds, s, kf), A, E, w, v, k0,
      (%Equal.sym(Cd.Step, A, C, Equal.trans(Cd.Step, A, B, C, ap.raw(Nv.Book.code(ds), Cd.Quan.is_dead(q), h, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)),
          Equal.cong(List<&2, Cd.Frame>, Cd.Step, z => Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), x), Cd.Val.nil{}}, Con{F0, z}}}, Cd.Step.apply.rest(True{}, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs2, kf), apfs.k(True{}, xs, Nv.Sigs.of(ds), fs, kf)))) :
          K.KP(Nv.Book.code(ds), _, E, v); (1n, {==}) : K.KP(Nv.Book.code(ds), A, E, v))),
    rv.same(ds, s, fs, hf, El.Term.spine(Pd.agx(xs), t2), ea, et, Nat.add(Wt.gw(x), 2n+S.fw(fs2)), 0n,
      Equal.trans(Nat, S.mw(s), S.aw(True{}, Con{Pd.AI{True{}, q, x}, xs}, S.fw(fs)), 1n+Nat.add(Wt.gw(x), 2n+S.fw(fs2)), ew, Equal.trans(Nat, S.aw(True{}, Con{Pd.AI{True{}, q, x}, xs}, S.fw(fs)), 1n+Nat.add(Wt.gw(x), 2n+Pd.wX(xs, S.fw(fs))), 1n+Nat.add(Wt.gw(x), 2n+S.fw(fs2)),
        ap.w2(Cd.Quan.is_dead(q), h, Wt.gw(x), Pd.wX(xs, S.fw(fs))), Equal.cong(Nat, Nat, n => 1n+Nat.add(Wt.gw(x), 2n+n), Pd.wX(xs, S.fw(fs)), S.fw(fs2), apfs.fw(True{}, xs, fs)))),
      S.al(fs2), apfs.al(True{}, xs, fs), Cx.plugs(S.cx(fs2), t2), apfs.tm(True{}, xs, fs, t2)),
    S.mid.fr(ds, kf, S.kst(ds, s, kf), E, Con{S.Fr.fun{q, g}, fs2}, ((h, hg, hw), apfs.ok(True{}, xs, fs, ds, hxs, hf)), Ca.last.trans(Nv.Book.code(ds), S.kst(ds, s, kf), A, E, K2, n2, (%Equal.sym(Cd.Step, A, C, Equal.trans(Cd.Step, A, B, C, ap.raw(Nv.Book.code(ds), Cd.Quan.is_dead(q), h, Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)),
          Equal.cong(List<&2, Cd.Frame>, Cd.Step, z => Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{Gh.val(Nv.Sigs.of(ds), x), Cd.Val.nil{}}, Con{F0, z}}}, Cd.Step.apply.rest(True{}, Pd.plx(Nv.Sigs.of(ds), xs), S.kfs(Nv.Sigs.of(ds), fs, kf)), S.kfs(Nv.Sigs.of(ds), fs2, kf), apfs.k(True{}, xs, Nv.Sigs.of(ds), fs, kf)))) : Ca.Last(Nv.Book.code(ds), _, E, K2); (0n, ({==}, ({==}, {==})))))))

# g takes the arguments x and xs
def ap(t: Bool, q: Bk.Quan, +ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +s: S.Cf, +fs: List<&2, S.Fr>, nf: {S.isfin(s) == False{} : Bool}, +hf: S.FsOk(fs, ds), +g: Gh.G, hg: {Gh.full(g) == True{} : Bool}, hw: Gh.wf(g, ds), +x: Gh.G, +xs: List<&2, Pd.AI>,
  ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds), +w: Nat, +b0: Pk.Hw(w, S.Bo(S.tms(s), kf)), k0: PA(ds, kf, s, g, t, q, x, xs, fs, w), ea: {S.al(fs) == S.als(s) : Bool}, et: {Cx.plugs(S.cx(fs), El.Term.spine(Pd.agx(xs), Bk.Term.App{q, Gh.tm(g), Gh.tm(x)})) == S.tms(s) : Bk.Term},
  ew: {S.mw(s) == S.aw(t, Con{Pd.AI{t, q, x}, xs}, S.fw(fs)) : Nat}, n1: PN(ds, kf, s, g, t, q, x, xs, fs), n2: Ca.Stays(Nv.Book.code(ds), S.kst(ds, s, kf), Cd.Step.apply(Nv.Book.code(ds), t, Gh.val(Nv.Sigs.of(ds), g), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), S.kfs(Nv.Sigs.of(ds), fs, kf)))) -> S.Res<ds, kf, s>:
  match t q:
    case False{} +q0:
      ap.cal(ds, kf, s, fs, nf, hf, g, hg, hw, False{}, q0, x, xs, ha, w, b0, k0, ea, et, ew, Bo.or.r(Cd.Quan.is_dead(q0), True{}, {==}), n1)
    case True{} Bk.Quan.Q0{}:
      ap.cal(ds, kf, s, fs, nf, hf, g, hg, hw, True{}, Bk.Quan.Q0{}, x, xs, ha, w, b0, k0, ea, et, ew, {==}, n1)
    case True{} Bk.Quan.Q1{}:
      ap.run(ds, kf, s, fs, nf, hf, g, hg, hw, Bk.Quan.Q1{}, x, xs, ha, w, b0, k0, ea, et, ew, {==}, n2)
    case True{} Bk.Quan.Q2{}:
      ap.run(ds, kf, s, fs, nf, hf, g, hg, hw, Bk.Quan.Q2{}, x, xs, ha, w, b0, k0, ea, et, ew, {==}, n2)

def r.app(+ds: List<&2, Bk.Def>, +kf: List<&2, Cd.Frame>, +g: Gh.G, +fs: List<&2, S.Fr>, +hg: {Gh.full(g) == True{} : Bool}, +hw: Gh.wf(g, ds), +hf: S.FsOk(fs, ds), +t: Bool, +q: Bk.Quan, +x: Gh.G, +xs: List<&2, Pd.AI>, +ha: S.AOk(Con{Pd.AI{t, q, x}, xs}, t, ds)) -> S.Res<ds, kf, S.Cf.ret{g, Con{S.Fr.app{t, q, x, xs}, fs}}>:
  ap(t, q, ds, kf, S.Cf.ret{g, Con{S.Fr.app{t, q, x, xs}, fs}}, fs, {==}, hf, g, hg, hw, x, xs, ha, K.rw2(Gh.val(Nv.Sigs.of(ds), g), Pd.plx(Nv.Sigs.of(ds), Con{Pd.AI{t, q, x}, xs}), S.kfs(Nv.Sigs.of(ds), fs, kf)),
    Bd.apply(fs, ds, kf, g, Con{Pd.AI{t, q, x}, xs}, hf, Wd.val(g, ds, Nv.Sigs.of(ds), hw), Bd.av.of(Con{Pd.AI{t, q, x}, xs}, t, ds, Nv.Sigs.of(ds), ha)), (0n, {==}), {==}, {==}, {==}, (0n, ({==}, ({==}, {==}))), (1n, ({==}, {==})))
