# Naive: a frame of a right state goes on with types
# ==================================================
#
# FACT frame.at: f is a frame of the state of a Cf that is right, over the frames rest. Then f takes a type, or a list of types when it waits for the arguments
# of a call: with it, f and rest are the state of a Cf that is right.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./state.bend as S
import ./sigs.bend as Sg

def Fms() -> Data:
  List<&2, Cd.Frame>

def MF() -> Data:
  Maybe<&2, List<&2, Cd.Frame>>

# Gifts
# -----

# n types and one more
def Types(n: Nat) -> Cd.Val:
  match n:
    case 0n:
      Cd.Val.con{Cd.Val.opq{}, Cd.Val.nil{}}
    case 1n+p:
      Cd.Val.con{Cd.Val.opq{}, Types(p)}

type Gift is Data:
  Gift.term{}
  Gift.list{n: Nat}

def Gift.val(g: Gift) -> Cd.Val:
  match g:
    case Gift.term{}:
      Cd.Val.opq{}
    case Gift.list{n}:
      Types(n)

# c gives a value to its frames
def Gives(c: S.Cf) -> Bool:
  match c:
    case S.Cf.ret{_, _}:
      True{}
    case S.Cf.sp{_, _, _, _, _, _, _, _}:
      True{}
    case _:
      False{}

# the frame f over rest takes a gift
def At(-ds: List<&2, Bk.Def>, -f: Cd.Frame, -rest: Fms()) -> Data:
  Sigma<&2, &2, Gift, g => Sigma<&2, &2, S.Cf, c => K.P2(S.Ok(c, ds), K.P2({Gives(c) == True{} : Bool}, {S.kst(ds, c, Nil{}) == Cd.Step.ret(Gift.val(g), Con{f, rest}) : Cd.Step}))>>

def Type.g() -> Gh.G:
  Gh.G.opq{Bk.Term.Typ{Bk.Term.Lab{Nil{}}}}

# Lists
# -----

def hd(fs: Fms(), z: Cd.Frame) -> Cd.Frame:
  match fs:
    case Con{f, _}:
      f
    case Nil{}:
      z

def tl(fs: Fms()) -> Fms():
  match fs:
    case Con{_, r}:
      r
    case Nil{}:
      Nil{}

def is_nil(fs: Fms()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.no(-X: Type, top: Fms(), -f: Cd.Frame, -rest: Fms(), e: {Nil{} == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> X:
  match top:
    case Nil{}:
      K.ft(X, Equal.cong(Fms(), Bool, z => is_nil(z), Nil{}, Con{f, rest}, e))
    case Con{+g, +more}:
      K.ft(X, Equal.cong(Fms(), Bool, z => is_nil(z), Nil{}, Con{g, List.append(&2, Cd.Frame, more, Con{f, rest})}, e))

def none.no(-X: Type, -fs: Fms(), e: {None{} == Some{fs} : MF()}) -> X:
  K.halt.no(X, fs, e)

def un(m: MF(), z: Fms()) -> Fms():
  match m:
    case Some{x}:
      x
    case None{}:
      z

def some.inj(-a: Fms(), -b: Fms(), e: {Some{a} == Some{b} : MF()}) -> {a == b : Fms()}:
  Equal.cong(MF(), Fms(), z => un(z, a), Some{a}, Some{b}, e)

# where f is in a list of the frames below
def In(-ds: List<&2, Bk.Def>, -fs: Fms(), -f: Cd.Frame, -rest: Fms()) -> Type:
  @+top: Fms() -> {fs == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()} -> At(ds, f, rest)

def one(top: Fms(), -ds: List<&2, Bk.Def>, +g: Cd.Frame, +fs: Fms(), +f: Cd.Frame, +rest: Fms(), +e: {Con{g, fs} == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}, a: At(ds, g, fs), ih: In(ds, fs, f, rest)) -> At(ds, f, rest):
  match top:
    case Nil{}:
      %Equal.cong(Fms(), Cd.Frame, z => hd(z, g), Con{g, fs}, Con{f, rest}, e) : At(ds, _, rest)
      %Equal.cong(Fms(), Fms(), z => tl(z), Con{g, fs}, Con{f, rest}, e) : At(ds, g, _)
      a
    case Con{+t, +more}:
      ih(more, Equal.cong(Fms(), Fms(), z => tl(z), Con{g, fs}, Con{t, List.append(&2, Cd.Frame, more, Con{f, rest})}, e))

# The arguments of a call
# -----------------------

def qq(d: Bool) -> Bk.Quan:
  match d:
    case True{}:
      Bk.Quan.Q0{}
    case False{}:
      Bk.Quan.Q1{}

def qq.dead(d: Bool) -> {Cd.Quan.is_dead(qq(d)) == d : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

# a type for each argument; fl: which of them are dead
def tys(fl: List<&2, Bool>) -> Gh.G:
  match fl:
    case Nil{}:
      Gh.G.nil{}
    case Con{d, rest}:
      Gh.G.arg{qq(d), Type.g(), tys(rest)}

def tys.dl(fl: List<&2, Bool>) -> {S.dl(tys(fl)) == fl : List<&2, Bool>}:
  match fl:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Bool, Cd.Quan.is_dead(qq(d)), d, qq.dead(d)) : {Con{_, S.dl(tys(rest))} == Con{d, rest} : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{d, z}, S.dl(tys(rest)), rest, tys.dl(rest))

def tys.rln(fl: List<&2, Bool>) -> {S.rln(tys(fl)) == S.bln(fl) : Nat}:
  match fl:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, S.rln(tys(rest)), S.bln(rest), tys.rln(rest))

def or.t(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def tys.wa(fl: List<&2, Bool>, -ds: List<&2, Bk.Def>) -> Gh.wa(tys(fl), ds):
  match fl:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      (or.t(Cd.Quan.is_dead(qq(d))), ({==}, tys.wa(rest, ds)))

def tys.lst(fl: List<&2, Bool>, +sg: Nm.Trie<Nv.Sig>) -> {Cd.Val.con{Cd.Val.opq{}, S.lst(sg, tys(fl))} == Types(S.bln(fl)) : Cd.Val}:
  match fl:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{Cd.Val.opq{}, z}, Cd.Val.con{Cd.Val.opq{}, S.lst(sg, tys(rest))}, Types(S.bln(rest)), tys.lst(rest, sg))

# the frames of the arguments rs, after those that fl says and one more
def spf.c(+k: List<&2, Word(8n)>, +v: Bk.Term, +d: Bool, +fl: List<&2, Bool>, +rs: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>) -> S.Cf:
  S.Cf.sp{k, v, qq(d), Type.g(), tys(fl), rs, es, fs}

def spf.ok(-ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +d: Bool, +fl: List<&2, Bool>, +rs: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>, hd: S.DefOk(ds, k, v), hs: Gh.we(es, ds), hf: S.FsOk(fs, ds), hc: S.CntOk(S.bln(fl), rs, v)) -> S.Ok(spf.c(k, v, d, fl, rs, es, fs), ds):
  (hd, ((or.t(Cd.Quan.is_dead(qq(d))), ({==}, tys.wa(fl, ds))), (hs, (hf, (%Equal.sym(Nat, S.rln(tys(fl)), S.bln(fl), tys.rln(fl)) : S.CntOk(_, rs, v); hc)))))

def spf.kst(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +d: Bool, +fl: List<&2, Bool>, +rs: List<&2, S.SI>, +es: Gh.G, +fs: List<&2, S.Fr>) ->
  {S.kst(ds, spf.c(k, v, d, fl, rs, es, fs), Nil{}) == Cd.Step.ret(Types(S.bln(fl)), S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) : Cd.Step}:
  %tys.lst(fl, Nv.Sigs.of(ds)) : {S.kst(ds, spf.c(k, v, d, fl, rs, es, fs), Nil{}) == Cd.Step.ret(_, S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) : Cd.Step}
  %Equal.sym(Bool, Cd.Quan.is_dead(qq(d)), d, qq.dead(d)) :
    {Cd.Step.ret(Cd.Val.con{Cd.Val.opq{}, S.lst(Nv.Sigs.of(ds), tys(fl))}, S.spf(Nv.Sigs.of(ds), rs, es, k, Con{_, S.dl(tys(fl))}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})))
      == Cd.Step.ret(Cd.Val.con{Cd.Val.opq{}, S.lst(Nv.Sigs.of(ds), tys(fl))}, S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) : Cd.Step}
  %Equal.sym(List<&2, Bool>, S.dl(tys(fl)), fl, tys.dl(fl)) :
    {Cd.Step.ret(Cd.Val.con{Cd.Val.opq{}, S.lst(Nv.Sigs.of(ds), tys(fl))}, S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, _}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})))
      == Cd.Step.ret(Cd.Val.con{Cd.Val.opq{}, S.lst(Nv.Sigs.of(ds), tys(fl))}, S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))) : Cd.Step}
  {==}

def cnt.s(+a: Nat, +r: Nat, -v: Bk.Term, h: S.Few(Nat.add(a, 1n+r), v)) -> S.Few(1n+Nat.add(a, r), v):
  %K.add_succ(a, r) : S.Few(_, v)
  h

def spf.in(rs: List<&2, S.SI>, top: Fms(), +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +d: Bool, +fl: List<&2, Bool>, +es: Gh.G, +fs: List<&2, S.Fr>, +hd: S.DefOk(ds, k, v), +hs: Gh.we(es, ds), +hf: S.FsOk(fs, ds), +hc: S.CntOk(S.bln(fl), rs, v),
  +f: Cd.Frame, +rest: Fms(), e: {S.spf(Nv.Sigs.of(ds), rs, es, k, Con{d, fl}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}, ih: In(ds, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), f, rest)) -> At(ds, f, rest):
  match rs:
    case Nil{}:
      one(top, ds, Cd.Frame{Nv.Spine.call(Con{d, fl}, Nv.Atom.e(), 1n, k, Nil{}), Cd.Val.nil{}}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), f, rest, e,
        (Gift.list{S.bln(fl)}, (spf.c(k, v, d, fl, Nil{}, es, fs), (spf.ok(ds, k, v, d, fl, Nil{}, es, fs, hd, hs, hf, hc), ({==}, spf.kst(ds, k, v, d, fl, Nil{}, es, fs))))), ih)
    case Con{S.SI{+q, +x}, +r}:
      +sis = {Con{S.SI{q, x}, r} : List<&2, S.SI>}
      one(top, ds, S.kf.x(Nv.Sigs.of(ds), Nv.Spine.next(), Cd.Quan.is_dead(q), x, es), S.spf(Nv.Sigs.of(ds), r, es, k, Con{Cd.Quan.is_dead(q), Con{d, fl}}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), f, rest, e,
        (Gift.list{S.bln(fl)}, (spf.c(k, v, d, fl, sis, es, fs), (spf.ok(ds, k, v, d, fl, sis, es, fs, hd, hs, hf, hc), ({==}, spf.kst(ds, k, v, d, fl, sis, es, fs))))),
        +more => e2 => spf.in(r, more, ds, k, v, Cd.Quan.is_dead(q), Con{d, fl}, es, fs, hd, hs, hf, cnt.s(S.bln(fl), S.sln(r), v, hc), f, rest, e2, ih))

def dl.bln(R: Gh.G) -> {S.bln(S.dl(R)) == S.rln(R) : Nat}:
  match R:
    case Gh.G.arg{_, _, +b}:
      Equal.cong(Nat, Nat, z => 1n+z, S.bln(S.dl(b)), S.rln(b), dl.bln(b))
    case Gh.G.opq{_}:
      {==}
    case Gh.G.fun{_, _}:
      {==}
    case Gh.G.par{_, _, _, _, _}:
      {==}
    case Gh.G.bad{_}:
      {==}
    case Gh.G.thk{_, _}:
      {==}
    case Gh.G.lab{_}:
      {==}
    case Gh.G.rfl{}:
      {==}
    case Gh.G.tup{_, _, _}:
      {==}
    case Gh.G.ref{_, _}:
      {==}
    case Gh.G.nil{}:
      {==}
    case Gh.G.con{_, _, _}:
      {==}

def kf.let(+sg: Nm.Trie<Nv.Sig>, +q: Bk.Quan, +f0: Bk.Term, +es: Gh.G) -> Cd.Frame:
  +o = Nv.Term.out(sg, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})
  Cd.Frame{Nv.Lam.bind(None{}, q, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o)), P.en1(P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(sg, es)))}

def kf.rwt(+sg: Nm.Trie<Nv.Sig>, +f0: Bk.Term, +es: Gh.G) -> Cd.Frame:
  +o = S.xo(sg, f0, es)
  Cd.Frame{Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(o)}}, S.xe(o, Gh.val(sg, es))}

def slot.at(g: Cd.Frame, -w: Cd.Val, -ks: Fms(), -fs: Fms(), e: {K.Step.frames(Cd.Step.ret(w, Con{g, ks})) == Some{fs} : MF()}) -> {ks == fs : Fms()}:
  match g:
    case Cd.Frame{_, _}:
      some.inj(ks, fs, e)

# The frames of the state
# -----------------------

# the frame g over the frames of fs is that of the Fr h
def term.at(+ds: List<&2, Bk.Def>, +h: S.Fr, +fs: List<&2, S.Fr>, +g: Cd.Frame, +ks: Fms(), ho: S.FrOk(h, ds), hf: S.FsOk(fs, ds), e: {S.kfr(Nv.Sigs.of(ds), h, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) == Con{g, ks} : Fms()}) -> At(ds, g, ks):
  (Gift.term{}, (S.Cf.ret{Type.g(), Con{h, fs}}, (({==}, ({==}, (ho, hf))), ({==}, Equal.cong(Fms(), Cd.Step, z => Cd.Step.ret(Cd.Val.opq{}, z), S.kfr(Nv.Sigs.of(ds), h, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), Con{g, ks}, e)))))

def fs.in(fs: List<&2, S.Fr>, top: Fms(), +ds: List<&2, Bk.Def>, +hf: S.FsOk(fs, ds), +f: Cd.Frame, +rest: Fms(), +e: {S.kfs(Nv.Sigs.of(ds), fs, Nil{}) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()}) -> At(ds, f, rest):
  match fs:
    case Nil{}:
      nil.no(At(ds, f, rest), top, f, rest, e)
    case Con{S.Fr.sl{+k, +v, +R, +q, +rs, +es}, +more}:
      (+ho, +hm) = hf
      (_, (hd, (_, (hs, hc)))) = ho
      +ks = S.spf(Nv.Sigs.of(ds), rs, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), more, Nil{}))
      one(top, ds, S.kf.slot(R, Nv.Sigs.of(ds)), ks, f, rest, e, term.at(ds, S.Fr.sl{k, v, R, q, rs, es}, more, S.kf.slot(R, Nv.Sigs.of(ds)), ks, ho, hm, {==}),
        +t2 => e2 => spf.in(rs, t2, ds, k, v, Cd.Quan.is_dead(q), S.dl(R), es, more, hd, hs, hm, (%Equal.sym(Nat, S.bln(S.dl(R)), S.rln(R), dl.bln(R)) : S.CntOk(_, rs, v); hc), f, rest, e2, +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3)))
    case Con{S.Fr.arg{+q, +x, +es}, +more}:
      (+ho, +hm) = hf
      +g = S.kf.x(Nv.Sigs.of(ds), Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Quan.is_dead(q), x, es)
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.arg{q, x, es}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.fun{+q, +f0}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(Nv.Sigs.of(ds), f0))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.fun{q, f0}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.fun0{+q, +k, +v}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.call{k, [Nv.Atom.flag(Cd.Quan.is_dead(q)), Cd.Atom.loc{0n}]}, Cd.Val.nil{}} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.fun0{q, k, v}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.app{+t, +q, +x, +xs}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.app{t, q, x, xs}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.let{+q, +f0, +es}, +more}:
      (+ho, +hm) = hf
      +g = kf.let(Nv.Sigs.of(ds), q, f0, es)
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.let{q, f0, es}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.tupb{+q, +b, +es}, +more}:
      (+ho, +hm) = hf
      +g = S.kf.x(Nv.Sigs.of(ds), Cd.Code.pair_b(q), False{}, b, es)
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.tupb{q, b, es}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.tupa{+q, +a}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.pair_b(q), P.en1(Gh.val(Nv.Sigs.of(ds), a))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.tupa{q, a}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.rawb{+q, +b}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.pair_a(q), P.en1(Gh.val(Nv.Sigs.of(ds), b))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.rawb{q, b}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.rwt{+P0, +f0, +es}, +more}:
      (+ho, +hm) = hf
      +g = kf.rwt(Nv.Sigs.of(ds), f0, es)
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.rwt{P0, f0, es}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.minb{+b, +es}, +more}:
      (+ho, +hm) = hf
      +g = S.kf.x(Nv.Sigs.of(ds), Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, False{}, b, es)
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.minb{b, es}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.mina{+a}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, P.en1(Gh.val(Nv.Sigs.of(ds), a))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.mina{a}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))
    case Con{S.Fr.start{+x}, +more}:
      (+ho, +hm) = hf
      +g = {Cd.Frame{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, P.en1(Gh.val(Nv.Sigs.of(ds), x))} : Cd.Frame}
      one(top, ds, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), f, rest, e, term.at(ds, S.Fr.start{x}, more, g, S.kfs(Nv.Sigs.of(ds), more, Nil{}), ho, hm, {==}), +t3 => e3 => fs.in(more, t3, ds, hm, f, rest, e3))

# the frames after a value has gone to the first one
def ret.at(h: S.Fr, +ds: List<&2, Bk.Def>, +w: Cd.Val, +fs: List<&2, S.Fr>, ho: S.FrOk(h, ds), +hf: S.FsOk(fs, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(),
  +e: {K.Step.frames(Cd.Step.ret(w, S.kfr(Nv.Sigs.of(ds), h, S.kfs(Nv.Sigs.of(ds), fs, Nil{})))) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : MF()}) -> At(ds, f, rest):
  match h:
    case S.Fr.sl{+k, +v, +R, +q, +rs, +es}:
      (_, (hd, (_, (hs, hc)))) = ho
      +ks = S.spf(Nv.Sigs.of(ds), rs, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}))
      spf.in(rs, top, ds, k, v, Cd.Quan.is_dead(q), S.dl(R), es, fs, hd, hs, hf, (%Equal.sym(Nat, S.bln(S.dl(R)), S.rln(R), dl.bln(R)) : S.CntOk(_, rs, v); hc), f, rest,
        slot.at(S.kf.slot(R, Nv.Sigs.of(ds)), w, ks, List.append(&2, Cd.Frame, top, Con{f, rest}), e), +t3 => e3 => fs.in(fs, t3, ds, hf, f, rest, e3))
    case S.Fr.arg{_, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.fun{_, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.fun0{_, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.app{_, _, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.let{_, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.tupb{_, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.tupa{_, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.rawb{_, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.rwt{_, _, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.minb{_, _}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.mina{_}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Fr.start{_}:
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))

def if.fr(b: Bool, -c: Cd.Code, -e: Cd.Val, -kf: Fms(), -fs: Fms(), e1: {K.Step.frames(Cd.Step.if(b, Cd.State{c, e, kf})) == Some{fs} : MF()}) -> {kf == fs : Fms()}:
  match b:
    case True{}:
      some.inj(kf, fs, e1)
    case False{}:
      none.no({kf == fs : Fms()}, fs, e1)

def call.fr(d: Maybe<&2, Cd.Def>, -vs: Cd.Val, -kf: Fms(), -fs: Fms(), e1: {K.Step.frames(Cd.Step.call(d, vs, kf)) == Some{fs} : MF()}) -> {kf == fs : Fms()}:
  match d:
    case Some{Cd.Def.fun{_, _, _}}:
      some.inj(kf, fs, e1)
    case Some{Cd.Def.run{_, _}}:
      none.no({kf == fs : Fms()}, fs, e1)
    case None{}:
      none.no({kf == fs : Fms()}, fs, e1)

def pap.fr(ok: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +vs: Cd.Val, +d: Bool, +x: Cd.Val, -kf: Fms(), -fs: Fms(), e1: {K.Step.frames(Cd.Step.app.pap(ok, kd, k, vs, d, x, kf)) == Some{fs} : MF()}) -> {kf == fs : Fms()}:
  match ok:
    case True{}:
      call.fr(Cd.Def.find(kd, k), Cd.Val.append(vs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf, fs, e1)
    case False{}:
      none.no({kf == fs : Fms()}, fs, e1)

def app.fr(+kd: List<&2, Cd.Def>, +d: Bool, g: Cd.Val, +x: Cd.Val, -kf: Fms(), -fs: Fms(), e1: {K.Step.frames(Cd.Step.app(kd, d, g, x, kf)) == Some{fs} : MF()}) -> {kf == fs : Fms()}:
  match g:
    case Cd.Val.fun{+d2, +c, +vs}:
      if.fr(Cd.Bool.is_eq(d, d2), c, Cd.Val.snoc(vs, x), kf, fs, e1)
    case Cd.Val.pap{+k, +d2, +vs}:
      pap.fr(Cd.Bool.is_eq(d, d2), kd, k, vs, d, x, kf, fs, e1)
    case Cd.Val.lab{_}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.rfl{}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.opq{}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.tup{_, _, _}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.exp{_, _}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.nil{}:
      none.no({kf == fs : Fms()}, fs, e1)
    case Cd.Val.con{_, _}:
      none.no({kf == fs : Fms()}, fs, e1)

# FACT
def frame.at(c: S.Cf, +ds: List<&2, Bk.Def>, +ok: S.Ok(c, ds), +top: Fms(), +f: Cd.Frame, +rest: Fms(), +e: {K.Step.frames(S.kst(ds, c, Nil{})) == Some{List.append(&2, Cd.Frame, top, Con{f, rest})} : MF()}) -> At(ds, f, rest):
  match c:
    case S.Cf.ev{_, _, +fs}:
      (_, hf) = ok
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.bd{_, +fs}:
      fs.in(fs, top, ds, ok, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.sa{+u, +es, +k, +v, +rs, +fs}:
      (hd, (hs, (+hf, (+d, (+b, (+r, (+es1, hc))))))) = ok
      spf.in(rs, top, ds, k, v, d, b, es, fs, hd, hs, hf, hc, f, rest,
        (%Equal.cong(Nv.Spine, List<&2, Bool>, z => S.spd(z), S.spn(S.xo(Nv.Sigs.of(ds), u, es)), Nv.Spine.of{k, Con{d, b}, r}, es1) :
            {S.spf(Nv.Sigs.of(ds), rs, es, k, _, S.kfs(Nv.Sigs.of(ds), fs, Nil{})) == List.append(&2, Cd.Frame, top, Con{f, rest}) : Fms()};
          some.inj(S.spf(Nv.Sigs.of(ds), rs, es, k, S.spd(S.spn(S.xo(Nv.Sigs.of(ds), u, es))), S.kfs(Nv.Sigs.of(ds), fs, Nil{})), List.append(&2, Cd.Frame, top, Con{f, rest}), e)),
        +t3 => e3 => fs.in(fs, t3, ds, hf, f, rest, e3))
    case S.Cf.sp{_, _, _, _, _, Nil{}, _, +fs}:
      (_, (_, (_, (hf, _)))) = ok
      fs.in(fs, top, ds, hf, f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.sp{+k, +v, +q, _, +R, Con{S.SI{+q1, +x}, +r}, +es, +fs}:
      (hd, (_, (hs, (+hf, hc)))) = ok
      spf.in(r, top, ds, k, v, Cd.Quan.is_dead(q1), Con{Cd.Quan.is_dead(q), S.dl(R)}, es, fs, hd, hs, hf,
        (%Equal.sym(Nat, S.bln(S.dl(R)), S.rln(R), dl.bln(R)) : S.Few(1n+Nat.add(_, S.sln(r)), v); cnt.s(S.rln(R), S.sln(r), v, hc)), f, rest,
        some.inj(S.spf(Nv.Sigs.of(ds), r, es, k, Con{Cd.Quan.is_dead(q1), Con{Cd.Quan.is_dead(q), S.dl(R)}}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), List.append(&2, Cd.Frame, top, Con{f, rest}), e),
        +t3 => e3 => fs.in(fs, t3, ds, hf, f, rest, e3))
    case S.Cf.ret{_, Nil{}}:
      none.no(At(ds, f, rest), List.append(&2, Cd.Frame, top, Con{f, rest}), e)
    case S.Cf.ret{+g, Con{+h, +fs}}:
      (_, (_, (ho, hf))) = ok
      ret.at(h, ds, Gh.val(Nv.Sigs.of(ds), g), fs, ho, hf, top, f, rest, e)
    case S.Cf.tp{Bk.Quan.Q0{}, +a, +b, +fs}:
      (ha, (_, hf)) = ok
      fs.in(Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, top, ds, (({==}, ha), hf), f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), Con{S.Fr.tupa{Bk.Quan.Q0{}, a}, fs}, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.tp{Bk.Quan.Q1{}, +a, +b, +fs}:
      (_, (hb, hf)) = ok
      fs.in(Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, top, ds, (({==}, hb), hf), f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q1{}, b}, fs}, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.tp{Bk.Quan.Q2{}, +a, +b, +fs}:
      (_, (hb, hf)) = ok
      fs.in(Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, top, ds, (({==}, hb), hf), f, rest, some.inj(S.kfs(Nv.Sigs.of(ds), Con{S.Fr.rawb{Bk.Quan.Q2{}, b}, fs}, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.cal{+g, +q, +x, +fs}:
      (_, (_, (_, (_, hf)))) = ok
      fs.in(fs, top, ds, hf, f, rest, app.fr(Nv.Book.code(ds), Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), g), Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
    case S.Cf.dc{+k, _, +q, +a, +R, +fs}:
      (_, (_, (_, hf))) = ok
      fs.in(fs, top, ds, hf, f, rest, call.fr(Cd.Def.find(Nv.Book.code(ds), k), Gh.vl(Nv.Sigs.of(ds), Gh.G.arg{q, a, R}), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), List.append(&2, Cd.Frame, top, Con{f, rest}), e))
