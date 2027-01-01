# Naive: a right state that gives a value takes each value for what it is
# =======================================================================
#
# The states of ../../Code/proofs/kinds.bend are those of a run from the start of a turn. A state of a Cf that is right (state.bend) can start in the middle.
# FACT gives.wp: if it gives a value to its frames, it is well-kinded too.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/proofs/kinds.bend as Ki
import ../../Code/proofs/step.bend as Cs
import ../../Code/proofs/vals.bend as Cv
import ../../Code/proofs/codes.bend as C
import ../../Code/proofs/outs.bend as Ou
import ../../Code/proofs/terms.bend as Tm
import ../../Code/proofs/nodes.bend as Cn
import ../../Code/proofs/apps.bend as Ap
import ../impl.bend as Nv
import ./kit.bend as K
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes4.bend as L
import ./ghost.bend as Gh
import ./pend.bend as Pd
import ./state.bend as S
import ./kept_frames.bend as Kf

def T() -> Ki.Shape:
  Ki.Shape.one{Ki.Sort.term{}}

def Li() -> Ki.Shape:
  Ki.Shape.one{Ki.Sort.list{}}

def tm() -> Ki.Sort:
  Ki.Sort.term{}

def ls() -> Ki.Sort:
  Ki.Sort.list{}

# Codes
# -----

def out.code(o: Nv.Out, -kd: List<&2, Cd.Def>, -X: List<&2, Ki.Sort>, h: Ou.OutK(o, kd, X)) -> Ki.Kd(Nv.Out.code(o), kd, X, tm()):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (k, _, _) = h
      k

def out.raw(o: Nv.Out, -kd: List<&2, Cd.Def>, -X: List<&2, Ki.Sort>, h: Ou.OutK(o, kd, X)) -> Ki.Kd(N.rw(o), kd, X, tm()):
  match o:
    case Nv.Out{_, _, _, _, _}:
      (_, k, _) = h
      k

def xc.k(+dead: Bool, +ds: List<&2, Bk.Def>, +x: Bk.Term, +es: Gh.G) -> Ki.Kd(S.xc(dead, S.xo(Nv.Sigs.of(ds), x, es)), Nv.Book.code(ds), C.E1(), tm()):
  +o = S.xo(Nv.Sigs.of(ds), x, es)
  +h = Tm.out.k(ds, x, Gh.tns(es), None{}, None{}, Nil{})
  Ap.pick.k(dead, Nv.Out.code(o), N.rw(o), Nv.Book.code(ds), out.code(o, Nv.Book.code(ds), C.E1(), h), out.raw(o, Nv.Book.code(ds), C.E1(), h))

# Values
# ------

# the values that a mask picks from v
def Vs(v: Cd.Val, -kd: List<&2, Cd.Def>) -> Data:
  match v:
    case Cd.Val.con{a, b}:
      K.P2(Ki.Wf(a, kd, T()), Vs(b, kd))
    case _:
      Unit

def hd.k(v: Cd.Val, -kd: List<&2, Cd.Def>, h: Vs(v, kd)) -> Ki.Wf(P.hdv(v), kd, T()):
  match v:
    case Cd.Val.con{_, _}:
      (ha, _) = h
      ha
    case Cd.Val.lab{_}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.rfl{}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.opq{}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.tup{_, _, _}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.fun{_, _, _}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.exp{_, _}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.pap{_, _, _}:
      (Nil{}, (Unit{}, Unit{}))
    case Cd.Val.nil{}:
      (Nil{}, (Unit{}, Unit{}))

def tl.k(v: Cd.Val, -kd: List<&2, Cd.Def>, h: Vs(v, kd)) -> Vs(P.tlv(v), kd):
  match v:
    case Cd.Val.con{_, _}:
      (_, hb) = h
      hb
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}

def pick.k(s: List<&2, Bool>, +v: Cd.Val, -kd: List<&2, Cd.Def>, +h: Vs(v, kd)) -> Ki.Wf(P.pick(s, v), kd, Li()):
  match s:
    case Nil{}:
      Unit{}
    case Con{True{}, +xs}:
      (hd.k(v, kd, h), pick.k(xs, P.tlv(v), kd, tl.k(v, kd, h)))
    case Con{False{}, +xs}:
      pick.k(xs, P.tlv(v), kd, tl.k(v, kd, h))

# the value of g, for what g is
def Vk(m: Gh.Md, +g: Gh.G, +ds: List<&2, Bk.Def>) -> Data:
  match m:
    case Gh.Md.val{}:
      Ki.Wf(Gh.val(Nv.Sigs.of(ds), g), Nv.Book.code(ds), T())
    case Gh.Md.env{}:
      Vs(Gh.val(Nv.Sigs.of(ds), g), Nv.Book.code(ds))
    case Gh.Md.args{}:
      Ki.Wf(Gh.vl(Nv.Sigs.of(ds), g), Nv.Book.code(ds), Li())

def fun.k(+ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, h: Vs(Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds))) -> Ki.Wf(Gh.val(Nv.Sigs.of(ds), Gh.G.fun{u, es}), Nv.Book.code(ds), T()):
  +o = Nv.Term.out(Nv.Sigs.of(ds), u, Gh.tns(es), None{}, None{}, L.arg0())
  (C.E1(), ((pick.k(N.ms(o), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), h), Unit{}),
    Ou.fun.code(Nv.Term.is_dead_fun(u), Nv.Out.code(o), Nv.Book.code(ds), out.code(o, Nv.Book.code(ds), C.E3(), Tm.out.k(ds, u, Gh.tns(es), None{}, None{}, L.arg0())))))

def thk.k(+ds: List<&2, Bk.Def>, +u: Bk.Term, +es: Gh.G, h: Vs(Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds))) -> Ki.Wf(Gh.val(Nv.Sigs.of(ds), Gh.G.thk{u, es}), Nv.Book.code(ds), T()):
  +o = Nv.Term.out(Nv.Sigs.of(ds), u, Gh.tns(es), None{}, None{}, Nil{})
  (C.E1(), ((pick.k(N.ms(o), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), h), Unit{}), out.code(o, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, u, Gh.tns(es), None{}, None{}, Nil{}))))

def val.k(g: Gh.G, m: Gh.Md, +ds: List<&2, Bk.Def>, h: Gh.wfm(g, m, ds)) -> Vk(m, g, ds):
  match g m:
    case Gh.G.opq{_} Gh.Md.val{}:
      Unit{}
    case Gh.G.opq{_} Gh.Md.env{}:
      Unit{}
    case Gh.G.opq{_} Gh.Md.args{}:
      Unit{}
    case Gh.G.fun{+u, +es} Gh.Md.val{}:
      (_, hs) = h
      fun.k(ds, u, es, val.k(es, Gh.Md.env{}, ds, hs))
    case Gh.G.fun{_, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.fun{_, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.par{_, _, +xs, _, _} Gh.Md.val{}:
      (_, (_, (_, hx))) = h
      val.k(xs, Gh.Md.args{}, ds, hx)
    case Gh.G.par{_, _, _, _, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.par{_, _, _, _, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.bad{_} Gh.Md.val{}:
      (Nil{}, (Unit{}, Unit{}))
    case Gh.G.bad{_} Gh.Md.env{}:
      Unit{}
    case Gh.G.bad{_} Gh.Md.args{}:
      Unit{}
    case Gh.G.thk{+u, +es} Gh.Md.val{}:
      (_, hs) = h
      thk.k(ds, u, es, val.k(es, Gh.Md.env{}, ds, hs))
    case Gh.G.thk{_, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.thk{_, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.lab{_} Gh.Md.val{}:
      Unit{}
    case Gh.G.lab{_} Gh.Md.env{}:
      Unit{}
    case Gh.G.lab{_} Gh.Md.args{}:
      Unit{}
    case Gh.G.rfl{} Gh.Md.val{}:
      Unit{}
    case Gh.G.rfl{} Gh.Md.env{}:
      Unit{}
    case Gh.G.rfl{} Gh.Md.args{}:
      Unit{}
    case Gh.G.tup{_, +a, +b} Gh.Md.val{}:
      (ha, hb) = h
      (val.k(a, Gh.Md.val{}, ds, ha), val.k(b, Gh.Md.val{}, ds, hb))
    case Gh.G.tup{_, _, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.tup{_, _, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.ref{_, _} Gh.Md.val{}:
      Unit{}
    case Gh.G.ref{_, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.ref{_, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.nil{} Gh.Md.val{}:
      Empty.absurd(Vk(Gh.Md.val{}, Gh.G.nil{}, ds), h)
    case Gh.G.nil{} Gh.Md.env{}:
      Unit{}
    case Gh.G.nil{} Gh.Md.args{}:
      Unit{}
    case Gh.G.con{+x0, +x1, +x2} Gh.Md.val{}:
      Empty.absurd(Vk(Gh.Md.val{}, Gh.G.con{x0, x1, x2}, ds), h)
    case Gh.G.con{_, +a, +b} Gh.Md.env{}:
      (_, (ha, hb)) = h
      (val.k(a, Gh.Md.val{}, ds, ha), val.k(b, Gh.Md.env{}, ds, hb))
    case Gh.G.con{_, _, _} Gh.Md.args{}:
      Unit{}
    case Gh.G.arg{+x0, +x1, +x2} Gh.Md.val{}:
      Empty.absurd(Vk(Gh.Md.val{}, Gh.G.arg{x0, x1, x2}, ds), h)
    case Gh.G.arg{_, _, _} Gh.Md.env{}:
      Unit{}
    case Gh.G.arg{+q, +a, +b} Gh.Md.args{}:
      (_, (ha, hb)) = h
      Cv.list.wf(Gh.vl(Nv.Sigs.of(ds), b), N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), a), Cd.Val.nil{}), Nv.Book.code(ds), val.k(b, Gh.Md.args{}, ds, hb), (Unit{}, (val.k(a, Gh.Md.val{}, ds, ha), Unit{})))

def wf.k(+g: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wf(g, ds)) -> Ki.Wf(Gh.val(Nv.Sigs.of(ds), g), Nv.Book.code(ds), T()):
  val.k(g, Gh.Md.val{}, ds, h)

def we.k(+g: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.we(g, ds)) -> Vs(Gh.val(Nv.Sigs.of(ds), g), Nv.Book.code(ds)):
  val.k(g, Gh.Md.env{}, ds, h)

def lst.k(R: Gh.G, +ds: List<&2, Bk.Def>, h: Gh.wa(R, ds)) -> Ki.Wf(S.lst(Nv.Sigs.of(ds), R), Nv.Book.code(ds), Li()):
  match R:
    case Gh.G.arg{_, +a, +b}:
      (_, ha, hb) = h
      (wf.k(a, ds, ha), lst.k(b, ds, hb))
    case Gh.G.opq{_}:
      Unit{}
    case Gh.G.fun{_, _}:
      Unit{}
    case Gh.G.par{_, _, _, _, _}:
      Unit{}
    case Gh.G.bad{_}:
      Unit{}
    case Gh.G.thk{_, _}:
      Unit{}
    case Gh.G.lab{_}:
      Unit{}
    case Gh.G.rfl{}:
      Unit{}
    case Gh.G.tup{_, _, _}:
      Unit{}
    case Gh.G.ref{_, _}:
      Unit{}
    case Gh.G.nil{}:
      Unit{}
    case Gh.G.con{_, _, _}:
      Unit{}

def plx.k(xs: List<&2, Pd.AI>, +t: Bool, +ds: List<&2, Bk.Def>, h: S.AOk(xs, t, ds)) -> Ki.Wf(Pd.plx(Nv.Sigs.of(ds), xs), Nv.Book.code(ds), Li()):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Pd.AI{_, +q, +x}, +rest}:
      ((_, hw), hr) = h
      (Unit{}, (wf.k(x, ds, hw), plx.k(rest, t, ds, hr)))

# Frames
# ------

def Fk(fs: List<&2, Cd.Frame>, +ds: List<&2, Bk.Def>, r: Ki.Sort) -> Data:
  Ki.Fr(fs, Nv.Book.code(ds), r)

# a frame that waits for a value of the sort r, and then runs x
def x.k(+f: Cd.Code, +dead: Bool, +x: Bk.Term, +es: Gh.G, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, -r: Ki.Sort, +k: Ki.Sort, hs: Gh.we(es, ds), h: Ki.Kd(f, Nv.Book.code(ds), [r, tm()], k), hk: Fk(kf, ds, k)) ->
  Fk(Con{S.kf.x(Nv.Sigs.of(ds), f, dead, x, es), kf}, ds, r):
  +o = S.xo(Nv.Sigs.of(ds), x, es)
  (C.E1(), (k, ((pick.k(N.ms(o), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), we.k(es, ds, hs)), Unit{}), ((tm(), (xc.k(dead, ds, x, es), h)), hk))))

def slot.k(R: Gh.G, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, hr: Gh.wa(R, ds), hk: Fk(kf, ds, ls())) -> Fk(Con{S.kf.slot(R, Nv.Sigs.of(ds)), kf}, ds, tm()):
  match R:
    case Gh.G.arg{_, +a, +b}:
      (_, ha, hb) = hr
      (C.E1(), (ls(), (((wf.k(a, ds, ha), lst.k(b, ds, hb)), Unit{}), (({==}, {==}, {==}), hk))))
    case Gh.G.opq{_}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.fun{_, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.par{_, _, _, _, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.bad{_}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.thk{_, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.lab{_}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.rfl{}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.tup{_, _, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.ref{_, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.nil{}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))
    case Gh.G.con{_, _, _}:
      (Nil{}, (ls(), (Unit{}, (({==}, {==}, {==}), hk))))

def spf.k(rest: List<&2, S.SI>, +ds: List<&2, Bk.Def>, +es: Gh.G, +k: List<&2, Word(8n)>, +fl: List<&2, Bool>, -kf: List<&2, Cd.Frame>, +hs: Gh.we(es, ds), hk: Fk(kf, ds, tm())) -> Fk(S.spf(Nv.Sigs.of(ds), rest, es, k, fl, kf), ds, ls()):
  match rest:
    case Nil{}:
      (Nil{}, (tm(), (Unit{}, (Ap.spine.call(fl, Nv.Atom.e(), 1n, k, Nil{}, Nv.Book.code(ds), C.E1(), {==}, {==}, Unit{}), hk))))
    case Con{S.SI{+q, +x}, +r}:
      x.k(Nv.Spine.next(), Cd.Quan.is_dead(q), x, es, ds, S.spf(Nv.Sigs.of(ds), r, es, k, Con{Cd.Quan.is_dead(q), fl}, kf), ls(), ls(), hs, ({==}, {==}, {==}),
        spf.k(r, ds, es, k, Con{Cd.Quan.is_dead(q), fl}, kf, hs, hk))

# a frame that holds the value v, and waits for a term
def one.k(-c: Cd.Code, -v: Cd.Val, -ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, +s: Ki.Sort, hv: Ki.Wf(v, Nv.Book.code(ds), Ki.Shape.one{s}), h: Ki.Kd(c, Nv.Book.code(ds), [s, tm()], tm()), hk: Fk(kf, ds, tm())) ->
  Fk(Con{Cd.Frame{c, P.en1(v)}, kf}, ds, tm()):
  ([s], (tm(), ((hv, Unit{}), (h, hk))))

def fr.k(f: S.Fr, +ds: List<&2, Bk.Def>, -kf: List<&2, Cd.Frame>, h: S.FrOk(f, ds), hk: Fk(kf, ds, tm())) -> Fk(S.kfr(Nv.Sigs.of(ds), f, kf), ds, tm()):
  match f:
    case S.Fr.arg{+q, +x, +es}:
      x.k(Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Cd.Quan.is_dead(q), x, es, ds, kf, tm(), tm(), h, ({==}, {==}, {==}), hk)
    case S.Fr.fun{+q, +f0}:
      (_, (_, hw)) = h
      one.k(Cd.Code.app{Cd.Quan.is_dead(q), Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Gh.val(Nv.Sigs.of(ds), f0), ds, kf, tm(), wf.k(f0, ds, hw), ({==}, {==}, {==}), hk)
    case S.Fr.fun0{_, _, _}:
      (Nil{}, (tm(), (Unit{}, (((({==}, ({==}, Unit{}))), {==}), hk))))
    case S.Fr.app{+t, +q, +x, +xs}:
      one.k(Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, N.ar(Cd.Quan.is_dead(q), Gh.val(Nv.Sigs.of(ds), x), Pd.plx(Nv.Sigs.of(ds), xs)), ds, kf, ls(), plx.k(Con{Pd.AI{t, q, x}, xs}, t, ds, h), ({==}, {==}, {==}), hk)
    case S.Fr.sl{+k, _, +R, +q, +rest, +es}:
      (_, (_, (hr, (hs, _)))) = h
      slot.k(R, ds, S.spf(Nv.Sigs.of(ds), rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf), hr, spf.k(rest, ds, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, kf, hs, hk))
    case S.Fr.let{+q, +f0, +es}:
      (_, hs) = h
      +o = Nv.Term.out(Nv.Sigs.of(ds), f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{})
      one.k(Nv.Lam.bind(None{}, q, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o)), P.pick(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es)), ds, kf, ls(),
        pick.k(Nv.Mask.tail(N.ms(o)), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), we.k(es, ds, hs)),
        Cn.lam.bind(None{}, q, N.ms(o), Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), Nv.Out.code(o), Nv.Book.code(ds), [ls(), tm()], tm(), {==}, {==}, {==}, Unit{},
          out.code(o, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, f0, Con{Cd.Quan.is_dead(q), Gh.tns(es)}, None{}, None{}, Nil{}))), hk)
    case S.Fr.tupb{+q, +b, +es}:
      (_, hs) = h
      x.k(Cd.Code.pair_b(q), False{}, b, es, ds, kf, tm(), tm(), hs, ({==}, {==}, {==}), hk)
    case S.Fr.tupa{+q, +a}:
      (_, hw) = h
      one.k(Cd.Code.pair_b(q), Gh.val(Nv.Sigs.of(ds), a), ds, kf, tm(), wf.k(a, ds, hw), ({==}, {==}, {==}), hk)
    case S.Fr.rawb{+q, +b}:
      (_, hw) = h
      one.k(Cd.Code.pair_a(q), Gh.val(Nv.Sigs.of(ds), b), ds, kf, tm(), wf.k(b, ds, hw), (tm(), (({==}, {==}), ({==}, {==}, {==}))), hk)
    case S.Fr.rwt{_, +f0, +es}:
      +o = S.xo(Nv.Sigs.of(ds), f0, es)
      one.k(Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Nv.Atom.e()], Nv.Out.code(o)}}, P.pick(N.ms(o), Gh.val(Nv.Sigs.of(ds), es)), ds, kf, ls(),
        pick.k(N.ms(o), Gh.val(Nv.Sigs.of(ds), es), Nv.Book.code(ds), we.k(es, ds, h)), ({==}, out.code(o, Nv.Book.code(ds), C.E1(), Tm.out.k(ds, f0, Gh.tns(es), None{}, None{}, Nil{}))), hk)
    case S.Fr.minb{+b, +es}:
      x.k(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, False{}, b, es, ds, kf, tm(), tm(), h, ({==}, {==}, {==}), hk)
    case S.Fr.mina{+a}:
      (_, hw) = h
      one.k(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, Gh.val(Nv.Sigs.of(ds), a), ds, kf, tm(), wf.k(a, ds, hw), ({==}, {==}, {==}), hk)
    case S.Fr.start{+x}:
      (_, hw) = h
      one.k(Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, Gh.val(Nv.Sigs.of(ds), x), ds, kf, tm(), wf.k(x, ds, hw), ({==}, {==}, {==}), hk)

def frs.k(fs: List<&2, S.Fr>, +ds: List<&2, Bk.Def>, h: S.FsOk(fs, ds)) -> Fk(S.kfs(Nv.Sigs.of(ds), fs, Nil{}), ds, tm()):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (ho, hr) = h
      fr.k(f, ds, S.kfs(Nv.Sigs.of(ds), rest, Nil{}), ho, frs.k(rest, ds, hr))

# FACT
def gives.wp(c: S.Cf, +ds: List<&2, Bk.Def>, h: S.Ok(c, ds), g: {Kf.Gives(c) == True{} : Bool}) -> Ki.Wp(S.kst(ds, c, Nil{}), Nv.Book.code(ds)):
  match c:
    case S.Cf.ret{+x, +fs}:
      (_, (hw, hf)) = h
      Cs.ret.wp(Gh.val(Nv.Sigs.of(ds), x), S.kfs(Nv.Sigs.of(ds), fs, Nil{}), Nv.Book.code(ds), tm(), wf.k(x, ds, hw), frs.k(fs, ds, hf))
    case S.Cf.sp{+k, _, +q, +a, +R, +rest, +es, +fs}:
      (_, ((_, (ha, hb)), (hs, (hf, _)))) = h
      Cs.ret.wp(Cd.Val.con{Gh.val(Nv.Sigs.of(ds), a), S.lst(Nv.Sigs.of(ds), R)}, S.spf(Nv.Sigs.of(ds), rest, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, Nil{})), Nv.Book.code(ds), ls(), (wf.k(a, ds, ha), lst.k(R, ds, hb)),
        spf.k(rest, ds, es, k, Con{Cd.Quan.is_dead(q), S.dl(R)}, S.kfs(Nv.Sigs.of(ds), fs, Nil{}), hs, frs.k(fs, ds, hf)))
    case S.Cf.ev{+u, +es, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.ev{u, es, fs}, Nil{}), Nv.Book.code(ds)), g)
    case S.Cf.sa{+u, +es, +k, +v, +rest, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.sa{u, es, k, v, rest, fs}, Nil{}), Nv.Book.code(ds)), g)
    case S.Cf.tp{+q, +a, +b, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.tp{q, a, b, fs}, Nil{}), Nv.Book.code(ds)), g)
    case S.Cf.bd{+i, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.bd{i, fs}, Nil{}), Nv.Book.code(ds)), g)
    case S.Cf.cal{+f, +q, +x, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.cal{f, q, x, fs}, Nil{}), Nv.Book.code(ds)), g)
    case S.Cf.dc{+k, +v, +q, +a, +R, +fs}:
      K.ff(Ki.Wp(S.kst(ds, S.Cf.dc{k, v, q, a, R, fs}, Nil{}), Nv.Book.code(ds)), g)
