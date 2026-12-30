# flat/select: function-reference preservation through Select
# ===========================================================
#
# Target-agnostic proof that for any predicate PF : Nt.Fn -> Data holding on
# all runtime functions below 127, Select preserves PF from Fl.Block to Nt.Fun.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../../Select/impl.bend as Sl

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def RtOk(-PF: @+f: Nt.Fn -> Data, n: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+p: K.P2(PF(Nt.Fn.rt{p}), RtOk(PF, p))

def lt.zero.ff(u: Nat, hf: {Nat.is_lt(u, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match u hf:
    case 0n h0: h0
    case 1n+_ h0: h0

def lt.succ.ne(u: Nat, p: Nat, hlt: {Nat.is_lt(u, 1n+p) == True{} : Bool}, hne: {Nat.is_eq(u, p) == False{} : Bool}) -> {Nat.is_lt(u, p) == True{} : Bool}:
  match u p hlt hne:
    case 0n 0n _ hf: K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hf))
    case 0n 1n+_ _ _: {==}
    case 1n+u0 0n hf _: K.ff({False{} == True{} : Bool}, lt.zero.ff(u0, hf))
    case 1n+u0 1n+p0 h0 h1: lt.succ.ne(u0, p0, h0, h1)

def rt.ok.get.step(-PF: @+f: Nt.Fn -> Data, b: Bool, +u: Nat, +p: Nat,
  eb: {Nat.is_eq(u, p) == b : Bool},
  hp: PF(Nt.Fn.rt{p}), hlt: {Nat.is_lt(u, 1n+p) == True{} : Bool},
  ih: {Nat.is_lt(u, p) == True{} : Bool} -> PF(Nt.Fn.rt{u})) -> PF(Nt.Fn.rt{u}):
  match b eb:
    case True{} heq:
      %Equal.sym(Nat, u, p, K.eq.nat(u, p, heq)) : PF(Nt.Fn.rt{_})
      hp
    case False{} hne:
      ih(lt.succ.ne(u, p, hlt, hne))

def rt.ok.get(-PF: @+f: Nt.Fn -> Data, n: Nat, +u: Nat, h: RtOk(PF, n), hlt: {Nat.is_lt(u, n) == True{} : Bool}) -> PF(Nt.Fn.rt{u}):
  match n h hlt:
    case 0n _ hf: K.ff(PF(Nt.Fn.rt{u}), lt.zero.ff(u, hf))
    case 1n+(+p) Tuple{hp, hr} h0:
      rt.ok.get.step(PF, Nat.is_eq(u, p), u, p, {==}, hp, h0, h1 => rt.ok.get(PF, p, u, hr, h1))

# Native function-reference predicates
# ------------------------------------

def WdOk(-PF: @+f: Nt.Fn -> Data, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.fun{f}: K.P2(PF(f), Unit)
    case Nt.Wd.exp{f}: K.P2(PF(f), Unit)
    case Nt.Wd.hdr{_, f}: K.P2(PF(f), Unit)
    case _: Unit

def ExpOk(-PF: @+f: Nt.Fn -> Data, e: Nt.Exp) -> Data:
  match e:
    case Nt.Exp.imm{w}: WdOk(PF, w)
    case Nt.Exp.load{x, _}: ExpOk(PF, x)
    case Nt.Exp.field{_, x, _}: ExpOk(PF, x)
    case Nt.Exp.byte{x, y}: K.P2(ExpOk(PF, x), ExpOk(PF, y))
    case Nt.Exp.op{_, x, y}: K.P2(ExpOk(PF, x), ExpOk(PF, y))
    case Nt.Exp.if{_, x, y, a, b}: K.P2(ExpOk(PF, x), K.P2(ExpOk(PF, y), K.P2(ExpOk(PF, a), ExpOk(PF, b))))
    case _: Unit

def ExpsOk(-PF: @+f: Nt.Fn -> Data, es: List<&2, Nt.Exp>) -> Data:
  match es:
    case Nil{}: Unit
    case Con{e, rest}: K.P2(ExpOk(PF, e), ExpsOk(PF, rest))

def InsOk(-PF: @+f: Nt.Fn -> Data, c: Nt.Ins) -> Data:
  match c:
    case Nt.Ins.let{e, d}: K.P2(ExpOk(PF, e), InsOk(PF, d))
    case Nt.Ins.if{_, x, y, a, b}: K.P2(ExpOk(PF, x), K.P2(ExpOk(PF, y), K.P2(InsOk(PF, a), InsOk(PF, b))))
    case Nt.Ins.cell{_, es, d}: K.P2(ExpsOk(PF, es), InsOk(PF, d))
    case Nt.Ins.call{u, es, d}: K.P2(PF(Nt.Fn.rt{u}), K.P2(ExpsOk(PF, es), InsOk(PF, d)))
    case Nt.Ins.fix{_, x, y, a, f, es, d}:
      K.P2(ExpOk(PF, x), K.P2(ExpOk(PF, y), K.P2(ExpOk(PF, a), K.P2(PF(Nt.Fn.rt{f}), K.P2(ExpsOk(PF, es), InsOk(PF, d))))))
    case Nt.Ins.store{a, _, e, d}: K.P2(ExpOk(PF, a), K.P2(ExpOk(PF, e), InsOk(PF, d)))
    case Nt.Ins.set{_, e, d}: K.P2(ExpOk(PF, e), InsOk(PF, d))
    case Nt.Ins.put{a, x, e, d}: K.P2(ExpOk(PF, a), K.P2(ExpOk(PF, x), K.P2(ExpOk(PF, e), InsOk(PF, d))))
    case Nt.Ins.grow{e, d}: K.P2(ExpOk(PF, e), InsOk(PF, d))
    case Nt.Ins.flat_get{e, d}: K.P2(ExpOk(PF, e), InsOk(PF, d))
    case Nt.Ins.flat_set{a, e, d}: K.P2(ExpOk(PF, a), K.P2(ExpOk(PF, e), InsOk(PF, d)))
    case Nt.Ins.flat_grow{e, d}: K.P2(ExpOk(PF, e), InsOk(PF, d))
    case Nt.Ins.jump{f, es}: K.P2(PF(f), ExpsOk(PF, es))
    case Nt.Ins.goto{e, es}: K.P2(ExpOk(PF, e), ExpsOk(PF, es))
    case Nt.Ins.ret{e}: ExpOk(PF, e)
    case Nt.Ins.trap{}: Unit

def FunOk(-PF: @+f: Nt.Fn -> Data, f: Nt.Fun) -> Data:
  match f:
    case Nt.Fun{_, _, c}: InsOk(PF, c)

# Flow function-reference predicates
# ----------------------------------

def FlValOk(-PF: @+f: Nt.Fn -> Data, v: Fl.Val) -> Data:
  match v:
    case Fl.Val.fun{f, Fl.Val.nil{}}: K.P2(PF(f), Unit)
    case Fl.Val.exp{f, Fl.Val.nil{}}: K.P2(PF(f), Unit)
    case _: Unit

def FlAtomOk(-PF: @+f: Nt.Fn -> Data, a: Fl.Atom) -> Data:
  match a:
    case Fl.Atom.imm{v}: FlValOk(PF, v)
    case Fl.Atom.loc{_}: Unit

def FlAtomsOk(-PF: @+f: Nt.Fn -> Data, as: List<&2, Fl.Atom>) -> Data:
  match as:
    case Nil{}: Unit
    case Con{a, rest}: K.P2(FlAtomOk(PF, a), FlAtomsOk(PF, rest))

def FlOpOk(-PF: @+f: Nt.Fn -> Data, o: Fl.Op) -> Data:
  match o:
    case Fl.Op.tup{_, a, b}: K.P2(FlAtomOk(PF, a), FlAtomOk(PF, b))
    case Fl.Op.con{a, b}: K.P2(FlAtomOk(PF, a), FlAtomOk(PF, b))
    case Fl.Op.ctor{_, as}: FlAtomsOk(PF, as)
    case Fl.Op.fun{f, as}: K.P2(PF(f), FlAtomsOk(PF, as))
    case Fl.Op.exp{f, as}: K.P2(PF(f), FlAtomsOk(PF, as))
    case Fl.Op.prim{_, a, b}: K.P2(FlAtomOk(PF, a), FlAtomOk(PF, b))
    case Fl.Op.pick{_, a, b, x, y}: K.P2(FlAtomOk(PF, a), K.P2(FlAtomOk(PF, b), K.P2(FlAtomOk(PF, x), FlAtomOk(PF, y))))
    case Fl.Op.whole{x}: FlAtomOk(PF, x)

def FlCodeOk(-PF: @+f: Nt.Fn -> Data, c: Fl.Code) -> Data:
  match c:
    case Fl.Code.op{o, d}: K.P2(FlOpOk(PF, o), FlCodeOk(PF, d))
    case Fl.Code.push{f, as, d}: K.P2(PF(f), K.P2(FlAtomsOk(PF, as), FlCodeOk(PF, d)))
    case Fl.Code.open{a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.more{a, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m)))
    case Fl.Code.split{_, a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.unpair{a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.pair{_, a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.data{a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.rfl{a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.mat{a, _, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m)))
    case Fl.Code.norm{a, d}: K.P2(FlAtomOk(PF, a), FlCodeOk(PF, d))
    case Fl.Code.arm{a, _, _, h, o, m}: K.P2(FlAtomOk(PF, a), K.P2(FlCodeOk(PF, h), K.P2(FlCodeOk(PF, o), FlCodeOk(PF, m))))
    case Fl.Code.num{_, a, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m)))
    case Fl.Code.test{_, a, b, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlAtomOk(PF, b), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m))))
    case Fl.Code.len{a, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m)))
    case Fl.Code.at{a, x, i, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlAtomOk(PF, x), K.P2(FlAtomOk(PF, i), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m)))))
    case Fl.Code.put{a, x, i, v, h, m}: K.P2(FlAtomOk(PF, a), K.P2(FlAtomOk(PF, x), K.P2(FlAtomOk(PF, i), K.P2(FlAtomOk(PF, v), K.P2(FlCodeOk(PF, h), FlCodeOk(PF, m))))))
    case Fl.Code.ret{a}: FlAtomOk(PF, a)
    case Fl.Code.eval{a}: FlAtomOk(PF, a)
    case Fl.Code.app{_, f, x}: K.P2(FlAtomOk(PF, f), FlAtomOk(PF, x))
    case Fl.Code.apply{_, f, p}: K.P2(FlAtomOk(PF, f), FlAtomOk(PF, p))
    case Fl.Code.jump{f, as}: K.P2(PF(f), FlAtomsOk(PF, as))
    case Fl.Code.min{a, b}: K.P2(FlAtomOk(PF, a), FlAtomOk(PF, b))
    case Fl.Code.stuck{}: Unit

def EnvOk(-PF: @+f: Nt.Fn -> Data, env: Sl.Env) -> Data:
  match env:
    case Sl.Env{_, es}: ExpsOk(PF, es)

# Small Select helpers
# --------------------

def Gen.c(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}: c

def gen.with.ok(-PF: @+f: Nt.Fn -> Data, g: Sl.Gen, +m: Nat, f: Nt.Ins -> Nt.Ins, h: InsOk(PF, f(Gen.c(g)))) -> InsOk(PF, Gen.c(Sl.Gen.with(g, m, f))):
  match g h:
    case Sl.Gen{_, _} h0: h0

def gen.or.ok(-PF: @+f: Nt.Fn -> Data, g: Sl.Gen, k: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins, h: InsOk(PF, f(Gen.c(g), Gen.c(k)))) -> InsOk(PF, Gen.c(Sl.Gen.or(g, k, f))):
  match g k h:
    case Sl.Gen{_, _} Sl.Gen{_, _} h0: h0

def gen.or3.ok(-PF: @+f: Nt.Fn -> Data, g: Sl.Gen, k: Sl.Gen, q: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins, h: InsOk(PF, f(Gen.c(g), Gen.c(k), Gen.c(q)))) -> InsOk(PF, Gen.c(Sl.Gen.or3(g, k, q, f))):
  match g k q h:
    case Sl.Gen{_, _} Sl.Gen{_, _} Sl.Gen{_, _} h0: h0

def exps.app.ok(-PF: @+f: Nt.Fn -> Data, xs: List<&2, Nt.Exp>, +ys: List<&2, Nt.Exp>, hx: ExpsOk(PF, xs), hy: ExpsOk(PF, ys)) -> ExpsOk(PF, List.append(&2, Nt.Exp, xs, ys)):
  match xs hx:
    case Nil{} _: hy
    case Con{_, +rest} Tuple{he, hr}: (he, exps.app.ok(PF, rest, ys, hr, hy))

def exps.get.ok(-PF: @+f: Nt.Fn -> Data, es: List<&2, Nt.Exp>, i: Nat, hes: ExpsOk(PF, es)) -> ExpOk(PF, Sl.Exp.or(List.get(&2, Nt.Exp, es, i))):
  match es i hes:
    case Nil{} _ _: Unit{}
    case Con{_, _} 0n Tuple{he, _}: he
    case Con{_, +rest} 1n+(+p) Tuple{_, hr}: exps.get.ok(PF, rest, p, hr)

def exps.set.ok(-PF: @+f: Nt.Fn -> Data, es: List<&2, Nt.Exp>, i: Nat, +x: Nt.Exp, hes: ExpsOk(PF, es), hx: ExpOk(PF, x)) -> ExpsOk(PF, List.set(&2, Nt.Exp, es, i, x)):
  match es i hes:
    case Nil{} _ _: Unit{}
    case Con{_, _} 0n Tuple{_, hr}: (hx, hr)
    case Con{_, +rest} 1n+(+p) Tuple{he, hr}: (he, exps.set.ok(PF, rest, p, x, hr, hx))

def env.at.ok(-PF: @+f: Nt.Fn -> Data, env: Sl.Env, +i: Nat, henv: EnvOk(PF, env)) -> ExpOk(PF, Sl.Env.at(env, i)):
  match env henv:
    case Sl.Env{+n, +es} hes: exps.get.ok(PF, es, Nat.sub(n, 1n+i), hes)

def env.snoc.ok(-PF: @+f: Nt.Fn -> Data, env: Sl.Env, +e: Nt.Exp, henv: EnvOk(PF, env), he: ExpOk(PF, e)) -> EnvOk(PF, Sl.Env.snoc(env, e)):
  match env henv:
    case Sl.Env{_, _} hes: (he, hes)

def env.with.ok(-PF: @+f: Nt.Fn -> Data, es: List<&2, Nt.Exp>, +env: Sl.Env, hes: ExpsOk(PF, es), henv: EnvOk(PF, env)) -> EnvOk(PF, Sl.Env.with(es, env)):
  match es hes:
    case Nil{} _: henv
    case Con{+e, +rest} Tuple{he, hr}: env.with.ok(PF, rest, Sl.Env.snoc(env, e), hr, env.snoc.ok(PF, env, e, henv, he))

def env.set.ok(-PF: @+f: Nt.Fn -> Data, env: Sl.Env, +i: Nat, +e: Nt.Exp, henv: EnvOk(PF, env), he: ExpOk(PF, e)) -> EnvOk(PF, Sl.Env.set(env, i, e)):
  match env henv:
    case Sl.Env{+n, +es} hes: exps.set.ok(PF, es, Nat.sub(n, 1n+i), e, hes, he)

def exp.locs.ok(-PF: @+f: Nt.Fn -> Data, n: Nat, +i: Nat, +es: List<&2, Nt.Exp>, hes: ExpsOk(PF, es)) -> ExpsOk(PF, Sl.Exp.locs(n, i, es)):
  match n:
    case 0n: hes
    case 1n+p: (Unit{}, exp.locs.ok(PF, p, 1n+i, es, hes))

def exp.loads.ok(-PF: @+f: Nt.Fn -> Data, n: Nat, +l: Nat, +i: Nat) -> ExpsOk(PF, Sl.Exp.loads(n, l, i)):
  match n:
    case 0n: Unit{}
    case 1n+p: (Unit{}, exp.loads.ok(PF, p, l, 1n+i))

def held.env.ok(-PF: @+f: Nt.Fn -> Data, n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat, hx: ExpOk(PF, x)) -> ExpsOk(PF, Sl.Held.env(n, x, l, i)):
  match n:
    case 0n: Unit{}
    case 1n+p: (hx, exp.loads.ok(PF, p, l, i))

# Values, atoms, ops, arms
# ------------------------

def sl.wd.of.ok(-PF: @+f: Nt.Fn -> Data, v: Fl.Val, hv: FlValOk(PF, v)) -> WdOk(PF, Sl.Wd.of(v)):
  match v hv:
    case Fl.Val.ctor{+k, +vs} _:
      Fv.val.at.f(11n, Nt.Wd, vs, u => Sl.Wd.of(Fl.Val.ctor{k, u}), _ => Nt.Wd.none{}, _ => wd => WdOk(PF, wd), _ => Unit{}, {==}, Unit{})
    case Fl.Val.u32{U32{_}} _: Unit{}
    case Fl.Val.fun{+f, +vs} hf:
      Fv.val.at.f(11n, Nt.Wd, vs, u => Sl.Wd.of(Fl.Val.fun{f, u}), _ => Nt.Wd.none{}, u => wd => FlValOk(PF, Fl.Val.fun{f, u}) -> WdOk(PF, wd), _ => _ => Unit{}, {==}, h0 => h0)(hf)
    case Fl.Val.exp{+f, +vs} hf:
      Fv.val.at.f(11n, Nt.Wd, vs, u => Sl.Wd.of(Fl.Val.exp{f, u}), _ => Nt.Wd.none{}, u => wd => FlValOk(PF, Fl.Val.exp{f, u}) -> WdOk(PF, wd), _ => _ => Unit{}, {==}, h0 => h0)(hf)
    case Fl.Val.lab{_} _: Unit{}
    case Fl.Val.rfl{} _: Unit{}
    case Fl.Val.opq{} _: Unit{}
    case Fl.Val.nil{} _: Unit{}
    case Fl.Val.odd{_} _: Unit{}
    case Fl.Val.nat{_} _: Unit{}
    case Fl.Val.word{_, _} _: Unit{}
    case Fl.Val.tup{_, _, _} _: Unit{}
    case Fl.Val.con{_, _} _: Unit{}

def atom.exp.ok(-PF: @+f: Nt.Fn -> Data, +env: Sl.Env, a: Fl.Atom, henv: EnvOk(PF, env), ha: FlAtomOk(PF, a)) -> ExpOk(PF, Sl.Atom.exp(env, a)):
  match a ha:
    case Fl.Atom.loc{+i} _: env.at.ok(PF, env, i, henv)
    case Fl.Atom.imm{+v} hv: sl.wd.of.ok(PF, v, hv)

def atom.exps.ok(-PF: @+f: Nt.Fn -> Data, +env: Sl.Env, as: List<&2, Fl.Atom>, +henv: EnvOk(PF, env), has: FlAtomsOk(PF, as)) -> ExpsOk(PF, Sl.Atom.exps(env, as)):
  match as has:
    case Nil{} _: Unit{}
    case Con{+a, +rest} Tuple{ha, hr}: (atom.exp.ok(PF, env, a, henv, ha), atom.exps.ok(PF, env, rest, henv, hr))

def hold.cell.ok(-PF: @+f: Nt.Fn -> Data, es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins,
  hes: ExpsOk(PF, es), hw: WdOk(PF, w), hf: PF(f), hc: InsOk(PF, c)) -> InsOk(PF, Sl.Hold.cell(es, w, t, f, c)):
  match es hes:
    case Nil{} _: (hw, hc)
    case Con{_, _} Tuple{he, hr}: (((hf, Unit{}), (he, hr)), hc)

def ctor.special.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), s: Nt.Special, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, +c: Nt.Ins,
  hes: ExpsOk(PF, es), hc: InsOk(PF, c)) -> InsOk(PF, Sl.Ctor.special(s, k, es, c)):
  match s es hes:
    case Nt.Special.succ{} Con{_, Nil{}} Tuple{+hx, _}:
      (hx, (Unit{}, ((hx, Unit{}), (rt.ok.get(PF, 127n, 18n, hrt, {==}), ((hx, Unit{}), hc)))))
    case Nt.Special.wcon{} Con{_, Con{_, Nil{}}} Tuple{+hx, Tuple{+hy, _}}:
      (hx, (hy, ((hx, hy), (rt.ok.get(PF, 127n, 40n, hrt, {==}), ((hx, (hy, Unit{})), hc)))))
    case Nt.Special.u32{} Con{_, Nil{}} Tuple{+hx, _}:
      (hx, (Unit{}, ((hx, Unit{}), (rt.ok.get(PF, 127n, 41n, hrt, {==}), ((hx, Unit{}), hc)))))
    case Nt.Special.succ{} Nil{} h0: (h0, hc)
    case Nt.Special.succ{} Con{_, Con{_, _}} h0: (h0, hc)
    case Nt.Special.wcon{} Nil{} h0: (h0, hc)
    case Nt.Special.wcon{} Con{_, Nil{}} h0: (h0, hc)
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}} h0: (h0, hc)
    case Nt.Special.u32{} Nil{} h0: (h0, hc)
    case Nt.Special.u32{} Con{_, Con{_, _}} h0: (h0, hc)
    case Nt.Special.none{} _ h0: (h0, hc)
    case Nt.Special.zero{} _ h0: (h0, hc)
    case Nt.Special.wnil{} _ h0: (h0, hc)

def ctor.ins.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), t: Sl.Tree, +k: List<&2, Word(8n)>, +es: List<&2, Nt.Exp>, +c: Nt.Ins,
  hes: ExpsOk(PF, es), hc: InsOk(PF, c)) -> InsOk(PF, Sl.Ctor.ins(t, k, es, c)):
  match t:
    case Sl.Tree.node{}: (rt.ok.get(PF, 127n, 81n, hrt, {==}), (hes, hc))
    case Sl.Tree.leaf{}: ctor.special.ok(PF, hrt, Nt.Special.of(k), k, es, c, hes, hc)
    case Sl.Tree.none{}: ctor.special.ok(PF, hrt, Nt.Special.of(k), k, es, c, hes, hc)

def prim.ins.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), grows: Bool, +l: Nat, +c: Nt.Ins, hc: InsOk(PF, c)) -> InsOk(PF, Sl.Prim.ins(grows, l, c)):
  match grows:
    case True{}: (Unit{}, (Unit{}, ((rt.ok.get(PF, 127n, 27n, hrt, {==}), (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hc)))
    case False{}: hc

def op.ins.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), o: Fl.Op, +env: Sl.Env, +l: Nat, +c: Nt.Ins,
  +henv: EnvOk(PF, env), ho: FlOpOk(PF, o), hc: InsOk(PF, c)) -> InsOk(PF, Sl.Op.ins(o, env, l, c)):
  match o ho:
    case Fl.Op.tup{_, +a, +b} Tuple{ha, hb}:
      ((atom.exp.ok(PF, env, a, henv, ha), (atom.exp.ok(PF, env, b, henv, hb), Unit{})), hc)
    case Fl.Op.con{+a, +b} Tuple{ha, hb}:
      (rt.ok.get(PF, 127n, 71n, hrt, {==}), ((atom.exp.ok(PF, env, a, henv, ha), (atom.exp.ok(PF, env, b, henv, hb), Unit{})), hc))
    case Fl.Op.ctor{+k, +as} has:
      +es = Sl.Atom.exps(env, as)
      ctor.ins.ok(PF, hrt, Sl.Tree.of(k, List.length(&2, Nt.Exp, es)), k, es, c, atom.exps.ok(PF, env, as, henv, has), hc)
    case Fl.Op.fun{+f, +as} Tuple{+hf, has}:
      hold.cell.ok(PF, Sl.Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c, atom.exps.ok(PF, env, as, henv, has), (hf, Unit{}), hf, hc)
    case Fl.Op.exp{+f, +as} Tuple{+hf, has}:
      hold.cell.ok(PF, Sl.Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c, atom.exps.ok(PF, env, as, henv, has), (hf, Unit{}), hf, hc)
    case Fl.Op.prim{+p, +a, +b} Tuple{ha, hb}:
      ((atom.exp.ok(PF, env, a, henv, ha), atom.exp.ok(PF, env, b, henv, hb)), prim.ins.ok(PF, hrt, Sl.Prim.grows(p), l, c, hc))
    case Fl.Op.pick{_, +a, +b, +x, +y} Tuple{ha, Tuple{hb, Tuple{hx, hy}}}:
      ((atom.exp.ok(PF, env, a, henv, ha), (atom.exp.ok(PF, env, b, henv, hb), (atom.exp.ok(PF, env, x, henv, hx), atom.exp.ok(PF, env, y, henv, hy)))), hc)
    case Fl.Op.whole{+x} hx:
      +ex = atom.exp.ok(PF, env, x, henv, hx)
      (((ex, (Unit{}, (ex, ex))), ((ex, (Unit{}, (ex, ex))), Unit{})), ((ex, (Unit{}, (Unit{}, ex))), hc))

def ins.fields.ok(-PF: @+f: Nt.Fn -> Data, n: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, +c: Nt.Ins,
  +he: ExpOk(PF, e), hc: InsOk(PF, c)) -> InsOk(PF, Sl.Ins.fields(n, k, e, i, c)):
  match n:
    case 0n: hc
    case 1n+p: (he, ins.fields.ok(PF, p, k, e, 1n+i, c, he, hc))

def exp.bind.step(-PF: @+f: Nt.Fn -> Data, +e: Nt.Exp, +n: Nat, go: Nat -> Nat -> Sl.Gen,
  he: ExpOk(PF, e), hgo: InsOk(PF, Gen.c(go(n, 1n+n)))) -> InsOk(PF, Gen.c(Sl.Gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{e, c}))):
  gen.with.ok(PF, go(n, 1n+n), 0n, c => Nt.Ins.let{e, c}, (he, hgo))

def exp.bind.ok(-PF: @+f: Nt.Fn -> Data, e: Nt.Exp, +n: Nat, go: Nat -> Nat -> Sl.Gen,
  he: ExpOk(PF, e), hgo: @+l: Nat -> @+m: Nat -> InsOk(PF, Gen.c(go(l, m)))) -> InsOk(PF, Gen.c(Sl.Exp.bind(e, n, go))):
  match e he:
    case Nt.Exp.loc{+l} _: hgo(l, n)
    case Nt.Exp.imm{+w} hw: exp.bind.step(PF, Nt.Exp.imm{w}, n, go, hw, hgo(n, 1n+n))
    case Nt.Exp.reg{+i} _: exp.bind.step(PF, Nt.Exp.reg{i}, n, go, Unit{}, hgo(n, 1n+n))
    case Nt.Exp.load{+x, +i} hx: exp.bind.step(PF, Nt.Exp.load{x, i}, n, go, hx, hgo(n, 1n+n))
    case Nt.Exp.field{+f, +x, +i} hx: exp.bind.step(PF, Nt.Exp.field{f, x, i}, n, go, hx, hgo(n, 1n+n))
    case Nt.Exp.byte{+x, +y} hxy: exp.bind.step(PF, Nt.Exp.byte{x, y}, n, go, hxy, hgo(n, 1n+n))
    case Nt.Exp.op{+op, +x, +y} hxy: exp.bind.step(PF, Nt.Exp.op{op, x, y}, n, go, hxy, hgo(n, 1n+n))
    case Nt.Exp.if{+op, +x, +y, +a, +b} hif: exp.bind.step(PF, Nt.Exp.if{op, x, y, a, b}, n, go, hif, hgo(n, 1n+n))

def arm.fields.step(-PF: @+f: Nt.Fn -> Data, +r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +n: Nat, +env: Sl.Env, +hc_code: Fl.Code, +ke: Nt.Exp,
  he: ExpOk(PF, e), +henv: EnvOk(PF, env),
  hgo: @+env2: Sl.Env -> @+n2: Nat -> EnvOk(PF, env2) -> InsOk(PF, Gen.c(Sl.Code.gen(hc_code, env2, ke, n2)))) ->
  InsOk(PF, Gen.c(Sl.Gen.with(Sl.Code.gen(hc_code, Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), ke, Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c)))):
  gen.with.ok(PF, Sl.Code.gen(hc_code, Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), ke, Nat.add(r, n)), 0n, c => Sl.Ins.fields(r, k, e, 0n, c),
    ins.fields.ok(PF, r, k, e, 0n, Gen.c(Sl.Code.gen(hc_code, Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), ke, Nat.add(r, n))), he,
      hgo(Sl.Env.with(Sl.Exp.locs(r, n, Nil{}), env), Nat.add(r, n), env.with.ok(PF, Sl.Exp.locs(r, n, Nil{}), env, exp.locs.ok(PF, r, n, Nil{}, Unit{}), henv))))

def arm.gen.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), s: Sl.Fields, t: Sl.Tree, +r: Nat, +k: List<&2, Word(8n)>, e: Nt.Exp, +n: Nat, +env: Sl.Env,
  +hc_code: Fl.Code, +ke: Nt.Exp, +he: ExpOk(PF, e), +henv: EnvOk(PF, env),
  hgo: @+env2: Sl.Env -> @+n2: Nat -> EnvOk(PF, env2) -> InsOk(PF, Gen.c(Sl.Code.gen(hc_code, env2, ke, n2)))) ->
  InsOk(PF, Gen.c(Sl.Arm.gen(s, t, r, k, e, n, env, env2 => n2 => Sl.Code.gen(hc_code, env2, ke, n2)))):
  match s t e he:
    case _ Sl.Tree.node{} +e0 he0:
      exp.bind.ok(PF, e0, n, +l => +n2 => Sl.Gen.with(Sl.Code.gen(hc_code, Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), ke, 2n+n2), 0n,
        c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}}), he0,
        +l => +n2 => gen.with.ok(PF, Sl.Code.gen(hc_code, Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), ke, 2n+n2), 0n,
          c => Nt.Ins.let{Sl.Exp.half(l, True{}), Nt.Ins.let{Sl.Exp.half(l, False{}), c}},
          ((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))),
           ((Unit{}, (Unit{}, ((Unit{}, Unit{}), Unit{}))),
            hgo(Sl.Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2, env.with.ok(PF, [Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env, (Unit{}, (Unit{}, Unit{})), henv))))))
    case _ Sl.Tree.leaf{} +e0 he0:
      exp.bind.ok(PF, e0, n, +l => +n2 => Sl.Gen.with(Sl.Code.gen(hc_code, Sl.Env.snoc(env, Nt.Exp.loc{n2}), ke, 1n+n2), Sl.Row.most(),
        c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c}), he0,
        +l => +n2 => gen.with.ok(PF, Sl.Code.gen(hc_code, Sl.Env.snoc(env, Nt.Exp.loc{n2}), ke, 1n+n2), Sl.Row.most(),
          c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{l}], c},
          (Unit{}, (Unit{}, (Unit{}, (rt.ok.get(PF, 127n, 72n, hrt, {==}), ((Unit{}, Unit{}), hgo(Sl.Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2, env.snoc.ok(PF, env, Nt.Exp.loc{n2}, henv, Unit{})))))))))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.loc{+l} _:
      hgo(Sl.Env.with(Sl.Exp.loads(r, l, 0n), env), n, env.with.ok(PF, Sl.Exp.loads(r, l, 0n), env, exp.loads.ok(PF, r, l, 0n), henv))
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.imm{+w} hw: arm.fields.step(PF, r, k, Nt.Exp.imm{w}, n, env, hc_code, ke, hw, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.reg{+i} _: arm.fields.step(PF, r, k, Nt.Exp.reg{i}, n, env, hc_code, ke, Unit{}, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.load{+x, +i} hx: arm.fields.step(PF, r, k, Nt.Exp.load{x, i}, n, env, hc_code, ke, hx, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.field{+f, +x, +i} hx: arm.fields.step(PF, r, k, Nt.Exp.field{f, x, i}, n, env, hc_code, ke, hx, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.byte{+x, +y} hxy: arm.fields.step(PF, r, k, Nt.Exp.byte{x, y}, n, env, hc_code, ke, hxy, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.op{+op, +x, +y} hxy: arm.fields.step(PF, r, k, Nt.Exp.op{op, x, y}, n, env, hc_code, ke, hxy, henv, hgo)
    case Sl.Fields.load{} Sl.Tree.none{} Nt.Exp.if{+op, +x, +y, +a, +b} hif: arm.fields.step(PF, r, k, Nt.Exp.if{op, x, y, a, b}, n, env, hc_code, ke, hif, henv, hgo)
    case Sl.Fields.let{} Sl.Tree.none{} +e0 he0: arm.fields.step(PF, r, k, e0, n, env, hc_code, ke, he0, henv, hgo)

def exp.seen.ok(-PF: @+f: Nt.Fn -> Data, t: Sl.Tree, +e: Nt.Exp, +he: ExpOk(PF, e)) -> ExpOk(PF, Sl.Exp.seen(t, e)):
  match t:
    case Sl.Tree.none{}: he
    case Sl.Tree.leaf{}: (he, (Unit{}, (((he, Unit{}), (Unit{}, (Unit{}, Unit{}))), he)))
    case Sl.Tree.node{}: (he, (Unit{}, (((he, Unit{}), (Unit{}, (Unit{}, Unit{}))), he)))

def arm.ins.ok(-PF: @+f: Nt.Fn -> Data, only: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins,
  +he: ExpOk(PF, e), hh: InsOk(PF, h), ho: InsOk(PF, o), hm: InsOk(PF, m)) -> InsOk(PF, Sl.Arm.ins(only, k, n, e, h, o, m)):
  match only:
    case True{}: (he, (Unit{}, (hh, hm)))
    case False{}: (he, (Unit{}, ((he, (Unit{}, (hh, ho))), hm)))

def exp.local.ok(-PF: @+f: Nt.Fn -> Data, e: Nt.Exp, +i: Nat, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen,
  he: ExpOk(PF, e), +henv: EnvOk(PF, env),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> ExpOk(PF, e2) -> EnvOk(PF, env2) -> InsOk(PF, Gen.c(go(e2, env2, n2)))) ->
  InsOk(PF, Gen.c(Sl.Exp.local(e, i, env, n, go))):
  match e he:
    case Nt.Exp.load{+x, +j} hx:
      gen.with.ok(PF, go(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c},
        (hx, hgo(Nt.Exp.loc{n}, Sl.Env.set(env, i, Nt.Exp.loc{n}), 1n+n, Unit{}, env.set.ok(PF, env, i, Nt.Exp.loc{n}, henv, Unit{}))))
    case Nt.Exp.loc{+l} _: hgo(Nt.Exp.loc{l}, env, n, Unit{}, henv)
    case Nt.Exp.imm{+w} hw: hgo(Nt.Exp.imm{w}, env, n, hw, henv)
    case Nt.Exp.reg{+j} _: hgo(Nt.Exp.reg{j}, env, n, Unit{}, henv)
    case Nt.Exp.field{+f, +x, +j} hx: hgo(Nt.Exp.field{f, x, j}, env, n, hx, henv)
    case Nt.Exp.byte{+x, +y} hxy: hgo(Nt.Exp.byte{x, y}, env, n, hxy, henv)
    case Nt.Exp.op{+op, +x, +y} hxy: hgo(Nt.Exp.op{op, x, y}, env, n, hxy, henv)
    case Nt.Exp.if{+op, +x, +y, +a, +b} hif: hgo(Nt.Exp.if{op, x, y, a, b}, env, n, hif, henv)

def atom.local.ok(-PF: @+f: Nt.Fn -> Data, a: Fl.Atom, +env: Sl.Env, +n: Nat, go: Nt.Exp -> Sl.Env -> Nat -> Sl.Gen,
  ha: FlAtomOk(PF, a), +henv: EnvOk(PF, env),
  hgo: @+e2: Nt.Exp -> @+env2: Sl.Env -> @+n2: Nat -> ExpOk(PF, e2) -> EnvOk(PF, env2) -> InsOk(PF, Gen.c(go(e2, env2, n2)))) ->
  InsOk(PF, Gen.c(Sl.Atom.local(a, env, n, go))):
  match a ha:
    case Fl.Atom.loc{+i} _: exp.local.ok(PF, Sl.Env.at(env, i), i, env, n, go, env.at.ok(PF, env, i, henv), henv, hgo)
    case Fl.Atom.imm{+v} hv: hgo(Nt.Exp.imm{Sl.Wd.of(v)}, env, n, sl.wd.of.ok(PF, v, hv), henv)

def look.call.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +c: Nt.Ins,
  +henv: EnvOk(PF, env), hx: FlAtomOk(PF, x), ha: FlAtomOk(PF, a), hi: FlAtomOk(PF, i), +hc: InsOk(PF, c)) ->
  InsOk(PF, Sl.Look.call(x, env, a, i, c)):
  match x hx:
    case Fl.Atom.loc{+j} _:
      (rt.ok.get(PF, 127n, 105n, hrt, {==}), ((atom.exp.ok(PF, env, a, henv, ha), (env.at.ok(PF, env, j, henv), (atom.exp.ok(PF, env, i, henv, hi), Unit{}))), hc))
    case Fl.Atom.imm{+v} hv:
      +ea = atom.exp.ok(PF, env, a, henv, ha)
      +ei = atom.exp.ok(PF, env, i, henv, hi)
      Fv.val.at.f(11n, Nt.Ins, v,
        u => Sl.Look.call(Fl.Atom.imm{u}, env, a, i, c),
        u => Nt.Ins.call{Sl.Rt.tree.at(), [Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(u)}, Sl.Atom.exp(env, i)], c},
        u => ins => FlValOk(PF, u) -> InsOk(PF, ins),
        +u => hu => (rt.ok.get(PF, 127n, 105n, hrt, {==}), ((ea, (sl.wd.of.ok(PF, u, hu), (ei, Unit{}))), hc)),
        {==},
        _ => (rt.ok.get(PF, 127n, 109n, hrt, {==}), ((ea, (ei, Unit{})), hc)))(hv)

def write.call.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), x: Fl.Atom, +env: Sl.Env, +a: Fl.Atom, +i: Fl.Atom, +v: Fl.Atom, +c: Nt.Ins,
  +henv: EnvOk(PF, env), hx: FlAtomOk(PF, x), ha: FlAtomOk(PF, a), hi: FlAtomOk(PF, i), hv: FlAtomOk(PF, v), +hc: InsOk(PF, c)) ->
  InsOk(PF, Sl.Write.call(x, env, a, i, v, c)):
  match x hx:
    case Fl.Atom.loc{+j} _:
      (rt.ok.get(PF, 127n, 106n, hrt, {==}), ((atom.exp.ok(PF, env, a, henv, ha), (env.at.ok(PF, env, j, henv), (atom.exp.ok(PF, env, v, henv, hv), (atom.exp.ok(PF, env, i, henv, hi), Unit{})))), hc))
    case Fl.Atom.imm{+u0} hu0:
      +ea = atom.exp.ok(PF, env, a, henv, ha)
      +ei = atom.exp.ok(PF, env, i, henv, hi)
      +ev = atom.exp.ok(PF, env, v, henv, hv)
      Fv.val.at.f(11n, Nt.Ins, u0,
        u => Sl.Write.call(Fl.Atom.imm{u}, env, a, i, v, c),
        u => Nt.Ins.call{Sl.Rt.tree.put(), [Sl.Atom.exp(env, a), Nt.Exp.imm{Sl.Wd.of(u)}, Sl.Atom.exp(env, v), Sl.Atom.exp(env, i)], c},
        u => ins => FlValOk(PF, u) -> InsOk(PF, ins),
        +u => hu => (rt.ok.get(PF, 127n, 106n, hrt, {==}), ((ea, (sl.wd.of.ok(PF, u, hu), (ev, (ei, Unit{})))), hc)),
        {==},
        _ => (rt.ok.get(PF, 127n, 110n, hrt, {==}), ((ea, (ei, (ev, Unit{}))), hc)))(hu0)

def call.words.ok(-PF: @+f: Nt.Fn -> Data, d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp,
  hf: ExpOk(PF, f), hx: ExpOk(PF, x), hk: ExpOk(PF, k)) -> ExpsOk(PF, Sl.Call.words(d, f, x, k)):
  match d:
    case False{}: (hf, (hx, (hk, Unit{})))
    case True{}: (hf, (hx, (hk, (Unit{}, Unit{}))))

def ins.app.other(-PF: @+f: Nt.Fn -> Data, +d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp,
  +hf: ExpOk(PF, f), hx: ExpOk(PF, x), hk: ExpOk(PF, k)) ->
  InsOk(PF, Nt.Ins.if{Nt.Test.fun{}, f, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f), Sl.Call.words(d, f, x, k)}, Sl.Ins.stuck()}):
  (hf, (Unit{}, (((hf, (Unit{}, (hf, hf))), call.words.ok(PF, d, f, x, k, hf, hx, hk)), Unit{})))

def ins.app.wd(-PF: @+f: Nt.Fn -> Data, +d: Bool, w: Nt.Wd, +x: Nt.Exp, +k: Nt.Exp,
  +hw: WdOk(PF, w), hx: ExpOk(PF, x), hk: ExpOk(PF, k)) -> InsOk(PF, Sl.Ins.app(d, Nt.Exp.imm{w}, x, k)):
  match w hw:
    case Nt.Wd.fun{+g} hg: (hg, call.words.ok(PF, d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k, hg, hx, hk))
    case Nt.Wd.exp{+g} hg: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.exp{g}}, x, k, hg, hx, hk)
    case Nt.Wd.hdr{+n, +g} hg: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.hdr{n, g}}, x, k, hg, hx, hk)
    case Nt.Wd.ptr{+t, +b, +a, +u} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.ptr{t, b, a, u}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.ctor{+j} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.ctor{j}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.odd{+j} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.odd{j}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.lab{+j} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.lab{j}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.rfl{} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.opq{} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.nil{} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.nat{+n} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.nat{n}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.word{+n, +w0} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.word{n, w0}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.u32{+w0} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.u32{w0}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.none{} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.fwd{+a} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.adr{+a} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.num{+n} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.num{n}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.slot{+a, +n} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.slot{a, n}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.arr{+a, +s, +k0, +u} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.arr{a, s, k0, u}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.flat{+a, +n} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.flat{a, n}}, x, k, Unit{}, hx, hk)
    case Nt.Wd.raw{+w0} _: ins.app.other(PF, d, Nt.Exp.imm{Nt.Wd.raw{w0}}, x, k, Unit{}, hx, hk)

def ins.app.ok(-PF: @+f: Nt.Fn -> Data, +d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp,
  +hf: ExpOk(PF, f), hx: ExpOk(PF, x), hk: ExpOk(PF, k)) -> InsOk(PF, Sl.Ins.app(d, f, x, k)):
  match f hf:
    case Nt.Exp.imm{+w} hw: ins.app.wd(PF, d, w, x, k, hw, hx, hk)
    case Nt.Exp.loc{+i} _: ins.app.other(PF, d, Nt.Exp.loc{i}, x, k, Unit{}, hx, hk)
    case Nt.Exp.reg{+i} _: ins.app.other(PF, d, Nt.Exp.reg{i}, x, k, Unit{}, hx, hk)
    case Nt.Exp.load{+e, +i} he: ins.app.other(PF, d, Nt.Exp.load{e, i}, x, k, he, hx, hk)
    case Nt.Exp.field{+fn, +e, +i} he: ins.app.other(PF, d, Nt.Exp.field{fn, e, i}, x, k, he, hx, hk)
    case Nt.Exp.byte{+e1, +e2} he: ins.app.other(PF, d, Nt.Exp.byte{e1, e2}, x, k, he, hx, hk)
    case Nt.Exp.op{+op, +e1, +e2} he: ins.app.other(PF, d, Nt.Exp.op{op, e1, e2}, x, k, he, hx, hk)
    case Nt.Exp.if{+op, +e1, +e2, +e3, +e4} he: ins.app.other(PF, d, Nt.Exp.if{op, e1, e2, e3, e4}, x, k, he, hx, hk)

def rt.apply.lt127(t: Bool) -> {Nat.is_lt(Sl.Rt.apply(t), 127n) == True{} : Bool}:
  match t:
    case False{}: {==}
    case True{}: {==}

# Code.gen and Block.fun
# ----------------------

def code.gen.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), c: Fl.Code, +env: Sl.Env, +ke: Nt.Exp, +n: Nat,
  +henv: EnvOk(PF, env), +hke: ExpOk(PF, ke), hc: FlCodeOk(PF, c)) ->
  InsOk(PF, Gen.c(Sl.Code.gen(c, env, ke, n))):
  match c hc:
    case Fl.Code.op{+o, +c2} Tuple{ho, +hc2}:
      Fv.op.at.f(7n, Sl.Gen, o,
        op => Sl.Code.gen(Fl.Code.op{op, c2}, env, ke, n),
        op => Sl.Gen.with(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Fl.Op.room(op), d => Sl.Op.ins(op, env, n, d)),
        op => g => FlOpOk(PF, op) -> InsOk(PF, Gen.c(g)),
        +op => hop => gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Fl.Op.room(op), d => Sl.Op.ins(op, env, n, d),
          op.ins.ok(PF, hrt, op, env, n, Gen.c(Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n)), henv, hop,
            code.gen.ok(PF, hrt, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n, env.snoc.ok(PF, env, Nt.Exp.loc{n}, henv, Unit{}), hke, hc2))),
        {==},
        +x => hx =>
          +ex = atom.exp.ok(PF, env, x, henv, hx)
          gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), ke, 2n+n), 2n, d => Sl.Whole.ins(Sl.Atom.exp(env, x), n, d),
            (((ex, (Unit{}, (ex, ex))), ((ex, (Unit{}, (ex, ex))), Unit{})), ((ex, (Unit{}, (Unit{}, ex))),
              code.gen.ok(PF, hrt, c2, Sl.Env.snoc(env, Nt.Exp.loc{1n+n}), ke, 2n+n, env.snoc.ok(PF, env, Nt.Exp.loc{1n+n}, henv, Unit{}), hke, hc2)))))(ho)
    case Fl.Code.push{+f, +as, +c2} Tuple{hf, Tuple{has, hc2}}:
      +m = Nat.add(2n, List.length(&2, Fl.Atom, as))
      gen.with.ok(PF, Sl.Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), m, d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{ke, Sl.Atom.exps(env, as)}}, d},
        (((hf, Unit{}), (hke, atom.exps.ok(PF, env, as, henv, has))), code.gen.ok(PF, hrt, c2, env, Nt.Exp.loc{n}, 1n+n, henv, Unit{}, hc2)))
    case Fl.Code.open{+a, +c2} Tuple{ha, hc2}:
      +e = Sl.Atom.exp(env, a)
      +he = atom.exp.ok(PF, env, a, henv, ha)
      gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), ke, 2n+n), 0n, d => Nt.Ins.call{Sl.Rt.head(), [e], Nt.Ins.call{Sl.Rt.tail(), [e], d}},
        (rt.ok.get(PF, 127n, 69n, hrt, {==}), ((he, Unit{}), (rt.ok.get(PF, 127n, 70n, hrt, {==}), ((he, Unit{}),
          code.gen.ok(PF, hrt, c2, Sl.Env.with(Sl.Exp.locs(2n, n, Nil{}), env), ke, 2n+n,
            env.with.ok(PF, Sl.Exp.locs(2n, n, Nil{}), env, exp.locs.ok(PF, 2n, n, Nil{}, Unit{}), henv), hke, hc2))))))
    case Fl.Code.more{+a, +h, +m} Tuple{ha, Tuple{hh, hm}}:
      gen.or.ok(PF, Sl.Code.gen(h, env, ke, n), Sl.Code.gen(m, env, ke, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Sl.Atom.exp(env, a), Sl.Exp.any(), cm, ch},
        (atom.exp.ok(PF, env, a, henv, ha), (Unit{}, (code.gen.ok(PF, hrt, m, env, ke, n, henv, hke, hm), code.gen.ok(PF, hrt, h, env, ke, n, henv, hke, hh)))))
    case Fl.Code.split{+d, +a, +c2} Tuple{ha, hc2}:
      +he = atom.exp.ok(PF, env, a, henv, ha)
      gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), ke, 1n+n), Fl.Split.room(),
        c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}),
        (he, (Unit{}, (he, (rt.ok.get(PF, 127n, 2n, hrt, {==}), ((he, Unit{}), (Unit{}, (Unit{},
          (code.gen.ok(PF, hrt, c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), ke, 1n+n, env.with.ok(PF, Sl.Exp.loads(2n, n, 0n), env, exp.loads.ok(PF, 2n, n, 0n), henv), hke, hc2), Unit{})))))))))
    case Fl.Code.unpair{+a, +c2} Tuple{ha, hc2}:
      +he = atom.exp.ok(PF, env, a, henv, ha)
      +se2 = Sl.Env.with(Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env)
      gen.with.ok(PF, Sl.Code.gen(c2, se2, ke, 2n+n), Fl.Split.room(), c3 => Sl.Ins.pair(Sl.Atom.exp(env, a), Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n}), c3}),
        (he, (Unit{}, (he, (rt.ok.get(PF, 127n, 2n, hrt, {==}), ((he, Unit{}), ((Unit{}, (Unit{}, (Unit{}, Unit{}))),
          code.gen.ok(PF, hrt, c2, se2, ke, 2n+n, env.with.ok(PF, Con{Nt.Exp.loc{1n+n}, Sl.Exp.loads(2n, n, 0n)}, env, (Unit{}, exp.loads.ok(PF, 2n, n, 0n)), henv), hke, hc2))))))))
    case Fl.Code.pair{+d, +a, +c2} Tuple{ha, hc2}:
      gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), ke, 1n+n), 0n,
        c3 => Nt.Ins.let{Sl.Atom.exp(env, a), Nt.Ins.if{Sl.Test.first(d), Nt.Exp.loc{n}, Sl.Exp.any(), c3, Sl.Ins.stuck()}},
        (atom.exp.ok(PF, env, a, henv, ha), (Unit{}, (Unit{},
          (code.gen.ok(PF, hrt, c2, Sl.Env.with(Sl.Exp.loads(2n, n, 0n), env), ke, 1n+n, env.with.ok(PF, Sl.Exp.loads(2n, n, 0n), env, exp.loads.ok(PF, 2n, n, 0n), henv), hke, hc2), Unit{})))))
    case Fl.Code.data{+a, +c2} Tuple{ha, hc2}:
      gen.with.ok(PF, Sl.Code.gen(c2, env, ke, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()},
        (atom.exp.ok(PF, env, a, henv, ha), (Unit{}, (code.gen.ok(PF, hrt, c2, env, ke, n, henv, hke, hc2), Unit{}))))
    case Fl.Code.rfl{+a, +c2} Tuple{ha, hc2}:
      gen.with.ok(PF, Sl.Code.gen(c2, env, ke, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Sl.Atom.exp(env, a), Sl.Exp.any(), d, Sl.Ins.stuck()},
        (atom.exp.ok(PF, env, a, henv, ha), (Unit{}, (code.gen.ok(PF, hrt, c2, env, ke, n, henv, hke, hc2), Unit{}))))
    case Fl.Code.mat{+a, +j, +h, +m} Tuple{ha, Tuple{hh, hm}}:
      +e = Sl.Atom.exp(env, a)
      +he = atom.exp.ok(PF, env, a, henv, ha)
      gen.or.ok(PF, Sl.Code.gen(h, env, ke, n), Sl.Code.gen(m, env, ke, n), ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Sl.Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Sl.Exp.any(), cm, Sl.Ins.stuck()}},
        (he, (Unit{}, (code.gen.ok(PF, hrt, h, env, ke, n, henv, hke, hh), (he, (Unit{}, (code.gen.ok(PF, hrt, m, env, ke, n, henv, hke, hm), Unit{})))))))
    case Fl.Code.norm{+a, +c2} Tuple{ha, hc2}:
      +he = atom.exp.ok(PF, env, a, henv, ha)
      gen.with.ok(PF, Sl.Code.gen(c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Fl.Norm.room(), d => Sl.Ins.norm(Sl.Atom.exp(env, a), d),
        (he, (Unit{}, (he, (rt.ok.get(PF, 127n, 1n, hrt, {==}), ((he, Unit{}),
          code.gen.ok(PF, hrt, c2, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n, env.snoc.ok(PF, env, Nt.Exp.loc{n}, henv, Unit{}), hke, hc2)))))))
    case Fl.Code.arm{+a, +j, +r, +h, +o, +m} Tuple{ha, Tuple{hh, Tuple{ho, hm}}}:
      +e = Sl.Atom.exp(env, a)
      +he = atom.exp.ok(PF, env, a, henv, ha)
      +s = Sl.Fields.of(Nt.Special.of(j))
      +t = Sl.Tree.of(j, r)
      +gh = Sl.Arm.gen(s, t, r, j, e, n, env, env2 => n2 => Sl.Code.gen(h, env2, ke, n2))
      +go = Sl.Code.gen(o, env, ke, n)
      +gm = Sl.Code.gen(m, env, ke, n)
      gen.or3.ok(PF, gh, go, gm, ch => co => cm => Sl.Arm.ins(Sl.Arm.is_exact(s, o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), e), ch, co, cm),
        arm.ins.ok(PF, Sl.Arm.is_exact(s, o, m, a, j, r), j, r, Sl.Exp.seen(Sl.Tree.named(j), e), Gen.c(gh), Gen.c(go), Gen.c(gm),
          exp.seen.ok(PF, Sl.Tree.named(j), e, he),
          arm.gen.ok(PF, hrt, s, t, r, j, e, n, env, h, ke, he, henv,
            +env2 => +n2 => henv2 => code.gen.ok(PF, hrt, h, env2, ke, n2, henv2, hke, hh)),
          code.gen.ok(PF, hrt, o, env, ke, n, henv, hke, ho),
          code.gen.ok(PF, hrt, m, env, ke, n, henv, hke, hm)))
    case Fl.Code.num{+t, +a, +h, +m} Tuple{ha, Tuple{hh, hm}}:
      atom.local.ok(PF, a, env, n, e => +env2 => +n2 => Sl.Gen.or(Sl.Code.gen(h, env2, ke, n2), Sl.Code.gen(m, env2, ke, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm}), ha, henv,
        +e => +env2 => +n2 => he => +henv2 =>
          gen.or.ok(PF, Sl.Code.gen(h, env2, ke, n2), Sl.Code.gen(m, env2, ke, n2), ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Sl.Exp.any(), ch, cm},
            (he, (Unit{}, (code.gen.ok(PF, hrt, h, env2, ke, n2, henv2, hke, hh), code.gen.ok(PF, hrt, m, env2, ke, n2, henv2, hke, hm))))))
    case Fl.Code.test{+r, +a, +b, +h, +m} Tuple{ha, Tuple{hb, Tuple{hh, hm}}}:
      gen.or.ok(PF, Sl.Code.gen(h, env, ke, n), Sl.Code.gen(m, env, ke, n), ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Sl.Atom.exp(env, a), Sl.Atom.exp(env, b), ch, cm},
        (atom.exp.ok(PF, env, a, henv, ha), (atom.exp.ok(PF, env, b, henv, hb), (code.gen.ok(PF, hrt, h, env, ke, n, henv, hke, hh), code.gen.ok(PF, hrt, m, env, ke, n, henv, hke, hm)))))
    case Fl.Code.len{+a, +h, +m} Tuple{ha, Tuple{hh, hm}}:
      +he = atom.exp.ok(PF, env, a, henv, ha)
      gen.or.ok(PF, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Sl.Code.gen(m, env, ke, 1n+n),
        ch => cm => Sl.Size.ins(Sl.Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
        (he, (Unit{}, ((he, Unit{}), (rt.ok.get(PF, 127n, 104n, hrt, {==}), ((he, (Unit{}, Unit{})), (Unit{}, (Unit{},
          (code.gen.ok(PF, hrt, m, env, ke, 1n+n, henv, hke, hm), code.gen.ok(PF, hrt, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n, env.snoc.ok(PF, env, Nt.Exp.loc{n}, henv, Unit{}), hke, hh))))))))))
    case Fl.Code.at{+a, +x, +i, +h, +m} Tuple{ha, Tuple{hx, Tuple{hi, Tuple{hh, hm}}}}:
      +gor = Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Sl.Code.gen(m, env, ke, 1n+n),
        ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))
      gen.with.ok(PF, gor, Sl.Row.most(), d => d,
        gen.or.ok(PF, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Sl.Code.gen(m, env, ke, 1n+n),
          ch => cm => Sl.Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
          look.call.ok(PF, hrt, x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), Gen.c(Sl.Code.gen(m, env, ke, 1n+n)), Gen.c(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n))}, henv, hx, ha, hi,
            (Unit{}, (Unit{}, (code.gen.ok(PF, hrt, m, env, ke, 1n+n, henv, hke, hm), code.gen.ok(PF, hrt, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n, env.snoc.ok(PF, env, Nt.Exp.loc{n}, henv, Unit{}), hke, hh)))))))
    case Fl.Code.put{+a, +x, +i, +v, +h, +m} Tuple{ha, Tuple{hx, Tuple{hi, Tuple{hv, Tuple{hh, hm}}}}}:
      +gor = Sl.Gen.or(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Sl.Code.gen(m, env, ke, 1n+n),
        ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}))
      gen.with.ok(PF, gor, Fl.Put.room(), d => d,
        gen.or.ok(PF, Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n), Sl.Code.gen(m, env, ke, 1n+n),
          ch => cm => Sl.Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), cm, ch}),
          write.call.ok(PF, hrt, x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Sl.Exp.any(), Gen.c(Sl.Code.gen(m, env, ke, 1n+n)), Gen.c(Sl.Code.gen(h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n))}, henv, hx, ha, hi, hv,
            (Unit{}, (Unit{}, (code.gen.ok(PF, hrt, m, env, ke, 1n+n, henv, hke, hm), code.gen.ok(PF, hrt, h, Sl.Env.snoc(env, Nt.Exp.loc{n}), ke, 1n+n, env.snoc.ok(PF, env, Nt.Exp.loc{n}, henv, Unit{}), hke, hh)))))))
    case Fl.Code.ret{+a} ha:
      (hke, (atom.exp.ok(PF, env, a, henv, ha), (hke, Unit{})))
    case Fl.Code.eval{+a} ha:
      +he = atom.exp.ok(PF, env, a, henv, ha)
      (he, (Unit{}, ((hke, (he, (hke, Unit{}))),
        (he, (Unit{}, (((he, (Unit{}, (he, he))), (he, (hke, Unit{}))), (rt.ok.get(PF, 127n, 4n, hrt, {==}), (he, (hke, Unit{})))))))))
    case Fl.Code.app{+d, +f, +x} Tuple{hf, hx}:
      ins.app.ok(PF, d, Sl.Atom.exp(env, f), Sl.Atom.exp(env, x), ke, atom.exp.ok(PF, env, f, henv, hf), atom.exp.ok(PF, env, x, henv, hx), hke)
    case Fl.Code.apply{+t, +f, +p} Tuple{hf, hp}:
      (rt.ok.get(PF, 127n, Sl.Rt.apply(t), hrt, rt.apply.lt127(t)), (atom.exp.ok(PF, env, f, henv, hf), (atom.exp.ok(PF, env, p, henv, hp), (hke, Unit{}))))
    case Fl.Code.jump{+f, +as} Tuple{hf, has}:
      (hf, exps.app.ok(PF, Sl.Atom.exps(env, as), [ke], atom.exps.ok(PF, env, as, henv, has), (hke, Unit{})))
    case Fl.Code.min{+a, +b} Tuple{ha, hb}:
      (rt.ok.get(PF, 127n, 3n, hrt, {==}), ((atom.exp.ok(PF, env, a, henv, ha), (atom.exp.ok(PF, env, b, henv, hb), Unit{})),
        (Unit{}, (Unit{}, (Unit{}, (hke, (Unit{}, (hke, Unit{}))))))))
    case Fl.Code.stuck{} _:
      Unit{}

def rt.collect.lt127.if(few: Bool, +m: Nat, efew: {Nat.is_lt(m, 25n) == few : Bool}, hle: Le(m, 40n)) ->
  {Nat.is_lt(Sl.Rt.collect.if(few, m), 127n) == True{} : Bool}:
  match few efew:
    case True{} ht:
      K.le.lt(Nat.add(42n, m), 127n,
        Li.lin([m], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{25n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.v{0n}}}, Li.Ex.k{127n}, {==}, (K.lt.le(m, 25n, ht), {==})))
    case False{} _:
      K.le.lt(Nat.add(86n, m), 127n,
        Li.lin([m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{40n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{86n}, Li.Ex.v{0n}}}, Li.Ex.k{127n}, {==}, (hle, {==})))

def rt.collect.lt127(+m: Nat, hle: Le(m, 40n)) -> {Nat.is_lt(Sl.Rt.collect(m), 127n) == True{} : Bool}:
  rt.collect.lt127.if(Nat.is_lt(m, 25n), m, {==}, hle)

def Block.fn(b: Fl.Block) -> Nt.Fn:
  match b:
    case Fl.Block{f, _, _, _}: f

def Block.way(b: Fl.Block) -> Fl.Way:
  match b:
    case Fl.Block{_, w, _, _}: w

def Block.nw(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, n, _}: n

def Block.code(b: Fl.Block) -> Fl.Code:
  match b:
    case Fl.Block{_, _, _, c}: c

def gen.fun.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), g: Sl.Gen, +f: Nt.Fn, +n: Nat,
  hf: PF(f), hle: Le(n, 40n), hc: InsOk(PF, Gen.c(g))) -> FunOk(PF, Sl.Gen.fun(g, f, n)):
  match g hc:
    case Sl.Gen{_, 0n} hc0: hc0
    case Sl.Gen{_, 1n+(+p)} hc0:
      (Unit{}, ((Unit{}, Unit{}), ((rt.ok.get(PF, 127n, Sl.Rt.collect(n), hrt, rt.collect.lt127(n, hle)), exp.locs.ok(PF, n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], (Unit{}, ((hf, Unit{}), Unit{})))), hc0)))

def block.fun.ok(-PF: @+f: Nt.Fn -> Data, +hrt: RtOk(PF, 127n), b: Fl.Block,
  hf: PF(Block.fn(b)), hway: {Fl.Way.fits(Block.way(b), Block.nw(b)) == True{} : Bool}, hc: FlCodeOk(PF, Block.code(b))) ->
  FunOk(PF, Sl.Block.fun(b)):
  match b hf hway hc:
    case Fl.Block{+f, Fl.Way.run{}, +n, +c} hf0 hw0 hc0:
      +env = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      gen.fun.ok(PF, hrt, Sl.Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), f, 1n+n, hf0, hw0,
        code.gen.ok(PF, hrt, c, env, Nt.Exp.loc{n}, 1n+n, env.with.ok(PF, Sl.Exp.locs(n, 0n, Nil{}), Sl.Env{0n, Nil{}}, exp.locs.ok(PF, n, 0n, Nil{}, Unit{}), Unit{}), Unit{}, hc0))
    case Fl.Block{+f, Fl.Way.fun{False{}}, +n, +c} hf0 _ hc0:
      +env = Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n))
      gen.fun.ok(PF, hrt, Sl.Code.gen(c, env, Nt.Exp.loc{2n}, 3n), f, 3n, hf0, {==},
        code.gen.ok(PF, hrt, c, env, Nt.Exp.loc{2n}, 3n, env.with.ok(PF, Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n), Sl.Env{0n, Nil{}}, held.env.ok(PF, n, Nt.Exp.loc{1n}, 0n, 1n, Unit{}), Unit{}), Unit{}, hc0))
    case Fl.Block{+f, Fl.Way.fun{True{}}, +n, +c} hf0 _ hc0:
      +env = Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n))
      gen.fun.ok(PF, hrt, Sl.Code.gen(c, env, Nt.Exp.loc{2n}, 4n), f, 4n, hf0, {==},
        code.gen.ok(PF, hrt, c, env, Nt.Exp.loc{2n}, 4n, env.with.ok(PF, Sl.Held.env(n, Nt.Exp.loc{1n}, 0n, 1n), Sl.Env{0n, Nil{}}, held.env.ok(PF, n, Nt.Exp.loc{1n}, 0n, 1n, Unit{}), Unit{}), Unit{}, hc0))
    case Fl.Block{+f, Fl.Way.exp{}, +n, +c} hf0 _ hc0:
      +env = Sl.Env.of(Sl.Exp.loads(n, 0n, 1n))
      gen.fun.ok(PF, hrt, Sl.Code.gen(c, env, Nt.Exp.loc{1n}, 2n), f, 2n, hf0, {==},
        code.gen.ok(PF, hrt, c, env, Nt.Exp.loc{1n}, 2n, env.with.ok(PF, Sl.Exp.loads(n, 0n, 1n), Sl.Env{0n, Nil{}}, exp.loads.ok(PF, n, 0n, 1n), Unit{}), Unit{}, hc0))
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c} hf0 _ hc0:
      +env = Sl.Env.of(Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n))
      gen.fun.ok(PF, hrt, Sl.Code.gen(c, env, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n, hf0, {==},
        code.gen.ok(PF, hrt, c, env, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, env.with.ok(PF, Sl.Held.env(n, Nt.Exp.loc{0n}, 1n, 2n), Sl.Env{0n, Nil{}}, held.env.ok(PF, n, Nt.Exp.loc{0n}, 1n, 2n, Unit{}), Unit{}), Unit{}, hc0))
