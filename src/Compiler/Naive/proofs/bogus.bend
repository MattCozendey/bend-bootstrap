# Naive: a node that takes the components of a value that is no pair
# ==================================================================
#
# The code of a Prj gives its argument to its child, which looks into it. When
# the argument is no pair, the child is stuck before anything else.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../impl.bend as Nv
import ./kit.bend as K
import ./vals.bend as V
import ./ops.bend as O
import ./pick.bend as P
import ./nodes.bend as N
import ./nodes2.bend as M

def split.no(d: Bool, v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, h: {M.is_tup(v) == False{} : Bool}) ->
  {K.At{Cd.Step.split(d, v, c, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}:
  match v:
    case Cd.Val.tup{_, _, _}:
      K.ft({K.At{Cd.Step.split(d, v, c, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def unpair.no(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, h: {M.is_tup(v) == False{} : Bool}) ->
  {K.At{Cd.Step.unpair(v, c, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}:
  match v:
    case Cd.Val.tup{_, _, _}:
      K.ft({K.At{Cd.Step.unpair(v, c, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

def case.no(v: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, g: {M.is_tup(v) == False{} : Bool}) ->
  {K.At{Cd.Step.case(v, k, n, h, m, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}:
  match v:
    case Cd.Val.tup{_, _, _}:
      K.ft({K.At{Cd.Step.case(v, k, n, h, m, e, fs), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At}, g)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# the instructions that follow the unpair of Pend.args.ops, then c
def two.rest(+n: Nat, c: Cd.Code) -> Cd.Code:
  Cd.Code.con{Cd.Atom.loc{4n+n}, Cd.Atom.loc{1n+n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{5n+n},
    Cd.Code.con{Cd.Atom.loc{3n+n}, Cd.Atom.loc{6n+n}, Cd.Code.con{Cd.Atom.loc{2n+n}, Cd.Atom.loc{7n+n}, c}}}}

# the code of o, with the value x of no pair where two components wait
def Bog(-Z: Cd.Val, -kd: List<&2, Cd.Def>, -o: Nv.Out, -vs: Cd.Val, -x: Cd.Val, -r: Cd.Val, -fs: List<&2, Cd.Frame>) -> Data:
  K.KR1(kd, N.St(Nv.Out.code(o), N.en2(Z, P.pick(N.ms(o), vs), Cd.Val.con{x, r}), fs), Cd.Step.stuck{})

def bog.mat(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, few: Bool, +n: Nat, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out, -kd: List<&2, Cd.Def>, -vs: Cd.Val, +x: Cd.Val, -r: Cd.Val, -fs: List<&2, Cd.Frame>, h: {M.is_tup(x) == False{} : Bool}) ->
  Bog(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mat.mode.case(few, n), k, a, b), vs, x, r, fs):
  match few a b:
    case True{} Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (1n, case.no(x, k, n,
        Nv.Mat.case.code(me, Nv.Ops.rebuild(Nv.Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Con{Nv.Pend.fields{n, t}, rest}, ch),
        Nv.Code.trim(me, sm, sh, Nv.Atom.e(), 5n, Con{Nv.Pend.two{t}, rest}, Nv.Atom.p(), cm),
        Cd.Val.con{P.pick(Nv.Mask.or(sh, sm), vs), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}, fs, h))
    case False{} Nv.Out{+sh, +ch, _, _, _} Nv.Out{+sm, +cm, _, _, _}:
      (1n, split.no(few, x, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(few), Cd.Atom.loc{7n},
          Cd.Code.mat{Cd.Atom.loc{5n}, k, M.mat.two.c1(me, k, t, rest, sh, ch, sm, cm), M.mat.two.c2(me, k, t, rest, sh, ch, sm, cm)}}},
        Cd.Val.con{P.pick(Nv.Mask.or(sh, sm), vs), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}, fs, h))

def bog.leaf(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>, o: Nv.Out, -kd: List<&2, Cd.Def>, -vs: Cd.Val, +x: Cd.Val, -r: Cd.Val, -fs: List<&2, Cd.Frame>, h: {M.is_tup(x) == False{} : Bool}) ->
  Bog(Z, kd, Nv.Out.leaf(Con{Nv.Pend.two{t}, rest}, me, o), vs, x, r, fs):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (1n, unpair.no(x, two.rest(3n, Cd.Code.push{Cd.Code.apply{Nv.Pend.is_raw(Con{Nv.Pend.two{t}, rest}), Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{11n}], Cd.Code.cut{[Nv.Atom.e()], c}}),
        Cd.Val.con{P.pick(s, vs), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}, fs, h))

def bog.found(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, o: Nv.Ops, +dead: Bool, +s: List<&2, Bool>, +v: List<&2, Bool>, +t2: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +c: Cd.Code,
  +kd: List<&2, Cd.Def>, +X0: Cd.Val, -xv: Cd.Val, +x: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>,
  h: O.Tr(kd, X0, X0, o, xv), hp: {Cd.Atom.val(kd, X0, Nv.Atom.p()) == Some{Cd.Val.con{x, r}} : Maybe<&2, Cd.Val>}, hx: {M.is_tup(x) == False{} : Bool}) ->
  K.KR1(kd, N.St(Nv.Call.arg.found(me, o, dead, s, v, t2, Con{Nv.Pend.two{t}, rest}, c), X0, fs), Cd.Step.stuck{}):
  match o:
    case Nv.Ops{+ops, +a, +n}:
      (+X, he, +hx2, hv, hn0) = h
      +hn = {hn0 : {V.len(X) == n : Nat}}
      +c1 = two.rest(n, Cd.Code.con{a, Cd.Atom.loc{8n+n}, Cd.Code.con{Nv.Atom.flag(dead), Cd.Atom.loc{9n+n}, Nv.Code.trim(me, s, v, Nv.Atom.e(), 11n+n, Con{Nv.Pend.arg{t2}, Con{Nv.Pend.arg{t}, Con{Nv.Pend.arg{t}, rest}}}, Cd.Atom.loc{10n+n}, c)}})
      +c2 = {Cd.Code.unpair{Cd.Atom.loc{n}, c1} : Cd.Code}
      +X1 = Cd.Val.snoc(X, x)
      +X2 = Cd.Val.snoc(X1, r)
      K.kr.trans2(kd, N.St(Nv.Ops.code(ops, Cd.Code.open{Nv.Atom.p(), c2}), X0, fs), N.St(Cd.Code.open{Nv.Atom.p(), c2}, X, fs), Cd.Step.stuck{},
        O.ex.run(ops, kd, X0, X, Cd.Code.open{Nv.Atom.p(), c2}, fs, he),
        K.kr.trans1(kd, N.St(Cd.Code.open{Nv.Atom.p(), c2}, X, fs), N.St(c2, X2, fs), Cd.Step.stuck{},
          (0n, O.op.run(kd, Nv.Op.open{Nv.Atom.p()}, X, X2, c2, fs, (x, r, V.atom.ext(kd, X0, X, Nv.Atom.p(), Cd.Val.con{x, r}, hx2, hp), {==}))),
          (1n, (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, X2, Cd.Atom.loc{n}), Some{x}, V.atom.old(kd, X1, Cd.Atom.loc{n}, r, x, V.at.new2(X, x, n, hn))) :
              {K.At{Cd.Step.with(_, z => Cd.Step.unpair(z, c1, X2, fs)), 0n} == K.At{Cd.Step.stuck{}, 0n} : K.At};
            unpair.no(x, c1, X2, fs, hx) : {K.path(1n, kd, N.St(c2, X2, fs)) == K.At{Cd.Step.stuck{}, 0n} : K.At}))))

def bog.mode(+me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, n: Maybe<&2, Nat>, +t: Bool, +rest: List<&2, Nv.Pend>, +k: List<&2, Word(8n)>, a: Nv.Out, b: Nv.Out,
  -kd: List<&2, Cd.Def>, -vs: Cd.Val, +x: Cd.Val, -r: Cd.Val, -fs: List<&2, Cd.Frame>, h: {M.is_tup(x) == False{} : Bool}) ->
  Bog(Z, kd, Nv.Mat.out(me, Con{Nv.Pend.two{t}, rest}, Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, n), k, a, b), vs, x, r, fs):
  match n:
    case Some{+m}:
      bog.mat(me, Z, Nat.is_lt(m, 16n), m, t, rest, k, a, b, kd, vs, x, r, fs, h)
    case None{}:
      bog.mat(me, Z, False{}, 0n, t, rest, k, a, b, kd, vs, x, r, fs, h)

# whatever the child is
def bogus(u: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, +Z: Cd.Val, +t: Bool, +rest: List<&2, Nv.Pend>,
  +kd: List<&2, Cd.Def>, +vs: Cd.Val, +x: Cd.Val, +r: Cd.Val, +fs: List<&2, Cd.Frame>, h: {M.is_tup(x) == False{} : Bool}) ->
  Bog(Z, kd, Nv.Term.out(sg, u, tn, me, None{}, Con{Nv.Pend.two{t}, rest}), vs, x, r, fs):
  match u:
    case Bk.Term.Var{+i}:
      bog.leaf(me, Z, t, rest, Nv.Var.out(i, List.get(&2, Bool, tn, i)), kd, vs, x, r, fs, h)
    case Bk.Term.Ref{+k}:
      bog.leaf(me, Z, t, rest, Nv.Ref.out(k, Nm.Trie.get(Nv.Sig, k, sg)), kd, vs, x, r, fs, h)
    case Bk.Term.Ann{+a, _}:
      bog.leaf(me, Z, t, rest, Nv.Ann.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})), kd, vs, x, r, fs, h)
    case Bk.Term.Let{+q, +v, +f}:
      bog.leaf(me, Z, t, rest, Nv.Let.out(q, Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})), kd, vs, x, r, fs, h)
    case Bk.Term.Typ{_}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Min{+a, +b}:
      bog.leaf(me, Z, t, rest, Nv.Min.out(Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), kd, vs, x, r, fs, h)
    case Bk.Term.All{_, _, _}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Lam{+q, +b}:
      {\{Nv.Out: +s => +c => _ => _ => _ => (1n, split.no(Cd.Quan.is_dead(q), x, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Nv.Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Nv.Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c)}}, Cd.Val.con{P.pick(Nv.Mask.tail(s), vs), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}, fs, h)); \{}} : @o2: Nv.Out -> Bog(Z, kd, Nv.Lam.out(me, Con{Nv.Pend.two{t}, rest}, q, o2), vs, x, r, fs)}(Nv.Term.out(sg, b, Con{Nv.Lam.is_raw(Cd.Quan.is_dead(q), Con{Nv.Pend.two{t}, rest}), tn}, me, None{}, Con{Nv.Pend.arg{t}, rest}))
    case Bk.Term.App{+q, +f, +a}:
      {\{Nv.Call.arg: v3 => +t2 => f0 => g0 => {\{Some: +i2 => \{Nv.Out: +s3 => +c3 => _ => _ => _ => (+one = Nv.Mask.one(i2); +l = P.pick(Nv.Mask.or(s3, one), vs); +X0 = N.en2(Z, l, Cd.Val.con{x, r}); bog.found(me, Z, Nv.Ops.entry(Nv.Mask.rank(s3, i2), Nv.Atom.e(), 3n, Nil{}), Cd.Quan.is_dead(q), s3, one, t2, t, rest, c3, kd, X0, P.nthv(i2, vs), x, r, fs, P.tr.entry(Nv.Mask.rank(s3, i2), kd, X0, X0, Nv.Atom.e(), l, P.nthv(i2, vs), 3n, Nil{}, {==}, {==}, {==}, P.nth.pick(s3, i2, vs)), {==}, h)); \{}}; \{None: \{Nv.Out: +s3 => +c3 => _ => _ => _ => (+l = P.pick(s3, vs); +X0 = N.en2(Z, l, Cd.Val.con{x, r}); bog.found(me, Z, Nv.Ops{Nil{}, Cd.Atom.bad{}, 3n}, Cd.Quan.is_dead(q), s3, Nil{}, t2, t, rest, c3, kd, X0, Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, x, r, fs, (X0, {==}, V.ext.refl(X0), {==}, {==}), {==}, h)); \{}}; \{}}} : @v2: Maybe<&2, Nat> -> @f2: Nv.Out -> Bog(Z, kd, Nv.App.out(me, Nv.Call.arg{v2, t2}, Cd.Quan.is_dead(q), Con{Nv.Pend.two{t}, rest}, f2, g0), vs, x, r, fs)}(v3, f0); \{Nv.Call.run: \{Nv.Out: +sf => +cf => _ => +af => +p => \{Nv.Out: +sx => +cx => +rx => _ => _ => bog.leaf(me, Z, t, rest, Nv.Call.run.out(Cd.Quan.is_dead(q), p, sf, cf, af, sx, Nv.Code.pick(Cd.Quan.is_dead(q), cx, rx)), kd, vs, x, r, fs, h); \{}}; \{}}; \{}}} : @o4: Nv.Call -> @f3: Nv.Out -> @g2: Nv.Out -> Bog(Z, kd, Nv.App.out(me, o4, Cd.Quan.is_dead(q), Con{Nv.Pend.two{t}, rest}, f3, g2), vs, x, r, fs)}(Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), a, tn), Nv.Term.out(sg, f, tn, Nv.Call.in_tree(Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), a, tn), me), Some{El.Term.takes(El.Term.head(f))}, Nv.Call.args(Nv.Call.mode(El.Term.takes(El.Term.head(f)), Bool.or(Nv.Me.tree(me), Cd.Quan.is_dead(q)), a, tn), Con{Nv.Pend.two{t}, rest})), Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}))
    case Bk.Term.Sig{_, _, _}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Tup{+q, +a, +b}:
      bog.leaf(me, Z, t, rest, Nv.Tup.out(q, Nv.Term.out(sg, a, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})), kd, vs, x, r, fs, h)
    case Bk.Term.Prj{+g}:
      {\{Nv.Out: +s2 => +c2 => _ => _ => _ => (1n, split.no(False{}, x, Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Nv.Atom.flag(False{}), Cd.Atom.loc{7n}, Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.cut{[Nv.Atom.e(), Cd.Atom.loc{9n}, Nv.Atom.all()], c2}}}}, Cd.Val.con{P.pick(s2, vs), Cd.Val.con{Cd.Val.con{x, r}, Cd.Val.con{Z, Cd.Val.con{x, Cd.Val.con{r, Cd.Val.nil{}}}}}}, fs, h)); \{}} : @o3: Nv.Out -> Bog(Z, kd, Nv.Prj.out(me, Con{Nv.Pend.two{t}, rest}, o3), vs, x, r, fs)}(Nv.Term.out(sg, g, tn, me, None{}, Con{Nv.Pend.two{t}, Con{Nv.Pend.arg{t}, rest}}))
    case Bk.Term.Enu{_}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Lab{+k}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}), kd, vs, x, r, fs, h)
    case Bk.Term.Mat{+k, +a, +b}:
      bog.mode(me, Z, Nv.Mat.fields(a), t, rest, k,
        Nv.Term.out(sg, a, tn, me, None{}, Nv.Mat.hit(Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, Nv.Mat.fields(a)), Con{Nv.Pend.two{t}, rest})),
        Nv.Term.out(sg, b, tn, me, None{}, Nv.Mat.miss(Nv.Mat.mode(Con{Nv.Pend.two{t}, rest}, Nv.Mat.fields(a)), Con{Nv.Pend.two{t}, rest})), kd, vs, x, r, fs, h)
    case Bk.Term.Efq{}:
      (0n, {==})
    case Bk.Term.Eql{_, _, _}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Rfl{}:
      bog.leaf(me, Z, t, rest, Nv.Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}), kd, vs, x, r, fs, h)
    case Bk.Term.Rwt{+e, _, +f}:
      bog.leaf(me, Z, t, rest, Nv.Rwt.out(Nv.Term.out(sg, e, tn, None{}, None{}, Nil{}), Nv.Term.out(sg, f, tn, None{}, None{}, Nil{})), kd, vs, x, r, fs, h)
