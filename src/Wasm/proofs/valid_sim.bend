import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old
import ../shared/valid.bend as Vd
import ./down.bend as Down
import ./facts.bend as F
import ./valid_word.bend as W
import ./valid_stack.bend as S

# Validation of the old subset
# ============================
#
# A module that down (down.bend) takes to the old model (Wasm/i32/impl.bend), and that
# the old validator accepts, the validator (valid.bend) accepts. Each step of
# the old validator, on a stack of h i32 values, is one of the validator on h
# i32 operands (valid_stack.bend).

# Context
# -------

# what stays the same in a function's body: its number of locals, the old
# module's types and functions, the memories, and what the validator's
# context holds besides
type Env is Data:
  Env{
    m: Nat,
    ots: List<&2, Old.Wasm.Type>,
    ofs: List<&2, Old.Wasm.Func>,
    mems: List<&2, Sx.Wasm.Memtype>,
    canon: List<&2, U32>,
    datas: U32,
    refs: List<&2, U32>,
    ret: List<&2, Sx.Wasm.Valtype>}

def Env.m(e: Env) -> Nat:
  match e:
    case Env{m, _, _, _, _, _, _, _}:
      m

def Env.ots(e: Env) -> List<&2, Old.Wasm.Type>:
  match e:
    case Env{_, ots, _, _, _, _, _, _}:
      ots

def Env.ofs(e: Env) -> List<&2, Old.Wasm.Func>:
  match e:
    case Env{_, _, ofs, _, _, _, _, _}:
      ofs

def Env.mems(e: Env) -> List<&2, Sx.Wasm.Memtype>:
  match e:
    case Env{_, _, _, mems, _, _, _, _}:
      mems

def Env.canon(e: Env) -> List<&2, U32>:
  match e:
    case Env{_, _, _, _, canon, _, _, _}:
      canon

def Env.datas(e: Env) -> U32:
  match e:
    case Env{_, _, _, _, _, datas, _, _}:
      datas

def Env.refs(e: Env) -> List<&2, U32>:
  match e:
    case Env{_, _, _, _, _, _, refs, _}:
      refs

def Env.ret(e: Env) -> List<&2, Sx.Wasm.Valtype>:
  match e:
    case Env{_, _, _, _, _, _, _, ret}:
      ret

# the validator's context, with the labels of the old labels lo
def nc(+e: Env, lo: List<&2, Nat>) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{S.fts(Env.ots(e)), Env.canon(e), S.tis(Env.ofs(e)), [], Env.mems(e), [], [], [], Env.datas(e), Env.refs(e),
    S.labels(lo), Env.ret(e)}

# the old validator on instructions oxs from the height h, inside the labels lo
def og(+e: Env, oxs: List<&2, Old.Wasm.Instr>, h: Nat, lo: List<&2, Nat>) -> Maybe<&2, Old.Wasm.Height>:
  Old.Wasm.valid.go(oxs, h, lo, U32.from_nat(Env.m(e)), Env.ots(e), Env.ofs(e), S.has_mem(Env.mems(e)))

def st(e: Env, h: Nat, poly: Bool) -> Vd.Wasm.Stack:
  S.stk(h, poly, Env.m(e))

def sim(e: Env, poly: Bool, o: Maybe<&2, Old.Wasm.Height>) -> Maybe<&2, Vd.Wasm.Stack>:
  S.sims(poly, Env.m(e), o)

# the claim of go: the validator ends the instructions xs, whose down is oxs,
# at the stack of the old validator's height
def G(e: Env, lo: List<&2, Nat>, xs: List<&2, Sx.Wasm.Instr>, oxs: List<&2, Old.Wasm.Instr>, h: Nat, poly: Bool) -> Type:
  {Vd.Wasm.valid.go(xs, nc(e, lo), st(e, h, poly)) == sim(e, poly, og(e, oxs, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}

def V(e: Env, lo: List<&2, Nat>, oxs: List<&2, Old.Wasm.Instr>, h: Nat) -> Type:
  {Maybe.is_some(&2, Old.Wasm.Height, og(e, oxs, h, lo)) == True{} : Bool}

# the claim of go on the instructions after one
def IH(e: Env, lo: List<&2, Nat>, rest: List<&2, Sx.Wasm.Instr>, orest: List<&2, Old.Wasm.Instr>) -> Type:
  @H:Nat -> @poly:Bool -> V(e, lo, orest, H) -> G(e, lo, rest, orest, H, poly)

# Steps
# -----

def plain.of(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +oi: Old.Wasm.Instr,
  mr: Maybe<&2, List<&2, Old.Wasm.Instr>>, er: {Down.instrs(rest) == mr : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.cons(Old.Wasm.Instr, Some{oi}, mr) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h),
  k: @orest:List<&2, Old.Wasm.Instr> -> {Down.instrs(rest) == Some{orest} : Maybe<&2, List<&2, Old.Wasm.Instr>>} ->
    V(e, lo, Con{oi, orest}, h) -> G(e, lo, Con{i, rest}, Con{oi, orest}, h, poly)
) -> G(e, lo, Con{i, rest}, oxs, h, poly):
  match mr:
    case None{}:
      W.none_some(List<&2, Old.Wasm.Instr>, G(e, lo, Con{i, rest}, oxs, h, poly), oxs, hd)
    case Some{+orest}:
      +q = W.some_inj(List<&2, Old.Wasm.Instr>, Con{oi, orest}, oxs, hd)
      %q : G(e, lo, Con{i, rest}, _, h, poly)
      k(orest, er, {(%Equal.sym(List<&2, Old.Wasm.Instr>, Con{oi, orest}, oxs, q) : V(e, lo, _, h); hv) : V(e, lo, Con{oi, orest}, h)})

# an instruction i, of down oi, then rest
def plain(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +oi: Old.Wasm.Instr,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.cons(Old.Wasm.Instr, Some{oi}, Down.instrs(rest)) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h),
  k: @orest:List<&2, Old.Wasm.Instr> -> {Down.instrs(rest) == Some{orest} : Maybe<&2, List<&2, Old.Wasm.Instr>>} ->
    V(e, lo, Con{oi, orest}, h) -> G(e, lo, Con{i, rest}, Con{oi, orest}, h, poly)
) -> G(e, lo, Con{i, rest}, oxs, h, poly):
  plain.of(e, lo, h, poly, i, rest, oi, Down.instrs(rest), {==}, oxs, hd, hv, k)

# an instruction i, of down mo, then rest
def plain.mo(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, mo: Maybe<&2, Old.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.cons(Old.Wasm.Instr, mo, Down.instrs(rest)) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h),
  k: @oi:Old.Wasm.Instr -> {mo == Some{oi} : Maybe<&2, Old.Wasm.Instr>} -> @orest:List<&2, Old.Wasm.Instr> ->
    {Down.instrs(rest) == Some{orest} : Maybe<&2, List<&2, Old.Wasm.Instr>>} ->
    V(e, lo, Con{oi, orest}, h) -> G(e, lo, Con{i, rest}, Con{oi, orest}, h, poly)
) -> G(e, lo, Con{i, rest}, oxs, h, poly):
  match mo:
    case None{}:
      W.none_some(List<&2, Old.Wasm.Instr>, G(e, lo, Con{i, rest}, oxs, h, poly), oxs, hd)
    case Some{+oi}:
      plain.of(e, lo, h, poly, i, rest, oi, Down.instrs(rest), {==}, oxs, hd, hv, k(oi, {==}))

# an instruction outside the subset
def no(-G: Type, mr: Maybe<&2, List<&2, Old.Wasm.Instr>>, -oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.cons(Old.Wasm.Instr, None{}, mr) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>}) -> G:
  W.none_some(List<&2, Old.Wasm.Instr>, G, oxs, hd)

# a check of the old validator that holds
def if_ok(
  b: Bool, -more: Unit -> Maybe<&2, Old.Wasm.Height>, -X: Maybe<&2, Vd.Wasm.Stack>, +e: Env, +poly: Bool,
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.if(b, more)) == True{} : Bool},
  k: {b == True{} : Bool} -> {Maybe.is_some(&2, Old.Wasm.Height, more(Unit{})) == True{} : Bool} ->
    {X == sim(e, poly, more(Unit{})) : Maybe<&2, Vd.Wasm.Stack>}
) -> {X == sim(e, poly, Old.Wasm.valid.if(b, more)) : Maybe<&2, Vd.Wasm.Stack>}:
  match b:
    case True{}:
      k({==}, hv)
    case False{}:
      F.ft({X == sim(e, poly, Old.Wasm.valid.if(False{}, more)) : Maybe<&2, Vd.Wasm.Stack>}, hv)

# an instruction of the type of p i32s to q i32s, on p + d i32s
def n.apply(
  +c: Vd.Wasm.Ctx, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +p: Nat, +q: Nat, +d: Nat, +poly: Bool, +m: Nat,
  -R: Maybe<&2, Vd.Wasm.Stack>,
  hs: {Vd.Wasm.valid.step(c, i, S.stk(Nat.add(p, d), poly, m)) ==
    Vd.Wasm.valid.apply(c, Vd.Wasm.valid.type(c, i), S.stk(Nat.add(p, d), poly, m)) : Maybe<&2, Vd.Wasm.Stack>},
  ty: {Vd.Wasm.valid.type(c, i) == Some{Sx.Wasm.Functype{S.i32s(p), S.i32s(q)}} : Maybe<&2, Sx.Wasm.Functype>},
  ih: {Vd.Wasm.valid.go(rest, c, S.stk(Nat.add(q, d), poly, m)) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.step(c, i, S.stk(Nat.add(p, d), poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) ==
  R : Maybe<&2, Vd.Wasm.Stack>}:
  +s0 = S.stk(Nat.add(p, d), poly, m)
  +L = S.locs(m)
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.step(c, i, s0), Vd.Wasm.valid.apply(c, Vd.Wasm.valid.type(c, i), s0), hs) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, _, s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.type(c, i), Some{Sx.Wasm.Functype{S.i32s(p), S.i32s(q)}}, ty) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s0), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, s0, S.i32s(p)), Some{Vd.Wasm.Stack{S.ops(d), poly, L}}, S.pops_ops(c, p, d, poly, L)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes(S.i32s(q), b), _),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Vd.Wasm.Stack, Vd.Wasm.valid.pushes(S.i32s(q), Vd.Wasm.Stack{S.ops(d), poly, L}), Vd.Wasm.Stack{S.ops(Nat.add(q, d)), poly, L},
    S.pushes_ops(q, d, poly, L)) : {Vd.Wasm.valid.go(rest, c, _) == R : Maybe<&2, Vd.Wasm.Stack>}
  ih

# the validator on an instruction i that is not structured, then rest
def B(+e: Env, +lo: List<&2, Nat>, i: Sx.Wasm.Instr, rest: List<&2, Sx.Wasm.Instr>, h: Nat, poly: Bool) -> Maybe<&2, Vd.Wasm.Stack>:
  Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.step(nc(e, lo), i, st(e, h, poly)), s => Vd.Wasm.valid.go(rest, nc(e, lo), s))

def GB(+e: Env, +lo: List<&2, Nat>, i: Sx.Wasm.Instr, rest: List<&2, Sx.Wasm.Instr>, oxs: List<&2, Old.Wasm.Instr>, +h: Nat, +poly: Bool) -> Type:
  {B(e, lo, i, rest, h, poly) == sim(e, poly, og(e, oxs, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}

# the claim of go on the instructions after one, of any down
def IHs(e: Env, lo: List<&2, Nat>, rest: List<&2, Sx.Wasm.Instr>) -> Type:
  @orest:List<&2, Old.Wasm.Instr> -> {Down.instrs(rest) == Some{orest} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> IH(e, lo, rest, orest)

# the step of i keeps to the type of i
def TS(+e: Env, +lo: List<&2, Nat>, +i: Sx.Wasm.Instr, +s: Vd.Wasm.Stack) -> Type:
  {Vd.Wasm.valid.step(nc(e, lo), i, s) == Vd.Wasm.valid.apply(nc(e, lo), Vd.Wasm.valid.type(nc(e, lo), i), s) : Maybe<&2, Vd.Wasm.Stack>}

def TY(+e: Env, +lo: List<&2, Nat>, +i: Sx.Wasm.Instr, p: Nat, q: Nat) -> Type:
  {Vd.Wasm.valid.type(nc(e, lo), i) == Some{Sx.Wasm.Functype{S.i32s(p), S.i32s(q)}} : Maybe<&2, Sx.Wasm.Functype>}

# Numeric instructions
# --------------------

def s.op.h(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  ty: TY(e, lo, i, 2n, 1n), hs: @d:Nat -> TS(e, lo, i, st(e, 2n+d, poly)), eb: {Nat.is_ge(h, 2n) == True{} : Bool},
  ih: G(e, lo, rest, orest, Nat.sub(h, 1n), poly)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, og(e, orest, Nat.sub(h, 1n), lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  match h:
    case 0n:
      F.ft({B(e, lo, i, rest, 0n, poly) == sim(e, poly, og(e, orest, Nat.sub(0n, 1n), lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
    case 1n+g:
      match g:
        case 0n:
          F.ft({B(e, lo, i, rest, 1n, poly) == sim(e, poly, og(e, orest, Nat.sub(1n, 1n), lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
        case 1n+d:
          n.apply(nc(e, lo), i, rest, 2n, 1n, d, poly, Env.m(e), sim(e, poly, og(e, orest, 1n+d, lo)), hs(d), ty, ih)

# a binary operator or a comparison of i32s
def s.op(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  +oop: Old.Wasm.Op, ty: TY(e, lo, i, 2n, 1n), hs: @d:Nat -> TS(e, lo, i, st(e, 2n+d, poly)),
  hv: V(e, lo, Con{Old.Wasm.Instr.op{oop}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, i, rest, Con{Old.Wasm.Instr.op{oop}, orest}, h, poly):
  if_ok(Nat.is_ge(h, 2n), u => og(e, orest, Nat.sub(h, 1n), lo), B(e, lo, i, rest, h, poly), e, poly, hv,
    eb => hv2 => s.op.h(e, lo, h, poly, i, rest, orest, ty, hs, eb, ih(Nat.sub(h, 1n), poly, hv2)))

# an instruction of 1 i32 to 1 i32, under the old check cond
def s.u11.h(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  ty: TY(e, lo, i, 1n, 1n), hs: @d:Nat -> TS(e, lo, i, st(e, 1n+d, poly)), eb: {Nat.is_ge(h, 1n) == True{} : Bool},
  ih: G(e, lo, rest, orest, h, poly)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, og(e, orest, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  match h:
    case 0n:
      F.ft({B(e, lo, i, rest, 0n, poly) == sim(e, poly, og(e, orest, 0n, lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
    case 1n+d:
      n.apply(nc(e, lo), i, rest, 1n, 1n, d, poly, Env.m(e), sim(e, poly, og(e, orest, 1n+d, lo)), hs(d), ty, ih)

def s.u11(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  cond: Bool, ec: {cond == True{} : Bool} -> {Nat.is_ge(h, 1n) == True{} : Bool}, ty: {cond == True{} : Bool} -> TY(e, lo, i, 1n, 1n),
  hs: @d:Nat -> TS(e, lo, i, st(e, 1n+d, poly)),
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.if(cond, u => og(e, orest, h, lo))) == True{} : Bool}, ih: IH(e, lo, rest, orest)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, Old.Wasm.valid.if(cond, u => og(e, orest, h, lo))) : Maybe<&2, Vd.Wasm.Stack>}:
  if_ok(cond, u => og(e, orest, h, lo), B(e, lo, i, rest, h, poly), e, poly, hv,
    +eb => hv2 => s.u11.h(e, lo, h, poly, i, rest, orest, ty(eb), hs, ec(eb), ih(h, poly, hv2)))

# an instruction of 2 i32s to none, under the old check cond
def s.u20.h(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  ty: TY(e, lo, i, 2n, 0n), hs: @d:Nat -> TS(e, lo, i, st(e, 2n+d, poly)), eb: {Nat.is_ge(h, 2n) == True{} : Bool},
  ih: G(e, lo, rest, orest, Nat.sub(h, 2n), poly)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, og(e, orest, Nat.sub(h, 2n), lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  match h:
    case 0n:
      F.ft({B(e, lo, i, rest, 0n, poly) == sim(e, poly, og(e, orest, Nat.sub(0n, 2n), lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
    case 1n+g:
      match g:
        case 0n:
          F.ft({B(e, lo, i, rest, 1n, poly) == sim(e, poly, og(e, orest, Nat.sub(1n, 2n), lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
        case 1n+(+d):
          +R = sim(e, poly, og(e, orest, Nat.sub(d, 0n), lo))
          n.apply(nc(e, lo), i, rest, 2n, 0n, d, poly, Env.m(e), R, hs(d), ty,
            {(%S.sub_zero(d) : {Vd.Wasm.valid.go(rest, nc(e, lo), st(e, _, poly)) == R : Maybe<&2, Vd.Wasm.Stack>}; ih) :
              {Vd.Wasm.valid.go(rest, nc(e, lo), st(e, d, poly)) == R : Maybe<&2, Vd.Wasm.Stack>}})

def s.u20(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  cond: Bool, ec: {cond == True{} : Bool} -> {Nat.is_ge(h, 2n) == True{} : Bool}, ty: {cond == True{} : Bool} -> TY(e, lo, i, 2n, 0n),
  hs: @d:Nat -> TS(e, lo, i, st(e, 2n+d, poly)),
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.if(cond, u => og(e, orest, Nat.sub(h, 2n), lo))) == True{} : Bool},
  ih: IH(e, lo, rest, orest)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, Old.Wasm.valid.if(cond, u => og(e, orest, Nat.sub(h, 2n), lo))) : Maybe<&2, Vd.Wasm.Stack>}:
  if_ok(cond, u => og(e, orest, Nat.sub(h, 2n), lo), B(e, lo, i, rest, h, poly), e, poly, hv,
    +eb => hv2 => s.u20.h(e, lo, h, poly, i, rest, orest, ty(eb), hs, ec(eb), ih(Nat.sub(h, 2n), poly, hv2)))

# an instruction of no operand to 1 i32, under the old check cond
def s.u01(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  cond: Bool, ty: {cond == True{} : Bool} -> TY(e, lo, i, 0n, 1n), hs: TS(e, lo, i, st(e, h, poly)),
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.if(cond, u => og(e, orest, 1n+h, lo))) == True{} : Bool},
  ih: IH(e, lo, rest, orest)
) -> {B(e, lo, i, rest, h, poly) == sim(e, poly, Old.Wasm.valid.if(cond, u => og(e, orest, 1n+h, lo))) : Maybe<&2, Vd.Wasm.Stack>}:
  if_ok(cond, u => og(e, orest, 1n+h, lo), B(e, lo, i, rest, h, poly), e, poly, hv,
    eb => hv2 => n.apply(nc(e, lo), i, rest, 0n, 1n, h, poly, Env.m(e), sim(e, poly, og(e, orest, 1n+h, lo)), hs, ty(eb), ih(1n+h, poly, hv2)))

# Locals
# ------

def n.lget(
  +c: Vd.Wasm.Ctx, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat, +poly: Bool, +m: Nat, -R: Maybe<&2, Vd.Wasm.Stack>,
  eb: {U32.is_lt(x, U32.from_nat(m)) == True{} : Bool}, ih: {Vd.Wasm.valid.go(rest, c, S.stk(1n+h, poly, m)) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.step(c, Sx.Wasm.Instr.local_get{x}, S.stk(h, poly, m)),
  s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}:
  +l = {Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()} : Vd.Wasm.Local}
  %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, S.locs(m), x), Some{l}, W.at_rep(Vd.Wasm.Local, m, l, x, W.lt_from_nat(x, m, eb))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_get.of(_, S.stk(h, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  ih

def s.lget(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.local_get{x}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.local_get{x}, rest, Con{Old.Wasm.Instr.local_get{x}, orest}, h, poly):
  if_ok(U32.is_lt(x, U32.from_nat(Env.m(e))), u => og(e, orest, 1n+h, lo), B(e, lo, Sx.Wasm.Instr.local_get{x}, rest, h, poly), e, poly, hv,
    eb => hv2 => n.lget(nc(e, lo), x, rest, h, poly, Env.m(e), sim(e, poly, og(e, orest, 1n+h, lo)), eb, ih(1n+h, poly, hv2)))

# local.set x, and with tee local.tee x
def n.lset(
  +c: Vd.Wasm.Ctx, +x: U32, tee: Bool, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat, +poly: Bool, +m: Nat, -R: Maybe<&2, Vd.Wasm.Stack>,
  eb: {Bool.and(U32.is_lt(x, U32.from_nat(m)), Nat.is_ge(h, 1n)) == True{} : Bool},
  ih: {Vd.Wasm.valid.go(rest, c, S.stk(Bool.pick(Nat, tee, h, Nat.sub(h, 1n)), poly, m)) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set(c, S.stk(h, poly, m), x, tee),
  s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}:
  match tee h:
    case _ 0n:
      F.ft({Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set(c, S.stk(0n, poly, m), x, tee),
        s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}, F.and.r(U32.is_lt(x, U32.from_nat(m)), Nat.is_ge(0n, 1n), eb))
    case True{} 1n+(+d):
      +l = {Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()} : Vd.Wasm.Local}
      +L = S.locs(m)
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, L, x), Some{l},
        W.at_rep(Vd.Wasm.Local, m, l, x, W.lt_from_nat(x, m, F.and.l(U32.is_lt(x, U32.from_nat(m)), Nat.is_ge(1n+d, 1n), eb)))) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(c, _, S.stk(1n+d, poly, m), x, True{}),
          s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.put(Vd.Wasm.Local, L, x, l), L, S.put_rep(Vd.Wasm.Local, m, l, x)) :
        {Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{S.ops(1n+d), poly, _}) == R : Maybe<&2, Vd.Wasm.Stack>}
      ih
    case False{} 1n+(+d):
      +l = {Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()} : Vd.Wasm.Local}
      +L = S.locs(m)
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, L, x), Some{l},
        W.at_rep(Vd.Wasm.Local, m, l, x, W.lt_from_nat(x, m, F.and.l(U32.is_lt(x, U32.from_nat(m)), Nat.is_ge(1n+d, 1n), eb)))) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.local_set.of(c, _, S.stk(1n+d, poly, m), x, False{}),
          s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
      %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.put(Vd.Wasm.Local, L, x, l), L, S.put_rep(Vd.Wasm.Local, m, l, x)) :
        {Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{S.ops(d), poly, _}) == R : Maybe<&2, Vd.Wasm.Stack>}
      %S.sub_zero(d) : {Vd.Wasm.valid.go(rest, c, S.stk(_, poly, m)) == R : Maybe<&2, Vd.Wasm.Stack>}
      ih

def s.lset(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.local_set{x}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.local_set{x}, rest, Con{Old.Wasm.Instr.local_set{x}, orest}, h, poly):
  if_ok(Bool.and(U32.is_lt(x, U32.from_nat(Env.m(e))), Nat.is_ge(h, 1n)), u => og(e, orest, Nat.sub(h, 1n), lo),
    B(e, lo, Sx.Wasm.Instr.local_set{x}, rest, h, poly), e, poly, hv,
    eb => hv2 => n.lset(nc(e, lo), x, False{}, rest, h, poly, Env.m(e), sim(e, poly, og(e, orest, Nat.sub(h, 1n), lo)), eb,
      ih(Nat.sub(h, 1n), poly, hv2)))

def s.ltee(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.local_tee{x}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.local_tee{x}, rest, Con{Old.Wasm.Instr.local_tee{x}, orest}, h, poly):
  if_ok(Bool.and(U32.is_lt(x, U32.from_nat(Env.m(e))), Nat.is_ge(h, 1n)), u => og(e, orest, h, lo),
    B(e, lo, Sx.Wasm.Instr.local_tee{x}, rest, h, poly), e, poly, hv,
    eb => hv2 => n.lset(nc(e, lo), x, True{}, rest, h, poly, Env.m(e), sim(e, poly, og(e, orest, h, lo)), eb, ih(h, poly, hv2)))

# Memory
# ------

# a memarg that down takes: of memory 0, of an alignment within max, of an
# offset that fits 32 bits
def ma.of(
  -G: Type, b: Bool, w: Maybe<&2, Word(32n)>, -f: U32 -> Old.Wasm.Instr, -oi: Old.Wasm.Instr,
  eo: {Maybe.map(&2, U32, Old.Wasm.Instr, f, Down.offset(b, w)) == Some{oi} : Maybe<&2, Old.Wasm.Instr>},
  k: {b == True{} : Bool} -> @v:Word(32n) -> {w == Some{v} : Maybe<&2, Word(32n)>} -> {f(U32{v}) == oi : Old.Wasm.Instr} -> G
) -> G:
  match b w:
    case True{} Some{v}:
      k({==}, v, {==}, W.some_inj(Old.Wasm.Instr, f(U32{v}), oi, eo))
    case True{} None{}:
      W.none_some(Old.Wasm.Instr, G, oi, eo)
    case False{} _:
      W.none_some(Old.Wasm.Instr, G, oi, eo)

# an instruction that down keeps when ok holds
def keep.of(
  -G: Type, b: Bool, -x: Old.Wasm.Instr, -oi: Old.Wasm.Instr, eo: {Down.keep(Old.Wasm.Instr, b, x) == Some{oi} : Maybe<&2, Old.Wasm.Instr>},
  k: {b == True{} : Bool} -> {x == oi : Old.Wasm.Instr} -> G
) -> G:
  match b:
    case True{}:
      k({==}, W.some_inj(Old.Wasm.Instr, x, oi, eo))
    case False{}:
      W.none_some(Old.Wasm.Instr, G, oi, eo)

def ty.load(
  +e: Env, +lo: List<&2, Nat>, +pack: Maybe<&2, Sx.Wasm.Pack>, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +n: Nat,
  ep: {Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i32{}, Vd.Wasm.valid.pack.bits(pack)) == Some{n} : Maybe<&2, Nat>},
  em: {S.has_mem(Env.mems(e)) == True{} : Bool}, ez: {U32.is_zero(x) == True{} : Bool},
  ea: {Vd.Wasm.valid.is_align(a, n) == True{} : Bool}, ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}
) -> TY(e, lo, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{x, a, o}}, 1n, 1n):
  +ft = {Sx.Wasm.Functype{S.i32s(1n), S.i32s(1n)} : Sx.Wasm.Functype}
  %Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i32{}, Vd.Wasm.valid.pack.bits(pack)), Some{n}, ep) :
    {Vd.Wasm.valid.memop(nc(e, lo), Sx.Wasm.Memarg{x, a, o}, _, at => Sx.Wasm.Functype{[at], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}) ==
      Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Env.mems(e), x)), Some{Sx.Wasm.Addrtype.i32{}},
    S.mem_sim(Env.mems(e), x, em, ez)) :
    {Vd.Wasm.valid.memop.of(_, a, o, n, at => Sx.Wasm.Functype{[at], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_align(a, n), True{}, ea) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, o)), ft) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, o), True{}, W.offset_ok(o, v, ew)) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(True{}, _), ft) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

def ty.store(
  +e: Env, +lo: List<&2, Nat>, +bits: Maybe<&2, Nat>, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +n: Nat,
  ep: {Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i32{}, bits) == Some{n} : Maybe<&2, Nat>},
  em: {S.has_mem(Env.mems(e)) == True{} : Bool}, ez: {U32.is_zero(x) == True{} : Bool},
  ea: {Vd.Wasm.valid.is_align(a, n) == True{} : Bool}, ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}
) -> TY(e, lo, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, bits, Sx.Wasm.Memarg{x, a, o}}, 2n, 0n):
  +ft = {Sx.Wasm.Functype{S.i32s(2n), S.i32s(0n)} : Sx.Wasm.Functype}
  %Equal.sym(Maybe<&2, Nat>, Vd.Wasm.valid.pack(Sx.Wasm.Numtype.i32{}, bits), Some{n}, ep) :
    {Vd.Wasm.valid.memop(nc(e, lo), Sx.Wasm.Memarg{x, a, o}, _, at => Sx.Wasm.Functype{[at, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], []}) ==
      Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Env.mems(e), x)), Some{Sx.Wasm.Addrtype.i32{}},
    S.mem_sim(Env.mems(e), x, em, ez)) :
    {Vd.Wasm.valid.memop.of(_, a, o, n, at => Sx.Wasm.Functype{[at, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], []}) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_align(a, n), True{}, ea) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(_, Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, o)), ft) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, o), True{}, W.offset_ok(o, v, ew)) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, Bool.and(True{}, _), ft) == Some{ft} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

def ty.msize(+e: Env, +lo: List<&2, Nat>, +x: U32, em: {S.has_mem(Env.mems(e)) == True{} : Bool}, ez: {U32.is_zero(x) == True{} : Bool}) ->
  TY(e, lo, Sx.Wasm.Instr.memory_size{x}, 0n, 1n):
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Env.mems(e), x)), Some{Sx.Wasm.Addrtype.i32{}},
    S.mem_sim(Env.mems(e), x, em, ez)) :
    {Maybe.map(&2, Sx.Wasm.Addrtype, Sx.Wasm.Functype, at => Sx.Wasm.Functype{[], [Vd.Wasm.valid.addr(at)]}, _) ==
      Some{Sx.Wasm.Functype{S.i32s(0n), S.i32s(1n)}} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

def ty.mgrow(+e: Env, +lo: List<&2, Nat>, +x: U32, em: {S.has_mem(Env.mems(e)) == True{} : Bool}, ez: {U32.is_zero(x) == True{} : Bool}) ->
  TY(e, lo, Sx.Wasm.Instr.memory_grow{x}, 1n, 1n):
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, Env.mems(e), x)), Some{Sx.Wasm.Addrtype.i32{}},
    S.mem_sim(Env.mems(e), x, em, ez)) :
    {Maybe.map(&2, Sx.Wasm.Addrtype, Sx.Wasm.Functype, +at => Sx.Wasm.Functype{[Vd.Wasm.valid.addr(at)], [Vd.Wasm.valid.addr(at)]}, _) ==
      Some{Sx.Wasm.Functype{S.i32s(1n), S.i32s(1n)}} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

# t.const c, of i32 only
def s.const(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, v: Sx.Wasm.Value, +rest: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.instrs(Con{Sx.Wasm.Instr.const{v}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.const{v}, rest}, oxs, h, poly):
  match v:
    case Sx.Wasm.Value.i32{+n}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}, rest, Old.Wasm.Instr.const{n}, oxs, hd, hv,
        +orest => er => hv1 => ih(orest, er, 1n+h, poly, hv1))
    case Sx.Wasm.Value.i64{n}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{n}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.f32{n}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{n}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.f64{n}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{n}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.v128{n}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{n}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.null{ht}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.null{ht}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.func{a}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.func{a}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.exn{a}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{a}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Value.extern{a}:
      no(G(e, lo, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{a}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

# a binary operator of i32
def s.binop(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, t: Sx.Wasm.Numtype, op: Sx.Wasm.Binop, +rest: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.instrs(Con{Sx.Wasm.Instr.binop{t, op}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.binop{t, op}, rest}, oxs, h, poly):
  match t:
    case Sx.Wasm.Numtype.i32{}:
      match op:
        case Sx.Wasm.Binop.add{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.add{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.add{}}, rest, orest, Old.Wasm.Op.add{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Binop.sub{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.sub{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.sub{}}, rest, orest, Old.Wasm.Op.sub{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Binop.mul{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.mul{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.div{s}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.div{s}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.rem{s}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rem{s}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.and{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.and{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.and{}}, rest, orest, Old.Wasm.Op.and{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Binop.or{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.or{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.or{}}, rest, orest, Old.Wasm.Op.or{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Binop.xor{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.xor{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.shl{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.shl{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shl{}}, rest, orest, Old.Wasm.Op.shl{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Binop.shr{s}:
          match s:
            case False{}:
              plain(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.shr_u{}}, oxs, hd, hv,
                +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{False{}}}, rest, orest, Old.Wasm.Op.shr_u{}, {==}, d => {==}, hv1, ih(orest, er)))
            case True{}:
              no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.shr{True{}}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.rotl{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rotl{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.rotr{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.rotr{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.fdiv{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.fdiv{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.min{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.min{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.max{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.max{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Binop.copysign{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Binop.copysign{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.i64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f32{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f64{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

# a comparison of i32
def s.relop(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, t: Sx.Wasm.Numtype, op: Sx.Wasm.Relop, +rest: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.instrs(Con{Sx.Wasm.Instr.relop{t, op}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.relop{t, op}, rest}, oxs, h, poly):
  match t:
    case Sx.Wasm.Numtype.i32{}:
      match op:
        case Sx.Wasm.Relop.eq{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.eq{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.eq{}}, rest, orest, Old.Wasm.Op.eq{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Relop.ne{}:
          plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.ne{}}, oxs, hd, hv,
            +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ne{}}, rest, orest, Old.Wasm.Op.ne{}, {==}, d => {==}, hv1, ih(orest, er)))
        case Sx.Wasm.Relop.lt{s}:
          match s:
            case False{}:
              plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{False{}}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.lt_u{}}, oxs, hd, hv,
                +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{False{}}}, rest, orest, Old.Wasm.Op.lt_u{}, {==}, d => {==}, hv1, ih(orest, er)))
            case True{}:
              no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.lt{True{}}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.gt{s}:
          match s:
            case False{}:
              plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{False{}}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.gt_u{}}, oxs, hd, hv,
                +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{False{}}}, rest, orest, Old.Wasm.Op.gt_u{}, {==}, d => {==}, hv1, ih(orest, er)))
            case True{}:
              no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.gt{True{}}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.le{s}:
          match s:
            case False{}:
              plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{False{}}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.le_u{}}, oxs, hd, hv,
                +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{False{}}}, rest, orest, Old.Wasm.Op.le_u{}, {==}, d => {==}, hv1, ih(orest, er)))
            case True{}:
              no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.le{True{}}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.ge{s}:
          match s:
            case False{}:
              plain(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{False{}}}, rest, Old.Wasm.Instr.op{Old.Wasm.Op.ge_u{}}, oxs, hd, hv,
                +orest => er => hv1 => s.op(e, lo, h, poly, Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{False{}}}, rest, orest, Old.Wasm.Op.ge_u{}, {==}, d => {==}, hv1, ih(orest, er)))
            case True{}:
              no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.ge{True{}}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.flt{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.flt{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.fgt{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.fgt{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.fle{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.fle{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
        case Sx.Wasm.Relop.fge{}:
          no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Relop.fge{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.i64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f32{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f32{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.f64{}, op}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

# i32.eqz
def s.eqz(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, t: Sx.Wasm.Numtype, +rest: List<&2, Sx.Wasm.Instr>, +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.instrs(Con{Sx.Wasm.Instr.eqz{t}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.eqz{t}, rest}, oxs, h, poly):
  match t:
    case Sx.Wasm.Numtype.i32{}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, Old.Wasm.Instr.eqz{}, oxs, hd, hv,
        +orest => er => hv1 => s.u11(e, lo, h, poly, Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}, rest, orest, Nat.is_ge(h, 1n), z => z, z => {==}, d => {==}, hv1, ih(orest, er)))
    case Sx.Wasm.Numtype.i64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f32{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.f32{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.f64{}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

def fin.load(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +rest: List<&2, Sx.Wasm.Instr>,
  +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr, +eb: {Bool.and(U32.is_zero(x), U32.is_le(a, 2)) == True{} : Bool},
  +ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}, +eoi: {Old.Wasm.Instr.load{U32{v}} == oi : Old.Wasm.Instr},
  hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{_, orest}, h, poly)
  s.u11(e, lo, h, poly, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest, orest, Bool.and(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n)), z => F.and.r(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z),
    z => ty.load(e, lo, None{}, x, a, o, v, 32n, {==}, F.and.l(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z), F.and.l(U32.is_zero(x), U32.is_le(a, 2), eb), F.and.r(U32.is_zero(x), U32.is_le(a, 2), eb), ew),
    d => {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.load{U32{v}}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.load{U32{v}}, orest}, h)}, ih)

def fin.load8(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +rest: List<&2, Sx.Wasm.Instr>,
  +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr, +eb: {Bool.and(U32.is_zero(x), U32.is_le(a, 0)) == True{} : Bool},
  +ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}, +eoi: {Old.Wasm.Instr.load8_u{U32{v}} == oi : Old.Wasm.Instr},
  hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{_, orest}, h, poly)
  s.u11(e, lo, h, poly, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}}, rest, orest, Bool.and(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n)), z => F.and.r(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z),
    z => ty.load(e, lo, Some{Sx.Wasm.Pack{8n, False{}}}, x, a, o, v, 8n, {==}, F.and.l(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z), F.and.l(U32.is_zero(x), U32.is_le(a, 0), eb), F.and.r(U32.is_zero(x), U32.is_le(a, 0), eb), ew),
    d => {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.load8_u{U32{v}}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.load8_u{U32{v}}, orest}, h)}, ih)

def fin.store(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +rest: List<&2, Sx.Wasm.Instr>,
  +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr, +eb: {Bool.and(U32.is_zero(x), U32.is_le(a, 2)) == True{} : Bool},
  +ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}, +eoi: {Old.Wasm.Instr.store{U32{v}} == oi : Old.Wasm.Instr},
  hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{_, orest}, h, poly)
  s.u20(e, lo, h, poly, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest, orest, Bool.and(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n)), z => F.and.r(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n), z),
    z => ty.store(e, lo, None{}, x, a, o, v, 32n, {==}, F.and.l(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n), z), F.and.l(U32.is_zero(x), U32.is_le(a, 2), eb), F.and.r(U32.is_zero(x), U32.is_le(a, 2), eb), ew),
    d => {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.store{U32{v}}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.store{U32{v}}, orest}, h)}, ih)

def fin.store8(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +a: U32, +o: Word(64n), +v: Word(32n), +rest: List<&2, Sx.Wasm.Instr>,
  +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr, +eb: {Bool.and(U32.is_zero(x), U32.is_le(a, 0)) == True{} : Bool},
  +ew: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}, +eoi: {Old.Wasm.Instr.store8{U32{v}} == oi : Old.Wasm.Instr},
  hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{_, orest}, h, poly)
  s.u20(e, lo, h, poly, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, a, o}}, rest, orest, Bool.and(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n)), z => F.and.r(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n), z),
    z => ty.store(e, lo, Some{8n}, x, a, o, v, 8n, {==}, F.and.l(S.has_mem(Env.mems(e)), Nat.is_ge(h, 2n), z), F.and.l(U32.is_zero(x), U32.is_le(a, 0), eb), F.and.r(U32.is_zero(x), U32.is_le(a, 0), eb), ew),
    d => {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.store8{U32{v}}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.store8{U32{v}}, orest}, h)}, ih)

# i32.load and i32.load8_u
def s.load(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, t: Sx.Wasm.Numtype, ma: Sx.Wasm.Memarg, pack: Maybe<&2, Sx.Wasm.Pack>, +rest: List<&2, Sx.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.instrs(Con{Sx.Wasm.Instr.load{t, pack, ma}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.load{t, pack, ma}, rest}, oxs, h, poly):
  match t:
    case Sx.Wasm.Numtype.i32{}:
      match ma:
        case Sx.Wasm.Memarg{+x, +a, +o}:
          match pack:
            case None{}:
              plain.mo(e, lo, h, poly, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest, Down.load(None{}, Sx.Wasm.Memarg{x, a, o}), oxs, hd, hv,
                oi => eo => +orest => er => hv1 => ma.of(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly),
                  Bool.and(U32.is_zero(x), U32.is_le(a, 2)), Dc.Wasm.word.fit(32n, 64n, o), o2 => Old.Wasm.Instr.load{o2}, oi, eo,
                  eb => v => ew => eoi => fin.load(e, lo, h, poly, x, a, o, v, rest, orest, oi, eb, ew, eoi, hv1, ih(orest, er))))
            case Some{p}:
              match p:
                case Sx.Wasm.Pack{bits, sg}:
                  match bits:
                    case 0n:
                      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                    case 1n+bitss:
                      match bitss:
                        case 0n:
                          no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                        case 1n+bitsss:
                          match bitsss:
                            case 0n:
                              no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                            case 1n+bitssss:
                              match bitssss:
                                case 0n:
                                  no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                case 1n+bitsssss:
                                  match bitsssss:
                                    case 0n:
                                      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                    case 1n+bitssssss:
                                      match bitssssss:
                                        case 0n:
                                          no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                        case 1n+bitsssssss:
                                          match bitsssssss:
                                            case 0n:
                                              no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+1n+1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                            case 1n+bitssssssss:
                                              match bitssssssss:
                                                case 0n:
                                                  no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+1n+1n+1n+1n+0n, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                                case 1n+bitsssssssss:
                                                  match bitsssssssss:
                                                    case 0n:
                                                      match sg:
                                                        case False{}:
                                                          plain.mo(e, lo, h, poly, Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}}, rest, Down.load(Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}), oxs, hd, hv,
                                                            oi => eo => +orest => er => hv1 => ma.of(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, False{}}}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly),
                                                              Bool.and(U32.is_zero(x), U32.is_le(a, 0)), Dc.Wasm.word.fit(32n, 64n, o), o2 => Old.Wasm.Instr.load8_u{o2}, oi, eo,
                                                              eb => v => ew => eoi => fin.load8(e, lo, h, poly, x, a, o, v, rest, orest, oi, eb, ew, eoi, hv1, ih(orest, er))))
                                                        case True{}:
                                                          no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{8n, True{}}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                                    case 1n+bitsssssssssx:
                                                      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, Some{Sx.Wasm.Pack{1n+1n+1n+1n+1n+1n+1n+1n+1n+bitsssssssssx, sg}}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.i64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, pack, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f32{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.f32{}, pack, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.load{Sx.Wasm.Numtype.f64{}, pack, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

# i32.store and i32.store8
def s.store(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, t: Sx.Wasm.Numtype, ma: Sx.Wasm.Memarg, bits: Maybe<&2, Nat>, +rest: List<&2, Sx.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.instrs(Con{Sx.Wasm.Instr.store{t, bits, ma}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.store{t, bits, ma}, rest}, oxs, h, poly):
  match t:
    case Sx.Wasm.Numtype.i32{}:
      match ma:
        case Sx.Wasm.Memarg{+x, +a, +o}:
          match bits:
            case None{}:
              plain.mo(e, lo, h, poly, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest, Down.store(None{}, Sx.Wasm.Memarg{x, a, o}), oxs, hd, hv,
                oi => eo => +orest => er => hv1 => ma.of(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, None{}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly),
                  Bool.and(U32.is_zero(x), U32.is_le(a, 2)), Dc.Wasm.word.fit(32n, 64n, o), o2 => Old.Wasm.Instr.store{o2}, oi, eo,
                  eb => v => ew => eoi => fin.store(e, lo, h, poly, x, a, o, v, rest, orest, oi, eb, ew, eoi, hv1, ih(orest, er))))
            case Some{n}:
              match n:
                case 0n:
                  no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                case 1n+ns:
                  match ns:
                    case 0n:
                      no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                    case 1n+nss:
                      match nss:
                        case 0n:
                          no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                        case 1n+nsss:
                          match nsss:
                            case 0n:
                              no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                            case 1n+nssss:
                              match nssss:
                                case 0n:
                                  no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                case 1n+nsssss:
                                  match nsssss:
                                    case 0n:
                                      no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                    case 1n+nssssss:
                                      match nssssss:
                                        case 0n:
                                          no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+1n+1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                        case 1n+nsssssss:
                                          match nsssssss:
                                            case 0n:
                                              no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+1n+1n+1n+1n+0n}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
                                            case 1n+nssssssss:
                                              match nssssssss:
                                                case 0n:
                                                  plain.mo(e, lo, h, poly, Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, a, o}}, rest, Down.store(Some{8n}, Sx.Wasm.Memarg{x, a, o}), oxs, hd, hv,
                                                    oi => eo => +orest => er => hv1 => ma.of(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{8n}, Sx.Wasm.Memarg{x, a, o}}, rest}, Con{oi, orest}, h, poly),
                                                      Bool.and(U32.is_zero(x), U32.is_le(a, 0)), Dc.Wasm.word.fit(32n, 64n, o), o2 => Old.Wasm.Instr.store8{o2}, oi, eo,
                                                      eb => v => ew => eoi => fin.store8(e, lo, h, poly, x, a, o, v, rest, orest, oi, eb, ew, eoi, hv1, ih(orest, er))))
                                                case 1n+nssssssssx:
                                                  no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, Some{1n+1n+1n+1n+1n+1n+1n+1n+1n+nssssssssx}, Sx.Wasm.Memarg{x, a, o}}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.i64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, bits, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f32{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.f32{}, bits, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Sx.Wasm.Numtype.f64{}:
      no(G(e, lo, Con{Sx.Wasm.Instr.store{Sx.Wasm.Numtype.f64{}, bits, ma}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

def fin.msize(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr,
  +ez: {U32.is_zero(x) == True{} : Bool}, +eoi: {Old.Wasm.Instr.memory_size{} == oi : Old.Wasm.Instr}, hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.memory_size{x}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.memory_size{x}, rest}, Con{_, orest}, h, poly)
  s.u01(e, lo, h, poly, Sx.Wasm.Instr.memory_size{x}, rest, orest, S.has_mem(Env.mems(e)), z => ty.msize(e, lo, x, z, ez), {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.memory_size{}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.memory_size{}, orest}, h)}, ih)

def s.msize(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.instrs(Con{Sx.Wasm.Instr.memory_size{x}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.memory_size{x}, rest}, oxs, h, poly):
  plain.mo(e, lo, h, poly, Sx.Wasm.Instr.memory_size{x}, rest, Down.keep(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_size{}), oxs, hd, hv,
    oi => eo => +orest => er => hv1 => keep.of(G(e, lo, Con{Sx.Wasm.Instr.memory_size{x}, rest}, Con{oi, orest}, h, poly), U32.is_zero(x), Old.Wasm.Instr.memory_size{}, oi, eo,
      ez => eoi => fin.msize(e, lo, h, poly, x, rest, orest, oi, ez, eoi, hv1, ih(orest, er))))

def fin.mgrow(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>, -oi: Old.Wasm.Instr,
  +ez: {U32.is_zero(x) == True{} : Bool}, +eoi: {Old.Wasm.Instr.memory_grow{} == oi : Old.Wasm.Instr}, hv: V(e, lo, Con{oi, orest}, h), ih: IH(e, lo, rest, orest)
) -> G(e, lo, Con{Sx.Wasm.Instr.memory_grow{x}, rest}, Con{oi, orest}, h, poly):
  %eoi : G(e, lo, Con{Sx.Wasm.Instr.memory_grow{x}, rest}, Con{_, orest}, h, poly)
  s.u11(e, lo, h, poly, Sx.Wasm.Instr.memory_grow{x}, rest, orest, Bool.and(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n)), z => F.and.r(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z),
    z => ty.mgrow(e, lo, x, F.and.l(S.has_mem(Env.mems(e)), Nat.is_ge(h, 1n), z), ez), d => {==}, {(%Equal.sym(Old.Wasm.Instr, Old.Wasm.Instr.memory_grow{}, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{Old.Wasm.Instr.memory_grow{}, orest}, h)}, ih)

def s.mgrow(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>, hd: {Down.instrs(Con{Sx.Wasm.Instr.memory_grow{x}, rest}) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ih: IHs(e, lo, rest)
) -> G(e, lo, Con{Sx.Wasm.Instr.memory_grow{x}, rest}, oxs, h, poly):
  plain.mo(e, lo, h, poly, Sx.Wasm.Instr.memory_grow{x}, rest, Down.keep(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_grow{}), oxs, hd, hv,
    oi => eo => +orest => er => hv1 => keep.of(G(e, lo, Con{Sx.Wasm.Instr.memory_grow{x}, rest}, Con{oi, orest}, h, poly), U32.is_zero(x), Old.Wasm.Instr.memory_grow{}, oi, eo,
      ez => eoi => fin.mgrow(e, lo, h, poly, x, rest, orest, oi, ez, eoi, hv1, ih(orest, er))))

# Branches
# --------

def n.br(
  +c: Vd.Wasm.Ctx, +l: U32, +k: Nat, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat, +poly: Bool, +m: Nat, -R: Maybe<&2, Vd.Wasm.Stack>,
  el: {Vd.Wasm.valid.label(c, l) == Some{S.i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, eg: {Nat.is_ge(h, k) == True{} : Bool},
  ih: {Vd.Wasm.valid.go(rest, c, Vd.Wasm.Stack{Nil{}, True{}, S.locs(m)}) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br{l}, S.stk(h, poly, m)),
  s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Nat.sub(h, k)
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, l), Some{S.i32s(k)}, el) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br(c, _, S.stk(h, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %S.sub_add(h, k, eg) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br(c, Some{S.i32s(k)}, S.stk(_, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, S.stk(Nat.add(k, d), poly, m), S.i32s(k)), Some{Vd.Wasm.Stack{S.ops(d), poly, S.locs(m)}},
    S.pops_ops(c, k, d, poly, S.locs(m))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.unreachable(b), _),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  ih

def s.br.of(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>,
  ml: Maybe<&2, Nat>, eml: {Old.Wasm.valid.label(lo, l) == ml : Maybe<&2, Nat>}, orest: List<&2, Old.Wasm.Instr>,
  ebr: {Old.Wasm.valid.br(ml, h) == True{} : Bool}, ee: {List.is_empty(&2, Old.Wasm.Instr, orest) == True{} : Bool}, ih: IH(e, lo, rest, orest)
) -> {B(e, lo, Sx.Wasm.Instr.br{l}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}:
  match ml orest:
    case None{} _:
      F.ft({B(e, lo, Sx.Wasm.Instr.br{l}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}, ebr)
    case Some{+k} Nil{}:
      n.br(nc(e, lo), l, k, rest, h, poly, Env.m(e), sim(e, poly, Some{Old.Wasm.Height.any{}}), S.label_sim(lo, l, k, eml), ebr, ih(0n, True{}, {==}))
    case Some{k} Con{_, _}:
      F.ft({B(e, lo, Sx.Wasm.Instr.br{l}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}, ee)

# br l, the last of its block
def s.br(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.br{l}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.br{l}, rest, Con{Old.Wasm.Instr.br{l}, orest}, h, poly):
  +b1 = Old.Wasm.valid.br(Old.Wasm.valid.label(lo, l), h)
  +b2 = List.is_empty(&2, Old.Wasm.Instr, orest)
  if_ok(Bool.and(b1, b2), u => Some{Old.Wasm.Height.any{}}, B(e, lo, Sx.Wasm.Instr.br{l}, rest, h, poly), e, poly, hv,
    +eb => hv2 => s.br.of(e, lo, h, poly, l, rest, Old.Wasm.valid.label(lo, l), {==}, orest, F.and.l(b1, b2, eb), F.and.r(b1, b2, eb), ih))

def n.brif(
  +c: Vd.Wasm.Ctx, +l: U32, +k: Nat, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat, +poly: Bool, +m: Nat, -R: Maybe<&2, Vd.Wasm.Stack>,
  el: {Vd.Wasm.valid.label(c, l) == Some{S.i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, eg: {Nat.is_ge(h, 1n+k) == True{} : Bool},
  ih: {Vd.Wasm.valid.go(rest, c, S.stk(Nat.add(k, Nat.sub(h, 1n+k)), poly, m)) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br_if{l}, S.stk(h, poly, m)),
  s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Nat.sub(h, 1n+k)
  +L = S.locs(m)
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, l), Some{S.i32s(k)}, el) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br_if(c, _, S.stk(h, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %S.sub_add(h, 1n+k, eg) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br_if(c, Some{S.i32s(k)}, S.stk(_, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, List.append(&2, Sx.Wasm.Valtype, S.i32s(k), [Vd.Wasm.valid.i32()]), S.i32s(1n+k),
    S.snoc_rep(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes(S.i32s(k), b),
      Vd.Wasm.valid.pops(c, S.stk(Nat.add(1n+k, d), poly, m), _)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, S.stk(Nat.add(1n+k, d), poly, m), S.i32s(1n+k)), Some{Vd.Wasm.Stack{S.ops(d), poly, L}},
    S.pops_ops(c, 1n+k, d, poly, L)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes(S.i32s(k), b), _),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Vd.Wasm.Stack, Vd.Wasm.valid.pushes(S.i32s(k), Vd.Wasm.Stack{S.ops(d), poly, L}), Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, L},
    S.pushes_ops(k, d, poly, L)) : {Vd.Wasm.valid.go(rest, c, _) == R : Maybe<&2, Vd.Wasm.Stack>}
  ih

def s.brif.of(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  ml: Maybe<&2, Nat>, eml: {Old.Wasm.valid.label(lo, l) == ml : Maybe<&2, Nat>}, +eb: {Old.Wasm.valid.br_if(ml, h) == True{} : Bool},
  hv: V(e, lo, orest, Nat.sub(h, 1n)), ih: IH(e, lo, rest, orest)
) -> {B(e, lo, Sx.Wasm.Instr.br_if{l}, rest, h, poly) == sim(e, poly, og(e, orest, Nat.sub(h, 1n), lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ml:
    case None{}:
      F.ft({B(e, lo, Sx.Wasm.Instr.br_if{l}, rest, h, poly) == sim(e, poly, og(e, orest, Nat.sub(h, 1n), lo)) : Maybe<&2, Vd.Wasm.Stack>}, eb)
    case Some{+k}:
      +d = Nat.sub(h, 1n+k)
      +E = S.br_if_h(h, k, eb)
      %E : {B(e, lo, Sx.Wasm.Instr.br_if{l}, rest, h, poly) == sim(e, poly, og(e, orest, _, lo)) : Maybe<&2, Vd.Wasm.Stack>}
      n.brif(nc(e, lo), l, k, rest, h, poly, Env.m(e), sim(e, poly, og(e, orest, Nat.add(k, d), lo)), S.label_sim(lo, l, k, eml), eb,
        ih(Nat.add(k, d), poly, {(%Equal.sym(Nat, Nat.add(k, d), Nat.sub(h, 1n), E) : V(e, lo, orest, _); hv) : V(e, lo, orest, Nat.add(k, d))}))

def s.brif(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.br_if{l}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.br_if{l}, rest, Con{Old.Wasm.Instr.br_if{l}, orest}, h, poly):
  if_ok(Old.Wasm.valid.br_if(Old.Wasm.valid.label(lo, l), h), u => og(e, orest, Nat.sub(h, 1n), lo), B(e, lo, Sx.Wasm.Instr.br_if{l}, rest, h, poly),
    e, poly, hv, eb => hv2 => s.brif.of(e, lo, h, poly, l, rest, orest, Old.Wasm.valid.label(lo, l), {==}, eb, hv2, ih))

def brl.of(
  +e: Env, +lo: List<&2, Nat>, +l: U32, +k: Nat, +b: Vd.Wasm.Stack, +d: Nat, +poly: Bool,
  eb: {b == Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, S.locs(Env.m(e))} : Vd.Wasm.Stack},
  ml: Maybe<&2, Nat>, eml: {Old.Wasm.valid.label(lo, l) == ml : Maybe<&2, Nat>}, h: {Old.Wasm.valid.same_arity(ml, k) == True{} : Bool}
) -> {Vd.Wasm.valid.is_br_label(nc(e, lo), k, b, Vd.Wasm.valid.label(nc(e, lo), l)) == True{} : Bool}:
  match ml:
    case None{}:
      F.ft({Vd.Wasm.valid.is_br_label(nc(e, lo), k, b, Vd.Wasm.valid.label(nc(e, lo), l)) == True{} : Bool}, h)
    case Some{+j}:
      +c = nc(e, lo)
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, l), Some{S.i32s(j)}, S.label_sim(lo, l, j, eml)) :
        {Vd.Wasm.valid.is_br_label(c, k, b, _) == True{} : Bool}
      %Equal.sym(Nat, j, k, S.eq_eq(j, k, h)) : {Vd.Wasm.valid.is_br_label(c, k, b, Some{S.i32s(_)}) == True{} : Bool}
      %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, S.i32s(k)), k, S.len_rep(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())) :
        {Bool.and(Nat.is_eq(_, k), Maybe.is_some(&2, Vd.Wasm.Stack, Vd.Wasm.valid.pops(c, b, S.i32s(k)))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(k, k), True{}, S.eq_refl(k)) :
        {Bool.and(_, Maybe.is_some(&2, Vd.Wasm.Stack, Vd.Wasm.valid.pops(c, b, S.i32s(k)))) == True{} : Bool}
      %Equal.sym(Vd.Wasm.Stack, b, Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, S.locs(Env.m(e))}, eb) :
        {Maybe.is_some(&2, Vd.Wasm.Stack, Vd.Wasm.valid.pops(c, _, S.i32s(k))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, S.locs(Env.m(e))}, S.i32s(k)),
        Some{Vd.Wasm.Stack{S.ops(d), poly, S.locs(Env.m(e))}}, S.pops_ops(c, k, d, poly, S.locs(Env.m(e)))) :
        {Maybe.is_some(&2, Vd.Wasm.Stack, _) == True{} : Bool}
      {==}

# each label of ls takes k values, which the stack under the index has
def brl(
  ls: List<&2, U32>, +e: Env, +lo: List<&2, Nat>, +k: Nat, +b: Vd.Wasm.Stack, +d: Nat, +poly: Bool,
  +eb: {b == Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, S.locs(Env.m(e))} : Vd.Wasm.Stack},
  +h: {Old.Wasm.valid.labels_eq(ls, lo, k) == True{} : Bool}
) -> {Vd.Wasm.valid.is_br_labels(ls, nc(e, lo), k, b) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +x = Old.Wasm.valid.same_arity(Old.Wasm.valid.label(lo, l), k)
      +y = Old.Wasm.valid.labels_eq(rest, lo, k)
      +c = nc(e, lo)
      %Equal.sym(Bool, Vd.Wasm.valid.is_br_label(c, k, b, Vd.Wasm.valid.label(c, l)), True{},
        brl.of(e, lo, l, k, b, d, poly, eb, Old.Wasm.valid.label(lo, l), {==}, F.and.l(x, y, h))) :
        {Bool.and(_, Vd.Wasm.valid.is_br_labels(rest, c, k, b)) == True{} : Bool}
      brl(rest, e, lo, k, b, d, poly, eb, F.and.r(x, y, h))

def n.brt(
  +e: Env, +lo: List<&2, Nat>, +ls: List<&2, U32>, +dl: U32, +k: Nat, +rest: List<&2, Sx.Wasm.Instr>, +h: Nat, +poly: Bool, -R: Maybe<&2, Vd.Wasm.Stack>,
  el: {Vd.Wasm.valid.label(nc(e, lo), dl) == Some{S.i32s(k)} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, eg: {Nat.is_ge(h, 1n+k) == True{} : Bool},
  elq: {Old.Wasm.valid.labels_eq(ls, lo, k) == True{} : Bool},
  ih: {Vd.Wasm.valid.go(rest, nc(e, lo), Vd.Wasm.Stack{Nil{}, True{}, S.locs(Env.m(e))}) == R : Maybe<&2, Vd.Wasm.Stack>}
) -> {B(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, h, poly) == R : Maybe<&2, Vd.Wasm.Stack>}:
  +c = nc(e, lo)
  +m = Env.m(e)
  +L = S.locs(m)
  +d = Nat.sub(h, 1n+k)
  +b0 = {Vd.Wasm.Stack{S.ops(Nat.add(k, d)), poly, L} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, dl), Some{S.i32s(k)}, el) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br_table(c, ls, _, S.stk(h, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %S.sub_add(h, 1n+k, eg) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.br_table(c, ls, Some{S.i32s(k)}, S.stk(_, poly, m)), s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Valtype, S.i32s(k)), k, S.len_rep(Sx.Wasm.Valtype, k, Vd.Wasm.valid.i32())) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.if(Vd.Wasm.valid.is_br_labels(ls, c, _, b0), u => Vd.Wasm.valid.br(c, Some{S.i32s(k)}, b0)),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_br_labels(ls, c, k, b0), True{}, brl(ls, e, lo, k, b0, d, poly, {==}, elq)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.if(_, u => Vd.Wasm.valid.br(c, Some{S.i32s(k)}, b0)),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, b0, S.i32s(k)), Some{Vd.Wasm.Stack{S.ops(d), poly, L}}, S.pops_ops(c, k, d, poly, L)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.unreachable(b), _),
      s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  ih

def s.brt.of(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +ls: List<&2, U32>, +dl: U32, +rest: List<&2, Sx.Wasm.Instr>,
  ml: Maybe<&2, Nat>, eml: {Old.Wasm.valid.label(lo, dl) == ml : Maybe<&2, Nat>}, orest: List<&2, Old.Wasm.Instr>,
  +eb: {Old.Wasm.valid.br_table(ls, lo, ml, h) == True{} : Bool}, ee: {List.is_empty(&2, Old.Wasm.Instr, orest) == True{} : Bool},
  ih: IH(e, lo, rest, orest)
) -> {B(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}:
  match ml orest:
    case None{} _:
      F.ft({B(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}, eb)
    case Some{+k} Nil{}:
      +x = Nat.is_ge(h, 1n+k)
      +y = Old.Wasm.valid.labels_eq(ls, lo, k)
      n.brt(e, lo, ls, dl, k, rest, h, poly, sim(e, poly, Some{Old.Wasm.Height.any{}}), S.label_sim(lo, dl, k, eml), F.and.l(x, y, eb),
        F.and.r(x, y, eb), ih(0n, True{}, {==}))
    case Some{k} Con{_, _}:
      F.ft({B(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, h, poly) == sim(e, poly, Some{Old.Wasm.Height.any{}}) : Maybe<&2, Vd.Wasm.Stack>}, ee)

# br_table ls d, the last of its block
def s.brt(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +ls: List<&2, U32>, +dl: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.br_table{ls, dl}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, Con{Old.Wasm.Instr.br_table{ls, dl}, orest}, h, poly):
  +b1 = Old.Wasm.valid.br_table(ls, lo, Old.Wasm.valid.label(lo, dl), h)
  +b2 = List.is_empty(&2, Old.Wasm.Instr, orest)
  if_ok(Bool.and(b1, b2), u => Some{Old.Wasm.Height.any{}}, B(e, lo, Sx.Wasm.Instr.br_table{ls, dl}, rest, h, poly), e, poly, hv,
    +eb => hv2 => s.brt.of(e, lo, h, poly, ls, dl, rest, Old.Wasm.valid.label(lo, dl), {==}, orest, F.and.l(b1, b2, eb), F.and.r(b1, b2, eb), ih))

# Calls
# -----

def s.call.fin(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>, +p: Nat, +q: Nat,
  emt: {Old.Wasm.func.type(Env.ots(e), Env.ofs(e), x) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>}, eb: {Nat.is_ge(h, p) == True{} : Bool},
  hv: V(e, lo, orest, Nat.add(Nat.sub(h, p), q)), ih: IH(e, lo, rest, orest)
) -> {B(e, lo, Sx.Wasm.Instr.call{x}, rest, h, poly) == sim(e, poly, og(e, orest, Nat.add(Nat.sub(h, p), q), lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Nat.sub(h, p)
  %S.add_comm(q, d) : {B(e, lo, Sx.Wasm.Instr.call{x}, rest, h, poly) == sim(e, poly, og(e, orest, _, lo)) : Maybe<&2, Vd.Wasm.Stack>}
  %S.sub_add(h, p, eb) : {B(e, lo, Sx.Wasm.Instr.call{x}, rest, _, poly) == sim(e, poly, og(e, orest, Nat.add(q, d), lo)) : Maybe<&2, Vd.Wasm.Stack>}
  n.apply(nc(e, lo), Sx.Wasm.Instr.call{x}, rest, p, q, d, poly, Env.m(e), sim(e, poly, og(e, orest, Nat.add(q, d), lo)), {==},
    S.call_sim(nc(e, lo), Env.ots(e), Env.ofs(e), x, Old.Wasm.Type{p, q}, {==}, {==}, emt),
    ih(Nat.add(q, d), poly, {(%S.add_comm(d, q) : V(e, lo, orest, _); hv) : V(e, lo, orest, Nat.add(q, d))}))

def s.call.of(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  mt: Maybe<&2, Old.Wasm.Type>, emt: {Old.Wasm.func.type(Env.ots(e), Env.ofs(e), x) == mt : Maybe<&2, Old.Wasm.Type>},
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.call(mt, h, g => og(e, orest, g, lo))) == True{} : Bool}, ih: IH(e, lo, rest, orest)
) -> {B(e, lo, Sx.Wasm.Instr.call{x}, rest, h, poly) == sim(e, poly, Old.Wasm.valid.call(mt, h, g => og(e, orest, g, lo))) : Maybe<&2, Vd.Wasm.Stack>}:
  match mt:
    case None{}:
      F.ft({B(e, lo, Sx.Wasm.Instr.call{x}, rest, h, poly) == sim(e, poly, Old.Wasm.valid.call(None{}, h, g => og(e, orest, g, lo))) : Maybe<&2, Vd.Wasm.Stack>}, hv)
    case Some{Old.Wasm.Type{+p, +q}}:
      if_ok(Nat.is_ge(h, p), u => og(e, orest, Nat.add(Nat.sub(h, p), q), lo), B(e, lo, Sx.Wasm.Instr.call{x}, rest, h, poly), e, poly, hv,
        eb => hv2 => s.call.fin(e, lo, h, poly, x, rest, orest, p, q, emt, eb, hv2, ih))

# call x
def s.call(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +x: U32, +rest: List<&2, Sx.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{Old.Wasm.Instr.call{x}, orest}, h), ih: IH(e, lo, rest, orest)
) -> GB(e, lo, Sx.Wasm.Instr.call{x}, rest, Con{Old.Wasm.Instr.call{x}, orest}, h, poly):
  s.call.of(e, lo, h, poly, x, rest, orest, Old.Wasm.func.type(Env.ots(e), Env.ofs(e), x), {==}, hv, ih)

# Blocks
# ------

def bt.of(+e: Env, +lo: List<&2, Nat>, -bt: Sx.Wasm.Blocktype, +obt0: Old.Wasm.Blocktype, +obt: Old.Wasm.Blocktype, +u: Old.Wasm.Type,
  e1: {obt0 == obt : Old.Wasm.Blocktype}, et: {Old.Wasm.blocktype(Env.ots(e), obt) == Some{u} : Maybe<&2, Old.Wasm.Type>}
) -> {Old.Wasm.blocktype(Env.ots(e), obt0) == Some{u} : Maybe<&2, Old.Wasm.Type>}:
  %Equal.sym(Old.Wasm.Blocktype, obt0, obt, e1) : {Old.Wasm.blocktype(Env.ots(e), _) == Some{u} : Maybe<&2, Old.Wasm.Type>}
  et

# the block type of the old block type obt
def bt_sim(
  +e: Env, +lo: List<&2, Nat>, bt: Sx.Wasm.Blocktype, +obt: Old.Wasm.Blocktype,
  ebt: {Down.blocktype(bt) == Some{obt} : Maybe<&2, Old.Wasm.Blocktype>}, +u: Old.Wasm.Type,
  et: {Old.Wasm.blocktype(Env.ots(e), obt) == Some{u} : Maybe<&2, Old.Wasm.Type>}
) -> {Vd.Wasm.valid.blocktype(nc(e, lo), bt) == Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      +o = {Old.Wasm.Blocktype.empty{} : Old.Wasm.Blocktype}
      +et2 = bt.of(e, lo, Sx.Wasm.Blocktype.empty{}, o, obt, u, W.some_inj(Old.Wasm.Blocktype, o, obt, ebt), et)
      %W.some_inj(Old.Wasm.Type, Old.Wasm.Type{0n, 0n}, u, et2) :
        {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.empty{}) == Some{S.ft(_)} : Maybe<&2, Sx.Wasm.Functype>}
      {==}
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}:
      +o = {Old.Wasm.Blocktype.i32{} : Old.Wasm.Blocktype}
      +b = {Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}} : Sx.Wasm.Blocktype}
      +et2 = bt.of(e, lo, b, o, obt, u, W.some_inj(Old.Wasm.Blocktype, o, obt, ebt), et)
      %W.some_inj(Old.Wasm.Type, Old.Wasm.Type{0n, 1n}, u, et2) : {Vd.Wasm.valid.blocktype(nc(e, lo), b) == Some{S.ft(_)} : Maybe<&2, Sx.Wasm.Functype>}
      {==}
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}:
      W.none_some(Old.Wasm.Blocktype, {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}) ==
        Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, obt, ebt)
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}:
      W.none_some(Old.Wasm.Blocktype, {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}) ==
        Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, obt, ebt)
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}:
      W.none_some(Old.Wasm.Blocktype, {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}) ==
        Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, obt, ebt)
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.v128{}}:
      W.none_some(Old.Wasm.Blocktype, {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.v128{}}) ==
        Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, obt, ebt)
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.ref{n, ht}}:
      W.none_some(Old.Wasm.Blocktype, {Vd.Wasm.valid.blocktype(nc(e, lo), Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.ref{n, ht}}) ==
        Some{S.ft(u)} : Maybe<&2, Sx.Wasm.Functype>}, obt, ebt)
    case Sx.Wasm.Blocktype.index{+x}:
      +o = {Old.Wasm.Blocktype.index{x} : Old.Wasm.Blocktype}
      S.type_sim(Env.ots(e), x, u, bt.of(e, lo, Sx.Wasm.Blocktype.index{x}, o, obt, u, W.some_inj(Old.Wasm.Blocktype, o, obt, ebt), et))

def blk.inv(
  -G: Type, +loop: Bool, mbt: Maybe<&2, Old.Wasm.Blocktype>, mb: Maybe<&2, List<&2, Old.Wasm.Instr>>, -oi: Old.Wasm.Instr,
  eo: {Down.block(loop, mbt, mb) == Some{oi} : Maybe<&2, Old.Wasm.Instr>},
  k: @obt:Old.Wasm.Blocktype -> {mbt == Some{obt} : Maybe<&2, Old.Wasm.Blocktype>} -> @obody:List<&2, Old.Wasm.Instr> ->
    {mb == Some{obody} : Maybe<&2, List<&2, Old.Wasm.Instr>>} -> {Old.Wasm.decode.closed(loop, obt, obody) == oi : Old.Wasm.Instr} -> G
) -> G:
  match mbt mb:
    case Some{+t} Some{+b}:
      k(t, {==}, b, {==}, W.some_inj(Old.Wasm.Instr, Old.Wasm.decode.closed(loop, t, b), oi, eo))
    case None{} _:
      W.none_some(Old.Wasm.Instr, G, oi, eo)
    case Some{t} None{}:
      W.none_some(Old.Wasm.Instr, G, oi, eo)

# the old validator on a block or a loop
def oblk(+e: Env, +lo: List<&2, Nat>, loop: Bool, +obt: Old.Wasm.Blocktype, +obody: List<&2, Old.Wasm.Instr>, +orest: List<&2, Old.Wasm.Instr>, +h: Nat) ->
  {og(e, Con{Old.Wasm.decode.closed(loop, obt, obody), orest}, h, lo) ==
    Old.Wasm.valid.block(Old.Wasm.blocktype(Env.ots(e), obt), h, loop, p => a => og(e, obody, p, Con{a, lo}), g => og(e, orest, g, lo)) :
    Maybe<&2, Old.Wasm.Height>}:
  match loop:
    case True{}:
      {==}
    case False{}:
      {==}

# the validator on a block or a loop of the block type bt and the body body, then rest
def NB(+e: Env, +lo: List<&2, Nat>, loop: Bool, bt: Sx.Wasm.Blocktype, body: List<&2, Sx.Wasm.Instr>, rest: List<&2, Sx.Wasm.Instr>, h: Nat, poly: Bool) ->
  Maybe<&2, Vd.Wasm.Stack>:
  Vd.Wasm.valid.block(nc(e, lo), Vd.Wasm.valid.blocktype(nc(e, lo), bt), loop, st(e, h, poly),
    +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs), s => Vd.Wasm.valid.go(rest, nc(e, lo), s))

def s.blk.fin(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  +obt: Old.Wasm.Blocktype, ebt: {Down.blocktype(bt) == Some{obt} : Maybe<&2, Old.Wasm.Blocktype>},
  +obody: List<&2, Old.Wasm.Instr>, ebd: {Down.instrs(body) == Some{obody} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  +orest: List<&2, Old.Wasm.Instr>, +p: Nat, +q: Nat,
  emt: {Old.Wasm.blocktype(Env.ots(e), obt) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>},
  e1: {Nat.is_ge(h, p) == True{} : Bool},
  +e2: {Old.Wasm.valid.is_results(og(e, obody, p, Con{Bool.pick(Nat, loop, p, q), lo}), q) == True{} : Bool},
  hv: V(e, lo, orest, Nat.add(Nat.sub(h, p), q)),
  ihb: @lo2:List<&2, Nat> -> IHs(e, lo2, body), ihr: IH(e, lo, rest, orest)
) -> {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, orest, Nat.add(Nat.sub(h, p), q), lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  +c = nc(e, lo)
  +m = Env.m(e)
  +L = S.locs(m)
  +d = Nat.sub(h, p)
  +a = Bool.pick(Nat, loop, p, q)
  +c2 = nc(e, Con{a, lo})
  +b0 = {Vd.Wasm.Stack{S.ops(d), poly, L} : Vd.Wasm.Stack}
  -BODY = {+dd => b => rs => Vd.Wasm.valid.is_end(dd, Vd.Wasm.valid.go(body, dd, b), rs) : Vd.Wasm.Ctx -> Vd.Wasm.Stack -> List<&2, Sx.Wasm.Valtype> -> Bool}
  +R = sim(e, poly, og(e, orest, Nat.add(q, d), lo))
  %S.add_comm(q, d) : {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, orest, _, lo)) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.blocktype(c, bt), Some{S.ft(Old.Wasm.Type{p, q})}, bt_sim(e, lo, bt, obt, ebt, Old.Wasm.Type{p, q}, emt)) :
    {Vd.Wasm.valid.block(c, _, loop, st(e, h, poly), BODY, s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %S.sub_add(h, p, e1) :
    {Vd.Wasm.valid.block(c, Some{S.ft(Old.Wasm.Type{p, q})}, loop, st(e, _, poly), BODY, s => Vd.Wasm.valid.go(rest, c, s)) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.pops(c, S.stk(Nat.add(p, d), poly, m), S.i32s(p)), Some{b0}, S.pops_ops(c, p, d, poly, L)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, _, +b => Vd.Wasm.valid.if(
      Vd.Wasm.valid.is_end(Vd.Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, S.i32s(p), S.i32s(q))),
        Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, S.i32s(p), S.i32s(q))), Vd.Wasm.valid.enter(S.i32s(p), b)), S.i32s(q)),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b)))) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, S.i32s(p), S.i32s(q)), S.i32s(a), S.pick_i32s(loop, p, q)) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(Vd.Wasm.Ctx.label(c, _), Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.label(c, _), Vd.Wasm.valid.enter(S.i32s(p), b0)), S.i32s(q)),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b0))) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Vd.Wasm.Stack, Vd.Wasm.valid.pushes(S.i32s(p), Vd.Wasm.Stack{S.ops(0n), False{}, L}), Vd.Wasm.Stack{S.ops(Nat.add(p, 0n)), False{}, L},
    S.pushes_ops(p, 0n, False{}, L)) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(c2, Vd.Wasm.valid.go(body, c2, _), S.i32s(q)),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b0))) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Nat, Nat.add(p, 0n), p, S.add_zero(p)) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(c2, Vd.Wasm.valid.go(body, c2, Vd.Wasm.Stack{S.ops(_), False{}, L}), S.i32s(q)),
      u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b0))) == R : Maybe<&2, Vd.Wasm.Stack>}
  +ob = og(e, obody, p, Con{a, lo})
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.go(body, c2, st(e, p, False{})), sim(e, False{}, ob),
    ihb(Con{a, lo}, obody, ebd, p, False{}, S.res_some(ob, q, e2))) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(c2, _, S.i32s(q)), u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b0))) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_end(c2, sim(e, False{}, ob), S.i32s(q)), True{}, S.end_sim(c2, q, m, ob, e2)) :
    {Vd.Wasm.valid.if(_, u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(S.i32s(q), b0))) == R : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Vd.Wasm.Stack, Vd.Wasm.valid.pushes(S.i32s(q), b0), Vd.Wasm.Stack{S.ops(Nat.add(q, d)), poly, L}, S.pushes_ops(q, d, poly, L)) :
    {Vd.Wasm.valid.go(rest, c, _) == R : Maybe<&2, Vd.Wasm.Stack>}
  ihr(Nat.add(q, d), poly, {(%S.add_comm(d, q) : V(e, lo, orest, _); hv) : V(e, lo, orest, Nat.add(q, d))})

def s.blk.main(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  +obt: Old.Wasm.Blocktype, ebt: {Down.blocktype(bt) == Some{obt} : Maybe<&2, Old.Wasm.Blocktype>},
  +obody: List<&2, Old.Wasm.Instr>, ebd: {Down.instrs(body) == Some{obody} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  +orest: List<&2, Old.Wasm.Instr>, mt: Maybe<&2, Old.Wasm.Type>, emt: {Old.Wasm.blocktype(Env.ots(e), obt) == mt : Maybe<&2, Old.Wasm.Type>},
  hv: {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.block(mt, h, loop, p => a => og(e, obody, p, Con{a, lo}), g => og(e, orest, g, lo))) ==
    True{} : Bool},
  ihb: @lo2:List<&2, Nat> -> IHs(e, lo2, body), ihr: IH(e, lo, rest, orest)
) -> {NB(e, lo, loop, bt, body, rest, h, poly) ==
  sim(e, poly, Old.Wasm.valid.block(mt, h, loop, p => a => og(e, obody, p, Con{a, lo}), g => og(e, orest, g, lo))) : Maybe<&2, Vd.Wasm.Stack>}:
  match mt:
    case None{}:
      F.ft({NB(e, lo, loop, bt, body, rest, h, poly) ==
        sim(e, poly, Old.Wasm.valid.block(None{}, h, loop, p => a => og(e, obody, p, Con{a, lo}), g => og(e, orest, g, lo))) : Maybe<&2, Vd.Wasm.Stack>}, hv)
    case Some{Old.Wasm.Type{+p, +q}}:
      +x = Nat.is_ge(h, p)
      +y = Old.Wasm.valid.is_results(og(e, obody, p, Con{Bool.pick(Nat, loop, p, q), lo}), q)
      if_ok(Bool.and(x, y), u => og(e, orest, Nat.add(Nat.sub(h, p), q), lo), NB(e, lo, loop, bt, body, rest, h, poly), e, poly, hv,
        +eb => hv2 => s.blk.fin(e, lo, h, poly, loop, bt, body, rest, obt, ebt, obody, ebd, orest, p, q, emt, F.and.l(x, y, eb), F.and.r(x, y, eb),
          hv2, ihb, ihr))

def s.blk.k2(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  +obt: Old.Wasm.Blocktype, ebt: {Down.blocktype(bt) == Some{obt} : Maybe<&2, Old.Wasm.Blocktype>},
  +obody: List<&2, Old.Wasm.Instr>, ebd: {Down.instrs(body) == Some{obody} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  -oi: Old.Wasm.Instr, +eoi: {Old.Wasm.decode.closed(loop, obt, obody) == oi : Old.Wasm.Instr}, +orest: List<&2, Old.Wasm.Instr>,
  hv: V(e, lo, Con{oi, orest}, h), ihb: @lo2:List<&2, Nat> -> IHs(e, lo2, body), ihr: IH(e, lo, rest, orest)
) -> {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, Con{oi, orest}, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  +ob = {Old.Wasm.decode.closed(loop, obt, obody) : Old.Wasm.Instr}
  +E = oblk(e, lo, loop, obt, obody, orest, h)
  %eoi : {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, Con{_, orest}, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Old.Wasm.Height>, og(e, Con{ob, orest}, h, lo),
    Old.Wasm.valid.block(Old.Wasm.blocktype(Env.ots(e), obt), h, loop, p => a => og(e, obody, p, Con{a, lo}), g => og(e, orest, g, lo)), E) :
    {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, _) : Maybe<&2, Vd.Wasm.Stack>}
  s.blk.main(e, lo, h, poly, loop, bt, body, rest, obt, ebt, obody, ebd, orest, Old.Wasm.blocktype(Env.ots(e), obt), {==},
    {(%E : {Maybe.is_some(&2, Old.Wasm.Height, _) == True{} : Bool};
      {(%Equal.sym(Old.Wasm.Instr, ob, oi, eoi) : V(e, lo, Con{_, orest}, h); hv) : V(e, lo, Con{ob, orest}, h)}) :
      {Maybe.is_some(&2, Old.Wasm.Height, Old.Wasm.valid.block(Old.Wasm.blocktype(Env.ots(e), obt), h, loop, p => a => og(e, obody, p, Con{a, lo}),
        g => og(e, orest, g, lo))) == True{} : Bool}},
    ihb, ihr)

def s.blk.k(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, +loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  -oi: Old.Wasm.Instr, eo: {Down.block(loop, Down.blocktype(bt), Down.instrs(body)) == Some{oi} : Maybe<&2, Old.Wasm.Instr>},
  +orest: List<&2, Old.Wasm.Instr>, hv: V(e, lo, Con{oi, orest}, h), ihb: @lo2:List<&2, Nat> -> IHs(e, lo2, body), ihr: IH(e, lo, rest, orest)
) -> {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, Con{oi, orest}, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  blk.inv({NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, Con{oi, orest}, h, lo)) : Maybe<&2, Vd.Wasm.Stack>},
    loop, Down.blocktype(bt), Down.instrs(body), oi, eo,
    +obt => ebt => +obody => ebd => +eoi => s.blk.k2(e, lo, h, poly, loop, bt, body, rest, obt, ebt, obody, ebd, oi, eoi, orest, hv, ihb, ihr))

# a block, or a loop when loop holds, then rest
def s.blk(
  +e: Env, +lo: List<&2, Nat>, +h: Nat, +poly: Bool, loop: Bool, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>,
  +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.cons(Old.Wasm.Instr, Down.block(loop, Down.blocktype(bt), Down.instrs(body)), Down.instrs(rest)) == Some{oxs} :
    Maybe<&2, List<&2, Old.Wasm.Instr>>},
  hv: V(e, lo, oxs, h), ihb: @lo2:List<&2, Nat> -> IHs(e, lo2, body), ihr: IHs(e, lo, rest)
) -> {NB(e, lo, loop, bt, body, rest, h, poly) == sim(e, poly, og(e, oxs, h, lo)) : Maybe<&2, Vd.Wasm.Stack>}:
  match loop:
    case True{}:
      plain.mo(e, lo, h, poly, Sx.Wasm.Instr.loop{bt, body}, rest, Down.block(True{}, Down.blocktype(bt), Down.instrs(body)), oxs, hd, hv,
        oi => eo => +orest => er => hv1 => s.blk.k(e, lo, h, poly, True{}, bt, body, rest, oi, eo, orest, hv1, ihb, ihr(orest, er)))
    case False{}:
      plain.mo(e, lo, h, poly, Sx.Wasm.Instr.block{bt, body}, rest, Down.block(False{}, Down.blocktype(bt), Down.instrs(body)), oxs, hd, hv,
        oi => eo => +orest => er => hv1 => s.blk.k(e, lo, h, poly, False{}, bt, body, rest, oi, eo, orest, hv1, ihb, ihr(orest, er)))

# the instructions xs, whose down is oxs, from a height h at which the old
# validator accepts oxs, end at the stack of the old validator's height
def go(
  xs: List<&2, Sx.Wasm.Instr>, +e: Env, +lo: List<&2, Nat>, +oxs: List<&2, Old.Wasm.Instr>,
  hd: {Down.instrs(xs) == Some{oxs} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, +h: Nat, +poly: Bool, hv: V(e, lo, oxs, h)
) -> G(e, lo, xs, oxs, h, poly):
  match xs:
    case Nil{}:
      %W.some_inj(List<&2, Old.Wasm.Instr>, Nil{}, oxs, hd) : G(e, lo, Nil{}, _, h, poly)
      {==}
    case Con{Sx.Wasm.Instr.const{a}, +rest}:
      s.const(e, lo, h, poly, a, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.unop{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.unop{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.binop{a, b}, +rest}:
      s.binop(e, lo, h, poly, a, b, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.eqz{a}, +rest}:
      s.eqz(e, lo, h, poly, a, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.relop{a, b}, +rest}:
      s.relop(e, lo, h, poly, a, b, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.cvtop{a, b, c}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.cvtop{a, b, c}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.vec{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.vec{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.ref_null{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.ref_null{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.ref_is_null{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.ref_is_null{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.ref_as_non_null{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.ref_as_non_null{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.ref_func{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.ref_func{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.nop{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.nop{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.unreachable{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.unreachable{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.drop{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.drop{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.select{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.select{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.local_get{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.local_get{a}, rest, Old.Wasm.Instr.local_get{a}, oxs, hd, hv,
        +orest => er => hv1 => s.lget(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.local_set{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.local_set{a}, rest, Old.Wasm.Instr.local_set{a}, oxs, hd, hv,
        +orest => er => hv1 => s.lset(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.local_tee{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.local_tee{a}, rest, Old.Wasm.Instr.local_tee{a}, oxs, hd, hv,
        +orest => er => hv1 => s.ltee(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.global_get{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.global_get{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.global_set{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.global_set{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_get{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_get{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_set{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_set{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_size{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_size{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_grow{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_grow{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_fill{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_fill{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_copy{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_copy{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.table_init{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.table_init{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.elem_drop{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.elem_drop{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.load{a, b, c}, +rest}:
      s.load(e, lo, h, poly, a, c, b, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.store{a, b, c}, +rest}:
      s.store(e, lo, h, poly, a, c, b, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.vload{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.vload{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.vload_lane{a, b, c}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.vload_lane{a, b, c}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.vstore{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.vstore{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.vstore_lane{a, b, c}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.vstore_lane{a, b, c}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.memory_size{a}, +rest}:
      s.msize(e, lo, h, poly, a, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.memory_grow{a}, +rest}:
      s.mgrow(e, lo, h, poly, a, rest, oxs, hd, hv, orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.memory_fill{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.memory_fill{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.memory_copy{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.memory_copy{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.memory_init{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.memory_init{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.data_drop{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.data_drop{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.block{+bt, +body}, +rest}:
      s.blk(e, lo, h, poly, False{}, bt, body, rest, oxs, hd, hv, lo2 => ob => eb => hh => pp => vv => go(body, e, lo2, ob, eb, hh, pp, vv), orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.loop{+bt, +body}, +rest}:
      s.blk(e, lo, h, poly, True{}, bt, body, rest, oxs, hd, hv, lo2 => ob => eb => hh => pp => vv => go(body, e, lo2, ob, eb, hh, pp, vv), orest => er => hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv))
    case Con{Sx.Wasm.Instr.if{a, b, c}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.if{a, b, c}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.try_table{a, b, c}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.try_table{a, b, c}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.br{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.br{a}, rest, Old.Wasm.Instr.br{a}, oxs, hd, hv,
        +orest => er => hv1 => s.br(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.br_if{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.br_if{a}, rest, Old.Wasm.Instr.br_if{a}, oxs, hd, hv,
        +orest => er => hv1 => s.brif(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.br_table{+a, +b}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.br_table{a, b}, rest, Old.Wasm.Instr.br_table{a, b}, oxs, hd, hv,
        +orest => er => hv1 => s.brt(e, lo, h, poly, a, b, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.br_on_null{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.br_on_null{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.br_on_non_null{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.br_on_non_null{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.return{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.return{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.call{+a}, +rest}:
      plain(e, lo, h, poly, Sx.Wasm.Instr.call{a}, rest, Old.Wasm.Instr.call{a}, oxs, hd, hv,
        +orest => er => hv1 => s.call(e, lo, h, poly, a, rest, orest, hv1, hh => pp => vv => go(rest, e, lo, orest, er, hh, pp, vv)))
    case Con{Sx.Wasm.Instr.call_ref{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.call_ref{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.call_indirect{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.call_indirect{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.return_call{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.return_call{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.return_call_ref{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.return_call_ref{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.return_call_indirect{a, b}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.return_call_indirect{a, b}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.throw{a}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.throw{a}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)
    case Con{Sx.Wasm.Instr.throw_ref{}, +rest}:
      no(G(e, lo, Con{Sx.Wasm.Instr.throw_ref{}, rest}, oxs, h, poly), Down.instrs(rest), oxs, hd)

# Inversions of down
# ------------------

def cons.inv(
  -A: Data, -G: Type, mx: Maybe<&2, A>, mxs: Maybe<&2, List<&2, A>>, -ys: List<&2, A>,
  e: {Down.cons(A, mx, mxs) == Some{ys} : Maybe<&2, List<&2, A>>},
  k: @x:A -> {mx == Some{x} : Maybe<&2, A>} -> @xs:List<&2, A> -> {mxs == Some{xs} : Maybe<&2, List<&2, A>>} -> {Con{x, xs} == ys : List<&2, A>} -> G
) -> G:
  match mx mxs:
    case Some{+x} Some{+xs}:
      k(x, {==}, xs, {==}, W.some_inj(List<&2, A>, Con{x, xs}, ys, e))
    case None{} _:
      W.none_some(List<&2, A>, G, ys, e)
    case Some{x} None{}:
      W.none_some(List<&2, A>, G, ys, e)

def map.inv(
  -A: Data, -B: Data, -G: Type, -f: A -> B, m: Maybe<&2, A>, -y: B, e: {Maybe.map(&2, A, B, f, m) == Some{y} : Maybe<&2, B>},
  k: @x:A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == y : B} -> G
) -> G:
  match m:
    case Some{+x}:
      k(x, {==}, W.some_inj(B, f(x), y, e))
    case None{}:
      W.none_some(B, G, y, e)

def bind.inv(
  -A: Data, -B: Data, -G: Type, -f: A -> Maybe<&2, B>, m: Maybe<&2, A>, -y: B, e: {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>},
  k: @x:A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == Some{y} : Maybe<&2, B>} -> G
) -> G:
  match m:
    case Some{+x}:
      k(x, {==}, e)
    case None{}:
      W.none_some(B, G, y, e)

def keep.inv(
  -A: Data, -G: Type, b: Bool, -x: A, -y: A, e: {Down.keep(A, b, x) == Some{y} : Maybe<&2, A>},
  k: {b == True{} : Bool} -> {x == y : A} -> G
) -> G:
  match b:
    case True{}:
      k({==}, W.some_inj(A, x, y, e))
    case False{}:
      W.none_some(A, G, y, e)

# both hold
def and_t(-a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ea) : {Bool.and(_, b) == True{} : Bool}
  eb

# value types that down takes are i32s
def results_rep(ts: List<&2, Sx.Wasm.Valtype>, -k: Nat, e: {Down.results(ts) == Some{k} : Maybe<&2, Nat>}) -> {ts == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}:
  match ts:
    case Nil{}:
      %W.some_inj(Nat, 0n, k, e) : {Nil{} == S.i32s(_) : List<&2, Sx.Wasm.Valtype>}
      {==}
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, +rest}:
      +t = {Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}} : Sx.Wasm.Valtype}
      map.inv(Nat, Nat, {Con{t, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, n => 1n+n, Down.results(rest), k, e,
        +j => ej => ek => {(%ek : {Con{t, rest} == S.i32s(_) : List<&2, Sx.Wasm.Valtype>};
          {(%results_rep(rest, j, ej) : {Con{t, rest} == Con{t, _} : List<&2, Sx.Wasm.Valtype>}; {==}) : {Con{t, rest} == S.i32s(1n+j) : List<&2, Sx.Wasm.Valtype>}}) :
          {Con{t, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}})
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest}:
      W.none_some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, k, e)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest}:
      W.none_some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, k, e)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest}:
      W.none_some(Nat, {Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, k, e)
    case Con{Sx.Wasm.Valtype.v128{}, rest}:
      W.none_some(Nat, {Con{Sx.Wasm.Valtype.v128{}, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, k, e)
    case Con{Sx.Wasm.Valtype.ref{a, b}, rest}:
      W.none_some(Nat, {Con{Sx.Wasm.Valtype.ref{a, b}, rest} == S.i32s(k) : List<&2, Sx.Wasm.Valtype>}, k, e)

def vals_rep(+n: U32, k: Nat) -> {Vd.Wasm.valid.is_vals_ok(n, S.i32s(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      vals_rep(n, j)

# the locals of k i32s are set
def locals_rep(+k: Nat, params: Bool) ->
  {Vd.Wasm.valid.locals(S.i32s(k), params) == S.locs(k) : List<&2, Vd.Wasm.Local>}:
  match k params:
    case 0n _:
      {==}
    case 1n+j True{}:
      %locals_rep(j, True{}) : {Con{Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()}, Vd.Wasm.valid.locals(S.i32s(j), True{})} ==
        Con{Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()}, _} : List<&2, Vd.Wasm.Local>}
      {==}
    case 1n+j False{}:
      %locals_rep(j, False{}) : {Con{Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()}, Vd.Wasm.valid.locals(S.i32s(j), False{})} ==
        Con{Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()}, _} : List<&2, Vd.Wasm.Local>}
      {==}

def fts.k(
  +ps: List<&2, Sx.Wasm.Valtype>, +rs: List<&2, Sx.Wasm.Valtype>, +rest: List<&2, Sx.Wasm.Functype>, -ots: List<&2, Old.Wasm.Type>,
  -t: Old.Wasm.Type, et: {Down.functype(Sx.Wasm.Functype{ps, rs}) == Some{t} : Maybe<&2, Old.Wasm.Type>},
  -ors: List<&2, Old.Wasm.Type>, eo: {Con{t, ors} == ots : List<&2, Old.Wasm.Type>},
  ih: {rest == S.fts(ors) : List<&2, Sx.Wasm.Functype>}
) -> {Con{Sx.Wasm.Functype{ps, rs}, rest} == S.fts(ots) : List<&2, Sx.Wasm.Functype>}:
  +f = {Sx.Wasm.Functype{ps, rs} : Sx.Wasm.Functype}
  %eo : {Con{f, rest} == S.fts(_) : List<&2, Sx.Wasm.Functype>}
  %ih : {Con{f, rest} == Con{S.ft(t), _} : List<&2, Sx.Wasm.Functype>}
  bind.inv(Nat, Old.Wasm.Type, {Con{f, rest} == Con{S.ft(t), rest} : List<&2, Sx.Wasm.Functype>},
    p => Maybe.map(&2, Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, Down.results(rs)), Down.results(ps), t, et,
    +p => ep => e2 => map.inv(Nat, Old.Wasm.Type, {Con{f, rest} == Con{S.ft(t), rest} : List<&2, Sx.Wasm.Functype>},
      q => Old.Wasm.Type{p, q}, Down.results(rs), t, e2,
      +q => eq => e3 => {(%e3 : {Con{f, rest} == Con{S.ft(_), rest} : List<&2, Sx.Wasm.Functype>};
        {(%results_rep(ps, p, ep) : {Con{f, rest} == Con{Sx.Wasm.Functype{_, S.i32s(q)}, rest} : List<&2, Sx.Wasm.Functype>};
          {(%results_rep(rs, q, eq) : {Con{f, rest} == Con{Sx.Wasm.Functype{ps, _}, rest} : List<&2, Sx.Wasm.Functype>}; {==}) :
            {Con{f, rest} == Con{Sx.Wasm.Functype{ps, S.i32s(q)}, rest} : List<&2, Sx.Wasm.Functype>}}) :
          {Con{f, rest} == Con{Sx.Wasm.Functype{S.i32s(p), S.i32s(q)}, rest} : List<&2, Sx.Wasm.Functype>}}) :
        {Con{f, rest} == Con{S.ft(t), rest} : List<&2, Sx.Wasm.Functype>}}))

# the types that down takes are those of the old types
def each_fts(ts: List<&2, Sx.Wasm.Functype>, -ots: List<&2, Old.Wasm.Type>,
  e: {Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, ts) == Some{ots} : Maybe<&2, List<&2, Old.Wasm.Type>>}
) -> {ts == S.fts(ots) : List<&2, Sx.Wasm.Functype>}:
  match ts:
    case Nil{}:
      %W.some_inj(List<&2, Old.Wasm.Type>, Nil{}, ots, e) : {Nil{} == S.fts(_) : List<&2, Sx.Wasm.Functype>}
      {==}
    case Con{Sx.Wasm.Functype{+ps, +rs}, +rest}:
      cons.inv(Old.Wasm.Type, {Con{Sx.Wasm.Functype{ps, rs}, rest} == S.fts(ots) : List<&2, Sx.Wasm.Functype>},
        Down.functype(Sx.Wasm.Functype{ps, rs}), Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, rest), ots, e,
        t => et => +ors => er => eo => fts.k(ps, rs, rest, ots, t, et, ors, eo, each_fts(rest, ors, er)))

def tis.k(
  +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +b: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Func>, -ofs: List<&2, Old.Wasm.Func>,
  -f: Old.Wasm.Func, ef: {Down.func(Sx.Wasm.Func{x, ls, b}) == Some{f} : Maybe<&2, Old.Wasm.Func>},
  -ors: List<&2, Old.Wasm.Func>, eo: {Con{f, ors} == ofs : List<&2, Old.Wasm.Func>},
  ih: {Vd.Wasm.valid.funcs(rest) == S.tis(ors) : List<&2, U32>}
) -> {Con{x, Vd.Wasm.valid.funcs(rest)} == S.tis(ofs) : List<&2, U32>}:
  %eo : {Con{x, Vd.Wasm.valid.funcs(rest)} == S.tis(_) : List<&2, U32>}
  %ih : {Con{x, Vd.Wasm.valid.funcs(rest)} == Con{S.ti(f), _} : List<&2, U32>}
  bind.inv(Nat, Old.Wasm.Func, {Con{x, Vd.Wasm.valid.funcs(rest)} == Con{S.ti(f), Vd.Wasm.valid.funcs(rest)} : List<&2, U32>},
    n => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, bb => Old.Wasm.Func{x, n, bb}, Down.instrs(b)), Down.results(ls), f, ef,
    +n => en => e2 => map.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Func, {Con{x, Vd.Wasm.valid.funcs(rest)} == Con{S.ti(f), Vd.Wasm.valid.funcs(rest)} : List<&2, U32>},
      bb => Old.Wasm.Func{x, n, bb}, Down.instrs(b), f, e2,
      +ob => eb => e3 => {(%e3 : {Con{x, Vd.Wasm.valid.funcs(rest)} == Con{S.ti(_), Vd.Wasm.valid.funcs(rest)} : List<&2, U32>}; {==}) :
        {Con{x, Vd.Wasm.valid.funcs(rest)} == Con{S.ti(f), Vd.Wasm.valid.funcs(rest)} : List<&2, U32>}}))

# the functions that down takes have the old functions' type indices
def each_tis(fs: List<&2, Sx.Wasm.Func>, -ofs: List<&2, Old.Wasm.Func>,
  e: {Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, fs) == Some{ofs} : Maybe<&2, List<&2, Old.Wasm.Func>>}
) -> {Vd.Wasm.valid.funcs(fs) == S.tis(ofs) : List<&2, U32>}:
  match fs:
    case Nil{}:
      %W.some_inj(List<&2, Old.Wasm.Func>, Nil{}, ofs, e) : {Nil{} == S.tis(_) : List<&2, U32>}
      {==}
    case Con{Sx.Wasm.Func{+x, +ls, +b}, +rest}:
      cons.inv(Old.Wasm.Func, {Vd.Wasm.valid.funcs(Con{Sx.Wasm.Func{x, ls, b}, rest}) == S.tis(ofs) : List<&2, U32>},
        Down.func(Sx.Wasm.Func{x, ls, b}), Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, rest), ofs, e,
        f => ef => +ors => er => eo => tis.k(x, ls, b, rest, ofs, f, ef, ors, eo, each_tis(rest, ors, er)))

def len_tis(fs: List<&2, Old.Wasm.Func>) -> {List.length(&2, U32, S.tis(fs)) == List.length(&2, Old.Wasm.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{f, rest}:
      %len_tis(rest) : {1n+List.length(&2, U32, S.tis(rest)) == 1n+_ : Nat}
      {==}

# Functions
# ---------

# the context of a module of the types, functions, memories and data
# segments that down takes
def MCX(
  types: List<&2, Sx.Wasm.Functype>, canon: List<&2, U32>, funcs: List<&2, U32>, ms: List<&2, Sx.Wasm.Memtype>, datas: U32, refs: List<&2, U32>,
  lab: List<&2, List<&2, Sx.Wasm.Valtype>>, ret: List<&2, Sx.Wasm.Valtype>
) -> Vd.Wasm.Ctx:
  Vd.Wasm.Ctx{types, canon, funcs, [], ms, [], [], [], datas, refs, lab, ret}

def fn.fin(
  +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>, +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32,
  +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>, +ret: List<&2, Sx.Wasm.Valtype>,
  +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +n: Nat, +ob: List<&2, Old.Wasm.Instr>,
  en: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}, ebd: {Down.instrs(body) == Some{ob} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  +p: Nat, +q: Nat, emt: {Old.Wasm.type.at(ots, x) == Some{Old.Wasm.Type{p, q}} : Maybe<&2, Old.Wasm.Type>},
  +hres: {Old.Wasm.valid.is_results(Old.Wasm.valid.go(ob, 0n, [q], U32.from_nat(Nat.add(p, n)), ots, ofs, S.has_mem(ms)), q) == True{} : Bool}
) -> {Vd.Wasm.valid.is_func.of(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret),
  Vd.Wasm.valid.functype(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret), x), ls, body) == True{} : Bool}:
  +C0 = MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret)
  +env = {Env{Nat.add(p, n), ots, ofs, ms, canon, datas, refs, S.i32s(q)} : Env}
  +ogb = og(env, ob, 0n, [q])
  +l = {Vd.Wasm.Local{True{}, Vd.Wasm.valid.i32()} : Vd.Wasm.Local}
  +u = {Old.Wasm.Type{p, q} : Old.Wasm.Type}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(C0, x), Some{S.ft(u)}, S.type_sim(ots, x, u, emt)) :
    {Vd.Wasm.valid.is_func.of(C0, _, ls, body) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, ls, S.i32s(n), results_rep(ls, n, en)) :
    {Bool.and(Vd.Wasm.valid.is_vals_ok(Vd.Wasm.Ctx.ntypes(C0), _), Vd.Wasm.valid.is_end(C0, Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(C0, S.i32s(q)),
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(S.i32s(p), True{}), Vd.Wasm.valid.locals(_, False{}))}), S.i32s(q))) ==
      True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(Vd.Wasm.Ctx.ntypes(C0), S.i32s(n)), True{}, vals_rep(Vd.Wasm.Ctx.ntypes(C0), n)) :
    {Bool.and(_, Vd.Wasm.valid.is_end(C0, Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(C0, S.i32s(q)),
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, Vd.Wasm.valid.locals(S.i32s(p), True{}), Vd.Wasm.valid.locals(S.i32s(n), False{}))}), S.i32s(q))) ==
      True{} : Bool}
  %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(S.i32s(p), True{}), S.locs(p), locals_rep(p, True{})) :
    {Vd.Wasm.valid.is_end(C0, Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(C0, S.i32s(q)),
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, _, Vd.Wasm.valid.locals(S.i32s(n), False{}))}), S.i32s(q)) == True{} : Bool}
  %Equal.sym(List<&2, Vd.Wasm.Local>, Vd.Wasm.valid.locals(S.i32s(n), False{}), S.locs(n), locals_rep(n, False{})) :
    {Vd.Wasm.valid.is_end(C0, Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(C0, S.i32s(q)),
      Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local, S.locs(p), _)}), S.i32s(q)) == True{} : Bool}
  %Equal.sym(List<&2, Vd.Wasm.Local>, List.append(&2, Vd.Wasm.Local, S.locs(p), S.locs(n)), S.locs(Nat.add(p, n)), S.app_rep(Vd.Wasm.Local, p, n, l)) :
    {Vd.Wasm.valid.is_end(C0, Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.func(C0, S.i32s(q)), Vd.Wasm.Stack{[], False{}, _}), S.i32s(q)) == True{} : Bool}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>, Vd.Wasm.valid.go(body, nc(env, [q]), st(env, 0n, False{})), sim(env, False{}, ogb),
    go(body, env, [q], ob, ebd, 0n, False{}, S.res_some(ogb, q, hres))) :
    {Vd.Wasm.valid.is_end(C0, _, S.i32s(q)) == True{} : Bool}
  S.end_sim(C0, q, Nat.add(p, n), ogb, hres)

def fn.mt(
  +ots: List<&2, Old.Wasm.Type>, +ofs: List<&2, Old.Wasm.Func>, +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32,
  +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>, +ret: List<&2, Sx.Wasm.Valtype>,
  +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +n: Nat, +ob: List<&2, Old.Wasm.Instr>,
  en: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}, ebd: {Down.instrs(body) == Some{ob} : Maybe<&2, List<&2, Old.Wasm.Instr>>},
  mt: Maybe<&2, Old.Wasm.Type>, emt: {Old.Wasm.type.at(ots, x) == mt : Maybe<&2, Old.Wasm.Type>},
  hv: {Old.Wasm.valid.func.of(mt, n, ob, ots, ofs, S.has_mem(ms)) == True{} : Bool}
) -> {Vd.Wasm.valid.is_func.of(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret),
  Vd.Wasm.valid.functype(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret), x), ls, body) == True{} : Bool}:
  match mt:
    case None{}:
      F.ft({Vd.Wasm.valid.is_func.of(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret),
        Vd.Wasm.valid.functype(MCX(S.fts(ots), canon, S.tis(ofs), ms, datas, refs, lab, ret), x), ls, body) == True{} : Bool}, hv)
    case Some{Old.Wasm.Type{+p, +q}}:
      fn.fin(ots, ofs, ms, canon, datas, refs, lab, ret, x, ls, body, n, ob, en, ebd, p, q, emt, hv)

def fn.k(
  +types: List<&2, Sx.Wasm.Functype>, +ots: List<&2, Old.Wasm.Type>, ets: {types == S.fts(ots) : List<&2, Sx.Wasm.Functype>},
  +funcs: List<&2, U32>, +ofs: List<&2, Old.Wasm.Func>, efn: {funcs == S.tis(ofs) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32, +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +ret: List<&2, Sx.Wasm.Valtype>, +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  +n: Nat, en: {Down.results(ls) == Some{n} : Maybe<&2, Nat>}, +ob: List<&2, Old.Wasm.Instr>,
  ebd: {Down.instrs(body) == Some{ob} : Maybe<&2, List<&2, Old.Wasm.Instr>>}, -of: Old.Wasm.Func, eof: {Old.Wasm.Func{x, n, ob} == of : Old.Wasm.Func},
  hv: {Old.Wasm.valid.func(ots, ofs, S.has_mem(ms), of) == True{} : Bool}
) -> {Vd.Wasm.valid.is_func.of(MCX(types, canon, funcs, ms, datas, refs, lab, ret), Vd.Wasm.valid.functype(MCX(types, canon, funcs, ms, datas, refs, lab, ret), x),
  ls, body) == True{} : Bool}:
  %Equal.sym(List<&2, Sx.Wasm.Functype>, types, S.fts(ots), ets) :
    {Vd.Wasm.valid.is_func.of(MCX(_, canon, funcs, ms, datas, refs, lab, ret), Vd.Wasm.valid.functype(MCX(_, canon, funcs, ms, datas, refs, lab, ret), x),
      ls, body) == True{} : Bool}
  %Equal.sym(List<&2, U32>, funcs, S.tis(ofs), efn) :
    {Vd.Wasm.valid.is_func.of(MCX(S.fts(ots), canon, _, ms, datas, refs, lab, ret), Vd.Wasm.valid.functype(MCX(S.fts(ots), canon, _, ms, datas, refs, lab, ret), x),
      ls, body) == True{} : Bool}
  fn.mt(ots, ofs, ms, canon, datas, refs, lab, ret, x, ls, body, n, ob, en, ebd, Old.Wasm.type.at(ots, x), {==},
    {(%Equal.sym(Old.Wasm.Func, Old.Wasm.Func{x, n, ob}, of, eof) : {Old.Wasm.valid.func(ots, ofs, S.has_mem(ms), _) == True{} : Bool}; hv) :
      {Old.Wasm.valid.func(ots, ofs, S.has_mem(ms), Old.Wasm.Func{x, n, ob}) == True{} : Bool}})

# a function that down takes, and that the old validator accepts
def fn_ok(
  +types: List<&2, Sx.Wasm.Functype>, +ots: List<&2, Old.Wasm.Type>, +ets: {types == S.fts(ots) : List<&2, Sx.Wasm.Functype>},
  +funcs: List<&2, U32>, +ofs: List<&2, Old.Wasm.Func>, +efn: {funcs == S.tis(ofs) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32, +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +ret: List<&2, Sx.Wasm.Valtype>, +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>,
  -of: Old.Wasm.Func, ef: {Down.func(Sx.Wasm.Func{x, ls, body}) == Some{of} : Maybe<&2, Old.Wasm.Func>},
  hv: {Old.Wasm.valid.func(ots, ofs, S.has_mem(ms), of) == True{} : Bool}
) -> {Vd.Wasm.valid.is_func.of(MCX(types, canon, funcs, ms, datas, refs, lab, ret), Vd.Wasm.valid.functype(MCX(types, canon, funcs, ms, datas, refs, lab, ret), x),
  ls, body) == True{} : Bool}:
  -G = {Vd.Wasm.valid.is_func.of(MCX(types, canon, funcs, ms, datas, refs, lab, ret), Vd.Wasm.valid.functype(MCX(types, canon, funcs, ms, datas, refs, lab, ret), x),
    ls, body) == True{} : Bool}
  bind.inv(Nat, Old.Wasm.Func, G, nn => Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, bb => Old.Wasm.Func{x, nn, bb}, Down.instrs(body)),
    Down.results(ls), of, ef,
    +n => en => e2 => map.inv(List<&2, Old.Wasm.Instr>, Old.Wasm.Func, G, bb => Old.Wasm.Func{x, n, bb}, Down.instrs(body), of, e2,
      +ob => ebd => eof => fn.k(types, ots, ets, funcs, ofs, efn, ms, canon, datas, refs, lab, ret, x, ls, body, n, en, ob, ebd, of, eof, hv)))

def fns.k(
  +types: List<&2, Sx.Wasm.Functype>, +ots: List<&2, Old.Wasm.Type>, +ets: {types == S.fts(ots) : List<&2, Sx.Wasm.Functype>},
  +funcs: List<&2, U32>, +ofa: List<&2, Old.Wasm.Func>, +efn: {funcs == S.tis(ofa) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32, +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +ret: List<&2, Sx.Wasm.Valtype>, +x: U32, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Func>,
  -ofs: List<&2, Old.Wasm.Func>, +of: Old.Wasm.Func, ef: {Down.func(Sx.Wasm.Func{x, ls, body}) == Some{of} : Maybe<&2, Old.Wasm.Func>},
  +ors: List<&2, Old.Wasm.Func>, eo: {Con{of, ors} == ofs : List<&2, Old.Wasm.Func>},
  hv: {Old.Wasm.valid.funcs(ots, ofa, S.has_mem(ms), ofs) == True{} : Bool},
  ih: {Old.Wasm.valid.funcs(ots, ofa, S.has_mem(ms), ors) == True{} : Bool} ->
    {Vd.Wasm.valid.is_funcs(rest, MCX(types, canon, funcs, ms, datas, refs, lab, ret)) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(Con{Sx.Wasm.Func{x, ls, body}, rest}, MCX(types, canon, funcs, ms, datas, refs, lab, ret)) == True{} : Bool}:
  +mem = S.has_mem(ms)
  +a = Old.Wasm.valid.func(ots, ofa, mem, of)
  +b = Old.Wasm.valid.funcs(ots, ofa, mem, ors)
  +h2 = {(%Equal.sym(List<&2, Old.Wasm.Func>, Con{of, ors}, ofs, eo) : {Old.Wasm.valid.funcs(ots, ofa, mem, _) == True{} : Bool}; hv) :
    {Bool.and(a, b) == True{} : Bool}}
  +C = MCX(types, canon, funcs, ms, datas, refs, lab, ret)
  and_t(Vd.Wasm.valid.is_func.of(C, Vd.Wasm.valid.functype(C, x), ls, body), Vd.Wasm.valid.is_funcs(rest, C),
    fn_ok(types, ots, ets, funcs, ofa, efn, ms, canon, datas, refs, lab, ret, x, ls, body, of, ef, F.and.l(a, b, h2)), ih(F.and.r(a, b, h2)))

# the functions that down takes, and that the old validator accepts
def fns(
  fs: List<&2, Sx.Wasm.Func>, +types: List<&2, Sx.Wasm.Functype>, +ots: List<&2, Old.Wasm.Type>, +ets: {types == S.fts(ots) : List<&2, Sx.Wasm.Functype>},
  +funcs: List<&2, U32>, +ofa: List<&2, Old.Wasm.Func>, +efn: {funcs == S.tis(ofa) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +canon: List<&2, U32>, +datas: U32, +refs: List<&2, U32>, +lab: List<&2, List<&2, Sx.Wasm.Valtype>>,
  +ret: List<&2, Sx.Wasm.Valtype>, -ofs: List<&2, Old.Wasm.Func>,
  ed: {Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, fs) == Some{ofs} : Maybe<&2, List<&2, Old.Wasm.Func>>},
  hv: {Old.Wasm.valid.funcs(ots, ofa, S.has_mem(ms), ofs) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(fs, MCX(types, canon, funcs, ms, datas, refs, lab, ret)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Func{+x, +ls, +body}, +rest}:
      cons.inv(Old.Wasm.Func, {Vd.Wasm.valid.is_funcs(Con{Sx.Wasm.Func{x, ls, body}, rest}, MCX(types, canon, funcs, ms, datas, refs, lab, ret)) == True{} : Bool},
        Down.func(Sx.Wasm.Func{x, ls, body}), Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, rest), ofs, ed,
        +of => ef => +ors => er => eo => fns.k(types, ots, ets, funcs, ofa, efn, ms, canon, datas, refs, lab, ret, x, ls, body, rest, ofs, of, ef, ors, eo, hv,
          hh => fns(rest, types, ots, ets, funcs, ofa, efn, ms, canon, datas, refs, lab, ret, ors, er, hh)))

# Exports
# -------

# an export that down takes keeps its name
def ex_name(+n: List<&2, Word(8n)>, x: Sx.Wasm.Externidx, -oe: Old.Wasm.Export,
  e: {Down.export(Sx.Wasm.Export{n, x}) == Some{oe} : Maybe<&2, Old.Wasm.Export>}) -> {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}:
  match x:
    case Sx.Wasm.Externidx.func{+y}:
      %W.some_inj(Old.Wasm.Export, Old.Wasm.Export.func{n, y}, oe, e) : {Old.Wasm.export.name(_) == n : List<&2, Word(8n)>}
      {==}
    case Sx.Wasm.Externidx.memory{+y}:
      keep.inv(Old.Wasm.Export, {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}, U32.is_zero(y), Old.Wasm.Export.memory{n}, oe, e,
        ez => e1 => {(%e1 : {Old.Wasm.export.name(_) == n : List<&2, Word(8n)>}; {==}) : {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}})
    case Sx.Wasm.Externidx.table{y}:
      W.none_some(Old.Wasm.Export, {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}, oe, e)
    case Sx.Wasm.Externidx.global{y}:
      W.none_some(Old.Wasm.Export, {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}, oe, e)
    case Sx.Wasm.Externidx.tag{y}:
      W.none_some(Old.Wasm.Export, {Old.Wasm.export.name(oe) == n : List<&2, Word(8n)>}, oe, e)

def new.k(
  +n: List<&2, Word(8n)>, +n2: List<&2, Word(8n)>, x: Sx.Wasm.Externidx, +rest: List<&2, Sx.Wasm.Export>, -oes: List<&2, Old.Wasm.Export>,
  +oe: Old.Wasm.Export, eoe: {Down.export(Sx.Wasm.Export{n2, x}) == Some{oe} : Maybe<&2, Old.Wasm.Export>},
  +ors: List<&2, Old.Wasm.Export>, eo: {Con{oe, ors} == oes : List<&2, Old.Wasm.Export>},
  ih: {Vd.Wasm.valid.is_new(n, rest) == Old.Wasm.valid.is_new(n, ors) : Bool}
) -> {Bool.and(Bool.not(Sd.Name.is_eq(n, n2)), Vd.Wasm.valid.is_new(n, rest)) == Old.Wasm.valid.is_new(n, oes) : Bool}:
  +l = Bool.and(Bool.not(Sd.Name.is_eq(n, n2)), Vd.Wasm.valid.is_new(n, rest))
  %eo : {l == Old.Wasm.valid.is_new(n, _) : Bool}
  %Equal.sym(List<&2, Word(8n)>, Old.Wasm.export.name(oe), n2, ex_name(n2, x, oe, eoe)) :
    {l == Bool.and(Bool.not(Sd.Name.is_eq(n, _)), Old.Wasm.valid.is_new(n, ors)) : Bool}
  %ih : {l == Bool.and(Bool.not(Sd.Name.is_eq(n, n2)), _) : Bool}
  {==}

# the names after an export that down takes are the old ones
def new_sim(+n: List<&2, Word(8n)>, es: List<&2, Sx.Wasm.Export>, -oes: List<&2, Old.Wasm.Export>,
  e: {Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, es) == Some{oes} : Maybe<&2, List<&2, Old.Wasm.Export>>}
) -> {Vd.Wasm.valid.is_new(n, es) == Old.Wasm.valid.is_new(n, oes) : Bool}:
  match es:
    case Nil{}:
      %W.some_inj(List<&2, Old.Wasm.Export>, Nil{}, oes, e) : {Vd.Wasm.valid.is_new(n, Nil{}) == Old.Wasm.valid.is_new(n, _) : Bool}
      {==}
    case Con{Sx.Wasm.Export{+n2, +x}, +rest}:
      cons.inv(Old.Wasm.Export, {Vd.Wasm.valid.is_new(n, Con{Sx.Wasm.Export{n2, x}, rest}) == Old.Wasm.valid.is_new(n, oes) : Bool},
        Down.export(Sx.Wasm.Export{n2, x}), Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, rest), oes, e,
        +oe => eoe => +ors => er => eo => new.k(n, n2, x, rest, oes, oe, eoe, ors, eo, new_sim(n, rest, ors, er)))

# a function that exists, below the number of the old functions
def ext_func(+ofa: List<&2, Old.Wasm.Func>, +y: U32, e: {U32.is_lt(y, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa))) == True{} : Bool}) ->
  {Maybe.is_some(&2, U32, Vd.Wasm.at(U32, S.tis(ofa), y)) == True{} : Bool}:
  W.at_some(U32, S.tis(ofa), y,
    {(%Equal.sym(Nat, List.length(&2, U32, S.tis(ofa)), List.length(&2, Old.Wasm.Func, ofa), len_tis(ofa)) : W.Le(1n+U32.to_nat(y), _);
      W.lt_from_nat(y, List.length(&2, Old.Wasm.Func, ofa), e)) : W.Le(1n+U32.to_nat(y), List.length(&2, U32, S.tis(ofa)))})

def exps.mem(
  +C: Vd.Wasm.Ctx, +ms: List<&2, Sx.Wasm.Memtype>, emc: {Vd.Wasm.Ctx.mems(C) == ms : List<&2, Sx.Wasm.Memtype>},
  +L: U32, +n: List<&2, Word(8n)>, +y: U32, +rest: List<&2, Sx.Wasm.Export>, -oes: List<&2, Old.Wasm.Export>, -oe: Old.Wasm.Export,
  ez: {U32.is_zero(y) == True{} : Bool}, e1: {Old.Wasm.Export.memory{n} == oe : Old.Wasm.Export},
  +ors: List<&2, Old.Wasm.Export>, eo: {Con{oe, ors} == oes : List<&2, Old.Wasm.Export>},
  hv: {Old.Wasm.valid.exports(oes, L, S.has_mem(ms)) == True{} : Bool},
  ne: {Vd.Wasm.valid.is_new(n, rest) == Old.Wasm.valid.is_new(n, ors) : Bool},
  ih: {Old.Wasm.valid.exports(ors, L, S.has_mem(ms)) == True{} : Bool} -> {Vd.Wasm.valid.is_exports(rest, C) == True{} : Bool}
) -> {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.memory{y}}, rest}, C) == True{} : Bool}:
  +mem = S.has_mem(ms)
  +h2 = {(%Equal.sym(List<&2, Old.Wasm.Export>, Con{oe, ors}, oes, eo) : {Old.Wasm.valid.exports(_, L, mem) == True{} : Bool}; hv) :
    {Old.Wasm.valid.exports(Con{oe, ors}, L, mem) == True{} : Bool}}
  +a2 = Old.Wasm.valid.is_new(n, ors)
  +a3 = Old.Wasm.valid.exports(ors, L, mem)
  +h3 = {(%Equal.sym(Old.Wasm.Export, Old.Wasm.Export.memory{n}, oe, e1) : {Old.Wasm.valid.exports(Con{_, ors}, L, mem) == True{} : Bool}; h2) :
    {Bool.and(Bool.and(mem, a2), a3) == True{} : Bool}}
  +h12 = F.and.l(Bool.and(mem, a2), a3, h3)
  +ext = Vd.Wasm.valid.is_externidx(C, Sx.Wasm.Externidx.memory{y})
  +vn = Vd.Wasm.valid.is_new(n, rest)
  and_t(Bool.and(ext, vn), Vd.Wasm.valid.is_exports(rest, C),
    and_t(ext, vn,
      {(%Equal.sym(List<&2, Sx.Wasm.Memtype>, Vd.Wasm.Ctx.mems(C), ms, emc) :
        {Maybe.is_some(&2, Sx.Wasm.Addrtype, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, _, y))) == True{} : Bool};
        {(%Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, ms, y)), Some{Sx.Wasm.Addrtype.i32{}},
          S.mem_sim(ms, y, F.and.l(mem, a2, h12), ez)) : {Maybe.is_some(&2, Sx.Wasm.Addrtype, _) == True{} : Bool}; {==}) :
          {Maybe.is_some(&2, Sx.Wasm.Addrtype, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, ms, y))) == True{} : Bool}}) : {ext == True{} : Bool}},
      Equal.trans(Bool, vn, a2, True{}, ne, F.and.r(mem, a2, h12))),
    ih(F.and.r(Bool.and(mem, a2), a3, h3)))

def exps.func(
  +C: Vd.Wasm.Ctx, +ofa: List<&2, Old.Wasm.Func>, efc: {Vd.Wasm.Ctx.funcs(C) == S.tis(ofa) : List<&2, U32>}, +ms: List<&2, Sx.Wasm.Memtype>,
  +n: List<&2, Word(8n)>, +y: U32, +rest: List<&2, Sx.Wasm.Export>, -oes: List<&2, Old.Wasm.Export>, -oe: Old.Wasm.Export,
  e1: {Old.Wasm.Export.func{n, y} == oe : Old.Wasm.Export},
  +ors: List<&2, Old.Wasm.Export>, eo: {Con{oe, ors} == oes : List<&2, Old.Wasm.Export>},
  hv: {Old.Wasm.valid.exports(oes, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), S.has_mem(ms)) == True{} : Bool},
  ne: {Vd.Wasm.valid.is_new(n, rest) == Old.Wasm.valid.is_new(n, ors) : Bool},
  ih: {Old.Wasm.valid.exports(ors, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), S.has_mem(ms)) == True{} : Bool} ->
    {Vd.Wasm.valid.is_exports(rest, C) == True{} : Bool}
) -> {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.func{y}}, rest}, C) == True{} : Bool}:
  +mem = S.has_mem(ms)
  +L = U32.from_nat(List.length(&2, Old.Wasm.Func, ofa))
  +h2 = {(%Equal.sym(List<&2, Old.Wasm.Export>, Con{oe, ors}, oes, eo) : {Old.Wasm.valid.exports(_, L, mem) == True{} : Bool}; hv) :
    {Old.Wasm.valid.exports(Con{oe, ors}, L, mem) == True{} : Bool}}
  +a1 = U32.is_lt(y, L)
  +a2 = Old.Wasm.valid.is_new(n, ors)
  +a3 = Old.Wasm.valid.exports(ors, L, mem)
  +h3 = {(%Equal.sym(Old.Wasm.Export, Old.Wasm.Export.func{n, y}, oe, e1) : {Old.Wasm.valid.exports(Con{_, ors}, L, mem) == True{} : Bool}; h2) :
    {Bool.and(Bool.and(a1, a2), a3) == True{} : Bool}}
  +h12 = F.and.l(Bool.and(a1, a2), a3, h3)
  +ext = Vd.Wasm.valid.is_externidx(C, Sx.Wasm.Externidx.func{y})
  +vn = Vd.Wasm.valid.is_new(n, rest)
  and_t(Bool.and(ext, vn), Vd.Wasm.valid.is_exports(rest, C),
    and_t(ext, vn,
      {(%Equal.sym(List<&2, U32>, Vd.Wasm.Ctx.funcs(C), S.tis(ofa), efc) : {Maybe.is_some(&2, U32, Vd.Wasm.at(U32, _, y)) == True{} : Bool};
        ext_func(ofa, y, F.and.l(a1, a2, h12))) : {ext == True{} : Bool}},
      Equal.trans(Bool, vn, a2, True{}, ne, F.and.r(a1, a2, h12))),
    ih(F.and.r(Bool.and(a1, a2), a3, h3)))

def exps.k(
  +C: Vd.Wasm.Ctx, +ofa: List<&2, Old.Wasm.Func>, +efc: {Vd.Wasm.Ctx.funcs(C) == S.tis(ofa) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +emc: {Vd.Wasm.Ctx.mems(C) == ms : List<&2, Sx.Wasm.Memtype>},
  +n: List<&2, Word(8n)>, x: Sx.Wasm.Externidx, +rest: List<&2, Sx.Wasm.Export>, -oes: List<&2, Old.Wasm.Export>, -oe: Old.Wasm.Export,
  eoe: {Down.export(Sx.Wasm.Export{n, x}) == Some{oe} : Maybe<&2, Old.Wasm.Export>},
  +ors: List<&2, Old.Wasm.Export>, eo: {Con{oe, ors} == oes : List<&2, Old.Wasm.Export>},
  hv: {Old.Wasm.valid.exports(oes, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), S.has_mem(ms)) == True{} : Bool},
  ne: {Vd.Wasm.valid.is_new(n, rest) == Old.Wasm.valid.is_new(n, ors) : Bool},
  ih: {Old.Wasm.valid.exports(ors, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), S.has_mem(ms)) == True{} : Bool} ->
    {Vd.Wasm.valid.is_exports(rest, C) == True{} : Bool}
) -> {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, x}, rest}, C) == True{} : Bool}:
  match x:
    case Sx.Wasm.Externidx.func{+y}:
      exps.func(C, ofa, efc, ms, n, y, rest, oes, oe, W.some_inj(Old.Wasm.Export, Old.Wasm.Export.func{n, y}, oe, eoe), ors, eo, hv, ne, ih)
    case Sx.Wasm.Externidx.memory{+y}:
      keep.inv(Old.Wasm.Export, {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.memory{y}}, rest}, C) == True{} : Bool},
        U32.is_zero(y), Old.Wasm.Export.memory{n}, oe, eoe,
        ez => e1 => exps.mem(C, ms, emc, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), n, y, rest, oes, oe, ez, e1, ors, eo, hv, ne, ih))
    case Sx.Wasm.Externidx.table{y}:
      W.none_some(Old.Wasm.Export, {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.table{y}}, rest}, C) == True{} : Bool}, oe, eoe)
    case Sx.Wasm.Externidx.global{y}:
      W.none_some(Old.Wasm.Export, {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.global{y}}, rest}, C) == True{} : Bool}, oe, eoe)
    case Sx.Wasm.Externidx.tag{y}:
      W.none_some(Old.Wasm.Export, {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, Sx.Wasm.Externidx.tag{y}}, rest}, C) == True{} : Bool}, oe, eoe)

# the exports that down takes, and that the old validator accepts
def exps(
  es: List<&2, Sx.Wasm.Export>, +C: Vd.Wasm.Ctx, +ofa: List<&2, Old.Wasm.Func>, +efc: {Vd.Wasm.Ctx.funcs(C) == S.tis(ofa) : List<&2, U32>},
  +ms: List<&2, Sx.Wasm.Memtype>, +emc: {Vd.Wasm.Ctx.mems(C) == ms : List<&2, Sx.Wasm.Memtype>}, -oes: List<&2, Old.Wasm.Export>,
  ed: {Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, es) == Some{oes} : Maybe<&2, List<&2, Old.Wasm.Export>>},
  hv: {Old.Wasm.valid.exports(oes, U32.from_nat(List.length(&2, Old.Wasm.Func, ofa)), S.has_mem(ms)) == True{} : Bool}
) -> {Vd.Wasm.valid.is_exports(es, C) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Export{+n, +x}, +rest}:
      cons.inv(Old.Wasm.Export, {Vd.Wasm.valid.is_exports(Con{Sx.Wasm.Export{n, x}, rest}, C) == True{} : Bool},
        Down.export(Sx.Wasm.Export{n, x}), Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, rest), oes, ed,
        +oe => eoe => +ors => +er => eo => exps.k(C, ofa, efc, ms, emc, n, x, rest, oes, oe, eoe, ors, eo, hv, new_sim(n, rest, ors, er),
          hh => exps(rest, C, ofa, efc, ms, emc, ors, er, hh)))

# Types and memories
# ------------------

# the function types of old types are valid
def types_fts(ots: List<&2, Old.Wasm.Type>, +i: U32) -> {Vd.Wasm.valid.is_types(S.fts(ots), i) == True{} : Bool}:
  match ots:
    case Nil{}:
      {==}
    case Con{Old.Wasm.Type{+p, +q}, +rest}:
      +n = U32.inc(i)
      +a = Vd.Wasm.valid.is_vals_ok(n, S.i32s(p))
      +b = Vd.Wasm.valid.is_vals_ok(n, S.i32s(q))
      and_t(Bool.and(a, b), Vd.Wasm.valid.is_types(S.fts(rest), n), and_t(a, b, vals_rep(n, p), vals_rep(n, q)), types_fts(rest, n))

def mem.lim(
  +min: Word(64n), w: Maybe<&2, Word(32n)>, ew: {Dc.Wasm.word.fit(32n, 64n, min) == w : Maybe<&2, Word(32n)>}, -mem: Maybe<&2, Old.Wasm.Limits>,
  e: {Down.limits(w) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}, hv: {Old.Wasm.valid.memory(mem) == True{} : Bool}
) -> {Vd.Wasm.valid.is_mems([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}]) == True{} : Bool}:
  match w:
    case Some{+v}:
      +l = {Some{Old.Wasm.Limits{U32{v}}} : Maybe<&2, Old.Wasm.Limits>}
      +hv2 = {(%Equal.sym(Maybe<&2, Old.Wasm.Limits>, l, mem, W.some_inj(Maybe<&2, Old.Wasm.Limits>, l, mem, e)) :
        {Old.Wasm.valid.memory(_) == True{} : Bool}; hv) : {U32.is_le(U32{v}, 65536) == True{} : Bool}}
      and_t(Vd.Wasm.valid.is_le64(min, Vd.Wasm.valid.bit(64n, 16n)), True{}, W.min_ok(min, v, ew, hv2), {==})
    case None{}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Vd.Wasm.valid.is_mems([Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}]) == True{} : Bool}, mem, e)

def flag.lim(
  w: Maybe<&2, Word(32n)>, -mem: Maybe<&2, Old.Wasm.Limits>, e: {Down.limits(w) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}
) -> {Maybe.is_some(&2, Old.Wasm.Limits, mem) == True{} : Bool}:
  match w:
    case Some{v}:
      %W.some_inj(Maybe<&2, Old.Wasm.Limits>, Some{Old.Wasm.Limits{U32{v}}}, mem, e) : {Maybe.is_some(&2, Old.Wasm.Limits, _) == True{} : Bool}
      {==}
    case None{}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Maybe.is_some(&2, Old.Wasm.Limits, mem) == True{} : Bool}, mem, e)

# the memories that down takes, and that the old validator accepts
def mems_ok(ms: List<&2, Sx.Wasm.Memtype>, -mem: Maybe<&2, Old.Wasm.Limits>, e: {Down.memory(ms) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>},
  hv: {Old.Wasm.valid.memory(mem) == True{} : Bool}) -> {Vd.Wasm.valid.is_mems(ms) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{+min, None{}}}, Nil{}}:
      mem.lim(min, Dc.Wasm.word.fit(32n, 64n, min), {==}, mem, e, hv)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Con{r, rs}}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Vd.Wasm.valid.is_mems(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Con{r, rs}}) ==
        True{} : Bool}, mem, e)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}, rest}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Vd.Wasm.valid.is_mems(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}, rest}) ==
        True{} : Bool}, mem, e)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}, rest}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Vd.Wasm.valid.is_mems(Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}, rest}) == True{} : Bool}, mem, e)

# the old module has a memory when the first memory has 32-bit addresses
def mem_flag(ms: List<&2, Sx.Wasm.Memtype>, -mem: Maybe<&2, Old.Wasm.Limits>, e: {Down.memory(ms) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>}) ->
  {Maybe.is_some(&2, Old.Wasm.Limits, mem) == S.has_mem(ms) : Bool}:
  match ms:
    case Nil{}:
      %W.some_inj(Maybe<&2, Old.Wasm.Limits>, None{}, mem, e) : {Maybe.is_some(&2, Old.Wasm.Limits, _) == False{} : Bool}
      {==}
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{+min, None{}}}, Nil{}}:
      flag.lim(Dc.Wasm.word.fit(32n, 64n, min), mem, e)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Con{r, rs}}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Maybe.is_some(&2, Old.Wasm.Limits, mem) == True{} : Bool}, mem, e)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, Some{mx}}}, rest}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Maybe.is_some(&2, Old.Wasm.Limits, mem) == True{} : Bool}, mem, e)
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}, rest}:
      W.none_some(Maybe<&2, Old.Wasm.Limits>, {Maybe.is_some(&2, Old.Wasm.Limits, mem) == False{} : Bool}, mem, e)

def data.good(
  +C: Vd.Wasm.Ctx, +ms: List<&2, Sx.Wasm.Memtype>, emc: {Vd.Wasm.Ctx.mems(C) == ms : List<&2, Sx.Wasm.Memtype>}, +x: U32, +n: U32,
  +bs: List<&2, Word(8n)>, -seg: Maybe<&2, Old.Wasm.Segment>, ez: {U32.is_zero(x) == True{} : Bool},
  e1: {Some{Old.Wasm.Segment{n, bs}} == seg : Maybe<&2, Old.Wasm.Segment>}, hv: {Old.Wasm.valid.data(seg, S.has_mem(ms)) == True{} : Bool}
) -> {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}]}}, Nil{}}, C) == True{} : Bool}:
  +off = {[Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}] : List<&2, Sx.Wasm.Instr>}
  +hm = {(%Equal.sym(Maybe<&2, Old.Wasm.Segment>, Some{Old.Wasm.Segment{n, bs}}, seg, e1) : {Old.Wasm.valid.data(_, S.has_mem(ms)) == True{} : Bool}; hv) :
    {S.has_mem(ms) == True{} : Bool}}
  and_t(Vd.Wasm.valid.is_data.of(C, Vd.Wasm.valid.mem(C, x), off), True{},
    {(%Equal.sym(List<&2, Sx.Wasm.Memtype>, Vd.Wasm.Ctx.mems(C), ms, emc) :
      {Vd.Wasm.valid.is_data.of(C, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, _, x)), off) == True{} : Bool};
      {(%Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, ms, x)), Some{Sx.Wasm.Addrtype.i32{}}, S.mem_sim(ms, x, hm, ez)) :
        {Vd.Wasm.valid.is_data.of(C, _, off) == True{} : Bool}; {==}) :
        {Vd.Wasm.valid.is_data.of(C, Vd.Wasm.valid.mem.of(Vd.Wasm.at(Sx.Wasm.Memtype, ms, x)), off) == True{} : Bool}}) :
      {Vd.Wasm.valid.is_data.of(C, Vd.Wasm.valid.mem(C, x), off) == True{} : Bool}}, {==})

# the data segments that down takes, and that the old validator accepts
def datas_ok(
  ds: List<&2, Sx.Wasm.Data>, +C: Vd.Wasm.Ctx, +ms: List<&2, Sx.Wasm.Memtype>, +emc: {Vd.Wasm.Ctx.mems(C) == ms : List<&2, Sx.Wasm.Memtype>},
  -seg: Maybe<&2, Old.Wasm.Segment>, e: {Down.data(ds) == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>},
  hv: {Old.Wasm.valid.data(seg, S.has_mem(ms)) == True{} : Bool}
) -> {Vd.Wasm.valid.is_datas(ds, C) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Data{+bs, mode}, +rest}:
      match mode:
        case Sx.Wasm.Mode.passive{}:
          W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.passive{}}, rest}, C) == True{} : Bool}, seg, e)
        case Sx.Wasm.Mode.declarative{}:
          W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.declarative{}}, rest}, C) == True{} : Bool}, seg, e)
        case Sx.Wasm.Mode.active{+x, off}:
          match off:
            case Nil{}:
              W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Nil{}}}, rest}, C) == True{} : Bool}, seg, e)
            case Con{i, offr}:
              match i:
                case Sx.Wasm.Instr.const{v}:
                  match v:
                    case Sx.Wasm.Value.i32{+n}:
                      match offr rest:
                        case Nil{} Nil{}:
                          keep.inv(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}]}}, Nil{}}, C) == True{} : Bool}, U32.is_zero(x), Some{Old.Wasm.Segment{n, bs}}, seg, e,
                            ez => e1 => data.good(C, ms, emc, x, n, bs, seg, ez, e1, hv))
                        case Nil{} Con{r, rs}:
                          W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}]}}, Con{r, rs}}, C) == True{} : Bool}, seg, e)
                        case Con{o1, o2} _:
                          W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}, Con{o1, o2}}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.i64{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.f32{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f32{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.f64{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.f64{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.v128{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.v128{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.null{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.null{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.func{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.func{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.exn{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.exn{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                    case Sx.Wasm.Value.extern{q}:
                      W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.const{Sx.Wasm.Value.extern{q}}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.unop{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.unop{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.binop{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.binop{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.eqz{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.eqz{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.relop{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.relop{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.cvtop{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.cvtop{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.vec{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vec{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.ref_null{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_null{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.ref_is_null{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_is_null{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.ref_as_non_null{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_as_non_null{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.ref_func{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.ref_func{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.nop{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.nop{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.unreachable{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.unreachable{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.drop{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.drop{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.select{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.select{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.local_get{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_get{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.local_set{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_set{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.local_tee{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.local_tee{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.global_get{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.global_get{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.global_set{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.global_set{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_get{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_get{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_set{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_set{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_size{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_size{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_grow{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_grow{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_fill{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_fill{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_copy{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_copy{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.table_init{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.table_init{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.elem_drop{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.elem_drop{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.load{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.load{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.store{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.store{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.vload{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vload{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.vload_lane{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vload_lane{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.vstore{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vstore{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.vstore_lane{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.vstore_lane{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.memory_size{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_size{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.memory_grow{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_grow{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.memory_fill{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_fill{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.memory_copy{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_copy{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.memory_init{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.memory_init{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.data_drop{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.data_drop{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.block{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.block{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.loop{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.loop{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.if{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.if{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.try_table{a, b, c}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.try_table{a, b, c}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.br{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.br_if{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_if{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.br_table{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_table{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.br_on_null{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_on_null{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.br_on_non_null{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.br_on_non_null{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.return{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.call{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.call_ref{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call_ref{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.call_indirect{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.call_indirect{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.return_call{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.return_call_ref{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call_ref{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.return_call_indirect{a, b}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.return_call_indirect{a, b}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.throw{a}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.throw{a}, offr}}}, rest}, C) == True{} : Bool}, seg, e)
                case Sx.Wasm.Instr.throw_ref{}:
                  W.none_some(Maybe<&2, Old.Wasm.Segment>, {Vd.Wasm.valid.is_datas(Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{x, Con{Sx.Wasm.Instr.throw_ref{}, offr}}}, rest}, C) == True{} : Bool}, seg, e)

# Modules
# -------

def modof(
  -G: Type, mts: Maybe<&2, List<&2, Old.Wasm.Type>>, mfs: Maybe<&2, List<&2, Old.Wasm.Func>>, mm: Maybe<&2, Maybe<&2, Old.Wasm.Limits>>,
  mes: Maybe<&2, List<&2, Old.Wasm.Export>>, mseg: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>, -o: Old.Wasm.Module,
  e: {Down.module.of(mts, mfs, mm, mes, mseg) == Some{o} : Maybe<&2, Old.Wasm.Module>},
  k: @ots:List<&2, Old.Wasm.Type> -> {mts == Some{ots} : Maybe<&2, List<&2, Old.Wasm.Type>>} ->
    @ofs:List<&2, Old.Wasm.Func> -> {mfs == Some{ofs} : Maybe<&2, List<&2, Old.Wasm.Func>>} ->
    @mem:Maybe<&2, Old.Wasm.Limits> -> {mm == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>} ->
    @oes:List<&2, Old.Wasm.Export> -> {mes == Some{oes} : Maybe<&2, List<&2, Old.Wasm.Export>>} ->
    @seg:Maybe<&2, Old.Wasm.Segment> -> {mseg == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>} ->
    {Old.Wasm.Module{ots, ofs, mem, oes, seg} == o : Old.Wasm.Module} -> G
) -> G:
  match mts mfs mm mes mseg:
    case Some{+ts} Some{+fs} Some{+mem} Some{+es} Some{+seg}:
      k(ts, {==}, fs, {==}, mem, {==}, es, {==}, seg, {==}, W.some_inj(Old.Wasm.Module, Old.Wasm.Module{ts, fs, mem, es, seg}, o, e))
    case None{} _ _ _ _:
      W.none_some(Old.Wasm.Module, G, o, e)
    case Some{ts} None{} _ _ _:
      W.none_some(Old.Wasm.Module, G, o, e)
    case Some{ts} Some{fs} None{} _ _:
      W.none_some(Old.Wasm.Module, G, o, e)
    case Some{ts} Some{fs} Some{mem} None{} _:
      W.none_some(Old.Wasm.Module, G, o, e)
    case Some{ts} Some{fs} Some{mem} Some{es} None{}:
      W.none_some(Old.Wasm.Module, G, o, e)

def mod.fin(
  +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +ms: List<&2, Sx.Wasm.Memtype>, +ds: List<&2, Sx.Wasm.Data>, +es: List<&2, Sx.Wasm.Export>,
  +ots: List<&2, Old.Wasm.Type>, +e1: {Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, ts) == Some{ots} : Maybe<&2, List<&2, Old.Wasm.Type>>},
  +ofs: List<&2, Old.Wasm.Func>, +e2: {Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, fs) == Some{ofs} : Maybe<&2, List<&2, Old.Wasm.Func>>},
  +mem: Maybe<&2, Old.Wasm.Limits>, +em: {Down.memory(ms) == Some{mem} : Maybe<&2, Maybe<&2, Old.Wasm.Limits>>},
  +oes: List<&2, Old.Wasm.Export>, ex: {Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, es) == Some{oes} : Maybe<&2, List<&2, Old.Wasm.Export>>},
  +seg: Maybe<&2, Old.Wasm.Segment>, ed: {Down.data(ds) == Some{seg} : Maybe<&2, Maybe<&2, Old.Wasm.Segment>>},
  hv: {Old.Wasm.valid.module(Old.Wasm.Module{ots, ofs, mem, oes, seg}) == True{} : Bool}
) -> {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}) == True{} : Bool}:
  +L = U32.from_nat(List.length(&2, Old.Wasm.Func, ofs))
  +hm = S.has_mem(ms)
  +b1 = Old.Wasm.valid.memory(mem)
  +b2 = Old.Wasm.valid.funcs(ots, ofs, hm, ofs)
  +b3 = Old.Wasm.valid.exports(oes, L, hm)
  +b4 = Old.Wasm.valid.data(seg, hm)
  +h = {(%mem_flag(ms, mem, em) : {Bool.and(Bool.and(Bool.and(b1, Old.Wasm.valid.funcs(ots, ofs, _, ofs)), Old.Wasm.valid.exports(oes, L, _)),
    Old.Wasm.valid.data(seg, _)) == True{} : Bool}; hv) : {Bool.and(Bool.and(Bool.and(b1, b2), b3), b4) == True{} : Bool}}
  +h123 = F.and.l(Bool.and(Bool.and(b1, b2), b3), b4, h)
  +h12 = F.and.l(Bool.and(b1, b2), b3, h123)
  +can = Vd.Wasm.valid.canon(ts, ts, [], 0)
  +dn = Vd.Wasm.valid.count(Sx.Wasm.Data, ds)
  +refs = Vd.Wasm.valid.refs.globals(Nil{}, Vd.Wasm.valid.refs.tables(Nil{}, Vd.Wasm.valid.refs.elems(Nil{}, Vd.Wasm.valid.refs.exports(es))))
  +c = MCX(ts, can, Vd.Wasm.valid.funcs(fs), ms, dn, refs, [], [])
  +t1 = Vd.Wasm.valid.is_types(ts, 0)
  +a1 = Bool.and(t1, True{})
  +a2 = Bool.and(a1, True{})
  +a3 = Bool.and(a2, Vd.Wasm.valid.is_mems(ms))
  +a4 = Bool.and(a3, True{})
  +a5 = Bool.and(a4, Vd.Wasm.valid.is_funcs(fs, c))
  +a6 = Bool.and(a5, Vd.Wasm.valid.is_datas(ds, c))
  +a7 = Bool.and(a6, True{})
  +a8 = Bool.and(a7, True{})
  +pt = {(%Equal.sym(List<&2, Sx.Wasm.Functype>, ts, S.fts(ots), each_fts(ts, ots, e1)) : {Vd.Wasm.valid.is_types(_, 0) == True{} : Bool};
    types_fts(ots, 0)) : {t1 == True{} : Bool}}
  +pm = mems_ok(ms, mem, em, F.and.l(b1, b2, h12))
  +pf = fns(fs, ts, ots, each_fts(ts, ots, e1), Vd.Wasm.valid.funcs(fs), ofs, each_tis(fs, ofs, e2), ms, can, dn, refs, [], [], ofs, e2,
    F.and.r(b1, b2, h12))
  +pd = datas_ok(ds, c, ms, {==}, seg, ed, F.and.r(Bool.and(Bool.and(b1, b2), b3), b4, h))
  +px = exps(es, c, ofs, each_tis(fs, ofs, e2), ms, {==}, oes, ex, F.and.r(Bool.and(b1, b2), b3, h123))
  and_t(a8, Vd.Wasm.valid.is_exports(es, c),
    and_t(a7, True{}, and_t(a6, True{}, and_t(a5, Vd.Wasm.valid.is_datas(ds, c), and_t(a4, Vd.Wasm.valid.is_funcs(fs, c),
      and_t(a3, True{}, and_t(a2, Vd.Wasm.valid.is_mems(ms), and_t(a1, True{}, and_t(t1, True{}, pt, {==}), {==}), pm), {==}), pf), pd), {==}), {==}),
    px)

def mod.main(
  +ts: List<&2, Sx.Wasm.Functype>, +fs: List<&2, Sx.Wasm.Func>, +ms: List<&2, Sx.Wasm.Memtype>, +ds: List<&2, Sx.Wasm.Data>, +es: List<&2, Sx.Wasm.Export>,
  -o: Old.Wasm.Module, hd: {Down.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}) == Some{o} : Maybe<&2, Old.Wasm.Module>},
  hv: {Old.Wasm.valid.module(o) == True{} : Bool}
) -> {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}) == True{} : Bool}:
  modof({Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}) == True{} : Bool},
    Down.each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~Down.functype, ts), Down.each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~Down.func, fs), Down.memory(ms),
    Down.each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~Down.export, es), Down.data(ds), o, hd,
    +ots => e1 => +ofs => e2 => +mem => em => +oes => ex => +seg => ed => eo => mod.fin(ts, fs, ms, ds, es, ots, e1, ofs, e2, mem, em, oes, ex, seg, ed,
      {(%Equal.sym(Old.Wasm.Module, Old.Wasm.Module{ots, ofs, mem, oes, seg}, o, eo) : {Old.Wasm.valid.module(_) == True{} : Bool}; hv) :
        {Old.Wasm.valid.module(Old.Wasm.Module{ots, ofs, mem, oes, seg}) == True{} : Bool}}))

# (V): a module that down takes to the old model, and that the old validator
# accepts, the validator accepts
def valid_module(n: Sx.Wasm.Module, -o: Old.Wasm.Module, hd: {Down.module(n) == Some{o} : Maybe<&2, Old.Wasm.Module>},
  hv: {Old.Wasm.valid.module(o) == True{} : Bool}) -> {Vd.Wasm.valid.module(n) == True{} : Bool}:
  match n:
    case Sx.Wasm.Module{+ts, +fs, tb, +ms, gl, tg, el, +ds, st, +es}:
      match tb gl tg el st:
        case Nil{} Nil{} Nil{} Nil{} None{}:
          mod.main(ts, fs, ms, ds, es, o, hd, hv)
        case Con{a, b} _ _ _ _:
          W.none_some(Old.Wasm.Module, {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Con{a, b}, ms, gl, tg, el, ds, st, es}) == True{} : Bool}, o, hd)
        case Nil{} Con{a, b} _ _ _:
          W.none_some(Old.Wasm.Module, {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Con{a, b}, tg, el, ds, st, es}) == True{} : Bool}, o, hd)
        case Nil{} Nil{} Con{a, b} _ _:
          W.none_some(Old.Wasm.Module, {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Con{a, b}, el, ds, st, es}) == True{} : Bool}, o, hd)
        case Nil{} Nil{} Nil{} Con{a, b} _:
          W.none_some(Old.Wasm.Module, {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Con{a, b}, ds, st, es}) == True{} : Bool}, o, hd)
        case Nil{} Nil{} Nil{} Nil{} Some{x}:
          W.none_some(Old.Wasm.Module, {Vd.Wasm.valid.module(Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, Some{x}, es}) == True{} : Bool}, o, hd)
