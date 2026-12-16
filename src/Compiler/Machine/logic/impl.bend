# compiler: layer B1, the proofs of logic/spec.bend
# =================================================
#
# One def per law of logic/spec.bend.
# The route: exec.more by induction on the fuel, then on the statement
# (as definitions.bend's mono at 4ebef88); tot.of_wp and wp.of_tot by
# induction on the statement, with exec.more to join the fuels of a
# sequence's parts; tot.while by induction on the measure; the accessor laws
# by matching the state.

import Base
import ../../../Shared/shared.bend as Sd
import ../shared.bend as K
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ./spec.bend as Lg

# Kit
# ---

# the run ends: anything but out of fuel
def lg.Ends(o: Cr.Cir.Out) -> Data:
  match o:
    case Cr.Cir.Out.next{_}:
      Unit
    case Cr.Cir.Out.br{_, _}:
      Unit
    case Cr.Cir.Out.halt{_, _}:
      Unit
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Unit
    case Cr.Cir.Out.not_done{}:
      Empty

def lg.ends.of(o: Cr.Cir.Out, +d: {Lg.Out.done(o) == True{} : Bool}) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      K.bool.ff(Empty, d)

# a < b <= c gives a < c
def lg.lt_le(a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      K.bool.ff({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_lt(1n+p, c) == True{} : Bool}, h1)
    case 0n 1n+q 0n:
      K.bool.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+q 1n+r:
      {==}
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      lg.lt_le(p, q, r, h1, h2)

# b <= b
def lg.le_refl(+b: Nat) -> {Nat.is_le(b, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      lg.le_refl(p)

# a weaker post for an outcome
def lg.ok.wk(o: Cr.Cir.Out, +lim: Nat, +b: Nat, +b2: Nat, -Q: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type, +hb: {Nat.is_le(b, b2) == True{} : Bool},
  hq: @x: Cr.Cir.State -> Q(x) -> Q2(x), hh: @k: U32 -> @x: Cr.Cir.State -> H(k, x) -> H2(k, x),
  ok: Lg.Ok(o, lim, b, Q, H)) -> Lg.Ok(o, lim, b2, Q2, H2):
  match o:
    case Cr.Cir.Out.next{st}:
      hq(st, ok)
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{s, st}:
      hh(s, st, ok)
    case Cr.Cir.Out.out_of_memory{}:
      lg.lt_le(lim, b, b2, ok, hb)
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

# a + b = b + a
def lg.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), lg.add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

# a good outcome ended (and the outcome back)
def lg.ok.done(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(o, lim, b, Q, H)) -> {Lg.Out.done(o) == True{} : Bool} & Lg.Ok(o, lim, b, Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      ({==}, ok)
    case Cr.Cir.Out.br{_, _}:
      match ok:
    case Cr.Cir.Out.halt{_, _}:
      ({==}, ok)
    case Cr.Cir.Out.out_of_memory{}:
      ({==}, ok)
    case Cr.Cir.Out.trap{}:
      match ok:
    case Cr.Cir.Out.not_done{}:
      match ok:

# a sequence's run, at any fuel
def lg.exec.seq.go(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st) ==
    Cr.Cir.exec.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, c, t)) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the limit's bytes, from the fixed parts
def lg.limf(x: Lg.St.Fixed) -> Nat:
  match x:
    case Lg.St.Fixed{limit, _, _, _}:
      N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536)))

def lg.lim.fixed(st: Cr.Cir.State) -> {Lg.Lim(st) == lg.limf(Lg.St.fixed(st)) : Nat}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

# two states with the same fixed parts have the same limit
def lg.lim.eq(+x: Cr.Cir.State, +st: Cr.Cir.State, +e: {Lg.St.fixed(x) == Lg.St.fixed(st) : Lg.St.Fixed}) -> {Lg.Lim(x) == Lg.Lim(st) : Nat}:
  Equal.trans(Nat, Lg.Lim(x), lg.limf(Lg.St.fixed(st)), Lg.Lim(st),
    Equal.trans(Nat, Lg.Lim(x), lg.limf(Lg.St.fixed(x)), lg.limf(Lg.St.fixed(st)), lg.lim.fixed(x),
      Equal.cong(Lg.St.Fixed, Nat, y => lg.limf(y), Lg.St.fixed(x), Lg.St.fixed(st), e)),
    Equal.sym(Nat, Lg.Lim(st), lg.limf(Lg.St.fixed(st)), lg.lim.fixed(st)))

# More fuel
# ---------
#
# A run that ends with the fuel f ends the same with any fuel g >= f (mono),
# by induction on f, then on the statement.

def lg.ends.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, d: lg.Ends(Cr.Cir.exec.then(o, k))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{st}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{s, st}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.no_br(o: Cr.Cir.Out, d: lg.Ends(Cr.Cir.exec.no_br(o))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.exit_block(o: Cr.Cir.Out, d: lg.Ends(Cr.Cir.exec.exit_block(o))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.arm_after(o: Cr.Cir.Out, -rem: Nat, d: lg.Ends(Cr.Cir.exec.arm.after(o, rem))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.arm(o: Cr.Cir.Out, -rem: Nat, -k: Cr.Cir.State -> Cr.Cir.Out, d: lg.Ends(Cr.Cir.exec.arm(o, rem, k))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.switch_end(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, d: lg.Ends(Cr.Cir.exec.switch_end(o, k))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

def lg.ends.call_done(o: Cr.Cir.Out, -ret: List<&2, Cr.Cir.Expr>, -oom: List<&2, U32>, -cr: List<&2, U32>,
  -dsts: List<&2, Nat>, -oz: Bool, d: lg.Ends(Cr.Cir.exec.call.done(o, ret, oom, cr, dsts, oz))) -> lg.Ends(o):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

# the rest of a seq, after the same outcome o
def lg.mono.then(o: Cr.Cir.Out, -f: Nat, -g: Nat, -funcs: List<&2, Cr.Cir.Func>, -in_func: Bool, -b: Cr.Cir.Stmt,
  d: lg.Ends(Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(f, funcs, in_func, b, t))),
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, b, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, b, t) == Cr.Cir.exec.go(g, funcs, in_func, b, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(f, funcs, in_func, b, t)) ==
    Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(g, funcs, in_func, b, t)) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{st}:
      ih(st, d)
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{s, st}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def lg.mono.seq(+f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, -b: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +d: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t))),
  ha: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, a, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, a, st) == Cr.Cir.exec.go(g, funcs, in_func, a, st) : Cr.Cir.Out},
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, b, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, b, t) == Cr.Cir.exec.go(g, funcs, in_func, b, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t)) ==
    Cr.Cir.exec.then(Cr.Cir.exec.go(g, funcs, in_func, a, st), t => Cr.Cir.exec.go(g, funcs, in_func, b, t)) : Cr.Cir.Out}:
  +e = ha(lg.ends.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t), d))
  %e : {Cr.Cir.exec.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), t => Cr.Cir.exec.go(f, funcs, in_func, b, t)) ==
    Cr.Cir.exec.then(_, t => Cr.Cir.exec.go(g, funcs, in_func, b, t)) : Cr.Cir.Out}
  lg.mono.then(Cr.Cir.exec.go(f, funcs, in_func, a, st), f, g, funcs, in_func, b, d, ih)

def lg.mono.if.of(z: Bool, -f: Nat, -g: Nat, -funcs: List<&2, Cr.Cir.Func>, -in_func: Bool, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st))),
  ht: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, t, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, t, st) == Cr.Cir.exec.go(g, funcs, in_func, t, st) : Cr.Cir.Out},
  he: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, e, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, e, st) == Cr.Cir.exec.go(g, funcs, in_func, e, st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)) ==
    Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(g, funcs, in_func, t, st), u => Cr.Cir.exec.go(g, funcs, in_func, e, st)) : Cr.Cir.Out}:
  match z:
    case False{}:
      ht(d)
    case True{}:
      he(d)

def lg.mono.if(c: Maybe<&2, U32>, +f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.no_br(Cr.Cir.exec.if(c, u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)))),
  ht: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, t, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, t, st) == Cr.Cir.exec.go(g, funcs, in_func, t, st) : Cr.Cir.Out},
  he: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, e, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, e, st) == Cr.Cir.exec.go(g, funcs, in_func, e, st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.no_br(Cr.Cir.exec.if(c, u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st))) ==
    Cr.Cir.exec.no_br(Cr.Cir.exec.if(c, u => Cr.Cir.exec.go(g, funcs, in_func, t, st), u => Cr.Cir.exec.go(g, funcs, in_func, e, st))) : Cr.Cir.Out}:
  match c:
    case Some{+x}:
      +d2 = lg.ends.no_br(Cr.Cir.exec.if.of(U32.is_zero(x), u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)), d)
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, o => Cr.Cir.exec.no_br(o),
        Cr.Cir.exec.if.of(U32.is_zero(x), u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)),
        Cr.Cir.exec.if.of(U32.is_zero(x), u => Cr.Cir.exec.go(g, funcs, in_func, t, st), u => Cr.Cir.exec.go(g, funcs, in_func, e, st)),
        lg.mono.if.of(U32.is_zero(x), f, g, funcs, in_func, t, e, st, d2, ht, he))
    case None{}:
      {==}

def lg.mono.arm.of(o: Cr.Cir.Out, +f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +body: Cr.Cir.Stmt, +rem: Nat,
  d: lg.Ends(Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t))),
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, body, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, body, t) == Cr.Cir.exec.go(g, funcs, in_func, body, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t)) ==
    Cr.Cir.exec.arm(o, rem, t => Cr.Cir.exec.go(g, funcs, in_func, body, t)) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{+st}:
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem),
        Cr.Cir.exec.go(f, funcs, in_func, body, st), Cr.Cir.exec.go(g, funcs, in_func, body, st),
        ih(st, lg.ends.arm_after(Cr.Cir.exec.go(f, funcs, in_func, body, st), rem, d)))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def lg.mono.arm(+f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +inner: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +rem: Nat, +st: Cr.Cir.State,
  +d: lg.Ends(Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t))),
  hi: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, inner, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, inner, st) == Cr.Cir.exec.go(g, funcs, in_func, inner, st) : Cr.Cir.Out},
  hb: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, body, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, body, t) == Cr.Cir.exec.go(g, funcs, in_func, body, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t)) ==
    Cr.Cir.exec.arm(Cr.Cir.exec.go(g, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(g, funcs, in_func, body, t)) : Cr.Cir.Out}:
  +e = hi(lg.ends.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t), d))
  %e : {Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t)) ==
    Cr.Cir.exec.arm(_, rem, t => Cr.Cir.exec.go(g, funcs, in_func, body, t)) : Cr.Cir.Out}
  lg.mono.arm.of(Cr.Cir.exec.go(f, funcs, in_func, inner, st), f, g, funcs, in_func, body, rem, d, hb)

def lg.mono.sw.of(o: Cr.Cir.Out, +f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +other: Cr.Cir.Stmt,
  d: lg.Ends(Cr.Cir.exec.switch_end(o, t => Cr.Cir.exec.go(f, funcs, in_func, other, t))),
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, other, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, other, t) == Cr.Cir.exec.go(g, funcs, in_func, other, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.switch_end(o, t => Cr.Cir.exec.go(f, funcs, in_func, other, t)) ==
    Cr.Cir.exec.switch_end(o, t => Cr.Cir.exec.go(g, funcs, in_func, other, t)) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{+st}:
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.exit_block(z),
        Cr.Cir.exec.go(f, funcs, in_func, other, st), Cr.Cir.exec.go(g, funcs, in_func, other, st),
        ih(st, lg.ends.exit_block(Cr.Cir.exec.go(f, funcs, in_func, other, st), d)))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def lg.mono.sw(+f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +d: lg.Ends(Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t))),
  hi: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, inner, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, inner, st) == Cr.Cir.exec.go(g, funcs, in_func, inner, st) : Cr.Cir.Out},
  ho: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, other, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, other, t) == Cr.Cir.exec.go(g, funcs, in_func, other, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)) ==
    Cr.Cir.exec.switch_end(Cr.Cir.exec.go(g, funcs, in_func, inner, st), t => Cr.Cir.exec.go(g, funcs, in_func, other, t)) : Cr.Cir.Out}:
  +e = hi(lg.ends.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t), d))
  %e : {Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)) ==
    Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(g, funcs, in_func, other, t)) : Cr.Cir.Out}
  lg.mono.sw.of(Cr.Cir.exec.go(f, funcs, in_func, inner, st), f, g, funcs, in_func, other, d, ho)

def lg.mono.wh.body(+f: Nat, -g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +d: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
    t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t))),
  hb: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, body, st)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, body, st) == Cr.Cir.exec.go(g, funcs, in_func, body, st) : Cr.Cir.Out},
  hw: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) ->
    {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t) ==
      Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) ==
    Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}:
  +eb = hb(lg.ends.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st),
    lg.ends.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t), d)))
  %eb : {Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) ==
    Cr.Cir.exec.then(Cr.Cir.exec.no_br(_), t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}
  lg.mono.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), f, g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, d, hw)

def lg.mono.wh.of(z: Bool, -f: Nat, -g: Nat, -funcs: List<&2, Cr.Cir.Func>, -in_func: Bool, -c: Cr.Cir.Expr, -body: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if.of(z,
    u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st})),
  h: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t))) ->
    {Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) ==
      Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)), t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if.of(z,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{st}) ==
    Cr.Cir.exec.if.of(z,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)), t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{st}) : Cr.Cir.Out}:
  match z:
    case False{}:
      h(d)
    case True{}:
      {==}

def lg.mono.wh(v: Maybe<&2, U32>, -f: Nat, -g: Nat, -funcs: List<&2, Cr.Cir.Func>, -in_func: Bool, -c: Cr.Cir.Expr, -body: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if(v,
    u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st})),
  h: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t))) ->
    {Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) ==
      Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)), t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if(v,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{st}) ==
    Cr.Cir.exec.if(v,
      u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, in_func, body, st)), t => Cr.Cir.exec.go(g, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
      u => Cr.Cir.Out.next{st}) : Cr.Cir.Out}:
  match v:
    case Some{x}:
      lg.mono.wh.of(U32.is_zero(x), f, g, funcs, in_func, c, body, st, d, h)
    case None{}:
      {==}

def lg.mono.call.run(ok: Bool, +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +vals: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool, st: Cr.Cir.State, +f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>,
  d: lg.Ends(Cr.Cir.exec.call.run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst))),
  ih: @b: Cr.Cir.Stmt -> @cst: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, True{}, b, cst)) ->
    {Cr.Cir.exec.go(f, funcs, True{}, b, cst) == Cr.Cir.exec.go(g, funcs, True{}, b, cst) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.call.run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)) ==
    Cr.Cir.exec.call.run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+cr, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +cregs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))
      +cst : Cr.Cir.State = Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.call.done(z, ret, oom, cr, dsts, oz),
        Cr.Cir.exec.go(f, funcs, True{}, body, cst), Cr.Cir.exec.go(g, funcs, True{}, body, cst),
        ih(body, cst, lg.ends.call_done(Cr.Cir.exec.go(f, funcs, True{}, body, cst), ret, oom, cr, dsts, oz, d)))
    case False{} _:
      {==}

def lg.mono.call.of(mf: Maybe<&2, Cr.Cir.Func>, mvals: Maybe<&2, List<&2, U32>>, +dsts: List<&2, Nat>, +oz: Bool,
  +st: Cr.Cir.State, +f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>,
  d: lg.Ends(Cr.Cir.exec.call.of(mf, mvals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst))),
  ih: @b: Cr.Cir.Stmt -> @cst: Cr.Cir.State -> lg.Ends(Cr.Cir.exec.go(f, funcs, True{}, b, cst)) ->
    {Cr.Cir.exec.go(f, funcs, True{}, b, cst) == Cr.Cir.exec.go(g, funcs, True{}, b, cst) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.call.of(mf, mvals, dsts, oz, st, b => cst => Cr.Cir.exec.go(f, funcs, True{}, b, cst)) ==
    Cr.Cir.exec.call.of(mf, mvals, dsts, oz, st, b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)) : Cr.Cir.Out}:
  match mf mvals:
    case Some{Cr.Cir.Func{+p, +regs, +body, +ret, +oom}} Some{+vals}:
      +ok = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) &&
            Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      lg.mono.call.run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, f, g, funcs, d, ih)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

# more fuel keeps a run that ends
def lg.mono.go(+f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +le: N.Le(f, g), +d: lg.Ends(Cr.Cir.exec.go(f, funcs, in_func, s, st))) ->
  {Cr.Cir.exec.go(f, funcs, in_func, s, st) == Cr.Cir.exec.go(g, funcs, in_func, s, st) : Cr.Cir.Out}:
  match f g:
    case 0n 0n:
      {==}
    case 0n 1n+h:
      match s:
        case Cr.Cir.Stmt.nop{}:
          {==}
        case Cr.Cir.Stmt.set{r, e}:
          {==}
        case Cr.Cir.Stmt.store{k, c, v}:
          {==}
        case Cr.Cir.Stmt.alloc{r}:
          {==}
        case Cr.Cir.Stmt.make{_, _, _, _, _}:
          {==}
        case Cr.Cir.Stmt.release{_}:
          {==}
        case Cr.Cir.Stmt.emit{v}:
          {==}
        case Cr.Cir.Stmt.seq{+a, +b}:
          lg.mono.seq(0n, 1n+h, funcs, in_func, a, b, st, d,
            x => lg.mono.go(0n, 1n+h, funcs, in_func, a, st, le, x),
            t => x => lg.mono.go(0n, 1n+h, funcs, in_func, b, t, le, x))
        case Cr.Cir.Stmt.if{c, +t, +e}:
          lg.mono.if(Cr.Cir.eval.in(in_func, c, st), 0n, 1n+h, funcs, in_func, t, e, st, d,
            x => lg.mono.go(0n, 1n+h, funcs, in_func, t, st, le, x),
            x => lg.mono.go(0n, 1n+h, funcs, in_func, e, st, le, x))
        case Cr.Cir.Stmt.br_table{_, _}:
          {==}
        case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
          lg.mono.arm(0n, 1n+h, funcs, in_func, inner, body, rem, st, d,
            x => lg.mono.go(0n, 1n+h, funcs, in_func, inner, st, le, x),
            t => x => lg.mono.go(0n, 1n+h, funcs, in_func, body, t, le, x))
        case Cr.Cir.Stmt.switch_end{+inner, +other}:
          lg.mono.sw(0n, 1n+h, funcs, in_func, inner, other, st, d,
            x => lg.mono.go(0n, 1n+h, funcs, in_func, inner, st, le, x),
            t => x => lg.mono.go(0n, 1n+h, funcs, in_func, other, t, le, x))
        case Cr.Cir.Stmt.while{c, body}:
          Empty.absurd({Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st) ==
            Cr.Cir.exec.go(1n+h, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st) : Cr.Cir.Out}, d)
        case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
          Empty.absurd({Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st) ==
            Cr.Cir.exec.go(1n+h, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st) : Cr.Cir.Out}, d)
        case Cr.Cir.Stmt.halt{x}:
          {==}
    case 1n+p 0n:
      Empty.absurd({Cr.Cir.exec.go(1n+p, funcs, in_func, s, st) == Cr.Cir.exec.go(0n, funcs, in_func, s, st) : Cr.Cir.Out}, le)
    case 1n+p 1n+h:
      match s:
        case Cr.Cir.Stmt.nop{}:
          {==}
        case Cr.Cir.Stmt.set{r, e}:
          {==}
        case Cr.Cir.Stmt.store{k, c, v}:
          {==}
        case Cr.Cir.Stmt.alloc{r}:
          {==}
        case Cr.Cir.Stmt.make{_, _, _, _, _}:
          {==}
        case Cr.Cir.Stmt.release{_}:
          {==}
        case Cr.Cir.Stmt.emit{v}:
          {==}
        case Cr.Cir.Stmt.seq{+a, +b}:
          lg.mono.seq(1n+p, 1n+h, funcs, in_func, a, b, st, d,
            x => lg.mono.go(1n+p, 1n+h, funcs, in_func, a, st, le, x),
            t => x => lg.mono.go(1n+p, 1n+h, funcs, in_func, b, t, le, x))
        case Cr.Cir.Stmt.if{c, +t, +e}:
          lg.mono.if(Cr.Cir.eval.in(in_func, c, st), 1n+p, 1n+h, funcs, in_func, t, e, st, d,
            x => lg.mono.go(1n+p, 1n+h, funcs, in_func, t, st, le, x),
            x => lg.mono.go(1n+p, 1n+h, funcs, in_func, e, st, le, x))
        case Cr.Cir.Stmt.br_table{_, _}:
          {==}
        case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
          lg.mono.arm(1n+p, 1n+h, funcs, in_func, inner, body, rem, st, d,
            x => lg.mono.go(1n+p, 1n+h, funcs, in_func, inner, st, le, x),
            t => x => lg.mono.go(1n+p, 1n+h, funcs, in_func, body, t, le, x))
        case Cr.Cir.Stmt.switch_end{+inner, +other}:
          lg.mono.sw(1n+p, 1n+h, funcs, in_func, inner, other, st, d,
            x => lg.mono.go(1n+p, 1n+h, funcs, in_func, inner, st, le, x),
            t => x => lg.mono.go(1n+p, 1n+h, funcs, in_func, other, t, le, x))
        case Cr.Cir.Stmt.while{+c, +body}:
          lg.mono.wh(Cr.Cir.eval.in(in_func, c, st), p, h, funcs, in_func, c, body, st, d,
            x => lg.mono.wh.body(p, h, funcs, in_func, c, body, st, x,
              y => lg.mono.go(p, h, funcs, in_func, body, st, le, y),
              t => y => lg.mono.go(p, h, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t, le, y)))
        case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
          lg.mono.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(in_func, args, st),
            dsts, oz, st, p, h, funcs, d,
            b => cst => x => lg.mono.go(p, h, funcs, True{}, b, cst, le, x))
        case Cr.Cir.Stmt.halt{x}:
          {==}

# Laws
# ----

def Lg.exec.more.go(f, g, funcs, in_func, s, st, d):
  Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, s, st), Cr.Cir.exec.go(Nat.add(f, g), funcs, in_func, s, st),
    lg.mono.go(f, Nat.add(f, g), funcs, in_func, s, st, N.le_add_r(f, g), lg.ends.of(Cr.Cir.exec.go(f, funcs, in_func, s, st), d)))

def Lg.exec.more(f, g, s, st, d):
  Lg.exec.more.go(f, g, [], False{}, s, st, d)

def Lg.reg.set(st, r, v, q, hr):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      K.list.get_set(U32, regs, r, v, q, hr)

def Lg.reg.some(st, q, hq):
  match st:
    case Cr.Cir.State{+regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      K.list.get_lt(U32, regs, q, 0, hq)

def Lg.reg.lt(st, q, c, hq):
  match st:
    case Cr.Cir.State{+regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      K.list.lt_get(U32, regs, q, c, hq)

def Lg.reg.store(st, k, c, v, q):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.reg.alloc(st, r, p, q, hr):
  match st:
    case Cr.Cir.State{regs, cells, free, +next, first, image, pages, limit, input, out, outn}:
      K.list.get_set(U32, regs, r, next, q, hr)

def Lg.reg.emit(st, v, p, q):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.nregs.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      K.list.length_set(U32, regs, r, v)

def Lg.nregs.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.nregs.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, +next, first, image, pages, limit, input, out, outn}:
      K.list.length_set(U32, regs, r, next)

def Lg.nregs.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.free.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.free.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.free.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.free.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def cells.get_set.i12(+x: Cr.Cir.Cell, +g: Cmp, +g1: Cr.Cir.Cell) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, g)), x, g1) : Cr.Cir.Cell}:
  match g:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cells.get_set.i11(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cr.Cir.Cell, +g1: Cmp, +hg: {g1 == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {g == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, True{}, g1)), x, g) : Cr.Cir.Cell}:
  match g1:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cells.get_set.i10(+x: Cr.Cir.Cell, +g: Cmp, +g1: Cr.Cir.Cell) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, g1) : Cr.Cir.Cell}:
  %K.cmp.fin_ff(g) :
    {Bool.pick(Cr.Cir.Cell, _, x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, g1) : Cr.Cir.Cell}
  {==}

def cells.get_set.i5(+p: Nat, +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match jwt g:
        case WNil{} LT{}:
          {==}
        case WNil{} EQ{}:
          {==}
        case WNil{} GT{}:
          {==}
    case 1n+p1:
      match jwt g:
        case WCon{False{}, jwtt} LT{}:
          {==}
        case WCon{False{}, jwtt} EQ{}:
          {==}
        case WCon{False{}, jwtt} GT{}:
          {==}
        case WCon{True{}, jwtt} LT{}:
          {==}
        case WCon{True{}, jwtt} EQ{}:
          {==}
        case WCon{True{}, jwtt} GT{}:
          {==}

def cells.get_set.i4(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp, +hg: {g == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match iwt jwt:
        case WNil{} WNil{}:
          (%Equal.sym(Cmp, g, Word.cmp(0n, WNil{}, WNil{}), hg) : {Cr.Cir.Cell{0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, False{}, _)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
    case 1n+p1:
      match iwt jwt:
        case WCon{False{}, iwtt} WCon{False{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{False{}, iwtt} WCon{True{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, iwtt} WCon{False{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, iwtt} WCon{True{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})

def cells.get_set.i3(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp, +hg: {g == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, True{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match iwt jwt g:
        case WNil{} WNil{} LT{}:
          {==}
        case WNil{} WNil{} EQ{}:
          {==}
        case WNil{} WNil{} GT{}:
          {==}
    case 1n+p1:
      match iwt jwt g:
        case WCon{False{}, iwtt} WCon{False{}, jwtt} LT{}:
          {==}
        case WCon{False{}, iwtt} WCon{False{}, jwtt} EQ{}:
          {==}
        case WCon{False{}, iwtt} WCon{False{}, jwtt} GT{}:
          {==}
        case WCon{False{}, iwtt} WCon{True{}, jwtt} LT{}:
          {==}
        case WCon{False{}, iwtt} WCon{True{}, jwtt} EQ{}:
          {==}
        case WCon{False{}, iwtt} WCon{True{}, jwtt} GT{}:
          {==}
        case WCon{True{}, iwtt} WCon{False{}, jwtt} LT{}:
          {==}
        case WCon{True{}, iwtt} WCon{False{}, jwtt} EQ{}:
          {==}
        case WCon{True{}, iwtt} WCon{False{}, jwtt} GT{}:
          {==}
        case WCon{True{}, iwtt} WCon{True{}, jwtt} LT{}:
          {==}
        case WCon{True{}, iwtt} WCon{True{}, jwtt} EQ{}:
          {==}
        case WCon{True{}, iwtt} WCon{True{}, jwtt} GT{}:
          {==}

def cells.get_set.i2(+p: Nat, +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match jwt:
        case WNil{}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
    case 1n+p1:
      match jwt:
        case WCon{False{}, jwtt}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, jwtt}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; {==})

def cells.get_set.i1(+n: Nat, +m: Cr.Cir.Cells, +iw: Word(n), +x: Cr.Cir.Cell, +jw: Word(n)) ->
  {Cr.Cir.Cells.get.at(n, jw, Cr.Cir.Cells.set.at(n, iw, m, x)) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(n, iw, jw)), x, Cr.Cir.Cells.get.at(n, jw, m)) : Cr.Cir.Cell}:
  match n:
    case 0n:
      match m iw jw:
        case Cr.Cir.Cells.none{} WNil{} WNil{}:
          {==}
        case Cr.Cir.Cells.one{m02} WNil{} WNil{}:
          {==}
        case Cr.Cir.Cells.node{m03, m11} WNil{} WNil{}:
          {==}
    case 1n+p:
      match m iw jw:
        case Cr.Cir.Cells.none{} WCon{False{}, iwt} WCon{False{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i2(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.none{} WCon{False{}, iwt} WCon{True{}, jwt}:
          cells.get_set.i3(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.none{} WCon{True{}, iwt} WCon{False{}, jwt}:
          cells.get_set.i4(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.none{} WCon{True{}, iwt} WCon{True{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i5(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.one{m0} WCon{False{}, iwt} WCon{False{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i2(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.one{m0} WCon{False{}, iwt} WCon{True{}, jwt}:
          cells.get_set.i3(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.one{m0} WCon{True{}, iwt} WCon{False{}, jwt}:
          cells.get_set.i4(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.one{m0} WCon{True{}, iwt} WCon{True{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i5(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.node{m01, m1} WCon{False{}, iwt} WCon{False{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, m01, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, m01)), cells.get_set.i1(p, m01, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cells.get.at(p, jwt, m01)) : Cr.Cir.Cell}; cells.get_set.i10(x, Word.cmp(p, iwt, jwt), Cr.Cir.Cells.get.at(p, jwt, m01)))
        case Cr.Cir.Cells.node{m01, m1} WCon{False{}, iwt} WCon{True{}, jwt}:
          cells.get_set.i11(p, iwt, x, jwt, Cr.Cir.Cells.get.at(p, jwt, m1), Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.node{m01, m1} WCon{True{}, iwt} WCon{False{}, jwt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, iwt, jwt))), False{}, K.cmp.fin_tf(Word.cmp(p, iwt, jwt))) : {Cr.Cir.Cells.get.at(p, jwt, m01) == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cells.get.at(p, jwt, m01)) : Cr.Cir.Cell}; {==})
        case Cr.Cir.Cells.node{m01, m1} WCon{True{}, iwt} WCon{True{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, m1, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, m1)), cells.get_set.i1(p, m1, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cells.get.at(p, jwt, m1)) : Cr.Cir.Cell}; cells.get_set.i12(x, Word.cmp(p, iwt, jwt), Cr.Cir.Cells.get.at(p, jwt, m1)))

def Lg.cells.get_set(m, i, x, j):
  match i j:
    case U32{iw} U32{jw}:
      cells.get_set.i1(32n, m, iw, x, jw)

def Lg.cell.get_set(k, x, v, j, hk, hj):
  match k x j:
    case 0n Cr.Cir.Cell{x0, x1, x2, x3} 0n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3} 1n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3} 2n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3} 3n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3} 4n+jp:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3} 0n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3} 1n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3} 2n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3} 3n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3} 4n+jp:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3} 0n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3} 1n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3} 2n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3} 3n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3} 4n+jp:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3} 0n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3} 1n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3} 2n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3} 3n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3} 4n+jp:
      K.bool.tf2({Cr.Cir.Cell.get(4n+jp, Cr.Cir.Cell.set(3n, Cr.Cir.Cell{x0, x1, x2, x3}, v)) == Bool.pick(U32, Nat.is_eq(3n, 4n+jp), v, Cr.Cir.Cell.get(4n+jp, Cr.Cir.Cell{x0, x1, x2, x3})) : U32}, Nat.is_le(4n+jp, 3n), hj, {==})
    case 4n+kp Cr.Cir.Cell{x0, x1, x2, x3} 0n:
      {==}
    case 4n+kp Cr.Cir.Cell{x0, x1, x2, x3} 1n:
      {==}
    case 4n+kp Cr.Cir.Cell{x0, x1, x2, x3} 2n:
      {==}
    case 4n+kp Cr.Cir.Cell{x0, x1, x2, x3} 3n:
      K.bool.ff({Cr.Cir.Cell.get(3n, Cr.Cir.Cell.set(4n+kp, Cr.Cir.Cell{x0, x1, x2, x3}, v)) == Bool.pick(U32, Nat.is_eq(4n+kp, 3n), v, Cr.Cir.Cell.get(3n, Cr.Cir.Cell{x0, x1, x2, x3})) : U32}, hk)
    case 4n+kp Cr.Cir.Cell{x0, x1, x2, x3} 4n+jp:
      K.bool.tf2({Cr.Cir.Cell.get(4n+jp, Cr.Cir.Cell.set(4n+kp, Cr.Cir.Cell{x0, x1, x2, x3}, v)) == Bool.pick(U32, Nat.is_eq(4n+kp, 4n+jp), v, Cr.Cir.Cell.get(4n+jp, Cr.Cir.Cell{x0, x1, x2, x3})) : U32}, Nat.is_le(4n+jp, 3n), hj, {==})

def Lg.next.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      {==}

# Frame helpers (U32, Cir.Out, Cir.exec inversion, Regs.kept, St.kept)
# --------------------------------------------------------------------

def lg.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)

def lg.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def lg.word.cmp_refl(+n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, lg.word.cmp_refl(p, t)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, lg.word.cmp_refl(p, t)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def lg.u32.eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, lg.word.cmp_refl(32n, w)) :
        {Cmp.is_eq(_) == True{} : Bool}
      {==}

def lg.u32.le_refl(a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, lg.word.cmp_refl(32n, w)) :
        {Cmp.is_le(_) == True{} : Bool}
      {==}

def lg.cmp.fin_eq_b(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {ab == bb : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)

def lg.cmp.fin_eq_c(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({Cmp.is_eq(LT{}) == True{} : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({Cmp.is_eq(GT{}) == True{} : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({Cmp.is_eq(EQ{}) == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({Cmp.is_eq(EQ{}) == True{} : Bool}, h)

def lg.word.eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +hb = lg.cmp.fin_eq_b(ab, bb, Word.cmp(p, at, bt), h)
          +ht = lg.cmp.fin_eq_c(ab, bb, Word.cmp(p, at, bt), h)
          %hb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %lg.word.eq_ok(p, at, bt, ht) : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def lg.u32.eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, lg.word.eq_ok(32n, aw, bw, h))

def lg.cmp.le_of_rel(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), le: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({Cmp.is_le(GT{}) == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, le)))

def lg.u32.le_of_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  lg.cmp.le_of_rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def lg.u32.le_to_nat(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), h))

def lg.u32.le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(a, c) == True{} : Bool}:
  lg.u32.le_of_nat(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), lg.u32.le_to_nat(a, b, h1), lg.u32.le_to_nat(b, c, h2)))

def lg.cmp.is_lt_eq(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.bool.ff({GT{} == LT{} : Cmp}, h)

def lg.cmp.fin_t_lt(bb: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, bb, c)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match bb c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      K.bool.ff({Cmp.is_lt(EQ{}) == True{} : Bool}, h)
    case True{} EQ{}:
      K.bool.ff({Cmp.is_lt(EQ{}) == True{} : Bool}, h)
    case _ GT{}:
      K.bool.ff({Cmp.is_lt(GT{}) == True{} : Bool}, h)

def lg.word.lt_inc(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Cmp.is_lt(Word.cmp(n, a, Word.inc(n, a))) == True{} : Bool}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          K.bool.ff({Cmp.is_lt(EQ{}) == True{} : Bool}, h)
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{_, _}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, lg.word.cmp_refl(p, at)) :
            {Cmp.is_lt(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}
          {==}
        case WCon{True{}, +at} WCon{bb, +bt}:
          +ht = lg.word.lt_inc(p, at, bt, lg.cmp.fin_t_lt(bb, Word.cmp(p, at, bt), h))
          %Equal.sym(Cmp, Word.cmp(p, at, Word.inc(p, at)), LT{}, lg.cmp.is_lt_eq(Word.cmp(p, at, Word.inc(p, at)), ht)) :
            {Cmp.is_lt(Word.cmp.fin(True{}, False{}, _)) == True{} : Bool}
          {==}

def lg.u32.le_inc_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, U32.inc(a)) == True{} : Bool}:
  match a b:
    case U32{+aw} U32{+bw}:
      +hlt = lg.word.lt_inc(32n, aw, bw, h)
      %Equal.sym(Cmp, Word.cmp(32n, aw, Word.inc(32n, aw)), LT{}, lg.cmp.is_lt_eq(Word.cmp(32n, aw, Word.inc(32n, aw)), hlt)) :
        {Cmp.is_le(_) == True{} : Bool}
      {==}

def lg.out.st(o: Cr.Cir.Out, P: Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{st2}:
      P(st2)
    case Cr.Cir.Out.br{_, st2}:
      P(st2)
    case _:
      Unit

def lg.out.st_map(o: Cr.Cir.Out, -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  f: @+x: Cr.Cir.State -> P(x) -> Q(x), h: lg.out.st(o, P)) -> lg.out.st(o, Q):
  match o:
    case Cr.Cir.Out.next{+st2}:
      f(st2, h)
    case Cr.Cir.Out.br{_, +st2}:
      f(st2, h)
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.out.st_no_br(o: Cr.Cir.Out, -P: Cr.Cir.State -> Type, h: lg.out.st(o, P)) -> lg.out.st(Cr.Cir.exec.no_br(o), P):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.out.st_exit_block(o: Cr.Cir.Out, -P: Cr.Cir.State -> Type, h: lg.out.st(o, P)) -> lg.out.st(Cr.Cir.exec.exit_block(o), P):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{0n, _}:
      h
    case Cr.Cir.Out.br{1n+_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.out.st_br_depth(d: Nat, +st: Cr.Cir.State, -P: Cr.Cir.State -> Type, h: P(st)) -> lg.out.st(Cr.Cir.exec.br_depth(d, st), P):
  match d:
    case 0n:
      h
    case 1n+_:
      h

def lg.out.st_arm_after(o: Cr.Cir.Out, +rem: Nat, -P: Cr.Cir.State -> Type, h: lg.out.st(o, P)) ->
  lg.out.st(Cr.Cir.exec.arm.after(o, rem), P):
  match o:
    case Cr.Cir.Out.next{+st}:
      lg.out.st_br_depth(rem, st, P, h)
    case Cr.Cir.Out.br{0n, _}:
      h
    case Cr.Cir.Out.br{1n+_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.out.st_next(+o: Cr.Cir.Out, +st2: Cr.Cir.State, -P: Cr.Cir.State -> Type,
  +e: {o == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, h: lg.out.st(o, P)) -> P(st2):
  (%e : lg.out.st(_, P); h)

def lg.out.no_br_ok(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(o, lim, b, Q, H)) -> Lg.Ok(Cr.Cir.exec.no_br(o), lim, b, Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      ok
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def lg.out.no_br_back(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(Cr.Cir.exec.no_br(o), lim, b, Q, H)) -> Lg.Ok(o, lim, b, Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      ok
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

# Regs.kept and St.kept lemmas
def lg.has.app_l(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat, +h: {K.Has(xs, r) == True{} : Bool}) ->
  {K.Has(List.append(&2, Nat, xs, ys), r) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Has(ys, r) == True{} : Bool}, h)
    case Con{x, xr}:
      K.bool.case(Nat.is_eq(x, r), {Bool.or(Nat.is_eq(x, r), K.Has(List.append(&2, Nat, xr, ys), r)) == True{} : Bool},
        ht => K.bool.or_l(Nat.is_eq(x, r), K.Has(List.append(&2, Nat, xr, ys), r), ht),
        hf => K.bool.or_r(Nat.is_eq(x, r), K.Has(List.append(&2, Nat, xr, ys), r),
          lg.has.app_l(xr, ys, r, (%hf : {Bool.or(_, K.Has(xr, r)) == True{} : Bool}; h))))

def lg.has.app_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat, +h: {K.Has(ys, r) == True{} : Bool}) ->
  {K.Has(List.append(&2, Nat, xs, ys), r) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{x, xr}:
      K.bool.or_r(Nat.is_eq(x, r), K.Has(List.append(&2, Nat, xr, ys), r), lg.has.app_r(xr, ys, r, h))

def lg.regs.kept_refl(+rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) -> {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{x, xr}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), lg.u32.eq_refl(x)),
        lg.regs.kept_refl(xr, ws, 1n+i))

def lg.regs.kept_set(+rs: List<&2, U32>, +r: Nat, +v: U32, +i: Nat) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), [Nat.add(i, r)], i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{x, xr} 0n:
      K.bool.and_i(K.Has([Nat.add(i, 0n)], i) || U32.is_eq(x, v), Lg.Regs.kept(xr, xr, [Nat.add(i, 0n)], 1n+i),
        K.bool.or_l(K.Has([Nat.add(i, 0n)], i), U32.is_eq(x, v),
          K.bool.or_l(Nat.is_eq(Nat.add(i, 0n), i), False{},
            (%Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i)) : {Nat.is_eq(_, i) == True{} : Bool}; K.nat.is_eq_refl(i)))),
        lg.regs.kept_refl(xr, [Nat.add(i, 0n)], 1n+i))
    case Con{x, xr} 1n+p:
      K.bool.and_i(K.Has([Nat.add(i, 1n+p)], i) || U32.is_eq(x, x),
        Lg.Regs.kept(xr, List.set(&2, U32, xr, p, v), [Nat.add(i, 1n+p)], 1n+i),
        K.bool.or_r(K.Has([Nat.add(i, 1n+p)], i), U32.is_eq(x, x), lg.u32.eq_refl(x)),
        (%Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p)) :
          {Lg.Regs.kept(xr, List.set(&2, U32, xr, p, v), [_], 1n+i) == True{} : Bool};
          lg.regs.kept_set(xr, p, v, 1n+i)))

def lg.regs.kept_app_l(+rs: List<&2, U32>, +rs2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(rs, rs2, ws1, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, rs2, List.append(&2, Nat, ws1, ws2), i) == True{} : Bool}:
  match rs rs2:
    case Nil{} Nil{}:
      {==}
    case Con{x, xr} Con{y, yr}:
      +hd = K.bool.and_l(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), h)
      +tl = K.bool.and_r(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), h)
      K.bool.and_i(K.Has(List.append(&2, Nat, ws1, ws2), i) || U32.is_eq(x, y),
        Lg.Regs.kept(xr, yr, List.append(&2, Nat, ws1, ws2), 1n+i),
        K.bool.case(K.Has(ws1, i), {K.Has(List.append(&2, Nat, ws1, ws2), i) || U32.is_eq(x, y) == True{} : Bool},
          ht => K.bool.or_l(K.Has(List.append(&2, Nat, ws1, ws2), i), U32.is_eq(x, y), lg.has.app_l(ws1, ws2, i, ht)),
          hf => K.bool.or_r(K.Has(List.append(&2, Nat, ws1, ws2), i), U32.is_eq(x, y),
            (%hf : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hd))),
        lg.regs.kept_app_l(xr, yr, ws1, ws2, 1n+i, tl))
    case Nil{} Con{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def lg.regs.kept_app_r(+rs: List<&2, U32>, +rs2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(rs, rs2, ws2, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, rs2, List.append(&2, Nat, ws1, ws2), i) == True{} : Bool}:
  match rs rs2:
    case Nil{} Nil{}:
      {==}
    case Con{x, xr} Con{y, yr}:
      +hd = K.bool.and_l(K.Has(ws2, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws2, 1n+i), h)
      +tl = K.bool.and_r(K.Has(ws2, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws2, 1n+i), h)
      K.bool.and_i(K.Has(List.append(&2, Nat, ws1, ws2), i) || U32.is_eq(x, y),
        Lg.Regs.kept(xr, yr, List.append(&2, Nat, ws1, ws2), 1n+i),
        K.bool.case(K.Has(ws2, i), {K.Has(List.append(&2, Nat, ws1, ws2), i) || U32.is_eq(x, y) == True{} : Bool},
          ht => K.bool.or_l(K.Has(List.append(&2, Nat, ws1, ws2), i), U32.is_eq(x, y), lg.has.app_r(ws1, ws2, i, ht)),
          hf => K.bool.or_r(K.Has(List.append(&2, Nat, ws1, ws2), i), U32.is_eq(x, y),
            (%hf : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hd))),
        lg.regs.kept_app_r(xr, yr, ws1, ws2, 1n+i, tl))
    case Nil{} Con{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def lg.regs.kept_trans(+rs1: List<&2, U32>, +rs2: List<&2, U32>, +rs3: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h1: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool}, +h2: {Lg.Regs.kept(rs2, rs3, ws, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}:
  match rs1 rs2 rs3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{x, xr} Con{y, yr} Con{z, zr}:
      +hd1 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +tl1 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +hd2 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      +tl2 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, z), Lg.Regs.kept(xr, zr, ws, 1n+i),
        K.bool.case(K.Has(ws, i), {K.Has(ws, i) || U32.is_eq(x, z) == True{} : Bool},
          ht => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), ht),
          hf =>
            +xy = lg.u32.eq_ok(x, y, (%hf : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hd1))
            +yz = lg.u32.eq_ok(y, z, (%hf : {Bool.or(_, U32.is_eq(y, z)) == True{} : Bool}; hd2))
            +xz = Equal.trans(U32, x, y, z, xy, yz)
            K.bool.or_r(K.Has(ws, i), U32.is_eq(x, z), (%xz : {U32.is_eq(x, _) == True{} : Bool}; lg.u32.eq_refl(x)))),
        lg.regs.kept_trans(xr, yr, zr, ws, 1n+i, tl1, tl2))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(Nil{}, rs3, ws, i) == True{} : Bool}, h1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(Nil{}, rs3, ws, i) == True{} : Bool}, h2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(rs1, Nil{}, ws, i) == True{} : Bool}, h2)

def lg.regs.kept_get(+rs1: List<&2, U32>, +rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, +r: Nat,
  +hk: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool}, +hw: {K.Has(ws, Nat.add(i, r)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, r) == List.get(&2, U32, rs1, r) : Maybe<&2, U32>}:
  match rs1 rs2 r:
    case Nil{} Nil{} _:
      {==}
    case Con{x, xr} Con{y, yr} 0n:
      +hd = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hwi = {(%N.add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hw) : {K.Has(ws, i) == False{} : Bool}}
      +xy = lg.u32.eq_ok(x, y, {(%hwi : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hd) : {U32.is_eq(x, y) == True{} : Bool}})
      Equal.cong(U32, Maybe<&2, U32>, v => Some{v}, y, x, Equal.sym(U32, x, y, xy))
    case Con{x, xr} Con{y, yr} 1n+p:
      +tl = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw2 = {(%N.add_succ_r(i, p) : {K.Has(ws, _) == False{} : Bool}; hw) : {K.Has(ws, 1n+Nat.add(i, p)) == False{} : Bool}}
      lg.regs.kept_get(xr, yr, ws, 1n+i, p, tl, hw2)
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, r) == List.get(&2, U32, Nil{}, r) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, r) == List.get(&2, U32, rs1, r) : Maybe<&2, U32>}, hk)

def lg.st.kept_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {Lg.St.kept(st, st, ws) == True{} : Bool}:
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st)),
    lg.regs.kept_refl(Lg.St.regs(st), ws, 0n), lg.u32.le_refl(Lg.St.next(st)))

def lg.st.kept_app_l(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>,
  +h: {Lg.St.kept(st, st2, ws1) == True{} : Bool}) -> {Lg.St.kept(st, st2, List.append(&2, Nat, ws1, ws2)) == True{} : Bool}:
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), List.append(&2, Nat, ws1, ws2), 0n),
    U32.is_le(Lg.St.next(st), Lg.St.next(st2)),
    lg.regs.kept_app_l(Lg.St.regs(st), Lg.St.regs(st2), ws1, ws2, 0n,
      K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws1, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), h)),
    K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws1, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), h))

def lg.st.kept_app_r(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>,
  +h: {Lg.St.kept(st, st2, ws2) == True{} : Bool}) -> {Lg.St.kept(st, st2, List.append(&2, Nat, ws1, ws2)) == True{} : Bool}:
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), List.append(&2, Nat, ws1, ws2), 0n),
    U32.is_le(Lg.St.next(st), Lg.St.next(st2)),
    lg.regs.kept_app_r(Lg.St.regs(st), Lg.St.regs(st2), ws1, ws2, 0n,
      K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), h)),
    K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws2, 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), h))

def lg.st.kept_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h1: {Lg.St.kept(st1, st2, ws) == True{} : Bool}, +h2: {Lg.St.kept(st2, st3, ws) == True{} : Bool}) ->
  {Lg.St.kept(st1, st3, ws) == True{} : Bool}:
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n), U32.is_le(Lg.St.next(st1), Lg.St.next(st3)),
    lg.regs.kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n,
      K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), h1),
      K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_le(Lg.St.next(st2), Lg.St.next(st3)), h2)),
    lg.u32.le_trans(Lg.St.next(st1), Lg.St.next(st2), Lg.St.next(st3),
      K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_le(Lg.St.next(st1), Lg.St.next(st2)), h1),
      K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_le(Lg.St.next(st2), Lg.St.next(st3)), h2)))

def lg.Frame(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool) -> Type:
  {Lg.St.kept(st, st2, ws) == True{} : Bool} &
  ({Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed} &
   Bool.pick(Type, no_em,
     {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
     Unit))

def lg.pick_imp(b1: Bool, b2: Bool, imp: {b2 == True{} : Bool} -> {b1 == True{} : Bool}, -P: Type,
  x: Bool.pick(Type, b1, P, Unit)) -> Bool.pick(Type, b2, P, Unit):
  match b2:
    case False{}:
      Unit{}
    case True{}:
      (%imp({==}) : Bool.pick(Type, _, P, Unit); x)

def lg.no_em_l(a: Bool, b: Bool, inf: Bool, +h: {Bool.not(a || b) || inf == True{} : Bool}) ->
  {Bool.not(a) || inf == True{} : Bool}:
  match a b inf:
    case False{} _ _:
      {==}
    case True{} _ True{}:
      {==}
    case True{} False{} False{}:
      h
    case True{} True{} False{}:
      h

def lg.no_em_r(a: Bool, b: Bool, inf: Bool, +h: {Bool.not(a || b) || inf == True{} : Bool}) ->
  {Bool.not(b) || inf == True{} : Bool}:
  match a b inf:
    case _ False{} _:
      {==}
    case _ True{} True{}:
      {==}
    case False{} True{} False{}:
      h
    case True{} True{} False{}:
      h

def lg.no_em_true(a: Bool) -> {a || True{} == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def lg.out_eq_refl(+st: Cr.Cir.State, +no_em: Bool) ->
  Bool.pick(Type, no_em,
    {Lg.St.out(st) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st) == Lg.St.outn(st) : U32},
    Unit):
  match no_em:
    case False{}:
      Unit{}
    case True{}:
      ({==}, {==})

def lg.out_eq_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +no_em: Bool,
  p1: Bool.pick(Type, no_em, {Lg.St.out(st2) == Lg.St.out(st1) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st1) : U32}, Unit),
  p2: Bool.pick(Type, no_em, {Lg.St.out(st3) == Lg.St.out(st2) : List<&2, Word(8n)>} & {Lg.St.outn(st3) == Lg.St.outn(st2) : U32}, Unit)) ->
  Bool.pick(Type, no_em, {Lg.St.out(st3) == Lg.St.out(st1) : List<&2, Word(8n)>} & {Lg.St.outn(st3) == Lg.St.outn(st1) : U32}, Unit):
  match no_em:
    case False{}:
      Unit{}
    case True{}:
      match p1 p2:
        case Tuple{o1, n1} Tuple{o2, n2}:
          (Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), o2, o1),
            Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), n2, n1))

def lg.Frame.refl(+st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool) -> lg.Frame(st, st, ws, no_em):
  (lg.st.kept_refl(st, ws), ({==}, lg.out_eq_refl(st, no_em)))

def lg.Frame.trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  h1: lg.Frame(st1, st2, ws, no_em), h2: lg.Frame(st2, st3, ws, no_em)) -> lg.Frame(st1, st3, ws, no_em):
  match h1 h2:
    case Tuple{k1, Tuple{f1, o1}} Tuple{k2, Tuple{f2, o2}}:
      (lg.st.kept_trans(st1, st2, st3, ws, k1, k2),
        (Equal.trans(Lg.St.Fixed, Lg.St.fixed(st3), Lg.St.fixed(st2), Lg.St.fixed(st1), f2, f1),
          lg.out_eq_trans(st1, st2, st3, no_em, o1, o2)))

def lg.Frame.app_l(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +e1: Bool, +e2: Bool, +inf: Bool,
  h: lg.Frame(st, st2, ws1, Bool.not(e1) || inf)) -> lg.Frame(st, st2, List.append(&2, Nat, ws1, ws2), Bool.not(e1 || e2) || inf):
  match h:
    case Tuple{k, Tuple{fx, o}}:
      (lg.st.kept_app_l(st, st2, ws1, ws2, k),
        (fx, lg.pick_imp(Bool.not(e1) || inf, Bool.not(e1 || e2) || inf, h2 => lg.no_em_l(e1, e2, inf, h2),
          {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, o)))

def lg.Frame.app_r(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +e1: Bool, +e2: Bool, +inf: Bool,
  h: lg.Frame(st, st2, ws2, Bool.not(e2) || inf)) -> lg.Frame(st, st2, List.append(&2, Nat, ws1, ws2), Bool.not(e1 || e2) || inf):
  match h:
    case Tuple{k, Tuple{fx, o}}:
      (lg.st.kept_app_r(st, st2, ws1, ws2, k),
        (fx, lg.pick_imp(Bool.not(e2) || inf, Bool.not(e1 || e2) || inf, h2 => lg.no_em_r(e1, e2, inf, h2),
          {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, o)))

def lg.regs.kept_maybe(m: Maybe<&2, List<&2, U32>>, +rs: List<&2, U32>, +ws: List<&2, Nat>) -> Type:
  match m:
    case Some{rs2}:
      {Lg.Regs.kept(rs, rs2, ws, 0n) == True{} : Bool}
    case None{}:
      Unit

def lg.regs.kept_set_many_if(ok: Bool, +rs: List<&2, U32>, +rs1: List<&2, U32>, +r: Nat, +v: U32, +dr: List<&2, Nat>,
  +hk: {Lg.Regs.kept(rs, rs1, dr, 0n) == True{} : Bool}) ->
  lg.regs.kept_maybe(Cr.Cir.regs.set.if(ok, rs1, r, v), rs, Con{r, dr}):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      lg.regs.kept_trans(rs, rs1, List.set(&2, U32, rs1, r, v), Con{r, dr}, 0n,
        lg.regs.kept_app_r(rs, rs1, [r], dr, 0n, hk),
        lg.regs.kept_app_l(rs1, List.set(&2, U32, rs1, r, v), [r], dr, 0n, lg.regs.kept_set(rs1, r, v, 0n)))

def lg.regs.kept_set_many_then(m: Maybe<&2, List<&2, U32>>, +rs: List<&2, U32>, +r: Nat, +v: U32, +dr: List<&2, Nat>,
  h: lg.regs.kept_maybe(m, rs, dr)) ->
  lg.regs.kept_maybe(Cr.Cir.regs.set_many.then(m, r, v), rs, Con{r, dr}):
  match m:
    case None{}:
      Unit{}
    case Some{+rs1}:
      lg.regs.kept_set_many_if(Nat.is_lt(r, List.length(&2, U32, rs1)), rs, rs1, r, v, dr, h)

def lg.regs.kept_set_many(+rs: List<&2, U32>, dsts: List<&2, Nat>, vals: List<&2, U32>) ->
  lg.regs.kept_maybe(Cr.Cir.regs.set_many(rs, dsts, vals), rs, dsts):
  match dsts vals:
    case Nil{} Nil{}:
      lg.regs.kept_refl(rs, [], 0n)
    case Con{+r, +dr} Con{+v, +vr}:
      lg.regs.kept_set_many_then(Cr.Cir.regs.set_many(rs, dr, vr), rs, r, v, dr, lg.regs.kept_set_many(rs, dr, vr))
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}

def lg.frame.set_if(ok: Bool, +r: Nat, +v: U32, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32) ->
  lg.out.st(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(ok, regs, r, v),
      Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}),
    st2 => lg.Frame(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, st2, [r], True{})):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), [r], 0n), U32.is_le(next, next),
        lg.regs.kept_set(regs, r, v, 0n), lg.u32.le_refl(next)),
       ({==}, ({==}, {==})))

def lg.frame.set(+r: Nat, v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.set(r, v, st), st2 => lg.Frame(st, st2, [r], True{})):
  match v st:
    case Some{+x} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.frame.set_if(Nat.is_lt(r, List.length(&2, U32, regs)), r, x, regs, cells, free, next, first, image, pages, limit, input, out, outn)
    case None{} _:
      Unit{}

def lg.frame.store_if(ok: Bool, +k: Nat, +i: U32, +x: U32, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.store.if(ok, k, i, x, st), st2 => lg.Frame(st, st2, [], True{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (K.bool.and_i(Lg.Regs.kept(regs, regs, [], 0n), U32.is_le(next, next),
        lg.regs.kept_refl(regs, [], 0n), lg.u32.le_refl(next)),
       ({==}, ({==}, {==})))

def lg.frame.store(+k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.store(k, c, v, st), st2 => lg.Frame(st, st2, [], True{})):
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.frame.store_if(Cr.Cir.is_cell(i, image, first, next), k, i, x,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn})
    case Some{_} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def lg.frame.release_if(ok: Bool, +i: U32, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.release.if(ok, i, st), st2 => lg.Frame(st, st2, [], True{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      (K.bool.and_i(Lg.Regs.kept(regs, regs, [], 0n), U32.is_le(next, next),
        lg.regs.kept_refl(regs, [], 0n), lg.u32.le_refl(next)),
       ({==}, ({==}, {==})))

def lg.frame.release(c: Maybe<&2, U32>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.release(c, st), st2 => lg.Frame(st, st2, [], True{})):
  match c st:
    case Some{+i} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.frame.release_if(Bool.not(U32.is_zero(i)) && Cr.Cir.is_cell(i, image, first, next), i,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn})
    case None{} _:
      Unit{}

def lg.frame.took_lift(+r: Nat, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +cells2: Cr.Cir.Cells, +free2: U32, +next2: U32, +pages: U32, +pages2: U32,
  +first: U32, +image: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +st2: Cr.Cir.State, +hle: {U32.is_le(next, next2) == True{} : Bool},
  h: lg.Frame(Cr.Cir.State{regs, cells2, free2, next2, first, image, pages2, limit, input, out, outn}, st2, [r], True{})) ->
  lg.Frame(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, st2, [r], True{}):
  match h:
    case Tuple{+hk, Tuple{hf, ho}}:
      (K.bool.and_i(Lg.Regs.kept(regs, Lg.St.regs(st2), [r], 0n), U32.is_le(next, Lg.St.next(st2)),
        K.bool.and_l(Lg.Regs.kept(regs, Lg.St.regs(st2), [r], 0n), U32.is_le(next2, Lg.St.next(st2)), hk),
        lg.u32.le_trans(next, next2, Lg.St.next(st2), hle,
          K.bool.and_r(Lg.Regs.kept(regs, Lg.St.regs(st2), [r], 0n), U32.is_le(next2, Lg.St.next(st2)), hk))),
       (hf, ho))

def lg.frame.took(+r: Nat, +i: U32, init: Maybe<&2, Cr.Cir.Cell>, st: Cr.Cir.State, +free2: U32, +next2: U32, +pages2: U32,
  +hle: {U32.is_le(Lg.St.next(st), next2) == True{} : Bool}) ->
  lg.out.st(Cr.Cir.exec.took(r, i, init, st, free2, next2, pages2), st2 => lg.Frame(st, st2, [r], True{})):
  match init st:
    case Some{+val} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +cells2 = Cr.Cir.Cells.set(cells, i, val)
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells2, free2, next2, first, image, pages2, limit, input, out, outn}
      lg.out.st_map(Cr.Cir.exec.set(r, Some{i}, s1),
        st2 => lg.Frame(s1, st2, [r], True{}),
        st2 => lg.Frame(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, st2, [r], True{}),
        st2 => h => lg.frame.took_lift(r, regs, cells, free, next, cells2, free2, next2, pages, pages2,
          first, image, limit, input, out, outn, st2, hle, h),
        lg.frame.set(r, Some{i}, s1))
    case None{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs, cells, free2, next2, first, image, pages2, limit, input, out, outn}
      lg.out.st_map(Cr.Cir.exec.set(r, Some{i}, s1),
        st2 => lg.Frame(s1, st2, [r], True{}),
        st2 => lg.Frame(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, st2, [r], True{}),
        st2 => h => lg.frame.took_lift(r, regs, cells, free, next, cells, free2, next2, pages, pages2,
          first, image, limit, input, out, outn, st2, hle, h),
        lg.frame.set(r, Some{i}, s1))

def lg.frame.bump_of(ps: Maybe<&2, U32>, +r: Nat, +init: Cr.Cir.Cell, +next: U32, +st: Cr.Cir.State,
  +hle: {U32.is_le(Lg.St.next(st), U32.inc(next)) == True{} : Bool}) ->
  lg.out.st(Cr.Cir.exec.bump.of(r, init, next, st, ps), st2 => lg.Frame(st, st2, [r], True{})):
  match ps:
    case None{}:
      Unit{}
    case Some{+p}:
      lg.frame.took(r, next, Some{init}, st, 0, U32.inc(next), p, hle)

def lg.frame.bump_if(fits: Bool, +r: Nat, +init: Cr.Cir.Cell, +next: U32, +pages: U32, +lim: U32, +st: Cr.Cir.State,
  +en: {Lg.St.next(st) == next : U32}, +hf: {U32.is_lt(next, 268435456) == fits : Bool}) ->
  lg.out.st(Cr.Cir.exec.bump.if(fits, r, init, next, pages, lim, st), st2 => lg.Frame(st, st2, [r], True{})):
  match fits:
    case False{}:
      Unit{}
    case True{}:
      lg.frame.bump_of(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, lim), r, init, next, st,
        (%Equal.sym(U32, Lg.St.next(st), next, en) : {U32.is_le(_, U32.inc(next)) == True{} : Bool};
          lg.u32.le_inc_lt(next, 268435456, hf)))

def lg.frame.bump(ok: Bool, +r: Nat, +init: Cr.Cir.Cell, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.bump(ok, r, init, st), st2 => lg.Frame(st, st2, [r], True{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      lg.frame.bump_if(U32.is_lt(next, 268435456), r, init, next, pages, lim,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn}, {==}, {==})

def lg.frame.pop_if(ok: Bool, +r: Nat, init: Maybe<&2, Cr.Cir.Cell>, +free: U32, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.pop.if(ok, r, init, free, st), st2 => lg.Frame(st, st2, [r], True{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+regs, +cells, +free0, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      lg.frame.took(r, free, init,
        Cr.Cir.State{regs, cells, free0, next, first, image, pages, lim, input, out, outn},
        nf, next, pages, lg.u32.le_refl(next))

def lg.frame.take(is_empty: Bool, +r: Nat, +bump_init: Cr.Cir.Cell, reuse_init: Maybe<&2, Cr.Cir.Cell>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.take(is_empty, r, bump_init, reuse_init, st), st2 => lg.Frame(st, st2, [r], True{})):
  match is_empty st:
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      lg.frame.bump(U32.is_zero(outn) && Bool.not(U32.is_zero(next)), r, bump_init,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})
    case False{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      lg.frame.pop_if(Cr.Cir.is_cell(free, image, first, next), r, reuse_init, free,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})

def lg.frame.alloc(+r: Nat, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.alloc(r, st), st2 => lg.Frame(st, st2, [r], True{})):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      lg.frame.take(U32.is_zero(free), r, Cr.Cir.Cell.zero(), None{},
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})

def lg.frame.make(+r: Nat, f0: Maybe<&2, U32>, f1: Maybe<&2, U32>, f2: Maybe<&2, U32>, f3: Maybe<&2, U32>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.make(r, f0, f1, f2, f3, st), st2 => lg.Frame(st, st2, [r], True{})):
  match f0 f1 f2 f3 st:
    case Some{v0} Some{v1} Some{v2} Some{v3} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      lg.frame.take(U32.is_zero(free), r, cell, Some{cell},
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})
    case Some{_} Some{_} Some{_} None{} _:
      Unit{}
    case Some{_} Some{_} None{} _ _:
      Unit{}
    case Some{_} None{} _ _ _:
      Unit{}
    case None{} _ _ _ _:
      Unit{}

def lg.frame.emit_of(ps: Maybe<&2, U32>, +v: U32, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.emit.of(ps, v, st), st2 => lg.Frame(st, st2, [], False{})):
  match ps st:
    case None{} _:
      Unit{}
    case Some{+p} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      (K.bool.and_i(Lg.Regs.kept(regs, regs, [], 0n), U32.is_le(next, next),
        lg.regs.kept_refl(regs, [], 0n), lg.u32.le_refl(next)),
       ({==}, Unit{}))

def lg.frame.emit_if(ok: Bool, +b: U32, +v: U32, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.emit.if(ok, b, v, st), st2 => lg.Frame(st, st2, [], False{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      lg.frame.emit_of(Cr.Cir.room(b, pages, lim), v,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})

def lg.frame.emit_v(v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.emit(v, st), st2 => lg.Frame(st, st2, [], False{})):
  match v st:
    case None{} _:
      Unit{}
    case Some{+x} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +lim, +input, +out, +outn}:
      +b = U32.add(Cr.Cir.at(next), outn)
      lg.frame.emit_if(U32.is_lt(next, 268435456) && U32.is_ge(b, outn), b, x,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, lim, input, out, outn})

def lg.frame.emit_in(in_func: Bool, +v: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.emit.in(in_func, v, st), st2 => lg.Frame(st, st2, [], in_func)):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      lg.frame.emit_v(Cr.Cir.eval.in(False{}, v, st), st)

def lg.frame.halt_in(in_func: Bool, +s: U32, +st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.halt.in(in_func, s, st), st2 => lg.Frame(st, st2, [], True{})):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def lg.frame.br_table(v: Maybe<&2, U32>, +n: Nat, +st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.br_table(v, n, st), st2 => lg.Frame(st, st2, [], True{})):
  match v:
    case None{}:
      Unit{}
    case Some{x}:
      lg.out.st_br_depth(Cr.Cir.br_table.target(n, x, 0n), st, st2 => lg.Frame(st, st2, [], True{}), lg.Frame.refl(st, [], True{}))

def lg.frame.then(o: Cr.Cir.Out, k: Cr.Cir.State -> Cr.Cir.Out, +st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  h1: lg.out.st(o, x => lg.Frame(st, x, ws, no_em)),
  h2: @+x: Cr.Cir.State -> lg.out.st(k(x), st2 => lg.Frame(x, st2, ws, no_em))) ->
  lg.out.st(Cr.Cir.exec.then(o, k), st2 => lg.Frame(st, st2, ws, no_em)):
  match o:
    case Cr.Cir.Out.next{+x}:
      lg.out.st_map(k(x), st2 => lg.Frame(x, st2, ws, no_em), st2 => lg.Frame(st, st2, ws, no_em),
        st2 => hx => lg.Frame.trans(st, x, st2, ws, no_em, h1, hx), h2(x))
    case Cr.Cir.Out.br{_, _}:
      h1
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.frame.if_of(z: Bool, -y: Unit -> Cr.Cir.Out, -n: Unit -> Cr.Cir.Out, +st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  hy: lg.out.st(y(Unit{}), st2 => lg.Frame(st, st2, ws, no_em)),
  hn: lg.out.st(n(Unit{}), st2 => lg.Frame(st, st2, ws, no_em))) ->
  lg.out.st(Cr.Cir.exec.if.of(z, y, n), st2 => lg.Frame(st, st2, ws, no_em)):
  match z:
    case False{}:
      hy
    case True{}:
      hn

def lg.frame.if(v: Maybe<&2, U32>, -y: Unit -> Cr.Cir.Out, -n: Unit -> Cr.Cir.Out, +st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  hy: lg.out.st(y(Unit{}), st2 => lg.Frame(st, st2, ws, no_em)),
  hn: lg.out.st(n(Unit{}), st2 => lg.Frame(st, st2, ws, no_em))) ->
  lg.out.st(Cr.Cir.exec.if(v, y, n), st2 => lg.Frame(st, st2, ws, no_em)):
  match v:
    case Some{x}:
      lg.frame.if_of(U32.is_zero(x), y, n, st, ws, no_em, hy, hn)
    case None{}:
      Unit{}

def lg.frame.arm(o: Cr.Cir.Out, +rem: Nat, k: Cr.Cir.State -> Cr.Cir.Out, +st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  h1: lg.out.st(o, x => lg.Frame(st, x, ws, no_em)),
  h2: @+x: Cr.Cir.State -> lg.out.st(k(x), st2 => lg.Frame(x, st2, ws, no_em))) ->
  lg.out.st(Cr.Cir.exec.arm(o, rem, k), st2 => lg.Frame(st, st2, ws, no_em)):
  match o:
    case Cr.Cir.Out.next{+x}:
      +ox : Cr.Cir.Out = k(x)
      lg.out.st_arm_after(ox, rem, st2 => lg.Frame(st, st2, ws, no_em),
        lg.out.st_map(ox, st2 => lg.Frame(x, st2, ws, no_em), st2 => lg.Frame(st, st2, ws, no_em),
          st2 => hx => lg.Frame.trans(st, x, st2, ws, no_em, h1, hx), h2(x)))
    case Cr.Cir.Out.br{0n, _}:
      h1
    case Cr.Cir.Out.br{1n+_, _}:
      h1
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.frame.sw(o: Cr.Cir.Out, k: Cr.Cir.State -> Cr.Cir.Out, +st: Cr.Cir.State, +ws: List<&2, Nat>, +no_em: Bool,
  h1: lg.out.st(o, x => lg.Frame(st, x, ws, no_em)),
  h2: @+x: Cr.Cir.State -> lg.out.st(k(x), st2 => lg.Frame(x, st2, ws, no_em))) ->
  lg.out.st(Cr.Cir.exec.switch_end(o, k), st2 => lg.Frame(st, st2, ws, no_em)):
  match o:
    case Cr.Cir.Out.next{+x}:
      +ox : Cr.Cir.Out = k(x)
      lg.out.st_exit_block(ox, st2 => lg.Frame(st, st2, ws, no_em),
        lg.out.st_map(ox, st2 => lg.Frame(x, st2, ws, no_em), st2 => lg.Frame(st, st2, ws, no_em),
          st2 => hx => lg.Frame.trans(st, x, st2, ws, no_em, h1, hx), h2(x)))
    case Cr.Cir.Out.br{0n, _}:
      h1
    case Cr.Cir.Out.br{1n+_, _}:
      h1
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def lg.frame.call_oom(is_oom: Bool, +st: Cr.Cir.State, +st2: Cr.Cir.State, +dsts: List<&2, Nat>,
  h: lg.Frame(st, st2, dsts, True{})) ->
  lg.out.st(Cr.Cir.exec.call.oom_check(is_oom, st2), x => lg.Frame(st, x, dsts, True{})):
  match is_oom:
    case True{}:
      Unit{}
    case False{}:
      h

def lg.frame.call_store(rs: Maybe<&2, List<&2, U32>>, +oz: Bool, +rvals: List<&2, U32>, st2: Cr.Cir.State,
  +st: Cr.Cir.State, +cr: List<&2, U32>, +dsts: List<&2, Nat>,
  +ecr: {Lg.St.regs(st) == cr : List<&2, U32>},
  hr: lg.regs.kept_maybe(rs, cr, dsts),
  +hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +hfx: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed},
  ho: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}) ->
  lg.out.st(Cr.Cir.exec.call.store(rs, oz, rvals, st2), x => lg.Frame(st, x, dsts, True{})):
  match rs st2:
    case Some{+regs2} Cr.Cir.State{_, +cells2, +free2, +next2, +first2, +image2, +pages2, +limit2, +input2, +out2, +outn2}:
      +sfin : Cr.Cir.State = Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}
      +hk = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), regs2, dsts, 0n), U32.is_le(Lg.St.next(st), next2),
        (%Equal.sym(List<&2, U32>, Lg.St.regs(st), cr, ecr) : {Lg.Regs.kept(_, regs2, dsts, 0n) == True{} : Bool}; hr), hnx)
      lg.frame.call_oom(Cr.Cir.call.is_oom_vals(oz, rvals), st, sfin, dsts, (hk, (hfx, ho)))
    case None{} _:
      Unit{}

def lg.frame.call_ret(rvals: Maybe<&2, List<&2, U32>>, +cr: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool, +st2: Cr.Cir.State,
  +st: Cr.Cir.State, +ecr: {Lg.St.regs(st) == cr : List<&2, U32>},
  +hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +hfx: {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed},
  ho: {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}) ->
  lg.out.st(Cr.Cir.exec.call.ret(rvals, cr, dsts, oz, st2), x => lg.Frame(st, x, dsts, True{})):
  match rvals:
    case None{}:
      Unit{}
    case Some{+vs}:
      lg.frame.call_store(Cr.Cir.regs.set_many(cr, dsts, vs), oz, vs, st2, st, cr, dsts, ecr,
        lg.regs.kept_set_many(cr, dsts, vs), hnx, hfx, ho)

def lg.out.st_oom_ok(ok: Bool, -P: Cr.Cir.State -> Type) -> lg.out.st(Cr.Cir.exec.call.oom_ok(ok), P):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def lg.frame.call_done(o: Cr.Cir.Out, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +cr: List<&2, U32>,
  +dsts: List<&2, Nat>, +oz: Bool, +st: Cr.Cir.State, +cst: Cr.Cir.State, +bws: List<&2, Nat>,
  +ecr: {Lg.St.regs(st) == cr : List<&2, U32>},
  +enx: {Lg.St.next(cst) == Lg.St.next(st) : U32},
  +efx: {Lg.St.fixed(cst) == Lg.St.fixed(st) : Lg.St.Fixed},
  +eout: {Lg.St.out(cst) == Lg.St.out(st) : List<&2, Word(8n)>},
  +eoutn: {Lg.St.outn(cst) == Lg.St.outn(st) : U32},
  hb: lg.out.st(o, st2 => lg.Frame(cst, st2, bws, True{}))) ->
  lg.out.st(Cr.Cir.exec.call.done(o, ret, oom, cr, dsts, oz), x => lg.Frame(st, x, dsts, True{})):
  match o:
    case Cr.Cir.Out.next{+st2}:
      match hb:
        case Tuple{hk, Tuple{hfx, Tuple{ho, hon}}}:
          +hnx0 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(cst), Lg.St.regs(st2), bws, 0n), U32.is_le(Lg.St.next(cst), Lg.St.next(st2)), hk)
          +hnx : {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool} = (%enx : {U32.is_le(_, Lg.St.next(st2)) == True{} : Bool}; hnx0)
          +hfx2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(cst), Lg.St.fixed(st), hfx, efx)
          +ho2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(cst), Lg.St.out(st), ho, eout)
          +hon2 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(cst), Lg.St.outn(st), hon, eoutn)
          lg.frame.call_ret(Cr.Cir.eval.many(True{}, ret, st2), cr, dsts, oz, st2, st, ecr, hnx, hfx2, (ho2, hon2))
    case Cr.Cir.Out.out_of_memory{}:
      lg.out.st_oom_ok(oz && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, cr), dsts),
        x => lg.Frame(st, x, dsts, True{}))
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}

def lg.frame.call_run(ok: Bool, +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +vals: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool, st: Cr.Cir.State, +fp: Nat, +funcs: List<&2, Cr.Cir.Func>,
  ih: @+b: Cr.Cir.Stmt -> @+cst: Cr.Cir.State ->
    lg.out.st(Cr.Cir.exec.go(fp, funcs, True{}, b, cst), st2 => lg.Frame(cst, st2, Lg.Cir.writes(b), True{}))) ->
  lg.out.st(Cr.Cir.exec.call.run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, b => cst => Cr.Cir.exec.go(fp, funcs, True{}, b, cst)),
    x => lg.Frame(st, x, dsts, True{})):
  match ok st:
    case False{} _:
      Unit{}
    case True{} Cr.Cir.State{+cr, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +cregs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))
      +cst : Cr.Cir.State = Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}
      +s0 : Cr.Cir.State = Cr.Cir.State{cr, cells, free, next, first, image, pages, limit, input, out, outn}
      lg.frame.call_done(Cr.Cir.exec.go(fp, funcs, True{}, body, cst), ret, oom, cr, dsts, oz, s0, cst, Lg.Cir.writes(body),
        {==}, {==}, {==}, {==}, {==}, ih(body, cst))

def lg.frame.call_of(mf: Maybe<&2, Cr.Cir.Func>, mvals: Maybe<&2, List<&2, U32>>, +dsts: List<&2, Nat>, +oz: Bool,
  +st: Cr.Cir.State, +fp: Nat, +funcs: List<&2, Cr.Cir.Func>,
  ih: @+b: Cr.Cir.Stmt -> @+cst: Cr.Cir.State ->
    lg.out.st(Cr.Cir.exec.go(fp, funcs, True{}, b, cst), st2 => lg.Frame(cst, st2, Lg.Cir.writes(b), True{}))) ->
  lg.out.st(Cr.Cir.exec.call.of(mf, mvals, dsts, oz, st, b => cst => Cr.Cir.exec.go(fp, funcs, True{}, b, cst)),
    x => lg.Frame(st, x, dsts, True{})):
  match mf mvals:
    case Some{Cr.Cir.Func{+p, +regs, +body, +ret, +oom}} Some{+vals}:
      +ok = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) &&
            Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      lg.frame.call_run(ok, p, regs, body, ret, oom, vals, dsts, oz, st, fp, funcs, ih)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

def lg.frame.go(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  lg.out.st(Cr.Cir.exec.go(f, funcs, in_func, s, st),
    st2 => lg.Frame(st, st2, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func)):
  match f s:
    case 0n Cr.Cir.Stmt.nop{}:
      lg.Frame.refl(st, [], True{})
    case 0n Cr.Cir.Stmt.set{r, e1}:
      lg.frame.set(r, Cr.Cir.eval.in(in_func, e1, st), st)
    case 0n Cr.Cir.Stmt.store{k, c, v}:
      lg.frame.store(k, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)
    case 0n Cr.Cir.Stmt.alloc{r}:
      lg.frame.alloc(r, st)
    case 0n Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      lg.frame.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
        Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st)
    case 0n Cr.Cir.Stmt.release{c}:
      lg.frame.release(Cr.Cir.eval.in(in_func, c, st), st)
    case 0n Cr.Cir.Stmt.emit{v}:
      lg.frame.emit_in(in_func, v, st)
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b))
      +ne = Bool.not(Lg.Cir.emits(a) || Lg.Cir.emits(b)) || in_func
      lg.frame.then(Cr.Cir.exec.go(0n, funcs, in_func, a, st), t => Cr.Cir.exec.go(0n, funcs, in_func, b, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, a, st),
          x => lg.Frame(st, x, Lg.Cir.writes(a), Bool.not(Lg.Cir.emits(a)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(a), Lg.Cir.writes(b), Lg.Cir.emits(a), Lg.Cir.emits(b), in_func, h),
          lg.frame.go(0n, funcs, in_func, a, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, b, x),
          y => lg.Frame(x, y, Lg.Cir.writes(b), Bool.not(Lg.Cir.emits(b)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(a), Lg.Cir.writes(b), Lg.Cir.emits(a), Lg.Cir.emits(b), in_func, h),
          lg.frame.go(0n, funcs, in_func, b, x)))
    case 0n Cr.Cir.Stmt.if{c, +t, +e1}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(t), Lg.Cir.writes(e1))
      +ne = Bool.not(Lg.Cir.emits(t) || Lg.Cir.emits(e1)) || in_func
      lg.out.st_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e1, st)),
        st2 => lg.Frame(st, st2, ws, ne),
        lg.frame.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e1, st), st, ws, ne,
          lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, t, st),
            x => lg.Frame(st, x, Lg.Cir.writes(t), Bool.not(Lg.Cir.emits(t)) || in_func),
            x => lg.Frame(st, x, ws, ne),
            x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(t), Lg.Cir.writes(e1), Lg.Cir.emits(t), Lg.Cir.emits(e1), in_func, h),
            lg.frame.go(0n, funcs, in_func, t, st)),
          lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, e1, st),
            x => lg.Frame(st, x, Lg.Cir.writes(e1), Bool.not(Lg.Cir.emits(e1)) || in_func),
            x => lg.Frame(st, x, ws, ne),
            x => h => lg.Frame.app_r(st, x, Lg.Cir.writes(t), Lg.Cir.writes(e1), Lg.Cir.emits(t), Lg.Cir.emits(e1), in_func, h),
            lg.frame.go(0n, funcs, in_func, e1, st))))
    case 0n Cr.Cir.Stmt.br_table{e1, n}:
      lg.frame.br_table(Cr.Cir.eval.in(in_func, e1, st), n, st)
    case 0n Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(inner), Lg.Cir.writes(body))
      +ne = Bool.not(Lg.Cir.emits(inner) || Lg.Cir.emits(body)) || in_func
      lg.frame.arm(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(0n, funcs, in_func, body, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, inner, st),
          x => lg.Frame(st, x, Lg.Cir.writes(inner), Bool.not(Lg.Cir.emits(inner)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(inner), Lg.Cir.writes(body), Lg.Cir.emits(inner), Lg.Cir.emits(body), in_func, h),
          lg.frame.go(0n, funcs, in_func, inner, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, body, x),
          y => lg.Frame(x, y, Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(inner), Lg.Cir.writes(body), Lg.Cir.emits(inner), Lg.Cir.emits(body), in_func, h),
          lg.frame.go(0n, funcs, in_func, body, x)))
    case 0n Cr.Cir.Stmt.switch_end{+inner, +other}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(inner), Lg.Cir.writes(other))
      +ne = Bool.not(Lg.Cir.emits(inner) || Lg.Cir.emits(other)) || in_func
      lg.frame.sw(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), t => Cr.Cir.exec.go(0n, funcs, in_func, other, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, inner, st),
          x => lg.Frame(st, x, Lg.Cir.writes(inner), Bool.not(Lg.Cir.emits(inner)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(inner), Lg.Cir.writes(other), Lg.Cir.emits(inner), Lg.Cir.emits(other), in_func, h),
          lg.frame.go(0n, funcs, in_func, inner, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(0n, funcs, in_func, other, x),
          y => lg.Frame(x, y, Lg.Cir.writes(other), Bool.not(Lg.Cir.emits(other)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(inner), Lg.Cir.writes(other), Lg.Cir.emits(inner), Lg.Cir.emits(other), in_func, h),
          lg.frame.go(0n, funcs, in_func, other, x)))
    case 0n Cr.Cir.Stmt.while{_, _}:
      Unit{}
    case 0n Cr.Cir.Stmt.call{_, _, _, _}:
      Unit{}
    case 0n Cr.Cir.Stmt.halt{k}:
      lg.frame.halt_in(in_func, k, st)
    case 1n+fp Cr.Cir.Stmt.nop{}:
      lg.Frame.refl(st, [], True{})
    case 1n+fp Cr.Cir.Stmt.set{r, e1}:
      lg.frame.set(r, Cr.Cir.eval.in(in_func, e1, st), st)
    case 1n+fp Cr.Cir.Stmt.store{k, c, v}:
      lg.frame.store(k, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)
    case 1n+fp Cr.Cir.Stmt.alloc{r}:
      lg.frame.alloc(r, st)
    case 1n+fp Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      lg.frame.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
        Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st)
    case 1n+fp Cr.Cir.Stmt.release{c}:
      lg.frame.release(Cr.Cir.eval.in(in_func, c, st), st)
    case 1n+fp Cr.Cir.Stmt.emit{v}:
      lg.frame.emit_in(in_func, v, st)
    case 1n+fp Cr.Cir.Stmt.seq{+a, +b}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b))
      +ne = Bool.not(Lg.Cir.emits(a) || Lg.Cir.emits(b)) || in_func
      lg.frame.then(Cr.Cir.exec.go(1n+fp, funcs, in_func, a, st), t => Cr.Cir.exec.go(1n+fp, funcs, in_func, b, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, a, st),
          x => lg.Frame(st, x, Lg.Cir.writes(a), Bool.not(Lg.Cir.emits(a)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(a), Lg.Cir.writes(b), Lg.Cir.emits(a), Lg.Cir.emits(b), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, a, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, b, x),
          y => lg.Frame(x, y, Lg.Cir.writes(b), Bool.not(Lg.Cir.emits(b)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(a), Lg.Cir.writes(b), Lg.Cir.emits(a), Lg.Cir.emits(b), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, b, x)))
    case 1n+fp Cr.Cir.Stmt.if{c, +t, +e1}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(t), Lg.Cir.writes(e1))
      +ne = Bool.not(Lg.Cir.emits(t) || Lg.Cir.emits(e1)) || in_func
      lg.out.st_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(1n+fp, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+fp, funcs, in_func, e1, st)),
        st2 => lg.Frame(st, st2, ws, ne),
        lg.frame.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(1n+fp, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+fp, funcs, in_func, e1, st), st, ws, ne,
          lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, t, st),
            x => lg.Frame(st, x, Lg.Cir.writes(t), Bool.not(Lg.Cir.emits(t)) || in_func),
            x => lg.Frame(st, x, ws, ne),
            x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(t), Lg.Cir.writes(e1), Lg.Cir.emits(t), Lg.Cir.emits(e1), in_func, h),
            lg.frame.go(1n+fp, funcs, in_func, t, st)),
          lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, e1, st),
            x => lg.Frame(st, x, Lg.Cir.writes(e1), Bool.not(Lg.Cir.emits(e1)) || in_func),
            x => lg.Frame(st, x, ws, ne),
            x => h => lg.Frame.app_r(st, x, Lg.Cir.writes(t), Lg.Cir.writes(e1), Lg.Cir.emits(t), Lg.Cir.emits(e1), in_func, h),
            lg.frame.go(1n+fp, funcs, in_func, e1, st))))
    case 1n+fp Cr.Cir.Stmt.br_table{e1, n}:
      lg.frame.br_table(Cr.Cir.eval.in(in_func, e1, st), n, st)
    case 1n+fp Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(inner), Lg.Cir.writes(body))
      +ne = Bool.not(Lg.Cir.emits(inner) || Lg.Cir.emits(body)) || in_func
      lg.frame.arm(Cr.Cir.exec.go(1n+fp, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(1n+fp, funcs, in_func, body, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, inner, st),
          x => lg.Frame(st, x, Lg.Cir.writes(inner), Bool.not(Lg.Cir.emits(inner)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(inner), Lg.Cir.writes(body), Lg.Cir.emits(inner), Lg.Cir.emits(body), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, inner, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, body, x),
          y => lg.Frame(x, y, Lg.Cir.writes(body), Bool.not(Lg.Cir.emits(body)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(inner), Lg.Cir.writes(body), Lg.Cir.emits(inner), Lg.Cir.emits(body), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, body, x)))
    case 1n+fp Cr.Cir.Stmt.switch_end{+inner, +other}:
      +ws = List.append(&2, Nat, Lg.Cir.writes(inner), Lg.Cir.writes(other))
      +ne = Bool.not(Lg.Cir.emits(inner) || Lg.Cir.emits(other)) || in_func
      lg.frame.sw(Cr.Cir.exec.go(1n+fp, funcs, in_func, inner, st), t => Cr.Cir.exec.go(1n+fp, funcs, in_func, other, t), st, ws, ne,
        lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, inner, st),
          x => lg.Frame(st, x, Lg.Cir.writes(inner), Bool.not(Lg.Cir.emits(inner)) || in_func),
          x => lg.Frame(st, x, ws, ne),
          x => h => lg.Frame.app_l(st, x, Lg.Cir.writes(inner), Lg.Cir.writes(other), Lg.Cir.emits(inner), Lg.Cir.emits(other), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, inner, st)),
        x => lg.out.st_map(Cr.Cir.exec.go(1n+fp, funcs, in_func, other, x),
          y => lg.Frame(x, y, Lg.Cir.writes(other), Bool.not(Lg.Cir.emits(other)) || in_func),
          y => lg.Frame(x, y, ws, ne),
          y => h => lg.Frame.app_r(x, y, Lg.Cir.writes(inner), Lg.Cir.writes(other), Lg.Cir.emits(inner), Lg.Cir.emits(other), in_func, h),
          lg.frame.go(1n+fp, funcs, in_func, other, x)))
    case 1n+fp Cr.Cir.Stmt.while{+c, +body}:
      +ws = Lg.Cir.writes(body)
      +ne = Bool.not(Lg.Cir.emits(body)) || in_func
      lg.frame.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(fp, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st}, st, ws, ne,
        lg.frame.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(fp, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(fp, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t), st, ws, ne,
          lg.out.st_no_br(Cr.Cir.exec.go(fp, funcs, in_func, body, st),
            x => lg.Frame(st, x, ws, ne), lg.frame.go(fp, funcs, in_func, body, st)),
          x => lg.frame.go(fp, funcs, in_func, Cr.Cir.Stmt.while{c, body}, x)),
        lg.Frame.refl(st, ws, ne))
    case 1n+fp Cr.Cir.Stmt.call{fn, args, +dsts, +oz}:
      lg.frame.call_of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(in_func, args, st),
        dsts, oz, st, fp, funcs,
        b => cst =>
          (%lg.no_em_true(Bool.not(Lg.Cir.emits(b))) :
            lg.out.st(Cr.Cir.exec.go(fp, funcs, True{}, b, cst), st2 => lg.Frame(cst, st2, Lg.Cir.writes(b), _));
            lg.frame.go(fp, funcs, True{}, b, cst)))
    case 1n+fp Cr.Cir.Stmt.halt{k}:
      lg.frame.halt_in(in_func, k, st)

def lg.Frame.kept(-st: Cr.Cir.State, -st2: Cr.Cir.State, -ws: List<&2, Nat>, -no_em: Bool, h: lg.Frame(st, st2, ws, no_em)) ->
  {Lg.St.kept(st, st2, ws) == True{} : Bool}:
  match h:
    case Tuple{hk, _}:
      hk

def lg.Frame.fixed(-st: Cr.Cir.State, -st2: Cr.Cir.State, -ws: List<&2, Nat>, -no_em: Bool, h: lg.Frame(st, st2, ws, no_em)) ->
  {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}:
  match h:
    case Tuple{_, Tuple{hf, _}}:
      hf

def lg.Frame.out(-st: Cr.Cir.State, -st2: Cr.Cir.State, -ws: List<&2, Nat>, +no_em: Bool, h: lg.Frame(st, st2, ws, no_em)) ->
  Bool.pick(Type, no_em, {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, Unit):
  match h:
    case Tuple{_, Tuple{_, ho}}:
      ho

def lg.frame.kept.go(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.go(f, funcs, in_func, s, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, Lg.Cir.writes(s)) == True{} : Bool}:
  lg.Frame.kept(st, st2, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func,
    lg.out.st_next(Cr.Cir.exec.go(f, funcs, in_func, s, st), st2,
      x => lg.Frame(st, x, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func), e, lg.frame.go(f, funcs, in_func, s, st)))

def Lg.frame.regs.go(f, funcs, in_func, s, st, st2, r, e, w):
  match st st2:
    case Cr.Cir.State{+regs1, +c1, +fr1, +n1, +f1, +i1, +p1, +l1, +in1, +o1, +on1} Cr.Cir.State{+regs2, +c2, +fr2, +n2, +f2, +i2, +p2, +l2, +in2, +o2, +on2}:
      +s1 : Cr.Cir.State = Cr.Cir.State{regs1, c1, fr1, n1, f1, i1, p1, l1, in1, o1, on1}
      +s2 : Cr.Cir.State = Cr.Cir.State{regs2, c2, fr2, n2, f2, i2, p2, l2, in2, o2, on2}
      +hk = K.bool.and_l(Lg.Regs.kept(regs1, regs2, Lg.Cir.writes(s), 0n),
        U32.is_le(n1, n2), lg.frame.kept.go(f, funcs, in_func, s, s1, s2, e))
      lg.regs.kept_get(regs1, regs2, Lg.Cir.writes(s), 0n, r, hk, w)

def Lg.frame.regs(f, s, st, st2, r, e, w):
  Lg.frame.regs.go(f, [], False{}, s, st, st2, r, e, w)

def Lg.frame.fixed.go(f, funcs, in_func, s, st, st2, e):
  lg.Frame.fixed(st, st2, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func,
    lg.out.st_next(Cr.Cir.exec.go(f, funcs, in_func, s, st), st2,
      x => lg.Frame(st, x, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func), e, lg.frame.go(f, funcs, in_func, s, st)))

def Lg.frame.fixed(f, s, st, st2, e):
  Lg.frame.fixed.go(f, [], False{}, s, st, st2, e)

def lg.frame.out.go(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.go(f, funcs, in_func, s, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +ne: {Lg.Cir.emits(s) == False{} : Bool}) ->
  {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  %ne : Bool.pick(Type, Bool.not(_) || in_func,
    {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, Unit)
  lg.Frame.out(st, st2, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func,
    lg.out.st_next(Cr.Cir.exec.go(f, funcs, in_func, s, st), st2,
      x => lg.Frame(st, x, Lg.Cir.writes(s), Bool.not(Lg.Cir.emits(s)) || in_func), e, lg.frame.go(f, funcs, in_func, s, st)))

# an if's branch, by z = U32.is_zero of its condition
def lg.if.of(z: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, z, n, y), st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(f, funcs, in_func, y, st), u => Cr.Cir.exec.go(f, funcs, in_func, n, st))), Lg.Lim(st), b, Q, H):
  match z:
    case False{}:
      lg.out.no_br_ok(Cr.Cir.exec.go(f, funcs, in_func, y, st), Lg.Lim(st), b, Q, H, ok)
    case True{}:
      lg.out.no_br_ok(Cr.Cir.exec.go(f, funcs, in_func, n, st), Lg.Lim(st), b, Q, H, ok)

def lg.if.ok(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, -c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +e: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), n, y), st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st), Lg.Lim(st), b, Q, H):
  match f:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, e) :
        Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(0n, funcs, in_func, y, st), u => Cr.Cir.exec.go(0n, funcs, in_func, n, st))), Lg.Lim(st), b, Q, H)
      lg.if.of(U32.is_zero(v), 0n, funcs, in_func, y, n, st, b, Q, H, ok)
    case 1n+p:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, e) :
        Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(1n+p, funcs, in_func, y, st), u => Cr.Cir.exec.go(1n+p, funcs, in_func, n, st))), Lg.Lim(st), b, Q, H)
      lg.if.of(U32.is_zero(v), 1n+p, funcs, in_func, y, n, st, b, Q, H, ok)

def Lg.tot.if.go(funcs, in_func, c, y, n, st, b, Q, H, v, e, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.if.ok(f, funcs, in_func, c, y, n, st, b, Q, H, v, e, ok))

def Lg.tot.if(c, y, n, st, b, Q, H, v, e, t):
  Lg.tot.if.go([], False{}, c, y, n, st, b, Q, H, v, e, t)

def Lg.tot.wk.go(funcs, in_func, s, st, b, b2, Q, Q2, H, H2, hb, hq, hh, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.ok.wk(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, b2, Q, Q2, H, H2, hb, hq, hh, ok))

def Lg.tot.wk(s, st, b, b2, Q, Q2, H, H2, hb, hq, hh, t):
  Lg.tot.wk.go([], False{}, s, st, b, b2, Q, Q2, H, H2, hb, hq, hh, t)

def lg.seq.eq(+f1: Nat, +f2: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +x: Cr.Cir.State,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out},
  +d2: {Lg.Out.done(Cr.Cir.exec.go(f2, funcs, in_func, c, x)) == True{} : Bool}) ->
  {Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st) == Cr.Cir.exec.go(f2, funcs, in_func, c, x) : Cr.Cir.Out}:
  +ea = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, a, st), Cr.Cir.exec.go(f1, funcs, in_func, a, st), Cr.Cir.Out.next{x},
    Lg.exec.more.go(f1, f2, funcs, in_func, a, st,
      Equal.cong(Cr.Cir.Out, Bool, o => Lg.Out.done(o), Cr.Cir.exec.go(f1, funcs, in_func, a, st), Cr.Cir.Out.next{x}, eq)), eq)
  +e2 = Equal.cong(Cr.Cir.Out, Cr.Cir.Out, o => Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, c, t)),
    Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, a, st), Cr.Cir.Out.next{x}, ea)
  +e3 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, c, x), Cr.Cir.exec.go(Nat.add(f2, f1), funcs, in_func, c, x), Cr.Cir.exec.go(f2, funcs, in_func, c, x),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec.go(g, funcs, in_func, c, x), Nat.add(f1, f2), Nat.add(f2, f1), lg.add_comm(f1, f2)),
    Lg.exec.more.go(f2, f1, funcs, in_func, c, x, d2))
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, c, x), Cr.Cir.exec.go(f2, funcs, in_func, c, x),
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
      Cr.Cir.exec.then(Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, a, st), t => Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, c, t)),
      Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, c, x),
      lg.exec.seq.go(Nat.add(f1, f2), funcs, in_func, a, c, st), e2),
    e3)

def lg.seq.stop(+f1: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +o: Cr.Cir.Out,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st) == Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)) : Cr.Cir.Out}:
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.then(Cr.Cir.exec.go(f1, funcs, in_func, a, st), t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)),
    Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)), lg.exec.seq.go(f1, funcs, in_func, a, c, st),
    Equal.cong(Cr.Cir.Out, Cr.Cir.Out, p => Cr.Cir.exec.then(p, t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)),
      Cr.Cir.exec.go(f1, funcs, in_func, a, st), o, eq))

def lg.seq.next(+f1: Nat, +f2: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +x: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out},
  +d2: {Lg.Out.done(Cr.Cir.exec.go(f2, funcs, in_func, c, x)) == True{} : Bool},
  ok2: Lg.Ok(Cr.Cir.exec.go(f2, funcs, in_func, c, x), Lg.Lim(x), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f1, f2), funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.go(f2, funcs, in_func, c, x), lg.seq.eq(f1, f2, funcs, in_func, a, c, st, x, eq, d2)) :
    Lg.Ok(_, Lg.Lim(st), b, Q, H)
  %lg.lim.eq(x, st, Lg.frame.fixed.go(f1, funcs, in_func, a, st, x, eq)) : Lg.Ok(Cr.Cir.exec.go(f2, funcs, in_func, c, x), _, b, Q, H)
  ok2

def lg.seq.halt(+f1: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +k: U32, +x: Cr.Cir.State,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == Cr.Cir.Out.halt{k, x} : Cr.Cir.Out}, ok: H(k, x)) ->
  Lg.Ok(Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.then(Cr.Cir.Out.halt{k, x}, t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)),
    lg.seq.stop(f1, funcs, in_func, a, c, st, Cr.Cir.Out.halt{k, x}, eq)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
  ok

def lg.seq.oom(+f1: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  +ok: {Nat.is_lt(Lg.Lim(st), b) == True{} : Bool}) ->
  Lg.Ok(Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f1, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st),
    Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec.go(f1, funcs, in_func, c, t)),
    lg.seq.stop(f1, funcs, in_func, a, c, st, Cr.Cir.Out.out_of_memory{}, eq)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
  ok

def lg.seq.pair(+f1: Nat, +f2: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +x: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out},
  p: {Lg.Out.done(Cr.Cir.exec.go(f2, funcs, in_func, c, x)) == True{} : Bool} & Lg.Ok(Cr.Cir.exec.go(f2, funcs, in_func, c, x), Lg.Lim(x), b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  match p:
    case Tuple{+d2, ok2}:
      (Nat.add(f1, f2), lg.seq.next(f1, f2, funcs, in_func, a, c, st, x, b, Q, H, eq, d2, ok2))

def lg.seq.go(o: Cr.Cir.Out, +f1: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eq: {Cr.Cir.exec.go(f1, funcs, in_func, a, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(o, Lg.Lim(st), b, x => Lg.Tot.go(funcs, in_func, c, x, b, Q, H), H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  match o:
    case Cr.Cir.Out.next{+x}:
      match ok:
        case Tuple{+f2, ok2}:
          lg.seq.pair(f1, f2, funcs, in_func, a, c, st, x, b, Q, H, eq,
            lg.ok.done(Cr.Cir.exec.go(f2, funcs, in_func, c, x), Lg.Lim(x), b, Q, H, ok2))
    case Cr.Cir.Out.br{_, _}:
      match ok:
    case Cr.Cir.Out.halt{+k, +x}:
      (f1, lg.seq.halt(f1, funcs, in_func, a, c, st, b, Q, H, k, x, eq, ok))
    case Cr.Cir.Out.out_of_memory{}:
      (f1, lg.seq.oom(f1, funcs, in_func, a, c, st, b, Q, H, eq, ok))
    case Cr.Cir.Out.trap{}:
      match ok:
    case Cr.Cir.Out.not_done{}:
      match ok:

def Lg.tot.seq.go(funcs, in_func, a, c, st, b, Q, H, t):
  match t:
    case Tuple{+f1, ok1}:
      lg.seq.go(Cr.Cir.exec.go(f1, funcs, in_func, a, st), f1, funcs, in_func, a, c, st, b, Q, H, {==}, ok1)

def Lg.tot.seq(a, c, st, b, Q, H, t):
  Lg.tot.seq.go([], False{}, a, c, st, b, Q, H, t)

def lg.store.go(+f: Nat, +k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>}, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.exec.store(k, Cr.Cir.eval(c, st), Cr.Cir.eval(e, st), st) == Cr.Cir.Out.next{Lg.St.store(st, k, i, v)} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, s0), Some{i}, hc) :
        {Cr.Cir.exec.store(k, _, Cr.Cir.eval(e, s0), s0) == Cr.Cir.Out.next{Lg.St.store(s0, k, i, v)} : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, s0), Some{v}, he) :
        {Cr.Cir.exec.store(k, Some{i}, _, s0) == Cr.Cir.Out.next{Lg.St.store(s0, k, i, v)} : Cr.Cir.Out}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.exec.store.if(_, k, i, v, s0) == Cr.Cir.Out.next{Lg.St.store(s0, k, i, v)} : Cr.Cir.Out}
      {==}

def lg.set.go(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Cr.Cir.exec.set(r, Cr.Cir.eval(e, st), st) == Cr.Cir.Out.next{Lg.St.set(st, r, v)} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, s0), Some{v}, he) :
        {Cr.Cir.exec.set(r, _, s0) == Cr.Cir.Out.next{Lg.St.set(s0, r, v)} : Cr.Cir.Out}
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s0) == Cr.Cir.Out.next{Lg.St.set(s0, r, v)} : Cr.Cir.Out}
      {==}

def Lg.exec.set(f, r, e, st, v, he, hr):
  match f:
    case 0n:
      lg.set.go(r, e, st, v, he, hr)
    case 1n+p:
      lg.set.go(r, e, st, v, he, hr)

def Lg.exec.store(f, k, c, e, st, i, v, hc, he, hi):
  match f:
    case 0n:
      lg.store.go(0n, k, c, e, st, i, v, hc, he, hi)
    case 1n+p:
      lg.store.go(1n+p, k, c, e, st, i, v, hc, he, hi)

# Arithmetic for alloc and emit
# -----------------------------

# lazy order: a <= b as a witness d with d + a = b (never evaluates closed big Nats in types)
def lg.Le.eq(a: Nat, b: Nat, d: Nat) -> Type:
  {Nat.add(d, a) == b : Nat}

def lg.Le(a: Nat, b: Nat) -> Type:
  &d:Nat -> lg.Le.eq(a, b, d)

def lg.Le.refl(+a: Nat) -> lg.Le(a, a):
  (0n, {==})

def lg.Le.succ_both(+a: Nat, +b: Nat, h: lg.Le(a, b)) -> lg.Le(1n+a, 1n+b):
  match h:
    case Tuple{+d, e}:
      (d, Equal.trans(Nat, Nat.add(d, 1n+a), 1n+Nat.add(d, a), 1n+b,
        N.add_succ_r(d, a), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, a), b, e)))

def lg.Le.of_N(+a: Nat, +b: Nat, h: N.Le(a, b)) -> lg.Le(a, b):
  match a b:
    case 0n _:
      (b, N.add_zero(b))
    case 1n+p 0n:
      Empty.absurd(lg.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      lg.Le.succ_both(p, q, lg.Le.of_N(p, q, h))

def lg.Le.rw_l(-a: Nat, -a2: Nat, -b: Nat, e: {a == a2 : Nat}, h: lg.Le(a, b)) -> lg.Le(a2, b):
  %e : lg.Le(_, b)
  h

def lg.Le.rw_r(-a: Nat, -b: Nat, -b2: Nat, e: {b == b2 : Nat}, h: lg.Le(a, b)) -> lg.Le(a, b2):
  %e : lg.Le(a, _)
  h

def lg.Le.trans(+a: Nat, +b: Nat, +c: Nat, h1: lg.Le(a, b), h2: lg.Le(b, c)) -> lg.Le(a, c):
  match h1 h2:
    case Tuple{+d1, e1} Tuple{+d2, e2}:
      (Nat.add(d2, d1),
        Equal.trans(Nat, Nat.add(Nat.add(d2, d1), a), Nat.add(d2, b), c,
          Equal.trans(Nat, Nat.add(Nat.add(d2, d1), a), Nat.add(d2, Nat.add(d1, a)), Nat.add(d2, b),
            N.add_assoc(d2, d1, a), Equal.cong(Nat, Nat, z => Nat.add(d2, z), Nat.add(d1, a), b, e1)),
          e2))

def lg.Le.add_r(+a: Nat, +b: Nat) -> lg.Le(a, Nat.add(a, b)):
  (b, lg.add_comm(b, a))

def lg.Le.add_l(+b: Nat, +a: Nat) -> lg.Le(a, Nat.add(b, a)):
  (b, {==})

def lg.Le.add_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: lg.Le(a, b), h2: lg.Le(c, d)) ->
  lg.Le(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case Tuple{+d1, e1} Tuple{+d2, e2}:
      +ea = Equal.trans(Nat, Nat.add(Nat.add(d1, d2), Nat.add(a, c)),
        Nat.add(d1, Nat.add(a, Nat.add(d2, c))),
        Nat.add(Nat.add(d1, a), Nat.add(d2, c)),
        Equal.trans(Nat, Nat.add(Nat.add(d1, d2), Nat.add(a, c)),
          Nat.add(d1, Nat.add(d2, Nat.add(a, c))),
          Nat.add(d1, Nat.add(a, Nat.add(d2, c))),
          N.add_assoc(d1, d2, Nat.add(a, c)),
          Equal.cong(Nat, Nat, z => Nat.add(d1, z), Nat.add(d2, Nat.add(a, c)), Nat.add(a, Nat.add(d2, c)),
            N.add_swap(d2, a, c))),
        Equal.sym(Nat, Nat.add(Nat.add(d1, a), Nat.add(d2, c)), Nat.add(d1, Nat.add(a, Nat.add(d2, c))),
          N.add_assoc(d1, a, Nat.add(d2, c))))
      (Nat.add(d1, d2),
        Equal.trans(Nat, Nat.add(Nat.add(d1, d2), Nat.add(a, c)), Nat.add(Nat.add(d1, a), Nat.add(d2, c)), Nat.add(b, d), ea,
          Equal.trans(Nat, Nat.add(Nat.add(d1, a), Nat.add(d2, c)), Nat.add(b, Nat.add(d2, c)), Nat.add(b, d),
            Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(d2, c)), Nat.add(d1, a), b, e1),
            Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(d2, c), d, e2))))

def lg.mul_add_l(+a: Nat, +b: Nat, +x: Nat) -> {Nat.add(Nat.mul(a, x), Nat.mul(b, x)) == Nat.mul(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %lg.mul_add_l(p, b, x) : {Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)) == Nat.add(x, _) : Nat}
      N.add_assoc(x, Nat.mul(p, x), Nat.mul(b, x))

def lg.mul_add_r(+a: Nat, +x: Nat, +y: Nat) -> {Nat.mul(a, Nat.add(x, y)) == Nat.add(Nat.mul(a, x), Nat.mul(a, y)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(x, y), z),
        Nat.mul(p, Nat.add(x, y)), Nat.add(Nat.mul(p, x), Nat.mul(p, y)), lg.mul_add_r(p, x, y))
      +e2 = N.add_assoc(x, y, Nat.add(Nat.mul(p, x), Nat.mul(p, y)))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(x, z),
        Nat.add(y, Nat.add(Nat.mul(p, x), Nat.mul(p, y))),
        Nat.add(Nat.mul(p, x), Nat.add(y, Nat.mul(p, y))),
        N.add_swap(y, Nat.mul(p, x), Nat.mul(p, y)))
      +e4 = Equal.sym(Nat, Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.add(y, Nat.mul(p, y))),
        Nat.add(x, Nat.add(Nat.mul(p, x), Nat.add(y, Nat.mul(p, y)))),
        N.add_assoc(x, Nat.mul(p, x), Nat.add(y, Nat.mul(p, y))))
      Equal.trans(Nat, Nat.mul(1n+p, Nat.add(x, y)), Nat.add(x, Nat.add(Nat.mul(p, x), Nat.add(y, Nat.mul(p, y)))),
        Nat.add(Nat.mul(1n+p, x), Nat.mul(1n+p, y)),
        Equal.trans(Nat, Nat.mul(1n+p, Nat.add(x, y)), Nat.add(x, Nat.add(y, Nat.add(Nat.mul(p, x), Nat.mul(p, y)))),
          Nat.add(x, Nat.add(Nat.mul(p, x), Nat.add(y, Nat.mul(p, y)))),
          Equal.trans(Nat, Nat.mul(1n+p, Nat.add(x, y)), Nat.add(Nat.add(x, y), Nat.add(Nat.mul(p, x), Nat.mul(p, y))),
            Nat.add(x, Nat.add(y, Nat.add(Nat.mul(p, x), Nat.mul(p, y)))), e1, e2), e3), e4)

def lg.Le.mul_mono_r(+k: Nat, +a: Nat, +b: Nat, h: lg.Le(a, b)) -> lg.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match h:
    case Tuple{+d, e}:
      (Nat.mul(k, d),
        Equal.trans(Nat, Nat.add(Nat.mul(k, d), Nat.mul(k, a)), Nat.mul(k, Nat.add(d, a)), Nat.mul(k, b),
          Equal.sym(Nat, Nat.mul(k, Nat.add(d, a)), Nat.add(Nat.mul(k, d), Nat.mul(k, a)), lg.mul_add_r(k, d, a)),
          Equal.cong(Nat, Nat, z => Nat.mul(k, z), Nat.add(d, a), b, e)))

def lg.nat.lt_add_succ(+a: Nat, +d: Nat) -> {Nat.is_lt(a, Nat.add(d, 1n+a)) == True{} : Bool}:
  match a:
    case 0n:
      %Equal.sym(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), N.add_succ_r(d, 0n)) : {Nat.is_lt(0n, _) == True{} : Bool}
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.add(d, 2n+p), 1n+Nat.add(d, 1n+p), N.add_succ_r(d, 1n+p)) : {Nat.is_lt(1n+p, _) == True{} : Bool}
      lg.nat.lt_add_succ(p, d)

def lg.Le.to_lt(+a: Nat, +b: Nat, h: lg.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match h:
    case Tuple{+d, e}:
      %e : {Nat.is_lt(a, _) == True{} : Bool}
      lg.nat.lt_add_succ(a, d)

def lg.D_mono(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      N.double_mono(N.D(p, a), N.D(p, b), lg.D_mono(p, a, b, h))

def lg.D_double(+k: Nat, +x: Nat) -> {N.D(k, Nat.double(x)) == Nat.double(N.D(k, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %lg.D_double(p, x) : {Nat.double(N.D(p, Nat.double(x))) == Nat.double(_) : Nat}
      {==}

def lg.cmp.rel_gt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_le(c) == False{} : Bool}) -> N.Le(1n+y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(1n+y, x), e)
    case EQ{}:
      K.bool.tf(N.Le(1n+y, x), e)
    case GT{}:
      h

def lg.u32.rel_gt(+a: U32, +b: U32, +e: {U32.is_le(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(b), U32.to_nat(a)):
  lg.cmp.rel_gt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def lg.cmp.rel_ge(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_lt(c) == False{} : Bool}) -> lg.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(lg.Le(y, x), e)
    case EQ{}:
      (0n, Equal.sym(Nat, x, y, h))
    case GT{}:
      lg.Le.of_N(y, x, N.weaken(y, x, h))

def lg.u32.rel_ge(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == False{} : Bool}) -> lg.Le(U32.to_nat(b), U32.to_nat(a)):
  lg.cmp.rel_ge(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def lg.cmp.rel_lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_ge(c) == False{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      K.bool.tf(N.Le(1n+x, y), e)
    case GT{}:
      K.bool.tf(N.Le(1n+x, y), e)

def lg.u32.rel_lt(+a: U32, +b: U32, +e: {U32.is_ge(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  lg.cmp.rel_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def lg.min_le_l(b: Bool, +a: U32, +c: U32, +eb: {U32.is_le(a, c) == b : Bool}) ->
  N.Le(U32.to_nat(Wa.Wasm.min.if(b, a, c)), U32.to_nat(a)):
  match b:
    case True{}:
      N.le_refl(U32.to_nat(a))
    case False{}:
      N.weaken(U32.to_nat(c), U32.to_nat(a), lg.u32.rel_gt(a, c, eb))

def lg.Le.double_mono(+a: Nat, +b: Nat, h: lg.Le(a, b)) -> lg.Le(Nat.double(a), Nat.double(b)):
  match h:
    case Tuple{+d, e}:
      (Nat.double(d),
        Equal.trans(Nat, Nat.add(Nat.double(d), Nat.double(a)), Nat.double(Nat.add(d, a)), Nat.double(b),
          Equal.sym(Nat, Nat.double(Nat.add(d, a)), Nat.add(Nat.double(d), Nat.double(a)), N.double_add(d, a)),
          Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(d, a), b, e)))

def lg.Le.D_mono(+k: Nat, +a: Nat, +b: Nat, h: lg.Le(a, b)) -> lg.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      lg.Le.double_mono(N.D(p, a), N.D(p, b), lg.Le.D_mono(p, a, b, h))

def lg.min_le_r(b: Bool, +a: U32, +c: U32, +eb: {U32.is_le(a, c) == b : Bool}) ->
  lg.Le(U32.to_nat(Wa.Wasm.min.if(b, a, c)), U32.to_nat(c)):
  match b:
    case True{}:
      lg.Le.of_N(U32.to_nat(a), U32.to_nat(c), lg.u32.le_to_nat(a, c, eb))
    case False{}:
      lg.Le.refl(U32.to_nat(c))

def lg.lim_le_d32_var(+lim: U32, +c: U32, +d16: Nat, +d32: Nat,
  +hc: {U32.to_nat(c) == d16 : Nat}, +hd: {N.D(16n, d16) == d32 : Nat}) ->
  lg.Le(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, c))), d32):
  h1 = lg.Le.rw_r(U32.to_nat(Wa.Wasm.min(lim, c)), U32.to_nat(c), d16, hc,
    lg.min_le_r(U32.is_le(lim, c), lim, c, {==}))
  lg.Le.rw_r(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, c))), N.D(16n, d16), d32, hd,
    lg.Le.D_mono(16n, U32.to_nat(Wa.Wasm.min(lim, c)), d16, h1))

def lg.lim_le_d32(+lim: U32) -> lg.Le(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536))), N.D(32n, 1n)):
  lg.lim_le_d32_var(lim, 65536, N.D(16n, 1n), N.D(32n, 1n), N.val_65536(), N.D_add(16n, 16n, 32n, 1n, {==}))

def lg.word.shr_pad_nat(+n: Nat, +w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), lg.word.shr_pad_nat(p, t))
        case WCon{True{}, t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), lg.word.shr_pad_nat(p, t))

def lg.word.shr_le(+n: Nat, w: Word(n)) -> N.Le(Nat.double(Word.to_nat(n, Word.shr(n, w))), Word.to_nat(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), lg.word.shr_pad_nat(p, t)) :
            N.Le(Nat.double(_), Nat.double(Word.to_nat(p, t)))
          N.le_refl(Nat.double(Word.to_nat(p, t)))
        case WCon{True{}, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, Word.shr.pad(p, t)), Word.to_nat(p, t), lg.word.shr_pad_nat(p, t)) :
            N.Le(Nat.double(_), 1n+Nat.double(Word.to_nat(p, t)))
          N.le_succ(Nat.double(Word.to_nat(p, t)), Nat.double(Word.to_nat(p, t)), N.le_refl(Nat.double(Word.to_nat(p, t))))

def lg.u32.shr_le(a: U32) -> N.Le(Nat.double(U32.to_nat(U32.shr(a))), U32.to_nat(a)):
  match a:
    case U32{w}:
      lg.word.shr_le(32n, w)

def lg.u32.shrn_le(+k: Nat, +a: U32) -> N.Le(N.D(k, U32.to_nat(U32.shrn(a, k))), U32.to_nat(a)):
  match k:
    case 0n:
      N.le_refl(U32.to_nat(a))
    case 1n+p:
      +x = U32.shrn(a, p)
      +h1 = N.le_rw_l(N.D(p, Nat.double(U32.to_nat(U32.shr(x)))), Nat.double(N.D(p, U32.to_nat(U32.shr(x)))),
        N.D(p, U32.to_nat(x)), lg.D_double(p, U32.to_nat(U32.shr(x))),
        lg.D_mono(p, Nat.double(U32.to_nat(U32.shr(x))), U32.to_nat(x), lg.u32.shr_le(x)))
      N.le_trans(Nat.double(N.D(p, U32.to_nat(U32.shr(x)))), N.D(p, U32.to_nat(x)), U32.to_nat(a), h1, lg.u32.shrn_le(p, a))

def lg.room.none_if(inside: Bool, can_grow: Bool, +p: U32, +need: U32, +lim: U32,
  +hcg: {U32.is_le(need, lim) == can_grow : Bool}, +hn: {Cr.Cir.room.if(inside, can_grow, p, need) == None{} : Maybe<&2, U32>}) ->
  {U32.is_le(need, lim) == False{} : Bool}:
  match inside can_grow:
    case True{} _:
      Empty.absurd({U32.is_le(need, lim) == False{} : Bool},
        (%Equal.sym(Maybe<&2, U32>, Some{p}, None{}, hn) : K.maybe.T(U32, _); Unit{}))
    case False{} True{}:
      Empty.absurd({U32.is_le(need, lim) == False{} : Bool},
        (%Equal.sym(Maybe<&2, U32>, Some{need}, None{}, hn) : K.maybe.T(U32, _); Unit{}))
    case False{} False{}:
      hcg

def lg.room.none(+b: U32, +p: U32, +lim: U32, +hn: {Cr.Cir.room(b, p, lim) == None{} : Maybe<&2, U32>}) ->
  lg.Le(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536))), U32.to_nat(b)):
  +sh = U32.shrn(b, 16n)
  +need = U32.inc(sh)
  +hfl = lg.room.none_if(U32.is_le(need, p), U32.is_le(need, lim), p, need, lim, {==}, hn)
  +h1 = N.le_trans(1n+U32.to_nat(lim), U32.to_nat(need), 1n+U32.to_nat(sh), lg.u32.rel_gt(need, lim, hfl), N.U32.inc_le(sh))
  +h2 = N.le_trans(U32.to_nat(Wa.Wasm.min(lim, 65536)), U32.to_nat(lim), U32.to_nat(sh),
    lg.min_le_l(U32.is_le(lim, 65536), lim, 65536, {==}), h1)
  lg.Le.of_N(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536))), U32.to_nat(b),
    N.le_trans(N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536))), N.D(16n, U32.to_nat(sh)), U32.to_nat(b),
      lg.D_mono(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)), U32.to_nat(sh), h2), lg.u32.shrn_le(16n, b)))

def lg.bit_nat(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def lg.word.shl_put_le(+n: Nat, +c: Bool, w: Word(n)) ->
  N.Le(Word.to_nat(n, Word.shl.put(n, c, w)), Nat.add(lg.bit_nat(c), Nat.double(Word.to_nat(n, w)))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          N.le_zero(Nat.add(lg.bit_nat(c), 0n))
    case 1n+p:
      match c w:
        case False{} WCon{False{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, False{}, t)), Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, False{}, t))
        case False{} WCon{True{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, True{}, t)), 1n+Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, True{}, t))
        case True{} WCon{False{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, False{}, t)), Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, False{}, t))
        case True{} WCon{True{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, True{}, t)), 1n+Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, True{}, t))

def lg.word.shl_le(+n: Nat, w: Word(n)) -> N.Le(Word.to_nat(n, Word.shl(n, w)), Nat.double(Word.to_nat(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, False{}, t)), Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, False{}, t))
        case WCon{True{}, +t}:
          N.double_mono(Word.to_nat(p, Word.shl.put(p, True{}, t)), 1n+Nat.double(Word.to_nat(p, t)),
            lg.word.shl_put_le(p, True{}, t))

def lg.u32.shl_le(a: U32) -> N.Le(U32.to_nat(U32.shl(a)), Nat.double(U32.to_nat(a))):
  match a:
    case U32{w}:
      lg.word.shl_le(32n, w)

def lg.u32.shln_le(+k: Nat, +a: U32) -> N.Le(U32.to_nat(U32.shln(a, k)), N.D(k, U32.to_nat(a))):
  match k:
    case 0n:
      N.le_refl(U32.to_nat(a))
    case 1n+p:
      N.le_trans(U32.to_nat(U32.shl(U32.shln(a, p))), Nat.double(U32.to_nat(U32.shln(a, p))), Nat.double(N.D(p, U32.to_nat(a))),
        lg.u32.shl_le(U32.shln(a, p)), N.double_mono(U32.to_nat(U32.shln(a, p)), N.D(p, U32.to_nat(a)), lg.u32.shln_le(p, a)))

# algebraic step for Word.adc: combine low bits with tail sum (with or without carry out)
def lg.adc.alg(+ab: Nat, +bb: Nat, +c: Nat, +s: Nat, +k: Nat, +x: Nat, +y: Nat,
  +hb: {Nat.add(s, Nat.double(k)) == Nat.add(c, Nat.add(ab, bb)) : Nat}) ->
  {Nat.add(s, Nat.double(Nat.add(k, Nat.add(x, y)))) == Nat.add(c, Nat.add(Nat.add(ab, Nat.double(x)), Nat.add(bb, Nat.double(y)))) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(s, z),
    Nat.double(Nat.add(k, Nat.add(x, y))), Nat.add(Nat.double(k), Nat.double(Nat.add(x, y))),
    N.double_add(k, Nat.add(x, y)))
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(s, Nat.double(k)), Nat.double(Nat.add(x, y))),
    Nat.add(s, Nat.add(Nat.double(k), Nat.double(Nat.add(x, y)))), N.add_assoc(s, Nat.double(k), Nat.double(Nat.add(x, y))))
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.add(x, y))),
    Nat.add(s, Nat.double(k)), Nat.add(c, Nat.add(ab, bb)), hb)
  +e4 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(c, Nat.add(ab, bb)), z),
    Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), N.double_add(x, y))
  +e5 = N.add_assoc(c, Nat.add(ab, bb), Nat.add(Nat.double(x), Nat.double(y)))
  +e6 = Equal.cong(Nat, Nat, z => Nat.add(c, z),
    Nat.add(Nat.add(ab, bb), Nat.add(Nat.double(x), Nat.double(y))),
    Nat.add(ab, Nat.add(bb, Nat.add(Nat.double(x), Nat.double(y)))),
    N.add_assoc(ab, bb, Nat.add(Nat.double(x), Nat.double(y))))
  +e7 = Equal.cong(Nat, Nat, z => Nat.add(c, Nat.add(ab, z)),
    Nat.add(bb, Nat.add(Nat.double(x), Nat.double(y))),
    Nat.add(Nat.double(x), Nat.add(bb, Nat.double(y))),
    N.add_swap(bb, Nat.double(x), Nat.double(y)))
  +e8 = Equal.cong(Nat, Nat, z => Nat.add(c, z),
    Nat.add(ab, Nat.add(Nat.double(x), Nat.add(bb, Nat.double(y)))),
    Nat.add(Nat.add(ab, Nat.double(x)), Nat.add(bb, Nat.double(y))),
    Equal.sym(Nat, Nat.add(Nat.add(ab, Nat.double(x)), Nat.add(bb, Nat.double(y))),
      Nat.add(ab, Nat.add(Nat.double(x), Nat.add(bb, Nat.double(y)))),
      N.add_assoc(ab, Nat.double(x), Nat.add(bb, Nat.double(y)))))
  +ea = Equal.trans(Nat, Nat.add(s, Nat.double(Nat.add(k, Nat.add(x, y)))),
    Nat.add(Nat.add(s, Nat.double(k)), Nat.double(Nat.add(x, y))),
    Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))),
    Equal.trans(Nat, Nat.add(s, Nat.double(Nat.add(k, Nat.add(x, y)))),
      Nat.add(s, Nat.add(Nat.double(k), Nat.double(Nat.add(x, y)))),
      Nat.add(Nat.add(s, Nat.double(k)), Nat.double(Nat.add(x, y))), e1, e2),
    Equal.trans(Nat, Nat.add(Nat.add(s, Nat.double(k)), Nat.double(Nat.add(x, y))),
      Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.double(Nat.add(x, y))),
      Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))), e3, e4))
  +eb = Equal.trans(Nat, Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))),
    Nat.add(c, Nat.add(ab, Nat.add(Nat.double(x), Nat.add(bb, Nat.double(y))))),
    Nat.add(c, Nat.add(Nat.add(ab, Nat.double(x)), Nat.add(bb, Nat.double(y)))),
    Equal.trans(Nat, Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))),
      Nat.add(c, Nat.add(ab, Nat.add(bb, Nat.add(Nat.double(x), Nat.double(y))))),
      Nat.add(c, Nat.add(ab, Nat.add(Nat.double(x), Nat.add(bb, Nat.double(y))))),
      Equal.trans(Nat, Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))),
        Nat.add(c, Nat.add(Nat.add(ab, bb), Nat.add(Nat.double(x), Nat.double(y)))),
        Nat.add(c, Nat.add(ab, Nat.add(bb, Nat.add(Nat.double(x), Nat.double(y))))), e5, e6), e7), e8)
  Equal.trans(Nat, Nat.add(s, Nat.double(Nat.add(k, Nat.add(x, y)))),
    Nat.add(Nat.add(c, Nat.add(ab, bb)), Nat.add(Nat.double(x), Nat.double(y))),
    Nat.add(c, Nat.add(Nat.add(ab, Nat.double(x)), Nat.add(bb, Nat.double(y)))), ea, eb)

def lg.adc.step_ov(+d: Nat, +s: Nat, +r: Nat) ->
  {Nat.add(Nat.add(s, Nat.double(r)), Nat.double(d)) == Nat.add(s, Nat.double(Nat.add(r, d))) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(s, Nat.double(r)), Nat.double(d)),
    Nat.add(s, Nat.add(Nat.double(r), Nat.double(d))),
    Nat.add(s, Nat.double(Nat.add(r, d))),
    N.add_assoc(s, Nat.double(r), Nat.double(d)),
    Equal.cong(Nat, Nat, z => Nat.add(s, z), Nat.add(Nat.double(r), Nat.double(d)), Nat.double(Nat.add(r, d)),
      Equal.sym(Nat, Nat.double(Nat.add(r, d)), Nat.add(Nat.double(r), Nat.double(d)), N.double_add(r, d))))

def lg.adc.step(+p: Nat, +ab: Bool, +bb: Bool, +c: Bool, +s: Bool, +k: Bool, +x: Nat, +y: Nat, +r: Nat,
  +hb: {Nat.add(lg.bit_nat(s), Nat.double(lg.bit_nat(k))) == Nat.add(lg.bit_nat(c), Nat.add(lg.bit_nat(ab), lg.bit_nat(bb))) : Nat},
  ih: Or({r == Nat.add(lg.bit_nat(k), Nat.add(x, y)) : Nat}, {Nat.add(r, N.D(p, 1n)) == Nat.add(lg.bit_nat(k), Nat.add(x, y)) : Nat})) ->
  Or({Nat.add(lg.bit_nat(s), Nat.double(r)) == Nat.add(lg.bit_nat(c), Nat.add(Nat.add(lg.bit_nat(ab), Nat.double(x)), Nat.add(lg.bit_nat(bb), Nat.double(y)))) : Nat},
     {Nat.add(Nat.add(lg.bit_nat(s), Nat.double(r)), N.D(1n+p, 1n)) == Nat.add(lg.bit_nat(c), Nat.add(Nat.add(lg.bit_nat(ab), Nat.double(x)), Nat.add(lg.bit_nat(bb), Nat.double(y)))) : Nat}):
  match ih:
    case Inl{eq}:
      Inl{Equal.trans(Nat, Nat.add(lg.bit_nat(s), Nat.double(r)),
        Nat.add(lg.bit_nat(s), Nat.double(Nat.add(lg.bit_nat(k), Nat.add(x, y)))),
        Nat.add(lg.bit_nat(c), Nat.add(Nat.add(lg.bit_nat(ab), Nat.double(x)), Nat.add(lg.bit_nat(bb), Nat.double(y)))),
        Equal.cong(Nat, Nat, z => Nat.add(lg.bit_nat(s), Nat.double(z)), r, Nat.add(lg.bit_nat(k), Nat.add(x, y)), eq),
        lg.adc.alg(lg.bit_nat(ab), lg.bit_nat(bb), lg.bit_nat(c), lg.bit_nat(s), lg.bit_nat(k), x, y, hb))}
    case Inr{eq}:
      Inr{Equal.trans(Nat, Nat.add(Nat.add(lg.bit_nat(s), Nat.double(r)), Nat.double(N.D(p, 1n))),
        Nat.add(lg.bit_nat(s), Nat.double(Nat.add(lg.bit_nat(k), Nat.add(x, y)))),
        Nat.add(lg.bit_nat(c), Nat.add(Nat.add(lg.bit_nat(ab), Nat.double(x)), Nat.add(lg.bit_nat(bb), Nat.double(y)))),
        Equal.trans(Nat, Nat.add(Nat.add(lg.bit_nat(s), Nat.double(r)), Nat.double(N.D(p, 1n))),
          Nat.add(lg.bit_nat(s), Nat.double(Nat.add(r, N.D(p, 1n)))),
          Nat.add(lg.bit_nat(s), Nat.double(Nat.add(lg.bit_nat(k), Nat.add(x, y)))),
          lg.adc.step_ov(N.D(p, 1n), lg.bit_nat(s), r),
          Equal.cong(Nat, Nat, z => Nat.add(lg.bit_nat(s), Nat.double(z)),
            Nat.add(r, N.D(p, 1n)), Nat.add(lg.bit_nat(k), Nat.add(x, y)), eq)),
        lg.adc.alg(lg.bit_nat(ab), lg.bit_nat(bb), lg.bit_nat(c), lg.bit_nat(s), lg.bit_nat(k), x, y, hb))}

def lg.word.adc_eq(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool) ->
  Or({Word.to_nat(n, Word.adc(n, a, b, False{}, c)) == Nat.add(lg.bit_nat(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat},
     {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), N.D(n, 1n)) == Nat.add(lg.bit_nat(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}):
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} False{}:
          Inl{{==}}
        case WNil{} WNil{} True{}:
          Inr{{==}}
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          lg.adc.step(p, False{}, False{}, False{}, False{}, False{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})), {==}, lg.word.adc_eq(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          lg.adc.step(p, False{}, False{}, True{}, True{}, False{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})), {==}, lg.word.adc_eq(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          lg.adc.step(p, False{}, True{}, False{}, True{}, False{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})), {==}, lg.word.adc_eq(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          lg.adc.step(p, False{}, True{}, True{}, False{}, True{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})), {==}, lg.word.adc_eq(p, at, bt, True{}))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          lg.adc.step(p, True{}, False{}, False{}, True{}, False{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})), {==}, lg.word.adc_eq(p, at, bt, False{}))
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          lg.adc.step(p, True{}, False{}, True{}, False{}, True{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})), {==}, lg.word.adc_eq(p, at, bt, True{}))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          lg.adc.step(p, True{}, True{}, False{}, False{}, True{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})), {==}, lg.word.adc_eq(p, at, bt, True{}))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          lg.adc.step(p, True{}, True{}, True{}, True{}, True{}, Word.to_nat(p, at), Word.to_nat(p, bt),
            Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})), {==}, lg.word.adc_eq(p, at, bt, True{}))

def lg.word.add_le_go(+x: Nat, +y: Nat, +z: Nat, +dn: Nat,
  or: Or({z == Nat.add(x, y) : Nat}, {Nat.add(z, dn) == Nat.add(x, y) : Nat})) -> lg.Le(z, Nat.add(x, y)):
  match or:
    case Inl{eq}:
      (0n, eq)
    case Inr{eq}:
      (dn, Equal.trans(Nat, Nat.add(dn, z), Nat.add(z, dn), Nat.add(x, y), lg.add_comm(dn, z), eq))

def lg.word.add_le(+n: Nat, +a: Word(n), +b: Word(n)) ->
  lg.Le(Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  lg.word.add_le_go(Word.to_nat(n, a), Word.to_nat(n, b), Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n),
    lg.word.adc_eq(n, a, b, False{}))

def lg.u32.add_le(+a: U32, +b: U32) -> lg.Le(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b))):
  match a b:
    case U32{aw} U32{bw}:
      lg.word.add_le(32n, aw, bw)

def lg.word.add_ov_go(+x: Nat, +y: Nat, +z: Nat, +dn: Nat, hlt: N.Le(1n+z, y),
  or: Or({z == Nat.add(x, y) : Nat}, {Nat.add(z, dn) == Nat.add(x, y) : Nat})) -> lg.Le(dn, Nat.add(x, y)):
  match or:
    case Inl{eq}:
      +h1 = N.le_rw_l(1n+z, 1n+Nat.add(x, y), y, Equal.cong(Nat, Nat, u => 1n+u, z, Nat.add(x, y), eq), hlt)
      +h2 = N.le_trans(1n+y, 1n+Nat.add(x, y), y, N.le_add_l(x, y), h1)
      Empty.absurd(lg.Le(dn, Nat.add(x, y)), N.not_succ_le(y, h2))
    case Inr{eq}:
      (z, eq)

def lg.word.add_ov(+n: Nat, +a: Word(n), +b: Word(n),
  hlt: N.Le(1n+Word.to_nat(n, Word.add(n, a, b)), Word.to_nat(n, b))) ->
  lg.Le(N.D(n, 1n), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  lg.word.add_ov_go(Word.to_nat(n, a), Word.to_nat(n, b), Word.to_nat(n, Word.add(n, a, b)), N.D(n, 1n),
    hlt, lg.word.adc_eq(n, a, b, False{}))

def lg.u32.add_ov(+a: U32, +b: U32, +h: {U32.is_ge(U32.add(a, b), b) == False{} : Bool}) ->
  lg.Le(N.D(32n, 1n), Nat.add(U32.to_nat(a), U32.to_nat(b))):
  match a b:
    case U32{aw} U32{bw}:
      %Equal.sym(Nat, U32.to_nat(U32{aw}), Word.to_nat(32n, aw), N.u32_to_nat(aw)) :
        lg.Le(N.D(32n, 1n), Nat.add(_, U32.to_nat(U32{bw})))
      %Equal.sym(Nat, U32.to_nat(U32{bw}), Word.to_nat(32n, bw), N.u32_to_nat(bw)) :
        lg.Le(N.D(32n, 1n), Nat.add(Word.to_nat(32n, aw), _))
      lg.word.add_ov(32n, aw, bw, lg.u32.rel_lt(U32.add(U32{aw}, U32{bw}), U32{bw}, h))

def lg.at_le(+c: U32) -> lg.Le(U32.to_nat(Cr.Cir.at(c)), Nat.mul(16n, U32.to_nat(c))):
  lg.Le.of_N(U32.to_nat(U32.shln(c, 4n)), Nat.mul(16n, U32.to_nat(c)),
    N.le_rw_r(U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), Nat.mul(16n, U32.to_nat(c)),
      Equal.sym(Nat, Nat.mul(16n, U32.to_nat(c)), N.D(4n, U32.to_nat(c)), N.mul_D(4n, U32.to_nat(c))), lg.u32.shln_le(4n, c)))

def lg.z_word(k: Nat) -> Word(k):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{False{}, lg.z_word(p)}

def lg.z_word_nat(+k: Nat) -> {Word.to_nat(k, lg.z_word(k)) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Word.to_nat(p, lg.z_word(p)), 0n, lg.z_word_nat(p)) : {Nat.double(_) == 0n : Nat}
      {==}

def lg.p2_word(k: Nat, n: Nat) -> Word(n):
  match k n:
    case 0n 0n:
      WNil{}
    case 0n 1n+q:
      WCon{True{}, lg.z_word(q)}
    case 1n+p 0n:
      WNil{}
    case 1n+p 1n+q:
      WCon{False{}, lg.p2_word(p, q)}

def lg.p2_word_nat(+k: Nat, +n: Nat, h: N.Le(1n+k, n)) -> {Word.to_nat(n, lg.p2_word(k, n)) == N.D(k, 1n) : Nat}:
  match k n:
    case 0n 0n:
      Empty.absurd({Word.to_nat(0n, lg.p2_word(0n, 0n)) == N.D(0n, 1n) : Nat}, h)
    case 0n 1n+q:
      %Equal.sym(Nat, Word.to_nat(q, lg.z_word(q)), 0n, lg.z_word_nat(q)) : {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n+p 0n:
      Empty.absurd({Word.to_nat(0n, lg.p2_word(1n+p, 0n)) == N.D(1n+p, 1n) : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(q, lg.p2_word(p, q)), N.D(p, 1n), lg.p2_word_nat(p, q, h))

def lg.p2_lit() -> {268435456 == U32{lg.p2_word(28n, 32n)} : U32}:
  {==}

def lg.val_268() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{lg.p2_word(28n, 32n)}, lg.p2_lit()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{lg.p2_word(28n, 32n)}), Word.to_nat(32n, lg.p2_word(28n, 32n)), N.u32_to_nat(lg.p2_word(28n, 32n))) :
    {_ == N.D(28n, 1n) : Nat}
  lg.p2_word_nat(28n, 32n, Unit{})

def lg.mul16_268_var(+x: Nat, +d28: Nat, +d32: Nat, +hx: {x == d28 : Nat}, +hd: {N.D(4n, d28) == d32 : Nat}) ->
  {Nat.mul(16n, x) == d32 : Nat}:
  Equal.trans(Nat, Nat.mul(16n, x), N.D(4n, x), d32, N.mul_D(4n, x),
    Equal.trans(Nat, N.D(4n, x), N.D(4n, d28), d32, Equal.cong(Nat, Nat, z => N.D(4n, z), x, d28, hx), hd))

def lg.mul16_268() -> {Nat.mul(16n, U32.to_nat(268435456)) == N.D(32n, 1n) : Nat}:
  lg.mul16_268_var(U32.to_nat(268435456), N.D(28n, 1n), N.D(32n, 1n), lg.val_268(), N.D_add(4n, 28n, 32n, 1n, {==}))

# bump alloc / make.bump: either next{St.make.bump(st, r, init, p)} or out_of_memory below 16 * (next + 1)
def lg.alloc.of(ps: Maybe<&2, U32>, +r: Nat, +init: Cr.Cir.Cell, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32,
  +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +eps: {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit) == ps : Maybe<&2, U32>}) ->
  Or(&p:U32 -> {Cr.Cir.exec.bump.of(r, init, next, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, ps) ==
      Cr.Cir.Out.next{Lg.St.make.bump(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, init, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.bump.of(r, init, next, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, ps) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool}):
  match ps:
    case Some{+p}:
      Inl{(p,
        (%Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
          {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, next),
            Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, next, init), 0, U32.inc(next), first, image, p, limit, input, out, outn}) ==
            Cr.Cir.Out.next{Lg.St.make.bump(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, init, p)} : Cr.Cir.Out};
          {==}))}
    case None{}:
      h1 = lg.room.none(U32.add(Cr.Cir.at(next), 15), pages, limit, eps)
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), U32.to_nat(U32.add(Cr.Cir.at(next), 15)),
        Nat.add(U32.to_nat(Cr.Cir.at(next)), 15n), h1, lg.u32.add_le(Cr.Cir.at(next), 15))
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(U32.to_nat(Cr.Cir.at(next)), 15n),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), 15n), h2,
        lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(16n, U32.to_nat(next)), 15n, 15n, lg.at_le(next), lg.Le.refl(15n)))
      +e16 = Equal.trans(Nat, 1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), 15n),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n),
        Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n), 1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), 15n),
          N.add_succ_r(Nat.mul(16n, U32.to_nat(next)), 15n)),
        Equal.sym(Nat, Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n),
          lg.mul_add_r(16n, U32.to_nat(next), 1n)))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), 15n), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), e16,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(16n, U32.to_nat(next)), 15n), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), hlt))}

def lg.alloc.bump(fits: Bool, +r: Nat, +init: Cr.Cir.Cell, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32,
  +next: U32, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +hf: {U32.is_lt(next, 268435456) == fits : Bool}) ->
  Or(&p:U32 -> {Cr.Cir.exec.bump.if(fits, r, init, next, pages, limit, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.make.bump(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, init, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.bump.if(fits, r, init, next, pages, limit, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool}):
  match fits:
    case True{}:
      lg.alloc.of(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit), r, init, regs, cells, free, next, first, image, pages, limit, input, out, outn, hr, {==})
    case False{}:
      h1 = lg.Le.rw_l(Nat.mul(16n, U32.to_nat(268435456)), N.D(32n, 1n), Nat.mul(16n, U32.to_nat(next)), lg.mul16_268(),
        lg.Le.mul_mono_r(16n, U32.to_nat(268435456), U32.to_nat(next), lg.u32.rel_ge(next, 268435456, hf)))
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n), Nat.mul(16n, U32.to_nat(next)),
        lg.lim_le_d32(limit), h1)
      h3 = lg.Le.rw_r(1n+Nat.mul(16n, U32.to_nat(next)), Nat.add(15n, 1n+Nat.mul(16n, U32.to_nat(next))),
        Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)),
        Equal.trans(Nat, Nat.add(15n, 1n+Nat.mul(16n, U32.to_nat(next))), Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n),
          Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)),
          Equal.trans(Nat, Nat.add(15n, 1n+Nat.mul(16n, U32.to_nat(next))), Nat.add(16n, Nat.mul(16n, U32.to_nat(next))),
            Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n),
            N.add_succ_r(15n, Nat.mul(16n, U32.to_nat(next))), lg.add_comm(16n, Nat.mul(16n, U32.to_nat(next)))),
          Equal.sym(Nat, Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), Nat.add(Nat.mul(16n, U32.to_nat(next)), 16n),
            lg.mul_add_r(16n, U32.to_nat(next), 1n))),
        (15n, {==}))
      hlt = lg.Le.trans(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), 1n+Nat.mul(16n, U32.to_nat(next)),
        Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)),
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, U32.to_nat(next)), h2), h3)
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n)), hlt))}

def lg.take.bump(+r: Nat, +init: Cr.Cir.Cell, -ri: Maybe<&2, Cr.Cir.Cell>, +st: Cr.Cir.State,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hf: {Lg.St.free(st) == 0 : U32},
  +hn: {U32.is_zero(Lg.St.next(st)) == False{} : Bool}, +ho: {Lg.St.outn(st) == 0 : U32}) ->
  Or(&p:U32 -> {Cr.Cir.exec.take(U32.is_zero(Lg.St.free(st)), r, init, ri, st) == Cr.Cir.Out.next{Lg.St.make.bump(st, r, init, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.take(U32.is_zero(Lg.St.free(st)), r, init, ri, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(U32, free, 0, hf) :
        Or(&p:U32 -> {Cr.Cir.exec.take(U32.is_zero(_), r, init, ri, s0) == Cr.Cir.Out.next{Lg.St.make.bump(s0, r, init, p)} : Cr.Cir.Out},
          {Cr.Cir.exec.take(U32.is_zero(_), r, init, ri, s0) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
          {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool})
      %Equal.sym(U32, outn, 0, ho) :
        Or(&p:U32 -> {Cr.Cir.exec.bump(U32.is_zero(_) && Bool.not(U32.is_zero(next)), r, init, s0) == Cr.Cir.Out.next{Lg.St.make.bump(s0, r, init, p)} : Cr.Cir.Out},
          {Cr.Cir.exec.bump(U32.is_zero(_) && Bool.not(U32.is_zero(next)), r, init, s0) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
          {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool})
      %Equal.sym(Bool, U32.is_zero(next), False{}, hn) :
        Or(&p:U32 -> {Cr.Cir.exec.bump(Bool.not(_), r, init, s0) == Cr.Cir.Out.next{Lg.St.make.bump(s0, r, init, p)} : Cr.Cir.Out},
          {Cr.Cir.exec.bump(Bool.not(_), r, init, s0) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
          {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool})
      lg.alloc.bump(U32.is_lt(next, 268435456), r, init, regs, cells, free, next, first, image, pages, limit, input, out, outn, hr, {==})

def lg.exec.alloc_go(+r: Nat, +st: Cr.Cir.State, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hf: {Lg.St.free(st) == 0 : U32}, +hn: {U32.is_zero(Lg.St.next(st)) == False{} : Bool}, +ho: {Lg.St.outn(st) == 0 : U32}) ->
  Or(&p:U32 -> {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.next{Lg.St.alloc(st, r, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.take.bump(r, Cr.Cir.Cell.zero(), None{},
        Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, hr, hf, hn, ho)

def Lg.exec.alloc(f, r, st, hr, hf, hn, ho):
  match f:
    case 0n:
      lg.exec.alloc_go(r, st, hr, hf, hn, ho)
    case 1n+p:
      lg.exec.alloc_go(r, st, hr, hf, hn, ho)

def Lg.wp.set(r, e, st, b, K, H, v, he, hr, q):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.set{r, e}, st), Cr.Cir.Out.next{Lg.St.set(st, r, v)}, Lg.exec.set(0n, r, e, st, v, he, hr)) :
    Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def Lg.wp.store(k, c, e, st, b, K, H, i, v, hc, he, hi, q):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.store{k, c, e}, st), Cr.Cir.Out.next{Lg.St.store(st, k, i, v)}, Lg.exec.store(0n, k, c, e, st, i, v, hc, he, hi)) :
    Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def lg.wp.bump_next(+o: Cr.Cir.Out, +r: Nat, +init: Cr.Cir.Cell, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: @+p: U32 -> K(H, Lg.St.make.bump(st, r, init, p)),
  t: &p:U32 -> {o == Cr.Cir.Out.next{Lg.St.make.bump(st, r, init, p)} : Cr.Cir.Out}) ->
  Lg.WP.ok(o, Lg.Lim(st), b, K, H):
  match t:
    case Tuple{+p, eq}:
      %Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.next{Lg.St.make.bump(st, r, init, p)}, eq) : Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      q(p)

def lg.wp.bump_oom(+o: Cr.Cir.Out, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  t: {o == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}) ->
  Lg.WP.ok(o, Lg.Lim(st), b, K, H):
  match t:
    case Tuple{eq, hlt}:
      %Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.out_of_memory{}, eq) : Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      lg.lt_le(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b, hlt, hb)

def lg.wp.bump_go(+o: Cr.Cir.Out, +r: Nat, +init: Cr.Cir.Cell, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> K(H, Lg.St.make.bump(st, r, init, p)),
  or: Or(&p:U32 -> {o == Cr.Cir.Out.next{Lg.St.make.bump(st, r, init, p)} : Cr.Cir.Out},
    {o == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool})) ->
  Lg.WP.ok(o, Lg.Lim(st), b, K, H):
  match or:
    case Inl{t}:
      lg.wp.bump_next(o, r, init, st, b, K, H, q, t)
    case Inr{t}:
      lg.wp.bump_oom(o, st, b, K, H, hb, t)

def Lg.wp.alloc(r, st, b, K, H, hr, hf, hn, ho, hb, q):
  lg.wp.bump_go(Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), r, Cr.Cir.Cell.zero(), st, b, K, H, hb, q,
    Lg.exec.alloc(0n, r, st, hr, hf, hn, ho))

def lg.make.bump_go(+r: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +st: Cr.Cir.State,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hf: {Lg.St.free(st) == 0 : U32},
  +hn: {U32.is_zero(Lg.St.next(st)) == False{} : Bool}, +ho: {Lg.St.outn(st) == 0 : U32}) ->
  Or(&p:U32 -> {Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) == Cr.Cir.Out.next{Lg.St.make.bump(st, r, Cr.Cir.Cell{v0, v1, v2, v3}, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(16n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      lg.take.bump(r, cell, Some{cell}, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, hr, hf, hn, ho)

def Lg.wp.make.bump(funcs, in_func, r, f0, f1, f2, f3, st, b, K, H, v0, v1, v2, v3, h0, h1, h2, h3, hr, hf, hn, ho, hb, q):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f0, st), Some{v0}, h0) :
    Lg.WP.ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(in_func, f1, st), Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f1, st), Some{v1}, h1) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f2, st), Some{v2}, h2) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f3, st), Some{v3}, h3) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, st), Lg.Lim(st), b, K, H)
  lg.wp.bump_go(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st), r, Cr.Cir.Cell{v0, v1, v2, v3}, st, b, K, H, hb, q,
    lg.make.bump_go(r, v0, v1, v2, v3, st, hr, hf, hn, ho))

def lg.make.pop_eq(+r: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +st: Cr.Cir.State,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hf: {U32.is_zero(Lg.St.free(st)) == False{} : Bool},
  +hi: {Lg.St.is_cell(st, Lg.St.free(st)) == True{} : Bool}) ->
  {Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) == Cr.Cir.Out.next{Lg.St.make.pop(st, r, Cr.Cir.Cell{v0, v1, v2, v3})} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
      %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
        {Cr.Cir.exec.take(_, r, cell, Some{cell}, s0) == Cr.Cir.Out.next{Lg.St.make.pop(s0, r, cell)} : Cr.Cir.Out}
      %Equal.sym(Bool, Cr.Cir.is_cell(free, image, first, next), True{}, hi) :
        {Cr.Cir.exec.pop.if(_, r, Some{cell}, free, s0) == Cr.Cir.Out.next{Lg.St.make.pop(s0, r, cell)} : Cr.Cir.Out}
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, free),
          Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, free, cell), nf, next, first, image, pages, limit, input, out, outn}) ==
          Cr.Cir.Out.next{Lg.St.make.pop(s0, r, cell)} : Cr.Cir.Out}
      {==}

def Lg.wp.make.pop(funcs, in_func, r, f0, f1, f2, f3, st, b, K, H, v0, v1, v2, v3, h0, h1, h2, h3, hr, hf, hi, q):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f0, st), Some{v0}, h0) :
    Lg.WP.ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(in_func, f1, st), Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f1, st), Some{v1}, h1) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f2, st), Some{v2}, h2) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(in_func, f3, st), st), Lg.Lim(st), b, K, H)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f3, st), Some{v3}, h3) :
    Lg.WP.ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, st), Lg.Lim(st), b, K, H)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st),
    Cr.Cir.Out.next{Lg.St.make.pop(st, r, Cr.Cir.Cell{v0, v1, v2, v3})},
    lg.make.pop_eq(r, v0, v1, v2, v3, st, hr, hf, hi)) : Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def lg.release_eq(+i: U32, +st: Cr.Cir.State, +hnz: {U32.is_zero(i) == False{} : Bool},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.exec.release(Some{i}, st) == Cr.Cir.Out.next{Lg.St.release(st, i)} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 : Cr.Cir.State = Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Bool, U32.is_zero(i), False{}, hnz) :
        {Cr.Cir.exec.release.if(Bool.not(_) && Cr.Cir.is_cell(i, image, first, next), i, s0) == Cr.Cir.Out.next{Lg.St.release(s0, i)} : Cr.Cir.Out}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.exec.release.if(_, i, s0) == Cr.Cir.Out.next{Lg.St.release(s0, i)} : Cr.Cir.Out}
      {==}

def Lg.wp.release(funcs, in_func, c, st, b, K, H, i, hc, hnz, hi, q):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{i}, hc) :
    Lg.WP.ok(Cr.Cir.exec.release(_, st), Lg.Lim(st), b, K, H)
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.release(Some{i}, st), Cr.Cir.Out.next{Lg.St.release(st, i)}, lg.release_eq(i, st, hnz, hi)) :
    Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

# emit: either next{St.emit(st, v, p)} or out_of_memory below 16*next + outn + 1
def lg.emit.of(ps: Maybe<&2, U32>, +v: U32, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +eps: {Cr.Cir.room(U32.add(Cr.Cir.at(next), outn), pages, limit) == ps : Maybe<&2, U32>}) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit.of(ps, v, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.emit(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit.of(ps, v, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n))) == True{} : Bool}):
  match ps:
    case Some{+p}:
      Inl{(p, {==})}
    case None{}:
      h1 = lg.room.none(U32.add(Cr.Cir.at(next), outn), pages, limit, eps)
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), U32.to_nat(U32.add(Cr.Cir.at(next), outn)),
        Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)), h1, lg.u32.add_le(Cr.Cir.at(next), outn))
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), h2,
        lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn), U32.to_nat(outn),
          lg.at_le(next), lg.Le.refl(U32.to_nat(outn))))
      +es = Equal.trans(Nat, 1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(16n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
          1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), N.add_succ_r(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(16n, U32.to_nat(next)), z),
          1n+U32.to_nat(outn), Nat.add(U32.to_nat(outn), 1n), lg.add_comm(1n, U32.to_nat(outn))))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), es,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}

def lg.emit.chk(lt: Bool, ge: Bool, +v: U32, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hlt_e: {U32.is_lt(next, 268435456) == lt : Bool},
  +hge_e: {U32.is_ge(U32.add(Cr.Cir.at(next), outn), outn) == ge : Bool}) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit.if(lt && ge, U32.add(Cr.Cir.at(next), outn), v,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.emit(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit.if(lt && ge, U32.add(Cr.Cir.at(next), outn), v,
        Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n))) == True{} : Bool}):
  match lt ge:
    case True{} True{}:
      lg.emit.of(Cr.Cir.room(U32.add(Cr.Cir.at(next), outn), pages, limit), v, regs, cells, free, next, first, image, pages, limit, input, out, outn, {==})
    case True{} False{}:
      h1 = lg.lim_le_d32(limit)
      h2 = lg.u32.add_ov(Cr.Cir.at(next), outn, hge_e)
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), h1,
        lg.Le.trans(N.D(32n, 1n), Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)),
          Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), h2,
          lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn), U32.to_nat(outn),
            lg.at_le(next), lg.Le.refl(U32.to_nat(outn)))))
      +es = Equal.trans(Nat, 1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(16n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
          1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), N.add_succ_r(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(16n, U32.to_nat(next)), z),
          1n+U32.to_nat(outn), Nat.add(U32.to_nat(outn), 1n), lg.add_comm(1n, U32.to_nat(outn))))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), es,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(16n, U32.to_nat(next)), U32.to_nat(outn)), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}
    case False{} _:
      h1 = lg.Le.rw_l(Nat.mul(16n, U32.to_nat(268435456)), N.D(32n, 1n), Nat.mul(16n, U32.to_nat(next)), lg.mul16_268(),
        lg.Le.mul_mono_r(16n, U32.to_nat(268435456), U32.to_nat(next), lg.u32.rel_ge(next, 268435456, hlt_e)))
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n), Nat.mul(16n, U32.to_nat(next)),
        lg.lim_le_d32(limit), h1)
      h3 = lg.Le.rw_l(Nat.add(Nat.mul(16n, U32.to_nat(next)), 1n), 1n+Nat.mul(16n, U32.to_nat(next)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        lg.add_comm(Nat.mul(16n, U32.to_nat(next)), 1n),
        lg.Le.add_mono(Nat.mul(16n, U32.to_nat(next)), Nat.mul(16n, U32.to_nat(next)), 1n, Nat.add(U32.to_nat(outn), 1n),
          lg.Le.refl(Nat.mul(16n, U32.to_nat(next))), lg.Le.add_l(U32.to_nat(outn), 1n)))
      hlt = lg.Le.trans(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), 1n+Nat.mul(16n, U32.to_nat(next)),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(16n, U32.to_nat(next)), h2), h3)
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(16n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}

def lg.exec.emit_go(+v: U32, +st: Cr.Cir.State) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.next{Lg.St.emit(st, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.emit.chk(U32.is_lt(next, 268435456), U32.is_ge(U32.add(Cr.Cir.at(next), outn), outn),
        v, regs, cells, free, next, first, image, pages, limit, input, out, outn, {==}, {==})

def lg.Emit.ok(v: U32, st: Cr.Cir.State) -> Type:
  &p:U32 -> {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.next{Lg.St.emit(st, v, p)} : Cr.Cir.Out}

def lg.wp.emit_next(+v: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: @+p: U32 -> K(H, Lg.St.emit(st, v, p)), t: lg.Emit.ok(v, st)) ->
  Lg.WP.ok(Cr.Cir.exec.emit(Some{v}, st), Lg.Lim(st), b, K, H):
  match t:
    case Tuple{+p, eq}:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit(Some{v}, st), Cr.Cir.Out.next{Lg.St.emit(st, v, p)}, eq) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      q(p)

def lg.wp.emit_oom(+v: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b) == True{} : Bool},
  t: {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool}) ->
  Lg.WP.ok(Cr.Cir.exec.emit(Some{v}, st), Lg.Lim(st), b, K, H):
  match t:
    case Tuple{eq, hlt}:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit(Some{v}, st), Cr.Cir.Out.out_of_memory{}, eq) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      lg.lt_le(Lg.Lim(st), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b, hlt, hb)

def lg.wp.emit_go(+v: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> K(H, Lg.St.emit(st, v, p)),
  or: Or(lg.Emit.ok(v, st),
    {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool})) ->
  Lg.WP.ok(Cr.Cir.exec.emit(Some{v}, st), Lg.Lim(st), b, K, H):
  match or:
    case Inl{t}:
      lg.wp.emit_next(v, st, b, K, H, q, t)
    case Inr{t}:
      lg.wp.emit_oom(v, st, b, K, H, hb, t)

def Lg.wp.emit(e, st, b, K, H, v, he, hb, q):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, st), Some{v}, he) :
    Lg.WP.ok(Cr.Cir.exec.emit(_, st), Lg.Lim(st), b, K, H)
  lg.wp.emit_go(v, st, b, K, H, hb, q, lg.exec.emit_go(v, st))

# two ended runs at fuels f and g give the same outcome (both match f + g)
def lg.exec.same.go(+f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +df: {Lg.Out.done(Cr.Cir.exec.go(f, funcs, in_func, s, st)) == True{} : Bool},
  +dg: {Lg.Out.done(Cr.Cir.exec.go(g, funcs, in_func, s, st)) == True{} : Bool}) ->
  {Cr.Cir.exec.go(f, funcs, in_func, s, st) == Cr.Cir.exec.go(g, funcs, in_func, s, st) : Cr.Cir.Out}:
  +e1 = Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(Nat.add(f, g), funcs, in_func, s, st), Cr.Cir.exec.go(f, funcs, in_func, s, st),
    Lg.exec.more.go(f, g, funcs, in_func, s, st, df))
  +e2 = Equal.cong(Nat, Cr.Cir.Out, n => Cr.Cir.exec.go(n, funcs, in_func, s, st), Nat.add(f, g), Nat.add(g, f), lg.add_comm(f, g))
  +e3 = Lg.exec.more.go(g, f, funcs, in_func, s, st, dg)
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, s, st), Cr.Cir.exec.go(Nat.add(g, f), funcs, in_func, s, st),
    Cr.Cir.exec.go(g, funcs, in_func, s, st),
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, s, st), Cr.Cir.exec.go(Nat.add(f, g), funcs, in_func, s, st),
      Cr.Cir.exec.go(Nat.add(g, f), funcs, in_func, s, st), e1, e2), e3)

def lg.tot.any_done(+f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +dg: {Lg.Out.done(Cr.Cir.exec.go(g, funcs, in_func, s, st)) == True{} : Bool},
  p: {Lg.Out.done(Cr.Cir.exec.go(f, funcs, in_func, s, st)) == True{} : Bool} & Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(g, funcs, in_func, s, st), Lg.Lim(st), b, Q, H):
  match p:
    case Tuple{+df, ok}:
      %lg.exec.same.go(f, g, funcs, in_func, s, st, df, dg) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      ok

def lg.tot.any_go(o: Cr.Cir.Out, +f: Nat, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eg: {Cr.Cir.exec.go(g, funcs, in_func, s, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H)) ->
  Or({Cr.Cir.exec.go(g, funcs, in_func, s, st) == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(Cr.Cir.exec.go(g, funcs, in_func, s, st), Lg.Lim(st), b, Q, H)):
  match o:
    case Cr.Cir.Out.not_done{}:
      Inl{eg}
    case Cr.Cir.Out.next{_}:
      Inr{lg.tot.any_done(f, g, funcs, in_func, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.go(g, funcs, in_func, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.br{_, _}:
      Inr{lg.tot.any_done(f, g, funcs, in_func, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.go(g, funcs, in_func, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.halt{_, _}:
      Inr{lg.tot.any_done(f, g, funcs, in_func, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.go(g, funcs, in_func, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.out_of_memory{}:
      Inr{lg.tot.any_done(f, g, funcs, in_func, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.go(g, funcs, in_func, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.trap{}:
      Inr{lg.tot.any_done(f, g, funcs, in_func, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec.go(g, funcs, in_func, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, H, ok))}

def Lg.tot.any.go(funcs, in_func, s, st, b, Q, H, t, g):
  match t:
    case Tuple{+f, ok}:
      lg.tot.any_go(Cr.Cir.exec.go(g, funcs, in_func, s, st), f, g, funcs, in_func, s, st, b, Q, H, {==}, ok)

def Lg.tot.any(s, st, b, Q, H, t, g):
  Lg.tot.any.go([], False{}, s, st, b, Q, H, t, g)

def lg.while.done_ok(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool}, q: Q(st)) ->
  Lg.Ok(Cr.Cir.exec.go(1n, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, he) :
    Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(0n, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
    Lg.Ok(Cr.Cir.exec.if.of(_, u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(0n, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  q

def Lg.tot.while.done.go(funcs, in_func, c, body, st, b, Q, H, v, he, hz, q):
  (1n, lg.while.done_ok(funcs, in_func, c, body, st, b, Q, H, v, he, hz, q))

def Lg.tot.while.done(c, body, st, b, Q, H, v, he, hz, q):
  Lg.tot.while.done.go([], False{}, c, body, st, b, Q, H, v, he, hz, q)

def lg.then_no_br_ok(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, +lim: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(Cr.Cir.exec.then(o, k), lim, b, Q, H)) -> Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.no_br(o), k), lim, b, Q, H):
  match o:
    case Cr.Cir.Out.next{_}:
      ok
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def lg.while.step_ok(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.seq{body, Cr.Cir.Stmt.while{c, body}}, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, c, st), Some{v}, he) :
    Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  %Equal.sym(Bool, U32.is_zero(v), False{}, hz) :
    Lg.Ok(Cr.Cir.exec.if.of(_, u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
      t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  lg.then_no_br_ok(Cr.Cir.exec.go(f, funcs, in_func, body, st), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
    Lg.Lim(st), b, Q, H,
    (%lg.exec.seq.go(f, funcs, in_func, body, Cr.Cir.Stmt.while{c, body}, st) : Lg.Ok(_, Lg.Lim(st), b, Q, H); ok))

def lg.while.step_go(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  ts: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{body, Cr.Cir.Stmt.while{c, body}}, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.while{c, body}, st, b, Q, H):
  match ts:
    case Tuple{+f, ok}:
      (1n+f, lg.while.step_ok(f, funcs, in_func, c, body, st, b, Q, H, v, he, hz, ok))

def Lg.tot.while.step.go(funcs, in_func, c, body, st, b, Q, H, v, he, hz, t):
  lg.while.step_go(funcs, in_func, c, body, st, b, Q, H, v, he, hz,
    Lg.tot.seq.go(funcs, in_func, body, Cr.Cir.Stmt.while{c, body}, st, b, Q, H, t))

def Lg.tot.while.step(c, body, st, b, Q, H, v, he, hz, t):
  Lg.tot.while.step.go([], False{}, c, body, st, b, Q, H, v, he, hz, t)

# a primitive's WP.ok is its Ok
def lg.wpok(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, w: Lg.WP.ok(o, lim, b, K, H)) -> Lg.Ok(o, lim, b, x => K(H, x), H):
  match o:
    case Cr.Cir.Out.next{x}:
      w
    case Cr.Cir.Out.br{_, _}:
      w
    case Cr.Cir.Out.halt{k, x}:
      w
    case Cr.Cir.Out.out_of_memory{}:
      w
    case Cr.Cir.Out.trap{}:
      w
    case Cr.Cir.Out.not_done{}:
      w

# tot.of_wp for an if, by z = U32.is_zero of its condition's value x
def lg.ofwp.pick(z: Bool, +x: U32, +hz: {U32.is_zero(x) == z : Bool}, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval.in(in_func, c, st) == Some{x} : Maybe<&2, U32>},
  w: Lg.WP.pick(z, k => h => Lg.WP.go(funcs, in_func, t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP.go(funcs, in_func, e, b, q => y => k(q, y), j => y => h(j, y), st), K, H),
  iht: Lg.WP.go(funcs, in_func, t, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot.go(funcs, in_func, t, st, b, y => K(H, y), H),
  ihe: Lg.WP.go(funcs, in_func, e, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot.go(funcs, in_func, e, st, b, y => K(H, y), H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H):
  match z:
    case False{}:
      Lg.tot.if.go(funcs, in_func, c, t, e, st, b, y => K(H, y), H, x, ev,
        (%Equal.sym(Bool, U32.is_zero(x), False{}, hz) : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); iht(w)))
    case True{}:
      Lg.tot.if.go(funcs, in_func, c, t, e, st, b, y => K(H, y), H, x, ev,
        (%Equal.sym(Bool, U32.is_zero(x), True{}, hz) : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); ihe(w)))

# tot.of_wp for an if, by its condition's value v
def lg.ofwp.if(v: Maybe<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval.in(in_func, c, st) == v : Maybe<&2, U32>},
  w: Lg.WP.if(v, k => h => Lg.WP.go(funcs, in_func, t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP.go(funcs, in_func, e, b, q => y => k(q, y), j => y => h(j, y), st), K, H),
  iht: Lg.WP.go(funcs, in_func, t, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot.go(funcs, in_func, t, st, b, y => K(H, y), H),
  ihe: Lg.WP.go(funcs, in_func, e, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot.go(funcs, in_func, e, st, b, y => K(H, y), H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H):
  match v:
    case Some{+x}:
      lg.ofwp.pick(U32.is_zero(x), x, {==}, funcs, in_func, c, t, e, st, b, K, H, ev, w, iht, ihe)
    case None{}:
      match w:

def Lg.tot.of_wp.go(funcs, in_func, s, st, b, K, H, w):
  match s:
    case Cr.Cir.Stmt.nop{}:
      (0n, w)
    case Cr.Cir.Stmt.set{r, e}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.set{r, e}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.store{k, c, v}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{k, c, v}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.alloc{r}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.alloc{r}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.release{c}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.release{c}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.emit{v}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.emit{v}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.seq{+a, +c}:
      Lg.tot.seq.go(funcs, in_func, a, c, st, b, y => K(H, y), H,
        Lg.tot.wk.go(funcs, in_func, a, st, b, b, x => Lg.WP.go(funcs, in_func, c, b, k => y => K(k, y), j => y => H(j, y), x),
          x => Lg.Tot.go(funcs, in_func, c, x, b, y => K(H, y), H),
          j => y => H(j, y), H, lg.le_refl(b),
          x => wx => Lg.tot.of_wp.go(funcs, in_func, c, x, b, k => y => K(k, y), j => y => H(j, y), wx), k => x => hx => hx,
          Lg.tot.of_wp.go(funcs, in_func, a, st, b, h => x => Lg.WP.go(funcs, in_func, c, b, k => y => K(k, y), j => y => h(j, y), x), j => y => H(j, y), w)))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      lg.ofwp.if(Cr.Cir.eval.in(in_func, c, st), funcs, in_func, c, t, e, st, b, K, H, {==}, w,
        wt => Lg.tot.of_wp.go(funcs, in_func, t, st, b, q => y => K(q, y), j => y => H(j, y), wt),
        we => Lg.tot.of_wp.go(funcs, in_func, e, st, b, q => y => K(q, y), j => y => H(j, y), we))
    case Cr.Cir.Stmt.br_table{e, n}:
      w
    case Cr.Cir.Stmt.arm{inner, body, rem}:
      w
    case Cr.Cir.Stmt.switch_end{inner, other}:
      w
    case Cr.Cir.Stmt.while{c, body}:
      w
    case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      w
    case Cr.Cir.Stmt.halt{k}:
      (0n, lg.wpok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.halt{k}, st), Lg.Lim(st), b, K, H, w))

def Lg.tot.of_wp(s, st, b, K, H, w):
  Lg.tot.of_wp.go([], False{}, s, st, b, K, H, w)

# s is a primitive (runs the same at any fuel)
def lg.is_prim(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.seq{_, _}:
      False{}
    case Cr.Cir.Stmt.if{_, _, _}:
      False{}
    case Cr.Cir.Stmt.br_table{_, _}:
      False{}
    case Cr.Cir.Stmt.arm{_, _, _}:
      False{}
    case Cr.Cir.Stmt.switch_end{_, _}:
      False{}
    case Cr.Cir.Stmt.while{_, _}:
      False{}
    case Cr.Cir.Stmt.call{_, _, _, _}:
      False{}
    case _:
      True{}

# a primitive runs the same with any fuel
def lg.prim.ok(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +lim: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +np: {lg.is_prim(s) == True{} : Bool}, ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, s, st), lim, b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, s, st), lim, b, Q, H):
  match f:
    case 0n:
      ok
    case 1n+p:
      match s:
        case Cr.Cir.Stmt.nop{}:
          ok
        case Cr.Cir.Stmt.set{r, e}:
          ok
        case Cr.Cir.Stmt.store{k, c, v}:
          ok
        case Cr.Cir.Stmt.alloc{r}:
          ok
        case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
          ok
        case Cr.Cir.Stmt.release{c}:
          ok
        case Cr.Cir.Stmt.emit{v}:
          ok
        case Cr.Cir.Stmt.seq{a, c}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.if{c, t, e}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.br_table{e, n}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.br_table{e, n}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.arm{inner, body, rem}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.arm{inner, body, rem}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.switch_end{inner, other}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.switch_end{inner, other}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.while{c, body}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.while{c, body}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.halt{k}:
          ok

# a primitive's Ok is its WP.ok
def lg.okwp(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, w: Lg.Ok(o, lim, b, x => K(H, x), H)) -> Lg.WP.ok(o, lim, b, K, H):
  match o:
    case Cr.Cir.Out.next{x}:
      w
    case Cr.Cir.Out.br{_, _}:
      w
    case Cr.Cir.Out.halt{k, x}:
      w
    case Cr.Cir.Out.out_of_memory{}:
      w
    case Cr.Cir.Out.trap{}:
      w
    case Cr.Cir.Out.not_done{}:
      w

# the WP.ok of a primitive from its Tot
def lg.prim.wp(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +np: {lg.is_prim(s) == True{} : Bool}, t: Lg.Tot.go(funcs, in_func, s, st, b, x => K(H, x), H)) ->
  Lg.WP.ok(Cr.Cir.exec.go(0n, funcs, in_func, s, st), Lg.Lim(st), b, K, H):
  match t:
    case Tuple{+f, ok}:
      lg.okwp(Cr.Cir.exec.go(0n, funcs, in_func, s, st), Lg.Lim(st), b, K, H,
        lg.prim.ok(f, funcs, in_func, s, st, Lg.Lim(st), b, x => K(H, x), H, np, ok))

# a sequence's first part, by its outcome o with the fuel f
def lg.split.go(o: Cr.Cir.Out, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eq: {Cr.Cir.exec.go(f, funcs, in_func, a, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(Cr.Cir.exec.then(o, t => Cr.Cir.exec.go(f, funcs, in_func, c, t)), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Lg.Tot.go(funcs, in_func, c, x, b, Q, H), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (f, (%Equal.sym(Nat, Lg.Lim(x), Lg.Lim(st), lg.lim.eq(x, st, Lg.frame.fixed.go(f, funcs, in_func, a, st, x, eq))) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, c, x), _, b, Q, H); ok))
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{k, x}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

# the Tot of a sequence gives its first part's, to a state from which the second runs
def lg.seq.split(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, a, st, b, x => Lg.Tot.go(funcs, in_func, c, x, b, Q, H), H):
  match t:
    case Tuple{+f, ok}:
      (f, lg.split.go(Cr.Cir.exec.go(f, funcs, in_func, a, st), f, funcs, in_func, a, c, st, b, Q, H, {==},
        (%lg.exec.seq.go(f, funcs, in_func, a, c, st) : Lg.Ok(_, Lg.Lim(st), b, Q, H); ok)))

# an if's run by z = U32.is_zero of its condition's value: its branch's run
def lg.if.of.back(z: Bool, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ok: Lg.Ok(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.go(f, funcs, in_func, t, st), u => Cr.Cir.exec.go(f, funcs, in_func, e, st)), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, z, e, t), st), Lg.Lim(st), b, Q, H):
  match z:
    case False{}:
      ok
    case True{}:
      ok

# the run of an if whose condition has the value x is its branch's
def lg.if.back(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +x: U32, +ev: {Cr.Cir.eval.in(in_func, c, st) == Some{x} : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st), Lg.Lim(st), b, Q, H):
  match f:
    case 0n:
      lg.if.of.back(U32.is_zero(x), 0n, funcs, in_func, t, e, st, b, Q, H,
        (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st)), Lg.Lim(st), b, Q, H);
          lg.out.no_br_back(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st)),
            Lg.Lim(st), b, Q, H, ok)))
    case 1n+p:
      lg.if.of.back(U32.is_zero(x), 1n+p, funcs, in_func, t, e, st, b, Q, H,
        (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(1n+p, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+p, funcs, in_func, e, st)), Lg.Lim(st), b, Q, H);
          lg.out.no_br_back(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st), u => Cr.Cir.exec.go(1n+p, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+p, funcs, in_func, e, st)),
            Lg.Lim(st), b, Q, H, ok)))

# an if whose condition has no value traps: no Tot holds of it
def lg.if.none(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, -c: Cr.Cir.Expr, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval.in(in_func, c, st) == None{} : Maybe<&2, U32>},
  tt: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st, b, Q, H)) -> Empty:
  match tt:
    case Tuple{+f, ok}:
      match f:
        case 0n:
          (%ev : Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st))), Lg.Lim(st), b, Q, H); ok)
        case 1n+p:
          (%ev : Lg.Ok(Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(1n+p, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+p, funcs, in_func, e, st))), Lg.Lim(st), b, Q, H); ok)

# the Tot of an if whose condition has the value x gives its branch's
def lg.if.split(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +x: U32, +ev: {Cr.Cir.eval.in(in_func, c, st) == Some{x} : Maybe<&2, U32>},
  tt: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st, b, Q, H):
  match tt:
    case Tuple{+f, ok}:
      (f, lg.if.back(f, funcs, in_func, c, t, e, st, b, Q, H, x, ev, ok))

# tot.of_wp's converse for an if, by z = U32.is_zero of its condition's value
def lg.oftot.pick(z: Bool, +x: U32, +hz: {U32.is_zero(x) == z : Bool}, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  tp: Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st, b, y => K(H, y), H),
  iht: Lg.Tot.go(funcs, in_func, t, st, b, y => K(H, y), H) -> Lg.WP.go(funcs, in_func, t, b, q => y => K(q, y), j => y => H(j, y), st),
  ihe: Lg.Tot.go(funcs, in_func, e, st, b, y => K(H, y), H) -> Lg.WP.go(funcs, in_func, e, b, q => y => K(q, y), j => y => H(j, y), st)) ->
  Lg.WP.pick(z, k => h => Lg.WP.go(funcs, in_func, t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP.go(funcs, in_func, e, b, q => y => k(q, y), j => y => h(j, y), st), K, H):
  match z:
    case False{}:
      iht((%hz : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); tp))
    case True{}:
      ihe((%hz : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); tp))

# tot.of_wp's converse for an if, by its condition's value v
def lg.oftot.if(v: Maybe<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval.in(in_func, c, st) == v : Maybe<&2, U32>},
  tt: Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H),
  iht: Lg.Tot.go(funcs, in_func, t, st, b, y => K(H, y), H) -> Lg.WP.go(funcs, in_func, t, b, q => y => K(q, y), j => y => H(j, y), st),
  ihe: Lg.Tot.go(funcs, in_func, e, st, b, y => K(H, y), H) -> Lg.WP.go(funcs, in_func, e, b, q => y => K(q, y), j => y => H(j, y), st)) ->
  Lg.WP.if(v, k => h => Lg.WP.go(funcs, in_func, t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP.go(funcs, in_func, e, b, q => y => k(q, y), j => y => h(j, y), st), K, H):
  match v:
    case Some{+x}:
      lg.oftot.pick(U32.is_zero(x), x, {==}, funcs, in_func, c, t, e, st, b, K, H,
        lg.if.split(funcs, in_func, c, t, e, st, b, y => K(H, y), H, x, ev, tt), iht, ihe)
    case None{}:
      lg.if.none(funcs, in_func, c, t, e, st, b, y => K(H, y), H, ev, tt)

def Lg.wp.of_tot.go(funcs, in_func, s, st, b, K, H, t):
  match s:
    case Cr.Cir.Stmt.nop{}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.nop{}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.set{+r, +e}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.set{r, e}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.store{k, c, v}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.alloc{+r}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.alloc{r}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.release{+c}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.release{c}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.emit{+v}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.emit{v}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.seq{+a, +c}:
      Lg.wp.of_tot.go(funcs, in_func, a, st, b, h => x => Lg.WP.go(funcs, in_func, c, b, k => y => K(k, y), j => y => h(j, y), x), j => y => H(j, y),
        Lg.tot.wk.go(funcs, in_func, a, st, b, b, x => Lg.Tot.go(funcs, in_func, c, x, b, y => K(H, y), H),
          x => Lg.WP.go(funcs, in_func, c, b, k => y => K(k, y), j => y => H(j, y), x),
          H, j => y => H(j, y), lg.le_refl(b),
          x => tc => Lg.wp.of_tot.go(funcs, in_func, c, x, b, k => y => K(k, y), j => y => H(j, y), tc), k => x => hx => hx,
          lg.seq.split(funcs, in_func, a, c, st, b, y => K(H, y), H, t)))
    case Cr.Cir.Stmt.if{+c, +t2, +e}:
      lg.oftot.if(Cr.Cir.eval.in(in_func, c, st), funcs, in_func, c, t2, e, st, b, K, H, {==}, t,
        tt => Lg.wp.of_tot.go(funcs, in_func, t2, st, b, q => y => K(q, y), j => y => H(j, y), tt),
        te => Lg.wp.of_tot.go(funcs, in_func, e, st, b, q => y => K(q, y), j => y => H(j, y), te))
    case Cr.Cir.Stmt.br_table{e, n}:
      t
    case Cr.Cir.Stmt.arm{inner, body, rem}:
      t
    case Cr.Cir.Stmt.switch_end{inner, other}:
      t
    case Cr.Cir.Stmt.while{c, body}:
      t
    case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      t
    case Cr.Cir.Stmt.halt{+k}:
      lg.prim.wp(funcs, in_func, Cr.Cir.Stmt.halt{k}, st, b, K, H, {==}, t)

def Lg.wp.of_tot(s, st, b, K, H, t):
  Lg.wp.of_tot.go([], False{}, s, st, b, K, H, t)

def Lg.wp.wk.go(funcs, in_func, s, st, b, b2, K, K2, H, H2, hb, hk, hh, w):
  Lg.wp.of_tot.go(funcs, in_func, s, st, b2, K2, H2,
    Lg.tot.wk.go(funcs, in_func, s, st, b, b2, x => K(H, x), x => K2(H2, x), H, H2, hb, hk, hh,
      Lg.tot.of_wp.go(funcs, in_func, s, st, b, K, H, w)))

def Lg.wp.wk(s, st, b, b2, K, K2, H, H2, hb, hk, hh, w):
  Lg.wp.wk.go([], False{}, s, st, b, b2, K, K2, H, H2, hb, hk, hh, w)

def lg.tot.frame_go(o: Cr.Cir.Out, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec.go(f, funcs, in_func, s, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(o, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Q(x) & ({Lg.St.kept(st, x, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(x) == Lg.St.fixed(st) : Lg.St.Fixed}), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (ok, (lg.frame.kept.go(f, funcs, in_func, s, st, x, eq), Lg.frame.fixed.go(f, funcs, in_func, s, st, x, eq)))
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def Lg.tot.frame.go(funcs, in_func, s, st, b, Q, H, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.tot.frame_go(Cr.Cir.exec.go(f, funcs, in_func, s, st), f, funcs, in_func, s, st, b, Q, H, {==}, ok))

def Lg.tot.frame(s, st, b, Q, H, t):
  Lg.tot.frame.go([], False{}, s, st, b, Q, H, t)

def lg.tot.frame_out_go(o: Cr.Cir.Out, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +ne: {Lg.Cir.emits(s) == False{} : Bool},
  +eq: {Cr.Cir.exec.go(f, funcs, in_func, s, st) == o : Cr.Cir.Out}, ok: Lg.Ok(o, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Q(x) & ({Lg.St.out(x) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(x) == Lg.St.outn(st) : U32}), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (ok, lg.frame.out.go(f, funcs, in_func, s, st, x, eq, ne))
    case Cr.Cir.Out.br{_, _}:
      ok
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def Lg.tot.frame_out.go(funcs, in_func, s, st, b, Q, H, ne, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.tot.frame_out_go(Cr.Cir.exec.go(f, funcs, in_func, s, st), f, funcs, in_func, s, st, b, Q, H, ne, {==}, ok))

def Lg.tot.frame_out(s, st, b, Q, H, ne, t):
  Lg.tot.frame_out.go([], False{}, s, st, b, Q, H, ne, t)
