# compiler: layer B1, the proofs of logic/spec.bend
# =================================================
#
# One def per law of logic/spec.bend. A def whose body is ?TODO is still
# open. The route: exec.more by induction on the fuel, then on the statement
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
    case Cr.Cir.Out.halt{_, _}:
      ({==}, ok)
    case Cr.Cir.Out.out_of_memory{}:
      ({==}, ok)
    case Cr.Cir.Out.trap{}:
      match ok:
    case Cr.Cir.Out.not_done{}:
      match ok:

# a sequence's run, at any fuel
def lg.exec.seq(+f: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec(f, Cr.Cir.Stmt.seq{a, c}, st) == Cr.Cir.exec.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, c, t)) : Cr.Cir.Out}:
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
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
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
    case Cr.Cir.Out.halt{s, st}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      d

# the rest of a seq, after the same outcome o
def lg.mono.then(o: Cr.Cir.Out, -f: Nat, -g: Nat, -b: Cr.Cir.Stmt, d: lg.Ends(Cr.Cir.exec.then(o, t => Cr.Cir.exec(f, b, t))),
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec(f, b, t)) -> {Cr.Cir.exec(f, b, t) == Cr.Cir.exec(g, b, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(o, t => Cr.Cir.exec(f, b, t)) == Cr.Cir.exec.then(o, t => Cr.Cir.exec(g, b, t)) : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{st}:
      ih(st, d)
    case Cr.Cir.Out.halt{s, st}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

# a seq: its first part by ha, then the rest by ih
def lg.mono.seq(+f: Nat, -g: Nat, +a: Cr.Cir.Stmt, -b: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +d: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t))),
  ha: lg.Ends(Cr.Cir.exec(f, a, st)) -> {Cr.Cir.exec(f, a, st) == Cr.Cir.exec(g, a, st) : Cr.Cir.Out},
  ih: @t: Cr.Cir.State -> lg.Ends(Cr.Cir.exec(f, b, t)) -> {Cr.Cir.exec(f, b, t) == Cr.Cir.exec(g, b, t) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t)) ==
    Cr.Cir.exec.then(Cr.Cir.exec(g, a, st), t => Cr.Cir.exec(g, b, t)) : Cr.Cir.Out}:
  +e = ha(lg.ends.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t), d))
  %e : {Cr.Cir.exec.then(Cr.Cir.exec(f, a, st), t => Cr.Cir.exec(f, b, t)) ==
    Cr.Cir.exec.then(_, t => Cr.Cir.exec(g, b, t)) : Cr.Cir.Out}
  lg.mono.then(Cr.Cir.exec(f, a, st), f, g, b, d, ih)

def lg.mono.if.of(z: Bool, -f: Nat, -g: Nat, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st))),
  ht: lg.Ends(Cr.Cir.exec(f, t, st)) -> {Cr.Cir.exec(f, t, st) == Cr.Cir.exec(g, t, st) : Cr.Cir.Out},
  he: lg.Ends(Cr.Cir.exec(f, e, st)) -> {Cr.Cir.exec(f, e, st) == Cr.Cir.exec(g, e, st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st)) ==
    Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(g, t, st), u => Cr.Cir.exec(g, e, st)) : Cr.Cir.Out}:
  match z:
    case False{}:
      ht(d)
    case True{}:
      he(d)

# an if: the branch that its condition takes
def lg.mono.if(c: Maybe<&2, U32>, -f: Nat, -g: Nat, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if(c, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st))),
  ht: lg.Ends(Cr.Cir.exec(f, t, st)) -> {Cr.Cir.exec(f, t, st) == Cr.Cir.exec(g, t, st) : Cr.Cir.Out},
  he: lg.Ends(Cr.Cir.exec(f, e, st)) -> {Cr.Cir.exec(f, e, st) == Cr.Cir.exec(g, e, st) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if(c, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st)) ==
    Cr.Cir.exec.if(c, u => Cr.Cir.exec(g, t, st), u => Cr.Cir.exec(g, e, st)) : Cr.Cir.Out}:
  match c:
    case Some{x}:
      lg.mono.if.of(U32.is_zero(x), f, g, t, e, st, d, ht, he)
    case None{}:
      {==}

def lg.mono.wh.of(z: Bool, -f: Nat, -g: Nat, -c: Cr.Cir.Expr, -body: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st})),
  h: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t))) ->
    {Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)) ==
      Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st}) ==
   Cr.Cir.exec.if.of(z, u => Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st}) : Cr.Cir.Out}:
  match z:
    case False{}:
      h(d)
    case True{}:
      {==}

# a round of a while: its body, then the while again
def lg.mono.wh(v: Maybe<&2, U32>, -f: Nat, -g: Nat, -c: Cr.Cir.Expr, -body: Cr.Cir.Stmt, -st: Cr.Cir.State,
  d: lg.Ends(Cr.Cir.exec.if(v, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st})),
  h: lg.Ends(Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t))) ->
    {Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)) ==
      Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)) : Cr.Cir.Out}) ->
  {Cr.Cir.exec.if(v, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st}) ==
   Cr.Cir.exec.if(v, u => Cr.Cir.exec.then(Cr.Cir.exec(g, body, st), t => Cr.Cir.exec(g, Cr.Cir.Stmt.while{c, body}, t)),
    u => Cr.Cir.Out.next{st}) : Cr.Cir.Out}:
  match v:
    case Some{x}:
      lg.mono.wh.of(U32.is_zero(x), f, g, c, body, st, d, h)
    case None{}:
      {==}

# more fuel keeps a run that ends
def lg.mono(+f: Nat, +g: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +le: N.Le(f, g), +d: lg.Ends(Cr.Cir.exec(f, s, st))) ->
  {Cr.Cir.exec(f, s, st) == Cr.Cir.exec(g, s, st) : Cr.Cir.Out}:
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
        case Cr.Cir.Stmt.emit{v}:
          {==}
        case Cr.Cir.Stmt.seq{+a, +b}:
          lg.mono.seq(0n, 1n+h, a, b, st, d, x => lg.mono(0n, 1n+h, a, st, le, x), t => x => lg.mono(0n, 1n+h, b, t, le, x))
        case Cr.Cir.Stmt.if{c, +t, +e}:
          lg.mono.if(Cr.Cir.eval(c, st), 0n, 1n+h, t, e, st, d, x => lg.mono(0n, 1n+h, t, st, le, x),
            x => lg.mono(0n, 1n+h, e, st, le, x))
        case Cr.Cir.Stmt.while{c, body}:
          Empty.absurd({Cr.Cir.exec(0n, Cr.Cir.Stmt.while{c, body}, st) == Cr.Cir.exec(1n+h, Cr.Cir.Stmt.while{c, body}, st) : Cr.Cir.Out}, d)
        case Cr.Cir.Stmt.halt{x}:
          {==}
    case 1n+p 0n:
      Empty.absurd({Cr.Cir.exec(1n+p, s, st) == Cr.Cir.exec(0n, s, st) : Cr.Cir.Out}, le)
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
        case Cr.Cir.Stmt.emit{v}:
          {==}
        case Cr.Cir.Stmt.seq{+a, +b}:
          lg.mono.seq(1n+p, 1n+h, a, b, st, d, x => lg.mono(1n+p, 1n+h, a, st, le, x), t => x => lg.mono(1n+p, 1n+h, b, t, le, x))
        case Cr.Cir.Stmt.if{c, +t, +e}:
          lg.mono.if(Cr.Cir.eval(c, st), 1n+p, 1n+h, t, e, st, d, x => lg.mono(1n+p, 1n+h, t, st, le, x),
            x => lg.mono(1n+p, 1n+h, e, st, le, x))
        case Cr.Cir.Stmt.while{+c, +body}:
          lg.mono.wh(Cr.Cir.eval(c, st), p, h, c, body, st, d,
            x => lg.mono.seq(p, h, body, Cr.Cir.Stmt.while{c, body}, st, x, y => lg.mono(p, h, body, st, le, y),
              t => y => lg.mono(p, h, Cr.Cir.Stmt.while{c, body}, t, le, y)))
        case Cr.Cir.Stmt.halt{x}:
          {==}

# Laws
# ----

def Lg.exec.more(f, g, s, st, d):
  Equal.sym(Cr.Cir.Out, Cr.Cir.exec(f, s, st), Cr.Cir.exec(Nat.add(f, g), s, st),
    lg.mono(f, Nat.add(f, g), s, st, N.le_add_r(f, g), lg.ends.of(Cr.Cir.exec(f, s, st), d)))

def Lg.reg.set(st, r, v, q, hr):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      K.list.get_set(U32, regs, r, v, q, hr)

def Lg.reg.some(st, q, hq):
  match st:
    case Cr.Cir.State{+regs, cells, next, first, image, pages, limit, input, out, outn}:
      K.list.get_lt(U32, regs, q, 0, hq)

def Lg.reg.lt(st, q, c, hq):
  match st:
    case Cr.Cir.State{+regs, cells, next, first, image, pages, limit, input, out, outn}:
      K.list.lt_get(U32, regs, q, c, hq)

def Lg.reg.store(st, k, c, v, q):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.reg.alloc(st, r, p, q, hr):
  match st:
    case Cr.Cir.State{regs, cells, +next, first, image, pages, limit, input, out, outn}:
      K.list.get_set(U32, regs, r, next, q, hr)

def Lg.reg.emit(st, v, p, q):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.nregs.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      K.list.length_set(U32, regs, r, v)

def Lg.nregs.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.nregs.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, +next, first, image, pages, limit, input, out, outn}:
      K.list.length_set(U32, regs, r, next)

def Lg.nregs.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.cells.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i12(+x: Cr.Cir.Cell, +g: Cmp, +g1: Cr.Cir.Cell) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, g)), x, g1) : Cr.Cir.Cell}:
  match g:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i11(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cr.Cir.Cell, +g1: Cmp, +hg: {g1 == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {g == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, True{}, g1)), x, g) : Cr.Cir.Cell}:
  match g1:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i10(+x: Cr.Cir.Cell, +g: Cmp, +g1: Cr.Cir.Cell) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, g1) : Cr.Cir.Cell}:
  %K.cmp.fin_ff(g) :
    {Bool.pick(Cr.Cir.Cell, _, x, g1) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, g1) : Cr.Cir.Cell}
  {==}

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i5(+p: Nat, +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}:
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

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i4(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp, +hg: {g == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match iwt jwt:
        case WNil{} WNil{}:
          (%Equal.sym(Cmp, g, Word.cmp(0n, WNil{}, WNil{}), hg) : {Cr.Cir.Cell{0, 0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, False{}, _)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
    case 1n+p1:
      match iwt jwt:
        case WCon{False{}, iwtt} WCon{False{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{False{}, iwtt} WCon{True{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, iwtt} WCon{False{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, iwtt} WCon{True{}, jwtt}:
          (%Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, g)), False{}, K.cmp.fin_tf(g)) : {Cr.Cir.Cell{0, 0, 0, 0, 0} == Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i3(+p: Nat, +iwt: Word(p), +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp, +hg: {g == Word.cmp(p, iwt, jwt) : Cmp}) ->
  {Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, True{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}:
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

# gen2 --ind: a helper lemma (proven)
def cells.get_set.i2(+p: Nat, +x: Cr.Cir.Cell, +jwt: Word(p), +g: Cmp) ->
  {Bool.pick(Cr.Cir.Cell, Cmp.is_eq(g), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}:
  match p:
    case 0n:
      match jwt:
        case WNil{}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
    case 1n+p1:
      match jwt:
        case WCon{False{}, jwtt}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})
        case WCon{True{}, jwtt}:
          (%K.cmp.fin_ff(g) : {Bool.pick(Cr.Cir.Cell, _, x, Cr.Cir.Cell{0, 0, 0, 0, 0}) == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, g)), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; {==})

# gen2 --ind: a helper lemma (proven)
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
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i2(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.none{} WCon{False{}, iwt} WCon{True{}, jwt}:
          cells.get_set.i3(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.none{} WCon{True{}, iwt} WCon{False{}, jwt}:
          cells.get_set.i4(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.none{} WCon{True{}, iwt} WCon{True{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i5(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.one{m0} WCon{False{}, iwt} WCon{False{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i2(p, x, jwt, Word.cmp(p, iwt, jwt)))
        case Cr.Cir.Cells.one{m0} WCon{False{}, iwt} WCon{True{}, jwt}:
          cells.get_set.i3(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.one{m0} WCon{True{}, iwt} WCon{False{}, jwt}:
          cells.get_set.i4(p, iwt, x, jwt, Word.cmp(p, iwt, jwt), {==})
        case Cr.Cir.Cells.one{m0} WCon{True{}, iwt} WCon{True{}, jwt}:
          (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.set.at(p, iwt, Cr.Cir.Cells.none{}, x)), Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp(p, iwt, jwt)), x, Cr.Cir.Cells.get.at(p, jwt, Cr.Cir.Cells.none{})), cells.get_set.i1(p, Cr.Cir.Cells.none{}, iwt, x, jwt)) : {_ == Bool.pick(Cr.Cir.Cell, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, iwt, jwt))), x, Cr.Cir.Cell{0, 0, 0, 0, 0}) : Cr.Cir.Cell}; cells.get_set.i5(p, x, jwt, Word.cmp(p, iwt, jwt)))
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
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      {==}
    case 0n Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      {==}
    case 1n Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      {==}
    case 2n Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      {==}
    case 3n Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      {==}
    case 4n Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      K.bool.tf2({Cr.Cir.Cell.get(5n+jp, Cr.Cir.Cell.set(4n, Cr.Cir.Cell{x0, x1, x2, x3, x4}, v)) == Bool.pick(U32, Nat.is_eq(4n, 5n+jp), v, Cr.Cir.Cell.get(5n+jp, Cr.Cir.Cell{x0, x1, x2, x3, x4})) : U32}, Nat.is_le(5n+jp, 4n), hj, {==})
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 0n:
      {==}
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 1n:
      {==}
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 2n:
      {==}
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 3n:
      {==}
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 4n:
      K.bool.ff({Cr.Cir.Cell.get(4n, Cr.Cir.Cell.set(5n+kp, Cr.Cir.Cell{x0, x1, x2, x3, x4}, v)) == Bool.pick(U32, Nat.is_eq(5n+kp, 4n), v, Cr.Cir.Cell.get(4n, Cr.Cir.Cell{x0, x1, x2, x3, x4})) : U32}, hk)
    case 5n+kp Cr.Cir.Cell{x0, x1, x2, x3, x4} 5n+jp:
      K.bool.tf2({Cr.Cir.Cell.get(5n+jp, Cr.Cir.Cell.set(5n+kp, Cr.Cir.Cell{x0, x1, x2, x3, x4}, v)) == Bool.pick(U32, Nat.is_eq(5n+kp, 5n+jp), v, Cr.Cir.Cell.get(5n+jp, Cr.Cir.Cell{x0, x1, x2, x3, x4})) : U32}, Nat.is_le(5n+jp, 4n), hj, {==})

def Lg.next.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.next.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.outn.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.fixed.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.set(st, r, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.store(st, k, c, v):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.alloc(st, r, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      {==}

def Lg.lim.emit(st, v, p):
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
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

def lg.out.is_next(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.next{_}:
      Unit
    case _:
      Empty

def lg.out.val(o: Cr.Cir.Out, d: Cr.Cir.State) -> Cr.Cir.State:
  match o:
    case Cr.Cir.Out.next{x}:
      x
    case _:
      d

def lg.out.next_inj(+a: Cr.Cir.State, +b: Cr.Cir.State, +e: {Cr.Cir.Out.next{a} == Cr.Cir.Out.next{b} : Cr.Cir.Out}) ->
  {a == b : Cr.Cir.State}:
  Equal.cong(Cr.Cir.Out, Cr.Cir.State, o => lg.out.val(o, a), Cr.Cir.Out.next{a}, Cr.Cir.Out.next{b}, e)

def lg.inv.set_if(ok: Bool, +regs: List<&2, U32>, +r: Nat, +x: U32, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(ok, regs, r, x), Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {st2 == Lg.St.set(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, x) : Cr.Cir.State}:
  match ok:
    case True{}:
      Equal.sym(Cr.Cir.State, Lg.St.set(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, x), st2,
        lg.out.next_inj(Lg.St.set(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, x), st2, e))
    case False{}:
      Empty.absurd({st2 == Lg.St.set(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, x) : Cr.Cir.State},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.set(+r: Nat, v: Maybe<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.set(r, v, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  k: @+x: U32 -> @+eq: {st2 == Lg.St.set(st, r, x) : Cr.Cir.State} -> G) -> G:
  match v st:
    case Some{+x} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      k(x, lg.inv.set_if(Nat.is_lt(r, List.length(&2, U32, regs)), regs, r, x, cells, next, first, image, pages, limit, input, out, outn, st2, e))
    case None{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.store_if(ok: Bool, +k: Nat, +i: U32, +x: U32, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.store.if(ok, k, i, x, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {st2 == Lg.St.store(st, k, i, x) : Cr.Cir.State}:
  match ok st:
    case True{} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Equal.sym(Cr.Cir.State, Lg.St.store(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, k, i, x), st2,
        lg.out.next_inj(Lg.St.store(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, k, i, x), st2, e))
    case False{} _:
      Empty.absurd({st2 == Lg.St.store(st, k, i, x) : Cr.Cir.State},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.store(+k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.store(k, c, v, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+i: U32 -> @+x: U32 -> @+eq: {st2 == Lg.St.store(st, k, i, x) : Cr.Cir.State} -> G) -> G:
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cont(i, x, lg.inv.store_if(Cr.Cir.is_cell(i, image, first, next), k, i, x,
        Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, st2, e))
    case Some{_} None{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case None{} _ _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.alloc_of(ps: Maybe<&2, U32>, +r: Nat, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.bump.of(r, next, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, ps) == Cr.Cir.Out.next{st2} : Cr.Cir.Out},
  -G: Type,
  cont: @+p: U32 -> @+eq: {st2 == Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p) : Cr.Cir.State} -> G) -> G:
  match ps:
    case Some{+p}:
      cont(p, lg.inv.set_if(Nat.is_lt(r, List.length(&2, U32, regs)), regs, r, next,
        Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), U32.inc(next), first, image, p, limit, input, out, outn, st2, e))
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.alloc_bump(fits: Bool, +next: U32, +hf: {U32.is_lt(next, 214748364) == fits : Bool}, +r: Nat, +regs: List<&2, U32>,
  +cells: Cr.Cir.Cells, +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +outn: U32, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.bump.if(fits, r, next, pages, limit, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out},
  -G: Type,
  cont: @+p: U32 -> @+hlt: {U32.is_lt(next, 214748364) == True{} : Bool} ->
    @+eq: {st2 == Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p) : Cr.Cir.State} -> G) -> G:
  match fits:
    case True{}:
      lg.inv.alloc_of(Cr.Cir.room(U32.add(Cr.Cir.at(next), 19), pages, limit), r, regs, cells, next,
        first, image, pages, limit, input, out, outn, st2, e, G, p => eq => cont(p, hf, eq))
    case False{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.alloc_if(no_out: Bool, +r: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.alloc.if(no_out, r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} ->
    @+eq: {st2 == Lg.St.alloc(st, r, p) : Cr.Cir.State} -> G) -> G:
  match no_out st:
    case True{} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.inv.alloc_bump(U32.is_lt(next, 214748364), next, {==}, r, regs, cells, first, image, pages, limit, input, out, outn, st2, e, G, cont)
    case False{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.alloc(+r: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} ->
    @+eq: {st2 == Lg.St.alloc(st, r, p) : Cr.Cir.State} -> G) -> G:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.inv.alloc_if(U32.is_zero(outn), r, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, st2, e, G, cont)

def lg.inv.emit_of(ps: Maybe<&2, U32>, +x: U32, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.emit.of(ps, x, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+p: U32 -> @+eq: {st2 == Lg.St.emit(st, x, p) : Cr.Cir.State} -> G) -> G:
  match ps st:
    case Some{+p} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cont(p, Equal.sym(Cr.Cir.State, Lg.St.emit(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, x, p), st2,
        lg.out.next_inj(Lg.St.emit(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, x, p), st2, e)))
    case None{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.emit_if(ok: Bool, +b: U32, +x: U32, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.emit.if(ok, b, x, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+p: U32 -> @+eq: {st2 == Lg.St.emit(st, x, p) : Cr.Cir.State} -> G) -> G:
  match ok st:
    case True{} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.inv.emit_of(Cr.Cir.room(b, pages, limit), x, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, st2, e, G, cont)
    case False{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.emit(v: Maybe<&2, U32>, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.emit(v, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+x: U32 -> @+p: U32 -> @+eq: {st2 == Lg.St.emit(st, x, p) : Cr.Cir.State} -> G) -> G:
  match v st:
    case Some{+x} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +b = U32.add(Cr.Cir.at(next), outn)
      lg.inv.emit_if(U32.is_lt(next, 214748365) && U32.is_ge(b, outn), b, x,
        Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, st2, e, G, p => eq => cont(x, p, eq))
    case None{} _:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.then(o: Cr.Cir.Out, -k: Cr.Cir.State -> Cr.Cir.Out, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.then(o, k) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  cont: @+x: Cr.Cir.State -> @+h1: {o == Cr.Cir.Out.next{x} : Cr.Cir.Out} -> @+h2: {k(x) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match o:
    case Cr.Cir.Out.next{+x}:
      cont(x, {==}, e)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, o, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.inv.if_of(z: Bool, -y: Unit -> Cr.Cir.Out, -n: Unit -> Cr.Cir.Out, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.if.of(z, y, n) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  ky: @+h: {y(Unit{}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G,
  kn: @+h: {n(Unit{}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match z:
    case False{}:
      ky(e)
    case True{}:
      kn(e)

def lg.inv.if(v: Maybe<&2, U32>, -y: Unit -> Cr.Cir.Out, -n: Unit -> Cr.Cir.Out, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.if(v, y, n) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type,
  ky: @+h: {y(Unit{}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G,
  kn: @+h: {n(Unit{}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match v:
    case Some{x}:
      lg.inv.if_of(U32.is_zero(x), y, n, st2, e, G, ky, kn)
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.trap{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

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

def lg.kept.set(+r: Nat, +e1: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.set(r, Cr.Cir.eval(e1, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, [r]) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.set(r, Cr.Cir.eval(e1, s0), s0, st2, e, {Lg.St.kept(s0, st2, [r]) == True{} : Bool},
        x => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.set(s0, r, x), eq) : {Lg.St.kept(s0, _, [r]) == True{} : Bool}
          K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, x), [r], 0n), U32.is_le(next, next),
            lg.regs.kept_set(regs, r, x, 0n), lg.u32.le_refl(next)))

def lg.kept.store(+k: Nat, +c: Cr.Cir.Expr, +v: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.store(k, Cr.Cir.eval(c, st), Cr.Cir.eval(v, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, []) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.store(k, Cr.Cir.eval(c, s0), Cr.Cir.eval(v, s0), s0, st2, e, {Lg.St.kept(s0, st2, []) == True{} : Bool},
        i => x => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.store(s0, k, i, x), eq) : {Lg.St.kept(s0, _, []) == True{} : Bool}
          K.bool.and_i(Lg.Regs.kept(regs, regs, [], 0n), U32.is_le(next, next),
            lg.regs.kept_refl(regs, [], 0n), lg.u32.le_refl(next)))

def lg.kept.alloc(+r: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, [r]) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.alloc(r, s0, st2, e, {Lg.St.kept(s0, st2, [r]) == True{} : Bool},
        p => hlt => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.alloc(s0, r, p), eq) : {Lg.St.kept(s0, _, [r]) == True{} : Bool}
          K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, next), [r], 0n), U32.is_le(next, U32.inc(next)),
            lg.regs.kept_set(regs, r, next, 0n), lg.u32.le_inc_lt(next, 214748364, hlt)))

def lg.kept.emit(+v: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.emit(Cr.Cir.eval(v, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, []) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.emit(Cr.Cir.eval(v, s0), s0, st2, e, {Lg.St.kept(s0, st2, []) == True{} : Bool},
        x => p => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.emit(s0, x, p), eq) : {Lg.St.kept(s0, _, []) == True{} : Bool}
          K.bool.and_i(Lg.Regs.kept(regs, regs, [], 0n), U32.is_le(next, next),
            lg.regs.kept_refl(regs, [], 0n), lg.u32.le_refl(next)))

# a run keeps the registers outside Cir.writes(s) and does not move next back
def lg.frame.kept(+f: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec(f, s, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.kept(st, st2, Lg.Cir.writes(s)) == True{} : Bool}:
  match f s:
    case 0n Cr.Cir.Stmt.nop{}:
      %lg.out.next_inj(st, st2, e) : {Lg.St.kept(st, _, []) == True{} : Bool}
      lg.st.kept_refl(st, [])
    case 0n Cr.Cir.Stmt.set{r, e1}:
      lg.kept.set(r, e1, st, st2, e)
    case 0n Cr.Cir.Stmt.store{k, c, v}:
      lg.kept.store(k, c, v, st, st2, e)
    case 0n Cr.Cir.Stmt.alloc{r}:
      lg.kept.alloc(r, st, st2, e)
    case 0n Cr.Cir.Stmt.emit{v}:
      lg.kept.emit(v, st, st2, e)
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      lg.inv.then(Cr.Cir.exec(0n, a, st), t => Cr.Cir.exec(0n, b, t), st2, e,
        {Lg.St.kept(st, st2, List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b))) == True{} : Bool},
        x => h1 => h2 =>
          lg.st.kept_trans(st, x, st2, List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b)),
            lg.st.kept_app_l(st, x, Lg.Cir.writes(a), Lg.Cir.writes(b), lg.frame.kept(0n, a, st, x, h1)),
            lg.st.kept_app_r(x, st2, Lg.Cir.writes(a), Lg.Cir.writes(b), lg.frame.kept(0n, b, x, st2, h2))))
    case 0n Cr.Cir.Stmt.if{c, +t, +e1}:
      lg.inv.if(Cr.Cir.eval(c, st), u => Cr.Cir.exec(0n, t, st), u => Cr.Cir.exec(0n, e1, st), st2, e,
        {Lg.St.kept(st, st2, List.append(&2, Nat, Lg.Cir.writes(t), Lg.Cir.writes(e1))) == True{} : Bool},
        h => lg.st.kept_app_l(st, st2, Lg.Cir.writes(t), Lg.Cir.writes(e1), lg.frame.kept(0n, t, st, st2, h)),
        h => lg.st.kept_app_r(st, st2, Lg.Cir.writes(t), Lg.Cir.writes(e1), lg.frame.kept(0n, e1, st, st2, h)))
    case 0n Cr.Cir.Stmt.while{c, body}:
      Empty.absurd({Lg.St.kept(st, st2, Lg.Cir.writes(body)) == True{} : Bool},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.not_done{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case 0n Cr.Cir.Stmt.halt{k}:
      Empty.absurd({Lg.St.kept(st, st2, []) == True{} : Bool},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{k, st}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case 1n+fp Cr.Cir.Stmt.nop{}:
      %lg.out.next_inj(st, st2, e) : {Lg.St.kept(st, _, []) == True{} : Bool}
      lg.st.kept_refl(st, [])
    case 1n+fp Cr.Cir.Stmt.set{r, e1}:
      lg.kept.set(r, e1, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.store{k, c, v}:
      lg.kept.store(k, c, v, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.alloc{r}:
      lg.kept.alloc(r, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.emit{v}:
      lg.kept.emit(v, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.seq{+a, +b}:
      lg.inv.then(Cr.Cir.exec(1n+fp, a, st), t => Cr.Cir.exec(1n+fp, b, t), st2, e,
        {Lg.St.kept(st, st2, List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b))) == True{} : Bool},
        x => h1 => h2 =>
          lg.st.kept_trans(st, x, st2, List.append(&2, Nat, Lg.Cir.writes(a), Lg.Cir.writes(b)),
            lg.st.kept_app_l(st, x, Lg.Cir.writes(a), Lg.Cir.writes(b), lg.frame.kept(1n+fp, a, st, x, h1)),
            lg.st.kept_app_r(x, st2, Lg.Cir.writes(a), Lg.Cir.writes(b), lg.frame.kept(1n+fp, b, x, st2, h2))))
    case 1n+fp Cr.Cir.Stmt.if{c, +t, +e1}:
      lg.inv.if(Cr.Cir.eval(c, st), u => Cr.Cir.exec(1n+fp, t, st), u => Cr.Cir.exec(1n+fp, e1, st), st2, e,
        {Lg.St.kept(st, st2, List.append(&2, Nat, Lg.Cir.writes(t), Lg.Cir.writes(e1))) == True{} : Bool},
        h => lg.st.kept_app_l(st, st2, Lg.Cir.writes(t), Lg.Cir.writes(e1), lg.frame.kept(1n+fp, t, st, st2, h)),
        h => lg.st.kept_app_r(st, st2, Lg.Cir.writes(t), Lg.Cir.writes(e1), lg.frame.kept(1n+fp, e1, st, st2, h)))
    case 1n+fp Cr.Cir.Stmt.while{+c, +body}:
      lg.inv.if(Cr.Cir.eval(c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec(fp, body, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st}, st2, e,
        {Lg.St.kept(st, st2, Lg.Cir.writes(body)) == True{} : Bool},
        h => lg.inv.then(Cr.Cir.exec(fp, body, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{c, body}, t), st2, h,
          {Lg.St.kept(st, st2, Lg.Cir.writes(body)) == True{} : Bool},
          x => h1 => h2 => lg.st.kept_trans(st, x, st2, Lg.Cir.writes(body),
            lg.frame.kept(fp, body, st, x, h1), lg.frame.kept(fp, Cr.Cir.Stmt.while{c, body}, x, st2, h2))),
        h =>
          (%lg.out.next_inj(st, st2, h) : {Lg.St.kept(st, _, Lg.Cir.writes(body)) == True{} : Bool};
          lg.st.kept_refl(st, Lg.Cir.writes(body))))
    case 1n+fp Cr.Cir.Stmt.halt{k}:
      Empty.absurd({Lg.St.kept(st, st2, []) == True{} : Bool},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{k, st}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def Lg.frame.regs(f, s, st, st2, r, e, w):
  match st st2:
    case Cr.Cir.State{+regs1, +c1, +n1, +f1, +i1, +p1, +l1, +in1, +o1, +on1} Cr.Cir.State{+regs2, +c2, +n2, +f2, +i2, +p2, +l2, +in2, +o2, +on2}:
      +s1 = {Cr.Cir.State{regs1, c1, n1, f1, i1, p1, l1, in1, o1, on1} : Cr.Cir.State}
      +s2 = {Cr.Cir.State{regs2, c2, n2, f2, i2, p2, l2, in2, o2, on2} : Cr.Cir.State}
      +hk = K.bool.and_l(Lg.Regs.kept(regs1, regs2, Lg.Cir.writes(s), 0n),
        U32.is_le(n1, n2), lg.frame.kept(f, s, s1, s2, e))
      lg.regs.kept_get(regs1, regs2, Lg.Cir.writes(s), 0n, r, hk, w)

# gen2 --ind: a helper (a constructor test)
def frame.fixed.is_next_1(z: Cr.Cir.Out) -> Type:
  match z:
    case Cr.Cir.Out.next{f0}:
      Unit
    case _:
      Empty

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv69(+st2: Cr.Cir.State, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h2: {Cmp.is_eq(U32.cmp(Sta9, 0)) == True{} : Bool}, +h4: {Cmp.is_lt(U32.cmp(Sta2, 214748364)) == True{} : Bool}, +Som0: U32, +r: Maybe<&2, List<&2, U32>>, +h: {Cr.Cir.exec.set.of(r, Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+h1: {r == Some{x_0} : Maybe<&2, List<&2, U32>>} -> @+h2: {Cr.Cir.exec.set.of(Some{x_0}, Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set.of(None{}, Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv61(+st2: Cr.Cir.State, +Som0: U32, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h3: {Cr.Cir.exec.emit(Some{Som0}, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +h4: {Bool.and(Cmp.is_lt(U32.cmp(Sta2, 214748365)), Cmp.is_ge(U32.cmp(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Sta9))) == True{} : Bool}, +h5: {Cr.Cir.exec.emit.if(True{}, U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.emit.of(r, Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.emit.of(Some{x_0}, Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit.of(None{}, Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv59(+s02: Nat, +st2: Cr.Cir.State, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h1: {Cr.Cir.exec.alloc(s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +h2: {Cmp.is_eq(U32.cmp(Sta9, 0)) == True{} : Bool}, +h3: {Cr.Cir.exec.alloc.if(True{}, s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +h4: {Cmp.is_lt(U32.cmp(Sta2, 214748364)) == True{} : Bool}, +h5: {Cr.Cir.exec.bump.if(True{}, s02, Sta2, Sta5, Sta6, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.bump.of(s02, Sta2, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, r) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.bump.of(s02, Sta2, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, Some{x_0}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.bump.of(s02, Sta2, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, None{}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv57(+s01: Nat, +st2: Cr.Cir.State, +Som0: U32, +Som01: U32, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h5: {Cr.Cir.exec.store(s01, Some{Som0}, Some{Som01}, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Bool, +h: {Cr.Cir.exec.store.if(r, s01, Som0, Som01, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.store.if(True{}, s01, Som0, Som01, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.store.if(False{}, s01, Som0, Som01, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case True{}:
      k({==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv55(+fp: Nat, +s06: Cr.Cir.Expr, +s14: Cr.Cir.Stmt, +st2: Cr.Cir.State, +r: Cr.Cir.Out, +h: {Cr.Cir.exec.then(r, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: Cr.Cir.State -> @+h1: {r == Cr.Cir.Out.next{x_0} : Cr.Cir.Out} -> @+h2: {Cr.Cir.exec.then(Cr.Cir.Out.next{x_0}, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.Out.next{x_0}:
      k(x_0, {==}, h)
    case Cr.Cir.Out.halt{y_0, y_1}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.halt{y_0, y_1}, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv47(+st2: Cr.Cir.State, +Som0: U32, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h3: {Cr.Cir.exec.emit(Some{Som0}, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Bool, +h: {Cr.Cir.exec.emit.if(r, U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.emit.if(True{}, U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit.if(False{}, U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Som0, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case True{}:
      k({==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv45(+s02: Nat, +st2: Cr.Cir.State, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h1: {Cr.Cir.exec.alloc(s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +h2: {Cmp.is_eq(U32.cmp(Sta9, 0)) == True{} : Bool}, +h3: {Cr.Cir.exec.alloc.if(True{}, s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Bool, +h: {Cr.Cir.exec.bump.if(r, s02, Sta2, Sta5, Sta6, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.bump.if(True{}, s02, Sta2, Sta5, Sta6, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.bump.if(False{}, s02, Sta2, Sta5, Sta6, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case True{}:
      k({==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv43(+s01: Nat, +st2: Cr.Cir.State, +Som0: U32, +Som01: U32, +r: Cr.Cir.State, +h: {Cr.Cir.exec.store(s01, Some{Som0}, Some{Som01}, r) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+x_1: Cr.Cir.Cells -> @+x_2: U32 -> @+x_3: U32 -> @+x_4: U32 -> @+x_5: U32 -> @+x_6: U32 -> @+x_7: List<&2, Word(8n)> -> @+x_8: List<&2, Word(8n)> -> @+x_9: U32 -> @+h1: {r == Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9} : Cr.Cir.State} -> @+h2: {Cr.Cir.exec.store(s01, Some{Som0}, Some{Som01}, Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}:
      k(x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv42(+st2: Cr.Cir.State, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +r: Maybe<&2, List<&2, U32>>, +h: {Cr.Cir.exec.set.of(r, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+h1: {r == Some{x_0} : Maybe<&2, List<&2, U32>>} -> @+h2: {Cr.Cir.exec.set.of(Some{x_0}, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set.of(None{}, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (a case split)
def frame.fixed.case3(+fp: Nat, +s06: Cr.Cir.Expr, +s14: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +e: {Cr.Cir.exec(1n+fp, Cr.Cir.Stmt.while{s06, s14}, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Bool, +h: {Cr.Cir.exec.if.of(r, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k0: @+h1: {r == False{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(False{}, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G, k1: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(True{}, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      k0({==}, h)
    case True{}:
      k1({==}, h)

# gen2 --ind: a helper (a case split)
def frame.fixed.case2(+fp: Nat, +s13: Cr.Cir.Stmt, +s21: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Bool, +h: {Cr.Cir.exec.if.of(r, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k0: @+h1: {r == False{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(False{}, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G, k1: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(True{}, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      k0({==}, h)
    case True{}:
      k1({==}, h)

# gen2 --ind: a helper (a case split)
def frame.fixed.case1(+s13: Cr.Cir.Stmt, +s21: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Bool, +h: {Cr.Cir.exec.if.of(r, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k0: @+h1: {r == False{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(False{}, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G, k1: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.if.of(True{}, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      k0({==}, h)
    case True{}:
      k1({==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv28(+st2: Cr.Cir.State, +Som0: U32, +r: Cr.Cir.State, +h: {Cr.Cir.exec.emit(Some{Som0}, r) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+x_1: Cr.Cir.Cells -> @+x_2: U32 -> @+x_3: U32 -> @+x_4: U32 -> @+x_5: U32 -> @+x_6: U32 -> @+x_7: List<&2, Word(8n)> -> @+x_8: List<&2, Word(8n)> -> @+x_9: U32 -> @+h1: {r == Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9} : Cr.Cir.State} -> @+h2: {Cr.Cir.exec.emit(Some{Som0}, Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}:
      k(x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv27(+s02: Nat, +st2: Cr.Cir.State, +Sta0: List<&2, U32>, +Sta1: Cr.Cir.Cells, +Sta2: U32, +Sta3: U32, +Sta4: U32, +Sta5: U32, +Sta6: U32, +Sta7: List<&2, Word(8n)>, +Sta8: List<&2, Word(8n)>, +Sta9: U32, +h1: {Cr.Cir.exec.alloc(s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Bool, +h: {Cr.Cir.exec.alloc.if(r, s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+h1: {r == True{} : Bool} -> @+h2: {Cr.Cir.exec.alloc.if(True{}, s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case False{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.alloc.if(False{}, s02, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case True{}:
      k({==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv25(+s01: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State, +Som0: U32, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.store(s01, Some{Som0}, r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.store(s01, Some{Som0}, Some{x_0}, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.store(s01, Some{Som0}, None{}, st), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv23(+s0: Nat, +st2: Cr.Cir.State, +Som0: U32, +r: Cr.Cir.State, +h: {Cr.Cir.exec.set(s0, Some{Som0}, r) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+x_1: Cr.Cir.Cells -> @+x_2: U32 -> @+x_3: U32 -> @+x_4: U32 -> @+x_5: U32 -> @+x_6: U32 -> @+x_7: List<&2, Word(8n)> -> @+x_8: List<&2, Word(8n)> -> @+x_9: U32 -> @+h1: {r == Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9} : Cr.Cir.State} -> @+h2: {Cr.Cir.exec.set(s0, Some{Som0}, Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}:
      k(x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv22(+fp: Nat, +s06: Cr.Cir.Expr, +s14: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +e: {Cr.Cir.exec(1n+fp, Cr.Cir.Stmt.while{s06, s14}, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.if(r, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.if(Some{x_0}, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.if(None{}, u => Cr.Cir.exec.then(Cr.Cir.exec(fp, s14, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{s06, s14}, t)), u => Cr.Cir.Out.next{st}), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv20(+fp: Nat, +s13: Cr.Cir.Stmt, +s21: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.if(r, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.if(Some{x_0}, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.if(None{}, u => Cr.Cir.exec(1n+fp, s13, st), u => Cr.Cir.exec(1n+fp, s21, st)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv18(+fp: Nat, +s12: Cr.Cir.Stmt, +st2: Cr.Cir.State, +r: Cr.Cir.Out, +h: {Cr.Cir.exec.then(r, t => Cr.Cir.exec(1n+fp, s12, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: Cr.Cir.State -> @+h1: {r == Cr.Cir.Out.next{x_0} : Cr.Cir.Out} -> @+h2: {Cr.Cir.exec.then(Cr.Cir.Out.next{x_0}, t => Cr.Cir.exec(1n+fp, s12, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.Out.next{x_0}:
      k(x_0, {==}, h)
    case Cr.Cir.Out.halt{y_0, y_1}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.halt{y_0, y_1}, t => Cr.Cir.exec(1n+fp, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec(1n+fp, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, t => Cr.Cir.exec(1n+fp, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, t => Cr.Cir.exec(1n+fp, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv10(+s13: Cr.Cir.Stmt, +s21: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.if(r, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.if(Some{x_0}, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.if(None{}, u => Cr.Cir.exec(0n, s13, st), u => Cr.Cir.exec(0n, s21, st)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv8(+s12: Cr.Cir.Stmt, +st2: Cr.Cir.State, +r: Cr.Cir.Out, +h: {Cr.Cir.exec.then(r, t => Cr.Cir.exec(0n, s12, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: Cr.Cir.State -> @+h1: {r == Cr.Cir.Out.next{x_0} : Cr.Cir.Out} -> @+h2: {Cr.Cir.exec.then(Cr.Cir.Out.next{x_0}, t => Cr.Cir.exec(0n, s12, t)) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.Out.next{x_0}:
      k(x_0, {==}, h)
    case Cr.Cir.Out.halt{y_0, y_1}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.halt{y_0, y_1}, t => Cr.Cir.exec(0n, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec(0n, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.trap{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, t => Cr.Cir.exec(0n, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, t => Cr.Cir.exec(0n, s12, t)), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv7(+st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.emit(r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.emit(Some{x_0}, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit(None{}, st), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv5(+s02: Nat, +st2: Cr.Cir.State, +r: Cr.Cir.State, +h: {Cr.Cir.exec.alloc(s02, r) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: List<&2, U32> -> @+x_1: Cr.Cir.Cells -> @+x_2: U32 -> @+x_3: U32 -> @+x_4: U32 -> @+x_5: U32 -> @+x_6: U32 -> @+x_7: List<&2, Word(8n)> -> @+x_8: List<&2, Word(8n)> -> @+x_9: U32 -> @+h1: {r == Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9} : Cr.Cir.State} -> @+h2: {Cr.Cir.exec.alloc(s02, Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case Cr.Cir.State{x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9}:
      k(x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv4(+s01: Nat, +s2: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.store(s01, r, Cr.Cir.eval(s2, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.store(s01, Some{x_0}, Cr.Cir.eval(s2, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.store(s01, None{}, Cr.Cir.eval(s2, st), st), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (an inversion)
def frame.fixed.inv2(+s0: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State, +r: Maybe<&2, U32>, +h: {Cr.Cir.exec.set(s0, r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, -G: Type, k: @+x_0: U32 -> @+h1: {r == Some{x_0} : Maybe<&2, U32>} -> @+h2: {Cr.Cir.exec.set(s0, Some{x_0}, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out} -> G) -> G:
  match r:
    case None{}:
      Empty.absurd(G, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(s0, None{}, st), Cr.Cir.Out.next{st2}, h) : frame.fixed.is_next_1(_); Unit{}))
    case Some{x_0}:
      k(x_0, {==}, h)

# gen2 --ind: a helper (a projection)
def frame.fixed.next_0_1(z: Cr.Cir.Out, d: Cr.Cir.State) -> Cr.Cir.State:
  match z:
    case Cr.Cir.Out.next{f0}:
      f0
    case _:
      d

def Lg.frame.fixed(f, s, st, st2, e):
  match f s:
    case 0n Cr.Cir.Stmt.nop{}:
      (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, st), Cr.Cir.Out.next{st}, Cr.Cir.Out.next{st2}, e) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; {==})
    case 0n Cr.Cir.Stmt.set{s0, s1}:
      frame.fixed.inv2(s0, st, st2, Cr.Cir.eval(s1, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv23(s0, st2, Som0, st, h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h2 => h3 => frame.fixed.inv42(st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, Cr.Cir.regs.set.if(Cmp.is_lt(Nat.cmp(s0, List.length(&2, U32, Sta0))), Sta0, s0, Som0), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h4 => h5 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Som01, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Som01, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h5) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h2) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==})))))
    case 0n Cr.Cir.Stmt.store{s01, s11, s2}:
      frame.fixed.inv4(s01, s2, st, st2, Cr.Cir.eval(s11, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv25(s01, st, st2, Som0, Cr.Cir.eval(s2, st), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h2 => h3 => frame.fixed.inv43(s01, st2, Som0, Som01, st, h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h4 => h5 => frame.fixed.inv57(s01, st2, Som0, Som01, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h5, Bool.or(Bool.and(Bool.not(Cmp.is_eq(U32.cmp(Som0, 0))), Cmp.is_le(U32.cmp(Som0, Sta4))), Bool.and(Cmp.is_le(U32.cmp(Sta3, Som0)), Cmp.is_lt(U32.cmp(Som0, Sta2)))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h6 => h7 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Som0, Cr.Cir.Cell.set(s01, Cr.Cir.Cells.get(Sta1, Som0), Som01)), Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Som0, Cr.Cir.Cell.set(s01, Cr.Cir.Cells.get(Sta1, Som0), Som01)), Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h7) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h4) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==}))))))
    case 0n Cr.Cir.Stmt.alloc{s02}:
      frame.fixed.inv5(s02, st2, st, e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h => h1 => frame.fixed.inv27(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, Cmp.is_eq(U32.cmp(Sta9, 0)), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h2 => h3 => frame.fixed.inv45(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, h2, h3, Cmp.is_lt(U32.cmp(Sta2, 214748364)), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h4 => h5 => frame.fixed.inv59(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, h2, h3, h4, h5, Cr.Cir.room.if(Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19)))))))))))))))))), Sta5)), Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19)))))))))))))))))), Sta6)), Sta5, U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19))))))))))))))))))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h6 => h7 => frame.fixed.inv69(st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta6, Sta7, Sta8, Sta9, h2, h4, Som0, Cr.Cir.regs.set.if(Cmp.is_lt(Nat.cmp(s02, List.length(&2, U32, Sta0))), Sta0, s02, Sta2), h7, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h8 => h9 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Som01, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Som01, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h9) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==})))))))
    case 0n Cr.Cir.Stmt.emit{s03}:
      frame.fixed.inv7(st, st2, Cr.Cir.eval(s03, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv28(st2, Som0, st, h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h2 => h3 => frame.fixed.inv47(st2, Som0, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h3, Bool.and(Cmp.is_lt(U32.cmp(Sta2, 214748365)), Cmp.is_ge(U32.cmp(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Sta9))), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h4 => h5 => frame.fixed.inv61(st2, Som0, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h3, h4, h5, Cr.Cir.room.if(Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9)))))))))))))))))), Sta5)), Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9)))))))))))))))))), Sta6)), Sta5, U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9))))))))))))))))))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h6 => h7 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Som01, Sta6, Sta7, Sd.Byte.from_u32(Som0) <> Sta8, U32.inc(Sta9)}), Cr.Cir.Out.next{Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Som01, Sta6, Sta7, Sd.Byte.from_u32(Som0) <> Sta8, U32.inc(Sta9)}}, Cr.Cir.Out.next{st2}, h7) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h2) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==}))))))
    case 0n Cr.Cir.Stmt.seq{s04, s12}:
      frame.fixed.inv8(s12, st2, Cr.Cir.exec(0n, s04, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, nex0 => h => h1 => Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(nex0), Lg.St.fixed(st), Lg.frame.fixed(0n, s12, nex0, st2, h1), Lg.frame.fixed(0n, s04, st, nex0, h)))
    case 0n Cr.Cir.Stmt.if{s05, s13, s21}:
      frame.fixed.inv10(s13, s21, st, st2, Cr.Cir.eval(s05, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.case1(s13, s21, st, st2, Cmp.is_eq(U32.cmp(Som0, 0)), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h2 => h3 => Lg.frame.fixed(0n, s13, st, st2, h3), h2 => h3 => Lg.frame.fixed(0n, s21, st, st2, h3)))
    case 0n Cr.Cir.Stmt.while{s06, s14}:
      Empty.absurd({Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.not_done{}, Cr.Cir.Out.next{st2}, e) : lg.Ends(_); Unit{}))
    case 0n Cr.Cir.Stmt.halt{s07}:
      Empty.absurd({Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{s07, st}, Cr.Cir.Out.next{st2}, e) : frame.fixed.is_next_1(_); Unit{}))
    case 1n+fp Cr.Cir.Stmt.nop{}:
      (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, st), Cr.Cir.Out.next{st}, Cr.Cir.Out.next{st2}, e) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; {==})
    case 1n+fp Cr.Cir.Stmt.set{s0, s1}:
      frame.fixed.inv2(s0, st, st2, Cr.Cir.eval(s1, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv23(s0, st2, Som0, st, h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h2 => h3 => frame.fixed.inv42(st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, Cr.Cir.regs.set.if(Cmp.is_lt(Nat.cmp(s0, List.length(&2, U32, Sta0))), Sta0, s0, Som0), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h4 => h5 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Som01, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Som01, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h5) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h2) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==})))))
    case 1n+fp Cr.Cir.Stmt.store{s01, s11, s2}:
      frame.fixed.inv4(s01, s2, st, st2, Cr.Cir.eval(s11, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv25(s01, st, st2, Som0, Cr.Cir.eval(s2, st), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h2 => h3 => frame.fixed.inv43(s01, st2, Som0, Som01, st, h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h4 => h5 => frame.fixed.inv57(s01, st2, Som0, Som01, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h5, Bool.or(Bool.and(Bool.not(Cmp.is_eq(U32.cmp(Som0, 0))), Cmp.is_le(U32.cmp(Som0, Sta4))), Bool.and(Cmp.is_le(U32.cmp(Sta3, Som0)), Cmp.is_lt(U32.cmp(Som0, Sta2)))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h6 => h7 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Som0, Cr.Cir.Cell.set(s01, Cr.Cir.Cells.get(Sta1, Som0), Som01)), Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Sta0, Cr.Cir.Cells.set(Sta1, Som0, Cr.Cir.Cell.set(s01, Cr.Cir.Cells.get(Sta1, Som0), Som01)), Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h7) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h4) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==}))))))
    case 1n+fp Cr.Cir.Stmt.alloc{s02}:
      frame.fixed.inv5(s02, st2, st, e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h => h1 => frame.fixed.inv27(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, Cmp.is_eq(U32.cmp(Sta9, 0)), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h2 => h3 => frame.fixed.inv45(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, h2, h3, Cmp.is_lt(U32.cmp(Sta2, 214748364)), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h4 => h5 => frame.fixed.inv59(s02, st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h1, h2, h3, h4, h5, Cr.Cir.room.if(Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19)))))))))))))))))), Sta5)), Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19)))))))))))))))))), Sta6)), Sta5, U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), 19))))))))))))))))))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h6 => h7 => frame.fixed.inv69(st2, Sta0, Sta1, Sta2, Sta3, Sta4, Sta6, Sta7, Sta8, Sta9, h2, h4, Som0, Cr.Cir.regs.set.if(Cmp.is_lt(Nat.cmp(s02, List.length(&2, U32, Sta0))), Sta0, s02, Sta2), h7, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h8 => h9 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Som01, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}), Cr.Cir.Out.next{Cr.Cir.State{Som01, Cr.Cir.Cells.set(Sta1, Sta2, Cr.Cir.Cell{0, 0, 0, 0, 0}), U32.inc(Sta2), Sta3, Sta4, Som0, Sta6, Sta7, Sta8, Sta9}}, Cr.Cir.Out.next{st2}, h9) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==})))))))
    case 1n+fp Cr.Cir.Stmt.emit{s03}:
      frame.fixed.inv7(st, st2, Cr.Cir.eval(s03, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.inv28(st2, Som0, st, h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Sta0 => Sta1 => Sta2 => Sta3 => Sta4 => Sta5 => Sta6 => Sta7 => Sta8 => Sta9 => h2 => h3 => frame.fixed.inv47(st2, Som0, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h3, Bool.and(Cmp.is_lt(U32.cmp(Sta2, 214748365)), Cmp.is_ge(U32.cmp(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9), Sta9))), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h4 => h5 => frame.fixed.inv61(st2, Som0, Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9, h3, h4, h5, Cr.Cir.room.if(Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9)))))))))))))))))), Sta5)), Cmp.is_le(U32.cmp(U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9)))))))))))))))))), Sta6)), Sta5, U32.inc(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.add(U32.add(U32.shl(U32.shl(U32.shl(U32.shl(Sta2)))), U32.shl(U32.shl(Sta2))), Sta9))))))))))))))))))), h5, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som01 => h6 => h7 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Som01, Sta6, Sta7, Sd.Byte.from_u32(Som0) <> Sta8, U32.inc(Sta9)}), Cr.Cir.Out.next{Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Som01, Sta6, Sta7, Sd.Byte.from_u32(Som0) <> Sta8, U32.inc(Sta9)}}, Cr.Cir.Out.next{st2}, h7) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; (%Equal.sym(Cr.Cir.State, st, Cr.Cir.State{Sta0, Sta1, Sta2, Sta3, Sta4, Sta5, Sta6, Sta7, Sta8, Sta9}, h2) : {Lg.St.Fixed{Sta6, Sta7, Sta3, Sta4} == Lg.St.fixed(_) : Lg.St.Fixed}; {==}))))))
    case 1n+fp Cr.Cir.Stmt.seq{s04, s12}:
      frame.fixed.inv18(fp, s12, st2, Cr.Cir.exec(1n+fp, s04, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, nex0 => h => h1 => Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(nex0), Lg.St.fixed(st), Lg.frame.fixed(1n+fp, s12, nex0, st2, h1), Lg.frame.fixed(1n+fp, s04, st, nex0, h)))
    case 1n+fp Cr.Cir.Stmt.if{s05, s13, s21}:
      frame.fixed.inv20(fp, s13, s21, st, st2, Cr.Cir.eval(s05, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.case2(fp, s13, s21, st, st2, Cmp.is_eq(U32.cmp(Som0, 0)), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h2 => h3 => Lg.frame.fixed(1n+fp, s13, st, st2, h3), h2 => h3 => Lg.frame.fixed(1n+fp, s21, st, st2, h3)))
    case 1n+fp Cr.Cir.Stmt.while{s06, s14}:
      frame.fixed.inv22(fp, s06, s14, st, st2, e, Cr.Cir.eval(s06, st), e, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, Som0 => h => h1 => frame.fixed.case3(fp, s06, s14, st, st2, e, Cmp.is_eq(U32.cmp(Som0, 0)), h1, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, h2 => h3 => frame.fixed.inv55(fp, s06, s14, st2, Cr.Cir.exec(fp, s14, st), h3, {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, nex0 => h4 => h5 => Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(nex0), Lg.St.fixed(st), Lg.frame.fixed(fp, Cr.Cir.Stmt.while{s06, s14}, nex0, st2, h5), Lg.frame.fixed(fp, s14, st, nex0, h4))), h2 => h3 => (%Equal.cong(Cr.Cir.Out, Cr.Cir.State, z => frame.fixed.next_0_1(z, st), Cr.Cir.Out.next{st}, Cr.Cir.Out.next{st2}, h3) : {Lg.St.fixed(_) == Lg.St.fixed(st) : Lg.St.Fixed}; {==})))
    case 1n+fp Cr.Cir.Stmt.halt{s07}:
      Empty.absurd({Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}, (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{s07, st}, Cr.Cir.Out.next{st2}, e) : frame.fixed.is_next_1(_); Unit{}))

# an if's branch, by z = U32.is_zero of its condition
def lg.if.of(z: Bool, +f: Nat, -y: Cr.Cir.Stmt, -n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, ok: Lg.Ok(Cr.Cir.exec(f, Bool.pick(Cr.Cir.Stmt, z, n, y), st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(f, y, st), u => Cr.Cir.exec(f, n, st)), Lg.Lim(st), b, Q, H):
  match z:
    case False{}:
      ok
    case True{}:
      ok

# an if whose condition has the value v
def lg.if.ok(+f: Nat, -c: Cr.Cir.Expr, -y: Cr.Cir.Stmt, -n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +v: U32, +e: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec(f, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), n, y), st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(f, Cr.Cir.Stmt.if{c, y, n}, st), Lg.Lim(st), b, Q, H):
  match f:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{v}, e) :
        Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, y, st), u => Cr.Cir.exec(0n, n, st)), Lg.Lim(st), b, Q, H)
      lg.if.of(U32.is_zero(v), 0n, y, n, st, b, Q, H, ok)
    case 1n+p:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{v}, e) :
        Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(1n+p, y, st), u => Cr.Cir.exec(1n+p, n, st)), Lg.Lim(st), b, Q, H)
      lg.if.of(U32.is_zero(v), 1n+p, y, n, st, b, Q, H, ok)

def Lg.tot.if(c, y, n, st, b, Q, H, v, e, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.if.ok(f, c, y, n, st, b, Q, H, v, e, ok))

def Lg.tot.wk(s, st, b, b2, Q, Q2, H, H2, hb, hq, hh, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.ok.wk(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, b2, Q, Q2, H, H2, hb, hq, hh, ok))

# a sequence whose first part ends at x with the fuel f1, and whose second
# ends from x with the fuel f2, ends so with the fuel f1 + f2
def lg.seq.eq(+f1: Nat, +f2: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +x: Cr.Cir.State,
  +eq: {Cr.Cir.exec(f1, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out}, +d2: {Lg.Out.done(Cr.Cir.exec(f2, c, x)) == True{} : Bool}) ->
  {Cr.Cir.exec(Nat.add(f1, f2), Cr.Cir.Stmt.seq{a, c}, st) == Cr.Cir.exec(f2, c, x) : Cr.Cir.Out}:
  +ea = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f1, f2), a, st), Cr.Cir.exec(f1, a, st), Cr.Cir.Out.next{x},
    Lg.exec.more(f1, f2, a, st, Equal.cong(Cr.Cir.Out, Bool, o => Lg.Out.done(o), Cr.Cir.exec(f1, a, st), Cr.Cir.Out.next{x}, eq)), eq)
  +e2 = Equal.cong(Cr.Cir.Out, Cr.Cir.Out, o => Cr.Cir.exec.then(o, t => Cr.Cir.exec(Nat.add(f1, f2), c, t)),
    Cr.Cir.exec(Nat.add(f1, f2), a, st), Cr.Cir.Out.next{x}, ea)
  +e3 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f1, f2), c, x), Cr.Cir.exec(Nat.add(f2, f1), c, x), Cr.Cir.exec(f2, c, x),
    Equal.cong(Nat, Cr.Cir.Out, g => Cr.Cir.exec(g, c, x), Nat.add(f1, f2), Nat.add(f2, f1), lg.add_comm(f1, f2)),
    Lg.exec.more(f2, f1, c, x, d2))
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f1, f2), Cr.Cir.Stmt.seq{a, c}, st), Cr.Cir.exec(Nat.add(f1, f2), c, x), Cr.Cir.exec(f2, c, x),
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f1, f2), Cr.Cir.Stmt.seq{a, c}, st),
      Cr.Cir.exec.then(Cr.Cir.exec(Nat.add(f1, f2), a, st), t => Cr.Cir.exec(Nat.add(f1, f2), c, t)), Cr.Cir.exec(Nat.add(f1, f2), c, x),
      lg.exec.seq(Nat.add(f1, f2), a, c, st), e2),
    e3)

# a sequence whose first part stops (a halt, out of memory) with the fuel f1
def lg.seq.stop(+f1: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +o: Cr.Cir.Out,
  +eq: {Cr.Cir.exec(f1, a, st) == o : Cr.Cir.Out}) ->
  {Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st) == Cr.Cir.exec.then(o, t => Cr.Cir.exec(f1, c, t)) : Cr.Cir.Out}:
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st), Cr.Cir.exec.then(Cr.Cir.exec(f1, a, st), t => Cr.Cir.exec(f1, c, t)),
    Cr.Cir.exec.then(o, t => Cr.Cir.exec(f1, c, t)), lg.exec.seq(f1, a, c, st),
    Equal.cong(Cr.Cir.Out, Cr.Cir.Out, p => Cr.Cir.exec.then(p, t => Cr.Cir.exec(f1, c, t)), Cr.Cir.exec(f1, a, st), o, eq))

def lg.seq.next(+f1: Nat, +f2: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +x: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f1, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out},
  +d2: {Lg.Out.done(Cr.Cir.exec(f2, c, x)) == True{} : Bool}, ok2: Lg.Ok(Cr.Cir.exec(f2, c, x), Lg.Lim(x), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(Nat.add(f1, f2), Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f1, f2), Cr.Cir.Stmt.seq{a, c}, st), Cr.Cir.exec(f2, c, x), lg.seq.eq(f1, f2, a, c, st, x, eq, d2)) :
    Lg.Ok(_, Lg.Lim(st), b, Q, H)
  %lg.lim.eq(x, st, Lg.frame.fixed(f1, a, st, x, eq)) : Lg.Ok(Cr.Cir.exec(f2, c, x), _, b, Q, H)
  ok2

def lg.seq.halt(+f1: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +k: U32, +x: Cr.Cir.State, +eq: {Cr.Cir.exec(f1, a, st) == Cr.Cir.Out.halt{k, x} : Cr.Cir.Out},
  ok: H(k, x)) -> Lg.Ok(Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st), Cr.Cir.exec.then(Cr.Cir.Out.halt{k, x}, t => Cr.Cir.exec(f1, c, t)),
    lg.seq.stop(f1, a, c, st, Cr.Cir.Out.halt{k, x}, eq)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
  ok

def lg.seq.oom(+f1: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f1, a, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  +ok: {Nat.is_lt(Lg.Lim(st), b) == True{} : Bool}) -> Lg.Ok(Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(f1, Cr.Cir.Stmt.seq{a, c}, st), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, t => Cr.Cir.exec(f1, c, t)),
    lg.seq.stop(f1, a, c, st, Cr.Cir.Out.out_of_memory{}, eq)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
  ok

# the next case of tot.seq, with the second part's run ended
def lg.seq.pair(+f1: Nat, +f2: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +x: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f1, a, st) == Cr.Cir.Out.next{x} : Cr.Cir.Out},
  p: {Lg.Out.done(Cr.Cir.exec(f2, c, x)) == True{} : Bool} & Lg.Ok(Cr.Cir.exec(f2, c, x), Lg.Lim(x), b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  match p:
    case Tuple{+d2, ok2}:
      (Nat.add(f1, f2), lg.seq.next(f1, f2, a, c, st, x, b, Q, H, eq, d2, ok2))

# tot.seq by the outcome o of the first part with its fuel f1
def lg.seq.go(o: Cr.Cir.Out, +f1: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f1, a, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(o, Lg.Lim(st), b, x => Lg.Tot(c, x, b, Q, H), H)) -> Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  match o:
    case Cr.Cir.Out.next{+x}:
      match ok:
        case Tuple{+f2, ok2}:
          lg.seq.pair(f1, f2, a, c, st, x, b, Q, H, eq, lg.ok.done(Cr.Cir.exec(f2, c, x), Lg.Lim(x), b, Q, H, ok2))
    case Cr.Cir.Out.halt{+k, +x}:
      (f1, lg.seq.halt(f1, a, c, st, b, Q, H, k, x, eq, ok))
    case Cr.Cir.Out.out_of_memory{}:
      (f1, lg.seq.oom(f1, a, c, st, b, Q, H, eq, ok))
    case Cr.Cir.Out.trap{}:
      match ok:
    case Cr.Cir.Out.not_done{}:
      match ok:

def Lg.tot.seq(a, c, st, b, Q, H, t):
  match t:
    case Tuple{+f1, ok1}:
      lg.seq.go(Cr.Cir.exec(f1, a, st), f1, a, c, st, b, Q, H, {==}, ok1)

# a store's run, once its fuel is known: as Cir.exec.store
def lg.store.go(+f: Nat, +k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>}, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.exec.store(k, Cr.Cir.eval(c, st), Cr.Cir.eval(e, st), st) == Cr.Cir.Out.next{Lg.St.store(st, k, i, v)} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{i}, hc) :
        {Cr.Cir.exec.store(k, _, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.next{Lg.St.store(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, k, i, v)} : Cr.Cir.Out}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{v}, he) :
        {Cr.Cir.exec.store(k, Some{i}, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.next{Lg.St.store(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, k, i, v)} : Cr.Cir.Out}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.exec.store.if(_, k, i, v, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.next{Lg.St.store(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, k, i, v)} : Cr.Cir.Out}
      {==}

def Lg.exec.set(f, r, e, st, v, he, hr):
  match f:
    case 0n:
      match st:
        case Cr.Cir.State{+regs, cells, next, first, image, pages, limit, input, out, outn}:
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{v}, he) :
            {Cr.Cir.exec.set(r, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
              Cr.Cir.Out.next{Cr.Cir.State{List.set(&2, U32, regs, r, v), cells, next, first, image, pages, limit, input, out, outn}} : Cr.Cir.Out}
          %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
            {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
              Cr.Cir.Out.next{Cr.Cir.State{List.set(&2, U32, regs, r, v), cells, next, first, image, pages, limit, input, out, outn}} : Cr.Cir.Out}
          {==}
    case 1n+p:
      match st:
        case Cr.Cir.State{+regs, cells, next, first, image, pages, limit, input, out, outn}:
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{v}, he) :
            {Cr.Cir.exec.set(r, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
              Cr.Cir.Out.next{Cr.Cir.State{List.set(&2, U32, regs, r, v), cells, next, first, image, pages, limit, input, out, outn}} : Cr.Cir.Out}
          %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
            {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
              Cr.Cir.Out.next{Cr.Cir.State{List.set(&2, U32, regs, r, v), cells, next, first, image, pages, limit, input, out, outn}} : Cr.Cir.Out}
          {==}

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

def lg.at_le(+c: U32) -> lg.Le(U32.to_nat(Cr.Cir.at(c)), Nat.mul(20n, U32.to_nat(c))):
  h4 = lg.Le.of_N(U32.to_nat(U32.shln(c, 4n)), Nat.mul(16n, U32.to_nat(c)),
    N.le_rw_r(U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), Nat.mul(16n, U32.to_nat(c)),
      Equal.sym(Nat, Nat.mul(16n, U32.to_nat(c)), N.D(4n, U32.to_nat(c)), N.mul_D(4n, U32.to_nat(c))), lg.u32.shln_le(4n, c)))
  h2 = lg.Le.of_N(U32.to_nat(U32.shln(c, 2n)), Nat.mul(4n, U32.to_nat(c)),
    N.le_rw_r(U32.to_nat(U32.shln(c, 2n)), N.D(2n, U32.to_nat(c)), Nat.mul(4n, U32.to_nat(c)),
      Equal.sym(Nat, Nat.mul(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c)), N.mul_D(2n, U32.to_nat(c))), lg.u32.shln_le(2n, c)))
  hsum = lg.Le.add_mono(U32.to_nat(U32.shln(c, 4n)), Nat.mul(16n, U32.to_nat(c)),
    U32.to_nat(U32.shln(c, 2n)), Nat.mul(4n, U32.to_nat(c)), h4, h2)
  lg.Le.rw_r(U32.to_nat(Cr.Cir.at(c)), Nat.add(Nat.mul(16n, U32.to_nat(c)), Nat.mul(4n, U32.to_nat(c))), Nat.mul(20n, U32.to_nat(c)),
    lg.mul_add_l(16n, 4n, U32.to_nat(c)),
    lg.Le.trans(U32.to_nat(Cr.Cir.at(c)), Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
      Nat.add(Nat.mul(16n, U32.to_nat(c)), Nat.mul(4n, U32.to_nat(c))), lg.u32.add_le(U32.shln(c, 4n), U32.shln(c, 2n)), hsum))

# 214748364 = 0x0CCCCCCC: 7 nibbles of 0xC (F,F,T,T) then 4 zero bits
def lg.c_word(k: Nat, n: Nat) -> Word(n):
  match k:
    case 0n:
      N.ones(n, 0n)
    case 1n+p:
      match n:
        case 4n+q:
          WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, lg.c_word(p, q)}}}}
        case 0n:
          WNil{}
        case 1n:
          N.ones(1n, 0n)
        case 2n:
          N.ones(2n, 0n)
        case 3n:
          N.ones(3n, 0n)

def lg.c_tail() -> Word(31n):
  WCon{False{}, WCon{True{}, WCon{True{}, lg.c_word(6n, 28n)}}}

def lg.c_lit4() -> {214748364 == U32{lg.c_word(7n, 32n)} : U32}:
  {==}

def lg.c_lit4b() -> {214748364 == U32{WCon{False{}, lg.c_tail()}} : U32}:
  {==}

def lg.c_lit5() -> {214748365 == U32{WCon{True{}, lg.c_tail()}} : U32}:
  {==}

def lg.word.flip0(+p: Nat, +t: Word(p)) ->
  {Word.to_nat(1n+p, WCon{True{}, t}) == 1n+Word.to_nat(1n+p, WCon{False{}, t}) : Nat}:
  {==}

def lg.c_214_5() -> {U32.to_nat(214748365) == 1n+U32.to_nat(214748364) : Nat}:
  %Equal.sym(U32, 214748365, U32{WCon{True{}, lg.c_tail()}}, lg.c_lit5()) :
    {U32.to_nat(_) == 1n+U32.to_nat(214748364) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{WCon{True{}, lg.c_tail()}}), Word.to_nat(32n, WCon{True{}, lg.c_tail()}),
    N.u32_to_nat(WCon{True{}, lg.c_tail()})) :
    {_ == 1n+U32.to_nat(214748364) : Nat}
  %Equal.sym(U32, 214748364, U32{WCon{False{}, lg.c_tail()}}, lg.c_lit4b()) :
    {Word.to_nat(32n, WCon{True{}, lg.c_tail()}) == 1n+U32.to_nat(_) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{WCon{False{}, lg.c_tail()}}), Word.to_nat(32n, WCon{False{}, lg.c_tail()}),
    N.u32_to_nat(WCon{False{}, lg.c_tail()})) :
    {Word.to_nat(32n, WCon{True{}, lg.c_tail()}) == 1n+_ : Nat}
  lg.word.flip0(31n, lg.c_tail())

def lg.mul_double_r(+a: Nat, +x: Nat) -> {Nat.mul(a, Nat.double(x)) == Nat.double(Nat.mul(a, x)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(p, Nat.double(x)), Nat.double(Nat.mul(p, x)), lg.mul_double_r(p, x)) :
        {Nat.add(Nat.double(x), _) == Nat.double(Nat.add(x, Nat.mul(p, x))) : Nat}
      Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(p, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(p, x))),
        N.double_add(x, Nat.mul(p, x)))

def lg.mul_D_r(+a: Nat, +k: Nat, +x: Nat) -> {Nat.mul(a, N.D(k, x)) == N.D(k, Nat.mul(a, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, Nat.mul(a, Nat.double(N.D(p, x))), Nat.double(Nat.mul(a, N.D(p, x))), Nat.double(N.D(p, Nat.mul(a, x))),
        lg.mul_double_r(a, N.D(p, x)),
        Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(a, N.D(p, x)), N.D(p, Nat.mul(a, x)), lg.mul_D_r(a, p, x)))

# 5 * (12 + 16*x) + 4 = 16 * (5*x + 4)
def lg.c_step_alg(+x: Nat) ->
  {Nat.add(Nat.mul(5n, Nat.double(Nat.double(1n+Nat.double(1n+Nat.double(x))))), 4n) == N.D(4n, Nat.add(Nat.mul(5n, x), 4n)) : Nat}:
  +e1 = Equal.trans(Nat, Nat.mul(5n, Nat.add(12n, N.D(4n, x))),
    Nat.add(60n, Nat.mul(5n, N.D(4n, x))), Nat.add(60n, N.D(4n, Nat.mul(5n, x))),
    lg.mul_add_r(5n, 12n, N.D(4n, x)),
    Equal.cong(Nat, Nat, z => Nat.add(60n, z), Nat.mul(5n, N.D(4n, x)), N.D(4n, Nat.mul(5n, x)), lg.mul_D_r(5n, 4n, x)))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(60n, N.D(4n, Nat.mul(5n, x))), 4n),
    Nat.add(60n, Nat.add(N.D(4n, Nat.mul(5n, x)), 4n)), Nat.add(N.D(4n, Nat.mul(5n, x)), 64n),
    N.add_assoc(60n, N.D(4n, Nat.mul(5n, x)), 4n),
    N.add_swap(60n, N.D(4n, Nat.mul(5n, x)), 4n))
  +e3 = Equal.sym(Nat, N.D(4n, Nat.add(Nat.mul(5n, x), 4n)), Nat.add(N.D(4n, Nat.mul(5n, x)), 64n),
    Equal.trans(Nat, N.D(4n, Nat.add(Nat.mul(5n, x), 4n)),
      Nat.mul(16n, Nat.add(Nat.mul(5n, x), 4n)),
      Nat.add(N.D(4n, Nat.mul(5n, x)), 64n),
      Equal.sym(Nat, Nat.mul(16n, Nat.add(Nat.mul(5n, x), 4n)), N.D(4n, Nat.add(Nat.mul(5n, x), 4n)),
        N.mul_D(4n, Nat.add(Nat.mul(5n, x), 4n))),
      Equal.trans(Nat, Nat.mul(16n, Nat.add(Nat.mul(5n, x), 4n)),
        Nat.add(Nat.mul(16n, Nat.mul(5n, x)), 64n),
        Nat.add(N.D(4n, Nat.mul(5n, x)), 64n),
        lg.mul_add_r(16n, Nat.mul(5n, x), 4n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 64n), Nat.mul(16n, Nat.mul(5n, x)), N.D(4n, Nat.mul(5n, x)),
          N.mul_D(4n, Nat.mul(5n, x))))))
  Equal.trans(Nat, Nat.add(Nat.mul(5n, Nat.add(12n, N.D(4n, x))), 4n),
    Nat.add(N.D(4n, Nat.mul(5n, x)), 64n), N.D(4n, Nat.add(Nat.mul(5n, x), 4n)),
    Equal.trans(Nat, Nat.add(Nat.mul(5n, Nat.add(12n, N.D(4n, x))), 4n),
      Nat.add(Nat.add(60n, N.D(4n, Nat.mul(5n, x))), 4n), Nat.add(N.D(4n, Nat.mul(5n, x)), 64n),
      Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.mul(5n, Nat.add(12n, N.D(4n, x))), Nat.add(60n, N.D(4n, Nat.mul(5n, x))), e1),
      e2), e3)

def lg.c_val(+k: Nat, +n: Nat, +m: Nat, h: N.Le(Nat.mul(k, 4n), n), +hm: {Nat.add(Nat.mul(k, 4n), 2n) == m : Nat}) ->
  {Nat.add(Nat.mul(5n, Word.to_nat(n, lg.c_word(k, n))), 4n) == N.D(m, 1n) : Nat}:
  match k:
    case 0n:
      %hm : {Nat.add(Nat.mul(5n, Word.to_nat(n, N.ones(n, 0n))), 4n) == N.D(_, 1n) : Nat}
      %Equal.sym(Nat, Word.to_nat(n, N.ones(n, 0n)), 0n, N.ones_zero(n)) : {Nat.add(Nat.mul(5n, _), 4n) == 4n : Nat}
      {==}
    case 1n+p:
      match n:
        case 4n+q:
          +x = Word.to_nat(q, lg.c_word(p, q))
          +mp = Nat.add(Nat.mul(p, 4n), 2n)
          +ih = lg.c_val(p, q, mp, h, {==})
          Equal.trans(Nat, Nat.add(Nat.mul(5n, Nat.double(Nat.double(1n+Nat.double(1n+Nat.double(x))))), 4n),
            N.D(4n, N.D(mp, 1n)), N.D(m, 1n),
            Equal.trans(Nat, Nat.add(Nat.mul(5n, Nat.double(Nat.double(1n+Nat.double(1n+Nat.double(x))))), 4n),
              N.D(4n, Nat.add(Nat.mul(5n, x), 4n)), N.D(4n, N.D(mp, 1n)),
              lg.c_step_alg(x),
              Equal.cong(Nat, Nat, z => N.D(4n, z), Nat.add(Nat.mul(5n, x), 4n), N.D(mp, 1n), ih)),
            N.D_add(4n, mp, m, 1n, hm))
        case 0n:
          Empty.absurd({Nat.add(Nat.mul(5n, Word.to_nat(0n, lg.c_word(1n+p, 0n))), 4n) == N.D(m, 1n) : Nat}, h)
        case 1n:
          Empty.absurd({Nat.add(Nat.mul(5n, Word.to_nat(1n, lg.c_word(1n+p, 1n))), 4n) == N.D(m, 1n) : Nat}, h)
        case 2n:
          Empty.absurd({Nat.add(Nat.mul(5n, Word.to_nat(2n, lg.c_word(1n+p, 2n))), 4n) == N.D(m, 1n) : Nat}, h)
        case 3n:
          Empty.absurd({Nat.add(Nat.mul(5n, Word.to_nat(3n, lg.c_word(1n+p, 3n))), 4n) == N.D(m, 1n) : Nat}, h)

def lg.c_214_val() -> {Nat.add(Nat.mul(5n, U32.to_nat(214748364)), 4n) == N.D(30n, 1n) : Nat}:
  %Equal.sym(U32, 214748364, U32{lg.c_word(7n, 32n)}, lg.c_lit4()) : {Nat.add(Nat.mul(5n, U32.to_nat(_)), 4n) == N.D(30n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{lg.c_word(7n, 32n)}), Word.to_nat(32n, lg.c_word(7n, 32n)), N.u32_to_nat(lg.c_word(7n, 32n))) :
    {Nat.add(Nat.mul(5n, _), 4n) == N.D(30n, 1n) : Nat}
  lg.c_val(7n, 32n, 30n, Unit{}, {==})

# 5*x + 4 = d30 and 4*d30 = d32 imply 20 * (x + 1) = d32 + 4
def lg.mul20_214_var(+x: Nat, +d30: Nat, +d32: Nat, +h: {Nat.add(Nat.mul(5n, x), 4n) == d30 : Nat},
  +hd: {N.D(2n, d30) == d32 : Nat}) -> {Nat.mul(20n, Nat.add(x, 1n)) == Nat.add(d32, 4n) : Nat}:
  +e1 = Equal.trans(Nat, Nat.mul(20n, Nat.add(x, 1n)), Nat.add(Nat.mul(20n, x), 20n),
    Nat.add(N.D(2n, Nat.mul(5n, x)), 20n),
    lg.mul_add_r(20n, x, 1n),
    Equal.cong(Nat, Nat, z => Nat.add(z, 20n), Nat.mul(20n, x), N.D(2n, Nat.mul(5n, x)),
      Equal.trans(Nat, Nat.mul(20n, x), Nat.mul(5n, N.D(2n, x)), N.D(2n, Nat.mul(5n, x)),
        Equal.trans(Nat, Nat.mul(20n, x), Nat.mul(5n, Nat.mul(4n, x)), Nat.mul(5n, N.D(2n, x)),
          Equal.sym(Nat, Nat.mul(5n, Nat.mul(4n, x)), Nat.mul(20n, x),
            Equal.trans(Nat, Nat.mul(5n, Nat.mul(4n, x)),
              Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x))))),
              Nat.mul(20n, x),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), z)))),
                Nat.add(Nat.mul(4n, x), 0n), Nat.mul(4n, x), N.add_zero(Nat.mul(4n, x))),
              Equal.trans(Nat, Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x))))),
                Nat.add(Nat.mul(4n, x), Nat.mul(16n, x)), Nat.mul(20n, x),
                Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(4n, x), z),
                  Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x)))), Nat.mul(16n, x),
                  Equal.trans(Nat, Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x)))),
                    Nat.add(Nat.mul(4n, x), Nat.mul(12n, x)), Nat.mul(16n, x),
                    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(4n, x), z),
                      Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x))), Nat.mul(12n, x),
                      Equal.trans(Nat, Nat.add(Nat.mul(4n, x), Nat.add(Nat.mul(4n, x), Nat.mul(4n, x))),
                        Nat.add(Nat.mul(4n, x), Nat.mul(8n, x)), Nat.mul(12n, x),
                        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(4n, x), z),
                          Nat.add(Nat.mul(4n, x), Nat.mul(4n, x)), Nat.mul(8n, x), lg.mul_add_l(4n, 4n, x)),
                        lg.mul_add_l(4n, 8n, x))),
                    lg.mul_add_l(4n, 12n, x))),
                lg.mul_add_l(4n, 16n, x)))),
          Equal.cong(Nat, Nat, z => Nat.mul(5n, z), Nat.mul(4n, x), N.D(2n, x), N.mul_D(2n, x))),
        lg.mul_D_r(5n, 2n, x))))
  +e2 = Equal.trans(Nat, Nat.add(N.D(2n, Nat.mul(5n, x)), 20n),
    Nat.add(Nat.add(N.D(2n, Nat.mul(5n, x)), 16n), 4n),
    Nat.add(N.D(2n, Nat.add(Nat.mul(5n, x), 4n)), 4n),
    Equal.sym(Nat, Nat.add(Nat.add(N.D(2n, Nat.mul(5n, x)), 16n), 4n), Nat.add(N.D(2n, Nat.mul(5n, x)), 20n),
      N.add_assoc(N.D(2n, Nat.mul(5n, x)), 16n, 4n)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(N.D(2n, Nat.mul(5n, x)), 16n), N.D(2n, Nat.add(Nat.mul(5n, x), 4n)),
      Equal.sym(Nat, N.D(2n, Nat.add(Nat.mul(5n, x), 4n)), Nat.add(N.D(2n, Nat.mul(5n, x)), 16n),
        Equal.trans(Nat, N.D(2n, Nat.add(Nat.mul(5n, x), 4n)), Nat.mul(4n, Nat.add(Nat.mul(5n, x), 4n)),
          Nat.add(N.D(2n, Nat.mul(5n, x)), 16n),
          Equal.sym(Nat, Nat.mul(4n, Nat.add(Nat.mul(5n, x), 4n)), N.D(2n, Nat.add(Nat.mul(5n, x), 4n)),
            N.mul_D(2n, Nat.add(Nat.mul(5n, x), 4n))),
          Equal.trans(Nat, Nat.mul(4n, Nat.add(Nat.mul(5n, x), 4n)), Nat.add(Nat.mul(4n, Nat.mul(5n, x)), 16n),
            Nat.add(N.D(2n, Nat.mul(5n, x)), 16n),
            lg.mul_add_r(4n, Nat.mul(5n, x), 4n),
            Equal.cong(Nat, Nat, z => Nat.add(z, 16n), Nat.mul(4n, Nat.mul(5n, x)), N.D(2n, Nat.mul(5n, x)),
              N.mul_D(2n, Nat.mul(5n, x))))))))
  Equal.trans(Nat, Nat.mul(20n, Nat.add(x, 1n)), Nat.add(N.D(2n, d30), 4n), Nat.add(d32, 4n),
    Equal.trans(Nat, Nat.mul(20n, Nat.add(x, 1n)), Nat.add(N.D(2n, Nat.add(Nat.mul(5n, x), 4n)), 4n),
      Nat.add(N.D(2n, d30), 4n),
      Equal.trans(Nat, Nat.mul(20n, Nat.add(x, 1n)), Nat.add(N.D(2n, Nat.mul(5n, x)), 20n),
        Nat.add(N.D(2n, Nat.add(Nat.mul(5n, x), 4n)), 4n), e1, e2),
      Equal.cong(Nat, Nat, z => Nat.add(N.D(2n, z), 4n), Nat.add(Nat.mul(5n, x), 4n), d30, h)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 4n), N.D(2n, d30), d32, hd))

def lg.mul20_214() -> {Nat.mul(20n, Nat.add(U32.to_nat(214748364), 1n)) == Nat.add(N.D(32n, 1n), 4n) : Nat}:
  lg.mul20_214_var(U32.to_nat(214748364), N.D(30n, 1n), N.D(32n, 1n), lg.c_214_val(), N.D_add(2n, 30n, 32n, 1n, {==}))

def lg.mul20_215_var(+x: Nat, +y: Nat, +d32: Nat, +hxy: {y == 1n+x : Nat},
  +h20: {Nat.mul(20n, Nat.add(x, 1n)) == Nat.add(d32, 4n) : Nat}) -> {Nat.mul(20n, y) == Nat.add(d32, 4n) : Nat}:
  +e = Equal.trans(Nat, y, 1n+x, Nat.add(x, 1n), hxy, lg.add_comm(1n, x))
  Equal.trans(Nat, Nat.mul(20n, y), Nat.mul(20n, Nat.add(x, 1n)), Nat.add(d32, 4n),
    Equal.cong(Nat, Nat, z => Nat.mul(20n, z), y, Nat.add(x, 1n), e), h20)

def lg.mul20_215() -> {Nat.mul(20n, U32.to_nat(214748365)) == Nat.add(N.D(32n, 1n), 4n) : Nat}:
  lg.mul20_215_var(U32.to_nat(214748364), U32.to_nat(214748365), N.D(32n, 1n), lg.c_214_5(), lg.mul20_214())

def lg.lt_via_d32(+a: Nat, +d: Nat, +y: Nat, +z: Nat, h1: lg.Le(a, d), h2: lg.Le(y, z),
  +ey: {y == Nat.add(d, 4n) : Nat}) -> lg.Le(1n+a, z):
  h4 = lg.Le.rw_r(1n+d, Nat.add(3n, 1n+d), Nat.add(d, 4n),
    Equal.trans(Nat, Nat.add(3n, 1n+d), 4n+d, Nat.add(d, 4n),
      Equal.cong(Nat, Nat, u => 3n+u, 1n+d, 1n+d, {==}), lg.add_comm(4n, d)),
    (3n, {==}))
  lg.Le.trans(1n+a, y, z,
    lg.Le.rw_r(1n+a, Nat.add(d, 4n), y, Equal.sym(Nat, y, Nat.add(d, 4n), ey),
      lg.Le.trans(1n+a, 1n+d, Nat.add(d, 4n), lg.Le.succ_both(a, d, h1), h4)),
    h2)

# alloc: either next{St.alloc(st, r, p)} or out_of_memory below 20 * (next + 1)
def lg.alloc.of(ps: Maybe<&2, U32>, +r: Nat, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +eps: {Cr.Cir.room(U32.add(Cr.Cir.at(next), 19), pages, limit) == ps : Maybe<&2, U32>}) ->
  Or(&p:U32 -> {Cr.Cir.exec.bump.of(r, next, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, ps) ==
      Cr.Cir.Out.next{Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.bump.of(r, next, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, ps) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool}):
  match ps:
    case Some{+p}:
      Inl{(p,
        (%Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
          {Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, next),
            Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), U32.inc(next), first, image, p, limit, input, out, outn}) ==
            Cr.Cir.Out.next{Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p)} : Cr.Cir.Out};
          {==}))}
    case None{}:
      h1 = lg.room.none(U32.add(Cr.Cir.at(next), 19), pages, limit, eps)
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), U32.to_nat(U32.add(Cr.Cir.at(next), 19)),
        Nat.add(U32.to_nat(Cr.Cir.at(next)), 19n), h1, lg.u32.add_le(Cr.Cir.at(next), 19))
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(U32.to_nat(Cr.Cir.at(next)), 19n),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), 19n), h2,
        lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(20n, U32.to_nat(next)), 19n, 19n, lg.at_le(next), lg.Le.refl(19n)))
      +e20 = Equal.trans(Nat, 1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), 19n),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), 20n),
        Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(20n, U32.to_nat(next)), 20n), 1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), 19n),
          N.add_succ_r(Nat.mul(20n, U32.to_nat(next)), 19n)),
        Equal.sym(Nat, Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)), Nat.add(Nat.mul(20n, U32.to_nat(next)), 20n),
          lg.mul_add_r(20n, U32.to_nat(next), 1n)))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), 19n), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)), e20,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(20n, U32.to_nat(next)), 19n), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)), hlt))}

def lg.alloc.bump(fits: Bool, +r: Nat, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +hf: {U32.is_lt(next, 214748364) == fits : Bool}) ->
  Or(&p:U32 -> {Cr.Cir.exec.bump.if(fits, r, next, pages, limit, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.bump.if(fits, r, next, pages, limit, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool}):
  match fits:
    case True{}:
      lg.alloc.of(Cr.Cir.room(U32.add(Cr.Cir.at(next), 19), pages, limit), r, regs, cells, next, first, image, pages, limit, input, out, outn, hr, {==})
    case False{}:
      h2 = lg.Le.mul_mono_r(20n, Nat.add(U32.to_nat(214748364), 1n), Nat.add(U32.to_nat(next), 1n),
        lg.Le.add_mono(U32.to_nat(214748364), U32.to_nat(next), 1n, 1n, lg.u32.rel_ge(next, 214748364, hf), lg.Le.refl(1n)))
      hlt = lg.lt_via_d32(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n),
        Nat.mul(20n, Nat.add(U32.to_nat(214748364), 1n)), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)),
        lg.lim_le_d32(limit), h2, lg.mul20_214())
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n)), hlt))}

def lg.exec.alloc_go(+r: Nat, +st: Cr.Cir.State, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +ho: {Lg.St.outn(st) == 0 : U32}) ->
  Or(&p:U32 -> {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.next{Lg.St.alloc(st, r, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(U32, outn, 0, ho) :
        Or(&p:U32 -> {Cr.Cir.exec.alloc.if(U32.is_zero(_), r, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
            Cr.Cir.Out.next{Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p)} : Cr.Cir.Out},
          {Cr.Cir.exec.alloc.if(U32.is_zero(_), r, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
          {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, Nat.add(U32.to_nat(next), 1n))) == True{} : Bool})
      lg.alloc.bump(U32.is_lt(next, 214748364), r, regs, cells, next, first, image, pages, limit, input, out, outn, hr, {==})

def Lg.exec.alloc(f, r, st, hr, ho):
  match f:
    case 0n:
      lg.exec.alloc_go(r, st, hr, ho)
    case 1n+p:
      lg.exec.alloc_go(r, st, hr, ho)

def Lg.wp.set(r, e, st, b, K, H, v, he, hr, q):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.set{r, e}, st), Cr.Cir.Out.next{Lg.St.set(st, r, v)}, Lg.exec.set(0n, r, e, st, v, he, hr)) :
    Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def Lg.wp.store(k, c, e, st, b, K, H, i, v, hc, he, hi, q):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.store{k, c, e}, st), Cr.Cir.Out.next{Lg.St.store(st, k, i, v)}, Lg.exec.store(0n, k, c, e, st, i, v, hc, he, hi)) :
    Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def lg.Alloc.ok(r: Nat, st: Cr.Cir.State) -> Type:
  &p:U32 -> {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.next{Lg.St.alloc(st, r, p)} : Cr.Cir.Out}

def lg.wp.alloc_next(+r: Nat, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  q: @+p: U32 -> K(H, Lg.St.alloc(st, r, p)), t: lg.Alloc.ok(r, st)) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, b, K, H, st):
  match t:
    case Tuple{+p, eq}:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Cr.Cir.Out.next{Lg.St.alloc(st, r, p)}, eq) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      q(p)

def lg.wp.alloc_oom(+r: Nat, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  t: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, b, K, H, st):
  match t:
    case Tuple{eq, hlt}:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Cr.Cir.Out.out_of_memory{}, eq) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      lg.lt_le(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b, hlt, hb)

def lg.wp.alloc_go(+r: Nat, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> K(H, Lg.St.alloc(st, r, p)),
  or: Or(lg.Alloc.ok(r, st),
    {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool})) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, b, K, H, st):
  match or:
    case Inl{t}:
      lg.wp.alloc_next(r, st, b, K, H, q, t)
    case Inr{t}:
      lg.wp.alloc_oom(r, st, b, K, H, hb, t)

def Lg.wp.alloc(r, st, b, K, H, hr, ho, hb, q):
  lg.wp.alloc_go(r, st, b, K, H, hb, q, Lg.exec.alloc(0n, r, st, hr, ho))

# emit: either next{St.emit(st, v, p)} or out_of_memory below 20*next + outn + 1
def lg.emit.of(ps: Maybe<&2, U32>, +v: U32, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +eps: {Cr.Cir.room(U32.add(Cr.Cir.at(next), outn), pages, limit) == ps : Maybe<&2, U32>}) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit.of(ps, v, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.emit(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit.of(ps, v, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n))) == True{} : Bool}):
  match ps:
    case Some{+p}:
      Inl{(p, {==})}
    case None{}:
      h1 = lg.room.none(U32.add(Cr.Cir.at(next), outn), pages, limit, eps)
      h2 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), U32.to_nat(U32.add(Cr.Cir.at(next), outn)),
        Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)), h1, lg.u32.add_le(Cr.Cir.at(next), outn))
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), h2,
        lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn), U32.to_nat(outn),
          lg.at_le(next), lg.Le.refl(U32.to_nat(outn))))
      +es = Equal.trans(Nat, 1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(20n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
          1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), N.add_succ_r(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(20n, U32.to_nat(next)), z),
          1n+U32.to_nat(outn), Nat.add(U32.to_nat(outn), 1n), lg.add_comm(1n, U32.to_nat(outn))))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), es,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}

def lg.emit.chk(lt: Bool, ge: Bool, +v: U32, +regs: List<&2, U32>, +cells: Cr.Cir.Cells, +next: U32, +first: U32,
  +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +hlt_e: {U32.is_lt(next, 214748365) == lt : Bool},
  +hge_e: {U32.is_ge(U32.add(Cr.Cir.at(next), outn), outn) == ge : Bool}) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit.if(lt && ge, U32.add(Cr.Cir.at(next), outn), v,
        Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
      Cr.Cir.Out.next{Lg.St.emit(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit.if(lt && ge, U32.add(Cr.Cir.at(next), outn), v,
        Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n))) == True{} : Bool}):
  match lt ge:
    case True{} True{}:
      lg.emit.of(Cr.Cir.room(U32.add(Cr.Cir.at(next), outn), pages, limit), v, regs, cells, next, first, image, pages, limit, input, out, outn, {==})
    case True{} False{}:
      h1 = lg.lim_le_d32(limit)
      h2 = lg.u32.add_ov(Cr.Cir.at(next), outn, hge_e)
      h3 = lg.Le.trans(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), h1,
        lg.Le.trans(N.D(32n, 1n), Nat.add(U32.to_nat(Cr.Cir.at(next)), U32.to_nat(outn)),
          Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), h2,
          lg.Le.add_mono(U32.to_nat(Cr.Cir.at(next)), Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn), U32.to_nat(outn),
            lg.at_le(next), lg.Le.refl(U32.to_nat(outn)))))
      +es = Equal.trans(Nat, 1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        Equal.sym(Nat, Nat.add(Nat.mul(20n, U32.to_nat(next)), 1n+U32.to_nat(outn)),
          1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), N.add_succ_r(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(20n, U32.to_nat(next)), z),
          1n+U32.to_nat(outn), Nat.add(U32.to_nat(outn), 1n), lg.add_comm(1n, U32.to_nat(outn))))
      hlt = lg.Le.rw_r(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        1n+Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), es,
        lg.Le.succ_both(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.add(Nat.mul(20n, U32.to_nat(next)), U32.to_nat(outn)), h3))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}
    case False{} _:
      h2 = lg.Le.mul_mono_r(20n, U32.to_nat(214748365), U32.to_nat(next), lg.u32.rel_ge(next, 214748365, hlt_e))
      h3 = lg.lt_via_d32(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), N.D(32n, 1n),
        Nat.mul(20n, U32.to_nat(214748365)), Nat.mul(20n, U32.to_nat(next)),
        lg.lim_le_d32(limit), h2, lg.mul20_215())
      hlt = lg.Le.trans(1n+N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))), Nat.mul(20n, U32.to_nat(next)),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)),
        h3, lg.Le.add_r(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)))
      Inr{({==}, lg.Le.to_lt(N.D(16n, U32.to_nat(Wa.Wasm.min(limit, 65536))),
        Nat.add(Nat.mul(20n, U32.to_nat(next)), Nat.add(U32.to_nat(outn), 1n)), hlt))}

def lg.exec.emit_go(+v: U32, +st: Cr.Cir.State) ->
  Or(&p:U32 -> {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.next{Lg.St.emit(st, v, p)} : Cr.Cir.Out},
    {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool}):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      lg.emit.chk(U32.is_lt(next, 214748365), U32.is_ge(U32.add(Cr.Cir.at(next), outn), outn),
        v, regs, cells, next, first, image, pages, limit, input, out, outn, {==}, {==})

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
  +hb: {Nat.is_le(Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b) == True{} : Bool},
  t: {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool}) ->
  Lg.WP.ok(Cr.Cir.exec.emit(Some{v}, st), Lg.Lim(st), b, K, H):
  match t:
    case Tuple{eq, hlt}:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.emit(Some{v}, st), Cr.Cir.Out.out_of_memory{}, eq) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      lg.lt_le(Lg.Lim(st), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b, hlt, hb)

def lg.wp.emit_go(+v: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> K(H, Lg.St.emit(st, v, p)),
  or: Or(lg.Emit.ok(v, st),
    {Cr.Cir.exec.emit(Some{v}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), Nat.add(U32.to_nat(Lg.St.outn(st)), 1n))) == True{} : Bool})) ->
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
def lg.exec.same(+f: Nat, +g: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +df: {Lg.Out.done(Cr.Cir.exec(f, s, st)) == True{} : Bool}, +dg: {Lg.Out.done(Cr.Cir.exec(g, s, st)) == True{} : Bool}) ->
  {Cr.Cir.exec(f, s, st) == Cr.Cir.exec(g, s, st) : Cr.Cir.Out}:
  +e1 = Equal.sym(Cr.Cir.Out, Cr.Cir.exec(Nat.add(f, g), s, st), Cr.Cir.exec(f, s, st), Lg.exec.more(f, g, s, st, df))
  +e2 = Equal.cong(Nat, Cr.Cir.Out, n => Cr.Cir.exec(n, s, st), Nat.add(f, g), Nat.add(g, f), lg.add_comm(f, g))
  +e3 = Lg.exec.more(g, f, s, st, dg)
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec(f, s, st), Cr.Cir.exec(Nat.add(g, f), s, st), Cr.Cir.exec(g, s, st),
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec(f, s, st), Cr.Cir.exec(Nat.add(f, g), s, st), Cr.Cir.exec(Nat.add(g, f), s, st), e1, e2), e3)

def lg.tot.any_done(+f: Nat, +g: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +dg: {Lg.Out.done(Cr.Cir.exec(g, s, st)) == True{} : Bool},
  p: {Lg.Out.done(Cr.Cir.exec(f, s, st)) == True{} : Bool} & Lg.Ok(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(g, s, st), Lg.Lim(st), b, Q, H):
  match p:
    case Tuple{+df, ok}:
      %lg.exec.same(f, g, s, st, df, dg) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      ok

def lg.tot.any_go(o: Cr.Cir.Out, +f: Nat, +g: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +eg: {Cr.Cir.exec(g, s, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H)) ->
  Or({Cr.Cir.exec(g, s, st) == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(Cr.Cir.exec(g, s, st), Lg.Lim(st), b, Q, H)):
  match o:
    case Cr.Cir.Out.not_done{}:
      Inl{eg}
    case Cr.Cir.Out.next{_}:
      Inr{lg.tot.any_done(f, g, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec(g, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.halt{_, _}:
      Inr{lg.tot.any_done(f, g, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec(g, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.out_of_memory{}:
      Inr{lg.tot.any_done(f, g, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec(g, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H, ok))}
    case Cr.Cir.Out.trap{}:
      Inr{lg.tot.any_done(f, g, s, st, b, Q, H,
        Equal.cong(Cr.Cir.Out, Bool, x => Lg.Out.done(x), Cr.Cir.exec(g, s, st), o, eg),
        lg.ok.done(Cr.Cir.exec(f, s, st), Lg.Lim(st), b, Q, H, ok))}

def Lg.tot.any(s, st, b, Q, H, t, g):
  match t:
    case Tuple{+f, ok}:
      lg.tot.any_go(Cr.Cir.exec(g, s, st), f, g, s, st, b, Q, H, {==}, ok)

def lg.while.done_ok(+c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool}, q: Q(st)) ->
  Lg.Ok(Cr.Cir.exec(1n, Cr.Cir.Stmt.while{c, body}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{v}, he) :
    Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.then(Cr.Cir.exec(0n, body, st), t => Cr.Cir.exec(0n, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
    Lg.Ok(Cr.Cir.exec.if.of(_, u => Cr.Cir.exec.then(Cr.Cir.exec(0n, body, st), t => Cr.Cir.exec(0n, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  q

def Lg.tot.while.done(c, body, st, b, Q, H, v, he, hz, q):
  (1n, lg.while.done_ok(c, body, st, b, Q, H, v, he, hz, q))

def lg.while.step_ok(+f: Nat, +c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  ok: Lg.Ok(Cr.Cir.exec(f, Cr.Cir.Stmt.seq{body, Cr.Cir.Stmt.while{c, body}}, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(1n+f, Cr.Cir.Stmt.while{c, body}, st), Lg.Lim(st), b, Q, H):
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, st), Some{v}, he) :
    Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  %Equal.sym(Bool, U32.is_zero(v), False{}, hz) :
    Lg.Ok(Cr.Cir.exec.if.of(_, u => Cr.Cir.exec.then(Cr.Cir.exec(f, body, st), t => Cr.Cir.exec(f, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{st}), Lg.Lim(st), b, Q, H)
  %lg.exec.seq(f, body, Cr.Cir.Stmt.while{c, body}, st) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
  ok

def lg.while.step_go(+c: Cr.Cir.Expr, +body: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  ts: Lg.Tot(Cr.Cir.Stmt.seq{body, Cr.Cir.Stmt.while{c, body}}, st, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.while{c, body}, st, b, Q, H):
  match ts:
    case Tuple{+f, ok}:
      (1n+f, lg.while.step_ok(f, c, body, st, b, Q, H, v, he, hz, ok))

def Lg.tot.while.step(c, body, st, b, Q, H, v, he, hz, t):
  lg.while.step_go(c, body, st, b, Q, H, v, he, hz, Lg.tot.seq(body, Cr.Cir.Stmt.while{c, body}, st, b, Q, H, t))

# a primitive's WP.ok is its Ok
def lg.wpok(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, w: Lg.WP.ok(o, lim, b, K, H)) -> Lg.Ok(o, lim, b, x => K(H, x), H):
  match o:
    case Cr.Cir.Out.next{x}:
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
def lg.ofwp.pick(z: Bool, +x: U32, +hz: {U32.is_zero(x) == z : Bool}, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval(c, st) == Some{x} : Maybe<&2, U32>},
  w: Lg.WP.pick(z, k => h => Lg.WP(t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP(e, b, q => y => k(q, y), j => y => h(j, y), st), K, H),
  iht: Lg.WP(t, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot(t, st, b, y => K(H, y), H),
  ihe: Lg.WP(e, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot(e, st, b, y => K(H, y), H)) ->
  Lg.Tot(Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H):
  match z:
    case False{}:
      Lg.tot.if(c, t, e, st, b, y => K(H, y), H, x, ev,
        (%Equal.sym(Bool, U32.is_zero(x), False{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); iht(w)))
    case True{}:
      Lg.tot.if(c, t, e, st, b, y => K(H, y), H, x, ev,
        (%Equal.sym(Bool, U32.is_zero(x), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); ihe(w)))

# tot.of_wp for an if, by its condition's value v
def lg.ofwp.if(v: Maybe<&2, U32>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval(c, st) == v : Maybe<&2, U32>},
  w: Lg.WP.if(v, k => h => Lg.WP(t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP(e, b, q => y => k(q, y), j => y => h(j, y), st), K, H),
  iht: Lg.WP(t, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot(t, st, b, y => K(H, y), H),
  ihe: Lg.WP(e, b, q => y => K(q, y), j => y => H(j, y), st) -> Lg.Tot(e, st, b, y => K(H, y), H)) ->
  Lg.Tot(Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H):
  match v:
    case Some{+x}:
      lg.ofwp.pick(U32.is_zero(x), x, {==}, c, t, e, st, b, K, H, ev, w, iht, ihe)
    case None{}:
      match w:

def Lg.tot.of_wp(s, st, b, K, H, w):
  match s:
    case Cr.Cir.Stmt.nop{}:
      (0n, w)
    case Cr.Cir.Stmt.set{r, e}:
      (0n, lg.wpok(Cr.Cir.exec(0n, Cr.Cir.Stmt.set{r, e}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.store{k, c, v}:
      (0n, lg.wpok(Cr.Cir.exec(0n, Cr.Cir.Stmt.store{k, c, v}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.alloc{r}:
      (0n, lg.wpok(Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.emit{v}:
      (0n, lg.wpok(Cr.Cir.exec(0n, Cr.Cir.Stmt.emit{v}, st), Lg.Lim(st), b, K, H, w))
    case Cr.Cir.Stmt.seq{+a, +c}:
      Lg.tot.seq(a, c, st, b, y => K(H, y), H,
        Lg.tot.wk(a, st, b, b, x => Lg.WP(c, b, k => y => K(k, y), j => y => H(j, y), x), x => Lg.Tot(c, x, b, y => K(H, y), H),
          j => y => H(j, y), H, lg.le_refl(b),
          x => wx => Lg.tot.of_wp(c, x, b, k => y => K(k, y), j => y => H(j, y), wx), k => x => hx => hx,
          Lg.tot.of_wp(a, st, b, h => x => Lg.WP(c, b, k => y => K(k, y), j => y => h(j, y), x), j => y => H(j, y), w)))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      lg.ofwp.if(Cr.Cir.eval(c, st), c, t, e, st, b, K, H, {==}, w,
        wt => Lg.tot.of_wp(t, st, b, q => y => K(q, y), j => y => H(j, y), wt),
        we => Lg.tot.of_wp(e, st, b, q => y => K(q, y), j => y => H(j, y), we))
    case Cr.Cir.Stmt.while{c, body}:
      w
    case Cr.Cir.Stmt.halt{k}:
      (0n, w)

# s has no seq, if or while
def lg.is_prim(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.seq{_, _}:
      False{}
    case Cr.Cir.Stmt.if{_, _, _}:
      False{}
    case Cr.Cir.Stmt.while{_, _}:
      False{}
    case _:
      True{}

# a primitive runs the same with any fuel
def lg.prim.ok(+f: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +np: {lg.is_prim(s) == True{} : Bool}, ok: Lg.Ok(Cr.Cir.exec(f, s, st), lim, b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(0n, s, st), lim, b, Q, H):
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
        case Cr.Cir.Stmt.emit{v}:
          ok
        case Cr.Cir.Stmt.seq{a, c}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec(0n, Cr.Cir.Stmt.seq{a, c}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.if{c, t, e}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec(0n, Cr.Cir.Stmt.if{c, t, e}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.while{c, body}:
          K.bool.ff(Lg.Ok(Cr.Cir.exec(0n, Cr.Cir.Stmt.while{c, body}, st), lim, b, Q, H), np)
        case Cr.Cir.Stmt.halt{k}:
          ok

# a primitive's Ok is its WP.ok
def lg.okwp(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, w: Lg.Ok(o, lim, b, x => K(H, x), H)) -> Lg.WP.ok(o, lim, b, K, H):
  match o:
    case Cr.Cir.Out.next{x}:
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
def lg.prim.wp(+s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +np: {lg.is_prim(s) == True{} : Bool}, t: Lg.Tot(s, st, b, x => K(H, x), H)) ->
  Lg.WP.ok(Cr.Cir.exec(0n, s, st), Lg.Lim(st), b, K, H):
  match t:
    case Tuple{+f, ok}:
      lg.okwp(Cr.Cir.exec(0n, s, st), Lg.Lim(st), b, K, H, lg.prim.ok(f, s, st, Lg.Lim(st), b, x => K(H, x), H, np, ok))

# a sequence's first part, by its outcome o with the fuel f
def lg.split.go(o: Cr.Cir.Out, +f: Nat, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f, a, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(Cr.Cir.exec.then(o, t => Cr.Cir.exec(f, c, t)), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Lg.Tot(c, x, b, Q, H), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (f, (%Equal.sym(Nat, Lg.Lim(x), Lg.Lim(st), lg.lim.eq(x, st, Lg.frame.fixed(f, a, st, x, eq))) :
        Lg.Ok(Cr.Cir.exec(f, c, x), _, b, Q, H); ok))
    case Cr.Cir.Out.halt{k, x}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

# the Tot of a sequence gives its first part's, to a state from which the
# second runs
def lg.seq.split(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, t: Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H)) ->
  Lg.Tot(a, st, b, x => Lg.Tot(c, x, b, Q, H), H):
  match t:
    case Tuple{+f, ok}:
      (f, lg.split.go(Cr.Cir.exec(f, a, st), f, a, c, st, b, Q, H, {==},
        (%lg.exec.seq(f, a, c, st) : Lg.Ok(_, Lg.Lim(st), b, Q, H); ok)))

# an if's run by z = U32.is_zero of its condition's value: its branch's run
def lg.if.of.back(z: Bool, +f: Nat, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, ok: Lg.Ok(Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(f, t, st), u => Cr.Cir.exec(f, e, st)), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(f, Bool.pick(Cr.Cir.Stmt, z, e, t), st), Lg.Lim(st), b, Q, H):
  match z:
    case False{}:
      ok
    case True{}:
      ok

# the run of an if whose condition has the value x is its branch's
def lg.if.back(+f: Nat, -c: Cr.Cir.Expr, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +x: U32, +ev: {Cr.Cir.eval(c, st) == Some{x} : Maybe<&2, U32>},
  ok: Lg.Ok(Cr.Cir.exec(f, Cr.Cir.Stmt.if{c, t, e}, st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec(f, Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st), Lg.Lim(st), b, Q, H):
  match f:
    case 0n:
      lg.if.of.back(U32.is_zero(x), 0n, t, e, st, b, Q, H,
        (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, t, st), u => Cr.Cir.exec(0n, e, st)), Lg.Lim(st), b, Q, H); ok))
    case 1n+p:
      lg.if.of.back(U32.is_zero(x), 1n+p, t, e, st, b, Q, H,
        (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(1n+p, t, st), u => Cr.Cir.exec(1n+p, e, st)), Lg.Lim(st), b, Q, H); ok))

# an if whose condition has no value traps: no Tot holds of it
def lg.if.none(-c: Cr.Cir.Expr, -t: Cr.Cir.Stmt, -e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +ev: {Cr.Cir.eval(c, st) == None{} : Maybe<&2, U32>},
  tt: Lg.Tot(Cr.Cir.Stmt.if{c, t, e}, st, b, Q, H)) -> Empty:
  match tt:
    case Tuple{+f, ok}:
      match f:
        case 0n:
          (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, t, st), u => Cr.Cir.exec(0n, e, st)), Lg.Lim(st), b, Q, H); ok)
        case 1n+p:
          (%ev : Lg.Ok(Cr.Cir.exec.if(_, u => Cr.Cir.exec(1n+p, t, st), u => Cr.Cir.exec(1n+p, e, st)), Lg.Lim(st), b, Q, H); ok)

# the Tot of an if whose condition has the value x gives its branch's
def lg.if.split(+c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +x: U32, +ev: {Cr.Cir.eval(c, st) == Some{x} : Maybe<&2, U32>},
  tt: Lg.Tot(Cr.Cir.Stmt.if{c, t, e}, st, b, Q, H)) -> Lg.Tot(Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st, b, Q, H):
  match tt:
    case Tuple{+f, ok}:
      (f, lg.if.back(f, c, t, e, st, b, Q, H, x, ev, ok))

# tot.of_wp's converse for an if, by z = U32.is_zero of its condition's value
def lg.oftot.pick(z: Bool, +x: U32, +hz: {U32.is_zero(x) == z : Bool}, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  tp: Lg.Tot(Bool.pick(Cr.Cir.Stmt, U32.is_zero(x), e, t), st, b, y => K(H, y), H),
  iht: Lg.Tot(t, st, b, y => K(H, y), H) -> Lg.WP(t, b, q => y => K(q, y), j => y => H(j, y), st),
  ihe: Lg.Tot(e, st, b, y => K(H, y), H) -> Lg.WP(e, b, q => y => K(q, y), j => y => H(j, y), st)) ->
  Lg.WP.pick(z, k => h => Lg.WP(t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP(e, b, q => y => k(q, y), j => y => h(j, y), st), K, H):
  match z:
    case False{}:
      iht((%hz : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); tp))
    case True{}:
      ihe((%hz : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, e, t), st, b, y => K(H, y), H); tp))

# tot.of_wp's converse for an if, by its condition's value v
def lg.oftot.if(v: Maybe<&2, U32>, +c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +e: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ev: {Cr.Cir.eval(c, st) == v : Maybe<&2, U32>}, tt: Lg.Tot(Cr.Cir.Stmt.if{c, t, e}, st, b, y => K(H, y), H),
  iht: Lg.Tot(t, st, b, y => K(H, y), H) -> Lg.WP(t, b, q => y => K(q, y), j => y => H(j, y), st),
  ihe: Lg.Tot(e, st, b, y => K(H, y), H) -> Lg.WP(e, b, q => y => K(q, y), j => y => H(j, y), st)) ->
  Lg.WP.if(v, k => h => Lg.WP(t, b, q => y => k(q, y), j => y => h(j, y), st),
    k => h => Lg.WP(e, b, q => y => k(q, y), j => y => h(j, y), st), K, H):
  match v:
    case Some{+x}:
      lg.oftot.pick(U32.is_zero(x), x, {==}, c, t, e, st, b, K, H, lg.if.split(c, t, e, st, b, y => K(H, y), H, x, ev, tt), iht, ihe)
    case None{}:
      lg.if.none(c, t, e, st, b, y => K(H, y), H, ev, tt)

def Lg.wp.of_tot(s, st, b, K, H, t):
  match s:
    case Cr.Cir.Stmt.nop{}:
      lg.prim.wp(Cr.Cir.Stmt.nop{}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.set{+r, +e}:
      lg.prim.wp(Cr.Cir.Stmt.set{r, e}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      lg.prim.wp(Cr.Cir.Stmt.store{k, c, v}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.alloc{+r}:
      lg.prim.wp(Cr.Cir.Stmt.alloc{r}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.emit{+v}:
      lg.prim.wp(Cr.Cir.Stmt.emit{v}, st, b, K, H, {==}, t)
    case Cr.Cir.Stmt.seq{+a, +c}:
      Lg.wp.of_tot(a, st, b, h => x => Lg.WP(c, b, k => y => K(k, y), j => y => h(j, y), x), j => y => H(j, y),
        Lg.tot.wk(a, st, b, b, x => Lg.Tot(c, x, b, y => K(H, y), H), x => Lg.WP(c, b, k => y => K(k, y), j => y => H(j, y), x),
          H, j => y => H(j, y), lg.le_refl(b),
          x => tc => Lg.wp.of_tot(c, x, b, k => y => K(k, y), j => y => H(j, y), tc), k => x => hx => hx,
          lg.seq.split(a, c, st, b, y => K(H, y), H, t)))
    case Cr.Cir.Stmt.if{+c, +t2, +e}:
      lg.oftot.if(Cr.Cir.eval(c, st), c, t2, e, st, b, K, H, {==}, t,
        tt => Lg.wp.of_tot(t2, st, b, q => y => K(q, y), j => y => H(j, y), tt),
        te => Lg.wp.of_tot(e, st, b, q => y => K(q, y), j => y => H(j, y), te))
    case Cr.Cir.Stmt.while{c, body}:
      t
    case Cr.Cir.Stmt.halt{+k}:
      lg.prim.wp(Cr.Cir.Stmt.halt{k}, st, b, K, H, {==}, t)

def Lg.wp.wk(s, st, b, b2, K, K2, H, H2, hb, hk, hh, w):
  Lg.wp.of_tot(s, st, b2, K2, H2, Lg.tot.wk(s, st, b, b2, x => K(H, x), x => K2(H2, x), H, H2, hb, hk, hh, Lg.tot.of_wp(s, st, b, K, H, w)))

def lg.tot.frame_go(o: Cr.Cir.Out, +f: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +eq: {Cr.Cir.exec(f, s, st) == o : Cr.Cir.Out}, ok: Lg.Ok(o, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Q(x) & ({Lg.St.kept(st, x, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(x) == Lg.St.fixed(st) : Lg.St.Fixed}), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (ok, (lg.frame.kept(f, s, st, x, eq), Lg.frame.fixed(f, s, st, x, eq)))
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def Lg.tot.frame(s, st, b, Q, H, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.tot.frame_go(Cr.Cir.exec(f, s, st), f, s, st, b, Q, H, {==}, ok))

def lg.out.set(+r: Nat, +e1: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.set(r, Cr.Cir.eval(e1, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.set(r, Cr.Cir.eval(e1, s0), s0, st2, e,
        {Lg.St.out(st2) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(s0) : U32},
        x => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.set(s0, r, x), eq) :
            {Lg.St.out(_) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(s0) : U32}
          ({==}, {==}))

def lg.out.store(+k: Nat, +c: Cr.Cir.Expr, +v: Cr.Cir.Expr, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.store(k, Cr.Cir.eval(c, st), Cr.Cir.eval(v, st), st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.store(k, Cr.Cir.eval(c, s0), Cr.Cir.eval(v, s0), s0, st2, e,
        {Lg.St.out(st2) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(s0) : U32},
        i => x => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.store(s0, k, i, x), eq) :
            {Lg.St.out(_) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(s0) : U32}
          ({==}, {==}))

def lg.out.alloc(+r: Nat, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec.alloc(r, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}) ->
  {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      lg.inv.alloc(r, s0, st2, e,
        {Lg.St.out(st2) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(s0) : U32},
        p => hlt => eq =>
          %Equal.sym(Cr.Cir.State, st2, Lg.St.alloc(s0, r, p), eq) :
            {Lg.St.out(_) == Lg.St.out(s0) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(s0) : U32}
          ({==}, {==}))

def lg.out.trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State,
  p1: {Lg.St.out(st2) == Lg.St.out(st1) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st1) : U32},
  p2: {Lg.St.out(st3) == Lg.St.out(st2) : List<&2, Word(8n)>} & {Lg.St.outn(st3) == Lg.St.outn(st2) : U32}) ->
  {Lg.St.out(st3) == Lg.St.out(st1) : List<&2, Word(8n)>} & {Lg.St.outn(st3) == Lg.St.outn(st1) : U32}:
  match p1 p2:
    case Tuple{o1, n1} Tuple{o2, n2}:
      (Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), o2, o1),
        Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), n2, n1))

# a run with no emit keeps the output and its length
def lg.frame.out(+f: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +e: {Cr.Cir.exec(f, s, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out}, +ne: {Lg.Cir.emits(s) == False{} : Bool}) ->
  {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  match f s:
    case 0n Cr.Cir.Stmt.nop{}:
      %lg.out.next_inj(st, st2, e) :
        {Lg.St.out(_) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(st) : U32}
      ({==}, {==})
    case 0n Cr.Cir.Stmt.set{r, e1}:
      lg.out.set(r, e1, st, st2, e)
    case 0n Cr.Cir.Stmt.store{k, c, v}:
      lg.out.store(k, c, v, st, st2, e)
    case 0n Cr.Cir.Stmt.alloc{r}:
      lg.out.alloc(r, st, st2, e)
    case 0n Cr.Cir.Stmt.emit{_}:
      K.bool.tf({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, ne)
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      lg.inv.then(Cr.Cir.exec(0n, a, st), t => Cr.Cir.exec(0n, b, t), st2, e,
        {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        x => h1 => h2 => lg.out.trans(st, x, st2,
          lg.frame.out(0n, a, st, x, h1, lg.or_fl(Lg.Cir.emits(a), Lg.Cir.emits(b), ne)),
          lg.frame.out(0n, b, x, st2, h2, lg.or_fr(Lg.Cir.emits(a), Lg.Cir.emits(b), ne))))
    case 0n Cr.Cir.Stmt.if{c, +t, +e1}:
      lg.inv.if(Cr.Cir.eval(c, st), u => Cr.Cir.exec(0n, t, st), u => Cr.Cir.exec(0n, e1, st), st2, e,
        {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        h => lg.frame.out(0n, t, st, st2, h, lg.or_fl(Lg.Cir.emits(t), Lg.Cir.emits(e1), ne)),
        h => lg.frame.out(0n, e1, st, st2, h, lg.or_fr(Lg.Cir.emits(t), Lg.Cir.emits(e1), ne)))
    case 0n Cr.Cir.Stmt.while{c, body}:
      Empty.absurd({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.not_done{}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case 0n Cr.Cir.Stmt.halt{k}:
      Empty.absurd({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{k, st}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))
    case 1n+fp Cr.Cir.Stmt.nop{}:
      %lg.out.next_inj(st, st2, e) :
        {Lg.St.out(_) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(st) : U32}
      ({==}, {==})
    case 1n+fp Cr.Cir.Stmt.set{r, e1}:
      lg.out.set(r, e1, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.store{k, c, v}:
      lg.out.store(k, c, v, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.alloc{r}:
      lg.out.alloc(r, st, st2, e)
    case 1n+fp Cr.Cir.Stmt.emit{_}:
      K.bool.tf({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32}, ne)
    case 1n+fp Cr.Cir.Stmt.seq{+a, +b}:
      lg.inv.then(Cr.Cir.exec(1n+fp, a, st), t => Cr.Cir.exec(1n+fp, b, t), st2, e,
        {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        x => h1 => h2 => lg.out.trans(st, x, st2,
          lg.frame.out(1n+fp, a, st, x, h1, lg.or_fl(Lg.Cir.emits(a), Lg.Cir.emits(b), ne)),
          lg.frame.out(1n+fp, b, x, st2, h2, lg.or_fr(Lg.Cir.emits(a), Lg.Cir.emits(b), ne))))
    case 1n+fp Cr.Cir.Stmt.if{c, +t, +e1}:
      lg.inv.if(Cr.Cir.eval(c, st), u => Cr.Cir.exec(1n+fp, t, st), u => Cr.Cir.exec(1n+fp, e1, st), st2, e,
        {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        h => lg.frame.out(1n+fp, t, st, st2, h, lg.or_fl(Lg.Cir.emits(t), Lg.Cir.emits(e1), ne)),
        h => lg.frame.out(1n+fp, e1, st, st2, h, lg.or_fr(Lg.Cir.emits(t), Lg.Cir.emits(e1), ne)))
    case 1n+fp Cr.Cir.Stmt.while{+c, +body}:
      lg.inv.if(Cr.Cir.eval(c, st),
        u => Cr.Cir.exec.then(Cr.Cir.exec(fp, body, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st}, st2, e,
        {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        h => lg.inv.then(Cr.Cir.exec(fp, body, st), t => Cr.Cir.exec(fp, Cr.Cir.Stmt.while{c, body}, t), st2, h,
          {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
          x => h1 => h2 => lg.out.trans(st, x, st2,
            lg.frame.out(fp, body, st, x, h1, ne), lg.frame.out(fp, Cr.Cir.Stmt.while{c, body}, x, st2, h2, ne))),
        h =>
          (%lg.out.next_inj(st, st2, h) :
            {Lg.St.out(_) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(_) == Lg.St.outn(st) : U32};
          ({==}, {==})))
    case 1n+fp Cr.Cir.Stmt.halt{k}:
      Empty.absurd({Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
        (%Equal.sym(Cr.Cir.Out, Cr.Cir.Out.halt{k, st}, Cr.Cir.Out.next{st2}, e) : lg.out.is_next(_); Unit{}))

def lg.tot.frame_out_go(o: Cr.Cir.Out, +f: Nat, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +ne: {Lg.Cir.emits(s) == False{} : Bool}, +eq: {Cr.Cir.exec(f, s, st) == o : Cr.Cir.Out},
  ok: Lg.Ok(o, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(o, Lg.Lim(st), b, x => Q(x) & ({Lg.St.out(x) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(x) == Lg.St.outn(st) : U32}), H):
  match o:
    case Cr.Cir.Out.next{+x}:
      (ok, lg.frame.out(f, s, st, x, eq, ne))
    case Cr.Cir.Out.halt{_, _}:
      ok
    case Cr.Cir.Out.out_of_memory{}:
      ok
    case Cr.Cir.Out.trap{}:
      ok
    case Cr.Cir.Out.not_done{}:
      ok

def Lg.tot.frame_out(s, st, b, Q, H, ne, t):
  match t:
    case Tuple{+f, ok}:
      (f, lg.tot.frame_out_go(Cr.Cir.exec(f, s, st), f, s, st, b, Q, H, ne, {==}, ok))
