# The size of a function follows from the shape of its instructions
# =================================================================
#
# An instruction has four words, and each constant that it reads has two more. No value matters.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/impl.bend as Ma
import ../../tuning.bend as Tune
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./homes.bend as H
import ../../Code/proofs/words_open.bend as Wop

def Ws() -> Data:
  List<&2, Cd.Word32>

def Len(ws: Ws()) -> Nat:
  List.length(&2, Cd.Word32, ws)

def Weigh(r: Cd.Ref) -> Nat:
  match r:
    case Cd.Ref.const{_, _}:
      2n
    case _:
      0n

def Weight(xs: List<&2, Cd.Instr>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Cd.Instr{_, x, y, _, _}, rest}:
      Nat.add(4n, Nat.add(Nat.add(Weigh(x), Weigh(y)), Weight(rest)))

def Weight.out(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, _, xs}:
      Weight(xs)

def mode.len(x: Cd.Ref, +at: U32, +r: Ws()) -> {Len(Cd.Mode.words(Cd.Ref.mode(x, at), r)) == Nat.add(Weigh(x), Len(r)) : Nat}:
  match x:
    case Cd.Ref.local{_}:
      {==}
    case Cd.Ref.const{_, _}:
      {==}
    case Cd.Ref.cell{_, _}:
      {==}
    case Cd.Ref.reg{_}:
      {==}
    case Cd.Ref.any{}:
      {==}

def instr.len(x: Cd.Mode, y: Cd.Mode, +o: U32, +e: U32, +d: Cd.Word32, +r: Ws()) -> {Len(Cd.Modes.instr(x, y, o, e, d, r)) == Nat.add(4n, Len(r)) : Nat}:
  match x y:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _}:
      {==}

def pool.len(+x: Cd.Ref, +y: Cd.Ref, +a: U32, +b: U32, +ks: Ws()) ->
  {Len(K.rev(Cd.Word32, Cd.Mode.words(Cd.Ref.mode(x, a), Cd.Mode.words(Cd.Ref.mode(y, b), Nil{})), ks)) == Nat.add(Nat.add(Weigh(x), Weigh(y)), Len(ks)) : Nat}:
  +ys = Cd.Mode.words(Cd.Ref.mode(y, b), Nil{})
  +xs = Cd.Mode.words(Cd.Ref.mode(x, a), ys)
  %Equal.sym(Nat, Len(K.rev(Cd.Word32, xs, ks)), Nat.add(Len(xs), Len(ks)), K.rev.len(Cd.Word32, xs, ks)) : {_ == Nat.add(Nat.add(Weigh(x), Weigh(y)), Len(ks)) : Nat}
  %Equal.sym(Nat, Len(xs), Nat.add(Weigh(x), Len(ys)), mode.len(x, a, ys)) : {Nat.add(_, Len(ks)) == Nat.add(Nat.add(Weigh(x), Weigh(y)), Len(ks)) : Nat}
  %Equal.sym(Nat, Len(ys), Nat.add(Weigh(y), 0n), mode.len(y, b, Nil{})) : {Nat.add(Nat.add(Weigh(x), _), Len(ks)) == Nat.add(Nat.add(Weigh(x), Weigh(y)), Len(ks)) : Nat}
  %Equal.sym(Nat, Nat.add(Weigh(y), 0n), Weigh(y), K.add.zero(Weigh(y))) : {Nat.add(Nat.add(Weigh(x), _), Len(ks)) == Nat.add(Nat.add(Weigh(x), Weigh(y)), Len(ks)) : Nat}
  {==}

def words.len(xs: List<&2, Cd.Instr>, +at: U32, +ks: Ws()) -> {Len(Cd.Instrs.words(xs, at, ks)) == Nat.add(Len(ks), Weight(xs)) : Nat}:
  match xs:
    case Nil{}:
      K.rev.len(Cd.Word32, ks, Nil{})
    case Con{Cd.Instr{+o, +x, +y, +e, +d}, +rest}:
      +m = Cd.Ref.mode(x, at)
      +a2 = U32.add(at, Cd.Mode.size(m))
      +l = Cd.Ref.mode(y, a2)
      +a3 = U32.sub(U32.add(a2, Cd.Mode.size(l)), 4)
      +ks1 = K.rev(Cd.Word32, Cd.Mode.words(m, Cd.Mode.words(l, Nil{})), ks)
      +more = Cd.Instrs.words(rest, a3, ks1)
      +z = Nat.add(Weigh(x), Weigh(y))
      +w = Weight(rest)
      +n = Len(ks)
      +end = Nat.add(n, Nat.add(4n, Nat.add(z, w)))
      %Equal.sym(List<&2, Cd.Word32>, Cd.Instrs.words(Con{Cd.Instr{o, x, y, e, d}, rest}, at, ks), Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, more), Wop.words.open(o, x, y, e, d, rest, at, ks)) : {Len(_) == Nat.add(Len(ks), Weight(Con{Cd.Instr{o, x, y, e, d}, rest})) : Nat}
      %Equal.sym(Nat, Len(Cd.Modes.instr(m, l, Ma.Op.number(o), e, d, more)), Nat.add(4n, Len(more)), instr.len(m, l, Ma.Op.number(o), e, d, more)) : {_ == end : Nat}
      %Equal.sym(Nat, Len(more), Nat.add(Len(ks1), w), words.len(rest, a3, ks1)) : {Nat.add(4n, _) == end : Nat}
      %Equal.sym(Nat, Len(ks1), Nat.add(z, n), pool.len(x, y, at, a2, ks)) : {Nat.add(4n, Nat.add(_, w)) == end : Nat}
      %Equal.sym(Nat, end, Nat.add(4n, Nat.add(n, Nat.add(z, w))), K.add.swap(4n, n, Nat.add(z, w))) : {Nat.add(4n, Nat.add(Nat.add(z, n), w)) == _ : Nat}
      %Equal.sym(Nat, Nat.add(n, Nat.add(z, w)), Nat.add(z, Nat.add(n, w)), K.add.swap(z, n, w)) : {Nat.add(4n, Nat.add(Nat.add(z, n), w)) == Nat.add(4n, _) : Nat}
      Equal.cong(Nat, Nat, q => Nat.add(4n, q), Nat.add(Nat.add(z, n), w), Nat.add(z, Nat.add(n, w)), K.add.assoc(z, n, w))

def out.size(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Lk.Body.size(Cd.Out.body(o, f, k)) == U32.from_nat(1n+Weight.out(o)) : U32}:
  match o:
    case Cd.Out{+n, +top, +xs}:
      Equal.cong(Nat, U32, l => U32.from_nat(1n+l), Len(Cd.Instrs.words(xs, U32.shln(n, 2n), Nil{})), Weight(xs), words.len(xs, U32.shln(n, 2n), Nil{}))

# boot
# ----
#
# These lemmas speak of any registers and any code: a comparison of two whole bodies of boot is slow.

def weigh.wd(w: Nt.Wd) -> {Weigh(Cd.Wd.ref(w)) == 2n : Nat}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}

# the weight of n registers before code of the weight w
def Fill(n: Nat, w: Nat) -> Nat:
  match n:
    case 0n:
      w
    case 1n+p:
      Nat.add(4n, Nat.add(2n, Fill(p, w)))

def set.weight(+i: U32, +x: Cd.Ref, o: Cd.Out) -> {Weight.out(Cd.Reg.put(i, x, o)) == Nat.add(4n, Nat.add(Nat.add(Weigh(x), 0n), Weight.out(o))) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def fill.weight(ws: List<&2, Nt.Wd>, +i: U32, +o: Cd.Out) -> {Weight.out(Lk.Regs.fill(ws, i, o)) == Fill(List.length(&2, Nt.Wd, ws), Weight.out(o)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      +more = Lk.Regs.fill(rest, U32.inc(i), o)
      +end = Fill(List.length(&2, Nt.Wd, rest), Weight.out(o))
      %Equal.sym(Nat, Weight.out(Cd.Reg.put(i, Cd.Wd.ref(w), more)), Nat.add(4n, Nat.add(Nat.add(Weigh(Cd.Wd.ref(w)), 0n), Weight.out(more))), set.weight(i, Cd.Wd.ref(w), more)) :
        {_ == Nat.add(4n, Nat.add(2n, end)) : Nat}
      %Equal.sym(Nat, Weigh(Cd.Wd.ref(w)), 2n, weigh.wd(w)) : {Nat.add(4n, Nat.add(Nat.add(_, 0n), Weight.out(more))) == Nat.add(4n, Nat.add(2n, end)) : Nat}
      %Equal.sym(Nat, Weight.out(more), end, fill.weight(rest, U32.inc(i), o)) : {Nat.add(4n, Nat.add(2n, _)) == Nat.add(4n, Nat.add(2n, end)) : Nat}
      {==}

# what boot does with r after it filled the registers, with a second request of n pages when b holds
def Asked(b: Bool, +n: U32, +p: U32, +r: Cd.Out) -> Cd.Out:
  Bool.pick(Cd.Out, b, Lk.Pages.ask(0, U32.sub(n, 1), n, H.Asks(p, r)), H.Asks(p, r))

def Small(b: Bool, +w: Nat) -> Nat:
  Bool.pick(Nat, b, Nat.add(14n, w), w)

# the second request has the weight 14, and the other requests 48
def asked.weight(b: Bool, +n: U32, +p: U32, r: Cd.Out) -> {Weight.out(Asked(b, n, p, r)) == Small(b, Nat.add(48n, Weight.out(r))) : Nat}:
  match b r:
    case True{} Cd.Out{_, _, _}:
      {==}
    case False{} Cd.Out{_, _, _}:
      {==}

def small.le(b: Bool) -> {Nat.is_le(U32.to_nat(U32.from_nat(1n+Small(b, Nat.add(48n, Fill(8n, 8n))))), U32.to_nat(U32.from_nat(1n+Small(True{}, Nat.add(48n, Fill(8n, 8n)))))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def size.is(+o: Cd.Out, +w: Nat, +f: Nt.Fn, +k: Nat, e: {Weight.out(o) == w : Nat}) -> {Lk.Body.size(Cd.Out.body(o, f, k)) == U32.from_nat(1n+w) : U32}:
  %e : {Lk.Body.size(Cd.Out.body(o, f, k)) == U32.from_nat(1n+_) : U32}
  out.size(o, f, k)

def le.of(+x: U32, +y: U32, +a: U32, +b: U32, ex: {x == a : U32}, ey: {y == b : U32}, h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(x), U32.to_nat(y)) == True{} : Bool}:
  %Equal.sym(U32, x, a, ex) : {Nat.is_le(U32.to_nat(_), U32.to_nat(y)) == True{} : Bool}
  %Equal.sym(U32, y, b, ey) : {Nat.is_le(U32.to_nat(a), U32.to_nat(_)) == True{} : Bool}
  h

# the weight of boot, which has 8 registers
def boot.weight(+regs: List<&2, Nt.Wd>, +n: U32, +p: U32, +o: Cd.Out, +b: Bool, el: {List.length(&2, Nt.Wd, regs) == 8n : Nat}, eo: {Weight.out(o) == 8n : Nat}) ->
  {Weight.out(Asked(b, n, p, Lk.Regs.fill(regs, 8, o))) == Small(b, Nat.add(48n, Fill(8n, 8n))) : Nat}:
  +r = Lk.Regs.fill(regs, 8, o)
  %Equal.sym(Nat, Weight.out(Asked(b, n, p, r)), Small(b, Nat.add(48n, Weight.out(r))), asked.weight(b, n, p, r)) : {_ == Small(b, Nat.add(48n, Fill(8n, 8n))) : Nat}
  %Equal.sym(Nat, Weight.out(r), Fill(List.length(&2, Nt.Wd, regs), Weight.out(o)), fill.weight(regs, 8, o)) : {Small(b, Nat.add(48n, _)) == Small(b, Nat.add(48n, Fill(8n, 8n))) : Nat}
  %Equal.sym(Nat, List.length(&2, Nt.Wd, regs), 8n, el) : {Small(b, Nat.add(48n, Fill(_, Weight.out(o)))) == Small(b, Nat.add(48n, Fill(8n, 8n))) : Nat}
  %Equal.sym(Nat, Weight.out(o), 8n, eo) : {Small(b, Nat.add(48n, Fill(8n, _))) == Small(b, Nat.add(48n, Fill(8n, 8n))) : Nat}
  {==}

def Last() -> Cd.Out:
  Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))

# boot with any registers of the length 8
def regs.size(+regs: List<&2, Nt.Wd>, +n: U32, +el: {List.length(&2, Nt.Wd, regs) == 8n : Nat}) ->
  {Lk.Body.size(Cd.Out.body(Lk.Boot.out.of(regs, n), Lk.Fn.boot(), 0n)) == U32.from_nat(1n+Small(U32.is_lt(1, n), Nat.add(48n, Fill(8n, 8n)))) : U32}:
  size.is(Lk.Boot.out.of(regs, n), Small(U32.is_lt(1, n), Nat.add(48n, Fill(8n, 8n))), Lk.Fn.boot(), 0n,
    boot.weight(regs, n, U32.from_nat(Rt.Start.pages(~Tune.layout())), Last(), U32.is_lt(1, n), el, {==}))

def most.size(+b: Bool, +e: {U32.is_lt(1, 2) == b : Bool}) -> {Lk.Body.size(Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), 2), Lk.Fn.boot(), 0n)) == U32.from_nat(1n+Small(b, Nat.add(48n, Fill(8n, 8n)))) : U32}:
  %e : {Lk.Body.size(Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), 2), Lk.Fn.boot(), 0n)) == U32.from_nat(1n+Small(_, Nat.add(48n, Fill(8n, 8n)))) : U32}
  regs.size(Lk.Box.regs(Lk.Box{}), 2, {==})

def Boot.of(n: U32) -> Cd.Body:
  Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), n), Lk.Fn.boot(), 0n)

# the size of the largest boot, by its weight: a checker that builds it to compare its size never ends
def Boot.most() -> Nat:
  U32.to_nat(U32.from_nat(1n+Small(True{}, Nat.add(48n, Fill(8n, 8n)))))

# it is that of the boot that the linker measures. u: with a variable at hand a checker does not write out both numbers
def most.is(-u: Unit) -> {U32.to_nat(Lk.Body.size(Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), 2), Lk.Fn.boot(), 0n))) == Boot.most() : Nat}:
  %Equal.sym(U32, Lk.Body.size(Cd.Out.body(Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), 2), Lk.Fn.boot(), 0n)), U32.from_nat(1n+Small(True{}, Nat.add(48n, Fill(8n, 8n)))), most.size(True{}, {==})) : {U32.to_nat(_) == Boot.most() : Nat}
  {==}

# only the second request makes boot longer
def boot.le(+n: U32) -> {Nat.is_le(U32.to_nat(Lk.Body.size(Boot.of(n))), Boot.most()) == True{} : Bool}:
  +w = Nat.add(48n, Fill(8n, 8n))
  le.of(Lk.Body.size(Boot.of(n)), U32.from_nat(1n+Small(True{}, w)), U32.from_nat(1n+Small(U32.is_lt(1, n), w)), U32.from_nat(1n+Small(True{}, w)),
    regs.size(Lk.Box.regs(Lk.Box{}), n, {==}), {==}, small.le(U32.is_lt(1, n)))

def pick.le(room: Bool, +x: Nat, +m: Nat, e: {Nat.is_le(x, m) == True{} : Bool}) -> {Nat.is_le(x, Bool.pick(Nat, room, m, x)) == True{} : Bool}:
  match room:
    case True{}:
      e
    case False{}:
      K.le.refl(x)

def width.le(room: Bool, +n: U32) -> {Nat.is_le(U32.to_nat(Lk.Body.size(Boot.of(n))), Bool.pick(Nat, room, Boot.most(), U32.to_nat(Lk.Body.size(Boot.of(n))))) == True{} : Bool}:
  pick.le(room, U32.to_nat(Lk.Body.size(Boot.of(n))), Boot.most(), boot.le(n))
