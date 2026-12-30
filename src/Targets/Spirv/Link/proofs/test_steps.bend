# Every Native test emits at most two steps. The code-size and simulation bounds
# both use this count, independently of register and memory layout.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd

def count.is.len.go(b: Bool, +x: Cd.Ref, +y: Cd.Ref, +u: U32) ->
  {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, u)}], Cd.Never(x))) == 1n : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def count.is.len1(n: Nat, +x: Cd.Ref) -> {List.length(&2, Cd.Step, Cd.Count.is(n, x)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: count.is.len.go(Nat.is_lt(p, 15n), x, x, U32.or(32, U32.from_nat(1n+p)))

def cell.is.len.go(b: Bool, +k: List<&2, Word(8n)>, +x: Cd.Ref, +u: U32) ->
  {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, u}}}], Cd.Never(x))) == 1n : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cell.is.len1(n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) -> {List.length(&2, Cd.Step, Cd.Cell.is(n, k, x)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: cell.is.len.go(Nat.is_lt(p, 15n), k, x, U32.or(32, U32.from_nat(1n+p)))

def special.is.le1(s: Nt.Special, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Special.is(s, x)), 1n):
  match s:
    case Nt.Special.zero{}: {==}
    case Nt.Special.succ{}: {==}
    case Nt.Special.wnil{}: {==}
    case Nt.Special.wcon{}: {==}
    case Nt.Special.u32{}: {==}
    case Nt.Special.none{}: {==}

def fields.is.le2(s: Nt.Special, +n: Nat, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Fields.is(s, n, x)), 2n):
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(_, 2n)
      {==}
    case Nt.Special.zero{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.succ{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.wnil{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.wcon{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.u32{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}

def pick.list.le1(b: Bool, +xs: List<&2, Cd.Step>, hle: Li.Le(List.length(&2, Cd.Step, xs), 1n)) ->
  Li.Le(List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, xs, Nil{})), 1n):
  match b:
    case True{}: hle
    case False{}: {==}

def exact.is.le2(+s: Nt.Special, +n: Nat, +k: List<&2, Word(8n)>, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Exact.is(s, n, k, x)), 2n):
  +p = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{})
  +c = Cd.Cell.is(n, k, x)
  %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p, c)), Nat.add(List.length(&2, Cd.Step, p), List.length(&2, Cd.Step, c)), K.len.app(Cd.Step, p, c)) : Li.Le(_, 2n)
  %Equal.sym(Nat, List.length(&2, Cd.Step, c), 1n, cell.is.len1(n, k, x)) : Li.Le(Nat.add(List.length(&2, Cd.Step, p), _), 2n)
  +hp = pick.list.le1(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), special.is.le1(s, x))
  Li.le([List.length(&2, Cd.Step, p)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{2n}, (hp, Unit{}), {==})

def rel.steps.le2(r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Rel.steps(r, x, y)), 2n):
  match r:
    case Nt.Rel.eq{}: {==}
    case Nt.Rel.lt{}: {==}
    case Nt.Rel.bit{}: {==}

def test.steps.len_le2(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), 2n):
  match o:
    case Nt.Test.eq{}: {==}
    case Nt.Test.lt{}: {==}
    case Nt.Test.is_ctor{}: {==}
    case Nt.Test.ctor{+k}:
      +p = Cd.Special.is(Nt.Special.of(k), x)
      +c : List<&2, Cd.Step> = [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}]
      %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p, c)), Nat.add(List.length(&2, Cd.Step, p), 1n), K.len.app(Cd.Step, p, c)) : Li.Le(_, 2n)
      Li.le([List.length(&2, Cd.Step, p)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{2n}, (special.is.le1(Nt.Special.of(k), x), Unit{}), {==})
    case Nt.Test.count{k, n}: fields.is.le2(Nt.Special.of(k), n, x)
    case Nt.Test.exact{+k, n}: exact.is.le2(Nt.Special.of(k), n, k, x)
    case Nt.Test.is_pair{}: {==}
    case Nt.Test.pair{_}: {==}
    case Nt.Test.live{}: {==}
    case Nt.Test.fun{}: {==}
    case Nt.Test.exp{}: {==}
    case Nt.Test.is_lab{}: {==}
    case Nt.Test.lab{_}: {==}
    case Nt.Test.same{}: {==}
    case Nt.Test.rfl{}: {==}
    case Nt.Test.nil{}: {==}
    case Nt.Test.con{}: {==}
    case Nt.Test.none{}: {==}
    case Nt.Test.small{}: {==}
    case Nt.Test.bits{}: {==}
    case Nt.Test.num{_}: {==}
    case Nt.Test.rel{r}: rel.steps.le2(r, x, y)
    case Nt.Test.ptr{}: {==}
    case Nt.Test.data{}: {==}
    case Nt.Test.fwd{}: {==}
    case Nt.Test.arr{}: {==}
    case Nt.Test.unique{}: {==}
