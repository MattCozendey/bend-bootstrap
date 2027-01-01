# The records of all noted frames
# ===============================
#
# The lane looks at eight entries: those that it has already (or has no offers left for), one for each noted frame while there is room, and the rest, which it does not have. split: the noted frames zl give the new entries xs, and zs
# stay noted. They stay only when there are eight entries.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Machine/proofs/find.bend as Fd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as Nw
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_program.bend as Pr
import ./lanes_live.bend as V
import ./lanes_apart.bend as Ap
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_entries.bend as En
import ./lanes_shows_memory.bend as My
import ./lanes_shows_pads.bend as Pa
import ./lanes_flag_quiet.bend as Fq
import ./lanes_more_one.bend as Oe
import ./lanes_more_moved.bend as Mo2
import ./lanes_topped.bend as Td2

def Ones() -> Data:
  Rs.Ones()

def Noteds() -> Data:
  List<&2, S.Noted>

# r entries with no record
def Blanks(r: Nat) -> Ones():
  En.Stay(r, Nil{})

def Both(xs: Ones(), ys: Ones()) -> Ones():
  List.append(&2, Rs.One, xs, ys)

# Numbers
# -------

def le.eq(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> Gc.Le(a, b):
  %e : Gc.Le(a, _)
  K.le.refl(a)

def ge.yes(a: Nat, b: Nat, h: Gc.Le(b, a)) -> {Nat.is_ge(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+_ 0n:
      {==}
    case 0n 1n+(+b0):
      K.ff({Nat.is_ge(0n, 1n+b0) == True{} : Bool}, h)
    case 1n+(+a0) 1n+(+b0):
      ge.yes(a0, b0, h)

def ge.no(a: Nat, b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_ge(0n, 0n) == False{} : Bool}, h)
    case 1n+(+a0) 0n:
      K.ff({Nat.is_ge(1n+a0, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+a0) 1n+(+b0):
      ge.no(a0, b0, h)

def lt.no(a: Nat, b: Nat, h: Gc.Le(b, a)) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+_ 0n:
      {==}
    case 0n 1n+(+b0):
      K.ff({Nat.is_lt(0n, 1n+b0) == False{} : Bool}, h)
    case 1n+(+a0) 1n+(+b0):
      lt.no(a0, b0, h)

def Small(+n: Nat) -> Data:
  Gc.Le(n, 448n)

def small(+n: Nat, +k: Nat, +l: Gc.Le(n, k), +h: Gc.Le(k, 448n)) -> Small(n):
  K.le.trans(n, k, 448n, l, h)

def and.no(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def range.in(+i: Nat, +x: Nat, +c: Nat, +si: Small(i), +sx: Small(x), +sc: Small(c), +l: Gc.Le(x, i), +r: Gc.Le(1n+i, c)) -> {Rc.Range(Gr.U(i), Gr.U(x), Gr.U(c)) == True{} : Bool}:
  K.and.i(U32.is_ge(Gr.U(i), Gr.U(x)), U32.is_lt(Gr.U(i), Gr.U(c)), Equal.trans(Bool, U32.is_ge(Gr.U(i), Gr.U(x)), Nat.is_ge(i, x), True{}, Fd.ge.small(i, x, si, sx), ge.yes(i, x, l)),
    Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(c)), Nat.is_lt(i, c), True{}, Fd.lt.small(i, c, si, sc), K.le.lt(i, c, r)))

def ge.low(+i: Nat, +ri: U32, +si: Small(i), +r: Gc.Le(1n+i, U32.to_nat(ri))) -> {U32.is_ge(Gr.U(i), ri) == False{} : Bool}:
  +x = U32.to_nat(ri)
  %Equal.sym(U32, ri, Gr.U(x), Fn.of(ri)) : {U32.is_ge(Gr.U(i), _) == False{} : Bool}
  Equal.trans(Bool, U32.is_ge(Gr.U(i), Gr.U(x)), Nat.is_ge(i, x), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(Gr.U(i), Gr.U(x)), Nat.cmp(i, x), Q.cmp(Nu.n32(), i, x, N.fits.le(Nu.n32(), i, 448n, si, {==}), D.fits.u32(ri))), ge.no(i, x, r))

def range.up(+i: Nat, +ri: U32, +c: Nat, +si: Small(i), +sc: Small(c), +r: Gc.Le(c, i)) -> {Rc.Range(Gr.U(i), ri, Gr.U(c)) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(i), Gr.U(c)), False{}, Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(c)), Nat.is_lt(i, c), False{}, Fd.lt.small(i, c, si, sc), lt.no(i, c, r))) : {Bool.and(U32.is_ge(Gr.U(i), ri), _) == False{} : Bool}
  and.no(U32.is_ge(Gr.U(i), ri))

def range.low(+i: Nat, +ri: U32, +c: Nat, +si: Small(i), +r: Gc.Le(1n+i, U32.to_nat(ri))) -> {Rc.Range(Gr.U(i), ri, Gr.U(c)) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_ge(Gr.U(i), ri), False{}, ge.low(i, ri, si, r)) : {Bool.and(_, U32.is_lt(Gr.U(i), Gr.U(c))) == False{} : Bool}
  {==}

# The entries with no record
# --------------------------

def up.some(+i: Nat, +p: Nat, +k: Nat, +l: Gc.Le(Nat.add(i, 1n+p), k)) -> Gc.Le(1n+i, k):
  Li.le([i, p, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (l, Unit{}), {==})

def up.next(+i: Nat, +p: Nat, +k: Nat, +l: Gc.Le(Nat.add(i, 1n+p), k)) -> Gc.Le(Nat.add(1n+i, p), k):
  Li.le([i, p, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}, (l, Unit{}), {==})

def index(+i: Nat, +l: Gc.Le(1n+i, 8n)) -> Small(i):
  small(i, 8n, K.le.trans(i, 1n+i, 8n, K.le.right(1n, i), l), {==})

# behind all entries
def behind(r: Nat, +i: Nat, +ri: U32, +c: Nat, +ba: U32, +v: Mm.Buffers, +hp: Nat, +sc: Small(c), +l: Gc.Le(Nat.add(i, r), 8n), +ci: Gc.Le(c, i)) -> Rs.Found(Blanks(r), Gr.U(i), ri, Gr.U(c), ba, Nil{}, v, hp):
  match r:
    case 0n:
      Unit{}
    case 1n+(+p):
      ((range.up(i, ri, c, index(i, up.some(i, p, 8n, l)), sc, ci), Unit{}),
        (%Equal.sym(U32, U32.inc(Gr.U(i)), Gr.U(1n+i), Sf.next(i)) : Rs.Found(Blanks(p), _, ri, Gr.U(c), ba, Nil{}, v, hp);
          behind(p, 1n+i, ri, c, ba, v, hp, sc, up.next(i, p, 8n, l), K.le.trans(c, i, 1n+i, ci, K.le.right(1n, i)))))

# before the first one that it has to do
def before(j: Nat, +es: Ones(), +i: Nat, +ri: U32, +c: Nat, +ba: U32, +v: Mm.Buffers, +hp: Nat, +l: Gc.Le(Nat.add(i, j), 8n), +ix: Gc.Le(Nat.add(i, j), U32.to_nat(ri)), h: Rs.Found(es, Gr.U(Nat.add(i, j)), ri, Gr.U(c), ba, Nil{}, v, hp)) ->
  Rs.Found(Both(Blanks(j), es), Gr.U(i), ri, Gr.U(c), ba, Nil{}, v, hp):
  match j:
    case 0n:
      (%K.add.zero(i) : Rs.Found(es, Gr.U(_), ri, Gr.U(c), ba, Nil{}, v, hp); h)
    case 1n+(+p):
      ((range.low(i, ri, c, index(i, up.some(i, p, 8n, l)), up.some(i, p, U32.to_nat(ri), ix)), Unit{}),
        (%Equal.sym(U32, U32.inc(Gr.U(i)), Gr.U(1n+i), Sf.next(i)) : Rs.Found(Both(Blanks(p), es), _, ri, Gr.U(c), ba, Nil{}, v, hp);
          before(p, es, 1n+i, ri, c, ba, v, hp, up.next(i, p, 8n, l), up.next(i, p, U32.to_nat(ri), ix), (%K.add.succ(i, p) : Rs.Found(es, Gr.U(_), ri, Gr.U(c), ba, Nil{}, v, hp); h))))

def points.none(r: Nat, +es: Ones(), +n: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m: H.Mem(), h: Ra.Pointers(es, n, ms, Nat.add(r, b), m)) -> Ra.Pointers(Both(Blanks(r), es), n, ms, b, m):
  match r:
    case 0n:
      h
    case 1n+(+p):
      (Unit{}, points.none(p, es, n, ms, 1n+b, m, (%Equal.sym(Nat, Nat.add(p, 1n+b), 1n+Nat.add(p, b), K.add.succ(p, b)) : Ra.Pointers(es, n, ms, _, m); h)))

def quiet(r: Nat) -> Pa.Quiet(Blanks(r)):
  match r:
    case 0n:
      Unit{}
    case 1n+(+p):
      quiet(p)

# What does not change
# --------------------

# the buffers v with the memory m, and the space of the lane. u: before it counted its entries
type At is Data:
  At{n: Lr.Nums, y: Rt.Layout, st: Fq.Bs(), ps: Fq.Pts(), v: Mm.Buffers, u: Mm.Buffers, m: H.Mem(), q: Nat, start: Nat, lim: Nat, bb: Nat, old: Nat, hp: Nat, lr: Nat, fr: Nt.Wd, to: Nt.Wd, tp: Nat, full: Nat, en: Nat, next: Nt.Wd, new: H.Spots(), olds: H.Spots(), shown: H.Spots()}

def Base(+bb: Nat) -> Nat:
  Nat.add(960n, bb)

def At.fine(z: At) -> Data:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      +s = {S.Space{start, lim, Base(bb), old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}} : S.Space}
      Gc.And(Gc.And(Fi.Named(st, ps), Gc.And(Wa.Fits16(q), Gc.And(Wa.Pages(v, q), Gc.And(Lw.Words(m, n, Pr.Marks(y, st, ps), v, 1, 0n), Gc.And(Gc.Le(hp, Q.times2(13n, q)), Mo2.Moved(u, v, bb)))))),
        Gc.And(Gc.And(Gc.Le(Base(bb), hp), Gc.And({Rt.Layout.spare(y) == 64n : Nat}, Gc.And(Gc.Le(hp, lr), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old)))), Gc.And(Ap.Apart(shown, S.Space.spans(y, s)), S.Space.fit(y, s))))

def At.u(z: At) -> Mm.Buffers:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      u

def At.n(z: At) -> Lr.Nums:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      n

def At.ms(z: At) -> Lw.Marks():
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      Pr.Marks(y, st, ps)

def At.m(z: At) -> H.Mem():
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      m

def At.hp(z: At) -> Nat:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      hp

def At.bb(z: At) -> Nat:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      bb

def At.pb(z: At) -> S.Blocks():
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      Fq.Whole(st, ps)

# the word b holds the frames fs
def At.holds(z: At, +fs: S.Frames(), +b: Nat) -> Data:
  match z:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown}:
      S.Holds(m, S.Lay{new, olds}, shown, Re.Frames.tree(fs), Nt.Mem.get(m, b))

def Ba(+bb: Nat) -> U32:
  S.Bytes(Base(bb))

# the word of the watched frame i
def B(+i: Nat, +bb: Nat) -> Nat:
  Nat.add(i, My.First(Base(bb)))

def root(+i: Nat, +bb: Nat, +f: {N.fits(Nu.n32(), Nat.mul(8n, Base(bb))) == True{} : Bool}) -> {Rc.Root(Ba(bb), Gr.U(i)) == Gr.U(Nat.double(B(i, bb))) : U32}:
  %Equal.sym(U32, O.Right(S.Bytes(Base(bb)), 2n), Gr.U(Nat.double(Base(bb))), Rs.right(Base(bb), f)) : {U32.sub(U32.add(_, O.Left(Gr.U(i), 1n)), 1918) == Gr.U(Nat.double(B(i, bb))) : U32}
  %Equal.sym(U32, O.Left(Gr.U(i), 1n), Gr.U(Nat.double(i)), Fn.left(1n, i)) : {U32.sub(U32.add(Gr.U(Nat.double(Base(bb))), _), 1918) == Gr.U(Nat.double(B(i, bb))) : U32}
  Gr.eq([bb, i], [], Gr.G.s{Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.d{Li.E.v{1n}}}}, Gr.G.k{1918}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{0n}}}}}, {==})

def before.hp(+i: Nat, +bb: Nat, +hp: Nat, +l: Gc.Le(1n+i, 8n), +h: Gc.Le(Base(bb), hp)) -> Gc.Le(1n+B(i, bb), hp):
  Li.le([i, bb, hp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{960n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{0n}}}}, Li.E.v{2n}, (l, (h, Unit{})), {==})

def above(+i: Nat, +bb: Nat) -> Gc.Le(1n+bb, B(i, bb)):
  Li.le([i, bb], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{0n}}}, Unit{}, {==})

def under(+i: Nat, +bb: Nat, +l: Gc.Le(1n+i, 8n)) -> Gc.Le(1n+B(i, bb), Td2.Late(bb)):
  Li.le([i, bb], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{959n}, Li.E.v{1n}}, (l, Unit{}), {==})

# The new entry of the frame i
def One(+z: At, +i: Nat, +x: S.Noted) -> Data:
  Oe.One(At.pb(z), At.n(z), At.ms(z), At.u(z), At.m(z), B(i, At.bb(z)), At.hp(z), Gr.U(i), Ba(At.bb(z)), x)

def one(z: At, +i: Nat, +f: Fl.Frame, +fs: S.Frames(), +l: Gc.Le(1n+i, 8n), fi: At.fine(z), kn: V.Known(At.pb(z), f), h: At.holds(z, Con{f, fs}, B(i, At.bb(z)))) -> One(z, i, S.Noted{f, fs}):
  match z fi:
    case At{+n, +y, +st, +ps, +v, +u, +m, +q, +start, +lim, +bb, +old, +hp, +lr, +fr, +to, +tp, +full, +en, +next, +new, +olds, +shown} Tuple{Tuple{+nd, Tuple{+fq, Tuple{+pg, Tuple{+wm, Tuple{+hq, +mv}}}}}, Tuple{Tuple{+bh, Tuple{+sp, Tuple{+ti, +od}}}, Tuple{+ap, +fit}}}:
      +f3 = Oe.fits3(Base(bb), q, fq, K.le.trans(Base(bb), hp, Q.times2(13n, q), bh, hq))
      Oe.one(n, y, st, ps, v, m, B(i, bb), Gr.U(i), Ba(bb), f, fs, q, start, lim, Base(bb), old, hp, lr, fr, to, tp, full, en, next, new, olds, shown, nd, u, bb, mv, above(i, bb), under(i, bb, l), K.le.trans(Base(bb), hp, Q.times2(13n, q), bh, hq), fq, pg, wm, hq, root(i, bb, (%Rs.eight(Base(bb)) : {N.fits(Nu.n32(), _) == True{} : Bool}; f3)), before.hp(i, bb, hp, l, bh),
        sp, K.le.trans(4n, Base(bb), hp, K.le.of_zero(Nat.add(956n, bb)), bh), ti, od, ap, fit, kn, h)

# The split
# ---------

def News.fine(xs: Rl.News(), +pb: S.Blocks()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Oe.New.fine(x, pb), News.fine(rest, pb))

def Keep(+r: Nat, zs: Noteds()) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{_, _}:
      {r == 0n : Nat}

def Is(+z: At, +zl: Noteds(), +k: Nat, +i: Nat, +x: Nat, +c: Nat, +xs: Rl.News(), +zs: Noteds(), +r: Nat) -> Data:
  Gc.And(Gc.And({Ta.All(xs, zs) == zl : Noteds()}, Gc.And({Nat.add(Rl.Count(Rl.Ones(xs)), r) == k : Nat}, Keep(r, zs))),
    Gc.And(Rs.Found(Both(Rl.Ones(xs), Blanks(r)), Gr.U(i), Gr.U(x), Gr.U(c), Ba(At.bb(z)), Nil{}, At.u(z), At.hp(z)),
      Gc.And(Ra.Pointers(Both(Rl.Ones(xs), Blanks(r)), At.n(z), At.ms(z), B(i, At.bb(z)), At.m(z)), News.fine(xs, At.pb(z)))))

def Split(+z: At, +zl: Noteds(), +k: Nat, +i: Nat, +x: Nat, +c: Nat) -> Data:
  Hp.Ex(Rl.News(), xs => Hp.Ex(Noteds(), zs => Hp.Ex(Nat, r => Is(z, zl, k, i, x, c, xs, zs, r))))

# the lane holds each noted frame, and the program has its block
def Held(zl: Noteds(), +z: At, +b: Nat) -> Data:
  match zl:
    case Nil{}:
      Unit
    case Con{S.Noted{+f, +fs}, rest}:
      Gc.And(Gc.And(V.Known(At.pb(z), f), At.holds(z, Con{f, fs}, b)), Held(rest, z, 1n+b))

def is.r(x: Rl.New) -> {True{} == Rs.One.r(Rl.New.one(x)) : Bool}:
  match x:
    case Rl.New.offer{_, _, _, _, _, _, _}:
      {==}
    case Rl.New.closed{_, _, _, _, _, _, _}:
      {==}

def con(+z: At, +w: S.Noted, +rest: Noteds(), +p: Nat, +i: Nat, +x: Nat, +c: Nat, +l: Gc.Le(1n+i, 8n), +sc: Small(c), +sx: Small(x), +xi: Gc.Le(x, i), +ic: Gc.Le(1n+i, c), a: One(z, i, w), h: Split(z, rest, p, 1n+i, x, c)) -> Split(z, Con{w, rest}, 1n+p, i, x, c):
  (+e, (+e1, (+e2, (+e3, +e4)))) = a
  (+xs, (+zs, (+r, ((+h1, (+h2, +h3)), (+h4, (+h5, +h6)))))) = h
  (Con{e, xs}, (zs, (r, (((%e1 : {Ta.All(Con{e, xs}, zs) == Con{_, rest} : Noteds()}; Equal.cong(Noteds(), Noteds(), u => Con{Ta.Of(e), u}, Ta.All(xs, zs), rest, h1)), (Equal.cong(Nat, Nat, u => 1n+u, Nat.add(Rl.Count(Rl.Ones(xs)), r), p, h2), h3)),
    (((Equal.trans(Bool, Rc.Range(Gr.U(i), Gr.U(x), Gr.U(c)), True{}, Rs.One.r(Rl.New.one(e)), range.in(i, x, c, index(i, l), sx, sc, xi, ic), is.r(e)), e2),
      (%Equal.sym(U32, U32.inc(Gr.U(i)), Gr.U(1n+i), Sf.next(i)) : Rs.Found(Both(Rl.Ones(xs), Blanks(r)), _, Gr.U(x), Gr.U(c), Ba(At.bb(z)), Nil{}, At.u(z), At.hp(z)); h4)), ((e3, h5), (e4, h6)))))))

def blanks.points(r: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m: H.Mem()) -> Ra.Pointers(Blanks(r), n, ms, b, m):
  match r:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Unit{}, blanks.points(p, n, ms, 1n+b, m))

# LEMMA
def split(zl: Noteds(), k: Nat, +z: At, +i: Nat, +x: Nat, +c: Nat, +ik: {Nat.add(i, k) == 8n : Nat}, +ic: {Nat.add(i, List.length(&2, S.Noted, zl)) == c : Nat}, +sc: Small(c), +sx: Small(x), +xi: Gc.Alt(Gc.Le(x, i), {k == 0n : Nat}), +fi: At.fine(z), h: Held(zl, z, B(i, At.bb(z)))) -> Split(z, zl, k, i, x, c):
  match zl k xi h:
    case Nil{} +k0 _ _:
      (Nil{}, (Nil{}, (k0, (({==}, ({==}, Unit{})), (behind(k0, i, Gr.U(x), c, Ba(At.bb(z)), At.u(z), At.hp(z), sc, le.eq(Nat.add(i, k0), 8n, ik), le.eq(c, i, Equal.trans(Nat, c, Nat.add(i, 0n), i, Equal.sym(Nat, Nat.add(i, 0n), c, ic), K.add.zero(i)))), (blanks.points(k0, At.n(z), At.ms(z), B(i, At.bb(z)), At.m(z)), Unit{}))))))
    case Con{+w, +rest} 0n _ _:
      (Nil{}, (Con{w, rest}, (0n, (({==}, ({==}, {==})), (Unit{}, (Unit{}, Unit{}))))))
    case Con{+w, +rest} 1n+(+p) Inr{e} _:
      K.zero.succ(Split(z, Con{w, rest}, 1n+p, i, x, c), p, Equal.sym(Nat, 1n+p, 0n, e))
    case Con{S.Noted{+f, +fs}, +rest} 1n+(+p) Inl{+l} Tuple{Tuple{kn, hh}, t}:
      +i8 = up.some(i, p, 8n, le.eq(Nat.add(i, 1n+p), 8n, ik))
      con(z, S.Noted{f, fs}, rest, p, i, x, c, i8, sc, sx, l, up.some(i, List.length(&2, S.Noted, rest), c, le.eq(Nat.add(i, 1n+List.length(&2, S.Noted, rest)), c, ic)), one(z, i, f, fs, i8, fi, kn, hh),
        split(rest, p, z, 1n+i, x, c, (%K.add.succ(i, p) : {_ == 8n : Nat}; ik), (%K.add.succ(i, List.length(&2, S.Noted, rest)) : {_ == c : Nat}; ic), sc, sx, Inl{K.le.trans(x, i, 1n+i, l, K.le.right(1n, i))}, fi, t))
