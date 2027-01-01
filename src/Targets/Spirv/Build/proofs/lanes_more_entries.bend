# The eight entries of a lane that shows
# ======================================
#
# entries: a lane with k entries, own work and offers, and with the noted frames nt looks at eight of them. ps: those that it has; xs: the noted ones that get a record; qs: the rest. zs stay noted.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_memory.bend as My
import ./lanes_shows_pads.bend as Pa
import ./lanes_more_news.bend as Ne

# ri: what the lane knows of its offers
def Ripe(+ri: U32, +k: Nat, +n: Nat) -> Data:
  Gc.Alt({ri == Gr.U(k) : U32}, Gc.And(Gc.Le(k, U32.to_nat(ri)), Gc.Alt({n == 0n : Nat}, {k == 8n : Nat})))

def Is(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +ri: U32, +c: Nat, +xs: Rl.News(), +zs: Ne.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones()) -> Data:
  Gc.And(Gc.And({Ta.All(xs, zs) == nt : Ne.Noteds()}, Gc.And(Gc.And(Pa.Quiet(ps), Pa.Quiet(qs)), {k == Pa.Up(ps, 0n) : Nat})),
    Gc.And(Gc.And({Nat.is_eq(List.length(&2, Rs.One, My.Es(ps, xs, qs)), 8n) == True{} : Bool}, Gc.And(Gc.Le(Nat.add(k, Rl.Count(Rl.Ones(xs))), 8n), Ta.Full(Nat.add(k, Rl.Count(Rl.Ones(xs))), zs))),
      Gc.And(Rs.Found(My.Es(ps, xs, qs), 0, ri, Gr.U(c), Ne.Ba(Ne.At.bb(z)), Nil{}, Ne.At.u(z), Ne.At.hp(z)), Gc.And(Ra.Pointers(My.Es(ps, xs, qs), Ne.At.n(z), Ne.At.ms(z), My.First(Ne.Base(Ne.At.bb(z))), Ne.At.m(z)), Ne.News.fine(xs, Ne.At.pb(z))))))

def Entries(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +ri: U32, +c: Nat) -> Data:
  Hp.Ex(Rl.News(), xs => Hp.Ex(Ne.Noteds(), zs => Hp.Ex(Rs.Ones(), ps => Hp.Ex(Rs.Ones(), qs => Is(z, k, nt, ri, c, xs, zs, ps, qs)))))

def next(+a: Nat, +b: Nat, h: Hp.Ex(Nat, d => {Nat.add(a, d) == b : Nat})) -> Hp.Ex(Nat, d => {Nat.add(1n+a, d) == 1n+b : Nat}):
  (+d, +e) = h
  (d, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, d), b, e))

def gap(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Hp.Ex(Nat, d => {Nat.add(a, d) == b : Nat}):
  match a b:
    case 0n +b0:
      (b0, {==})
    case 1n+(+a0) 0n:
      K.ff(Hp.Ex(Nat, d => {Nat.add(1n+a0, d) == 0n : Nat}), h)
    case 1n+(+a0) 1n+(+b0):
      next(a0, b0, gap(a0, b0, h))

def up(r: Nat, +i: Nat) -> {Pa.Up(Ne.Blanks(r), i) == Nat.add(r, i) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Pa.Up(Ne.Blanks(p), 1n+i), Nat.add(p, 1n+i), 1n+Nat.add(p, i), up(p, 1n+i), K.add.succ(p, i))

def Len(+es: Rs.Ones()) -> Nat:
  List.length(&2, Rs.One, es)

def len.blank(r: Nat) -> {Len(Ne.Blanks(r)) == r : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Len(Ne.Blanks(p)), p, len.blank(p))

def len.both(es: Rs.Ones(), +r: Nat) -> {Len(Ne.Both(es, Ne.Blanks(r))) == Nat.add(Rl.Count(es), r) : Nat}:
  match es:
    case Nil{}:
      len.blank(r)
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Len(Ne.Both(rest, Ne.Blanks(r))), Nat.add(Rl.Count(rest), r), len.both(rest, r))

def len.pad(k: Nat, +es: Rs.Ones()) -> {Len(Ne.Both(Ne.Blanks(k), es)) == Nat.add(k, Len(es)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Len(Ne.Both(Ne.Blanks(p), es)), Nat.add(p, Len(es)), len.pad(p, es))

def eight(+k: Nat, +es: Rs.Ones(), +r: Nat, +d: Nat, +e: {Nat.add(Rl.Count(es), r) == d : Nat}, +f: {Nat.add(k, d) == 8n : Nat}) -> {Nat.is_eq(Len(Ne.Both(Ne.Blanks(k), Ne.Both(es, Ne.Blanks(r)))), 8n) == True{} : Bool}:
  %Equal.sym(Nat, Len(Ne.Both(Ne.Blanks(k), Ne.Both(es, Ne.Blanks(r)))), 8n, Equal.trans(Nat, Len(Ne.Both(Ne.Blanks(k), Ne.Both(es, Ne.Blanks(r)))), Nat.add(k, Len(Ne.Both(es, Ne.Blanks(r)))), 8n, len.pad(k, Ne.Both(es, Ne.Blanks(r))),
    Equal.trans(Nat, Nat.add(k, Len(Ne.Both(es, Ne.Blanks(r)))), Nat.add(k, d), 8n, Equal.cong(Nat, Nat, x => Nat.add(k, x), Len(Ne.Both(es, Ne.Blanks(r))), d, Equal.trans(Nat, Len(Ne.Both(es, Ne.Blanks(r))), Nat.add(Rl.Count(es), r), d, len.both(es, r), e)), f))) : {Nat.is_eq(_, 8n) == True{} : Bool}
  {==}

def most(+k: Nat, +c: Nat, +r: Nat, +d: Nat, +e: {Nat.add(c, r) == d : Nat}, +f: {Nat.add(k, d) == 8n : Nat}) -> Gc.Le(Nat.add(k, c), 8n):
  %f : Gc.Le(Nat.add(k, c), _)
  %e : Gc.Le(Nat.add(k, c), Nat.add(k, _))
  Li.le([k, c, r], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==})

def full(zs: Ne.Noteds(), +k: Nat, +c: Nat, +r: Nat, +d: Nat, +e: {Nat.add(c, r) == d : Nat}, +f: {Nat.add(k, d) == 8n : Nat}, g: Ne.Keep(r, zs)) -> Ta.Full(Nat.add(k, c), zs):
  match zs:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      Equal.trans(Nat, Nat.add(k, c), Nat.add(k, d), 8n, Equal.cong(Nat, Nat, x => Nat.add(k, x), c, d, Equal.trans(Nat, c, Nat.add(c, r), d, Equal.trans(Nat, c, Nat.add(c, 0n), Nat.add(c, r), Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)), Equal.cong(Nat, Nat, x => Nat.add(c, x), 0n, r, Equal.sym(Nat, r, 0n, g))), e)), f)

def ups(+k: Nat) -> {k == Pa.Up(Ne.Blanks(k), 0n) : Nat}:
  Equal.sym(Nat, Pa.Up(Ne.Blanks(k), 0n), k, Equal.trans(Nat, Pa.Up(Ne.Blanks(k), 0n), Nat.add(k, 0n), k, up(k, 0n), K.add.zero(k)))

def to.nat(+k: Nat, +l: Gc.Le(k, 8n)) -> Gc.Le(k, U32.to_nat(Gr.U(k))):
  %Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, N.fits.eq(Nu.n32(), k, N.fits.le(Nu.n32(), k, 8n, l, {==}))) : Gc.Le(k, _)
  K.le.refl(k)

def some.of(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +c: Nat, +d: Nat, +f: {Nat.add(k, d) == 8n : Nat}, +l8: Gc.Le(k, 8n), h: Ne.Split(z, nt, d, k, k, c)) -> Entries(z, k, nt, Gr.U(k), c):
  (+xs, (+zs, (+r, ((+h1, (+h2, +h3)), (+h4, (+h5, +h6)))))) = h
  +ys = Ne.Both(Rl.Ones(xs), Ne.Blanks(r))
  +n = Rl.Count(Rl.Ones(xs))
  (xs, (zs, (Ne.Blanks(k), (Ne.Blanks(r), ((h1, ((Ne.quiet(k), Ne.quiet(r)), ups(k))), ((eight(k, Rl.Ones(xs), r, d, h2, f), (most(k, n, r, d, h2, f), full(zs, k, n, r, d, h2, f, h3))),
    (Ne.before(k, ys, 0n, Gr.U(k), c, Ne.Ba(Ne.At.bb(z)), Ne.At.u(z), Ne.At.hp(z), l8, to.nat(k, l8), h4), (Ne.points.none(k, ys, Ne.At.n(z), Ne.At.ms(z), My.First(Ne.Base(Ne.At.bb(z))), Ne.At.m(z), h5), h6))))))))

def over(+p: Nat, +k: Nat, +e: {k == 8n : Nat}, +f: {Nat.add(k, 1n+p) == 8n : Nat}) -> {False{} == True{} : Bool}:
  +g = {(%e : {Nat.add(_, 1n+p) == 8n : Nat}; f) : {Nat.add(8n, 1n+p) == 8n : Nat}}
  Equal.cong(Nat, Bool, x => Nat.is_le(x, 8n), Nat.add(8n, 1n+p), 8n, g)

# no noted frame gets a record
def none.found(d: Nat, +z: Ne.At, +k: Nat, +n: Nat, +ri: U32, +c: Nat, +f: {Nat.add(k, d) == 8n : Nat}, +ec: {Nat.add(k, n) == c : Nat}, +sc: Ne.Small(c), o: Gc.Alt({n == 0n : Nat}, {k == 8n : Nat})) -> Rs.Found(Ne.Blanks(d), Gr.U(k), ri, Gr.U(c), Ne.Ba(Ne.At.bb(z)), Nil{}, Ne.At.u(z), Ne.At.hp(z)):
  match d o:
    case 0n _:
      Unit{}
    case 1n+(+p) Inr{+e}:
      K.ff(Rs.Found(Ne.Blanks(1n+p), Gr.U(k), ri, Gr.U(c), Ne.Ba(Ne.At.bb(z)), Nil{}, Ne.At.u(z), Ne.At.hp(z)), over(p, k, e, f))
    case 1n+(+p) Inl{+e}:
      Ne.behind(1n+p, k, ri, c, Ne.Ba(Ne.At.bb(z)), Ne.At.u(z), Ne.At.hp(z), sc, Ne.le.eq(Nat.add(k, 1n+p), 8n, f), Ne.le.eq(c, k, Equal.trans(Nat, c, Nat.add(k, n), k, Equal.sym(Nat, Nat.add(k, n), c, ec), (%Equal.sym(Nat, n, 0n, e) : {Nat.add(k, _) == k : Nat}; K.add.zero(k)))))

def nt.full(zs: Ne.Noteds(), +k: Nat, o: Gc.Alt({List.length(&2, S.Noted, zs) == 0n : Nat}, {k == 8n : Nat})) -> Ta.Full(Nat.add(k, 0n), zs):
  match zs o:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Inl{+e}:
      K.zero.succ({Nat.add(k, 0n) == 8n : Nat}, List.length(&2, S.Noted, rest), Equal.sym(Nat, 1n+List.length(&2, S.Noted, rest), 0n, e))
    case Con{_, _} Inr{+e}:
      Equal.trans(Nat, Nat.add(k, 0n), k, 8n, K.add.zero(k), e)

def none.of(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +ri: U32, +c: Nat, +d: Nat, +f: {Nat.add(k, d) == 8n : Nat}, +ec: {Nat.add(k, List.length(&2, S.Noted, nt)) == c : Nat}, +sc: Ne.Small(c), +l8: Gc.Le(k, 8n), +l: Gc.Le(k, U32.to_nat(ri)), +o: Gc.Alt({List.length(&2, S.Noted, nt) == 0n : Nat}, {k == 8n : Nat})) -> Entries(z, k, nt, ri, c):
  (Nil{}, (nt, (Ne.Blanks(k), (Ne.Blanks(d), (({==}, ((Ne.quiet(k), Ne.quiet(d)), ups(k))), ((eight(k, Nil{}, d, d, {==}, f), ((%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(_, 8n); l8), nt.full(nt, k, o))),
    (Ne.before(k, Ne.Blanks(d), 0n, ri, c, Ne.Ba(Ne.At.bb(z)), Ne.At.u(z), Ne.At.hp(z), l8, l, none.found(d, z, k, List.length(&2, S.Noted, nt), ri, c, f, ec, sc, o)), (Ne.points.none(k, Ne.Blanks(d), Ne.At.n(z), Ne.At.ms(z), My.First(Ne.Base(Ne.At.bb(z))), Ne.At.m(z), Ne.blanks.points(d, Ne.At.n(z), Ne.At.ms(z), Nat.add(k, My.First(Ne.Base(Ne.At.bb(z)))), Ne.At.m(z))), Unit{}))))))))

def entries.of(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +ri: U32, +c: Nat, +l8: Gc.Le(k, 8n), +ec: {Nat.add(k, List.length(&2, S.Noted, nt)) == c : Nat}, +lc: Gc.Le(c, 24n), rp: Ripe(ri, k, List.length(&2, S.Noted, nt)), +fi: Ne.At.fine(z), h: Ne.Held(nt, z, Ne.B(k, Ne.At.bb(z))), g: Hp.Ex(Nat, d => {Nat.add(k, d) == 8n : Nat})) -> Entries(z, k, nt, ri, c):
  match rp g:
    case Inl{+e} Tuple{+d, +f}:
      %Equal.sym(U32, ri, Gr.U(k), e) : Entries(z, k, nt, _, c)
      some.of(z, k, nt, c, d, f, l8, Ne.split(nt, d, z, k, k, c, f, ec, Ne.small(c, 24n, lc, {==}), Ne.small(k, 8n, l8, {==}), Inl{K.le.refl(k)}, fi, h))
    case Inr{Tuple{+l, +o}} Tuple{+d, +f}:
      none.of(z, k, nt, ri, c, d, f, ec, Ne.small(c, 24n, lc, {==}), l8, l, o)

# LEMMA
def entries(+z: Ne.At, +k: Nat, +nt: Ne.Noteds(), +ri: U32, +c: Nat, +l8: Gc.Le(k, 8n), +ec: {Nat.add(k, List.length(&2, S.Noted, nt)) == c : Nat}, +lc: Gc.Le(c, 24n), rp: Ripe(ri, k, List.length(&2, S.Noted, nt)), +fi: Ne.At.fine(z), h: Ne.Held(nt, z, Ne.B(k, Ne.At.bb(z)))) -> Entries(z, k, nt, ri, c):
  entries.of(z, k, nt, ri, c, l8, ec, lc, rp, fi, h, gap(k, 8n, l8))
