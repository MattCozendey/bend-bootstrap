# The functions of a program are fine
# ===================================
#
# Each one has as many words as it says, at least one word, and few pieces. The order does not matter.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Build/impl.bend as C
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocation.bend as Re
import ./cache_homes.bend as Ch
import ./first_fits.bend as Ff
import ./first_link.bend as Fl
import ./first_moved.bend as M
import ./fit_sizes.bend as Z
import ./fun_edits.bend as Fe
import ./fun_steps.bend as Fu
import ./made_real.bend as Mr
import ./made_short.bend as Ms
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./stand_go.bend as Sg
import ./stand_run.bend as Sr
import ./stand_size.bend as Sz

def Fs() -> Data:
  Od.Fns()

def One(+b: Cd.Body) -> Data:
  K.P2(K.P2(M.Sized([b]), Z.Le(1n, Z.Body.len(b))), Ms.Few(b))

def Fine(bs: Fs()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(One(b), Fine(rest))

def fine.of(bs: Fs(), a: Mr.Real(bs), b: Ms.Short(bs)) -> Fine(bs):
  match bs a b:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} Tuple{p, more} Tuple{q, others}:
      ((p, q), fine.of(rest, more, others))

def fine.real(bs: Fs(), h: Fine(bs)) -> Mr.Real(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{p, _}, more}:
      (p, fine.real(rest, more))

def fine.short(bs: Fs(), h: Fine(bs)) -> Ms.Short(bs):
  match bs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{_, q}, more}:
      (q, fine.short(rest, more))

def fine.cat(xs: Fs(), +ys: Fs(), a: Fine(xs), b: Fine(ys)) -> Fine(Od.Cat(xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{p, more}:
      (p, fine.cat(rest, ys, more, b))

def fine.r(xs: Fs(), +ys: Fs(), h: Fine(Od.Cat(xs, ys))) -> Fine(ys):
  match xs h:
    case Nil{} g:
      g
    case Con{+x, +rest} Tuple{_, more}:
      fine.r(rest, ys, more)

def fine.keep(+b: Cd.Body, +x: Fs(), +y: Fs(), h: Fine(Con{b, x}), g: Fine(x) -> Fine(y)) -> Fine(Con{b, y}):
  match h:
    case Tuple{p, more}:
      (p, g(more))

def fine.swap(+a: Cd.Body, +b: Cd.Body, +r: Fs(), h: Fine(Con{a, Con{b, r}})) -> Fine(Con{b, Con{a, r}}):
  match h:
    case Tuple{p, Tuple{q, more}}:
      (q, (p, more))

def fine.order(-xs: Fs(), -ys: Fs(), h: Od.Ord(xs, ys), a: Fine(xs)) -> Fine(ys):
  match h:
    case Re.Order.same{e}:
      %e : Fine(_)
      a
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Fs(), ys, Con{b, y}, right) : Fine(_)
      fine.keep(b, x, y, (%left : Fine(_); a), c => fine.order(x, y, rest, c))
    case Re.Order.swap{+p, +q, +z, left, right}:
      %Equal.sym(Fs(), ys, Con{q, Con{p, z}}, right) : Fine(_)
      fine.swap(p, q, z, (%left : Fine(_); a))
    case Re.Order.then{+mid, first, last}:
      fine.order(mid, ys, last, fine.order(xs, mid, first, a))

# The same for what a turn asks
# -----------------------------

def oks.keep(+z: Bool, +b: Cd.Body, +x: Fs(), +y: Fs(), h: Fe.Oks(z, Con{b, x}), g: Fe.Oks(z, x) -> Fe.Oks(z, y)) -> Fe.Oks(z, Con{b, y}):
  match h:
    case Tuple{p, more}:
      (p, g(more))

def oks.swap(+z: Bool, +a: Cd.Body, +b: Cd.Body, +r: Fs(), h: Fe.Oks(z, Con{a, Con{b, r}})) -> Fe.Oks(z, Con{b, Con{a, r}}):
  match h:
    case Tuple{p, Tuple{q, more}}:
      (q, (p, more))

def oks.order(+z: Bool, -xs: Fs(), -ys: Fs(), h: Od.Ord(xs, ys), a: Fe.Oks(z, xs)) -> Fe.Oks(z, ys):
  match h:
    case Re.Order.same{e}:
      %e : Fe.Oks(z, _)
      a
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Fs(), ys, Con{b, y}, right) : Fe.Oks(z, _)
      oks.keep(z, b, x, y, (%left : Fe.Oks(z, _); a), c => oks.order(z, x, y, rest, c))
    case Re.Order.swap{+p, +q, +r, left, right}:
      %Equal.sym(Fs(), ys, Con{q, Con{p, r}}, right) : Fe.Oks(z, _)
      oks.swap(z, p, q, r, (%left : Fe.Oks(z, _); a))
    case Re.Order.then{+mid, first, last}:
      oks.order(z, mid, ys, last, oks.order(z, xs, mid, first, a))

def oks.l(+z: Bool, xs: Fs(), +ys: Fs(), h: Fe.Oks(z, Od.Cat(xs, ys))) -> Fe.Oks(z, xs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{p, more}:
      (p, oks.l(z, rest, ys, more))

def oks.r(+z: Bool, xs: Fs(), +ys: Fs(), h: Fe.Oks(z, Od.Cat(xs, ys))) -> Fe.Oks(z, ys):
  match xs h:
    case Nil{} g:
      g
    case Con{+x, +rest} Tuple{_, more}:
      oks.r(z, rest, ys, more)

# the new functions of the edits are there at the end
def oks.edits(+z: Bool, es: Fe.Es(), +lst: Ch.Reg(), h: Sg.Ends(es, lst), +a: Fe.Oks(z, Ch.Flat(lst))) -> Fe.EditsOk(z, es):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, +o, +p}, +rest} Tuple{+e, more}:
      (oks.l(z, Pk.Of(p), Fe.Less(lst, i), oks.order(z, Ch.Flat(lst), Od.Cat(Pk.Of(p), Fe.Less(lst, i)), Fe.less.old(lst, i, p, e), a)), oks.edits(z, rest, lst, more, a))

# Programs
# --------

def EsFine(es: Fe.Es()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{_, _, p}, rest}:
      K.P2(Fine(Pk.Of(p)), EsFine(rest))

def makes.fine(es: Fe.Es(), m: Tu.Makes(~Fs(), ~C.Obj.of, es)) -> EsFine(es):
  match es m:
    case Nil{} _:
      Unit{}
    case Con{Be.Edit{+i, _, +p}, +rest} Tuple{+a, more}:
      (fine.of(Pk.Of(p), Ms.may.real(p, i, a), Ms.may.short(p, i, a)), makes.fine(rest, more))

def put.fine(p: Maybe<&2, Fs()>, +g: Ch.Reg(), +h: Nt.Home, a: Fine(Pk.Of(p)), b: Fine(Ch.Flat(g))) -> Fine(Ch.Flat(G.Reg.put(Fs(), g, h, p))):
  match p:
    case None{}:
      fine.r(Pk.Of(G.Get(Fs(), g, h)), Ch.Flat(G.Reg.put(Fs(), g, h, None{})), fine.order(Od.Cat(Nil{}, Ch.Flat(g)), Od.Cat(Pk.Of(G.Get(Fs(), g, h)), Ch.Flat(G.Reg.put(Fs(), g, h, None{}))),
        Od.sym(Od.Cat(Pk.Of(G.Get(Fs(), g, h)), Ch.Flat(G.Reg.put(Fs(), g, h, None{}))), Od.Cat(Nil{}, Ch.Flat(g)), Ch.put.flat(None{}, g, h)), b))
    case Some{+q}:
      +new = Ch.Flat(G.Reg.put(Fs(), g, h, Some{q}))
      +old = Pk.Of(G.Get(Fs(), g, h))
      fine.r(old, new, fine.order(Od.Cat(q, Ch.Flat(g)), Od.Cat(old, new), Od.sym(Od.Cat(old, new), Od.Cat(q, Ch.Flat(g)), Ch.put.flat(Some{q}, g, h)), fine.cat(q, Ch.Flat(g), a, b)))

# FACT: the edits keep the functions fine
def edits.fine(es: Fe.Es(), +g: Ch.Reg(), m: EsFine(es), b: Fine(Ch.Flat(g))) -> Fine(Ch.Flat(G.Reg.edits(Fs(), es, g))):
  match es m:
    case Nil{} _:
      b
    case Con{Be.Edit{+i, _, +p}, +rest} Tuple{a, more}:
      edits.fine(rest, G.Reg.put(Fs(), g, i, p), more, put.fine(p, g, i, a, b))

def boot.fine(+bs: Fs()) -> One(Fl.Boot(bs)):
  +o = Lk.Boot.out.of(Lk.Box.regs(Lk.Box{}), Lk.Frames.pages(Fl.Top(bs)))
  ((Ff.out.sized(o, Lk.Fn.boot(), 0n), Ff.out.full(o, Lk.Fn.boot(), 0n)), Ms.out.few(o, Lk.Fn.boot(), 0n))

def turn.is(-u: Unit) -> {Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n) == M.Turn() : Cd.Body}:
  {==}

def whole.fine(+bs: Fs(), h: Fine(bs)) -> Fine(Ff.Whole(bs)):
  (boot.fine(bs), (((Ff.out.sized(Lk.Turn.out(), Lk.Fn.turn(), 0n), Ff.out.full(Lk.Turn.out(), Lk.Fn.turn(), 0n)), (%turn.is(Unit{}) : Ms.Few(_); Ms.out.few(Lk.Turn.out(), Lk.Fn.turn(), 0n))), h))

# FACT: a program that fits has functions whose words 32 bits count
def fits.oks(+bs: Fs(), +h: Fine(bs), +most: U32, +e: {Ff.Asks(bs, most) == True{} : Bool}) -> Fe.Oks(True{}, Ff.Whole(bs)):
  +all = Ff.Whole(bs)
  +w = whole.fine(bs, h)
  +lab = Ff.LabelsFit(all)
  +few = Ff.Few(all, Ff.Lim())
  +le = K.and.r(lab, few, K.and.r(Ff.Free(bs), lab && few, K.and.r(Ff.Top.fits(bs, most), Ff.Free(bs) && (lab && few), e)))
  +sized = Mr.real.sized(all, fine.real(all, w))
  Sz.oks.slim(all, sized, Sz.exact(all, Ff.Lim(), sized, K.le.trans(Z.Lens(all), Nat.add(5n, Z.Lens(all)), Sz.Lim(), K.le.right(5n, Z.Lens(all)), le)), fine.short(all, w))

def free.oks(+bs: Fs(), +h: Fine(bs)) -> Fe.Oks(False{}, Ff.Whole(bs)):
  Sz.oks.free(Ff.Whole(bs), fine.real(Ff.Whole(bs), whole.fine(bs, h)))

# the parts of a program
def oks.start(+z: Bool, +g: Ch.Reg(), +rt: Fs(), +st: Fs(), h: Fe.Oks(z, Ff.Whole(Sr.Prog(g, rt, st)))) -> Fe.Oks(z, st):
  match h:
    case Tuple{_, Tuple{_, a}}:
      oks.r(z, rt, st, oks.r(z, Ch.Flat(g), Od.Cat(rt, st), a))

def oks.homes(+z: Bool, +g: Ch.Reg(), +rt: Fs(), +st: Fs(), h: Fe.Oks(z, Ff.Whole(Sr.Prog(g, rt, st)))) -> Fe.Oks(z, Ch.Flat(g)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      oks.l(z, Ch.Flat(g), Od.Cat(rt, st), a)

def oks.boot(+z: Bool, +bs: Fs(), h: Fe.Oks(z, Ff.Whole(bs))) -> Fu.Ok(z, Fl.Boot(bs)):
  match h:
    case Tuple{a, _}:
      a

def oks.tail(+z: Bool, +bs: Fs(), h: Fe.Oks(z, Ff.Whole(bs))) -> Fe.Oks(z, Fl.Tail(bs)):
  match h:
    case Tuple{_, a}:
      a
