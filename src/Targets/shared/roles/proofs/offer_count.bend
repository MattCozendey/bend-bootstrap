# roles: the count of an offer
# ============================
#
# The word of an offer has 24 bits for the number of the values of its frame (S.Entry.offer). The machine makes no larger frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ./block_spec.bend as S
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../cut.bend as Cu
import ./block_known.bend as Kn
import ../../../../Shared/proofs/u32.bend as U
import ./block_load.bend as Ld
import ../../../Wasm/Link/proofs/limit.bend as Lim

# the first word of a frame says that it has m words
def Few(+m: Nat) -> Data:
  Gc.And(Gc.Le(2n, m), Gc.Le(m, Nt.Cell.limit()))

def Head(+ws: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Gc.And({ws == Con{Nt.Wd.hdr{m, f}, rest} : List<&2, Nt.Wd>}, Few(m)))))

def head.of(ws: List<&2, Nt.Wd>, +n: Nat, h: {Nt.Cell.fits(Nt.Cell.frame{}, n, ws) == True{} : Bool}) -> Head(ws):
  match ws h:
    case Nil{} e: K.ff(Head(Nil{}), e)
    case Con{Nt.Wd.hdr{+m, +f}, +rest} +e:
      +mn = {K.eq.nat(m, n, K.and.l(Nat.is_eq(m, n), Nat.is_lt(1n, n), K.and.l(Nat.is_eq(m, n) && Nat.is_lt(1n, n), Nat.is_le(n, Nt.Cell.limit()), e))) : {m == n : Nat}}
      (m, (f, (rest, ({==}, (%Equal.sym(Nat, m, n, mn) : Few(_);
        (Ld.lt.le(1n, n, K.and.r(Nat.is_eq(m, n), Nat.is_lt(1n, n), K.and.l(Nat.is_eq(m, n) && Nat.is_lt(1n, n), Nat.is_le(n, Nt.Cell.limit()), e))), K.and.r(Nat.is_eq(m, n) && Nat.is_lt(1n, n), Nat.is_le(n, Nt.Cell.limit()), e)))))))
    case Con{Nt.Wd.ptr{+x0, +x1, +x2, +x3}, +rest} e: K.ff(Head(Con{Nt.Wd.ptr{x0, x1, x2, x3}, rest}), e)
    case Con{Nt.Wd.ctor{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.ctor{x0}, rest}), e)
    case Con{Nt.Wd.odd{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.odd{x0}, rest}), e)
    case Con{Nt.Wd.lab{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.lab{x0}, rest}), e)
    case Con{Nt.Wd.rfl{}, +rest} e: K.ff(Head(Con{Nt.Wd.rfl{}, rest}), e)
    case Con{Nt.Wd.opq{}, +rest} e: K.ff(Head(Con{Nt.Wd.opq{}, rest}), e)
    case Con{Nt.Wd.nil{}, +rest} e: K.ff(Head(Con{Nt.Wd.nil{}, rest}), e)
    case Con{Nt.Wd.nat{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.nat{x0}, rest}), e)
    case Con{Nt.Wd.word{+x0, +x1}, +rest} e: K.ff(Head(Con{Nt.Wd.word{x0, x1}, rest}), e)
    case Con{Nt.Wd.u32{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.u32{x0}, rest}), e)
    case Con{Nt.Wd.fun{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.fun{x0}, rest}), e)
    case Con{Nt.Wd.exp{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.exp{x0}, rest}), e)
    case Con{Nt.Wd.none{}, +rest} e: K.ff(Head(Con{Nt.Wd.none{}, rest}), e)
    case Con{Nt.Wd.fwd{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.fwd{x0}, rest}), e)
    case Con{Nt.Wd.adr{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.adr{x0}, rest}), e)
    case Con{Nt.Wd.num{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.num{x0}, rest}), e)
    case Con{Nt.Wd.arr{+x0, +x1, +x2, +x3}, +rest} e: K.ff(Head(Con{Nt.Wd.arr{x0, x1, x2, x3}, rest}), e)
    case Con{Nt.Wd.flat{+x0, +x1}, +rest} e: K.ff(Head(Con{Nt.Wd.flat{x0, x1}, rest}), e)
    case Con{Nt.Wd.slot{+x0, +x1}, +rest} e: K.ff(Head(Con{Nt.Wd.slot{x0, x1}, rest}), e)
    case Con{Nt.Wd.raw{+x0}, +rest} e: K.ff(Head(Con{Nt.Wd.raw{x0}, rest}), e)

def Is.made(m: Nt.Made) -> Bool:
  match m:
    case Nt.Made{_, _}: True{}
    case Nt.Made.wrong{}: False{}

def made.if(ok: Bool, -t: Nt.Cell, -ws: List<&2, Nt.Wd>, -h: Nat, -m: List<&2, Nt.Wd>, -gs: List<&2, Nt.Wd>, -pages: Nat, -max: Nat, -oks: List<&2, Bool>, e: {Is.made(Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks)) == True{} : Bool}) -> {ok == True{} : Bool}:
  match ok e:
    case True{} _: {==}
    case False{} e1: e1

# FACT: each frame that the machine makes has 262,143 words at most
def made(s: Nt.State, +ws: List<&2, Nt.Wd>, h: {Is.made(Nt.State.cell(s, Nt.Cell.frame{}, ws)) == True{} : Bool}) -> Head(ws):
  match s h:
    case Nt.State{+m, Con{Nt.Wd.adr{+a}, +gs}, +pages, +max, +oks} e:
      +n = List.length(&2, Nt.Wd, ws)
      head.of(ws, n, K.and.r(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())), Nt.Cell.fits(Nt.Cell.frame{}, n, ws),
        made.if(Nat.is_lt(Nt.Flat.at(), a) && Nat.is_le(Nat.add(n, a), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(Nt.Cell.frame{}, n, ws), Nt.Cell.frame{}, ws, a, m, gs, pages, max, oks, e)))
    case Nt.State{_, Nil{}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.ptr{_, _, _, _}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.ctor{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.odd{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.lab{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.rfl{}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.opq{}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.nil{}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.nat{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.word{_, _}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.u32{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.fun{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.exp{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.none{}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.fwd{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.num{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.arr{_, _, _, _}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.flat{_, _}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.slot{_, _}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.raw{_}, _}, _, _, _} e: K.ff(Head(ws), e)
    case Nt.State{_, Con{Nt.Wd.hdr{_, _}, _}, _, _, _} e: K.ff(Head(ws), e)

# for any number x, so that a checker does not count to the limit
def fits.short(+x: Nat, h: {N.fits(Nu.n18(), x) == True{} : Bool}) -> {N.fits(24n, x) == True{} : Bool}:
  N.fits.more(Nu.n18(), 6n, x, h)

def fits.whole(+x: Nat, h: {N.fits(Nu.n18(), x) == True{} : Bool}) -> {N.fits(Nu.n32(), x) == True{} : Bool}:
  N.fits.more(Nu.n18(), 14n, x, h)

def limit.fits() -> {N.fits(24n, Nt.Cell.limit()) == True{} : Bool}:
  fits.short(Nt.Cell.limit(), Lim.limit.cell())

def limit.more() -> {N.fits(Nu.n32(), Nt.Cell.limit()) == True{} : Bool}:
  fits.whole(Nt.Cell.limit(), Lim.limit.cell())

# FACT: then the count of its values has 24 bits
def Counted(+m: Nat) -> Data:
  Hp.Ex(Word(24n), c => {Word.to_nat(24n, c) == Nat.sub(m, 2n) : Nat})

def counted(+m: Nat, h: Few(m)) -> Counted(m):
  (_, +le) = h
  +k = Nat.sub(m, 2n)
  (N.from(24n, k), N.fits.eq(24n, k, N.fits.le(24n, k, Nt.Cell.limit(), K.le.trans(k, m, Nt.Cell.limit(), K.sub.le(m, 2n), le), limit.fits())))

# the words of the code: how many values the frame has, and the flag of the entry
def Size(+w: Nt.Exp) -> Nt.Exp:
  Rt.Sub(Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{w, 0n}, w}, Rt.N(2n))

def fit.num(+n: Nat, +k: Nat, +le: Gc.Le(n, k), +h: {N.fits(Nu.n32(), k) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.of(n, N.fits.le(Nu.n32(), n, k, le, h))

# FACT: the code of Fun.offer counts the values of its frame
def size.is(+m: Nat, +f: Nt.Fn, +d: Bool, +a: Nat, +o: Bool, +h: Few(m), -l: Maybe<&2, Nt.Wd>, e: {l == Some{Nt.Wd.hdr{m, f}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.size{}, l, Some{Nt.Wd.ptr{Nt.Cell.frame{}, d, a, o}}), Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Nat.sub(m, 2n)}} : Maybe<&2, Nt.Wd>}:
  (+lo, +le) = h
  +fm = {fit.num(m, Nt.Cell.limit(), le, limit.more()) : {Nt.Nat.fits(m) == True{} : Bool}}
  +fk = {fit.num(Nat.sub(m, 2n), Nt.Cell.limit(), K.le.trans(Nat.sub(m, 2n), m, Nt.Cell.limit(), K.sub.le(m, 2n), le), limit.more()) : {Nt.Nat.fits(Nat.sub(m, 2n)) == True{} : Bool}}
  %Equal.sym(Maybe<&2, Nt.Wd>, l, Some{Nt.Wd.hdr{m, f}}, e) : {Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.size{}, _, Some{Nt.Wd.ptr{Nt.Cell.frame{}, d, a, o}}), Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Nat.sub(m, 2n)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.size{}, Nt.Wd.hdr{m, f}, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, o}), Some{Nt.Wd.num{m}}, O.size(Nt.Cell.frame{}, d, a, o, Nt.Wd.hdr{m, f}, m, {==}, fm)) :
    {Nt.Exp.op.run(Nt.Op.sub{}, _, Some{Nt.Wd.num{2n}}) == Some{Nt.Wd.num{Nat.sub(m, 2n)}} : Maybe<&2, Nt.Wd>}
  O.sub(m, 2n, lo, fk)

def High(+c: Word(24n)) -> U32:
  U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, c}}}}}}}}}

def high(+c: Word(24n)) -> {U32.to_nat(High(c)) == Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c))) : Nat}:
  %Kn.eight(Word.to_nat(24n, c)) : {U32.to_nat(High(c)) == Nat.add(17n, _) : Nat}
  {==}

def flag.fits(+c: Word(24n)) -> {Nt.Nat.fits(Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c)))) == True{} : Bool}:
  %high(c) : {Nt.Nat.fits(_) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(High(c))), High(c), U.back(High(c))) : {Nat.is_eq(U32.to_nat(_), U32.to_nat(High(c))) == True{} : Bool}
  Kn.nat.same(U32.to_nat(High(c)))

def flag.eq(+k: Nat) -> {Nat.add(17n, Nat.mul(256n, k)) == Nat.add(Nat.mul(k, 256n), 17n) : Nat}:
  %Li.mul.flip(256n, k) : {Nat.add(17n, Nat.mul(256n, k)) == Nat.add(_, 17n) : Nat}
  K.add.comm(17n, Nat.mul(256n, k))

def High.zero(+c: Word(24n)) -> U32:
  U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, c}}}}}}}}}

def flag.mul(+c: Word(24n)) -> {Nt.Nat.fits(Nat.mul(Word.to_nat(24n, c), 256n)) == True{} : Bool}:
  %Li.mul.flip(256n, Word.to_nat(24n, c)) : {Nt.Nat.fits(_) == True{} : Bool}
  %Kn.eight(Word.to_nat(24n, c)) : {Nt.Nat.fits(_) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(High.zero(c))), High.zero(c), U.back(High.zero(c))) : {Nat.is_eq(U32.to_nat(_), U32.to_nat(High.zero(c))) == True{} : Bool}
  Kn.nat.same(U32.to_nat(High.zero(c)))

def flag.run(+c: Word(24n)) -> {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{17n}}, Nt.Exp.op.run(Nt.Op.mul{}, Some{Nt.Wd.num{256n}}, Some{Nt.Wd.num{Word.to_nat(24n, c)}})) == Some{Nt.Wd.num{Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c)))}} : Maybe<&2, Nt.Wd>}:
  +k = Word.to_nat(24n, c)
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.mul{}, Nt.Wd.num{256n}, Nt.Wd.num{k}), Some{Nt.Wd.num{Nat.mul(k, 256n)}}, O.fit.yes(Nt.Wd.num{Nat.mul(k, 256n)}, Nt.Nat.fits(Nat.mul(k, 256n)), flag.mul(c))) :
    {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{17n}}, _) == Some{Nt.Wd.num{Nat.add(17n, Nat.mul(256n, k))}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Nat, Nat.add(17n, Nat.mul(256n, k)), Nat.add(Nat.mul(k, 256n), 17n), flag.eq(k)) : {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{17n}}, Some{Nt.Wd.num{Nat.mul(k, 256n)}}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.add(17n, Nat.mul(k, 256n), (%flag.eq(k) : {Nt.Nat.fits(_) == True{} : Bool}; flag.fits(c)))

# FACT: and the flag that it writes for n values is the one of the law (S.Entry.at of S.Entry.offer)
def flag.is(+c: Word(24n), +s: Nt.State, +i: Nat, +ls: List<&2, Nt.Wd>, +e: {Nt.State.exp(s, Rt.L(i), ls) == Some{Nt.Wd.num{Word.to_nat(24n, c)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{17n}}, Nt.Exp.op.run(Nt.Op.mul{}, Some{Nt.Wd.num{256n}}, Nt.State.exp(s, Rt.L(i), ls))) == Some{Nt.Wd.num{Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c)))}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Rt.L(i), ls), Some{Nt.Wd.num{Word.to_nat(24n, c)}}, e) :
    {Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{17n}}, Nt.Exp.op.run(Nt.Op.mul{}, Some{Nt.Wd.num{256n}}, _)) == Some{Nt.Wd.num{Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, c)))}} : Maybe<&2, Nt.Wd>}
  flag.run(c)

# Which frames wait
# -----------------

def few.if(t: Bool, -f: Nt.Fn, -n: Nat, -c: Fl.Code, -g: Nt.Fn, -e: Cu.End, -r: Cu.Cut, h: {Cu.Cut.of(t, f, n, c, g, e) == Some{r} : Maybe<&2, Cu.Cut>}) -> {t == True{} : Bool}:
  match t h:
    case True{} _: {==}
    case False{} o: K.none.some(Cu.Cut, {False{} == True{} : Bool}, r, o)

# FACT: a frame waits only when it has 31 values at most, with the one of the call
def cut.few(+f: Nt.Fn, w: Fl.Way, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +e: Cu.End, +r: Cu.Cut, h: {Cu.Block.cut(Fl.Block{f, w, n, c}, g, e) == Some{r} : Maybe<&2, Cu.Cut>}) -> Gc.Le(n, 31n):
  match w h:
    case Fl.Way.frame{} o: few.if(Nat.is_le(n, 31n), f, n, c, g, e, r, o)
    case Fl.Way.run{} o: K.none.some(Cu.Cut, Gc.Le(n, 31n), r, o)
    case Fl.Way.fun{_} o: K.none.some(Cu.Cut, Gc.Le(n, 31n), r, o)
    case Fl.Way.exp{} o: K.none.some(Cu.Cut, Gc.Le(n, 31n), r, o)
