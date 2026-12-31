# roles: the fields of a message as words
# =======================================
#
# The code Words.store of worker.bend, and what it leaves: rows of fields that grow at both ends.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Ro
import ../worker.bend as Wk
import ./field_spec.bend as S
import ./field_go.bend as G
import ./field_size.bend as Fz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./row_bytes.bend as Rb
import ./message_fields.bend as Mf
import ./message_bytes.bend as Mb
import ./block_spec.bend as Bs
import ./offer_fields.bend as Of
import ./offer_levels.bend as Lv
import ./offer_say.bend as Os

# Stores
# ------

# the local j has the address b, or h, which is n words after it
def Adr(+x: Nt.Exp, +ls: T.Mem(), +b: Nat) -> Data:
  Gc.Alt(Hp.Ex(Nat, j => Gc.And({x == Rt.L(j) : Nt.Exp}, Of.Is(ls, j, Nt.Wd.adr{b}))),
    Hp.Ex(Nat, j => Hp.Ex(Nat, n => Hp.Ex(Nat, h => Gc.And({x == Wk.Exp.back(Rt.L(j), n) : Nt.Exp}, Gc.And(Of.Is(ls, j, Nt.Wd.adr{h}), Gc.And({Nat.sub(h, n) == b : Nat}, Gc.And(Gc.Le(n, h), {Nt.Nat.fits(b) == True{} : Bool}))))))))

def adr.exp(+x: Nt.Exp, +ls: T.Mem(), +b: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, h: Adr(x, ls, b)) -> {Nt.State.exp(R.St(m, r, g), x, ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{Tuple{+j, Tuple{+e, +l}}}:
      %Equal.sym(Nt.Exp, x, Rt.L(j), e) : {Nt.State.exp(R.St(m, r, g), _, ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}
      l
    case Inr{Tuple{+j, Tuple{+n, Tuple{+h, Tuple{+e, Tuple{+l, Tuple{+s, Tuple{+le, +f}}}}}}}}:
      %Equal.sym(Nt.Exp, x, Wk.Exp.back(Rt.L(j), n), e) : {Nt.State.exp(R.St(m, r, g), _, ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{h}}, l) : {Nt.Exp.op.run(Nt.Op.minus{}, _, Some{Nt.Wd.num{n}}) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}
      %s : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{h}, Nt.Wd.num{n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
      O.minus(h, n, le, (%Equal.sym(Nat, Nat.sub(h, n), b, s) : {Nt.Nat.fits(_) == True{} : Bool}; f))

def adr.plus(+x: Nt.Exp, +ls: T.Mem(), +b: Nat, +i: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, h: Adr(x, ls, b)) -> {Nt.Wd.plus(Nt.State.exp(R.St(m, r, g), x, ls), i) == Some{Nat.add(i, b)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), x, ls), Some{Nt.Wd.adr{b}}, adr.exp(x, ls, b, m, r, g, h)) : {Nt.Wd.plus(_, i) == Some{Nat.add(i, b)} : Maybe<&2, Nat>}
  {==}

# the expressions es give the words ws, each one after those before it are stored from b on
def Gives(es: List<&2, Nt.Exp>, ws: T.Mem(), +ls: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +b: Nat) -> Data:
  match es ws:
    case Nil{} Nil{}:
      Unit
    case Con{+e, rest} Con{+w, us}:
      Gc.And({Nt.State.exp(R.St(m, r, g), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Gives(rest, us, ls, Nt.Wds.set(m, b, w), r, g, 1n+b))
    case _ _:
      Empty

# FACT: they are stored
def store.does(es: List<&2, Nt.Exp>, ws: T.Mem(), +x: Nt.Exp, +i: Nat, +b: Nat, +c: Nt.Ins, +ls: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +q: Nat, +fs: R.Funs(), +z: Nt.Res, +ha: Adr(x, ls, b), +two: Gc.Le(2n, b), +le: Gc.Le(Nat.add(Me.len(ws), Nat.add(i, b)), end),
  h: Gives(es, ws, ls, m, r, g, Nat.add(i, b)), next: Do.Does(c, q, ls, R.St(Nt.Mem.put(ws, m, Nat.add(i, b)), r, g), fs, z)) -> Do.Does(Wk.Words.store(es, x, i, c), q, ls, R.St(m, r, g), fs, z):
  match es ws le h next:
    case Nil{} Nil{} _ _ next:
      next
    case Con{+e, +rest} Con{+w, +us} +le Tuple{+hw, h} next:
      +a = {Nat.add(i, b) : Nat}
      +n = Me.len(us)
      (a, (w, (R.St(Nt.Wds.set(m, a, w), r, g), (adr.plus(x, ls, b, i, m, r, g, ha), (hw, (O.store(m, r, g, end, a, w, pg, K.le.trans(1n+a, 1n+Nat.add(n, a), end, L.le.up(n, a), le), K.le.trans(2n, b, a, two, L.le.up(i, b))),
        store.does(rest, us, x, 1n+i, b, c, ls, Nt.Wds.set(m, a, w), r, g, end, pg, q, fs, z, ha, two, (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : Gc.Le(_, end); le), h, next)))))))
    case Nil{} Con{+w, +us} _ h _:
      Empty.absurd(Do.Does(c, q, ls, R.St(m, r, g), fs, z), h)
    case Con{+e, +rest} Nil{} _ h _:
      Empty.absurd(Do.Does(Wk.Words.store(Con{e, rest}, x, i, c), q, ls, R.St(m, r, g), fs, z), h)

# Rows of fields
# --------------

# the words of the fields vs
def Wds(vs: Rb.Us()) -> T.Mem():
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{S.Wd.u32(v), Wds(rest)}

def wds.len(vs: Rb.Us()) -> {Me.len(Wds(vs)) == Mf.len(vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Me.len(Wds(rest)), Mf.len(rest), wds.len(rest))

def words.new(vs: Rb.Us(), +m: T.Mem(), +b: Nat) -> Mf.Words(vs, Nt.Mem.put(Wds(vs), m, b), b):
  match vs:
    case Nil{}:
      Unit{}
    case Con{+v, +rest}:
      +w = S.Wd.u32(v)
      +n = {Nt.Wds.set(m, b, w) : T.Mem()}
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(Wds(rest), n, 1n+b), b), Nt.Mem.get(n, b), w, Me.get.low(Wds(rest), n, 1n+b, b, K.le.refl(1n+b)), Me.get.same(m, b, w)), words.new(rest, n, 1n+b))

def get.words(+m: T.Mem(), +n: T.Mem(), +d: Nat, +h: {Hp.Mem.words(1n, n, d) == Hp.Mem.words(1n, m, d) : T.Mem()}) -> {Nt.Mem.get(n, d) == Nt.Mem.get(m, d) : Nt.Wd}:
  Equal.cong(T.Mem(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, n, d), Hp.Mem.words(1n, m, d), h)

def Tail(ws: T.Mem()) -> T.Mem():
  match ws:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

# they are where the words from d on are the same
def words.same(vs: Rb.Us(), +m: T.Mem(), +n: T.Mem(), +d: Nat, +same: {Hp.Mem.words(Mf.len(vs), n, d) == Hp.Mem.words(Mf.len(vs), m, d) : T.Mem()}, h: Mf.Words(vs, m, d)) -> Mf.Words(vs, n, d):
  match vs same h:
    case Nil{} _ _:
      Unit{}
    case Con{+v, +rest} +same Tuple{h, g}:
      +j = Mf.len(rest)
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, d), Nt.Mem.get(m, d), Equal.cong(T.Mem(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n+j, n, d), Hp.Mem.words(1n+j, m, d), same)) : {_ == S.Wd.u32(v) : Nt.Wd}; h),
        words.same(rest, m, n, 1n+d, Equal.cong(T.Mem(), T.Mem(), ws => Tail(ws), Hp.Mem.words(1n+j, n, d), Hp.Mem.words(1n+j, m, d), same), g))

def words.join(vs: Rb.Us(), +us: Rb.Us(), +m: T.Mem(), +d: Nat, h: Mf.Words(vs, m, d), +g: Mf.Words(us, m, Nat.add(Mf.len(vs), d))) -> Mf.Words(List.append(&2, U32, vs, us), m, d):
  match vs h g:
    case Nil{} _ g:
      g
    case Con{_, +rest} Tuple{h, k} +g:
      (h, words.join(rest, us, m, 1n+d, k, (%Equal.sym(Nat, Nat.add(Mf.len(rest), 1n+d), 1n+Nat.add(Mf.len(rest), d), K.add.succ(Mf.len(rest), d)) : Mf.Words(us, m, _); g)))

def app.len(+vs: Rb.Us(), +us: Rb.Us()) -> {Mf.len(List.append(&2, U32, vs, us)) == Nat.add(Mf.len(vs), Mf.len(us)) : Nat}:
  K.len.app(U32, vs, us)

# FACT: new fields vs right before a row
def words.front(+vs: Rb.Us(), +us: Rb.Us(), +m: T.Mem(), +b: Nat, +d: Nat, +e: {Nat.add(Mf.len(vs), b) == d : Nat}, +h: Mf.Words(us, m, d)) -> Mf.Words(List.append(&2, U32, vs, us), Nt.Mem.put(Wds(vs), m, b), b):
  +n = Nt.Mem.put(Wds(vs), m, b)
  words.join(vs, us, n, b, words.new(vs, m, b), (%Equal.sym(Nat, Nat.add(Mf.len(vs), b), d, e) : Mf.Words(us, n, _);
    words.same(us, m, n, d, Me.put.high(Wds(vs), Mf.len(us), m, b, d, (%Equal.sym(Nat, Me.len(Wds(vs)), Mf.len(vs), wds.len(vs)) : Gc.Le(Nat.add(_, b), d); L.le.eq(Nat.add(Mf.len(vs), b), d, e))), h)))

# FACT: and right after it
def words.back(+vs: Rb.Us(), +us: Rb.Us(), +m: T.Mem(), +b: Nat, +d: Nat, +e: {Nat.add(Mf.len(us), d) == b : Nat}, +h: Mf.Words(us, m, d)) -> Mf.Words(List.append(&2, U32, us, vs), Nt.Mem.put(Wds(vs), m, b), d):
  +n = Nt.Mem.put(Wds(vs), m, b)
  words.join(us, vs, n, d, words.same(us, m, n, d, Me.put.low(Wds(vs), Mf.len(us), m, b, d, L.le.eq(Nat.add(Mf.len(us), d), b, e)), h), (%Equal.sym(Nat, Nat.add(Mf.len(us), d), b, e) : Mf.Words(vs, n, _); words.new(vs, m, b)))

# What stays
# ----------

def put.below(+ws: T.Mem(), +m: T.Mem(), +b: Nat, +p: Nat, +le: Gc.Le(p, b)) -> Bs.Same.below(p, m, Nt.Mem.put(ws, m, b)):
  Me.put.low(ws, p, m, b, 0n, (%Equal.sym(Nat, Nat.add(p, 0n), p, K.add.zero(p)) : Gc.Le(_, b); le))

def put.keeps(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r1: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r1, new, old), +ws: T.Mem(), +m: T.Mem(), +b: Nat, +past: Gc.Le(Hp.Regs.free(y, r1), b)) -> Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, b), new, old):
  +n = Me.len(ws)
  +two = {L.snd(Gc.Le(4n, b), Gc.And(Hp.Spots.apart(new, b, n), Hp.Spots.apart(old, b, n)), Hp.apart.free(y, fine, r1, new, old, fit, b, n, past)) : Gc.And(Hp.Spots.apart(new, b, n), Hp.Spots.apart(old, b, n))}
  Ah.put(m, new, old, ws, b, L.fst(Gc.Le(4n, b), Gc.And(Hp.Spots.apart(new, b, n), Hp.Spots.apart(old, b, n)), Hp.apart.free(y, fine, r1, new, old, fit, b, n, past)), L.fst(Hp.Spots.apart(new, b, n), Hp.Spots.apart(old, b, n), two), L.snd(Hp.Spots.apart(new, b, n), Hp.Spots.apart(old, b, n), two))

# The entries
# -----------

# the names of an entry with a small key take two bytes
def key.two(+k: Nat, +h: Gc.Le(k, 64n)) -> {By.len(Rb.Names([U32.from_nat(k), 0], Nil{})) == 2n : Nat}:
  +v = {U32.from_nat(k) : U32}
  +f = {N.fits.le(Nu.n32(), k, 64n, h, {==}) : {N.fits(Nu.n32(), k) == True{} : Bool}}
  +lt = {Equal.trans(Bool, U32.is_lt(v, 128), Nat.is_lt(k, 128n), True{}, U.lt.nat(k, 128n, f, {==}), K.le.lt(k, 128n, K.le.trans(1n+k, 65n, 128n, h, {==}))) : {U32.is_lt(v, 128) == True{} : Bool}}
  +one = {Equal.trans(Nat, By.len(S.Field(v)), Fz.Count(4n, v), 1n, Fz.count.is(4n, v, G.few.all(v)), (%Equal.sym(Bool, U32.is_lt(v, 128), True{}, lt) : {Fz.Pick(_, Fz.Count(3n, U32.shrn(v, 7n))) == 1n : Nat}; {==})) : {By.len(S.Field(v)) == 1n : Nat}}
  +tl = Rb.Names([0], Nil{})
  %Equal.sym(S.Bytes(), Rb.Name(v, tl), S.Plus(S.Field(v), tl), Rb.name.app(v, tl)) : {By.len(_) == 2n : Nat}
  %Equal.sym(Nat, By.len(S.Plus(S.Field(v), tl)), Nat.add(By.len(S.Field(v)), By.len(tl)), Os.plus.len(S.Field(v), tl)) : {_ == 2n : Nat}
  %Equal.sym(Nat, By.len(S.Field(v)), 1n, one) : {Nat.add(_, By.len(tl)) == 2n : Nat}
  {==}

def entries.app(es: List<&2, Ro.Entry>, +e: Ro.Entry) -> {Mb.Entries.nums(List.append(&2, Ro.Entry, es, [e])) == List.append(&2, U32, Mb.Entries.nums(es), Mb.Entry.nums(e)) : Rb.Us()}:
  match es:
    case Nil{}:
      K.app.nil(U32, Mb.Entry.nums(e))
    case Con{+f, +rest}:
      +a = Mb.Entry.nums(f)
      +b = Mb.Entries.nums(rest)
      +c = Mb.Entry.nums(e)
      Equal.trans(Rb.Us(), List.append(&2, U32, a, Mb.Entries.nums(List.append(&2, Ro.Entry, rest, [e]))), List.append(&2, U32, a, List.append(&2, U32, b, c)), List.append(&2, U32, List.append(&2, U32, a, b), c),
        Equal.cong(Rb.Us(), Rb.Us(), xs => List.append(&2, U32, a, xs), Mb.Entries.nums(List.append(&2, Ro.Entry, rest, [e])), List.append(&2, U32, b, c), entries.app(rest, e)), Equal.sym(Rb.Us(), List.append(&2, U32, List.append(&2, U32, a, b), c), List.append(&2, U32, a, List.append(&2, U32, b, c)), K.app.assoc(U32, a, b, c)))

def fits.app(es: List<&2, Ro.Entry>, +e: Ro.Entry, h: Mb.Entries.fits(es), +g: Mb.Entry.fits(e)) -> Mb.Entries.fits(List.append(&2, Ro.Entry, es, [e])):
  match es h:
    case Nil{} _:
      (g, Unit{})
    case Con{_, +rest} Tuple{h, k}:
      (h, fits.app(rest, e, k, g))
