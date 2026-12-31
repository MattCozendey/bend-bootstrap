# Each function of a program that is linked is found by its name
# ==============================================================
#
# The linker takes only functions with names of their own (DistinctKeys of ./nums.bend), in the order in which it writes them: the homes, the runtime, the start. Native looks for a function in another order. As no name is there
# twice, each function is found in both (all): Cover of ./valid_up.bend, of the functions of the program in themselves.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./contracts.bend as Ic
import ./valid_up.bend as Up

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Fs() -> Data:
  List<&2, Nt.Fun>

def Bs() -> Data:
  List<&2, Cd.Body>

# no function of fs has the name g
def Fresh(fs: Fs(), +g: Nt.Fn) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, _, _}, rest}:
      K.P2(No(Nt.Fn.is_eq(g, f)), Fresh(rest, g))

# no name is there twice
def Once(fs: Fs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, _, _}, +rest}:
      K.P2(Fresh(rest, f), Once(rest))

# no function of fs has a name of one of xs
def Cross(fs: Fs(), +xs: Fs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, _, _}, rest}:
      K.P2(Fresh(xs, f), Cross(rest, xs))

# From the keys
# -------------

# the two parts of KeyAbsent and of DistinctKeys, for the function f and the bodies r behind it
def Miss(+f: Nt.Fn, +k: List<&2, Word(8n)>) -> Data:
  No(Sd.Name.is_eq(k, Lk.Fn.key(f)))

def key.if(q: Bool, +g: Nt.Fn, +f: Nt.Fn, +e: {Nt.Fn.is_eq(g, f) == q : Bool}, h: No(Sd.Name.is_eq(Lk.Fn.key(g), Lk.Fn.key(f)))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      K.ft(No(True{}), Equal.trans(Bool, True{}, Sd.Name.is_eq(Lk.Fn.key(g), Lk.Fn.key(f)), False{}, Equal.sym(Bool, Sd.Name.is_eq(Lk.Fn.key(g), Lk.Fn.key(f)), True{}, (%Same.fn.eq(g, f, e) : T(Sd.Name.is_eq(Lk.Fn.key(g), Lk.Fn.key(_))); Np.name.refl(Lk.Fn.key(g)))), h))

def key.no(+g: Nt.Fn, +f: Nt.Fn, h: No(Sd.Name.is_eq(Lk.Fn.key(g), Lk.Fn.key(f)))) -> No(Nt.Fn.is_eq(g, f)):
  key.if(Nt.Fn.is_eq(g, f), g, f, {==}, h)

def absent.out(o: Cd.Out, +f: Nt.Fn, +n: Nat, +r: Bs(), +k: List<&2, Word(8n)>, h: Nu.KeyAbsent(Con{Cd.Out.body(o, f, n), r}, k)) -> K.P2(No(Sd.Name.is_eq(k, Lk.Fn.key(f))), Nu.KeyAbsent(r, k)):
  match o:
    case Cd.Out{_, _, _}:
      h

def distinct.out(o: Cd.Out, +f: Nt.Fn, +n: Nat, +r: Bs(), h: Nu.DistinctKeys(Con{Cd.Out.body(o, f, n), r})) -> K.P2(Nu.KeyAbsent(r, Lk.Fn.key(f)), Nu.DistinctKeys(r)):
  match o:
    case Cd.Out{_, _, _}:
      h

def absent.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +r: Bs(), +k: List<&2, Word(8n)>, h: Nu.KeyAbsent(Con{Cd.Fun.body(Nt.Fun{f, n, c}), r}, k)) -> K.P2(No(Sd.Name.is_eq(k, Lk.Fn.key(f))), Nu.KeyAbsent(r, k)):
  absent.out(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n, r, k, h)

def distinct.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +r: Bs(), h: Nu.DistinctKeys(Con{Cd.Fun.body(Nt.Fun{f, n, c}), r})) -> K.P2(Nu.KeyAbsent(r, Lk.Fn.key(f)), Nu.DistinctKeys(r)):
  distinct.out(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), f, n, r, h)

def fresh(fs: Fs(), +r: Bs(), +g: Nt.Fn, h: Nu.KeyAbsent(Ls.Funs.bodies(fs, r), Lk.Fn.key(g))) -> Fresh(fs, g):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +r1 = Ls.Funs.bodies(rest, r)
      +p = {absent.con(f, n, c, r1, Lk.Fn.key(g), h) : K.P2(Miss(f, Lk.Fn.key(g)), Nu.KeyAbsent(r1, Lk.Fn.key(g)))}
      (key.no(g, f, K.p2.fst(Miss(f, Lk.Fn.key(g)), Nu.KeyAbsent(r1, Lk.Fn.key(g)), p)), fresh(rest, r, g, K.p2.snd(Miss(f, Lk.Fn.key(g)), Nu.KeyAbsent(r1, Lk.Fn.key(g)), p)))

def fresh.rest(fs: Fs(), +r: Bs(), +k: List<&2, Word(8n)>, h: Nu.KeyAbsent(Ls.Funs.bodies(fs, r), k)) -> Nu.KeyAbsent(r, k):
  match fs:
    case Nil{}:
      h
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      fresh.rest(rest, r, k, K.p2.snd(Miss(f, k), Nu.KeyAbsent(Ls.Funs.bodies(rest, r), k), absent.con(f, n, c, Ls.Funs.bodies(rest, r), k, h)))

def once(fs: Fs(), +r: Bs(), h: Nu.DistinctKeys(Ls.Funs.bodies(fs, r))) -> Once(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +r1 = Ls.Funs.bodies(rest, r)
      +p = {distinct.con(f, n, c, r1, h) : K.P2(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1))}
      (fresh(rest, r, f, K.p2.fst(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1), p)), once(rest, r, K.p2.snd(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1), p)))

def once.rest(fs: Fs(), +r: Bs(), h: Nu.DistinctKeys(Ls.Funs.bodies(fs, r))) -> Nu.DistinctKeys(r):
  match fs:
    case Nil{}:
      h
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +r1 = Ls.Funs.bodies(rest, r)
      +p = {distinct.con(f, n, c, r1, h) : K.P2(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1))}
      once.rest(rest, r, K.p2.snd(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1), p))

def cross(fs: Fs(), +xs: Fs(), +r: Bs(), h: Nu.DistinctKeys(Ls.Funs.bodies(fs, Ls.Funs.bodies(xs, r)))) -> Cross(fs, xs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +r1 = Ls.Funs.bodies(rest, Ls.Funs.bodies(xs, r))
      +p = {distinct.con(f, n, c, r1, h) : K.P2(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1))}
      (fresh(xs, r, f, fresh.rest(rest, Ls.Funs.bodies(xs, r), Lk.Fn.key(f), K.p2.fst(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1), p))), cross(rest, xs, r, K.p2.snd(Nu.KeyAbsent(r1, Lk.Fn.key(f)), Nu.DistinctKeys(r1), p)))

# The other order
# ---------------

def turn.if(q: Bool, +g: Nt.Fn, +f: Nt.Fn, +e: {Nt.Fn.is_eq(f, g) == q : Bool}, h: No(Nt.Fn.is_eq(g, f))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      K.ft(No(True{}), Equal.trans(Bool, True{}, Nt.Fn.is_eq(g, f), False{}, Equal.sym(Bool, Nt.Fn.is_eq(g, f), True{}, (%Same.fn.eq(f, g, e) : T(Nt.Fn.is_eq(_, f)); Same.fn.refl(f))), h))

def turn(+g: Nt.Fn, +f: Nt.Fn, h: No(Nt.Fn.is_eq(g, f))) -> No(Nt.Fn.is_eq(f, g)):
  turn.if(Nt.Fn.is_eq(f, g), g, f, {==}, h)

def cross.head(fs: Fs(), +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: Fs(), h: Cross(fs, Con{Nt.Fun{f, n, c}, xs})) -> Fresh(fs, f):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, _, _}, +rest} Tuple{Tuple{a, _}, b}:
      (turn(g, f, a), cross.head(rest, f, n, c, xs, b))

def cross.tail(fs: Fs(), +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +xs: Fs(), h: Cross(fs, Con{Nt.Fun{f, n, c}, xs})) -> Cross(fs, xs):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+g, _, _}, +rest} Tuple{Tuple{_, a}, b}:
      (a, cross.tail(rest, f, n, c, xs, b))

def fresh.app(xs: Fs(), +ys: Fs(), +g: Nt.Fn, a: Fresh(xs, g), b: Fresh(ys, g)) -> Fresh(List.append(&2, Nt.Fun, xs, ys), g):
  match xs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{_, _, _}, +rest} Tuple{e, r}:
      (e, fresh.app(rest, ys, g, r, b))

# LEMMA: ys before xs or behind them
def once.app(xs: Fs(), +ys: Fs(), a: Once(xs), b: Once(ys), +c: Cross(ys, xs)) -> Once(List.append(&2, Nt.Fun, xs, ys)):
  match xs a:
    case Nil{} _:
      b
    case Con{Nt.Fun{+f, +n, +i}, +rest} Tuple{e, r}:
      (fresh.app(rest, ys, f, e, cross.head(ys, f, n, i, rest, c)), once.app(rest, ys, r, b, cross.tail(ys, f, n, i, rest, c)))

# Found
# -----

def lift(xs: Fs(), +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Fs(), a: Fresh(xs, f), +k: T(Up.Cover(xs, rest))) -> T(Up.Cover(xs, Con{Nt.Fun{f, n, c}, rest})):
  match xs a:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+g, +m, +i}, +r} Tuple{+e, b}:
      %Equal.sym(Bool, Nt.Fn.is_eq(f, g), False{}, e) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(rest, g)), m)) && Up.Cover(r, Con{Nt.Fun{f, n, c}, rest}))
      K.and.i(Nt.Fun.is_in(rest, g, m), Up.Cover(r, Con{Nt.Fun{f, n, c}, rest}), K.and.l(Nt.Fun.is_in(rest, g, m), Up.Cover(r, rest), k), lift(r, f, n, c, rest, b, K.and.r(Nt.Fun.is_in(rest, g, m), Up.Cover(r, rest), k)))

def here(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Fs()) -> T(Nt.Fun.is_in(Con{Nt.Fun{f, n, c}, rest}, f, n)):
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(_, Nt.Fun{f, n, c}, u => Nt.Fun.find(rest, f)), n)))
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(_, c)))
  {==}

# LEMMA
def self(fs: Fs(), h: Once(fs)) -> T(Up.Cover(fs, fs)):
  match fs h:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{a, b}:
      K.and.i(Nt.Fun.is_in(Con{Nt.Fun{f, n, c}, rest}, f, n), Up.Cover(rest, Con{Nt.Fun{f, n, c}, rest}), here(f, n, c, rest), lift(rest, f, n, c, rest, a, self(rest, b)))

# A source
# --------

def funs.app(as: Fs(), +bs: Fs(), +r: Bs()) -> {Ls.Funs.bodies(as, Ls.Funs.bodies(bs, r)) == Ls.Funs.bodies(List.append(&2, Nt.Fun, as, bs), r) : Bs()}:
  match as:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(Bs(), Bs(), z => Con{Cd.Fun.body(f), z}, Ls.Funs.bodies(rest, Ls.Funs.bodies(bs, r)), Ls.Funs.bodies(List.append(&2, Nt.Fun, rest, bs), r), funs.app(rest, bs, r))

def parts.funs(ps: List<&2, Nt.Part>, +r: Bs()) -> {Ls.Parts.bodies(ps, r) == Ls.Funs.bodies(Nt.Parts.funs(ps), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{_, +fs}, +rest}:
      %funs.app(fs, Nt.Parts.funs(rest), r) : {Ls.Funs.bodies(fs, Ls.Parts.bodies(rest, r)) == _ : Bs()}
      Equal.cong(Bs(), Bs(), z => Ls.Funs.bodies(fs, z), Ls.Parts.bodies(rest, r), Ls.Funs.bodies(Nt.Parts.funs(rest), r), parts.funs(rest, r))

def all.of(+xs: Fs(), +ys: Fs(), +h: Nu.DistinctKeys(Ls.Funs.bodies(ys, Ls.Funs.bodies(xs, Nil{})))) -> T(Up.Cover(List.append(&2, Nt.Fun, xs, ys), List.append(&2, Nt.Fun, xs, ys))):
  self(List.append(&2, Nt.Fun, xs, ys), once.app(xs, ys, once(xs, Nil{}, once.rest(ys, Ls.Funs.bodies(xs, Nil{}), h)), once(ys, Ls.Funs.bodies(xs, Nil{}), h), cross(ys, xs, Nil{}, h)))

# LEMMA: each function of a source is found in it, when the linker takes it
def all(c: Rp.Source, +h: Nu.DistinctKeys(Ls.Source.bodies(c))) -> T(Up.Cover(Ic.Program.funs(c), Ic.Program.funs(c))):
  match c:
    case Rp.Source{+rs, +ss, +ps}:
      +xs = List.append(&2, Nt.Fun, rs, ss)
      all.of(xs, Nt.Parts.funs(ps), (%funs.app(rs, ss, Nil{}) : Nu.DistinctKeys(Ls.Funs.bodies(Nt.Parts.funs(ps), _)); %parts.funs(ps, Ls.Funs.bodies(rs, Ls.Funs.bodies(ss, Nil{}))) : Nu.DistinctKeys(_); h))
