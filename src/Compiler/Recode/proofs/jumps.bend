# recode: the jumps of a better code
# ==================================
#
# A code that Same.code takes has the jumps of the old one, or fewer.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/proofs/join_sym.bend as Y
import ../impl.bend as Rc
import ./eq.bend as Q
import ./is.bend as Is
import ./shape.bend as Sh
import ../../Native/proofs/same.bend as Sam

def Bls() -> Data:
  List<&2, Fl.Block>

def Out(t: Rc.Mode, +d: Fl.Code, +B: Bls()) -> Data:
  match t:
    case Rc.Mode.same{}:
      Q.T(Fs.Code.jumps(d, B))
    case Rc.Mode.wrap{Rc.Wrap{v, got, a, x, n, s, i, l, +f, zs, z}}:
      K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(f, B)))

def lens(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +t: Q.T(Rc.Atoms.are(ls, as, bs))) -> {List.length(&2, Fl.Atom, as) == List.length(&2, Fl.Atom, bs) : Nat}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Atom, r), List.length(&2, Fl.Atom, s), lens(ls, r, s, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, s), t)))
    case Nil{} Con{+b, +s}:
      K.ff({0n == 1n+List.length(&2, Fl.Atom, s) : Nat}, t)
    case Con{+a, +r} Nil{}:
      K.ff({1n+List.length(&2, Fl.Atom, r) == 0n : Nat}, t)

# From the codes of an instruction
# --------------------------------

def u.push(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), h: Q.T(Rc.Is.push(ls, f, l, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.push(d0, ls, f, l, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +f1 => +l1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.open(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.open(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.open(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.split(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, h: Q.T(Rc.Is.split(ls, q, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.split(d0, ls, q, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +q1 => +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.unpair(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.unpair(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.unpair(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.pair(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, h: Q.T(Rc.Is.pair(ls, q, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.pair(d0, ls, q, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +q1 => +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.data(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.data(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.data(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.rfl(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.rfl(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.rfl(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.mat(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, h: Q.T(Rc.Is.mat(ls, a, k, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.mat(d0, ls, a, k, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +k1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.norm(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.norm(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.norm(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +t0 => wc => 
    wc)(wc)

def u.arm(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, h: Q.T(Rc.Is.arm(ls, a, k, n0, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wo: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.three(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.arm(d0, ls, a, k, n0, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wo: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.three(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +k1 => +n01 => +c2 => +o2 => +d2 => +t0 => wc => wo => wd => 
    K.and.i(Fs.Code.jumps(c2, B) && Fs.Code.jumps(o2, B), Fs.Code.jumps(d2, B), K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(o2, B), wc, wo), wd))(wc)(wo)(wd)

def u.more(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.more(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.more(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.num(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +t: Nt.Num, +a: Fl.Atom, h: Q.T(Rc.Is.num(ls, t, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.num(d0, ls, t, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +t1 => +a1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.test(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +r: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, h: Q.T(Rc.Is.test(ls, r, a, b, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.test(d0, ls, r, a, b, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +r1 => +a1 => +b1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.len(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.len(ls, a, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.len(d0, ls, a, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.at(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, h: Q.T(Rc.Is.at(ls, a, b, b2, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.at(d0, ls, a, b, b2, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +b1 => +b21 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.put(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Atom, h: Q.T(Rc.Is.put(ls, a, b, b2, x, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.put(d0, ls, a, b, b2, x, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +b1 => +b21 => +x1 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.op(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +o: Fl.Op, h: Q.T(Rc.Is.op(ls, o, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.op(d0, ls, o, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +o1 => +c2 => +t0 => wc => wc)(wc)

def u.jump(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +f: Nt.Fn, +l: Y.Atms(), h: Q.T(Rc.Is.jump(ls, f, l, d0)), w: Q.T(Fs.Code.jumps(Fl.Code.jump{f, l}, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.jump(d0, ls, f, l, D => (@w: Q.T(Fs.Code.jumps(Fl.Code.jump{f, l}, B)) -> Q.T(Fs.Code.jumps(D, B))), h, +f1 => +l1 => +t0 => w =>
    (%Sam.fn.eq(f, f1, K.and.l(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0)) : Q.T(Fs.Block.takes(Fl.Block.find(B, _), List.length(&2, Fl.Atom, l1)));
     %lens(ls, l, l1, K.and.r(Nt.Fn.is_eq(f, f1), Rc.Atoms.are(ls, l, l1), t0)) : Q.T(Fs.Block.takes(Fl.Block.find(B, f), _));
     w))(w)

def u.ret(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.ret(ls, a, d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.ret(d0, ls, a, D => Q.T(Fs.Code.jumps(D, B)), h, +a1 => +t0 => {==})

def u.eval(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, h: Q.T(Rc.Is.eval(ls, a, d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.eval(d0, ls, a, D => Q.T(Fs.Code.jumps(D, B)), h, +a1 => +t0 => {==})

def u.app(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, h: Q.T(Rc.Is.app(ls, q, a, b, d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.app(d0, ls, q, a, b, D => Q.T(Fs.Code.jumps(D, B)), h, +q1 => +a1 => +b1 => +t0 => {==})

def u.apply(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +q: Bool, +a: Fl.Atom, +b: Fl.Atom, h: Q.T(Rc.Is.apply(ls, q, a, b, d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.apply(d0, ls, q, a, b, D => Q.T(Fs.Code.jumps(D, B)), h, +q1 => +a1 => +b1 => +t0 => {==})

def u.min(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, h: Q.T(Rc.Is.min(ls, a, b, d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.min(d0, ls, a, b, D => Q.T(Fs.Code.jumps(D, B)), h, +a1 => +b1 => +t0 => {==})

def u.stuck(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), h: Q.T(Rc.Is.stuck(d0))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.stuck(d0, D => Q.T(Fs.Code.jumps(D, B)), h, +t0 => {==})

# The walk
# --------

def sp2(+a: Bool, -b: Bool, -R: Type, +h: Q.T(a && b), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> R) -> R:
  k(K.and.l(a, b, h), K.and.r(a, b, h))

def sp3(+a: Bool, +b: Bool, -c: Bool, -R: Type, +h: Q.T(a && (b && c)), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> @+hc: Q.T(c) -> R) -> R:
  sp2(b, c, R, K.and.r(a, b && c, h), +hb => +hc => k(K.and.l(a, b && c, h), hb, hc))

def sp4(+a: Bool, +b: Bool, +c: Bool, -d: Bool, -R: Type, +h: Q.T(a && (b && (c && d))), k: @+ha: Q.T(a) -> @+hb: Q.T(b) -> @+hc: Q.T(c) -> @+hd: Q.T(d) -> R) -> R:
  sp3(b, c, d, R, K.and.r(a, b && (c && d), h), +hb => +hc => +hd => k(K.and.l(a, b && (c && d), h), hb, hc, hd))

def Go(+c: Fl.Code, +B: Bls()) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+h: Q.T(Rc.Same.code(c, t, d, ls, m, ks)) -> @+w: Q.T(Fs.Code.jumps(c, B)) -> Out(t, d, B)

def len.both(+B: Bls(), +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Fs.Code.jumps(d1, B)), Q.T(Fs.Code.jumps(f, B))), w2: Q.T(Fs.Code.jumps(d2, B))) -> Q.T(Fs.Code.jumps(d1, B) && (Fs.Code.jumps(f, B) && Fs.Code.jumps(d2, B))):
  match r:
    case Tuple{r1, r2}:
      K.and.i(Fs.Code.jumps(d1, B), Fs.Code.jumps(f, B) && Fs.Code.jumps(d2, B), r1, K.and.i(Fs.Code.jumps(f, B), Fs.Code.jumps(d2, B), r2, w2))

def near(+d0: Fl.Code, +ls: Rc.Levels(), +a: Fl.Atom, +m: Nat, +w: Rc.Wrap, +B: Bls(), q: {Rc.Mode.near(ls, a, d0, m) == Some{w} : Maybe<&2, Rc.Wrap>}, o1: Out(Rc.Mode.wrap{w}, Rc.Code.one(d0), B), o2: Q.T(Fs.Code.jumps(Rc.Code.two(Rc.Code.two(d0)), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Sh.near(d0, D => (@o1: Out(Rc.Mode.wrap{w}, Rc.Code.one(D), B) -> @o2: Q.T(Fs.Code.jumps(Rc.Code.two(Rc.Code.two(D)), B)) -> Q.T(Fs.Code.jumps(D, B))), ls, a, m, w, q,
    +b => +k => +x => +d1 => +a2 => +f => +d2 => +t => +u => o1 => o2 =>
      len.both(B, a2, f, d1, d2, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u) : Out(Rc.Mode.wrap{_}, d1, B); o1), o2),
    +b => +k => +x => +v0 => +d1 => +a2 => +f => +d2 => +t => +u => o1 => o2 =>
      len.both(B, a2, f, d1, d2, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u) : Out(Rc.Mode.wrap{_}, d1, B); o1), o2))(o1)(o2)

def g.len(mo: Maybe<&2, Rc.Wrap>, +B: Bls(), +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Go(c, B), ihd: Go(d, B), q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: Q.T(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), w => Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks))), +w0: Q.T(Fs.Code.jumps(c, B) && Fs.Code.jumps(d, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  match mo:
    case Some{+w}:
      sp2(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), Q.T(Fs.Code.jumps(d0, B)), h, +hc => +hd =>
        sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Q.T(Fs.Code.jumps(d0, B)), w0, +wc => +wd =>
          near(d0, ls, a, m, w, B, q, ihc(Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks, hc, wc), ihd(Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks, hd, wd))))
    case None{}:
      sp3(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Q.T(Fs.Code.jumps(d0, B)), h, +hl => +hc => +hd =>
        sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Q.T(Fs.Code.jumps(d0, B)), w0, +wc => +wd =>
          u.len(d0, B, ls, a, hl, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, hc, wc), ihd(Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, hd, wd))))

def g.op(z: Bool, +B: Bls(), +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, ihc: Go(c, B), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: Q.T(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks))), +w0: Q.T(Fs.Code.jumps(c, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  match z:
    case True{}:
      u.op(d0, B, ls, o, q, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m), h, w0))
    case False{}:
      ihc(Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks, K.and.r(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks), h), w0)

def w.op(+B: Bls(), +d: Fl.Code, +f: Fl.Code, +zs: Rc.Levels(), +o: Fl.Op, +h: Q.T(Rc.Is.op(zs, o, f)), r: K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(Rc.Code.one(f), B)))) -> K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(f, B))):
  match r:
    case Tuple{r1, r2}:
      (r1, u.op(f, B, zs, o, h, r2))

def w.at(+B: Bls(), +d: Fl.Code, +f: Fl.Code, +zs: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, +h: Q.T(Rc.Is.at(zs, a, b, b2, f)), r: K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(Rc.Code.one(f), B))), w2: Q.T(Fs.Code.jumps(Rc.Code.two(f), B))) -> K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(f, B))):
  match r:
    case Tuple{r1, r2}:
      (r1, u.at(f, B, zs, a, b, b2, h, r2, w2))

def w.s(t: Rc.Mode, +c0: Fl.Code, +B: Bls(), +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), k: Q.T(Rc.Same.code(c0, Rc.Mode.same{}, d0, ls, m, ks)) -> Q.T(Fs.Code.jumps(d0, B)), ef: @+w8: Rc.Wrap -> {Rc.Same.code(c0, Rc.Mode.wrap{w8}, d0, ls, m, ks) == False{} : Bool}) -> Out(t, d0, B):
  match t:
    case Rc.Mode.same{}:
      k(h)
    case Rc.Mode.wrap{+w8}:
      K.ff(Out(Rc.Mode.wrap{w8}, d0, B), (%ef(w8) : Q.T(_); h))

def w.one(+p: Bool, +c: Fl.Code, +B: Bls(), +d0: Fl.Code, +ls1: Rc.Levels(), +m1: Nat, +ks: Rc.Seens(), +h: Q.T(p && Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)), rc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)) -> Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), k: Q.T(p) -> Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)) -> Q.T(Fs.Code.jumps(d0, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  sp2(p, Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks), Q.T(Fs.Code.jumps(d0, B)), h, +hp => +hc => k(hp, rc(hc)))

def w.two(+p: Bool, +c: Fl.Code, +d: Fl.Code, +B: Bls(), +d0: Fl.Code, +ls1: Rc.Levels(), +m1: Nat, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +h: Q.T(p && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks))), +w: Q.T(Fs.Code.jumps(c, B) && Fs.Code.jumps(d, B)), rc: Q.T(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks)) -> Q.T(Fs.Code.jumps(c, B)) -> Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), rd: Q.T(Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)) -> Q.T(Fs.Code.jumps(d, B)) -> Q.T(Fs.Code.jumps(Rc.Code.two(d0), B)), k: Q.T(p) -> Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)) -> Q.T(Fs.Code.jumps(Rc.Code.two(d0), B)) -> Q.T(Fs.Code.jumps(d0, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  sp3(p, Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls1, m1, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Q.T(Fs.Code.jumps(d0, B)), h, +hp => +hc => +hd =>
    sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Q.T(Fs.Code.jumps(d0, B)), w, +wc => +wd => k(hp, rc(hc, wc), rd(hd, wd))))

def walk(c0: Fl.Code, t: Rc.Mode, +B: Bls(), +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), +w: Q.T(Fs.Code.jumps(c0, B))) -> Out(t, d0, B):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      g.op(Rc.Is.op(ls, o0, d0), B, ls, m, ks, o0, c, d0, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(c, t9, B, d9, l9, m9, k9, h9, w9)), {==}, h, w)
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +nw = {Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}} : Rc.Mode}
      sp2(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, nw, d0, Rc.Levels.add(ls, None{}), m, ks), Out(Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h, +ho => +hc =>
        w.op(B, d0, f9, zs, o0, ho, walk(c, nw, B, d0, Rc.Levels.add(ls, None{}), m, ks, hc, w)))
    case Fl.Code.push{+f, +l, +c} t0:
      w.s(t0, Fl.Code.push{f, l, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.push(ls, f, l, d0), c, B, d0, ls, m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, w), hp => rc => u.push(d0, B, ls, f, l, hp, rc)), +w8 => {==})
    case Fl.Code.open{+a, +c} t0:
      w.s(t0, Fl.Code.open{a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.open(ls, a, d0), c, B, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, hc, w), hp => rc => u.open(d0, B, ls, a, hp, rc)), +w8 => {==})
    case Fl.Code.split{+q, +a, +c} t0:
      w.s(t0, Fl.Code.split{q, a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.split(ls, q, a, d0), c, B, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, hc, w), hp => rc => u.split(d0, B, ls, q, a, hp, rc)), +w8 => {==})
    case Fl.Code.unpair{+a, +c} t0:
      w.s(t0, Fl.Code.unpair{a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.unpair(ls, a, d0), c, B, d0, Rc.Levels.more(ls, 3n, m), 3n+m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks, hc, w), hp => rc => u.unpair(d0, B, ls, a, hp, rc)), +w8 => {==})
    case Fl.Code.pair{+q, +a, +c} t0:
      w.s(t0, Fl.Code.pair{q, a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.pair(ls, q, a, d0), c, B, d0, Rc.Levels.more(ls, 2n, m), 2n+m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, hc, w), hp => rc => u.pair(d0, B, ls, q, a, hp, rc)), +w8 => {==})
    case Fl.Code.data{+a, +c} t0:
      w.s(t0, Fl.Code.data{a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.data(ls, a, d0), c, B, d0, ls, m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, w), hp => rc => u.data(d0, B, ls, a, hp, rc)), +w8 => {==})
    case Fl.Code.rfl{+a, +c} t0:
      w.s(t0, Fl.Code.rfl{a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.rfl(ls, a, d0), c, B, d0, ls, m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, w), hp => rc => u.rfl(d0, B, ls, a, hp, rc)), +w8 => {==})
    case Fl.Code.mat{+a, +k, +c, +d} t0:
      w.s(t0, Fl.Code.mat{a, k, c, d}, B, d0, ls, m, ks, h, hs => w.two(Rc.Is.mat(ls, a, k, d0), c, d, B, d0, ls, m, ls, m, ks, hs, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.mat(d0, B, ls, a, k, hp, rc, rd)), +w8 => {==})
    case Fl.Code.norm{+a, +c} t0:
      w.s(t0, Fl.Code.norm{a, c}, B, d0, ls, m, ks, h, hs => w.one(Rc.Is.norm(ls, a, d0), c, B, d0, Rc.Levels.more(ls, 1n, m), 1n+m, ks, hs, hc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, hc, w), hp => rc => u.norm(d0, B, ls, a, hp, rc)), +w8 => {==})
    case Fl.Code.arm{+a, +k, +n0, +c, +o, +d} t0:
      w.s(t0, Fl.Code.arm{a, k, n0, c, o, d}, B, d0, ls, m, ks, h, hs =>
        sp4(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.three(d0), ls, m, ks), Q.T(Fs.Code.jumps(d0, B)), hs, +hp => +hc => +ho => +hd =>
          sp2(Fs.Code.jumps(c, B) && Fs.Code.jumps(o, B), Fs.Code.jumps(d, B), Q.T(Fs.Code.jumps(d0, B)), w, +wco => +wd =>
            sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(o, B), Q.T(Fs.Code.jumps(d0, B)), wco, +wc => +wo =>
              u.arm(d0, B, ls, a, k, n0, hp, walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks, hc, wc), walk(o, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, ho, wo), walk(d, Rc.Mode.same{}, B, Rc.Code.three(d0), ls, m, ks, hd, wd))))), +w8 => {==})
    case Fl.Code.more{+a, +c, +d} t0:
      w.s(t0, Fl.Code.more{a, c, d}, B, d0, ls, m, ks, h, hs => w.two(Rc.Is.more(ls, a, d0), c, d, B, d0, ls, m, ls, m, ks, hs, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.more(d0, B, ls, a, hp, rc, rd)), +w8 => {==})
    case Fl.Code.num{+t, +a, +c, +d} t0:
      w.s(t0, Fl.Code.num{t, a, c, d}, B, d0, ls, m, ks, h, hs => w.two(Rc.Is.num(ls, t, a, d0), c, d, B, d0, ls, m, ls, m, ks, hs, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.num(d0, B, ls, t, a, hp, rc, rd)), +w8 => {==})
    case Fl.Code.test{+r, +a, +b, +c, +d} t0:
      w.s(t0, Fl.Code.test{r, a, b, c, d}, B, d0, ls, m, ks, h, hs => w.two(Rc.Is.test(ls, r, a, b, d0), c, d, B, d0, ls, m, ls, m, ks, hs, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.test(d0, B, ls, r, a, b, hp, rc, rd)), +w8 => {==})
    case Fl.Code.len{+a, +c, +d} t0:
      w.s(t0, Fl.Code.len{a, c, d}, B, d0, ls, m, ks, h, hs => g.len(Rc.Mode.near(ls, a, d0, m), B, ls, m, ks, a, c, d, d0, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(c, t9, B, d9, l9, m9, k9, h9, w9)), (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(d, t9, B, d9, l9, m9, k9, h9, w9)), {==}, hs, w), +w8 => {==})
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      w.two(Rc.Is.at(ls, a, b, b2, d0), c, d, B, d0, Rc.Levels.more(ls, 1n, m), 1n+m, ls, m, ks, h, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.at(d0, B, ls, a, b, b2, hp, rc, rd))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp3(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Out(Rc.Mode.wrap{Rc.Wrap{None{}, got, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h, _ => +hc => +hd =>
        sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Out(Rc.Mode.wrap{Rc.Wrap{None{}, got, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), w, +wc => +wd =>
          (walk(c, Rc.Mode.same{}, B, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, hc, wc), walk(d, Rc.Mode.same{}, B, f9, zs, z, ks, hd, wd))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      +nw = {Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}} : Rc.Mode}
      sp4(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, nw, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h, _ => +ha => +hc => +hd =>
        sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), w, +wc => +wd =>
          w.at(B, d0, f9, zs, a, b, b2, ha, walk(c, nw, B, d0, Rc.Levels.add(ls, None{}), m, ks, hc, wc), walk(d, Rc.Mode.same{}, B, Rc.Code.two(f9), zs, z, ks, hd, wd))))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      w.two(Rc.Is.put(ls, a, b, b2, x, d0), c, d, B, d0, Rc.Levels.more(ls, 1n, m), 1n+m, ls, m, ks, h, w, hc => wc => walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, hc, wc), hd => wd => walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, hd, wd), hp => rc => rd => u.put(d0, B, ls, a, b, b2, x, hp, rc, rd))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp4(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h, _ => _ => +hc => +hd =>
        sp2(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), w, +wc => +wd =>
          (walk(c, Rc.Mode.same{}, B, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, hc, wc), walk(d, Rc.Mode.same{}, B, f9, zs, z, ks, hd, wd))))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      sp3(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{}, Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h, _ => +hf => _ => K.ff(Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), hf))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{v9, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h)
    case Fl.Code.ret{+a} t0:
      w.s(t0, Fl.Code.ret{a}, B, d0, ls, m, ks, h, hs => u.ret(d0, B, ls, a, hs), +w8 => {==})
    case Fl.Code.eval{+a} t0:
      w.s(t0, Fl.Code.eval{a}, B, d0, ls, m, ks, h, hs => u.eval(d0, B, ls, a, hs), +w8 => {==})
    case Fl.Code.app{+q, +a, +b} t0:
      w.s(t0, Fl.Code.app{q, a, b}, B, d0, ls, m, ks, h, hs => u.app(d0, B, ls, q, a, b, hs), +w8 => {==})
    case Fl.Code.apply{+q, +a, +b} t0:
      w.s(t0, Fl.Code.apply{q, a, b}, B, d0, ls, m, ks, h, hs => u.apply(d0, B, ls, q, a, b, hs), +w8 => {==})
    case Fl.Code.jump{+f, +l} t0:
      w.s(t0, Fl.Code.jump{f, l}, B, d0, ls, m, ks, h, hs => u.jump(d0, B, ls, f, l, hs, w), +w8 => {==})
    case Fl.Code.min{+a, +b} t0:
      w.s(t0, Fl.Code.min{a, b}, B, d0, ls, m, ks, h, hs => u.min(d0, B, ls, a, b, hs), +w8 => {==})
    case Fl.Code.stuck{} t0:
      w.s(t0, Fl.Code.stuck{}, B, d0, ls, m, ks, h, hs => u.stuck(d0, B, ls, hs), +w8 => {==})
