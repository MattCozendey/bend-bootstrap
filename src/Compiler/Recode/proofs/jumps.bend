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
    case Rc.Mode.wrap{Rc.Wrap{_, _, _, _, _, _, _, _, +f, _, _}}:
      K.P2(Q.T(Fs.Code.jumps(d, B)), Q.T(Fs.Code.jumps(f, B)))

def lens(+ls: Rc.Levels(), as: Y.Atms(), bs: Y.Atms(), +t: Q.T(Rc.Atoms.are(ls, as, bs))) -> {List.length(&2, Fl.Atom, as) == List.length(&2, Fl.Atom, bs) : Nat}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Atom, r), List.length(&2, Fl.Atom, s), lens(ls, r, s, K.and.r(Rc.Atom.is(ls, a, b), Rc.Atoms.are(ls, r, s), t)))
    case Nil{} Con{_, +s}:
      K.ff({0n == 1n+List.length(&2, Fl.Atom, s) : Nat}, t)
    case Con{_, +r} Nil{}:
      K.ff({1n+List.length(&2, Fl.Atom, r) == 0n : Nat}, t)

def u.at(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +a: Fl.Atom, +b: Fl.Atom, +b2: Fl.Atom, h: Q.T(Rc.Is.at(ls, a, b, b2, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B)), wd: Q.T(Fs.Code.jumps(Rc.Code.two(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.at(d0, ls, a, b, b2, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +a1 => +b1 => +b21 => +c2 => +d2 => +t0 => wc => wd => 
    K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc, wd))(wc)(wd)

def u.op(d0: Fl.Code, +B: Bls(), +ls: Rc.Levels(), +o: Fl.Op, h: Q.T(Rc.Is.op(ls, o, d0)), wc: Q.T(Fs.Code.jumps(Rc.Code.one(d0), B))) -> Q.T(Fs.Code.jumps(d0, B)):
  Is.op(d0, ls, o, D => (@wc: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), h, +o1 => +c2 => +t0 => wc => wc)(wc)

# The walk
# --------

def Go(+c: Fl.Code, +B: Bls()) -> Type:
  @+t: Rc.Mode -> @+d: Fl.Code -> @+ls: Rc.Levels() -> @+m: Nat -> @+ks: Rc.Seens() -> @+h: Q.T(Rc.Same.code(c, t, d, ls, m, ks)) -> @+w: Q.T(Fs.Code.jumps(c, B)) -> Out(t, d, B)

def len.both(+B: Bls(), +a2: Fl.Atom, +f: Fl.Code, +d1: Fl.Code, +d2: Fl.Code, r: K.P2(Q.T(Fs.Code.jumps(d1, B)), Q.T(Fs.Code.jumps(f, B))), w2: Q.T(Fs.Code.jumps(d2, B))) -> Q.T(Fs.Code.jumps(d1, B) && (Fs.Code.jumps(f, B) && Fs.Code.jumps(d2, B))):
  match r:
    case Tuple{r1, r2}:
      K.and.i(Fs.Code.jumps(d1, B), Fs.Code.jumps(f, B) && Fs.Code.jumps(d2, B), r1, K.and.i(Fs.Code.jumps(f, B), Fs.Code.jumps(d2, B), r2, w2))

def g.len(mo: Maybe<&2, Rc.Wrap>, +B: Bls(), +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +a: Fl.Atom, +c: Fl.Code, +d: Fl.Code, +d0: Fl.Code, ihc: Go(c, B), ihd: Go(d, B), q: {Rc.Mode.near(ls, a, d0, m) == mo : Maybe<&2, Rc.Wrap>}, +h: Q.T(Rc.Near.if(mo, u => Rc.Is.len(ls, a, d0) && (Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), w => Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks))), +w0: Q.T(Fs.Code.jumps(c, B) && Fs.Code.jumps(d, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  match mo:
    case Some{+w}:
      Sh.near(d0, D2 => (@o12: Out(Rc.Mode.wrap{w}, Rc.Code.one(D2), B) -> @o22: Q.T(Fs.Code.jumps(Rc.Code.two(Rc.Code.two(D2)), B)) -> Q.T(Fs.Code.jumps(D2, B))), ls, a, m, w, q, +b => +k => +x => +d1 => +a2 => +f => +d22 => +t => +u2 => o12 => o22 => len.both(B, a2, f, d1, d22, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u2) : Out(Rc.Mode.wrap{_}, d1, B); o12), o22), +b => +k => +x => +v0 => +d1 => +a2 => +f => +d22 => +t => +u2 => o12 => o22 => len.both(B, a2, f, d1, d22, (%Equal.sym(Rc.Wrap, Rc.Wrap.start(Some{v0}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Rc.Levels.more(ls, 1n, m), 1n+m), w, u2) : Out(Rc.Mode.wrap{_}, d1, B); o12), o22))(ihc(Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), h), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w0)))(ihd(Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks, K.and.r(Rc.Same.code(c, Rc.Mode.wrap{w}, Rc.Code.one(d0), Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(Rc.Code.two(d0)), ls, m, ks), h), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w0)))
    case None{}:
      Is.len(d0, ls, a, D => (@wc2: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> @wd2: Q.T(Fs.Code.jumps(Rc.Code.two(D), B)) -> Q.T(Fs.Code.jumps(D, B))), K.and.l(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), h), +a1 => +c2 => +d2 => +t0 => wc2 => wd2 => K.and.i(Fs.Code.jumps(c2, B), Fs.Code.jumps(d2, B), wc2, wd2))(ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w0)))(ihd(Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.len(ls, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w0)))

def g.op(z: Bool, +B: Bls(), +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +o: Fl.Op, +c: Fl.Code, +d0: Fl.Code, ihc: Go(c, B), +q: {Rc.Is.op(ls, o, d0) == z : Bool}, +h: Q.T(Rc.Bool.if(z, u => Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m)), u => Rc.Op.is_plain(o) && Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks))), +w0: Q.T(Fs.Code.jumps(c, B))) -> Q.T(Fs.Code.jumps(d0, B)):
  match z:
    case True{}:
      u.op(d0, B, ls, o, q, ihc(Rc.Mode.same{}, Rc.Code.one(d0), Rc.Levels.add(ls, Some{m}), 1n+m, Rc.Seens.next(ks, d0, m), h, w0))
    case False{}:
      ihc(Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks, K.and.r(Rc.Op.is_plain(o), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Rc.Seens.find(ks, ls, o)), m, ks), h), w0)

def walk(c0: Fl.Code, t: Rc.Mode, +B: Bls(), +d0: Fl.Code, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +h: Q.T(Rc.Same.code(c0, t, d0, ls, m, ks)), +w: Q.T(Fs.Code.jumps(c0, B))) -> Out(t, d0, B):
  match c0 t:
    case Fl.Code.op{+o0, +c} Rc.Mode.same{}:
      g.op(Rc.Is.op(ls, o0, d0), B, ls, m, ks, o0, c, d0, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(c, t9, B, d9, l9, m9, k9, h9, w9)), {==}, h, w)
    case Fl.Code.op{+o0, +c} Rc.Mode.wrap{Rc.Wrap{+v9, +got, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      {\{Tuple: r12 => r2 => (r12, u.op(f9, B, zs, o0, K.and.l(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), h), r2)); \{}} : @r3: K.P2(Q.T(Fs.Code.jumps(d0, B)), Q.T(Fs.Code.jumps(Rc.Code.one(f9), B))) -> K.P2(Q.T(Fs.Code.jumps(d0, B)), Q.T(Fs.Code.jumps(f9, B)))}(walk(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, B, d0, Rc.Levels.add(ls, None{}), m, ks, K.and.r(Rc.Is.op(zs, o0, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{v9, got, a9, x9, n9, Rc.Wrap.sub(n9, s9, l9, o0), Rc.Wrap.and(s9, x9, ls, i9, l9, o0), 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), h), w))
    case Fl.Code.push{+f, +l, +c} Rc.Mode.same{}:
      Is.push(d0, ls, f, l, D => (@wc2: Q.T(Fs.Code.jumps(Rc.Code.one(D), B)) -> Q.T(Fs.Code.jumps(D, B))), K.and.l(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), +f1 => +l1 => +c2 => +t0 => wc2 => wc2)(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.r(Rc.Is.push(ls, f, l, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), w))
    case Fl.Code.push{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.open{+a, +c} Rc.Mode.same{}:
      Is.open(d0, ls, a, D2 => (@wc3: Q.T(Fs.Code.jumps(Rc.Code.one(D2), B)) -> Q.T(Fs.Code.jumps(D2, B))), K.and.l(Rc.Is.open(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +a1 => +c22 => +t02 => wc3 => wc3)(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, K.and.r(Rc.Is.open(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), w))
    case Fl.Code.open{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.split{+q, +a, +c} Rc.Mode.same{}:
      Is.split(d0, ls, q, a, D3 => (@wc4: Q.T(Fs.Code.jumps(Rc.Code.one(D3), B)) -> Q.T(Fs.Code.jumps(D3, B))), K.and.l(Rc.Is.split(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +q1 => +a12 => +c23 => +t03 => wc4 => wc4)(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, K.and.r(Rc.Is.split(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), w))
    case Fl.Code.split{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.unpair{+a, +c} Rc.Mode.same{}:
      Is.unpair(d0, ls, a, D4 => (@wc5: Q.T(Fs.Code.jumps(Rc.Code.one(D4), B)) -> Q.T(Fs.Code.jumps(D4, B))), K.and.l(Rc.Is.unpair(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks), h), +a13 => +c24 => +t04 => wc5 => wc5)(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks, K.and.r(Rc.Is.unpair(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 3n, m), 3n+m, ks), h), w))
    case Fl.Code.unpair{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.pair{+q, +a, +c} Rc.Mode.same{}:
      Is.pair(d0, ls, q, a, D5 => (@wc6: Q.T(Fs.Code.jumps(Rc.Code.one(D5), B)) -> Q.T(Fs.Code.jumps(D5, B))), K.and.l(Rc.Is.pair(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), +q12 => +a14 => +c25 => +t05 => wc6 => wc6)(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks, K.and.r(Rc.Is.pair(ls, q, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 2n, m), 2n+m, ks), h), w))
    case Fl.Code.pair{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.data{+a, +c} Rc.Mode.same{}:
      Is.data(d0, ls, a, D6 => (@wc7: Q.T(Fs.Code.jumps(Rc.Code.one(D6), B)) -> Q.T(Fs.Code.jumps(D6, B))), K.and.l(Rc.Is.data(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), +a15 => +c26 => +t06 => wc7 => wc7)(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.r(Rc.Is.data(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), w))
    case Fl.Code.data{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.rfl{+a, +c} Rc.Mode.same{}:
      Is.rfl(d0, ls, a, D7 => (@wc8: Q.T(Fs.Code.jumps(Rc.Code.one(D7), B)) -> Q.T(Fs.Code.jumps(D7, B))), K.and.l(Rc.Is.rfl(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), +a16 => +c27 => +t07 => wc8 => wc8)(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.r(Rc.Is.rfl(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), h), w))
    case Fl.Code.rfl{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.mat{+a, +k, +c, +d} Rc.Mode.same{}:
      Is.mat(d0, ls, a, k, D8 => (@wc9: Q.T(Fs.Code.jumps(Rc.Code.one(D8), B)) -> @wd2: Q.T(Fs.Code.jumps(Rc.Code.two(D8), B)) -> Q.T(Fs.Code.jumps(D8, B))), K.and.l(Rc.Is.mat(ls, a, k, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a17 => +k1 => +c28 => +d2 => +t08 => wc9 => wd2 => K.and.i(Fs.Code.jumps(c28, B), Fs.Code.jumps(d2, B), wc9, wd2))(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.mat(ls, a, k, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))(walk(d, t, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.mat(ls, a, k, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.mat{_, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.norm{+a, +c} Rc.Mode.same{}:
      Is.norm(d0, ls, a, D9 => (@wc10: Q.T(Fs.Code.jumps(Rc.Code.one(D9), B)) -> Q.T(Fs.Code.jumps(D9, B))), K.and.l(Rc.Is.norm(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), h), +a18 => +c29 => +t09 => wc10 => wc10)(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K.and.r(Rc.Is.norm(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), h), w))
    case Fl.Code.norm{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.arm{+a, +k, +n0, +c, +o, +d} Rc.Mode.same{}:
      Is.arm(d0, ls, a, k, n0, D10 => (@wc11: Q.T(Fs.Code.jumps(Rc.Code.one(D10), B)) -> @wo2: Q.T(Fs.Code.jumps(Rc.Code.two(D10), B)) -> @wd3: Q.T(Fs.Code.jumps(Rc.Code.three(D10), B)) -> Q.T(Fs.Code.jumps(D10, B))), K.and.l(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h), +a19 => +k12 => +n01 => +c210 => +o2 => +d22 => +t010 => wc11 => wo2 => wd3 => K.and.i(Fs.Code.jumps(c210, B) && Fs.Code.jumps(o2, B), Fs.Code.jumps(d22, B), K.and.i(Fs.Code.jumps(c210, B), Fs.Code.jumps(o2, B), wc11, wo2), wd3))(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(o, B), K.and.l(Fs.Code.jumps(c, B) && Fs.Code.jumps(o, B), Fs.Code.jumps(d, B), w))))(walk(o, t, B, Rc.Code.two(d0), ls, m, ks, K.and.l(Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks), K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h))), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(o, B), K.and.l(Fs.Code.jumps(c, B) && Fs.Code.jumps(o, B), Fs.Code.jumps(d, B), w))))(walk(d, t, B, Rc.Code.three(d0), ls, m, ks, K.and.r(Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks), K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks)), K.and.r(Rc.Is.arm(ls, a, k, n0, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks) && (Rc.Same.code(o, t, Rc.Code.two(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.three(d0), ls, m, ks))), h))), K.and.r(Fs.Code.jumps(c, B) && Fs.Code.jumps(o, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.arm{_, _, _, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.more{+a, +c, +d} Rc.Mode.same{}:
      Is.more(d0, ls, a, D11 => (@wc12: Q.T(Fs.Code.jumps(Rc.Code.one(D11), B)) -> @wd4: Q.T(Fs.Code.jumps(Rc.Code.two(D11), B)) -> Q.T(Fs.Code.jumps(D11, B))), K.and.l(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a110 => +c211 => +d23 => +t011 => wc12 => wd4 => K.and.i(Fs.Code.jumps(c211, B), Fs.Code.jumps(d23, B), wc12, wd4))(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))(walk(d, t, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.more(ls, a, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.more{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.num{+t, +a, +c, +d} Rc.Mode.same{}:
      Is.num(d0, ls, t, a, D12 => (@wc13: Q.T(Fs.Code.jumps(Rc.Code.one(D12), B)) -> @wd5: Q.T(Fs.Code.jumps(Rc.Code.two(D12), B)) -> Q.T(Fs.Code.jumps(D12, B))), K.and.l(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h), +t1 => +a111 => +c212 => +d24 => +t012 => wc13 => wd5 => K.and.i(Fs.Code.jumps(c212, B), Fs.Code.jumps(d24, B), wc13, wd5))(walk(c, Rc.Mode.same{}, B, Rc.Code.one(d0), ls, m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))(walk(d, Rc.Mode.same{}, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.num(ls, t, a, d0), Rc.Same.code(c, Rc.Mode.same{}, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.num{_, _, _, _} Rc.Mode.wrap{+w8}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.test{+r, +a, +b, +c, +d} Rc.Mode.same{}:
      Is.test(d0, ls, r, a, b, D13 => (@wc14: Q.T(Fs.Code.jumps(Rc.Code.one(D13), B)) -> @wd6: Q.T(Fs.Code.jumps(Rc.Code.two(D13), B)) -> Q.T(Fs.Code.jumps(D13, B))), K.and.l(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +r1 => +a112 => +b1 => +c213 => +d25 => +t013 => wc14 => wd6 => K.and.i(Fs.Code.jumps(c213, B), Fs.Code.jumps(d25, B), wc14, wd6))(walk(c, t, B, Rc.Code.one(d0), ls, m, ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))(walk(d, t, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.test(ls, r, a, b, d0), Rc.Same.code(c, t, Rc.Code.one(d0), ls, m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.test{_, _, _, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.len{+a, +c, +d} Rc.Mode.same{}:
      g.len(Rc.Mode.near(ls, a, d0, m), B, ls, m, ks, a, c, d, d0, (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(c, t9, B, d9, l9, m9, k9, h9, w9)), (+t9 => +d9 => +l9 => +m9 => +k9 => +h9 => +w9 => walk(d, t9, B, d9, l9, m9, k9, h9, w9)), {==}, h, w)
    case Fl.Code.len{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.same{}:
      u.at(d0, B, ls, a, b, b2, K.and.l(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)), walk(d, t, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.at(ls, a, b, b2, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, _, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      (walk(c, Rc.Mode.same{}, B, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)), walk(d, Rc.Mode.same{}, B, f9, zs, z, ks, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.at{+a, +b, +b2, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      {\{Tuple: r13 => r22 => (r13, u.at(f9, B, zs, a, b, b2, K.and.l(Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h)), r22, walk(d, Rc.Mode.same{}, B, Rc.Code.two(f9), zs, z, ks, K.and.r(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), K.and.r(Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h))), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))); \{}} : @r4: K.P2(Q.T(Fs.Code.jumps(d0, B)), Q.T(Fs.Code.jumps(Rc.Code.one(f9), B))) -> K.P2(Q.T(Fs.Code.jumps(d0, B)), Q.T(Fs.Code.jumps(f9, B)))}(walk(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, B, d0, Rc.Levels.add(ls, None{}), m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks), Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks), K.and.r(Rc.Is.at(zs, a, b, b2, f9), Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Is.at(zs, a, b, b2, f9) && (Rc.Same.code(c, Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, 1n+l9, Rc.Code.one(f9), Rc.Levels.add(zs, Some{z}), 1n+z}}, d0, Rc.Levels.add(ls, None{}), m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, Rc.Code.two(f9), zs, z, ks))), h))), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.at{_, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{Some{v9}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h)
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.same{}:
      Is.put(d0, ls, a, b, b2, x, D14 => (@wc15: Q.T(Fs.Code.jumps(Rc.Code.one(D14), B)) -> @wd7: Q.T(Fs.Code.jumps(Rc.Code.two(D14), B)) -> Q.T(Fs.Code.jumps(D14, B))), K.and.l(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h), +a113 => +b12 => +b21 => +x1 => +c214 => +d26 => +t014 => wc15 => wd7 => K.and.i(Fs.Code.jumps(c214, B), Fs.Code.jumps(d26, B), wc15, wd7))(walk(c, t, B, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks, K.and.l(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))(walk(d, t, B, Rc.Code.two(d0), ls, m, ks, K.and.r(Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks), Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks), K.and.r(Rc.Is.put(ls, a, b, b2, x, d0), Rc.Same.code(c, t, Rc.Code.one(d0), Rc.Levels.more(ls, 1n, m), 1n+m, ks) && (Rc.Same.code(d, t, Rc.Code.two(d0), ls, m, ks)), h)), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.put{+a, +b, +b2, +x, +c, +d} Rc.Mode.wrap{Rc.Wrap{Some{+v9}, True{}, +a9, _, +n9, _, +i9, _, +f9, +zs, +z}}:
      (walk(c, Rc.Mode.same{}, B, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks, K.and.l(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h))), K.and.l(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)), walk(d, Rc.Mode.same{}, B, f9, zs, z, ks, K.and.r(Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks), Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks), K.and.r(Rc.Atom.is(ls, x, v9), Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), Rc.Atom.is(ls, x, v9) && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h))), K.and.r(Fs.Code.jumps(c, B), Fs.Code.jumps(d, B), w)))
    case Fl.Code.put{+a, +b, +b2, _, +c, +d} Rc.Mode.wrap{Rc.Wrap{None{}, True{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{None{}, True{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), K.and.l(False{}, Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks)), K.and.r(Rc.Wrap.is(ls, a9, n9, i9, a, b, b2), False{} && (Rc.Same.code(c, Rc.Mode.same{}, d0, Rc.Levels.add(ls, Some{m}), 1n+m, ks) && (Rc.Same.code(d, Rc.Mode.same{}, f9, zs, z, ks))), h)))
    case Fl.Code.put{_, _, _, _, _, _} Rc.Mode.wrap{Rc.Wrap{+v9, False{}, +a9, +x9, +n9, +s9, +i9, +l9, +f9, +zs, +z}}:
      K.ff(Out(Rc.Mode.wrap{Rc.Wrap{v9, False{}, a9, x9, n9, s9, i9, l9, f9, zs, z}}, d0, B), h)
    case Fl.Code.ret{+a} Rc.Mode.same{}:
      Is.ret(d0, ls, a, D16 => Q.T(Fs.Code.jumps(D16, B)), h, +a114 => +t016 => {==})
    case Fl.Code.ret{_} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.eval{+a} Rc.Mode.same{}:
      Is.eval(d0, ls, a, D17 => Q.T(Fs.Code.jumps(D17, B)), h, +a115 => +t017 => {==})
    case Fl.Code.eval{_} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.app{+q, +a, +b} Rc.Mode.same{}:
      Is.app(d0, ls, q, a, b, D18 => Q.T(Fs.Code.jumps(D18, B)), h, +q13 => +a116 => +b13 => +t018 => {==})
    case Fl.Code.app{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.apply{+q, +a, +b} Rc.Mode.same{}:
      Is.apply(d0, ls, q, a, b, D19 => Q.T(Fs.Code.jumps(D19, B)), h, +q14 => +a117 => +b14 => +t019 => {==})
    case Fl.Code.apply{_, _, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.jump{+f, +l} Rc.Mode.same{}:
      Is.jump(d0, ls, f, l, D15 => (@w2: Q.T(Fs.Code.jumps(Fl.Code.jump{f, l}, B)) -> Q.T(Fs.Code.jumps(D15, B))), h, +f12 => +l12 => +t015 => w2 => (%Sam.fn.eq(f, f12, K.and.l(Nt.Fn.is_eq(f, f12), Rc.Atoms.are(ls, l, l12), t015)) : Q.T(Fs.Block.takes(Fl.Block.find(B, _), List.length(&2, Fl.Atom, l12))); %lens(ls, l, l12, K.and.r(Nt.Fn.is_eq(f, f12), Rc.Atoms.are(ls, l, l12), t015)) : Q.T(Fs.Block.takes(Fl.Block.find(B, f), _)); w2))(w)
    case Fl.Code.jump{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.min{+a, +b} Rc.Mode.same{}:
      Is.min(d0, ls, a, b, D20 => Q.T(Fs.Code.jumps(D20, B)), h, +a118 => +b15 => +t020 => {==})
    case Fl.Code.min{_, _} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
    case Fl.Code.stuck{} Rc.Mode.same{}:
      Is.stuck(d0, D21 => Q.T(Fs.Code.jumps(D21, B)), h, +t021 => {==})
    case Fl.Code.stuck{} Rc.Mode.wrap{_}:
      K.ff(Out(t, d0, B), h)
