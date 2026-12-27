# Prims: the terms of floats
# ==========================
#
# The value that `bend -o` writes for each type of float.bend, and that it is plain.

import Base
import ../../../Wasm/shared/shared/num/float.bend as Fl
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./plain.bend as P
import ./divide.bend as Dv

# Terms
# -----

def T.real(w: Nat, x: Fl.Float.Real<w>) -> Bk.Term:
  match x:
    case Fl.Float.Real{s, g, q}:
      Pg.Program.ctor(Pm.Name.fl_real(), [Sp.T.bool(s), Sp.T.word(w, g), Sp.T.u32(q)])

def T.class(w: Nat, c: Fl.Float.Class<w>) -> Bk.Term:
  match c:
    case Fl.Float.Class.nan{b}:
      Pg.Program.ctor(Pm.Name.fl_class_nan(), [Sp.T.bool(b)])
    case Fl.Float.Class.inf{b}:
      Pg.Program.ctor(Pm.Name.fl_class_inf(), [Sp.T.bool(b)])
    case Fl.Float.Class.zero{b}:
      Pg.Program.ctor(Pm.Name.fl_class_zero(), [Sp.T.bool(b)])
    case Fl.Float.Class.num{x}:
      Pg.Program.ctor(Pm.Name.fl_class_num(), [T.real(w, x)])

def T.out(n: Nat, o: Fl.Float.Out<n>) -> Bk.Term:
  match o:
    case Fl.Float.Out.val{w}:
      Pg.Program.ctor(Pm.Name.fl_out_val(), [Sp.T.word(n, w)])
    case Fl.Float.Out.nan{b}:
      Pg.Program.ctor(Pm.Name.fl_out_nan(), [Sp.T.bool(b)])

def T.dir(d: Fl.Float.Dir) -> Bk.Term:
  match d:
    case Fl.Float.Dir.nearest{}:
      Pg.Program.ctor(Pm.Name.fl_dir_nearest(), [])
    case Fl.Float.Dir.trunc{}:
      Pg.Program.ctor(Pm.Name.fl_dir_trunc(), [])
    case Fl.Float.Dir.ceil{}:
      Pg.Program.ctor(Pm.Name.fl_dir_ceil(), [])
    case Fl.Float.Dir.floor{}:
      Pg.Program.ctor(Pm.Name.fl_dir_floor(), [])

# a pair of two words, and one of a Bool and a word
def T.words(m: Nat, n: Nat, p: Word(m) & Word(n)) -> Bk.Term:
  (a, b) = p
  Sp.T.both(Sp.T.word(m, a), Sp.T.word(n, b))

def T.sign(n: Nat, p: Bool & Word(n)) -> Bk.Term:
  Dv.out(n, p)

# They are plain
# --------------

def one(-k: List<&2, Word(8n)>, +a: Bk.Term, h: C.Pl(a)) -> C.Pl(Pg.Program.ctor(k, [a])):
  K.and.i(C.plain(a), True{}, h, {==})

def two(-k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, h: C.Pl(a), g: C.Pl(b)) -> C.Pl(Pg.Program.ctor(k, [a, b])):
  K.and.i(C.plain(a), Bool.and(C.plain(b), True{}), h, K.and.i(C.plain(b), True{}, g, {==}))

def three(-k: List<&2, Word(8n)>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, h: C.Pl(a), g: C.Pl(b), i: C.Pl(c)) -> C.Pl(Pg.Program.ctor(k, [a, b, c])):
  K.and.i(C.plain(a), Bool.and(C.plain(b), Bool.and(C.plain(c), True{})), h, K.and.i(C.plain(b), Bool.and(C.plain(c), True{}), g, K.and.i(C.plain(c), True{}, i, {==})))

def real(+w: Nat, x: Fl.Float.Real<w>) -> C.Pl(T.real(w, x)):
  match x:
    case Fl.Float.Real{+s, +g, +q}:
      three(Pm.Name.fl_real(), Sp.T.bool(s), Sp.T.word(w, g), Sp.T.u32(q), P.bool(s), P.word(w, g), P.u32(q))

def class(+w: Nat, c: Fl.Float.Class<w>) -> C.Pl(T.class(w, c)):
  match c:
    case Fl.Float.Class.nan{+b}:
      one(Pm.Name.fl_class_nan(), Sp.T.bool(b), P.bool(b))
    case Fl.Float.Class.inf{+b}:
      one(Pm.Name.fl_class_inf(), Sp.T.bool(b), P.bool(b))
    case Fl.Float.Class.zero{+b}:
      one(Pm.Name.fl_class_zero(), Sp.T.bool(b), P.bool(b))
    case Fl.Float.Class.num{+x}:
      one(Pm.Name.fl_class_num(), T.real(w, x), real(w, x))

def out(+n: Nat, o: Fl.Float.Out<n>) -> C.Pl(T.out(n, o)):
  match o:
    case Fl.Float.Out.val{+w}:
      one(Pm.Name.fl_out_val(), Sp.T.word(n, w), P.word(n, w))
    case Fl.Float.Out.nan{+b}:
      one(Pm.Name.fl_out_nan(), Sp.T.bool(b), P.bool(b))

def dir(d: Fl.Float.Dir) -> C.Pl(T.dir(d)):
  match d:
    case Fl.Float.Dir.nearest{}:
      {==}
    case Fl.Float.Dir.trunc{}:
      {==}
    case Fl.Float.Dir.ceil{}:
      {==}
    case Fl.Float.Dir.floor{}:
      {==}

def words(+m: Nat, +n: Nat, p: Word(m) & Word(n)) -> C.Pl(T.words(m, n, p)):
  match p:
    case Tuple{+a, +b}:
      two(Sp.Name.tuple(), Sp.T.word(m, a), Sp.T.word(n, b), P.word(m, a), P.word(n, b))

def sign(+n: Nat, p: Bool & Word(n)) -> C.Pl(T.sign(n, p)):
  match p:
    case Tuple{+a, +b}:
      two(Sp.Name.tuple(), Sp.T.bool(a), Sp.T.word(n, b), P.bool(a), P.word(n, b))
