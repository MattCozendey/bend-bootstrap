import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../tail.bend as T
import ./model.bend as Md

# A state between two turns
# =========================

# the variables that a turn does not leave to the next one
type Other is Data:
  Other{next: U32, code: U32, pe: U32, pa: U32, pb: U32, pd: U32, xl: U32, xh: U32, yl: U32, yh: U32, rl: U32, rh: U32, many: U32, to: U32, ok: U32, u: U32, w: U32, fs: U32, fe: U32, fm: U32}

def Vars(z: T.Kept, o: Other) -> List<&2, U32>:
  match z o:
    case T.Kept{run, left, pc, fp, alt, sp, two, acc, _} Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}:
      [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm]

def Mem(z: T.Kept) -> Mm.Buffers:
  match z:
    case T.Kept{_, _, _, _, _, _, _, _, m}:
      m

# the end of a turn has the 28 variables
def Whole(e: R.End(), +z: T.Kept) -> Data:
  Sigma<&2, &2, Other, o => {e == Some{Me.St{Vars(z, o), Mem(z)}} : R.End()}>

def whole(e: R.End(), +z: T.Kept, h: T.Is(e, z)) -> Whole(e, z):
  match e:
    case Some{Me.St{[+run, +left, +pc, +next, +fp, +alt, +sp, +two, +acc, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm], +m}}:
      %K.some.inj(T.Kept, T.Kept{run, left, pc, fp, alt, sp, two, acc, m}, z, h) : Whole(Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}}, _)
      (Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, {==})
    case Some{Me.St{Nil{}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Nil{}, m}}, z), z, h)
    case Some{Me.St{Con{run, Nil{}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Nil{}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Nil{}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Nil{}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Nil{}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Nil{}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Nil{}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Nil{}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Nil{}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Nil{}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Nil{}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Nil{}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Nil{}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Nil{}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Nil{}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Nil{}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Nil{}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Nil{}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Nil{}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Nil{}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Nil{}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Nil{}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Nil{}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Nil{}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Nil{}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Nil{}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Nil{}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Nil{}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Nil{}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Nil{}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Nil{}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Nil{}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Nil{}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Nil{}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Nil{}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Nil{}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Nil{}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Nil{}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Nil{}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Nil{}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Nil{}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Nil{}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Nil{}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Nil{}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Con{fm, Con{x, more}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}:
      K.none.some(T.Kept, Whole(Some{Me.St{Con{run, Con{left, Con{pc, Con{next, Con{fp, Con{alt, Con{sp, Con{two, Con{acc, Con{code, Con{pe, Con{pa, Con{pb, Con{pd, Con{xl, Con{xh, Con{yl, Con{yh, Con{rl, Con{rh, Con{many, Con{to, Con{ok, Con{u, Con{w, Con{fs, Con{fe, Con{fm, Con{x, more}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, m}}, z), z, h)
    case None{}:
      K.none.some(T.Kept, Whole(None{}, z), z, h)

# c is in a dispatch between two turns, with the variables and the buffers of z, and may take b turns more
def Live(-c: Md.Cfg, +z: T.Kept, -b: Nat, -r: Md.Rest) -> Data:
  Sigma<&2, &2, Other, o => {c == Md.Cfg.on{Vars(z, o), Mem(z), b, r} : Md.Cfg}>

def Other.next(o: Other) -> U32:
  match o:
    case Other{next, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      next

# as Live, and no turn of this dispatch was taken yet
def Fresh(-c: Md.Cfg, +z: T.Kept, -b: Nat, -r: Md.Rest) -> Data:
  Sigma<&2, &2, Other, o => K.P2({Other.next(o) == 0 : U32}, {c == Md.Cfg.on{Vars(z, o), Mem(z), b, r} : Md.Cfg})>

def fresh.live(+c: Md.Cfg, +z: T.Kept, +b: Nat, +r: Md.Rest, h: Fresh(c, z, b, r)) -> Live(c, z, b, r):
  (+o, (_, e)) = h
  (o, e)
