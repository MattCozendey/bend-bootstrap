import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Spirv/shared/memory.bend as Mm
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
      %K.some.inj(T.Kept, T.Kept{run, left, pc, fp, alt, sp, two, acc, m}, z, h) : Whole(e, _)
      (Other{next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm}, {==})
    case Some{Me.St{Nil{}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Nil{}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Nil{}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Nil{}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Nil{}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case Some{Me.St{Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, _}}:
      K.none.some(T.Kept, Whole(e, z), z, h)
    case None{}:
      K.none.some(T.Kept, Whole(e, z), z, h)

# c is in a dispatch between two turns, with the variables and the buffers of z, and may take b turns more
def Live(-c: Md.Cfg, +z: T.Kept, -b: Nat, -r: Md.Rest) -> Data:
  Sigma<&2, &2, Other, o => {c == Md.Cfg.on{Vars(z, o), Mem(z), b, r} : Md.Cfg}>
