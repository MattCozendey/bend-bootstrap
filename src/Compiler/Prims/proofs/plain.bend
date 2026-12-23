# Prims: the terms of numbers are plain
# =====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C

def bool(b: Bool) -> C.Pl(Sp.T.bool(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cmp(c: Cmp) -> C.Pl(Sp.T.cmp(c)):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def nat(n: Nat) -> C.Pl(Sp.T.nat(n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(C.plain(Sp.T.nat(p)), True{}, nat(p), {==})

def word(n: Nat, w: Word(n)) -> C.Pl(Sp.T.word(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          K.and.i(C.plain(Sp.T.bool(b)), Bool.and(C.plain(Sp.T.word(p, t)), True{}), bool(b), K.and.i(C.plain(Sp.T.word(p, t)), True{}, word(p, t), {==}))

def u32(x: U32) -> C.Pl(Sp.T.u32(x)):
  match x:
    case U32{+w}:
      K.and.i(C.plain(Sp.T.word(32n, w)), True{}, word(32n, w), {==})
