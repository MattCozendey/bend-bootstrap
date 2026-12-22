# Kinds: the law
# ==============

import Base
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ./fine.bend as F
import ./book.bend as B

def Ks.code.fine(ds, i, n, s, h):
  F.run.fine(n, Nv.Book.code(ds), Sp.Book.begin(ds, i), s, B.book.k(ds), B.begin.wp(ds, i), h)
