import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/decode.bend as De
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma
import ./ks.bend as Ks
import ./raws.bend as Rw

# Decoding the words of the machine to its syntax tree
# ====================================================

# List and expression instruction helpers
# ---------------------------------------

def rev.cat(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +acc: List<&2, A>) ->
  {K.rev(A, K.app(A, xs, ys), acc) == K.rev(A, ys, K.rev(A, xs, acc)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      rev.cat(A, rest, ys, Con{x, acc})

def bin.ins.app(is_test: Bool, +o: Sx.Opc, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Bin.ins(is_test, o, x, y, ids, n, rest) == K.app(Sx.Ins, Tt.Bin.ins(is_test, o, x, y, ids, n, Nil{}), rest) : List<&2, Sx.Ins>}:
  match is_test:
    case True{}:
      {==}
    case False{}:
      {==}

def exp.ins.app(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Exp.ins(e, ids, n, rest) == K.app(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), rest) : List<&2, Sx.Ins>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +i1 = Tt.Place.ins(b, Tt.Exp.id(i, ids, n), ids, j)
      +i2 : Sx.Ins = Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}
      Equal.trans(List<&2, Sx.Ins>,
        Tt.Exp.ins(i, ids, n, Con{i1, Con{i2, rest}}),
        K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), Con{i1, Con{i2, rest}}),
        K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), rest),
        exp.ins.app(i, ids, n, Con{i1, Con{i2, rest}}),
        Equal.trans(List<&2, Sx.Ins>,
          K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), K.app(Sx.Ins, [i1, i2], rest)),
          K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), rest),
          K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), rest),
          Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), rest),
            K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), K.app(Sx.Ins, [i1, i2], rest)),
            K.app.assoc(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2], rest)),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
            K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), Tt.Exp.ins(i, ids, n, [i1, i2]),
            Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(i, ids, n, [i1, i2]), K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), exp.ins.app(i, ids, n, [i1, i2])))))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +u = Tt.Exp.next(y, j)
      +bi = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, Nil{})
      +bir = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest)
      +hbin = bin.ins.app(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest)
      +hy1 = Equal.trans(List<&2, Sx.Ins>,
        Tt.Exp.ins(y, ids, j, bir),
        K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bir),
        K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest),
        exp.ins.app(y, ids, j, bir),
        Equal.trans(List<&2, Sx.Ins>,
          K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bir),
          K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), K.app(Sx.Ins, bi, rest)),
          K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), xs), bir, K.app(Sx.Ins, bi, rest), hbin),
          Equal.trans(List<&2, Sx.Ins>,
            K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), K.app(Sx.Ins, bi, rest)),
            K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi), rest),
            K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest),
            Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi), rest),
              K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), K.app(Sx.Ins, bi, rest)),
              K.app.assoc(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi, rest)),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
              K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi), Tt.Exp.ins(y, ids, j, bi),
              Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(y, ids, j, bi), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi), exp.ins.app(y, ids, j, bi))))))
      Equal.trans(List<&2, Sx.Ins>,
        Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bir)),
        K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bir)),
        K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), rest),
        exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bir)),
        Equal.trans(List<&2, Sx.Ins>,
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bir)),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest)),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), rest),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), xs),
            Tt.Exp.ins(y, ids, j, bir), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest), hy1),
          Equal.trans(List<&2, Sx.Ins>,
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest)),
            K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi)), rest),
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), rest),
            Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi)), rest),
              K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), rest)),
              K.app.assoc(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi), rest)),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
              K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi)), Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)),
              Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)),
                K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi)), exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bi)))))))
    case Sh.Exp.ones{+x}:
      +i1 = Tt.Pure(Tt.Exp.next(x, n), Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, ids, n)])
      Equal.trans(List<&2, Sx.Ins>,
        Tt.Exp.ins(x, ids, n, Con{i1, rest}),
        K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Con{i1, rest}),
        K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), rest),
        exp.ins.app(x, ids, n, Con{i1, rest}),
        Equal.trans(List<&2, Sx.Ins>,
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), K.app(Sx.Ins, [i1], rest)),
          K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1]), rest),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), rest),
          Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1]), rest),
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), K.app(Sx.Ins, [i1], rest)),
            K.app.assoc(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1], rest)),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1]), Tt.Exp.ins(x, ids, n, [i1]),
            Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(x, ids, n, [i1]), K.app(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1]), exp.ins.app(x, ids, n, [i1])))))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +sel = Tt.Pure(Tt.Exp.next(y, j), Tt.Ty.word(), Sx.Opc.Select{}, [t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)])
      +tst = Tt.Test.ins(Tt.Exp.id(c, ids, n), ids, t)
      +hy : {Tt.Exp.ins(y, ids, j, Con{sel, rest}) == K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>,
          Tt.Exp.ins(y, ids, j, Con{sel, rest}),
          K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), Con{sel, rest}),
          K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest),
          exp.ins.app(y, ids, j, Con{sel, rest}),
          Equal.trans(List<&2, Sx.Ins>,
            K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), K.app(Sx.Ins, [sel], rest)),
            K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel]), rest),
            K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest),
            Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel]), rest),
              K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), K.app(Sx.Ins, [sel], rest)),
              K.app.assoc(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel], rest)),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
              K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel]), Tt.Exp.ins(y, ids, j, [sel]),
              Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(y, ids, j, [sel]), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel]), exp.ins.app(y, ids, j, [sel])))))
      +hx : {Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})) == K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>,
          Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, Con{sel, rest})),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest),
          exp.ins.app(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})),
          Equal.trans(List<&2, Sx.Ins>,
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, Con{sel, rest})),
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest)),
            K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), xs),
              Tt.Exp.ins(y, ids, j, Con{sel, rest}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest), hy),
            Equal.trans(List<&2, Sx.Ins>,
              K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest)),
              K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel])), rest),
              K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest),
              Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel])), rest),
                K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), K.app(Sx.Ins, Tt.Exp.ins(y, ids, j, [sel]), rest)),
                K.app.assoc(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel]), rest)),
              Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
                K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel])),
                Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])),
                Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])),
                  K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel])),
                  exp.ins.app(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])))))))
      +tail0 : List<&2, Sx.Ins> = Con{tst, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel]))}
      +tailr : List<&2, Sx.Ins> = Con{tst, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest}))}
      +ht : {tailr == K.app(Sx.Ins, tail0, rest) : List<&2, Sx.Ins>} =
        Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{tst, xs},
          Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})),
          K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest), hx)
      Equal.trans(List<&2, Sx.Ins>,
        Tt.Exp.ins(c, ids, n, tailr),
        K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tailr),
        K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, tail0), rest),
        exp.ins.app(c, ids, n, tailr),
        Equal.trans(List<&2, Sx.Ins>,
          K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tailr),
          K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), K.app(Sx.Ins, tail0, rest)),
          K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, tail0), rest),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), xs), tailr, K.app(Sx.Ins, tail0, rest), ht),
          Equal.trans(List<&2, Sx.Ins>,
            K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), K.app(Sx.Ins, tail0, rest)),
            K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0), rest),
            K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, tail0), rest),
            Equal.sym(List<&2, Sx.Ins>, K.app(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0), rest),
              K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), K.app(Sx.Ins, tail0, rest)),
              K.app.assoc(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0, rest)),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, xs, rest),
              K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0), Tt.Exp.ins(c, ids, n, tail0),
              Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(c, ids, n, tail0), K.app(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0), exp.ins.app(c, ids, n, tail0))))))
    case Sh.Exp.lane{}:
      {==}

def vars.make.app(k: Nat, +id: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Vars.make(k, id, rest) == K.app(Sx.Ins, Tt.Vars.make(k, id, Nil{}), rest) : List<&2, Sx.Ins>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{Sx.Ins.variable{id, Tt.Ty.to_var(), None{}}, xs},
        Tt.Vars.make(p, U32.inc(id), rest), K.app(Sx.Ins, Tt.Vars.make(p, U32.inc(id), Nil{}), rest), vars.make.app(p, U32.inc(id), rest))

def vars.clear.app(k: Nat, +id: U32, +zero: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Vars.clear(k, id, zero, rest) == K.app(Sx.Ins, Tt.Vars.clear(k, id, zero, Nil{}), rest) : List<&2, Sx.Ins>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{Sx.Ins.store{id, zero, False{}}, xs},
        Tt.Vars.clear(p, U32.inc(id), zero, rest), K.app(Sx.Ins, Tt.Vars.clear(p, U32.inc(id), zero, Nil{}), rest), vars.clear.app(p, U32.inc(id), zero, rest))

def code.blocks.app(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>) ->
  {Tt.Code.blocks(c, ids, n, m, j, t, rest) == K.app(Sx.Block, Tt.Code.blocks(c, ids, n, m, j, t, Nil{}), rest) : List<&2, Sx.Block>}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, e, d}:
      code.blocks.app(d, ids, Tt.Exp.next(e, n), m, j, t, rest)
    case Sh.Code.put{_, i, e, d}:
      code.blocks.app(d, ids, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), m, j, t, rest)
    case Sh.Code.if{+e, +a, +b, +d}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +ba = Tt.Tail.block(U32.add(l, 1), Tt.Code.body(a, ids, na, Tt.Tail.goto(l)))
      +bb = Tt.Tail.block(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l)))
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +rd0 : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +rdr : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, rest)}
      +hd : {rdr == K.app(Sx.Block, rd0, rest) : List<&2, Sx.Block>} =
        Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bd, xs},
          Tt.Code.blocks(d, ids, nd, m, j, t, rest), K.app(Sx.Block, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), rest), code.blocks.app(d, ids, nd, m, j, t, rest))
      +rb0 : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0)}
      +rbr : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr)}
      +hb : {rbr == K.app(Sx.Block, rb0, rest) : List<&2, Sx.Block>} =
        Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bb, xs},
          Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr), K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0), rest),
          Equal.trans(List<&2, Sx.Block>,
            Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr),
            K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rdr),
            K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0), rest),
            code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), rdr),
            Equal.trans(List<&2, Sx.Block>,
              K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rdr),
              K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rd0, rest)),
              K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0), rest),
              Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), xs), rdr, K.app(Sx.Block, rd0, rest), hd),
              Equal.trans(List<&2, Sx.Block>,
                K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rd0, rest)),
                K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0), rest),
                K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0), rest),
                Equal.sym(List<&2, Sx.Block>, K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0), rest),
                  K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rd0, rest)),
                  K.app.assoc(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0, rest)),
                Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, xs, rest),
                  K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0),
                  Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0),
                  Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0),
                    K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0), code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), rd0)))))))
      Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{ba, xs},
        Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rbr), K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0), rest),
        Equal.trans(List<&2, Sx.Block>,
          Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rbr),
          K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rbr),
          K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0), rest),
          code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), rbr),
          Equal.trans(List<&2, Sx.Block>,
            K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rbr),
            K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rb0, rest)),
            K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0), rest),
            Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), xs), rbr, K.app(Sx.Block, rb0, rest), hb),
            Equal.trans(List<&2, Sx.Block>,
              K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rb0, rest)),
              K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0), rest),
              K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0), rest),
              Equal.sym(List<&2, Sx.Block>, K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0), rest),
                K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), K.app(Sx.Block, rb0, rest)),
                K.app.assoc(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0, rest)),
              Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, xs, rest),
                K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0),
                Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0),
                Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0),
                  K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0), code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), rb0)))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +rd0 : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +rdr : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, rest)}
      +hd : {rdr == K.app(Sx.Block, rd0, rest) : List<&2, Sx.Block>} =
        Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bd, xs},
          Tt.Code.blocks(d, ids, nd, m, j, t, rest), K.app(Sx.Block, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), rest), code.blocks.app(d, ids, nd, m, j, t, rest))
      Equal.trans(List<&2, Sx.Block>,
        Tt.Code.blocks(cs, ids, na, l, l, t, rdr),
        K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rdr),
        K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, rd0), rest),
        code.blocks.app(cs, ids, na, l, l, t, rdr),
        Equal.trans(List<&2, Sx.Block>,
          K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rdr),
          K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), K.app(Sx.Block, rd0, rest)),
          K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, rd0), rest),
          Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), xs), rdr, K.app(Sx.Block, rd0, rest), hd),
          Equal.trans(List<&2, Sx.Block>,
            K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), K.app(Sx.Block, rd0, rest)),
            K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0), rest),
            K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, rd0), rest),
            Equal.sym(List<&2, Sx.Block>, K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0), rest),
              K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), K.app(Sx.Block, rd0, rest)),
              K.app.assoc(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0, rest)),
            Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, xs, rest),
              K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0),
              Tt.Code.blocks(cs, ids, na, l, l, t, rd0),
              Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(cs, ids, na, l, l, t, rd0),
                K.app(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0), code.blocks.app(cs, ids, na, l, l, t, rd0))))))
    case Sh.Code.case{+a, +cs}:
      +na = Tt.Code.next(a, n)
      +ba = Tt.Tail.block(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m)))
      +rc0 = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, Nil{})
      +rcr = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, rest)
      +hc = code.blocks.app(cs, ids, na, m, U32.inc(j), t, rest)
      Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{ba, xs},
        Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcr), K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0), rest),
        Equal.trans(List<&2, Sx.Block>,
          Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcr),
          K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rcr),
          K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0), rest),
          code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), rcr),
          Equal.trans(List<&2, Sx.Block>,
            K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rcr),
            K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), K.app(Sx.Block, rc0, rest)),
            K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0), rest),
            Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), xs), rcr, K.app(Sx.Block, rc0, rest), hc),
            Equal.trans(List<&2, Sx.Block>,
              K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), K.app(Sx.Block, rc0, rest)),
              K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0), rest),
              K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0), rest),
              Equal.sym(List<&2, Sx.Block>, K.app(Sx.Block, K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0), rest),
                K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), K.app(Sx.Block, rc0, rest)),
                K.app.assoc(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0, rest)),
              Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.app(Sx.Block, xs, rest),
                K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0),
                Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0),
                Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0),
                  K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0), code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), rc0)))))))

# Environment type facts
# ----------------------

def TypesOk(+e: De.Env) -> Data:
  K.P2({De.Env.type(e, 2) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>},
    K.P2({De.Env.type(e, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>},
      K.P2({De.Env.type(e, 4) == Some{Tt.Ty.three()} : Maybe<&2, Sx.Ty>},
        K.P2({De.Env.type(e, 9) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>},
          K.P2({De.Env.type(e, 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>},
            {De.Env.type(e, 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>})))))

def types.t2(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 2) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{h, _}:
      h

def types.t3(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{_, Tuple{h, _}}:
      h

def types.t4(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 4) == Some{Tt.Ty.three()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{_, Tuple{_, Tuple{h, _}}}:
      h

def types.t9(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 9) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{h, _}}}}:
      h

def types.t10(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{h, _}}}}}:
      h

def types.t11(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>}:
  match te:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}}:
      h

def env.with_globals.type(e: De.Env, +gs: List<&2, Sx.Global>, +t: U32) -> {De.Env.type(Rw.Env.with_globals(e, gs), t) == De.Env.type(e, t) : Maybe<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env0.type(+t: U32) -> {De.Env.type(Rw.Env0(), t) == De.Env.type(Rw.head.env0(), t) : Maybe<&2, Sx.Ty>}:
  Equal.trans(Maybe<&2, Sx.Ty>,
    De.Env.type(Rw.Env.with_globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()), t),
    De.Env.type(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), t),
    De.Env.type(Rw.head.env0(), t),
    env.with_globals.type(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals(), t),
    Rw.env.with_consts.type(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), t))

def head.env0.t2() -> {De.Env.type(Rw.head.env0(), 2) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t3() -> {De.Env.type(Rw.head.env0(), 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t4() -> {De.Env.type(Rw.head.env0(), 4) == Some{Tt.Ty.three()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t9() -> {De.Env.type(Rw.head.env0(), 9) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t10() -> {De.Env.type(Rw.head.env0(), 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  {==}

def head.env0.t11() -> {De.Env.type(Rw.head.env0(), 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>}:
  {==}

def env0.types() -> TypesOk(Rw.Env0()):
  (Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 2), De.Env.type(Rw.head.env0(), 2), Some{Tt.Ty.bool()}, env0.type(2), head.env0.t2()),
   (Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 3), De.Env.type(Rw.head.env0(), 3), Some{Tt.Ty.word()}, env0.type(3), head.env0.t3()),
    (Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 4), De.Env.type(Rw.head.env0(), 4), Some{Tt.Ty.three()}, env0.type(4), head.env0.t4()),
     (Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 9), De.Env.type(Rw.head.env0(), 9), Some{Tt.Ty.to_word()}, env0.type(9), head.env0.t9()),
      (Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 10), De.Env.type(Rw.head.env0(), 10), Some{Tt.Ty.to_var()}, env0.type(10), head.env0.t10()),
       Equal.trans(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), 11), De.Env.type(Rw.head.env0(), 11), Some{Tt.Ty.main()}, env0.type(11), head.env0.t11()))))))

# Single-step lemmas for De.Funs.step
# -----------------------------------

def step.block.code(code: List<&2, Sx.Ins>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +done: List<&2, Sx.Fun>, +ins: Sx.Ins) ->
  {De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, De.Line.code{ins}) ==
   Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{ins, code}, Sx.Merge.none{}}, done}} : Maybe<&2, De.Funs>}:
  match code:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def step.block.merge(code: List<&2, Sx.Ins>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +done: List<&2, Sx.Fun>, +mg: Sx.Merge) ->
  {De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, De.Line.merge{mg}) ==
   Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}} : Maybe<&2, De.Funs>}:
  match code:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def step.block.end(code: List<&2, Sx.Ins>, mg: Sx.Merge, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +done: List<&2, Sx.Fun>, +end: Sx.Term) ->
  {De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}, De.Line.end{end}) ==
   Some{De.Funs{De.Open.fun{r, ty, ps, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs}}, done}} : Maybe<&2, De.Funs>}:
  match code mg:
    case Nil{} Sx.Merge.none{}:
      {==}
    case Nil{} Sx.Merge.selection{_}:
      {==}
    case Nil{} Sx.Merge.loop{_, _}:
      {==}
    case Con{_, _} Sx.Merge.none{}:
      {==}
    case Con{_, _} Sx.Merge.selection{_}:
      {==}
    case Con{_, _} Sx.Merge.loop{_, _}:
      {==}

def step.fun.label(bs: List<&2, Sx.Block>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +done: List<&2, Sx.Fun>, +lbl: U32) ->
  {De.Funs.step(De.Funs{De.Open.fun{r, ty, ps, bs}, done}, De.Line.label{lbl}) ==
   Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Nil{}, Sx.Merge.none{}}, done}} : Maybe<&2, De.Funs>}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def funs.go.code(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +ins: Sx.Ins,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, e0) == Some{De.Line.code{ins}} : Maybe<&2, De.Line>}) ->
  {De.Funs.go(Con{De.Raw{o, xs}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{ins, code}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  %Equal.sym(Bool, De.Opc.is_note(o), False{}, hn) :
    {De.Funs.go(rest, Bool.pick(Maybe<&2, De.Funs>, _, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}},
      Maybe.bind(&2, De.Line, De.Funs, De.Line.of(o, xs, e0), l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, l))), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{ins, code}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  %Equal.sym(Maybe<&2, De.Line>, De.Line.of(o, xs, e0), Some{De.Line.code{ins}}, hl) :
    {De.Funs.go(rest, Maybe.bind(&2, De.Line, De.Funs, _, l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, l)), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{ins, code}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  Equal.cong(Maybe<&2, De.Funs>, Maybe<&2, List<&2, Sx.Fun>>, fs => De.Funs.go(rest, fs, e0),
    De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, De.Line.code{ins}),
    Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{ins, code}, Sx.Merge.none{}}, done}},
    step.block.code(code, r, ty, ps, bs, lbl, done, ins))

def funs.go.merge(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +mg: Sx.Merge,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, e0) == Some{De.Line.merge{mg}} : Maybe<&2, De.Line>}) ->
  {De.Funs.go(Con{De.Raw{o, xs}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  %Equal.sym(Bool, De.Opc.is_note(o), False{}, hn) :
    {De.Funs.go(rest, Bool.pick(Maybe<&2, De.Funs>, _, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}},
      Maybe.bind(&2, De.Line, De.Funs, De.Line.of(o, xs, e0), l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, l))), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  %Equal.sym(Maybe<&2, De.Line>, De.Line.of(o, xs, e0), Some{De.Line.merge{mg}}, hl) :
    {De.Funs.go(rest, Maybe.bind(&2, De.Line, De.Funs, _, l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, l)), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  Equal.cong(Maybe<&2, De.Funs>, Maybe<&2, List<&2, Sx.Fun>>, fs => De.Funs.go(rest, fs, e0),
    De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}, De.Line.merge{mg}),
    Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}},
    step.block.merge(code, r, ty, ps, bs, lbl, done, mg))

def funs.go.end(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +mg: Sx.Merge, +done: List<&2, Sx.Fun>, +e0: De.Env, +end: Sx.Term,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, e0) == Some{De.Line.end{end}} : Maybe<&2, De.Line>}) ->
  {De.Funs.go(Con{De.Raw{o, xs}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  %Equal.sym(Bool, De.Opc.is_note(o), False{}, hn) :
    {De.Funs.go(rest, Bool.pick(Maybe<&2, De.Funs>, _, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}},
      Maybe.bind(&2, De.Line, De.Funs, De.Line.of(o, xs, e0), l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}, l))), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  %Equal.sym(Maybe<&2, De.Line>, De.Line.of(o, xs, e0), Some{De.Line.end{end}}, hl) :
    {De.Funs.go(rest, Maybe.bind(&2, De.Line, De.Funs, _, l => De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}, l)), e0) ==
     De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
  Equal.cong(Maybe<&2, De.Funs>, Maybe<&2, List<&2, Sx.Fun>>, fs => De.Funs.go(rest, fs, e0),
    De.Funs.step(De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}, De.Line.end{end}),
    Some{De.Funs{De.Open.fun{r, ty, ps, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs}}, done}},
    step.block.end(code, mg, r, ty, ps, bs, lbl, done, end))

def funs.go.label(+lbl: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +done: List<&2, Sx.Fun>, +e0: De.Env) ->
  {De.Funs.go(Con{De.Raw{Sx.Opc.Label{}, [lbl]}, rest}, Some{De.Funs{De.Open.fun{r, ty, ps, bs}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  Equal.cong(Maybe<&2, De.Funs>, Maybe<&2, List<&2, Sx.Fun>>, fs => De.Funs.go(rest, fs, e0),
    De.Funs.step(De.Funs{De.Open.fun{r, ty, ps, bs}, done}, De.Line.label{lbl}),
    Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Nil{}, Sx.Merge.none{}}, done}},
    step.fun.label(bs, r, ty, ps, done, lbl))

# Line.of helpers
# ---------------

def line.of.select(+n: U32, +c: U32, +x: U32, +y: U32, +e0: De.Env, +ht3: {De.Env.type(e0, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {De.Line.of(Sx.Opc.Select{}, [3, n, c, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y])}} : Maybe<&2, De.Line>}:
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) :
    {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Select{}, [c, x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y])}} : Maybe<&2, De.Line>}
  {==}

def line.of.bin.word(o: Sh.Bin, +n: U32, +x: U32, +y: U32, +e0: De.Env, +ht3: {De.Env.type(e0, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}, +hf: {Sh.Bin.is_test(o) == False{} : Bool}) ->
  {De.Line.of(Tt.Bin.opc(o), [3, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>}:
  match o hf:
    case Sh.Bin.add{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.IAdd{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.IAdd{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.sub{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.ISub{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ISub{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.mul{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.IMul{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.IMul{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.div{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.UDiv{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.UDiv{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.mod{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.UMod{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.UMod{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.and{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.BitwiseAnd{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseAnd{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.or{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.BitwiseOr{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseOr{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.xor{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.BitwiseXor{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseXor{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.shl{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.ShiftLeftLogical{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ShiftLeftLogical{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.shr{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, ht3) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.ShiftRightLogical{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ShiftRightLogical{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.eq{} e:
      K.ft({De.Line.of(Sx.Opc.IEqual{}, [3, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.IEqual{}, [x, y])}} : Maybe<&2, De.Line>}, e)
    case Sh.Bin.ne{} e:
      K.ft({De.Line.of(Sx.Opc.INotEqual{}, [3, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.INotEqual{}, [x, y])}} : Maybe<&2, De.Line>}, e)
    case Sh.Bin.lt{} e:
      K.ft({De.Line.of(Sx.Opc.ULessThan{}, [3, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ULessThan{}, [x, y])}} : Maybe<&2, De.Line>}, e)
    case Sh.Bin.ge{} e:
      K.ft({De.Line.of(Sx.Opc.UGreaterThanEqual{}, [3, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.UGreaterThanEqual{}, [x, y])}} : Maybe<&2, De.Line>}, e)

def line.of.bin.test(o: Sh.Bin, +n: U32, +x: U32, +y: U32, +e0: De.Env, +ht2: {De.Env.type(e0, 2) == Some{Tt.Ty.bool()} : Maybe<&2, Sx.Ty>}, +ht: {Sh.Bin.is_test(o) == True{} : Bool}) ->
  {De.Line.of(Tt.Bin.opc(o), [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>}:
  match o ht:
    case Sh.Bin.eq{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 2), Some{Tt.Ty.bool()}, ht2) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.IEqual{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.IEqual{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.ne{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 2), Some{Tt.Ty.bool()}, ht2) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.INotEqual{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.lt{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 2), Some{Tt.Ty.bool()}, ht2) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.ULessThan{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.ULessThan{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.ge{} _:
      %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 2), Some{Tt.Ty.bool()}, ht2) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.UGreaterThanEqual{}, [x, y], n, t, e0)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.UGreaterThanEqual{}, [x, y])}} : Maybe<&2, De.Line>}
      {==}
    case Sh.Bin.add{} e:
      K.ft({De.Line.of(Sx.Opc.IAdd{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.IAdd{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.sub{} e:
      K.ft({De.Line.of(Sx.Opc.ISub{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.ISub{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.mul{} e:
      K.ft({De.Line.of(Sx.Opc.IMul{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.IMul{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.div{} e:
      K.ft({De.Line.of(Sx.Opc.UDiv{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.UDiv{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.mod{} e:
      K.ft({De.Line.of(Sx.Opc.UMod{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.UMod{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.and{} e:
      K.ft({De.Line.of(Sx.Opc.BitwiseAnd{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.BitwiseAnd{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.or{} e:
      K.ft({De.Line.of(Sx.Opc.BitwiseOr{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.BitwiseOr{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.xor{} e:
      K.ft({De.Line.of(Sx.Opc.BitwiseXor{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.BitwiseXor{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.shl{} e:
      K.ft({De.Line.of(Sx.Opc.ShiftLeftLogical{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.ShiftLeftLogical{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))
    case Sh.Bin.shr{} e:
      K.ft({De.Line.of(Sx.Opc.ShiftRightLogical{}, [2, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.ShiftRightLogical{}, [x, y])}} : Maybe<&2, De.Line>}, Equal.sym(Bool, False{}, True{}, e))

def bin.opc.not_note(o: Sh.Bin) -> {De.Opc.is_note(Tt.Bin.opc(o)) == False{} : Bool}:
  match o:
    case Sh.Bin.add{}: {==}
    case Sh.Bin.sub{}: {==}
    case Sh.Bin.mul{}: {==}
    case Sh.Bin.div{}: {==}
    case Sh.Bin.mod{}: {==}
    case Sh.Bin.and{}: {==}
    case Sh.Bin.or{}: {==}
    case Sh.Bin.xor{}: {==}
    case Sh.Bin.shl{}: {==}
    case Sh.Bin.shr{}: {==}
    case Sh.Bin.eq{}: {==}
    case Sh.Bin.ne{}: {==}
    case Sh.Bin.lt{}: {==}
    case Sh.Bin.ge{}: {==}

# Decoding expressions (De.Funs.go)
# ---------------------------------

def funs.bin.go(is_test: Bool, +o: Sh.Bin, +et: {Sh.Bin.is_test(o) == is_test : Bool}, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +te: TypesOk(e0)) ->
  {De.Funs.go(Rw.Bin.raws(is_test, Tt.Bin.opc(o), x, y, ids, n, rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Bin.ins(is_test, Tt.Bin.opc(o), x, y, ids, n, Nil{}), code), Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  match is_test et:
    case False{} +hf:
      funs.go.code(Tt.Bin.opc(o), [3, n, x, y], rest, r, ty, ps, bs, lbl, code, done, e0,
        Tt.Pure(n, Tt.Ty.word(), Tt.Bin.opc(o), [x, y]), bin.opc.not_note(o), line.of.bin.word(o, n, x, y, e0, types.t3(e0, te), hf))
    case True{} +ht:
      +c1 : List<&2, Sx.Ins> = Con{Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y]), code}
      +c2 : List<&2, Sx.Ins> = Con{Tt.Pure(U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]), c1}
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, rest}
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Con{De.Raw{Tt.Bin.opc(o), [2, n, x, y]}, rsel}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rsel, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
        funs.go.code(Tt.Bin.opc(o), [2, n, x, y], rsel, r, ty, ps, bs, lbl, code, done, e0,
          Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y]), bin.opc.not_note(o), line.of.bin.test(o, n, x, y, e0, types.t2(e0, te), ht)),
        funs.go.code(Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)], rest, r, ty, ps, bs, lbl, c1, done, e0,
          Tt.Pure(U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]), {==},
          line.of.select(U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0), e0, types.t3(e0, te))))

def funs.test(+x: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +te: TypesOk(e0)) ->
  {De.Funs.go(Con{Rw.Test.raw(x, ids, n), rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{Tt.Test.ins(x, ids, n), code}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  funs.go.code(Sx.Opc.INotEqual{}, [2, n, x, Sh.Ids.const(ids, 0)], rest, r, ty, ps, bs, lbl, code, done, e0,
    Tt.Test.ins(x, ids, n), {==}, line.of.bin.test(Sh.Bin.ne{}, n, x, Sh.Ids.const(ids, 0), e0, types.t2(e0, te), {==}))

def funs.place(+b: U32, +i: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +te: TypesOk(e0)) ->
  {De.Funs.go(Con{Rw.Place.raw(b, i, ids, n), rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, Con{Tt.Place.ins(b, i, ids, n), code}, Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  +hl : {De.Line.of(Sx.Opc.AccessChain{}, [9, n, U32.add(14, b), Sh.Ids.const(ids, 0), i], e0) == Some{De.Line.code{Tt.Place.ins(b, i, ids, n)}} : Maybe<&2, De.Line>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 9), Some{Tt.Ty.to_word()}, types.t9(e0, te)) :
      {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.AccessChain{}, [U32.add(14, b), Sh.Ids.const(ids, 0), i], n, t, e0)) == Some{De.Line.code{Tt.Place.ins(b, i, ids, n)}} : Maybe<&2, De.Line>};
     {==})
  funs.go.code(Sx.Opc.AccessChain{}, [9, n, U32.add(14, b), Sh.Ids.const(ids, 0), i], rest, r, ty, ps, bs, lbl, code, done, e0, Tt.Place.ins(b, i, ids, n), {==}, hl)

def funs.exp(e: Sh.Exp, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +te: TypesOk(e0)) ->
  {De.Funs.go(Rw.Exp.raws(e, ids, n, rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      +hl : {De.Line.of(Sx.Opc.Load{}, [3, n, Sh.Ids.var(ids, i)], e0) == Some{De.Line.code{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(ids, i), False{}}}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, types.t3(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Load{}, [Sh.Ids.var(ids, i)], n, t, e0)) == Some{De.Line.code{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(ids, i), False{}}}} : Maybe<&2, De.Line>};
         {==})
      funs.go.code(Sx.Opc.Load{}, [3, n, Sh.Ids.var(ids, i)], rest, r, ty, ps, bs, lbl, code, done, e0, Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(ids, i), False{}}, {==}, hl)
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +xi = Tt.Exp.id(i, ids, n)
      +i1 = Tt.Place.ins(b, xi, ids, j)
      +i2 : Sx.Ins = Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), code)
      +c2 : List<&2, Sx.Ins> = Con{i1, c1}
      +c3 : List<&2, Sx.Ins> = Con{i2, c2}
      +eqc : {c3 == K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>, c3, K.rev(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), code), K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code),
          Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), code), c3, rev.cat(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2], code)),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, code), K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), Tt.Exp.ins(i, ids, n, [i1, i2]),
            Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(i, ids, n, [i1, i2]), K.app(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2]), exp.ins.app(i, ids, n, [i1, i2]))))
      +hll : {De.Line.of(Sx.Opc.Load{}, [3, U32.inc(j), j, 32], e0) == Some{De.Line.code{i2}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, types.t3(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Load{}, [j, 32], U32.inc(j), t, e0)) == Some{De.Line.code{i2}} : Maybe<&2, De.Line>};
         {==})
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(i, ids, n, Con{Rw.Place.raw(b, xi, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(Con{Rw.Place.raw(b, xi, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code), Sx.Merge.none{}}, done}}, e0),
        funs.exp(i, ids, n, Con{Rw.Place.raw(b, xi, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(Con{Rw.Place.raw(b, xi, ids, j), Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code), Sx.Merge.none{}}, done}}, e0),
          funs.place(b, xi, ids, j, Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}, r, ty, ps, bs, lbl, c1, done, e0, te),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code), Sx.Merge.none{}}, done}}, e0),
            funs.go.code(Sx.Opc.Load{}, [3, U32.inc(j), j, 32], rest, r, ty, ps, bs, lbl, c2, done, e0, i2, {==}, hll),
            Equal.cong(List<&2, Sx.Ins>, Maybe<&2, List<&2, Sx.Fun>>, cs => De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, cs, Sx.Merge.none{}}, done}}, e0),
              c3, K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code), eqc))))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +u = Tt.Exp.next(y, j)
      +ix = Tt.Exp.ins(x, ids, n, Nil{})
      +iy = Tt.Exp.ins(y, ids, j, Nil{})
      +bi = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, Nil{})
      +c1 = K.rev(Sx.Ins, ix, code)
      +c2 = K.rev(Sx.Ins, iy, c1)
      +c3 = K.rev(Sx.Ins, bi, c2)
      +eqc : {c3 == K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>, c3, K.rev(Sx.Ins, K.app(Sx.Ins, iy, bi), c1), K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code),
          Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, iy, bi), c1), c3, rev.cat(Sx.Ins, iy, bi, c1)),
          Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, iy, bi), c1), K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), c1), K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, c1), K.app(Sx.Ins, iy, bi), Tt.Exp.ins(y, ids, j, bi),
              Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(y, ids, j, bi), K.app(Sx.Ins, iy, bi), exp.ins.app(y, ids, j, bi))),
            Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), c1), K.rev(Sx.Ins, K.app(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi)), code), K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code),
              Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi)), code), K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), c1), rev.cat(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi), code)),
              Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, code), K.app(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi)), Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)),
                Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), K.app(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi)), exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bi)))))))
      +rbin = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest)
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(x, ids, n, Rw.Exp.raws(y, ids, j, rbin)), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(Rw.Exp.raws(y, ids, j, rbin), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code), Sx.Merge.none{}}, done}}, e0),
        funs.exp(x, ids, n, Rw.Exp.raws(y, ids, j, rbin), r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(Rw.Exp.raws(y, ids, j, rbin), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rbin, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code), Sx.Merge.none{}}, done}}, e0),
          funs.exp(y, ids, j, rbin, r, ty, ps, bs, lbl, c1, done, e0, te),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(rbin, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code), Sx.Merge.none{}}, done}}, e0),
            funs.bin.go(Sh.Bin.is_test(o), o, {==}, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest, r, ty, ps, bs, lbl, c2, done, e0, te),
            Equal.cong(List<&2, Sx.Ins>, Maybe<&2, List<&2, Sx.Fun>>, cs => De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, cs, Sx.Merge.none{}}, done}}, e0),
              c3, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code), eqc))))
    case Sh.Exp.ones{+x}:
      +u = Tt.Exp.next(x, n)
      +ix = Tt.Exp.ins(x, ids, n, Nil{})
      +i1 = Tt.Pure(u, Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, ids, n)])
      +c1 = K.rev(Sx.Ins, ix, code)
      +c2 : List<&2, Sx.Ins> = Con{i1, c1}
      +eqc : {c2 == K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>, c2, K.rev(Sx.Ins, K.app(Sx.Ins, ix, [i1]), code), K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code),
          Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, ix, [i1]), code), c2, rev.cat(Sx.Ins, ix, [i1], code)),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, code), K.app(Sx.Ins, ix, [i1]), Tt.Exp.ins(x, ids, n, [i1]),
            Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(x, ids, n, [i1]), K.app(Sx.Ins, ix, [i1]), exp.ins.app(x, ids, n, [i1]))))
      +hbc : {De.Line.of(Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)], e0) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, types.t3(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.BitCount{}, [Tt.Exp.id(x, ids, n)], u, t, e0)) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>};
         {==})
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)]}, rest}), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(Con{De.Raw{Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)]}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code), Sx.Merge.none{}}, done}}, e0),
        funs.exp(x, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)]}, rest}, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(Con{De.Raw{Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)]}, rest}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code), Sx.Merge.none{}}, done}}, e0),
          funs.go.code(Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)], rest, r, ty, ps, bs, lbl, c1, done, e0, i1, {==}, hbc),
          Equal.cong(List<&2, Sx.Ins>, Maybe<&2, List<&2, Sx.Fun>>, cs => De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, cs, Sx.Merge.none{}}, done}}, e0),
            c2, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code), eqc)))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +u = Tt.Exp.next(y, j)
      +ax = Tt.Exp.id(x, ids, U32.inc(t))
      +ay = Tt.Exp.id(y, ids, j)
      +tst = Tt.Test.ins(Tt.Exp.id(c, ids, n), ids, t)
      +sel = Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, ax, ay])
      +ic = Tt.Exp.ins(c, ids, n, Nil{})
      +ix = Tt.Exp.ins(x, ids, U32.inc(t), Nil{})
      +iy = Tt.Exp.ins(y, ids, j, Nil{})
      +c1 = K.rev(Sx.Ins, ic, code)
      +c2 : List<&2, Sx.Ins> = Con{tst, c1}
      +c3 = K.rev(Sx.Ins, ix, c2)
      +c4 = K.rev(Sx.Ins, iy, c3)
      +c5 : List<&2, Sx.Ins> = Con{sel, c4}
      +iy_sel = Tt.Exp.ins(y, ids, j, [sel])
      +ix_y = Tt.Exp.ins(x, ids, U32.inc(t), iy_sel)
      +all_ins = Tt.Exp.ins(c, ids, n, Con{tst, ix_y})
      +eqc : {c5 == K.rev(Sx.Ins, all_ins, code) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>, c5, K.rev(Sx.Ins, iy_sel, c3), K.rev(Sx.Ins, all_ins, code),
          Equal.trans(List<&2, Sx.Ins>, c5, K.rev(Sx.Ins, K.app(Sx.Ins, iy, [sel]), c3), K.rev(Sx.Ins, iy_sel, c3),
            Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, iy, [sel]), c3), c5, rev.cat(Sx.Ins, iy, [sel], c3)),
            Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, c3), K.app(Sx.Ins, iy, [sel]), iy_sel,
              Equal.sym(List<&2, Sx.Ins>, iy_sel, K.app(Sx.Ins, iy, [sel]), exp.ins.app(y, ids, j, [sel])))),
          Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, iy_sel, c3), K.rev(Sx.Ins, ix_y, c2), K.rev(Sx.Ins, all_ins, code),
            Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, iy_sel, c3), K.rev(Sx.Ins, K.app(Sx.Ins, ix, iy_sel), c2), K.rev(Sx.Ins, ix_y, c2),
              Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, ix, iy_sel), c2), K.rev(Sx.Ins, iy_sel, c3), rev.cat(Sx.Ins, ix, iy_sel, c2)),
              Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, c2), K.app(Sx.Ins, ix, iy_sel), ix_y,
                Equal.sym(List<&2, Sx.Ins>, ix_y, K.app(Sx.Ins, ix, iy_sel), exp.ins.app(x, ids, U32.inc(t), iy_sel)))),
            Equal.trans(List<&2, Sx.Ins>, K.rev(Sx.Ins, Con{tst, ix_y}, c1), K.rev(Sx.Ins, K.app(Sx.Ins, ic, Con{tst, ix_y}), code), K.rev(Sx.Ins, all_ins, code),
              Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.app(Sx.Ins, ic, Con{tst, ix_y}), code), K.rev(Sx.Ins, Con{tst, ix_y}, c1), rev.cat(Sx.Ins, ic, Con{tst, ix_y}, code)),
              Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, xs, code), K.app(Sx.Ins, ic, Con{tst, ix_y}), all_ins,
                Equal.sym(List<&2, Sx.Ins>, all_ins, K.app(Sx.Ins, ic, Con{tst, ix_y}), exp.ins.app(c, ids, n, Con{tst, ix_y}))))))
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, u, t, ax, ay]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(c, ids, n, rt), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rt, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, all_ins, code), Sx.Merge.none{}}, done}}, e0),
        funs.exp(c, ids, n, rt, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(rt, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rx, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, all_ins, code), Sx.Merge.none{}}, done}}, e0),
          funs.test(Tt.Exp.id(c, ids, n), ids, t, rx, r, ty, ps, bs, lbl, c1, done, e0, te),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(rx, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(ry, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, all_ins, code), Sx.Merge.none{}}, done}}, e0),
            funs.exp(x, ids, U32.inc(t), ry, r, ty, ps, bs, lbl, c2, done, e0, te),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
              De.Funs.go(ry, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
              De.Funs.go(rsel, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c4, Sx.Merge.none{}}, done}}, e0),
              De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, all_ins, code), Sx.Merge.none{}}, done}}, e0),
              funs.exp(y, ids, j, rsel, r, ty, ps, bs, lbl, c3, done, e0, te),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                De.Funs.go(rsel, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c4, Sx.Merge.none{}}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c5, Sx.Merge.none{}}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, all_ins, code), Sx.Merge.none{}}, done}}, e0),
                funs.go.code(Sx.Opc.Select{}, [3, u, t, ax, ay], rest, r, ty, ps, bs, lbl, c4, done, e0, sel, {==}, line.of.select(u, t, ax, ay, e0, types.t3(e0, te))),
                Equal.cong(List<&2, Sx.Ins>, Maybe<&2, List<&2, Sx.Fun>>, cs => De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, cs, Sx.Merge.none{}}, done}}, e0),
                  c5, K.rev(Sx.Ins, all_ins, code), eqc))))))
    case Sh.Exp.lane{}:
      +i1 : Sx.Ins = Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}
      +i2 : Sx.Ins = Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}
      +c1 : List<&2, Sx.Ins> = Con{i1, code}
      +c2 : List<&2, Sx.Ins> = Con{i2, c1}
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0]}, rest}
      +hl1 : {De.Line.of(Sx.Opc.Load{}, [4, n, 12], e0) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 4), Some{Tt.Ty.three()}, types.t4(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Load{}, [12], n, t, e0)) == Some{De.Line.code{i1}} : Maybe<&2, De.Line>};
         {==})
      +hl2 : {De.Line.of(Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0], e0) == Some{De.Line.code{i2}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 3), Some{Tt.Ty.word()}, types.t3(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.CompositeExtract{}, [n, 0], U32.inc(n), t, e0)) == Some{De.Line.code{i2}} : Maybe<&2, De.Line>};
         {==})
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Con{De.Raw{Sx.Opc.Load{}, [4, n, 12]}, r2}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(r2, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
        funs.go.code(Sx.Opc.Load{}, [4, n, 12], r2, r, ty, ps, bs, lbl, code, done, e0, i1, {==}, hl1),
        funs.go.code(Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0], rest, r, ty, ps, bs, lbl, c1, done, e0, i2, {==}, hl2))

def funs.vars(k: Nat, +id: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env, +te: TypesOk(e0)) ->
  {De.Funs.go(Rw.Vars.raws(k, id, rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Vars.make(k, id, Nil{}), code), Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +ins : Sx.Ins = Sx.Ins.variable{id, Tt.Ty.to_var(), None{}}
      +c1 : List<&2, Sx.Ins> = Con{ins, code}
      +hl : {De.Line.of(Sx.Opc.Variable{}, [10, id, 7], e0) == Some{De.Line.code{ins}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 10), Some{Tt.Ty.to_var()}, types.t10(e0, te)) :
          {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(Sx.Opc.Variable{}, [7], id, t, e0)) == Some{De.Line.code{ins}} : Maybe<&2, De.Line>};
         {==})
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Con{De.Raw{Sx.Opc.Variable{}, [10, id, 7]}, Rw.Vars.raws(p, U32.inc(id), rest)}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(Rw.Vars.raws(p, U32.inc(id), rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Vars.make(p, U32.inc(id), Nil{}), c1), Sx.Merge.none{}}, done}}, e0),
        funs.go.code(Sx.Opc.Variable{}, [10, id, 7], Rw.Vars.raws(p, U32.inc(id), rest), r, ty, ps, bs, lbl, code, done, e0, ins, {==}, hl),
        funs.vars(p, U32.inc(id), rest, r, ty, ps, bs, lbl, c1, done, e0, te))

def funs.clear(k: Nat, +id: U32, +zero: U32, +rest: List<&2, De.Raw>, +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env) ->
  {De.Funs.go(Rw.Clear.raws(k, id, zero, rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
   De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Vars.clear(k, id, zero, Nil{}), code), Sx.Merge.none{}}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +ins : Sx.Ins = Sx.Ins.store{id, zero, False{}}
      +c1 : List<&2, Sx.Ins> = Con{ins, code}
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Con{De.Raw{Sx.Opc.Store{}, [id, zero]}, Rw.Clear.raws(p, U32.inc(id), zero, rest)}, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(Rw.Clear.raws(p, U32.inc(id), zero, rest), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, K.rev(Sx.Ins, Tt.Vars.clear(p, U32.inc(id), zero, Nil{}), c1), Sx.Merge.none{}}, done}}, e0),
        funs.go.code(Sx.Opc.Store{}, [id, zero], Rw.Clear.raws(p, U32.inc(id), zero, rest), r, ty, ps, bs, lbl, code, done, e0, ins, {==}, {==}),
        funs.clear(p, U32.inc(id), zero, rest, r, ty, ps, bs, lbl, c1, done, e0))

# Switch cases decoding
# ---------------------

def cases.decode(cs: Sh.Code, +i: U32, +m: U32) ->
  {De.Line.cases(Sh.Cases.words(cs, i, m)) == Some{Tt.Cases.list(cs, i, U32.add(m, i))} : Maybe<&2, List<&2, Sx.Case>>}:
  match cs:
    case Sh.Code.case{_, +rest}:
      match i:
        case U32{+w}:
          +h1 = cases.decode(rest, U32.inc(U32{w}), m)
          +einc : {U32.add(m, U32.inc(U32{w})) == U32.inc(U32.add(m, U32{w})) : U32} = Rw.u32.add.inc(m, U32{w})
          %Equal.sym(Maybe<&2, List<&2, Sx.Case>>, De.Line.cases(Sh.Cases.words(rest, U32.inc(U32{w}), m)), Some{Tt.Cases.list(rest, U32.inc(U32{w}), U32.add(m, U32.inc(U32{w})))}, h1) :
            {Maybe.map(&2, List<&2, Sx.Case>, List<&2, Sx.Case>, ys => Con{Sx.Case{Sd.Word.pad(32n, 32n, w), U32.add(m, U32.inc(U32{w}))}, ys}, _) ==
             Some{Con{Sx.Case{Sd.Word.pad(32n, 32n, w), U32.inc(U32.add(m, U32{w}))}, Tt.Cases.list(rest, U32.inc(U32{w}), U32.inc(U32.add(m, U32{w})))}} : Maybe<&2, List<&2, Sx.Case>>}
          %Equal.sym(U32, U32.add(m, U32.inc(U32{w})), U32.inc(U32.add(m, U32{w})), einc) :
            {Some{Con{Sx.Case{Sd.Word.pad(32n, 32n, w), _}, Tt.Cases.list(rest, U32.inc(U32{w}), _)}} ==
             Some{Con{Sx.Case{Sd.Word.pad(32n, 32n, w), U32.inc(U32.add(m, U32{w}))}, Tt.Cases.list(rest, U32.inc(U32{w}), U32.inc(U32.add(m, U32{w})))}} : Maybe<&2, List<&2, Sx.Case>>}
          {==}
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, _, _}:
      {==}
    case Sh.Code.put{_, _, _, _}:
      {==}
    case Sh.Code.if{_, _, _, _}:
      {==}
    case Sh.Code.switch{_, _, _}:
      {==}

def cases.decode0(+cs: Sh.Code, +l: U32) -> {De.Line.cases(Sh.Cases.words(cs, 0, l)) == Some{Tt.Cases.list(cs, 0, l)} : Maybe<&2, List<&2, Sx.Case>>}:
  Equal.trans(Maybe<&2, List<&2, Sx.Case>>, De.Line.cases(Sh.Cases.words(cs, 0, l)), Some{Tt.Cases.list(cs, 0, U32.add(l, 0))}, Some{Tt.Cases.list(cs, 0, l)},
    cases.decode(cs, 0, l), Equal.cong(U32, Maybe<&2, List<&2, Sx.Case>>, z => Some{Tt.Cases.list(cs, 0, z)}, U32.add(l, 0), l, Rw.u32.add.zero(l)))

# Decoding code blocks
# --------------------

def StructOk(c: Sh.Code, is_cases: Bool) -> Bool:
  match c is_cases:
    case Sh.Code.end{} _:
      True{}
    case Sh.Code.set{_, _, d} False{}:
      StructOk(d, False{})
    case Sh.Code.put{_, _, _, d} False{}:
      StructOk(d, False{})
    case Sh.Code.if{_, a, b, d} False{}:
      StructOk(a, False{}) && (StructOk(b, False{}) && StructOk(d, False{}))
    case Sh.Code.switch{_, cs, d} False{}:
      StructOk(cs, True{}) && StructOk(d, False{})
    case Sh.Code.case{a, cs} True{}:
      StructOk(a, False{}) && StructOk(cs, True{})
    case _ _:
      False{}

def Block.with(lbl: U32, code: List<&2, Sx.Ins>, t: Tt.Tail) -> Sx.Block:
  match t:
    case Tt.Tail{bc, bm, be}:
      Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, bc), bm, be}

def block.with.nil(+lbl: U32, t: Tt.Tail) -> {Block.with(lbl, Nil{}, t) == Tt.Tail.block(lbl, t) : Sx.Block}:
  match t:
    case Tt.Tail{_, _, _}:
      {==}

def block.with.exp(+lbl: U32, +code: List<&2, Sx.Ins>, +e: Sh.Exp, +ids: Sh.Ids, +n: U32, t: Tt.Tail) ->
  {Block.with(lbl, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), t) == Block.with(lbl, code, Tt.Tail.exp(e, ids, n, t)) : Sx.Block}:
  match t:
    case Tt.Tail{+bc, +bm, +be}:
      +eq : {K.rev(Sx.Ins, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), bc) == K.rev(Sx.Ins, code, Tt.Exp.ins(e, ids, n, bc)) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>,
          K.rev(Sx.Ins, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), bc),
          K.rev(Sx.Ins, code, K.app(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), bc)),
          K.rev(Sx.Ins, code, Tt.Exp.ins(e, ids, n, bc)),
          K.rev.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code, bc),
          Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.rev(Sx.Ins, code, xs),
            K.app(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), bc), Tt.Exp.ins(e, ids, n, bc),
            Equal.sym(List<&2, Sx.Ins>, Tt.Exp.ins(e, ids, n, bc), K.app(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), bc), exp.ins.app(e, ids, n, bc))))
      Equal.cong(List<&2, Sx.Ins>, Sx.Block, xs => Sx.Block{lbl, Nil{}, xs, bm, be},
        K.rev(Sx.Ins, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), bc), K.rev(Sx.Ins, code, Tt.Exp.ins(e, ids, n, bc)), eq)

def block.with.con(+lbl: U32, +code: List<&2, Sx.Ins>, +i: Sx.Ins, t: Tt.Tail) ->
  {Block.with(lbl, Con{i, code}, t) == Block.with(lbl, code, Tt.Tail.con(i, t)) : Sx.Block}:
  match t:
    case Tt.Tail{_, _, _}:
      {==}

def CodeGoal(is_cases: Bool, c: Sh.Code, ids: Sh.Ids, n: U32, m: U32, j: U32, eo: Sx.Opc, ex_args: List<&2, U32>, end: Sx.Term, rest: List<&2, De.Raw>,
  r: U32, ty: Sx.Ty, ps: List<&2, Sx.Param>, bs: List<&2, Sx.Block>, lbl: U32, code: List<&2, Sx.Ins>, done: List<&2, Sx.Fun>, e0: De.Env) -> Data:
  match is_cases:
    case False{}:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      {De.Funs.go(Rw.Code.raws(c, ids, n, m, j, Con{De.Raw{eo, ex_args}, rest}), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0) ==
       De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(c, ids, n, t)), Tt.Code.blocks(c, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}
    case True{}:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      {De.Funs.go(Rw.Code.raws(c, ids, n, m, j, rest), Some{De.Funs{De.Open.fun{r, ty, ps, bs}, done}}, e0) ==
       De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Tt.Code.blocks(c, ids, n, m, j, t, Nil{}), bs)}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>}

def funs.code(c: Sh.Code, is_cases: Bool, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +eo: Sx.Opc, +ex_args: List<&2, U32>, +end: Sx.Term, +rest: List<&2, De.Raw>,
  +r: U32, +ty: Sx.Ty, +ps: List<&2, Sx.Param>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +done: List<&2, Sx.Fun>, +e0: De.Env,
  +te: TypesOk(e0), +hn: {De.Opc.is_note(eo) == False{} : Bool}, +hend: {De.Line.of(eo, ex_args, e0) == Some{De.Line.end{end}} : Maybe<&2, De.Line>},
  +hs: {StructOk(c, is_cases) == True{} : Bool}) ->
  CodeGoal(is_cases, c, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0):
  match c is_cases hs:
    case Sh.Code.end{} False{} _:
      funs.go.end(eo, ex_args, rest, r, ty, ps, bs, lbl, code, Sx.Merge.none{}, done, e0, end, hn, hend)
    case Sh.Code.end{} True{} _:
      {==}
    case Sh.Code.set{+v, +e, +d} False{} +hd:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +n2 = Tt.Exp.next(e, n)
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code)
      +st : Sx.Ins = Sx.Ins.store{Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n), False{}}
      +c2 : List<&2, Sx.Ins> = Con{st, c1}
      +rd = Rw.Code.raws(d, ids, n2, m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_st : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}
      +b_eq : {Block.with(lbl, c2, Tt.Code.body(d, ids, n2, t)) == Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)) : Sx.Block} =
        Equal.trans(Sx.Block,
          Block.with(lbl, Con{st, c1}, Tt.Code.body(d, ids, n2, t)),
          Block.with(lbl, c1, Tt.Tail.con(st, Tt.Code.body(d, ids, n2, t))),
          Block.with(lbl, code, Tt.Tail.exp(e, ids, n, Tt.Tail.con(st, Tt.Code.body(d, ids, n2, t)))),
          block.with.con(lbl, c1, st, Tt.Code.body(d, ids, n2, t)),
          block.with.exp(lbl, code, e, ids, n, Tt.Tail.con(st, Tt.Code.body(d, ids, n2, t))))
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(e, ids, n, r_st), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(r_st, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, n2, m, j, t, Nil{})}, bs)}, done}}, e0),
        funs.exp(e, ids, n, r_st, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_st, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rd, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, n2, m, j, t, Nil{})}, bs)}, done}}, e0),
          funs.go.code(Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)], rd, r, ty, ps, bs, lbl, c1, done, e0, st, {==}, {==}),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(rd, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, c2, Tt.Code.body(d, ids, n2, t)), Tt.Code.blocks(d, ids, n2, m, j, t, Nil{})}, bs)}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, n2, m, j, t, Nil{})}, bs)}, done}}, e0),
            funs.code(d, False{}, ids, n2, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, c2, done, e0, te, hn, hend, hd),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(d, ids, n2, m, j, t, Nil{})}, bs)}, done}}, e0),
              Block.with(lbl, c2, Tt.Code.body(d, ids, n2, t)), Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)), b_eq))))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hd:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +j0 = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, j0)
      +ai = Tt.Exp.id(i, ids, n)
      +ae = Tt.Exp.id(e, ids, j0)
      +pl = Tt.Place.ins(b, ai, ids, p)
      +st : Sx.Ins = Sx.Ins.store{p, ae, True{}}
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), code)
      +c2 = K.rev(Sx.Ins, Tt.Exp.ins(e, ids, j0, Nil{}), c1)
      +c3 : List<&2, Sx.Ins> = Con{pl, c2}
      +c4 : List<&2, Sx.Ins> = Con{st, c3}
      +rd = Rw.Code.raws(d, ids, U32.inc(p), m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_st : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [p, ae, 32]}, rd}
      +r_pl : List<&2, De.Raw> = Con{Rw.Place.raw(b, ai, ids, p), r_st}
      +r_e = Rw.Exp.raws(e, ids, j0, r_pl)
      +td = Tt.Code.body(d, ids, U32.inc(p), t)
      +b_eq : {Block.with(lbl, c4, td) == Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)) : Sx.Block} =
        Equal.trans(Sx.Block, Block.with(lbl, c4, td), Block.with(lbl, c3, Tt.Tail.con(st, td)), Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)),
          block.with.con(lbl, c3, st, td),
          Equal.trans(Sx.Block, Block.with(lbl, c3, Tt.Tail.con(st, td)), Block.with(lbl, c2, Tt.Tail.con(pl, Tt.Tail.con(st, td))), Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)),
            block.with.con(lbl, c2, pl, Tt.Tail.con(st, td)),
            Equal.trans(Sx.Block, Block.with(lbl, c2, Tt.Tail.con(pl, Tt.Tail.con(st, td))), Block.with(lbl, c1, Tt.Tail.exp(e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td)))), Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)),
              block.with.exp(lbl, c1, e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td))),
              block.with.exp(lbl, code, i, ids, n, Tt.Tail.exp(e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td)))))))
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(i, ids, n, r_e), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(r_e, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
        funs.exp(i, ids, n, r_e, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_e, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_pl, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
          funs.exp(e, ids, j0, r_pl, r, ty, ps, bs, lbl, c1, done, e0, te),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_pl, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(r_st, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
            funs.place(b, ai, ids, p, r_st, r, ty, ps, bs, lbl, c2, done, e0, te),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
              De.Funs.go(r_st, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c3, Sx.Merge.none{}}, done}}, e0),
              De.Funs.go(rd, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c4, Sx.Merge.none{}}, done}}, e0),
              De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
              funs.go.code(Sx.Opc.Store{}, [p, ae, 32], rd, r, ty, ps, bs, lbl, c3, done, e0, st, {==}, {==}),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                De.Funs.go(rd, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c4, Sx.Merge.none{}}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, c4, td), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
                funs.code(d, False{}, ids, U32.inc(p), m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, c4, done, e0, te, hn, hend, hd),
                Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{})}, bs)}, done}}, e0),
                  Block.with(lbl, c4, td), Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), b_eq))))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +ha = K.and.l(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi)
      +hbd = K.and.r(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi)
      +hb = K.and.l(StructOk(b, False{}), StructOk(d, False{}), hbd)
      +hd = K.and.r(StructOk(b, False{}), StructOk(d, False{}), hbd)
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +tst = Tt.Test.ins(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3))
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code)
      +c2 : List<&2, Sx.Ins> = Con{tst, c1}
      +blk0 : Sx.Block = Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, c2, Nil{}), Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}
      +blk0_t = Block.with(lbl, code, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t))
      +eq_blk0 : {blk0 == blk0_t : Sx.Block} =
        Equal.trans(Sx.Block, blk0, Block.with(lbl, c1, Tt.Tail{[tst], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}), blk0_t,
          {==}, block.with.exp(lbl, code, e, ids, n, Tt.Tail{[tst], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}))
      +bs1 : List<&2, Sx.Block> = Con{blk0_t, bs}
      +ba = Tt.Tail.block(U32.add(l, 1), Tt.Code.body(a, ids, na, Tt.Tail.goto(l)))
      +bb = Tt.Tail.block(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l)))
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +lsa : List<&2, Sx.Block> = Con{ba, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{})}
      +lsb : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{})}
      +lsd : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +bs2 = K.rev(Sx.Block, lsa, bs1)
      +bs3 = K.rev(Sx.Block, lsb, bs2)
      +bs4 = K.rev(Sx.Block, lsd, bs3)
      +r_d = Rw.Code.raws(d, ids, nd, m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_ld : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, r_d}
      +r_b = Rw.Code.raws(b, ids, nb, m, j, Con{De.Raw{Sx.Opc.Branch{}, [l]}, r_ld})
      +r_lb : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 2)]}, r_b}
      +r_a = Rw.Code.raws(a, ids, na, m, j, Con{De.Raw{Sx.Opc.Branch{}, [l]}, r_lb})
      +r_la : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U32.add(l, 1)]}, r_a}
      +r_bc : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)]}, r_la}
      +r_m : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r_bc}
      +r_t : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3)), r_m}
      +eq_ba = block.with.nil(U32.add(l, 1), Tt.Code.body(a, ids, na, Tt.Tail.goto(l)))
      +eq_bb = block.with.nil(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l)))
      +eq_bd = block.with.nil(l, Tt.Code.body(d, ids, nd, t))
      +eq_bs : {bs4 == K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs) : List<&2, Sx.Block>} =
        Equal.trans(List<&2, Sx.Block>, bs4, K.rev(Sx.Block, K.app(Sx.Block, lsb, lsd), bs2),
          K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs),
          Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsb, lsd), bs2), bs4, rev.cat(Sx.Block, lsb, lsd, bs2)),
          Equal.trans(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsb, lsd), bs2),
            K.rev(Sx.Block, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}, bs2),
            K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs),
            Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, Con{bb, xs}, bs2),
              K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), lsd),
              Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd),
              Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd),
                K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), lsd), code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), lsd))),
            Equal.trans(List<&2, Sx.Block>,
              K.rev(Sx.Block, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}, bs2),
              K.rev(Sx.Block, K.app(Sx.Block, lsa, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}), bs1),
              K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs),
              Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsa, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}), bs1),
                K.rev(Sx.Block, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}, bs2),
                rev.cat(Sx.Block, lsa, Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}, bs1)),
              Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, Con{ba, xs}, bs1),
                K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}),
                Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}),
                Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}),
                  K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}),
                  code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}))))))
      +hstep_a : {De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0) == De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
          De.Funs.go(r_a, Some{De.Funs{De.Open.block{r, ty, ps, bs1, U32.add(l, 1), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
          funs.go.label(U32.add(l, 1), r_a, r, ty, ps, bs1, done, e0),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_a, Some{De.Funs{De.Open.block{r, ty, ps, bs1, U32.add(l, 1), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(U32.add(l, 1), Nil{}, Tt.Code.body(a, ids, na, Tt.Tail.goto(l))), Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{})}, bs1)}, done}}, e0),
            De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
            funs.code(a, False{}, ids, na, m, j, Sx.Opc.Branch{}, [l], Sx.Term.branch{l}, r_lb, r, ty, ps, bs1, U32.add(l, 1), Nil{}, done, e0, te, {==}, {==}, ha),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{})}, bs1)}, done}}, e0),
              Block.with(U32.add(l, 1), Nil{}, Tt.Code.body(a, ids, na, Tt.Tail.goto(l))), ba, eq_ba)))
      +hstep_b : {De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0) == De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
          De.Funs.go(r_b, Some{De.Funs{De.Open.block{r, ty, ps, bs2, U32.add(l, 2), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
          funs.go.label(U32.add(l, 2), r_b, r, ty, ps, bs2, done, e0),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_b, Some{De.Funs{De.Open.block{r, ty, ps, bs2, U32.add(l, 2), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(U32.add(l, 2), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{})}, bs2)}, done}}, e0),
            De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
            funs.code(b, False{}, ids, nb, m, j, Sx.Opc.Branch{}, [l], Sx.Term.branch{l}, r_ld, r, ty, ps, bs2, U32.add(l, 2), Nil{}, done, e0, te, {==}, {==}, hb),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{})}, bs2)}, done}}, e0),
              Block.with(U32.add(l, 2), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), bb, eq_bb)))
      +hstep_d : {De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0) == De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs4}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
          De.Funs.go(r_d, Some{De.Funs{De.Open.block{r, ty, ps, bs3, l, Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs4}, done}}, e0),
          funs.go.label(l, r_d, r, ty, ps, bs3, done, e0),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_d, Some{De.Funs{De.Open.block{r, ty, ps, bs3, l, Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}, bs3)}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs4}, done}}, e0),
            funs.code(d, False{}, ids, nd, m, j, eo, ex_args, end, rest, r, ty, ps, bs3, l, Nil{}, done, e0, te, hn, hend, hd),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}, bs3)}, done}}, e0),
              Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), bd, eq_bd)))
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(e, ids, n, r_t), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(r_t, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
        funs.exp(e, ids, n, r_t, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_t, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_m, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
          funs.test(Tt.Exp.id(e, ids, n), ids, U32.add(l, 3), r_m, r, ty, ps, bs, lbl, c1, done, e0, te),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_m, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(r_bc, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.selection{l}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
            funs.go.merge(Sx.Opc.SelectionMerge{}, [l, 0], r_bc, r, ty, ps, bs, lbl, c2, done, e0, Sx.Merge.selection{l}, {==}, {==}),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
              De.Funs.go(r_bc, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c2, Sx.Merge.selection{l}}, done}}, e0),
              De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk0, bs}}, done}}, e0),
              De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
              funs.go.end(Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)], r_la, r, ty, ps, bs, lbl, c2, Sx.Merge.selection{l}, done, e0, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}, {==}, {==}),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk0, bs}}, done}}, e0),
                De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
                Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk, bs}}, done}}, e0), blk0, blk0_t, eq_blk0),
                Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                  De.Funs.go(r_la, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
                  De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
                  De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
                  hstep_a,
                  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                    De.Funs.go(r_lb, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
                    De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
                    De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
                    hstep_b,
                    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                      De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
                      De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs4}, done}}, e0),
                      De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs)}, done}}, e0),
                      hstep_d,
                      Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, bbs => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bbs}, done}}, e0),
                        bs4, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs), eq_bs)))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +hcs = K.and.l(StructOk(cs, True{}), StructOk(d, False{}), hsw)
      +hd = K.and.r(StructOk(cs, True{}), StructOk(d, False{}), hsw)
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +ae = Tt.Exp.id(e, ids, n)
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code)
      +blk0 : Sx.Block = Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, c1, Nil{}), Sx.Merge.selection{l}, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}
      +blk0_t = Block.with(lbl, code, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t))
      +eq_blk0 : {blk0 == blk0_t : Sx.Block} =
        Equal.trans(Sx.Block, blk0, Block.with(lbl, c1, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}), blk0_t,
          {==}, block.with.exp(lbl, code, e, ids, n, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}))
      +bs1 : List<&2, Sx.Block> = Con{blk0_t, bs}
      +lsc = Tt.Code.blocks(cs, ids, na, l, l, t, Nil{})
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +lsd : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +bs2 = K.rev(Sx.Block, lsc, bs1)
      +bs3 = K.rev(Sx.Block, lsd, bs2)
      +r_d = Rw.Code.raws(d, ids, nd, m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_ld : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, r_d}
      +r_cs = Rw.Code.raws(cs, ids, na, l, l, r_ld)
      +r_sw : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}}, r_cs}
      +r_m : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r_sw}
      +hl_sw : {De.Line.of(Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}, e0) == Some{De.Line.end{Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, List<&2, Sx.Case>>, De.Line.cases(Sh.Cases.words(cs, 0, l)), Some{Tt.Cases.list(cs, 0, l)}, cases.decode0(cs, l)) :
          {Maybe.map(&2, List<&2, Sx.Case>, De.Line, ks => De.Line.end{Sx.Term.switch{ae, l, ks}}, _) == Some{De.Line.end{Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}} : Maybe<&2, De.Line>};
         {==})
      +eq_bd = block.with.nil(l, Tt.Code.body(d, ids, nd, t))
      +eq_bs : {bs3 == K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs) : List<&2, Sx.Block>} =
        Equal.trans(List<&2, Sx.Block>, bs3, K.rev(Sx.Block, K.app(Sx.Block, lsc, lsd), bs1), K.rev(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, lsd), bs1),
          Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsc, lsd), bs1), bs3, rev.cat(Sx.Block, lsc, lsd, bs1)),
          Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, xs, bs1), K.app(Sx.Block, lsc, lsd), Tt.Code.blocks(cs, ids, na, l, l, t, lsd),
            Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(cs, ids, na, l, l, t, lsd), K.app(Sx.Block, lsc, lsd), code.blocks.app(cs, ids, na, l, l, t, lsd))))
      +hstep_d : {De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0) == De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
          De.Funs.go(r_d, Some{De.Funs{De.Open.block{r, ty, ps, bs2, l, Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
          funs.go.label(l, r_d, r, ty, ps, bs2, done, e0),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_d, Some{De.Funs{De.Open.block{r, ty, ps, bs2, l, Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}, bs2)}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
            funs.code(d, False{}, ids, nd, m, j, eo, ex_args, end, rest, r, ty, ps, bs2, l, Nil{}, done, e0, te, hn, hend, hd),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}, bs2)}, done}}, e0),
              Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), bd, eq_bd)))
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Rw.Exp.raws(e, ids, n, r_m), Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(r_m, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
        funs.exp(e, ids, n, r_m, r, ty, ps, bs, lbl, code, done, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_m, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_sw, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.selection{l}}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
          funs.go.merge(Sx.Opc.SelectionMerge{}, [l, 0], r_sw, r, ty, ps, bs, lbl, c1, done, e0, Sx.Merge.selection{l}, {==}, {==}),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_sw, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, c1, Sx.Merge.selection{l}}, done}}, e0),
            De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk0, bs}}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
            funs.go.end(Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}, r_cs, r, ty, ps, bs, lbl, c1, Sx.Merge.selection{l}, done, e0, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}, {==}, hl_sw),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
              De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk0, bs}}, done}}, e0),
              De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
              De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
              Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, Con{blk, bs}}, done}}, e0), blk0, blk0_t, eq_blk0),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
                De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
                De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
                funs.code(cs, True{}, ids, na, l, l, eo, ex_args, end, r_ld, r, ty, ps, bs1, lbl, Nil{}, done, e0, te, hn, hend, hcs),
                Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                  De.Funs.go(r_ld, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
                  De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs3}, done}}, e0),
                  De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs)}, done}}, e0),
                  hstep_d,
                  Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, bbs => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bbs}, done}}, e0),
                    bs3, K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs), eq_bs)))))))
    case Sh.Code.case{+a, +cs} True{} +hc:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +ha = K.and.l(StructOk(a, False{}), StructOk(cs, True{}), hc)
      +hcs = K.and.r(StructOk(a, False{}), StructOk(cs, True{}), hc)
      +na = Tt.Code.next(a, n)
      +ba = Tt.Tail.block(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m)))
      +lsa : List<&2, Sx.Block> = Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{})}
      +lsc = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, Nil{})
      +bs1 = K.rev(Sx.Block, lsa, bs)
      +bs2 = K.rev(Sx.Block, lsc, bs1)
      +r_cs = Rw.Code.raws(cs, ids, na, m, U32.inc(j), rest)
      +r_a = Rw.Code.raws(a, ids, n, m, j, Con{De.Raw{Sx.Opc.Branch{}, [m]}, r_cs})
      +eq_ba = block.with.nil(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m)))
      +eq_bs : {bs2 == K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs) : List<&2, Sx.Block>} =
        Equal.trans(List<&2, Sx.Block>, bs2, K.rev(Sx.Block, K.app(Sx.Block, lsa, lsc), bs), K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs),
          Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsa, lsc), bs), bs2, rev.cat(Sx.Block, lsa, lsc, bs)),
          Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, Con{ba, xs}, bs),
            K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), lsc),
            Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc),
            Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc),
              K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), lsc), code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), lsc))))
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(Con{De.Raw{Sx.Opc.Label{}, [U32.inc(j)]}, r_a}, Some{De.Funs{De.Open.fun{r, ty, ps, bs}, done}}, e0),
        De.Funs.go(r_a, Some{De.Funs{De.Open.block{r, ty, ps, bs, U32.inc(j), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
        De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs)}, done}}, e0),
        funs.go.label(U32.inc(j), r_a, r, ty, ps, bs, done, e0),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_a, Some{De.Funs{De.Open.block{r, ty, ps, bs, U32.inc(j), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
          De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
          De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs)}, done}}, e0),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_a, Some{De.Funs{De.Open.block{r, ty, ps, bs, U32.inc(j), Nil{}, Nil{}, Sx.Merge.none{}}, done}}, e0),
            De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{Block.with(U32.inc(j), Nil{}, Tt.Code.body(a, ids, n, Tt.Tail.goto(m))), Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{})}, bs)}, done}}, e0),
            De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
            funs.code(a, False{}, ids, n, m, j, Sx.Opc.Branch{}, [m], Sx.Term.branch{m}, r_cs, r, ty, ps, bs, U32.inc(j), Nil{}, done, e0, te, {==}, {==}, ha),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{})}, bs)}, done}}, e0),
              Block.with(U32.inc(j), Nil{}, Tt.Code.body(a, ids, n, Tt.Tail.goto(m))), ba, eq_ba)),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_cs, Some{De.Funs{De.Open.fun{r, ty, ps, bs1}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bs2}, done}}, e0),
            De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs)}, done}}, e0),
            funs.code(cs, True{}, ids, na, m, U32.inc(j), eo, ex_args, end, rest, r, ty, ps, bs1, lbl, Nil{}, done, e0, te, hn, hend, hcs),
            Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, bbs => De.Funs.go(rest, Some{De.Funs{De.Open.fun{r, ty, ps, bbs}, done}}, e0),
              bs2, K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs), eq_bs))))
    case Sh.Code.set{v, e, d} True{} h:
      K.ft(CodeGoal(True{}, Sh.Code.set{v, e, d}, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.put{b, i, e, d} True{} h:
      K.ft(CodeGoal(True{}, Sh.Code.put{b, i, e, d}, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.if{e, a, b, d} True{} h:
      K.ft(CodeGoal(True{}, Sh.Code.if{e, a, b, d}, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.switch{e, cs, d} True{} h:
      K.ft(CodeGoal(True{}, Sh.Code.switch{e, cs, d}, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Code.case{a, cs} False{} h:
      K.ft(CodeGoal(False{}, Sh.Code.case{a, cs}, ids, n, m, j, eo, ex_args, end, rest, r, ty, ps, bs, lbl, code, done, e0), Equal.sym(Bool, False{}, True{}, h))

# Decoding Main.raws to Shader.main
# ---------------------------------

def block.start.eq(+lbl: U32, +vars: U32, +ids: Sh.Ids, t: Tt.Tail) ->
  {Block.with(lbl, K.rev(Sx.Ins, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}),
     K.rev(Sx.Ins, Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Nil{}), Nil{})), t) ==
   Tt.Tail.block(lbl, Tt.Tail.start(vars, ids, t)) : Sx.Block}:
  match t:
    case Tt.Tail{+bc, +bm, +be}:
      +vm = Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Nil{})
      +vc = Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{})
      +eq : {K.rev(Sx.Ins, K.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{})), bc) ==
        Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)) : List<&2, Sx.Ins>} =
        Equal.trans(List<&2, Sx.Ins>,
          K.rev(Sx.Ins, K.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{})), bc),
          K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)),
          Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
          K.rev.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{}), bc),
          Equal.trans(List<&2, Sx.Ins>,
            K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)),
            K.app(Sx.Ins, vm, K.app(Sx.Ins, vc, bc)),
            Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
            K.rev.rev(Sx.Ins, vm, Nil{}, K.app(Sx.Ins, vc, bc)),
            Equal.trans(List<&2, Sx.Ins>,
              K.app(Sx.Ins, vm, K.app(Sx.Ins, vc, bc)),
              K.app(Sx.Ins, vm, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
              Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
              Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => K.app(Sx.Ins, vm, xs), K.app(Sx.Ins, vc, bc),
                Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc),
                Equal.sym(List<&2, Sx.Ins>, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc), K.app(Sx.Ins, vc, bc),
                  vars.clear.app(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc))),
              Equal.sym(List<&2, Sx.Ins>,
                Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
                K.app(Sx.Ins, vm, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)),
                vars.make.app(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc))))))
      Equal.cong(List<&2, Sx.Ins>, Sx.Block, xs => Sx.Block{lbl, Nil{}, xs, bm, be},
        K.rev(Sx.Ins, K.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{})), bc),
        Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)), eq)

def funs.end.rev(xs: List<&2, Sx.Block>, +x: Sx.Block, +acc: List<&2, Sx.Block>, +e0: De.Env) ->
  {De.Funs.go([De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}], Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, xs, Con{x, acc})}, Nil{}}}, e0) ==
   Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, xs, Con{x, acc}), Nil{})}]} : Maybe<&2, List<&2, Sx.Fun>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{y, rest}:
      funs.end.rev(rest, y, Con{x, acc}, e0)

def Loop.blocks(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids) -> List<&2, Sx.Block>:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  Con{Tt.Loop.head(t, ids, h), Con{Tt.Tail.block(U32.add(h, 1), Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))),
    Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)),
      Con{Tt.Tail.block(U32.add(h, 3), Tt.Code.body(c, ids, nc, Tt.Tail.leave())), Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}})}}

def Loop.body.raws(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, rest: List<&2, De.Raw>) -> List<&2, De.Raw>:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  Con{De.Raw{Sx.Opc.Label{}, [h]},
    Rw.Exp.raws(t, ids, nt,
      Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y),
      Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]},
      Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]},
      Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]},
        Rw.Code.raws(b, ids, nb, 0, 0,
          Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]},
          Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]},
          Con{De.Raw{Sx.Opc.Branch{}, [h]},
          Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]},
            Rw.Code.raws(c, ids, nc, 0, 0,
              Con{De.Raw{Sx.Opc.Return{}, Nil{}}, Con{De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}, rest}})}}}})}}}})}

def funs.loop(+h: U32, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +bs: List<&2, Sx.Block>, +e0: De.Env, +te: TypesOk(e0),
  +sb: {StructOk(b, False{}) == True{} : Bool}, +sc: {StructOk(c, False{}) == True{} : Bool}) ->
  {De.Funs.go(Loop.body.raws(h, t, b, c, ids, Nil{}), Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs}, Nil{}}}, e0) ==
   Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, Loop.blocks(h, t, b, c, ids), bs), Nil{})}]} : Maybe<&2, List<&2, Sx.Fun>>}:
  +nt = U32.add(h, 4)
  +y = Tt.Exp.next(t, nt)
  +nb = U32.inc(y)
  +nc = Tt.Code.next(b, nb)
  +tst = Tt.Test.ins(Tt.Exp.id(t, ids, nt), ids, y)
  +ct = K.rev(Sx.Ins, Tt.Exp.ins(t, ids, nt, Nil{}), Nil{})
  +ct2 : List<&2, Sx.Ins> = Con{tst, ct}
  +lhead = Tt.Loop.head(t, ids, h)
  +lhead0 : Sx.Block = Sx.Block{h, Nil{}, K.rev(Sx.Ins, ct2, Nil{}), Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}
  +eq_lh : {lhead0 == lhead : Sx.Block} =
    Equal.trans(Sx.Block, lhead0, Block.with(h, ct, Tt.Tail{[tst], Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}), lhead,
      {==}, block.with.exp(h, Nil{}, t, ids, nt, Tt.Tail{[tst], Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}))
  +bs1 : List<&2, Sx.Block> = Con{lhead, bs}
  +bb = Tt.Tail.block(U32.add(h, 1), Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2))))
  +b2 = Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h))
  +bc = Tt.Tail.block(U32.add(h, 3), Tt.Code.body(c, ids, nc, Tt.Tail.leave()))
  +lsb : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{})}
  +lsc : List<&2, Sx.Block> = Con{bc, Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}
  +bs2 = K.rev(Sx.Block, lsb, bs1)
  +bs3 : List<&2, Sx.Block> = Con{b2, bs2}
  +bs4 = K.rev(Sx.Block, lsc, bs3)
  +r_end : List<&2, De.Raw> = [De.Raw{Sx.Opc.FunctionEnd{}, Nil{}}]
  +r_c = Rw.Code.raws(c, ids, nc, 0, 0, Con{De.Raw{Sx.Opc.Return{}, Nil{}}, r_end})
  +r_l3 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 3)]}, r_c}
  +r_l2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 2)]}, Con{De.Raw{Sx.Opc.Branch{}, [h]}, r_l3}}
  +r_b = Rw.Code.raws(b, ids, nb, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [U32.add(h, 2)]}, r_l2})
  +r_l1 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [U32.add(h, 1)]}, r_b}
  +r_bc : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)]}, r_l1}
  +r_lm : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0]}, r_bc}
  +r_tst : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(t, ids, nt), ids, y), r_lm}
  +r_lh : List<&2, De.Raw> = Rw.Exp.raws(t, ids, nt, r_tst)
  +eq_bb = block.with.nil(U32.add(h, 1), Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2))))
  +eq_bc = block.with.nil(U32.add(h, 3), Tt.Code.body(c, ids, nc, Tt.Tail.leave()))
  +lrest : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc})}
  +lblocks : List<&2, Sx.Block> = Con{lhead, lrest}
  +eq_bs : {bs4 == K.rev(Sx.Block, lblocks, bs) : List<&2, Sx.Block>} =
    Equal.trans(List<&2, Sx.Block>, bs4, K.rev(Sx.Block, K.app(Sx.Block, lsb, Con{b2, lsc}), bs1), K.rev(Sx.Block, lblocks, bs),
      Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.app(Sx.Block, lsb, Con{b2, lsc}), bs1), bs4, rev.cat(Sx.Block, lsb, Con{b2, lsc}, bs1)),
      Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, Con{bb, xs}, bs1),
        K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{}), Con{b2, lsc}),
        Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc}),
        Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc}),
          K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{}), Con{b2, lsc}),
          code.blocks.app(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc}))))
  +hstep_b : {De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0) == De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
      De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
      De.Funs.go(r_b, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs1, U32.add(h, 1), Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
      De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0),
      funs.go.label(U32.add(h, 1), r_b, 13, Tt.Ty.main(), Nil{}, bs1, Nil{}, e0),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(r_b, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs1, U32.add(h, 1), Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
        De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{Block.with(U32.add(h, 1), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))), Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{})}, bs1)}, Nil{}}}, e0),
        De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0),
        funs.code(b, False{}, ids, nb, 0, 0, Sx.Opc.Branch{}, [U32.add(h, 2)], Sx.Term.branch{U32.add(h, 2)}, r_l2, 13, Tt.Ty.main(), Nil{}, bs1, U32.add(h, 1), Nil{}, Nil{}, e0, te, {==}, {==}, sb),
        Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{})}, bs1)}, Nil{}}}, e0),
          Block.with(U32.add(h, 1), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))), bb, eq_bb)))
  +hstep_l2 : {De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0) == De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
      De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0),
      De.Funs.go(Con{De.Raw{Sx.Opc.Branch{}, [h]}, r_l3}, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs2, U32.add(h, 2), Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
      De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0),
      funs.go.label(U32.add(h, 2), Con{De.Raw{Sx.Opc.Branch{}, [h]}, r_l3}, 13, Tt.Ty.main(), Nil{}, bs2, Nil{}, e0),
      funs.go.end(Sx.Opc.Branch{}, [h], r_l3, 13, Tt.Ty.main(), Nil{}, bs2, U32.add(h, 2), Nil{}, Sx.Merge.none{}, Nil{}, e0, Sx.Term.branch{h}, {==}, {==}))
  +hstep_c : {De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0) == De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs4}, Nil{}}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
      De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0),
      De.Funs.go(r_c, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs3, U32.add(h, 3), Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
      De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs4}, Nil{}}}, e0),
      funs.go.label(U32.add(h, 3), r_c, 13, Tt.Ty.main(), Nil{}, bs3, Nil{}, e0),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(r_c, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs3, U32.add(h, 3), Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
        De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{Block.with(U32.add(h, 3), Nil{}, Tt.Code.body(c, ids, nc, Tt.Tail.leave())), Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}, bs3)}, Nil{}}}, e0),
        De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs4}, Nil{}}}, e0),
        funs.code(c, False{}, ids, nc, 0, 0, Sx.Opc.Return{}, Nil{}, Sx.Term.leave{}, r_end, 13, Tt.Ty.main(), Nil{}, bs3, U32.add(h, 3), Nil{}, Nil{}, e0, te, {==}, {==}, sc),
        Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})}, bs3)}, Nil{}}}, e0),
          Block.with(U32.add(h, 3), Nil{}, Tt.Code.body(c, ids, nc, Tt.Tail.leave())), bc, eq_bc)))
  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
    De.Funs.go(Con{De.Raw{Sx.Opc.Label{}, [h]}, r_lh}, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs}, Nil{}}}, e0),
    De.Funs.go(r_lh, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
    Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
    funs.go.label(h, r_lh, 13, Tt.Ty.main(), Nil{}, bs, Nil{}, e0),
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
      De.Funs.go(r_lh, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
      De.Funs.go(r_tst, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct, Sx.Merge.none{}}, Nil{}}}, e0),
      Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
      funs.exp(t, ids, nt, r_tst, 13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, Nil{}, e0, te),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(r_tst, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct, Sx.Merge.none{}}, Nil{}}}, e0),
        De.Funs.go(r_lm, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct2, Sx.Merge.none{}}, Nil{}}}, e0),
        Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
        funs.test(Tt.Exp.id(t, ids, nt), ids, y, r_lm, 13, Tt.Ty.main(), Nil{}, bs, h, ct, Nil{}, e0, te),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_lm, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct2, Sx.Merge.none{}}, Nil{}}}, e0),
          De.Funs.go(r_bc, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct2, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}}, Nil{}}}, e0),
          Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
          funs.go.merge(Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0], r_bc, 13, Tt.Ty.main(), Nil{}, bs, h, ct2, Nil{}, e0, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, {==}, {==}),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_bc, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, bs, h, Nil{}, ct2, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}}, Nil{}}}, e0),
            De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, Con{lhead0, bs}}, Nil{}}}, e0),
            Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
            funs.go.end(Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)], r_l1, 13, Tt.Ty.main(), Nil{}, bs, h, ct2, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Nil{}, e0, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}, {==}, {==}),
            Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
              De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, Con{lhead0, bs}}, Nil{}}}, e0),
              De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
              Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
              Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, Con{blk, bs}}, Nil{}}}, e0), lhead0, lhead, eq_lh),
              Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                De.Funs.go(r_l1, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
                De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0),
                Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
                hstep_b,
                Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                  De.Funs.go(r_l2, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs2}, Nil{}}}, e0),
                  De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0),
                  Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
                  hstep_l2,
                  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                    De.Funs.go(r_l3, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs3}, Nil{}}}, e0),
                    De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs4}, Nil{}}}, e0),
                    Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
                    hstep_c,
                    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
                      De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs4}, Nil{}}}, e0),
                      De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, lblocks, bs)}, Nil{}}}, e0),
                      Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]},
                      Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, bbs => De.Funs.go(r_end, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bbs}, Nil{}}}, e0),
                        bs4, K.rev(Sx.Block, lblocks, bs), eq_bs),
                      funs.end.rev(lrest, lhead, bs, e0)))))))))))

def funs.main(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32, +e0: De.Env, +te: TypesOk(e0),
  +sa: {StructOk(a, False{}) == True{} : Bool}, +sb: {StructOk(b, False{}) == True{} : Bool}, +sc: {StructOk(c, False{}) == True{} : Bool}) ->
  {De.Funs.go(Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{}), Some{De.Funs{De.Open.none{}, Nil{}}}, e0) ==
   Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{vars, a, t, b, c}, ids, l)}]} : Maybe<&2, List<&2, Sx.Fun>>}:
  +na = U32.inc(l)
  +h = Tt.Code.next(a, na)
  +r_loop = Loop.body.raws(h, t, b, c, ids, Nil{})
  +r_a = Rw.Code.raws(a, ids, na, 0, 0, Con{De.Raw{Sx.Opc.Branch{}, [h]}, r_loop})
  +r_cl = Rw.Clear.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r_a)
  +r_vr = Rw.Vars.raws(U32.to_nat(vars), Sh.Ids.var(ids, 0), r_cl)
  +r_lbl : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, r_vr}
  +cv = K.rev(Sx.Ins, Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Nil{}), Nil{})
  +cc = K.rev(Sx.Ins, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), cv)
  +ba0 = Block.with(l, cc, Tt.Code.body(a, ids, na, Tt.Tail.goto(h)))
  +ba = Tt.Tail.block(l, Tt.Tail.start(vars, ids, Tt.Code.body(a, ids, na, Tt.Tail.goto(h))))
  +lsa : List<&2, Sx.Block> = Con{ba, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{})}
  +bs1 = K.rev(Sx.Block, lsa, Nil{})
  +lblocks = Loop.blocks(h, t, b, c, ids)
  +all_bs = Tt.Shader.blocks(Sh.Shader{vars, a, t, b, c}, ids, l)
  +hfn : {De.Funs.go(Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{}), Some{De.Funs{De.Open.none{}, Nil{}}}, e0) ==
    De.Funs.go(r_vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0) : Maybe<&2, List<&2, Sx.Fun>>} =
    (%Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 11), Some{Tt.Ty.main()}, types.t11(e0, te)) :
      {De.Funs.go(r_lbl, Maybe.bind(&2, De.Line, De.Funs, Maybe.map(&2, Sx.Ty, De.Line, x => De.Line.start{13, x}, _), ln => De.Funs.step(De.Funs{De.Open.none{}, Nil{}}, ln)), e0) ==
       De.Funs.go(r_vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0) : Maybe<&2, List<&2, Sx.Fun>>};
     {==})
  +eq_all : {K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{}) == all_bs : List<&2, Sx.Block>} =
    Equal.trans(List<&2, Sx.Block>,
      K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{}),
      K.rev(Sx.Block, bs1, K.app(Sx.Block, lblocks, Nil{})),
      all_bs,
      K.rev.rev(Sx.Block, lblocks, bs1, Nil{}),
      Equal.trans(List<&2, Sx.Block>,
        K.rev(Sx.Block, bs1, K.app(Sx.Block, lblocks, Nil{})),
        K.rev(Sx.Block, bs1, lblocks),
        all_bs,
        Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => K.rev(Sx.Block, bs1, xs), K.app(Sx.Block, lblocks, Nil{}), lblocks, K.app.nil(Sx.Block, lblocks)),
        Equal.trans(List<&2, Sx.Block>,
          K.rev(Sx.Block, K.rev(Sx.Block, lsa, Nil{}), lblocks),
          K.app(Sx.Block, lsa, lblocks),
          all_bs,
          K.rev.rev(Sx.Block, lsa, Nil{}, lblocks),
          Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{ba, xs},
            K.app(Sx.Block, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{}), lblocks),
            Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), lblocks),
            Equal.sym(List<&2, Sx.Block>, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), lblocks),
              K.app(Sx.Block, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{}), lblocks),
              code.blocks.app(a, ids, na, 0, 0, Tt.Tail.goto(h), lblocks))))))
  Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
    De.Funs.go(Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{}), Some{De.Funs{De.Open.none{}, Nil{}}}, e0),
    De.Funs.go(r_vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
    Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]},
    hfn,
    Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
      De.Funs.go(r_vr, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, Sx.Merge.none{}}, Nil{}}}, e0),
      De.Funs.go(r_cl, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cv, Sx.Merge.none{}}, Nil{}}}, e0),
      Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]},
      funs.vars(U32.to_nat(vars), Sh.Ids.var(ids, 0), r_cl, 13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, Nil{}, e0, te),
      Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
        De.Funs.go(r_cl, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cv, Sx.Merge.none{}}, Nil{}}}, e0),
        De.Funs.go(r_a, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cc, Sx.Merge.none{}}, Nil{}}}, e0),
        Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]},
        funs.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r_a, 13, Tt.Ty.main(), Nil{}, Nil{}, l, cv, Nil{}, e0),
        Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
          De.Funs.go(r_a, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cc, Sx.Merge.none{}}, Nil{}}}, e0),
          De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
          Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]},
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_a, Some{De.Funs{De.Open.block{13, Tt.Ty.main(), Nil{}, Nil{}, l, Nil{}, cc, Sx.Merge.none{}}, Nil{}}}, e0),
            De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{ba0, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{})}, Nil{})}, Nil{}}}, e0),
            De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
            funs.code(a, False{}, ids, na, 0, 0, Sx.Opc.Branch{}, [h], Sx.Term.branch{h}, r_loop, 13, Tt.Ty.main(), Nil{}, Nil{}, l, cc, Nil{}, e0, te, {==}, {==}, sa),
            Equal.cong(Sx.Block, Maybe<&2, List<&2, Sx.Fun>>, blk => De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, Con{blk, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{})}, Nil{})}, Nil{}}}, e0),
              ba0, ba, block.start.eq(l, vars, ids, Tt.Code.body(a, ids, na, Tt.Tail.goto(h))))),
          Equal.trans(Maybe<&2, List<&2, Sx.Fun>>,
            De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0),
            Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{})}]},
            Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]},
            funs.loop(h, t, b, c, ids, bs1, e0, te, sb, sc),
            Equal.cong(List<&2, Sx.Block>, Maybe<&2, List<&2, Sx.Fun>>, bbs => Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, bbs}]},
              K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{}), all_bs, eq_all))))))

# Structural validity of the machine shader
# -----------------------------------------

def struct.ok.seq(c: Sh.Code, +k: Sh.Code, +hc: {StructOk(c, False{}) == True{} : Bool}, +hk: {StructOk(k, False{}) == True{} : Bool}) ->
  {StructOk(Ks.Seq(c, k), False{}) == True{} : Bool}:
  match c hc:
    case Sh.Code.end{} _:
      hk
    case Sh.Code.set{_, _, d} hd:
      struct.ok.seq(d, k, hd, hk)
    case Sh.Code.put{_, _, _, d} hd:
      struct.ok.seq(d, k, hd, hk)
    case Sh.Code.if{_, +a, +b, +d} +hi:
      +ha = K.and.l(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi)
      +hbd = K.and.r(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi)
      +hb = K.and.l(StructOk(b, False{}), StructOk(d, False{}), hbd)
      +hd = K.and.r(StructOk(b, False{}), StructOk(d, False{}), hbd)
      Rw.and.both(StructOk(a, False{}), StructOk(b, False{}) && StructOk(Ks.Seq(d, k), False{}), ha,
        Rw.and.both(StructOk(b, False{}), StructOk(Ks.Seq(d, k), False{}), hb, struct.ok.seq(d, k, hd, hk)))
    case Sh.Code.switch{_, +cs, +d} +hsw:
      Rw.and.both(StructOk(cs, True{}), StructOk(Ks.Seq(d, k), False{}),
        K.and.l(StructOk(cs, True{}), StructOk(d, False{}), hsw),
        struct.ok.seq(d, k, K.and.r(StructOk(cs, True{}), StructOk(d, False{}), hsw), hk))
    case Sh.Code.case{_, _} e:
      K.ft({StructOk(Ks.Seq(Sh.Code.case{Sh.Code.end{}, Sh.Code.end{}}, k), False{}) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

def struct.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>,
  +hx: {StructOk(Ma.Ops.cases(xs), True{}) == True{} : Bool}, +hy: {StructOk(Ma.Ops.cases(ys), True{}) == True{} : Bool}) ->
  {StructOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), True{}) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      Rw.and.both(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)), True{}),
        K.and.l(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(rest), True{}), h0),
        struct.ok.cases.app(rest, ys, K.and.r(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(rest), True{}), h0), hy))

def struct.ok.a() -> {StructOk(Ks.A(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def struct.ok.z() -> {StructOk(Ks.Z(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def struct.ok.head() -> {StructOk(Ks.Turn.head(), False{}) == True{} : Bool}:
  {==}

def struct.ok.o1() -> {StructOk(Ma.Ops.cases(Ks.Ops1()), True{}) == True{} : Bool}:
  {==}

def struct.ok.o2() -> {StructOk(Ma.Ops.cases(Ks.Ops2()), True{}) == True{} : Bool}:
  {==}

def struct.ok.o3() -> {StructOk(Ma.Ops.cases(Ks.Ops3()), True{}) == True{} : Bool}:
  {==}

def struct.ok.o4() -> {StructOk(Ma.Ops.cases(Ks.Ops4()), True{}) == True{} : Bool}:
  {==}

def struct.ok.tested() -> {StructOk(Ma.Tested(Ks.Turn.tail()), False{}) == True{} : Bool}:
  {==}

def struct.ok.all() -> {StructOk(Ma.Ops.cases(Ma.Ops.all()), True{}) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {StructOk(Ma.Ops.cases(_), True{}) == True{} : Bool}
  struct.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), struct.ok.o1(),
    struct.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), struct.ok.o2(),
      struct.ok.cases.app(Ks.Ops3(), Ks.Ops4(), struct.ok.o3(), struct.ok.o4())))

def struct.ok.b() -> {StructOk(Ma.Turn(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {StructOk(_, False{}) == True{} : Bool}
  struct.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), struct.ok.head(),
    Rw.and.both(StructOk(Ma.Ops.cases(Ma.Ops.all()), True{}), StructOk(Ma.Tested(Ks.Turn.tail()), False{}), struct.ok.all(), struct.ok.tested()))

# Putting the module together
# ---------------------------

def out.words.eq(o: Sh.Out) ->
  {Sh.Out.words(o) == Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}:
  match o:
    case Sh.Out{_, _}:
      {==}

def decode.header(+n: U32, +rest: List<&2, U32>, +name: List<&2, U32>) ->
  {De.Module.decode(Con{119734787, Con{66816, Con{0, Con{n, Con{0, rest}}}}}, name) == Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, De.Module.raws(rest),
    rs => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs, Some{De.Env.new()}, Nil{}), h => De.Head.module(h, List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{n, Con{0, rest}}}}}), name))) : Maybe<&2, Sx.Module>}:
  {==}

def env.with_globals.entries(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.entries(Rw.Env.with_globals(e, gs)) == De.Env.entries(e) : List<&2, De.Entry>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.entries(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {De.Env.entries(Rw.Env.with_consts(e, cs)) == De.Env.entries(e) : List<&2, De.Entry>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.modes(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.modes(Rw.Env.with_globals(e, gs)) == De.Env.modes(e) : List<&2, De.Mode>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_consts.modes(e: De.Env, +cs: Tr.Tree<Sx.Const>) -> {De.Env.modes(Rw.Env.with_consts(e, cs)) == De.Env.modes(e) : List<&2, De.Mode>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.consts(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.consts(Rw.Env.with_globals(e, gs)) == De.Env.consts(e) : Tr.Tree<Sx.Const>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env.with_globals.globals(e: De.Env, +gs: List<&2, Sx.Global>) -> {De.Env.globals(Rw.Env.with_globals(e, gs)) == gs : List<&2, Sx.Global>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env0.entries() -> {De.Env.entries(Rw.Env0()) == De.Env.entries(Rw.head.env0()) : List<&2, De.Entry>}:
  Equal.trans(List<&2, De.Entry>,
    De.Env.entries(Rw.Env.with_globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())),
    De.Env.entries(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))),
    De.Env.entries(Rw.head.env0()),
    env.with_globals.entries(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    env.with_consts.entries(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.modes() -> {De.Env.modes(Rw.Env0()) == De.Env.modes(Rw.head.env0()) : List<&2, De.Mode>}:
  Equal.trans(List<&2, De.Mode>,
    De.Env.modes(Rw.Env.with_globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())),
    De.Env.modes(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))),
    De.Env.modes(Rw.head.env0()),
    env.with_globals.modes(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    env.with_consts.modes(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.consts() -> {De.Env.consts(Rw.Env0()) == Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}) : Tr.Tree<Sx.Const>}:
  Equal.trans(Tr.Tree<Sx.Const>,
    De.Env.consts(Rw.Env.with_globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())),
    De.Env.consts(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))),
    Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}),
    env.with_globals.consts(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals()),
    Rw.env.with_consts.consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})))

def env0.globals() -> {De.Env.globals(Rw.Env0()) == Tt.Globals() : List<&2, Sx.Global>}:
  env.with_globals.globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())

def head.env0.entry() -> {De.Entries.find(De.Env.entries(Rw.head.env0()), [1852399981, 0]) == Some{13} : Maybe<&2, U32>}:
  {==}

def head.env0.size() -> {De.Modes.find(De.Env.modes(Rw.head.env0()), 13, 17) == Some{[1, 1, 1]} : Maybe<&2, List<&2, U32>>}:
  {==}

def head.env0.f32() ->
  {De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4462) == False{} : Bool}:
  {==}

def module.of.funs(funs: Maybe<&2, List<&2, Sx.Fun>>, +words: Nat,
  +ef32: {De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462) == False{} : Bool}) ->
  {De.Module.of(words, Rw.Env0(), Some{13}, Some{Sx.Three{1, 1, 1}}, funs) ==
   Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}:
  match funs:
    case None{}:
      {==}
    case Some{fs}:
      %Equal.sym(Bool, De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462), False{}, ef32) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, _, De.Env.consts(Rw.Env0()), De.Env.globals(Rw.Env0()), fs}} ==
         Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      %Equal.sym(Tr.Tree<Sx.Const>, De.Env.consts(Rw.Env0()), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), env0.consts()) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, _, De.Env.globals(Rw.Env0()), fs}} ==
         Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      %Equal.sym(List<&2, Sx.Global>, De.Env.globals(Rw.Env0()), Tt.Globals(), env0.globals()) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), _, fs}} ==
         Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      {==}

def head.module.of(+words: Nat, +funs: Maybe<&2, List<&2, Sx.Fun>>, +rs: List<&2, De.Raw>,
  +hf: {De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0()) == funs : Maybe<&2, List<&2, Sx.Fun>>}) ->
  {De.Head.module(De.Head{Rw.Env0(), Nil{}, rs}, words, [1852399981, 0]) ==
   Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}:
  +e_ent : {De.Entries.find(De.Env.entries(Rw.Env0()), [1852399981, 0]) == Some{13} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, De.Entries.find(De.Env.entries(Rw.Env0()), [1852399981, 0]), De.Entries.find(De.Env.entries(Rw.head.env0()), [1852399981, 0]), Some{13},
      Equal.cong(List<&2, De.Entry>, Maybe<&2, U32>, es => De.Entries.find(es, [1852399981, 0]), De.Env.entries(Rw.Env0()), De.Env.entries(Rw.head.env0()), env0.entries()),
      head.env0.entry())
  +e_mod : {De.Modes.find(De.Env.modes(Rw.Env0()), 13, 17) == Some{[1, 1, 1]} : Maybe<&2, List<&2, U32>>} =
    Equal.trans(Maybe<&2, List<&2, U32>>, De.Modes.find(De.Env.modes(Rw.Env0()), 13, 17), De.Modes.find(De.Env.modes(Rw.head.env0()), 13, 17), Some{[1, 1, 1]},
      Equal.cong(List<&2, De.Mode>, Maybe<&2, List<&2, U32>>, ms => De.Modes.find(ms, 13, 17), De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), env0.modes()),
      head.env0.size())
  +e_f32 : {De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462) == False{} : Bool} =
    Equal.trans(Bool,
      De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462),
      De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.head.env0()), 13, 4462),
      False{},
      Equal.cong(List<&2, De.Mode>, Bool, ms => De.Modes.has_32(ms, 13, 4459) && De.Modes.has_32(ms, 13, 4461) && De.Modes.has_32(ms, 13, 4462), De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), env0.modes()),
      head.env0.f32())
  %Equal.sym(Maybe<&2, U32>, De.Entries.find(De.Env.entries(Rw.Env0()), [1852399981, 0]), Some{13}, e_ent) :
    {De.Module.of(words, Rw.Env0(), _, Maybe.or(&2, Sx.Three, None{}, Maybe.bind(&2, U32, Sx.Three, _, g => Maybe.bind(&2, List<&2, U32>, Sx.Three, De.Modes.find(De.Env.modes(Rw.Env0()), g, 17), xs => De.Three.of(xs)))), De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0())) ==
     Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, De.Modes.find(De.Env.modes(Rw.Env0()), 13, 17), Some{[1, 1, 1]}, e_mod) :
    {De.Module.of(words, Rw.Env0(), Some{13}, Maybe.bind(&2, List<&2, U32>, Sx.Three, _, xs => De.Three.of(xs)), De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0())) ==
     Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0()), funs, hf) :
    {De.Module.of(words, Rw.Env0(), Some{13}, Some{Sx.Three{1, 1, 1}}, _) ==
     Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}
  module.of.funs(funs, words, e_f32)

def shader.main.open(+s: Sh.Shader) ->
  {Tt.Shader.main(s) == Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Sx.Fun}:
  {==}

def shader.module.open(+words: Nat, +s: Sh.Shader) ->
  {Tt.Shader.module(words, s) == Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]} : Sx.Module}:
  {==}

def shader.main.eq(+s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32}) ->
  {Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)} == Tt.Shader.main(s) : Sx.Fun}:
  +s1 : Sh.Shader = Sh.Shader{Ma.Vars.count(), a, t, b, c}
  +e_vars : {Tt.Shader.vars(s) == Ma.Vars.count() : U32} =
    Equal.cong(Sh.Shader, U32, x => Tt.Shader.vars(x), s, s1, hs)
  +e_lbl : {Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)) == 120 : U32} =
    Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)), Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()), 120,
      Equal.cong(U32, U32, v => Sh.Ids.var(Tt.Shader.ids(s), v), Tt.Shader.vars(s), Ma.Vars.count(), e_vars), hl)
  Equal.trans(Sx.Fun,
    Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s1, Ks.Ids0(), 120)},
    Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))},
    Tt.Shader.main(s),
    Equal.cong(List<&2, Sx.Block>, Sx.Fun, bs => Sx.Fun{13, Tt.Ty.main(), Nil{}, bs},
      Tt.Shader.blocks(s1, Ks.Ids0(), 120), Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s))),
      Equal.trans(List<&2, Sx.Block>, Tt.Shader.blocks(s1, Ks.Ids0(), 120), Tt.Shader.blocks(s, Ks.Ids0(), 120),
        Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s))),
        Equal.cong(Sh.Shader, List<&2, Sx.Block>, x => Tt.Shader.blocks(x, Ks.Ids0(), 120), s1, s, Equal.sym(Sh.Shader, s, s1, hs)),
        Equal.trans(List<&2, Sx.Block>, Tt.Shader.blocks(s, Ks.Ids0(), 120), Tt.Shader.blocks(s, Tt.Shader.ids(s), 120),
          Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s))),
          Equal.cong(Sh.Ids, List<&2, Sx.Block>, i => Tt.Shader.blocks(s, i, 120), Ks.Ids0(), Tt.Shader.ids(s), Equal.sym(Sh.Ids, Tt.Shader.ids(s), Ks.Ids0(), hi)),
          Equal.cong(U32, List<&2, Sx.Block>, l => Tt.Shader.blocks(s, Tt.Shader.ids(s), l), 120, Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)),
            Equal.sym(U32, Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)), 120, e_lbl))))),
    Equal.sym(Sx.Fun, Tt.Shader.main(s), Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))}, shader.main.open(s)))

def shader.module.eq(+words: Nat, +s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hk: {Tt.Shader.ks(s) == Ks.KS() : List<&2, U32>},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32}) ->
  {Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(),
    [Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}]} ==
   Tt.Shader.module(words, s) : Sx.Module}:
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}
  Equal.trans(Sx.Module,
    Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
    Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]},
    Tt.Shader.module(words, s),
    Equal.trans(Sx.Module,
      Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
      Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
      Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]},
      Equal.cong(List<&2, U32>, Sx.Module, ks => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(ks, 18, Tr.Tree.none{}), Tt.Globals(), [f0]},
        Ks.KS(), Tt.Shader.ks(s), Equal.sym(List<&2, U32>, Tt.Shader.ks(s), Ks.KS(), hk)),
      Equal.cong(Sx.Fun, Sx.Module, fn => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [fn]},
        f0, Tt.Shader.main(s), shader.main.eq(s, a, t, b, c, hs, hi, hl))),
    Equal.sym(Sx.Module, Tt.Shader.module(words, s),
      Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]}, shader.module.open(words, s)))

def shader.raws.open(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Rw.Shader.raws(a, t, b, c) == Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))) : List<&2, De.Raw>}:
  {==}

def head.go.main(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32, +e0: De.Env) ->
  {De.Head.go(Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{}), Some{e0}, Nil{}) == Some{De.Head{e0, Nil{}, Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{})}} : Maybe<&2, De.Head>}:
  {==}

def decode.bind.raws(+words: Nat, +mrs: Maybe<&2, List<&2, De.Raw>>, +rs: List<&2, De.Raw>, +h: De.Head, +out: Maybe<&2, Sx.Module>,
  e1: {mrs == Some{rs} : Maybe<&2, List<&2, De.Raw>>},
  e2: {De.Head.go(rs, Some{De.Env.new()}, Nil{}) == Some{h} : Maybe<&2, De.Head>},
  e3: {De.Head.module(h, words, [1852399981, 0]) == out : Maybe<&2, Sx.Module>}) ->
  {Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, mrs,
     rs0 => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs0, Some{De.Env.new()}, Nil{}), h0 => De.Head.module(h0, words, [1852399981, 0]))) == out : Maybe<&2, Sx.Module>}:
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, mrs, Some{rs}, e1) :
    {Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, _,
       rs0 => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs0, Some{De.Env.new()}, Nil{}), h0 => De.Head.module(h0, words, [1852399981, 0]))) == out : Maybe<&2, Sx.Module>}
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(rs, Some{De.Env.new()}, Nil{}), Some{h}, e2) :
    {Maybe.bind(&2, De.Head, Sx.Module, _, h0 => De.Head.module(h0, words, [1852399981, 0])) == out : Maybe<&2, Sx.Module>}
  e3

def maybe.map.some(-A: Data, -B: Data, -f: A -> B, +x: A) ->
  {Maybe.map(&2, A, B, f, Some{x}) == Some{f(x)} : Maybe<&2, B>}:
  {==}

def decode.of(+n: U32, +rest: List<&2, U32>, +s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +hr: {De.Module.raws(rest) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}} : Maybe<&2, List<&2, De.Raw>>},
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hk: {Tt.Shader.ks(s) == Ks.KS() : List<&2, U32>},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32},
  +sa: {StructOk(a, False{}) == True{} : Bool}, +sb: {StructOk(b, False{}) == True{} : Bool}, +sc: {StructOk(c, False{}) == True{} : Bool}) ->
  {De.Module.decode(Con{119734787, Con{66816, Con{0, Con{n, Con{0, rest}}}}}, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, Con{119734787, Con{66816, Con{0, Con{n, Con{0, rest}}}}}), s)} : Maybe<&2, Sx.Module>}:
  +ws : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{n, Con{0, rest}}}}}
  +words = List.length(&2, U32, ws)
  +mr = Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}
  -mk : List<&2, Sx.Fun> -> Sx.Module = fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}
  +hh : {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>} =
    Equal.trans(Maybe<&2, De.Head>,
      De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}, Some{De.Env.new()}, Nil{}),
      De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr)))}, Some{De.Env.new()}, Nil{}),
      Some{De.Head{Rw.Env0(), Nil{}, mr}},
      Equal.cong(List<&2, De.Raw>, Maybe<&2, De.Head>, rs => De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, rs}, Some{De.Env.new()}, Nil{}),
        Rw.Shader.raws(a, t, b, c), Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr))), shader.raws.open(a, t, b, c)),
      Equal.trans(Maybe<&2, De.Head>,
        De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr)))}, Some{De.Env.new()}, Nil{}),
        De.Head.go(mr, Some{Rw.Env0()}, Nil{}),
        Some{De.Head{Rw.Env0(), Nil{}, mr}},
        Rw.head.go.all(mr),
        head.go.main(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Rw.Env0())))
  +hf : {De.Funs.go(mr, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0()) == Some{[f0]} : Maybe<&2, List<&2, Sx.Fun>>} =
    funs.main(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Rw.Env0(), env0.types(), sa, sb, sc)
  +hmod1 : {De.Head.module(De.Head{Rw.Env0(), Nil{}, mr}, words, [1852399981, 0]) == Some{mk([f0])} : Maybe<&2, Sx.Module>} =
    Equal.trans(Maybe<&2, Sx.Module>,
      De.Head.module(De.Head{Rw.Env0(), Nil{}, mr}, words, [1852399981, 0]),
      Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, mk, Some{[f0]}),
      Some{mk([f0])},
      head.module.of(words, Some{[f0]}, mr, hf),
      maybe.map.some(List<&2, Sx.Fun>, Sx.Module, mk, [f0]))
  +hmod : {De.Head.module(De.Head{Rw.Env0(), Nil{}, mr}, words, [1852399981, 0]) == Some{Tt.Shader.module(words, s)} : Maybe<&2, Sx.Module>} =
    Equal.trans(Maybe<&2, Sx.Module>,
      De.Head.module(De.Head{Rw.Env0(), Nil{}, mr}, words, [1852399981, 0]),
      Some{mk([f0])},
      Some{Tt.Shader.module(words, s)},
      hmod1,
      Equal.cong(Sx.Module, Maybe<&2, Sx.Module>, m => Some{m},
        mk([f0]), Tt.Shader.module(words, s),
        shader.module.eq(words, s, a, t, b, c, hs, hk, hi, hl)))
  Equal.trans(Maybe<&2, Sx.Module>,
    De.Module.decode(ws, [1852399981, 0]),
    Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, De.Module.raws(rest),
      rs => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs, Some{De.Env.new()}, Nil{}), h => De.Head.module(h, words, [1852399981, 0]))),
    Some{Tt.Shader.module(words, s)},
    decode.header(n, rest, [1852399981, 0]),
    decode.bind.raws(words, De.Module.raws(rest), Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)},
      De.Head{Rw.Env0(), Nil{}, mr}, Some{Tt.Shader.module(words, s)}, hr, hh, hmod))

def tree.of(+ws: List<&2, U32>, +o: Sh.Out, +s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +ew: {ws == Sh.Out.words(o) : List<&2, U32>},
  +hr: {De.Module.raws(List.reverse(&2, U32, Rw.Out.ws(o))) == Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}} : Maybe<&2, List<&2, De.Raw>>},
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hk: {Tt.Shader.ks(s) == Ks.KS() : List<&2, U32>},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32},
  +sa: {StructOk(a, False{}) == True{} : Bool}, +sb: {StructOk(b, False{}) == True{} : Bool}, +sc: {StructOk(c, False{}) == True{} : Bool}) ->
  {De.Module.decode(ws, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>}:
  +ws0 : List<&2, U32> = Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}}
  +ew0 : {ws == ws0 : List<&2, U32>} = Equal.trans(List<&2, U32>, ws, Sh.Out.words(o), ws0, ew, out.words.eq(o))
  %Equal.sym(List<&2, U32>, ws, ws0, ew0) :
    {De.Module.decode(_, [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, _), s)} : Maybe<&2, Sx.Module>}
  decode.of(Rw.Out.n(o), List.reverse(&2, U32, Rw.Out.ws(o)), s, a, t, b, c, hr, hs, hk, hi, hl, sa, sb, sc)

# The decoder gives the tree of the machine
def tree() -> {De.Module.decode(Ma.Machine.words(), [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, Ma.Machine.words()), Ma.Machine.shader())} : Maybe<&2, Sx.Module>}:
  tree.of(Ma.Machine.words(),
    Rw.Shader.out(Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader())),
    Ma.Machine.shader(), Ks.A(Ma.Machine.shader()), Ks.T(Ma.Machine.shader()), Ma.Turn(), Ks.Z(Ma.Machine.shader()),
    Rw.machine.words.eq(), Rw.machine.raws(), Ks.shader.parts(), Ks.shader.ks(), Ks.shader.ids(), Ks.shader.label(),
    struct.ok.a(), struct.ok.b(), struct.ok.z())
