import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/decode.bend as De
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

def app.step(-A: Data, +a: List<&2, A>, +b: List<&2, A>, +c: List<&2, A>, +x: List<&2, A>, +y: List<&2, A>, +z: List<&2, A>,
  h1: {x == K.app(A, a, y) : List<&2, A>}, h2: {y == K.app(A, b, c) : List<&2, A>}, h3: {z == K.app(A, a, b) : List<&2, A>}) ->
  {x == K.app(A, z, c) : List<&2, A>}:
  %Equal.sym(List<&2, A>, x, K.app(A, a, y), h1) : {_ == K.app(A, z, c) : List<&2, A>}
  %Equal.sym(List<&2, A>, y, K.app(A, b, c), h2) : {K.app(A, a, _) == K.app(A, z, c) : List<&2, A>}
  %Equal.sym(List<&2, A>, z, K.app(A, a, b), h3) : {K.app(A, a, K.app(A, b, c)) == K.app(A, _, c) : List<&2, A>}
  Equal.sym(List<&2, A>, K.app(A, K.app(A, a, b), c), K.app(A, a, K.app(A, b, c)), K.app.assoc(A, a, b, c))

def rev.step(-A: Data, +a: List<&2, A>, +b: List<&2, A>, +z: List<&2, A>, +acc: List<&2, A>,
  hz: {z == K.app(A, a, b) : List<&2, A>}) -> {K.rev(A, b, K.rev(A, a, acc)) == K.rev(A, z, acc) : List<&2, A>}:
  %Equal.sym(List<&2, A>, z, K.app(A, a, b), hz) : {K.rev(A, b, K.rev(A, a, acc)) == K.rev(A, _, acc) : List<&2, A>}
  Equal.sym(List<&2, A>, K.rev(A, K.app(A, a, b), acc), K.rev(A, b, K.rev(A, a, acc)), rev.cat(A, a, b, acc))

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
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      +j = Tt.Exp.next(i, n)
      +tail : List<&2, Sx.Ins> = [Tt.Place.ins(b, Tt.Exp.id(i, ids, n), ids, j), Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}]
      app.step(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), tail, rest, Tt.Exp.ins(i, ids, n, K.app(Sx.Ins, tail, rest)), K.app(Sx.Ins, tail, rest), Tt.Exp.ins(i, ids, n, tail),
        exp.ins.app(i, ids, n, K.app(Sx.Ins, tail, rest)), {==}, exp.ins.app(i, ids, n, tail))
    case Sh.Exp.op{+o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +u = Tt.Exp.next(y, j)
      +bi = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, Nil{})
      +bir = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest)
      +hy = app.step(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), bi, rest, Tt.Exp.ins(y, ids, j, bir), bir, Tt.Exp.ins(y, ids, j, bi),
        exp.ins.app(y, ids, j, bir), bin.ins.app(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest), exp.ins.app(y, ids, j, bi))
      app.step(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), Tt.Exp.ins(y, ids, j, bi), rest, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bir)), Tt.Exp.ins(y, ids, j, bir), Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)),
        exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bir)), hy, exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bi)))
    case Sh.Exp.ones{+x}:
      +i1 = Tt.Pure(Tt.Exp.next(x, n), Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, ids, n)])
      app.step(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1], rest, Tt.Exp.ins(x, ids, n, Con{i1, rest}), Con{i1, rest}, Tt.Exp.ins(x, ids, n, [i1]),
        exp.ins.app(x, ids, n, Con{i1, rest}), {==}, exp.ins.app(x, ids, n, [i1]))
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +sel = Tt.Pure(Tt.Exp.next(y, j), Tt.Ty.word(), Sx.Opc.Select{}, [t, Tt.Exp.id(x, ids, U32.inc(t)), Tt.Exp.id(y, ids, j)])
      +tst = Tt.Test.ins(Tt.Exp.id(c, ids, n), ids, t)
      +hy = app.step(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel], rest, Tt.Exp.ins(y, ids, j, Con{sel, rest}), Con{sel, rest}, Tt.Exp.ins(y, ids, j, [sel]),
        exp.ins.app(y, ids, j, Con{sel, rest}), {==}, exp.ins.app(y, ids, j, [sel]))
      +hx = app.step(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), Tt.Exp.ins(y, ids, j, [sel]), rest,
        Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})), Tt.Exp.ins(y, ids, j, Con{sel, rest}), Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])),
        exp.ins.app(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})), hy, exp.ins.app(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])))
      +tail0 : List<&2, Sx.Ins> = Con{tst, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel]))}
      +tailr : List<&2, Sx.Ins> = Con{tst, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest}))}
      app.step(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), tail0, rest, Tt.Exp.ins(c, ids, n, tailr), tailr, Tt.Exp.ins(c, ids, n, tail0),
        exp.ins.app(c, ids, n, tailr), Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{tst, xs}, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, Con{sel, rest})), K.app(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Tt.Exp.ins(y, ids, j, [sel])), rest), hx), exp.ins.app(c, ids, n, tail0))

def vars.make.app(k: Nat, +id: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Vars.make(k, id, rest) == K.app(Sx.Ins, Tt.Vars.make(k, id, Nil{}), rest) : List<&2, Sx.Ins>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{Sx.Ins.variable{id, Tt.Ty.to_var(), None{}}, xs}, Tt.Vars.make(p, U32.inc(id), rest), K.app(Sx.Ins, Tt.Vars.make(p, U32.inc(id), Nil{}), rest), vars.make.app(p, U32.inc(id), rest))

def vars.clear.app(k: Nat, +id: U32, +zero: U32, +rest: List<&2, Sx.Ins>) ->
  {Tt.Vars.clear(k, id, zero, rest) == K.app(Sx.Ins, Tt.Vars.clear(k, id, zero, Nil{}), rest) : List<&2, Sx.Ins>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Ins>, List<&2, Sx.Ins>, xs => Con{Sx.Ins.store{id, zero, False{}}, xs}, Tt.Vars.clear(p, U32.inc(id), zero, rest), K.app(Sx.Ins, Tt.Vars.clear(p, U32.inc(id), zero, Nil{}), rest), vars.clear.app(p, U32.inc(id), zero, rest))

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
      +hd = Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bd, xs}, Tt.Code.blocks(d, ids, nd, m, j, t, rest), K.app(Sx.Block, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), rest), code.blocks.app(d, ids, nd, m, j, t, rest))
      +rb0 : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0)}
      +rbr : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr)}
      +hb = Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bb, xs}, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr), K.app(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0), rest),
        app.step(Sx.Block, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), rd0, rest, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rdr), rdr, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), rd0),
          code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), rdr), hd, code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), rd0)))
      Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{ba, xs}, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rbr), K.app(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0), rest),
        app.step(Sx.Block, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), rb0, rest, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rbr), rbr, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), rb0),
          code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), rbr), hb, code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), rb0)))
    case Sh.Code.switch{+e, +cs, +d}:
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +rd0 : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +rdr : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, rest)}
      +hd = Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{bd, xs}, Tt.Code.blocks(d, ids, nd, m, j, t, rest), K.app(Sx.Block, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), rest), code.blocks.app(d, ids, nd, m, j, t, rest))
      app.step(Sx.Block, Tt.Code.blocks(cs, ids, na, l, l, t, Nil{}), rd0, rest, Tt.Code.blocks(cs, ids, na, l, l, t, rdr), rdr, Tt.Code.blocks(cs, ids, na, l, l, t, rd0),
        code.blocks.app(cs, ids, na, l, l, t, rdr), hd, code.blocks.app(cs, ids, na, l, l, t, rd0))
    case Sh.Code.case{+a, +cs}:
      +na = Tt.Code.next(a, n)
      +ba = Tt.Tail.block(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m)))
      +rc0 = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, Nil{})
      +rcr = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, rest)
      Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, xs => Con{ba, xs}, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcr), K.app(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0), rest),
        app.step(Sx.Block, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), rc0, rest, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rcr), rcr, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), rc0),
          code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), rcr), code.blocks.app(cs, ids, na, m, U32.inc(j), t, rest), code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), rc0)))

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
  (h, _) = te
  h

def types.t3(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}:
  (_, (h, _)) = te
  h

def types.t4(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 4) == Some{Tt.Ty.three()} : Maybe<&2, Sx.Ty>}:
  (_, (_, (h, _))) = te
  h

def types.t9(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 9) == Some{Tt.Ty.to_word()} : Maybe<&2, Sx.Ty>}:
  (_, (_, (_, (h, _)))) = te
  h

def types.t10(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 10) == Some{Tt.Ty.to_var()} : Maybe<&2, Sx.Ty>}:
  (_, (_, (_, (_, (h, _))))) = te
  h

def types.t11(+e: De.Env, te: TypesOk(e)) -> {De.Env.type(e, 11) == Some{Tt.Ty.main()} : Maybe<&2, Sx.Ty>}:
  (_, (_, (_, (_, (_, h))))) = te
  h

def env.with_globals.type(e: De.Env, +gs: List<&2, Sx.Global>, +t: U32) -> {De.Env.type(Rw.Env.with_globals(e, gs), t) == De.Env.type(e, t) : Maybe<&2, Sx.Ty>}:
  match e:
    case De.Env{_, _, _, _, _, _, _}:
      {==}

def env0.ty(+t: U32, +ty: Sx.Ty, h: {De.Env.type(Rw.head.env0(), t) == Some{ty} : Maybe<&2, Sx.Ty>}) -> {De.Env.type(Rw.Env0(), t) == Some{ty} : Maybe<&2, Sx.Ty>}:
  +ec = Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(Rw.Env0(), t), De.Env.type(ec, t), env.with_globals.type(ec, Tt.Globals(), t)) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(ec, t), De.Env.type(Rw.head.env0(), t), Rw.env.with_consts.type(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), t)) : {_ == Some{ty} : Maybe<&2, Sx.Ty>}
  h

def env0.types() -> TypesOk(Rw.Env0()):
  (env0.ty(2, Tt.Ty.bool(), {==}), (env0.ty(3, Tt.Ty.word(), {==}), (env0.ty(4, Tt.Ty.three(), {==}),
    (env0.ty(9, Tt.Ty.to_word(), {==}), (env0.ty(10, Tt.Ty.to_var(), {==}), env0.ty(11, Tt.Ty.main(), {==}))))))

# Bundled decoder context & single-step lemmas
# --------------------------------------------

type FunCtx is Data:
  FunCtx{r: U32, ty: Sx.Ty, ps: List<&2, Sx.Param>, done: List<&2, Sx.Fun>, e0: De.Env, goal: Maybe<&2, List<&2, Sx.Fun>>}

def FunCtx.e0(cx: FunCtx) -> De.Env:
  match cx:
    case FunCtx{_, _, _, _, e0, _}:
      e0

def OpenBlk(cx: FunCtx, bs: List<&2, Sx.Block>, lbl: U32, code: List<&2, Sx.Ins>, mg: Sx.Merge) -> De.Funs:
  match cx:
    case FunCtx{r, ty, ps, done, _, _}:
      De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}

def OpenFun(cx: FunCtx, bs: List<&2, Sx.Block>) -> De.Funs:
  match cx:
    case FunCtx{r, ty, ps, done, _, _}:
      De.Funs{De.Open.fun{r, ty, ps, bs}, done}

def GoBlk(cx: FunCtx, rs: List<&2, De.Raw>, bs: List<&2, Sx.Block>, lbl: U32, code: List<&2, Sx.Ins>, mg: Sx.Merge) -> Data:
  match cx:
    case FunCtx{r, ty, ps, done, e0, goal}:
      {De.Funs.go(rs, Some{De.Funs{De.Open.block{r, ty, ps, bs, lbl, Nil{}, code, mg}, done}}, e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}

def GoFun(cx: FunCtx, rs: List<&2, De.Raw>, bs: List<&2, Sx.Block>) -> Data:
  match cx:
    case FunCtx{r, ty, ps, done, e0, goal}:
      {De.Funs.go(rs, Some{De.Funs{De.Open.fun{r, ty, ps, bs}, done}}, e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}

def step.block.code(code: List<&2, Sx.Ins>, cx: FunCtx, +bs: List<&2, Sx.Block>, +lbl: U32, +ins: Sx.Ins) ->
  {De.Funs.step(OpenBlk(cx, bs, lbl, code, Sx.Merge.none{}), De.Line.code{ins}) == Some{OpenBlk(cx, bs, lbl, Con{ins, code}, Sx.Merge.none{})} : Maybe<&2, De.Funs>}:
  match code cx:
    case Nil{} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} FunCtx{_, _, _, _, _, _}:
      {==}

def step.block.merge(code: List<&2, Sx.Ins>, cx: FunCtx, +bs: List<&2, Sx.Block>, +lbl: U32, +mg: Sx.Merge) ->
  {De.Funs.step(OpenBlk(cx, bs, lbl, code, Sx.Merge.none{}), De.Line.merge{mg}) == Some{OpenBlk(cx, bs, lbl, code, mg)} : Maybe<&2, De.Funs>}:
  match code cx:
    case Nil{} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} FunCtx{_, _, _, _, _, _}:
      {==}

def step.block.end(code: List<&2, Sx.Ins>, mg: Sx.Merge, cx: FunCtx, +bs: List<&2, Sx.Block>, +lbl: U32, +end: Sx.Term) ->
  {De.Funs.step(OpenBlk(cx, bs, lbl, code, mg), De.Line.end{end}) == Some{OpenFun(cx, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs})} : Maybe<&2, De.Funs>}:
  match code mg cx:
    case Nil{} Sx.Merge.none{} FunCtx{_, _, _, _, _, _}:
      {==}
    case Nil{} Sx.Merge.selection{_} FunCtx{_, _, _, _, _, _}:
      {==}
    case Nil{} Sx.Merge.loop{_, _} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} Sx.Merge.none{} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} Sx.Merge.selection{_} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} Sx.Merge.loop{_, _} FunCtx{_, _, _, _, _, _}:
      {==}

def step.fun.label(bs: List<&2, Sx.Block>, cx: FunCtx, +lbl: U32) ->
  {De.Funs.step(OpenFun(cx, bs), De.Line.label{lbl}) == Some{OpenBlk(cx, bs, lbl, Nil{}, Sx.Merge.none{})} : Maybe<&2, De.Funs>}:
  match bs cx:
    case Nil{} FunCtx{_, _, _, _, _, _}:
      {==}
    case Con{_, _} FunCtx{_, _, _, _, _, _}:
      {==}

def funs.go.step(+o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +fs0: De.Funs, +fs1: Maybe<&2, De.Funs>, +e0: De.Env, +ln: De.Line, +goal: Maybe<&2, List<&2, Sx.Fun>>,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, e0) == Some{ln} : Maybe<&2, De.Line>},
  +hs: {De.Funs.step(fs0, ln) == fs1 : Maybe<&2, De.Funs>},
  k: {De.Funs.go(rest, fs1, e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}) ->
  {De.Funs.go(Con{De.Raw{o, xs}, rest}, Some{fs0}, e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}:
  %Equal.sym(Bool, De.Opc.is_note(o), False{}, hn) : {De.Funs.go(rest, Bool.pick(Maybe<&2, De.Funs>, _, Some{fs0}, Maybe.bind(&2, De.Line, De.Funs, De.Line.of(o, xs, e0), l => De.Funs.step(fs0, l))), e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}
  %Equal.sym(Maybe<&2, De.Line>, De.Line.of(o, xs, e0), Some{ln}, hl) : {De.Funs.go(rest, Maybe.bind(&2, De.Line, De.Funs, _, l => De.Funs.step(fs0, l)), e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}
  %Equal.sym(Maybe<&2, De.Funs>, De.Funs.step(fs0, ln), fs1, hs) : {De.Funs.go(rest, _, e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}
  k

def funs.go.code(cx: FunCtx, +o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +ins: Sx.Ins,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, FunCtx.e0(cx)) == Some{De.Line.code{ins}} : Maybe<&2, De.Line>},
  k: GoBlk(cx, rest, bs, lbl, Con{ins, code}, Sx.Merge.none{})) -> GoBlk(cx, Con{De.Raw{o, xs}, rest}, bs, lbl, code, Sx.Merge.none{}):
  match cx hl k:
    case FunCtx{+r, +ty, +ps, +done, +e0, +goal} hl0 k0:
      +cx0 : FunCtx = FunCtx{r, ty, ps, done, e0, goal}
      funs.go.step(o, xs, rest, OpenBlk(cx0, bs, lbl, code, Sx.Merge.none{}), Some{OpenBlk(cx0, bs, lbl, Con{ins, code}, Sx.Merge.none{})}, e0, De.Line.code{ins}, goal, hn, hl0, step.block.code(code, cx0, bs, lbl, ins), k0)

def funs.go.merge(cx: FunCtx, +o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +mg: Sx.Merge,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, FunCtx.e0(cx)) == Some{De.Line.merge{mg}} : Maybe<&2, De.Line>},
  k: GoBlk(cx, rest, bs, lbl, code, mg)) -> GoBlk(cx, Con{De.Raw{o, xs}, rest}, bs, lbl, code, Sx.Merge.none{}):
  match cx hl k:
    case FunCtx{+r, +ty, +ps, +done, +e0, +goal} hl0 k0:
      +cx0 : FunCtx = FunCtx{r, ty, ps, done, e0, goal}
      funs.go.step(o, xs, rest, OpenBlk(cx0, bs, lbl, code, Sx.Merge.none{}), Some{OpenBlk(cx0, bs, lbl, code, mg)}, e0, De.Line.merge{mg}, goal, hn, hl0, step.block.merge(code, cx0, bs, lbl, mg), k0)

def funs.go.end(cx: FunCtx, +o: Sx.Opc, +xs: List<&2, U32>, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +mg: Sx.Merge, +end: Sx.Term,
  +hn: {De.Opc.is_note(o) == False{} : Bool}, +hl: {De.Line.of(o, xs, FunCtx.e0(cx)) == Some{De.Line.end{end}} : Maybe<&2, De.Line>},
  k: GoFun(cx, rest, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs})) -> GoBlk(cx, Con{De.Raw{o, xs}, rest}, bs, lbl, code, mg):
  match cx hl k:
    case FunCtx{+r, +ty, +ps, +done, +e0, +goal} hl0 k0:
      +cx0 : FunCtx = FunCtx{r, ty, ps, done, e0, goal}
      funs.go.step(o, xs, rest, OpenBlk(cx0, bs, lbl, code, mg), Some{OpenFun(cx0, Con{Sx.Block{lbl, Nil{}, K.rev(Sx.Ins, code, Nil{}), mg, end}, bs})}, e0, De.Line.end{end}, goal, hn, hl0, step.block.end(code, mg, cx0, bs, lbl, end), k0)

def funs.go.label(cx: FunCtx, +lbl: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>,
  k: GoBlk(cx, rest, bs, lbl, Nil{}, Sx.Merge.none{})) -> GoFun(cx, Con{De.Raw{Sx.Opc.Label{}, [lbl]}, rest}, bs):
  match cx k:
    case FunCtx{+r, +ty, +ps, +done, +e0, +goal} k0:
      +cx0 : FunCtx = FunCtx{r, ty, ps, done, e0, goal}
      funs.go.step(Sx.Opc.Label{}, [lbl], rest, OpenFun(cx0, bs), Some{OpenBlk(cx0, bs, lbl, Nil{}, Sx.Merge.none{})}, e0, De.Line.label{lbl}, goal, {==}, {==}, step.fun.label(bs, cx0, lbl), k0)

def code.k(+cx: FunCtx, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +c1: List<&2, Sx.Ins>, +c2: List<&2, Sx.Ins>,
  +eq: {c1 == c2 : List<&2, Sx.Ins>}, k: GoBlk(cx, rest, bs, lbl, c2, Sx.Merge.none{})) -> GoBlk(cx, rest, bs, lbl, c1, Sx.Merge.none{}):
  %Equal.sym(List<&2, Sx.Ins>, c1, c2, eq) : GoBlk(cx, rest, bs, lbl, _, Sx.Merge.none{})
  k

# Line.of helpers
# ---------------

def line.of.ty(+o: Sx.Opc, +tid: U32, +n: U32, +xs: List<&2, U32>, +e0: De.Env, +ty: Sx.Ty, +ln: De.Line,
  +ht: {De.Env.type(e0, tid) == Some{ty} : Maybe<&2, Sx.Ty>},
  +hr: {De.Line.of(o, Con{tid, Con{n, xs}}, e0) == Maybe.bind(&2, Sx.Ty, De.Line, De.Env.type(e0, tid), t => De.Line.result(o, xs, n, t, e0)) : Maybe<&2, De.Line>},
  +he: {De.Line.result(o, xs, n, ty, e0) == Some{ln} : Maybe<&2, De.Line>}) ->
  {De.Line.of(o, Con{tid, Con{n, xs}}, e0) == Some{ln} : Maybe<&2, De.Line>}:
  %Equal.sym(Maybe<&2, De.Line>, De.Line.of(o, Con{tid, Con{n, xs}}, e0), Maybe.bind(&2, Sx.Ty, De.Line, De.Env.type(e0, tid), t => De.Line.result(o, xs, n, t, e0)), hr) : {_ == Some{ln} : Maybe<&2, De.Line>}
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, tid), Some{ty}, ht) : {Maybe.bind(&2, Sx.Ty, De.Line, _, t => De.Line.result(o, xs, n, t, e0)) == Some{ln} : Maybe<&2, De.Line>}
  he

def line.of.select(+n: U32, +c: U32, +x: U32, +y: U32, +e0: De.Env, +ht3: {De.Env.type(e0, 3) == Some{Tt.Ty.word()} : Maybe<&2, Sx.Ty>}) ->
  {De.Line.of(Sx.Opc.Select{}, [3, n, c, x, y], e0) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y])}} : Maybe<&2, De.Line>}:
  line.of.ty(Sx.Opc.Select{}, 3, n, [c, x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [c, x, y])}, ht3, {==}, {==})

def BinLineOk(+o: Sh.Bin, +n: U32, +x: U32, +y: U32, +e0: De.Env) -> Data:
  +tid = Bool.pick(U32, Sh.Bin.is_test(o), 2, 3)
  +ty = Bool.pick(Sx.Ty, Sh.Bin.is_test(o), Tt.Ty.bool(), Tt.Ty.word())
  K.P2({De.Opc.is_note(Tt.Bin.opc(o)) == False{} : Bool},
    {De.Line.of(Tt.Bin.opc(o), [tid, n, x, y], e0) == Some{De.Line.code{Tt.Pure(n, ty, Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>})

def bin.line.ok(o: Sh.Bin, +n: U32, +x: U32, +y: U32, +e0: De.Env, +te: TypesOk(e0)) -> BinLineOk(o, n, x, y, e0):
  match o:
    case Sh.Bin.add{}:
      ({==}, line.of.ty(Sx.Opc.IAdd{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.IAdd{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.sub{}:
      ({==}, line.of.ty(Sx.Opc.ISub{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ISub{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.mul{}:
      ({==}, line.of.ty(Sx.Opc.IMul{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.IMul{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.div{}:
      ({==}, line.of.ty(Sx.Opc.UDiv{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.UDiv{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.mod{}:
      ({==}, line.of.ty(Sx.Opc.UMod{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.UMod{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.and{}:
      ({==}, line.of.ty(Sx.Opc.BitwiseAnd{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseAnd{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.or{}:
      ({==}, line.of.ty(Sx.Opc.BitwiseOr{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseOr{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.xor{}:
      ({==}, line.of.ty(Sx.Opc.BitwiseXor{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.BitwiseXor{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.shl{}:
      ({==}, line.of.ty(Sx.Opc.ShiftLeftLogical{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ShiftLeftLogical{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.shr{}:
      ({==}, line.of.ty(Sx.Opc.ShiftRightLogical{}, 3, n, [x, y], e0, Tt.Ty.word(), De.Line.code{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.ShiftRightLogical{}, [x, y])}, types.t3(e0, te), {==}, {==}))
    case Sh.Bin.eq{}:
      ({==}, line.of.ty(Sx.Opc.IEqual{}, 2, n, [x, y], e0, Tt.Ty.bool(), De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.IEqual{}, [x, y])}, types.t2(e0, te), {==}, {==}))
    case Sh.Bin.ne{}:
      ({==}, line.of.ty(Sx.Opc.INotEqual{}, 2, n, [x, y], e0, Tt.Ty.bool(), De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [x, y])}, types.t2(e0, te), {==}, {==}))
    case Sh.Bin.lt{}:
      ({==}, line.of.ty(Sx.Opc.ULessThan{}, 2, n, [x, y], e0, Tt.Ty.bool(), De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.ULessThan{}, [x, y])}, types.t2(e0, te), {==}, {==}))
    case Sh.Bin.ge{}:
      ({==}, line.of.ty(Sx.Opc.UGreaterThanEqual{}, 2, n, [x, y], e0, Tt.Ty.bool(), De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Sx.Opc.UGreaterThanEqual{}, [x, y])}, types.t2(e0, te), {==}, {==}))

# Decoding expressions (De.Funs.go)
# ---------------------------------

def funs.bin.step(is_test: Bool, +cx: FunCtx, +o: Sh.Bin, +et: {Sh.Bin.is_test(o) == is_test : Bool}, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  bo: BinLineOk(o, n, x, y, FunCtx.e0(cx)),
  k: GoBlk(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Bin.ins(is_test, Tt.Bin.opc(o), x, y, ids, n, Nil{}), code), Sx.Merge.none{})) ->
  GoBlk(cx, Rw.Bin.raws(is_test, Tt.Bin.opc(o), x, y, ids, n, rest), bs, lbl, code, Sx.Merge.none{}):
  match is_test et bo k:
    case False{} +hf Tuple{+hn, +hl} k0:
      +hlf : {De.Line.of(Tt.Bin.opc(o), [3, n, x, y], FunCtx.e0(cx)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.word(), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>} =
        (%hf : {De.Line.of(Tt.Bin.opc(o), [Bool.pick(U32, _, 2, 3), n, x, y], FunCtx.e0(cx)) == Some{De.Line.code{Tt.Pure(n, Bool.pick(Sx.Ty, _, Tt.Ty.bool(), Tt.Ty.word()), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>}; hl)
      funs.go.code(cx, Tt.Bin.opc(o), [3, n, x, y], rest, bs, lbl, code, Tt.Pure(n, Tt.Ty.word(), Tt.Bin.opc(o), [x, y]), hn, hlf, k0)
    case True{} +ht Tuple{+hn, +hl} k0:
      +hlt : {De.Line.of(Tt.Bin.opc(o), [2, n, x, y], FunCtx.e0(cx)) == Some{De.Line.code{Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>} =
        (%ht : {De.Line.of(Tt.Bin.opc(o), [Bool.pick(U32, _, 2, 3), n, x, y], FunCtx.e0(cx)) == Some{De.Line.code{Tt.Pure(n, Bool.pick(Sx.Ty, _, Tt.Ty.bool(), Tt.Ty.word()), Tt.Bin.opc(o), [x, y])}} : Maybe<&2, De.Line>}; hl)
      +c1 : List<&2, Sx.Ins> = Con{Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y]), code}
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]}, rest}
      funs.go.code(cx, Tt.Bin.opc(o), [2, n, x, y], rsel, bs, lbl, code, Tt.Pure(n, Tt.Ty.bool(), Tt.Bin.opc(o), [x, y]), hn, hlt,
        funs.go.code(cx, Sx.Opc.Select{}, [3, U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)], rest, bs, lbl, c1,
          Tt.Pure(U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]), {==},
          line.of.select(U32.inc(n), n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0), FunCtx.e0(cx), types.t3(FunCtx.e0(cx), te)), k0))

def funs.bin.go(is_test: Bool, +cx: FunCtx, +o: Sh.Bin, +et: {Sh.Bin.is_test(o) == is_test : Bool}, +x: U32, +y: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  k: GoBlk(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Bin.ins(is_test, Tt.Bin.opc(o), x, y, ids, n, Nil{}), code), Sx.Merge.none{})) ->
  GoBlk(cx, Rw.Bin.raws(is_test, Tt.Bin.opc(o), x, y, ids, n, rest), bs, lbl, code, Sx.Merge.none{}):
  funs.bin.step(is_test, cx, o, et, x, y, ids, n, rest, bs, lbl, code, te, bin.line.ok(o, n, x, y, FunCtx.e0(cx), te), k)

def funs.test(+cx: FunCtx, +x: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  k: GoBlk(cx, rest, bs, lbl, Con{Tt.Test.ins(x, ids, n), code}, Sx.Merge.none{})) ->
  GoBlk(cx, Con{Rw.Test.raw(x, ids, n), rest}, bs, lbl, code, Sx.Merge.none{}):
  funs.go.code(cx, Sx.Opc.INotEqual{}, [2, n, x, Sh.Ids.const(ids, 0)], rest, bs, lbl, code, Tt.Test.ins(x, ids, n), {==},
    line.of.ty(Sx.Opc.INotEqual{}, 2, n, [x, Sh.Ids.const(ids, 0)], FunCtx.e0(cx), Tt.Ty.bool(), De.Line.code{Tt.Test.ins(x, ids, n)}, types.t2(FunCtx.e0(cx), te), {==}, {==}), k)

def funs.place(+cx: FunCtx, +b: U32, +i: U32, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  k: GoBlk(cx, rest, bs, lbl, Con{Tt.Place.ins(b, i, ids, n), code}, Sx.Merge.none{})) ->
  GoBlk(cx, Con{Rw.Place.raw(b, i, ids, n), rest}, bs, lbl, code, Sx.Merge.none{}):
  funs.go.code(cx, Sx.Opc.AccessChain{}, [9, n, U32.add(14, b), Sh.Ids.const(ids, 0), i], rest, bs, lbl, code, Tt.Place.ins(b, i, ids, n), {==},
    line.of.ty(Sx.Opc.AccessChain{}, 9, n, [U32.add(14, b), Sh.Ids.const(ids, 0), i], FunCtx.e0(cx), Tt.Ty.to_word(), De.Line.code{Tt.Place.ins(b, i, ids, n)}, types.t9(FunCtx.e0(cx), te), {==}, {==}), k)

def funs.exp(e: Sh.Exp, +cx: FunCtx, +ids: Sh.Ids, +n: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  k: GoBlk(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code), Sx.Merge.none{})) ->
  GoBlk(cx, Rw.Exp.raws(e, ids, n, rest), bs, lbl, code, Sx.Merge.none{}):
  match e k:
    case Sh.Exp.k{_} k0:
      k0
    case Sh.Exp.var{+i} k0:
      +ins : Sx.Ins = Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(ids, i), False{}}
      funs.go.code(cx, Sx.Opc.Load{}, [3, n, Sh.Ids.var(ids, i)], rest, bs, lbl, code, ins, {==},
        line.of.ty(Sx.Opc.Load{}, 3, n, [Sh.Ids.var(ids, i)], FunCtx.e0(cx), Tt.Ty.word(), De.Line.code{ins}, types.t3(FunCtx.e0(cx), te), {==}, {==}), k0)
    case Sh.Exp.at{+b, +i} k0:
      +j = Tt.Exp.next(i, n)
      +xi = Tt.Exp.id(i, ids, n)
      +i1 = Tt.Place.ins(b, xi, ids, j)
      +i2 : Sx.Ins = Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), code)
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Load{}, [3, U32.inc(j), j, 32]}, rest}
      funs.exp(i, cx, ids, n, Con{Rw.Place.raw(b, xi, ids, j), r2}, bs, lbl, code, te,
        funs.place(cx, b, xi, ids, j, r2, bs, lbl, c1, te,
          funs.go.code(cx, Sx.Opc.Load{}, [3, U32.inc(j), j, 32], rest, bs, lbl, Con{i1, c1}, i2, {==},
            line.of.ty(Sx.Opc.Load{}, 3, U32.inc(j), [j, 32], FunCtx.e0(cx), Tt.Ty.word(), De.Line.code{i2}, types.t3(FunCtx.e0(cx), te), {==}, {==}),
            code.k(cx, rest, bs, lbl, Con{i2, Con{i1, c1}}, K.rev(Sx.Ins, Tt.Exp.ins(i, ids, n, [i1, i2]), code),
              rev.step(Sx.Ins, Tt.Exp.ins(i, ids, n, Nil{}), [i1, i2], Tt.Exp.ins(i, ids, n, [i1, i2]), code, exp.ins.app(i, ids, n, [i1, i2])), k0))))
    case Sh.Exp.op{+o, +x, +y} k0:
      +j = Tt.Exp.next(x, n)
      +u = Tt.Exp.next(y, j)
      +ix = Tt.Exp.ins(x, ids, n, Nil{})
      +iy = Tt.Exp.ins(y, ids, j, Nil{})
      +bi = Tt.Bin.ins(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, Nil{})
      +c1 = K.rev(Sx.Ins, ix, code)
      +c2 = K.rev(Sx.Ins, iy, c1)
      +rbin = Rw.Bin.raws(Sh.Bin.is_test(o), Tt.Bin.opc(o), Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest)
      funs.exp(x, cx, ids, n, Rw.Exp.raws(y, ids, j, rbin), bs, lbl, code, te,
        funs.exp(y, cx, ids, j, rbin, bs, lbl, c1, te,
          funs.bin.go(Sh.Bin.is_test(o), cx, o, {==}, Tt.Exp.id(x, ids, n), Tt.Exp.id(y, ids, j), ids, u, rest, bs, lbl, c2, te,
            code.k(cx, rest, bs, lbl, K.rev(Sx.Ins, bi, c2), K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), c1),
              rev.step(Sx.Ins, iy, bi, Tt.Exp.ins(y, ids, j, bi), c1, exp.ins.app(y, ids, j, bi)),
              code.k(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, bi), c1), K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code),
                rev.step(Sx.Ins, ix, Tt.Exp.ins(y, ids, j, bi), Tt.Exp.ins(x, ids, n, Tt.Exp.ins(y, ids, j, bi)), code, exp.ins.app(x, ids, n, Tt.Exp.ins(y, ids, j, bi))), k0)))))
    case Sh.Exp.ones{+x} k0:
      +u = Tt.Exp.next(x, n)
      +i1 = Tt.Pure(u, Tt.Ty.word(), Sx.Opc.BitCount{}, [Tt.Exp.id(x, ids, n)])
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), code)
      funs.exp(x, cx, ids, n, Con{De.Raw{Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)]}, rest}, bs, lbl, code, te,
        funs.go.code(cx, Sx.Opc.BitCount{}, [3, u, Tt.Exp.id(x, ids, n)], rest, bs, lbl, c1, i1, {==},
          line.of.ty(Sx.Opc.BitCount{}, 3, u, [Tt.Exp.id(x, ids, n)], FunCtx.e0(cx), Tt.Ty.word(), De.Line.code{i1}, types.t3(FunCtx.e0(cx), te), {==}, {==}),
          code.k(cx, rest, bs, lbl, Con{i1, c1}, K.rev(Sx.Ins, Tt.Exp.ins(x, ids, n, [i1]), code),
            rev.step(Sx.Ins, Tt.Exp.ins(x, ids, n, Nil{}), [i1], Tt.Exp.ins(x, ids, n, [i1]), code, exp.ins.app(x, ids, n, [i1])), k0)))
    case Sh.Exp.pick{+c, +x, +y} k0:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +u = Tt.Exp.next(y, j)
      +ax = Tt.Exp.id(x, ids, U32.inc(t))
      +ay = Tt.Exp.id(y, ids, j)
      +tst = Tt.Test.ins(Tt.Exp.id(c, ids, n), ids, t)
      +sel = Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, ax, ay])
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), code)
      +c2 : List<&2, Sx.Ins> = Con{tst, c1}
      +c3 = K.rev(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), c2)
      +c4 = K.rev(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), c3)
      +iy_sel = Tt.Exp.ins(y, ids, j, [sel])
      +ix_y = Tt.Exp.ins(x, ids, U32.inc(t), iy_sel)
      +rsel : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Select{}, [3, u, t, ax, ay]}, rest}
      +ry = Rw.Exp.raws(y, ids, j, rsel)
      +rx = Rw.Exp.raws(x, ids, U32.inc(t), ry)
      +rt : List<&2, De.Raw> = Con{Rw.Test.raw(Tt.Exp.id(c, ids, n), ids, t), rx}
      funs.exp(c, cx, ids, n, rt, bs, lbl, code, te,
        funs.test(cx, Tt.Exp.id(c, ids, n), ids, t, rx, bs, lbl, c1, te,
          funs.exp(x, cx, ids, U32.inc(t), ry, bs, lbl, c2, te,
            funs.exp(y, cx, ids, j, rsel, bs, lbl, c3, te,
              funs.go.code(cx, Sx.Opc.Select{}, [3, u, t, ax, ay], rest, bs, lbl, c4, sel, {==}, line.of.select(u, t, ax, ay, FunCtx.e0(cx), types.t3(FunCtx.e0(cx), te)),
                code.k(cx, rest, bs, lbl, Con{sel, c4}, K.rev(Sx.Ins, iy_sel, c3), rev.step(Sx.Ins, Tt.Exp.ins(y, ids, j, Nil{}), [sel], iy_sel, c3, exp.ins.app(y, ids, j, [sel])),
                  code.k(cx, rest, bs, lbl, K.rev(Sx.Ins, iy_sel, c3), K.rev(Sx.Ins, ix_y, c2), rev.step(Sx.Ins, Tt.Exp.ins(x, ids, U32.inc(t), Nil{}), iy_sel, ix_y, c2, exp.ins.app(x, ids, U32.inc(t), iy_sel)),
                    code.k(cx, rest, bs, lbl, K.rev(Sx.Ins, Con{tst, ix_y}, c1), K.rev(Sx.Ins, Tt.Exp.ins(c, ids, n, Con{tst, ix_y}), code), rev.step(Sx.Ins, Tt.Exp.ins(c, ids, n, Nil{}), Con{tst, ix_y}, Tt.Exp.ins(c, ids, n, Con{tst, ix_y}), code, exp.ins.app(c, ids, n, Con{tst, ix_y})), k0))))))))
    case Sh.Exp.lane{} k0:
      +i1 : Sx.Ins = Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}
      +i2 : Sx.Ins = Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}
      +r2 : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0]}, rest}
      funs.go.code(cx, Sx.Opc.Load{}, [4, n, 12], r2, bs, lbl, code, i1, {==},
        line.of.ty(Sx.Opc.Load{}, 4, n, [12], FunCtx.e0(cx), Tt.Ty.three(), De.Line.code{i1}, types.t4(FunCtx.e0(cx), te), {==}, {==}),
        funs.go.code(cx, Sx.Opc.CompositeExtract{}, [3, U32.inc(n), n, 0], rest, bs, lbl, Con{i1, code}, i2, {==},
          line.of.ty(Sx.Opc.CompositeExtract{}, 3, U32.inc(n), [n, 0], FunCtx.e0(cx), Tt.Ty.word(), De.Line.code{i2}, types.t3(FunCtx.e0(cx), te), {==}, {==}), k0))

def funs.vars(k: Nat, +cx: FunCtx, +id: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  cont: GoBlk(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Vars.make(k, id, Nil{}), code), Sx.Merge.none{})) ->
  GoBlk(cx, Rw.Vars.raws(k, id, rest), bs, lbl, code, Sx.Merge.none{}):
  match k cont:
    case 0n k0:
      k0
    case 1n++p k0:
      +ins : Sx.Ins = Sx.Ins.variable{id, Tt.Ty.to_var(), None{}}
      funs.go.code(cx, Sx.Opc.Variable{}, [10, id, 7], Rw.Vars.raws(p, U32.inc(id), rest), bs, lbl, code, ins, {==},
        line.of.ty(Sx.Opc.Variable{}, 10, id, [7], FunCtx.e0(cx), Tt.Ty.to_var(), De.Line.code{ins}, types.t10(FunCtx.e0(cx), te), {==}, {==}),
        funs.vars(p, cx, U32.inc(id), rest, bs, lbl, Con{ins, code}, te, k0))

def funs.clear(k: Nat, +cx: FunCtx, +id: U32, +zero: U32, +rest: List<&2, De.Raw>, +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>,
  cont: GoBlk(cx, rest, bs, lbl, K.rev(Sx.Ins, Tt.Vars.clear(k, id, zero, Nil{}), code), Sx.Merge.none{})) ->
  GoBlk(cx, Rw.Clear.raws(k, id, zero, rest), bs, lbl, code, Sx.Merge.none{}):
  match k cont:
    case 0n k0:
      k0
    case 1n++p k0:
      +ins : Sx.Ins = Sx.Ins.store{id, zero, False{}}
      funs.go.code(cx, Sx.Opc.Store{}, [id, zero], Rw.Clear.raws(p, U32.inc(id), zero, rest), bs, lbl, code, ins, {==}, {==},
        funs.clear(p, cx, U32.inc(id), zero, rest, bs, lbl, Con{ins, code}, k0))

# Switch cases decoding
# ---------------------

def cases.decode(cs: Sh.Code, +i: U32, +m: U32) ->
  {De.Line.cases(Sh.Cases.words(cs, i, m)) == Some{Tt.Cases.list(cs, i, U32.add(m, i))} : Maybe<&2, List<&2, Sx.Case>>}:
  match cs:
    case Sh.Code.case{_, +rest}:
      match i:
        case U32{+w}:
          +h1 = cases.decode(rest, U32.inc(U32{w}), m)
          +einc = Rw.u32.add.inc(m, U32{w})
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
      +eq = Equal.trans(List<&2, Sx.Ins>,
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

def blk.k(+cx: FunCtx, +b1: Sx.Block, +b2: Sx.Block, +eq: {b1 == b2 : Sx.Block}, +rest: List<&2, De.Raw>, +tail: List<&2, Sx.Block>, +bs: List<&2, Sx.Block>,
  k: GoFun(cx, rest, K.rev(Sx.Block, Con{b2, tail}, bs))) -> GoFun(cx, rest, K.rev(Sx.Block, Con{b1, tail}, bs)):
  %Equal.sym(Sx.Block, b1, b2, eq) : GoFun(cx, rest, K.rev(Sx.Block, Con{_, tail}, bs))
  k

def bs.k(+cx: FunCtx, +bs1: List<&2, Sx.Block>, +bs2: List<&2, Sx.Block>, +eq: {bs1 == bs2 : List<&2, Sx.Block>}, +rest: List<&2, De.Raw>,
  k: GoFun(cx, rest, bs2)) -> GoFun(cx, rest, bs1):
  %Equal.sym(List<&2, Sx.Block>, bs1, bs2, eq) : GoFun(cx, rest, _)
  k

def rev.blk.step(+b: Sx.Block, +xs: List<&2, Sx.Block>, +ys: List<&2, Sx.Block>, +z: List<&2, Sx.Block>, +acc: List<&2, Sx.Block>,
  hz: {z == K.app(Sx.Block, xs, ys) : List<&2, Sx.Block>}) ->
  {K.rev(Sx.Block, ys, K.rev(Sx.Block, Con{b, xs}, acc)) == K.rev(Sx.Block, Con{b, z}, acc) : List<&2, Sx.Block>}:
  rev.step(Sx.Block, Con{b, xs}, ys, Con{b, z}, acc, Equal.cong(List<&2, Sx.Block>, List<&2, Sx.Block>, t => Con{b, t}, z, K.app(Sx.Block, xs, ys), hz))

def CodeCont(is_cases: Bool, cx: FunCtx, +c: Sh.Code, +ids: Sh.Ids, +n: U32, m: U32, j: U32, end: Sx.Term, rest: List<&2, De.Raw>,
  bs: List<&2, Sx.Block>, lbl: U32, code: List<&2, Sx.Ins>) -> Data:
  match is_cases:
    case False{}:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      GoFun(cx, rest, K.rev(Sx.Block, Con{Block.with(lbl, code, Tt.Code.body(c, ids, n, t)), Tt.Code.blocks(c, ids, n, m, j, t, Nil{})}, bs))
    case True{}:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      GoFun(cx, rest, K.rev(Sx.Block, Tt.Code.blocks(c, ids, n, m, j, t, Nil{}), bs))

def CodeGoal(is_cases: Bool, cx: FunCtx, c: Sh.Code, ids: Sh.Ids, n: U32, m: U32, j: U32, eo: Sx.Opc, ex_args: List<&2, U32>, rest: List<&2, De.Raw>,
  bs: List<&2, Sx.Block>, lbl: U32, code: List<&2, Sx.Ins>) -> Data:
  match is_cases:
    case False{}:
      GoBlk(cx, Rw.Code.raws(c, ids, n, m, j, Con{De.Raw{eo, ex_args}, rest}), bs, lbl, code, Sx.Merge.none{})
    case True{}:
      GoFun(cx, Rw.Code.raws(c, ids, n, m, j, rest), bs)

def funs.code(c: Sh.Code, is_cases: Bool, +cx: FunCtx, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +eo: Sx.Opc, +ex_args: List<&2, U32>, +end: Sx.Term, +rest: List<&2, De.Raw>,
  +bs: List<&2, Sx.Block>, +lbl: U32, +code: List<&2, Sx.Ins>, +te: TypesOk(FunCtx.e0(cx)),
  +hn: {De.Opc.is_note(eo) == False{} : Bool}, +hend: {De.Line.of(eo, ex_args, FunCtx.e0(cx)) == Some{De.Line.end{end}} : Maybe<&2, De.Line>},
  +hs: {StructOk(c, is_cases) == True{} : Bool},
  k: CodeCont(is_cases, cx, c, ids, n, m, j, end, rest, bs, lbl, code)) ->
  CodeGoal(is_cases, cx, c, ids, n, m, j, eo, ex_args, rest, bs, lbl, code):
  match c is_cases hs k:
    case Sh.Code.end{} False{} _ k0:
      funs.go.end(cx, eo, ex_args, rest, bs, lbl, code, Sx.Merge.none{}, end, hn, hend, k0)
    case Sh.Code.end{} True{} _ k0:
      k0
    case Sh.Code.set{+v, +e, +d} False{} +hd k0:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +n2 = Tt.Exp.next(e, n)
      +c1 = K.rev(Sx.Ins, Tt.Exp.ins(e, ids, n, Nil{}), code)
      +st : Sx.Ins = Sx.Ins.store{Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n), False{}}
      +c2 : List<&2, Sx.Ins> = Con{st, c1}
      +rd = Rw.Code.raws(d, ids, n2, m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_st : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)]}, rd}
      +td = Tt.Code.body(d, ids, n2, t)
      +b_eq = Equal.trans(Sx.Block, Block.with(lbl, c2, td), Block.with(lbl, c1, Tt.Tail.con(st, td)), Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)),
        block.with.con(lbl, c1, st, td), block.with.exp(lbl, code, e, ids, n, Tt.Tail.con(st, td)))
      funs.exp(e, cx, ids, n, r_st, bs, lbl, code, te,
        funs.go.code(cx, Sx.Opc.Store{}, [Sh.Ids.var(ids, v), Tt.Exp.id(e, ids, n)], rd, bs, lbl, c1, st, {==}, {==},
          funs.code(d, False{}, cx, ids, n2, m, j, eo, ex_args, end, rest, bs, lbl, c2, te, hn, hend, hd,
            blk.k(cx, Block.with(lbl, c2, td), Block.with(lbl, code, Tt.Code.body(Sh.Code.set{v, e, d}, ids, n, t)), b_eq, rest, Tt.Code.blocks(d, ids, n2, m, j, t, Nil{}), bs, k0))))
    case Sh.Code.put{+b, +i, +e, +d} False{} +hd k0:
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
        (%Equal.sym(Sx.Block, Block.with(lbl, c4, td), Block.with(lbl, c3, Tt.Tail.con(st, td)), block.with.con(lbl, c3, st, td)) : {_ == Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)) : Sx.Block};
         %Equal.sym(Sx.Block, Block.with(lbl, c3, Tt.Tail.con(st, td)), Block.with(lbl, c2, Tt.Tail.con(pl, Tt.Tail.con(st, td))), block.with.con(lbl, c2, pl, Tt.Tail.con(st, td))) : {_ == Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)) : Sx.Block};
         %Equal.sym(Sx.Block, Block.with(lbl, c2, Tt.Tail.con(pl, Tt.Tail.con(st, td))), Block.with(lbl, c1, Tt.Tail.exp(e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td)))), block.with.exp(lbl, c1, e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td)))) : {_ == Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)) : Sx.Block};
         block.with.exp(lbl, code, i, ids, n, Tt.Tail.exp(e, ids, j0, Tt.Tail.con(pl, Tt.Tail.con(st, td)))))
      funs.exp(i, cx, ids, n, r_e, bs, lbl, code, te,
        funs.exp(e, cx, ids, j0, r_pl, bs, lbl, c1, te,
          funs.place(cx, b, ai, ids, p, r_st, bs, lbl, c2, te,
            funs.go.code(cx, Sx.Opc.Store{}, [p, ae, 32], rd, bs, lbl, c3, st, {==}, {==},
              funs.code(d, False{}, cx, ids, U32.inc(p), m, j, eo, ex_args, end, rest, bs, lbl, c4, te, hn, hend, hd,
                blk.k(cx, Block.with(lbl, c4, td), Block.with(lbl, code, Tt.Code.body(Sh.Code.put{b, i, e, d}, ids, n, t)), b_eq, rest, Tt.Code.blocks(d, ids, U32.inc(p), m, j, t, Nil{}), bs, k0))))))
    case Sh.Code.if{+e, +a, +b, +d} False{} +hi k0:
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
      +b_lsd : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)}
      funs.exp(e, cx, ids, n, r_t, bs, lbl, code, te,
        funs.test(cx, Tt.Exp.id(e, ids, n), ids, U32.add(l, 3), r_m, bs, lbl, c1, te,
          funs.go.merge(cx, Sx.Opc.SelectionMerge{}, [l, 0], r_bc, bs, lbl, c2, Sx.Merge.selection{l}, {==}, {==},
            funs.go.end(cx, Sx.Opc.BranchConditional{}, [U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)], r_la, bs, lbl, c2, Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}, {==}, {==},
              blk.k(cx, blk0, blk0_t, block.with.exp(lbl, code, e, ids, n, Tt.Tail{[tst], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}), r_la, Nil{}, bs,
                funs.go.label(cx, U32.add(l, 1), r_a, bs1,
                  funs.code(a, False{}, cx, ids, na, m, j, Sx.Opc.Branch{}, [l], Sx.Term.branch{l}, r_lb, bs1, U32.add(l, 1), Nil{}, te, {==}, {==}, ha,
                    blk.k(cx, Block.with(U32.add(l, 1), Nil{}, Tt.Code.body(a, ids, na, Tt.Tail.goto(l))), ba, block.with.nil(U32.add(l, 1), Tt.Code.body(a, ids, na, Tt.Tail.goto(l))), r_lb, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), bs1,
                      funs.go.label(cx, U32.add(l, 2), r_b, bs2,
                        funs.code(b, False{}, cx, ids, nb, m, j, Sx.Opc.Branch{}, [l], Sx.Term.branch{l}, r_ld, bs2, U32.add(l, 2), Nil{}, te, {==}, {==}, hb,
                          blk.k(cx, Block.with(U32.add(l, 2), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), bb, block.with.nil(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), r_ld, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), bs2,
                            funs.go.label(cx, l, r_d, bs3,
                              funs.code(d, False{}, cx, ids, nd, m, j, eo, ex_args, end, rest, bs3, l, Nil{}, te, hn, hend, hd,
                                blk.k(cx, Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), bd, block.with.nil(l, Tt.Code.body(d, ids, nd, t)), rest, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), bs3,
                                  bs.k(cx, bs4, K.rev(Sx.Block, b_lsd, bs2), rev.blk.step(bb, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), Nil{}), lsd, Tt.Code.blocks(b, ids, nb, m, j, Tt.Tail.goto(l), lsd), bs2, code.blocks.app(b, ids, nb, m, j, Tt.Tail.goto(l), lsd)), rest,
                                    bs.k(cx, K.rev(Sx.Block, b_lsd, bs2), K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(Sh.Code.if{e, a, b, d}, ids, n, m, j, t, Nil{})}, bs), rev.blk.step(ba, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), Nil{}), b_lsd, Tt.Code.blocks(a, ids, na, m, j, Tt.Tail.goto(l), b_lsd), bs1, code.blocks.app(a, ids, na, m, j, Tt.Tail.goto(l), b_lsd)), rest, k0))))))))))))))))
    case Sh.Code.switch{+e, +cs, +d} False{} +hsw k0:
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
      +bs1 : List<&2, Sx.Block> = Con{blk0_t, bs}
      +lsc = Tt.Code.blocks(cs, ids, na, l, l, t, Nil{})
      +bd = Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t))
      +lsd : List<&2, Sx.Block> = Con{bd, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{})}
      +bs2 = K.rev(Sx.Block, lsc, bs1)
      +r_d = Rw.Code.raws(d, ids, nd, m, j, Con{De.Raw{eo, ex_args}, rest})
      +r_ld : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Label{}, [l]}, r_d}
      +r_cs = Rw.Code.raws(cs, ids, na, l, l, r_ld)
      +r_sw : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}}, r_cs}
      +r_m : List<&2, De.Raw> = Con{De.Raw{Sx.Opc.SelectionMerge{}, [l, 0]}, r_sw}
      +hl_sw : {De.Line.of(Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}, FunCtx.e0(cx)) == Some{De.Line.end{Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}} : Maybe<&2, De.Line>} =
        (%Equal.sym(Maybe<&2, List<&2, Sx.Case>>, De.Line.cases(Sh.Cases.words(cs, 0, l)), Some{Tt.Cases.list(cs, 0, l)}, cases.decode0(cs, l)) :
          {Maybe.map(&2, List<&2, Sx.Case>, De.Line, ks => De.Line.end{Sx.Term.switch{ae, l, ks}}, _) == Some{De.Line.end{Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}} : Maybe<&2, De.Line>}; {==})
      funs.exp(e, cx, ids, n, r_m, bs, lbl, code, te,
        funs.go.merge(cx, Sx.Opc.SelectionMerge{}, [l, 0], r_sw, bs, lbl, c1, Sx.Merge.selection{l}, {==}, {==},
          funs.go.end(cx, Sx.Opc.Switch{}, Con{ae, Con{l, Sh.Cases.words(cs, 0, l)}}, r_cs, bs, lbl, c1, Sx.Merge.selection{l}, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}, {==}, hl_sw,
            blk.k(cx, blk0, blk0_t, block.with.exp(lbl, code, e, ids, n, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{ae, l, Tt.Cases.list(cs, 0, l)}}), r_cs, Nil{}, bs,
              funs.code(cs, True{}, cx, ids, na, l, l, eo, ex_args, end, r_ld, bs1, lbl, Nil{}, te, hn, hend, hcs,
                funs.go.label(cx, l, r_d, bs2,
                  funs.code(d, False{}, cx, ids, nd, m, j, eo, ex_args, end, rest, bs2, l, Nil{}, te, hn, hend, hd,
                    blk.k(cx, Block.with(l, Nil{}, Tt.Code.body(d, ids, nd, t)), bd, block.with.nil(l, Tt.Code.body(d, ids, nd, t)), rest, Tt.Code.blocks(d, ids, nd, m, j, t, Nil{}), bs2,
                      bs.k(cx, K.rev(Sx.Block, lsd, bs2), K.rev(Sx.Block, Con{blk0_t, Tt.Code.blocks(cs, ids, na, l, l, t, lsd)}, bs), rev.step(Sx.Block, lsc, lsd, Tt.Code.blocks(cs, ids, na, l, l, t, lsd), bs1, code.blocks.app(cs, ids, na, l, l, t, lsd)), rest, k0)))))))))
    case Sh.Code.case{+a, +cs} True{} +hc k0:
      +t : Tt.Tail = Tt.Tail{Nil{}, Sx.Merge.none{}, end}
      +ha = K.and.l(StructOk(a, False{}), StructOk(cs, True{}), hc)
      +hcs = K.and.r(StructOk(a, False{}), StructOk(cs, True{}), hc)
      +na = Tt.Code.next(a, n)
      +ba = Tt.Tail.block(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m)))
      +lsa : List<&2, Sx.Block> = Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{})}
      +lsc = Tt.Code.blocks(cs, ids, na, m, U32.inc(j), t, Nil{})
      +bs1 = K.rev(Sx.Block, lsa, bs)
      +r_cs = Rw.Code.raws(cs, ids, na, m, U32.inc(j), rest)
      +r_a = Rw.Code.raws(a, ids, n, m, j, Con{De.Raw{Sx.Opc.Branch{}, [m]}, r_cs})
      funs.go.label(cx, U32.inc(j), r_a, bs,
        funs.code(a, False{}, cx, ids, n, m, j, Sx.Opc.Branch{}, [m], Sx.Term.branch{m}, r_cs, bs, U32.inc(j), Nil{}, te, {==}, {==}, ha,
          blk.k(cx, Block.with(U32.inc(j), Nil{}, Tt.Code.body(a, ids, n, Tt.Tail.goto(m))), ba, block.with.nil(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(m))), r_cs, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), bs,
            funs.code(cs, True{}, cx, ids, na, m, U32.inc(j), eo, ex_args, end, rest, bs1, lbl, Nil{}, te, hn, hend, hcs,
              bs.k(cx, K.rev(Sx.Block, lsc, bs1), K.rev(Sx.Block, Con{ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc)}, bs), rev.blk.step(ba, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), Nil{}), lsc, Tt.Code.blocks(a, ids, n, m, j, Tt.Tail.goto(m), lsc), bs, code.blocks.app(a, ids, n, m, j, Tt.Tail.goto(m), lsc)), rest, k0)))))
    case Sh.Code.set{v, e, d} True{} h _:
      K.ff(CodeGoal(True{}, cx, Sh.Code.set{v, e, d}, ids, n, m, j, eo, ex_args, rest, bs, lbl, code), h)
    case Sh.Code.put{b, i, e, d} True{} h _:
      K.ff(CodeGoal(True{}, cx, Sh.Code.put{b, i, e, d}, ids, n, m, j, eo, ex_args, rest, bs, lbl, code), h)
    case Sh.Code.if{e, a, b, d} True{} h _:
      K.ff(CodeGoal(True{}, cx, Sh.Code.if{e, a, b, d}, ids, n, m, j, eo, ex_args, rest, bs, lbl, code), h)
    case Sh.Code.switch{e, cs, d} True{} h _:
      K.ff(CodeGoal(True{}, cx, Sh.Code.switch{e, cs, d}, ids, n, m, j, eo, ex_args, rest, bs, lbl, code), h)
    case Sh.Code.case{a, cs} False{} h _:
      K.ff(CodeGoal(False{}, cx, Sh.Code.case{a, cs}, ids, n, m, j, eo, ex_args, rest, bs, lbl, code), h)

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
      +vc_bc = Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc)
      +all = Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), vc_bc)
      %Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{})), bc), K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)), K.rev.rev(Sx.Ins, vc, K.rev(Sx.Ins, vm, Nil{}), bc)) : {Sx.Block{lbl, Nil{}, _, bm, be} == Sx.Block{lbl, Nil{}, all, bm, be} : Sx.Block}
      %Equal.sym(List<&2, Sx.Ins>, K.rev(Sx.Ins, K.rev(Sx.Ins, vm, Nil{}), K.app(Sx.Ins, vc, bc)), K.app(Sx.Ins, vm, K.app(Sx.Ins, vc, bc)), K.rev.rev(Sx.Ins, vm, Nil{}, K.app(Sx.Ins, vc, bc))) : {Sx.Block{lbl, Nil{}, _, bm, be} == Sx.Block{lbl, Nil{}, all, bm, be} : Sx.Block}
      %vars.clear.app(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), bc) : {Sx.Block{lbl, Nil{}, K.app(Sx.Ins, vm, _), bm, be} == Sx.Block{lbl, Nil{}, all, bm, be} : Sx.Block}
      %vars.make.app(U32.to_nat(vars), Sh.Ids.var(ids, 0), vc_bc) : {Sx.Block{lbl, Nil{}, _, bm, be} == Sx.Block{lbl, Nil{}, all, bm, be} : Sx.Block}
      {==}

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
  +r_lh = Rw.Exp.raws(t, ids, nt, r_tst)
  +lrest : List<&2, Sx.Block> = Con{bb, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc})}
  +lblocks : List<&2, Sx.Block> = Con{lhead, lrest}
  +cx : FunCtx = FunCtx{13, Tt.Ty.main(), Nil{}, Nil{}, e0, Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs), Nil{})}]}}
  funs.go.label(cx, h, r_lh, bs,
    funs.exp(t, cx, ids, nt, r_tst, bs, h, Nil{}, te,
      funs.test(cx, Tt.Exp.id(t, ids, nt), ids, y, r_lm, bs, h, ct, te,
        funs.go.merge(cx, Sx.Opc.LoopMerge{}, [U32.add(h, 3), U32.add(h, 2), 0], r_bc, bs, h, ct2, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, {==}, {==},
          funs.go.end(cx, Sx.Opc.BranchConditional{}, [y, U32.add(h, 1), U32.add(h, 3)], r_l1, bs, h, ct2, Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}, {==}, {==},
            blk.k(cx, lhead0, lhead, block.with.exp(h, Nil{}, t, ids, nt, Tt.Tail{[tst], Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}), r_l1, Nil{}, bs,
              funs.go.label(cx, U32.add(h, 1), r_b, bs1,
                funs.code(b, False{}, cx, ids, nb, 0, 0, Sx.Opc.Branch{}, [U32.add(h, 2)], Sx.Term.branch{U32.add(h, 2)}, r_l2, bs1, U32.add(h, 1), Nil{}, te, {==}, {==}, sb,
                  blk.k(cx, Block.with(U32.add(h, 1), Nil{}, Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))), bb, block.with.nil(U32.add(h, 1), Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))), r_l2, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{}), bs1,
                    funs.go.label(cx, U32.add(h, 2), Con{De.Raw{Sx.Opc.Branch{}, [h]}, r_l3}, bs2,
                      funs.go.end(cx, Sx.Opc.Branch{}, [h], r_l3, bs2, U32.add(h, 2), Nil{}, Sx.Merge.none{}, Sx.Term.branch{h}, {==}, {==},
                        funs.go.label(cx, U32.add(h, 3), r_c, bs3,
                          funs.code(c, False{}, cx, ids, nc, 0, 0, Sx.Opc.Return{}, Nil{}, Sx.Term.leave{}, r_end, bs3, U32.add(h, 3), Nil{}, te, {==}, {==}, sc,
                            blk.k(cx, Block.with(U32.add(h, 3), Nil{}, Tt.Code.body(c, ids, nc, Tt.Tail.leave())), bc, block.with.nil(U32.add(h, 3), Tt.Code.body(c, ids, nc, Tt.Tail.leave())), r_end, Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{}), bs3,
                              bs.k(cx, bs4, K.rev(Sx.Block, lblocks, bs), rev.blk.step(bb, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Nil{}), Con{b2, lsc}, Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc}), bs1, code.blocks.app(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{b2, lsc})), r_end,
                                funs.end.rev(lrest, lhead, bs, e0))))))))))))))))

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
  +cv = K.rev(Sx.Ins, Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Nil{}), Nil{})
  +cc = K.rev(Sx.Ins, Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Nil{}), cv)
  +ba0 = Block.with(l, cc, Tt.Code.body(a, ids, na, Tt.Tail.goto(h)))
  +ba = Tt.Tail.block(l, Tt.Tail.start(vars, ids, Tt.Code.body(a, ids, na, Tt.Tail.goto(h))))
  +lsa : List<&2, Sx.Block> = Con{ba, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{})}
  +bs1 = K.rev(Sx.Block, lsa, Nil{})
  +lblocks = Loop.blocks(h, t, b, c, ids)
  +all_bs = Tt.Shader.blocks(Sh.Shader{vars, a, t, b, c}, ids, l)
  +goal : Maybe<&2, List<&2, Sx.Fun>> = Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, all_bs}]}
  +cx : FunCtx = FunCtx{13, Tt.Ty.main(), Nil{}, Nil{}, e0, goal}
  %Equal.sym(Maybe<&2, Sx.Ty>, De.Env.type(e0, 11), Some{Tt.Ty.main()}, types.t11(e0, te)) :
    {De.Funs.go(Con{De.Raw{Sx.Opc.Label{}, [l]}, r_vr}, Maybe.bind(&2, De.Line, De.Funs, Maybe.map(&2, Sx.Ty, De.Line, x => De.Line.start{13, x}, _), ln => De.Funs.step(De.Funs{De.Open.none{}, Nil{}}, ln)), e0) == goal : Maybe<&2, List<&2, Sx.Fun>>}
  funs.vars(U32.to_nat(vars), cx, Sh.Ids.var(ids, 0), r_cl, Nil{}, l, Nil{}, te,
    funs.clear(U32.to_nat(vars), cx, Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), r_a, Nil{}, l, cv,
      funs.code(a, False{}, cx, ids, na, 0, 0, Sx.Opc.Branch{}, [h], Sx.Term.branch{h}, r_loop, Nil{}, l, cc, te, {==}, {==}, sa,
        blk.k(cx, ba0, ba, block.start.eq(l, vars, ids, Tt.Code.body(a, ids, na, Tt.Tail.goto(h))), r_loop, Tt.Code.blocks(a, ids, na, 0, 0, Tt.Tail.goto(h), Nil{}), Nil{},
          (%Equal.sym(Maybe<&2, List<&2, Sx.Fun>>, De.Funs.go(r_loop, Some{De.Funs{De.Open.fun{13, Tt.Ty.main(), Nil{}, bs1}, Nil{}}}, e0), Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{})}]}, funs.loop(h, t, b, c, ids, bs1, e0, te, sb, sc)) : {_ == goal : Maybe<&2, List<&2, Sx.Fun>>};
           %Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, K.rev(Sx.Block, lblocks, bs1), Nil{}), K.rev(Sx.Block, bs1, K.app(Sx.Block, lblocks, Nil{})), K.rev.rev(Sx.Block, lblocks, bs1, Nil{})) : {Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, _}]} == goal : Maybe<&2, List<&2, Sx.Fun>>};
           %Equal.sym(List<&2, Sx.Block>, K.app(Sx.Block, lblocks, Nil{}), lblocks, K.app.nil(Sx.Block, lblocks)) : {Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, K.rev(Sx.Block, bs1, _)}]} == goal : Maybe<&2, List<&2, Sx.Fun>>};
           %Equal.sym(List<&2, Sx.Block>, K.rev(Sx.Block, bs1, lblocks), K.app(Sx.Block, lsa, lblocks), K.rev.rev(Sx.Block, lsa, Nil{}, lblocks)) : {Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, _}]} == goal : Maybe<&2, List<&2, Sx.Fun>>};
           %code.blocks.app(a, ids, na, 0, 0, Tt.Tail.goto(h), lblocks) : {Some{[Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{ba, _}}]} == goal : Maybe<&2, List<&2, Sx.Fun>>};
           {==})))))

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
      +hbd = K.and.r(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi)
      K.and.i(StructOk(a, False{}), StructOk(b, False{}) && StructOk(Ks.Seq(d, k), False{}), K.and.l(StructOk(a, False{}), StructOk(b, False{}) && StructOk(d, False{}), hi),
        K.and.i(StructOk(b, False{}), StructOk(Ks.Seq(d, k), False{}), K.and.l(StructOk(b, False{}), StructOk(d, False{}), hbd), struct.ok.seq(d, k, K.and.r(StructOk(b, False{}), StructOk(d, False{}), hbd), hk)))
    case Sh.Code.switch{_, +cs, +d} +hsw:
      K.and.i(StructOk(cs, True{}), StructOk(Ks.Seq(d, k), False{}), K.and.l(StructOk(cs, True{}), StructOk(d, False{}), hsw), struct.ok.seq(d, k, K.and.r(StructOk(cs, True{}), StructOk(d, False{}), hsw), hk))
    case Sh.Code.case{_, _} e:
      K.ff({StructOk(Ks.Seq(Sh.Code.case{Sh.Code.end{}, Sh.Code.end{}}, k), False{}) == True{} : Bool}, e)

def struct.ok.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>,
  +hx: {StructOk(Ma.Ops.cases(xs), True{}) == True{} : Bool}, +hy: {StructOk(Ma.Ops.cases(ys), True{}) == True{} : Bool}) ->
  {StructOk(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), True{}) == True{} : Bool}:
  match xs hx:
    case Nil{} _:
      hy
    case Con{+x, +rest} +h0:
      K.and.i(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(List.append(&2, Ma.Op, rest, ys)), True{}),
        K.and.l(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(rest), True{}), h0),
        struct.ok.cases.app(rest, ys, K.and.r(StructOk(Ma.Op.code(x), False{}), StructOk(Ma.Ops.cases(rest), True{}), h0), hy))

def struct.ok.a() -> {StructOk(Ks.A(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def struct.ok.z() -> {StructOk(Ks.Z(Ma.Machine.shader()), False{}) == True{} : Bool}:
  {==}

def struct.ok.all() -> {StructOk(Ma.Ops.cases(Ma.Ops.all()), True{}) == True{} : Bool}:
  %Equal.sym(List<&2, Ma.Op>, Ma.Ops.all(), List.append(&2, Ma.Op, Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()))), Ks.ops.split()) :
    {StructOk(Ma.Ops.cases(_), True{}) == True{} : Bool}
  struct.ok.cases.app(Ks.Ops1(), List.append(&2, Ma.Op, Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4())), {==},
    struct.ok.cases.app(Ks.Ops2(), List.append(&2, Ma.Op, Ks.Ops3(), Ks.Ops4()), {==},
      struct.ok.cases.app(Ks.Ops3(), Ks.Ops4(), {==}, {==})))

def struct.ok.b() -> {StructOk(Ma.Turn(), False{}) == True{} : Bool}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {StructOk(_, False{}) == True{} : Bool}
  struct.ok.seq(Ks.Turn.head(), Ks.Turn.sw(), {==}, K.and.i(StructOk(Ma.Ops.cases(Ma.Ops.all()), True{}), StructOk(Ma.Tested(Ks.Turn.tail()), False{}), struct.ok.all(), {==}))

# Putting the module together
# ---------------------------

def out.words.eq(o: Sh.Out) ->
  {Sh.Out.words(o) == Con{119734787, Con{66816, Con{0, Con{Rw.Out.n(o), Con{0, List.reverse(&2, U32, Rw.Out.ws(o))}}}}} : List<&2, U32>}:
  match o:
    case Sh.Out{_, _}:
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
  +ec = Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  %Equal.sym(List<&2, De.Entry>, De.Env.entries(Rw.Env0()), De.Env.entries(ec), env.with_globals.entries(ec, Tt.Globals())) : {_ == De.Env.entries(Rw.head.env0()) : List<&2, De.Entry>}
  env.with_consts.entries(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))

def env0.modes() -> {De.Env.modes(Rw.Env0()) == De.Env.modes(Rw.head.env0()) : List<&2, De.Mode>}:
  +ec = Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  %Equal.sym(List<&2, De.Mode>, De.Env.modes(Rw.Env0()), De.Env.modes(ec), env.with_globals.modes(ec, Tt.Globals())) : {_ == De.Env.modes(Rw.head.env0()) : List<&2, De.Mode>}
  env.with_consts.modes(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))

def env0.consts() -> {De.Env.consts(Rw.Env0()) == Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}) : Tr.Tree<Sx.Const>}:
  +ec = Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))
  %Equal.sym(Tr.Tree<Sx.Const>, De.Env.consts(Rw.Env0()), De.Env.consts(ec), env.with_globals.consts(ec, Tt.Globals())) : {_ == Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}) : Tr.Tree<Sx.Const>}
  Rw.env.with_consts.consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}))

def env0.globals() -> {De.Env.globals(Rw.Env0()) == Tt.Globals() : List<&2, Sx.Global>}:
  env.with_globals.globals(Rw.Env.with_consts(Rw.head.env0(), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{})), Tt.Globals())

def module.of.funs(funs: Maybe<&2, List<&2, Sx.Fun>>, +words: Nat,
  +ef32: {De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462) == False{} : Bool}) ->
  {De.Module.of(words, Rw.Env0(), Some{13}, Some{Sx.Three{1, 1, 1}}, funs) ==
   Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}:
  match funs:
    case None{}:
      {==}
    case Some{fs}:
      %Equal.sym(Bool, De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462), False{}, ef32) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, _, De.Env.consts(Rw.Env0()), De.Env.globals(Rw.Env0()), fs}} == Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      %Equal.sym(Tr.Tree<Sx.Const>, De.Env.consts(Rw.Env0()), Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), env0.consts()) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, _, De.Env.globals(Rw.Env0()), fs}} == Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      %Equal.sym(List<&2, Sx.Global>, De.Env.globals(Rw.Env0()), Tt.Globals(), env0.globals()) :
        {Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), _, fs}} == Some{Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}} : Maybe<&2, Sx.Module>}
      {==}

def head.module.of(+words: Nat, +funs: Maybe<&2, List<&2, Sx.Fun>>, +rs: List<&2, De.Raw>,
  +hf: {De.Funs.go(rs, Some{De.Funs{De.Open.none{}, Nil{}}}, Rw.Env0()) == funs : Maybe<&2, List<&2, Sx.Fun>>}) ->
  {De.Head.module(De.Head{Rw.Env0(), Nil{}, rs}, words, [1852399981, 0]) ==
   Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, funs) : Maybe<&2, Sx.Module>}:
  +e_ent : {De.Entries.find(De.Env.entries(Rw.Env0()), [1852399981, 0]) == Some{13} : Maybe<&2, U32>} =
    (%Equal.sym(List<&2, De.Entry>, De.Env.entries(Rw.Env0()), De.Env.entries(Rw.head.env0()), env0.entries()) : {De.Entries.find(_, [1852399981, 0]) == Some{13} : Maybe<&2, U32>}; {==})
  +e_mod : {De.Modes.find(De.Env.modes(Rw.Env0()), 13, 17) == Some{[1, 1, 1]} : Maybe<&2, List<&2, U32>>} =
    (%Equal.sym(List<&2, De.Mode>, De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), env0.modes()) : {De.Modes.find(_, 13, 17) == Some{[1, 1, 1]} : Maybe<&2, List<&2, U32>>}; {==})
  +e_f32 : {De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4459) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4461) && De.Modes.has_32(De.Env.modes(Rw.Env0()), 13, 4462) == False{} : Bool} =
    (%Equal.sym(List<&2, De.Mode>, De.Env.modes(Rw.Env0()), De.Env.modes(Rw.head.env0()), env0.modes()) : {De.Modes.has_32(_, 13, 4459) && De.Modes.has_32(_, 13, 4461) && De.Modes.has_32(_, 13, 4462) == False{} : Bool}; {==})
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

def shader.main.eq(+s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32}) ->
  {Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)} == Tt.Shader.main(s) : Sx.Fun}:
  +s1 : Sh.Shader = Sh.Shader{Ma.Vars.count(), a, t, b, c}
  +e_lbl : {Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)) == 120 : U32} =
    (%Equal.sym(Sh.Shader, s, s1, hs) : {Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(_)) == 120 : U32}; hl)
  %hs : {Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(_, Ks.Ids0(), 120)} == Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Sx.Fun}
  %hi : {Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, _, 120)} == Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Sx.Fun}
  %e_lbl : {Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), _)} == Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Sx.Fun}
  {==}

def shader.module.eq(+words: Nat, +s: Sh.Shader, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code,
  +hs: {s == Sh.Shader{Ma.Vars.count(), a, t, b, c} : Sh.Shader},
  +hk: {Tt.Shader.ks(s) == Ks.KS() : List<&2, U32>},
  +hi: {Tt.Shader.ids(s) == Ks.Ids0() : Sh.Ids},
  +hl: {Sh.Ids.var(Tt.Shader.ids(s), Ma.Vars.count()) == 120 : U32}) ->
  {Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(),
    [Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}]} ==
   Tt.Shader.module(words, s) : Sx.Module}:
  +f0 : Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), a, t, b, c}, Ks.Ids0(), 120)}
  %hk : {Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(_, 18, Tr.Tree.none{}), Tt.Globals(), [f0]} == Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]} : Sx.Module}
  %Equal.sym(Sx.Fun, f0, Tt.Shader.main(s), shader.main.eq(s, a, t, b, c, hs, hi, hl)) :
    {Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [_]} == Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Tt.Shader.ks(s), 18, Tr.Tree.none{}), Tt.Globals(), [Tt.Shader.main(s)]} : Sx.Module}
  {==}

def shader.raws.open(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Rw.Shader.raws(a, t, b, c) == Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(Rw.Main.raws(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Nil{})))) : List<&2, De.Raw>}:
  {==}

def head.go.main(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32, +e0: De.Env) ->
  {De.Head.go(Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{}), Some{e0}, Nil{}) == Some{De.Head{e0, Nil{}, Rw.Main.raws(vars, a, t, b, c, ids, l, Nil{})}} : Maybe<&2, De.Head>}:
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
  +hh : {De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}, Some{De.Env.new()}, Nil{}) == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>} =
    (%Equal.sym(Maybe<&2, De.Head>, De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Head.raws(Rw.Consts.raws(Ks.KS(), 18, Rw.Globals.raws(mr)))}, Some{De.Env.new()}, Nil{}), De.Head.go(mr, Some{Rw.Env0()}, Nil{}), Rw.head.go.all(mr)) : {_ == Some{De.Head{Rw.Env0(), Nil{}, mr}} : Maybe<&2, De.Head>}; {==})
  +hf = funs.main(Ma.Vars.count(), a, t, b, c, Ks.Ids0(), 120, Rw.Env0(), env0.types(), sa, sb, sc)
  %Equal.sym(Maybe<&2, List<&2, De.Raw>>, De.Module.raws(rest), Some{Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}}, hr) :
    {Maybe.bind(&2, List<&2, De.Raw>, Sx.Module, _, rs0 => Maybe.bind(&2, De.Head, Sx.Module, De.Head.go(rs0, Some{De.Env.new()}, Nil{}), h0 => De.Head.module(h0, words, [1852399981, 0]))) == Some{Tt.Shader.module(words, s)} : Maybe<&2, Sx.Module>}
  %Equal.sym(Maybe<&2, De.Head>, De.Head.go(Con{De.Raw{Sx.Opc.Nop{}, Nil{}}, Rw.Shader.raws(a, t, b, c)}, Some{De.Env.new()}, Nil{}), Some{De.Head{Rw.Env0(), Nil{}, mr}}, hh) :
    {Maybe.bind(&2, De.Head, Sx.Module, _, h0 => De.Head.module(h0, words, [1852399981, 0])) == Some{Tt.Shader.module(words, s)} : Maybe<&2, Sx.Module>}
  %Equal.sym(Maybe<&2, Sx.Module>, De.Head.module(De.Head{Rw.Env0(), Nil{}, mr}, words, [1852399981, 0]), Maybe.map(&2, List<&2, Sx.Fun>, Sx.Module, fs => Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), fs}, Some{[f0]}), head.module.of(words, Some{[f0]}, mr, hf)) :
    {_ == Some{Tt.Shader.module(words, s)} : Maybe<&2, Sx.Module>}
  Equal.cong(Sx.Module, Maybe<&2, Sx.Module>, m => Some{m}, Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Tt.Consts.of(Ks.KS(), 18, Tr.Tree.none{}), Tt.Globals(), [f0]}, Tt.Shader.module(words, s), shader.module.eq(words, s, a, t, b, c, hs, hk, hi, hl))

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
  +ew0 = Equal.trans(List<&2, U32>, ws, Sh.Out.words(o), ws0, ew, out.words.eq(o))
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
