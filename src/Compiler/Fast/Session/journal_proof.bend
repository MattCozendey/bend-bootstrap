import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as B
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Machine/shared.bend as K
import ../../Machine/prims/impl.bend as Pr
import ../State/impl.bend as S
import ../State/spec.bend as O
import ../State/proof.bend as SP
import ../Index/spec.bend as IS
import ./journal.bend as J

def initial(+ds: List<&2, B.Def>) -> {J.flush(J.from(ds)) == ds : List<&2, B.Def>}:
  {==}

def valid(+j: J.Journal) -> Data:
  {J.leads(j) == J.head(J.flush(j)) : Bool}

def start(+ds: List<&2, B.Def>) -> valid(J.from(ds)):
  {==}

def finish(+acc: List<&2, S.Edit>, +ds: List<&2, B.Def>, +e: S.Edit) ->
  {J.replay(List.append(&2, S.Edit, acc, [e]), ds) == O.Book.apply(J.replay(acc, ds), e) : List<&2, B.Def>}:
  match acc:
    case Nil{}: O.apply_as_book(S.State{ds}, e)
    case Con{+u, +rest}: finish(rest, S.State.book(S.State.apply(S.State{ds}, u)), e)

def unwind(+es: List<&2, S.Edit>, +acc: List<&2, S.Edit>, +ds: List<&2, B.Def>, +e: S.Edit) ->
  {J.replay(List.reverse.go(&2, S.Edit, es, List.append(&2, S.Edit, acc, [e])), ds) ==
    O.Book.apply(J.replay(List.reverse.go(&2, S.Edit, es, acc), ds), e) : List<&2, B.Def>}:
  match es:
    case Nil{}: finish(acc, ds, e)
    case Con{+u, +rest}: unwind(rest, u <> acc, ds, e)

def erase(skip: Bool, +j: J.Journal) ->
  {J.flush(J.erase(skip, j)) == J.flush(j) : List<&2, B.Def>}:
  match skip:
    case True{}: {==}
    case False{}: initial(J.flush(j))

def push(+e: S.Edit, +j: J.Journal) ->
  {J.flush(J.push(e, j)) == O.Book.apply(J.flush(j), e) : List<&2, B.Def>}:
  match e j:
    case S.Edit.insert{+d} J.Journal{+ds, +es, _}: unwind(es, [], ds, S.Edit.insert{d})
    case S.Edit.replace{+d} J.Journal{+ds, +es, _}: unwind(es, [], ds, S.Edit.replace{d})
    case S.Edit.delete{+k} J.Journal{+ds, +es, +b}:
      +skip = J.differs(b, Sd.Name.is_eq(k, Pg.Program.name.main()))
      +before : J.Journal = J.Journal{ds, es, b}
      +after : J.Journal = J.Journal{ds, S.Edit.delete{k} <> es, b}
      Equal.trans(List<&2, B.Def>, J.flush(J.erase(skip, after)), J.flush(after),
        O.Book.apply(J.flush(before), S.Edit.delete{k}), erase(skip, after), unwind(es, [], ds, S.Edit.delete{k}))

def batch(+es: List<&2, S.Edit>, +j: J.Journal) ->
  {J.flush(J.advance(es, j)) == IS.edited(es, J.flush(j)) : List<&2, B.Def>}:
  match es:
    case Nil{}: {==}
    case Con{+e, +tail}:
      %push(e, j) : {J.flush(J.advance(tail, J.push(e, j))) == IS.edited(tail, _) : List<&2, B.Def>}
      batch(tail, J.push(e, j))

def replace(+ds: List<&2, B.Def>, +d: B.Def) ->
  {J.head(ds) == J.head(O.Book.apply(ds, S.Edit.replace{d})) : Bool}:
  match ds d:
    case Nil{} B.Def{_, _, _, _}: {==}
    case Con{B.Def{+k, +t, +v, +o}, +rest} B.Def{+key, +ty, +val, +op}:
      +d : B.Def = B.Def{key, ty, val, op}
      +old : B.Def = B.Def{k, t, v, o}
      +m = Pg.Program.name.main()
      +miss : List<&2, B.Def> = old <> O.Book.patch(rest, key, [d])
      K.bool.case(Sd.Name.is_eq(k, key),
        {Sd.Name.is_eq(k, m) == J.head(O.Book.select(Sd.Name.is_eq(k, key), d <> rest, miss)) : Bool},
        hit => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), True{}, hit) :
          {Sd.Name.is_eq(k, m) == J.head(O.Book.select(_, d <> rest, miss)) : Bool}
          Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(z, m), k, key, Pr.p.name_eq_ok(k, key, hit))),
        no => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), False{}, no) :
          {Sd.Name.is_eq(k, m) == J.head(O.Book.select(_, d <> rest, miss)) : Bool}
          {==}))

def impossible(b: Bool, h: {J.differs(b, b) == True{} : Bool}) -> Empty:
  match b:
    case False{}: N.false_ne_true(h)
    case True{}: N.false_ne_true(h)

def delete(+ds: List<&2, B.Def>, +key: List<&2, Word(8n)>,
  +away: {J.differs(J.head(ds), Sd.Name.is_eq(key, Pg.Program.name.main())) == True{} : Bool}) ->
  {J.head(ds) == J.head(O.Book.apply(ds, S.Edit.delete{key})) : Bool}:
  match ds:
    case Nil{}: {==}
    case Con{B.Def{+k, +t, +v, +o}, +rest}:
      +m = Pg.Program.name.main()
      +miss : List<&2, B.Def> = B.Def{k, t, v, o} <> O.Book.patch(rest, key, [])
      K.bool.case(Sd.Name.is_eq(k, key),
        {Sd.Name.is_eq(k, m) == J.head(O.Book.select(Sd.Name.is_eq(k, key), rest, miss)) : Bool},
        hit => Empty.absurd({Sd.Name.is_eq(k, m) == J.head(O.Book.select(Sd.Name.is_eq(k, key), rest, miss)) : Bool},
          impossible(Sd.Name.is_eq(key, m), (%Pr.p.name_eq_ok(k, key, hit) :
            {J.differs(Sd.Name.is_eq(_, m), Sd.Name.is_eq(key, m)) == True{} : Bool}
            away))),
        no => (%Equal.sym(Bool, Sd.Name.is_eq(k, key), False{}, no) :
          {Sd.Name.is_eq(k, m) == J.head(O.Book.select(_, rest, miss)) : Bool}
          {==}))

def reset(skip: Bool, +j: J.Journal, h: {skip == True{} : Bool} -> valid(j)) -> valid(J.erase(skip, j)):
  match skip:
    case True{}: h({==})
    case False{}: start(J.flush(j))

def apply(+e: S.Edit, +j: J.Journal, +h: valid(j)) -> valid(J.push(e, j)):
  match e j:
    case S.Edit.insert{+d} J.Journal{+ds, +es, _}:
      %Equal.sym(List<&2, B.Def>, J.replay(List.reverse(&2, S.Edit, S.Edit.insert{d} <> es), ds),
        O.Book.apply(J.replay(List.reverse(&2, S.Edit, es), ds), S.Edit.insert{d}), unwind(es, [], ds, S.Edit.insert{d})) :
        {J.main(d) == J.head(_) : Bool}
      {==}
    case S.Edit.replace{+d} J.Journal{+ds, +es, +b}:
      +base = J.replay(List.reverse(&2, S.Edit, es), ds)
      +after = J.replay(List.reverse(&2, S.Edit, S.Edit.replace{d} <> es), ds)
      %Equal.sym(List<&2, B.Def>, after, O.Book.apply(base, S.Edit.replace{d}), unwind(es, [], ds, S.Edit.replace{d})) :
        {b == J.head(_) : Bool}
      Equal.trans(Bool, b, J.head(base), J.head(O.Book.apply(base, S.Edit.replace{d})), h, replace(base, d))
    case S.Edit.delete{+k} J.Journal{+ds, +es, +b}:
      +base = J.replay(List.reverse(&2, S.Edit, es), ds)
      +after : J.Journal = J.Journal{ds, S.Edit.delete{k} <> es, b}
      +target = Sd.Name.is_eq(k, Pg.Program.name.main())
      reset(J.differs(b, target), after,
        away => (%Equal.sym(List<&2, B.Def>, J.flush(after), O.Book.apply(base, S.Edit.delete{k}), unwind(es, [], ds, S.Edit.delete{k})) :
          {b == J.head(_) : Bool}
          Equal.trans(Bool, b, J.head(base), J.head(O.Book.apply(base, S.Edit.delete{k})), h,
            delete(base, k, (%h : {J.differs(_, target) == True{} : Bool}
              away)))))

def step(+es: List<&2, S.Edit>, +j: J.Journal, h: valid(j)) -> valid(J.advance(es, j)):
  match es:
    case Nil{}: h
    case Con{+e, +tail}: step(tail, J.push(e, j), apply(e, j, h))
