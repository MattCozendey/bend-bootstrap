import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ./run_rel.bend as R
import ./run_lists.bend as Ls
import ./run_names.bend as Nm

# Run: modules and exports
# ========================
#
# The old module that a module of the subset stands for, and its exports:
# by validity (Wasm/i32/impl.bend: Wasm.valid.exports) no two have the same name, so
# the model's lookup of an export (impl.bend: Wasm.export) finds what the
# old one finds.

# Modules
# -------

def old.export(e: Sx.Wasm.Export) -> Old.Wasm.Export:
  match e:
    case Sx.Wasm.Export{n, Sx.Wasm.Externidx.memory{_}}:
      Old.Wasm.Export.memory{n}
    case Sx.Wasm.Export{n, Sx.Wasm.Externidx.func{x}}:
      Old.Wasm.Export.func{n, x}
    case Sx.Wasm.Export{n, _}:
      Old.Wasm.Export.func{n, 0}

def ok.export(e: Sx.Wasm.Export) -> Data:
  match e:
    case Sx.Wasm.Export{_, Sx.Wasm.Externidx.memory{x}}:
      {x == 0 : U32}
    case Sx.Wasm.Export{_, Sx.Wasm.Externidx.func{_}}:
      Unit
    case Sx.Wasm.Export{_, _}:
      Empty

def old.exports(es: List<&2, Sx.Wasm.Export>) -> List<&2, Old.Wasm.Export>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{old.export(e), old.exports(rest)}

def ok.exports(es: List<&2, Sx.Wasm.Export>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      R.Both(ok.export(e), ok.exports(rest))

def old.memory(ms: List<&2, Sx.Wasm.Memtype>) -> Maybe<&2, Old.Wasm.Limits>:
  match ms:
    case Nil{}:
      None{}
    case Con{Sx.Wasm.Memtype{_, Sx.Wasm.Limits{min, _}}, _}:
      Some{Old.Wasm.Limits{Ex.Wasm.u32(min)}}

def old.offset(xs: List<&2, Sx.Wasm.Instr>) -> U32:
  match xs:
    case Con{Sx.Wasm.Instr.const{v}, _}:
      R.old.value(v)
    case _:
      0

def old.data(ds: List<&2, Sx.Wasm.Data>) -> Maybe<&2, Old.Wasm.Segment>:
  match ds:
    case Nil{}:
      None{}
    case Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{_, off}}, _}:
      Some{Old.Wasm.Segment{old.offset(off), bs}}
    case Con{_, _}:
      None{}

# the old module of a module of the subset
def old.module(m: Sx.Wasm.Module) -> Old.Wasm.Module:
  match m:
    case Sx.Wasm.Module{ts, fs, _, ms, _, _, _, ds, _, es}:
      Old.Wasm.Module{R.old.types(ts), R.old.funcs(fs), old.memory(ms), old.exports(es), old.data(ds)}

# Exports
# -------

# the function index of an export, if any
def ex.func(x: Maybe<&2, Sx.Wasm.Externidx>) -> Maybe<&2, U32>:
  match x:
    case Some{Sx.Wasm.Externidx.func{i}}:
      Some{i}
    case _:
      None{}

# the old valid.exports of an export, then the rest: its name is new, and
# the rest are valid
def valid.new(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {b == True{} : Bool}:
  Nm.and.r(a, b, Nm.and.l(Bool.and(a, b), c, h))

def valid.next(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {c == True{} : Bool}:
  Nm.and.r(Bool.and(a, b), c, h)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ls.ft({True{} == False{} : Bool}, h)

# n is m, which the new name n is not
def clash(-G: Type, +n: List<&2, Word(8n)>, +m: List<&2, Word(8n)>, +ez: {Sd.Name.is_eq(m, n) == True{} : Bool},
  hn: {Bool.not(Sd.Name.is_eq(n, m)) == True{} : Bool}) -> G:
  +e = Nm.name.eq(m, n, ez)
  +hf = not.true(Sd.Name.is_eq(n, m), hn)
  +t1 = Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Nm.name.refl(n))
  +t2 = Equal.cong(List<&2, Word(8n)>, Bool, x => Sd.Name.is_eq(n, x), n, m, Equal.sym(List<&2, Word(8n)>, m, n, e))
  Ls.tf(G, Equal.trans(Bool, True{}, Sd.Name.is_eq(n, m), False{},
    Equal.trans(Bool, True{}, Sd.Name.is_eq(n, n), Sd.Name.is_eq(n, m), t1, t2), hf))

def find.none.f(
  +m: List<&2, Word(8n)>, +i: U32, +r: List<&2, Old.Wasm.Export>, +n: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, n) == z : Bool},
  hn: {Bool.not(Sd.Name.is_eq(n, m)) == True{} : Bool}, ih: {Old.Wasm.export.find(r, n) == None{} : Maybe<&2, U32>}
) -> {Old.Wasm.export.find(Con{Old.Wasm.Export.func{m, i}, r}, n) == None{} : Maybe<&2, U32>}:
  match z:
    case True{}:
      clash({Old.Wasm.export.find(Con{Old.Wasm.Export.func{m, i}, r}, n) == None{} : Maybe<&2, U32>}, n, m, ez, hn)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, n), False{}, ez) :
        {Old.Wasm.export.find.if(_, i, u => Old.Wasm.export.find(r, n)) == None{} : Maybe<&2, U32>}
      ih

# no function is exported as the name n of an export after it
def find.none(rest: List<&2, Sx.Wasm.Export>, +n: List<&2, Word(8n)>, hr: ok.exports(rest),
  +hnew: {Old.Wasm.valid.is_new(n, old.exports(rest)) == True{} : Bool}) -> {Old.Wasm.export.find(old.exports(rest), n) == None{} : Maybe<&2, U32>}:
  match rest:
    case Nil{}:
      {==}
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          match x:
            case Sx.Wasm.Externidx.func{+i}:
              (hx, hr2) = hr
              +hn = Nm.and.l(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew)
              +hn2 = Nm.and.r(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew)
              find.none.f(m, i, old.exports(r), n, Sd.Name.is_eq(m, n), {==}, hn, find.none(r, n, hr2, hn2))
            case Sx.Wasm.Externidx.memory{y}:
              (hx, hr2) = hr
              find.none(r, n, hr2, Nm.and.r(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew))
            case Sx.Wasm.Externidx.table{y}:
              (hx, hr2) = hr
              match hx:
            case Sx.Wasm.Externidx.global{y}:
              (hx, hr2) = hr
              match hx:
            case Sx.Wasm.Externidx.tag{y}:
              (hx, hr2) = hr
              match hx:

def hasmem.none.f(
  +m: List<&2, Word(8n)>, +r: List<&2, Old.Wasm.Export>, +n: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, n) == z : Bool},
  hn: {Bool.not(Sd.Name.is_eq(n, m)) == True{} : Bool}, ih: {Old.Wasm.export.has_memory(r, n) == False{} : Bool}
) -> {Old.Wasm.export.has_memory(Con{Old.Wasm.Export.memory{m}, r}, n) == False{} : Bool}:
  match z:
    case True{}:
      clash({Old.Wasm.export.has_memory(Con{Old.Wasm.Export.memory{m}, r}, n) == False{} : Bool}, n, m, ez, hn)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, n), False{}, ez) :
        {Bool.or(_, Old.Wasm.export.has_memory(r, n)) == False{} : Bool}
      ih

# no memory is exported as the name n of an export after it
def hasmem.none(rest: List<&2, Sx.Wasm.Export>, +n: List<&2, Word(8n)>, hr: ok.exports(rest),
  +hnew: {Old.Wasm.valid.is_new(n, old.exports(rest)) == True{} : Bool}) -> {Old.Wasm.export.has_memory(old.exports(rest), n) == False{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          match x:
            case Sx.Wasm.Externidx.memory{y}:
              (hx, hr2) = hr
              +hn = Nm.and.l(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew)
              +hn2 = Nm.and.r(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew)
              hasmem.none.f(m, old.exports(r), n, Sd.Name.is_eq(m, n), {==}, hn, hasmem.none(r, n, hr2, hn2))
            case Sx.Wasm.Externidx.func{i}:
              (hx, hr2) = hr
              hasmem.none(r, n, hr2, Nm.and.r(Bool.not(Sd.Name.is_eq(n, m)), Old.Wasm.valid.is_new(n, old.exports(r)), hnew))
            case Sx.Wasm.Externidx.table{y}:
              (hx, hr2) = hr
              match hx:
            case Sx.Wasm.Externidx.global{y}:
              (hx, hr2) = hr
              match hx:
            case Sx.Wasm.Externidx.tag{y}:
              (hx, hr2) = hr
              match hx:

def ex.find.f(
  +m: List<&2, Word(8n)>, +i: U32, +r: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, name) == z : Bool},
  ih: {Old.Wasm.export.find(old.exports(r), name) == ex.func(Wa.Wasm.export(r, name)) : Maybe<&2, U32>}
) -> {Old.Wasm.export.find(old.exports(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.func{i}}, r}), name) ==
    ex.func(Wa.Wasm.export(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.func{i}}, r}, name)) : Maybe<&2, U32>}:
  match z:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), True{}, ez) :
        {Old.Wasm.export.find.if(_, i, u => Old.Wasm.export.find(old.exports(r), name)) ==
          ex.func(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.func{i}, u => Wa.Wasm.export(r, name))) : Maybe<&2, U32>}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), False{}, ez) :
        {Old.Wasm.export.find.if(_, i, u => Old.Wasm.export.find(old.exports(r), name)) ==
          ex.func(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.func{i}, u => Wa.Wasm.export(r, name))) : Maybe<&2, U32>}
      ih

def ex.find.m(
  +m: List<&2, Word(8n)>, +y: U32, +r: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, name) == z : Bool},
  hr: ok.exports(r), hnew: {Old.Wasm.valid.is_new(m, old.exports(r)) == True{} : Bool},
  ih: {Old.Wasm.export.find(old.exports(r), name) == ex.func(Wa.Wasm.export(r, name)) : Maybe<&2, U32>}
) -> {Old.Wasm.export.find(old.exports(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.memory{y}}, r}), name) ==
    ex.func(Wa.Wasm.export(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.memory{y}}, r}, name)) : Maybe<&2, U32>}:
  match z:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), True{}, ez) :
        {Old.Wasm.export.find(old.exports(r), name) ==
          ex.func(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.memory{y}, u => Wa.Wasm.export(r, name))) : Maybe<&2, U32>}
      %Nm.name.eq(m, name, ez) : {Old.Wasm.export.find(old.exports(r), _) == None{} : Maybe<&2, U32>}
      find.none(r, m, hr, hnew)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), False{}, ez) :
        {Old.Wasm.export.find(old.exports(r), name) ==
          ex.func(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.memory{y}, u => Wa.Wasm.export(r, name))) : Maybe<&2, U32>}
      ih

# the function that the old module exports as name is the one the module
# exports as name
def ex.find(es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, +hes: ok.exports(es), +k: U32, +mem: Bool,
  +hv: {Old.Wasm.valid.exports(old.exports(es), k, mem) == True{} : Bool}) ->
  {Old.Wasm.export.find(old.exports(es), name) == ex.func(Wa.Wasm.export(es, name)) : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          match x:
            case Sx.Wasm.Externidx.func{+i}:
              (hx, hr) = hes
              +hn = valid.next(U32.is_lt(i, k), Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              ex.find.f(m, i, r, name, Sd.Name.is_eq(m, name), {==}, ex.find(r, name, hr, k, mem, hn))
            case Sx.Wasm.Externidx.memory{+y}:
              (hx, hr) = hes
              +hw = valid.new(mem, Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              +hn = valid.next(mem, Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              ex.find.m(m, y, r, name, Sd.Name.is_eq(m, name), {==}, hr, hw, ex.find(r, name, hr, k, mem, hn))
            case Sx.Wasm.Externidx.table{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.global{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.tag{y}:
              (hx, hr) = hes
              match hx:

# Types
# -----

def ok.functype(t: Sx.Wasm.Functype) -> Data:
  match t:
    case Sx.Wasm.Functype{ps, qs}:
      R.Both(R.ok.i32s(ps), R.ok.i32s(qs))

def ok.types(ts: List<&2, Sx.Wasm.Functype>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      R.Both(ok.functype(t), ok.types(rest))

def ok.mtype(m: Maybe<&2, Sx.Wasm.Functype>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{t}:
      ok.functype(t)

def types.ok.con(
  t: Sx.Wasm.Functype, rest: List<&2, Sx.Wasm.Functype>, +i: U32, z: Bool, +ez: {U32.is_zero(i) == z : Bool},
  ht: ok.functype(t), ih: ok.mtype(Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1)))
) -> ok.mtype(Ex.Wasm.at(Sx.Wasm.Functype, Con{t, rest}, i)):
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, ez) :
        ok.mtype(Ex.Wasm.at.if(Sx.Wasm.Functype, _, t, u => Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1))))
      ht
    case False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, ez) :
        ok.mtype(Ex.Wasm.at.if(Sx.Wasm.Functype, _, t, u => Ex.Wasm.at(Sx.Wasm.Functype, rest, U32.sub(i, 1))))
      ih

def types.at.ok(ts: List<&2, Sx.Wasm.Functype>, +i: U32, h: ok.types(ts)) -> ok.mtype(Ex.Wasm.at(Sx.Wasm.Functype, ts, i)):
  match ts:
    case Nil{}:
      Unit{}
    case Con{t, +rest}:
      (a, b) = h
      types.ok.con(t, rest, i, U32.is_zero(i), {==}, a, types.at.ok(rest, U32.sub(i, 1), b))

# i32 types: as many as n is the number n
def i32s.eq(ps: List<&2, Sx.Wasm.Valtype>, n: Nat, h: R.ok.i32s(ps)) ->
  {Wa.Wasm.is_i32s(ps, n) == Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ps), n) : Bool}:
  match ps:
    case Nil{}:
      match n:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case Con{t, r}:
      match t:
        case Sx.Wasm.Valtype.num{nt}:
          match nt:
            case Sx.Wasm.Numtype.i32{}:
              match n:
                case 0n:
                  {==}
                case 1n+p:
                  i32s.eq(r, p, h)
            case Sx.Wasm.Numtype.i64{}:
              match h:
            case Sx.Wasm.Numtype.f32{}:
              match h:
            case Sx.Wasm.Numtype.f64{}:
              match h:
        case Sx.Wasm.Valtype.v128{}:
          match h:
        case Sx.Wasm.Valtype.ref{_, _}:
          match h:

def ht.t(mt: Maybe<&2, Sx.Wasm.Functype>, +p: Nat, +q: Nat, h: ok.mtype(mt)) ->
  {Old.Wasm.type.is(Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), mt), p, q) == Wa.Wasm.host.functype(mt, p, q) : Bool}:
  match mt:
    case None{}:
      {==}
    case Some{t}:
      match t:
        case Sx.Wasm.Functype{+ps, +qs}:
          (hp, hq) = h
          %Equal.sym(Bool, Wa.Wasm.is_i32s(ps, p), Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ps), p), i32s.eq(ps, p, hp)) :
            {Bool.and(Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ps), p), Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, qs), q)) ==
              Bool.and(_, Wa.Wasm.is_i32s(qs, q)) : Bool}
          %Equal.sym(Bool, Wa.Wasm.is_i32s(qs, q), Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, qs), q), i32s.eq(qs, q, hq)) :
            {Bool.and(Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ps), p), Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, qs), q)) ==
              Bool.and(Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ps), p), _) : Bool}
          {==}

def ht.f(+fx: Ex.Wasm.Fixed, mf: Maybe<&2, Sx.Wasm.Func>, +p: Nat, +q: Nat, +hts: ok.types(Ex.Wasm.Fixed.types(fx))) ->
  {Old.Wasm.func.is_type(R.old.types(Ex.Wasm.Fixed.types(fx)), Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), mf), p, q) ==
    Wa.Wasm.host.type(mf, fx, p, q) : Bool}:
  match mf:
    case None{}:
      {==}
    case Some{f}:
      match f:
        case Sx.Wasm.Func{+x, ls, body}:
          +ts = Ex.Wasm.Fixed.types(fx)
          %Equal.sym(Maybe<&2, Old.Wasm.Type>, Old.Wasm.type.at(R.old.types(ts), x), Maybe.map(&2, Sx.Wasm.Functype, Old.Wasm.Type, u => R.old.functype(u), Ex.Wasm.at(Sx.Wasm.Functype, ts, x)), Ls.types.at.old(ts, x)) :
            {Old.Wasm.type.is(_, p, q) == Wa.Wasm.host.functype(Ex.Wasm.at(Sx.Wasm.Functype, ts, x), p, q) : Bool}
          ht.t(Ex.Wasm.at(Sx.Wasm.Functype, ts, x), p, q, types.at.ok(ts, x, hts))

def ht.x(+fx: Ex.Wasm.Fixed, x: Maybe<&2, Sx.Wasm.Externidx>, +p: Nat, +q: Nat, +hts: ok.types(Ex.Wasm.Fixed.types(fx))) ->
  {Old.Wasm.func.is_type(R.old.types(Ex.Wasm.Fixed.types(fx)),
    Maybe.bind(&2, U32, Old.Wasm.Func, ex.func(x), i => Old.Wasm.func.at(R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), i)), p, q) ==
    Wa.Wasm.host.func(fx, x, p, q) : Bool}:
  match x:
    case None{}:
      {==}
    case Some{y}:
      match y:
        case Sx.Wasm.Externidx.func{+i}:
          +fs = Ex.Wasm.Fixed.funcs(fx)
          %Equal.sym(Maybe<&2, Old.Wasm.Func>, Old.Wasm.func.at(R.old.funcs(fs), i), Maybe.map(&2, Sx.Wasm.Func, Old.Wasm.Func, u => R.old.func(u), Ex.Wasm.at(Sx.Wasm.Func, fs, i)), Ls.funcs.at.old(fs, i)) :
            {Old.Wasm.func.is_type(R.old.types(Ex.Wasm.Fixed.types(fx)), _, p, q) == Wa.Wasm.host.type(Ex.Wasm.at(Sx.Wasm.Func, fs, i), fx, p, q) : Bool}
          ht.f(fx, Ex.Wasm.at(Sx.Wasm.Func, fs, i), p, q, hts)
        case Sx.Wasm.Externidx.table{i}:
          {==}
        case Sx.Wasm.Externidx.memory{i}:
          {==}
        case Sx.Wasm.Externidx.global{i}:
          {==}
        case Sx.Wasm.Externidx.tag{i}:
          {==}

def hm.f(
  +m: List<&2, Word(8n)>, +i: U32, +r: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, name) == z : Bool},
  hr: ok.exports(r), hnew: {Old.Wasm.valid.is_new(m, old.exports(r)) == True{} : Bool},
  ih: {Old.Wasm.export.has_memory(old.exports(r), name) == Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(r, name))) : Bool}
) -> {Old.Wasm.export.has_memory(old.exports(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.func{i}}, r}), name) ==
    Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.func{i}}, r}, name))) : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), True{}, ez) :
        {Old.Wasm.export.has_memory(old.exports(r), name) ==
          Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.func{i}, u => Wa.Wasm.export(r, name)))) : Bool}
      %Nm.name.eq(m, name, ez) : {Old.Wasm.export.has_memory(old.exports(r), _) == False{} : Bool}
      hasmem.none(r, m, hr, hnew)
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), False{}, ez) :
        {Old.Wasm.export.has_memory(old.exports(r), name) ==
          Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.func{i}, u => Wa.Wasm.export(r, name)))) : Bool}
      ih

def hm.m(
  +m: List<&2, Word(8n)>, +y: U32, +r: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, z: Bool, +ez: {Sd.Name.is_eq(m, name) == z : Bool},
  ih: {Old.Wasm.export.has_memory(old.exports(r), name) == Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(r, name))) : Bool}
) -> {Old.Wasm.export.has_memory(old.exports(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.memory{y}}, r}), name) ==
    Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(Con{Sx.Wasm.Export{m, Sx.Wasm.Externidx.memory{y}}, r}, name))) : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), True{}, ez) :
        {Bool.or(_, Old.Wasm.export.has_memory(old.exports(r), name)) ==
          Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.memory{y}, u => Wa.Wasm.export(r, name)))) : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(m, name), False{}, ez) :
        {Bool.or(_, Old.Wasm.export.has_memory(old.exports(r), name)) ==
          Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export.if(_, Sx.Wasm.Externidx.memory{y}, u => Wa.Wasm.export(r, name)))) : Bool}
      ih

# the old module exports a memory as name when the module's export of name is
# a memory
def hm(es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, +hes: ok.exports(es), +k: U32, +mem: Bool,
  +hv: {Old.Wasm.valid.exports(old.exports(es), k, mem) == True{} : Bool}) ->
  {Old.Wasm.export.has_memory(old.exports(es), name) == Maybe.is_some(&2, U32, Wa.Wasm.host.memory(Wa.Wasm.export(es, name))) : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{e, +r}:
      match e:
        case Sx.Wasm.Export{+m, x}:
          match x:
            case Sx.Wasm.Externidx.func{+i}:
              (hx, hr) = hes
              +hw = valid.new(U32.is_lt(i, k), Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              +hn = valid.next(U32.is_lt(i, k), Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              hm.f(m, i, r, name, Sd.Name.is_eq(m, name), {==}, hr, hw, hm(r, name, hr, k, mem, hn))
            case Sx.Wasm.Externidx.memory{+y}:
              (hx, hr) = hes
              +hn = valid.next(mem, Old.Wasm.valid.is_new(m, old.exports(r)), Old.Wasm.valid.exports(old.exports(r), k, mem), hv)
              hm.m(m, y, r, name, Sd.Name.is_eq(m, name), {==}, hm(r, name, hr, k, mem, hn))
            case Sx.Wasm.Externidx.table{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.global{y}:
              (hx, hr) = hes
              match hx:
            case Sx.Wasm.Externidx.tag{y}:
              (hx, hr) = hes
              match hx:

# the old module exports as name a function of p parameters and q results
# when the module does
def ht.name(+fx: Ex.Wasm.Fixed, +es: List<&2, Sx.Wasm.Export>, +name: List<&2, Word(8n)>, +p: Nat, +q: Nat,
  +hts: ok.types(Ex.Wasm.Fixed.types(fx)), +hes: ok.exports(es), +k: U32, +mem: Bool,
  +hv: {Old.Wasm.valid.exports(old.exports(es), k, mem) == True{} : Bool}) ->
  {Old.Wasm.func.is_type(R.old.types(Ex.Wasm.Fixed.types(fx)), Old.Wasm.export.func(R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), old.exports(es), name), p, q) ==
    Wa.Wasm.host.func(fx, Wa.Wasm.export(es, name), p, q) : Bool}:
  %Equal.sym(Maybe<&2, U32>, Old.Wasm.export.find(old.exports(es), name), ex.func(Wa.Wasm.export(es, name)), ex.find(es, name, hes, k, mem, hv)) :
    {Old.Wasm.func.is_type(R.old.types(Ex.Wasm.Fixed.types(fx)),
      Maybe.bind(&2, U32, Old.Wasm.Func, _, i => Old.Wasm.func.at(R.old.funcs(Ex.Wasm.Fixed.funcs(fx)), i)), p, q) ==
      Wa.Wasm.host.func(fx, Wa.Wasm.export(es, name), p, q) : Bool}
  ht.x(fx, Wa.Wasm.export(es, name), p, q, hts)

def and3(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool, +c1: Bool, +c2: Bool, ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}, ec: {c1 == c2 : Bool}) ->
  {Bool.and(Bool.and(a1, b1), c1) == Bool.and(Bool.and(a2, b2), c2) : Bool}:
  %ea : {Bool.and(Bool.and(a1, b1), c1) == Bool.and(Bool.and(_, b2), c2) : Bool}
  %eb : {Bool.and(Bool.and(a1, b1), c1) == Bool.and(Bool.and(a1, _), c2) : Bool}
  %ec : {Bool.and(Bool.and(a1, b1), c1) == Bool.and(Bool.and(a1, b1), _) : Bool}
  {==}
