# Facts about Wasm: the instructions that do not see the engine's bits
# ====================================================================
#
# A step of an instruction that is How.plain (blind.bend) gives the same for all bits of
# the engine, and leaves them.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ./blind.bend as Bl

def With(s: Ex.Wasm.Store, b: List<&2, Bool>) -> Ex.Wasm.Store:
  Ex.Wasm.Store.with_bits(s, b)

def Plain.with(p: Ex.Wasm.Plain, b: List<&2, Bool>) -> Ex.Wasm.Plain:
  match p:
    case Ex.Wasm.Plain.ok{st, s}:
      Ex.Wasm.Plain.ok{st, With(s, b)}
    case Ex.Wasm.Plain.trap{s}:
      Ex.Wasm.Plain.trap{With(s, b)}

def Step.with(t: Ex.Wasm.Step, b: List<&2, Bool>) -> Ex.Wasm.Step:
  match t:
    case Ex.Wasm.Step.next{f, s}:
      Ex.Wasm.Step.next{f, With(s, b)}
    case Ex.Wasm.Step.call{f, g, s}:
      Ex.Wasm.Step.call{f, g, With(s, b)}
    case Ex.Wasm.Step.tail{f, s}:
      Ex.Wasm.Step.tail{f, With(s, b)}
    case Ex.Wasm.Step.done{rs, s}:
      Ex.Wasm.Step.done{rs, With(s, b)}
    case Ex.Wasm.Step.trap{s}:
      Ex.Wasm.Step.trap{With(s, b)}
    case Ex.Wasm.Step.throw{a, s}:
      Ex.Wasm.Step.throw{a, With(s, b)}

# Instructions of the stack and the store
# ---------------------------------------

def pushed(g: Maybe<&2, Sx.Wasm.Value>, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.pushed(Ex.Wasm.Got{g, Ex.Wasm.Store.bits(With(s, b))}, st, With(s, b)) == Plain.with(Ex.Wasm.pushed(Ex.Wasm.Got{g, Ex.Wasm.Store.bits(s)}, st, s), b) : Ex.Wasm.Plain}:
  match g:
    case None{}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}
    case Some{v}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}

def push(g: Maybe<&2, Sx.Wasm.Value>, -st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.push(g, st, With(s, b)) == Plain.with(Ex.Wasm.push(g, st, s), b) : Ex.Wasm.Plain}:
  match g:
    case None{}:
      {==}
    case Some{v}:
      {==}

def drop(st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.drop(st, With(s, b)) == Plain.with(Ex.Wasm.exec.drop(st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{x, r}:
      {==}

def eqz(+st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.eqz(st, With(s, b)) == Plain.with(Ex.Wasm.exec.eqz(st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{x, r}:
      push(Ex.Wasm.eqz(x), r, s, b)

def relop(+o: Sx.Wasm.Relop, +st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.relop(o, st, With(s, b)) == Plain.with(Ex.Wasm.exec.relop(o, st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{x, Nil{}}:
      {==}
    case Con{y, Con{x, r}}:
      push(Ex.Wasm.relop(o, x, y), r, s, b)

def select.val(v: Sx.Wasm.Value, -y: Sx.Wasm.Value, -x: Sx.Wasm.Value, -r: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.select(Con{v, Con{y, Con{x, r}}}, With(s, b)) == Plain.with(Ex.Wasm.exec.select(Con{v, Con{y, Con{x, r}}}, s), b) : Ex.Wasm.Plain}:
  match v:
    case Sx.Wasm.Value.i32{w}:
      {==}
    case Sx.Wasm.Value.i64{w}:
      {==}
    case Sx.Wasm.Value.f32{w}:
      {==}
    case Sx.Wasm.Value.f64{w}:
      {==}
    case Sx.Wasm.Value.v128{w}:
      {==}
    case Sx.Wasm.Value.null{w}:
      {==}
    case Sx.Wasm.Value.func{w}:
      {==}
    case Sx.Wasm.Value.exn{w}:
      {==}
    case Sx.Wasm.Value.extern{w}:
      {==}

def select.val1(v: Sx.Wasm.Value, -y: Sx.Wasm.Value, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.select(Con{v, Con{y, Nil{}}}, With(s, b)) == Plain.with(Ex.Wasm.exec.select(Con{v, Con{y, Nil{}}}, s), b) : Ex.Wasm.Plain}:
  match v:
    case Sx.Wasm.Value.i32{w}:
      {==}
    case Sx.Wasm.Value.i64{w}:
      {==}
    case Sx.Wasm.Value.f32{w}:
      {==}
    case Sx.Wasm.Value.f64{w}:
      {==}
    case Sx.Wasm.Value.v128{w}:
      {==}
    case Sx.Wasm.Value.null{w}:
      {==}
    case Sx.Wasm.Value.func{w}:
      {==}
    case Sx.Wasm.Value.exn{w}:
      {==}
    case Sx.Wasm.Value.extern{w}:
      {==}

def select.val0(v: Sx.Wasm.Value, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.select(Con{v, Nil{}}, With(s, b)) == Plain.with(Ex.Wasm.exec.select(Con{v, Nil{}}, s), b) : Ex.Wasm.Plain}:
  match v:
    case Sx.Wasm.Value.i32{w}:
      {==}
    case Sx.Wasm.Value.i64{w}:
      {==}
    case Sx.Wasm.Value.f32{w}:
      {==}
    case Sx.Wasm.Value.f64{w}:
      {==}
    case Sx.Wasm.Value.v128{w}:
      {==}
    case Sx.Wasm.Value.null{w}:
      {==}
    case Sx.Wasm.Value.func{w}:
      {==}
    case Sx.Wasm.Value.exn{w}:
      {==}
    case Sx.Wasm.Value.extern{w}:
      {==}

def select(st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.select(st, With(s, b)) == Plain.with(Ex.Wasm.exec.select(st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{v, Nil{}}:
      select.val0(v, s, b)
    case Con{v, Con{y, Nil{}}}:
      select.val1(v, y, s, b)
    case Con{v, Con{y, Con{x, r}}}:
      select.val(v, y, x, r, s, b)

def How.is_plain(h: Bl.How) -> Bool:
  match h:
    case Bl.How.plain{}:
      True{}
    case _:
      False{}

def dead(-G: Type, -h: Bl.How, e: {h == Bl.How.plain{} : Bl.How}, f: {How.is_plain(h) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, How.is_plain(h), True{}, Equal.sym(Bool, How.is_plain(h), False{}, f), Equal.cong(Bl.How, Bool, x => How.is_plain(x), h, Bl.How.plain{}, e)))

def unop(+o: Sx.Wasm.Unop, +st: List<&2, Sx.Wasm.Value>, h: {Bl.How.unop(o, st) == Bl.How.plain{} : Bl.How}, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.unop(o, st, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Value.i32{U32{w}}, r}:
      pushed(Some{Sx.Wasm.Value.i32{U32{Ex.Wasm.iunop32(o, w)}}}, r, s, b)
    case Con{Sx.Wasm.Value.i64{w}, r}:
      pushed(Some{Sx.Wasm.Value.i64{Ex.Wasm.iunop64(o, w)}}, r, s, b)
    case Con{Sx.Wasm.Value.f32{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.f32{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.f32{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.f32{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.f64{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.f64{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.f64{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.f64{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.v128{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.v128{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.v128{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.v128{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.null{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.null{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.null{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.null{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.func{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.func{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.func{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.func{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.exn{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.exn{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.exn{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.exn{w}, r}), h, {==})
    case Con{Sx.Wasm.Value.extern{w}, r}:
      dead({Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.extern{w}, r}, With(s, b)) == Plain.with(Ex.Wasm.exec.unop(o, Con{Sx.Wasm.Value.extern{w}, r}, s), b) : Ex.Wasm.Plain}, Bl.How.unop(o, Con{Sx.Wasm.Value.extern{w}, r}), h, {==})

def binop.i64(m: Maybe<&2, Word(64n)>, -r: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.pushed(Ex.Wasm.got.i64(m, Ex.Wasm.Store.bits(With(s, b))), r, With(s, b)) == Plain.with(Ex.Wasm.pushed(Ex.Wasm.got.i64(m, Ex.Wasm.Store.bits(s)), r, s), b) : Ex.Wasm.Plain}:
  match m:
    case None{}:
      pushed(None{}, r, s, b)
    case Some{w}:
      pushed(Some{Sx.Wasm.Value.i64{w}}, r, s, b)

def binop(+o: Sx.Wasm.Binop, +st: List<&2, Sx.Wasm.Value>, h: {Bl.How.binop(o, st) == Bl.How.plain{} : Bl.How}, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.binop(o, st, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{x, Nil{}}:
      {==}
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.i32{x}, r}}:
      pushed(Maybe.map(&2, U32, Sx.Wasm.Value, u => Sx.Wasm.Value.i32{u}, Ex.Wasm.op(o, x, y)), r, s, b)
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.i64{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.i64{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.i64{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.i64{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f32{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f32{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f32{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f32{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f64{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f64{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f64{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.f64{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.v128{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.v128{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.v128{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.v128{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.null{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.null{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.null{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.null{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.func{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.func{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.func{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.func{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.exn{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.exn{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.exn{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.exn{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.extern{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.extern{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.extern{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i32{y}, Con{Sx.Wasm.Value.extern{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.i32{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.i32{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.i32{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.i32{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.i64{x}, r}}:
      binop.i64(Ex.Wasm.ibinop(64n, o, x, y), r, s, b)
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f32{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f32{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f32{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f32{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f64{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f64{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f64{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.f64{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.v128{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.v128{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.v128{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.v128{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.null{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.null{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.null{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.null{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.func{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.func{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.func{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.func{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.exn{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.exn{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.exn{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.exn{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.extern{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.extern{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.extern{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.i64{y}, Con{Sx.Wasm.Value.extern{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i32{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i32{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i32{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i32{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i64{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i64{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i64{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.i64{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f32{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f32{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f32{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f32{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f64{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f64{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f64{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f64{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.v128{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.v128{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.v128{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.v128{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.null{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.null{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.null{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.null{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.func{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.func{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.func{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.func{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.exn{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.exn{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.exn{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.exn{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.extern{x}, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.extern{x}, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.extern{x}, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.extern{x}, r}}), h, {==})
    case Con{Sx.Wasm.Value.f64{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f64{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.f64{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.f64{y}, Con{x, r}}), h, {==})
    case Con{Sx.Wasm.Value.v128{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.v128{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.v128{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.v128{y}, Con{x, r}}), h, {==})
    case Con{Sx.Wasm.Value.null{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.null{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.null{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.null{y}, Con{x, r}}), h, {==})
    case Con{Sx.Wasm.Value.func{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.func{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.func{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.func{y}, Con{x, r}}), h, {==})
    case Con{Sx.Wasm.Value.exn{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.exn{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.exn{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.exn{y}, Con{x, r}}), h, {==})
    case Con{Sx.Wasm.Value.extern{y}, Con{x, r}}:
      dead({Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.extern{y}, Con{x, r}}, With(s, b)) == Plain.with(Ex.Wasm.exec.binop(o, Con{Sx.Wasm.Value.extern{y}, Con{x, r}}, s), b) : Ex.Wasm.Plain}, Bl.How.binop(o, Con{Sx.Wasm.Value.extern{y}, Con{x, r}}), h, {==})

def cvtop(+t: Sx.Wasm.Numtype, +o: Sx.Wasm.Cvtop, +st: List<&2, Sx.Wasm.Value>, h: {Bl.How.cvtop(o) == Bl.How.plain{} : Bl.How}, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.cvtop(t, o, st, With(s, b)) == Plain.with(Ex.Wasm.exec.cvtop(t, o, st, s), b) : Ex.Wasm.Plain}:
  match o st:
    case Sx.Wasm.Cvtop.extend{+z} Nil{}:
      {==}
    case Sx.Wasm.Cvtop.extend{+z} Con{+x, +r}:
      pushed(Ex.Wasm.extend(z, x), r, s, b)
    case Sx.Wasm.Cvtop.wrap{} Nil{}:
      {==}
    case Sx.Wasm.Cvtop.wrap{} Con{+x, +r}:
      pushed(Ex.Wasm.wrap(x), r, s, b)
    case Sx.Wasm.Cvtop.convert{+z} Nil{}:
      {==}
    case Sx.Wasm.Cvtop.convert{+z} Con{+x, +r}:
      pushed(Ex.Wasm.convert(t, z, x), r, s, b)
    case Sx.Wasm.Cvtop.reinterpret{} Nil{}:
      {==}
    case Sx.Wasm.Cvtop.reinterpret{} Con{+x, +r}:
      pushed(Ex.Wasm.reinterpret(x), r, s, b)
    case Sx.Wasm.Cvtop.trunc{z} st2:
      dead({Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.trunc{z}, st2, With(s, b)) == Plain.with(Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.trunc{z}, st2, s), b) : Ex.Wasm.Plain}, Bl.How.cvtop(Sx.Wasm.Cvtop.trunc{z}), h, {==})
    case Sx.Wasm.Cvtop.trunc_sat{z} st2:
      dead({Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.trunc_sat{z}, st2, With(s, b)) == Plain.with(Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.trunc_sat{z}, st2, s), b) : Ex.Wasm.Plain}, Bl.How.cvtop(Sx.Wasm.Cvtop.trunc_sat{z}), h, {==})
    case Sx.Wasm.Cvtop.promote{} st2:
      dead({Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.promote{}, st2, With(s, b)) == Plain.with(Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.promote{}, st2, s), b) : Ex.Wasm.Plain}, Bl.How.cvtop(Sx.Wasm.Cvtop.promote{}), h, {==})
    case Sx.Wasm.Cvtop.demote{} st2:
      dead({Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.demote{}, st2, With(s, b)) == Plain.with(Ex.Wasm.exec.cvtop(t, Sx.Wasm.Cvtop.demote{}, st2, s), b) : Ex.Wasm.Plain}, Bl.How.cvtop(Sx.Wasm.Cvtop.demote{}), h, {==})

def global_get(+i: U32, -st: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.global_get(i, st, With(s, b)) == Plain.with(Ex.Wasm.exec.global_get(i, st, s), b) : Ex.Wasm.Plain}:
  match s:
    case Ex.Wasm.Store{ts, ms, +gs, es, ds, xs, ws, bs}:
      push(Ex.Wasm.at(Sx.Wasm.Value, gs, i), st, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}, b)

def global_set(-i: U32, st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.global_set(i, st, With(s, b)) == Plain.with(Ex.Wasm.exec.global_set(i, st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{x, r}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}

def loaded(-n: Nat, r: Maybe<&2, Word(n)>, -f: Word(n) -> Sx.Wasm.Value, -st: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.loaded(n, r, f, st, With(s, b)) == Plain.with(Ex.Wasm.loaded(n, r, f, st, s), b) : Ex.Wasm.Plain}:
  match r:
    case None{}:
      {==}
    case Some{w}:
      {==}

def load.int(t: Sx.Wasm.Numtype, k: Nat, +sx: Bool, +m: Mm.Wasm.Mem, +a: Word(64n), +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load.int(t, k, sx, m, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.load.int(t, k, sx, m, a, o, st, s), b) : Ex.Wasm.Plain}:
  match t k:
    case Sx.Wasm.Numtype.i32{} 8n:
      loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(8n, 24n, sx, w)}}, st, s, b)
    case Sx.Wasm.Numtype.i32{} 16n:
      loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(16n, 16n, sx, w)}}, st, s, b)
    case Sx.Wasm.Numtype.i64{} 8n:
      loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(8n, 56n, sx, w)}, st, s, b)
    case Sx.Wasm.Numtype.i64{} 16n:
      loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(16n, 48n, sx, w)}, st, s, b)
    case Sx.Wasm.Numtype.i64{} 32n:
      loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, sx, w)}, st, s, b)
    case Sx.Wasm.Numtype.i32{} 0n:
      {==}
    case Sx.Wasm.Numtype.i32{} 1n:
      {==}
    case Sx.Wasm.Numtype.i32{} 2n:
      {==}
    case Sx.Wasm.Numtype.i32{} 3n:
      {==}
    case Sx.Wasm.Numtype.i32{} 4n:
      {==}
    case Sx.Wasm.Numtype.i32{} 5n:
      {==}
    case Sx.Wasm.Numtype.i32{} 6n:
      {==}
    case Sx.Wasm.Numtype.i32{} 7n:
      {==}
    case Sx.Wasm.Numtype.i32{} 9n:
      {==}
    case Sx.Wasm.Numtype.i32{} 10n:
      {==}
    case Sx.Wasm.Numtype.i32{} 11n:
      {==}
    case Sx.Wasm.Numtype.i32{} 12n:
      {==}
    case Sx.Wasm.Numtype.i32{} 13n:
      {==}
    case Sx.Wasm.Numtype.i32{} 14n:
      {==}
    case Sx.Wasm.Numtype.i32{} 15n:
      {==}
    case Sx.Wasm.Numtype.i32{} 17n:
      {==}
    case Sx.Wasm.Numtype.i32{} 18n:
      {==}
    case Sx.Wasm.Numtype.i32{} 19n:
      {==}
    case Sx.Wasm.Numtype.i32{} 20n:
      {==}
    case Sx.Wasm.Numtype.i32{} 21n:
      {==}
    case Sx.Wasm.Numtype.i32{} 22n:
      {==}
    case Sx.Wasm.Numtype.i32{} 23n:
      {==}
    case Sx.Wasm.Numtype.i32{} 24n:
      {==}
    case Sx.Wasm.Numtype.i32{} 25n:
      {==}
    case Sx.Wasm.Numtype.i32{} 26n:
      {==}
    case Sx.Wasm.Numtype.i32{} 27n:
      {==}
    case Sx.Wasm.Numtype.i32{} 28n:
      {==}
    case Sx.Wasm.Numtype.i32{} 29n:
      {==}
    case Sx.Wasm.Numtype.i32{} 30n:
      {==}
    case Sx.Wasm.Numtype.i32{} 31n:
      {==}
    case Sx.Wasm.Numtype.i32{} 32n:
      {==}
    case Sx.Wasm.Numtype.i64{} 0n:
      {==}
    case Sx.Wasm.Numtype.i64{} 1n:
      {==}
    case Sx.Wasm.Numtype.i64{} 2n:
      {==}
    case Sx.Wasm.Numtype.i64{} 3n:
      {==}
    case Sx.Wasm.Numtype.i64{} 4n:
      {==}
    case Sx.Wasm.Numtype.i64{} 5n:
      {==}
    case Sx.Wasm.Numtype.i64{} 6n:
      {==}
    case Sx.Wasm.Numtype.i64{} 7n:
      {==}
    case Sx.Wasm.Numtype.i64{} 9n:
      {==}
    case Sx.Wasm.Numtype.i64{} 10n:
      {==}
    case Sx.Wasm.Numtype.i64{} 11n:
      {==}
    case Sx.Wasm.Numtype.i64{} 12n:
      {==}
    case Sx.Wasm.Numtype.i64{} 13n:
      {==}
    case Sx.Wasm.Numtype.i64{} 14n:
      {==}
    case Sx.Wasm.Numtype.i64{} 15n:
      {==}
    case Sx.Wasm.Numtype.i64{} 17n:
      {==}
    case Sx.Wasm.Numtype.i64{} 18n:
      {==}
    case Sx.Wasm.Numtype.i64{} 19n:
      {==}
    case Sx.Wasm.Numtype.i64{} 20n:
      {==}
    case Sx.Wasm.Numtype.i64{} 21n:
      {==}
    case Sx.Wasm.Numtype.i64{} 22n:
      {==}
    case Sx.Wasm.Numtype.i64{} 23n:
      {==}
    case Sx.Wasm.Numtype.i64{} 24n:
      {==}
    case Sx.Wasm.Numtype.i64{} 25n:
      {==}
    case Sx.Wasm.Numtype.i64{} 26n:
      {==}
    case Sx.Wasm.Numtype.i64{} 27n:
      {==}
    case Sx.Wasm.Numtype.i64{} 28n:
      {==}
    case Sx.Wasm.Numtype.i64{} 29n:
      {==}
    case Sx.Wasm.Numtype.i64{} 30n:
      {==}
    case Sx.Wasm.Numtype.i64{} 31n:
      {==}
    case Sx.Wasm.Numtype.f32{} 0n:
      {==}
    case Sx.Wasm.Numtype.f32{} 1n:
      {==}
    case Sx.Wasm.Numtype.f32{} 2n:
      {==}
    case Sx.Wasm.Numtype.f32{} 3n:
      {==}
    case Sx.Wasm.Numtype.f32{} 4n:
      {==}
    case Sx.Wasm.Numtype.f32{} 5n:
      {==}
    case Sx.Wasm.Numtype.f32{} 6n:
      {==}
    case Sx.Wasm.Numtype.f32{} 7n:
      {==}
    case Sx.Wasm.Numtype.f32{} 8n:
      {==}
    case Sx.Wasm.Numtype.f32{} 9n:
      {==}
    case Sx.Wasm.Numtype.f32{} 10n:
      {==}
    case Sx.Wasm.Numtype.f32{} 11n:
      {==}
    case Sx.Wasm.Numtype.f32{} 12n:
      {==}
    case Sx.Wasm.Numtype.f32{} 13n:
      {==}
    case Sx.Wasm.Numtype.f32{} 14n:
      {==}
    case Sx.Wasm.Numtype.f32{} 15n:
      {==}
    case Sx.Wasm.Numtype.f32{} 16n:
      {==}
    case Sx.Wasm.Numtype.f32{} 17n:
      {==}
    case Sx.Wasm.Numtype.f32{} 18n:
      {==}
    case Sx.Wasm.Numtype.f32{} 19n:
      {==}
    case Sx.Wasm.Numtype.f32{} 20n:
      {==}
    case Sx.Wasm.Numtype.f32{} 21n:
      {==}
    case Sx.Wasm.Numtype.f32{} 22n:
      {==}
    case Sx.Wasm.Numtype.f32{} 23n:
      {==}
    case Sx.Wasm.Numtype.f32{} 24n:
      {==}
    case Sx.Wasm.Numtype.f32{} 25n:
      {==}
    case Sx.Wasm.Numtype.f32{} 26n:
      {==}
    case Sx.Wasm.Numtype.f32{} 27n:
      {==}
    case Sx.Wasm.Numtype.f32{} 28n:
      {==}
    case Sx.Wasm.Numtype.f32{} 29n:
      {==}
    case Sx.Wasm.Numtype.f32{} 30n:
      {==}
    case Sx.Wasm.Numtype.f32{} 31n:
      {==}
    case Sx.Wasm.Numtype.f32{} 32n:
      {==}
    case Sx.Wasm.Numtype.f64{} 0n:
      {==}
    case Sx.Wasm.Numtype.f64{} 1n:
      {==}
    case Sx.Wasm.Numtype.f64{} 2n:
      {==}
    case Sx.Wasm.Numtype.f64{} 3n:
      {==}
    case Sx.Wasm.Numtype.f64{} 4n:
      {==}
    case Sx.Wasm.Numtype.f64{} 5n:
      {==}
    case Sx.Wasm.Numtype.f64{} 6n:
      {==}
    case Sx.Wasm.Numtype.f64{} 7n:
      {==}
    case Sx.Wasm.Numtype.f64{} 8n:
      {==}
    case Sx.Wasm.Numtype.f64{} 9n:
      {==}
    case Sx.Wasm.Numtype.f64{} 10n:
      {==}
    case Sx.Wasm.Numtype.f64{} 11n:
      {==}
    case Sx.Wasm.Numtype.f64{} 12n:
      {==}
    case Sx.Wasm.Numtype.f64{} 13n:
      {==}
    case Sx.Wasm.Numtype.f64{} 14n:
      {==}
    case Sx.Wasm.Numtype.f64{} 15n:
      {==}
    case Sx.Wasm.Numtype.f64{} 16n:
      {==}
    case Sx.Wasm.Numtype.f64{} 17n:
      {==}
    case Sx.Wasm.Numtype.f64{} 18n:
      {==}
    case Sx.Wasm.Numtype.f64{} 19n:
      {==}
    case Sx.Wasm.Numtype.f64{} 20n:
      {==}
    case Sx.Wasm.Numtype.f64{} 21n:
      {==}
    case Sx.Wasm.Numtype.f64{} 22n:
      {==}
    case Sx.Wasm.Numtype.f64{} 23n:
      {==}
    case Sx.Wasm.Numtype.f64{} 24n:
      {==}
    case Sx.Wasm.Numtype.f64{} 25n:
      {==}
    case Sx.Wasm.Numtype.f64{} 26n:
      {==}
    case Sx.Wasm.Numtype.f64{} 27n:
      {==}
    case Sx.Wasm.Numtype.f64{} 28n:
      {==}
    case Sx.Wasm.Numtype.f64{} 29n:
      {==}
    case Sx.Wasm.Numtype.f64{} 30n:
      {==}
    case Sx.Wasm.Numtype.f64{} 31n:
      {==}
    case Sx.Wasm.Numtype.f64{} 32n:
      {==}
    case Sx.Wasm.Numtype.i32{} 33n+q:
      {==}
    case Sx.Wasm.Numtype.i64{} 33n+q:
      {==}
    case Sx.Wasm.Numtype.f32{} 33n+q:
      {==}
    case Sx.Wasm.Numtype.f64{} 33n+q:
      {==}
    case _ _:
      {==}

def load.at(mem: Maybe<&2, Mm.Wasm.Mem>, t: Sx.Wasm.Numtype, pack: Maybe<&2, Sx.Wasm.Pack>, +a: Word(64n), +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load.at(mem, t, pack, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.load.at(mem, t, pack, a, o, st, s), b) : Ex.Wasm.Plain}:
  match mem t pack:
    case None{} _ _:
      {==}
    case Some{+m} Sx.Wasm.Numtype.i32{} None{}:
      loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.i32{U32{w}}, st, s, b)
    case Some{+m} Sx.Wasm.Numtype.i64{} None{}:
      loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.i64{w}, st, s, b)
    case Some{+m} Sx.Wasm.Numtype.f32{} None{}:
      loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.f32{w}, st, s, b)
    case Some{+m} Sx.Wasm.Numtype.f64{} None{}:
      loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.f64{w}, st, s, b)
    case Some{+m} +t2 Some{Sx.Wasm.Pack{+k, +sx}}:
      load.int(t2, k, sx, m, a, o, st, s, b)

def load32.peeked(r: Ex.Wasm.Peek<U32>, -x: U32, -pages: Word(64n), -max: Maybe<&2, Word(64n)>, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load32.peeked(r, x, pages, max, st, With(s, b)) == Plain.with(Ex.Wasm.load32.peeked(r, x, pages, max, st, s), b) : Ex.Wasm.Plain}:
  match r:
    case Ex.Wasm.Peek{v, bytes}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}

def load32(ok: Bool, +wide: Bool, +ea: U32, +x: U32, +pages: Word(64n), +max: Maybe<&2, Word(64n)>, +bytes: Mm.Wasm.Bytes, +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load32.loaded(ok, wide, ea, x, pages, max, bytes, st, With(s, b)) == Plain.with(Ex.Wasm.load32.loaded(ok, wide, ea, x, pages, max, bytes, st, s), b) : Ex.Wasm.Plain}:
  match ok:
    case True{}:
      load32.peeked(Ex.Wasm.load.of(wide, bytes, ea), x, pages, max, st, s, b)
    case False{}:
      {==}

def load.old(+w: U32, m: Mm.Wasm.Mem, +x: U32, +a: U32, +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load.old(w, m, x, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.load.old(w, m, x, a, o, st, s), b) : Ex.Wasm.Plain}:
  match m:
    case Mm.Wasm.Mem{im, +pages, +max, +bytes}:
      load32(Ex.Wasm.inside(Ex.Wasm.u32(pages), a, Ex.Wasm.u32(o), w), U32.is_eq(w, 4), U32.add(a, Ex.Wasm.u32(o)), x, pages, max, bytes, st, s, b)

def load.by(k: Nat, a: Sx.Wasm.Value, +m: Mm.Wasm.Mem, +x: U32, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load.by(k, a, m, x, t, pack, o, st, With(s, b)) == Plain.with(Ex.Wasm.load.by(k, a, m, x, t, pack, o, st, s), b) : Ex.Wasm.Plain}:
  match k a:
    case 4n Sx.Wasm.Value.i32{+av}:
      load.old(4, m, x, av, o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+av}:
      load.old(1, m, x, av, o, st, s, b)
    case 4n Sx.Wasm.Value.i64{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.i64{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.f32{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f32{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.f64{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f64{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.v128{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.v128{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.null{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.null{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.func{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.func{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.exn{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.exn{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.extern{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.extern{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i64{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.i64{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.f32{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f32{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.f64{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f64{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.v128{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.v128{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.null{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.null{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.func{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.func{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.exn{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.exn{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.extern{+w}:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.extern{w}), o, st, s, b)
    case 0n +a2:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(a2), o, st, s, b)
    case 2n +a2:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(a2), o, st, s, b)
    case 3n +a2:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(a2), o, st, s, b)
    case 5n+q +a2:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(a2), o, st, s, b)
    case _ +a2:
      load.at(Some{m}, t, pack, Ex.Wasm.addr(a2), o, st, s, b)

def load.mem(mem: Maybe<&2, Mm.Wasm.Mem>, +x: U32, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +a: Sx.Wasm.Value, +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.load.mem(mem, x, t, pack, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.load.mem(mem, x, t, pack, a, o, st, s), b) : Ex.Wasm.Plain}:
  match mem:
    case None{}:
      {==}
    case Some{Mm.Wasm.Mem{+im, +pages, +max, +bytes}}:
      load.by(Bool.pick(Nat, im, 0n, Ex.Wasm.load.kind(t, pack)), a, Mm.Wasm.Mem{im, pages, max, bytes}, x, t, pack, o, st, s, b)

def load(+t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, ma: Sx.Wasm.Memarg, st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.load(t, pack, ma, st, With(s, b)) == Plain.with(Ex.Wasm.exec.load(t, pack, ma, st, s), b) : Ex.Wasm.Plain}:
  match ma st:
    case Sx.Wasm.Memarg{+x, al, +o} Con{+a, +r}:
      match s:
        case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bs}:
          load.mem(Ex.Wasm.at(Mm.Wasm.Mem, ms, x), x, t, pack, a, o, r, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}, b)
    case Sx.Wasm.Memarg{+x, al, +o} Nil{}:
      {==}

def stored(m: Maybe<&2, Mm.Wasm.Mem>, -x: U32, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.stored(m, x, st, With(s, b)) == Plain.with(Ex.Wasm.stored(m, x, st, s), b) : Ex.Wasm.Plain}:
  match m:
    case None{}:
      {==}
    case Some{m2}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}

def store.at(bits: Maybe<&2, Nat>, v: Sx.Wasm.Value, mem: Maybe<&2, Mm.Wasm.Mem>, +x: U32, +a: Word(64n), +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.store.at(bits, v, mem, x, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.store.at(bits, v, mem, x, a, o, st, s), b) : Ex.Wasm.Plain}:
  match bits v mem:
    case None{} Sx.Wasm.Value.i32{U32{+w}} Some{+m}:
      stored(Mm.Wasm.Mem.store(4n, m, a, o, w), x, st, s, b)
    case None{} Sx.Wasm.Value.i64{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(8n, m, a, o, w), x, st, s, b)
    case None{} Sx.Wasm.Value.f32{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(4n, m, a, o, w), x, st, s, b)
    case None{} Sx.Wasm.Value.f64{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(8n, m, a, o, w), x, st, s, b)
    case Some{8n} Sx.Wasm.Value.i32{U32{+w}} Some{+m}:
      stored(Mm.Wasm.Mem.store(1n, m, a, o, Sd.Word.low(8n, 24n, w)), x, st, s, b)
    case Some{16n} Sx.Wasm.Value.i32{U32{+w}} Some{+m}:
      stored(Mm.Wasm.Mem.store(2n, m, a, o, Sd.Word.low(16n, 16n, w)), x, st, s, b)
    case Some{8n} Sx.Wasm.Value.i64{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(1n, m, a, o, Sd.Word.low(8n, 56n, w)), x, st, s, b)
    case Some{16n} Sx.Wasm.Value.i64{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(2n, m, a, o, Sd.Word.low(16n, 48n, w)), x, st, s, b)
    case Some{32n} Sx.Wasm.Value.i64{+w} Some{+m}:
      stored(Mm.Wasm.Mem.store(4n, m, a, o, Sd.Word.low(32n, 32n, w)), x, st, s, b)
    case None{} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case None{} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.null{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.func{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case None{} Sx.Wasm.Value.v128{w} _:
      {==}
    case None{} Sx.Wasm.Value.null{w} _:
      {==}
    case None{} Sx.Wasm.Value.func{w} _:
      {==}
    case None{} Sx.Wasm.Value.exn{w} _:
      {==}
    case None{} Sx.Wasm.Value.extern{w} _:
      {==}
    case Some{0n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{0n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{0n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{1n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{1n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{2n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{2n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{3n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{3n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{4n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{4n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{5n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{5n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{6n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{6n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{7n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{7n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{8n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{8n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{9n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{9n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{10n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{10n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{11n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{11n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{12n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{12n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{13n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{13n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{14n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{14n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{15n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{15n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{16n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{16n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{17n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{17n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{18n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{18n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{19n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{19n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{20n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{20n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{21n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{21n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{22n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{22n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{23n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{23n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{24n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{24n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{25n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{25n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{26n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{26n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{27n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{27n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{28n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{28n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{29n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{29n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{30n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{30n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{31n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{31n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{32n} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{32n} Sx.Wasm.Value.extern{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.i32{U32{w}} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.i32{U32{w}} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.i64{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.i64{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.f32{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.f32{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.f64{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.f64{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.v128{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.v128{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.null{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.null{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.func{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.func{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.exn{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.exn{w} Some{m}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.extern{w} None{}:
      {==}
    case Some{33n+q} Sx.Wasm.Value.extern{w} Some{m}:
      {==}

def store32(ok: Bool, -wide: Bool, -ea: U32, -v: U32, -x: U32, -pages: Word(64n), -max: Maybe<&2, Word(64n)>, -bytes: Mm.Wasm.Bytes, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.store32.stored(ok, wide, ea, v, x, pages, max, bytes, st, With(s, b)) == Plain.with(Ex.Wasm.store32.stored(ok, wide, ea, v, x, pages, max, bytes, st, s), b) : Ex.Wasm.Plain}:
  match ok:
    case True{}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
          {==}
    case False{}:
      {==}

def store.old(+w: U32, m: Mm.Wasm.Mem, -x: U32, +a: U32, +o: Word(64n), -v: U32, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.store.old(w, m, x, a, o, v, st, With(s, b)) == Plain.with(Ex.Wasm.store.old(w, m, x, a, o, v, st, s), b) : Ex.Wasm.Plain}:
  match m:
    case Mm.Wasm.Mem{im, +pages, max, bytes}:
      store32(Ex.Wasm.inside(Ex.Wasm.u32(pages), a, Ex.Wasm.u32(o), w), U32.is_eq(w, 4), U32.add(a, Ex.Wasm.u32(o)), v, x, pages, max, bytes, st, s, b)

def store.by(k: Nat, v: Sx.Wasm.Value, a: Sx.Wasm.Value, +m: Mm.Wasm.Mem, +x: U32, +bits: Maybe<&2, Nat>, +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.store.by(k, v, a, m, x, bits, o, st, With(s, b)) == Plain.with(Ex.Wasm.store.by(k, v, a, m, x, bits, o, st, s), b) : Ex.Wasm.Plain}:
  match k v a:
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i32{+av}:
      store.old(4, m, x, av, o, vv, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i32{+av}:
      store.old(1, m, x, av, o, vv, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i64{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.i64{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f32{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.f32{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f64{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.f64{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.v128{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.v128{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.null{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.null{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.func{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.func{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.exn{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.exn{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.extern{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.extern{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i64{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.i64{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f32{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.f32{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f64{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.f64{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.v128{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.v128{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.null{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.null{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.func{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.func{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.exn{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.exn{w}), o, st, s, b)
    case 1n Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.extern{+w}:
      store.at(bits, Sx.Wasm.Value.i32{vv}, Some{m}, x, Ex.Wasm.addr(Sx.Wasm.Value.extern{w}), o, st, s, b)
    case 4n Sx.Wasm.Value.i64{+w} +a2:
      store.at(bits, Sx.Wasm.Value.i64{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.f32{+w} +a2:
      store.at(bits, Sx.Wasm.Value.f32{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.f64{+w} +a2:
      store.at(bits, Sx.Wasm.Value.f64{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.v128{+w} +a2:
      store.at(bits, Sx.Wasm.Value.v128{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.null{+w} +a2:
      store.at(bits, Sx.Wasm.Value.null{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.func{+w} +a2:
      store.at(bits, Sx.Wasm.Value.func{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.exn{+w} +a2:
      store.at(bits, Sx.Wasm.Value.exn{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 4n Sx.Wasm.Value.extern{+w} +a2:
      store.at(bits, Sx.Wasm.Value.extern{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.i64{+w} +a2:
      store.at(bits, Sx.Wasm.Value.i64{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.f32{+w} +a2:
      store.at(bits, Sx.Wasm.Value.f32{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.f64{+w} +a2:
      store.at(bits, Sx.Wasm.Value.f64{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.v128{+w} +a2:
      store.at(bits, Sx.Wasm.Value.v128{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.null{+w} +a2:
      store.at(bits, Sx.Wasm.Value.null{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.func{+w} +a2:
      store.at(bits, Sx.Wasm.Value.func{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.exn{+w} +a2:
      store.at(bits, Sx.Wasm.Value.exn{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 1n Sx.Wasm.Value.extern{+w} +a2:
      store.at(bits, Sx.Wasm.Value.extern{w}, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 0n +v2 +a2:
      store.at(bits, v2, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 2n +v2 +a2:
      store.at(bits, v2, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 3n +v2 +a2:
      store.at(bits, v2, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case 5n+q +v2 +a2:
      store.at(bits, v2, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)
    case _ +v2 +a2:
      store.at(bits, v2, Some{m}, x, Ex.Wasm.addr(a2), o, st, s, b)

def store.mem(mem: Maybe<&2, Mm.Wasm.Mem>, +x: U32, +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +a: Sx.Wasm.Value, +o: Word(64n), +st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.store.mem(mem, x, bits, v, a, o, st, With(s, b)) == Plain.with(Ex.Wasm.store.mem(mem, x, bits, v, a, o, st, s), b) : Ex.Wasm.Plain}:
  match mem:
    case None{}:
      {==}
    case Some{Mm.Wasm.Mem{+im, +pages, +max, +bytes}}:
      store.by(Bool.pick(Nat, im, 0n, Ex.Wasm.store.kind(bits, v)), v, a, Mm.Wasm.Mem{im, pages, max, bytes}, x, bits, o, st, s, b)

def store(+bits: Maybe<&2, Nat>, ma: Sx.Wasm.Memarg, st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.store(bits, ma, st, With(s, b)) == Plain.with(Ex.Wasm.exec.store(bits, ma, st, s), b) : Ex.Wasm.Plain}:
  match ma st:
    case Sx.Wasm.Memarg{+x, al, +o} Con{+v, Con{+a, +r}}:
      match s:
        case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bs}:
          store.mem(Ex.Wasm.at(Mm.Wasm.Mem, ms, x), x, bits, v, a, o, r, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}, b)
    case Sx.Wasm.Memarg{+x, al, +o} Con{v, Nil{}}:
      {==}
    case Sx.Wasm.Memarg{+x, al, +o} Nil{}:
      {==}

def grow.given(g: Bool, -x: U32, -p: U32, -n: U32, -max: Maybe<&2, Word(64n)>, -bytes: Mm.Wasm.Bytes, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.grow32.done((g, With(s, b)), x, p, n, max, bytes, st) == Plain.with(Ex.Wasm.grow32.done((g, s), x, p, n, max, bytes, st), b) : Ex.Wasm.Plain}:
  match g s:
    case True{} Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
      {==}
    case False{} Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
      {==}

def grow32(in: Bool, -x: U32, -p: U32, -n: U32, -max: Maybe<&2, Word(64n)>, -bytes: Mm.Wasm.Bytes, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in, With(s, b)), x, p, n, max, bytes, st) == Plain.with(Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(in, s), x, p, n, max, bytes, st), b) : Ex.Wasm.Plain}:
  match in:
    case True{}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, +ws, bs}:
          grow.given(Ex.Wasm.grants(ws), x, p, n, max, bytes, st, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, List.drop(&2, Bool, ws, 1n), bs}, b)
    case False{}:
      grow.given(False{}, x, p, n, max, bytes, st, s, b)

def grow.grown(r: Mm.Wasm.Mem & Word(64n), -x: U32, -im: Bool, -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.memory_grow.grown(r, x, im, st, With(s, b)) == Plain.with(Ex.Wasm.exec.memory_grow.grown(r, x, im, st, s), b) : Ex.Wasm.Plain}:
  match r s:
    case (m, old) Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, _}:
      {==}

def grow.done(in: Bool, -x: U32, +m: Mm.Wasm.Mem, -im: Bool, +n: Word(64n), -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.memory_grow.done(Ex.Wasm.Store.grow(in, With(s, b)), x, m, im, n, st) == Plain.with(Ex.Wasm.exec.memory_grow.done(Ex.Wasm.Store.grow(in, s), x, m, im, n, st), b) : Ex.Wasm.Plain}:
  match in:
    case True{}:
      match s:
        case Ex.Wasm.Store{ts, ms, gs, es, ds, xs, +ws, bs}:
          grow.grown(Mm.Wasm.Mem.grow(m, n, Ex.Wasm.grants(ws)), x, im, st, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, List.drop(&2, Bool, ws, 1n), bs}, b)
    case False{}:
      grow.grown(Mm.Wasm.Mem.grow(m, n, False{}), x, im, st, s, b)

def grow.of(m: Maybe<&2, Mm.Wasm.Mem>, -x: U32, +lim: Word(64n), +n: Word(64n), -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.memory_grow.of(m, x, lim, n, st, With(s, b)) == Plain.with(Ex.Wasm.exec.memory_grow.of(m, x, lim, n, st, s), b) : Ex.Wasm.Plain}:
  match m:
    case None{}:
      {==}
    case Some{Mm.Wasm.Mem{+im, +pages, +max, +bytes}}:
      +new = Word.add(80n, Mm.Wasm.Mem.wide(pages), Mm.Wasm.Mem.wide(n))
      grow.done(Mm.Wasm.Mem.grow.max(new, max) && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.grow.limit(im))) && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.wide(lim))), x, Mm.Wasm.Mem{im, pages, max, bytes}, im, n, st, s, b)

def grow.by(m: Maybe<&2, Mm.Wasm.Mem>, n: Sx.Wasm.Value, -x: U32, +lim: Word(64n), -st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.memory_grow.by(m, n, x, lim, st, With(s, b)) == Plain.with(Ex.Wasm.exec.memory_grow.by(m, n, x, lim, st, s), b) : Ex.Wasm.Plain}:
  match m n:
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.i32{+d}:
      +p = Ex.Wasm.u32(pages)
      +n2 = U32.add(p, d)
      grow32(U32.is_ge(n2, p) && U32.is_le(n2, Ex.Wasm.limit32(lim, max)), x, p, n2, max, bytes, st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.i64{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.i64{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.f32{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.f32{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.f64{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.f64{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.v128{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.v128{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.null{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.null{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.func{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.func{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.exn{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.exn{w}), st, s, b)
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}} Sx.Wasm.Value.extern{+w}:
      grow.of(Some{Mm.Wasm.Mem{False{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(Sx.Wasm.Value.extern{w}), st, s, b)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}} +n2:
      grow.of(Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}, x, lim, Ex.Wasm.addr(n2), st, s, b)
    case None{} _:
      {==}

def memory_grow(+lim: Word(64n), +x: U32, st: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.exec.memory_grow(lim, x, st, With(s, b)) == Plain.with(Ex.Wasm.exec.memory_grow(lim, x, st, s), b) : Ex.Wasm.Plain}:
  match st:
    case Nil{}:
      {==}
    case Con{+n, r}:
      match s:
        case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bs}:
          grow.by(Ex.Wasm.at(Mm.Wasm.Mem, ms, x), n, x, lim, r, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}, b)

def end(lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.end(lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.end(lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match lb:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{x, y, z, w, u}, r}:
      {==}

def br.to(-n: Nat, lp: Maybe<&2, List<&2, Sx.Wasm.Instr>>, -k: List<&2, Sx.Wasm.Instr>, -h: Nat, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.br.to(n, lp, k, h, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.br.to(n, lp, k, h, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match lp:
    case None{}:
      {==}
    case Some{x}:
      {==}

def br(lb: List<&2, Ex.Wasm.Label>, -rn: Nat, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.br(lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.br(lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match lb:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{+n, lp, k, +h, u}, r}:
      br.to(n, lp, k, h, r, rn, List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st, n),
          List.drop(&2, Sx.Wasm.Value, st, Nat.sub(List.length(&2, Sx.Wasm.Value, st), h))), ls, s, b)

def set(-i: U32, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.set(i, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.set(i, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match st:
    case Nil{}:
      {==}
    case Con{x, r}:
      {==}

def tee(-i: U32, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.tee(i, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.tee(i, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match st:
    case Nil{}:
      {==}
    case Con{x, r}:
      {==}

def block(t: Maybe<&2, Sx.Wasm.Functype>, -lp: Maybe<&2, List<&2, Sx.Wasm.Instr>>, -cs: List<&2, Sx.Wasm.Catch>, -body: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.block(t, lp, cs, body, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.block(t, lp, cs, body, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{x, y}}:
      {==}

def if(t: Maybe<&2, Sx.Wasm.Functype>, -then: List<&2, Sx.Wasm.Instr>, -else: List<&2, Sx.Wasm.Instr>, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.if(t, then, else, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.if(t, then, else, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match st:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Value.i32{c}, r}:
      block(t, None{}, Nil{}, Bool.pick(List<&2, Sx.Wasm.Instr>, U32.is_zero(c), else, then), k, lb, rn, r, ls, s, b)
    case Con{Sx.Wasm.Value.i64{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.f32{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.f64{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.v128{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.null{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.func{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.exn{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.extern{w}, r}:
      {==}

def br_if.if(z: Bool, +l: U32, -k: List<&2, Sx.Wasm.Instr>, +lb: List<&2, Ex.Wasm.Label>, -rn: Nat, +st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.br_if.if(z, l, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.br_if.if(z, l, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match z:
    case True{}:
      {==}
    case False{}:
      br(List.drop(&2, Ex.Wasm.Label, lb, U32.to_nat(l)), rn, st, ls, s, b)

def br_if(+l: U32, -k: List<&2, Sx.Wasm.Instr>, +lb: List<&2, Ex.Wasm.Label>, -rn: Nat, st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.br_if(l, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.br_if(l, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match st:
    case Nil{}:
      {==}
    case Con{Sx.Wasm.Value.i32{c}, +r}:
      br_if.if(U32.is_zero(c), l, k, lb, rn, r, ls, s, b)
    case Con{Sx.Wasm.Value.i64{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.f32{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.f64{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.v128{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.null{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.func{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.exn{w}, r}:
      {==}
    case Con{Sx.Wasm.Value.extern{w}, r}:
      {==}

def called(tl: Bool, -f: Ex.Wasm.Frame, -g: Ex.Wasm.Frame, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.called(tl, f, g, With(s, b)) == Step.with(Ex.Wasm.step.called(tl, f, g, s), b) : Ex.Wasm.Step}:
  match tl:
    case True{}:
      {==}
    case False{}:
      {==}

def invoke.of(t: Maybe<&2, Sx.Wasm.Functype>, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.invoke.of(t, vs, body, tl, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.invoke.of(t, vs, body, tl, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{x, y}}:
      -p = List.length(&2, Sx.Wasm.Valtype, x)
      called(tl, Ex.Wasm.Frame{body, Nil{}, List.length(&2, Sx.Wasm.Valtype, y), Nil{},
          List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, st, p)), Ex.Wasm.defaults(vs))},
        Ex.Wasm.Frame{k, lb, rn, List.drop(&2, Sx.Wasm.Value, st, p), ls}, s, b)

def invoke(+fx: Ex.Wasm.Fixed, f: Maybe<&2, Sx.Wasm.Func>, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.invoke(fx, f, tl, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.invoke(fx, f, tl, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match f:
    case None{}:
      {==}
    case Some{Sx.Wasm.Func{x, vs, body}}:
      invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), vs, body, tl, k, lb, rn, st, ls, s, b)

def checked.if(ok: Bool, t: Maybe<&2, Sx.Wasm.Functype>, -vs: List<&2, Sx.Wasm.Valtype>, -body: List<&2, Sx.Wasm.Instr>, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.checked.if(ok, With(s, b), s2 => Ex.Wasm.step.invoke.of(t, vs, body, tl, k, lb, rn, st, ls, s2)) == Step.with(Ex.Wasm.step.checked.if(ok, s, s2 => Ex.Wasm.step.invoke.of(t, vs, body, tl, k, lb, rn, st, ls, s2)), b) : Ex.Wasm.Step}:
  match ok:
    case True{}:
      invoke.of(t, vs, body, tl, k, lb, rn, st, ls, s, b)
    case False{}:
      {==}

def checked(+fx: Ex.Wasm.Fixed, f: Maybe<&2, Sx.Wasm.Func>, y: U32, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.checked(fx, f, y, tl, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.checked(fx, f, y, tl, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match f:
    case None{}:
      {==}
    case Some{Sx.Wasm.Func{+x, vs, body}}:
      checked.if(Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), x, y), Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), vs, body, tl, k, lb, rn, st, ls, s, b)

def indirect(+fx: Ex.Wasm.Fixed, m: Maybe<&2, Sx.Wasm.Value>, y: U32, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.indirect(fx, m, y, tl, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.indirect(fx, m, y, tl, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match m:
    case None{}:
      {==}
    case Some{Sx.Wasm.Value.i32{w}}:
      {==}
    case Some{Sx.Wasm.Value.i64{w}}:
      {==}
    case Some{Sx.Wasm.Value.f32{w}}:
      {==}
    case Some{Sx.Wasm.Value.f64{w}}:
      {==}
    case Some{Sx.Wasm.Value.v128{w}}:
      {==}
    case Some{Sx.Wasm.Value.null{w}}:
      {==}
    case Some{Sx.Wasm.Value.func{w}}:
      checked(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), w), y, tl, k, lb, rn, st, ls, s, b)
    case Some{Sx.Wasm.Value.exn{w}}:
      {==}
    case Some{Sx.Wasm.Value.extern{w}}:
      {==}

def call_indirect(+fx: Ex.Wasm.Fixed, +x: U32, y: U32, tl: Bool, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, st: List<&2, Sx.Wasm.Value>, -ls: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.call_indirect(fx, x, y, tl, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.call_indirect(fx, x, y, tl, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match st:
    case Nil{}:
      {==}
    case Con{+i, r}:
      match s:
        case Ex.Wasm.Store{+ts, +ms, +gs, +es, +ds, +xs, +ws, +bs}:
          indirect(fx, Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, ts, x), Ex.Wasm.addr(i)), y, tl, k, lb, rn, r, ls, Ex.Wasm.Store{ts, ms, gs, es, ds, xs, ws, bs}, b)

def plain(p: Ex.Wasm.Plain, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -ls: List<&2, Sx.Wasm.Value>, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.plain(Plain.with(p, b), k, lb, rn, ls) == Step.with(Ex.Wasm.step.plain(p, k, lb, rn, ls), b) : Ex.Wasm.Step}:
  match p:
    case Ex.Wasm.Plain.ok{st, s}:
      {==}
    case Ex.Wasm.Plain.trap{s}:
      {==}

def plain.eq(+p: Ex.Wasm.Plain, -q: Ex.Wasm.Plain, -k: List<&2, Sx.Wasm.Instr>, -lb: List<&2, Ex.Wasm.Label>, -rn: Nat, -ls: List<&2, Sx.Wasm.Value>, -b: List<&2, Bool>, e: {q == Plain.with(p, b) : Ex.Wasm.Plain}) ->
  {Ex.Wasm.step.plain(q, k, lb, rn, ls) == Step.with(Ex.Wasm.step.plain(p, k, lb, rn, ls), b) : Ex.Wasm.Step}:
  %Equal.sym(Ex.Wasm.Plain, q, Plain.with(p, b), e) : {Ex.Wasm.step.plain(_, k, lb, rn, ls) == Step.with(Ex.Wasm.step.plain(p, k, lb, rn, ls), b) : Ex.Wasm.Step}
  plain(p, k, lb, rn, ls, b)

def instr(+fx: Ex.Wasm.Fixed, x: Sx.Wasm.Instr, +k: List<&2, Sx.Wasm.Instr>, +lb: List<&2, Ex.Wasm.Label>, +rn: Nat, +st: List<&2, Sx.Wasm.Value>, +ls: List<&2, Sx.Wasm.Value>, h: {Bl.How.of(x, st) == Bl.How.plain{} : Bl.How}, +s: Ex.Wasm.Store, -b: List<&2, Bool>) ->
  {Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, x, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}:
  match x:
    case Sx.Wasm.Instr.const{v}:
      {==}
    case Sx.Wasm.Instr.unop{t, +o}:
      plain.eq(Ex.Wasm.exec.unop(o, st, s), Ex.Wasm.exec.unop(o, st, With(s, b)), k, lb, rn, ls, b, unop(o, st, h, s, b))
    case Sx.Wasm.Instr.binop{t, +o}:
      plain.eq(Ex.Wasm.exec.binop(o, st, s), Ex.Wasm.exec.binop(o, st, With(s, b)), k, lb, rn, ls, b, binop(o, st, h, s, b))
    case Sx.Wasm.Instr.eqz{t}:
      plain.eq(Ex.Wasm.exec.eqz(st, s), Ex.Wasm.exec.eqz(st, With(s, b)), k, lb, rn, ls, b, eqz(st, s, b))
    case Sx.Wasm.Instr.relop{t, +o}:
      plain.eq(Ex.Wasm.exec.relop(o, st, s), Ex.Wasm.exec.relop(o, st, With(s, b)), k, lb, rn, ls, b, relop(o, st, s, b))
    case Sx.Wasm.Instr.cvtop{+t, +o, u}:
      plain.eq(Ex.Wasm.exec.cvtop(t, o, st, s), Ex.Wasm.exec.cvtop(t, o, st, With(s, b)), k, lb, rn, ls, b, cvtop(t, o, st, h, s, b))
    case Sx.Wasm.Instr.nop{}:
      {==}
    case Sx.Wasm.Instr.unreachable{}:
      {==}
    case Sx.Wasm.Instr.drop{}:
      plain.eq(Ex.Wasm.exec.drop(st, s), Ex.Wasm.exec.drop(st, With(s, b)), k, lb, rn, ls, b, drop(st, s, b))
    case Sx.Wasm.Instr.select{t}:
      plain.eq(Ex.Wasm.exec.select(st, s), Ex.Wasm.exec.select(st, With(s, b)), k, lb, rn, ls, b, select(st, s, b))
    case Sx.Wasm.Instr.local_get{i}:
      {==}
    case Sx.Wasm.Instr.local_set{i}:
      set(i, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.local_tee{i}:
      tee(i, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.global_get{+i}:
      plain.eq(Ex.Wasm.exec.global_get(i, st, s), Ex.Wasm.exec.global_get(i, st, With(s, b)), k, lb, rn, ls, b, global_get(i, st, s, b))
    case Sx.Wasm.Instr.global_set{+i}:
      plain.eq(Ex.Wasm.exec.global_set(i, st, s), Ex.Wasm.exec.global_set(i, st, With(s, b)), k, lb, rn, ls, b, global_set(i, st, s, b))
    case Sx.Wasm.Instr.load{+t, +pack, +ma}:
      plain.eq(Ex.Wasm.exec.load(t, pack, ma, st, s), Ex.Wasm.exec.load(t, pack, ma, st, With(s, b)), k, lb, rn, ls, b, load(t, pack, ma, st, s, b))
    case Sx.Wasm.Instr.store{t, +bits, +ma}:
      plain.eq(Ex.Wasm.exec.store(bits, ma, st, s), Ex.Wasm.exec.store(bits, ma, st, With(s, b)), k, lb, rn, ls, b, store(bits, ma, st, s, b))
    case Sx.Wasm.Instr.memory_grow{+m}:
      plain.eq(Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), m, st, s), Ex.Wasm.exec.memory_grow(Ex.Wasm.Fixed.pages(fx), m, st, With(s, b)), k, lb, rn, ls, b, memory_grow(Ex.Wasm.Fixed.pages(fx), m, st, s, b))
    case Sx.Wasm.Instr.block{bt, body}:
      block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), None{}, Nil{}, body, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.loop{bt, body}:
      block(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), Some{body}, Nil{}, body, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.if{bt, then, else}:
      if(Ex.Wasm.blocktype(Ex.Wasm.Fixed.types(fx), bt), then, else, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.br{l}:
      br(List.drop(&2, Ex.Wasm.Label, lb, U32.to_nat(l)), rn, st, ls, s, b)
    case Sx.Wasm.Instr.return{}:
      br(Nil{}, rn, st, ls, s, b)
    case Sx.Wasm.Instr.call{f}:
      invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), False{}, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.return_call{f}:
      invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), f), True{}, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.call_indirect{+t, y}:
      call_indirect(fx, t, y, False{}, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.return_call_indirect{+t, y}:
      call_indirect(fx, t, y, True{}, k, lb, rn, st, ls, s, b)
    case Sx.Wasm.Instr.vec{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vec{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vec{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.ref_null{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_null{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_null{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.ref_is_null{}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_is_null{}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_is_null{}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.ref_as_non_null{}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_as_non_null{}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_as_non_null{}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.ref_func{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_func{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.ref_func{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_get{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_get{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_get{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_set{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_set{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_set{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_size{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_size{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_size{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_grow{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_grow{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_grow{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_fill{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_fill{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_fill{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_copy{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_copy{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_copy{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.table_init{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_init{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.table_init{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.elem_drop{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.elem_drop{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.elem_drop{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.vload{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vload{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vload{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.vload_lane{x0, x1, x2}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vload_lane{x0, x1, x2}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vload_lane{x0, x1, x2}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.vstore{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vstore{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vstore{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.vstore_lane{x0, x1, x2}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vstore_lane{x0, x1, x2}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.vstore_lane{x0, x1, x2}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.memory_size{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_size{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_size{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.memory_fill{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_fill{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_fill{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.memory_copy{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_copy{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_copy{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.memory_init{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_init{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.memory_init{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.data_drop{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.data_drop{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.data_drop{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.try_table{x0, x1, x2}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.try_table{x0, x1, x2}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.try_table{x0, x1, x2}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.br_if{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_if{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_if{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.br_table{x0, x1}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_table{x0, x1}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_table{x0, x1}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.br_on_null{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_null{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_null{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.br_on_non_null{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_non_null{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.br_on_non_null{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.call_ref{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.call_ref{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.call_ref{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.return_call_ref{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.return_call_ref{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.return_call_ref{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.throw{x0}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw{x0}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw{x0}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
    case Sx.Wasm.Instr.throw_ref{}:
      dead({Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw_ref{}, k, lb, rn, st, ls, With(s, b)) == Step.with(Ex.Wasm.step.instr(fx, Sx.Wasm.Instr.throw_ref{}, k, lb, rn, st, ls, s), b) : Ex.Wasm.Step}, Bl.How.other{}, h, {==})
