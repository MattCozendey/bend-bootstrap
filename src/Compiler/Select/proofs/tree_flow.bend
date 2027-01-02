# selection: what Flow finds in an array
# ======================================
#
# A value is an array of one element, one of two halves, or neither, and then nothing is found
# in it. The array of a tree of elements has each of them.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_num.bend as An2
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_val.bend as Sv
import ./sim_open.bend as So
import ./walk_val.bend as W
import ./tree_num.bend as Tn
import ./terms.bend as Te

# Kinds
# -----

# whether v is the constructor k with m fields
def Is(+v: Fl.Val, +k: List<&2, Word(8n)>, +m: Nat) -> Bool:
  Sv.is.label(v, k) && Nat.is_eq(m, Sv.View.count(Fl.Val.view(v)))

def One(+v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, e => {v == W.Leaf(e) : Fl.Val})

def Two(+v: Fl.Val) -> Data:
  Hp.Ex(Fl.Val, a => Hp.Ex(Fl.Val, b => {v == W.Node(a, b) : Fl.Val}))

def ctor.eq(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +vs: Fl.Val, +us: Fl.Val, e: {k == j : List<&2, Word(8n)>}, f: {vs == us : Fl.Val}) -> {Fl.Val.ctor{k, vs} == Fl.Val.ctor{j, us} : Fl.Val}:
  %f : {Fl.Val.ctor{k, vs} == Fl.Val.ctor{j, _} : Fl.Val}
  %e : {Fl.Val.ctor{k, vs} == Fl.Val.ctor{_, vs} : Fl.Val}
  {==}

def fields.good(+k: List<&2, Word(8n)>, +vs: Fl.Val, good: K.Yes(Re.Val.is_good(Fl.Val.ctor{k, vs}, Re.Place.value{}))) -> K.Yes(Re.is_good.fields(vs)):
  K.and.r(Te.is_lt.of2(vs), Re.is_good.fields(vs), good)

def count.eq(+m: Nat, +n: Nat, h: K.Yes(Nat.is_eq(m, n))) -> {n == m : Nat}:
  Equal.sym(Nat, m, n, K.eq.nat(m, n, h))

def one.of(v: Fl.Val, +good: K.Yes(Re.is_good.value(v)), +h: K.Yes(Is(v, Sl.Name.leaf(), 1n))) -> One(v):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      {\{Tuple: +u => e => (u, ctor.eq(k, Sl.Name.leaf(), vs, Fl.Val.con{u, Fl.Val.nil{}}, Np.name.eq(k, Sl.Name.leaf(), K.and.l(Te.is_eq.leaf(k), Nat.is_eq(1n, Fl.Val.length(vs)), h)), e)); \{}} : @f2: Hp.Ex(Fl.Val, u2 => {vs == Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}) -> One(Fl.Val.ctor{k, vs})}(So.one.field(vs, fields.good(k, vs, good), count.eq(1n, Fl.Val.length(vs), K.and.r(Te.is_eq.leaf(k), Nat.is_eq(1n, Fl.Val.length(vs)), h))))
    case Fl.Val.lab{_}:
      K.ff(One(v), h)
    case Fl.Val.rfl{}:
      K.ff(One(v), h)
    case Fl.Val.opq{}:
      K.ff(One(v), h)
    case Fl.Val.tup{_, _, _}:
      K.ff(One(v), h)
    case Fl.Val.nat{0n}:
      K.ff(One(v), h)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(One(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{_}}:
      K.ff(One(v), h)
    case Fl.Val.word{0n, _}:
      K.ff(One(v), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(One(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{_}:
      K.ff(One(v), h)
    case Fl.Val.fun{_, _}:
      K.ff(One(v), h)
    case Fl.Val.exp{_, _}:
      K.ff(One(v), h)
    case Fl.Val.nil{}:
      K.ff(One(v), h)
    case Fl.Val.con{_, _}:
      K.ff(One(v), h)

def two.of(v: Fl.Val, +good: K.Yes(Re.is_good.value(v)), +h: K.Yes(Is(v, Sl.Name.node(), 2n))) -> Two(v):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      {\{Tuple: +u => \{Tuple: +w => e => (u, (w, ctor.eq(k, Sl.Name.node(), vs, Te.con.con(u, w), Np.name.eq(k, Sl.Name.node(), K.and.l(Sd.Name.is_eq(k, Sl.Name.node()), Nat.is_eq(2n, Fl.Val.length(vs)), h)), e))); \{}}; \{}} : @f2: Hp.Ex(Fl.Val, u2 => Hp.Ex(Fl.Val, w2 => {vs == Te.con.con(u2, w2) : Fl.Val})) -> Two(Fl.Val.ctor{k, vs})}(So.two.fields(vs, fields.good(k, vs, good), count.eq(2n, Fl.Val.length(vs), K.and.r(Sd.Name.is_eq(k, Sl.Name.node()), Nat.is_eq(2n, Fl.Val.length(vs)), h))))
    case Fl.Val.lab{_}:
      K.ff(Two(v), h)
    case Fl.Val.rfl{}:
      K.ff(Two(v), h)
    case Fl.Val.opq{}:
      K.ff(Two(v), h)
    case Fl.Val.tup{_, _, _}:
      K.ff(Two(v), h)
    case Fl.Val.nat{0n}:
      K.ff(Two(v), h)
    case Fl.Val.nat{1n+(+n1)}:
      K.ff(Two(Fl.Val.nat{1n+n1}), h)
    case Fl.Val.u32{U32{_}}:
      K.ff(Two(v), h)
    case Fl.Val.word{0n, _}:
      K.ff(Two(v), h)
    case Fl.Val.word{1n+(+n1), WCon{+c1, +w1}}:
      K.ff(Two(Fl.Val.word{1n+n1, WCon{c1, w1}}), h)
    case Fl.Val.odd{_}:
      K.ff(Two(v), h)
    case Fl.Val.fun{_, _}:
      K.ff(Two(v), h)
    case Fl.Val.exp{_, _}:
      K.ff(Two(v), h)
    case Fl.Val.nil{}:
      K.ff(Two(v), h)
    case Fl.Val.con{_, _}:
      K.ff(Two(v), h)

# Nothing is found
# ----------------

def when.none(b: Bool) -> {Fl.Val.when(b, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.none(b: Bool) -> {Fl.Pick.val(b, None{}, None{}) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def none.depth.ctor(vs: Fl.Val, +k: List<&2, Word(8n)>, no1: K.No(Is(Fl.Val.ctor{k, vs}, Sl.Name.leaf(), 1n)), no2: K.No(Is(Fl.Val.ctor{k, vs}, Sl.Name.node(), 2n))) -> {Fl.Val.depth(Fl.Val.ctor{k, vs}) == None{} : Maybe<&2, Nat>}:
  match vs:
    case Fl.Val.con{+e, +r}:
      match r:
        case Fl.Val.nil{}:
          %Equal.sym(Bool, Te.is_eq.leaf(k), False{}, K.and.t2(Te.is_eq.leaf(k), no1)) : {Fl.Depth.leaf(_) == None{} : Maybe<&2, Nat>}
          {==}
        case Fl.Val.con{+e2, +r2}:
          match r2:
            case Fl.Val.nil{}:
              %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, K.and.t2(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Depth.node(_, Fl.Val.depth(e)) == None{} : Maybe<&2, Nat>}
              {==}
            case Fl.Val.ctor{_, _}:
              {==}
            case Fl.Val.lab{_}:
              {==}
            case Fl.Val.rfl{}:
              {==}
            case Fl.Val.opq{}:
              {==}
            case Fl.Val.tup{_, _, _}:
              {==}
            case Fl.Val.nat{_}:
              {==}
            case Fl.Val.u32{_}:
              {==}
            case Fl.Val.word{_, _}:
              {==}
            case Fl.Val.odd{_}:
              {==}
            case Fl.Val.fun{_, _}:
              {==}
            case Fl.Val.exp{_, _}:
              {==}
            case Fl.Val.con{_, _}:
              {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def none.depth(v: Fl.Val, no1: K.No(Is(v, Sl.Name.leaf(), 1n)), no2: K.No(Is(v, Sl.Name.node(), 2n))) -> {Fl.Val.depth(v) == None{} : Maybe<&2, Nat>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      none.depth.ctor(vs, k, no1, no2)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def none.look(v: Fl.Val, +n: Nat, +i: Nat, no1: K.No(Is(v, Sl.Name.leaf(), 1n)), no2: K.No(Is(v, Sl.Name.node(), 2n))) -> {Fl.Val.look(v, n, i) == None{} : Maybe<&2, Fl.Val>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      match vs:
        case Fl.Val.con{+e, +r}:
          match r:
            case Fl.Val.nil{}:
              %Equal.sym(Bool, Te.is_eq.leaf(k), False{}, K.and.t2(Te.is_eq.leaf(k), no1)) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) == None{} : Maybe<&2, Fl.Val>}
              {==}
            case Fl.Val.con{+e2, +r2}:
              match r2:
                case Fl.Val.nil{}:
                  %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, K.and.t2(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(e, Nt.Nat.half(n), i), Fl.Val.look(e2, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))))) == None{} : Maybe<&2, Fl.Val>}
                  {==}
                case Fl.Val.ctor{_, _}:
                  {==}
                case Fl.Val.lab{_}:
                  {==}
                case Fl.Val.rfl{}:
                  {==}
                case Fl.Val.opq{}:
                  {==}
                case Fl.Val.tup{_, _, _}:
                  {==}
                case Fl.Val.nat{_}:
                  {==}
                case Fl.Val.u32{_}:
                  {==}
                case Fl.Val.word{_, _}:
                  {==}
                case Fl.Val.odd{_}:
                  {==}
                case Fl.Val.fun{_, _}:
                  {==}
                case Fl.Val.exp{_, _}:
                  {==}
                case Fl.Val.con{_, _}:
                  {==}
            case Fl.Val.ctor{_, _}:
              {==}
            case Fl.Val.lab{_}:
              {==}
            case Fl.Val.rfl{}:
              {==}
            case Fl.Val.opq{}:
              {==}
            case Fl.Val.tup{_, _, _}:
              {==}
            case Fl.Val.nat{_}:
              {==}
            case Fl.Val.u32{_}:
              {==}
            case Fl.Val.word{_, _}:
              {==}
            case Fl.Val.odd{_}:
              {==}
            case Fl.Val.fun{_, _}:
              {==}
            case Fl.Val.exp{_, _}:
              {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def none.write(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, no1: K.No(Is(v, Sl.Name.leaf(), 1n)), no2: K.No(Is(v, Sl.Name.node(), 2n))) -> {Fl.Val.write(v, n, i, x) == None{} : Maybe<&2, Fl.Val>}:
  match v:
    case Fl.Val.ctor{+k, +vs}:
      match vs:
        case Fl.Val.con{+e, +r}:
          match r:
            case Fl.Val.nil{}:
              %Equal.sym(Bool, Te.is_eq.leaf(k), False{}, K.and.t2(Te.is_eq.leaf(k), no1)) : {Fl.Val.when(_ && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{W.Leaf(x)}) == None{} : Maybe<&2, Fl.Val>}
              {==}
            case Fl.Val.con{+e2, +r2}:
              match r2:
                case Fl.Val.nil{}:
                  %Equal.sym(Bool, Sd.Name.is_eq(k, Sl.Name.node()), False{}, K.and.t2(Sd.Name.is_eq(k, Sl.Name.node()), no2)) : {Fl.Val.when(_ && Fl.Half.is(n, Nt.Nat.half(n)), Te.val.half(i, n, e2, e, x)) == None{} : Maybe<&2, Fl.Val>}
                  {==}
                case Fl.Val.ctor{_, _}:
                  {==}
                case Fl.Val.lab{_}:
                  {==}
                case Fl.Val.rfl{}:
                  {==}
                case Fl.Val.opq{}:
                  {==}
                case Fl.Val.tup{_, _, _}:
                  {==}
                case Fl.Val.nat{_}:
                  {==}
                case Fl.Val.u32{_}:
                  {==}
                case Fl.Val.word{_, _}:
                  {==}
                case Fl.Val.odd{_}:
                  {==}
                case Fl.Val.fun{_, _}:
                  {==}
                case Fl.Val.exp{_, _}:
                  {==}
                case Fl.Val.con{_, _}:
                  {==}
            case Fl.Val.ctor{_, _}:
              {==}
            case Fl.Val.lab{_}:
              {==}
            case Fl.Val.rfl{}:
              {==}
            case Fl.Val.opq{}:
              {==}
            case Fl.Val.tup{_, _, _}:
              {==}
            case Fl.Val.nat{_}:
              {==}
            case Fl.Val.u32{_}:
              {==}
            case Fl.Val.word{_, _}:
              {==}
            case Fl.Val.odd{_}:
              {==}
            case Fl.Val.fun{_, _}:
              {==}
            case Fl.Val.exp{_, _}:
              {==}
        case Fl.Val.ctor{_, _}:
          {==}
        case Fl.Val.lab{_}:
          {==}
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.tup{_, _, _}:
          {==}
        case Fl.Val.nat{_}:
          {==}
        case Fl.Val.u32{_}:
          {==}
        case Fl.Val.word{_, _}:
          {==}
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
