# Link: the functions of an object
# ================================
#
# The object of some functions has for each of them its type and the bytes of its code,
# with any numbers (adds.all).

import Base
import ../../shared/leb.bend as Lb
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/parts.bend as P
import ../../shared/proofs/func.bend as F
import ../../Module/proof.bend as Mp
import ./nums.bend as Nu
import ./low.bend as Lo
import ./toks.bend as Tk
import ./out.bend as Ot
import ./named.bend as Nd
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

def Bs() -> Data:
  List<&2, Word(8n)>

# One function
# ------------

def toks.locals(ls: Maybe<&2, U32>, ts: List<&2, Tk.Tok>) -> List<&2, Tk.Tok>:
  match ls:
    case None{}:
      Tk.B(0, ts)
    case Some{x}:
      Tk.B(1, Con{Tk.Tok.uleb{x}, Tk.B(126, ts)})

def toks.fn(b: Em.Body) -> List<&2, Tk.Tok>:
  match b:
    case Em.Body{_, ls, xs}:
      toks.locals(ls, Tk.toks(xs, Tk.B(11, Nil{})))

# an object with the tables t gets its parts from here on
def Start(t: Ob.Tables) -> Ob.Out:
  Ob.Out{0n, 0, Nil{}, 0n, t}

def Body.out(b: Em.Body, o: Ob.Out) -> Ob.Out:
  match b:
    case Em.Body{_, ls, xs}:
      Ob.Out.byte(11, Ob.Out.code(xs, Ob.Out.locals(ls, o)))

def out.fn(b: Em.Body, +o: Ob.Out) -> {Tk.Toks.out(toks.fn(b), o) == Body.out(b, o) : Ob.Out}:
  match b:
    case Em.Body{_, +ls, +xs}:
      +ts = Tk.toks(xs, Tk.B(11, Nil{}))
      +o1 = Ob.Out.locals(ls, o)
      Equal.trans(Ob.Out, Tk.Toks.out(toks.locals(ls, ts), o), Tk.Toks.out(ts, o1), Ob.Out.byte(11, Ob.Out.code(xs, o1)), By.maybe(U32, ls, ls2 => {Tk.Toks.out(toks.locals(ls2, ts), o) == Tk.Toks.out(ts, Ob.Out.locals(ls2, o)) : Ob.Out}, {==}, _ => {==}), Tk.out(xs, Tk.B(11, Nil{}), o1))

# Objects
# -------

def Obj.bs(o: Ob.Obj) -> List<&2, Ob.Body>:
  match o:
    case Ob.Obj{_, _, bs, _}:
      bs

def Obj.tabs(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

def Fwd(-a: Ob.Obj, -b: Ob.Obj) -> Data:
  K.P2(Nd.Owns(Obj.tabs(b)), Nd.Subs(Obj.tabs(a), Obj.tabs(b)))

def add.fwd(+b: Em.Body, o: Ob.Obj, w: Nd.Owns(Obj.tabs(o))) -> Fwd(o, Ob.Obj.add(b, o)):
  match b o:
    case Em.Body{+ty, +ls, +xs} Ob.Obj{+n, +m, +bs, +t}:
      {\{Ob.Out: _ => _ => _ => _ => _ => h2 => h2; \{}} : @o2: Ob.Out -> @h2: Nd.Fwd(Start(t), o2) -> Fwd(Ob.Obj{n, m, bs, t}, Ob.Obj.with(o2, ty, n, m, bs))}(Body.out(b, Start(t)), (%out.fn(b, Start(t)) : Nd.Fwd(Start(t), _); Nd.toks.fwd(toks.fn(b), Start(t), w)))

# One function in an object
# -------------------------

def Body.t(b: Ob.Body) -> U32:
  match b:
    case Ob.Body{t, _, _}:
      t

def Body.size(b: Ob.Body) -> Nat:
  match b:
    case Ob.Body{_, m, _}:
      m

def Body.ps(b: Ob.Body) -> List<&2, Ob.Part>:
  match b:
    case Ob.Body{_, _, ps}:
      ps

# b is the function f, in an object with the tables t, for the numbers n: it has its
# type, the size of its code and its code
def One(-b: Ob.Body, -f: Em.Body, -n: Nu.Nums, -t: Ob.Tables) -> Data:
  K.P2({Body.t(b) == F.Fn.type(Lo.Low.fn(f, n)) : U32}, K.P2({Body.size(b) == F.len(F.Fn.body(Lo.Low.fn(f, n), Nil{})) : Nat}, {Ob.Parts.bytes(Body.ps(b), Nu.Rows(n, t), Nil{}) == F.Fn.body(Lo.Low.fn(f, n), Nil{}) : Bs()}))

# the functions bs are the functions fs
def All(bs: List<&2, Ob.Body>, fs: List<&2, Em.Body>, +n: Nu.Nums, +t: Ob.Tables) -> Data:
  match bs fs:
    case Nil{} Nil{}:
      Unit
    case Con{b, rest} Con{f, more}:
      K.P2(One(b, f, n, t), All(rest, more, n, t))
    case _ _:
      {True{} == False{} : Bool}

# the bytes of the parts acc, put back in front of xs (Parts.back), come before those of xs
def back.split(acc: List<&2, Ob.Part>, +xs: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Ob.Parts.back(acc, xs), t, r) == Ob.Parts.bytes(xs, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)) : Bs()}:
  match acc:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +q = Ob.Parts.bytes(Ob.Parts.back(rest, Nil{}), t, r)
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, xs}), t, r), Ob.Parts.bytes(Con{x, xs}, t, q), Ob.Parts.bytes(xs, t, Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, Nil{}}), t, r)),
        back.split(rest, Con{x, xs}, t, r),
        Equal.trans(Bs(), Ob.Parts.bytes(Con{x, xs}, t, q), Ob.Parts.bytes(xs, t, Nd.Part.bytes(x, t, q)), Ob.Parts.bytes(xs, t, Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, Nil{}}), t, r)),
          Nd.link.con(x, xs, t, q),
          Equal.cong(Bs(), Bs(), y => Ob.Parts.bytes(xs, t, y), Nd.Part.bytes(x, t, q), Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, Nil{}}), t, r),
            Equal.sym(Bs(), Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, Nil{}}), t, r), Nd.Part.bytes(x, t, q),
              Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.back(rest, Con{x, Nil{}}), t, r), Ob.Parts.bytes(Con{x, Nil{}}, t, q), Nd.Part.bytes(x, t, q),
                back.split(rest, Con{x, Nil{}}, t, r), Nd.link.con(x, Nil{}, t, q))))))

# FACT: what Parts.eight takes from ps and puts in front of acc gives the bytes that ps after acc gives
def eight.bytes(ps: List<&2, Ob.Part>, +acc: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(Ob.Parts.eight(ps, acc)), Ob.Pack.ps(Ob.Parts.eight(ps, acc))), t, r) == Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{_}, _}:
      {==}
    case Con{Ob.Part.two{_}, _}:
      {==}
    case Con{Ob.Part.three{_}, _}:
      {==}
    case Con{Ob.Part.fn{_, _, _}, _}:
      {==}
    case Con{Ob.Part.fn_low{_, _, _}, _}:
      {==}
    case Con{Ob.Part.kind{_}, _}:
      {==}
    case Con{Ob.Part.kind_low{_}, _}:
      {==}
    case Con{Ob.Part.ctor{_, _, _}, _}:
      {==}
    case Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}:
      {==}
    case Con{Ob.Part.half{_, _, _, _}, _}:
      {==}
    case Con{Ob.Part.pair{_, _}, _}:
      {==}
    case Con{Ob.Part.four{_}, Nil{}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}}}}}:
      {==}
    case Con{Ob.Part.four{+w0}, Con{Ob.Part.four{+w1}, Con{Ob.Part.four{+w2}, Con{Ob.Part.four{+w3}, Con{Ob.Part.four{+w4}, Con{Ob.Part.four{+w5}, Con{Ob.Part.four{+w6}, Con{Ob.Part.four{+w7}, +rest}}}}}}}}:
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, Con{Ob.Part.eight{w0, w1, w2, w3, w4, w5, w6, w7}, rest}), t, r), Ob.Parts.bytes(Con{Ob.Part.eight{w0, w1, w2, w3, w4, w5, w6, w7}, rest}, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        back.split(acc, Con{Ob.Part.eight{w0, w1, w2, w3, w4, w5, w6, w7}, rest}, t, r), Equal.sym(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r), Ob.Parts.bytes(ps, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), back.split(acc, ps, t, r)))

def half.bytes(ps: List<&2, Ob.Part>, +acc: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(Ob.Parts.half(ps, acc)), Ob.Pack.ps(Ob.Parts.half(ps, acc))), t, r) == Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{_}, _}:
      {==}
    case Con{Ob.Part.two{_}, _}:
      {==}
    case Con{Ob.Part.three{_}, _}:
      {==}
    case Con{Ob.Part.fn{_, _, _}, _}:
      {==}
    case Con{Ob.Part.fn_low{_, _, _}, _}:
      {==}
    case Con{Ob.Part.kind{_}, _}:
      {==}
    case Con{Ob.Part.kind_low{_}, _}:
      {==}
    case Con{Ob.Part.ctor{_, _, _}, _}:
      {==}
    case Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}:
      {==}
    case Con{Ob.Part.half{_, _, _, _}, _}:
      {==}
    case Con{Ob.Part.pair{_, _}, _}:
      {==}
    case Con{Ob.Part.four{_}, Nil{}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Nil{}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}}}:
      {==}
    case Con{Ob.Part.four{+w0}, Con{Ob.Part.four{+w1}, Con{Ob.Part.four{+w2}, Con{Ob.Part.four{+w3}, +rest}}}}:
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, Con{Ob.Part.half{w0, w1, w2, w3}, rest}), t, r), Ob.Parts.bytes(Con{Ob.Part.half{w0, w1, w2, w3}, rest}, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        back.split(acc, Con{Ob.Part.half{w0, w1, w2, w3}, rest}, t, r), Equal.sym(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r), Ob.Parts.bytes(ps, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), back.split(acc, ps, t, r)))

def pair.bytes(ps: List<&2, Ob.Part>, +acc: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) ->
  {Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(Ob.Parts.pair(ps, acc)), Ob.Pack.ps(Ob.Parts.pair(ps, acc))), t, r) == Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{_}, _}:
      {==}
    case Con{Ob.Part.two{_}, _}:
      {==}
    case Con{Ob.Part.three{_}, _}:
      {==}
    case Con{Ob.Part.fn{_, _, _}, _}:
      {==}
    case Con{Ob.Part.fn_low{_, _, _}, _}:
      {==}
    case Con{Ob.Part.kind{_}, _}:
      {==}
    case Con{Ob.Part.kind_low{_}, _}:
      {==}
    case Con{Ob.Part.ctor{_, _, _}, _}:
      {==}
    case Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}:
      {==}
    case Con{Ob.Part.half{_, _, _, _}, _}:
      {==}
    case Con{Ob.Part.pair{_, _}, _}:
      {==}
    case Con{Ob.Part.four{_}, Nil{}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.byte{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.two{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.three{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.fn_low{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.kind_low{_}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.ctor{_, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.eight{_, _, _, _, _, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.half{_, _, _, _}, _}}:
      {==}
    case Con{Ob.Part.four{_}, Con{Ob.Part.pair{_, _}, _}}:
      {==}
    case Con{Ob.Part.four{+w0}, Con{Ob.Part.four{+w1}, +rest}}:
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, Con{Ob.Part.pair{w0, w1}, rest}), t, r), Ob.Parts.bytes(Con{Ob.Part.pair{w0, w1}, rest}, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        back.split(acc, Con{Ob.Part.pair{w0, w1}, rest}, t, r), Equal.sym(Bs(), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r), Ob.Parts.bytes(ps, t, Ob.Parts.bytes(Ob.Parts.back(acc, Nil{}), t, r)), back.split(acc, ps, t, r)))

# FACT: the packing loop gives the bytes of the parts left after those packed
def go.bytes(n: Nat, s: Ob.Shape, +ps: List<&2, Ob.Part>, +acc: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) -> {Ob.Parts.bytes(Ob.Parts.pack.go(n, s, ps, acc), t, r) == Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r) : Bs()}:
  match n s:
    case 1n+m Ob.Shape.eight{}:
      +k = Ob.Parts.eight(ps, acc)
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.pack.go(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(k), Ob.Pack.ps(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        go.bytes(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k), t, r), eight.bytes(ps, acc, t, r))
    case 1n+m Ob.Shape.half{}:
      +k = Ob.Parts.half(ps, acc)
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.pack.go(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(k), Ob.Pack.ps(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        go.bytes(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k), t, r), half.bytes(ps, acc, t, r))
    case 1n+m Ob.Shape.pair{}:
      +k = Ob.Parts.pair(ps, acc)
      Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.pack.go(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(Ob.Pack.r(k), Ob.Pack.ps(k)), t, r), Ob.Parts.bytes(Ob.Parts.back(acc, ps), t, r),
        go.bytes(m, Ob.Parts.shape(Ob.Pack.ps(k)), Ob.Pack.ps(k), Ob.Pack.r(k), t, r), pair.bytes(ps, acc, t, r))
    case 1n+m Ob.Shape.one{}:
      match ps:
        case Con{+p, +rest}:
          go.bytes(m, Ob.Parts.shape(rest), rest, Con{p, acc}, t, r)
        case Nil{}:
          {==}
    case 0n _:
      {==}

def with.tabs(o: Ob.Out, -ty: U32, -k: Nat, -z: Nat, -bs: List<&2, Ob.Body>) -> {Obj.tabs(Ob.Obj.with(o, ty, k, z, bs)) == Ot.tabs(o) : Ob.Tables}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

# Lists of functions
# ------------------

# o with the functions fs
def adds(fs: List<&2, Em.Body>, o: Ob.Obj) -> Ob.Obj:
  match fs:
    case Nil{}:
      o
    case Con{f, rest}:
      adds(rest, Ob.Obj.add(f, o))

def fwd.own(-a: Ob.Obj, -b: Ob.Obj, p: Fwd(a, b)) -> Nd.Owns(Obj.tabs(b)):
  (w, _) = p
  w

def adds.fwd(fs: List<&2, Em.Body>, +o: Ob.Obj, +w: Nd.Owns(Obj.tabs(o))) -> Fwd(o, adds(fs, o)):
  match fs:
    case Nil{}:
      (w, Nd.subs.refl(Obj.tabs(o)))
    case Con{+f, +rest}:
      +o1 = Ob.Obj.add(f, o)
      {\{Tuple: _ => s => \{Tuple: w2 => r => (w2, Nd.subs.trans(Obj.tabs(o), Obj.tabs(o1), Obj.tabs(adds(rest, o1)), s, r)); \{}}; \{}} : @p2: Fwd(o, o1) -> @q2: Fwd(o1, adds(rest, o1)) -> Fwd(o, adds(rest, o1))}(add.fwd(f, o, w), adds.fwd(rest, o1, fwd.own(o, o1, add.fwd(f, o, w))))

def adds.all(fs: List<&2, Em.Body>, +o: Ob.Obj, +gs: List<&2, Em.Body>, +n: Nu.Nums, +tf: Ob.Tables, +w: Nd.Owns(Obj.tabs(o)), +h: Nd.Owns(tf), +g: Nd.Subs(Obj.tabs(adds(fs, o)), tf), a: All(Obj.bs(o), gs, n, tf)) ->
  All(Obj.bs(adds(fs, o)), K.rev(Em.Body, fs, gs), n, tf):
  match fs:
    case Nil{}:
      a
    case Con{+f, +rest}:
      +o1 = Ob.Obj.add(f, o)
      +w1 = fwd.own(o, o1, add.fwd(f, o, w))
      adds.all(rest, o1, Con{f, gs}, n, tf, w1, h, g, {\{Em.Body: +ty => +ls => +xs => \{Ob.Obj: +k => +z => +bs => +t => +w3 => g2 => a2 => (+b0 = {Em.Body{ty, ls, xs} : Em.Body}; +o12 = Body.out(b0, Start(t)); +g1 = {(%with.tabs(o12, ty, k, z, bs) : Nd.Subs(_, tf); g2 : Nd.Subs(Ot.tabs(o12), tf)) : Nd.Subs(Ot.tabs(o12), tf)}; {\{Ob.Out: +i => +w2 => +ps => +m => _ => \{Tuple: e2 => z0 => (({==}, (Equal.trans(Nat, m, Nat.add(m, 0n), F.len(F.Fn.body(Lo.Low.fn(Em.Body{ty, ls, xs}, n), Nil{})), Equal.sym(Nat, Nat.add(m, 0n), m, K.add.zero(m)), z0), Equal.trans(Bs(), Ob.Parts.bytes(Ob.Parts.pack(m, Ob.Wait.parts(i, w2, ps)), Nu.Rows(n, tf), Nil{}), Ob.Parts.bytes(Ob.Wait.parts(i, w2, ps), Nu.Rows(n, tf), Nil{}), Ot.Bytes(Start(t), n, tf, F.Fn.body(Lo.Low.fn(Em.Body{ty, ls, xs}, n), Nil{})), go.bytes(1n+m, Ob.Parts.shape(Ob.Wait.parts(i, w2, ps)), Ob.Wait.parts(i, w2, ps), Nil{}, Nu.Rows(n, tf), Nil{}), e2))), a2); \{}}; \{}} : @o2: Ob.Out -> @h2: Nd.Bck(Start(t), o2, n, tf, Nil{}, F.Fn.body(Lo.Low.fn(Em.Body{ty, ls, xs}, n), Nil{})) -> All(Obj.bs(Ob.Obj.with(o2, ty, k, z, bs)), Con{Em.Body{ty, ls, xs}, gs}, n, tf)}(o12, (+e = out.fn(b0, Start(t)); %{\{Em.Body: _ => +ls3 => +xs2 => (+ts = Tk.toks(xs2, Tk.B(11, Nil{})); +c = C.As.bytes(Lo.Low.code(xs2, n), U321.Put(11, Nil{})); Equal.trans(Bs(), Tk.Toks.bytes(toks.locals(ls3, ts), n, Nil{}), F.Locals.bytes(ls3, Tk.Toks.bytes(ts, n, Nil{})), F.Locals.bytes(ls3, c), By.maybe(U32, ls3, ls2 => {Tk.Toks.bytes(toks.locals(ls2, ts), n, Nil{}) == F.Locals.bytes(ls2, Tk.Toks.bytes(ts, n, Nil{})) : Bs()}, {==}, _ => {==}), Equal.cong(Bs(), Bs(), x => F.Locals.bytes(ls3, x), Tk.Toks.bytes(ts, n, Nil{}), c, Equal.sym(Bs(), c, Tk.Toks.bytes(ts, n, Nil{}), Tk.bytes(xs2, Tk.B(11, Nil{}), n, Nil{}))))); \{}} : @b2: Em.Body -> {Tk.Toks.bytes(toks.fn(b2), n, Nil{}) == F.Fn.body(Lo.Low.fn(b2, n), Nil{}) : Bs()}}(b0) : Nd.Bck(Start(t), Body.out(b0, Start(t)), n, tf, Nil{}, _); %e : Nd.Bck(Start(t), _, n, tf, Nil{}, Tk.Toks.bytes(toks.fn(b0), n, Nil{})); Nd.toks.bck(toks.fn(b0), Start(t), n, tf, Nil{}, w3, h, (%Equal.sym(Ob.Out, Tk.Toks.out(toks.fn(b0), Start(t)), Body.out(b0, Start(t)), e) : Nd.Subs(Ot.tabs(_), tf); g1 : Nd.Subs(Ot.tabs(Tk.Toks.out(toks.fn(b0), Start(t))), tf)))))); \{}}; \{}} : @f2: Em.Body -> @o3: Ob.Obj -> @+w3: Nd.Owns(Obj.tabs(o3)) -> @g2: Nd.Subs(Obj.tabs(Ob.Obj.add(f2, o3)), tf) -> @a2: All(Obj.bs(o3), gs, n, tf) -> All(Obj.bs(Ob.Obj.add(f2, o3)), Con{f2, gs}, n, tf)}(f, o, w, Nd.subs.trans(Obj.tabs(o1), Obj.tabs(adds(rest, o1)), tf, {\{Tuple: _ => s => s; \{}} : @p2: Fwd(o1, adds(rest, o1)) -> Nd.Subs(Obj.tabs(o1), Obj.tabs(adds(rest, o1)))}(adds.fwd(rest, o1, w1)), g), a))

# Whole objects
# -------------

def Funs.put(ds: List<&2, Nt.Fun>) -> List<&2, Em.Body>:
  match ds:
    case Nil{}:
      ds
    case Con{d, rest}:
      Con{Em.Fun.put(d), Funs.put(rest)}

def funs(ds: List<&2, Nt.Fun>, +o: Ob.Obj) -> {Ob.Obj.funs(ds, o) == adds(Funs.put(ds), o) : Ob.Obj}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      funs(rest, Ob.Obj.add(Em.Fun.put(d), o))

def no.tabs() -> Nd.Owns(Obj.tabs(Ob.Obj.empty())):
  (Unit{}, (Unit{}, (Unit{}, Unit{})))

# What a linker writes
# --------------------

def leb10.app(k: Nat, +hi: U32, +lo: U32, b: Bool, +s: Bs(), +r: Bs()) -> {Ob.Leb10(k, hi, lo, b, P.app(s, r)) == P.app(Ob.Leb10(k, hi, lo, b, s), r) : Bs()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Bs(), Bs(), x => U321.Put(Lb.Leb.more(lo), x), Ob.Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), b, P.app(s, r)), P.app(Ob.Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), b, s), r), leb10.app(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), b, s, r))

def parts.app(ps: List<&2, Ob.Part>, +t: Ob.Rows, +s: Bs(), +r: Bs()) -> {Ob.Parts.bytes(ps, t, P.app(s, r)) == P.app(Ob.Parts.bytes(ps, t, s), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      parts.app(rest, t, U321.Put(b, s), r)
    case Con{Ob.Part.two{+w}, +rest}:
      parts.app(rest, t, U321.Put(w, U321.Put(U32.shrn(w, 8n), s)), r)
    case Con{Ob.Part.three{+w}, +rest}:
      parts.app(rest, t, U321.Put(w, U321.Put(U32.shrn(w, 8n), U321.Put(U32.shrn(w, 16n), s))), r)
    case Con{Ob.Part.half{+a, +b, +c, +d}, +rest}:
      parts.app(rest, t, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, s)))), r)
    case Con{Ob.Part.pair{+a, +b}, +rest}:
      parts.app(rest, t, Ob.Four(b, Ob.Four(a, s)), r)
    case Con{Ob.Part.four{+w}, +rest}:
      parts.app(rest, t, Ob.Four(w, s), r)
    case Con{Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}, +rest}:
      parts.app(rest, t, Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, s)))))))), r)
    case Con{Ob.Part.fn{+h, +p, +u}, +rest}:
      parts.app(rest, t, Ob.Leb4(Ob.Rows.fn(h, p, u, t), s), r)
    case Con{Ob.Part.kind{+p}, +rest}:
      parts.app(rest, t, Ob.Leb4(Ob.Rows.kind(p, t), s), r)
    case Con{Ob.Part.fn_low{+h, +p, +u}, +rest}:
      parts.app(rest, t, Ob.Low4(Ob.Rows.fn(h, p, u, t), s), r)
    case Con{Ob.Part.kind_low{+p}, +rest}:
      parts.app(rest, t, Ob.Low4(Ob.Rows.kind(p, t), s), r)
    case Con{Ob.Part.ctor{+p, +flags, +lo}, +rest}:
      +hi = Em.Hi(Ob.Rows.kind(p, t), flags)
      %Equal.sym(Bs(), Ob.Ctor.bytes(hi, lo, P.app(s, r)), P.app(Ob.Ctor.bytes(hi, lo, s), r), leb10.app(9n, hi, lo, U32.is_ge(hi, 2147483648), s, r)) : {Ob.Parts.bytes(rest, t, _) == P.app(Ob.Parts.bytes(rest, t, Ob.Ctor.bytes(hi, lo, s)), r) : Bs()}
      parts.app(rest, t, Ob.Ctor.bytes(hi, lo, s), r)

# the function b with its size, before any bytes r
def body.bytes(b: Ob.Body, +f: Em.Body, +n: Nu.Nums, +t: Ob.Tables, +r: Bs(), h: One(b, f, n, t)) -> {Ob.Body.bytes(b, Nu.Rows(n, t), r) == F.Fns.bytes([Lo.Low.fn(f, n)], r) : Bs()}:
  match b:
    case Ob.Body{_, +m, +ps}:
      (_, h2) = h
      (hm, hp) = h2
      +g = Lo.Low.fn(f, n)
      +c = F.Fn.body(g, Nil{})
      +rows = Nu.Rows(n, t)
      %Equal.sym(Nat, m, F.len(c), hm) : {L.Uleb(U32.from_nat(_), Ob.Parts.bytes(ps, rows, r)) == F.Fns.bytes([g], r) : Bs()}
      Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(F.len(c)), x), Ob.Parts.bytes(ps, rows, r), F.Fn.body(g, r),
        Equal.trans(Bs(), Ob.Parts.bytes(ps, rows, r), P.app(Ob.Parts.bytes(ps, rows, Nil{}), r), F.Fn.body(g, r), parts.app(ps, rows, Nil{}, r),
          Equal.trans(Bs(), P.app(Ob.Parts.bytes(ps, rows, Nil{}), r), P.app(c, r), F.Fn.body(g, r), Equal.cong(Bs(), Bs(), x => P.app(x, r), Ob.Parts.bytes(ps, rows, Nil{}), c, hp), Equal.sym(Bs(), F.Fn.body(g, r), P.app(c, r), F.body.app(g, r)))))

# how many bytes they are
def body.room(b: Ob.Body, +f: Em.Body, +n: Nu.Nums, -t: Ob.Tables, h: One(b, f, n, t)) -> {Ob.Body.room(b) == F.len(F.Fns.bytes([Lo.Low.fn(f, n)], Nil{})) : Nat}:
  match b:
    case Ob.Body{_, +m, _}:
      (_, h2) = h
      (hm, _) = h2
      +c = F.Fn.body(Lo.Low.fn(f, n), Nil{})
      %Equal.sym(Nat, m, F.len(c), hm) : {Nat.add(Ob.Uleb.size(_), _) == F.len(L.Uleb(U32.from_nat(F.len(c)), c)) : Nat}
      Mp.uleb.len(F.len(c), c)

# a function that only traps
def Filler() -> Em.Body:
  Em.Body{0, None{}, [Em.Instr.op{Em.Opcode.unreachable{}}]}

def filler(+n: Nu.Nums, +t: Ob.Tables) -> One(Ob.Body.filler(), Filler(), n, t):
  ({==}, ({==}, {==}))
