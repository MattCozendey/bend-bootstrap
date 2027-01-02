# Drive: the templates of a program, by the names of the blocks
# =============================================================
#
# The list of all templates (run_book.bend: Book.env) has one part for the calls of the
# defs, one for the start, and one for each home. What it says of a block is what the first
# entry of this name says.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as Vk
import ./run.bend as N
import ./run_book.bend as B
import ../../../Shared/proofs/kit.bend as K1

# the first entry of the name f in ts
def At(-ts: List<&2, D.Spec>, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  K1.P3({D.Spec.find(ts, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Specs.gets(ts, f) == l : D.Fit}, {N.Specs.gives(ts, f) == g : Bool})

def at.here(+j: Nt.Fn, +f: Nt.Fn, +t: Dr.Tpl, +l: D.Fit, +g: Bool, +rest: List<&2, D.Spec>, +e: K1.Yes(Nt.Fn.is_eq(j, f))) -> At(Con{D.Spec{j, t, l, g}, rest}, f, t, l, g):
  ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {D.Spec.find.if(_, t, u => D.Spec.find(rest, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==}),
    ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {D.Specs.gets.if(_, l, u => D.Specs.gets(rest, f)) == l : D.Fit}; {==}),
     (%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {N.Specs.gives.if(_, g, u => N.Specs.gives(rest, f)) == g : Bool}; {==})))

# an entry of another name
def at.skip(+j: Nt.Fn, +t0: Dr.Tpl, +l0: D.Fit, +g0: Bool, +f: Nt.Fn, +t: Dr.Tpl, +l: D.Fit, +g: Bool, +rest: List<&2, D.Spec>, +e: K1.No(Nt.Fn.is_eq(j, f)), h: At(rest, f, t, l, g)) -> At(Con{D.Spec{j, t0, l0, g0}, rest}, f, t, l, g):
  (a, (b, c)) = h
  ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {D.Spec.find.if(_, t0, u => D.Spec.find(rest, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; a),
    ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {D.Specs.gets.if(_, l0, u => D.Specs.gets(rest, f)) == l : D.Fit}; b),
     (%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {N.Specs.gives.if(_, g0, u => N.Specs.gives(rest, f)) == g : Bool}; c)))

# Calls
# -----

# the entry of the calls of the def d, whose name is k
def Entry(-ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, +d: Cd.Def, +k: List<&2, Word(8n)>) -> Data:
  At(ts, Nt.Fn.call(k), R.Call.tpl(d, D.Env{ds, Nil{}}, k), D.Fit.terms{}, False{})

def entries.at(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +xs: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, e: {Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}) -> Entry(ds, List.append(&2, D.Spec, B.Entries.specs(kd, ds), xs), d, k):
  match kd:
    case Nil{}:
      K1.none.some(Cd.Def, Entry(ds, xs, d, k), d, e)
    case Con{+d0, +rest}:
      +t3 = B.Entries.specs(rest, ds)
      +t1: D.Env = D.Env{ds, Nil{}}
      {\{True: +eb2 => e2 => ih2 => (+j = Cd.Def.name(d0); -t2: D.Spec = D.Spec{Nt.Fn.call(j), R.Call.tpl(d0, t1, j), D.Fit.terms{}, False{}}; +ts = List.append(&2, D.Spec, t3, xs); %K1.some.inj(Cd.Def, d0, d, e2) : At(Con{t2, ts}, Nt.Fn.call(k), R.Call.tpl(_, t1, k), D.Fit.terms{}, False{}); %Vk.name.eq(j, k, eb2) : At(Con{t2, ts}, Nt.Fn.call(_), R.Call.tpl(d0, t1, _), D.Fit.terms{}, False{}); at.here(Nt.Fn.call(j), Nt.Fn.call(j), R.Call.tpl(d0, t1, j), D.Fit.terms{}, False{}, ts, (%Equal.sym(List<&2, Word(8n)>, j, k, Vk.name.eq(j, k, eb2)) : K1.Yes((Sd.Name.is_eq(j, _) && True{})); (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb2) : K1.Yes((_ && True{})); {==})))); \{False: eb2 => e2 => ih2 => (+j = Cd.Def.name(d0); at.skip(Nt.Fn.call(j), R.Call.tpl(d0, t1, j), D.Fit.terms{}, False{}, Nt.Fn.call(k), R.Call.tpl(d, t1, k), D.Fit.terms{}, False{}, List.append(&2, D.Spec, t3, xs), (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb2) : K1.No((_ && True{})); {==}), ih2(e2))); \{}}} : @b2: Bool -> @+eb2: {Sd.Name.is_eq(Cd.Def.name(d0), k) == b2 : Bool} -> @e2: {Cd.Def.find.if(b2, d0, u => Cd.Def.find(rest, k)) == Some{d} : Maybe<&2, Cd.Def>} -> @ih2: (@e2: {Cd.Def.find(rest, k) == Some{d} : Maybe<&2, Cd.Def>} -> Entry(ds, List.append(&2, D.Spec, t3, xs), d, k)) -> Entry(ds, List.append(&2, D.Spec, B.Entries.specs(Con{d0, rest}, ds), xs), d, k)}(Sd.Name.is_eq(Cd.Def.name(d0), k), {==}, e, h => entries.at(rest, ds, xs, k, d, h))

# what Entries asks, from the entry
def entry.is(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +d: Cd.Def, +k: List<&2, Word(8n)>, h: Entry(ds, ts, d, k)) ->
  K1.P3({D.Spec.at(D.Env{ds, ts}, Nt.Fn.call(k)) == Some{R.Call.tpl(d, D.Env{ds, ts}, k)} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(D.Env{ds, ts}, Nt.Fn.call(k))), {D.Fn.gets(D.Env{ds, ts}, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}):
  (+a, (b, c)) = h
  (a, ((%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, Nt.Fn.call(k)), Some{R.Call.tpl(d, D.Env{ds, Nil{}}, k)}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, Nt.Fn.call(k))) == False{} : Bool}; c), b))

def B.book.entries(n, ds, hs):
  k => d => e => entry.is(ds, N.Env.specs(B.Book.env(n, ds, hs)), d, k,
    entries.at(Bw.Book.made(ds), ds, List.append(&2, D.Spec, B.Start.specs(ds), B.Homes.specs(hs, n, ds)), k, d, e))
