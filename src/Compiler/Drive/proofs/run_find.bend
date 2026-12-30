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
import ./tab_kit.bend as K
import ./val_kit.bend as Vk
import ./run.bend as N
import ./run_book.bend as B

# the first entry of the name f in ts
def At(-ts: List<&2, D.Spec>, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  R.P3({D.Spec.find(ts, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Specs.gets(ts, f) == l : D.Fit}, {N.Specs.gives(ts, f) == g : Bool})

def at.here(+j: Nt.Fn, +f: Nt.Fn, +t: Dr.Tpl, +l: D.Fit, +g: Bool, +rest: List<&2, D.Spec>, +e: {Nt.Fn.is_eq(j, f) == True{} : Bool}) -> At(Con{D.Spec{j, t, l, g}, rest}, f, t, l, g):
  ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {D.Spec.find.if(_, t, u => D.Spec.find(rest, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==}),
    ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {D.Specs.gets.if(_, l, u => D.Specs.gets(rest, f)) == l : D.Fit}; {==}),
     (%Equal.sym(Bool, Nt.Fn.is_eq(j, f), True{}, e) : {N.Specs.gives.if(_, g, u => N.Specs.gives(rest, f)) == g : Bool}; {==})))

# an entry of another name
def at.skip(+j: Nt.Fn, +t0: Dr.Tpl, +l0: D.Fit, +g0: Bool, +f: Nt.Fn, +t: Dr.Tpl, +l: D.Fit, +g: Bool, +rest: List<&2, D.Spec>, +e: {Nt.Fn.is_eq(j, f) == False{} : Bool}, h: At(rest, f, t, l, g)) -> At(Con{D.Spec{j, t0, l0, g0}, rest}, f, t, l, g):
  (a, (b, c)) = h
  ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {D.Spec.find.if(_, t0, u => D.Spec.find(rest, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; a),
    ((%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {D.Specs.gets.if(_, l0, u => D.Specs.gets(rest, f)) == l : D.Fit}; b),
     (%Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {N.Specs.gives.if(_, g0, u => N.Specs.gives(rest, f)) == g : Bool}; c)))

# Calls
# -----

# the entry of the calls of the def d, whose name is k
def Entry(-ds: List<&2, Bk.Def>, -ts: List<&2, D.Spec>, +d: Cd.Def, +k: List<&2, Word(8n)>) -> Data:
  At(ts, Nt.Fn.call(k), R.Call.tpl(d, D.Env{ds, Nil{}}, k), D.Fit.terms{}, False{})

def entries.if(b: Bool, +d0: Cd.Def, +rest: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +xs: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, +eb: {Sd.Name.is_eq(Cd.Def.name(d0), k) == b : Bool}, e: {Cd.Def.find.if(b, d0, u => Cd.Def.find(rest, k)) == Some{d} : Maybe<&2, Cd.Def>},
  ih: @e: {Cd.Def.find(rest, k) == Some{d} : Maybe<&2, Cd.Def>} -> Entry(ds, List.append(&2, D.Spec, B.Entries.specs(rest, ds), xs), d, k)) -> Entry(ds, List.append(&2, D.Spec, B.Entries.specs(Con{d0, rest}, ds), xs), d, k):
  match b:
    case True{}:
      +j = Cd.Def.name(d0)
      +ts = List.append(&2, D.Spec, B.Entries.specs(rest, ds), xs)
      %K.some.inj(Cd.Def, d0, d, e) : At(Con{D.Spec{Nt.Fn.call(j), R.Call.tpl(d0, D.Env{ds, Nil{}}, j), D.Fit.terms{}, False{}}, ts}, Nt.Fn.call(k), R.Call.tpl(_, D.Env{ds, Nil{}}, k), D.Fit.terms{}, False{})
      %Vk.name.eq(j, k, eb) : At(Con{D.Spec{Nt.Fn.call(j), R.Call.tpl(d0, D.Env{ds, Nil{}}, j), D.Fit.terms{}, False{}}, ts}, Nt.Fn.call(_), R.Call.tpl(d0, D.Env{ds, Nil{}}, _), D.Fit.terms{}, False{})
      at.here(Nt.Fn.call(j), Nt.Fn.call(j), R.Call.tpl(d0, D.Env{ds, Nil{}}, j), D.Fit.terms{}, False{}, ts, (%Equal.sym(List<&2, Word(8n)>, j, k, Vk.name.eq(j, k, eb)) : {(Sd.Name.is_eq(j, _) && True{}) == True{} : Bool}; (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {(_ && True{}) == True{} : Bool}; {==})))
    case False{}:
      +j = Cd.Def.name(d0)
      at.skip(Nt.Fn.call(j), R.Call.tpl(d0, D.Env{ds, Nil{}}, j), D.Fit.terms{}, False{}, Nt.Fn.call(k), R.Call.tpl(d, D.Env{ds, Nil{}}, k), D.Fit.terms{}, False{}, List.append(&2, D.Spec, B.Entries.specs(rest, ds), xs),
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eb) : {(_ && True{}) == False{} : Bool}; {==}), ih(e))

def entries.at(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +xs: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Cd.Def, e: {Cd.Def.find(kd, k) == Some{d} : Maybe<&2, Cd.Def>}) -> Entry(ds, List.append(&2, D.Spec, B.Entries.specs(kd, ds), xs), d, k):
  match kd:
    case Nil{}:
      K.none.some(Cd.Def, Entry(ds, xs, d, k), d, e)
    case Con{+d0, +rest}:
      entries.if(Sd.Name.is_eq(Cd.Def.name(d0), k), d0, rest, ds, xs, k, d, {==}, e, h => entries.at(rest, ds, xs, k, d, h))

# what Entries asks, from the entry
def entry.is(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +d: Cd.Def, +k: List<&2, Word(8n)>, h: Entry(ds, ts, d, k)) ->
  R.P3({D.Spec.at(D.Env{ds, ts}, Nt.Fn.call(k)) == Some{R.Call.tpl(d, D.Env{ds, ts}, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(D.Env{ds, ts}, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(D.Env{ds, ts}, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}):
  (+a, (b, c)) = h
  (a, ((%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, Nt.Fn.call(k)), Some{R.Call.tpl(d, D.Env{ds, Nil{}}, k)}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, Nt.Fn.call(k))) == False{} : Bool}; c), b))

def B.book.entries(limits, n, ds, hs):
  k => d => e => entry.is(ds, N.Env.specs(B.Book.env(~limits, n, ds, hs)), d, k,
    entries.at(Bw.Book.made(ds), ds, List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds)), k, d, e))
