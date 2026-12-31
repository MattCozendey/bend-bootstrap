# writes Build/proofs/lanes_owner_ends.bend; from the repo root, after mk_lanes_owner_done.py
import re
D='src/Targets/Spirv/Build/proofs/lanes_owner_done.bend'
P='src/Targets/Spirv/Build/proofs/lanes_owner_ends.bend'
src=open(D).read()
m=re.search(r'^def done\.of\((.*?), h: Premises\((.*?)\)\) -> Goal\(',src,re.M)
ps,pa=m.group(1),m.group(2)
g=re.search(r'^def Goal\(.*?\) -> Data:\n(.*?)\n\ndef Law',src,re.M|re.S).group(1)
MET=re.search(r'De\.Met\(vs, U32\.from_nat\(k\), fr, (D\.Readies\(.*?rd\))\)',g).group(1)
RV=MET
imps=[l for l in src.split('\n') if l.startswith('import')]
own=set(re.findall(r'^(?:def|type) ([A-Za-z][\w.]*)',src,re.M))
def q(s):
    # names of the file itself get its alias
    return re.sub(r'(?<![\w.])(Rs|Count)\(',r'Do.\1(',s)
FN="Nat.add(f, g)"; END=f"Fe.Ends(ws2, two, k, Lo.End.mode(e, m), Ow.End.runs(e), b, Gr.U({FN}), {RV}, rp, sp)"
SV=f"Sa.Saved(two, a, Sa.Kept(z, Ow.End.runs(e), k, {RV}, rp, sp), {FN}, ws2, bs, es)"
ex="+e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +g: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers"
ea="e, kk, ds, g, ws, cs, ws2, es"
out='''# The first lane has decided: all that is known then
# ==================================================
#
# ./lanes_owner_done.bend (the run of the pass) with ./lanes_owner_saved.bend (what it saves then).

'''+"\n".join(imps)+'''
import ./lanes_owner_done.bend as Do
import ./lanes_first_ends.bend as Fe
import ./lanes_asks.bend as Lk
import ./lanes_owner_keeps.bend as Ke
import ./lanes_owner_saved.bend as Sa

def Xs() -> Data:
  List<&2, U32>

# what is known besides: the machine and Join, that nothing failed, and the status. All entries that the lane may give away are there
def More(+z: Sa.Rests, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +f: Nat, +k: Nat, +s0: U32) -> Data:
  Gc.And(Sa.Has(z, vs), Gc.And(Bt.Vars.has(vs, G.Fail(), 0), Gc.And(Gc.And(S.Control.is(bs, 0, s0), {U32.is_eq(s0, 6) == False{} : Bool}), Li.Le(Nat.add(f, As.Gives(xs, 0n)), k))))

# The status after Owner.start
# ----------------------------

def Status(+ds: Mm.Buffers) -> Data:
  Hp.Ex(U32, s => Gc.And(S.Control.is(ds, 0, s), {U32.is_eq(s, 6) == False{} : Bool}))

def status.near(+e: Lo.End, +two: Nat, +kk: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +s0: U32, +sm: Sw.Small(two), +n: Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), +h: S.Control.is(bs, 0, s0), +ne: {U32.is_eq(s0, 6) == False{} : Bool}, +fr: La.Control.free(e, two, 0)) -> Status(ds):
  (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 0), Me.Read(bs, 0, 0), Some{s0}, K.p2.fst({Me.Read(ds, 0, 0) == Me.Read(bs, 0, 0) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), 0, 0, Mw.misses(Lo.End.words(e), 0n, 0, Do.Rs(two), Ln.fine(two, sm), {==}, {==}, fr), n)), h), ne))

def status.said(how: Lk.How, +bs: Mm.Buffers, +ds: Mm.Buffers, +p: U32, +ba: U32, +cl: U32, +many: U32, h: Lk.How.said(how, bs, ds, p, ba, cl, many)) -> Status(ds):
  match how h:
    case Lk.How.fits{} Tuple{a, _}:
      (0, (a, {==}))
    case Lk.How.less{_} Tuple{a, _}:
      (0, (a, {==}))
    case Lk.How.again{_} Tuple{a, _}:
      (4, (a, {==}))
    case Lk.How.off{_} Tuple{a, _}:
      (0, (a, {==}))

def status(e: Lo.End, +two: Nat, +kk: Nat, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +s0: U32, +sm: Sw.Small(two), +n: Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), +h: S.Control.is(bs, 0, s0), +ne: {U32.is_eq(s0, 6) == False{} : Bool}, s: Lo.End.says(e, 0, vs, two, bs, ds, m, t2, u0, fl, fh)) -> Status(ds):
  match e s:
    case Lo.End.plain{} _:
      status.near(Lo.End.plain{}, two, kk, bs, ds, s0, sm, n, h, ne, {==})
    case Lo.End.many{+a, +b, +c, +d, +x, +y} _:
      status.near(Lo.End.many{a, b, c, d, x, y}, two, kk, bs, ds, s0, sm, n, h, ne, {==})
    case Lo.End.asked{+how, +cl} Tuple{_, Tuple{+p, Tuple{+ba, Tuple{+many, Tuple{+le, Tuple{+q, Tuple{_, Tuple{_, Tuple{t, _}}}}}}}}}:
      status.said(how, bs, ds, p, ba, cl, many, t)

'''
G2=q(g)
# the same words, with the two new facts before the run
i=G2.index("Gc.And({Me.Code.run(Pa.Pass()")
head,body=G2[:i],G2[i:]
n_ex=head.count("Hp.Ex(")
assert n_ex==8
body=body[:len(body)-n_ex]
NEW=f"Gc.And({END}, {SV})"
out+=f'''# STATEMENT. The run, and what is so after it. The words are those of Goal of ./lanes_owner_done.bend. z: what the pass does not change
def Goal(+z: Sa.Rests, {ps}) -> Data:
{head}Gc.And({NEW}, {body}){")"*n_ex}

'''

XA=pa
out+=f'''def count.le(+g: Nat, +f: Nat, +k: Nat, +xs: Xs(), +hf: Li.Le(Nat.add(f, As.Gives(xs, 0n)), k), h: Do.Count(g, xs)) -> Li.Le(Nat.add(f, g), k):
  match h:
    case Inl{{+e}}:
      %Equal.sym(Nat, g, 0n, e) : Li.Le(Nat.add(f, _), k)
      %Equal.sym(Nat, Nat.add(f, 0n), f, K.add.zero(f)) : Li.Le(_, k)
      K.le.trans(f, Nat.add(f, As.Gives(xs, 0n)), k, K.le.add(f, As.Gives(xs, 0n)), hf)
    case Inr{{+e}}:
      %Equal.sym(Nat, g, As.Gives(xs, 0n), e) : Li.Le(Nat.add(f, _), k)
      hf

def le.eight(+k: Nat, h: {{Nat.is_lt(k, 9n) == True{{}} : Bool}}) -> Li.Le(k, 8n):
  K.lt.le(k, 9n, h)

# with the status
def with.status(+z: Sa.Rests, {ps}, {ex}, +s0: U32, +mo: More(z, vs, bs, xs, f, k, s0), +hs9: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +k8: Li.Le(k, 8n), +hk: Li.Le({FN}, k), +hz: Sa.Has(z, vs), +hl: Bt.Vars.has(vs, G.Fail(), 0),
    +run: {{Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{{Me.St{{ws2, es}}}} : Maybe<&2, Me.St>}}, +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {{Bt.Marked(g, f, ds, two, 0n) == Some{{cs}} : Maybe<&2, Mm.Buffers>}}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es), +en: {END}, x: Status(ds)) -> {SV}:
  match x:
    case (+s, (+h, +ne)):
      Sa.saved(z, Ow.End.runs(e), two, a, f, g, k, Lo.End.mode(e, m), b, {RV}, rp, sp, ws2, bs, v, ds, cs, es, s, sm, vw, K.p2.snd(Bt.Vars.has(ws2, G.Me(), 0), Bt.Vars.has(ws2, G.Aside(), 0), Ke.home(0, vs, bs, ws2, es, run, hs9, hm, ha)), Ke.keeps(G.Fail(), 0, 0, vs, bs, ws2, es, {{==}}, run, hs9, hm, ha, hl), Sa.keeps(z, vs, bs, ws2, es, run, hs9, hm, ha, hz), h, ne, hk, k8, w1, mk, w3, en)

def got(+z: Sa.Rests, {ps}, +s0: U32, +mo: More(z, vs, bs, xs, f, k, s0), +hs9: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +k8: Li.Le(k, 8n), mo1: More(z, vs, bs, xs, f, k, s0), h: Do.Goal({XA})) -> Goal(z, {pa}):
  match mo1 h:
    case Tuple{{+hz, Tuple{{+hl, Tuple{{Tuple{{+st, +ne}}, +hg}}}}}} Tuple{{+e, Tuple{{+kk, Tuple{{+ds, Tuple{{+g, Tuple{{+ws, Tuple{{+cs, Tuple{{+ws2, Tuple{{+es, Tuple{{+run, Tuple{{Tuple{{+n, Tuple{{+w1, Tuple{{+cm, +sy}}}}}}, Tuple{{Tuple{{Tuple{{Tuple{{+cg, +ot}}, +rm}}, Tuple{{+mk, +w3}}}}, Tuple{{+hv, +alt}}}}}}}}}}}}}}}}}}}}}}}}:
      +hk = {{count.le(g, f, k, xs, hg, cg) : Li.Le({FN}, k)}}
      +en = {{Fe.ends(Ow.End.runs(e), ws, cs, ws2, es, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Gr.U({FN}), {RV}, lt, rp, sp, fx, b, rm, hv, alt) : {END}}}
      (e, (kk, (ds, (g, (ws, (cs, (ws2, (es, ((en, with.status(z, {pa}, {ea}, s0, mo, hs9, hm, ha, sm, vw, k8, hk, hz, hl, run, w1, mk, w3, en, status(e, two, kk, De.Met(vs, U32.from_nat(k), fr, {RV}), bs, ds, m, t2, u0, fl, fh, s0, sm, n, st, ne, sy))), (run, ((n, (w1, (cm, sy))), ((((cg, ot), rm), (mk, w3)), (hv, alt)))))))))))))

def Firsts(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +k: Nat) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(Bt.Vars.has(vs, G.Me(), 0), Bt.Vars.has(vs, G.Aside(), 0))), Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, 0n, two, v)), {{Nat.is_lt(k, 9n) == True{{}} : Bool}}))

def firsts({ps}, h: Do.Premises({XA})) -> Firsts(vs, bs, v, two, k):
  match h:
    case (((+s9, ((_, (+me, _)), _)), (_, (+sm, (_, (_, (+vw, _)))))), ((_, (_, (+ap, _))), (_, ((_, (_, +hk)), _)))):
      ((s9, (me, ap)), ((sm, vw), hk))

def decided.of(+z: Sa.Rests, {ps}, +s0: U32, +p: Do.Premises({XA}), +mo: More(z, vs, bs, xs, f, k, s0), h: Firsts(vs, bs, v, two, k)) -> Goal(z, {pa}):
  match h:
    case ((+s9, (+me, +ap)), ((+sm, +vw), +hk)):
      got(z, {pa}, s0, mo, s9, me, ap, sm, vw, le.eight(k, hk), mo, Do.done.of({pa}, p))

# LAW
def decided(+z: Sa.Rests, {ps}, +s0: U32, +p: Do.Premises({XA}), +mo: More(z, vs, bs, xs, f, k, s0)) -> Goal(z, {pa}):
  decided.of(z, {pa}, s0, p, mo, firsts({pa}, p))
'''
open(P,'w').write(out)
