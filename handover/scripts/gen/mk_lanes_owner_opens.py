# writes Build/proofs/lanes_owner_opens.bend; from the repo root, after mk_lanes_owner_ends.py
import re
D='src/Targets/Spirv/Build/proofs/lanes_owner_ends.bend'
P='src/Targets/Spirv/Build/proofs/lanes_owner_opens.bend'
src=open(D).read()
m=re.search(r'^def Goal\((.*?)\) -> Data:\n(.*?)\n\ndef count',src,re.M|re.S)
ps=[tuple(p.lstrip("+").split(": ",1)) for p in re.split(r", (?=\+)",m.group(1))]
seen="["+", ".join(f"D.Seen{{r{i}, p{i}, v{i}}}" for i in range(8))+"]"
body=m.group(2); assert body.count(seen)>=4
body=body.replace(seen,"sn")
body=re.sub(r'(?<![\w.])(Rs|Count)\(',r'Do.\1(',body)
one=[n for n,_ in ps if re.fullmatch(r'[rpv][0-7]',n)]; assert len(one)==24
qs=[(n,t) for n,t in ps if n not in one]+[("sn","List<&2, D.Seen>")]
Q=", ".join(f"+{n}: {t}" for n,t in qs); QA=", ".join(n for n,_ in qs)
PA=", ".join(n for n,_ in ps)
Qo=", ".join(f"+{n}: {t}" for n,t in qs[:-1]); QAo=", ".join(n for n,_ in qs[:-1])
ONE=", ".join(f"+{n}: U32" for n in one); ONEa=", ".join(one)
imps=[l for l in src.split('\n') if l.startswith('import')]
VARS=[("G.Stage()","9"),("Ma.Run()","1"),("G.Me()","0"),("G.Base()","0"),("G.Rel()","Gr.U(Sl.Slice.links(two))"),("Ma.Two()","Gr.U(two)"),("G.Aside()","0"),("G.Bank()","Me.Bit(b)"),("G.Mode()","m"),("G.Piece()","Pt.Piece.of(cl)"),("G.Ent()","U32.from_nat(k)"),("G.Fc()","Gr.U(f)"),("G.Ready()","rd"),("G.Late.var()","lt"),("G.Ripe()","rp"),("G.Spec()","sp"),("G.Flat()","fx"),("G.Wish()","wi"),("G.T2()","t2"),("G.U0()","u0"),("G.FL()","fl"),("G.FH()","fh"),("G.Vars()","w")]
vn=["s9","run","me","ba","re","tw","ap","bk","mo","pi","en","fo","rr","la","ri","se","ff","hw","t","u","lo","hi","va"]
def tup(l,end="Unit{}",o0="Tuple{",o1="}"):
    o=end
    for n in reversed(l): o=f"{o0}{n}, {o}{o1}"
    return o
def pr(l,end="Unit{}"): return tup(l,end,"(",")")
word=lambda i,x,h: f"holds(bs, two, {i}n, {x}, sm, {{==}}, {h})"
words="Unit{}"
for i in reversed(range(8)):
    words=f"({word(64+2*i,f'r{i}',f'a{i}')}, ({word(65+2*i,f'p{i}',f'c{i}')}, {words}))"
told="t7"
for i in reversed(range(7)): told=f"(t{i}, {told})"
if_=", ".join
GIV=[("rm","L.Room(vs)"),("hv",f"L.Has.all(Start(two, b, f, k, m, cl, rd, lt, rp, sp, fx, wi, t2, u0, fl, fh, w), vs)"),("sm","Sw.Small(two)"),("fit","Fa.Fit(two)"),("hf","Li.Le(f, 8n)"),("hk","{Nat.is_lt(k, 9n) == True{} : Bool}"),("vw","S.View.of(bs, 0n, two, v)"),
 ("lm","S.Link.is(bs, two, G.At.mode(), m)"),("lc","S.Link.is(bs, two, G.At.class(), cl)"),("sh","Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool})))"),("ak","N.Asks.now(bs, two)"),("an","Mn.Answered(two, bs)"),
 ("hr","{Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fr} : Maybe<&2, U32>}"),("hz","Bt.Slot.is(bs, two, 0n, 47n, ep)"),("hb","Og.Board(vs, bs, two, b, ep, xs, f, wb)"),("gi","Ar.Areas.fine(La.Ts(two, a))"),("al","V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs)"),("hst","S.Control.is(bs, G.Reg.start(), sa)"),("hs","{U32.is_ne(sa, 0) == True{} : Bool}"),("hx","{Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}")]
giv=GIV[-1][1]
for _,t in reversed(GIV[:-1]): giv=f"Gc.And({t}, {giv})"
gn=[n for n,_ in GIV]
gpat=gn[-1]
for n in reversed(gn[:-1]): gpat=f"(+{n}, {gpat if gpat.startswith('(') else '+'+gpat})"
gargs=", ".join(f"+{n}: {t}" for n,t in GIV if n!="hv"); garg=", ".join(n for n in gn if n!="hv")
out='''# The first lane decides: from what it has and what the slice says
# ================================================================
#
# `decided` of ./lanes_owner_ends.bend asks for each word of the 8 places for entries by a name of its own, and for each part of the pass the variables again. Here they come from one list of variables and from Seens of
# ./lanes_seen_entries.bend. sn: what the lane reads of the entries.

'''+"\n".join(imps)+'''
import ./lanes_main.bend as Mn
import ./lanes_seen_entries.bend as Sn
import ./lanes_owner_ends.bend as En

'''
out+=f'''def Start(+two: Nat, +b: Bool, +f: Nat, +k: Nat, +m: U32, +cl: U32, +rd: U32, +lt: U32, +rp: U32, +sp: U32, +fx: U32, +wi: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> L.Sets():
  [{", ".join("L.Known{%s, %s}"%p for p in VARS)}]

# WHAT IS KNOWN AT THE START, but the places for entries. The names are those of Premises of ./lanes_owner_done.bend
def Given({", ".join(f"+{n}: {t}" for n,t in qs[1:-1])}) -> Data:
  {giv}

# STATEMENT. The words are those of Goal of ./lanes_owner_ends.bend
def Goal({Q}) -> Data:
{body}

# Proof
# -----

def rel(+two: Nat, +vs: List<&2, U32>, h: Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Nat.double(Ln.Halves(two))), Gr.zero(Gr.U(Nat.double(Ln.Halves(two))))) : Bt.Vars.has(vs, G.Rel(), _)
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : Bt.Vars.has(vs, G.Rel(), Gr.U(_))
  h

# a link of the first lane, as a word of the areas
def holds(+bs: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +sm: Sw.Small(two), +g: {{Ar.Has(Do.Rs(two), 1n, Gr.U(i)) == True{{}} : Bool}}, h: Bt.Slot.is(bs, two, 0n, i, x)) -> V.Holds(1n, Gr.U(i), x, Do.Rs(two), 0, bs):
  ((%Equal.sym(U32, Ar.Addr(Do.Rs(two), 0, 1n, Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Ln.place(two, 0n, Ln.Halves(two), i, Ln.halves(two))) : {{Me.Read(bs, 0, _) == Some{{x}} : Maybe<&2, U32>}}; h), g)

def premises({", ".join(f"+{n}: {t}" for n,t in ps[1:])}, {gargs}, hv: L.Has.all(Start(two, b, f, k, m, cl, rd, lt, rp, sp, fx, wi, t2, u0, fl, fh, w), vs), h: Sn.Seens(8n, 0n, {seen}, bs, two, 0n, b, Gr.U(f))) -> Do.Premises({", ".join(n for n,_ in ps[1:])}):
  match hv h:
    case {tup(["+"+n for n in vn],"_")} {tup([f"Tuple{{+a{i}, Tuple{{+c{i}, +t{i}}}}}" for i in range(8)],"_")}:
      +rl = {{rel(two, vs, re) : Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0))}}
      (((s9, ({pr(["en","me","pi","rl","ba","bk","fo","rr","la"])}, (hr, {words}))), ({told}, (sm, (rm, ({pr(["rl","ba","me","mo","pi","t","u","lo","hi","va"])}, (vw, (lm, (lc, (sh, (ak, an)))))))))),
        ({pr(["run","tw","ap","ff","ri","se","hw"])}, ((hz, hb), ((fit, (hf, hk)), ((gi, al), (hst, (hs, hx)))))))

'''
# eight deep
out+=f'''def at({Q}, +s0: U32, +mo: En.More(z, vs, bs, xs, f, k, s0), +g: Given({", ".join(n for n,_ in qs[1:-1])}), h: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f))) -> Goal({QA}):
  match sn h:
'''
def L_(k,end): 
    o=end
    for i in reversed(range(k)): o=f"Con{{D.Seen{{+r{i}, +p{i}, +v{i}}}, {o}}}"
    return o
def T_(k,end):
    o=end
    for i in reversed(range(k)): o=f"Tuple{{+g{i}, {o}}}"
    return o
def Lv(k,end):
    o=end
    for i in reversed(range(k)): o=f"Con{{D.Seen{{r{i}, p{i}, v{i}}}, {o}}}"
    return o
for i in range(8):
    out+=f"    case {L_(i,'Nil{}')} {T_(i,'e')}:\n      Empty.absurd(Goal({QAo}, {Lv(i,'Nil{}')}), e)\n"
out+=f"    case {L_(8,'Nil{}')} {T_(8,'+u')}:\n      by({QAo}, {ONEa}, s0, mo, {T_(8,'u').replace('Tuple{','(').replace('}',')').replace('+','')}, g)\n"
out+=f"    case {L_(8,'Con{+y, +more}')} {T_(8,'e')}:\n      Empty.absurd(Goal({QAo}, {Lv(8,'Con{y, more}')}), e)\n"
by=f'''def by({Qo}, {ONE}, +s0: U32, +mo: En.More(z, vs, bs, xs, f, k, s0), +h: Sn.Seens(8n, 0n, {seen}, bs, two, 0n, b, Gr.U(f)), g: Given({", ".join(n for n,_ in qs[1:-1])})) -> Goal({QAo}, {seen}):
  match g:
    case {gpat}:
      En.decided({PA}, s0, premises({", ".join(n for n,_ in ps[1:])}, {garg}, hv, h), mo)

'''
out=out.replace("def at(",by+"# LAW\ndef at(",1)
open(P,'w').write(out)
