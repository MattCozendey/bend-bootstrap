# mkmsgline.py: writes message_line.tpl, the loops over the queues of the outside
head='''# All that the outside must hear
# ==============================
#
# Written by mkmsgline.py. The queues of the outside, one call after the other. What has no room stays.

IMPORTS

#def BASE = +f: R.Fix
#def HZ = +hz: Et.Weighs(R.Fix.h(f), R.Fix.b(f))
#def HM = +hm: {«MAIN» == L.Link.main(R.Fix.l0(f)) : Bool}
#def LN = L.Line{l, rev, room, over}
#def NX2 = L.Line{+l, +rev, +room, +over}
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def ok.row(+f: R.Fix, x: L.Line, +row: I.Row, +row2: I.Row, x1: Mn.Ok(f, x, row), g: St.Spots(L.Line.link(x), R.mid(Ot.outside(f), True{}, row), Nil{}) -> St.Spots(L.Line.link(x), R.mid(Ot.outside(f), True{}, row2), Nil{})) -> Mn.Ok(f, x, row2):
  match x x1:
    case «NX2» Tuple{ov, Tuple{+u, Tuple{e, Tuple{h, Tuple{tok, Tuple{+k, ht}}}}}}:
      Tuple{ov, Tuple{u, Tuple{e, Tuple{h, Tuple{tok, Tuple{R.keeps.row(Ot.outside(f), l, True{}, row, True{}, row2, k, g(Fr.fine.spots(l, «MID», Nil{}, 0n, 0n, R.keeps.fine(Ot.outside(f), l, True{}, row, k)))), ht}}}}}}

# the queues of the outside stay, but for what comes late
def Young(-x: L.Line, -y: L.Line) -> Data:
  Fh.Same(L.Line.link(x), L.Line.link(y), L.Who.out{})

def or.yes(b: Bool) -> So(True{} || b):
  {==}

'''
OUT='L.Who.out{}'; NILS='Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}'
K=[('first','answer','Rh.Told','f'),('submit','submit','Su.Known','s'),('answer','answer','Rh.Told','a'),('cancel','cancel','Rd.Kept','c')]
Q=['a','s','c','f']
def row(k,x): return 'I.Row{L.Who.out{}, '+', '.join(x if q==k else 'q'+q for q in Q)+'}'
body=''
for name,what,P,k in K:
    others=[q for q in Q if q!=k]
    qp=', '.join(f'+q{q}: L.Us()' for q in others); qv=', '.join('q'+q for q in others)
    hz={'submit':'«HM», «HZ», ','answer':'«HZ», ','cancel':''}[what]; hv={'submit':'hm, hz, ','answer':'hz, ','cancel':''}[what]
    mod={'submit':'Ms','answer':'Ma','cancel':'Mx'}[what]
    pops={'f':('Pf0.row_f','or.yes(Bool.not(I.c.open(l, c) && (I.c.from(l, c, L.Who.out{}) && (Bool.not(I.c.silent(l, c)) && I.s.awaits(l, L.Who.out{}, c)))))'),'s':('Ps0.row_s','h'),'a':('Pa0.row_a','h'),'c':('Pc0.row_c','h')}[k]
    qargs=', '.join('r' if q==k else 'q'+q for q in Q)
    W=f'L.What.{what}{{}}'
    CR='List.append(&2, U32, Con{c, r}, tl)'; RT='List.append(&2, U32, r, tl)'
    PN=f'z => {P}(L.Line.link(z), c, {OUT})'
    order='Rw.order(q)'
    body+=f'''# {name}
# {'-'*len(name)}

def pop.{name}(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), {qp}, h: {P}(L.Line.link(x), c, {OUT}), x1: Mn.Ok(f, x, {row(k,'Con{c, r}')})) -> Mn.Ok(f, x, {row(k,'r')}):
  match x:
    case «NX2»:
      ok.row(f, «LN», {row(k,'Con{c, r}')}, {row(k,'r')}, x1, +old => {pops[0]}(l, «D», «G», {OUT}, c, {qargs}, {NILS}, Some{{{OUT}}}, old, {pops[1]}))

# g: after a look at the queue. x: before it
def Went.{name}(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), {qp}) -> Type:
  match g:
    case L.Went{{+y, +r}}:
      Mn.Ok(f, y, {row(k,RT)}) & Young(x, y)

def then.{name}(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), {qp}, y: Young(x, z), s: Went.{name}(f, g, z, tl, {qv})) -> Went.{name}(f, g, x, tl, {qv}):
  match g s:
    case L.Went{{+v, +r}} Tuple{{a, d}}:
      Tuple{{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), {OUT}, y, d)}}

def one.{name}(+f: R.Fix, x: L.Line, +c: U32, +row: I.Row, {hz}x1: Mn.Ok(f, x, row)) -> Ms.Did({PN}, f, L.Line.one({W}, {OUT}, x, c), x, row):
  match x:
    case «NX2»:
      {mod}.{what}(I.call(l, c), f, l, rev, room, over, row, c, {hv}{{==}}, x1)

def next.{name}(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), {qp}, h: Ms.Did({PN}, f, m, x, {row(k,CR)}), y: Fh.Step(x, m, {OUT}), ih: @+z: L.Line -> Mn.Ok(f, z, {row(k,RT)}) -> Went.{name}(f, L.Line.go(r, {W}, {OUT}, z), z, tl, {qv})) ->
  Went.{name}(f, L.Went.next(m, x, Con{{c, r}}, z => L.Line.go(r, {W}, {OUT}, z)), x, tl, {qv}):
  match m h y:
    case None{{}} Tuple{{a, _}} _:
      Tuple{{a, {{==}}}}
    case Some{{+z}} Tuple{{a, b}} +y1:
      then.{name}(f, L.Line.go(r, {W}, {OUT}, z), x, z, tl, {qv}, y1, ih(z)(pop.{name}(f, z, c, {RT}, {qv}, b, a)))

def go.{name}(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), {qp}, {hz}x1: Mn.Ok(f, x, {row(k,'List.append(&2, U32, cs, tl)')})) -> Went.{name}(f, L.Line.go(cs, {W}, {OUT}, x), x, tl, {qv}):
  match cs:
    case Nil{{}}:
      Tuple{{x1, {{==}}}}
    case Con{{+c, +r}}:
      next.{name}(L.Line.one({W}, {OUT}, x, c), f, x, c, r, tl, {qv}, one.{name}(f, x, c, {row(k,CR)}, {hv}x1), Fh.one({W}, {OUT}, x, c, {OUT}),
        +z => y => go.{name}(r, f, z, tl, {qv}, {hv}y))

'''
    if name=='first': continue
    body+=f'''def Taken.{name}(+f: R.Fix, t: L.Taken, +x: L.Line, {qp}) -> Type:
  match t:
    case L.Taken{{+y, +q}}:
      Mn.Ok(f, y, {row(k,order)}) & Young(x, y)

def done.{name}(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, {qp}, y: Young(x, z), s: Went.{name}(f, g, z, Nil{{}}, {qv})) -> Taken.{name}(f, L.Went.done(g), x, {qv}):
  match g s:
    case L.Went{{+v, +r}} Tuple{{a, d}}:
      Tuple{{a, Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), {OUT}, y, d)}}

def late.{name}(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, {qp}, {hz}s: Went.{name}(f, g, x, List.reverse(&2, U32, late), {qv})) -> Taken.{name}(f, L.Went.late(g, late, {W}, {OUT}), x, {qv}):
  match g s:
    case L.Went{{+v, Nil{{}}}} Tuple{{a, d}}:
      done.{name}(f, L.Line.go(List.reverse(&2, U32, late), {W}, {OUT}, v), x, v, {qv}, d, go.{name}(List.reverse(&2, U32, late), f, v, Nil{{}}, {qv}, {hv}(%Equal.sym(L.Us(), List.append(&2, U32, List.reverse(&2, U32, late), Nil{{}}), List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Mn.Ok(f, v, {row(k,'_')}); a)))
    case L.Went{{+v, Con{{+c0, +r}}}} Tuple{{a, d}}:
      Tuple{{a, d}}

def queue.{name}(+q: L.Queue, +f: R.Fix, +x: L.Line, {qp}, {hz}x1: Mn.Ok(f, x, {row(k,order)})) -> Taken.{name}(f, L.Line.queue(q, x, {W}, {OUT}), x, {qv}):
  match q:
    case L.Queue{{+todo, +late}}:
      late.{name}(f, L.Line.go(todo, {W}, {OUT}, x), late, x, {qv}, {hv}go.{name}(todo, f, x, List.reverse(&2, U32, late), {qv}, {hv}x1))

def queue.if.{name}(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, {qp}, {hz}x1: Mn.Ok(f, x, {row(k,order)})) -> Taken.{name}(f, L.Line.queue.if(b, q, x, {W}, {OUT}), x, {qv}):
  match b:
    case True{{}}:
      queue.{name}(q, f, x, {qv}, {hv}x1)
    case False{{}}:
      Tuple{{x1, {{==}}}}

'''
open('message_line.tpl','w').write(head+body)
