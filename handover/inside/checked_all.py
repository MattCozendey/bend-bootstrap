# makes src/Compiler/Native/proofs/checked_all.bend: the run that keeps the rule by which everything is allowed is the plain run. Run it from the root of the repo: python3 handover/inside/checked_all.py
M='Maybe<&2, %s>'; W='Nt.Wd'; WS='List<&2, Nt.Wd>'
one={'word':(M%W,W),'words':(M%WS,WS),'state':(M%'Nt.State','Nt.State'),'place':(M%'Nt.Place','Nt.Place'),'adr':(M%'Nat','Nat'),'code':(M%'Nt.Ins','Nt.Ins')}
odd='ptr{_, _, _, _} ctor{_} odd{_} lab{_} rfl{} opq{} nil{} nat{_} u32{_} fun{_} exp{_} none{} hdr{_, _} fwd{_} adr{_} arr{_, _, _, _} flat{_, _} slot{_, _} raw{_}'.replace(', ',',').split()
out=[]; o=out.append
def by(k,T,F,P2,x):  # the scrutinee in two ways
    o(f'def by.{k}(+a: {T}, +b: {T}, +e: {{a == b : {T}}}, -f: {F}, -g: {F}, next: {x}) -> {{Nt.Res.{k}(a, f) == Nt.Res.{k}(b, g) : Nt.Res}}:\n  %e : {{Nt.Res.{k}(a, f) == Nt.Res.{k}(_, g) : Nt.Res}}\n  same.{k}(a, f, g, next)\n')
for k,(T,x) in one.items():
    nx=f'@+x: {x} -> {{f(x) == g(x) : Nt.Res}}'; F=f'{x} -> Nt.Res'
    o(f'def same.{k}(w: {T}, -f: {F}, -g: {F}, next: {nx}) -> {{Nt.Res.{k}(w, f) == Nt.Res.{k}(w, g) : Nt.Res}}:\n  match w:\n    case Some{{+x}}:\n      next(x)\n    case None{{}}:\n      {{==}}\n')
    by(k,T,F,None,nx)
    o(f'def in.{k}(w: {T}, -P: {x} -> Data, -Q: {x} -> Data, h: P.In.{k}(w, P), next: @+x: {x} -> P(x) -> Q(x)) -> P.In.{k}(w, Q):\n  match w:\n    case Some{{+x}}:\n      next(x)(h)\n    case None{{}}:\n      h\n')
    o(f'def to.{k}(+a: {T}, +b: {T}, +e: {{b == a : {T}}}, -P: {x} -> Data, -Q: {x} -> Data, h: P.In.{k}(a, P), next: @+x: {x} -> P(x) -> Q(x)) -> P.In.{k}(b, Q):\n  %Equal.sym({T}, b, a, e) : P.In.{k}(_, Q)\n  in.{k}(a, P, Q, h, next)\n')
two='@+w: Nt.Wd -> @+s: Nt.State -> {f(w)(s) == g(w)(s) : Nt.Res}'; F2='Nt.Wd -> Nt.State -> Nt.Res'
o(f'def same.made(r: Nt.Made, -f: {F2}, -g: {F2}, next: {two}) -> {{Nt.Res.made(r, f) == Nt.Res.made(r, g) : Nt.Res}}:\n  match r:\n    case Nt.Made{{+w, +s}}:\n      next(w)(s)\n    case Nt.Made.wrong{{}}:\n      {{==}}\n')
by('made','Nt.Made',F2,None,two)
rs=''.join(f'    case Nt.Res.{c}{{}}:\n      {{==}}\n' for c in('trap','wrong','more'))
o(f'def same.then(r: Nt.Res, -f: {F2}, -g: {F2}, next: {two}) -> {{Nt.Res.then(r, f) == Nt.Res.then(r, g) : Nt.Res}}:\n  match r:\n    case Nt.Res.ret{{+w, +s}}:\n      next(w)(s)\n{rs}')
by('then','Nt.Res',F2,None,two)
o(f'def same.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: {F2}, -g: {F2}, next: {{f(w)(s) == g(w)(s) : Nt.Res}}) -> {{Nt.Res.need.if(b, w, s, f) == Nt.Res.need.if(b, w, s, g) : Nt.Res}}:\n  match b:\n    case Some{{True{{}}}}:\n      {{==}}\n    case Some{{False{{}}}}:\n      next\n    case None{{}}:\n      {{==}}\n')
o(f'def same.need(r: Nt.Res, -f: {F2}, -g: {F2}, next: {two}) -> {{Nt.Res.need(r, f) == Nt.Res.need(r, g) : Nt.Res}}:\n  match r:\n    case Nt.Res.ret{{+w, +s}}:\n      same.need.if(Nt.Test.run(Nt.Test.none{{}}, w, w), w, s, f, g, next(w)(s))\n{rs}')
by('need','Nt.Res',F2,None,two)
F3='Unit -> Nt.Res'; T='Maybe<&2, Bool>'
o(f'def same.if(b: {T}, -f: {F3}, -g: {F3}, -F: {F3}, -G: {F3}, yes: {{f(Unit{{}}) == F(Unit{{}}) : Nt.Res}}, no: {{g(Unit{{}}) == G(Unit{{}}) : Nt.Res}}) -> {{Nt.Res.if(b, f, g) == Nt.Res.if(b, F, G) : Nt.Res}}:\n  match b:\n    case Some{{True{{}}}}:\n      yes\n    case Some{{False{{}}}}:\n      no\n    case None{{}}:\n      {{==}}\n')
o(f'def by.if(+a: {T}, +b: {T}, +e: {{a == b : {T}}}, -f: {F3}, -g: {F3}, -F: {F3}, -G: {F3}, yes: {{f(Unit{{}}) == F(Unit{{}}) : Nt.Res}}, no: {{g(Unit{{}}) == G(Unit{{}}) : Nt.Res}}) -> {{Nt.Res.if(a, f, g) == Nt.Res.if(b, F, G) : Nt.Res}}:\n  %e : {{Nt.Res.if(a, f, g) == Nt.Res.if(_, F, G) : Nt.Res}}\n  same.if(a, f, g, F, G, yes, no)\n')
FW='Nt.Wd -> Nt.Res'; MW=M%W
o(f'def same.fix(b: {T}, w: {MW}, -f: {FW}, -g: {F3}, -F: {FW}, -G: {F3}, yes: @+x: Nt.Wd -> {{f(x) == F(x) : Nt.Res}}, no: {{g(Unit{{}}) == G(Unit{{}}) : Nt.Res}}) -> {{Nt.Res.fix(b, w, f, g) == Nt.Res.fix(b, w, F, G) : Nt.Res}}:\n  match b:\n    case Some{{True{{}}}}:\n      same.word(w, f, F, yes)\n    case Some{{False{{}}}}:\n      no\n    case None{{}}:\n      {{==}}\n')
o(f'def by.fix(+a: {T}, +b: {T}, +e: {{a == b : {T}}}, +v: {MW}, +w: {MW}, +d: {{v == w : {MW}}}, -f: {FW}, -g: {F3}, -F: {FW}, -G: {F3}, yes: @+x: Nt.Wd -> {{f(x) == F(x) : Nt.Res}}, no: {{g(Unit{{}}) == G(Unit{{}}) : Nt.Res}}) -> {{Nt.Res.fix(a, v, f, g) == Nt.Res.fix(b, w, F, G) : Nt.Res}}:\n  %e : {{Nt.Res.fix(a, v, f, g) == Nt.Res.fix(_, w, F, G) : Nt.Res}}\n  %d : {{Nt.Res.fix(a, v, f, g) == Nt.Res.fix(a, _, F, G) : Nt.Res}}\n  same.fix(a, v, f, g, F, G, yes, no)\n')
none=''.join(f'    case Some{{Nt.Wd.{c}}}:\n      {{==}}\n' for c in odd)
o(f'def same.num(w: {MW}, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, next: @+x: Nat -> {{f(x) == g(x) : Nt.Res}}) -> {{Nt.Res.num(w, f) == Nt.Res.num(w, g) : Nt.Res}}:\n  match w:\n    case Some{{Nt.Wd.num{{+x}}}}:\n      next(x)\n    case Some{{Nt.Wd.word{{_, _}}}}:\n      {{==}}\n{none}    case None{{}}:\n      {{==}}\n')
by('num',MW,'Nat -> Nt.Res',None,'@+x: Nat -> {f(x) == g(x) : Nt.Res}')
FB='Word(8n) -> Nt.Res'; NB='@+x: Word(8n) -> {f(x) == g(x) : Nt.Res}'
o(f'def same.byte.n(n: Nat, +b: Word(n), -f: {FB}, -g: {FB}, next: {NB}) -> {{Nt.Res.byte(Some{{Nt.Wd.word{{n, b}}}}, f) == Nt.Res.byte(Some{{Nt.Wd.word{{n, b}}}}, g) : Nt.Res}}:\n  match n b:\n'+''.join(f'    case {i}n _:\n      {{==}}\n' for i in range(8))+'    case 8n +b0:\n      next(b0)\n    case 9n+_ _:\n      {==}\n')
o(f'def same.byte(w: {MW}, -f: {FB}, -g: {FB}, next: {NB}) -> {{Nt.Res.byte(w, f) == Nt.Res.byte(w, g) : Nt.Res}}:\n  match w:\n    case Some{{Nt.Wd.word{{+n, +b}}}}:\n      same.byte.n(n, b, f, g, next)\n    case Some{{Nt.Wd.num{{_}}}}:\n      {{==}}\n{none}    case None{{}}:\n      {{==}}\n')
by('byte',MW,FB,None,NB)
# what comes next, for Passes
D2='Nt.Wd -> Nt.State -> Data'; n2='@+w: Nt.Wd -> @+s: Nt.State -> P(w)(s) -> Q(w)(s)'
o(f'def in.made(r: Nt.Made, -P: {D2}, -Q: {D2}, h: P.In.made(r, P), next: {n2}) -> P.In.made(r, Q):\n  match r:\n    case Nt.Made{{+w, +s}}:\n      next(w)(s)(h)\n    case Nt.Made.wrong{{}}:\n      h\n')
o(f'def to.made(+a: Nt.Made, +b: Nt.Made, +e: {{b == a : Nt.Made}}, -P: {D2}, -Q: {D2}, h: P.In.made(a, P), next: {n2}) -> P.In.made(b, Q):\n  %Equal.sym(Nt.Made, b, a, e) : P.In.made(_, Q)\n  in.made(a, P, Q, h, next)\n')
rh=''.join(f'    case Nt.Res.{c}{{}}:\n      h\n' for c in('trap','wrong','more'))
o(f'def in.then(r: Nt.Res, -P: {D2}, -Q: {D2}, h: P.In.then(r, P), next: {n2}) -> P.In.then(r, Q):\n  match r:\n    case Nt.Res.ret{{+w, +s}}:\n      next(w)(s)(h)\n{rh}')
o(f'def to.then(+a: Nt.Res, +b: Nt.Res, +e: {{b == a : Nt.Res}}, -P: {D2}, -Q: {D2}, h: P.In.then(a, P), next: {n2}) -> P.In.then(b, Q):\n  %Equal.sym(Nt.Res, b, a, e) : P.In.then(_, Q)\n  in.then(a, P, Q, h, next)\n')
DU='Unit -> Data'
o(f'def in.if(b: {T}, -P: {DU}, -Q: {DU}, -P2: {DU}, -Q2: {DU}, h: P.In.if(b, P, Q), yes: P(Unit{{}}) -> P2(Unit{{}}), no: Q(Unit{{}}) -> Q2(Unit{{}})) -> P.In.if(b, P2, Q2):\n  match b:\n    case Some{{True{{}}}}:\n      yes(h)\n    case Some{{False{{}}}}:\n      no(h)\n    case None{{}}:\n      h\n')
o(f'def to.if(+a: {T}, +b: {T}, +e: {{b == a : {T}}}, -P: {DU}, -Q: {DU}, -P2: {DU}, -Q2: {DU}, h: P.In.if(a, P, Q), yes: P(Unit{{}}) -> P2(Unit{{}}), no: Q(Unit{{}}) -> Q2(Unit{{}})) -> P.In.if(b, P2, Q2):\n  %Equal.sym({T}, b, a, e) : P.In.if(_, P2, Q2)\n  in.if(a, P, Q, P2, Q2, h, yes, no)\n')

for k,x,mk in (('byte','Word(8n)','Nt.Wd.word{8n, n}'),('num','Nat','Nt.Wd.num{n}')):
    o(f'def to.{k}(+a: {MW}, +b: {MW}, +e: {{b == a : {MW}}}, -P: {x} -> Data, -Q: {x} -> Data, h: P.In.{k}(a, P), next: @+x: {x} -> P(x) -> Q(x)) -> P.In.{k}(b, Q):\n  (+n, (d, i)) = h\n  (n, (Equal.trans({MW}, b, a, Some{{{mk}}}, e, d), next(n)(i)))\n')
o(f'def to.need(+a: Nt.Res, +b: Nt.Res, +e: {{b == a : Nt.Res}}, -P: {D2}, -Q: {D2}, h: P.In.need(a, P), next: {n2}) -> P.In.need(b, Q):\n  (+w, (+s, (d, (t, i)))) = h\n  (w, (s, (Equal.trans(Nt.Res, b, a, Nt.Res.ret{{w, s}}, e, d), (t, next(w)(s)(i)))))\n')
DW='Nt.Wd -> Data'
o(f'def in.fix(b: {T}, w: {MW}, -P: {DW}, -Q: {DU}, -P2: {DW}, -Q2: {DU}, h: P.In.fix(b, w, P, Q), yes: @+x: Nt.Wd -> P(x) -> P2(x), no: Q(Unit{{}}) -> Q2(Unit{{}})) -> P.In.fix(b, w, P2, Q2):\n  match b:\n    case Some{{True{{}}}}:\n      in.word(w, P, P2, h, yes)\n    case Some{{False{{}}}}:\n      no(h)\n    case None{{}}:\n      h\n')
o(f'def to.fix(+a: {T}, +b: {T}, +e: {{b == a : {T}}}, +v: {MW}, +w: {MW}, +d: {{w == v : {MW}}}, -P: {DW}, -Q: {DU}, -P2: {DW}, -Q2: {DU}, h: P.In.fix(a, v, P, Q), yes: @+x: Nt.Wd -> P(x) -> P2(x), no: Q(Unit{{}}) -> Q2(Unit{{}})) -> P.In.fix(b, w, P2, Q2):\n  %Equal.sym({T}, b, a, e) : P.In.fix(_, w, P2, Q2)\n  %Equal.sym({MW}, w, v, d) : P.In.fix(a, _, P2, Q2)\n  in.fix(a, v, P, Q, P2, Q2, h, yes, no)\n')
SA='+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop'
o(f'def alt(b: Bool, -A: Data, -B: Data, -C: Data, h: P.Pick(b, A, B), next: B -> C) -> P.Pick(b, A, C):\n  match b:\n    case True{{}}:\n      h\n    case False{{}}:\n      next(h)\n')
o(f'def to.enter({SA}, -P: Nt.Ins -> Data, -Q: Nt.Ins -> Data, h: P.Enter(p, f, ws, s, fs, g, P), next: @+b: Nt.Ins -> P(b) -> Q(b)) -> P.Enter(p, f, ws, s, fs, g, Q):\n  (+b, (e, (+k, i))) = h\n  (b, (e, (k, alt(k, {{P.Stop{{p, f, ws, s}} == g : P.Stop}}, P(b), Q(b), i, next(b)))))\n')
FI='Nt.Ins -> Nt.Res'; NI='@+x: Nt.Ins -> {f(x) == g(x) : Nt.Res}'
o(f'def same.goto.if(ok: Bool, +c: Nt.Ins, -f: {FI}, -g: {FI}, next: {NI}) -> {{Nt.Res.goto.if(ok, c, f) == Nt.Res.goto.if(ok, c, g) : Nt.Res}}:\n  match ok:\n    case True{{}}:\n      next(c)\n    case False{{}}:\n      {{==}}\n')
o(f'def same.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -f: {FI}, -g: {FI}, next: {NI}) -> {{Nt.Res.goto(d, n, f) == Nt.Res.goto(d, n, g) : Nt.Res}}:\n  match d:\n    case Some{{Nt.Fun{{_, +m, +c}}}}:\n      same.goto.if(Nat.is_eq(m, n), c, f, g, next)\n    case None{{}}:\n      {{==}}\n')
o('''# Expressions
# -----------

def ok(+x: Nat) -> {Ck.Ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : {Bool.or(Bool.and(_, True{}), False{}) == True{} : Bool}
  {==}

def put.ok(+x: Nat) -> {Ck.Put.ok(All(), x) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def mem.load(+m: P.Wds(), +pg: Nat, +w: Nt.Wd, +i: Nat) -> {Ck.Mem.load(All(), m, pg, w, i) == Nt.Mem.load(m, pg, w, i) : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Ck.Ok(All(), Ck.Adr(w, i)), True{}, ok(Ck.Adr(w, i))) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, pg, w, i), None{}) == Nt.Mem.load(m, pg, w, i) : Maybe<&2, Nt.Wd>}
  {==}

def load(w: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat, +i: Nat) -> {Ck.Exp.load.run(All(), m, pg, w, i) == Nt.Exp.load.run(m, pg, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      mem.load(m, pg, x, i)
    case None{}:
      {==}
''')
allw=['num{_}','word{_, _}']+odd
o('def field.if(ok: Bool, w: Nt.Wd, +m: P.Wds(), +pg: Nat, +i: Nat) -> {Ck.Exp.field.if(All(), ok, m, pg, w, i) == Nt.Exp.field.if(ok, m, pg, w, i) : Maybe<&2, Nt.Wd>}:\n  match ok w:\n'+'    case True{} Nt.Wd.ptr{+t, +d, +a, +u}:\n      mem.load(m, pg, Nt.Wd.ptr{t, d, a, u}, i)\n'+''.join(f'    case True{{}} Nt.Wd.{c}:\n      {{==}}\n' for c in allw if c[:3]!='ptr')+'    case False{} _:\n      {==}\n')
o('''def field(w: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat, +k: List<&2, Word(8n)>, +i: Nat) -> {Ck.Exp.field.run(All(), m, pg, k, w, i) == Nt.Exp.field.run(m, pg, k, w, i) : Maybe<&2, Nt.Wd>}:
  match w:
    case Some{+x}:
      field.if(Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), x, m, pg, i)
    case None{}:
      {==}

def byte.at(p: Nt.Place, +m: P.Wds(), +pg: Nat) -> {Ck.Mem.byte(All(), m, pg, p) == Nt.Mem.byte(m, pg, p) : Maybe<&2, Nt.Wd>}:
  match p:
    case Nt.Place{+a, +i}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Nt.Raw.get(z, i), Ck.Mem.load(All(), m, pg, Nt.Wd.adr{a}, 0n), Nt.Mem.load(m, pg, Nt.Wd.adr{a}, 0n), mem.load(m, pg, Nt.Wd.adr{a}, 0n))
''')
o('def byte.of(b: Maybe<&2, Nt.Wd>, +a: Nat, +m: P.Wds(), +pg: Nat) -> {Ck.Exp.byte.run(All(), m, pg, Some{Nt.Wd.adr{a}}, b) == Nt.Exp.byte.run(m, pg, Some{Nt.Wd.adr{a}}, b) : Maybe<&2, Nt.Wd>}:\n  match b:\n    case Some{Nt.Wd.num{+n}}:\n      byte.at(Nt.Place.of(n, a), m, pg)\n'+''.join(f'    case Some{{Nt.Wd.{c}}}:\n      {{==}}\n' for c in allw[1:])+'    case None{}:\n      {==}\n')
o('def byte(a: Maybe<&2, Nt.Wd>, +b: Maybe<&2, Nt.Wd>, +m: P.Wds(), +pg: Nat) -> {Ck.Exp.byte.run(All(), m, pg, a, b) == Nt.Exp.byte.run(m, pg, a, b) : Maybe<&2, Nt.Wd>}:\n  match a:\n    case Some{Nt.Wd.adr{+n}}:\n      byte.of(b, n, m, pg)\n'+''.join(f'    case Some{{Nt.Wd.{c}}}:\n      {{==}}\n' for c in allw if c!='adr{_}')+'    case None{}:\n      {==}\n')
X=lambda e:f'Ck.Exp.run(All(), {e}, ls, m, gs, pg)'; Y=lambda e:f'Nt.Exp.run({e}, ls, m, gs, pg)'; MU='Maybe<&2, Nt.Wd>'; R=lambda e:f'exp({e}, ls, m, gs, pg)'
def rw(es,l,r):  # {l(..) == r : MU} by rewriting each checked value to the plain one
    t=''; done=[]
    for i,e in enumerate(es):
        args=[Y(x) for x in es[:i]]+['_']+[X(x) for x in es[i+1:]]
        t+=f'      %Equal.sym({MU}, {X(e)}, {Y(e)}, {R(e)}) : {{{l(args)} == {r} : {MU}}}\n'
    return t
def case(pat,es,l,last):
    r=l([Y(x) for x in es]).replace('Ck.Exp.','Nt.Exp.').replace('.run(All(), ','.run(')
    return f'    case Nt.Exp.{pat}:\n'+rw(es,l,r)+f'      {last}\n'
o('def exp(e: Nt.Exp, +ls: P.Wds(), +m: P.Wds(), +gs: P.Wds(), +pg: Nat) -> {Ck.Exp.run(All(), e, ls, m, gs, pg) == Nt.Exp.run(e, ls, m, gs, pg) : Maybe<&2, Nt.Wd>}:\n  match e:\n    case Nt.Exp.loc{_}:\n      {==}\n    case Nt.Exp.imm{_}:\n      {==}\n    case Nt.Exp.reg{_}:\n      {==}\n'
 +case('load{+x, +i}',['x'],lambda a:f'Ck.Exp.load.run(All(), m, pg, {a[0]}, i)',f'load({Y("x")}, m, pg, i)')
 +case('field{+k, +x, +i}',['x'],lambda a:f'Ck.Exp.field.run(All(), m, pg, k, {a[0]}, i)',f'field({Y("x")}, m, pg, k, i)')
 +case('byte{+x, +y}',['x','y'],lambda a:f'Ck.Exp.byte.run(All(), m, pg, {a[0]}, {a[1]})',f'byte({Y("x")}, {Y("y")}, m, pg)')
 +case('op{+o, +x, +y}',['x','y'],lambda a:f'Nt.Exp.op.run(o, {a[0]}, {a[1]})','{==}')
 +case('if{+o, +x, +y, +a, +b}',['x','y','a','b'],lambda a:f'Nt.Exp.if.run(Nt.Exp.test.run(o, {a[0]}, {a[1]}), {a[2]}, {a[3]})','{==}'))
MW2='Maybe<&2, List<&2, Nt.Wd>>'
o(f'def exps(es: List<&2, Nt.Exp>, +ls: P.Wds(), +m: P.Wds(), +gs: P.Wds(), +pg: Nat) -> {{Ck.Exp.runs(All(), es, ls, m, gs, pg) == Nt.Exp.runs(es, ls, m, gs, pg) : {MW2}}}:\n  match es:\n    case Nil{{}}:\n      {{==}}\n    case Con{{+e, +rest}}:\n      %Equal.sym({MU}, {X("e")}, {Y("e")}, {R("e")}) : {{Nt.Wds.cons(_, Ck.Exp.runs(All(), rest, ls, m, gs, pg)) == Nt.Wds.cons({Y("e")}, Nt.Exp.runs(rest, ls, m, gs, pg)) : {MW2}}}\n      %Equal.sym({MW2}, Ck.Exp.runs(All(), rest, ls, m, gs, pg), Nt.Exp.runs(rest, ls, m, gs, pg), exps(rest, ls, m, gs, pg)) : {{Nt.Wds.cons({Y("e")}, _) == Nt.Wds.cons({Y("e")}, Nt.Exp.runs(rest, ls, m, gs, pg)) : {MW2}}}\n      {{==}}\n')
o('''# The state
# ---------

def E(s: Nt.State, +e: Nt.Exp, +ls: P.Wds()) -> {Ck.State.exp(All(), s, e, ls) == Nt.State.exp(s, e, ls) : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pg, _, _}:
      exp(e, ls, m, gs, pg)

def Es(s: Nt.State, +es: List<&2, Nt.Exp>, +ls: P.Wds()) -> {Ck.State.exps(All(), s, es, ls) == Nt.State.exps(s, es, ls) : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{+m, +gs, +pg, _, _}:
      exps(es, ls, m, gs, pg)

def Te(+s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: P.Wds()) -> {Ck.State.test(All(), s, o, x, y, ls) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), E(s, x, ls)) : {Nt.Exp.test.run(o, _, Ck.State.exp(All(), s, y, ls)) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, y, ls), Nt.State.exp(s, y, ls), E(s, y, ls)) : {Nt.Exp.test.run(o, Nt.State.exp(s, x, ls), _) == Nt.State.test(s, o, x, y, ls) : Maybe<&2, Bool>}
  {==}

def Pl(+s: Nt.State, +a: Nt.Exp, +x: Nt.Exp, +ls: P.Wds()) -> {Nt.Wd.place(Ck.State.exp(All(), s, a, ls), Ck.State.exp(All(), s, x, ls)) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, a, ls), Nt.State.exp(s, a, ls), E(s, a, ls)) : {Nt.Wd.place(_, Ck.State.exp(All(), s, x, ls)) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Ck.State.exp(All(), s, x, ls), Nt.State.exp(s, x, ls), E(s, x, ls)) : {Nt.Wd.place(Nt.State.exp(s, a, ls), _) == Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)) : Maybe<&2, Nt.Place>}
  {==}

def St(+s: Nt.State, +a: Nat, +w: Nt.Wd) -> {Ck.State.store(All(), s, a, w) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Ck.Put.ok(All(), a), True{}, put.ok(a)) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == Nt.State.store(s, a, w) : Maybe<&2, Nt.State>}
  {==}

def put.of(w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> {Ck.State.put.of(All(), w, s, a) == Nt.State.put.of(w, s, a) : Maybe<&2, Nt.State>}:
  match w:
    case Some{+x}:
      St(s, a, x)
    case None{}:
      {==}

def Pu(+s: Nt.State, p: Nt.Place, +b: Word(8n)) -> {Ck.State.put(All(), s, p, b) == Nt.State.put(s, p, b) : Maybe<&2, Nt.State>}:
  match p:
    case Nt.Place{+a, +i}:
      put.of(Nt.Raw.put(i, Nt.State.get(s, a), b), s, a)

def puts(n: Nat, +a: Nat) -> {Ck.Puts.ok(All(), a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bool, Ck.Put.ok(All(), Nat.add(p, a)), True{}, put.ok(Nat.add(p, a))) : {Bool.and(_, Ck.Puts.ok(All(), a, p)) == True{} : Bool}
      puts(p, a)

def Ce(+s: Nt.State, +t: Nt.Cell, +ws: P.Wds()) -> {Ck.State.cell(All(), s, t, ws) == Nt.State.cell(s, t, ws) : Nt.Made}:
  %Equal.sym(Bool, Ck.Puts.ok(All(), Ck.State.next(s), List.length(&2, Nt.Wd, ws)), True{}, puts(List.length(&2, Nt.Wd, ws), Ck.State.next(s))) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == Nt.State.cell(s, t, ws) : Nt.Made}
  {==}
''')
# the run. k: a run with the code d, in both ways
C=lambda n,d,l,s:f'Ck.Ins.run(All(), {n}, {d}, {l}, {s}, fs)'; N=lambda n,d,l,s:f'Nt.Ins.run({n}, {d}, {l}, {s}, fs)'
CE=lambda e:f'Ck.State.exp(All(), s, {e}, ls)'; NE=lambda e:f'Nt.State.exp(s, {e}, ls)'
CS='Ck.State.exps(All(), s, es, ls)'; NS='Nt.State.exps(s, es, ls)'; TT=('Ck.State.test(All(), s, o, x, y, ls)','Nt.State.test(s, o, x, y, ls)')
SN='Nt.Wds.snoc(ls, w)'
def L(k):  # leaf: runs or passes
    pass
FC='Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws))'; FJ='Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))'
def gen(kind):
    run=kind=='run'
    A=(lambda n,d,l,s:C(n,d,l,s)) if run else (lambda n,d,l,s:f'P.Passes({n}, {d}, {l}, {s}, fs, g)')
    B=(lambda n,d,l,s:N(n,d,l,s)) if run else (lambda n,d,l,s:f'Pc.Passes(All(), {n}, {d}, {l}, {s}, fs, g)')
    G='Nt.Res.' if run else 'P.In.'; rec='run' if run else 'passes'
    # node: (combinator, checked scrutinee, plain scrutinee, equation, binders, body); body: node or leaf (n,d,l,s)
    def text(t,side):
        if t[0]=='leaf': return (A if side==0 else B)(*t[1])
        if t[0]=='more': return 'Nt.Res.more{}' if run else 'Empty'
        if t[0]=='enter': return f'P.Enter(p, f, ws, s, fs, g, b => {(A,B)[side]("p","b","ws","s")})'
        k,c,n,e,bs,body=t[:6]
        scr=(c if side==0 else n) if run else (n if side==0 else c)
        fun=' => '.join(bs)+' => '+text(body,side)
        if k in('if','fix'):
            extra=''
            if k=='fix': v=t[7]; extra=', '+((v[0] if side==0 else v[1]) if run else (v[1] if side==0 else v[0]))
            return f'{G}{k}({scr}{extra}, {fun}, _ => {text(t[6],side)})'
        return f'{G}{k}({scr}, {fun})'
    def fn(bs,body,side): return ' => '.join(bs)+' => '+text(body,side)
    def prf(t):
        if t[0]=='leaf': n,d,l,s=t[1]; return f'{rec}({n}, {d}, {l}, {s}, fs'+(')' if run else ', g, h0)')
        if t[0]=='more': return '{==}' if run else 'h0'
        if t[0]=='enter': return f'to.enter(p, f, ws, s, fs, g, b => {A("p","b","ws","s")}, b => {B("p","b","ws","s")}, h0, +b => h0 => passes(p, b, ws, s, fs, g, h0))'
        k,c,n,e,bs,body=t[:6]
        plus=' => '.join('+'+b.lstrip('+') for b in bs)+' => '
        ab=f'{c}, {n}, {e}' if run else f'{n}, {c}, {e}'
        if k in('if','fix'):
            ex=''
            if k=='fix': v=t[7]; ex=', '+(f'{v[0]}, {v[1]}, {v[2]}' if run else f'{v[1]}, {v[0]}, {v[2]}')
            f0=fn(bs,body,0); g0='_ => '+text(t[6],0); f1=fn(bs,body,1); g1='_ => '+text(t[6],1)
            y=prf(body) if k=='if' and run else (plus if k=='fix' else '')+('h0 => ' if not run else '')+prf(body)
            z=('' if run else 'h0 => ')+prf(t[6])
            return f'{"by" if run else "to"}.{k}({ab}{ex}, {f0}, {g0}, {f1}, {g1}, '+('' if run else 'h0, ')+f'{y}, {z})'
        return f'{"by" if run else "to"}.{k}({ab}, {fn(bs,body,0)}, {fn(bs,body,1)}, '+('' if run else 'h0, ')+plus+('' if run else 'h0 => ')+prf(body)+')'
    ex=lambda e,bs,b:('word',CE(e),NE(e),f'E(s, {e}, ls)',bs,b)
    lf=lambda n,d,l,s:('leaf',(n,d,l,s))
    same=lambda k,x,bs,b:(k,x,x,'{==}',bs,b)
    exs=lambda b:('words',CS,NS,'Es(s, es, ls)',['+ws'],b)
    cg=lambda k,h,x,y,ty,q:f'Equal.cong(Maybe<&2, Nt.Wd>, {ty}, z => {h}, {x}, {y}, {q})'
    def under(k,h,e,ty,bs,b):  # a function h of a value
        return (k,h.replace('@',CE(e)),h.replace('@',NE(e)),cg(k,h.replace('@','z'),CE(e),NE(e),ty,f'E(s, {e}, ls)'),bs,b)
    num=lambda gr,b:('num',CE('e'),NE('e'),'E(s, e, ls)',['k'],same('made',gr,['w','s2'],b))
    call=lambda k,b:exs(same('code',FC,['b'],(k,C('p','b','ws','s'),N('p','b','ws','s'),'run(p, b, ws, s, fs)',['w','s2'],b)))
    T3='Te(s, o, x, y, ls)'; V=(CE('a'),NE('a'),'E(s, a, ls)')
    cases=[
     ('+n0 Nt.Ins.let{+e, +d}',ex('e',['w'],lf('n0','d',SN,'s'))),
     ('+n0 Nt.Ins.if{+o, +x, +y, +a, +b}',('if',TT[0],TT[1],T3,['_'],lf('n0','a','ls','s'),lf('n0','b','ls','s'))),
     ('+n0 Nt.Ins.cell{+t, +es, +d}',('words',CS,NS,'Es(s, es, ls)',['ws'],('made','Ck.State.cell(All(), s, t, ws)','Nt.State.cell(s, t, ws)','Ce(s, t, ws)',['w','s2'],lf('n0','d',SN,'s2')))),
     ('+n0 Nt.Ins.store{+a, +i, +e, +d}',under('adr','Nt.Wd.plus(@, i)','a','Maybe<&2, Nat>',['b'],ex('e',['w'],('state','Ck.State.store(All(), s, b, w)','Nt.State.store(s, b, w)','St(s, b, w)',['s2'],lf('n0','d','ls','s2'))))),
     ('+n0 Nt.Ins.set{+i, +e, +d}',ex('e',['w'],lf('n0','d','ls','Nt.State.set(s, i, w)'))),
     ('+n0 Nt.Ins.put{+a, +x, +e, +d}',('place',f'Nt.Wd.place({CE("a")}, {CE("x")})',f'Nt.Wd.place({NE("a")}, {NE("x")})','Pl(s, a, x, ls)',['q'],('byte',CE('e'),NE('e'),'E(s, e, ls)',['b'],('state','Ck.State.put(All(), s, q, b)','Nt.State.put(s, q, b)','Pu(s, q, b)',['s2'],lf('n0','d','ls','s2'))))),
     ('+n0 Nt.Ins.grow{+e, +d}',num('Nt.State.grow(s, k)',lf('n0','d',SN,'s2'))),
     ('+n0 Nt.Ins.flat_grow{+e, +d}',num('Nt.State.flat.grow(s, k)',lf('n0','d',SN,'s2'))),
     ('+n0 Nt.Ins.flat_get{+e, +d}',under('word','Nt.Flat.get(Nt.State.flat(s), @)','e',MU,['w'],lf('n0','d',SN,'s'))),
     ('+n0 Nt.Ins.flat_set{+a, +e, +d}',ex('e',['w'],under('state','Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), @, w), s)','a','Maybe<&2, Nt.State>',['s2'],lf('n0','d','ls','s2')))),
     ('0n Nt.Ins.call{+f, +es, +d}',None),
     ('1n+(+p) Nt.Ins.call{+f, +es, +d}',call('then',lf('1n+p','d',SN,'s2'))),
     ('0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}',('fix',TT[0],TT[1],T3,['w'],lf('0n','d',SN,'s'),('more',),V)),
     ('1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}',('fix',TT[0],TT[1],T3,['w'],lf('1n+p','d',SN,'s'),call('need',lf('1n+p','d',SN,'s2')),V)),
     ('0n Nt.Ins.jump{+f, +es}',None)]
    CO=lambda q,x:q
    if run:
        cases+=[('1n+(+p) Nt.Ins.jump{+f, +es}',exs(same('code',FJ,['b'],lf('p','b','ws','s'))))]
    else:
        cases+=[('1n+(+p) Nt.Ins.jump{+f, +es}',exs(('enter',)))]
    t=''
    for pat,c in cases: t+=f'    case {pat}:\n      '+(('{==}' if run else 'h0') if c is None else prf(c))+'\n'
    t+='    case 0n Nt.Ins.goto{+i, +es}:\n      '+('{==}' if run else 'h0')+'\n    case 1n+(+p) Nt.Ins.goto{+i, +es}:\n      '
    if run:
        go=lambda K:f'Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => {K("p","b","ws","s")})'
        wd=lambda K,Z:f'Nt.Res.word({Z("i")}, +x => {go(K)})'
        t+=f'by.words({CS}, {NS}, Es(s, es, ls), +ws => {wd(C,CE)}, +ws => {wd(N,NE)}, +ws => by.word({CE("i")}, {NE("i")}, E(s, i, ls), +x => {go(C)}, +x => {go(N)}, +x => same.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => {C("p","b","ws","s")}, b => {N("p","b","ws","s")}, +b => run(p, b, ws, s, fs))))\n'
    else:
        en=lambda K:f'Sigma<&2, &2, Nt.Fn, f => P.And({{Nt.Wd.fn(x) == Some{{f}} : Maybe<&2, Nt.Fn>}}, P.Enter(p, f, ws, s, fs, g, b => {K("p","b","ws","s")}))>'
        wd=lambda K,Z:f'P.In.word({Z("i")}, x => {en(K)})'
        t+=f'to.words({NS}, {CS}, Es(s, es, ls), +ws => {wd(A,NE)}, +ws => {wd(B,CE)}, h0, +ws => h0 => to.word({NE("i")}, {CE("i")}, E(s, i, ls), x => {en(A)}, x => {en(B)}, h0, +x => \\{{Tuple: +f => \\{{Tuple: e => h0 => (f, (e, to.enter(p, f, ws, s, fs, g, b => {A("p","b","ws","s")}, b => {B("p","b","ws","s")}, h0, +b => h0 => passes(p, b, ws, s, fs, g, h0)))); \\{{}}}}; \\{{}}}}))\n'
    for n in('0n','1n+_'):
        t+=f'    case {n} Nt.Ins.ret{{+e}}:\n      '+(f'by.word({CE("e")}, {NE("e")}, E(s, e, ls), w => Nt.Res.ret{{w, s}}, w => Nt.Res.ret{{w, s}}, +w => {{==}})' if run else 'h0')+f'\n    case {n} Nt.Ins.trap{{}}:\n      '+('{==}' if run else 'h0')+'\n'
    return t
o('# The run\n# -------\n\n# LEMMA run\ndef run(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> {Ck.Ins.run(All(), n, c, ls, s, fs) == Nt.Ins.run(n, c, ls, s, fs) : Nt.Res}:\n  match n c:\n'+gen('run'))
o('# LEMMA passes\ndef passes(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: P.Passes(n, c, ls, s, fs, g)) -> Pc.Passes(All(), n, c, ls, s, fs, g):\n  match n c h:\n'+gen('passes').replace('g, h0)','g, h0)').replace('{+e}:\n      h0','{+e}:\n      h0'))
head='''# The rule that allows everything
# ================================
#
# LEMMA run: the run that keeps this rule (Rule.all of ./checked.bend) is the plain run. LEMMA passes: what the plain run passes, it passes too. So what the link says of each run that keeps a rule, it says of the plain one.
# Made by handover/inside/checked_all.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./checked.bend as Ck
import ./passes.bend as P
import ./checked_passes.bend as Pc

def All() -> Ck.Rule:
  Ck.Rule.all()

# What comes next
# ---------------

'''
import re
body='\n'.join(out)
# in passes, the pattern has the premise too
i=body.index('# LEMMA passes'); a,b=body[:i],body[i:]
b=re.sub(r'^    case (.*):$',r'    case \1 h0:',b,flags=re.M)
open('src/Compiler/Native/proofs/checked_all.bend','w').write(head+a+b)
