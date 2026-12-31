# makes src/Compiler/Native/proofs/checked_more.bend from checked_same.bend. Run it from the root of the repo: python3 handover/inside/checked_more.py
import re,sys
sys.dont_write_bytecode=True
from ck import called
s=open('src/Compiler/Native/proofs/checked_same.bend').read()
# a call may come to a mark in both runs, and the run of the whole code is the plain one in both; the other ways to a function are the same
fa=s.index('def none.or('); fb=s.index('# leg.bend, run'); FUNS="""def s.code(+fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n: Nat) -> Un(Nt.Ins, Nt.Fun.code(Ck.Plain.find(fs, f), n), Nt.Fun.code(Ck.Plain.find(fs, f), n)):
  Inr{{==}}

def s.named(+fs: List<&2, Nt.Fun>, m: Maybe<&2, Nt.Fn>) -> Un(Nt.Fun, Ck.Plain.named(fs, m), Ck.Plain.named(fs, m)):
  Inr{{==}}

def spots(+o: Ck.Rule, +o2: Ck.Rule, ps: List<&2, Sp.Spot>, +mo: More(o, o2), +h: {Ck.Spots.ok(o, ps) == True{} : Bool}) -> {Ck.Spots.ok(o2, ps) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+a, +n}, +r}:
      K.and.i(Ck.Puts.ok(o2, a, n), Ck.Spots.ok(o2, r), puts(o, o2, a, n, mo, K.and.l(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h)), spots(o, o2, r, mo, K.and.r(Ck.Puts.ok(o, a, n), Ck.Spots.ok(o, r), h)))

def m.pick(b: Bool, +r: Nt.Res) -> Sub(Bool.pick(Nt.Res, b, Nt.Res.wrong{}, Nt.Res.wrong{}), r):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inl{{==}}

# all is the run of the whole code from ws and s
def m.sub(+b: Bool, c: Bool, d: Bool, +all: Nt.Res, +r: Nt.Res, +r2: Nt.Res, h: Sub(r, r2), e: {b == True{} : Bool} -> {c == True{} : Bool}, +t: {Sm.Same(all, r) == d : Bool}) -> Sub(Bool.pick(Nt.Res, b && Sm.Same(all, r), r, Nt.Res.wrong{}), Bool.pick(Nt.Res, c && Sm.Same(all, r2), r2, Nt.Res.wrong{})):
  match h:
    case Inl{g}:
      %Equal.sym(Nt.Res, r, Nt.Res.wrong{}, g) : Sub(Bool.pick(Nt.Res, b && Sm.Same(all, _), _, Nt.Res.wrong{}), Bool.pick(Nt.Res, c && Sm.Same(all, r2), r2, Nt.Res.wrong{}))
      m.pick(b && Sm.Same(all, Nt.Res.wrong{}), Bool.pick(Nt.Res, c && Sm.Same(all, r2), r2, Nt.Res.wrong{}))
    case Inr{g}:
      %g : Sub(Bool.pick(Nt.Res, b && Sm.Same(all, r), r, Nt.Res.wrong{}), Bool.pick(Nt.Res, c && Sm.Same(all, _), _, Nt.Res.wrong{}))
      m.ok(b, c, Sm.Same(all, r), r, e)

def m.run(e: Maybe<&2, Bm.Entry>, +b: Bool, +c: Bool, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s)), k: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Ck.Mark.run(e, b, all, go), Ck.Mark.run(e, c, all, go2)):
  match e:
    case Some{Bm.Entry{+ws, +s}}:
      m.sub(b, c, all, go(ws)(s), go2(ws)(s), h(ws)(s), k)
    case None{}:
      Inl{{==}}

def call.if(b: Bool, +o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s))) -> Sub(Ck.Call.if(b, o, f, ws, s, all, go), Ck.Call.if(b, o2, f, ws, s, all, go2)):
  match b:
    case True{}:
      m.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o, Bm.Fn.writes(f, ws, s)), Ck.Spots.ok(o2, Bm.Fn.writes(f, ws, s)), all, go, go2, h, e => spots(o, o2, Bm.Fn.writes(f, ws, s), mo, e))
    case False{}:
      h(ws)(s)

def call(+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2), +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, go: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, go2: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Sub(go(ws)(s), go2(ws)(s))) -> Sub(Ck.Call.run(o, f, ws, s, all, go), Ck.Call.run(o2, f, ws, s, all, go2)):
  call.if(Ck.Is.bulk(f), o, o2, mo, f, ws, s, all, go, go2, h)

"""
FUNS=FUNS.replace('''def m.sub(+b: Bool, c: Bool, d: Bool, +all''','''def m.sub(+b: Bool, +c: Bool, +all''').replace(''', +t: {Sm.Same(all, r) == d : Bool}) -> Sub(Bool''',''') -> Sub(Bool''').replace('# all is the run of','''def m.ok(b: Bool, c: Bool, +t: Bool, +r: Nt.Res, e: {b == True{} : Bool} -> {c == True{} : Bool}) -> Sub(Bool.pick(Nt.Res, b && t, r, Nt.Res.wrong{}), Bool.pick(Nt.Res, c && t, r, Nt.Res.wrong{})):
  match b c e:
    case False{} _ _:
      Inl{{==}}
    case True{} True{} _:
      Inr{{==}}
    case True{} False{} g:
      K.ff(Sub(Bool.pick(Nt.Res, t, r, Nt.Res.wrong{}), Nt.Res.wrong{}), g({==}))

# all is the run of''')
s=s[:fa]+'@FUNS\n\n'+s[fb:]
s=s.replace('Nt.Fun.named(fs, ','Ck.Plain.named(fs, ')
def arm(a):
    if not a.startswith('    case 1n+(+p) Nt.Ins.call{'): return a.replace('Nt.Fun.find(fs, ','Ck.Plain.find(fs, ')
    X=called('o'); go=lambda o:X[X.index('+ws2'):-1].replace('Ck.Ins.run(o,',f'Ck.Ins.run({o},'); PL='Nt.Ins.run(p, b, ws, s, fs)'
    k=f'call({X[len("Ck.Call.run("):-1]}, ins(o, p, b, ws, s, fs))'
    if k not in a: return a
    a=a.replace(k,'@CALL').replace(X,'@X').replace(PL,'@Y')
    a=a.replace('@CALL',f'call(o, o2, mo, Nt.Fn.rt{{f}}, ws, s, @PL, {go("o")}, {go("o2")}, +ws2 => +s0 => ins(o, p, b, ws2, s0, fs))')
    return a.replace('@X',X.replace(PL,'@PL')).replace('@Y',X.replace(PL,'@PL').replace('Call.run(o,','Call.run(o2,').replace('Ins.run(o,','Ins.run(o2,'))
s=''.join(arm(a) for a in re.split(r'(?m)^(?=    case )',s))
names=[m[1] for m in re.finditer(r'(?m)^def ([\w.]+)\(\+(?:o|own9): Ck\.Rule',s)]
s=s.replace('+own9: Ck.Rule','@@')
i=s.index('def Either2'); j=s.index('# Expressions'); head,mid,t=s[:i],s[i:j],s[j:]
t=re.sub(r'(?<![\w.])Nt\.(Mem\.load|Mem\.byte|Exp\.load\.run|Exp\.field\.run|Exp\.field\.if|Exp\.byte\.run|Exp\.runs?|State\.(?:exps|exp|test|store|put\.of|put|cell)|Ins\.run)\(',r'Ck.\1(o2, ',t)
t=re.sub(r'(?<![\w.])Leg\.run\(','Run(o2, ',t)
for n in names:
    if n!='Run': t=re.sub(r'(?<![\w.])'+re.escape(n)+r'\(o, ',n+'(o, o2, mo, ',t)
t=t.replace('+o: Ck.Rule','+o: Ck.Rule, +o2: Ck.Rule, +mo: More(o, o2)').replace('@@','+own9: Ck.Rule')
def body(n,x):
    global t
    m=re.search(r'(?m)^def '+re.escape(n)+r'\(.*:\n',t); k=t.index('\n\n',m.end()); t=t[:m.end()]+'  '+x+t[k:]
a=t.index('# leg.bend, run'); b=t.index('\ndef ',t.index('def Run(',a)); t=t[:a]+t[b+1:]; t=re.sub(r'(?<![\w.])Run\(','Cs.Run(',t)
body('load','pick(Nt.Wd, Ck.Ok(o, Ck.Adr(w, i)), Ck.Ok(o2, Ck.Adr(w, i)), Nt.Mem.load(m, pages, w, i), h => ok(o, o2, Ck.Adr(w, i), mo, h))')
body('s.store','pick(Nt.State, Ck.Put.ok(o, a), Ck.Put.ok(o2, a), Nt.State.store(s, a, w), h => put(o, o2, a, mo, h))')
body('s.cell','cell.if(Ck.Cell.ok(o, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Ck.Cell.ok(o2, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(s, t, ws), h => cell.ok(o, o2, t, Ck.State.next(s), List.length(&2, Nt.Wd, ws), mo, h))')
def two(n,A,R,v,no):
    return f'''def {n}(b: Bool, c: Bool, -x: {A}, h: {{b == True{{}} : Bool}} -> {{c == True{{}} : Bool}}) -> {R}(Bool.pick({A}, b, x, {no}), Bool.pick({A}, c, x, {no})):
  match b c h:
    case False{{}} _ _:
      Inl{{{{==}}}}
    case True{{}} True{{}} _:
      Inr{{{{==}}}}
    case True{{}} False{{}} g:
      K.ff({R}({v}, {no}), g({{==}}))
'''
a=t.index('def cell.if('); b=t.index('\n\n',a); t=t[:a]+two('cell.if','Nt.Made','Mub','x','Nt.Made.wrong{}').rstrip('\n')+t[b:]
a=mid.index('def pick('); b=mid.index('\n\n',a); mid=mid[:a]+two('pick','Maybe<&2, A>','Un','x','None{}').replace('def pick(','def pick(-A: Data, ').replace('Un(','Un(A, ').rstrip('\n')+mid[b:]
RULE='''# The rules
# ---------

# each span of ps is one of qs
def Has(ps: Ck.Spans(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Ck.Span{b, k}, rest}:
      Either2(Sigma<&2, &2, {b == a : Nat}, _ => {k == n : Nat}>, Has(rest, a, n))

def Within(ps: Ck.Spans(), +qs: Ck.Spans()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Sigma<&2, &2, Has(qs, a, n), _ => Within(rest, qs)>

# the n words from a on are in one span of ps
def Into(ps: Ck.Spans(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Ck.Span{+b, +k}, rest}:
      Either2(Sigma<&2, &2, {Nat.is_le(b, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(k, b)) == True{} : Bool}>, Into(rest, a, n))

# each span of ps is before lo, or in one of qs
def Cover(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Sigma<&2, &2, Either2({Nat.is_le(Nat.add(n, a), lo) == True{} : Bool}, Into(qs, a, n)), _ => Cover(rest, qs, lo)>

# o2 allows what o does
def More(o: Ck.Rule, o2: Ck.Rule) -> Data:
  match o o2:
    case Ck.Rule{+lo, seen, +off, +shut, +forks} Ck.Rule{+lo2, +seen2, off2, shut2, +forks2}:
      Sigma<&2, &2, {Nat.is_le(lo2, lo) == True{} : Bool}, _ => Sigma<&2, &2, Within(seen, seen2), _ => Sigma<&2, &2, Cover(off2, off, lo), _ => Sigma<&2, &2, Within(shut2, shut), _ => {forks == forks2 : Maybe<&2, List<&2, Nat>>}>>>>

def within.more(ps: Ck.Spans(), +qs: Ck.Spans(), +x: Ck.Span, h: Within(ps, qs)) -> Within(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest} Ck.Span{+b, +k} Tuple{g, r}:
      (Inr{g}, within.more(rest, qs, Ck.Span{b, k}, r))

def within.refl(ps: Ck.Spans()) -> Within(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest}:
      (Inl{({==}, {==})}, within.more(rest, rest, Ck.Span{a, n}, within.refl(rest)))

def into.of(qs: Ck.Spans(), +a: Nat, +n: Nat, g: Has(qs, a, n)) -> Into(qs, a, n):
  match qs g:
    case Nil{} z:
      z
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+p, +q}}:
      %Equal.sym(Nat, b, a, p) : Either2(Sigma<&2, &2, {Nat.is_le(_, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(k, _)) == True{} : Bool}>, Into(rest, a, n))
      %Equal.sym(Nat, k, n, q) : Either2(Sigma<&2, &2, {Nat.is_le(a, a) == True{} : Bool}, _ => {Nat.is_le(Nat.add(n, a), Nat.add(_, a)) == True{} : Bool}>, Into(rest, a, n))
      Inl{(K.le.refl(a), K.le.refl(Nat.add(n, a)))}
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      Inr{into.of(rest, a, n, z)}

def cover.of(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat, h: Within(ps, qs)) -> Cover(ps, qs, lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Ck.Span{+a, +n}, +rest} Tuple{g, r}:
      (Inr{into.of(qs, a, n, g)}, cover.of(rest, qs, lo, r))

def or.right(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.left(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def or.case(a: Bool, +b: Bool, -G: Data, h: {(a || b) == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def in.has(qs: Ck.Spans(), +a: Nat, +n: Nat, +x: Nat, +h: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Has(qs, a, n)) -> {Ck.In(qs, x) == True{} : Bool}:
  match qs g:
    case Nil{} z:
      Empty.absurd({Ck.In(Nil{}, x) == True{} : Bool}, z)
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+p, +q}}:
      %Equal.sym(Nat, b, a, p) : {((Nat.is_le(_, x) && Nat.is_lt(x, Nat.add(k, _))) || Ck.In(rest, x)) == True{} : Bool}
      %Equal.sym(Nat, k, n, q) : {((Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(_, a))) || Ck.In(rest, x)) == True{} : Bool}
      or.left(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), h)
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      or.right(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.has(rest, a, n, x, h, z))

def in.within(ps: Ck.Spans(), +qs: Ck.Spans(), +x: Nat, w: Within(ps, qs), h: {Ck.In(ps, x) == True{} : Bool}) -> {Ck.In(qs, x) == True{} : Bool}:
  match ps w:
    case Nil{} _:
      K.ff({Ck.In(qs, x) == True{} : Bool}, h)
    case Con{Ck.Span{+a, +n}, +rest} Tuple{+g, +k}:
      or.case(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), {Ck.In(qs, x) == True{} : Bool}, h, e => in.has(qs, a, n, x, e, g), e => in.within(rest, qs, x, k, e))

def in.span(+b: Nat, +k: Nat, +a: Nat, +n: Nat, +x: Nat, +l: {Nat.is_le(b, a) == True{} : Bool}, +u: {Nat.is_le(Nat.add(n, a), Nat.add(k, b)) == True{} : Bool}, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}) -> {(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b))) == True{} : Bool}:
  K.and.i(Nat.is_le(b, x), Nat.is_lt(x, Nat.add(k, b)), K.le.trans(b, a, x, l, K.and.l(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)),
    K.le.lt(x, Nat.add(k, b), K.le.trans(1n+x, Nat.add(n, a), Nat.add(k, b), K.lt.le(x, Nat.add(n, a), K.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)), u)))

def in.into(qs: Ck.Spans(), +a: Nat, +n: Nat, +x: Nat, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Into(qs, a, n)) -> {Ck.In(qs, x) == True{} : Bool}:
  match qs g:
    case Nil{} z:
      Empty.absurd({Ck.In(Nil{}, x) == True{} : Bool}, z)
    case Con{Ck.Span{+b, +k}, +rest} Inl{Tuple{+l, +u}}:
      or.left(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.span(b, k, a, n, x, l, u, e))
    case Con{Ck.Span{+b, +k}, +rest} Inr{z}:
      or.right(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(k, b)), Ck.In(rest, x), in.into(rest, a, n, x, e, z))

def le.not(x: Nat, a: Nat, h: {Nat.is_le(1n+x, a) == True{} : Bool}, g: {Nat.is_le(a, x) == True{} : Bool}) -> Empty:
  match x a h g:
    case _ 0n h0 _:
      K.ff(Empty, h0)
    case 0n 1n+_ _ g0:
      K.ff(Empty, g0)
    case 1n+q 1n+c h0 g0:
      le.not(q, c, h0, g0)

def in.one(+qs: Ck.Spans(), +lo: Nat, +a: Nat, +n: Nat, +x: Nat, +l: {Nat.is_le(lo, x) == True{} : Bool}, +e: {(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a))) == True{} : Bool}, g: Either2({Nat.is_le(Nat.add(n, a), lo) == True{} : Bool}, Into(qs, a, n))) -> {Ck.In(qs, x) == True{} : Bool}:
  match g:
    case Inl{b}:
      Empty.absurd({Ck.In(qs, x) == True{} : Bool}, le.not(x, lo, K.le.trans(1n+x, Nat.add(n, a), lo, K.lt.le(x, Nat.add(n, a), K.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(n, a)), e)), b), l))
    case Inr{z}:
      in.into(qs, a, n, x, e, z)

def in.cover(ps: Ck.Spans(), +qs: Ck.Spans(), +lo: Nat, +x: Nat, +l: {Nat.is_le(lo, x) == True{} : Bool}, w: Cover(ps, qs, lo), h: {Ck.In(ps, x) == True{} : Bool}) -> {Ck.In(qs, x) == True{} : Bool}:
  match ps w:
    case Nil{} _:
      K.ff({Ck.In(qs, x) == True{} : Bool}, h)
    case Con{Ck.Span{+a, +n}, +rest} Tuple{+g, +k}:
      or.case(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(n, a)), Ck.In(rest, x), {Ck.In(qs, x) == True{} : Bool}, h, e => in.one(qs, lo, a, n, x, l, e, g), e => in.cover(rest, qs, lo, x, l, k, e))

def not.flip(a: Bool, b: Bool, f: {b == True{} : Bool} -> {a == True{} : Bool}, h: {Bool.not(a) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a b:
    case _ False{}:
      {==}
    case True{} True{}:
      h
    case False{} True{}:
      K.ff({Bool.not(True{}) == True{} : Bool}, f({==}))

def le.down(+lo: Nat, +lo2: Nat, +x: Nat, l: {Nat.is_le(lo2, lo) == True{} : Bool}, h: {Nat.is_le(lo, x) == True{} : Bool}) -> {Nat.is_le(lo2, x) == True{} : Bool}:
  K.le.trans(lo2, lo, x, l, h)

def ok(o: Ck.Rule, o2: Ck.Rule, +x: Nat, mo: More(o, o2), h: {Ck.Ok(o, x) == True{} : Bool}) -> {Ck.Ok(o2, x) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2} Tuple{+l, Tuple{+s, Tuple{+f, _}}}:
      or.case(Nat.is_le(lo, x) && Bool.not(Ck.In(off, x)), Ck.In(seen, x), {((Nat.is_le(lo2, x) && Bool.not(Ck.In(off2, x))) || Ck.In(seen2, x)) == True{} : Bool}, h,
        e => or.left(Nat.is_le(lo2, x) && Bool.not(Ck.In(off2, x)), Ck.In(seen2, x), below(lo, lo2, off, off2, x, l, f, e)),
        e => or.right(Nat.is_le(lo2, x) && Bool.not(Ck.In(off2, x)), Ck.In(seen2, x), in.within(seen, seen2, x, s, e)))

def put(o: Ck.Rule, o2: Ck.Rule, +x: Nat, mo: More(o, o2), +h: {Ck.Put.ok(o, x) == True{} : Bool}) -> {Ck.Put.ok(o2, x) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2} Tuple{+l, Tuple{_, Tuple{+f, Tuple{+w, _}}}}:
      +a = K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), h)
      +b = K.and.r(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)) && Bool.not(Ck.In(shut, x)), h)
      K.and.i(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)) && Bool.not(Ck.In(shut2, x)), le.down(lo, lo2, x, l, a),
        K.and.i(Bool.not(Ck.In(off2, x)), Bool.not(Ck.In(shut2, x)), not.flip(Ck.In(off, x), Ck.In(off2, x), e => in.cover(off2, off, lo, x, a, f, e), K.and.l(Bool.not(Ck.In(off, x)), Bool.not(Ck.In(shut, x)), b)),
          not.flip(Ck.In(shut, x), Ck.In(shut2, x), e => in.within(shut2, shut, x, w, e), K.and.r(Bool.not(Ck.In(off, x)), Bool.not(Ck.In(shut, x)), b))))

def puts(+o: Ck.Rule, +o2: Ck.Rule, +a: Nat, n: Nat, +mo: More(o, o2), +h: {Ck.Puts.ok(o, a, n) == True{} : Bool}) -> {Ck.Puts.ok(o2, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(Ck.Put.ok(o2, Nat.add(p, a)), Ck.Puts.ok(o2, a, p), put(o, o2, Nat.add(p, a), mo, K.and.l(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)), puts(o, o2, a, p, mo, K.and.r(Ck.Put.ok(o, Nat.add(p, a)), Ck.Puts.ok(o, a, p), h)))

def fork(forks: Maybe<&2, List<&2, Nat>>, t: Nt.Cell, +lo: Nat, +lo2: Nat, +seen: Ck.Spans(), +seen2: Ck.Spans(), +off: Ck.Spans(), +off2: Ck.Spans(), +shut: Ck.Spans(), +shut2: Ck.Spans(), +a: Nat, h: {Ck.Fork.ok(Ck.Rule{lo, seen, off, shut, forks}, t, a) == True{} : Bool}) -> {Ck.Fork.ok(Ck.Rule{lo2, seen2, off2, shut2, forks}, t, a) == True{} : Bool}:
  match forks t:
    case Some{_} Nt.Cell.ctor{_, _}:
      {==}
    case Some{_} Nt.Cell.pair{_}:
      {==}
    case Some{_} Nt.Cell.con{}:
      {==}
    case Some{_} Nt.Cell.fun{}:
      {==}
    case Some{_} Nt.Cell.exp{}:
      {==}
    case Some{_} Nt.Cell.frame{}:
      h
    case None{} Nt.Cell.ctor{_, _}:
      {==}
    case None{} Nt.Cell.pair{_}:
      {==}
    case None{} Nt.Cell.con{}:
      {==}
    case None{} Nt.Cell.fun{}:
      {==}
    case None{} Nt.Cell.exp{}:
      {==}
    case None{} Nt.Cell.frame{}:
      {==}

def fork.ok(o: Ck.Rule, o2: Ck.Rule, +t: Nt.Cell, +a: Nat, mo: More(o, o2), h: {Ck.Fork.ok(o, t, a) == True{} : Bool}) -> {Ck.Fork.ok(o2, t, a) == True{} : Bool}:
  match o o2 mo:
    case Ck.Rule{+lo, +seen, +off, +shut, +forks} Ck.Rule{+lo2, +seen2, +off2, +shut2, +forks2} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +e}}}}:
      %e : {Ck.Fork.ok(Ck.Rule{lo2, seen2, off2, shut2, _}, t, a) == True{} : Bool}
      fork(forks, t, lo, lo2, seen, seen2, off, off2, shut, shut2, a, h)

def cell.ok(+o: Ck.Rule, +o2: Ck.Rule, +t: Nt.Cell, +a: Nat, +n: Nat, +mo: More(o, o2), +h: {Ck.Cell.ok(o, t, a, n) == True{} : Bool}) -> {Ck.Cell.ok(o2, t, a, n) == True{} : Bool}:
  K.and.i(Ck.Fork.ok(o2, t, a), Ck.Puts.ok(o2, a, n), fork.ok(o, o2, t, a, mo, K.and.l(Ck.Fork.ok(o, t, a), Ck.Puts.ok(o, a, n), h)), puts(o, o2, a, n, mo, K.and.r(Ck.Fork.ok(o, t, a), Ck.Puts.ok(o, a, n), h)))

'''
BELOW='''def below(+lo: Nat, +lo2: Nat, +off: Ck.Spans(), +off2: Ck.Spans(), +x: Nat, +l: {Nat.is_le(lo2, lo) == True{} : Bool}, +f: Cover(off2, off, lo), +h: {(Nat.is_le(lo, x) && Bool.not(Ck.In(off, x))) == True{} : Bool}) -> {(Nat.is_le(lo2, x) && Bool.not(Ck.In(off2, x))) == True{} : Bool}:
  K.and.i(Nat.is_le(lo2, x), Bool.not(Ck.In(off2, x)), le.down(lo, lo2, x, l, K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h)), not.flip(Ck.In(off, x), Ck.In(off2, x), e => in.cover(off2, off, lo, x, K.and.l(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h), f, e), K.and.r(Nat.is_le(lo, x), Bool.not(Ck.In(off, x)), h)))

'''
RULE=RULE.replace('def ok(',BELOW+'def ok(',1)
head=head.replace('A checked run that has a result is the run\n# ==========================================','A run that keeps a rule keeps each rule that allows more\n# ========================================================').replace('# For each rule o of ./checked.bend: a run of it is wrong, or it is the run of ../impl.bend (FACT ins). The same for the run up to its first jump, of ./leg.bend (Run, FACT leg). Made by handover/inside/checked_same.py','# For two rules of ./checked.bend, where o2 allows what o does (More): a run of o is wrong, or it is the run of o2 (FACT ins). The same for the run up to its first jump (Run, FACT leg). Made by handover/inside/checked_more.py from checked_same.bend')
head=head.replace('import ./checked.bend as Ck\n','import ./checked.bend as Ck\nimport ./checked_same.bend as Cs\n')
head=head.replace('import ./same_res.bend as Sm\n','import ./same_res.bend as Sm\nimport ../../Runtime/proofs/gc_spec.bend as Sp\n')
open('src/Compiler/Native/proofs/checked_more.bend','w').write((head+mid+RULE+t).replace('@FUNS\n',FUNS).replace('@PL','Nt.Ins.run(p, b, ws, s, fs)'))
