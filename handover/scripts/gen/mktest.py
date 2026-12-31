import json
from dsl import *
b='WORKTREE/.cache/'
s=open(b+'judge_ops.bend').read()
A=s.index('def Supply.spare('); B=s.index('def is0('); C=s.index('def check('); D=s.index('# op: 1 close') if '# op: 1 close' in s else s.index('def tagged(')
gen=s[A:B]; 
# keep: Supply.spare, Supply.ok, Size.ok, len, type E, every, fails
def cut(t,a):
    i=t.index(a); j=t.find('\ndef ',i+4); k=t.find('\ntype ',i+4); e=min([z for z in (j,k,len(t)) if z>0]); return t[i:e]+'\n'
keep=''.join(cut(gen,x) for x in ['def Supply.spare(','def Supply.ok(','def len(','type E is','def every(','def fails('])
names=[n for n,_,_ in CL]; codes=list(names); chk=[]
body=''
def one(name,e,pre=''):
    global body
    i=len(codes); codes.append(name)
    body+=f"def z{i}(e: E, +k: U32) -> Bool:\n  match e:\n    case E{{+l, +d, +h, +a, +b, +t}}: {e}\n\n"; chk.append((i,'ks'))
W={'a':'L.Who.one{}','b':'L.Who.two{}'}
for n,w in W.items():
    al=f"L.Side.is_dead(L.Link.side(l, {w})) || "
    one(n+'.got',al+f"both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, Ro.Talk.got({n}), k), I.role.got(d, l, {w}, k))")
    one(n+'.sent',al+f"both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, W.sent({n}), k), I.role.sent(d, l, {w}, k))")
    one(n+'.open',al+f"both(~Ro.Open, ~Open.are, Ro.Table.get(~Ro.Open, W.open({n}), k), I.role.open(d, l, {w}, k))")
    one(n+'.work',al+f"both(~Pa.Offer, ~Offer.are, Ro.Table.get(~Pa.Offer, W.work({n}), k), I.role.work(d, l, {w}, k))")
one('o.got',"both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, Ro.Talk.got(t), k), I.out.got(d, l, k))")
one('o.sent',"both(~B.Item, ~Item.are, Ro.Table.get(~B.Item, W.sent(t), k), I.out.sent(d, l, k))")
one('o.open',"both(~Ro.Open, ~Open.are, Ro.Table.get(~Ro.Open, W.open(t), k), I.out.open(d, l, k))")
one('o.work',"both(~Pa.Offer, ~Offer.are, Ro.Table.get(~Pa.Offer, W.work(t), k), I.out.work(d, l, k))")
one('users',"Uses.are(I.shape(l, k), I.uses(l, k), Maybe.map(&2, J.Bs(), Nat, x => Ro.size(x), Ne.Heap.get(~J.Bs(), h, k)))")
one('body.uses',"Nat.is_eq(I.body.uses(l, k), I.one_if(Maybe.is_some(&2, J.Bs(), Ne.Heap.get(~J.Bs(), h, k))))")
one('supply.calls',"Supply.ok(~L.Call, L.Link.names(l), L.Link.calls(l), k)")
for n,w in W.items(): one('supply.'+n,f"Supply.ok(~U32, W.names(L.Side.view(L.Link.side(l, {w}))), L.View.cells(L.Side.view(L.Link.side(l, {w}))), k)")
one('counts',"Names.are(L.Link.names(l), W.count(~L.Call, L.Link.calls(l))) && Nat.is_le(I.sum(~L.Call, ~W.call.parts, L.Link.calls(l), 0), I.sum(~L.Call, ~W.call.is_part, L.Link.calls(l), 0))")
nops=len(chk)
for n,w in W.items():
    one('wait.'+n,f"I.s.dead(l, {w}) || I.is.waiting(I.s.runs(l, {w}), L.Side.wait(L.Link.side(l, {w})), W.wait({n}), W.open({n}), l)")
one('asked',"I.is.asked(l, W.wait(a), W.wait(t)) && Nat.is_eq(len(W.asked(a)), len(W.asked(t))) && Bool.not(Maybe.is_some(&2, L.Body, L.Link.ask(l))) && Tt.pick(I.s.word(l, L.Who.one{}) && Bool.not(I.Wait.is_begin(W.wait(a))), Nat.is_eq(len(W.rest(a)), 1n+len(W.rest(t))), Nat.is_eq(len(W.rest(a)), len(W.rest(t))))")
def chain(cs):
    e='0'
    for i,_ in reversed(cs): e=f"fails(every(~z{i}, ks, e), {i+1}, _ => {e})"
    return e
extra='''
def Uses.are(x: Maybe<&2, L.Shape>, uses: Nat, size: Maybe<&2, Nat>) -> Bool:
  match x size:
    case None{} _: Nat.is_eq(uses, 0n)
    case Some{+y} Some{m}: Nat.is_eq(L.Shape.users(y), uses) && Nat.is_eq(W.Shape.size(y), m)
    case Some{_} None{}: False{}

def Names.are(s: L.Supply, n: Nat) -> Bool:
  match s:
    case L.Supply{top, spare}: Nat.is_eq(Nat.add(n, List.length(&2, U32, spare)), U32.to_nat(top))

def depth(fuel: Nat, +l: L.Link, +c: U32) -> Nat:
  match fuel:
    case 0n: 0n
    case 1n+m: depth.of(Bool.pick(Maybe<&2, U32>, L.Call.is_open(L.Link.call(l, c)), L.Call.under(L.Link.call(l, c)), None{}), k => depth(m, l, k))

def ranks(cs: Us(), +l: L.Link, g: I.Ranks()) -> I.Ranks():
  match cs:
    case Nil{}: g
    case Con{+c, rest}: ranks(rest, l, Tr.Tree.add(~Nat, g, c, depth(200n, l, c)))

def first(xs: Us(), n: U32) -> U32:
  match xs:
    case Nil{}: n
    case Con{x, _}: U32.add(1, x)

def or2(a: U32, more: Unit -> U32) -> U32:
  or3(U32.to_nat(a), more)

def loc.r(rs: Us(), +w: L.Who, +c: U32, +k: U32, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X) -> U32:
  match rs:
    case Nil{}: 0
    case Con{r, rest}: or2(first(I.fails.at(l, d, g, x, I.Spots{w, c, k, r}), 0), _ => loc.r(rest, w, c, k, l, d, g, x))

def loc.k(ks: Us(), +cs: Us(), +w: L.Who, +c: U32, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X) -> U32:
  match ks:
    case Nil{}: 0
    case Con{+k, rest}: or2(loc.r(Bool.pick(Us(), I.c.under(l, c, k), cs, [0]), w, c, k, l, d, g, x), _ => loc.k(rest, cs, w, c, l, d, g, x))

def loc.c(todo: Us(), +ks: Us(), +cs: Us(), +w: L.Who, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X) -> U32:
  match todo:
    case Nil{}: 0
    case Con{+c, rest}: or2(loc.k(ks, cs, w, c, l, d, g, x), _ => loc.c(rest, ks, cs, w, l, d, g, x))

def loc(+ks: Us(), +l: L.Link, +d: I.Items(), +x: I.X) -> U32:
  +cs = keys(~L.Call, L.Link.calls(l))
  +g = ranks(cs, l, Tr.Tree.none{})
  or2(loc.c(ks, ks, cs, L.Who.one{}, l, d, g, x), _ => or2(loc.c(ks, ks, cs, L.Who.two{}, l, d, g, x), _ => loc.c(ks, ks, cs, L.Who.out{}, l, d, g, x)))

def E.link(e: E) -> L.Link:
  match e:
    case E{l, _, _, _, _, _}: l

def E.items(e: E) -> I.Items():
  match e:
    case E{_, d, _, _, _, _}: d

'''
extra=extra.replace("def depth(","def depth.of(k: Maybe<&2, U32>, f: U32 -> Nat) -> Nat:\n  match k:\n    case Some{k}: 1n+f(k)\n    case None{}: 0n\n\ndef depth(",1)
extra=extra.replace("def or2(","def or3(a: Nat, more: Unit -> U32) -> U32:\n  match a:\n    case 0n: more(Unit{})\n    case 1n+n: U32.from_nat(1n+n)\n\ndef or2(",1)
checks=f'''def check(+ks: Us(), +cs: Us(), +e: E) -> U32:
  or2(loc(ks, E.link(e), E.items(e), I.X.none()), _ => {chain(chk)})

def check.ops(+w: L.Who, +ks: Us(), +cs: Us(), +e: E) -> U32:
  or2(loc(ks, E.link(e), E.items(e), I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Some{{w}}, I.Due{{None{{}}, None{{}}}}}}), _ => {chain(chk[:nops])})

'''
rest=s[D:]
rest=rest.replace("def op.check(e: Maybe<&2, E>,","def op.check(+w: L.Who, e: Maybe<&2, E>,").replace("check.ops(ks, cs, e)","check.ops(w, ks, cs, e)")
rest=rest.replace("op.check(E.with(m, e, w,","op.check(w, E.with(m, e, w,").replace("op.check(E.with(L.Link.close","op.check(L.Call.from(x), E.with(L.Link.close").replace("op.check(E.with(L.Link.ended","op.check(runner(r), E.with(L.Link.ended")
rest=rest.replace("op.check(Some{E.at(L.Link.no","op.check(L.Who.out{}, Some{E.at(L.Link.no").replace("op.check(Some{E.at(L.Link.clean","op.check(L.Who.out{}, Some{E.at(L.Link.clean")
allc="      op.all(cs, l, E{l, d, h, a, b, t}, Con{0, all}, all, d)"
assert allc in rest
rest=rest.replace(allc,"      WHAT")
top=s[:A].replace("import ./judge.bend as J\n","import ../src/Targets/Pair/proofs/link/whole.bend as W\nimport ../src/Shared/proofs/taut.bend as Tt\nimport ./judge.bend as J\n").replace("I.is_node(","I.l.node(")
top=top.replace("I.root.is(p, q)","both(~U32, ~(m => n => U32.is_eq(m, n)), p, q)")
# both before Open.are
i=top.index('def Open.are('); j=top.index('def both('); k=top.index('\n\n',j)+2
top=top[:i]+top[j:k]+top[i:j]+top[k:]
kk='once(List.append(&2, U32, ns, List.append(&2, U32, cs,'; assert kk in rest
rest=rest.replace(kk,'once(List.append(&2, U32, List.append(&2, U32, L.Link.loose(l), ns), List.append(&2, U32, cs,')
rest=rest.replace("I.is_out(","L.Who.is_same(L.Who.out{}, ")
for f,w in (('judge_w','check(Con{0, ks}, all, E{l, d, h, a, b, t})'),('judge_wo','op.all(cs, l, E{l, d, h, a, b, t}, Con{0, all}, all, d)')):
    open(b+f+'.bend','w').write(top+keep+extra+body+checks+rest.replace('WHAT',w))
json.dump(codes,open(b+'names.json','w'))
import re
for f in ('judge_w','judge_wo'):
    t=open(b+f+'.bend').read().replace('I.so(','Tt.so('); open(b+f+'.bend','w').write(t)
print(len(codes))
