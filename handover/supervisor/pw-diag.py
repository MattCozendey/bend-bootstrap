# patches src/front.bend of a WSL copy, so that "the kernel cannot say this program" also names the defs that were going out
import sys
p=sys.argv[1]; s=open(p,encoding='utf8').read()
old='''    case S.Exc{_, S.Exn.out{_, why}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why))}
'''
new='''    case S.Exc{S.Run{+s, _}, S.Exn.out{_, why}}:
      G.Written.refused{X.Bytes.cat(X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why)), Diag.items(12n, It.Em.stack(S.St.em(s)), S.St.names(s)))}
'''
assert old in s
s=s.replace(old,new)
s=s.replace('import ./Front/Emit/state.bend as S\n','import ./Front/Emit/state.bend as S\nimport ./Front/Emit/items.bend as It\n')
s=s.replace('def Written.of(','''def Diag.items(n: Nat, is: List<&2, S.Item>, +ns: X.Names) -> X.Bytes:
  match n is:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+m Con{S.Item{_, k, _, _}, rest}:
      X.Bytes.cat(X.Bytes.of(" < "), X.Bytes.cat(X.Names.text(ns, k), Diag.items(m, rest, ns)))

def Written.of(''',1)
open(p,'w',encoding='utf8').write(s)
