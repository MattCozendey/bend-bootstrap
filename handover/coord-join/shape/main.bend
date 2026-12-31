import Base
import ./talk.bend as K
type Live<f: List<&2, Word(8n)> -> Type> is Type:
  Do{r: List<&2, Word(8n)>, k: @a: List<&2, Word(8n)> -> f(a)}

def main(+i: List<&2, Word(8n)>) -> K.Rest(~(f => Live<f>), ~Nat, ~K.echo, U32.to_nat(4294967295), K.echo(3n, i)):
  K.talk(~(f => Live<f>), ~(f => q => k => Do{q, k}), ~Nat, ~K.echo, U32.to_nat(4294967295), K.echo(3n, i))
