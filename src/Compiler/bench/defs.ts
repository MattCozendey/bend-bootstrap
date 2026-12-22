// A generated program, whose size shows how a compiler scales.

// functions

// a .bend program of n small functions on a byte, in turn of 6 kinds: a match, a chain of calls, a
// value used twice, a loop, a closure for an unknown call, and a list. Function i calls functions
// 2i + 1 and 2i + 2, so main reaches them all, and the calls nest only log2(n) deep.
export const getDefs = (n: number): string => {
  const getName = (i: number): string => (i < n ? `Gen.f${i}` : "Word.not(8n)");
  const getDef = (i: number): string => {
    const [name, l, r] = [getName(i), getName(2 * i + 1), getName(2 * i + 2)];
    switch (i % 6) {
      case 0:
        return `def ${name}(x: Word(8n)) -> Word(8n):
  match x:
    case WCon{False{}, t}:
      ${l}(WCon{True{}, t})
    case WCon{True{}, t}:
      ${r}(WCon{False{}, t})
`;
      case 1:
        return `def ${name}(x: Word(8n)) -> Word(8n):
  ${l}(Word.inc(8n, ${r}(x)))
`;
      case 2:
        return `def ${name}(+x: Word(8n)) -> Word(8n):
  Word.xor(8n, ${l}(x), ${r}(Word.not(8n, x)))
`;
      case 3:
        return `def ${name}.go(n: Nat, x: Word(8n)) -> Word(8n):
  match n:
    case 0n:
      ${l}(x)
    case 1n+p:
      ${name}.go(p, Word.inc(8n, x))

def ${name}(x: Word(8n)) -> Word(8n):
  ${r}(${name}.go(${i % 7}n, x))
`;
      case 4:
        return `def ${name}(+x: Word(8n)) -> Word(8n):
  Gen.call(y => Word.add(8n, x, ${l}(y)), ${r}(x))
`;
      default:
        return `def ${name}(+x: Word(8n)) -> Word(8n):
  Maybe.default(&2, Word(8n), List.last(&2, Word(8n), [x, ${l}(x), ${r}(x)]), x)
`;
    }
  };
  return `import Base

def Gen.call(f: Word(8n) -> Word(8n), x: Word(8n)) -> Word(8n):
  f(x)

${Array.from({ length: n }, (_, k) => getDef(n - 1 - k)).join("\n")}
def maps(xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{${getName(0)}(x), maps(rest)}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  maps(i)
`;
};
