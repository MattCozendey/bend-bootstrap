// The programs of cliffs.ts. Each axis is one .bend program, with a loop for each of its sizes:
// the loops differ in the one thing that the axis is about. The input has 2 bytes: which loop
// runs, and how many times ROUNDS rounds.

// types

// name: what the axis counts; what: what each round does; more: what is written before the loops.
// getLoop: the defs of the loop of this size, whose names start with the prefix; the one of the
// prefix alone takes the rounds and a number, and gives a number.
export type Axis = {
  readonly name: string;
  readonly what: string;
  readonly sizes: readonly number[];
  readonly more: string;
  readonly getLoop: (prefix: string, size: number) => string;
};

// constants

export const ROUNDS = 5000;

// functions

const getRange = (from: number, to: number, by = 1): readonly number[] =>
  Array.from({ length: Math.floor((to - from) / by) + 1 }, (_, i) => from + i * by);

const getTexts = (n: number, getText: (i: number) => string): readonly string[] =>
  Array.from({ length: n }, (_, i) => getText(i));

const getList = (n: number, getText: (i: number) => string): string =>
  getTexts(n, getText).join(", ");

// the xor of n values
const getXor = (n: number, getText: (i: number) => string): string =>
  getTexts(n, getText).reduce((sum, text) => `U32.xor(${sum}, ${text})`);

// a loop f on the numbers x0, x1, … of which each round makes the new ones, and which gives last
const getRounds = (f: string, xs: string, next: string, last: string): string =>
  `def ${f}(n: Nat, ${xs}) -> U32:
  match n:
    case 0n:
      ${last}
    case 1n+p:
      ${next}
`;

// the first loop of a pair: it starts the loop f.go
const getStart = (f: string, xs: string): string =>
  `
def ${f}(n: Nat, x: U32) -> U32:
  ${f}.go(n, ${xs})
`;

// a record of n numbers
const getRecord = (f: string, n: number): string =>
  `type ${f}.R is Data:
  ${f}.R{${getList(n, (i) => `f${i}: U32`)}}

def ${f}.turn(r: ${f}.R) -> ${f}.R:
  match r:
    case ${f}.R{${getList(n, (i) => `f${i}`)}}:
      ${f}.R{${getList(n, (i) => (i === 0 ? `U32.inc(f${n - 1})` : `f${i - 1}`))}}

def ${f}.sum(r: ${f}.R) -> U32:
  match r:
    case ${f}.R{${getList(n, (i) => `f${i}`)}}:
      ${getXor(n, (i) => `f${i}`)}

`;

const getRow = (f: string, n: number): string =>
  `${f}.R{${getList(n, (i) => (i === 0 ? "x" : String(i)))}}`;

export const getAxes = (): readonly Axis[] => [
  {
    name: "arguments",
    what: "a loop hands its arguments on, each one place further",
    sizes: getRange(1, 24),
    more: "",
    getLoop: (f, n) =>
      getRounds(
        `${f}.go`,
        getList(n, (i) => `x${i}: U32`),
        `${f}.go(p, ${getList(n, (i) => (i === 0 ? `U32.inc(x${n - 1})` : `x${i - 1}`))})`,
        getXor(n, (i) => `x${i}`),
      ) +
      getStart(
        f,
        getList(n, (i) => (i === 0 ? "x" : String(i))),
      ),
  },
  {
    name: "alive",
    what: "values that stay alive over a call of a small loop",
    sizes: getRange(1, 24),
    more: `def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, U32.xor(U32.shl(x), 5))

`,
    getLoop: (f, n) =>
      getRounds(
        `${f}.go`,
        `+x: U32, ${getList(n, (i) => `x${i}: U32`)}`,
        `${f}.go(p, spin(2n, x), ${getList(n, (i) => (i === 0 ? `U32.inc(x${n - 1})` : `x${i - 1}`))})`,
        `U32.xor(x, ${getXor(n, (i) => `x${i}`)})`,
      ) + getStart(f, `x, ${getList(n, (i) => String(i))}`),
  },
  {
    name: "fields",
    what: "a record goes through a function that turns its fields",
    sizes: getRange(1, 16),
    more: "",
    getLoop: (f, n) =>
      getRecord(f, n) +
      getRounds(`${f}.go`, `r: ${f}.R`, `${f}.go(p, ${f}.turn(r))`, `${f}.sum(r)`) +
      getStart(f, getRow(f, n)),
  },
  {
    name: "row fields",
    what: "a read and a write of one record in an array of 16",
    sizes: getRange(1, 12),
    more: "",
    getLoop: (f, n) =>
      `${getRecord(f, n)}def ${f}.put(+i: U32, got: Array<${f}.R> & ${f}.R) -> Array<${f}.R>:
  (a, r) = got
  Array.set(${f}.R, a, U32.and(i, 15), ${f}.turn(r))

def ${f}.end(got: Array<${f}.R> & ${f}.R) -> U32:
  (_, r) = got
  ${f}.sum(r)

` +
      getRounds(
        `${f}.go`,
        `+i: U32, a: Array<${f}.R>`,
        `${f}.go(p, U32.inc(i), ${f}.put(i, Array.get(${f}.R, a, U32.and(i, 15))))`,
        `${f}.end(Array.get(${f}.R, a, 3))`,
      ) +
      getStart(f, `0, Array.new(${f}.R, 4n, ${getRow(f, n)})`),
  },
  {
    name: "array depth",
    what: "a read and a write of a number in an array of 2^depth",
    sizes: getRange(0, 16),
    more: "",
    getLoop: (f, d) =>
      `def ${f}.put(+i: U32, got: Array<U32> & U32) -> Array<U32>:
  (a, x) = got
  Array.set(U32, a, i, U32.inc(x))

def ${f}.end(got: Array<U32> & U32) -> U32:
  (_, x) = got
  x

` +
      getRounds(
        `${f}.go`,
        "+i: U32, a: Array<U32>",
        `${f}.go(p, U32.inc(i), ${f}.put(i, Array.get(U32, a, i)))`,
        `${f}.end(Array.get(U32, a, 0))`,
      ) +
      getStart(f, `0, Array.new(U32, ${d}n, x)`),
  },
  {
    name: "literal",
    what: "a small function compares a Nat with this literal",
    sizes: getRange(1, 49, 3),
    more: "",
    getLoop: (f, n) =>
      `def ${f}.near(x: Nat, a: U32) -> U32:
  Bool.pick(U32, Nat.is_lt(x, ${n}n), 7, U32.shl(a))

` + getRounds(f, "x: U32", `${f}(p, U32.xor(${f}.near(p, 3), x))`, "x").replace("1n+p", "1n+(+p)"),
  },
  {
    name: "cases",
    what: "a match on a Nat with this many literals",
    sizes: getRange(1, 16),
    more: "",
    getLoop: (f, n) =>
      `def ${f}.of(x: Nat) -> U32:
  match x:
${getTexts(n, (i) => `    case ${i}n:\n      ${(i * 7) % 11}`).join("\n")}
    case _:
      13

` +
      getRounds(
        `${f}.go`,
        "+i: U32, x: U32",
        `${f}.go(p, U32.inc(i), U32.xor(${f}.of(U32.to_nat(U32.and(i, 15))), U32.shl(x)))`,
        "x",
      ) +
      getStart(f, "0, x"),
  },
  {
    name: "constructors",
    what: "a value of a type with this many constructors goes to the next one",
    sizes: getRange(1, 24),
    more: "",
    getLoop: (f, n) =>
      `type ${f}.E is Data:
${getTexts(n, (i) => `  ${f}.E${i}{}`).join("\n")}

def ${f}.next(e: ${f}.E) -> ${f}.E:
  match e:
${getTexts(n, (i) => `    case ${f}.E${i}{}:\n      ${f}.E${(i + 1) % n}{}`).join("\n")}

def ${f}.of(e: ${f}.E) -> U32:
  match e:
${getTexts(n, (i) => `    case ${f}.E${i}{}:\n      ${(i * 7) % 11}`).join("\n")}

` +
      getRounds(
        `${f}.go`,
        `+e: ${f}.E, x: U32`,
        `${f}.go(p, ${f}.next(e), U32.xor(${f}.of(e), U32.shl(x)))`,
        "x",
      ) +
      getStart(f, `${f}.E0{}, x`),
  },
  {
    name: "body",
    what: "two calls of a function with this many operations",
    sizes: getRange(2, 48, 2),
    more: "",
    getLoop: (f, n) =>
      `def ${f}.mix(x: U32, +y: U32) -> U32:
  ${getRange(1, n / 2).reduce((sum, i) => `U32.add(U32.xor(${sum}, y), ${(i * 37) % 251})`, "x")}

` + getRounds(f, "+x: U32", `${f}(p, U32.sub(${f}.mix(x, 9), ${f}.mix(3, x)))`, "x"),
  },
  {
    name: "helpers",
    what: "a chain of this many functions, each with one operation",
    sizes: getRange(1, 24),
    more: "",
    getLoop: (f, n) =>
      `${getTexts(
        n,
        (i) =>
          `def ${f}.h${i}(x: U32) -> U32:
  U32.${i % 2 === 0 ? "xor" : "add"}(${i === 0 ? "x" : `${f}.h${i - 1}(x)`}, ${(i * 37 + 1) % 251})
`,
      ).join("\n")}
` + getRounds(f, "x: U32", `${f}(p, ${f}.h${n - 1}(x))`, "x"),
  },
  {
    name: "choices",
    what: "this many choices, one after the other",
    sizes: getRange(1, 16),
    more: `def choose(c: Bool, x: U32) -> U32:
  match c:
    case True{}:
      U32.inc(x)
    case False{}:
      U32.xor(x, 21)

def choice(+x: U32, k: U32) -> U32:
  choose(U32.is_lt(U32.and(x, 63), k), x)

`,
    getLoop: (f, n) =>
      getRounds(
        f,
        "x: U32",
        `${f}(p, ${getRange(1, n).reduce((x, i) => `choice(${x}, ${(i * 23) % 64})`, "U32.mul(x, 5)")})`,
        "x",
      ),
  },
  {
    name: "captures",
    what: "one of two functions is called, and the first knows this many values",
    sizes: getRange(1, 16),
    more: `def either(c: Bool, f: U32 -> U32, g: U32 -> U32, x: U32) -> U32:
  match c:
    case True{}:
      f(x)
    case False{}:
      g(x)

`,
    getLoop: (f, n) =>
      getRounds(
        `${f}.go`,
        `${getList(n, (i) => `+x${i}: U32`)}, +x: U32`,
        `${f}.go(p, ${getList(n, (i) => (i === 0 ? `U32.inc(x${n - 1})` : `x${i - 1}`))}, either(U32.is_even(x), y => ${getXor(n + 1, (i) => (i === 0 ? "y" : `x${i - 1}`))}, y => U32.inc(y), x))`,
        "x",
      ) + getStart(f, `${getList(n, String)}, x`),
  },
  {
    name: "bits",
    what: "a sum of two Words of this many bits",
    sizes: getRange(4, 64, 4),
    more: `def is_same(c: Cmp) -> U32:
  match c:
    case EQ{}:
      1
    case _:
      2

`,
    getLoop: (f, n) =>
      getRounds(
        `${f}.go`,
        `x: Word(${n}n), +y: Word(${n}n)`,
        `${f}.go(p, Word.add(${n}n, x, y), y)`,
        `is_same(Word.cmp(${n}n, x, y))`,
      ) + getStart(f, `Word.zero(${n}n), Word.inc(${n}n, Word.zero(${n}n))`),
  },
  {
    name: "magnitude",
    what: "a sum and a difference of Nats of about 2^size; from 2^32 on, a Nat has no memory",
    sizes: getRange(2, 32, 2),
    more: `def double(n: Nat, +x: Nat) -> Nat:
  match n:
    case 0n:
      x
    case 1n+p:
      double(p, Nat.add(x, x))

`,
    getLoop: (f, n) =>
      getRounds(
        `${f}.go`,
        "x: Nat, +y: Nat",
        `${f}.go(p, Nat.sub(Nat.add(x, 3n), Nat.mod(y, 4n)), y)`,
        "U32.from_nat(Nat.mod(x, 1000n))",
      ) + getStart(f, `double(${n - 1}n, 1n), double(${n - 1}n, U32.to_nat(x))`),
  },
  {
    name: "constant list",
    what: "a loop over a list that is written in the program",
    sizes: getRange(1, 24),
    more: `def fold(xs: List<&2, U32>, x: U32) -> U32:
  match xs:
    case Nil{}:
      x
    case Con{y, rest}:
      fold(rest, U32.xor(U32.shl(x), y))

`,
    getLoop: (f, n) =>
      getRounds(
        f,
        "x: U32",
        `${f}(p, fold([${getList(n, (i) => String((i * 37 + 1) % 251))}], x))`,
        "x",
      ),
  },
];

// the program of an axis, which goes to a folder from which shared is the path of ./shared.bend
export const getAxisText = ({ sizes, more, getLoop }: Axis, shared: string): string => `import Base
import ${shared} as S

${more}${sizes.map((size, i) => getLoop(`L${i}`, size)).join("\n")}
def pick(k: Nat, n: Nat, x: U32) -> U32:
  match k:
${sizes.map((_, i) => `    case ${i}n:\n      L${i}(n, x)`).join("\n")}
    case _:
      x

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match i:
    case Con{k, Con{r, _}}:
      S.u32_bytes(pick(Word.to_nat(8n, k), Nat.mul(Word.to_nat(8n, r), ${ROUNDS}n), 1))
    case _:
      Nil{}
`;
