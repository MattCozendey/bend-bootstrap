// The bytes between a host and the solver's program (src/Solver/Program/main.bend): a command from its value
// (protocol.bend there, which says what each one does), and the value of a reply from its bytes (reply.bend).
//
// readBook and readItems have loops, for speed and for a small stack: a reply can have a def for each question of a batch.

// types

// a name has one character for each of its bytes, since some names here are numbers
export type Name = string;
// 0: erased, 1: used once, 2: used at will
export type Quan = 0 | 1 | 2;

// the terms of the kernel (bend/bend2/bendtt.lean): the tag, and the parts in the order of their bytes
export type Term =
  | readonly ["Var", number]
  | readonly ["Ref" | "Lab", Name]
  | readonly ["Enu", readonly Name[]]
  | readonly ["Efq" | "Rfl"]
  | readonly ["Typ" | "Prj", Term]
  | readonly ["Ann" | "Min", Term, Term]
  | readonly ["Lam", Quan, Term]
  | readonly ["Let" | "All" | "App" | "Sig" | "Tup", Quan, Term, Term]
  | readonly ["Mat", Name, Term, Term]
  | readonly ["Eql" | "Rwt", Term, Term, Term];

export type Def = { readonly name: Name; readonly type: Term; readonly body: Term; readonly isOpaque: boolean };

// a book and its holes. D: what the host keeps of each def, its name at least
export type Instance<D> = { readonly defs: readonly D[]; readonly holes: readonly Name[] };

export type Change =
  // the def takes the place of the one of its name, or comes at the end
  | { readonly kind: "put"; readonly def: Def; readonly isHole: boolean }
  // the new def comes before the def next
  | { readonly kind: "before"; readonly def: Def; readonly next: Name; readonly isHole: boolean }
  | { readonly kind: "drop"; readonly name: Name };

export type Claim = "proven" | "true";
export type Tag = "ignore" | "obey" | "break";
type Implied = "nothing" | "found" | "none";
type Asked = { readonly name: Name; readonly claim: Claim; readonly tag: Tag };
// rest: the tag of each position that the question does not name
export type Question = { readonly asked: readonly Asked[]; readonly rest: Tag };

export type Limits = { readonly answers: number; readonly witnesses: number; readonly cores: number; readonly keys: number };

export type Choice = { readonly name: Name; readonly body: Term };

// what each one says: Hint in src/Solver/Core/solver_laws.bend
export type Hint<D> =
  | { readonly kind: "partial" | "fix"; readonly changed: readonly Name[]; readonly next: Instance<D | Def> }
  | { readonly kind: "cut"; readonly choices: readonly Choice[] }
  | { readonly kind: "refused" | "gave_up"; readonly choices: readonly Choice[]; readonly name: Name; readonly letter: string }
  | { readonly kind: "headed"; readonly choices: readonly Choice[]; readonly heads: readonly Name[]; readonly name: Name; readonly letter: string }
  | { readonly kind: "missing" | "twice"; readonly by: Name | undefined; readonly name: Name }
  | { readonly kind: "fuel"; readonly name: Name; readonly units: number }
  | { readonly kind: "open"; readonly asked: Asked }
  | { readonly kind: "guess"; readonly chance: number; readonly changes: readonly Change[]; readonly see: readonly Name[] };

export type Verdict = "found" | "none" | "unknown";
// worlds: the bodies of the holes, in the order of the holes
export type Row<D> = { readonly at: number; readonly verdict: Verdict; readonly worlds: readonly (readonly Term[])[]; readonly hints: readonly Hint<D>[] };
export type Reply<D> = { readonly isDone: boolean; readonly left: number; readonly rows: readonly Row<D>[] };

// whether the def from rests on the name to, whatever the holes get
export type Reaches = (from: Name, to: Name) => boolean;

// a step from the old book to the new one: a new def, so many defs that come over, or one that goes
type Piece = Def | number | "gone";
type Item = Term | Def | Name | number | boolean | readonly Name[];

// constants

// the token of each term, and how many parts it has
export const TERMS = {
  ...{ Var: [14, 1], Ref: [15, 1], Ann: [16, 2], Let: [17, 3], Typ: [18, 1], Min: [19, 2], All: [20, 3], Lam: [21, 2], App: [22, 3] },
  ...{ Sig: [23, 3], Tup: [24, 3], Prj: [25, 1], Enu: [26, 1], Lab: [27, 1], Mat: [28, 3], Efq: [29, 0], Eql: [30, 3], Rfl: [31, 0], Rwt: [32, 3] },
} as const satisfies Record<Term[0], readonly [number, number]>;
const TERM_OF = new Map(Object.entries(TERMS).map(([tag, [token, parts]]) => [token as number, { tag, parts }]));
// the other tokens. A quantity is its own token
export const TOKEN = { zero: 3, succ: 4, word: 5, letter: 6, nil: 7, cons: 8, false: 9, true: 10, noDefs: 11, defs: 12, def: 13 } as const;

const EFQ: Term = ["Efq"];
const CLAIMS: readonly Claim[] = ["proven", "true"];
const TAGS: readonly Tag[] = ["ignore", "obey", "break"];
const IMPLIED: readonly Implied[] = ["nothing", "found", "none"];
// what the letters say with which the core refuses a def (src/Solver/Core/impl.bend)
const REASONS: Readonly<Record<string, string>> = {
  T: "its type is no type",
  V: "its body has not the type",
  L: "the live check does not hold",
  N: "an earlier def has its name",
};
const VERDICTS: Readonly<Record<string, Verdict>> = { "1": "found", "0": "none", "?": "unknown" };
// the bytes of a reply before its rows, and those of a row
const [HEAD, ROW] = [5, 6];
// a row of these kinds has a def. In the second one, the def has the verdict and the position too
const [WITH_DEF, WITH_PLACE] = [2, 3];

// functions

const fail = (what: string): never => {
  throw Error(`the bytes are no ${what}`);
};

const getByte = (n: number): string => String.fromCharCode(n);

export const getReason = (letter: string): string => REASONS[letter] ?? `the letter ${letter}`;

// The writers give the bytes as the characters of a string, as names have them

// a number as four bytes, the highest first
const getFour = (n: number): string => {
  if (!Number.isInteger(n) || n < 0 || n >= 2 ** 32) throw Error(`${n} is no number of four bytes`);
  return getByte(n >>> 24) + getByte((n >>> 16) & 255) + getByte((n >>> 8) & 255) + getByte(n & 255);
};

const getToken = (token: number, letter = "\0"): string => getByte(token) + letter;

const getNameBytes = (name: Name): string => getToken(TOKEN.word) + Array.from(name, (letter) => getToken(TOKEN.letter, letter)).reverse().join("");

const getTermBytes = (term: Term): string => {
  const [tag, ...parts] = term;
  const bytes = parts.map((part, i) => {
    if (typeof part === "string") return getNameBytes(part);
    if (typeof part === "number") return tag === "Var" ? getToken(TOKEN.zero) + getToken(TOKEN.succ).repeat(part) : getToken(part);
    if (tag !== "Enu") return getTermBytes(part as Term);
    return getToken(TOKEN.nil) + (part as readonly Name[]).map((name) => getNameBytes(name) + getToken(TOKEN.cons)).reverse().join("");
  });
  return bytes.join("") + getToken(TERMS[tag][0]);
};

// the last def comes first
export const getBookBytes = (defs: readonly Def[]): string =>
  getToken(TOKEN.noDefs) +
  defs
    .map(({ name, type, body, isOpaque }) =>
      [getNameBytes(name), getTermBytes(type), getTermBytes(body), getToken(isOpaque ? TOKEN.true : TOKEN.false), getToken(TOKEN.def), getToken(TOKEN.defs)].join(""))
    .reverse()
    .join("");

// a def of a command that says something with the names of an enum
const getSign = (names: readonly Name[], isOpaque = false, name: Name = ""): Def => ({ name, type: ["Enu", names], body: EFQ, isOpaque });

// Buffer.from would cut a character that is no byte, and then a name could be that of another def
const getBytes = (text: string): Uint8Array => {
  const [letter] = /[^\0-\xff]/u.exec(text) ?? [];
  if (letter !== undefined) throw Error(`the character ${letter} is no byte, so no name has it`);
  return Buffer.from(text, "latin1");
};

const getCommand = (letter: string, rest: string): Uint8Array => getBytes(letter + rest);

export const getNumbersCommand = (letter: string, numbers: readonly number[]): Uint8Array => getCommand(letter, numbers.map(getFour).join(""));

export const getBegin = (): Uint8Array => getCommand("I", "");

// more bytes of the book
export const getMore = (bytes: Uint8Array): Uint8Array => Buffer.concat([getCommand("B", ""), bytes]);

export const getOpen = (fuel: number, holes: readonly Name[]): Uint8Array => getCommand("O", getFour(fuel) + getBookBytes([getSign(holes)]));

export const getEdit = (change: Change): Uint8Array => {
  if (change.kind === "drop") return getCommand("E", getBookBytes([getSign([change.name])]));
  return getCommand("E", getBookBytes([getSign(change.kind === "put" ? [] : [change.next], change.isHole), change.def]));
};

// the changes that ask for a shorter body than the one of the def: the solver finds the old one by its name, right before the hole
// (src/Solver/Core/propose.bend). The hole has no body, or the solver tries that one first
export const getShorten = (def: Def): readonly [old: Change & { kind: "before" }, hole: Change & { kind: "put" }] => [
  { kind: "before", def: { ...def, name: `${def.name}.old` }, next: def.name, isHole: false },
  { kind: "put", def: { ...def, body: ["Efq"] }, isHole: true },
];

export const getAsk = (questions: readonly Question[], implied: Implied = "nothing"): Uint8Array => {
  const defs = questions.flatMap(({ asked, rest }) => [
    getSign([getByte(TAGS.indexOf(rest))]),
    ...asked.map(({ name, claim, tag }) => getSign([getByte(CLAIMS.indexOf(claim)), getByte(TAGS.indexOf(tag))], false, name)),
  ]);
  return getCommand("Q", getByte(IMPLIED.indexOf(implied)) + getBookBytes(defs));
};

export const getPage = (fuel: number, { answers, witnesses, cores, keys }: Limits): Uint8Array =>
  getNumbersCommand("P", [fuel, answers, witnesses, cores, keys]);

// whether the def of the name is proven, and nothing else
export const getProven = (name: Name): Question => ({ asked: [{ name, claim: "proven", tag: "obey" }], rest: "ignore" });

// the instance after the change (Instance.change of src/Solver/Core/solver_laws.bend)
export const getChanged = <D extends { readonly name: Name }>({ defs, holes }: Instance<D>, change: Change): Instance<D | Def> => {
  const name = change.kind === "drop" ? change.name : change.def.name;
  const left = holes.filter((hole) => hole !== name);
  if (change.kind === "drop") return { defs: defs.filter((def) => def.name !== name), holes: left };
  const { def, isHole } = change;
  const [at, last] = [defs.findIndex((old) => old.name === name), defs.findLastIndex((old) => old.name === name)];
  const next = change.kind === "before" ? defs.findIndex((old) => old.name === change.next) : -1;
  // of a name that is there twice, the def is one more at the end
  const isNew = at === -1 || at !== last;
  const place = isNew ? (at === -1 && next !== -1 ? next : defs.length) : at;
  return { defs: [...defs.slice(0, place), def, ...defs.slice(isNew ? place : place + 1)], holes: isHole ? [...left, name] : left };
};

// the defs of the bytes of a book
export const readBook = (bytes: Uint8Array): readonly Def[] => {
  const stack: Item[] = [];
  for (let at = 0; at < bytes.length; at += 2) {
    const [token = -1, letter = 0] = [bytes[at], bytes[at + 1]];
    const term = TERM_OF.get(token);
    if (term !== undefined) {
      if (stack.length < term.parts) fail("book");
      stack.push([term.tag, ...stack.splice(stack.length - term.parts)] as unknown as Term);
    } else if (token <= 2) stack.push(token);
    else if (token === TOKEN.zero) stack.push(0);
    else if (token === TOKEN.succ) stack.push((stack.pop() as number) + 1);
    else if (token === TOKEN.word) stack.push("");
    else if (token === TOKEN.letter) stack.push(getByte(letter) + (stack.pop() as string));
    else if (token === TOKEN.nil) stack.push([]);
    else if (token === TOKEN.cons) {
      const name = stack.pop() as Name;
      stack.push([name, ...(stack.pop() as readonly Name[])]);
    } else if (token === TOKEN.false || token === TOKEN.true) stack.push(token === TOKEN.true);
    else if (token === TOKEN.def) {
      if (stack.length < 4) fail("book");
      const [name, type, body, isOpaque] = stack.splice(stack.length - 4) as [Name, Term, Term, boolean];
      stack.push({ name, type, body, isOpaque });
      // the defs stay on the stack, the last one first
    } else if (token !== TOKEN.defs && (token !== TOKEN.noDefs || at !== 0)) fail("book");
  }
  if (bytes[0] !== TOKEN.noDefs || stack.some((item) => typeof item !== "object" || !("name" in item))) fail("book");
  return stack.reverse() as unknown as readonly Def[];
};

const readFour = (name: Name): number => Buffer.from(name, "latin1").readUInt32BE();

// the items of a list: Min of the items before and the last item, or Efq
const readItems = (list: Term): readonly Term[] => {
  const items: Term[] = [];
  let rest = list;
  for (; rest[0] === "Min"; rest = rest[1]) items.push(rest[2]);
  return rest[0] === "Efq" ? items.reverse() : fail("list");
};

const readDef = (term: Term): Def => {
  const isOpaque = term[0] === "Prj";
  const inner = isOpaque ? term[1] : term;
  return inner[0] === "Mat" ? { name: inner[1], type: inner[2], body: inner[3], isOpaque } : fail("def");
};

const readPiece = (term: Term): Piece => {
  if (term[0] === "Efq") return "gone";
  if (term[0] === "Var") return term[1];
  return term[0] === "Lab" ? readFour(term[1]) : readDef(term);
};

// the new defs from the old ones. After the last piece come all that are left
const getNext = <D>(list: Term, old: readonly D[]): readonly (D | Def)[] => {
  const pieces = readItems(list).map(readPiece);
  const { at, defs } = pieces.reduce<{ readonly at: number; readonly defs: readonly (readonly (D | Def)[])[] }>(
    ({ at, defs }, piece) => {
      if (piece === "gone") return { at: at + 1, defs };
      return typeof piece === "number" ? { at: at + piece, defs: [...defs, old.slice(at, at + piece)] } : { at, defs: [...defs, [piece]] };
    },
    { at: 0, defs: [] },
  );
  return [...defs, old.slice(at)].flat();
};

const readNames = (term: Term): readonly Name[] => (term[0] === "Enu" ? term[1] : fail("names"));

const readChoices = (list: Term): readonly Choice[] => readItems(list).map((term) => (term[0] === "Mat" ? { name: term[1], body: term[2] } : fail("choice")));

const readChange = (term: Term): Change => {
  if (term[0] === "Lab") return { kind: "drop", name: term[1] };
  if (term[0] !== "Mat") return fail("change");
  const [, key, def] = term;
  const isHole = key[1] === getByte(1);
  return key[0] === "b" ? { kind: "before", def: readDef(def), next: key.slice(2), isHole } : { kind: "put", def: readDef(def), isHole };
};

// the item of the list that the byte names
const getItem = <T>(list: readonly T[], byte: string | undefined): T => list[byte?.charCodeAt(0) ?? -1] ?? fail("hint");

// instance: what the question is about
const readHint = <D extends { readonly name: Name }>({ defs, holes }: Instance<D>, term: Term): Hint<D> => {
  if (term[0] !== "Mat") return fail("hint");
  const [, key, a, b] = term;
  const [kind, name] = [key[0], key.slice(1)];
  const [letter = "", refused] = [name[0], name.slice(1)];
  const by = a[0] === "Lab" ? a[1] : undefined;
  if (kind === "p" || kind === "x") {
    if (b[0] !== "Ann") return fail("instance");
    const next = { defs: getNext(b[2], defs), holes: getNext(b[1], holes.map((name) => ({ name }))).map(({ name }) => name) };
    return { kind: kind === "p" ? "partial" : "fix", changed: readNames(a), next };
  }
  if (kind === "c") return { kind: "cut", choices: readChoices(a) };
  if (kind === "r" || kind === "u") return { kind: kind === "r" ? "refused" : "gave_up", choices: readChoices(a), name: refused, letter };
  if (kind === "h") return { kind: "headed", choices: readChoices(a), heads: readNames(b), name: refused, letter };
  if (kind === "m" || kind === "t") return { kind: kind === "m" ? "missing" : "twice", by, name };
  if (kind === "l") return { kind: "fuel", name: name.slice(4), units: readFour(name) };
  if (kind === "o") return { kind: "open", asked: { name: name.slice(2), claim: getItem(CLAIMS, name[0]), tag: getItem(TAGS, name[1]) } };
  if (kind === "g") return { kind: "guess", chance: readFour(name), changes: readItems(a).map(readChange), see: readNames(b) };
  return fail("hint");
};

// the bytes of a page as its value. Bytes that the program does not write throw. instance: what the questions are about, as
// the hints with another instance say only what differs from it
export const readReply = <D extends { readonly name: Name }>(bytes: Uint8Array, instance: Instance<D>): Reply<D> => {
  const text = Buffer.from(bytes);
  const end = text.findIndex((byte, at) => byte === 0 && at >= HEAD && (at - HEAD) % ROW === 0);
  if (end === -1) return fail("page");
  const heads = Array.from({ length: (end - HEAD) / ROW }, (_, i) => text.subarray(HEAD + i * ROW, HEAD + (i + 1) * ROW));
  // the defs in the order of their rows
  const defs = readBook(text.subarray(end + ROW)).toReversed();
  const withDef = heads.flatMap(([, kind = 0], i) => (kind >= WITH_DEF ? [i] : []));
  if (withDef.length !== defs.length) return fail("page");
  const defOf = new Map(withDef.map((i, j) => [i, defs[j]]));
  const rows = heads.map((head, i): Row<D> => {
    const [mark = 0, kind = 0] = head;
    const verdict = VERDICTS[getByte(mark)];
    if (kind < WITH_DEF) return { at: head.readUInt32BE(2), verdict: verdict ?? fail("verdict"), worlds: kind === 1 ? [[]] : [], hints: [] };
    const { name, type, body } = defOf.get(i) ?? fail("page");
    const place = kind === WITH_PLACE && type[0] === "Ann" && type[1][0] === "Var" ? type : undefined;
    return {
      at: place === undefined ? head.readUInt32BE(2) : (place[1][1] as number),
      verdict: (place === undefined ? verdict : VERDICTS[name]) ?? fail("verdict"),
      worlds: readItems(place === undefined ? type : place[2]).map(readItems),
      hints: readItems(body).map((hint) => readHint(instance, hint)),
    };
  });
  return { isDone: text[0] === "1".charCodeAt(0), left: text.readUInt32BE(1), rows };
};

// The defs of the bytes of a book, each with the names that its type and its body have, and its count of bytes. Each piece
// has whole tokens. The terms are not made: a book can have 300 MB
export const readRefs = (pieces: Iterable<Uint8Array>): readonly (readonly [Name, ReadonlySet<Name>, number])[] => {
  const all: (readonly [Name, ReadonlySet<Name>, number])[] = [];
  // words: how many the def has so far. The first one is its name. size: its bytes so far
  let [name, refs, words, size] = ["", new Set<Name>(), 0, 0];
  // the bytes of the last word, the last one first
  const word: number[] = [];
  const getWord = (): Name => String.fromCharCode(...word.toReversed());
  for (const piece of pieces) {
    size += piece.length;
    for (let at = 0; at < piece.length; at += 2) {
      const token = piece[at];
      if (token === TOKEN.letter) word.push(piece[at + 1] ?? 0);
      else if (token === TOKEN.word) {
        if (words++ === 1) name = getWord();
        word.length = 0;
      } else if (token === TERMS.Ref[0]) refs.add(getWord());
      else if (token === TOKEN.defs) {
        all.push([words === 1 ? getWord() : name, refs, size - piece.length + at + 2]);
        [refs, words, size] = [new Set(), 0, piece.length - at - 2];
      }
    }
  }
  return all;
};

// the names that the type and the body of the def have
export const getRefs = (def: Def): Iterable<Name> => readRefs([getBytes(getBookBytes([def]))]).flatMap(([, refs]) => [...refs]);

// whether the hint says that no bodies for the holes help the def that it names, or the question when it names none
export const isRefusal = <D>(hint: Hint<D>): boolean =>
  hint.kind === "missing" || hint.kind === "twice" || ((hint.kind === "refused" || hint.kind === "cut") && hint.choices.length === 0);

// A hint that says of the unknown row for the def of the name that only a change of the book helps: one about this def, when
// there is one. No law says that a hint is about a def that the question rests on, so the others count only with reaches
export const getRefusal = <D>({ hints }: Row<D>, name: Name, reaches: Reaches): Hint<D> | undefined => {
  const refusals = hints.filter(isRefusal);
  return refusals.find((hint) => "name" in hint && hint.name === name) ?? refusals.find((hint) => !("name" in hint) || reaches(name, hint.name));
};
