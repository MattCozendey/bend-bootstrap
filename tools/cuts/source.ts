// The text of our .bend sources as tools/cuts.ts changes it. Two changes make a proof shorter and keep each statement:
//
//   getInlined   a lemma goes into the place of its only call, so its name and its statement are gone
//   getNamed     a call that a proof has again and again gets a name, +c0 = f(x, y), in the innermost block with all of them
//
// They are text because the source has to stay one that our parser takes: what a proof means is for the judge (judge.ts). The
// rules of Bend that they keep: a match, and a pattern on the left of =, takes a parameter or a field, in the order of the
// binders, before any other statement of its block; and a term with no type of its own ({==}, a function, a constructor) is an
// argument.
//
// This file has mutation for speed: some proofs have 50 KB.

// imports

import { readFileSync } from "node:fs";

// types

// a top-level item of a file. sig: where the line of its name and its type ends, and the body begins
export type Item = { readonly kind: string; readonly name: string; readonly from: number; readonly to: number; readonly text: string; readonly sig: number };
// why a change can not be made, or the new text
export type Outcome = { readonly text: string } | { readonly refused: string };
// a place of a text
type Span = { readonly from: number; readonly to: number };
// pad: the spaces before the call when it is all that its block gives
type Call = Span & { readonly args: readonly string[]; readonly pad: string | undefined };
// a block of a body: the lines under a case, or all of them. binds: after which line each name is there
type Block = { readonly from: number; readonly to: number; readonly parent: number; readonly binds: ReadonlyMap<string, number> };
type Use = Span & { readonly line: number };
// calls with the same text and the same variables. after: the line that binds the last one of these
type Group = { readonly text: string; readonly after: number; readonly uses: readonly Use[] };
// a body as blocks. starts: where each line begins. owners: the innermost block of each line
type Layout = { readonly lines: readonly string[]; readonly blocks: readonly Block[]; readonly starts: readonly number[]; readonly owners: readonly number[] };
// at: the line that a new name goes before, with so many spaces
type Place = { readonly at: number; readonly pad: string; readonly gain: number };

// constants

const IDENT = "[A-Za-z_]\\w*";
const WORD = new RegExp(`(?<![\\w.])${IDENT}(?![\\w.])`, "g");
// a name in a pattern: no constructor, which has { or a dot after it
const BOUND = new RegExp(`(?<![\\w.])${IDENT}(?![\\w.({<])`, "g");
const CASE = /^\s*case (.*):$/;
const MATCH = /^\s*match (.*):$/;
// (x, y) = z
const SPLIT = /^\s*(\([^=]*\)) =\s+(.*)$/;
const STATEMENT = new RegExp(`^\\s*(?:[+-]?(${IDENT})|(\\([^=]*\\)))\\s*(?::.*)?=(?:\\s|$)`);
// x => … , and @x: A -> B and &x: A -> B
const INNER = new RegExp(`(${IDENT}) =>|[@&][+~-]?(${IDENT})\\s*:`, "g");
const ITEM = /^(def|law|type) ([^\s(:<]+)/gm;
const MARK = /^[+~-]+/;
const PLAIN = /^\w+$/;
// where a name is bound that a block binds twice: it has no one meaning
const TWICE = Number.POSITIVE_INFINITY;
const COMMENT = /#.*$/;

// functions

const getIndent = (line: string): number => line.length - line.trimStart().length;

// how many brackets are open before each letter, and after the last one. < and > count as brackets when they can be those of
// List<A>, and not an arrow or a comparison
const getDepths = (text: string): Int32Array => {
  const depths = new Int32Array(text.length + 1);
  for (let i = 0; i < text.length; i++) {
    const letter = text[i]!;
    const isOpen = "([{".includes(letter) || (letter === "<" && /[\w.]/.test(text[i - 1] ?? "") && text[i + 1] !== "-");
    const isClose = ")]}".includes(letter) || (letter === ">" && !/[-=\s]/.test(text[i - 1] ?? " "));
    depths[i + 1] = depths[i]! + (isOpen ? 1 : isClose ? -1 : 0);
  }
  return depths;
};

// the parts of a text between separators that no bracket holds
const getSplit = (text: string, separator: string): readonly string[] => {
  const depths = getDepths(text);
  const cuts = [...text].flatMap((letter, i) => (letter === separator && depths[i] === 0 ? [i] : []));
  return [-1, ...cuts].map((cut, i) => text.slice(cut + 1, cuts[i] ?? text.length).trim()).filter((part) => part !== "");
};

const isBlank = (line: string): boolean => line.replace(COMMENT, "").trim() === "";

const getWords = (text: string): readonly string[] => text.match(WORD) ?? [];

const getWordPattern = (name: string): RegExp => new RegExp(`(?<![\\w.])${name.replaceAll(".", "\\.")}(?![\\w.])`, "g");

// where the bracket that opens at a place closes
const getClose = (text: string, open: number, depths = getDepths(text)): number => depths.findIndex((depth, i) => i > open && depth === depths[open]) - 1;

// the names that a function or a type binds inside a term
const getInner = (text: string): readonly string[] => [...text.matchAll(INNER)].map((found) => found[1] ?? found[2]!);

const getStatementNames = (line: string): readonly string[] => {
  const found = STATEMENT.exec(line);
  return found === null ? [] : found[1] === undefined ? (found[2]!.match(BOUND) ?? []) : [found[1]];
};

// all names that a body binds
const getBound = (body: string): ReadonlySet<string> =>
  new Set([...body.split("\n").flatMap((line) => CASE.exec(line)?.[1]!.match(BOUND) ?? getStatementNames(line)), ...getInner(body)]);

const getBody = ({ text, sig }: Item): string => text.slice(sig + 1);

const getParams = ({ text, sig }: Item): readonly string[] => {
  const head = text.slice(0, sig);
  const open = head.indexOf("(");
  return getSplit(head.slice(open + 1, getClose(head, open)), ",").map((param) => param.replace(MARK, "").split(":")[0]!.trim());
};

export const getItems = (file: string): ReadonlyMap<string, Item> => {
  const source = readFileSync(file, "utf8");
  return new Map(
    [...source.matchAll(ITEM)].map(({ index: from, 1: kind, 2: name }) => {
      const end = source.slice(from).search(/\n(?=\S)/);
      const text = source.slice(from, end < 0 ? undefined : from + end).trimEnd();
      const depths = getDepths(text);
      const sig = [...text.matchAll(/:\n/g)].find(({ index }) => depths[index] === 0);
      const item = { kind: kind!, name: name!, from, to: from + text.length, text, sig: sig === undefined ? text.length : sig.index + 1 };
      // a law and the def that proves it can be in one file
      return [kind === "law" ? `law ${name}` : name!, item] as const;
    }),
  );
};

// how many names a pattern binds in its last constructor. A match can take no field before these: it would go back. (a, b, c) is
// (a, (b, c))
const getLastFields = (pattern: string): number => {
  const fields = pattern.slice(Math.max(pattern.lastIndexOf("{"), pattern.lastIndexOf("("), 0));
  return (fields.startsWith("(") ? fields.split(",").slice(-2).join() : fields).match(BOUND)?.length ?? 0;
};

// whether each match and each pattern of a body takes a parameter or a field, in the order of the binders
const isOrdered = (params: readonly string[], body: string): boolean => {
  const lines = body.split("\n").filter((line) => !isBlank(line));
  // the lines from from to to, under these binders. least: the first binder that a match can still take
  const isBlockOrdered = (from: number, to: number, binders: readonly string[], least: number): boolean => {
    const first = lines[from] ?? "";
    const split = from < to ? SPLIT.exec(first) : null;
    if (split !== null) {
      const at = binders.lastIndexOf(split[2]!.trim());
      const names = split[1]!.match(BOUND) ?? [];
      return at >= least && isBlockOrdered(from + 1, to, binders.toSpliced(at, 1, ...names), at + names.length - getLastFields(split[1]!));
    }
    const match = from < to ? MATCH.exec(first) : null;
    if (match === null) return !lines.slice(from, to).some((line) => MATCH.test(line) || SPLIT.test(line));
    const places = getSplit(match[1]!, " ").map((text) => binders.lastIndexOf(text.replace(MARK, "")));
    if (places.some((at, i) => at < (i === 0 ? least : places[i - 1]! + 1))) return false;
    const last = places.at(-1)!;
    const arms = lines.slice(from, to).flatMap((line, i) => (getIndent(line) === getIndent(first) + 2 && CASE.test(line) ? [from + i] : []));
    return arms.every((at, i) => {
      const patterns = getSplit(CASE.exec(lines[at]!)![1]!, " ");
      const below = binders.flatMap((binder, j) => (places.includes(j) ? (patterns[places.indexOf(j)]?.match(BOUND) ?? []) : [binder]));
      const after = binders.length - 1 - last;
      return isBlockOrdered(at + 1, arms[i + 1] ?? to, below, below.length - after - getLastFields(patterns[places.length - 1] ?? ""));
    });
  };
  return isBlockOrdered(0, lines.length, params, 0);
};

// so many names that are not taken
const getFresh = (taken: ReadonlySet<string>, count: number): readonly string[] =>
  Array.from({ length: taken.size + count }, (_, i) => `c${i}`)
    .filter((name) => !taken.has(name))
    .slice(0, count);

// whether a term is one word, or one call or constructor with all that it holds
const isAtom = (term: string): boolean => PLAIN.test(term) || (/^[A-Za-z][\w.]*[({]/.test(term) && getClose(term, term.search(/[({]/)) === term.length - 1);

// whether the type of a term does not depend on its place
const hasType = (term: string): boolean => PLAIN.test(term) || (/^[A-Za-z][\w.]*\(/.test(term) && isAtom(term));

// whether the place is a whole argument of a call or a constructor, which says its type
const isArgument = (text: string, { from, to }: Span, depths: Int32Array): boolean => {
  const open = depths.subarray(0, from).findLastIndex((depth) => depth < depths[from]!);
  const before = text.slice(0, from).replace(/[~\s]+$/, "");
  return open >= 0 && /\w/.test(text[open - 1] ?? "") && /[,({[]$/.test(before) && /^\s*[,)}\]]/.test(text.slice(to));
};

// the call in the user when it is the only one
const getOnlyCall = (user: Item, name: string): Call | undefined => {
  const [found, more] = [...user.text.matchAll(getWordPattern(name))].filter(({ index }) => index > user.sig);
  if (found === undefined || more !== undefined) return undefined;
  const { index: from } = found;
  const [open, depths] = [from + name.length, getDepths(user.text)];
  const to = getClose(user.text, open, depths) + 1;
  if (user.text[open] !== "(" || to === 0 || user.text[to] === "(") return undefined;
  const pad = user.text.slice(user.text.lastIndexOf("\n", from) + 1, from);
  const above = user.text.slice(user.sig, from).split("\n").findLast((line) => !isBlank(line) && getIndent(line) < pad.length);
  const next = user.text.slice(to).split("\n").slice(1).find((line) => !isBlank(line));
  const isLast =
    depths[from] === 0 && pad.trim() === "" && /^[^\S\n]*(?:\n|$)/.test(user.text.slice(to)) &&
    (above === undefined || CASE.test(above)) && (next === undefined || getIndent(next) < pad.length);
  const args = getSplit(user.text.slice(open + 1, to - 1), ",").map((arg) => arg.replace(/^~/, ""));
  return { from, to, args, pad: isLast ? pad : undefined };
};

// why an argument can not stand for its parameter in the body, or undefined
const getMisfit = (body: string, param: string, arg: string): string | undefined => {
  const uses = [...body.matchAll(getWordPattern(param))].map(({ index: from }) => ({ from, to: from + param.length }));
  // the lemma can say a type as A -> B that the user only has by a name
  if (uses.some(({ to }) => body[to] === "(")) return "it calls an argument";
  if (PLAIN.test(arg)) return undefined;
  const depths = getDepths(body);
  if (body.split("\n").some((line) => (MATCH.test(line) && getWords(line).includes(param)) || SPLIT.exec(line)?.[2] === param)) return "it matches on a term that is no variable";
  if (!hasType(arg) && uses.some((use) => !isArgument(body, use, depths))) return "an argument has no type of its own";
  return arg.includes("\n") && uses.length > 1 ? "it copies an argument of more than one line" : undefined;
};

// how many bytes a name for a term saves that comes so many times, in a block with this margin
const getGain = (uses: number, term: string, pad: string): number => uses * (term.length - 2) - `${pad}+c0 = ${term}\n`.length;

// why the body of the lemma can not stand in the place of the call, or undefined
const getObstacle = (user: Item, lemma: Item, { args, pad }: Call): string | undefined => {
  const body = getBody(lemma);
  const params = getParams(lemma);
  if (!lemma.text.startsWith(`def ${lemma.name}(`) || params.length !== args.length) return "the call gives not each argument";
  if (getWordPattern(lemma.name).test(body)) return "it calls itself";
  if (body.includes("#")) return "it has a comment";
  if (pad === undefined && body.includes("\n")) return "it has statements, and the call is inside a term";
  const bound = getBound(body);
  const others = new Set([...getParams(user), ...getBound(getBody(user))]);
  if (params.some((param) => bound.has(param))) return "it binds the name of a parameter again";
  if (getWords(body).some((word) => others.has(word) && !bound.has(word) && !params.includes(word))) return "the user has another meaning for a name in it";
  return params.map((param, i) => getMisfit(body, param, args[i]!)).find((why) => why !== undefined);
};

// the user with the body of the lemma in the place of its only call
export const getInlined = (user: Item, lemma: Item): Outcome => {
  const call = getOnlyCall(user, lemma.name);
  const obstacle = call === undefined ? "it has no single call" : getObstacle(user, lemma, call);
  if (call === undefined || obstacle !== undefined) return { refused: obstacle! };
  const { from, to, args, pad } = call;
  const [body, params] = [getBody(lemma), getParams(lemma)];
  const words = new Set(user.text.match(/\w+/g));
  const clashes = [...getBound(body)].filter((name) => name !== "_" && words.has(name));
  // a long argument that comes more than once gets a name
  const named = params.filter((param, i) => {
    const arg = args[i]!;
    return pad !== undefined && !PLAIN.test(arg) && hasType(arg) && getGain(getWords(body).filter((word) => word === param).length, arg, pad) > 0;
  });
  const fresh = getFresh(new Set([...words, ...(body.match(/\w+/g) ?? []), ...params]), clashes.length + named.length);
  const values = new Map([
    ...params.map((param, i) => [param, isAtom(args[i]!) ? args[i]! : `(${args[i]})`] as const),
    ...[...clashes, ...named].map((name, i) => [name, fresh[i]!] as const),
  ]);
  const term = body.replace(WORD, (word) => values.get(word) ?? word);
  const getText = (middle: string): string => user.text.slice(0, from) + middle + user.text.slice(to);
  if (pad === undefined) {
    const line = term.trim();
    const isWhole = isArgument(user.text, call, getDepths(user.text));
    return isWhole || hasType(line) ? { text: getText(isWhole || isAtom(line) ? line : `(${line})`) } : { refused: "it has no type of its own" };
  }
  const names = named.map((param) => `+${values.get(param)} = ${args[params.indexOf(param)]}`);
  const text = getText([...names, ...term.split("\n").map((line) => line.slice(getIndent(body)))].join(`\n${pad}`));
  return isOrdered(getParams(user), text.slice(user.sig + 1)) ? { text } : { refused: "a match would come out of order" };
};

// the block of the lines from from to to, and those in it, each one after the block that holds it
const getBlocks = (lines: readonly string[], from: number, to: number, parent: number, at: number, names: readonly string[]): readonly Block[] => {
  const arms: [number, number][] = [];
  const binds = new Map(names.map((name) => [name, from - 1]));
  for (let i = from; i < to; i++) {
    const line = lines[i]!;
    const size = lines.slice(i + 1, to).findIndex((next) => !isBlank(next) && getIndent(next) <= getIndent(line));
    const end = size < 0 ? to : i + 1 + size;
    if (CASE.test(line)) {
      arms.push([i, end]);
      i = end - 1;
    } else if (!isBlank(line) && !MATCH.test(line))
      for (const name of getStatementNames(line)) binds.set(name, binds.has(name) ? TWICE : end - 1);
  }
  const below: Block[] = [];
  for (const [i, end] of arms) below.push(...getBlocks(lines, i + 1, end, at, at + 1 + below.length, CASE.exec(lines[i]!)![1]!.match(BOUND) ?? []));
  return [{ from, to, parent, binds }, ...below];
};

// the calls of a text that stand on one line, but for those in a ~ argument, which is closed, so it can not have a name for one,
// and those that are called again, since a name has only the type that the call says
const getCalls = (text: string): readonly Span[] => {
  const calls: Span[] = [];
  // where each open bracket, or the name before it, begins, and whether it stands in a ~ argument
  const open: { readonly from: number; readonly isClosed: boolean }[] = [];
  let isClosed = false;
  for (let i = 0; i < text.length; i++) {
    const letter = text[i]!;
    if (letter === "#") i = text.indexOf("\n", i) < 0 ? text.length : text.indexOf("\n", i);
    else if (letter === "~") isClosed = true;
    else if (letter === ",") isClosed = open.at(-1)?.isClosed ?? false;
    else if ("({[".includes(letter)) open.push({ from: letter === "(" ? i - /[\w.]*$/.exec(text.slice(Math.max(0, i - 200), i))![0].length : i, isClosed });
    else if (")}]".includes(letter)) {
      const call = open.pop();
      isClosed = call?.isClosed ?? false;
      if (call !== undefined && !isClosed && text[i + 1] !== "(" && /[A-Za-z]/.test(text[call.from]!) && !text.slice(call.from, i).includes("\n")) calls.push({ from: call.from, to: i + 1 });
    }
  }
  return calls;
};

const getLayout = (body: string, params: readonly string[]): Layout => {
  const lines = body.split("\n");
  const blocks = getBlocks(lines, 0, lines.length, -1, 0, params);
  const starts = lines.reduce<number[]>((all, line) => [...all, all.at(-1)! + line.length + 1], [0]);
  return { lines, blocks, starts, owners: lines.map((_, i) => blocks.findLastIndex(({ from, to }) => from <= i && i < to)) };
};

// a block and those that hold it, the innermost one first
const getPath = (blocks: readonly Block[], block: number): readonly number[] => (block < 0 ? [] : [block, ...getPath(blocks, blocks[block]!.parent)]);

// the line after which a word is there, -1 for what the body does not bind, or undefined when it is not known
const getBinding = ({ blocks, owners }: Layout, word: string, line: number, globals: ReadonlySet<string>): number | undefined => {
  const places = getPath(blocks, owners[line]!).flatMap((at) => blocks[at]!.binds.get(word) ?? []);
  if (places.includes(TWICE)) return undefined;
  return places.find((at) => at < line) ?? (globals.has(word) || /^[A-Z]/.test(word) ? -1 : undefined);
};

// the calls of a body that come more than once
const getGroups = (body: string, layout: Layout, globals: ReadonlySet<string>): readonly Group[] => {
  const inner = new Set([...getInner(body), "_"]);
  const groups = new Map<string, Group>();
  let line = 0;
  for (const { from, to } of getCalls(body).toSorted((a, b) => a.from - b.from)) {
    while (layout.starts[line + 1]! <= from) line++;
    const text = body.slice(from, to);
    const words = [...new Set(getWords(text))];
    if (CASE.test(layout.lines[line]!) || words.some((word) => inner.has(word))) continue;
    const places = words.map((word) => getBinding(layout, word, line, globals));
    if (places.includes(undefined)) continue;
    const key = [text, ...places].join();
    groups.set(key, { text, after: Math.max(-1, ...places.map(Number)), uses: [...(groups.get(key)?.uses ?? []), { from, to, line }] });
  }
  return [...groups.values()].filter(({ uses }) => uses.length > 1);
};

// where the name for a group goes, and what it saves, or undefined: before the statement of the innermost block of all uses that
// has the first one, after all that the block matches on and all that the call speaks of
const getPlace = ({ lines, blocks, starts, owners }: Layout, depths: Int32Array, { text, after, uses }: Group): Place | undefined => {
  const home = uses.map(({ line }) => getPath(blocks, owners[line]!)).reduce((a, b) => a.filter((block) => b.includes(block)))[0]!;
  const own = lines.flatMap((line, i) => (owners[i] === home && !isBlank(line) ? [i] : []));
  const pad = " ".repeat(getIndent(lines[own[0]!]!));
  const at = own.findLast((i) => i <= uses[0]!.line && depths[starts[i]!] === 0 && getIndent(lines[i]!) === pad.length) ?? -1;
  const least = own.findLast((i) => MATCH.test(lines[i]!) || SPLIT.test(lines[i]!)) ?? -1;
  const gain = getGain(uses.length, text, pad);
  return at > Math.max(after, least) && gain > 0 ? { at, pad, gain } : undefined;
};

// the body with a name for the call that saves most by it, or undefined. globals: the names of the file
const getNamedOnce = (body: string, params: readonly string[], globals: ReadonlySet<string>): string | undefined => {
  const layout = getLayout(body, params);
  const depths = getDepths(body);
  const options = getGroups(body, layout, globals).flatMap((group) => {
    const place = getPlace(layout, depths, group);
    return place === undefined ? [] : [{ ...group, ...place }];
  });
  if (options.length === 0) return undefined;
  const { at, pad, text, uses } = options.reduce((a, b) => (b.gain > a.gain ? b : a));
  const name = getFresh(new Set([...params, ...(body.match(/\w+/g) ?? []), ...globals]), 1)[0]!;
  const named = uses.reduceRight((old, { from, to }) => old.slice(0, from) + name + old.slice(to), body);
  return named.split("\n").toSpliced(at, 0, `${pad}+${name} = ${text}`).join("\n");
};

// the def with a name for each call that it has again and again
export const getNamed = (item: Item, globals: ReadonlySet<string>): Outcome => {
  const params = getParams(item);
  const first = getNamedOnce(getBody(item), params, globals);
  if (first === undefined) return { refused: "no call comes again" };
  let body = first;
  for (let next: string | undefined = first; next !== undefined; next = getNamedOnce(body, params, globals)) body = next;
  return { text: `${item.text.slice(0, item.sig)}\n${body}` };
};
