// Lexical, declaration, and import helpers for preflight.ts.

import * as fs from "node:fs";
import * as path from "node:path";

export type Finding = {
  readonly file: string;
  readonly line: number;
  readonly rule: string;
  readonly message: string;
};

export type ParamInfo = {
  readonly name: string;
  readonly isTilde: boolean;
  readonly isPlus: boolean;
  readonly typeText: string;
  readonly index: number;
  readonly line: number;
};

export type DefInfo = {
  readonly name: string;
  readonly kind: "def" | "type" | "law";
  readonly line: number;
  readonly params: readonly ParamInfo[];
  // the number of arguments a call takes: a def's parameters, a law's `for` binders
  readonly arity: number | undefined;
  // what a full call returns, as written after `->` (a law: its statement below its binders)
  readonly result: string;
  readonly bodyStartLine: number;
  readonly endLine: number;
};

export type Callee = {
  readonly arity: number;
  readonly result: string;
  readonly params: ReadonlySet<string>;
};

export type ImportDecl = {
  readonly line: number;
  readonly rawPath: string;
  readonly resolvedPath: string;
  readonly alias: string | undefined;
};

const OPEN_BRACKETS = new Set(["(", "{", "[", "<"]);
const CLOSE_BRACKETS = new Set([")", "}", "]"]);

export const bracketDelta = (ch: string, prev: string | undefined): number => {
  if (OPEN_BRACKETS.has(ch)) return 1;
  // `=>` and `->` are arrows, not a closing `>`
  if (CLOSE_BRACKETS.has(ch) || (ch === ">" && prev !== "=" && prev !== "-"))
    return -1;
  return 0;
};

// the bracket depth before each char of src and after its end, from depth start, or -1 inside strings
export const depthsOf = (src: string, start = 0): readonly number[] => {
  const out: number[] = [];
  let depth = start;
  let inStr = false;
  let esc = false;
  for (let i = 0; i < src.length; i++) {
    const ch = src[i];
    if (inStr) {
      out.push(-1);
      inStr = esc || ch !== '"';
      esc = !esc && ch === "\\";
    } else if (ch === '"') {
      out.push(-1);
      inStr = true;
    } else {
      out.push(depth);
      depth = Math.max(0, depth + bracketDelta(ch, src[i - 1]));
    }
  }
  out.push(inStr ? -1 : depth);
  return out;
};

export const splitTopLevel = (
  src: string,
  sep: string,
): readonly { readonly text: string; readonly start: number }[] => {
  const depths = depthsOf(src);
  const cuts = depths.flatMap((d, i) => (d === 0 && src[i] === sep ? [i] : []));
  return [-1, ...cuts].map((cut, k) => ({
    text: src.slice(cut + 1, cuts[k] ?? src.length),
    start: cut + 1,
  }));
};

export const lineHeads = (src: string): readonly number[] =>
  [...src.matchAll(/^[ \t]*(?=[^ \t\n])/gm)].map((m) => m.index + m[0].length);

export const stripComment = (line: string): string => {
  if (!line.includes("#")) return line;
  const depths = depthsOf(line);
  const hash = depths.findIndex((d, i) => d !== -1 && line[i] === "#");
  return hash === -1 ? line : line.slice(0, hash);
};

export const indentOf = (line: string): number => {
  let n = 0;
  while (n < line.length && line[n] === " ") n++;
  return n;
};

export const splitTopLevelCommas = (
  src: string,
  startLine: number,
): readonly { readonly text: string; readonly line: number }[] =>
  splitTopLevel(src, ",").flatMap(({ text, start }) => {
    const lead = text.search(/\S/);
    return lead === -1
      ? []
      : [
          {
            text: text.trim(),
            line:
              startLine +
              (src.slice(0, start + lead).match(/\n/g)?.length ?? 0),
          },
        ];
  });

export const buildLineStarts = (text: string): readonly number[] => {
  const starts: number[] = [0];
  for (let i = 0; i < text.length; i++) {
    if (text[i] === "\n") starts.push(i + 1);
  }
  return starts;
};

export const offsetToLine = (
  lineStarts: readonly number[],
  off: number,
): number => {
  let lo = 0;
  let hi = lineStarts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (lineStarts[mid] <= off) lo = mid;
    else hi = mid - 1;
  }
  return lo + 1;
};

export const findMatchingParen = (
  text: string,
  openOff: number,
  depths: readonly number[] = depthsOf(text),
): number => {
  let depth = 0;
  for (let i = openOff; i < text.length; i++) {
    if (depths[i] === -1) continue;
    if (text[i] === "(") depth++;
    else if (text[i] === ")") {
      depth--;
      if (depth === 0) return i;
    }
  }
  return -1;
};

export const findMatchingAngle = (
  src: string,
  openOff: number,
  depths: readonly number[],
): number => {
  const startDepth = depths[openOff];
  for (let i = openOff + 1; i < src.length; i++) {
    if (depths[i] === -1) continue;
    const isClose = src[i] === ">" && src[i - 1] !== "=" && src[i - 1] !== "-";
    if (isClose && depths[i] === startDepth + 1) return i;
  }
  return -1;
};

export const hasTopLevelArrow = (type: string): boolean =>
  depthsOf(type).some((d, i) => d === 0 && type.startsWith("->", i));

export const findTopLevelColon = (s: string, startDepth = 0): number =>
  depthsOf(s, startDepth).findIndex((d, i) => d === 0 && s[i] === ":");

export const readCleanedLines = (file: string): readonly string[] =>
  fs.readFileSync(file, "utf8").split(/\r?\n/).map(stripComment);

const parseParamList = (
  raw: string,
  startLine: number,
): readonly ParamInfo[] => {
  const items = splitTopLevelCommas(raw, startLine);
  return items.flatMap((item, index) => {
    const colon = item.text.indexOf(":");
    const head = (colon === -1 ? item.text : item.text.slice(0, colon)).trim();
    const typeText = colon === -1 ? "" : item.text.slice(colon + 1).trim();
    const m = /^([~+-]?)([A-Za-z_][A-Za-z0-9_.]*)$/.exec(head);
    return m
      ? [
          {
            name: m[2],
            isTilde: m[1] === "~",
            isPlus: m[1] === "+",
            typeText,
            index,
            line: item.line,
          },
        ]
      : [];
  });
};

const findBlockEnd = (lines: readonly string[], startIdx: number): number => {
  for (let j = startIdx + 1; j < lines.length; j++) {
    const t = lines[j].trim();
    const isTopDecl =
      t.length > 0 &&
      indentOf(lines[j]) === 0 &&
      /^(def|type|law|import|assert)\b/.test(t);
    if (isTopDecl) return j - 1;
  }
  return lines.length - 1;
};

const countParamsIn = (item: string): number => {
  const depths = depthsOf(item);
  return Math.max(
    1,
    lineHeads(item).filter(
      (i) =>
        depths[i] === 0 &&
        /^[~+-]?[A-Za-z_][A-Za-z0-9_.]*\s*:(?!:)/.test(item.slice(i)),
    ).length,
  );
};

const buildParsedParams = (
  buf: string,
  startLine: number,
  closeLineIdx: number,
) => ({
  params: parseParamList(buf, startLine),
  arity: splitTopLevelCommas(buf, startLine)
    .map((item) => countParamsIn(item.text))
    .reduce((a, b) => a + b, 0),
  closeLineIdx,
});

const extractDefParams = (
  lines: readonly string[],
  startIdx: number,
  endIdx: number,
): {
  readonly params: readonly ParamInfo[];
  readonly arity: number | undefined;
  readonly closeLineIdx: number;
} => {
  const openIdx = lines[startIdx].indexOf("(");
  if (openIdx === -1)
    return { params: [], arity: undefined, closeLineIdx: startIdx };

  const block = lines
    .slice(startIdx, endIdx + 1)
    .map((l, k) => (k === 0 ? l.slice(openIdx) : l))
    .join("\n");
  const closeOff = findMatchingParen(block, 0);
  if (closeOff === -1)
    return buildParsedParams(block.slice(1), startIdx + 1, startIdx);
  const inner = block.slice(1, closeOff);
  const closeLineIdx =
    startIdx + (block.slice(0, closeOff).match(/\n/g)?.length ?? 0);
  return buildParsedParams(inner, startIdx + 1, closeLineIdx);
};

const findBodyStartLine = (
  lines: readonly string[],
  closeParamLineIdx: number,
  endIdx: number,
): number => {
  let depth = 0;
  for (let j = closeParamLineIdx; j <= endIdx; j++) {
    depth = Math.max(0, depthsOf(lines[j], depth).at(-1) ?? 0);
    if (depth === 0 && lines[j].trimEnd().endsWith(":")) return j + 2;
  }
  return closeParamLineIdx + 2;
};

const countLawBinders = (
  lines: readonly string[],
  startIdx: number,
  endIdx: number,
): number =>
  lines.slice(startIdx + 1, endIdx + 1).filter((l) => /^ {2}for\s/.test(l))
    .length;

const parseDefEntry = (
  cleanedLines: readonly string[],
  i: number,
  kind: "def" | "type" | "law",
  name: string,
): DefInfo => {
  const lineNo = i + 1;
  const endIdx = findBlockEnd(cleanedLines, i);
  const { params, arity, closeLineIdx } =
    kind === "def"
      ? extractDefParams(cleanedLines, i, endIdx)
      : {
          params: [],
          arity:
            kind === "law"
              ? countLawBinders(cleanedLines, i, endIdx)
              : undefined,
          closeLineIdx: i,
        };
  const bodyStartLine =
    kind === "def"
      ? findBodyStartLine(cleanedLines, closeLineIdx, endIdx)
      : lineNo + 1;
  const signature = cleanedLines
    .slice(i, Math.max(i + 1, bodyStartLine - 1))
    .join("\n");
  const paramsClose = findMatchingParen(signature, signature.indexOf("("));
  const result =
    kind === "law"
      ? cleanedLines
          .slice(i + 1, endIdx + 1)
          .filter((l) => !/^ {2}for\s/.test(l))
          .join("\n")
      : signature.slice(paramsClose + 1).replace(/^\s*->/, "");
  return {
    name,
    kind,
    line: lineNo,
    params,
    arity,
    result,
    bodyStartLine,
    endLine: endIdx + 1,
  };
};

export const extractTopLevelDefs = (
  file: string,
  cleanedLines: readonly string[],
): {
  readonly defs: readonly DefInfo[];
  readonly duplicates: readonly Finding[];
} => {
  const defs: DefInfo[] = [];
  const seen = new Map<string, number>();
  const duplicates: Finding[] = [];

  for (let i = 0; i < cleanedLines.length; i++) {
    if (indentOf(cleanedLines[i]) !== 0) continue;
    const header = /^(def|type|law)\s+([A-Za-z_][A-Za-z0-9_.]*)/.exec(
      cleanedLines[i].trim(),
    );
    if (!header) continue;

    const kind = header[1] as "def" | "type" | "law";
    const name = header[2];
    const prevLine = seen.get(name);
    if (prevLine !== undefined) {
      duplicates.push({
        file,
        line: i + 1,
        rule: "duplicate-def",
        message: `duplicate declaration '${name}' (first declared at line ${prevLine})`,
      });
    } else {
      seen.set(name, i + 1);
    }
    defs.push(parseDefEntry(cleanedLines, i, kind, name));
  }

  return { defs, duplicates };
};

export const parseImports = (
  file: string,
  cleanedLines: readonly string[],
): readonly ImportDecl[] => {
  const dir = path.dirname(file);
  return cleanedLines.flatMap((line, i) => {
    const m =
      /^import\s+(\S+\.bend)(?:\s+as\s+([A-Za-z_][A-Za-z0-9_]*))?\s*$/.exec(
        line.trim(),
      );
    return m
      ? [
          {
            line: i + 1,
            rawPath: m[1],
            resolvedPath: path.resolve(dir, m[1]),
            alias: m[2],
          },
        ]
      : [];
  });
};

export const calleesOf = (
  defs: readonly DefInfo[],
): ReadonlyMap<string, Callee> =>
  new Map(
    defs.flatMap((d) =>
      d.kind !== "type" && d.arity !== undefined
        ? [
            [
              d.name,
              {
                arity: d.arity,
                result: d.result,
                params: new Set(d.params.map((p) => p.name)),
              },
            ],
          ]
        : [],
    ),
  );

const importedCallees = new Map<string, ReadonlyMap<string, Callee>>();

export const calleesOfFile = (file: string): ReadonlyMap<string, Callee> => {
  const known = importedCallees.get(file);
  if (known !== undefined) return known;
  const callees = fs.existsSync(file)
    ? calleesOf(extractTopLevelDefs(file, readCleanedLines(file)).defs)
    : new Map<string, Callee>();
  importedCallees.set(file, callees);
  return callees;
};

export const importsOf = (
  imports: readonly ImportDecl[],
): ReadonlyMap<string, ReadonlyMap<string, Callee>> =>
  new Map(
    imports.flatMap((imp) =>
      imp.alias !== undefined
        ? [[imp.alias, calleesOfFile(imp.resolvedPath)]]
        : [],
    ),
  );

export const resolveCallee = (
  name: string,
  local: ReadonlyMap<string, Callee>,
  imports: ReadonlyMap<string, ReadonlyMap<string, Callee>>,
): Callee | undefined => {
  const dot = name.indexOf(".");
  return (
    local.get(name) ??
    (dot === -1
      ? undefined
      : imports.get(name.slice(0, dot))?.get(name.slice(dot + 1)))
  );
};

const importedExports = new Map<string, ReadonlySet<string>>();

const recordTopDeclExport = (t: string, out: Set<string>): boolean => {
  const m = /^(def|type|law)\s+([A-Za-z_][A-Za-z0-9_.]*)/.exec(t);
  if (!m) return false;
  out.add(m[2]);
  return m[1] === "type";
};

const stepExportLine = (
  line: string,
  inType: boolean,
  out: Set<string>,
): boolean => {
  const t = line.trim();
  if (t.length === 0) return inType;
  const ind = indentOf(line);
  if (ind === 0) return recordTopDeclExport(t, out);
  if (!inType || ind !== 2) return inType;
  const cm = /^(?:case\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*(?:\{|$)/.exec(t);
  if (cm) out.add(cm[1]);
  return true;
};

export const exportsOfFile = (file: string): ReadonlySet<string> => {
  const known = importedExports.get(file);
  if (known !== undefined) return known;
  const out = new Set<string>();
  if (fs.existsSync(file)) {
    let inType = false;
    for (const line of readCleanedLines(file)) {
      inType = stepExportLine(line, inType, out);
    }
  }
  importedExports.set(file, out);
  return out;
};
