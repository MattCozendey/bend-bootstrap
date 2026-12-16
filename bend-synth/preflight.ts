// Fast multi-error static pre-flight checker for Bend2 files.
// Reports common syntax/binder/match/call errors in one pass before invoking `bun run bend`.
// Usage: bun tools/bend-synth/preflight.ts <file-or-dir> [...]

import * as fs from "node:fs";
import * as path from "node:path";
import {
  bracketDelta,
  buildLineStarts,
  calleesOf,
  depthsOf,
  exportsOfFile,
  extractTopLevelDefs,
  findMatchingAngle,
  findMatchingParen,
  findTopLevelColon,
  hasTopLevelArrow,
  importsOf,
  indentOf,
  offsetToLine,
  parseImports,
  readCleanedLines,
  resolveCallee,
  splitTopLevel,
  splitTopLevelCommas,
  type Callee,
  type DefInfo,
  type Finding,
  type ImportDecl,
  type ParamInfo,
} from "./preflight_parse.ts";

type ScopeFrame = {
  readonly indent: number;
  sawStatement: boolean;
  maxMatchedParamIdx: number;
  lastMatchScrutinees: readonly (number | undefined)[];
  inCaseHeader: boolean;
  caseHeaderDepth: number;
};

const collectLocalTypeBinders = (typeText: string): ReadonlySet<string> =>
  new Set(
    [
      ...typeText.matchAll(
        /(?:@?[+-]?\s*|,\s*)([A-Za-z_][A-Za-z0-9_]*)\s*(?::(?!:)|=>)/g,
      ),
    ].map((bm) => bm[1]),
  );

const checkTildeForwardDeps = (
  file: string,
  def: DefInfo,
  p: ParamInfo,
): readonly Finding[] => {
  if (!p.isTilde || p.typeText.length === 0) return [];
  const localBinders = collectLocalTypeBinders(p.typeText);
  return def.params.flatMap((later) => {
    if (later.index <= p.index || localBinders.has(later.name)) return [];
    const esc = later.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    const re = new RegExp(`(?<![A-Za-z0-9_.])${esc}(?![A-Za-z0-9_])`);
    return re.test(p.typeText)
      ? [
          {
            file,
            line: p.line,
            rule: "tilde-param-deps",
            message: `in '${def.name}': '~${p.name}' references later parameter '${later.name}'`,
          },
        ]
      : [];
  });
};

const checkDefParamBinders = (
  file: string,
  def: DefInfo,
): readonly Finding[] => {
  const findings: Finding[] = [];
  let sawNonTilde = false;
  for (const p of def.params) {
    if (p.isTilde && sawNonTilde) {
      findings.push({
        file,
        line: p.line,
        rule: "non-leading-tilde",
        message: `in '${def.name}': '~${p.name}' appears after a non-~ binder (only leading binders take ~)`,
      });
    } else if (!p.isTilde) {
      sawNonTilde = true;
    }
    if (p.isPlus && p.typeText.length > 0 && hasTopLevelArrow(p.typeText)) {
      findings.push({
        file,
        line: p.line,
        rule: "plus-on-arrow-type",
        message: `in '${def.name}': '+${p.name}' has a function (Type) annotation; Bend only permits '+' on Data types`,
      });
    }
    findings.push(...checkTildeForwardDeps(file, def, p));
  }
  return findings;
};

const checkTildeOrder = (
  file: string,
  defs: readonly DefInfo[],
): readonly Finding[] =>
  defs.flatMap((def) =>
    def.kind === "def" ? checkDefParamBinders(file, def) : [],
  );

const checkForbidden = (
  file: string,
  cleanedLines: readonly string[],
): readonly Finding[] =>
  cleanedLines.flatMap((line, i) => {
    const out: Finding[] = [];
    if (line.includes("@unsafe")) {
      out.push({
        file,
        line: i + 1,
        rule: "forbidden-unsafe",
        message: "uses '@unsafe' (forbidden)",
      });
    }
    if (/(^|[\s(,:{=])\?($|[\s),;:}])/.test(line)) {
      out.push({
        file,
        line: i + 1,
        rule: "proof-hole",
        message: "contains '?' proof hole",
      });
    }
    return out;
  });

const splitCasePatterns = (raw: string): readonly string[] =>
  splitTopLevel(raw, " ")
    .map((p) => p.text)
    .filter((t) => t.length > 0);

const isVarOrWildcardPattern = (pat: string): boolean =>
  pat === "_" || /^[a-z_][A-Za-z0-9_]*$/.test(pat);

const destructuredParam = (trimmed: string): string | undefined => {
  if (!trimmed.startsWith("(")) return undefined;
  const close = findMatchingParen(trimmed, 0);
  if (close === -1) return undefined;
  return /^=(?!=)\s*([A-Za-z_][A-Za-z0-9_]*)\s*$/.exec(
    trimmed.slice(close + 1).trim(),
  )?.[1];
};

const isLocalStatement = (trimmed: string): boolean => {
  if (trimmed.startsWith("%")) return true;
  if (trimmed.startsWith("case ") || trimmed.startsWith("match ")) return false;
  if (destructuredParam(trimmed) !== undefined) return false;
  if (trimmed.startsWith("(")) {
    const close = findMatchingParen(trimmed, 0);
    return close !== -1 && /^=(?!=)/.test(trimmed.slice(close + 1).trim());
  }
  return /^[+-]?[A-Za-z_][A-Za-z0-9_]*\s*=(?!=)/.test(trimmed);
};

const nextMatchedParamIdx = (
  parent: ScopeFrame,
  pats: readonly string[],
): number => {
  let branchMax = parent.maxMatchedParamIdx;
  const limit = Math.min(pats.length, parent.lastMatchScrutinees.length);
  for (let k = 0; k < limit; k++) {
    const pIdx = parent.lastMatchScrutinees[k];
    if (pIdx !== undefined && !isVarOrWildcardPattern(pats[k])) {
      branchMax = Math.max(branchMax, pIdx);
    }
  }
  return branchMax;
};

const checkCaseArity = (
  file: string,
  defName: string,
  lineNo: number,
  complete: boolean,
  patsRaw: string,
  pats: readonly string[],
  expected: number,
): Finding | undefined => {
  if (!complete || patsRaw.includes("<>") || expected === 0) return undefined;
  if (pats.length === expected) return undefined;
  return {
    file,
    line: lineNo,
    rule: "case-pattern-arity",
    message: `in '${defName}': 'case' has ${pats.length} pattern(s), expected ${expected}`,
  };
};

const pushCaseScope = (
  file: string,
  defName: string,
  lineNo: number,
  stack: ScopeFrame[],
  indent: number,
  trimmed: string,
): Finding | undefined => {
  while (stack.length > 1 && indent <= stack[stack.length - 1].indent)
    stack.pop();
  const parent = stack[stack.length - 1];
  const colonIdx = findTopLevelColon(trimmed);
  const complete = colonIdx !== -1;
  const patsRaw = (
    complete ? trimmed.slice(5, colonIdx) : trimmed.slice(5)
  ).trim();
  const pats = splitCasePatterns(patsRaw);
  const finding = checkCaseArity(
    file,
    defName,
    lineNo,
    complete,
    patsRaw,
    pats,
    parent.lastMatchScrutinees.length,
  );
  stack.push({
    indent: indent + 1,
    sawStatement: parent.sawStatement,
    maxMatchedParamIdx: nextMatchedParamIdx(parent, pats),
    lastMatchScrutinees: [],
    inCaseHeader: !complete,
    caseHeaderDepth: complete ? 0 : Math.max(0, depthsOf(trimmed).at(-1) ?? 0),
  });
  return finding;
};

const checkBinderPosition = (
  file: string,
  defName: string,
  lineNo: number,
  verb: "matched" | "destructured",
  name: string,
  idx: number,
  frame: ScopeFrame,
): Finding | undefined => {
  if (frame.sawStatement) {
    return {
      file,
      line: lineNo,
      rule: "match-after-statement",
      message: `in '${defName}': parameter '${name}' ${verb} after a local binding or '%' rewrite`,
    };
  }
  if (idx < frame.maxMatchedParamIdx) {
    return {
      file,
      line: lineNo,
      rule: "match-binder-order",
      message: `in '${defName}': parameter '${name}' (#${idx + 1}) ${verb} after a later parameter (#${frame.maxMatchedParamIdx + 1})`,
    };
  }
  return undefined;
};

const checkMatchLine = (
  file: string,
  defName: string,
  lineNo: number,
  trimmed: string,
  paramIndexByName: ReadonlyMap<string, number>,
  frame: ScopeFrame,
): readonly Finding[] => {
  const colonIdx = trimmed.lastIndexOf(":");
  const scrutineesRaw = (
    colonIdx === -1 ? trimmed.slice(6) : trimmed.slice(6, colonIdx)
  ).trim();
  if (scrutineesRaw.includes("(")) {
    return [
      {
        file,
        line: lineNo,
        rule: "match-computed-expr",
        message: `in '${defName}': 'match ${scrutineesRaw}:' matches a computed expression (hoist into a helper)`,
      },
    ];
  }
  if (scrutineesRaw.length === 0) return [];
  const tokens = scrutineesRaw.split(/\s+/);
  frame.lastMatchScrutinees = tokens.map((tok) => paramIndexByName.get(tok));
  return tokens.flatMap((tok) => {
    const idx = paramIndexByName.get(tok);
    if (idx === undefined) return [];
    const f = checkBinderPosition(
      file,
      defName,
      lineNo,
      "matched",
      tok,
      idx,
      frame,
    );
    return f ? [f] : [];
  });
};

const advanceCaseHeader = (top: ScopeFrame, trimmed: string): void => {
  if (findTopLevelColon(trimmed, top.caseHeaderDepth) !== -1) {
    top.inCaseHeader = false;
    top.caseHeaderDepth = 0;
  } else {
    top.caseHeaderDepth = Math.max(
      0,
      depthsOf(trimmed, top.caseHeaderDepth).at(-1) ?? 0,
    );
  }
};

const checkDestructuredLine = (
  file: string,
  defName: string,
  lineNo: number,
  dParam: string,
  paramIndexByName: ReadonlyMap<string, number>,
  frame: ScopeFrame,
): readonly Finding[] => {
  const idx = paramIndexByName.get(dParam);
  if (idx === undefined) return [];
  const f = checkBinderPosition(
    file,
    defName,
    lineNo,
    "destructured",
    dParam,
    idx,
    frame,
  );
  if (f) return [f];
  frame.maxMatchedParamIdx = Math.max(frame.maxMatchedParamIdx, idx);
  return [];
};

const stepDefMatchLine = (
  file: string,
  defName: string,
  lineNo: number,
  raw: string,
  paramIndexByName: ReadonlyMap<string, number>,
  stack: ScopeFrame[],
): readonly Finding[] => {
  const trimmed = raw.trim();
  if (trimmed.length === 0) return [];
  const top = stack[stack.length - 1];
  if (top.inCaseHeader) {
    advanceCaseHeader(top, trimmed);
    return [];
  }
  const indent = indentOf(raw);
  while (stack.length > 1 && indent < stack[stack.length - 1].indent)
    stack.pop();
  if (trimmed.startsWith("case ")) {
    const cf = pushCaseScope(file, defName, lineNo, stack, indent, trimmed);
    return cf ? [cf] : [];
  }
  const frame = stack[stack.length - 1];
  if (trimmed.startsWith("match "))
    return checkMatchLine(
      file,
      defName,
      lineNo,
      trimmed,
      paramIndexByName,
      frame,
    );
  const dParam = destructuredParam(trimmed);
  if (dParam !== undefined)
    return checkDestructuredLine(
      file,
      defName,
      lineNo,
      dParam,
      paramIndexByName,
      frame,
    );
  if (isLocalStatement(trimmed)) frame.sawStatement = true;
  return [];
};

const checkMatchesInDef = (
  file: string,
  def: DefInfo,
  cleanedLines: readonly string[],
): readonly Finding[] => {
  if (def.kind !== "def") return [];
  const paramIndexByName = new Map(def.params.map((p) => [p.name, p.index]));
  const stack: ScopeFrame[] = [
    {
      indent: 0,
      sawStatement: false,
      maxMatchedParamIdx: -1,
      lastMatchScrutinees: [],
      inCaseHeader: false,
      caseHeaderDepth: 0,
    },
  ];
  const findings: Finding[] = [];
  for (let lineNo = def.bodyStartLine; lineNo <= def.endLine; lineNo++) {
    findings.push(
      ...stepDefMatchLine(
        file,
        def.name,
        lineNo,
        cleanedLines[lineNo - 1],
        paramIndexByName,
        stack,
      ),
    );
  }
  return findings;
};

const checkCallTildeArgs = (
  file: string,
  name: string,
  tildeMask: readonly boolean[],
  argsText: string,
  lineNo: number,
): readonly Finding[] => {
  const args = splitTopLevelCommas(argsText, lineNo);
  const count = Math.min(args.length, tildeMask.length);
  const out: Finding[] = [];
  for (let k = 0; k < count; k++) {
    if (!tildeMask[k] && args[k].text.startsWith("~")) {
      out.push({
        file,
        line: args[k].line,
        rule: "unexpected-tilde-arg",
        message: `call to '${name}': arg #${k + 1} ('${args[k].text.slice(0, 30)}') has '~' for a non-~ param`,
      });
    }
  }
  return out;
};

const checkLocalTildeCalls = (
  file: string,
  defs: readonly DefInfo[],
  cleanedLines: readonly string[],
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  const tildeDefs = defs
    .filter((d) => d.kind === "def" && d.params.some((p) => p.isTilde))
    .map((d) => [d.name, d.params.map((p) => p.isTilde)] as const);
  if (tildeDefs.length === 0) return [];

  return tildeDefs.flatMap(([name, tildeMask]) => {
    const re = new RegExp(
      `(?<![A-Za-z0-9_.])(${name.replaceAll(".", "\\.")})\\(`,
      "g",
    );
    return [...fullText.matchAll(re)].flatMap((m) => {
      const idx = m.index ?? 0;
      const lineNo = offsetToLine(lineStarts, idx);
      if (cleanedLines[lineNo - 1].trimStart().startsWith(`def ${name}(`))
        return [];
      const openOff = idx + name.length;
      if (depths[openOff] === -1) return [];
      const closeOff = findMatchingParen(fullText, openOff, depths);
      if (closeOff === -1) return [];
      return checkCallTildeArgs(
        file,
        name,
        tildeMask,
        fullText.slice(openOff + 1, closeOff),
        lineNo,
      );
    });
  });
};

const checkDefForwardRefs = (
  file: string,
  d: DefInfo,
  cleanedLines: readonly string[],
  defLineByName: ReadonlyMap<string, number>,
): readonly Finding[] => {
  const callRe = /(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_.]*)\(/g;
  const paramNames = new Set(d.params.map((p) => p.name));
  const out: Finding[] = [];
  for (let lineNo = d.bodyStartLine; lineNo <= d.endLine; lineNo++) {
    for (const m of cleanedLines[lineNo - 1].matchAll(callRe)) {
      const targetLine = paramNames.has(m[1])
        ? undefined
        : defLineByName.get(m[1]);
      if (targetLine !== undefined && targetLine > d.line) {
        out.push({
          file,
          line: lineNo,
          rule: "forward-def-ref",
          message: `in '${d.name}': calls '${m[1]}' which is defined later at line ${targetLine} (defs are checked in file order)`,
        });
      }
    }
  }
  return out;
};

const checkForwardDefRefs = (
  file: string,
  defs: readonly DefInfo[],
  cleanedLines: readonly string[],
): readonly Finding[] => {
  const defLineByName = new Map<string, number>();
  for (const d of defs) {
    if (d.kind === "def" && !defLineByName.has(d.name))
      defLineByName.set(d.name, d.line);
  }
  return defs.flatMap((d) =>
    d.kind === "def"
      ? checkDefForwardRefs(file, d, cleanedLines, defLineByName)
      : [],
  );
};

const takesMore = (
  c: Callee,
  local: ReadonlyMap<string, Callee>,
  imports: ReadonlyMap<string, ReadonlyMap<string, Callee>>,
): boolean => {
  const head = /^\s*([A-Za-z_][A-Za-z0-9_.]*)/.exec(c.result)?.[1];
  return (
    hasTopLevelArrow(c.result) ||
    (head !== undefined &&
      (c.params.has(head) || resolveCallee(head, local, imports) !== undefined))
  );
};

const checkSingleCallArity = (
  file: string,
  defName: string,
  name: string,
  callee: Callee,
  openOff: number,
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  if (depths[openOff] === -1) return [];
  const closeOff = findMatchingParen(fullText, openOff, depths);
  if (closeOff === -1) return [];
  const line = offsetToLine(lineStarts, openOff);
  const given = splitTopLevelCommas(
    fullText.slice(openOff + 1, closeOff),
    line,
  ).length;
  return given <= callee.arity
    ? []
    : [
        {
          file,
          line,
          rule: "call-arity",
          message: `in '${defName}': '${name}' takes ${callee.arity} argument(s), given ${given}`,
        },
      ];
};

const checkDefCallArity = (
  file: string,
  d: DefInfo,
  local: ReadonlyMap<string, Callee>,
  impMap: ReadonlyMap<string, ReadonlyMap<string, Callee>>,
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  const callRe = /(?<![A-Za-z0-9_.~])([A-Za-z_][A-Za-z0-9_.]*)\(/g;
  const shadowed = new Set(d.params.map((p) => p.name));
  const from = lineStarts[d.bodyStartLine - 1] ?? fullText.length;
  const to = lineStarts[d.endLine] ?? fullText.length;
  return [...fullText.slice(from, to).matchAll(callRe)].flatMap((m) => {
    const callee = shadowed.has(m[1])
      ? undefined
      : resolveCallee(m[1], local, impMap);
    if (callee === undefined || takesMore(callee, local, impMap)) return [];
    return checkSingleCallArity(
      file,
      d.name,
      m[1],
      callee,
      from + (m.index ?? 0) + m[1].length,
      fullText,
      lineStarts,
      depths,
    );
  });
};

const checkCallArity = (
  file: string,
  defs: readonly DefInfo[],
  imports: readonly ImportDecl[],
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  const local = calleesOf(defs);
  const impMap = importsOf(imports);
  return defs.flatMap((d) =>
    checkDefCallArity(file, d, local, impMap, fullText, lineStarts, depths),
  );
};

const checkBracketBalance = (
  file: string,
  defs: readonly DefInfo[],
  cleanedLines: readonly string[],
): readonly Finding[] =>
  defs.flatMap((d) => {
    const text = cleanedLines.slice(d.line - 1, d.endLine).join("\n");
    const depths = depthsOf(text);
    let depth = 0;
    for (let i = 0; i < text.length; i++) {
      if (depths[i] === -1) continue;
      depth += bracketDelta(text[i], text[i - 1]);
      if (depth < 0) {
        const line = d.line + (text.slice(0, i).match(/\n/g)?.length ?? 0);
        return [
          {
            file,
            line,
            rule: "bracket-balance",
            message: `in '${d.name}': '${text[i]}' closes a bracket that is not open`,
          },
        ];
      }
    }
    return depth === 0
      ? []
      : [
          {
            file,
            line: d.line,
            rule: "bracket-balance",
            message: `in '${d.name}': ${depth} bracket(s) left open`,
          },
        ];
  });

const hasExportOrPrefix = (
  names: ReadonlySet<string>,
  rest: string,
): boolean => {
  if (names.has(rest)) return true;
  let idx = rest.lastIndexOf(".");
  while (idx > 0) {
    if (names.has(rest.slice(0, idx))) return true;
    idx = rest.lastIndexOf(".", idx - 1);
  }
  return false;
};

type AliasExportEntry = {
  readonly target: string;
  readonly names: ReadonlySet<string>;
};

const buildAliasExports = (
  imports: readonly ImportDecl[],
): ReadonlyMap<string, AliasExportEntry> =>
  new Map(
    imports.flatMap((imp) =>
      imp.alias !== undefined && fs.existsSync(imp.resolvedPath)
        ? [
            [
              imp.alias,
              { target: imp.rawPath, names: exportsOfFile(imp.resolvedPath) },
            ] as const,
          ]
        : [],
    ),
  );

const checkDefQualifiedRefs = (
  file: string,
  d: DefInfo,
  aliasExports: ReadonlyMap<string, AliasExportEntry>,
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  const refRe =
    /(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_.]*)/g;
  const shadowed = new Set(d.params.map((p) => p.name));
  const from = lineStarts[d.line - 1] ?? fullText.length;
  const to = lineStarts[d.endLine] ?? fullText.length;
  return [...fullText.slice(from, to).matchAll(refRe)].flatMap((m) => {
    const entry = shadowed.has(m[1]) ? undefined : aliasExports.get(m[1]);
    const absOff = from + (m.index ?? 0);
    if (
      entry === undefined ||
      depths[absOff] === -1 ||
      hasExportOrPrefix(entry.names, m[2])
    )
      return [];
    return [
      {
        file,
        line: offsetToLine(lineStarts, absOff),
        rule: "undefined-qualified-ref",
        message: `in '${d.name}': '${m[1]}.${m[2]}' is not defined in '${entry.target}'`,
      },
    ];
  });
};

const checkQualifiedRefs = (
  file: string,
  defs: readonly DefInfo[],
  imports: readonly ImportDecl[],
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] => {
  const aliasExports = buildAliasExports(imports);
  if (aliasExports.size === 0) return [];
  return defs.flatMap((d) =>
    checkDefQualifiedRefs(file, d, aliasExports, fullText, lineStarts, depths),
  );
};

const checkEitherArity = (
  file: string,
  fullText: string,
  lineStarts: readonly number[],
  depths: readonly number[],
): readonly Finding[] =>
  [...fullText.matchAll(/(?<![A-Za-z0-9_.])Either</g)].flatMap((m) => {
    const openOff = (m.index ?? 0) + "Either".length;
    if (depths[openOff] === -1) return [];
    const closeOff = findMatchingAngle(fullText, openOff, depths);
    if (closeOff === -1) return [];
    const line = offsetToLine(lineStarts, openOff);
    const args = splitTopLevelCommas(
      fullText.slice(openOff + 1, closeOff),
      line,
    );
    return args.length === 2 || args.length === 4
      ? []
      : [
          {
            file,
            line,
            rule: "either-arity",
            message: `Either takes 2 or 4 type arguments (Either<L, R> or Either<&q1, &q2, L, R>), given ${args.length}`,
          },
        ];
  });

const checkUnannotatedParenRhs = (
  file: string,
  defName: string,
  lineNo: number,
  binder: string,
  inner: string,
  afterClose: string,
): Finding | undefined => {
  const nextToken = afterClose.split(/\s+/)[0] ?? "";
  if (nextToken.startsWith(":")) return undefined;
  if (inner.startsWith("%")) {
    return {
      file,
      line: lineNo,
      rule: "unannotated-let-rhs",
      message: `in '${defName}': '${binder} = (...)' binds an unannotated '%' rewrite (wrap as '{(...): Type}')`,
    };
  }
  if (splitTopLevelCommas(inner, lineNo).length >= 2) {
    return {
      file,
      line: lineNo,
      rule: "unannotated-let-rhs",
      message: `in '${defName}': '${binder} = (..., ...)' binds an unannotated tuple (wrap as '{(..., ...): Type}')`,
    };
  }
  return undefined;
};

const checkLetRhs = (
  file: string,
  d: DefInfo,
  lineNo: number,
  binder: string,
  rhs: string,
  cleanedLines: readonly string[],
): Finding | undefined => {
  if (rhs.startsWith("%") || /^\(\s*%/.test(rhs)) {
    return {
      file,
      line: lineNo,
      rule: "unannotated-let-rhs",
      message: `in '${d.name}': '${binder} = ...' binds an unannotated '%' rewrite (wrap as '{(...): Type}')`,
    };
  }
  if (!rhs.startsWith("(")) return undefined;
  const block =
    rhs === "(" ? cleanedLines.slice(lineNo - 1, d.endLine).join("\n") : rhs;
  const openAt = block.indexOf("(");
  const closeAt = findMatchingParen(block, openAt);
  if (closeAt === -1) return undefined;
  const after = block.slice(closeAt + 1).trim();
  if (rhs !== "(" && after.length > 0) return undefined;
  return checkUnannotatedParenRhs(
    file,
    d.name,
    lineNo,
    binder,
    block.slice(openAt + 1, closeAt).trim(),
    after,
  );
};

const checkBodyStatementLine = (
  file: string,
  d: DefInfo,
  lineNo: number,
  trimmed: string,
  cleanedLines: readonly string[],
): Finding | undefined => {
  const destr = /^\(([^=]+)\)\s*=(?!=)\s*(.+)$/.exec(trimmed);
  if (destr) {
    const rhs = destr[2].trim();
    return rhs.length > 0 && !/^[A-Za-z_][A-Za-z0-9_.]*$/.test(rhs)
      ? {
          file,
          line: lineNo,
          rule: "destructure-computed-expr",
          message: `in '${d.name}': cannot destructure computed expression '${rhs.slice(0, 40)}' (hoist into a helper parameter)`,
        }
      : undefined;
  }
  const letBind = /^[+-]?([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=)\s*(.+)$/.exec(
    trimmed,
  );
  return letBind
    ? checkLetRhs(file, d, lineNo, letBind[1], letBind[2].trim(), cleanedLines)
    : undefined;
};

const checkBodyStatements = (
  file: string,
  defs: readonly DefInfo[],
  cleanedLines: readonly string[],
): readonly Finding[] =>
  defs.flatMap((d) => {
    if (d.kind !== "def") return [];
    const findings: Finding[] = [];
    let depth = 0;
    for (let lineNo = d.bodyStartLine; lineNo <= d.endLine; lineNo++) {
      const line = cleanedLines[lineNo - 1];
      const startDepth = depth;
      depth = Math.max(0, depthsOf(line, depth).at(-1) ?? 0);
      if (startDepth !== 0 || line.trim().length === 0) continue;
      const f = checkBodyStatementLine(
        file,
        d,
        lineNo,
        line.trim(),
        cleanedLines,
      );
      if (f) findings.push(f);
    }
    return findings;
  });

const checkImports = (
  file: string,
  imports: readonly ImportDecl[],
): readonly Finding[] => {
  const findings: Finding[] = [];
  const seenAliases = new Map<string, number>();
  for (const imp of imports) {
    if (!fs.existsSync(imp.resolvedPath)) {
      findings.push({
        file,
        line: imp.line,
        rule: "missing-import",
        message: `import '${imp.rawPath}' does not exist (resolved to '${imp.resolvedPath}')`,
      });
    }
    if (imp.alias === undefined) continue;
    const prev = seenAliases.get(imp.alias);
    if (prev !== undefined) {
      findings.push({
        file,
        line: imp.line,
        rule: "duplicate-import-alias",
        message: `duplicate import alias '${imp.alias}' (first imported at line ${prev})`,
      });
    } else {
      seenAliases.set(imp.alias, imp.line);
    }
  }
  return findings;
};

const checkFile = (file: string): readonly Finding[] => {
  const cleanedLines = readCleanedLines(file);
  const imports = parseImports(file, cleanedLines);
  const { defs, duplicates } = extractTopLevelDefs(file, cleanedLines);
  const fullText = cleanedLines.join("\n");
  const lineStarts = buildLineStarts(fullText);
  const depths = depthsOf(fullText);
  const findings: Finding[] = [
    ...checkImports(file, imports),
    ...duplicates,
    ...checkTildeOrder(file, defs),
    ...checkForbidden(file, cleanedLines),
    ...defs.flatMap((d) => checkMatchesInDef(file, d, cleanedLines)),
    ...checkBodyStatements(file, defs, cleanedLines),
    ...checkLocalTildeCalls(
      file,
      defs,
      cleanedLines,
      fullText,
      lineStarts,
      depths,
    ),
    ...checkForwardDefRefs(file, defs, cleanedLines),
    ...checkQualifiedRefs(file, defs, imports, fullText, lineStarts, depths),
    ...checkEitherArity(file, fullText, lineStarts, depths),
    ...checkCallArity(file, defs, imports, fullText, lineStarts, depths),
    ...checkBracketBalance(file, defs, cleanedLines),
  ];
  findings.sort((a, b) => a.line - b.line || a.rule.localeCompare(b.rule));
  return findings;
};

const expandPaths = (inputs: readonly string[]): readonly string[] => {
  const out: string[] = [];
  const walk = (p: string): void => {
    if (fs.statSync(p).isDirectory()) {
      for (const entry of fs.readdirSync(p, { withFileTypes: true })) {
        walk(path.join(p, entry.name));
      }
    } else if (p.endsWith(".bend")) {
      out.push(p);
    }
  };
  for (const inp of inputs) walk(inp);
  return out;
};

if (import.meta.main) {
  const inputs = process.argv.slice(2);
  if (inputs.length === 0) {
    console.error(
      "Usage: bun tools/bend-synth/preflight.ts <file-or-dir> [...]",
    );
    process.exit(2);
  }
  const files = expandPaths(inputs);
  const allFindings = files.flatMap(checkFile);
  for (const f of allFindings) {
    console.log(`${f.file}:${f.line}: [${f.rule}] ${f.message}`);
  }
  if (allFindings.length > 0) {
    console.error(
      `PREFLIGHT FAIL: ${allFindings.length} issue(s) across ${files.length} file(s).`,
    );
    process.exit(1);
  }
  console.log(`PREFLIGHT OK: 0 issues across ${files.length} file(s).`);
}
