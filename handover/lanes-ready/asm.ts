// a one-off assembler for echo.spvasm and widths.spvasm: only the instructions that they use
const OPS: Record<string, number> = { Capability: 17, MemoryModel: 14, EntryPoint: 15, ExecutionMode: 16, Decorate: 71, MemberDecorate: 72, TypeVoid: 19, TypeBool: 20,
  TypeInt: 21, TypeVector: 23, TypeRuntimeArray: 29, TypeStruct: 30, TypePointer: 32, TypeFunction: 33, Constant: 43, Variable: 59, Function: 54, Label: 248, Load: 61, Store: 62,
  CompositeExtract: 81, IEqual: 170, SelectionMerge: 247, BranchConditional: 250, AccessChain: 65, IAdd: 128, Switch: 251, Branch: 249, Return: 253, FunctionEnd: 56, LogicalAnd: 167, ISub: 130, IMul: 132, Select: 169, BitwiseXor: 198, ShiftRightLogical: 194, LoopMerge: 246, Phi: 245, ULessThan: 176, BitwiseAnd: 199 };
const WORDS: Record<string, number> = { Shader: 1, VulkanMemoryModel: 5345, Logical: 0, Vulkan: 3, GLCompute: 5, LocalSize: 17, BuiltIn: 11, GlobalInvocationId: 28, ArrayStride: 6, Block: 2,
  Offset: 35, DescriptorSet: 34, Binding: 33, Input: 1, StorageBuffer: 12, None: 0, NonPrivatePointer: 32 };
const TYPED = new Set(["Constant", "Variable", "Function", "Load", "CompositeExtract", "IEqual", "AccessChain", "IAdd", "LogicalAnd", "ISub", "IMul", "Select", "BitwiseXor", "ShiftRightLogical", "Phi", "ULessThan", "BitwiseAnd"]);
export const assemble = (text: string): Uint32Array<ArrayBuffer> => {
  const ids = new Map<string, number>();
  const id = (x: string) => { if (!ids.has(x)) ids.set(x, ids.size + 1); return ids.get(x)!; };
  const word = (x: string): number[] => {
    if (x.startsWith("%")) return [id(x)];
    if (x.startsWith('"')) { const b = Buffer.alloc((Math.floor((x.length - 2) / 4) + 1) * 4); b.write(x.slice(1, -1)); return [...new Uint32Array(b.buffer.slice(b.byteOffset, b.byteOffset + b.length))]; }
    if (/^\d+$/.test(x)) return [Number(x)];
    if (!(x in WORDS)) throw Error(x);
    return [WORDS[x]!];
  };
  const body = text.split("\n").map((l) => l.replace(/;.*/, "").trim()).filter(Boolean).flatMap((l) => {
    const [, result, op = "", rest = ""] = /^(?:(%\w+) = )?Op(\w+)\s*(.*)$/.exec(l)!;
    const xs = rest.split(/\s+/).filter(Boolean);
    if (!(op in OPS)) throw Error(op);
    const args = result === undefined ? xs : TYPED.has(op) ? [xs[0]!, result, ...xs.slice(1)] : [result, ...xs];
    const ws = args.flatMap(word);
    return [((ws.length + 1) << 16) | OPS[op]!, ...ws];
  });
  return Uint32Array.from([0x07230203, 0x00010500, 0, ids.size + 1, 0, ...body]);
};

// a program of these modules, with no code
export const program = (...ms: Uint32Array[]) => new Uint8Array(Uint32Array.from([ms.length, ...ms.map((m) => m.length), ...ms.flatMap((m) => [...m])]).buffer);
