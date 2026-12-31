// the hand-made programs of lanes-ready. Control: 8 state, 9 noes, 10 dispatches until the next question
import { assemble, program } from "./asm.ts";
const head = `OpCapability Shader
OpCapability VulkanMemoryModel
OpMemoryModel Logical Vulkan
OpEntryPoint GLCompute %main "main" %id %ctl %mem
OpExecutionMode %main LocalSize 4 1 1
OpDecorate %id BuiltIn GlobalInvocationId
OpDecorate %arr ArrayStride 4
OpDecorate %buf Block
OpMemberDecorate %buf 0 Offset 0
OpDecorate %ctl DescriptorSet 0
OpDecorate %ctl Binding 0
OpDecorate %mem DescriptorSet 0
OpDecorate %mem Binding 1
%void = OpTypeVoid
%bool = OpTypeBool
%u = OpTypeInt 32 0
%v3 = OpTypeVector %u 3
%arr = OpTypeRuntimeArray %u
%buf = OpTypeStruct %arr
%pv3 = OpTypePointer Input %v3
%pb = OpTypePointer StorageBuffer %buf
%pu = OpTypePointer StorageBuffer %u
%fn = OpTypeFunction %void
`;
const consts = (xs: number[]) => [...new Set(xs)].map((x) => `%k${x} = OpConstant %u ${x}\n`).join("");
const start = `%id = OpVariable %pv3 Input
%ctl = OpVariable %pb StorageBuffer
%mem = OpVariable %pb StorageBuffer
%main = OpFunction %void None %fn
%top = OpLabel
%g = OpLoad %v3 %id
%n = OpCompositeExtract %u %g 0
%c = OpIEqual %bool %n %k0
OpSelectionMerge %end None
OpBranchConditional %c %one %end
%one = OpLabel
`;
const end = `OpBranch %end
%end = OpLabel
OpReturn
OpFunctionEnd
`;
let n = 0;
const load = (b: string, k: number, to: string) => { const p = `%p${n++}`; return `${p} = OpAccessChain %pu %${b} %k0 %k${k}\n${to} = OpLoad %u ${p} NonPrivatePointer\n`; };
const store = (b: string, k: number, x: string) => { const p = `%p${n++}`; return `${p} = OpAccessChain %pu %${b} %k0 %k${k}\nOpStore ${p} ${x} NonPrivatePointer\n`; };
// asks for module 1, goes on in module 0 at growing distances, and then uses it, or gives up after limit noes
export const asker = (limit: number) => assemble(head + consts([0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 55, limit]) + start + load("ctl", 8, "%st") + `OpSelectionMerge %done None
OpSwitch %st %s5 0 %s0 1 %s1 2 %s2 4 %s4
%s0 = OpLabel
${store("ctl", 0, "%k4")}${store("ctl", 3, "%k1")}${store("ctl", 4, "%k1")}${store("ctl", 8, "%k1")}OpBranch %done
%s1 = OpLabel
${store("ctl", 0, "%k7")}${store("ctl", 3, "%k1")}${store("ctl", 8, "%k2")}OpBranch %done
%s2 = OpLabel
${load("ctl", 4, "%said")}${load("ctl", 9, "%noes")}%ok = OpIEqual %bool %said %k1
%m = OpSelect %u %ok %k1 %k0
%add = OpSelect %u %ok %k0 %k1
%more = OpIAdd %u %noes %add
%last = OpIEqual %bool %more %k${limit}
%no = OpSelect %u %last %k5 %k4
%nx = OpSelect %u %ok %k3 %no
${store("ctl", 1, "%m")}${store("ctl", 9, "%more")}${store("ctl", 10, "%more")}${store("ctl", 8, "%nx")}OpBranch %done
%s4 = OpLabel
${load("ctl", 10, "%w")}%z = OpIEqual %bool %w %k0
%q = OpSelect %u %z %k7 %k0
%t = OpSelect %u %z %k2 %k4
%w1 = OpISub %u %w %k1
%w2 = OpSelect %u %z %k0 %w1
${store("ctl", 0, "%q")}${store("ctl", 3, "%k1")}${store("ctl", 8, "%t")}${store("ctl", 10, "%w2")}OpBranch %done
%s5 = OpLabel
${load("ctl", 9, "%noes5")}${store("mem", 0, "%k55")}${store("mem", 1, "%k0")}${store("mem", 2, "%noes5")}${store("ctl", 0, "%k2")}${store("ctl", 3, "%k0")}${store("ctl", 4, "%k12")}OpBranch %done
%done = OpLabel
` + end);
// goes to module 1 without a question
export const jumper = () => assemble(head + consts([0, 1, 3, 4, 8]) + start + store("ctl", 0, "%k4") + store("ctl", 3, "%k1") + store("ctl", 4, "%k1") + store("ctl", 1, "%k1") + end);
// ends with 77, a value of rounds steps from the seed, and the noes
export const worker = (rounds: number, seed: number, entry = "main") => { let x = `%h0`, body = load("ctl", 11, "%h00") + `%h0 = OpIAdd %u %h00 %k${seed}\n`;
  for (let i = 1; i <= rounds; i++) { body += `%a${i} = OpIMul %u ${x} %k${(seed + 2 * i) | 1}\n%b${i} = OpShiftRightLogical %u %a${i} %k${1 + (i % 15)}\n%h${i} = OpBitwiseXor %u %a${i} %b${i}\n`; x = `%h${i}`; }
  const ks = [0, 1, 2, 3, 4, 8, 9, 11, 12, 77, seed, ...Array.from({ length: 15 }, (_, i) => i + 1), ...Array.from({ length: rounds }, (_, i) => (seed + 2 * i + 2) | 1)];
  return assemble((head + consts(ks) + start + load("ctl", 9, "%noes") + body + store("mem", 0, "%k77") + store("mem", 1, x) + store("mem", 2, "%noes") + store("ctl", 0, "%k2") + store("ctl", 3, "%k0") + store("ctl", 4, "%k12") + end).replace('"main"', `"${entry}"`)); };
export const value = (rounds: number, seed: number) => { let h = seed >>> 0; for (let i = 1; i <= rounds; i++) { const a = Math.imul(h, (seed + 2 * i) | 1) >>> 0; h = (a ^ (a >>> (1 + (i % 15)))) >>> 0; } return h; };
export { program };
// all dispatches do the same work in module 0, n times, and then it ends. asks: it asks for module 1 after the dispatches 1, 2, 4, 8, .. and does not look at the answer
export const laborer = (n: number, turns: number, asks: boolean) => assemble(head + consts([0, 1, 2, 3, 4, 7, 8, 9, 12, 77, n, turns, 1664525, 1013904223]) + start + load("ctl", 8, "%st") + load("ctl", 9, "%x0") + `%first = OpIEqual %bool %st %k0
OpBranch %loop
%loop = OpLabel
%i = OpPhi %u %k0 %one %i1 %next
%x = OpPhi %u %x0 %one %x1 %next
%go = OpULessThan %bool %i %k${turns}
OpLoopMerge %out %next None
OpBranchConditional %go %body %out
%body = OpLabel
%xm = OpIMul %u %x %k1664525
%xa = OpIAdd %u %xm %k1013904223
%xs = OpShiftRightLogical %u %xa %k7
%x1 = OpBitwiseXor %u %xa %xs
OpBranch %next
%next = OpLabel
%i1 = OpIAdd %u %i %k1
OpBranch %loop
%out = OpLabel
%st1 = OpIAdd %u %st %k1
%low = OpBitwiseAnd %u %st %st1
%pow = OpIEqual %bool %low %k0
%ask = OpSelect %u %pow %k${asks ? 7 : 0} %k0
${store("ctl", 9, "%x")}${store("ctl", 8, "%st1")}%last = OpIEqual %bool %st1 %k${n}
%s0 = OpSelect %u %last %k2 %ask
%s1 = OpSelect %u %first %k4 %s0
%n0 = OpSelect %u %first %k1 %k4
%a = OpSelect %u %last %k0 %k1
OpSelectionMerge %e2 None
OpBranchConditional %last %w %e2
%w = OpLabel
${store("mem", 0, "%x")}OpBranch %e2
%e2 = OpLabel
${store("ctl", 0, "%s1")}${store("ctl", 3, "%a")}${store("ctl", 4, "%n0")}` + end);
export const labor = (n: number, turns: number) => { let x = 0; for (let i = 0; i < n * turns; i++) { const a = (Math.imul(x, 1664525) + 1013904223) >>> 0; x = (a ^ (a >>> 7)) >>> 0; } return x; };
