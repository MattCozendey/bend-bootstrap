// numbers FILE SEED COUNT: COUNT shaders that do each operation on integers that our compiler uses, on random numbers and those
// at the edges, as cases in FILE. Khronos' optimizer and its test framework give the results that the model must give.
#include <random>
#include <sstream>
#include "cases.hpp"
#include "deInt32.h"
#include "source/opt/build_module.h"
#include "source/opt/fold.h"
#include "source/opt/ir_context.h"

// what the operation is on: any two numbers, a second one that is not 0 or is below 32 (the others are undefined), or one number
enum class Takes { any, notZero, below32, one };
struct Operation { spv::Op op; const char *name; Takes takes; bool isTest; };
static const Operation OPERATIONS[] = {
    {spv::Op::OpIAdd, "OpIAdd", Takes::any, false},
    {spv::Op::OpISub, "OpISub", Takes::any, false},
    {spv::Op::OpIMul, "OpIMul", Takes::any, false},
    {spv::Op::OpUDiv, "OpUDiv", Takes::notZero, false},
    {spv::Op::OpUMod, "OpUMod", Takes::notZero, false},
    {spv::Op::OpBitwiseAnd, "OpBitwiseAnd", Takes::any, false},
    {spv::Op::OpBitwiseOr, "OpBitwiseOr", Takes::any, false},
    {spv::Op::OpBitwiseXor, "OpBitwiseXor", Takes::any, false},
    {spv::Op::OpShiftLeftLogical, "OpShiftLeftLogical", Takes::below32, false},
    {spv::Op::OpShiftRightLogical, "OpShiftRightLogical", Takes::below32, false},
    {spv::Op::OpIEqual, "OpIEqual", Takes::any, true},
    {spv::Op::OpINotEqual, "OpINotEqual", Takes::any, true},
    {spv::Op::OpULessThan, "OpULessThan", Takes::any, true},
    {spv::Op::OpUGreaterThanEqual, "OpUGreaterThanEqual", Takes::any, true},
    {spv::Op::OpBitCount, "OpBitCount", Takes::one, false},
};
static const uint32_t EDGES[] = {0, 1, 2, 31, 32, 33, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff};
static const uint32_t ROUNDS = 16;

static std::mt19937 g_random;
static uint32_t getNumber() {
  return g_random() % 2 ? EDGES[g_random() % std::size(EDGES)] : (uint32_t)g_random() >> g_random() % 32;
}

int main(int, char **argv) {
  g_random.seed(std::stoul(argv[2]));
  // the words of the buffer: for each operation two operands, then its result
  const uint32_t results = ROUNDS * std::size(OPERATIONS);
  std::ostringstream o;
  o << R"(OpCapability Shader
OpCapability VulkanMemoryModel
OpMemoryModel Logical Vulkan
OpEntryPoint GLCompute %main "main" %memory
OpExecutionMode %main LocalSize 1 1 1
OpDecorate %array ArrayStride 4
OpDecorate %block Block
OpMemberDecorate %block 0 Offset 0
OpDecorate %memory DescriptorSet 0
OpDecorate %memory Binding 0
%void = OpTypeVoid
%bool = OpTypeBool
%u32 = OpTypeInt 32 0
%array = OpTypeRuntimeArray %u32
%block = OpTypeStruct %array
%to_block = OpTypePointer StorageBuffer %block
%to_u32 = OpTypePointer StorageBuffer %u32
%function = OpTypeFunction %void
)";
  for (uint32_t k = 0; k < 3 * results; k++) o << "%" << k << " = OpConstant %u32 " << k << "\n";
  o << "%memory = OpVariable %to_block StorageBuffer\n%main = OpFunction %void None %function\n%start = OpLabel\n";
  for (uint32_t k = 0; k < results; k++) {
    const auto &[op, name, takes, isTest] = OPERATIONS[k % std::size(OPERATIONS)];
    for (uint32_t w = 3 * k; w < 3 * k + 3; w++) o << "%at" << w << " = OpAccessChain %to_u32 %memory %0 %" << w << "\n";
    o << "%x" << k << " = OpLoad %u32 %at" << 3 * k << "\n%y" << k << " = OpLoad %u32 %at" << 3 * k + 1 << "\n";
    o << (isTest ? "%t" : "%r") << k << " = " << name << (isTest ? " %bool %x" : " %u32 %x") << k;
    if (takes != Takes::one) o << " %y" << k;
    if (isTest) o << "\n%r" << k << " = OpSelect %u32 %t" << k << " %1 %0";
    o << "\nOpStore %at" << 3 * k + 2 << " %r" << k << "\n";
  }
  o << "OpReturn\nOpFunctionEnd\n";
  Words module;
  if (!spvtools::SpirvTools(SPV_ENV_UNIVERSAL_1_5).Assemble(o.str(), &module) || !getFault(module).empty()) {
    fprintf(stderr, "not a valid shader:\n%s", o.str().c_str());
    return 1;
  }

  const auto context = spvtools::BuildModule(SPV_ENV_UNIVERSAL_1_5, nullptr, module.data(), module.size());
  auto *constants = context->get_constant_mgr();
  auto *types = context->get_type_mgr();
  const uint32_t numberType = types->GetId(types->GetUIntType()), boolType = types->GetId(types->GetBoolType());
  // what the optimizer puts in place of the operation on two constants
  const auto fold = [&](const Operation &operation, uint32_t x, uint32_t y) {
    const auto getOperand = [&](uint32_t number) -> spvtools::opt::Operand {
      return {SPV_OPERAND_TYPE_ID, {constants->GetDefiningInstruction(constants->GetConstant(types->GetUIntType(), {number}))->result_id()}};
    };
    spvtools::opt::Instruction instruction(context.get(), operation.op, operation.isTest ? boolType : numberType, context->TakeNextId(),
                                           {getOperand(x), getOperand(y)});
    const auto *folded = context->get_instruction_folder().FoldInstructionToConstant(&instruction, [](uint32_t id) { return id; });
    if (!folded) {
      fprintf(stderr, "%s of %u and %u is not folded\n", operation.name, x, y);
      exit(1);
    }
    const auto *scalar = constants->GetConstantFromInst(folded)->AsScalarConstant();
    return scalar ? scalar->words()[0] : 0;
  };
  std::ofstream cases(argv[1], std::ios::binary);
  for (size_t n = std::stoul(argv[3]); n > 0; n--) {
    Words before, after{0};
    for (uint32_t k = 0; k < results; k++) {
      const Operation &operation = OPERATIONS[k % std::size(OPERATIONS)];
      const uint32_t x = getNumber(), any = getNumber();
      const uint32_t y = operation.takes == Takes::below32 ? any % 32 : operation.takes == Takes::notZero && any == 0 ? 1 : any;
      const uint32_t z = operation.takes == Takes::one ? dePop32(x) : fold(operation, x, y);
      before.insert(before.end(), {x, y, 0});
      after.insert(after.end(), {x, y, z});
    }
    addPart(cases, std::to_string(n) + ".in", getInput({{1, 1, 1}, 0, "main", {before}}, module));
    addPart(cases, std::to_string(n) + ".want", toBytes(after));
  }
}
