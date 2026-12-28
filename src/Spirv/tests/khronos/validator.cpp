// Khronos' tests of the validator call this in place of the validator, as CMakeLists.txt defines its names to be ours: it asks
// the real one, and writes each module with a compute shader, and the verdict in the environment of the test, as a case in the
// file CASES. A module of several tests is one case, which is bad when one of them finds it bad.
#undef spvValidate
#undef spvValidateWithOptions
#undef ValidateBinaryAndKeepValidationState
#include <cstdlib>
#include <functional>
#include <memory>
#include "cases.hpp"
#include "gtest/gtest.h"
#include "source/spirv_target_env.h"
#include "source/table.h"
#include "source/val/validate.h"
#include "source/val/validation_state.h"

using State = std::unique_ptr<spvtools::val::ValidationState_t>;

static std::ofstream g_cases(std::getenv("CASES"), std::ios::binary);

// the verdict is the one of the default options, whatever the test sets
static void addModule(const spv_const_context context, const uint32_t *words, size_t size) {
  const Words module(words, words + size);
  if (spvIsOpenCLEnv(context->target_env) || spvIsOpenGLEnv(context->target_env) || getEntry(module).empty()) return;
  spv_const_binary_t binary{words, size};
  spv_diagnostic diagnostic = nullptr;
  const bool isValid = spvValidate(context, &binary, &diagnostic) == SPV_SUCCESS;
  const auto *test = testing::UnitTest::GetInstance()->current_test_info();
  const std::string fault = std::string(test->test_suite_name()) + "." + test->name() + ": " + (diagnostic ? diagnostic->error : "");
  spvDiagnosticDestroy(diagnostic);
  addCase(g_cases, std::to_string(std::hash<std::string>()(toBytes(module))), module, isValid ? "" : fault);
}

extern "C" spv_result_t caseValidate(const spv_const_context context, const spv_const_binary binary, spv_diagnostic *diagnostic) {
  addModule(context, binary->code, binary->wordCount);
  return spvValidate(context, binary, diagnostic);
}
extern "C" spv_result_t caseValidateWithOptions(const spv_const_context context, spv_const_validator_options options,
                                                const spv_const_binary binary, spv_diagnostic *diagnostic) {
  addModule(context, binary->code, binary->wordCount);
  return spvValidateWithOptions(context, options, binary, diagnostic);
}
namespace spvtools::val {
spv_result_t caseValidateAndKeepState(const spv_const_context context, spv_const_validator_options options, const uint32_t *words,
                                      size_t size, spv_diagnostic *diagnostic, State *state) {
  addModule(context, words, size);
  return ValidateBinaryAndKeepValidationState(context, options, words, size, diagnostic, state);
}
}  // namespace spvtools::val
