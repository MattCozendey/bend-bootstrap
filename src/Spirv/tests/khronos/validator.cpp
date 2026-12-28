// Linked into Khronos' tests of the validator in place of the validator (--wrap in CMakeLists.txt): it asks the real one, and
// writes each module with a compute shader, and the verdict in the environment of the test, as a case in the folder CASES. A
// module of several tests is one case, which is bad when one of them finds it bad.
#include <cstdlib>
#include <functional>
#include <memory>
#include "cases.hpp"
#include "gtest/gtest.h"
#include "source/spirv_target_env.h"
#include "source/table.h"
#include "source/val/validation_state.h"

#define KEEP_STATE(prefix)                                                                                                    \
  prefix##_ZN8spvtools3val36ValidateBinaryAndKeepValidationStateEPK13spv_context_tPK23spv_validator_options_tPKjmPP16spv_diagnostic_tPSt10unique_ptrINS0_17ValidationState_tESt14default_deleteISD_EE

using State = std::unique_ptr<spvtools::val::ValidationState_t>;

extern "C" {
spv_result_t __real_spvValidate(const spv_const_context, const spv_const_binary, spv_diagnostic *);
spv_result_t __real_spvValidateWithOptions(const spv_const_context, spv_const_validator_options, const spv_const_binary, spv_diagnostic *);
spv_result_t KEEP_STATE(__real_)(const spv_const_context, spv_const_validator_options, const uint32_t *, size_t, spv_diagnostic *, State *);

// the verdict is the one of the default options, whatever the test sets
static void writeModule(const spv_const_context context, const uint32_t *words, size_t size) {
  const Words module(words, words + size);
  if (spvIsOpenCLEnv(context->target_env) || spvIsOpenGLEnv(context->target_env) || getEntry(module).empty()) return;
  spv_const_binary_t binary{words, size};
  spv_diagnostic diagnostic = nullptr;
  const bool isValid = __real_spvValidate(context, &binary, &diagnostic) == SPV_SUCCESS;
  const auto *test = testing::UnitTest::GetInstance()->current_test_info();
  const std::string fault = std::string(test->test_suite_name()) + "." + test->name() + ": " + (diagnostic ? diagnostic->error : "");
  spvDiagnosticDestroy(diagnostic);
  writeCase(std::string(std::getenv("CASES")) + "/" + std::to_string(std::hash<std::string>()(toBytes(module))), module, isValid ? "" : fault);
}

spv_result_t __wrap_spvValidate(const spv_const_context context, const spv_const_binary binary, spv_diagnostic *diagnostic) {
  writeModule(context, binary->code, binary->wordCount);
  return __real_spvValidate(context, binary, diagnostic);
}
spv_result_t __wrap_spvValidateWithOptions(const spv_const_context context, spv_const_validator_options options,
                                           const spv_const_binary binary, spv_diagnostic *diagnostic) {
  writeModule(context, binary->code, binary->wordCount);
  return __real_spvValidateWithOptions(context, options, binary, diagnostic);
}
spv_result_t KEEP_STATE(__wrap_)(const spv_const_context context, spv_const_validator_options options, const uint32_t *words,
                                 size_t size, spv_diagnostic *diagnostic, State *state) {
  writeModule(context, words, size);
  return KEEP_STATE(__real_)(context, options, words, size, diagnostic, state);
}
}
