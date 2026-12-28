// The compute tests of Khronos' suite of SPIR-V assembly. Khronos' own code makes and checks them: only its case, which would run
// a test on a device, is replaced by ours, which writes the test or checks the bytes that the model gave.
//
//   official write DIR    writes each test that the runner can take as the case DIR/fast/NAME, or DIR/slow/NAME from 65,535
//                         groups on, with its module, and prints each other one and why it cannot
//   official judge DIR    prints the verdict of each test that has the output of the runner next to it, in NAME.out
#include "vktSpvAsmInstructionTests.cpp"
#include "cases.hpp"
#include "spirv-tools/optimizer.hpp"
#include "tcuTestContext.hpp"
#include "tcuTestLog.hpp"
#include <cstdio>
#include <typeinfo>

static std::string g_mode, g_dir, g_path;
// only the tests of OpFmaKHR on 65,535 groups have more, up to 19 MB each
static const size_t MAX_WORDS = 1 << 18;
// the file of Khronos' log, which nobody reads
#ifdef _WIN32
static const char *const NOWHERE = "NUL";
#else
static const char *const NOWHERE = "/dev/null";
#endif

struct HostMemory : vk::Allocation {
  HostMemory(void *bytes) : vk::Allocation(vk::VkDeviceMemory(), 0, bytes) {}
};

namespace vkt {
namespace SpirVAssembly {

static std::string getBytes(const Resource &resource) {
  std::vector<uint8_t> bytes;
  resource.buffer->getBytes(bytes);
  return {bytes.begin(), bytes.end()};
}

// why the test is not one for the runner, or nothing once it is written
static std::string writeTest(const ComputeShaderSpec &spec, const std::string &path) {
  if (spec.pushConstants) return "with push constants";
  if (spec.usesPhysStorageBuffer) return "with addresses";
  std::vector<Words> buffers;
  for (const Resource &input : spec.inputs) buffers.push_back(toWords(getBytes(input)));
  for (const Resource &output : spec.outputs) buffers.push_back(Words((getBytes(output).size() + 3) / 4, ~0u));
  size_t size = 0;
  for (const Words &buffer : buffers) size += buffer.size();
  if (size > MAX_WORDS) return "too large";
  static const spv_target_env ENVS[] = {SPV_ENV_UNIVERSAL_1_0, SPV_ENV_UNIVERSAL_1_1, SPV_ENV_UNIVERSAL_1_2, SPV_ENV_UNIVERSAL_1_3,
                                        SPV_ENV_UNIVERSAL_1_4, SPV_ENV_UNIVERSAL_1_5, SPV_ENV_UNIVERSAL_1_6};
  Words module;
  if (!spvtools::SpirvTools(ENVS[spec.spirvVersion]).Assemble(spec.assembly, &module)) return "not assembled";
  if (!getFault(module).empty()) return "rejected by spirv-val";
  std::unordered_map<uint32_t, std::vector<uint32_t>> values;
  const char *value = (const char *)spec.specConstants.getValuesBuffer();
  for (uint32_t id = 0; id < spec.specConstants.getValuesCount(); id++) {
    const size_t size = spec.specConstants.getValueSize(id);
    values[id] = toWords({value, size});
    value += size;
  }
  if (!values.empty()) {
    spvtools::Optimizer optimizer(ENVS[spec.spirvVersion]);
    optimizer.RegisterPass(spvtools::CreateSetSpecConstantDefaultValuePass(values));
    if (!optimizer.Run(module.data(), module.size(), &module)) throw std::runtime_error("no spec constants: " + path);
  }
  const auto &groups = spec.numWorkGroups;
  write(path + ".in", getInput({{(uint32_t)groups[0], (uint32_t)groups[1], (uint32_t)groups[2]}, 0, spec.entryPoint, buffers}, module));
  write(path + ".spv", toBytes(module));
  return "";
}

static const char *getVerdict(const ComputeShaderSpec &spec, const std::string &out) {
  static const char *const REFUSALS[] = {"", "unsupported", "not decoded", "not ended", "not valid"};
  if (out.size() < 4) return "crashed";
  if (out[0] != 0) return REFUSALS[(int)out[0]];
  size_t at = 4;
  for (const Resource &input : spec.inputs) at += (getBytes(input).size() + 3) / 4 * 4;
  std::vector<std::string> outputs;
  for (const Resource &output : spec.outputs) {
    const size_t size = getBytes(output).size();
    if (at + size > out.size()) return "WRONG";
    outputs.push_back(out.substr(at, size));
    at += (size + 3) / 4 * 4;
  }
  if (!spec.verifyIO) {
    for (size_t k = 0; k < outputs.size(); k++)
      if (outputs[k] != getBytes(spec.outputs[k])) return "WRONG";
    return "pass";
  }
  std::vector<AllocationSp> memories;
  for (std::string &output : outputs) memories.push_back(AllocationSp(new HostMemory(output.data())));
  static tcu::TestLog log(NOWHERE);
  return spec.verifyIO(spec.inputs, memories, spec.outputs, log) ? "pass by its own check" : "WRONG by its own check";
}

SpvAsmComputeShaderCase::SpvAsmComputeShaderCase(tcu::TestContext &context, const char *name, const ComputeShaderSpec &spec)
    : TestCase(context, name), m_shaderSpec(spec) {}
void SpvAsmComputeShaderCase::checkSupport(Context &) const {}
TestInstance *SpvAsmComputeShaderCase::createInstance(Context &) const { return nullptr; }
void SpvAsmComputeShaderCase::initPrograms(vk::SourceCollections &) const {
  const auto &groups = m_shaderSpec.numWorkGroups;
  const bool isSlow = (uint64_t)groups[0] * groups[1] * groups[2] >= 65535;
  const std::string name = (isSlow ? "slow/" : "fast/") + g_path, path = g_dir + "/" + name;
  const bool isWrite = g_mode == "write";
  if (!isWrite && !std::ifstream(path + ".out")) return;
  const std::string said = isWrite ? writeTest(m_shaderSpec, path) : getVerdict(m_shaderSpec, read(path + ".out"));
  if (!said.empty()) printf("%s\t%s\n", name.c_str(), said.c_str());
}

}  // namespace SpirVAssembly

// the tests in Khronos' language Amber, which are files of their own: the walk goes past them
namespace cts_amber {
AmberTestCase::AmberTestCase(tcu::TestContext &context, const char *name, const char *, const std::string &) : TestCase(context, name) {}
AmberTestCase::~AmberTestCase() {}
TestInstance *AmberTestCase::createInstance(Context &) const { return nullptr; }
void AmberTestCase::checkSupport(Context &) const {}
void AmberTestCase::delayedInit() {}
void AmberTestCase::initPrograms(vk::SourceCollections &) const {}
bool AmberTestCase::validateRequirements() { return true; }
void AmberTestCase::addRequirement(const std::string &) {}
void AmberTestCase::setSpirVAsmBuildOptions(const vk::SpirVAsmBuildOptions &) {}
AmberTestCase *createAmberTestCase(tcu::TestContext &context, const char *name, const char *, const std::string &,
                                   const std::vector<std::string>, const std::vector<vk::VkImageCreateInfo>,
                                   const std::vector<BufferRequirement>) {
  return new AmberTestCase(context, name, "", "");
}
AmberTestCase *createAmberTestCase(tcu::TestContext &context, const char *name, const char *, const char *, const std::string &,
                                   const std::vector<std::string>, const std::vector<vk::VkImageCreateInfo>,
                                   const std::vector<BufferRequirement>) {
  return new AmberTestCase(context, name, "", "");
}
}  // namespace cts_amber
}  // namespace vkt

static void walk(tcu::TestNode *node, const std::string &path) {
  g_path = path;
  if (const auto *test = dynamic_cast<vkt::SpirVAssembly::SpvAsmComputeShaderCase *>(node)) {
    vk::SourceCollections *none = nullptr;
    test->initPrograms(*none);
  } else if (dynamic_cast<tcu::TestCaseGroup *>(node)) {
    node->init();
    std::vector<tcu::TestNode *> children;
    node->getChildren(children);
    for (tcu::TestNode *child : children) walk(child, path.empty() ? child->getName() : path + "~" + child->getName());
  }
}

// it ends without the end of Khronos' objects, which needs a device
int main(int, char **argv) {
  g_mode = argv[1];
  g_dir = argv[2];
  tcu::CommandLine command;
  const char *const words[] = {"official"};
  command.parse(1, words);
  tcu::DirArchive archive(".");
  tcu::TestLog log(NOWHERE);
  tcu::TestContext context(*(tcu::Platform *)nullptr, archive, log, command, nullptr);
  auto *tests = new tcu::TestCaseGroup(context, "compute");
  vkt::SpirVAssembly::createComputeChildren(tests);
  walk(tests, "");
  fflush(stdout);
  _Exit(0);
}
