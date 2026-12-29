// What our programs share. A case X is some parts: X.in is the input of ../runner.bend, X.bad says why spirv-val rejects its
// module, and X.want is the output that the model must give. Thousands of cases are in one file, as Windows can take
// milliseconds to make a file: for each part a line with its name, a line with its size, and its bytes.
#pragma once
#include <cstdint>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>
#include "spirv-tools/libspirv.hpp"
#include "spirv/unified1/spirv.hpp11"

using Words = std::vector<uint32_t>;

inline void write(const std::string &path, const std::string &bytes) { std::ofstream(path, std::ios::binary) << bytes; }
inline std::string read(const std::string &path) {
  std::ifstream file(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(file), {}};
}
inline void addPart(std::ostream &cases, const std::string &name, const std::string &bytes) {
  cases << name << "\n" << bytes.size() << "\n" << bytes;
}
inline std::string toBytes(const Words &words) { return {(const char *)words.data(), 4 * words.size()}; }
// the last word is filled with zeros
inline Words toWords(const std::string &bytes) {
  Words words((bytes.size() + 3) / 4);
  bytes.copy((char *)words.data(), bytes.size());
  return words;
}

struct Dispatch {
  Words groups;
  uint32_t seed;
  std::string entry;
  std::vector<Words> buffers;  // at the bindings from 0 on
};
inline std::string getInput(const Dispatch &d, const Words &module) {
  Words in = d.groups;
  const auto add = [&in](const Words &words) { in.insert(in.end(), words.begin(), words.end()); };
  const Words name = toWords(d.entry + '\0');
  add({d.seed, 0, (uint32_t)name.size()});
  add(name);
  add({(uint32_t)d.buffers.size()});
  for (uint32_t k = 0; k < d.buffers.size(); k++) {
    add({k, (uint32_t)d.buffers[k].size()});
    add(d.buffers[k]);
  }
  add(module);
  return toBytes(in);
}

// the name of the module's first entry point for compute shaders, or nothing
inline std::string getEntry(const Words &module) {
  for (size_t at = 5; at + 3 < module.size() && module[at] >> 16; at += module[at] >> 16)
    if ((module[at] & 0xffff) == (uint32_t)spv::Op::OpEntryPoint && module[at + 1] == (uint32_t)spv::ExecutionModel::GLCompute)
      return toBytes({module.begin() + at + 3, module.end()}).c_str();
  return "";
}
// a case for the validator alone: its module, and why spirv-val rejects it (empty when it does not)
inline void addCase(std::ostream &cases, const std::string &name, const Words &module, const std::string &fault) {
  addPart(cases, name + ".in", getInput({{0, 0, 0}, 0, getEntry(module), {}}, module));
  if (!fault.empty()) addPart(cases, name + ".bad", fault);
}

// why spirv-val rejects the module in the oldest Vulkan that takes its version, or nothing
inline std::string getFault(const Words &module) {
  const uint32_t minor = module[1] >> 8 & 0xff;
  spvtools::SpirvTools tools(minor == 0 ? SPV_ENV_VULKAN_1_0 : minor <= 3 ? SPV_ENV_VULKAN_1_1 : minor == 4 ? SPV_ENV_VULKAN_1_1_SPIRV_1_4
                             : minor == 5 ? SPV_ENV_VULKAN_1_2 : SPV_ENV_VULKAN_1_3);
  std::string fault = "invalid: ";
  tools.SetMessageConsumer([&fault](spv_message_level_t, const char *, const spv_position_t &, const char *text) { fault += text; });
  return tools.Validate(module) ? "" : fault;
}
