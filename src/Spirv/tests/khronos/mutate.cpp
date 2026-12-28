// mutate FROM FILE SEED COUNT: the modules FROM/*.spv of the official tests, and COUNT copies with one or two random faults, as cases
// for the validator in FILE, each with the verdict of spirv-val. The modules are without their notes, and in the narrow
// form that the model's validator asks for where that is easy, as it refuses a fault in another module for that form alone.
#include <filesystem>
#include <algorithm>
#include <random>
#include <set>
#include "cases.hpp"

// an instruction: its opcode, then its operands
using Module = std::vector<Words>;

static const size_t HEAD = 5, MAX_BYTES = 9000;
static const std::set<spv::Op> NOTES = {
    spv::Op::OpNop, spv::Op::OpSourceContinued, spv::Op::OpSource, spv::Op::OpSourceExtension, spv::Op::OpName, spv::Op::OpMemberName,
    spv::Op::OpString, spv::Op::OpLine, spv::Op::OpNoLine, spv::Op::OpModuleProcessed, spv::Op::OpExtension};

static Module getModule(const Words &words) {
  Module module;
  for (size_t at = HEAD; at < words.size(); at += words[at] >> 16) {
    Words instruction(words.begin() + at, words.begin() + at + (words[at] >> 16));
    instruction[0] &= 0xffff;
    const auto op = (spv::Op)instruction[0];
    if (NOTES.count(op)) continue;
    if (op == spv::Op::OpFunction) instruction[3] = 0;                                         // its control
    if (op == spv::Op::OpSelectionMerge || op == spv::Op::OpLoopMerge) instruction.back() = 0;  // its control
    if (op == spv::Op::OpLoad) instruction.resize(4);                                          // without memory operands
    if (op == spv::Op::OpStore) instruction.resize(3);
    module.push_back(instruction);
  }
  return module;
}

static Words getWords(const Words &head, const Module &module) {
  Words words = head;
  for (const Words &instruction : module) {
    words.push_back((uint32_t)instruction.size() << 16 | instruction[0]);
    words.insert(words.end(), instruction.begin() + 1, instruction.end());
  }
  return words;
}

static std::mt19937 g_random;
static size_t pick(size_t count) { return g_random() % count; }
template <class List> static auto &pickFrom(List &list) { return list[pick(list.size())]; }

static void addFault(Module &module, uint32_t bound) {
  const size_t k = pick(module.size()), chance = pick(100);
  Words &instruction = module[k];
  const bool hasOperands = instruction.size() > 1;
  if (chance < 45 && hasOperands) {
    uint32_t &operand = instruction[1 + pick(instruction.size() - 1)];
    Words others = {0, 1, 2, 3, 7, 32, bound, operand + 1};
    if (pick(5) > 0) {
      others.clear();
      for (const Words &other : module) std::copy_if(other.begin() + 1, other.end(), std::back_inserter(others), [&](uint32_t id) { return id < bound; });
    }
    operand = pickFrom(others);
  } else if (chance < 60) module.erase(module.begin() + k);
  else if (chance < 70) module.insert(module.begin() + pick(module.size()), Words(instruction));
  else if (chance < 80) std::swap(instruction, pickFrom(module));
  else if (chance < 88) std::swap(instruction, module[std::min(k + 1, module.size() - 1)]);
  else if (chance < 94) instruction[0] = pickFrom(module)[0];
  else if (hasOperands && pick(2)) instruction.pop_back();
  else if (hasOperands) instruction.push_back(instruction[1 + pick(instruction.size() - 1)]);
}

int main(int, char **argv) {
  const std::string from = argv[1];
  std::ofstream cases(argv[2], std::ios::binary);
  g_random.seed(std::stoul(argv[3]));
  std::set<std::string> paths;
  for (const auto &file : std::filesystem::directory_iterator(from))
    if (file.path().extension() == ".spv" && file.file_size() < MAX_BYTES) paths.insert(file.path().stem().string());
  const std::vector<std::string> names(paths.begin(), paths.end());
  const auto addModule = [&cases](const std::string &name, const Words &words) { addCase(cases, name, words, getFault(words)); };
  const auto readHead = [](const Words &words) { return Words(words.begin(), words.begin() + HEAD); };
  for (const std::string &name : names) {
    const Words words = toWords(read(from + "/" + name + ".spv"));
    addModule(name, getWords(readHead(words), getModule(words)));
  }
  for (size_t n = std::stoul(argv[4]); n > 0; n--) {
    const std::string name = pickFrom(names);
    const Words words = toWords(read(from + "/" + name + ".spv")), head = readHead(words);
    Module module = getModule(words);
    for (size_t faults = pick(4) ? 1 : 2; faults > 0; faults--) addFault(module, head[3]);
    addModule(name + "#" + std::to_string(n), getWords(head, module));
  }
}
