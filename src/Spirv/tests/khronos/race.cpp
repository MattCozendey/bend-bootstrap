// race FILE SEED COUNT: COUNT random small shaders, of 2 to 4 lanes that load, store and add to 1 to 3 words, as cases in
// FILE. Each has the output that the model must give, by the definition of a race: that the model does not cover the
// dispatch when it has one, or else the words at the end.
#include <numeric>
#include <random>
#include <sstream>
#include "cases.hpp"

// an access of a lane: of the word number `word`, a load (r) or store (w) that other lanes see, a private one (R, W), or an
// atomic addition (a)
struct Access { char kind; uint32_t word; };
using Program = std::vector<std::vector<Access>>;
struct Event { size_t lane; Access access; };

// the shares of the kinds of access in a program: mostly atomic ones, as without them nearly each program has a race
static const std::string MIXES[] = {"aaaaar", "aaaaaaR", "rrrrrra", "aaaaaw", "rwaaa", "rwa", "rraaaw", "rwaRW", "aaaawr"};

static std::mt19937 g_random;
static size_t pick(size_t count) { return g_random() % count; }

static std::string getAssembly(const Program &program, uint32_t words) {
  std::ostringstream o;
  o << R"(OpCapability Shader
OpCapability VulkanMemoryModel
OpMemoryModel Logical Vulkan
OpEntryPoint GLCompute %main "main" %id %memory
OpExecutionMode %main LocalSize )" << program.size() << R"( 1 1
OpDecorate %id BuiltIn GlobalInvocationId
OpDecorate %array ArrayStride 4
OpDecorate %block Block
OpMemberDecorate %block 0 Offset 0
OpDecorate %memory DescriptorSet 0
OpDecorate %memory Binding 0
%void = OpTypeVoid
%u32 = OpTypeInt 32 0
%three = OpTypeVector %u32 3
%array = OpTypeRuntimeArray %u32
%block = OpTypeStruct %array
%to_three = OpTypePointer Input %three
%to_block = OpTypePointer StorageBuffer %block
%to_u32 = OpTypePointer StorageBuffer %u32
%function = OpTypeFunction %void
%queue_family = OpConstant %u32 5
%acquire_release = OpConstant %u32 0x6048
)";
  for (int k = 0; k < 5; k++) o << "%" << k << " = OpConstant %u32 " << k << "\n";
  o << R"(%id = OpVariable %to_three Input
%memory = OpVariable %to_block StorageBuffer
%main = OpFunction %void None %function
%start = OpLabel
%all = OpLoad %three %id
%lane = OpCompositeExtract %u32 %all 0
)";
  for (uint32_t w = 0; w < words; w++) o << "%at" << w << " = OpAccessChain %to_u32 %memory %0 %" << w << "\n";
  o << "OpSelectionMerge %end None\nOpSwitch %lane %end";
  for (size_t l = 0; l < program.size(); l++) o << " " << l << " %lane" << l;
  o << "\n";
  int loads = 0;
  for (size_t l = 0; l < program.size(); l++) {
    o << "%lane" << l << " = OpLabel\n";
    for (const auto &[kind, word] : program[l]) {
      const char *seen = kind == 'r' || kind == 'w' ? " NonPrivatePointer" : "";
      if (kind == 'r' || kind == 'R') o << "%load" << loads++ << " = OpLoad %u32 %at" << word << seen << "\n";
      if (kind == 'w' || kind == 'W') o << "OpStore %at" << word << " %" << l + 1 << seen << "\n";
      if (kind == 'a') o << "%load" << loads++ << " = OpAtomicIAdd %u32 %at" << word << " %queue_family %acquire_release %1\n";
    }
    o << "OpBranch %end\n";
  }
  o << "%end = OpLabel\nOpReturn\nOpFunctionEnd\n";
  return o.str();
}

// Two accesses of a word by two lanes, one of which writes, are a race, but for two atomic ones, unless the first happens before
// the second and none is private. An event happens before the later ones of its lane, an atomic one before the later atomic ones
// of its word, and so on from there.
static bool hasRace(const std::vector<Event> &events) {
  const auto isLoad = [](const Access &access) { return access.kind == 'r' || access.kind == 'R'; };
  const auto isPrivate = [](const Access &access) { return access.kind == 'R' || access.kind == 'W'; };
  std::vector<std::vector<bool>> isBefore(events.size(), std::vector<bool>(events.size()));
  for (size_t j = 0; j < events.size(); j++) {
    const auto &[lane, b] = events[j];
    for (size_t i = 0; i < j; i++) {
      const auto &[other, a] = events[i];
      if (lane != other && !(a.kind == 'a' && b.kind == 'a' && a.word == b.word)) continue;
      isBefore[i][j] = true;
      for (size_t h = 0; h < i; h++) isBefore[h][j] = isBefore[h][j] || isBefore[h][i];
    }
    for (size_t i = 0; i < j; i++) {
      const auto &[other, a] = events[i];
      const bool canRace = lane != other && a.word == b.word && !(isLoad(a) && isLoad(b)) && !(a.kind == 'a' && b.kind == 'a');
      if (canRace && (!isBefore[i][j] || isPrivate(a) || isPrivate(b))) return true;
    }
  }
  return false;
}

// the output of the runner, whose lanes take their steps in the order of the seed (Order.of of ../runner.bend). A lane has steps
// before its first access: the load, the extraction, the access chains and the switch; and two after the last one
static Words getOutput(const Program &program, uint32_t words, uint32_t seed) {
  const size_t before = 3 + words;
  std::vector<size_t> lanes(program.size()), steps(program.size());
  std::iota(lanes.begin(), lanes.end(), 0);
  Words output(1 + words);
  std::vector<Event> events;
  while (!lanes.empty()) {
    size_t turn = 0;
    if (seed) {
      seed = seed * 1664525 + 1013904223;
      turn = (seed >> 16) % 4096 % lanes.size();
    }
    const size_t lane = lanes[turn], step = steps[lane]++, accesses = program[lane].size();
    if (step >= before && step < before + accesses) {
      const Access access = program[lane][step - before];
      uint32_t &word = output[1 + access.word];
      events.push_back({lane, access});
      if (access.kind == 'w' || access.kind == 'W') word = lane + 1;
      if (access.kind == 'a') word++;
    }
    if (step == before + accesses + 1) lanes.erase(lanes.begin() + turn);
  }
  return hasRace(events) ? Words{1} : output;
}

int main(int, char **argv) {
  g_random.seed(std::stoul(argv[2]));
  std::ofstream cases(argv[1], std::ios::binary);
  for (size_t n = std::stoul(argv[3]); n > 0; n--) {
    const uint32_t words = 1 + (pick(4) + 1) / 2, seed = pick(10) ? 1 + pick(60000) : 0;
    const std::string &mix = MIXES[pick(std::size(MIXES))];
    Program program(1 + std::max<size_t>(pick(4), 1));
    for (auto &lane : program)
      for (size_t k = 1 + pick(5); k > 0; k--) lane.push_back({mix[pick(mix.size())], (uint32_t)pick(words)});
    const std::string name = std::to_string(n), assembly = getAssembly(program, words);
    Words module;
    if (!spvtools::SpirvTools(SPV_ENV_UNIVERSAL_1_5).Assemble(assembly, &module) || !getFault(module).empty()) {
      fprintf(stderr, "not a valid shader:\n%s", assembly.c_str());
      return 1;
    }
    addPart(cases, name + ".in", getInput({{1, 1, 1}, seed, "main", {Words(words)}}, module));
    addPart(cases, name + ".want", toBytes(getOutput(program, words, seed)));
    addPart(cases, name + ".spvasm", assembly);
  }
}
