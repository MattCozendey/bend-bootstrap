# Builds the programs of the SPIR-V tests in the folder WORK of ../spec.ts, from the clones there: Khronos' assembler and
# validator, its tests of the validator, and our programs on its libraries.
cmake_minimum_required(VERSION 3.22)
project(SpirvTests C CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_FLAGS_RELEASE -O1)
set(CMAKE_RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR}/bin)
if(WIN32)
  # GitHub's windows-latest pairs MSVC 14.52 headers (which expect Clang 22+) with Clang 20
  add_compile_definitions(_ALLOW_COMPILER_AND_STL_VERSION_MISMATCH)
endif()
include_directories(${WORK}/headers/include)

set(SPIRV-Headers_SOURCE_DIR ${WORK}/headers)
set(SPIRV_WERROR OFF)
add_subdirectory(${WORK}/googletest googletest EXCLUDE_FROM_ALL)
add_subdirectory(${WORK}/tools tools EXCLUDE_FROM_ALL)

foreach(program race mutate)
  add_executable(${program} ${program}.cpp)
  target_link_libraries(${program} SPIRV-Tools-static)
endforeach()
add_executable(numbers numbers.cpp)
target_include_directories(numbers PRIVATE ${WORK}/tools ${CMAKE_BINARY_DIR}/tools ${WORK}/cts/framework/delibs/debase)
target_link_libraries(numbers SPIRV-Tools-opt SPIRV-Tools-static)

# the tests of the validator, which call ours in its place (validator.cpp)
foreach(part abcde capability limits fghijklmnop rstuvw)
  target_sources(test_val_${part} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/validator.cpp)
  target_compile_definitions(test_val_${part} PRIVATE spvValidate=caseValidate spvValidateWithOptions=caseValidateWithOptions
    ValidateBinaryAndKeepValidationState=caseValidateAndKeepState)
endforeach()

# the official tests: only what makes and checks them, not what needs a device. So parts that nothing calls stay unresolved
if(WIN32)
  set(THREADS win32)
  set(LINK_USED -Wl,/opt:ref -Wl,/force:unresolved)
else()
  set(THREADS unix)
  set(LINK_USED -no-pie -Wl,--gc-sections -Wl,--unresolved-symbols=ignore-all)
endif()
set(CTS ${WORK}/cts)
set(VULKAN ${CTS}/external/vulkancts)
file(GLOB CTS_SOURCES
  ${CTS}/framework/common/*.cpp ${CTS}/framework/qphelper/*.c ${CTS}/framework/xexml/*.cpp
  ${CTS}/framework/delibs/decpp/*.cpp ${CTS}/framework/delibs/debase/*.c ${CTS}/framework/delibs/deutil/*.c
  ${CTS}/framework/delibs/depool/*.c ${CTS}/framework/delibs/deimage/*.c ${CTS}/framework/delibs/dethread/${THREADS}/*.c
  ${VULKAN}/modules/vulkan/spirv_assembly/*.cpp ${VULKAN}/modules/vulkan/util/*.cpp
  ${VULKAN}/modules/vulkan/vktTestCase*.cpp ${VULKAN}/modules/vulkan/vktTestGroupUtil.cpp
  ${VULKAN}/framework/vulkan/vk*.cpp)
# official.cpp has the first two; the others need more libraries, and no compute test needs them
list(FILTER CTS_SOURCES EXCLUDE REGEX "vktSpvAsm(InstructionTests|ComputeShaderCase|SpirvVersion1p4Tests|TerminateInvocationTests)|vkShaderToSpirV|vkRenderDocUtil|tcuImageIO|tcuMustpassGen|tcuSubprocessTestExecutorWin")
add_executable(official official.cpp ${CTS_SOURCES})
target_include_directories(official PRIVATE
  ${CTS}/framework/common ${CTS}/framework/qphelper ${CTS}/framework/xexml ${CTS}/framework/opengl
  ${CTS}/framework/opengl/wrapper ${CTS}/framework/referencerenderer
  ${CTS}/framework/delibs/decpp ${CTS}/framework/delibs/debase ${CTS}/framework/delibs/deutil
  ${CTS}/framework/delibs/depool ${CTS}/framework/delibs/deimage ${CTS}/framework/delibs/dethread
  ${VULKAN}/framework/vulkan ${VULKAN}/framework/vulkan/generated/vulkan ${VULKAN}/modules/vulkan
  ${VULKAN}/modules/vulkan/util ${VULKAN}/modules/vulkan/amber ${VULKAN}/modules/vulkan/spirv_assembly
  ${VULKAN}/modules/vulkan/compute ${VULKAN}/modules/vulkan/pipeline)
target_compile_definitions(official PRIVATE DE_DEBUG=0 _GNU_SOURCE DEQP_TARGET_NAME="official")
target_compile_options(official PRIVATE -O0 -w -ffunction-sections)
target_link_options(official PRIVATE ${LINK_USED})
target_link_libraries(official SPIRV-Tools-opt SPIRV-Tools-static)
