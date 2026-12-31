// The SPIR-V machine of a pair (host.bend beside this file): the program runs on a device of its own, through the library of the
// Rust host (host/src/ffi.rs says what each function does, and what the statuses are).

// imports

import { dlopen, FFIType, type Pointer, ptr, toArrayBuffer } from "bun:ffi";
import { join } from "node:path";
import type { Bytes, End, Machine } from "../../Pair/Model/machine.ts";

// types

// device: a part of its name. maxPages: 0 for no limit but that of the device. lose: after so many dispatches the device counts
// as lost, and never with -1
export type Options = { readonly device: string; readonly maxPages: number; readonly lose: number };

// getDispatches: how many dispatches it did, up to the last collect
export type SpirvMachine = Machine & { readonly getDispatches: () => number };

// constants

const { bool, i64, pointer, u32, u64, void: nothing } = FFIType;
const FILE = { win32: "spvmachine.dll", darwin: "libspvmachine.dylib" }[process.platform as string] ?? "libspvmachine.so";
const LIBRARY = process.env.SPVMACHINE ?? join(import.meta.dirname, "host/target/release", FILE);
const REQUEST = 1;
const HALT = 2;
const LOST = 7;
const ENDS = { 3: "out_of_memory", 4: "no_result", 5: "refused", 6: "unsupported" } as const;
const READ = 0;
const OUTSIDE = 1;

// functions

const getLibrary = () =>
  dlopen(LIBRARY, {
    spv_new: { args: [pointer, u64, pointer, u64, u64, i64], returns: pointer },
    spv_is_open: { args: [pointer], returns: bool },
    spv_step: { args: [pointer, pointer, u64], returns: nothing },
    spv_is_done: { args: [pointer, u64], returns: bool },
    spv_wait: { args: [pointer, pointer], returns: u32 },
    spv_read: { args: [pointer, pointer, u64], returns: u32 },
    spv_stop: { args: [pointer], returns: nothing },
  }).symbols;

// no address for no bytes, since the engine has none for them
const getAddress = (bytes: Uint8Array | BigUint64Array): Pointer | null => (bytes.length === 0 ? null : ptr(bytes));

// numbers of 64 bits, one after the other
const getList = (numbers: readonly number[]): BigUint64Array => BigUint64Array.from(numbers, BigInt);

// the machine of a program
export const getSpirvMachine = (program: Uint8Array, { device, maxPages, lose }: Options): SpirvMachine => {
  const lib = getLibrary();
  const name = Buffer.from(device);
  const slot = lib.spv_new(getAddress(program), program.length, getAddress(name), name.length, maxPages, lose);
  const said = new BigUint64Array(3);
  // the parts of the step that runs
  let kept: readonly Uint8Array[] = [];
  return {
    getDispatches: () => Number(said[2]),
    isOpen: () => lib.spv_is_open(slot),
    step: (parts) => {
      kept = parts;
      const list = getList(parts.flatMap((part) => [Number(getAddress(part) ?? 0), part.length]));
      lib.spv_step(slot, getAddress(list), parts.length);
    },
    isDone: (limit) => lib.spv_is_done(slot, BigInt(Math.floor(limit * 1000))),
    collect: (): End => {
      const status = lib.spv_wait(slot, ptr(said));
      kept = [];
      const size = Number(said[1]);
      const bytes: Bytes = size === 0 ? new Uint8Array() : new Uint8Array(toArrayBuffer(Number(said[0]) as Pointer, 0, size)).slice();
      if (status === REQUEST || status === HALT) return { kind: status === HALT ? "halt" : "reply", bytes };
      if (status === LOST) return { kind: "lost", text: `${Buffer.from(bytes)}` };
      const kind = ENDS[status as keyof typeof ENDS];
      if (kind === undefined) throw Error(`SPIR-V machine: ${Buffer.from(bytes)}`);
      return { kind };
    },
    read: (sites) => {
      const copies = sites.map(({ size }) => new Uint8Array(size));
      const list = getList(sites.flatMap(({ at, size }, k) => [at, size, Number(getAddress(copies[k]!) ?? 0)]));
      const status = lib.spv_read(slot, getAddress(list), sites.length);
      if (status !== READ && status !== OUTSIDE) throw Error("SPIR-V machine: its memory cannot be read");
      return status === READ ? copies : undefined;
    },
    stop: () => lib.spv_stop(slot),
  };
};
