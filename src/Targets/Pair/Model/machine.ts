// A machine of a pair: what each target gives to the host of a pair (host.bend beside this file: Resident, drive, read). One
// step runs at a time, on a thread or a device of the machine's own.

// types

export type Bytes = Uint8Array<ArrayBuffer>;

// size bytes at the address at of the memory of a machine
export type Site = { readonly at: number; readonly size: number };

// how a step ended: at a request with its bytes, at the end of the program with its result, or without one
export type End =
  | { readonly kind: "reply"; readonly bytes: Bytes }
  | { readonly kind: "halt"; readonly bytes: Bytes }
  | {
      readonly kind:
        "out_of_memory" | "out_of_stack" | "refused" | "no_result" | "trap" | "unsupported";
    }
  // the machine is gone, and the text of its fault
  | { readonly kind: "lost"; readonly text: string };

export type Machine = {
  // whether there is such a machine here
  readonly isOpen: () => boolean;
  // starts a step with the parts as its input, one after the other, and comes back at once. The machine reads the parts where
  // they are, so nobody may write them before collect
  readonly step: (parts: readonly Uint8Array[]) => void;
  // whether the step has ended, after a wait for that of at most limit ms
  readonly isDone: (limit: number) => boolean;
  // waits for the end of the step
  readonly collect: () => End;
  // copies of ranges of its memory between two steps: undefined when one is not inside of the memory and its addresses
  readonly read: (sites: readonly Site[]) => readonly Bytes[] | undefined;
  // ends the machine and gives its memory back, without a wait for the end of a step that nobody collects
  readonly stop: () => void;
};
