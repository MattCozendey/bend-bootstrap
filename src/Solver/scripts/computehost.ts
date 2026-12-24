// The host's part of proofs by computation, for a session of src/supersolver.bend. It knows
// nothing of terms: when the session asks (the byte "!", then a request), the host compiles
// the bytes of a book with the compiler module, runs the module on the bytes of an input, and
// responds with the output. The session writes the book and the input, and reads the output
// (Compute.plan and Compute.answers of src/Solver/Terms/compute.bend).
//
// A request: the number of a book, in four bytes, the first one the highest; in four bytes,
// how many bytes of a book come next, or 0 when the host is to have the module of the book of
// that number; the book; the input. The host keeps the module of the last book that compiled.
// The response: the byte "1" and the output; or the byte "0" when there is none (no module of
// that number, a book that did not compile, a run with no result, or a run that passed the
// time limit); or no byte when COMPUTE=0 is in the environment: the host runs no compiled code.
//
// The compiled code runs in a thread (computeworker.ts), and the host waits for it at most
// COMPUTE_MS milliseconds (10,000 when it is not set). After that the thread is ended, with
// the module that it kept, and a new one starts.

// Imports
import { MessageChannel, receiveMessageOnPort, Worker } from "node:worker_threads";
import { getTurn, type Session } from "../../Session/host.ts";
import type { Job } from "./computeworker.ts";

// Types
// the thread that runs compiled code, and what it changes when a job is done; or undefined
// when the host runs no compiled code
export type Host = { readonly worker: Worker; readonly signal: Int32Array } | undefined;
export type Responded = { readonly response: Uint8Array; readonly host: Host };
type Replied = { readonly reply: Uint8Array; readonly host: Host };

// Constants
// the first byte of what a session gives when it asks its host to run compiled code
const REQUEST = 33;
const [NO_OUTPUT, OUTPUT] = [48, 49];
// the bytes of a request before the book
const HEAD = 8;
const LIMIT_MS = Number(process.env["COMPUTE_MS"] ?? 10_000);

// Functions
const getThread = (): Host => {
  const signal = new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT));
  const worker = new Worker(new URL("./computeworker.ts", import.meta.url), { workerData: signal.buffer });
  // the thread alone does not keep the process
  worker.unref();
  return { worker, signal };
};

export const getHost = (): Host => (process.env["COMPUTE"] === "0" ? undefined : getThread());

// the response to a request, and the host after it
export const getResponse = (host: Host, request: Uint8Array): Responded => {
  if (host === undefined) return { response: new Uint8Array(), host };
  if (request.length < HEAD) return { response: Uint8Array.of(NO_OUTPUT), host };
  const view = new DataView(request.buffer, request.byteOffset, request.length);
  const end = HEAD + view.getUint32(4);
  const { port1, port2 } = new MessageChannel();
  const job: Job = { key: view.getUint32(0), book: request.slice(HEAD, end), input: request.slice(end), port: port2 };
  Atomics.store(host.signal, 0, 0);
  host.worker.postMessage(job, [port2]);
  if (Atomics.wait(host.signal, 0, 0, LIMIT_MS) === "timed-out") {
    void host.worker.terminate();
    return { response: Uint8Array.of(NO_OUTPUT), host: getThread() };
  }
  const output = receiveMessageOnPort(port1)?.message as Uint8Array | undefined;
  port1.close();
  return { response: output === undefined ? Uint8Array.of(NO_OUTPUT) : Buffer.concat([Uint8Array.of(OUTPUT), output]), host };
};

// the reply of the session to the input, after the host responded to each request that came
// before it, and the host after that
export const getReplied = (host: Host, session: Session, input: Uint8Array): Replied => {
  const output = getTurn(session, input);
  if (output[0] !== REQUEST) return { reply: output.subarray(1), host };
  const responded = getResponse(host, output.subarray(1));
  return getReplied(responded.host, session, responded.response);
};
