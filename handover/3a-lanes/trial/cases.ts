import { getArraysCase, getBitonicCase, getKeepCase, getLengthCase, getShareCase, getWorkCase, type Case } from "../../src/Targets/shared/tests/gates.ts";
export const PROGS = ["bitonic", "work", "keep", "share", "deep", "count", "arrays", "turns"];
export const SMALL: Record<string, Case> = {
  work_even: getWorkCase("even", 5, 60, 11), work_chain: getWorkCase("chain", 30, 60, 12), work_pair: getWorkCase("pair", 5, 60, 13),
  work_constructor: getWorkCase("constructor", 5, 60, 14), work_argument: getWorkCase("argument", 5, 60, 15), work_four: getWorkCase("four", 3, 60, 16),
  keep: getKeepCase(8, 6, 17), share_rounds: getShareCase("rounds", 8, 20, 99, 18), share_given: getShareCase("given", 30, 0, 99, 19), share_taken: getShareCase("taken", 30, 0, 99, 20),
  bitonic: getBitonicCase(7), deep: getLengthCase("deep", 3000), count: getLengthCase("count", 1000),
};
// they fill the nursery many times
export const LARGE: Record<string, Case> = {
  bitonic12: getBitonicCase(12), work8: getWorkCase("even", 8, 890, 7), work8big: getWorkCase("even", 8, 3560, 7),
  keep13: getKeepCase(13, 35, 21), keep11: getKeepCase(11, 40, 22), deep20: getLengthCase("deep", 20000), count2: getLengthCase("count", 2000),
  arrays_kept: getArraysCase("kept", 20000, 20, 50, 7), arrays_held: getArraysCase("held", 20000, 20, 50, 7),
};
