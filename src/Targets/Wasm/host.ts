// imports

import { getPieces as getRows, type Pieces } from "../../Session/host.ts";

// functions

export const getPieces = (): Pieces =>
  getRows([["A"], ["T", "P"], ["E"], ["X", "P"], ["C"], ["F", "N"], ["H"], ["M", "P"]]);
