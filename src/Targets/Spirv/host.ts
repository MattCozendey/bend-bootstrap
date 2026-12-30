// imports

import { getPieces as getRows, type Pieces } from "../../Session/host.ts";

// functions

export const getPieces = (): Pieces => getRows([["M"], ["H"], ["F", "N"]]);
