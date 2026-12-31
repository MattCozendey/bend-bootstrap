// What a pair decides by itself: which calls main offers, and how long main waits at a join for one that it offered. No answer
// of a program depends on it.

// types

// whether to offer the next call of a slot
export type Choice = (slot: number) => boolean;

// constants

// main waits at most this many times as long as it ran since the offer
export const WAIT_PER_RUN = 1;

// functions

// offers each call
export const chooseAll: Choice = () => true;

// takes the choices of a list one after the other, and offers nothing after its end
export const getListed = (list: readonly boolean[]): Choice => {
  const rest = list.values();
  return () => rest.next().value ?? false;
};
