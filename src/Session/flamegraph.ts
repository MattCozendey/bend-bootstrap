// types

export type SpanKind = 0 | 1 | 2;

export type ProfileSpan = {
  readonly agentId: number;
  readonly spanId: number;
  readonly parentSpan: number;
  readonly originId: number;
  readonly kind: SpanKind;
  readonly ticks: number;
  readonly allocBytes: number;
};

export type ChromeTraceEvent = {
  readonly name: string;
  readonly cat: string;
  readonly ph: "X";
  readonly ts: number;
  readonly dur: number;
  readonly pid: number;
  readonly tid: number;
  readonly args: {
    readonly spanId: number;
    readonly parentSpan: number;
    readonly originId: number;
    readonly allocBytes: number;
  };
};

export type SpeedscopeProfile = {
  readonly $schema: string;
  readonly shared: { readonly frames: readonly { readonly name: string }[] };
  readonly profiles: readonly {
    readonly type: "evented";
    readonly name: string;
    readonly unit: "microseconds";
    readonly startValue: number;
    readonly endValue: number;
    readonly events: readonly {
      readonly type: "O" | "C";
      readonly frame: number;
      readonly at: number;
    }[];
  }[];
};

export type ProfileSummary = {
  readonly totalSpans: number;
  readonly totalTicks: number;
  readonly totalAllocBytes: number;
  readonly byKind: Readonly<Record<string, { readonly spans: number; readonly ticks: number; readonly allocBytes: number }>>;
  readonly byAgent: Readonly<Record<number, { readonly spans: number; readonly ticks: number; readonly allocBytes: number }>>;
};

// constants

const KIND_LABELS: Readonly<Record<SpanKind, string>> = {
  0: "Host",
  1: "ParallelWorker",
  2: "GpuKernel",
};

const SPEEDSCOPE_SCHEMA = "https://www.speedscope.app/file-format-schema.json";

// functions

const getSpanLabel = (span: ProfileSpan, names: Readonly<Record<number, string>>): string =>
  names[span.originId] ?? `origin#${span.originId} (${KIND_LABELS[span.kind]})`;

// Builds Chrome / Perfetto trace events (`chrome://tracing` / ui.perfetto.dev)
// with one process per agent and one thread lane per execution kind.
export const getChromeTrace = (
  spans: readonly ProfileSpan[],
  names: Readonly<Record<number, string>> = {},
): readonly ChromeTraceEvent[] =>
  spans.reduce<{ readonly events: readonly ChromeTraceEvent[]; readonly cursors: Readonly<Record<string, number>> }>(
    (acc, span) => {
      const laneKey = `${span.agentId}:${span.kind}`;
      const ts = acc.cursors[laneKey] ?? 0;
      const dur = Math.max(1, span.ticks);
      const event: ChromeTraceEvent = {
        name: getSpanLabel(span, names),
        cat: KIND_LABELS[span.kind],
        ph: "X",
        ts,
        dur,
        pid: span.agentId,
        tid: span.kind,
        args: {
          spanId: span.spanId,
          parentSpan: span.parentSpan,
          originId: span.originId,
          allocBytes: span.allocBytes,
        },
      };
      return {
        events: [...acc.events, event],
        cursors: { ...acc.cursors, [laneKey]: ts + dur },
      };
    },
    { events: [], cursors: {} },
  ).events;

// Builds a Speedscope evented profile (https://www.speedscope.app/) split into
// one flamegraph track per `(agentId, kind)` lane.
export const getSpeedscopeProfile = (
  spans: readonly ProfileSpan[],
  names: Readonly<Record<number, string>> = {},
): SpeedscopeProfile => {
  const uniqueLabels = [...new Set(spans.map((span) => getSpanLabel(span, names)))];
  const frameIndex = Object.fromEntries(uniqueLabels.map((label, idx) => [label, idx]));
  const lanes = [...new Set(spans.map((span) => `${span.agentId}:${span.kind}`))];
  const profiles = lanes.map((laneKey) => {
    const [agentText, kindText] = laneKey.split(":");
    const agentId = Number(agentText);
    const kind = Number(kindText) as SpanKind;
    const laneSpans = spans.filter((span) => span.agentId === agentId && span.kind === kind);
    const timeline = laneSpans.reduce<{
      readonly at: number;
      readonly events: readonly { readonly type: "O" | "C"; readonly frame: number; readonly at: number }[];
    }>(
      (acc, span) => {
        const frame = frameIndex[getSpanLabel(span, names)] ?? 0;
        const dur = Math.max(1, span.ticks);
        return {
          at: acc.at + dur,
          events: [
            ...acc.events,
            { type: "O", frame, at: acc.at },
            { type: "C", frame, at: acc.at + dur },
          ],
        };
      },
      { at: 0, events: [] },
    );
    return {
      type: "evented" as const,
      name: `agent-${agentId} (${KIND_LABELS[kind]})`,
      unit: "microseconds" as const,
      startValue: 0,
      endValue: timeline.at,
      events: timeline.events,
    };
  });
  return {
    $schema: SPEEDSCOPE_SCHEMA,
    shared: { frames: uniqueLabels.map((name) => ({ name })) },
    profiles,
  };
};

// Aggregates total ticks and allocated bytes by execution kind and by agent.
export const getProfileSummary = (spans: readonly ProfileSpan[]): ProfileSummary =>
  spans.reduce<ProfileSummary>(
    (acc, span) => {
      const kindName = KIND_LABELS[span.kind];
      const prevKind = acc.byKind[kindName] ?? { spans: 0, ticks: 0, allocBytes: 0 };
      const prevAgent = acc.byAgent[span.agentId] ?? { spans: 0, ticks: 0, allocBytes: 0 };
      return {
        totalSpans: acc.totalSpans + 1,
        totalTicks: acc.totalTicks + span.ticks,
        totalAllocBytes: acc.totalAllocBytes + span.allocBytes,
        byKind: {
          ...acc.byKind,
          [kindName]: {
            spans: prevKind.spans + 1,
            ticks: prevKind.ticks + span.ticks,
            allocBytes: prevKind.allocBytes + span.allocBytes,
          },
        },
        byAgent: {
          ...acc.byAgent,
          [span.agentId]: {
            spans: prevAgent.spans + 1,
            ticks: prevAgent.ticks + span.ticks,
            allocBytes: prevAgent.allocBytes + span.allocBytes,
          },
        },
      };
    },
    { totalSpans: 0, totalTicks: 0, totalAllocBytes: 0, byKind: {}, byAgent: {} },
  );
