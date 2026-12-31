# compiler: the program that the interpreter runs (README 2.5)
# ======================================================#
# main is our own compiler: it takes the bytes of a book, as the Lean writer
# writes them, and gives the bytes of its WASM module. The laws of Targets/Wasm/spec.bend
# and their proofs (Targets/Wasm/proof.bend) are in this file's book, so that a book that
# --verdict accepts for this file holds them. So are the laws of the log and of the origins
# (Targets/Wasm/Build/spec.bend), and that the incremental compile gives what a fresh one gives
# (Incremental/Engine/spec.bend), and the laws of the compile server (Session/Server/spec.bend).
# So are the laws of the solver and of its program with commands (Law.All of Solver/Program/spec.bend, with the laws of
# Solver/Core/solver_laws.bend), which the Lean files of src/Solver ask of the book, and that no silent solver meets
# them (Solver/Core/proofs/solver_ties.bend). So is the proof that a part of a book with calls swapped by its laws gives
# what the whole book gives (Claim.whole of Theory/parts.bend). So is the law of the compiler with its own parser
# (Front/Gate/spec.bend): a module comes from a good part. So are the laws that no def that is not opaque rests on an opaque
# body: of the core (Law.Seals of Solver/Core/laws.bend), of the solver's program (Law.Found.Seals of
# Solver/Program/spec.bend) and of the parser's gate (Law.Module.Seals of Front/Gate/spec.bend). And so is the program of
# front.bend itself, so that trusted_front (src/Solver/Front.lean) speaks of the parser that runs, and not of any parser.
# And so is the proof that a module for a book with its fast swaps is right for the book of the source
# (Targets/Wasm/Fast/proofs/transport.bend), and that a value of a type that holds no array holds none
# (Compiler/Facts/proofs/types_law.bend). So are the laws of the calls that run side by side: a fork needs both
# (Compiler/Native/calls.bend), so does a pair (Compiler/Native/proofs/pair.bend), and what goes over to another machine is
# enough (Targets/Pair/partner.bend). And a call of a WASM module that no pair watches runs as it did before there was a watcher
# (Targets/Wasm/Model/proofs/ordinary.bend). The host of a pair and its storage keep what each machine reads
# (Targets/Pair/Model/proofs, Targets/Pair/proofs).
# So are the lemmas on the guard of a WASM machine in a pair: a step that it allows keeps every byte that is not safe to write, one that it
# forbids does not run, and a call that it lets end is the ordinary one (Targets/Wasm/Model/proofs/guard.bend). So a slice of the
# resident WASM machine keeps the other bytes (facts.bend there), and a replay with the requests so far is the ordinary session (restores.bend there).
# The resident SPIR-V machine runs no step that writes where the pair does not let it (Targets/Spirv/Model/proofs/guard.bend),
# so a slice keeps the other bytes (drive.bend there).
# So is the proof that the host of a pair sees only what its coordinator says (Targets/Pair/Model/proofs/follows.bend).
# So are the laws on the code that a role of a pair adds to the runtime: its fields, the numbers of its labels, and that its codec is valid
# (Targets/shared/roles/proofs).
# So is the proof that after a first SPIR-V link that fits, the host has the fresh program, moved (Targets/Spirv/Link/proofs/first_link.bend),
# that this link fits exactly when the fresh program does (first_order.bend there), that a pack loses no function (cache_homes.bend), and that
# a host gets the plain or the status program when a program does not fit (plain_status.bend). After any turns that all fit: a step fits exactly
# when the fresh program does (turns_fit.bend), and the host has the fresh program, moved (turns_moved.bend).
# And so are the laws of many lanes (Compiler/Select/proofs/lanes_spec.bend): nothing uses them yet, and the module that runs the
# lanes owes their premises.

import Base
import ./Targets/Wasm/impl.bend as C
import ./Targets/Wasm/proof.bend as P
import ./Targets/Spirv/proof.bend as SpirvProof
import ./Compiler/Native/proofs/calls.bend as CallProof
import ./Compiler/Native/proofs/pair.bend as PairCallProof
import ./Targets/Pair/proofs/partner.bend as OfferProof
import ./Targets/Pair/Model/proofs/small.bend as PairHostProof
import ./Targets/Pair/proofs/real.bend as PairStorageProof
import ./Targets/Pair/Model/proofs/shipped.bend as PairModuleProof
import ./Targets/Pair/Model/proofs/target.bend as PairTargetProof
import ./Targets/Pair/proofs/low_ops.bend as PairLowProof
import ./Targets/Pair/proofs/low_small.bend as PairLoopProof
import ./Targets/Pair/proofs/low_limit.bend as PairFallProof
import ./Targets/Pair/proofs/low_halts.bend as PairHaltsProof
import ./Targets/Pair/proofs/erase.bend as PairEraseProof
import ./Targets/shared/roles/main.bend as RoleMain
import ./Targets/shared/roles/worker.bend as RoleWorker
import ./Targets/Pair/tuning.bend as PairTuning
import ./Targets/shared/roles/proofs/field_write.bend as RoleFieldProof
import ./Targets/Spirv/Build/group.bend as LaneBuild
import ./Targets/Spirv/Machine/proofs/group.bend as LaneSliceProof
import ./Targets/Spirv/Machine/proofs/slice_view.bend as LaneViewProof
import ./Targets/Spirv/Machine/proofs/bulk_slide.bend as BulkSlideProof
import ./Targets/Spirv/Machine/proofs/group_turn.bend as LaneTurnProof
import ./Targets/Spirv/Machine/proofs/wait_host.bend as LaneWaitProof
import ./Targets/Spirv/Link/proofs/session_touched.bend as LinkTouchedProof
import ./Targets/Spirv/Link/proofs/slide_code.bend as SlideCodeProof
import ./Targets/Spirv/Link/proofs/slide_real.bend as SlideRealProof
import ./Targets/Spirv/Machine/proofs/dispatch_tree.bend as LaneTreeProof
import ./Targets/Spirv/Machine/proofs/turn_same.bend as LaneTurnSameProof
import ./Targets/Spirv/Link/proofs/homes.bend as LinkHomesProof
import ./Targets/Spirv/Link/proofs/slot_sums.bend as LinkSumsProof
import ./Targets/Spirv/Link/proofs/cells_same.bend as LinkCellsProof
import ./Targets/Spirv/Link/proofs/first_link.bend as LinkFirstProof
import ./Targets/Spirv/Link/proofs/first_order.bend as LinkFitsProof
import ./Targets/Spirv/Link/proofs/cache_homes.bend as LinkPackProof
import ./Targets/Spirv/Link/proofs/plain_status.bend as LinkPlainProof
import ./Targets/Spirv/Link/proofs/turns_fit.bend as LinkTurnsFitProof
import ./Targets/Spirv/Link/proofs/turns_moved.bend as LinkTurnsProof
import ./Targets/Wasm/Model/proofs/ordinary.bend as OrdinaryProof
import ./Targets/Wasm/Model/proofs/guard.bend as WasmGuardProof
import ./Targets/Wasm/Model/proofs/facts.bend as WasmFactsProof
import ./Targets/Wasm/Model/proofs/restores.bend as WasmRestoreProof
import ./Targets/Spirv/Model/proofs/drive.bend as SpirvGuardProof
import ./Targets/Pair/Model/proofs/follows.bend as PairFollowsProof
import ./Targets/Pair/proofs/own_loop.bend as PairOwnLoopProof
import ./Targets/Pair/proofs/own_ships.bend as PairOwnShipsProof
import ./Targets/Pair/proofs/own_shipped.bend as PairOwnShippedProof
import ./Targets/Pair/proofs/own_quiet.bend as PairOwnQuietProof
import ./Targets/Pair/proofs/packet.bend as PairPacketProof
import ./Targets/Pair/proofs/slots.bend as PairSlotsProof
import ./Targets/Pair/proofs/link/commands.bend as PairCommandsProof
import ./Targets/Pair/proofs/link/message.bend as PairMessageProof
import ./Targets/Pair/proofs/link/ended.bend as PairEndedProof
import ./Targets/Pair/proofs/link/wake.bend as PairWakeProof
import ./Targets/Pair/proofs/link/ends.bend as PairEndsProof
import ./Targets/Pair/proofs/link/died.bend as PairDiedProof
import ./Targets/Pair/proofs/link/evict.bend as PairEvictProof
import ./Targets/Pair/proofs/link/cut_go.bend as PairCutProof
import ./Targets/Pair/proofs/link/sees.bend as PairSeesProof
import ./Targets/Pair/proofs/link/row_go.bend as PairRowProof
import ./Targets/Pair/proofs/link/out_law.bend as PairOutProof
import ./Targets/Pair/live.bend as PairLive
import ./Targets/Pair/make.bend as PairMake
import ./Targets/Pair/proofs/link/grows.bend as PairGrowsProof
import ./Targets/Pair/proofs/link/grows_bodies.bend as PairBodiesProof
import ./Targets/Pair/proofs/link/told.bend as PairToldProof
import ./Targets/Pair/proofs/link/told_names.bend as PairToldNamesProof
import ./Targets/Pair/proofs/link/told_pair.bend as PairToldPairProof
import ./Targets/Pair/proofs/link/pair_p_first.bend as PairFirstProof
import ./Targets/Pair/proofs/link/pair_p_launch.bend as PairLaunchProof
import ./Targets/Pair/proofs/link/pair_sight.bend as PairSightProof
import ./Targets/Pair/proofs/link/pair_bound.bend as PairBoundProof
import ./Targets/Pair/proofs/link/says.bend as PairSaysProof
import ./Targets/Pair/proofs/link/says_room.bend as PairRoomProof
import ./Targets/Pair/proofs/link/below_row.bend as PairBelowProof
import ./Targets/Pair/proofs/link/pair_calm.bend as PairCalmProof
import ./Targets/Pair/proofs/link/pair_say.bend as PairSayProof
import ./Targets/Pair/proofs/link/pair_fit.bend as PairFitProof
import ./Targets/Pair/proofs/link/pair_grow.bend as PairGrowProof
import ./Targets/Pair/proofs/link/pair_waits.bend as PairWaitsProof
import ./Targets/Pair/proofs/link/pair_user.bend as PairUserProof
import ./Targets/Pair/proofs/link/told_ends.bend as PairLastProof
import ./Targets/Pair/proofs/link/told_block.bend as PairBlockProof
import ./Targets/Pair/proofs/link/begins_out.bend as PairBeginsOutProof
import ./Targets/Pair/proofs/link/entries.bend as PairEntriesProof
import ./Targets/Pair/proofs/link/notes.bend as PairNotesProof
import ./Targets/Pair/proofs/link/roots2.bend as PairRootsOutProof
import ./Targets/Pair/proofs/link/starts.bend as PairStartsProof
import ./Targets/Pair/proofs/live_fair.bend as PairLiveFairProof
import ./Targets/Pair/proofs/link/pair_try.bend as PairStepProof
import ./Targets/Pair/proofs/link/pair_quiet.bend as PairQuietProof
import ./Targets/Pair/proofs/link/dues.bend as PairDuesProof
import ./Targets/Pair/proofs/link/goes_act.bend as PairActProof
import ./Targets/Pair/proofs/link/goes_due.bend as PairWakeRunsProof
import ./Targets/Pair/proofs/link/goes_end.bend as PairGoesOnProof
import ./Targets/Pair/proofs/link/goes_on.bend as PairWakeStartsProof
import ./Targets/Pair/proofs/link/marks_told.bend as PairMarksProof
import ./Targets/Pair/proofs/link/looks_call.bend as PairLooksToldProof
import ./Targets/Pair/proofs/link/looks_step.bend as PairLooksProof
import ./Targets/Pair/proofs/link/alone_link.bend as PairAloneProof
import ./Targets/Pair/proofs/link/alone_died.bend as PairDiedAloneProof
import ./Targets/Pair/proofs/link/falls_whole.bend as PairTurnsFallProof
import ./Targets/Pair/proofs/link/goes_word.bend as PairWordProof
import ./Targets/Pair/proofs/link/solo_waits.bend as PairSoloProof
import ./Targets/Pair/proofs/link/pair_p_small.bend as PairStateQuietProof
import ./Targets/Pair/proofs/link/pair_p_hear.bend as PairHearProof
import ./Targets/Pair/proofs/link/homes_step.bend as PairHomeStepProof
import ./Targets/Pair/proofs/link/solo_owns.bend as PairSoloOwnsProof
import ./Targets/Pair/proofs/link/solo_ready.bend as PairSoloReadyProof
import ./Targets/Pair/proofs/top_goes.bend as PairTopGoesProof
import ./Targets/Pair/proofs/read_size.bend as PairReadSizeProof
import ./Targets/Pair/proofs/top_law.bend as PairTopProof
import ./Compiler/Runtime/proofs/gc_lanes.bend as GroupHeap
import ./Compiler/Runtime/proofs/lane_regs.bend as LaneRegs
import ./Compiler/Runtime/proofs/lane_base.bend as LaneBase
import ./Compiler/Runtime/proofs/lane_down.bend as LaneDown
import ./Compiler/Runtime/proofs/lane_majored.bend as LaneMajored
import ./Compiler/Runtime/proofs/lane_sweep.bend as LaneSweep
import ./Compiler/Runtime/proofs/lane_scan.bend as LaneScan
import ./Compiler/Runtime/proofs/lane_gathered.bend as LaneGathered
import ./Compiler/Runtime/proofs/lane_tidied.bend as LaneTidied
import ./Compiler/Runtime/proofs/lane_real.bend as LaneReal
import ./Compiler/Runtime/proofs/lane_gather.bend as LaneGather
import ./Compiler/Runtime/proofs/lane_real_collect.bend as LaneRealCollect
import ./Compiler/Runtime/proofs/lane_outside.bend as LaneOutside
import ./Compiler/Runtime/proofs/lane_own.bend as LaneOwn
import ./Compiler/Runtime/proofs/lane_paged.bend as LanePaged
import ./Compiler/Runtime/proofs/lane_due.bend as LaneDue
import ./Compiler/Runtime/proofs/lane_real_asked.bend as LaneRealAsked
import ./Compiler/Runtime/proofs/lane_real_stop.bend as LaneRealStop
import ./Targets/Spirv/Machine/proofs/passes_start.bend as LanePasses
import ./Targets/Spirv/Build/proofs/lanes_state.bend as LanesState
import ./Targets/Spirv/Build/proofs/lanes_outside.bend as LanesOutside
import ./Targets/Spirv/Build/proofs/lanes_real_code.bend as LanesRealCode
import ./Targets/Spirv/Build/proofs/lanes_last.bend as LanesLast
import ./Targets/Spirv/Build/proofs/lanes_main_proof.bend as LanesMain
import ./Targets/Spirv/Build/proofs/lanes_close.bend as LanesClose
import ./Targets/Spirv/Build/proofs/lanes_first.bend as LanesFirst
import ./Targets/Spirv/Build/proofs/lanes_real_more.bend as LanesRealMore
import ./Targets/Spirv/Build/proofs/lanes_real_offer.bend as LanesRealOffer
import ./Targets/Spirv/Build/proofs/lanes_block.bend as LanesBlock
import ./Targets/Spirv/Build/proofs/lanes_open.bend as LanesOpen
import ./Targets/Spirv/Build/proofs/lanes_board_real.bend as LanesBoardReal
import ./Targets/Spirv/Build/proofs/lanes_say.bend as LanesSay
import ./Targets/Spirv/Build/proofs/lanes_before.bend as LanesBefore
import ./Targets/Spirv/Build/proofs/lanes_pushed.bend as LanesPushed
import ./Targets/Spirv/Build/proofs/lanes_note_real.bend as LanesNoteReal
import ./Targets/Spirv/Build/proofs/lanes_stands.bend as LanesStands
import ./Targets/Spirv/Build/proofs/lanes_enter_law.bend as LanesEnterLaw
import ./Targets/Spirv/Build/proofs/lanes_enter_top.bend as LanesEnterTop
import ./Targets/Spirv/Build/proofs/lanes_enter_real.bend as LanesEnterReal
import ./Targets/Spirv/Machine/proofs/together.bend as LanesTogether
import ./Targets/Spirv/Machine/proofs/together_try.bend as LanesInEachOrder
import ./Targets/Spirv/Machine/proofs/touched.bend as LanesTouched
import ./Targets/Spirv/Machine/proofs/zones.bend as LaneZones
import ./Targets/Spirv/Machine/proofs/slice_touched.bend as LaneSliceTouched
import ./Targets/Spirv/Build/proofs/lanes_shown.bend as LanesShown
import ./Targets/Spirv/Machine/proofs/board_case_run.bend as LanesBoard
import ./Targets/Spirv/Machine/proofs/lane_text.bend as LaneTextProof
import ./Targets/Spirv/Machine/proofs/lane_try.bend as LaneZonesTry
import ./Targets/Spirv/Machine/proofs/lane_turns.bend as LaneTurnsProof
import ./Targets/Spirv/Machine/proofs/lane_deals.bend as LaneDealsProof
import ./Targets/Spirv/Machine/proofs/deals.bend as LaneRunsProof
import ./Targets/Spirv/Machine/proofs/cuts.bend as LaneCutsProof
import ./Targets/Spirv/Machine/proofs/control_own.bend as LaneControlProof
import ./Targets/Spirv/Machine/proofs/flow_text.bend as LaneFlowTextProof
import ./Targets/Spirv/Machine/proofs/flow_rest.bend as LaneControlRest
import ./Targets/Spirv/Machine/proofs/dispatch_deal.bend as LaneDispatchDeal
import ./Targets/Spirv/Machine/proofs/width_touched.bend as LaneWidthTouched
import ./Targets/Spirv/Build/proofs/lanes_walk.bend as LanesWalk
import ./Targets/Spirv/Build/proofs/lanes_owners.bend as LanesOwners
import ./Targets/Spirv/Build/proofs/lanes_marks.bend as LanesMarks
import ./Targets/Spirv/Build/proofs/lanes_quiet_choice.bend as LanesQuiet
import ./Targets/Spirv/Build/proofs/lanes_flags_shown.bend as LanesFlagsShown
import ./Targets/Spirv/Build/proofs/lanes_jump_shown.bend as LanesJumpShown
import ./Targets/Spirv/Build/proofs/lanes_live_proof.bend as LanesLiveProof
import ./Targets/Spirv/Build/proofs/lanes_halt_places.bend as LanesHaltPlaces
import ./Targets/Spirv/Build/proofs/lanes_halt_trees.bend as LanesHaltTrees
import ./Targets/Spirv/Build/proofs/lanes_halt_real.bend as LanesHaltReal
import ./Compiler/Select/proofs/lanes_count.bend as LanesProof
import ./Compiler/Select/proofs/lanes_memory.bend as LanesMemory
import ./Compiler/Select/proofs/lanes_path.bend as LanesPath
import ./Compiler/Select/proofs/lanes_flag.bend as LanesFlag
import ./Targets/shared/proofs/reach.bend as ReachProof
import ./Targets/shared/roles/proofs/field_read.bend as RolesFieldRead
import ./Targets/shared/roles/proofs/field_size.bend as RolesFieldSize
import ./Targets/shared/roles/proofs/names_fine.bend as RolesNames
import ./Targets/shared/roles/proofs/slots_table.bend as RolesSlotsTable
import ./Targets/shared/roles/proofs/slots_run.bend as RolesSlotsRun
import ./Targets/shared/roles/proofs/slots_free.bend as RolesSlotsFree
import ./Targets/shared/roles/proofs/row_bytes.bend as RolesRowBytes
import ./Targets/shared/roles/proofs/role_call.bend as RolesRoleCall
import ./Targets/shared/roles/proofs/cut_place.bend as RolesCutPlace
import ./Targets/shared/roles/proofs/role_has.bend as RolesRoleHas
import ./Targets/shared/roles/proofs/next_call.bend as RolesNextCall
import ./Targets/shared/roles/proofs/source_call.bend as RolesSourceCall
import ./Targets/shared/roles/proofs/role_round.bend as RolesRound
import ./Targets/shared/roles/proofs/hook_source.bend as RolesHookSource
import ./Targets/shared/roles/proofs/helper_answer.bend as RolesHelperAnswer
import ./Targets/shared/roles/proofs/answer_law.bend as RolesAnswerLaw
import ./Targets/shared/roles/proofs/queue_proof.bend as RolesQueueProof
import ./Targets/shared/roles/proofs/free_flow.bend as RolesFreeFlow
import ./Targets/shared/roles/proofs/helper_known.bend as RolesHelperKnown
import ./Targets/shared/roles/proofs/work_step.bend as RolesWorkStep
import ./Targets/shared/roles/proofs/work_found.bend as RolesWorkFound
import ./Targets/shared/roles/proofs/work_place.bend as RolesWorkPlace
import ./Targets/shared/roles/proofs/frames_over.bend as RolesFramesOver
import ./Targets/shared/roles/proofs/commands_evict.bend as RolesCommandsEvict
import ./Targets/shared/roles/proofs/commands_kids.bend as RolesCommandsKids
import ./Targets/shared/roles/proofs/talk_held.bend as RolesTalkHeld
import ./Targets/shared/roles/proofs/talk_slots.bend as RolesTalkSlots
import ./Targets/shared/roles/proofs/queue_ends.bend as RolesQueueEnds
import ./Targets/shared/roles/proofs/work_chain.bend as RolesWorkChain
import ./Targets/shared/roles/proofs/main_far.bend as RolesMainFar
import ./Targets/shared/roles/proofs/main_paid.bend as RolesMainPaid
import ./Targets/shared/roles/proofs/main_pulse.bend as RolesMainPulse
import ./Targets/shared/roles/proofs/work_real.bend as RolesWorkReal
import ./Targets/shared/roles/proofs/work_pull.bend as RolesWorkPull
import ./Targets/shared/roles/proofs/work_mix.bend as RolesWorkMix
import ./Targets/shared/roles/proofs/work_one.bend as RolesWorkOne
import ./Targets/shared/roles/proofs/helper_step.bend as RolesHelperStep
import ./Targets/shared/roles/proofs/next_law.bend as RolesNextLaw
import ./Targets/shared/roles/proofs/work_blocks.bend as RolesWorkBlocks
import ./Targets/shared/roles/proofs/commands_held.bend as RolesCommandsHeld
import ./Targets/shared/roles/proofs/commands_state.bend as RolesCommandsState
import ./Targets/shared/roles/proofs/commands_read.bend as RolesCommandsRead
import ./Targets/shared/roles/proofs/commands_handle_spec.bend as RolesCommandsHandleSpec
import ./Targets/shared/roles/proofs/main_row_spec.bend as RolesMainRowSpec
import ./Targets/shared/roles/proofs/main_row.bend as RolesMainRow
import ./Targets/shared/roles/proofs/message_fields.bend as RolesMessageFields
import ./Targets/shared/roles/proofs/message_put.bend as RolesMessagePut
import ./Targets/shared/roles/proofs/message_bytes.bend as RolesMessageBytes
import ./Targets/shared/roles/proofs/valid_codec.bend as RolesCodecValid
import ./Targets/shared/roles/proofs/valid_more.bend as RolesMoreValid
import ./Targets/shared/roles/proofs/valid_block.bend as RolesBlockValid
import ./Targets/shared/roles/proofs/valid_roles.bend as RolesValid
import ./Targets/Spirv/proofs/roles_valid.bend as SpirvRolesValid
import ./Targets/shared/roles/proofs/block_write.bend as RolesBlockWrite
import ./Targets/shared/roles/proofs/block_fits.bend as RolesBlockFits
import ./Targets/shared/roles/proofs/block_good.bend as RolesBlockGood
import ./Targets/shared/roles/proofs/offer_count.bend as RolesOfferCount
import ./Targets/shared/roles/proofs/block_read.bend as RolesBlockRead
import ./Targets/shared/roles/proofs/call_read.bend as RolesCallRead
import ./Targets/shared/roles/proofs/slot_reads.bend as RolesSlotReads
import ./Targets/shared/roles/proofs/any/sim_block.bend as RolesSimBlock
import ./Targets/Wasm/proofs/role_goes.bend as WasmRoleGoes
import ./Targets/shared/roles/proofs/call_names.bend as RolesCallNames
import ./Targets/shared/roles/proofs/says_row.bend as RolesSaysRow
import ./Targets/shared/roles/proofs/row_free.bend as RolesRowFree
import ./Targets/shared/roles/proofs/collect_talk.bend as RolesCollectTalk
import ./Targets/shared/roles/proofs/collect_site.bend as RolesCollectSite
import ./Targets/shared/roles/proofs/collect_here.bend as RolesCollectSiteHere
import ./Targets/shared/roles/proofs/asks_role.bend as RolesAsks
import ./Targets/shared/roles/proofs/alloc_any.bend as RolesAllocAny
import ./Targets/shared/roles/proofs/cut_way.bend as RolesCutWay
import ./Targets/shared/roles/proofs/since_here.bend as RolesSinceHere
import ./Targets/shared/roles/proofs/cut_role.bend as RolesCutRole
import ./Targets/shared/roles/proofs/main_there.bend as RolesMainThere
import ./Targets/shared/roles/proofs/main_comes.bend as RolesMainComes
import ./Targets/shared/roles/proofs/cut_step.bend as RolesCutStep
import ./Targets/shared/roles/proofs/cut_law.bend as RolesCutLaw
import ./Targets/shared/roles/proofs/cut_done.bend as RolesCutDone
import ./Targets/shared/roles/proofs/cut_hook.bend as RolesCutHook
import ./Targets/shared/roles/proofs/collect_laid.bend as RolesCollectLaid
import ./Targets/shared/roles/proofs/collect_main.bend as RolesCollectMain
import ./Targets/shared/roles/proofs/collect_work.bend as RolesCollectWork
import ./Targets/shared/roles/proofs/enter_law.bend as RolesEnterLaw
import ./Targets/shared/roles/proofs/label_table.bend as RolesLabelTable
import ./Targets/shared/roles/proofs/label_turn.bend as RolesLabelTurn
import ./Targets/shared/roles/proofs/work_few.bend as RolesWorkFew
import ./Targets/shared/roles/proofs/work_collect.bend as RolesWorkCollect
import ./Targets/shared/roles/proofs/work_uses.bend as RolesWorkUses
import ./Targets/shared/roles/proofs/work_room_next.bend as RolesWorkRoomNext
import ./Targets/shared/roles/proofs/role_asks.bend as RolesRoleAsks
import ./Targets/shared/roles/proofs/said_wait.bend as RolesSaidWait
import ./Targets/shared/roles/proofs/said_ask.bend as RolesSaidAsk
import ./Targets/shared/roles/proofs/offer_whole.bend as RolesOfferWhole
import ./Targets/shared/roles/proofs/finish_run.bend as RolesFinishRun
import ./Targets/shared/roles/proofs/offer_right.bend as RolesOfferRight
import ./Targets/shared/roles/proofs/offer_safe.bend as RolesOfferSafe
import ./Targets/shared/roles/proofs/finish_right.bend as RolesFinishRight
import ./Targets/shared/roles/proofs/read_cell.bend as RolesReadCell
import ./Targets/shared/roles/proofs/cut_names.bend as RolesCutNames
import ./Targets/shared/roles/proofs/cut_quiet.bend as RolesCutQuiet
import ./Targets/shared/roles/proofs/more_run.bend as RolesMoreRun
import ./Targets/shared/roles/proofs/unjoined.bend as RolesUnjoined
import ./Targets/shared/roles/proofs/value_joined.bend as RolesValueJoined
import ./Targets/shared/roles/proofs/value_main.bend as RolesValueMain
import ./Targets/shared/roles/proofs/value_show.bend as RolesValueShow
import ./Targets/shared/roles/proofs/closed.bend as RolesClosed
import ./Targets/shared/roles/proofs/end_main.bend as RolesEndMain
import ./Targets/shared/roles/proofs/done_law.bend as RolesDoneLaw
import ./Targets/shared/roles/proofs/enter_main.bend as RolesEnterMain
import ./Targets/shared/roles/proofs/run_pages.bend as RolesRunPages
import ./Targets/shared/roles/proofs/turn_open.bend as RolesTurnOpen
import ./Targets/shared/roles/proofs/end_role.bend as RolesEndRole
import ./Targets/shared/roles/proofs/names_law.bend as NamesLawProof
import ./Targets/shared/roles/proofs/main_act.bend as RolesMainAct
import ./Targets/shared/roles/proofs/main_answer.bend as RolesMainAnswer
import ./Targets/shared/roles/proofs/main_joined.bend as RolesMainJoined
import ./Targets/shared/roles/proofs/work_start.bend as RolesWorkStart
import ./Targets/shared/roles/proofs/work_on.bend as RolesWorkOn
import ./Targets/shared/roles/proofs/work_next.bend as RolesWorkNext
import ./Targets/shared/roles/proofs/work_go.bend as RolesWorkGo
import ./Targets/shared/roles/proofs/work_any.bend as RolesWorkAny
import ./Targets/shared/roles/proofs/main_go.bend as RolesMainGo
import ./Targets/shared/roles/proofs/main_room.bend as MainRoomP
import ./Targets/shared/roles/proofs/main_anew.bend as MainAnewP
import ./Targets/Wasm/proofs/role_module.bend as RoleWasmProof
import ./Targets/shared/roles/proofs/role_fine.bend as RolesFine
import ./Targets/Spirv/proofs/roles_fine.bend as SpirvRolesFine
import ./Targets/shared/roles/proofs/cut_real.bend as RolesCutReal
import ./Targets/shared/roles/proofs/turns_gives.bend as RolesTurnsGives
import ./Targets/shared/roles/proofs/turns_law.bend as RolesTurnsLaw
import ./Targets/shared/roles/proofs/ends_law.bend as RolesEndsLaw
import ./Targets/shared/roles/proofs/tree_one.bend as RolesTreeOne
import ./Targets/shared/roles/proofs/word_one.bend as RolesWordOne
import ./Targets/shared/roles/proofs/role_form.bend as RolesForm
import ./Compiler/Naive/proofs/good.bend as NaiveGood
import ./Targets/Pair/proofs/prog_ok.bend as PairProgOk
import ./Targets/shared/roles/proofs/work_row_law.bend as RolesWorkRowLaw
import ./Compiler/Drive/proofs/live_gift.bend as DriveLiveGift
import ./Targets/Wasm/Build/proof.bend as BuildProof
import ./Targets/Wasm/Build/proofs/walk_orig.bend as OriginProof
import ./Compiler/Facts/proofs/types_law.bend as FactsProof
import ./Targets/Wasm/Fast/proofs/transport.bend as FastProof
import ./Incremental/Engine/proof.bend as IncrementalProof
import ./Session/Server/proof.bend as ServerProof
import ./Session/Server/impl.bend as Server
import ./Solver/Program/proofs/main.bend as SolverProgram
import ./Solver/Core/proofs/solver_ties.bend as SolverTies
import ./Solver/Core/proofs/seal_proof.bend as SealProof
import ./Theory/proofs/part_whole.bend as TheoryProof
import ./Theory/proofs/specs.bend as SpecsProof
import ./Front/Gate/proof.bend as GateProof
import ./Front/Load/proofs.bend as LoadProof
import ./Demand/proof.bend as DemandProof
import ./front.bend as Front
import ./Targets/Pair/proofs/right_top.bend as PairRight
import ./Targets/shared/roles/proofs/role_blocks.bend as RolesRoleBlocks
import ./Targets/Pair/proofs/make_homes.bend as PairMakeHomes
import ./Targets/Wasm/proofs/role_plain.bend as WasmRolePlain
import ./Targets/Spirv/proofs/role_right.bend as SpirvRoleRight
import ./Targets/Pair/proofs/user_right.bend as PairUserRight
import ./Targets/Pair/proofs/loop_join.bend as PairLoopJoin
import ./Targets/Pair/proofs/pair_right.bend as PairRightLaw
import ./Targets/Pair/proofs/roles_right.bend as PairRolesRight
import ./Targets/Pair/proofs/ship_right.bend as PairShipRight
import ./Targets/Pair/proofs/coord_same.bend as PairCoordSame
import ./Targets/Pair/proofs/trusted.bend as PairTrusted
import ./Targets/shared/roles/proofs/work_law.bend as RolesWorkLaw
import ./Targets/shared/roles/proofs/work_stuck.bend as RolesWorkStuck
import ./Targets/shared/roles/proofs/row_gives.bend as RolesRowGives
import ./Targets/shared/roles/proofs/built.bend as RolesBuilt
import ./Targets/shared/roles/proofs/run_safe.bend as RolesRunSafe
import ./Targets/shared/roles/proofs/cut_entry.bend as RolesCutEntry
import ./Targets/shared/roles/proofs/hook_free.bend as RolesHookFree
import ./Targets/shared/roles/proofs/hook_found.bend as RolesHookFound
import ./Targets/shared/roles/proofs/never_end.bend as RolesNeverEnd
import ./Targets/shared/roles/proofs/offer_gives.bend as RolesOfferGives
import ./Targets/shared/roles/proofs/never_held.bend as RolesNeverHeld
import ./Targets/shared/roles/proofs/never_live.bend as RolesNeverLive
import ./Targets/shared/roles/proofs/kinds_left.bend as RolesKindsLeft
import ./Targets/shared/roles/proofs/kinds_live.bend as RolesKindsLive
import ./Targets/shared/roles/proofs/main_law.bend as RolesMainLaw
import ./Targets/shared/roles/proofs/main_whole.bend as RolesMainWhole
import ./Targets/shared/roles/proofs/main_block_done.bend as RolesMainBlockDone
import ./Targets/shared/roles/proofs/turns_live.bend as RolesTurnsLive
import ./Targets/shared/roles/proofs/push_kinds.bend as RolesPushKinds
import ./Targets/shared/roles/proofs/now_placed.bend as RolesNowPlaced
import ./Targets/shared/roles/proofs/main_wrap.bend as RolesMainWrap
import ./Targets/shared/roles/proofs/live_laws.bend as RolesLiveLaws
import ./Targets/shared/roles/proofs/work_all.bend as RolesWorkAll
import ./Targets/shared/roles/proofs/work_here.bend as RolesWorkHere
import ./Targets/shared/roles/proofs/main_chain.bend as RolesMainChain
import ./Targets/shared/roles/proofs/main_step.bend as RolesMainStep
import ./Targets/shared/roles/proofs/main_step_law.bend as RolesMainStepLaw
import ./Targets/shared/roles/proofs/main_here.bend as RolesMainHere
import ./Targets/shared/roles/proofs/frames_alive.bend as RolesFramesAlive

def main(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  C.Compiler.compile(p)
