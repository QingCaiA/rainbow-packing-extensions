import Pack
import Lean
open Lean
set_option pp.funBinderTypes true

-- Arithmetic.lean
#print Pack.tur
#check Pack.tur_step
#print axioms Pack.tur_step
#check Pack.tur_eval
#print axioms Pack.tur_eval
#check Pack.tur_window
#print axioms Pack.tur_window
#check Pack.forcing_arith
#print axioms Pack.forcing_arith
-- Balanced.lean
#check Pack.eq_loss
#print axioms Pack.eq_loss
#check Pack.step_product
#print axioms Pack.step_product
-- Basic.lean
#print Pack.Graph
#print Pack.pairs
#print Pack.edges
#print Pack.holes
#print Pack.colors
#print Pack.score
#print Pack.gap
#print Pack.Tri
#print Pack.Packing
#print Pack.Has
#print Pack.Complete
#print Pack.Indep
#check Pack.distinct
#print axioms Pack.distinct
#check Pack.mem_colors
#print axioms Pack.mem_colors
-- Classes.lean
#print Pack.UniqueExcept
#print Pack.Clean
#print Pack.part
#check Pack.self_part
#print axioms Pack.self_part
#check Pack.part_swap
#print axioms Pack.part_swap
#print Pack.CoreShape
#check Pack.proper_insert
#print axioms Pack.proper_insert
#check Pack.greedy
#print axioms Pack.greedy
#check Pack.budget_part
#print axioms Pack.budget_part
#check Pack.spare_two
#print axioms Pack.spare_two
#check Pack.unique_of_empty_root
#print axioms Pack.unique_of_empty_root
-- Deletion.lean
#check Pack.single
#print axioms Pack.single
#check Pack.triangle_cost
#print axioms Pack.triangle_cost
-- Dispatch.lean
#check Pack.tur_exact
#print axioms Pack.tur_exact
#print Pack.Family
#check Pack.family_iff
#print axioms Pack.family_iff
#print Pack.Zone
#print Pack.limitR
#check Pack.unrestricted_cliques
#print axioms Pack.unrestricted_cliques
#check Pack.attained_cliques
#print axioms Pack.attained_cliques
#check Pack.sharp_cliques
#print axioms Pack.sharp_cliques
#check Pack.original_zone
#print axioms Pack.original_zone
#check Pack.four_zone
#print axioms Pack.four_zone
-- Example.lean
#print Pack.model
#check Pack.model_complete
#print axioms Pack.model_complete
#check Pack.model_free
#print axioms Pack.model_free
#check Pack.model_avoids
#print axioms Pack.model_avoids
#print Pack.visible
#check Pack.model_lower
#print axioms Pack.model_lower
-- Holes.lean
#check Pack.total_pairs
#print axioms Pack.total_pairs
#check Pack.no_holes
#print axioms Pack.no_holes
#check Pack.holes_erase
#print axioms Pack.holes_erase
#check Pack.holes_triple
#print axioms Pack.holes_triple
-- Lift.lean
#print Pack.LocalTile
#print Pack.newCode
#print Pack.joinCore
#check Pack.join_score
#print axioms Pack.join_score
#check Pack.join_avoid
#print axioms Pack.join_avoid
-- Master.lean
#check Pack.link_by_smaller
#print axioms Pack.link_by_smaller
#check Pack.exact_transfer
#print axioms Pack.exact_transfer
-- NoLarge.lean
#check Pack.abundant
#print axioms Pack.abundant
#check Pack.count_columns
#print axioms Pack.count_columns
#check Pack.no_large
#print axioms Pack.no_large
#check Pack.empty_root
#print axioms Pack.empty_root
-- One.lean
#print Pack.Free
#check Pack.free_sub
#print axioms Pack.free_sub
#check Pack.pairs_twice
#print axioms Pack.pairs_twice
#check Pack.single_clique
#print axioms Pack.single_clique
-- Overlap.lean
#check Pack.trim
#print axioms Pack.trim
#check Pack.agree
#print axioms Pack.agree
#check Pack.overlap_step
#print axioms Pack.overlap_step
#check Pack.one_equality
#print axioms Pack.one_equality
-- Peel.lean
#print Pack.Light
#check Pack.peel
#print axioms Pack.peel
#check Pack.row_trade
#print axioms Pack.row_trade
-- Price.lean
#check Pack.local_loss
#print axioms Pack.local_loss
#check Pack.outer_loss
#print axioms Pack.outer_loss
#check Pack.bright_extend
#print axioms Pack.bright_extend
#check Pack.bright_pair
#print axioms Pack.bright_pair
#check Pack.triangle_light
#print axioms Pack.triangle_light
#check Pack.link_light
#print axioms Pack.link_light
-- Range.lean
#print Pack.Enough
#check Pack.enough_down
#print axioms Pack.enough_down
#check Pack.enough_room
#print axioms Pack.enough_room
#check Pack.enough_original
#print axioms Pack.enough_original
#check Pack.enough_four
#print axioms Pack.enough_four
#check Pack.tur_round
#print axioms Pack.tur_round
#print Pack.boundR
#check Pack.barrier_lt
#print axioms Pack.barrier_lt
-- Reading.lean
#print Pack.Reading.canonical
#check Pack.Reading.edge_list
#print axioms Pack.Reading.edge_list
-- Reduction.lean
#print Pack.LinkBound
#print Pack.BaseBound
#print Pack.barrier
#check Pack.nonessential_bound
#print axioms Pack.nonessential_bound
#check Pack.reduce_to_one
#print axioms Pack.reduce_to_one
-- Sat.lean
#print Pack.roots
#print Pack.waste
#check Pack.waste_item
#print axioms Pack.waste_item
#check Pack.root_end
#print axioms Pack.root_end
#check Pack.roots_le
#print axioms Pack.roots_le
#check Pack.gap_sum
#print axioms Pack.gap_sum
#check Pack.sat_sum
#print axioms Pack.sat_sum
#check Pack.loss_total
#print axioms Pack.loss_total
#check Pack.floor_sum
#print axioms Pack.floor_sum
-- Stars.lean
#print Pack.fresh
#print Pack.Star
#check Pack.fresh_mem
#print axioms Pack.fresh_mem
#check Pack.star_select
#print axioms Pack.star_select
#check Pack.star_pair
#print axioms Pack.star_pair
#check Pack.score_erase
#print axioms Pack.score_erase
#check Pack.erase_cost
#print axioms Pack.erase_cost
#check Pack.pack_size
#print axioms Pack.pack_size
#check Pack.pack_sub
#print axioms Pack.pack_sub
#check Pack.enlarge
#print axioms Pack.enlarge
-- Structure.lean
#check Pack.enough_classes
#print axioms Pack.enough_classes
#check Pack.outer_unique
#print axioms Pack.outer_unique
#check Pack.extremal_shape
#print axioms Pack.extremal_shape
-- Tiles.lean
#print Pack.Tiles
#print Pack.HasTiles
#check Pack.tiles_card
#print axioms Pack.tiles_card
#check Pack.indexed_tiles
#print axioms Pack.indexed_tiles
#check Pack.tiles_of_indexed
#print axioms Pack.tiles_of_indexed
#check Pack.uncovered_free
#print axioms Pack.uncovered_free
#check Pack.palette_split
#print axioms Pack.palette_split
-- Unique.lean
#print Pack.DistinctEdges
#print Pack.Bright
#check Pack.both_ends
#print axioms Pack.both_ends
#check Pack.sharp_sub
#print axioms Pack.sharp_sub
#check Pack.unique_on
#print axioms Pack.unique_on
#check Pack.waste_zero
#print axioms Pack.waste_zero
#check Pack.waste_one
#print axioms Pack.waste_one
#check Pack.gap_mono
#print axioms Pack.gap_mono
#check Pack.large_complete
#print axioms Pack.large_complete
#check Pack.loss_gap
#print axioms Pack.loss_gap
-- Upper.lean
#check Pack.clique_base
#print axioms Pack.clique_base
#check Pack.clique_link
#print axioms Pack.clique_link
#check Pack.core_bound
#print axioms Pack.core_bound
#check Pack.all_cliques_upper
#print axioms Pack.all_cliques_upper
#check Pack.holes_core
#print axioms Pack.holes_core
#check Pack.clique_equality
#print axioms Pack.clique_equality
#print Pack.single_clique
#print Pack.link_light
#print Pack.row_trade
#print Pack.reduce_to_one
#print Pack.nonessential_bound
#print Pack.link_by_smaller
#print Pack.exact_transfer
#print Pack.original_zone
#print Pack.four_zone
#print Pack.family_iff
#print Pack.sharp_cliques
#print Pack.unrestricted_cliques
#print Pack.attained_cliques
#print Pack.extremal_shape
#print Pack.one_equality
#print Pack.Reading.edge_list

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Pack).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
