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
-- Boost.lean
#print Pack.gain
#print Pack.floorN
#print Pack.startN
#check Pack.boundR_nonneg
#print axioms Pack.boundR_nonneg
#check Pack.boundR_step
#print axioms Pack.boundR_step
#check Pack.floor_properties
#print axioms Pack.floor_properties
#check Pack.start_properties
#print axioms Pack.start_properties
-- Boundary.lean
#check Pack.strict_deficit
#print axioms Pack.strict_deficit
#check Pack.small_order
#print axioms Pack.small_order
-- Bridge.lean
#check Pack.above_floor
#print axioms Pack.above_floor
#check Pack.mixed_mono
#print axioms Pack.mixed_mono
#check Pack.mixed_transfer
#print axioms Pack.mixed_transfer
#check Pack.threshold_iff
#print axioms Pack.threshold_iff
#check Pack.near_iff
#print axioms Pack.near_iff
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
-- Converse.lean
#check Pack.shape_free
#print axioms Pack.shape_free
#check Pack.shape_partition
#print axioms Pack.shape_partition
#check Pack.shape_same_part
#print axioms Pack.shape_same_part
#check Pack.shape_fresh
#print axioms Pack.shape_fresh
#check Pack.shape_waste
#print axioms Pack.shape_waste
#check Pack.shape_degree
#print axioms Pack.shape_degree
#check Pack.shape_score
#print axioms Pack.shape_score
#check Pack.no_cliques_of_free_core
#print axioms Pack.no_cliques_of_free_core
#check Pack.shape_sufficient
#print axioms Pack.shape_sufficient
-- Critical.lean
#check Pack.critical_coloring
#print axioms Pack.critical_coloring
#check Pack.critical_obstruction
#print axioms Pack.critical_obstruction
#check Pack.extension_nonclique
#print axioms Pack.extension_nonclique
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
-- EdgeTable.lean
#print Pack.Reading.rename
#check Pack.Reading.rename_inj
#print axioms Pack.Reading.rename_inj
#print Pack.Reading.table
#check Pack.Reading.table_counts
#print axioms Pack.Reading.table_counts
#check Pack.Reading.mixed_maps
#print axioms Pack.Reading.mixed_maps
#check Pack.Reading.mixed_edge_list
#print axioms Pack.Reading.mixed_edge_list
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
-- Extend.lean
#check Pack.take_seed
#print axioms Pack.take_seed
#check Pack.seed_map
#print axioms Pack.seed_map
#check Pack.extend_map
#print axioms Pack.extend_map
#check Pack.grow_one
#print axioms Pack.grow_one
-- Fixed.lean
#check Pack.copies_iff
#print axioms Pack.copies_iff
#check Pack.fixed_extremum
#print axioms Pack.fixed_extremum
#check Pack.chain_extremum
#print axioms Pack.chain_extremum
-- Holes.lean
#check Pack.total_pairs
#print axioms Pack.total_pairs
#check Pack.no_holes
#print axioms Pack.no_holes
#check Pack.holes_erase
#print axioms Pack.holes_erase
#check Pack.holes_triple
#print axioms Pack.holes_triple
-- Instance.lean
#print Pack.chain
#check Pack.chain_edges
#print axioms Pack.chain_edges
#check Pack.chain_tail
#print axioms Pack.chain_tail
#check Pack.chain_fits
#print axioms Pack.chain_fits
#check Pack.chain_nonclique
#print axioms Pack.chain_nonclique
-- Lift.lean
#print Pack.LocalTile
#print Pack.newCode
#print Pack.joinCore
#check Pack.join_score
#print axioms Pack.join_score
#check Pack.join_avoid
#print axioms Pack.join_avoid
-- MainResult.lean
#print Pack.BalancedHost
#check Pack.score_identity
#print axioms Pack.score_identity
#check Pack.mixed_upper
#print axioms Pack.mixed_upper
#check Pack.force_mixed
#print axioms Pack.force_mixed
#check Pack.mixed_model
#print axioms Pack.mixed_model
#check Pack.balanced_necessary
#print axioms Pack.balanced_necessary
#check Pack.mixed_equality
#print axioms Pack.mixed_equality
#check Pack.exact_mixed
#print axioms Pack.exact_mixed
-- Master.lean
#check Pack.link_by_smaller
#print axioms Pack.link_by_smaller
#check Pack.exact_transfer
#print axioms Pack.exact_transfer
-- Mixed.lean
#print Pack.Mixed
#check Pack.mixed_seed
#print axioms Pack.mixed_seed
-- Neighbor.lean
#check Pack.fresh_neighbor
#print axioms Pack.fresh_neighbor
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
-- Ordered.lean
#print Pack.Fits
#print Pack.Realizes
#print Pack.CopyOn
#check Pack.before_end
#print axioms Pack.before_end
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
-- Peeling.lean
#check Pack.trivial_score
#print axioms Pack.trivial_score
#check Pack.surplus_transfer
#print axioms Pack.surplus_transfer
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
-- SumGrow.lean
#check Pack.sum_grow
#print axioms Pack.sum_grow
#check Pack.weight_space
#print axioms Pack.weight_space
#check Pack.weight_budget
#print axioms Pack.weight_budget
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
#print Pack.exact_mixed
#print Pack.fixed_extremum
#print Pack.chain_extremum
#print Pack.Reading.mixed_edge_list
#print Pack.mixed_equality
#print Pack.mixed_model
#print Pack.force_mixed
#print Pack.mixed_upper
#print Pack.threshold_iff
#print Pack.near_iff
#print Pack.mixed_transfer
#print Pack.surplus_transfer
#print Pack.sum_grow
#print Pack.mixed_seed
#print Pack.grow_one
#print Pack.take_seed
#print Pack.fresh_neighbor
#print Pack.weight_space
#print Pack.weight_budget
#print Pack.floor_properties
#print Pack.start_properties
#print Pack.shape_sufficient
#print Pack.balanced_necessary
#print Pack.critical_coloring
#print Pack.critical_obstruction
#print Pack.extension_nonclique
#print Pack.chain_edges
#print Pack.chain_fits
#print Pack.chain_nonclique
#print Pack.strict_deficit
#print Pack.small_order
#print Pack.all_cliques_upper
#print Pack.clique_equality
#print Pack.single_clique
#print Pack.reduce_to_one
#print Pack.one_equality

run_cmd do
  let named : Array Name := #[
    `Pack.tur_step,
    `Pack.tur_eval,
    `Pack.tur_window,
    `Pack.forcing_arith,
    `Pack.eq_loss,
    `Pack.step_product,
    `Pack.distinct,
    `Pack.mem_colors,
    `Pack.boundR_nonneg,
    `Pack.boundR_step,
    `Pack.floor_properties,
    `Pack.start_properties,
    `Pack.strict_deficit,
    `Pack.small_order,
    `Pack.above_floor,
    `Pack.mixed_mono,
    `Pack.mixed_transfer,
    `Pack.threshold_iff,
    `Pack.near_iff,
    `Pack.self_part,
    `Pack.part_swap,
    `Pack.proper_insert,
    `Pack.greedy,
    `Pack.budget_part,
    `Pack.spare_two,
    `Pack.unique_of_empty_root,
    `Pack.shape_free,
    `Pack.shape_partition,
    `Pack.shape_same_part,
    `Pack.shape_fresh,
    `Pack.shape_waste,
    `Pack.shape_degree,
    `Pack.shape_score,
    `Pack.no_cliques_of_free_core,
    `Pack.shape_sufficient,
    `Pack.critical_coloring,
    `Pack.critical_obstruction,
    `Pack.extension_nonclique,
    `Pack.single,
    `Pack.triangle_cost,
    `Pack.tur_exact,
    `Pack.family_iff,
    `Pack.unrestricted_cliques,
    `Pack.attained_cliques,
    `Pack.sharp_cliques,
    `Pack.original_zone,
    `Pack.four_zone,
    `Pack.Reading.rename_inj,
    `Pack.Reading.table_counts,
    `Pack.Reading.mixed_maps,
    `Pack.Reading.mixed_edge_list,
    `Pack.model_complete,
    `Pack.model_free,
    `Pack.model_avoids,
    `Pack.model_lower,
    `Pack.take_seed,
    `Pack.seed_map,
    `Pack.extend_map,
    `Pack.grow_one,
    `Pack.copies_iff,
    `Pack.fixed_extremum,
    `Pack.chain_extremum,
    `Pack.total_pairs,
    `Pack.no_holes,
    `Pack.holes_erase,
    `Pack.holes_triple,
    `Pack.chain_edges,
    `Pack.chain_tail,
    `Pack.chain_fits,
    `Pack.chain_nonclique,
    `Pack.join_score,
    `Pack.join_avoid,
    `Pack.score_identity,
    `Pack.mixed_upper,
    `Pack.force_mixed,
    `Pack.mixed_model,
    `Pack.balanced_necessary,
    `Pack.mixed_equality,
    `Pack.exact_mixed,
    `Pack.link_by_smaller,
    `Pack.exact_transfer,
    `Pack.mixed_seed,
    `Pack.fresh_neighbor,
    `Pack.abundant,
    `Pack.count_columns,
    `Pack.no_large,
    `Pack.empty_root,
    `Pack.free_sub,
    `Pack.pairs_twice,
    `Pack.single_clique,
    `Pack.before_end,
    `Pack.trim,
    `Pack.agree,
    `Pack.overlap_step,
    `Pack.one_equality,
    `Pack.peel,
    `Pack.row_trade,
    `Pack.trivial_score,
    `Pack.surplus_transfer,
    `Pack.local_loss,
    `Pack.outer_loss,
    `Pack.bright_extend,
    `Pack.bright_pair,
    `Pack.triangle_light,
    `Pack.link_light,
    `Pack.enough_down,
    `Pack.enough_room,
    `Pack.enough_original,
    `Pack.enough_four,
    `Pack.tur_round,
    `Pack.barrier_lt,
    `Pack.Reading.edge_list,
    `Pack.nonessential_bound,
    `Pack.reduce_to_one,
    `Pack.waste_item,
    `Pack.root_end,
    `Pack.roots_le,
    `Pack.gap_sum,
    `Pack.sat_sum,
    `Pack.loss_total,
    `Pack.floor_sum,
    `Pack.fresh_mem,
    `Pack.star_select,
    `Pack.star_pair,
    `Pack.score_erase,
    `Pack.erase_cost,
    `Pack.pack_size,
    `Pack.pack_sub,
    `Pack.enlarge,
    `Pack.enough_classes,
    `Pack.outer_unique,
    `Pack.extremal_shape,
    `Pack.sum_grow,
    `Pack.weight_space,
    `Pack.weight_budget,
    `Pack.tiles_card,
    `Pack.indexed_tiles,
    `Pack.tiles_of_indexed,
    `Pack.uncovered_free,
    `Pack.palette_split,
    `Pack.both_ends,
    `Pack.sharp_sub,
    `Pack.unique_on,
    `Pack.waste_zero,
    `Pack.waste_one,
    `Pack.gap_mono,
    `Pack.large_complete,
    `Pack.loss_gap,
    `Pack.clique_base,
    `Pack.clique_link,
    `Pack.core_bound,
    `Pack.all_cliques_upper,
    `Pack.holes_core,
    `Pack.clique_equality]
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  let mut extra := 0
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Pack).isPrefixOf moduleName then
      for id in info.constNames do
        decls := decls.insert id
        unless (env.checked.get.find? id).isSome do throwError "Missing declaration {id}"
      -- Include e.g. proof projections of structures alongside source theorem commands.
      for ci in info.constants do
        if let .thmInfo th := ci then
          let id := th.name
          if !isPrivateName id && !named.contains id && (← findDeclarationRangesCore? id).isSome then
            let axs ← collectAxioms id
            logInfo m!"Supplemental public proof {id} : {th.type}, axioms {axs}"
            extra := extra + 1
  if decls.isEmpty then throwError "Empty library"
  for id in named do
    unless decls.contains id do throwError "Not a project declaration {id}"
    unless (env.find? id).any (fun ci => ci.isTheorem) do throwError "Not a theorem {id}"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS {named.size} named proofs, {extra} supplemental public proofs"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
