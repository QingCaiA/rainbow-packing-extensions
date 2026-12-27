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
-- BatchBounds.lean
#print Pack.batchL
#print Pack.batchT
#print Pack.batchN
#check Pack.batch_gain
#print axioms Pack.batch_gain
#check Pack.batch_margin
#print axioms Pack.batch_margin
#check Pack.batch_floor
#print axioms Pack.batch_floor
#check Pack.batch_round
#print axioms Pack.batch_round
#check Pack.batch_missing
#print axioms Pack.batch_missing
#check Pack.batch_budget
#print axioms Pack.batch_budget
#check Pack.batch_start
#print axioms Pack.batch_start
#check Pack.batch_round_iff
#print axioms Pack.batch_round_iff
#print Pack.batchFactor
#check Pack.batch_cut_linear
#print axioms Pack.batch_cut_linear
#check Pack.batch_linear_bound
#print axioms Pack.batch_linear_bound
#check Pack.batch_linear
#print axioms Pack.batch_linear
-- BatchDefs.lean
#print Pack.width
#check Pack.width_limits
#print axioms Pack.width_limits
#print Pack.Shared
#check Pack.shared_order
#print axioms Pack.shared_order
-- BatchGrow.lean
#check Pack.batch_grow
#print axioms Pack.batch_grow
#check Pack.batch_seed
#print axioms Pack.batch_seed
-- BatchTheorem.lean
#print Pack.cutoff
#print Pack.beginAt
#check Pack.cut_valid
#print axioms Pack.cut_valid
#check Pack.start_valid
#print axioms Pack.start_valid
#check Pack.near_batch
#print axioms Pack.near_batch
#check Pack.batch_upper
#print axioms Pack.batch_upper
#check Pack.batch_equality
#print axioms Pack.batch_equality
#check Pack.batch_witness
#print axioms Pack.batch_witness
#check Pack.exact_batch
#print axioms Pack.exact_batch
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
-- Combine.lean
#check Pack.batch_rainbow
#print axioms Pack.batch_rainbow
#check Pack.grow_batch
#print axioms Pack.grow_batch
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
-- ExamplesBatch.lean
#check Pack.clique_of_copy
#print axioms Pack.clique_of_copy
#check Pack.fits_shared
#print axioms Pack.fits_shared
#print Pack.fullBatch
#check Pack.fullBatch_shared
#print axioms Pack.fullBatch_shared
#check Pack.fullBatch_not_ordered
#print axioms Pack.fullBatch_not_ordered
#check Pack.shared_strict
#print axioms Pack.shared_strict
#check Pack.tur_more_parts
#print axioms Pack.tur_more_parts
#check Pack.too_wide_large
#print axioms Pack.too_wide_large
-- Extend.lean
#check Pack.take_seed
#print axioms Pack.take_seed
#check Pack.seed_map
#print axioms Pack.seed_map
#check Pack.extend_map
#print axioms Pack.extend_map
#check Pack.grow_one
#print axioms Pack.grow_one
-- ExtraBounds.lean
#print Pack.extraT
#print Pack.extraN
#check Pack.extra_start
#print axioms Pack.extra_start
#check Pack.extra_floor
#print axioms Pack.extra_floor
#print Pack.extraFactor
#check Pack.extra_linear
#print axioms Pack.extra_linear
-- Finish.lean
#check Pack.ordered_step
#print axioms Pack.ordered_step
#check Pack.finish_tail
#print axioms Pack.finish_tail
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
-- Incidence.lean
#check Pack.common_rows
#print axioms Pack.common_rows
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
-- Layout.lean
#print Pack.Batch
#print Pack.Admissible
#print Pack.Capacity
#check Pack.shared_iff
#print axioms Pack.shared_iff
#check Pack.batch_sub
#print axioms Pack.batch_sub
#check Pack.choose_layout
#print axioms Pack.choose_layout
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
-- ManyRows.lean
#check Pack.many_rows
#print axioms Pack.many_rows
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
-- Relabel.lean
#check Pack.align_clique
#print axioms Pack.align_clique
#check Pack.extend_injective
#print axioms Pack.extend_injective
-- Representatives.lean
#print Pack.Lines
#check Pack.get_lines
#print axioms Pack.get_lines
#check Pack.spoke_eq
#print axioms Pack.spoke_eq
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
-- SharpOmit.lean
#print Pack.paletteModel
#check Pack.palette_model_colors
#print axioms Pack.palette_model_colors
#check Pack.palette_model_score
#print axioms Pack.palette_model_score
#print Pack.omissionFan
#check Pack.omission_edges
#print axioms Pack.omission_edges
#check Pack.omission_collision
#print axioms Pack.omission_collision
#check Pack.omission_free
#print axioms Pack.omission_free
#check Pack.too_many_omissions
#print axioms Pack.too_many_omissions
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
-- StatementBatch.lean
#check Pack.actual_sizes
#print axioms Pack.actual_sizes
#check Pack.actual_linear
#print axioms Pack.actual_linear
#check Pack.exact_shared
#print axioms Pack.exact_shared
#check Pack.extra_sizes
#print axioms Pack.extra_sizes
#check Pack.omission_linear
#print axioms Pack.omission_linear
#check Pack.exact_omission
#print axioms Pack.exact_omission
#check Pack.shared_strict_forcing
#print axioms Pack.shared_strict_forcing
#check Pack.Reading.shared_edge_list
#print axioms Pack.Reading.shared_edge_list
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
-- TooWide.lean
#check Pack.model_score_eq
#print axioms Pack.model_score_eq
#print Pack.almostFive
#check Pack.almostFive_edges
#print axioms Pack.almostFive_edges
#print Pack.splitModel
#check Pack.split_palette
#print axioms Pack.split_palette
#check Pack.split_score
#print axioms Pack.split_score
#check Pack.split_free
#print axioms Pack.split_free
#check Pack.too_wide_two
#print axioms Pack.too_wide_two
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
#print Pack.batch_gain
#print Pack.batch_margin
#print Pack.batch_floor
#print Pack.batch_round
#print Pack.batch_missing
#print Pack.batch_budget
#print Pack.batch_start
#print Pack.batch_round_iff
#print Pack.batch_cut_linear
#print Pack.batch_linear_bound
#print Pack.batch_linear
#print Pack.width_limits
#print Pack.shared_order
#print Pack.batch_grow
#print Pack.batch_seed
#print Pack.cut_valid
#print Pack.start_valid
#print Pack.near_batch
#print Pack.batch_upper
#print Pack.batch_equality
#print Pack.batch_witness
#print Pack.exact_batch
#print Pack.batch_rainbow
#print Pack.grow_batch
#print Pack.clique_of_copy
#print Pack.fits_shared
#print Pack.fullBatch_shared
#print Pack.fullBatch_not_ordered
#print Pack.shared_strict
#print Pack.tur_more_parts
#print Pack.too_wide_large
#print Pack.extra_start
#print Pack.extra_floor
#print Pack.extra_linear
#print Pack.ordered_step
#print Pack.finish_tail
#print Pack.common_rows
#print Pack.shared_iff
#print Pack.batch_sub
#print Pack.choose_layout
#print Pack.many_rows
#print Pack.align_clique
#print Pack.extend_injective
#print Pack.get_lines
#print Pack.spoke_eq
#print Pack.palette_model_colors
#print Pack.palette_model_score
#print Pack.omission_edges
#print Pack.omission_collision
#print Pack.omission_free
#print Pack.too_many_omissions
#print Pack.actual_sizes
#print Pack.actual_linear
#print Pack.exact_shared
#print Pack.extra_sizes
#print Pack.omission_linear
#print Pack.exact_omission
#print Pack.shared_strict_forcing
#print Pack.Reading.shared_edge_list
#print Pack.model_score_eq
#print Pack.almostFive_edges
#print Pack.split_palette
#print Pack.split_score
#print Pack.split_free
#print Pack.too_wide_two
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
    `Pack.batch_gain,
    `Pack.batch_margin,
    `Pack.batch_floor,
    `Pack.batch_round,
    `Pack.batch_missing,
    `Pack.batch_budget,
    `Pack.batch_start,
    `Pack.batch_round_iff,
    `Pack.batch_cut_linear,
    `Pack.batch_linear_bound,
    `Pack.batch_linear,
    `Pack.width_limits,
    `Pack.shared_order,
    `Pack.batch_grow,
    `Pack.batch_seed,
    `Pack.cut_valid,
    `Pack.start_valid,
    `Pack.near_batch,
    `Pack.batch_upper,
    `Pack.batch_equality,
    `Pack.batch_witness,
    `Pack.exact_batch,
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
    `Pack.batch_rainbow,
    `Pack.grow_batch,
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
    `Pack.clique_of_copy,
    `Pack.fits_shared,
    `Pack.fullBatch_shared,
    `Pack.fullBatch_not_ordered,
    `Pack.shared_strict,
    `Pack.tur_more_parts,
    `Pack.too_wide_large,
    `Pack.take_seed,
    `Pack.seed_map,
    `Pack.extend_map,
    `Pack.grow_one,
    `Pack.extra_start,
    `Pack.extra_floor,
    `Pack.extra_linear,
    `Pack.ordered_step,
    `Pack.finish_tail,
    `Pack.copies_iff,
    `Pack.fixed_extremum,
    `Pack.chain_extremum,
    `Pack.total_pairs,
    `Pack.no_holes,
    `Pack.holes_erase,
    `Pack.holes_triple,
    `Pack.common_rows,
    `Pack.chain_edges,
    `Pack.chain_tail,
    `Pack.chain_fits,
    `Pack.chain_nonclique,
    `Pack.shared_iff,
    `Pack.batch_sub,
    `Pack.choose_layout,
    `Pack.join_score,
    `Pack.join_avoid,
    `Pack.score_identity,
    `Pack.mixed_upper,
    `Pack.force_mixed,
    `Pack.mixed_model,
    `Pack.balanced_necessary,
    `Pack.mixed_equality,
    `Pack.exact_mixed,
    `Pack.many_rows,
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
    `Pack.align_clique,
    `Pack.extend_injective,
    `Pack.get_lines,
    `Pack.spoke_eq,
    `Pack.waste_item,
    `Pack.root_end,
    `Pack.roots_le,
    `Pack.gap_sum,
    `Pack.sat_sum,
    `Pack.loss_total,
    `Pack.floor_sum,
    `Pack.palette_model_colors,
    `Pack.palette_model_score,
    `Pack.omission_edges,
    `Pack.omission_collision,
    `Pack.omission_free,
    `Pack.too_many_omissions,
    `Pack.fresh_mem,
    `Pack.star_select,
    `Pack.star_pair,
    `Pack.score_erase,
    `Pack.erase_cost,
    `Pack.pack_size,
    `Pack.pack_sub,
    `Pack.enlarge,
    `Pack.actual_sizes,
    `Pack.actual_linear,
    `Pack.exact_shared,
    `Pack.extra_sizes,
    `Pack.omission_linear,
    `Pack.exact_omission,
    `Pack.shared_strict_forcing,
    `Pack.Reading.shared_edge_list,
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
    `Pack.model_score_eq,
    `Pack.almostFive_edges,
    `Pack.split_palette,
    `Pack.split_score,
    `Pack.split_free,
    `Pack.too_wide_two,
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
