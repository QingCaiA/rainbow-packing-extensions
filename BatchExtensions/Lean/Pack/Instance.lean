import Pack.Ordered

namespace Pack
open Finset
variable {d h i : ℕ}

/-- A clique with a path continuing from its last vertex. The first
d-2 vertices are adjacent to every vertex on the path. -/
noncomputable def chain (d i : ℕ) : Finset ℕ :=
  if i < d+2 then range i else insert (i-1) (range (d-2))

theorem chain_edges (d i j : ℕ) :
    j ∈ chain d i ↔ j < i ∧ (i < d+2 ∨ j < d-2 ∨ j+1=i) := by
  unfold chain
  split <;> simp only [mem_range,mem_insert] <;> omega

theorem chain_tail (hd : 3 ≤ d) (hi : d+2 ≤ i) :
    (chain d i).card = d-1 ∧ i-1 ∈ chain d i ∧
    (∀ j, j < d-2 → j ∈ chain d i) := by
  refine ⟨?_,(chain_edges _ _ _).mpr (by omega),fun j _ => (chain_edges _ _ _).mpr (by omega)⟩
  have out : i-1 ∉ range (d-2) := by rw [mem_range]; omega
  rw [chain,if_neg (not_lt.mpr hi),card_insert_of_not_mem out,card_range]
  omega

theorem chain_fits (hd : 3 ≤ d) (h : ℕ) :
    Fits d (d+2+h) (d+2+h) (chain d) := by
  refine ⟨by omega,le_rfl,fun i hi => if_pos hi,fun i hi _ => ⟨?_,(chain_tail hd hi).1.le⟩⟩
  intro j hj
  exact mem_range.mpr ((chain_edges d i j).mp hj).1

theorem chain_nonclique (d : ℕ) (hh : 1 ≤ h) :
    d < d+2 ∧ d+2 < d+2+h ∧ d ∉ chain d (d+2) := by
  rw [chain_edges]
  omega

end Pack
