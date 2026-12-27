import Pack.Ordered

namespace Pack
open Finset

noncomputable def width (d : ℕ) := if d = 2 then 2 else d+1

theorem width_limits (d : ℕ) : 1 ≤ width d ∧ width d ≤ d+2 := by
  unfold width
  split <;> omega

/-- The labels of the initial clique can be prescribed in any order.
    Between the clique and the tail the older neighbours lie in X. -/
def Shared (d r s : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  d+2 ≤ s ∧ s ≤ r ∧ (∀ i, i < d+2 → L i = range i) ∧
  ∃ u, d+2 ≤ u ∧ u ≤ s ∧ ∃ X ⊆ range (d+2), X.card = width d ∧
    (∀ i, d+2 ≤ i → i < u → L i ⊆ X) ∧
    (∀ i, u ≤ i → i < s → L i ⊆ range i ∧ (L i).card ≤ d-1)

theorem shared_order {d r s : ℕ} {L : ℕ → Finset ℕ} (fit : Shared d r s L) :
    ∀ i, i < s → L i ⊆ range i := by
  obtain ⟨_,_,cl,u,_,_,X,x,_,batch,tail⟩ := fit
  intro i hi
  by_cases a : i < d+2
  · exact le_of_eq (cl i a)
  by_cases b : i < u
  · exact ((batch i (by omega) b).trans x).trans (range_mono (by omega))
  exact (tail i (by omega) hi).1

end Pack
