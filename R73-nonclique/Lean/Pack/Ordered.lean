import Pack.Neighbor

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V}
  {d r s t : ℕ} {L : ℕ → Finset ℕ}

/-- The edge list uses the larger end first. Indices outside range s are ignored. -/
def Fits (d r s : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  d+2 ≤ s ∧ s ≤ r ∧ (∀ i, i < d+2 → L i = range i) ∧
  (∀ i, d+2 ≤ i → i < s → L i ⊆ range i ∧ (L i).card ≤ d-1)

/-- No test on the colours, or existence, of any other host edges. -/
def Realizes (s : ℕ) (L : ℕ → Finset ℕ) (f : ℕ → V) : Prop :=
  Set.InjOn f ↑(range s) ∧
  (∀ i, i < s → ∀ j ∈ L i, G.adj (f i) (f j)) ∧
  ∀ i, i < s → ∀ j ∈ L i, ∀ p, p < s → ∀ q ∈ L p,
    G.col (f i) (f j) = G.col (f p) (f q) → i=p ∧ j=q

def CopyOn (s : ℕ) (L : ℕ → Finset ℕ) (J : Finset V) : Prop :=
  ∃ f, (range s).image f = J ∧ Realizes G s L f

theorem before_end (fit : Fits d r s L) {i j : ℕ} (hi : i < s) (hj : j ∈ L i) :
    j < i := by
  by_cases a : i < d+2
  · rwa [fit.2.2.1 i a,mem_range] at hj
  exact mem_range.mp ((fit.2.2.2 i (by omega) hi).1 hj)

end Pack

