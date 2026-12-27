import Pack.MainResult
import Pack.Instance

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}
  {d r k n : ℕ} {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

variable {L : ℕ → Finset ℕ} {h : ℕ}

theorem copies_iff :
    Mixed G S (fun _ : Fin (k+1) => r) (fun _ => L) ↔
      HasTiles (CopyOn G r L) r S (k+1) := by
  constructor
  · rintro ⟨f,rows,di⟩
    exact tiles_of_indexed f rows di
  rintro ⟨H,sub,t⟩
  obtain ⟨f,yes,dis⟩ := indexed_tiles t
  exact ⟨f,fun i => ⟨(yes i).1.trans sub,(yes i).2⟩,dis⟩

/-- The same non-induced graph in all slots. -/
theorem fixed_extremum (hd : 2 ≤ d) (fit : Fits d r r L) (hn : startN d r k ≤ n) :
    (∀ (F : Graph V) (D : Finset V), D.card = n →
      ¬HasTiles (CopyOn F r L) r D (k+1) → score F D ≤ boundR d k n) ∧
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬HasTiles (CopyOn F r L) r (range n) (k+1) ∧
      score F (range n) = boundR d k n) ∧
    (∀ (F : Graph V) (D : Finset V), D.card = n →
      ((¬HasTiles (CopyOn F r L) r D (k+1) ∧ score F D = boundR d k n) ↔
        BalancedHost F D d k)) := by
  have e := exact_mixed (V := V) (a := fun _ : Fin (k+1) => r) (P := fun _ => L)
    hd (fun _ => fit) (weight_budget (fun _ => le_refl r) hd) hn
  simpa only [copies_iff] using e

/-- A connected chain of arbitrary length, with all new vertices adjacent
to a fixed initial clique and their predecessor. -/
theorem chain_extremum (hd : 3 ≤ d) (hh : 1 ≤ h)
    (hn : startN d (d+2+h) k ≤ n) :
    d ∉ chain d (d+2) ∧ d+2 < d+2+h ∧
    (∀ (F : Graph V) (D : Finset V), D.card = n →
      ¬HasTiles (CopyOn F (d+2+h) (chain d)) (d+2+h) D (k+1) → score F D ≤ boundR d k n) ∧
    (∃ F : Graph ℕ, Complete F (range n) ∧
      ¬HasTiles (CopyOn F (d+2+h) (chain d)) (d+2+h) (range n) (k+1) ∧
      score F (range n) = boundR d k n) ∧
    (∀ (F : Graph V) (D : Finset V), D.card = n →
      ((¬HasTiles (CopyOn F (d+2+h) (chain d)) (d+2+h) D (k+1) ∧
        score F D = boundR d k n) ↔ BalancedHost F D d k)) :=
  ⟨(chain_nonclique d hh).2.2,by omega,
    fixed_extremum (by omega : 2 ≤ d) (chain_fits hd h) hn⟩

end Pack
