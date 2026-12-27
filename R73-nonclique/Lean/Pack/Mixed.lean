import Pack.Extend

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {d r t : ℕ}

/-- A prescribed indexed list of patterns, each rainbow independently. -/
def Mixed (S : Finset V) {m : ℕ} (a : Fin m → ℕ) (P : Fin m → ℕ → Finset ℕ) : Prop :=
  ∃ f : Fin m → Finset V,
    (∀ i, f i ⊆ S ∧ (f i).card = a i ∧ CopyOn G (a i) (P i) (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (f i) (f j)

variable {m : ℕ} {a : Fin m → ℕ} {P : Fin m → ℕ → Finset ℕ}

theorem mixed_seed (fit : ∀ i, Fits d r (a i) (P i)) (pack : Mixed G S a P) :
    HasTiles (Bright G) (d+2) S m := by
  obtain ⟨f,ok,sep⟩ := pack
  have seed (i : Fin m) := take_seed G (fit i) (ok i).2.2
  exact tiles_of_indexed (fun i => (seed i).choose)
    (fun i => ⟨(seed i).choose_spec.1.trans (ok i).1,(seed i).choose_spec.2⟩)
    (fun i j ne => Disjoint.mono (seed i).choose_spec.1 (seed j).choose_spec.1 (sep i j ne))

end Pack

