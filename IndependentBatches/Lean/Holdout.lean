import T4

namespace Pack.Blocks
open Finset

/-- Four possible neighbourhoods in the five-vertex clique. The definition also
permits subneighbourhoods and zero occurrences, so no positive multiplicity
hypothesis is needed to apply the theorem. -/
def PathRow (T : Finset ℕ) : Prop :=
  T ⊆ {2,3,4} ∨ T ⊆ {0,3,4} ∨ T ⊆ {0,1,4} ∨ T ⊆ {0,1,2}

def PathBatch (s : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  5 ≤ s ∧ (∀ i, i < 5 → L i = range i) ∧
    ∀ i, 5 ≤ i → i < s → PathRow (L i)

theorem path_plan {s r : ℕ} {L : ℕ → Finset ℕ} (sr : s ≤ r) (fit : PathBatch s L) :
    Plan true 3 r s L := by
  obtain ⟨lo,cl,each⟩ := fit
  refine ⟨lo,sr,cl,s,lo,le_rfl,?_,?_,?_,fun i h k => by omega⟩
  · intro i h k
    rcases each i h k with t|t|t|t <;> exact t.trans (by decide)
  · refine ⟨{2},by decide,by decide,{0,1},by decide,by decide,?_⟩
    intro i h k
    rcases each i h k with t|t|t|t
    · exact Or.inr (Or.inr (t.trans (by decide)))
    · exact Or.inl ⟨2,by decide,fun x => (by decide : 2 ∉ ({0,3,4} : Finset ℕ)) (t x)⟩
    · exact Or.inl ⟨2,by decide,fun x => (by decide : 2 ∉ ({0,1,4} : Finset ℕ)) (t x)⟩
    exact Or.inr (Or.inl (t.trans (by decide)))
  intro _
  refine ⟨{1,3},by decide,by decide,?_⟩
  intro i h k
  rcases each i h k with t|t|t|t
  · exact Or.inl ⟨1,by decide,fun x => (by decide : 1 ∉ ({2,3,4} : Finset ℕ)) (t x)⟩
  · exact Or.inl ⟨1,by decide,fun x => (by decide : 1 ∉ ({0,3,4} : Finset ℕ)) (t x)⟩
  · exact Or.inl ⟨3,by decide,fun x => (by decide : 3 ∉ ({0,1,4} : Finset ℕ)) (t x)⟩
  exact Or.inl ⟨3,by decide,fun x => (by decide : 3 ∉ ({0,1,2} : Finset ℕ)) (t x)⟩

theorem path_exact {V : Type*} [LinearOrder V] {n k : ℕ}
    {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}
    (fit : ∀ i, PathBatch (a i) (P i))
    (hn : threshold 3 (univ.sup a) k (∑ i,a i) ≤ n) :
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR 3 k n) ∧
    ∀ (F : Graph V) (D : Finset V), D.card = n →
      (¬Mixed F D a P → score F D ≤ boundR 3 k n) ∧
      ((¬Mixed F D a P ∧ score F D = boundR 3 k n) ↔ BalancedHost F D 3 k) ∧
      (boundR 3 k n < score F D + batchL 3 (univ.sup a) k (∑ i,a i) →
        (Mixed F D a P ↔ HasTiles (Bright F) 5 D (k+1))) :=
  exact_list (by decide) (fun i => relax (path_plan (le_sup (mem_univ i)) (fit i))) hn

end Pack.Blocks
