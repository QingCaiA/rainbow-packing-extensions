import Pack.BatchTheorem

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V] {d r k n : ℕ}
  {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

theorem actual_sizes (fit : ∀ i, Shared d (a i) (a i) (P i)) :
    (∀ i, Admissible false d (univ.sup a) (a i) (P i)) ∧
    univ.sup a ≤ (∑ i,a i) ∧ k+1 ≤ (∑ i,a i) := by
  refine ⟨fun i => shared_iff.mp ⟨(fit i).1,le_sup (mem_univ i),(fit i).2.2⟩,?_,?_⟩
  · exact Finset.sup_le (f := a) fun i hi => single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
  have h := sum_le_sum (s := univ) (fun i _ => show 1 ≤ a i from
    (show 1 ≤ d+2 by omega).trans (fit i).1)
  simpa using h

theorem actual_linear (hd : 2 ≤ d) (fit : ∀ i, Shared d (a i) (a i) (P i)) :
    batchN d (univ.sup a) k (∑ i,a i) ≤ batchFactor d * (∑ i,a i) :=
  batch_linear hd (actual_sizes fit).2.1 (actual_sizes fit).2.2

theorem exact_shared (hd : 2 ≤ d) (fit : ∀ i, Shared d (a i) (a i) (P i))
    (hn : batchN d (univ.sup a) k (∑ i,a i) ≤ n) :
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n) ∧
    ∀ (F : Graph V) (D : Finset V), D.card = n →
      (¬Mixed F D a P → score F D ≤ boundR d k n) ∧
      ((¬Mixed F D a P ∧ score F D = boundR d k n) ↔ BalancedHost F D d k) ∧
      (boundR d k n < score F D + batchL d (univ.sup a) k (∑ i,a i) →
        (Mixed F D a P ↔ HasTiles (Bright F) (d+2) D (k+1))) := by
  exact exact_batch hd (actual_sizes fit).1 hn

theorem extra_sizes (fit : ∀ i, Admissible true d (a i) (a i) (P i)) :
    (∀ i, Admissible true d (univ.sup a) (a i) (P i)) ∧
    univ.sup a ≤ (∑ i,a i) ∧ k+1 ≤ (∑ i,a i) := by
  refine ⟨fun i => ⟨(fit i).1,le_sup (mem_univ i),(fit i).2.2⟩,?_,?_⟩
  · exact Finset.sup_le (f := a) fun i hi => single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
  have h := sum_le_sum (s := univ) (fun i _ => show 1 ≤ a i from
    (show 1 ≤ d+2 by omega).trans (fit i).1)
  simpa using h

theorem omission_linear (hd : 2 ≤ d) (fit : ∀ i, Admissible true d (a i) (a i) (P i)) :
    extraN d (univ.sup a) k (∑ i,a i) ≤ extraFactor d * (∑ i,a i) :=
  extra_linear hd (extra_sizes fit).2.1 (extra_sizes fit).2.2

theorem exact_omission (hd : 2 ≤ d) (fit : ∀ i, Admissible true d (a i) (a i) (P i))
    (hn : extraN d (univ.sup a) k (∑ i,a i) ≤ n) :
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n) ∧
    ∀ (F : Graph V) (D : Finset V), D.card = n →
      (¬Mixed F D a P → score F D ≤ boundR d k n) ∧
      ((¬Mixed F D a P ∧ score F D = boundR d k n) ↔ BalancedHost F D d k) ∧
      (boundR d k n < score F D + batchL d (univ.sup a) k (∑ i,a i) →
        (Mixed F D a P ↔ HasTiles (Bright F) (d+2) D (k+1))) := by
  exact exact_batch hd (extra_sizes fit).1 hn

theorem shared_strict_forcing (G : Graph V) (S : Finset V)
    (hd : 2 ≤ d) (fit : ∀ i, Shared d (a i) (a i) (P i))
    (hn : batchN d (univ.sup a) k (∑ i,a i) ≤ S.card)
    (high : (S.card.choose 2:ℤ) + boundR d k S.card <
        ((edges G S).card:ℤ) + (colors G S).card) : Mixed G S a P := by
  by_contra no
  have := batch_upper G hd (actual_sizes fit).1 hn no
  have := score_identity G S
  omega

end Pack

namespace Pack.Reading
open Finset
variable {n d k r : ℕ} {C : Type*} [DecidableEq C]
  {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

/-- A literal, non-induced embedding into the supplied edge table, with
    arbitrary labels and no color comparison across different copies. -/
theorem shared_edge_list (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → C) (hd : 2 ≤ d)
    (fit : ∀ i, d+2 ≤ a i ∧ a i ≤ r ∧ (∀ x, x < d+2 → P i x = range x) ∧
      ∃ u, d+2 ≤ u ∧ u ≤ a i ∧ ∃ X ⊆ range (d+2),
        X.card = (if d = 2 then 2 else d+1) ∧
        (∀ x, d+2 ≤ x → x < u → P i x ⊆ X) ∧
        (∀ x, u ≤ x → x < a i → P i x ⊆ range x ∧ (P i x).card ≤ d-1))
    (hn : batchN d r k (∑ i,a i) ≤ n)
    (hc : 2*(n.choose 2:ℤ) - ((n-k).choose 2:ℤ) + tur d (n-k) + 1 <
      (E.card:ℤ)+(E.image label).card) :
    ∃ f : Fin (k+1) → ℕ → Fin n,
      (∀ i, (∀ x, x < a i → ∀ y, y < a i → f i x = f i y → x=y) ∧
        (∀ x, x < a i → ∀ y ∈ P i x, canonical (f i x) (f i y) ∈ E) ∧
        ∀ x, x < a i → ∀ y ∈ P i x, ∀ u, u < a i → ∀ v ∈ P i u,
          label (canonical (f i x) (f i y)) = label (canonical (f i u) (f i v)) →
          x=u ∧ y=v) ∧
      ∀ i j, i ≠ j → ∀ x, x < a i → ∀ y, y < a j → f i x ≠ f j y := by
  have sz : (univ : Finset (Fin n)).card = n := by simp
  apply mixed_maps E hE label
  by_contra no
  have ok : ∀ i, Admissible false d r (a i) (P i) :=
    fun i => shared_iff.mp (show Shared d r (a i) (P i) from fit i)
  have high := batch_upper (table E hE label) hd ok (by rwa [sz]) no
  obtain ⟨eq,ce⟩ := table_counts E hE label
  have tot := score_identity (table E hE label) univ
  rw [sz,eq,ce] at tot
  rw [sz] at high
  unfold boundR at high
  omega

end Pack.Reading
