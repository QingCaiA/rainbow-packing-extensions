import Pack.BatchDefs

namespace Pack
open Finset
open scoped Classical

/-- Match the distinguished labels to the selected rows, then match the
    two complements. The values outside the clique are irrelevant. -/
theorem align_clique {V : Type*} [LinearOrder V] {J A : Finset V} {X : Finset ℕ} {D : ℕ}
    (non : 0 < D) (sz : J.card = D) (sub : X ⊆ range D) (aj : A ⊆ J)
    (eq : X.card = A.card) :
    ∃ f : ℕ → V, Set.InjOn f ↑(range D) ∧ (∀ i < D, f i ∈ J) ∧ ∀ i ∈ X, f i ∈ A := by
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < J.card by omega)
  have rest : (range D \ X).card = (J \ A).card := by
    rw [card_sdiff sub,card_sdiff aj,card_range,eq,sz]
  let left : X ≃ A := (equivFinOfCardEq eq).trans (equivFinOfCardEq rfl).symm
  let right : (range D \ X : Finset ℕ) ≃ (J \ A : Finset V) :=
    (equivFinOfCardEq rest).trans (equivFinOfCardEq rfl).symm
  let f (i : ℕ) := if h : i ∈ X then (left ⟨i,h⟩).val
    else if k : i ∈ range D \ X then (right ⟨i,k⟩).val else v
  have l (i : ℕ) (h : i ∈ X) : f i = (left ⟨i,h⟩).val := dif_pos h
  have r (i : ℕ) (k : i ∈ range D \ X) : f i = (right ⟨i,k⟩).val := by
    unfold f
    rw [dif_neg (mem_sdiff.mp k).2,dif_pos k]
  have chosen (i : ℕ) (h : i ∈ X) : f i ∈ A := by
    rw [l i h]
    exact (left ⟨i,h⟩).property
  have other (i : ℕ) (k : i ∈ range D \ X) : f i ∈ J ∧ f i ∉ A := by
    rw [r i k]
    exact mem_sdiff.mp (right ⟨i,k⟩).property
  refine ⟨f,?_,?_,chosen⟩
  · intro i hi j hj e
    by_cases xi : i ∈ X
    · by_cases xj : j ∈ X
      · rw [l i xi,l j xj] at e
        exact congrArg Subtype.val (left.injective (Subtype.ext e))
      exact ((other j (mem_sdiff.mpr ⟨hj,xj⟩)).2 (e ▸ chosen i xi)).elim
    have bi := mem_sdiff.mpr ⟨show i ∈ range D from hi,xi⟩
    by_cases xj : j ∈ X
    · exact ((other i bi).2 (e.symm ▸ chosen j xj)).elim
    have bj := mem_sdiff.mpr ⟨show j ∈ range D from hj,xj⟩
    rw [r i bi,r j bj] at e
    exact congrArg Subtype.val (right.injective (Subtype.ext e))
  intro i hi
  by_cases xi : i ∈ X
  · exact aj (chosen i xi)
  exact (other i (mem_sdiff.mpr ⟨mem_range.mpr hi,xi⟩)).1

/-- Extend an injection without moving its initial segment. The pools
    may overlap, and only the number of previously occupied values matters. -/
theorem extend_injective {V : Type*} [LinearOrder V] {D u : ℕ} {f : ℕ → V}
    (Y : ℕ → Finset V) (lo : D ≤ u) (inj : Set.InjOn f ↑(range D))
    (large : ∀ i, D ≤ i → i < u → u ≤ (Y i).card) :
    ∃ g : ℕ → V, Set.InjOn g ↑(range u) ∧ (∀ i, i < D → g i = f i) ∧
      ∀ i, D ≤ i → i < u → g i ∈ Y i := by
  induction u,lo using Nat.le_induction with
  | base => exact ⟨f,inj,fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ u lo ih =>
    obtain ⟨g,hg,keep,ok⟩ := ih (fun i di iu =>
      (Nat.le_succ _).trans (large i di (Nat.lt_succ_of_lt iu)))
    have room : ((range u).image g).card < (Y u).card := by
      rw [card_image_of_injOn hg,card_range]
      exact large u lo (Nat.lt_succ_self u)
    obtain ⟨y,hy,free⟩ := exists_mem_not_mem_of_card_lt_card room
    let p (i : ℕ) := if i = u then y else g i
    have at_u : p u = y := if_pos rfl
    have same {i : ℕ} (hi : i < u) : p i = g i := if_neg hi.ne
    have outside {i : ℕ} (hi : i < u) : g i ≠ y :=
      fun e => free (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
    refine ⟨p,?_,fun i hi => (same (hi.trans_le lo)).trans (keep i hi),?_⟩
    · intro i hi j hj e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with a|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hj)) with b|rfl
      · rw [same a,same b] at e
        exact hg (mem_range.mpr a) (mem_range.mpr b) e
      · rw [same a,at_u] at e
        exact (outside a e).elim
      · rw [at_u,same b] at e
        exact (outside b e.symm).elim
      rfl
    intro i di hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [same a]
      exact ok i di a
    rw [at_u]
    exact hy

end Pack
