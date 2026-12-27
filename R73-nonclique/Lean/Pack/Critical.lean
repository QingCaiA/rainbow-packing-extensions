import Pack.Ordered

namespace Pack
open Finset
variable {d r s : ℕ} {L : ℕ → Finset ℕ}

/-- The two exceptional edges exist, are in different classes, and
account for all within-class edges in this partition. -/
theorem critical_coloring (hd : 2 ≤ d) (fit : Fits d r s L) :
    d+1 < s ∧ 0 ∈ L d ∧ 1 ∈ L (d+1) ∧
    ∃ f : ℕ → ℕ, (∀ i, i < s → f i < d) ∧ f d = 0 ∧ f (d+1) = 1 ∧
      ∀ i, i < s → ∀ j ∈ L i, (f i = f j ↔ (i=d ∧ j=0) ∨ (i=d+1 ∧ j=1)) := by
  have lo := fit.1
  refine ⟨by omega,?_,?_,?_⟩
  · rw [fit.2.2.1 d (by omega),mem_range]; omega
  · rw [fit.2.2.1 (d+1) (by omega),mem_range]; omega
  suffices aux : ∀ t, d+2 ≤ t → t ≤ s →
      ∃ f : ℕ → ℕ, (∀ i, i < t → f i < d) ∧ f d = 0 ∧ f (d+1) = 1 ∧
        ∀ i, i < t → ∀ j ∈ L i, (f i = f j ↔ (i=d ∧ j=0) ∨ (i=d+1 ∧ j=1)) from
    aux s lo le_rfl
  intro t ht
  induction t,ht using Nat.le_induction with
  | base =>
    intro _
    refine ⟨(fun i => if i < d then i else i-d),?_,?_,?_,?_⟩
    all_goals dsimp only
    · intro i hi
      split <;> omega
    · split <;> omega
    · split <;> omega
    intro i hi j hj
    have ji := before_end fit (hi.trans_le lo) hj
    split <;> split <;> omega
  | succ t ht ih =>
    intro ts
    obtain ⟨f,b,a,c,e⟩ := ih (by omega)
    have h : ((L t).image f).card < (range d).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le
        (((fit.2.2.2 t ht ts).2).trans_lt (by omega))
    obtain ⟨x,hx,out⟩ := exists_mem_not_mem_of_card_lt_card h
    let g := fun i => if i = t then x else f i
    have keep (i : ℕ) (hi : i < t) : g i = f i := if_neg hi.ne
    refine ⟨g,?_,(keep _ (by omega)).trans a,(keep _ (by omega)).trans c,?_⟩
    · intro i hi
      by_cases u : i=t
      · rw [u,show g t = x from if_pos rfl]
        exact mem_range.mp hx
      rw [keep i (by omega)]
      exact b i (by omega)
    intro i hi j hj
    have ji := before_end fit (hi.trans_le ts) hj
    rw [keep j (by omega)]
    by_cases u : i=t
    · subst i
      have miss : x ≠ f j := fun eq => out (mem_image.mpr ⟨j,hj,eq.symm⟩)
      rw [show g t = x from if_pos rfl]
      omega
    rw [keep i (by omega)]
    exact e i (by omega) j hj

private theorem same_class {A : Finset ℕ} (f : ℕ → ℕ)
    (big : d < A.card) (small : ∀ i ∈ A, f i < d) :
    ∃ i ∈ A, ∃ j ∈ A, j < i ∧ f i = f j := by
  by_contra! no
  have sub : A.image f ⊆ range d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (small i hi)
  have inj : Set.InjOn f ↑A := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact (no j hj i hi lt eq.symm).elim
    · exact e
    exact (no i hi j hj gt eq).elim
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  omega

/-- Every assignment of the vertices to d classes leaves at least
two distinct target edges lying inside classes. -/
theorem critical_obstruction (fit : Fits d r s L) (f : ℕ → ℕ)
    (small : ∀ i, i < s → f i < d) :
    ∃ i j p q : ℕ, i < s ∧ j ∈ L i ∧ p < s ∧ q ∈ L p ∧
      (i,j) ≠ (p,q) ∧ f i = f j ∧ f p = f q := by
  let A := range (d+2)
  have size : A.card = d+2 := card_range _
  have bound (i : ℕ) (hi : i ∈ A) := (mem_range.mp hi).trans_le fit.1
  obtain ⟨i,hi,j,_,ji,e⟩ :=
    same_class f (show d < A.card by omega) (fun i h => small i (bound i h))
  obtain ⟨p,hp,q,_,qp,u⟩ :=
    same_class f (show d < (A.erase i).card by rw [card_erase_of_mem hi]; omega)
      (fun a h => small a (bound a (mem_of_mem_erase h)))
  have pm := mem_of_mem_erase hp
  refine ⟨i,j,p,q,bound i hi,?_,bound p pm,?_,?_,e,u⟩
  · rw [fit.2.2.1 i (mem_range.mp hi),mem_range]; exact ji
  · rw [fit.2.2.1 p (mem_range.mp pm),mem_range]; exact qp
  exact fun eq => (mem_erase.mp hp).1 (congrArg Prod.fst eq).symm

theorem extension_nonclique (fit : Fits d r s L) (hs : d+2 < s) :
    ∃ j, j < d+2 ∧ j ∉ L (d+2) := by
  have h : (L (d+2)).card < (range (d+2)).card := by
    rw [card_range]
    exact (fit.2.2.2 (d+2) le_rfl hs).2.trans_lt (by omega)
  obtain ⟨j,inrange,out⟩ := exists_mem_not_mem_of_card_lt_card h
  exact ⟨j,mem_range.mp inrange,out⟩

end Pack
