import T4

namespace Pack.Blocks
open Finset
variable {V : Type*} [LinearOrder V] (G : Graph V)
  {S : Finset V} {d r t z : ℕ}

/-- Every specified seed J i stays on the support of the first d+2 labels,
even when different slots ask for different target sizes and edge lists. -/
theorem assigned (hd : 2 ≤ d)
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (space : (d-1)*(t+r)+z < S.card) (room : Room d (t+r+z) r S.card)
    {m : ℕ} (J : Fin m → Finset V) (a : Fin m → ℕ) (P : Fin m → ℕ → Finset ℕ)
    (B : Finset V) (bs : B ⊆ S) (avail : B.card+(∑ i,a i) ≤ z)
    (base : ∀ i, J i ⊆ S ∧ Disjoint (J i) B ∧ (J i).card = d+2 ∧ Bright G (J i))
    (sep : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (fit : ∀ i, Plan true d r (a i) (P i)) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = (∑ i,a i) ∧
      ∃ f : Fin m → Finset V,
        (∀ i, f i ⊆ U ∧ (f i).card = a i ∧ WithRoot G (a i) (P i) (f i) (d+2) (J i)) ∧
        ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  induction m generalizing B with
  | zero =>
    exact ⟨∅,empty_subset _,disjoint_empty_left _,by simp,
      Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨js,jb,jc,br⟩ := base 0
    rw [Fin.sum_univ_succ] at avail
    have budget : (J 0 ∪ B).card + (∑ i : Fin m, a i.succ) ≤ z := by
      have := card_union_le (J 0) B
      have := (fit 0).1
      omega
    obtain ⟨T,ts,dis,bound,f,ok,apart⟩ := ih (fun i => J i.succ)
      (fun i => a i.succ) (fun i => P i.succ) (J 0 ∪ B) (union_subset js bs) budget
      (fun i => ⟨(base i.succ).1,disjoint_union_right.mpr
        ⟨sep _ _ (Fin.succ_ne_zero _),(base i.succ).2.1⟩,(base i.succ).2.2⟩)
      (fun i j ne => sep _ _ (fun e => ne (Fin.succ_injective _ e))) (fun i => fit i.succ)
    obtain ⟨tj,tb⟩ := disjoint_union_right.mp dis
    have front : (T ∪ B).card + a 0 ≤ z := by
      have := card_union_le T B
      omega
    obtain ⟨U,us,free,len,copy⟩ := prescribed G hd (fit 0) loss (union_subset ts bs)
      js (disjoint_union_right.mpr ⟨tj.symm,jb⟩) jc br front space room
    obtain ⟨ut,ub⟩ := disjoint_union_right.mp free
    refine ⟨U ∪ T,union_subset us ts,disjoint_union_left.mpr ⟨ub,tb⟩,?_,
      Fin.cases U f,?_,?_⟩
    · rw [Fin.sum_univ_succ,card_union_of_disjoint ut,len,bound]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact ⟨subset_union_left,len,copy⟩
      | succ i =>
        simp only [Fin.cases_succ]
        exact ⟨(ok i).1.trans subset_union_right,(ok i).2⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ]
    · exact (ne rfl).elim
    · exact Disjoint.mono_right (ok _).1 ut
    · exact Disjoint.mono_left (ok _).1 ut.symm
    exact apart _ _ (fun e => ne (congrArg Fin.succ e))

end Pack.Blocks
