import Pack.Mixed
import Mathlib.Algebra.BigOperators.Fin

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {d r t : ℕ}

/-- Reserve the current seed while growing the tail. The returned support
    occupies exactly the sum of the prescribed orders. -/
private theorem sum_reserve {m : ℕ} {H : Finset V}
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (tiles : Tiles (Bright G) (d+2) m H) :
    H ⊆ S → ∀ B ⊆ S, Disjoint H B →
    ∀ (a : Fin m → ℕ) (P : Fin m → ℕ → Finset ℕ),
    (∀ i, Fits d r (a i) (P i)) →
    (d-1)*(t+r) + (B.card + (∑ i, a i)) < S.card →
    ∃ T ⊆ S, Disjoint T B ∧ T.card = (∑ i, a i) ∧ Mixed G T a P := by
  induction tiles with
  | nil =>
    intro _ _ _ _ _ _ _ _
    exact ⟨∅,empty_subset _,disjoint_empty_left _,by simp,
      Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @add k H J _ sz br di ih =>
    intro sub B bs avoid a P fit room
    have js : J ⊆ S := subset_union_left.trans sub
    have hs : H ⊆ S := subset_union_right.trans sub
    have jb : Disjoint J B := Disjoint.mono_left subset_union_left avoid
    have hb : Disjoint H B := Disjoint.mono_left subset_union_right avoid
    have hj : Disjoint H (J ∪ B) := disjoint_union_right.mpr ⟨di.symm,hb⟩
    rw [Fin.sum_univ_succ] at room
    have tail : (d-1)*(t+r) + ((J ∪ B).card + (∑ i : Fin k, a i.succ)) < S.card := by
      have := card_union_le J B
      have := (fit 0).1
      omega
    obtain ⟨T,ts,dis,bound,f,ok,sep⟩ := ih hs (J ∪ B) (union_subset js bs) hj
      (fun i => a i.succ) (fun i => P i.succ) (fun i => fit i.succ) tail
    obtain ⟨tj,tb⟩ := disjoint_union_right.mp dis
    have head : Fits d (a 0) (a 0) (P 0) := ⟨(fit 0).1,le_rfl,(fit 0).2.2⟩
    have front : (d-1)*(t+a 0) + ((T ∪ B).card + a 0) < S.card := by
      have := card_union_le T B
      have := Nat.mul_le_mul_left (d-1) (Nat.add_le_add_left (fit 0).2.1 t)
      omega
    obtain ⟨U,us,apart,_,len,copy⟩ := grow_one G head loss (union_subset ts bs)
      js (disjoint_union_right.mpr ⟨tj.symm,jb⟩) sz br front
    obtain ⟨ut,ub⟩ := disjoint_union_right.mp apart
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
    exact sep _ _ (fun e => ne (congrArg Fin.succ e))

variable {m : ℕ} {a : Fin m → ℕ} {P : Fin m → ℕ → Finset ℕ}

theorem sum_grow (fit : ∀ i, Fits d r (a i) (P i))
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (space : (d-1)*(t+r) + (∑ i, a i) < S.card)
    (cl : HasTiles (Bright G) (d+2) S m) : Mixed G S a P := by
  obtain ⟨H,sub,h⟩ := cl
  obtain ⟨T,ts,_,_,f,ok,sep⟩ := sum_reserve G loss h sub ∅ (empty_subset _)
    (disjoint_empty_right _) a P fit (by simpa using space)
  exact ⟨f,fun i => ⟨(ok i).1.trans ts,(ok i).2⟩,sep⟩

theorem weight_space {k w n : ℕ} {a : Fin (k+1) → ℕ}
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w) (hd : 2 ≤ d)
    (space : (d-1)*(t+w)+w*(k+1)<n) : (d-1)*(t+r)+(∑ i,a i)<n := by
  have id : (d+k)*w = (d-1)*w + w*(k+1) := by
    rw [show d+k = (d-1)+(k+1) by omega,Nat.add_mul,Nat.mul_comm (k+1)]
  rw [Nat.mul_add,add_assoc]
  rw [Nat.mul_add,add_assoc] at space
  rw [id] at budget
  exact (Nat.add_le_add_left budget _).trans_lt space

theorem weight_budget {k : ℕ} {a : Fin (k+1) → ℕ}
    (upper : ∀ i, a i ≤ r) (hd : 2 ≤ d) :
    (d-1)*r + (∑ i,a i) ≤ (d+k)*r := by
  have h := sum_le_sum (s := univ) (fun i _ => upper i)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at h
  rw [show d+k = (d-1)+(k+1) by omega,Nat.add_mul]
  exact Nat.add_le_add_left h _

end Pack

