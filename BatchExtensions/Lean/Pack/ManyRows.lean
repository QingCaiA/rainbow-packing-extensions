import Pack.Incidence

namespace Pack
open Finset
open scoped Classical

/-- At least d-2 choices of an omitted row leave a common pool of more
    than r columns. The pools need not be disjoint. -/
theorem many_rows {V : Type*} [LinearOrder V] {J S : Finset V} {d b r : ℕ}
    (rows : V → Finset V) (inside : ∀ x ∈ J, rows x ⊆ S)
    (large : ∀ x ∈ J, S.card ≤ (rows x).card + b) (hd : 3 ≤ d) (sz : J.card = d+2)
    (room : (2*d-1)*b+2*(d+2)*r < 2*S.card) :
    ∃ A ⊆ J, A.card = d-2 ∧ ∀ x ∈ A, ∃ Y ⊆ S, r < Y.card ∧
      ∀ z ∈ J, z ≠ x → Y ⊆ rows z := by
  let pool (x : V) := S.filter fun y => ∀ z ∈ J, z ≠ x → y ∈ rows z
  let Z := J.filter fun x => r < (pool x).card
  have zj : Z ⊆ J := filter_subset _ _
  suffices enough : d-2 ≤ Z.card by
    obtain ⟨A,sub,len⟩ := exists_subset_card_eq enough
    refine ⟨A,sub.trans zj,len,fun x hx => ⟨pool x,filter_subset _ _,
      (mem_filter.mp (sub hx)).2,?_⟩⟩
    exact fun z hz ne _ hy => (mem_filter.mp hy).2 z hz ne
  by_contra! few
  obtain ⟨u,uj,uz⟩ := exists_mem_not_mem_of_card_lt_card (show Z.card < J.card by omega)
  let E := (J \ Z).biUnion pool
  have cover : E.card ≤ (d+2)*r := by
    have small (x : V) (hx : x ∈ J \ Z) : (pool x).card ≤ r := by
      obtain ⟨xj,xz⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun many => xz (mem_filter.mpr ⟨xj,many⟩)
    have total := sum_le_sum (s := J \ Z) small
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at total
    exact card_biUnion_le.trans (total.trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans sz.le)))
  let miss (x : V) := S \ rows x
  let bad (A : Finset V) (y : V) := A.filter fun x => y ∈ miss x
  have col (y : V) (hy : y ∈ S \ E) : 2 ≤ (bad J y).card + (bad Z y).card := by
    obtain ⟨ys,ye⟩ := mem_sdiff.mp hy
    have good (x : V) (xj : x ∈ J) (unique : ∀ z ∈ bad J y, z = x) : x ∈ Z := by
      by_contra xz
      refine ye (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨xj,xz⟩,mem_filter.mpr ⟨ys,?_⟩⟩)
      intro z zj ne
      by_contra out
      exact ne (unique z (mem_filter.mpr ⟨zj,mem_sdiff.mpr ⟨ys,out⟩⟩))
    by_contra! less
    have one : (bad J y).card = 1 := by
      by_contra ne
      have empty := card_eq_zero.mp (show (bad J y).card = 0 by omega)
      exact uz (good u uj (by simp [empty]))
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have xmiss : x ∈ bad J y := hx.symm ▸ mem_singleton_self x
    obtain ⟨xj,m⟩ := mem_filter.mp xmiss
    have xz := good x xj (by simp [hx])
    have pos := card_pos.mpr (show (bad Z y).Nonempty from ⟨x,mem_filter.mpr ⟨xz,m⟩⟩)
    omega
  have cost (A : Finset V) (aj : A ⊆ J) :
      (∑ y ∈ S \ E, (bad A y).card) ≤ A.card*b := by
    have row (x : V) (hx : x ∈ A) : (miss x).card ≤ b := by
      have := large x (aj hx)
      have eq : (miss x).card + (rows x).card = S.card :=
        card_sdiff_add_card_eq_card (inside x (aj hx))
      omega
    have total := sum_le_sum (s := A) row
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at total
    exact (count_columns A (S \ E) miss).trans total
  have both := sum_le_sum (s := S \ E) col
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at both
  have upper := both.trans (Nat.add_le_add (cost J (Subset.refl _)) (cost Z zj))
  rw [← Nat.add_mul] at upper
  have total := upper.trans (Nat.mul_le_mul_right b (show J.card+Z.card ≤ 2*d-1 by omega))
  have := le_card_sdiff E S
  rw [Nat.mul_assoc 2 (d+2)] at room
  omega

end Pack
