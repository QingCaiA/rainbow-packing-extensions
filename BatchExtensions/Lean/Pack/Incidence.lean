import Pack.Neighbor
import Mathlib.Data.Finset.Powerset

namespace Pack
open Finset
open scoped Classical

/-- Choose the rows after seeing their representatives. If each possible
    common intersection is small, delete their union from every row.
    Each column then has at least |J|+1-h misses. -/
theorem common_rows {V : Type*} [LinearOrder V] {J S : Finset V} {h b r : ℕ}
    (rows : V → Finset V) (inside : ∀ x ∈ J, rows x ⊆ S)
    (large : ∀ x ∈ J, S.card ≤ (rows x).card + b) (hh : 1 ≤ h) (hj : h ≤ J.card)
    (room : J.card*(b + J.card.choose h*r) < (J.card+1-h)*S.card) :
    ∃ A ⊆ J, A.card = h ∧ ∃ Y ⊆ S, r < Y.card ∧ ∀ x ∈ A, Y ⊆ rows x := by
  by_contra no
  let pool (A : Finset V) := S.filter fun y => ∀ x ∈ A, y ∈ rows x
  let E := (J.powersetCard h).biUnion pool
  have small (A : Finset V) (ha : A ∈ J.powersetCard h) : (pool A).card ≤ r := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    by_contra! many
    exact no ⟨A,sub,sz,pool A,filter_subset _ _,many,
      fun x hx _ hy => (mem_filter.mp hy).2 x hx⟩
  have cover : E.card ≤ J.card.choose h*r := by
    have total := sum_le_sum (s := J.powersetCard h) small
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard] at total
    exact card_biUnion_le.trans total
  let miss (x : V) := (S \ rows x) ∪ E
  have row (x : V) (hx : x ∈ J) : (miss x).card ≤ b + J.card.choose h*r := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ cover)
    have := card_sdiff_add_card_eq_card (inside x hx)
    have := large x hx
    omega
  have col (y : V) (hy : y ∈ S) :
      J.card+1-h ≤ (J.filter fun x => y ∈ miss x).card := by
    let F := J.filter fun x => y ∈ miss x
    by_contra! few
    have hf : F ⊆ J := filter_subset _ _
    have many : h ≤ (J \ F).card := by
      rw [card_sdiff hf]
      have := Nat.sub_add_cancel (hj.trans (Nat.le_succ J.card))
      change F.card < J.card+1-h at few
      omega
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq many
    have avoid (x : V) (hx : x ∈ A) : y ∉ miss x := by
      obtain ⟨xj,xf⟩ := mem_sdiff.mp (sub hx)
      exact fun m => xf (mem_filter.mpr ⟨xj,m⟩)
    have ye : y ∈ E := by
      refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩,
        mem_filter.mpr ⟨hy,?_⟩⟩
      intro x hx
      by_contra bad
      exact avoid x hx (mem_union_left _ (mem_sdiff.mpr ⟨hy,bad⟩))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    exact avoid x hx (mem_union_right _ ye)
  have bound := (sum_le_sum (s := S) col).trans
    ((count_columns J S miss).trans (sum_le_sum (s := J) row))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  rw [Nat.mul_comm S.card] at bound
  exact (not_lt_of_ge bound) room

end Pack
