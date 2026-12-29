import Fault

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {S Y J T : Finset V}
  {a b d : ℕ} {D : V → Finset V}

theorem cap_meets {X M : Finset V} {t : ℕ}
    (small : ∀ v ∈ M, (D v ∩ X).card ≤ t) : (M.biUnion D ∩ X).card ≤ M.card*t := by
  have sub : M.biUnion D ∩ X ⊆ M.biUnion (fun v => D v ∩ X) := by
    intro y hy
    obtain ⟨h,k⟩ := mem_inter.mp hy
    obtain ⟨v,vm,yv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨v,vm,mem_inter.mpr ⟨yv,k⟩⟩
  have tot := sum_le_sum (s := M) small
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at tot
  exact (card_le_card sub).trans (card_biUnion_le.trans tot)

theorem find_pair {x : V} (ys : Y ⊆ S) (ysub : Y ⊆ D x)
    (yl : b ≤ Y.card+16*a) (db : S.card ≤ d*b)
    (ds : ∀ v ∈ S, D v ⊆ S ∧ (D v).card ≤ b) (xs : x ∈ S)
    (diag : ∀ v ∈ S, v ∈ D v)
    (big : 100*((d+2)*(d+2))*a < b) :
    (∃ y ∈ Y, (D x ∪ D y).card+16*a ≤ 2*b) ∨
    (∃ y ∈ Y, ∃ z ∈ Y, z ∉ D y ∧ (D y ∪ D z).card+16*a ≤ 2*b) := by
  by_contra no
  push_neg at no
  obtain ⟨no1,no2⟩ := no
  have ybig (y : V) (hy : y ∈ Y) :
      b ≤ (D y).card+16*a ∧ (D y ∩ Y).card ≤ 16*a := by
    have inc := card_le_card (inter_subset_inter (Subset.refl (D y)) ysub)
    rw [inter_comm (D y) (D x)] at inc
    have := card_union_add_card_inter (D x) (D y)
    have := no1 y hy
    have := (ds x xs).2
    have := (ds y (ys hy)).2
    omega
  have cost : (d+1)*((d+1)*(16*a)) < b := by
    apply lt_of_le_of_lt _ big
    apply Nat.le_of_sub_eq_zero
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ 16]
    have := Nat.mul_le_mul (show 16 ≤ 100 by decide)
      (Nat.mul_le_mul (Nat.le_succ (d+1)) (Nat.le_succ (d+1)))
    exact Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right _ this)
  have yl' : d*(16*a) < Y.card := by
    have l := Nat.le_mul_of_pos_left ((d+1)*(16*a)) (show 0 < d+1 by omega)
    rw [Nat.succ_mul d (16*a)] at l
    rw [Nat.succ_mul d (16*a)] at cost
    omega
  have build (i : ℕ) (hi : i ≤ d+1) :
      ∃ M ⊆ Y, M.card = i ∧ i*b ≤ (M.biUnion D).card + i*((d+1)*(16*a)) := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
    | succ i ih =>
      obtain ⟨M,my,mc,ml⟩ := ih (by omega)
      have md := Nat.mul_le_mul_right (16*a) (show M.card ≤ d by omega)
      have mx := cap_meets (D := D) (M := M) (X := Y)
        (fun v hv => (ybig v (my hv)).2)
      obtain ⟨z,hz,zout⟩ := exists_mem_not_mem_of_card_lt_card (mx.trans_lt (md.trans_lt yl'))
      have avoid (v : V) (hv : v ∈ M) : z ∉ D v :=
        fun g => zout (mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,hv,g⟩,hz⟩)
      have nm : z ∉ M := fun h => avoid z h (diag z (ys hz))
      have few (v : V) (hv : v ∈ M) : (D v ∩ D z).card ≤ 16*a := by
        have := no2 v (my hv) z hz (avoid v hv)
        have := card_union_add_card_inter (D v) (D z)
        have := (ds v (ys (my hv))).2
        have := (ds z (ys hz)).2
        omega
      have new := (cap_meets few).trans md
      have eq := card_union_add_card_inter (M.biUnion D) (D z)
      have := (ybig z hz).1
      refine ⟨insert z M,insert_subset hz my,by rw [card_insert_of_not_mem nm,mc],?_⟩
      rw [biUnion_insert,union_comm (D z),Nat.succ_mul i b,Nat.succ_mul i ((d+1)*(16*a)),
        Nat.succ_mul d (16*a)]
      rw [Nat.succ_mul d (16*a)] at ml
      omega
  obtain ⟨M,my,_,ml⟩ := build _ le_rfl
  have sub : M.biUnion D ⊆ S := by
    intro v hv
    obtain ⟨z,hz,k⟩ := mem_biUnion.mp hv
    exact (ds z (ys (my hz))).1 k
  have := card_le_card sub
  rw [Nat.succ_mul d b] at ml
  omega

/-- Two pairs paying for the four vertices cannot lie in the exceptional triple. -/
theorem no_fault {u v p q : V} (uj : u ∈ J) (vj : v ∈ J) (pj : p ∈ J) (qj : q ∈ J)
    (four : ({u,v,p,q} : Finset V).card = 4)
    (uv : (D u ∪ D v).card ≤ b+3*a) (pq : (D p ∪ D q).card+16*a ≤ 2*b)
    (big : 100*a < b) (pos : 0 < a) : ¬Fault J D b a := by
  rintro ⟨T,tj,tc,large,small,_⟩
  have together (x y : V) (xj : x ∈ J) (yj : y ∈ J) (xy : x ≠ y)
      (hi : 2*a < (D x ∩ D y).card) : x ∈ T := by
    by_contra h
    exact (not_lt_of_ge (small x (mem_sdiff.mpr ⟨xj,h⟩) y yj xy)) hi
  have i : 2*a < (D u ∩ D v).card := by
    have := large u uj
    have := large v vj
    have := card_union_add_card_inter (D u) (D v)
    omega
  have j : 2*a < (D p ∩ D q).card := by
    have := large p pj
    have := large q qj
    have := card_union_add_card_inter (D p) (D q)
    omega
  have uvn : u ≠ v := by
    rintro rfl
    rw [insert_idem] at four
    have := card_insert_le u {p,q}
    have := card_insert_le p {q}
    simp only [card_singleton] at *
    omega
  have pqn : p ≠ q := by
    rintro rfl
    simp only [insert_eq_of_mem (mem_singleton_self p)] at four
    have := card_insert_le u {v,p}
    have := card_insert_le v {p}
    simp only [card_singleton] at *
    omega
  have sub : ({u,v,p,q} : Finset V) ⊆ T := insert_subset (together u v uj vj uvn i)
    (insert_subset (together v u vj uj uvn.symm (by rwa [inter_comm]))
      (insert_subset (together p q pj qj pqn j)
        (singleton_subset_iff.mpr (together q p qj pj pqn.symm (by rwa [inter_comm])))))
  have := card_le_card sub
  omega

end Pack.Blocks
