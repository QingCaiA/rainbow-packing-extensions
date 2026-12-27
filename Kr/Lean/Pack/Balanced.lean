import Pack.NoLarge

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

variable {q s : ℕ}

theorem eq_loss (hd : 2 ≤ d) (hf : Free (Bright G) (d+2) S)
    (ext : score G S = tur d S.card + 1) (eq : S.card = n+1) (x : V) (hx : x ∈ S) :
    (n:ℤ)-(n/d:ℕ) ≤ score G S - score G (S.erase x) := by
  have u := single_clique G hd (free_sub hf (erase_subset x S))
  rw [card_erase_of_mem hx,eq,Nat.succ_sub_one] at u
  rw [eq,tur_step] at ext
  omega

theorem step_product (hd : 2 ≤ d) (hq : d+6 ≤ q) (sz : S.card = d*q)
    (hf : Free (Bright G) (d+2) S) (ext : score G S = tur d S.card + 1) :
    ∃ i, CoreShape G S d q 0 i := by
  have pos := Nat.mul_pos (show 0 < d by omega) (show 0 < q by omega)
  let n := S.card-1
  have eq : S.card = n+1 := by unfold n; omega
  have dv : n/d = q-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]; omega
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q),Nat.mul_comm]
    omega
  have lo (v : V) (hv : v ∈ S) : (S.card:ℤ)-q ≤ score G S-score G (S.erase v) := by
    have h := eq_loss G hd hf ext eq v hv
    rw [dv] at h
    omega
  have w : waste G S ≤ 2 := by
    have l := floor_sum G lo
    rw [ext,sz] at l
    have t := tur_eval (q := q) (by omega : 0 < d) (show 0 ≤ d by omega)
    simp only [Nat.add_zero,Nat.cast_zero,add_zero] at t
    push_cast at l
    have h : (waste G S:ℤ) ≤ 2 := by linarith only [t,l]
    omega
  obtain ⟨i,hi,abs⟩ := empty_root G hd hq sz hf w lo
  have uniq := unique_of_empty_root G w hi abs
  have bd (v : V) (hv : v ∈ S) : (part G S i v).card + (gap G S v).card ≤ q := by
    have := budget_part G hv abs
    have := lo v hv
    omega
  have up (v : V) (hv : v ∈ S) : (part G S i v).card ≤ q := by have := bd v hv; omega
  have maxJ (T : Finset V) (sub : T ⊆ S) (c : Clean G i T) :=
    no_large G hd hq sz hf uniq bd sub c
  have covers (J : Finset V) (js : J ⊆ S) (cl : Clean G i J) :
      J.card*q ≤ (J.biUnion (part G S i)).card := by
    apply le_of_not_gt
    intro smaller
    have jsz := maxJ J js cl
    obtain ⟨T,t,h,e⟩ := greedy G up js cl (show J.card ≤ d+1 by omega) (by
      intro a low high
      have p := Nat.mul_le_mul_right q (show a ≤ d by omega)
      have e : J.card*q+(a-J.card)*q = a*q := by rw [← add_mul,Nat.add_sub_of_le low]
      omega)
    have := maxJ T t h
    omega
  have exactSz (x : V) (hx : x ∈ S) : (part G S i x).card = q := by
    have le := covers {x} (singleton_subset_iff.mpr hx) (by simp [Clean])
    simp at le
    exact le_antisymm (up x hx) le
  have full : Complete G S := by
    intro a ha b hb ne
    by_contra na
    have m : b ∈ gap G S a := mem_filter.mpr ⟨hb,ne.symm,na⟩
    have := card_pos.mpr ⟨b,m⟩
    have := bd a ha
    have := exactSz a ha
    omega
  refine ⟨i,full,uniq,?_,fun a ha => by simp [exactSz a ha],maxJ,?_⟩
  · intro a ha b hb c hc
    have bs := (mem_filter.mp hb).1
    have cs := (mem_filter.mp hc).1
    apply mem_filter.mpr
    refine ⟨cs,?_⟩
    intro pair0
    have pair : G.adj a c ∧ G.col a c ≠ i := pair0
    have ne := distinct G pair.1
    have cl : Clean G i {a,c} := by
      apply proper_insert G (by simp [Clean] : Clean G i {c})
      intro y hy
      rw [mem_singleton] at hy
      subst y
      exact ⟨G.symm pair.1,by rw [G.flip]; exact pair.2⟩
    have p := covers {a,c} (insert_subset ha (singleton_subset_iff.mpr cs)) cl
    simp only [biUnion_insert, singleton_biUnion,card_insert_of_not_mem (by simp [ne] : a ∉ ({c}:Finset V)),card_singleton] at p
    have m := mem_inter.mpr ⟨hb,part_swap G bs hc⟩
    have := card_pos.mpr ⟨b,m⟩
    have := card_union_add_card_inter (part G S i a) (part G S i c)
    have := exactSz a ha
    have := exactSz c cs
    omega
  · exact greedy G up (empty_subset _) (by simp [Clean]) (by simp : (∅:Finset V).card ≤ d)
      (by
        intro a _ high
        have p := Nat.mul_lt_mul_of_pos_right high (show 0 < q by omega)
        simpa [sz] using p)
end Pack
