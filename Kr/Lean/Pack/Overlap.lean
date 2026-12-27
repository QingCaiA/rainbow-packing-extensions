import Pack.Balanced

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

variable {q s i j : ℕ}

/-- At positive remainder we can delete an equality vertex
outside any set of fewer than (s+1)(q+1)-2 vertices. -/
theorem trim (hd : 2 ≤ d) (hs : s+1 ≤ d) (sz : S.card = d*q+(s+1))
    (free : Free (Bright G) (d+2) S)
    (e : score G S = tur d S.card+1)
    (T : Finset V) (small : T.card+2 < (s+1)*(q+1)) :
    ∃ x ∈ S, x ∉ T ∧ score G (S.erase x) = tur d (S.erase x).card+1 := by
  let a := d*q+s
  have n : S.card = a+1 := by unfold a; omega
  have div : a/d = q := by
    unfold a
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < d),
      Nat.div_eq_of_lt (by omega : s < d)]
    omega
  by_contra! bad
  have each (x : V) (hx : x ∈ S) :
      (S.card:ℤ)-q-(if x ∈ T then (1:ℤ) else 0) ≤ score G S-score G (S.erase x) := by
    have lo := eq_loss G hd free e n x hx
    rw [div] at lo
    split
    · omega
    next h =>
      have u := single_clique G hd (free_sub free (erase_subset x S))
      have j := bad x hx h
      rw [card_erase_of_mem hx,n,Nat.succ_sub_one] at u j
      rw [n,tur_step,div] at e
      omega
  have l := sum_le_sum each
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole,filter_mem_eq_inter] at l
  have u := loss_total G S
  have inc := card_le_card (show S ∩ T ⊆ T from inter_subset_right)
  have m : (S.card:ℤ)*(S.card-q)-T.card ≤ 2*score G S := by omega
  rw [e,sz] at m
  have t := tur_eval (q := q) (show 0 < d by omega) hs
  have sm : (T.card:ℤ)+2 < ((s:ℤ)+1)*(q+1) := by exact_mod_cast small
  push_cast at m t
  linarith only [m,t,sm]

theorem agree (hd : 2 ≤ d) (hq : d+6 ≤ q)
    (sz : d*q ≤ S.card) (a b : V)
    (ca : CoreShape G (S.erase a) d q s i)
    (cb : CoreShape G (S.erase b) d q s j) : i=j := by
  have := Nat.mul_le_mul_right q hd
  have hsz : 0 < ((S.erase a).erase b).card := by
    have := card_erase_le (s := S) (a := a)
    have l := le_card_sdiff ({a} : Finset V) S
    have m := le_card_sdiff ({b} : Finset V) (S.erase a)
    rw [card_singleton,sdiff_singleton_eq_erase] at l m
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hsz
  obtain ⟨xb,xa⟩ := mem_erase.mp hx
  have x' := mem_erase.mpr ⟨xb,mem_of_mem_erase xa⟩
  let D := part G (S.erase a) i x
  have size : q ≤ D.card := (ca.2.2.2.1 x xa).1
  have h : 1 < ((D.erase x).erase b).card := by
    have l := le_card_sdiff ({x} : Finset V) D
    have m := le_card_sdiff ({b} : Finset V) (D.erase x)
    rw [card_singleton,sdiff_singleton_eq_erase] at l m
    omega
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp h
  have conn (v : V) (hv : v ∈ (D.erase x).erase b) :
      v ∈ S.erase b ∧ v ≠ x ∧ G.adj v x ∧ G.col v x = i := by
    obtain ⟨vb,vm⟩ := mem_erase.mp hv
    obtain ⟨vx,mem⟩ := mem_erase.mp vm
    obtain ⟨va,no⟩ := mem_filter.mp mem
    have t := ca.1 _ va _ xa vx
    exact ⟨mem_erase.mpr ⟨vb,mem_of_mem_erase va⟩,vx,t,by
      rw [G.flip]; by_contra ne; exact no ⟨G.symm t,ne⟩⟩
  obtain ⟨yb,yx,ty,ey⟩ := conn y hy
  obtain ⟨zb,_,tz,ez⟩ := conn z hz
  by_contra diff
  exact (cb.2.1 _ yb _ x' ty (by rwa [ey]) _ zb _ x' tz (ey.trans ez.symm)).elim yz yx

theorem overlap_step (hd : 2 ≤ d) (hq : d+6 ≤ q)
    (pick : ∀ T : Finset V, T.card+2 < (s+1)*(q+1) →
      ∃ x ∈ S, x ∉ T ∧ CoreShape G (S.erase x) d q s i) :
    CoreShape G S d q (s+1) i := by
  have many : d+5 < (s+1)*(q+1) := by
    have := Nat.mul_le_mul_right (q+1) (show 1 ≤ s+1 by omega)
    omega
  have two (a b : V) : ({a,b} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have three (a b c : V) : ({a,b,c} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (two _ _) 1)
  have keep (T : Finset V) (h : T.card ≤ d+2) :
      ∃ x, (∀ a ∈ T, a ≠ x) ∧ CoreShape G (S.erase x) d q s i := by
    obtain ⟨x,_,nt,t⟩ := pick T (by omega)
    exact ⟨x,fun a ha e => nt (e ▸ ha),t⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨x,not,t⟩ := keep {a,b} ((two _ _).trans (by omega))
    exact t.1 a (mem_erase.mpr ⟨not a (by simp),ha⟩) b (mem_erase.mpr ⟨not b (by simp),hb⟩) ne
  · intro a ha b hb ab ne p hp z hz pz e
    have c := (card_insert_le a {b,p,z}).trans (Nat.add_le_add_right (three _ _ _) 1)
    obtain ⟨x,not,t⟩ := keep {a,b,p,z} (by omega)
    exact t.2.1 a (mem_erase.mpr ⟨not a (by simp),ha⟩) b (mem_erase.mpr
      ⟨not b (by simp),hb⟩) ab ne p (mem_erase.mpr ⟨not p (by simp),hp⟩)
        z (mem_erase.mpr ⟨not z (by simp),hz⟩) pz e
  · intro a ha b hb c hc
    obtain ⟨x,not,t⟩ := keep {a,b,c} ((three _ _ _).trans (by omega))
    obtain ⟨bs,nb⟩ := mem_filter.mp hb
    obtain ⟨cs,nc⟩ := mem_filter.mp hc
    have w := t.2.2.1 a (mem_erase.mpr ⟨not a (by simp),ha⟩) b
      (mem_filter.mpr ⟨mem_erase.mpr ⟨not b (by simp),bs⟩,nb⟩) c
      (mem_filter.mpr ⟨mem_erase.mpr ⟨not c (by simp),cs⟩,nc⟩)
    exact mem_filter.mpr ⟨cs,(mem_filter.mp w).2⟩
  · intro a ha
    obtain ⟨x,nx,t⟩ := keep {a} (by simp)
    have e (v : V) : part G (S.erase v) i a = (part G S i a).erase v := by
      ext z; simp only [part,mem_filter,mem_erase,and_assoc]
    have sz := t.2.2.2.1 a (mem_erase.mpr ⟨nx a (by simp),ha⟩)
    rw [e] at sz
    have low := sz.1.trans (card_le_card (erase_subset _ _))
    have hi := le_card_sdiff ({x} : Finset V) (part G S i a)
    rw [sdiff_singleton_eq_erase,card_singleton] at hi
    by_cases z : s = 0
    · split_ifs at *; omega
    have inc := Nat.mul_le_mul_right (q+1) (show 2 ≤ s+1 by omega)
    obtain ⟨y,_,ny,b⟩ := pick (part G S i a) (by split_ifs at *; omega)
    have ay : a ≠ y := fun m => ny (m ▸ self_part G ha i)
    have out := b.2.2.2.1 a (mem_erase.mpr ⟨ay,ha⟩)
    rw [e,erase_eq_of_not_mem ny] at out
    split_ifs at *; omega
  · intro J js clean
    by_contra! bad
    obtain ⟨T,tj,eq⟩ := exists_subset_card_eq (show d+1 ≤ J.card by omega)
    obtain ⟨x,not,t⟩ := keep T (by omega)
    have q := t.2.2.2.2.1 T (fun a ha => mem_erase.mpr ⟨not a ha,js (tj ha)⟩)
      (fun a ha b hb => clean a (tj ha) b (tj hb))
    omega
  obtain ⟨x,_,t⟩ := keep ∅ (by simp)
  obtain ⟨J,js,c,e⟩ := t.2.2.2.2.2
  exact ⟨J,js.trans (erase_subset _ _),c,e⟩

theorem one_equality (hd : 2 ≤ d) (hq : d+6 ≤ q) (hs : s < d)
    (sz : S.card = d*q+s) (free : Free (Bright G) (d+2) S)
    (e : score G S = tur d S.card+1) : ∃ i, CoreShape G S d q s i := by
  induction s generalizing S with
  | zero =>
    rw [Nat.add_zero] at sz
    exact step_product G hd hq sz free e
  | succ s ih =>
    have pick (T : Finset V) (h : T.card+2 < (s+1)*(q+1)) :
        ∃ v ∈ S, v ∉ T ∧ ∃ i, CoreShape G (S.erase v) d q s i := by
      obtain ⟨v,hv,out,t⟩ := trim G hd hs.le sz free e T h
      exact ⟨v,hv,out,ih (by omega) (by rw [card_erase_of_mem hv]; omega)
        (free_sub free (erase_subset _ _)) t⟩
    have := Nat.mul_le_mul_right (q+1) (show 1 ≤ s+1 by omega)
    obtain ⟨v,_,_,i,t⟩ := pick ∅ (by simp only [card_empty]; omega)
    refine ⟨i,overlap_step G hd hq (fun T small => ?_)⟩
    obtain ⟨y,hy,ny,j,u⟩ := pick T small
    have eq := agree G hd hq (by omega : d*q ≤ S.card) v y t u
    exact ⟨y,hy,ny,eq.symm ▸ u⟩
end Pack
