import Pack.Range

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

theorem clique_base (hd : 2 ≤ d) : BaseBound G (Bright G) (d+2) d 1 S := by
  intro W _ hf
  have h := single_clique G hd hf
  have t := (tur_window (by omega : 0 < d) W.card).1
  linarith only [t,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg d)]

theorem clique_link (hd : 2 ≤ d) : LinkBound G (Bright G) (d+2) d 1 S := by
  intro v _ U _ X st nope Z zx ne
  have hf : Free (Bright G) (d+1) Z := by
    intro J sub sz bright
    have jx := sub.trans zx
    have ys : Star G U v J := ⟨jx.trans st.1,fun a ha => st.2.1 _ (jx ha),
      fun a ha b hb => st.2.2 _ (jx ha) _ (jx hb)⟩
    exact nope J jx (by omega) (bright_extend G ys bright)
  simpa only [mul_one] using link_light G hd ne hf

theorem core_bound (hd : 2 ≤ d) (ok : k = 0 ∨ Enough d k S.card)
    (no : ¬HasTiles (Bright G) (d+2) S (k+1))
    (big : boundR d k S.card ≤ score G S) :
    ∃ W ⊆ S, W.card+k = S.card ∧ Free (Bright G) (d+2) W ∧
      score G S - (S.card.choose 2:ℤ) ≤ score G W - (W.card.choose 2:ℤ) := by
  have ok' (j : ℕ) (hj : 0 < j) (jk : j ≤ k) : Enough d j (S.card+j-k) :=
    enough_down hd (ok.resolve_left (by omega)) jk
  have room (j : ℕ) (hj : 0 < j) (jk : j ≤ k) :
      d*((d+2)*j)+(d+2)*j+k ≤ S.card+j := by
    have u := enough_room hd (ok' j hj jk)
    have : 0 < (d+2)*j := Nat.mul_pos (by omega) hj
    omega
  apply reduce_to_one G hd (le_refl (1:ℤ)) (by omega : 0 < d+2)
    (clique_base G hd) (clique_link G hd) room _ no le_rfl
  intro j hj jk
  have h := barrier_lt hd hj (ok' j hj jk)
  have s := room j hj jk
  have kn : k ≤ S.card := by
    have := enough_room hd (ok.resolve_left (by omega))
    have := Nat.mul_le_mul_right k (show 1 ≤ d+2 by omega)
    omega
  have q : ((S.card+j-k:ℕ):ℤ) = S.card + (j:ℤ) - k := by omega
  unfold boundR at h big
  rw [q,show S.card+j-k-j=S.card-k by omega] at h
  exact h.trans_le (mul_le_mul_of_nonneg_left (by omega) (by omega))

theorem all_cliques_upper (hd : 2 ≤ d) (ok : k = 0 ∨ Enough d k S.card)
    (no : ¬HasTiles (Bright G) (d+2) S (k+1)) :
    score G S ≤ boundR d k S.card := by
  by_cases e : boundR d k S.card ≤ score G S
  · obtain ⟨W,_,sz,hf,h⟩ := core_bound G hd ok no e
    have := single_clique G hd hf
    unfold boundR
    rw [show S.card-k = W.card by omega]
    omega
  omega

theorem holes_core (sub : U ⊆ S) : holes G U ⊆ holes G S := by
  intro p hp
  simp only [holes,pairs,mem_filter,mem_product] at hp ⊢
  exact ⟨⟨⟨sub hp.1.1.1,sub hp.1.1.2⟩,hp.1.2⟩,hp.2⟩

/-- Relative rigidity at equality, including exact palette and edge increments. -/
theorem clique_equality (hd : 2 ≤ d) (ok : k = 0 ∨ Enough d k S.card)
    (no : ¬HasTiles (Bright G) (d+2) S (k+1))
    (big : boundR d k S.card ≤ score G S) :
    ∃ W ⊆ S, W.card+k = S.card ∧ Free (Bright G) (d+2) W ∧
      score G W = tur d W.card + 1 ∧ holes G S = holes G W ∧
      (colors G S).card + W.card.choose 2 = (colors G W).card + S.card.choose 2 := by
  obtain ⟨W,sub,sz,hf,h⟩ := core_bound G hd ok no big
  have := single_clique G hd hf
  have e : score G W = tur d W.card + 1 := by
    unfold boundR at big
    rw [show S.card-k=W.card by omega] at big
    omega
  have inv : score G W - (W.card.choose 2:ℤ) ≤ score G S - (S.card.choose 2:ℤ) := by
    unfold boundR at big
    rw [show S.card-k=W.card by omega] at big
    omega
  refine ⟨W,sub,sz,hf,e,?_,?_⟩
  all_goals
    have inc : edges G W ⊆ edges G S := by
      intro p hp
      simp only [edges,pairs,mem_filter,mem_product] at hp ⊢
      exact ⟨⟨⟨sub hp.1.1.1,sub hp.1.1.2⟩,hp.1.2⟩,hp.2⟩
    have add : colors G S ⊆ colors G W ∪
        (edges G S \ edges G W).image (fun p => G.col p.1 p.2) := by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      by_cases w : p ∈ edges G W
      · exact mem_union_left _ (mem_image.mpr ⟨p,w,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,w⟩,rfl⟩)
    have c := (card_le_card add).trans (card_union_le _ _)
    have im := card_image_le (s := edges G S \ edges G W) (f := fun p => G.col p.1 p.2)
    have := card_sdiff_add_card_eq_card inc
    have := total_pairs G S
    have := total_pairs G W
    have := card_le_card (holes_core G sub)
    unfold score at h inv
  · exact (eq_of_subset_of_card_le (holes_core G sub) (by omega)).symm
  omega
end Pack
