import Pack.Dispatch

namespace Pack
open Finset
open scoped Classical
variable (G : Graph ℕ) {S W : Finset ℕ} {k r : ℕ}

/-- An abstract tile predicate local to its displayed vertex set. -/
def LocalTile (P : Graph ℕ → Finset ℕ → Prop) : Prop :=
  ∀ G F J, (∀ x ∈ J, ∀ y ∈ J, (G.adj x y ↔ F.adj x y) ∧ G.col x y = F.col x y) →
    P G J → P F J

noncomputable def newCode (W : Finset ℕ) (p : ℕ × ℕ) :=
  (colors G W).sup id + 1 + Nat.pair p.1 p.2

noncomputable def joinCore (W : Finset ℕ) : Graph ℕ where
  adj x y := if x ∈ W ∧ y ∈ W then G.adj x y else x ≠ y
  symm := by
    intro x y h
    by_cases e : x ∈ W ∧ y ∈ W
    · simpa only [if_pos (And.intro e.2 e.1)] using
        G.symm (show G.adj x y from by simpa only [if_pos e] using h)
    have e' : ¬(y ∈ W ∧ x ∈ W) := fun t => e t.symm
    simpa only [if_neg e'] using (show x ≠ y from by simpa only [if_neg e] using h).symm
  loop x := by split <;> first | exact G.loop _ | simp
  col x y := if x ∈ W ∧ y ∈ W then G.col x y else newCode G W (min x y,max x y)
  flip x y := by
    by_cases e : x ∈ W ∧ y ∈ W
    · rw [if_pos e,if_pos (And.intro e.2 e.1),G.flip]
    have e' : ¬(y ∈ W ∧ x ∈ W) := fun t => e t.symm
    rw [if_neg e,if_neg e',min_comm,max_comm]

theorem join_score (sub : W ⊆ S) :
    score G W + (S.card.choose 2:ℤ) - (W.card.choose 2:ℤ) ≤ score (joinCore G W) S := by
  let D := pairs S \ pairs W
  have count (U : Finset ℕ) : (pairs U).card = U.card.choose 2 :=
    (filter_card_add_filter_neg_card_eq_card (s := pairs U) (fun p => G.adj p.1 p.2)).symm.trans
      (total_pairs G U)
  have ps : pairs W ⊆ pairs S := by
    intro a ha
    simp only [pairs,mem_filter,mem_product] at ha ⊢
    exact ⟨⟨sub ha.1.1,sub ha.1.2⟩,ha.2⟩
  have diff : D.card + W.card.choose 2 = S.card.choose 2 := by
    rw [← count,← count]
    exact card_sdiff_add_card_eq_card ps
  have inc : colors G W ∪ D.image (newCode G W) ⊆ colors (joinCore G W) S := by
    intro i hi
    apply (mem_colors _).mpr
    rcases mem_union.mp hi with a|a
    · obtain ⟨x,hx,y,hy,t,e⟩ := (mem_colors G).mp a
      exact ⟨x,sub hx,y,sub hy,by simp [joinCore,hx,hy,t,e]⟩
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp a
    simp only [D,mem_sdiff,pairs,mem_filter,mem_product] at mem
    obtain ⟨⟨⟨xs,ys⟩,lt⟩,no⟩ := mem
    have nm : ¬(x ∈ W ∧ y ∈ W) := fun h => no ⟨h,lt⟩
    refine ⟨x,xs,y,ys,?_,?_⟩
    · simp only [joinCore,if_neg nm]; exact lt.ne
    simp only [joinCore,if_neg nm,min_eq_left lt.le,max_eq_right lt.le]
  have dis : Disjoint (colors G W) (D.image (newCode G W)) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    have q := le_sup (f := id) hi
    simp only [id_eq,newCode] at q
    omega
  have inj : Function.Injective (newCode G W) := by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    simpa only [newCode,Nat.add_right_inj,Nat.pair_eq_pair,Prod.mk.injEq] using e
  have col := card_le_card inc
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at col
  have holes' : holes (joinCore G W) S ⊆ holes G W := by
    rintro ⟨x,y⟩ he
    simp only [holes,pairs,mem_filter,mem_product,joinCore] at he ⊢
    split at he
    next m => exact ⟨⟨m,he.1.2⟩,he.2⟩
    exact (he.2 he.1.2.ne).elim
  have := card_le_card holes'
  unfold score
  omega

theorem join_avoid {P : Graph ℕ → Finset ℕ → Prop}
    (loc : LocalTile P) (sub : W ⊆ S) (sz : W.card+k = S.card) (hf : Free (P G) r W) :
    ¬HasTiles (P (joinCore G W)) r S (k+1) := by
  have cnt {m : ℕ} {H : Finset ℕ} (t : Tiles (P (joinCore G W)) r m H) :
      m ≤ (H \ W).card := by
    induction t with
    | nil => omega
    | @add j H J _ size p di ih =>
      have ss : H \ W ⊂ (J ∪ H) \ W := by
        refine ⟨sdiff_subset_sdiff subset_union_right (Subset.refl _),?_⟩
        intro inc
        have jw : J ⊆ W := by
          intro v hv
          by_contra out
          exact disjoint_left.mp di hv
            (mem_sdiff.mp (inc (mem_sdiff.mpr ⟨mem_union_left _ hv,out⟩))).1
        exact hf J jw size (loc _ _ _ (by intro a ha b hb; simp [joinCore,jw ha,jw hb]) p)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card ss))
  rintro ⟨H,hs,t⟩
  have h := (cnt t).trans (card_le_card (sdiff_subset_sdiff hs (Subset.refl _)))
  rw [card_sdiff sub] at h
  omega

end Pack
