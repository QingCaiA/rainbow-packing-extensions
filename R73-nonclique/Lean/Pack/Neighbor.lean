import Pack.Structure

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S A B J : Finset V} {t : ℕ}

/-- Each row loses at most t vertices to the saturation bound, and at most
    |J| more to the colours of edges inside J incident with the row vertex. -/
theorem fresh_neighbor (aj : A ⊆ J) (jb : J ⊆ B) (bs : B ⊆ S)
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (space : A.card * (t + J.card) + B.card < S.card) :
    ∃ y ∈ S, y ∉ B ∧ Star G J y A := by
  have js := jb.trans bs
  let good (x y : V) := G.adj x y ∧ G.col x y ∉ colors G (S.erase x) ∧
    G.col x y ∉ colors G J
  let bad (x : V) := S.filter fun y => ¬good x y
  have row (x : V) (hx : x ∈ A) : (bad x).card ≤ t + J.card := by
    have xs := js (aj hx)
    obtain ⟨X,st,sz⟩ := star_select G (S.erase x) x
    have inc : (X ∩ bad x).image (G.col x) ⊆ J.image (G.col x) := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      obtain ⟨yx,yb⟩ := mem_inter.mp hy
      obtain ⟨ady,sat⟩ := st.2.1 y yx
      have col : G.col x y ∈ colors G J := by
        by_contra h
        exact (mem_filter.mp yb).2 ⟨ady,sat,h⟩
      obtain ⟨a,ha,b,hb,ad,e⟩ := (mem_colors G).mp col
      have root : x ∈ roots G S (G.col x y) := mem_filter.mpr ⟨xs,sat⟩
      rcases root_end G root (js ha) (js hb) ad e with rfl|rfl
      · exact mem_image.mpr ⟨b,hb,e⟩
      · exact mem_image.mpr ⟨a,ha,(G.flip _ _).trans e⟩
    have inj : Set.InjOn (G.col x) ↑(X ∩ bad x) := by
      intro a ha b hb e
      by_contra ne
      exact st.2.2 a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 ne e
    have c := (card_le_card inc).trans card_image_le
    rw [card_image_of_injOn inj] at c
    have sub : X ∪ bad x ⊆ S :=
      union_subset (st.1.trans (erase_subset _ _)) (filter_subset _ _)
    have := card_le_card sub
    have := card_union_add_card_inter X (bad x)
    have := score_erase G xs
    have := loss x xs
    omega
  have small : (A.biUnion bad).card ≤ A.card * (t + J.card) := by
    have h := sum_le_sum (s := A) row
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact card_biUnion_le.trans h
  have room := (card_union_le (A.biUnion bad) B).trans_lt
    ((Nat.add_le_add_right small B.card).trans_lt space)
  obtain ⟨y,ys,out⟩ := exists_mem_not_mem_of_card_lt_card room
  have ok (x : V) (hx : x ∈ A) : good x y := by
    by_contra h
    exact out (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ys,h⟩⟩))
  have yb : y ∉ B := fun h => out (mem_union_right _ h)
  refine ⟨y,ys,yb,aj,?_,?_⟩
  · intro x hx
    rw [G.flip]
    exact ⟨G.symm (ok x hx).1,(ok x hx).2.2⟩
  · intro x hx z hz ne e
    have yx : y ≠ x := fun eq => yb (eq.symm ▸ jb (aj hx))
    exact (ok x hx).2.1 ((mem_colors G).mpr
      ⟨y,mem_erase.mpr ⟨yx,ys⟩,z,mem_erase.mpr ⟨ne.symm,js (aj hz)⟩,
        G.symm (ok z hz).1,e.symm.trans (G.flip y x)⟩)

end Pack
