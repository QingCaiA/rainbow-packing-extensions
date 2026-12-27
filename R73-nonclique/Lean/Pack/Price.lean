import Pack.One

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

theorem local_loss (hv : x ∈ S) :
    score G S - score G (S.erase x) =
      ((fresh G (S.erase x) x).card:ℤ) - (gap G S x).card := by
  have sub : colors G (S.erase x) ∪ fresh G (S.erase x) x ⊆ colors G S := by
    intro i h
    rcases mem_union.mp h with m|m
    · obtain ⟨a,ha,b,hb,t,e⟩ := (mem_colors G).mp m
      exact (mem_colors G).mpr ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,t,e⟩
    obtain ⟨b,hb,t,_,e⟩ := (fresh_mem G).mp m
    exact (mem_colors G).mpr ⟨x,hv,b,mem_of_mem_erase hb,t,e⟩
  have di : Disjoint (colors G (S.erase x)) (fresh G (S.erase x) x) :=
    disjoint_left.mpr fun i m h => by
      obtain ⟨b,_,_,u,e⟩ := (fresh_mem G).mp h
      exact u (e.symm ▸ m)
  have h := card_le_card sub
  rw [card_union_of_disjoint di] at h
  have := score_erase G hv
  have := holes_erase G hv
  unfold score at *
  omega

theorem outer_loss (sub : X ⊆ U) (hx : x ∈ X) :
    score G U - score G (U.erase x) ≤
    score G X - score G (X.erase x) + U.card - X.card := by
  rw [local_loss G (sub hx),local_loss G hx]
  have inc : fresh G (U.erase x) x ⊆ fresh G (X.erase x) x ∪ (U \ X).image (G.col x) := by
    intro i h
    obtain ⟨b,hb,t,f,rfl⟩ := (fresh_mem G).mp h
    by_cases e : b ∈ X
    · apply mem_union_left
      apply (fresh_mem G).mpr
      refine ⟨b,mem_erase.mpr ⟨(mem_erase.mp hb).1,e⟩,t,?_,rfl⟩
      intro j
      obtain ⟨s,hs,v,hv,sv,u⟩ := (mem_colors G).mp j
      exact f ((mem_colors G).mpr ⟨s,erase_subset_erase x sub hs,v,erase_subset_erase x sub hv,sv,u⟩)
    exact mem_union_right _ (mem_image.mpr
      ⟨b,mem_sdiff.mpr ⟨mem_of_mem_erase hb,e⟩,rfl⟩)
  have := (card_le_card inc).trans (card_union_le _ _)
  have h := card_image_le (s := U \ X) (f := G.col x)
  have := card_sdiff_add_card_eq_card sub
  have := card_le_card (gap_mono G sub x)
  omega

/-- Adding a new centre to a rainbow set of representatives. -/
theorem bright_extend (st : Star G U x X) (h : Bright G X) : Bright G (insert x X) := by
  have ad (v : V) (m : v ∈ X) := (st.2.1 v m).1
  have miss (v : V) (m : v ∈ X) {a b : V} (ha : a ∈ X) (hb : b ∈ X) (ab : G.adj a b) :
      G.col x v ≠ G.col a b := fun e => (st.2.1 v m).2
        ((mem_colors G).mpr ⟨a,st.1 ha,b,st.1 hb,ab,e.symm⟩)
  constructor
  · intro a ha b hb e
    rcases mem_insert.mp ha with rfl|ma
    · exact ad b ((mem_insert.mp hb).resolve_left e.symm)
    rcases mem_insert.mp hb with rfl|mb
    · exact G.symm (ad _ ma)
    exact h.1 _ ma _ mb e
  intro a ha b hb ab p hp q hq pq eq
  by_cases ax : a = x
  · subst a
    by_contra! z
    exact miss b ((mem_insert.mp hb).resolve_left (distinct G ab).symm)
      ((mem_insert.mp hp).resolve_left z.1.symm)
      ((mem_insert.mp hq).resolve_left z.2.symm) pq eq
  have ma := (mem_insert.mp ha).resolve_left ax
  by_cases bx : b = x
  · subst b
    rw [G.flip a x] at eq
    by_cases px : p = x
    · subst p
      exact Or.inr (by by_contra e; exact st.2.2 _ ma _ ((mem_insert.mp hq).resolve_left (distinct G pq).symm) e eq)
    have mp := (mem_insert.mp hp).resolve_left px
    by_cases qx : q = x
    · subst q
      rw [G.flip p x] at eq
      exact Or.inl (by by_contra e; exact st.2.2 _ ma _ mp e eq)
    exact (miss a ma mp ((mem_insert.mp hq).resolve_left qx) pq eq).elim
  have mb := (mem_insert.mp hb).resolve_left bx
  rcases mem_insert.mp hp with e|mp
  · subst p
    exact (miss q ((mem_insert.mp hq).resolve_left (distinct G pq).symm) ma mb ab eq.symm).elim
  rcases mem_insert.mp hq with e|mq
  · subst q
    exact (miss p mp ma mb ab ((G.flip _ _).trans eq.symm)).elim
  exact h.2 _ ma _ mb ab _ mp _ mq pq eq

theorem bright_pair (h : G.adj x y) : Bright G {x,y} := by
  have neq := distinct G h
  constructor
  · intro a ha b hb n
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | exact h | exact G.symm h | exact (n rfl).elim
  intro a ha b _ _ p hp q hq pq _
  have := distinct G pq
  simp only [mem_insert,mem_singleton] at ha hp hq
  rcases ha with rfl|rfl <;> rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (this rfl).elim

theorem triangle_light (ne : X.Nonempty) (hf : Free (Bright G) 3 X) :
    ∃ v ∈ X, score G X - score G (X.erase v) ≤ 1 := by
  obtain ⟨v,hv,hm⟩ := exists_max_image X (fun z => (gap G X z).card) ne
  obtain ⟨A,st,c⟩ := star_select G (X.erase v) v
  refine ⟨v,hv,?_⟩
  rw [local_loss G hv,← c]
  rcases A.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  have av := mem_erase.mp (st.1 ha)
  have sub : A.erase a ⊆ gap G X a := by
    intro b hb
    obtain ⟨ba,mb⟩ := mem_erase.mp hb
    have bv := mem_erase.mp (st.1 mb)
    refine mem_filter.mpr ⟨bv.2,ba,?_⟩
    intro adj
    have sb : ({a,b} : Finset V) ⊆ A := insert_subset ha (singleton_subset_iff.mpr mb)
    have small : Star G (X.erase v) v {a,b} :=
      ⟨sb.trans st.1,fun z hz => st.2.1 z (sb hz),
        fun x hx y hy => st.2.2 x (sb hx) y (sb hy)⟩
    exact hf _ (insert_subset hv (sb.trans (st.1.trans (erase_subset _ _))))
      (by simp [av.1.symm,bv.1.symm,ba.symm]) (bright_extend G small (bright_pair G adj))
  have q := (card_le_card sub).trans (hm a av.2)
  rw [card_erase_of_mem ha] at q
  omega

theorem link_light (hd : 2 ≤ d) (ne : X.Nonempty) (hf : Free (Bright G) (d+1) X) :
    ∃ v ∈ X, ((d:ℤ)-1)*(score G X - score G (X.erase v)) ≤
      ((d:ℤ)-2)*X.card + ((d:ℤ)-1) := by
  by_cases e : d = 2
  · subst d
    simpa using triangle_light G ne hf
  obtain ⟨v,hv,min⟩ := exists_min_image X (fun y => score G X - score G (X.erase y)) ne
  refine ⟨v,hv,?_⟩
  have le := floor_sum G min
  have bound := single_clique G (show 2 ≤ d-1 by omega)
    (show Free (Bright G) (d-1+2) X by rwa [show d-1+2=d+1 by omega])
  have h1 := (tur_window (show 0 < d-1 by omega) X.card).1
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h1
  have q : (X.card:ℤ)*(score G X - score G (X.erase v)) ≤ 2*tur (d-1) X.card + 2 := by omega
  have p := card_pos.mpr ne
  by_cases tiny : X.card ≤ 1
  · have := erase_cost G hv
    have eq : (X.card:ℤ)=1 := by omega
    rw [eq] at this ⊢
    nlinarith
  have z := mul_le_mul_of_nonneg_left q (show 0 ≤ (d:ℤ)-1 by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<X.card by omega)
  nlinarith only [z,h1,mul_nonneg (show (0:ℤ)≤d-1 by omega) (show (0:ℤ)≤X.card-2 by omega)]
end Pack
