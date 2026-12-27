import Pack.Structure

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W : Finset V} {d k i q s : ℕ}

omit [LinearOrder V] in
theorem shape_free (shape : CoreShape G W d q s i) : Free (Bright G) (d+2) W := by
  intro J jw sz b
  have edge (T : Finset V) (tw : T ⊆ W) (big : d < T.card) :
      ∃ a ∈ T, ∃ c ∈ T, a ≠ c ∧ G.col a c = i := by
    by_contra! h
    exact (not_le.mpr big) (shape.2.2.2.2.1 T tw (fun a ha c hc ac =>
      ⟨shape.1 a (tw ha) c (tw hc) ac,h a ha c hc ac⟩))
  obtain ⟨a,ha,c,hc,ac,e⟩ := edge J jw (by omega)
  obtain ⟨x,hx,y,hy,xy,f⟩ := edge (J.erase a) ((erase_subset a J).trans jw)
    (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨nx,mx⟩ := mem_erase.mp hx
  obtain ⟨ny,my⟩ := mem_erase.mp hy
  exact (b.2 a ha c hc (b.1 a ha c hc ac) x mx y my (b.1 x mx y my xy)
    (e.trans f.symm)).elim nx.symm ny.symm

/-- The monochromatic classes partition W, indexed by any full transversal. -/
theorem shape_partition (shape : CoreShape G W d q s i) :
    ∃ J : Finset V, J ⊆ W ∧ J.card = d ∧ J.biUnion (part G W i) = W ∧
      (↑J : Set V).PairwiseDisjoint (part G W i) := by
  obtain ⟨J,sub,cl,size⟩ := shape.2.2.2.2.2
  refine ⟨J,sub,size,?_,?_⟩
  · apply Subset.antisymm
    · intro a ha
      obtain ⟨x,_,m⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp m).1
    intro a ha
    by_contra out
    have link (x : V) (hx : x ∈ J) : G.adj x a ∧ G.col x a ≠ i := by
      by_contra bad
      exact out (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,bad⟩⟩)
    have na : a ∉ J := fun m => G.loop _ (link a m).1
    have h := shape.2.2.2.2.1 _ (insert_subset ha sub) (proper_insert G cl link)
    rw [card_insert_of_not_mem na,size] at h
    omega
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro z zx zy
  have m := shape.2.2.1 x (sub hx) z zx y (part_swap G (sub hy) zy)
  exact (mem_filter.mp m).2 (cl x hx y hy ne)

omit [LinearOrder V] in
theorem shape_same_part (shape : CoreShape G W d q s i) {x y : V} (hx : x ∈ W)
    (hy : y ∈ part G W i x) : part G W i y = part G W i x := by
  have yw := (mem_filter.mp hy).1
  exact Subset.antisymm (fun a h => shape.2.2.1 x hx y hy a h)
    (fun a h => shape.2.2.1 y yw x (part_swap G hx hy) a h)

theorem shape_fresh (shape : CoreShape G W d q s i) {x : V} (hx : x ∈ W) :
    (W.card:ℤ) - (part G W i x).card ≤ (fresh G (W.erase x) x).card := by
  let D := W \ part G W i x
  have good (a : V) (ha : a ∈ D) : G.adj x a ∧ G.col x a ≠ i := by
    by_contra bad
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,bad⟩)
  have inc : D.image (G.col x) ⊆ fresh G (W.erase x) x := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    obtain ⟨t,c⟩ := good a ha
    refine (fresh_mem G).mpr ⟨a,mem_erase.mpr ⟨(distinct G t).symm,(mem_sdiff.mp ha).1⟩,t,?_,rfl⟩
    intro bad
    obtain ⟨b,hb,p,hp,u,e⟩ := (mem_colors G).mp bad
    exact (shape.2.1 x hx a (mem_sdiff.mp ha).1 t c b (mem_of_mem_erase hb)
      p (mem_of_mem_erase hp) u e.symm).elim (mem_erase.mp hb).1.symm (mem_erase.mp hp).1.symm
  have inj : Set.InjOn (G.col x) ↑D := by
    intro a ha b hb e
    obtain ⟨t,c⟩ := good a ha
    have h := shape.2.1 a (mem_sdiff.mp ha).1 x hx (G.symm t)
      (by rw [G.flip]; exact c) x hx b (mem_sdiff.mp hb).1 (good b hb).1 ((G.flip _ _).trans e)
    exact h.resolve_left (distinct G t).symm
  have h := card_le_card inc
  rw [card_image_of_injOn inj] at h
  have := le_card_sdiff (part G W i x) W
  unfold D at h
  omega

theorem shape_waste (shape : CoreShape G W d q s i) (big : d+2 ≤ W.card) :
    2 ≤ waste G W := by
  have hit (T : Finset V) (sub : T ⊆ W) (sz : d < T.card) : i ∈ colors G T := by
    by_contra bad
    have h : Clean G i T := by
      intro a ha b hb ne
      have t := shape.1 a (sub ha) b (sub hb) ne
      exact ⟨t,fun e => bad ((mem_colors G).mpr ⟨a,ha,b,hb,t,e⟩)⟩
    have := shape.2.2.2.2.1 T sub h
    omega
  have abs : roots G W i = ∅ := by
    ext x
    refine ⟨fun hx => False.elim ?_,by simp⟩
    obtain ⟨m,bad⟩ := mem_filter.mp hx
    exact bad (hit (W.erase x) (erase_subset x W) (by rw [card_erase_of_mem m]; omega))
  have z := waste_item G (hit W (Subset.refl _) (by omega))
  simpa only [abs,card_empty,Nat.sub_zero] using z

/-- Evaluating the degree sum using the two allowed sizes of the classes. -/
theorem shape_degree (shape : CoreShape G W d q s i) :
    (W.card:ℤ)*W.card - (2*(q:ℤ)+1)*W.card + (d:ℤ)*q*(q+1) ≤
      ∑ x ∈ W, ((fresh G (W.erase x) x).card : ℤ) := by
  obtain ⟨J,sub,size,cover,dj⟩ := shape_partition G shape
  let A := part G W i
  have tot : (∑ a ∈ J, ((A a).card:ℤ)) = W.card := by
    rw [← Nat.cast_sum,← card_biUnion dj,cover]
  have partSum (a : V) (ha : a ∈ J) :
      ((W.card:ℤ)-(2*(q:ℤ)+1))*(A a).card + (q:ℤ)*(q+1) ≤
      ∑ x ∈ A a, ((fresh G (W.erase x) x).card : ℤ) := by
    have r := shape.2.2.2.1 a (sub ha)
    have z : (A a).card = q ∨ (A a).card = q+1 := by
      unfold A
      split at r <;> omega
    have t (x : V) (hx : x ∈ A a) :
        (W.card:ℤ) - (A a).card ≤ (fresh G (W.erase x) x).card := by
      have h := shape_fresh G shape (show x ∈ W from (mem_filter.mp hx).1)
      rw [shape_same_part G shape (sub ha) hx] at h
      exact h
    have h := sum_le_sum (s := A a) t
    rw [sum_const,nsmul_eq_mul] at h
    apply le_trans _ h
    rcases z with e | e <;> rw [e] <;> push_cast <;> exact le_of_eq (by ring)
  have h := sum_le_sum (s := J) partSum
  rw [← sum_biUnion dj,cover,sum_add_distrib,← mul_sum,tot,sum_const,nsmul_eq_mul,size] at h
  linarith only [h]

theorem shape_score (hd : 2 ≤ d) (hq : d+6 ≤ W.card/d)
    (shape : CoreShape G W d (W.card/d) (W.card%d) i) : score G W = tur d W.card+1 := by
  have hd0 : 0 < d := by omega
  have big : d+2 ≤ W.card := by have := Nat.div_le_self W.card d; omega
  have w := shape_waste G shape big
  have de := shape_degree G shape
  have sum := loss_total G W
  have eq (x : V) (hx : x ∈ W) : score G W - score G (W.erase x) =
      ((fresh G (W.erase x) x).card:ℤ) := by
    have full : Complete G (W.erase x) :=
      fun a ha b hb => shape.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    have palette : colors G W = colors G (W.erase x) ∪ fresh G (W.erase x) x := by
      ext j
      rw [mem_union,fresh_mem,mem_colors,mem_colors]
      constructor
      · rintro ⟨a,ha,b,hb,t,rfl⟩
        by_cases h : G.col a b ∈ colors G (W.erase x)
        · exact Or.inl ((mem_colors G).mp h)
        by_cases a' : a = x
        · subst a
          exact Or.inr ⟨b,mem_erase.mpr ⟨(distinct G t).symm,hb⟩,t,h,rfl⟩
        by_cases b' : b = x
        · subst b
          rw [G.flip] at h ⊢
          exact Or.inr ⟨a,mem_erase.mpr ⟨a',ha⟩,G.symm t,h,rfl⟩
        exact Or.inl ⟨a,mem_erase.mpr ⟨a',ha⟩,b,mem_erase.mpr ⟨b',hb⟩,t,rfl⟩
      rintro (⟨a,ha,b,hb,t,e⟩|⟨b,hb,t,_,e⟩)
      · exact ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,t,e⟩
      exact ⟨x,hx,b,mem_of_mem_erase hb,t,e⟩
    have dj : Disjoint (colors G (W.erase x)) (fresh G (W.erase x) x) := by
      apply disjoint_left.mpr
      intro j hj f
      obtain ⟨a,_,_,bad,rfl⟩ := (fresh_mem G).mp f
      exact bad hj
    unfold score
    rw [palette,card_union_of_disjoint dj,no_holes G shape.1,no_holes G full]
    omega
  rw [sum_congr rfl eq] at sum
  apply le_antisymm (single_clique G hd (shape_free G shape))
  have form := tur_eval (q := W.card/d) hd0 (Nat.mod_lt W.card hd0).le
  have e : (d:ℤ)*(W.card/d:ℕ)+(W.card%d:ℕ) = (W.card:ℤ) := by
    exact_mod_cast Nat.div_add_mod W.card d
  rw [Nat.div_add_mod,e] at form
  linarith only [form,sum,de,show (2:ℤ) ≤ waste G W by omega]

theorem no_cliques_of_free_core (sub : W ⊆ S) (sz : W.card+k=S.card)
    (hf : Free (Bright G) (d+2) W) : ¬HasTiles (Bright G) (d+2) S (k+1) := by
  have hit {j : ℕ} {H : Finset V} (t : Tiles (Bright G) (d+2) j H) :
      j ≤ (H \ W).card := by
    induction t with
    | nil => omega
    | @add j H J _ size b dis ih =>
      have inc : H \ W ⊂ (J ∪ H) \ W := by
        refine ⟨sdiff_subset_sdiff subset_union_right (Subset.refl _),?_⟩
        intro back
        apply hf J _ size b
        intro v hv
        by_contra out
        exact disjoint_left.mp dis hv
          (mem_sdiff.mp (back (mem_sdiff.mpr ⟨mem_union_left _ hv,out⟩))).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card inc))
  rintro ⟨H,hs,t⟩
  have h := (hit t).trans (card_le_card (sdiff_subset_sdiff hs (Subset.refl _)))
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Every coloring described by the extremal structure avoids the clique
packing and reaches the precise score, including all exterior colors. -/
theorem shape_sufficient (hd : 2 ≤ d) (hq : d+6 ≤ W.card/d) (sub : W ⊆ S)
    (sz : W.card+k=S.card) (full : Complete G S)
    (shape : CoreShape G W d (W.card/d) (W.card%d) i)
    (outer : let D := edges G S \ edges G W
             let c := fun p : V × V => G.col p.1 p.2
             Set.InjOn c ↑D ∧ Disjoint (D.image c) (colors G W)) :
    ¬HasTiles (Bright G) (d+2) S (k+1) ∧ score G S = boundR d k S.card := by
  refine ⟨no_cliques_of_free_core G sub sz (shape_free G shape),?_⟩
  let D := edges G S \ edges G W
  let c := fun p : V × V => G.col p.1 p.2
  have inc : edges G W ⊆ edges G S := by
    intro p hp
    simp only [edges,pairs,mem_filter,mem_product] at hp ⊢
    exact ⟨⟨⟨sub hp.1.1.1,sub hp.1.1.2⟩,hp.1.2⟩,hp.2⟩
  have eq : colors G S = D.image c ∪ colors G W := by
    change (edges G S).image c = D.image c ∪ (edges G W).image c
    rw [← image_union,sdiff_union_of_subset inc]
  have col : (colors G S).card = D.card + (colors G W).card := by
    rw [eq,card_union_of_disjoint outer.2,card_image_of_injOn outer.1]
  have diff : D.card + (edges G W).card = (edges G S).card := card_sdiff_add_card_eq_card inc
  have a := total_pairs G S
  have b := total_pairs G W
  have h := shape_score G hd hq shape
  have := no_holes G full
  have := no_holes G shape.1
  unfold boundR
  rw [show S.card-k=W.card by omega]
  unfold score at h ⊢
  omega

end Pack

