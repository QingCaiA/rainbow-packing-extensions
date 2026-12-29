import Complete

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V}
  {X : V → Finset V} {a b d : ℕ}

/-- If a fixed clique has the only possible obstruction, two new pairs
produce a clique outside the obstruction, avoiding all reserved vertices. -/
theorem switch (raw : Raw G S X) (hd : 2 ≤ d)
    (js : J ⊆ S) (jb : Disjoint J B) (jc : J.card = d+2) (br : Bright G J)
    (slack : d*b ≤ S.card+a) (db : S.card ≤ d*b)
    (area : (d+2)*(d+2)+B.card ≤ 6*a) (cap : J.card+J.card+B.card ≤ a)
    (large : ∀ v ∈ S, (S \ X v).card+(gap G S v).card ≤ b)
    (big : 100*((d+2)*(d+2))*a < b) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = d+2 ∧ Bright G U ∧
      ¬ Fault U (fun v => S \ X v) b a := by
  let D (v : V) := S \ X v
  by_cases h : Fault J D b a
  case neg => exact ⟨J,js,jb,jc,br,h⟩
  obtain ⟨T,tj,tc,almost,tiny,close⟩ := h
  obtain ⟨x,xj,xt⟩ := exists_mem_not_mem_of_card_lt_card (show T.card < J.card by omega)
  have xb : x ∉ B := disjoint_left.mp jb xj
  have near : b ≤ (D x).card+3*a := almost x xj
  have gapx : (gap G S x).card ≤ 3*a := by
    have l := large x (js xj)
    unfold D at near
    omega
  -- Force all spokes into the complement of J as well.
  let C := J ∪ B
  obtain ⟨A,ln,ca⟩ := cleared G raw js C
  let E (v : V) := S \ A v
  have triple (u : V) (ut : u ∈ T) : (E u ∩ D x).card ≤ 3*a := by
    obtain ⟨sub,c⟩ := ca u (tj ut)
    have upper : (E u).card ≤ (D u).card + a := by
      -- The clique-colour deletion uses at most |J| more places.
      have := card_union_le J B
      unfold C at c
      unfold D E
      omega
    have inc : D u ∪ (E u ∩ D x) ⊆ E u := union_subset
      (sdiff_subset_sdiff (Subset.refl S) sub) inter_subset_left
    have lower := card_le_card inc
    have ov := card_union_add_card_inter (D u) (E u ∩ D x)
    have z := card_le_card (show D u ∩ (E u ∩ D x) ⊆ D x ∩ D u from
      fun _ hv => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).2).2,(mem_inter.mp hv).1⟩)
    have f := tiny x (mem_sdiff.mpr ⟨xj,xt⟩) u (tj ut) (fun e => xt (e.symm ▸ ut))
    omega
  let bad := (T.biUnion E ∩ D x) ∪ (C ∪ gap G S x)
  let Y := D x \ bad
  have sub : Y ⊆ D x := sdiff_subset
  have ys : Y ⊆ S := sub.trans sdiff_subset
  have yl : b ≤ Y.card+16*a := by
    have e := cap_meets triple
    rw [tc] at e
    have c : C.card ≤ a := (card_union_le _ _).trans (by omega)
    have m : bad.card ≤ 13*a := (card_union_le _ _).trans (by
      have := card_union_le C (gap G S x)
      omega)
    have inc : D x ⊆ Y ∪ bad := by
      intro w hw
      by_cases g : w ∈ bad
      · exact mem_union_right _ g
      exact mem_union_left _ (mem_sdiff.mpr ⟨hw,g⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    omega
  have valid (v : V) (vy : v ∈ Y) :
      v ∉ J ∧ v ∉ B ∧ G.adj v x ∧ ∀ i ∈ T, v ∈ A i := by
    have out := (mem_sdiff.mp vy).2
    have vc : v ∉ C := fun h => out (mem_union_right _ (mem_union_left _ h))
    have vj : v ∉ J := fun h => vc (mem_union_left _ h)
    refine ⟨vj,fun h => vc (mem_union_right _ h),?_,?_⟩
    · apply G.symm
      apply Classical.byContradiction
      intro no
      exact out (mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨ys vy,fun e => vj (e.symm ▸ xj),no⟩)))
    intro i hi
    apply Classical.byContradiction
    intro no
    exact out (mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr
      ⟨i,hi,mem_sdiff.mpr ⟨ys vy,no⟩⟩,sub vy⟩))
  have diag (v : V) (vs : v ∈ S) : v ∈ D v :=
    mem_sdiff.mpr ⟨vs,fun w => (mem_erase.mp ((raw v).1.1 w)).1 rfl⟩
  have cost (v : V) (vs : v ∈ S) : (D v).card ≤ b :=
    (Nat.le_add_right _ _).trans (large v vs)
  have bg : 100*a < b := lt_of_le_of_lt (Nat.mul_le_mul_right a
    (Nat.le_mul_of_pos_right 100 (by positivity))) big
  have pos : 0 < a := by omega
  rcases find_pair ys sub yl db (fun v hv => ⟨sdiff_subset,cost v hv⟩)
    (js xj) diag big with ⟨y,hy,pair⟩|⟨y,hy,z,hz,zy,pair⟩
  · obtain ⟨yj,yb,yx,hit⟩ := valid y hy
    obtain ⟨K,kt,kc,avoid⟩ := dodge G br tj tc xj xt (G.col y x)
    have kj := kt.trans tj
    have xk : x ∉ K := fun k => xt (kt k)
    have four := fourth G ln subset_union_left js kj xk (js xj) (ys hy) yj
      (fun i h => hit i (kt h)) (.inl xj)
      (shrink G br (insert_subset xj kj)) yx avoid
    exact repair G raw hd (kj.trans js) (Disjoint.mono_left kj jb) kc (js xj)
      (ys hy) xb yb xk (fun k => yj (kj k)) (distinct G yx) four pos slack area cost bg
      (fun u hu v hv => close u (kt hu) v (kt hv)) pair
  obtain ⟨yj,yb,_,hit⟩ := valid y hy
  obtain ⟨zj,zb,_,other⟩ := valid z hz
  obtain ⟨K,kt,kc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
  have kj := kt.trans tj
  have zrow : z ∈ X y := by
    apply Classical.byContradiction
    intro no
    exact zy (mem_sdiff.mpr ⟨ys hz,no⟩)
  have four := fourth_outside G ln subset_union_left js kj (ys hy) yj (ys hz) zj
    (fun i h => hit i (kt h)) (fun i h => other i (kt h)) br raw zrow
  exact repair G raw hd (kj.trans js) (Disjoint.mono_left kj jb) kc (ys hy)
    (ys hz) yb zb (fun k => yj (kj k)) (fun k => zj (kj k))
    (mem_erase.mp ((raw y).1.1 zrow)).1 four pos slack area cost bg
    (fun u hu v hv => close u (kt hu) v (kt hv)) pair

end Pack.Blocks
