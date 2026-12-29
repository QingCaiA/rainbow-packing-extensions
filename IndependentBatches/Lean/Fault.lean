import Place

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {S J Z : Finset V} {d r b a : ℕ}
  {R : V → Finset V}

/-- In the absence of two pairs, the three residual rows have almost
no hits inside the pool of the singletons. -/
theorem triple_small (hd : 2 ≤ d) (sz : J.card = d+2)
    (sing : Singles S J R r Z) (len : Z.card = d-1) (no : ¬Paired S J R r d)
    (u : V) (hu : u ∈ J \ Z) :
    (meet S R (insert u Z)).card ≤ r := by
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨uj,uz⟩ := mem_sdiff.mp hu
  let P := (J \ Z).erase u
  have sub : P ⊆ J \ Z.erase x := by
    intro v hv
    obtain ⟨vj,vz⟩ := mem_sdiff.mp (mem_erase.mp hv).2
    exact mem_sdiff.mpr ⟨vj,fun k => vz (mem_erase.mp k).2⟩
  have n : P.card = 2 := by unfold P; rw [card_erase_of_mem hu,card_sdiff sing.1]; omega
  refine no ⟨Z.erase x,⟨(erase_subset _ _).trans sing.1,fun v hv =>
    sing.2 _ (mem_erase.mp hv).2⟩,by rw [card_erase_of_mem hx]; omega,P,sub,n,?_,?_⟩
  · apply restrict_pool (sing.2 _ hx)
    intro v hv
    rcases mem_union.mp hv with t|t
    · exact mem_erase.mpr ⟨(mem_erase.mp t).1,sing.1 (mem_erase.mp t).2⟩
    obtain ⟨vj,vz⟩ := mem_sdiff.mp (mem_erase.mp t).2
    exact mem_erase.mpr ⟨fun e => vz (e.symm ▸ hx),vj⟩
  refine ⟨_,filter_subset _ _,many,?_⟩
  intro v hv y hy
  apply (mem_filter.mp hy).2 v
  obtain ⟨vj,vp⟩ := mem_sdiff.mp hv
  by_contra h
  simp only [mem_insert,not_or] at h
  exact vp (mem_erase.mpr ⟨h.1,mem_sdiff.mpr ⟨vj,h.2⟩⟩)

theorem charge (inside : ∀ x ∈ J, R x ⊆ S)
    (large : ∀ x ∈ J, S.card ≤ (R x).card+b)
    (slack : d*b ≤ S.card+a) (ra : r ≤ a) (hd : 2 ≤ d)
    {U : Finset V} (uj : U ⊆ J) (uc : U.card=d)
    (scarce : (meet S R U).card ≤ r)
    {x y : V} (xu : x ∈ U) (yu : y ∈ U) (ne : x ≠ y) :
    b ≤ (S \ R x).card+2*a ∧ ((S \ R x) ∩ (S \ R y)).card ≤ 2*a := by
  let K := (U.erase x).erase y
  have kc : K.card=d-2 := by
    unfold K
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,yu⟩),card_erase_of_mem xu,uc]
    omega
  have kj : K ⊆ J := fun _ h => uj (mem_erase.mp (mem_erase.mp h).2).2
  have mc := meet_cost large inside kj
  let X := S \ R x
  let Y := S \ R y
  have cover : meet S R K ⊆ meet S R U ∪ (X ∪ Y) := by
    intro p hp
    obtain ⟨ps,ok⟩ := mem_filter.mp hp
    by_cases h : p ∈ R x
    · by_cases g : p ∈ R y
      · refine mem_union_left _ (mem_filter.mpr ⟨ps,?_⟩)
        intro i hi
        by_cases ix : i = x
        · exact ix.symm ▸ h
        by_cases iy : i = y
        · exact iy.symm ▸ g
        exact ok i (mem_erase.mpr ⟨iy,mem_erase.mpr ⟨ix,hi⟩⟩)
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨ps,g⟩))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨ps,h⟩))
  have xy := (card_le_card cover).trans (card_union_le _ _)
  have plus : d*b = K.card*b+2*b := by rw [← Nat.add_mul,show K.card+2=d by omega]
  have xcost := card_sdiff_add_card_eq_card (inside x (uj xu))
  have ycost := card_sdiff_add_card_eq_card (inside y (uj yu))
  have := large x (uj xu)
  have := large y (uj yu)
  have := card_union_add_card_inter X Y
  change b ≤ X.card+2*a ∧ (X ∩ Y).card ≤ 2*a
  unfold X Y at *
  omega

/-- A checkable obstruction, entirely in terms of the initial (uncut) rows. -/
def Fault (J : Finset V) (D : V → Finset V) (b a : ℕ) : Prop :=
  ∃ T ⊆ J, T.card = 3 ∧
    (∀ v ∈ J, b ≤ (D v).card + 3*a) ∧
    (∀ x ∈ J \ T, ∀ y ∈ J, x ≠ y → (D x ∩ D y).card ≤ 2*a) ∧
    ∀ u ∈ T, ∀ v ∈ T, (D u ∪ D v).card ≤ b+3*a

theorem defect {D : V → Finset V} (hd : 2 ≤ d) (sz : J.card = d+2)
    (inside : ∀ x ∈ J, R x ⊆ S) (large : ∀ x ∈ J, S.card ≤ (R x).card+b)
    (ra : r ≤ a) (slack : d*b ≤ S.card+a) (big : 100*a < b)
    (room : (2*d-1)*b+2*(d+2)*r < 2*S.card)
    (trim : ∀ x ∈ J, D x ⊆ S \ R x ∧ (S \ R x).card ≤ (D x).card + a)
    (no : ¬Paired S J R r d) : Fault J D b a := by
  obtain ⟨Z,sing,len,_⟩ := (dichotomy hd sz inside large ra slack big room).resolve_left no
  let T := J \ Z
  have tc : T.card = 3 := by unfold T; rw [card_sdiff sing.1]; omega
  have tj : T ⊆ J := sdiff_subset
  have small := triple_small hd sz sing len no
  have applyC (u : V) (hu : u ∈ T) := @charge V _ S J d r b a R inside large slack ra hd
    (insert u Z) (insert_subset (tj hu) sing.1)
    (by rw [card_insert_of_not_mem (mem_sdiff.mp hu).2]; omega) (small u hu)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have pick (v : V) (vj : v ∈ J) : ∃ u ∈ T, v ∈ insert u Z := by
    by_cases vz : v ∈ Z
    · exact ⟨i,hi,mem_insert_of_mem vz⟩
    exact ⟨v,mem_sdiff.mpr ⟨vj,vz⟩,mem_insert_self _ _⟩
  refine ⟨T,tj,tc,?_,?_,?_⟩
  · intro v vj
    obtain ⟨u,hu,vu⟩ := pick v vj
    have size : (insert u Z).card = d := by rw [card_insert_of_not_mem (mem_sdiff.mp hu).2]; omega
    obtain ⟨w,hw,ne⟩ := exists_mem_not_mem_of_card_lt_card
      (show ({v} : Finset V).card < (insert u Z).card by rw [card_singleton]; omega)
    have := (applyC u hu vu hw (Ne.symm (fun h => ne (mem_singleton.mpr h)))).1
    have := (trim v vj).2
    omega
  · intro x hx y yj ne
    obtain ⟨xj,xt⟩ := mem_sdiff.mp hx
    have xz : x ∈ Z := by
      by_contra bad
      exact xt (mem_sdiff.mpr ⟨xj,bad⟩)
    obtain ⟨u,hu,yu⟩ := pick y yj
    exact (card_le_card (inter_subset_inter (trim x xj).1 (trim y yj).1)).trans
      (applyC u hu (mem_insert_of_mem xz) yu ne).2
  intro u hu v hv
  let X := meet S R Z
  let A := S \ R u
  let B := S \ R v
  have cost (w : V) (hw : w ∈ T) : (S \ R w).card ≤ b := by
    have := large w (tj hw)
    have := card_sdiff_add_card_eq_card (inside w (tj hw))
    omega
  have bound : X ⊆ (A ∩ B) ∪ (meet S R (insert u Z) ∪ meet S R (insert v Z)) := by
    intro p hp
    obtain ⟨ps,m⟩ := mem_filter.mp hp
    have inc (w : V) (pw : p ∈ R w) : p ∈ meet S R (insert w Z) := by
      refine mem_filter.mpr ⟨ps,fun i h => ?_⟩
      rcases mem_insert.mp h with rfl|h
      · exact pw
      exact m i h
    by_cases pu : p ∈ R u
    · exact mem_union_right _ (mem_union_left _ (inc u pu))
    by_cases pv : p ∈ R v
    · exact mem_union_right _ (mem_union_right _ (inc v pv))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨ps,pu⟩,mem_sdiff.mpr ⟨ps,pv⟩⟩)
  have tot := (card_le_card bound).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (small u hu) (small v hv))) _))
  have e : d*b=Z.card*b+b := by rw [← Nat.succ_mul,show Z.card.succ=d by omega]
  have k : S.card ≤ X.card + Z.card*b := meet_cost large inside sing.1
  have := card_union_add_card_inter A B
  have ca : A.card ≤ b := cost u hu
  have cb : B.card ≤ b := cost v hv
  exact (card_le_card (union_subset_union (trim u (tj hu)).1 (trim v (tj hv)).1)).trans
    (show (A ∪ B).card ≤ b+3*a by omega)

end Pack.Blocks
