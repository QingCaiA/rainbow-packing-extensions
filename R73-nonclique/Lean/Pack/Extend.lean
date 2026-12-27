import Pack.Ordered

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V}
  {d r s t : ℕ} {L : ℕ → Finset ℕ}

theorem take_seed (fit : Fits d r s L) (cp : CopyOn G s L J) :
    ∃ U ⊆ J, U.card = d+2 ∧ Bright G U := by
  classical
  obtain ⟨f,rfl,inj,ad,col⟩ := cp
  have sub := range_mono fit.1
  have inj' : Set.InjOn f ↑(range (d+2)) := inj.mono (by exact sub)
  let U := (range (d+2)).image f
  refine ⟨U,image_subset_image sub,by rw [card_image_of_injOn inj',card_range],?_⟩
  have orient (a : V) (ha : a ∈ U) (b : V) (hb : b ∈ U) (ne : a ≠ b) :
      ∃ i, i < s ∧ ∃ j ∈ L i, G.adj (f i) (f j) ∧
        ((a=f i ∧ b=f j) ∨ (a=f j ∧ b=f i)) ∧ G.col a b = G.col (f i) (f j) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have ai := mem_range.mp hi
    have aj := mem_range.mp hj
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg f e)) with h|h
    · have m : i ∈ L j := by rw [fit.2.2.1 j aj,mem_range]; exact h
      exact ⟨j,aj.trans_le fit.1,i,m,ad j (aj.trans_le fit.1) i m,Or.inr ⟨rfl,rfl⟩,G.flip _ _⟩
    have m : j ∈ L i := by rw [fit.2.2.1 i ai,mem_range]; exact h
    exact ⟨i,ai.trans_le fit.1,j,m,ad i (ai.trans_le fit.1) j m,Or.inl ⟨rfl,rfl⟩,rfl⟩
  constructor
  · intro a ha b hb ne
    obtain ⟨i,_,j,_,e,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩ := orient a ha b hb ne
    · exact e
    exact G.symm e
  intro a ha b hb ab p hp q hq pq eq
  obtain ⟨i,hi,j,hj,_,w,e⟩ := orient a ha b hb (distinct G ab)
  obtain ⟨u,hu,v,hv,_,z,c⟩ := orient p hp q hq (distinct G pq)
  obtain ⟨rfl,rfl⟩ := col i hi j hj u hu v hv (e.symm.trans (eq.trans c))
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem seed_map (fit : Fits d r s L) (sz : J.card = d+2) (br : Bright G J) :
    CopyOn G (d+2) L J := by
  let e := (equivFinOfCardEq sz).symm
  let f (i : ℕ) := if h : i < d+2 then (e ⟨i,h⟩).val else (e ⟨0,by omega⟩).val
  have at_i (i : ℕ) (hi : i < d+2) : f i = (e ⟨i,hi⟩).val := dif_pos hi
  have mem (i : ℕ) (hi : i < d+2) : f i ∈ J := (at_i i hi).symm ▸ (e ⟨i,hi⟩).property
  have inj (i : ℕ) (hi : i < d+2) (j : ℕ) (hj : j < d+2) (eq : f i = f j) : i = j := by
    rw [at_i i hi,at_i j hj] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  have adj (i : ℕ) (hi : i < d+2) (j : ℕ) (hj : j ∈ L i) : G.adj (f i) (f j) := by
    rw [fit.2.2.1 i hi,mem_range] at hj
    exact br.1 _ (mem i hi) _ (mem j (hj.trans hi)) (fun h => hj.ne' (inj i hi j (hj.trans hi) h))
  refine ⟨f,?_,fun i hi j hj => inj i (mem_range.mp hi) j (mem_range.mp hj),adj,?_⟩
  · ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem _ (mem_range.mp hi)
    intro hx
    obtain ⟨i,eq⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,(at_i _ i.isLt).trans (congrArg Subtype.val eq)⟩
  intro i hi j hj p hp q hq eq
  have a := adj i hi j hj
  have b := adj p hp q hq
  rw [fit.2.2.1 i hi,mem_range] at hj
  rw [fit.2.2.1 p hp,mem_range] at hq
  rcases both_ends G br.2 (mem i hi) (mem j (hj.trans hi)) a (mem p hp)
    (mem q (hq.trans hp)) b eq with h|h
  · exact ⟨inj _ hi _ hp h.1,inj _ (hj.trans hi) _ (hq.trans hp) h.2⟩
  have := inj _ hi _ (hq.trans hp) h.1
  have := inj _ (hj.trans hi) _ hp h.2
  omega

theorem extend_map {u : ℕ} {f : ℕ → V} {y : V} (fit : Fits d r s L)
    (hu : u < s) (old : Realizes G u L f) (im : (range u).image f = J)
    (ny : y ∉ J) (star : Star G J y ((L u).image f)) :
    CopyOn G (u+1) L (insert y J) := by
  let g (i : ℕ) := if i = u then y else f i
  have gy : g u = y := if_pos rfl
  have same {i : ℕ} (hi : i < u) : g i = f i := if_neg hi.ne
  have mem {i : ℕ} (hi : i < u) : f i ∈ J :=
    im ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  have inj : Set.InjOn g ↑(range (u+1)) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with h|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with l|rfl
    · rw [same h,same l] at e
      exact old.1 (mem_range.mpr h) (mem_range.mpr l) e
    · rw [same h,gy] at e
      exact (ny (e ▸ mem h)).elim
    · rw [gy,same l] at e
      exact (ny (e.symm ▸ mem l)).elim
    · rfl
  have before {i j : ℕ} (hi : i < u) (hj : j ∈ L i) : j < u :=
    (before_end fit (hi.trans hu) hj).trans hi
  have old_col {i j : ℕ} (hi : i < u) (hj : j ∈ L i) :
      G.col (g i) (g j) ∈ colors G J := by
    have b := before hi hj
    rw [same hi,same b]
    exact (mem_colors _).mpr ⟨_,mem hi,_,mem b,old.2.1 _ hi _ hj,rfl⟩
  have spoke {j : ℕ} (hj : j ∈ L u) : g j ∈ (L u).image f := by
    rw [same (before_end fit hu hj)]
    exact mem_image_of_mem _ hj
  have new_col {j : ℕ} (hj : j ∈ L u) : G.col (g u) (g j) ∉ colors G J := by
    rw [gy]
    exact (star.2.1 _ (spoke hj)).2
  refine ⟨g,?_,inj,?_,?_⟩
  · rw [range_add_one,image_insert,gy,← im]
    exact congrArg (insert y) (image_congr fun _ h => same (mem_range.mp h))
  · intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [same a,same (before a hj)]
      exact old.2.1 _ a _ hj
    rw [gy]
    exact (star.2.1 _ (spoke hj)).1
  intro i hi j hj p hp q hq eq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|e <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with b|z
  · rw [same a,same (before a hj),same b,same (before b hq)] at eq
    exact old.2.2 _ a _ hj _ b _ hq eq
  · subst p
    exact (new_col hq (eq ▸ old_col a hj)).elim
  · subst i
    exact (new_col hj (eq.symm ▸ old_col b hq)).elim
  subst i p
  rw [gy] at eq
  refine ⟨rfl,inj (mem_range.mpr (Nat.lt_succ_of_lt (before_end fit hu hj)))
    (mem_range.mpr (Nat.lt_succ_of_lt (before_end fit hu hq))) ?_⟩
  exact of_not_not (fun ne => star.2.2 _ (spoke hj) _ (spoke hq) ne eq)

theorem grow_one (fit : Fits d r s L)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (jb : Disjoint J B)
    (sz : J.card = d+2) (bright : Bright G J)
    (space : (d-1)*(t+r) + (B.card+r) < S.card) :
    ∃ U ⊆ S, Disjoint U B ∧ J ⊆ U ∧ U.card = s ∧ CopyOn G s L U := by
  have step (u : ℕ) (lo : d+2 ≤ u) (hi : u ≤ s) :
      ∃ U ⊆ S, Disjoint U B ∧ J ⊆ U ∧ U.card = u ∧ CopyOn G u L U := by
    induction u,lo using Nat.le_induction with
    | base => exact ⟨J,js,jb,Subset.refl _,sz,seed_map G fit sz bright⟩
    | succ u lo ih =>
      obtain ⟨U,us,ub,ju,size,f,im,old⟩ := ih (by omega)
      obtain ⟨a,c⟩ := fit.2.2.2 u lo hi
      have inc : (L u).image f ⊆ U := im ▸ image_subset_image a
      have left := Nat.mul_le_mul (card_image_le (f := f) |>.trans c)
        (Nat.add_le_add_left (show U.card ≤ r by have := fit.2.1; omega) t)
      have bound := card_union_le B U
      have := fit.2.1
      obtain ⟨y,ys,out,star⟩ := fresh_neighbor G inc (subset_union_right (s₁ := B))
        (union_subset bs us) loss (by omega)
      have ny : y ∉ U := fun h => out (mem_union_right _ h)
      refine ⟨insert y U,insert_subset ys us,?_,ju.trans (subset_insert _ _),
        by rw [card_insert_of_not_mem ny,size],extend_map G fit hi old im ny star⟩
      exact disjoint_left.mpr fun _ h m => (mem_insert.mp h).elim
        (fun e => out (mem_union_left _ (e ▸ m))) (fun v => disjoint_left.mp ub v m)
  exact step s fit.1 le_rfl

end Pack

