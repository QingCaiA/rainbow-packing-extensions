import Pack.Example
import Pack.Mixed

namespace Pack
open Finset
open scoped Classical

variable {d k n l : ℕ}

/-- For every order with a nonempty inner palette, the canonical construction
has exactly its claimed score, without a packing-size condition. -/
theorem model_score_eq (hd : 2 ≤ d) (hn : d < n-k) :
    score (model d (n-k)) (range n) = boundR d k n := by
  have upper (a : ℕ) (ha : n-k ≤ a) :
      score (model d (n-k)) (range a) ≤
        (a.choose 2 : ℤ) - ((n-k).choose 2 : ℤ) + tur d (n-k) + 1 := by
    induction a,ha using Nat.le_induction with
    | base =>
      have start := single_clique (model d (n-k)) hd (model_free (by omega) (n-k))
      simpa using start
    | succ a _ ih =>
      have step := erase_cost (model d (n-k))
        (show a ∈ range (a+1) from mem_range.mpr (by omega))
      rw [card_range,range_add_one,erase_insert (not_mem_range_self)] at step
      rw [range_add_one,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]
      omega
  exact le_antisymm (upper n (Nat.sub_le _ _)) (model_lower hd hn)

/-- The initial four vertices form a clique. Vertex 4 joins exactly 0,1,2. -/
noncomputable def almostFive (i : ℕ) := range (min i 3)

theorem almostFive_edges (i : ℕ) (hi : i < 4) :
    almostFive i = range i ∧ almostFive 4 = range 3 := by
  unfold almostFive
  rw [min_eq_left (show i ≤ 3 by omega)]
  exact ⟨rfl,rfl⟩

/-- Split the common colour of the bipartite model into two, one per part. -/
noncomputable def splitModel (l : ℕ) : Graph ℕ where
  adj i j := i ≠ j
  symm h := Ne.symm h
  loop _ := not_not.mpr rfl
  col i j := if max i j < l ∧ i%2 = 1 ∧ j%2 = 1 then 0 else (model 2 l).col i j + 1
  flip i j := by
    simp only [max_comm i j,(model 2 l).flip i j,and_comm (a := i%2 = 1)]

theorem split_palette (hl : 4 ≤ l) (hn : l ≤ n) :
    colors (splitModel l) (range n) =
      insert 0 ((colors (model 2 l) (range n)).image Nat.succ) := by
  have pair (x y : ℕ) (hx : x < n) (hy : y < n) (ne : x ≠ y) :
      (splitModel l).col x y ∈ colors (splitModel l) (range n) :=
    (mem_colors _).mpr ⟨x,mem_range.mpr hx,y,mem_range.mpr hy,ne,rfl⟩
  have zero : 0 ∈ colors (splitModel l) (range n) := by
    have h := pair 1 3 (by omega) (by omega) (by omega)
    simpa [splitModel,show 1 < l by omega,show 3 < l by omega] using h
  have one : 1 ∈ colors (splitModel l) (range n) := by
    have h := pair 0 2 (by omega) (by omega) (by omega)
    simpa [splitModel,model,show 0 < l by omega,show 2 < l by omega] using h
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,y,hy,ad,rfl⟩ := (mem_colors _).mp hc
    by_cases odd : max x y < l ∧ x%2 = 1 ∧ y%2 = 1
    · simp only [splitModel,if_pos odd,mem_insert_self]
    simp only [splitModel,if_neg odd]
    exact mem_insert_of_mem (mem_image.mpr
      ⟨_,(mem_colors _).mpr ⟨x,hx,y,hy,ad,rfl⟩,rfl⟩)
  intro hc
  rcases mem_insert.mp hc with rfl|img
  · exact zero
  obtain ⟨v,hv,rfl⟩ := mem_image.mp img
  obtain ⟨x,hx,y,hy,ad,rfl⟩ := (mem_colors _).mp hv
  by_cases odd : max x y < l ∧ x%2 = 1 ∧ y%2 = 1
  · have e : (model 2 l).col x y = 0 := by
      simp only [model,if_pos (And.intro odd.1 (odd.2.1.trans odd.2.2.symm))]
    rw [e]
    exact one
  have same := pair x y (mem_range.mp hx) (mem_range.mp hy) ad
  simpa only [splitModel,if_neg odd] using same

theorem split_score (hn : 4 ≤ n-k) :
    score (splitModel (n-k)) (range n) = boundR 2 k n + 1 := by
  have old := model_score_eq (by omega : 2 ≤ 2) (show 2 < n-k by omega)
  have full : Complete (splitModel (n-k)) (range n) := fun _ _ _ _ h => h
  have nz : 0 ∉ (colors (model 2 (n-k)) (range n)).image Nat.succ := by simp
  unfold score at old ⊢
  rw [no_holes _ (model_complete 2 (n-k) _)] at old
  rw [no_holes _ full,split_palette hn (Nat.sub_le _ _),
    card_insert_of_not_mem nz, card_image_of_injective _ Nat.succ_injective]
  omega

theorem split_free (l : ℕ) : Free (CopyOn (splitModel l) 5 almostFive) 5 (range l) := by
  rintro J sub _ ⟨f,rfl,_,_,colorsInj⟩
  have inside (i : ℕ) (hi : i < 5) : f i < l :=
    mem_range.mp (sub (mem_image_of_mem f (mem_range.mpr hi)))
  have same (i j : ℕ) (hi : i < 5) (hj : j < 5) (h : f i%2 = f j%2) :
      (splitModel l).col (f j) (f i) = if f i%2 = 1 then 0 else 1 := by
    simp [splitModel,model,inside i hi,inside j hj,← h]
  have triple (i j p : ℕ) (ij : i < j) (jp : j < p) (hp : p < 5)
      (a : f i%2 = f j%2) (b : f i%2 = f p%2) : False := by
    have hj : j < 5 := by omega
    have hi : i < 5 := by omega
    have m : i ∈ almostFive j := mem_range.mpr (by omega : i < min j 3)
    have q : i ∈ almostFive p := mem_range.mpr (by omega : i < min p 3)
    exact jp.ne (colorsInj j hj i m p hp i q
      ((same i j hi hj a).trans (same i p hi hp b).symm)).1
  have h012 := triple 0 1 2 (by omega) (by omega) (by omega)
  have h013 := triple 0 1 3 (by omega) (by omega) (by omega)
  have h014 := triple 0 1 4 (by omega) (by omega) (by omega)
  have h023 := triple 0 2 3 (by omega) (by omega) (by omega)
  have h024 := triple 0 2 4 (by omega) (by omega) (by omega)
  have h123 := triple 1 2 3 (by omega) (by omega) (by omega)
  have h124 := triple 1 2 4 (by omega) (by omega) (by omega)
  by_cases h : f 0%2 = f 1%2
  · have n₂ : f 0%2 ≠ f 2%2 := h012 h
    have n₃ : f 0%2 ≠ f 3%2 := h013 h
    have n₄ : f 0%2 ≠ f 4%2 := h014 h
    exact triple 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h' : f 0%2 = f 2%2
  · have n₃ : f 0%2 ≠ f 3%2 := h023 h'
    have n₄ : f 0%2 ≠ f 4%2 := h024 h'
    exact triple 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h12 : f 1%2 = f 2%2 := by omega
  have n₃ : f 1%2 ≠ f 3%2 := h123 h12
  have n₄ : f 1%2 ≠ f 4%2 := h124 h12
  exact triple 0 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One extra permitted core neighbour in dimension two defeats the original
score bound at every order with at least four nonspecial vertices. -/
theorem too_wide_two (hn : 4 ≤ n-k) :
    let F := splitModel (n-k)
    Complete F (range n) ∧ score F (range n) = boundR 2 k n + 1 ∧
      ¬Mixed F (range n) (fun _ : Fin (k+1) => 5) (fun _ => almostFive) := by
  let F := splitModel (n-k)
  refine ⟨fun _ _ _ _ h => h,split_score hn,?_⟩
  have count {s : ℕ} {H : Finset ℕ} (p : Tiles (CopyOn F 5 almostFive) 5 s H) :
      s ≤ (H \ range (n-k)).card := by
    induction p with
    | nil => omega
    | @add j H J _ sz b dis ih =>
      have inc : H \ range (n-k) ⊂ (J ∪ H) \ range (n-k) := by
        refine ⟨sdiff_subset_sdiff subset_union_right (Subset.refl _),?_⟩
        intro bad
        apply split_free (n-k) J _ sz b
        intro v hv
        by_contra nv
        exact disjoint_left.mp dis hv
          (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨mem_union_left _ hv,nv⟩))).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card inc))
  rintro ⟨f,rows,sep⟩
  obtain ⟨H,sub,t⟩ := tiles_of_indexed (P := CopyOn F 5 almostFive) (r := 5) f rows sep
  have hh := (count t).trans (card_le_card (sdiff_subset_sdiff sub (Subset.refl _)))
  rw [card_sdiff (range_mono (Nat.sub_le n k)),card_range,card_range] at hh
  omega

end Pack
