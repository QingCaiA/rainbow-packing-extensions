import Pack.TooWide

namespace Pack
open Finset
open scoped Classical

variable {d k n l : ℕ}

/-- A two-colour refinement of the inner palette, distinguishing residue one. -/
noncomputable def paletteModel (d l : ℕ) : Graph ℕ where
  adj i j := i ≠ j
  symm h := Ne.symm h
  loop _ := not_not.mpr rfl
  col i j := if max i j < l ∧ i%d = 1 ∧ j%d = 1 then 0 else (model d l).col i j + 1
  flip i j := by
    simp only [max_comm i j,(model d l).flip i j,and_comm (a := i%d = 1)]

theorem palette_model_colors (hd : 2 ≤ d) (hl : d+2 ≤ l) (hn : l ≤ n) :
    colors (paletteModel d l) (range n) =
      insert 0 ((colors (model d l) (range n)).image Nat.succ) := by
  have pair (x y : ℕ) (hx : x < n) (hy : y < n) (ne : x ≠ y) :
      (paletteModel d l).col x y ∈ colors (paletteModel d l) (range n) :=
    (mem_colors _).mpr ⟨x,mem_range.mpr hx,y,mem_range.mpr hy,ne,rfl⟩
  have zero : 0 ∈ colors (paletteModel d l) (range n) := by
    have h := pair 1 (d+1) (by omega) (by omega) (by omega)
    simpa [paletteModel,show 1 < l by omega,show d+1 < l by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (show 1 < d by omega)] using h
  have one : 1 ∈ colors (paletteModel d l) (range n) := by
    have h := pair 0 d (by omega) (by omega) (by omega)
    simpa [paletteModel,model,show 0 < l by omega,show d < l by omega,show d ≠ 0 by omega] using h
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,y,hy,ad,rfl⟩ := (mem_colors _).mp hc
    by_cases odd : max x y < l ∧ x%d = 1 ∧ y%d = 1
    · simp only [paletteModel,if_pos odd,mem_insert_self]
    simp only [paletteModel,if_neg odd]
    exact mem_insert_of_mem (mem_image.mpr
      ⟨_,(mem_colors _).mpr ⟨x,hx,y,hy,ad,rfl⟩,rfl⟩)
  intro hc
  rcases mem_insert.mp hc with rfl|img
  · exact zero
  obtain ⟨v,hv,rfl⟩ := mem_image.mp img
  obtain ⟨x,hx,y,hy,ad,rfl⟩ := (mem_colors _).mp hv
  by_cases odd : max x y < l ∧ x%d = 1 ∧ y%d = 1
  · have e : (model d l).col x y = 0 := by
      simp only [model,if_pos (And.intro odd.1 (odd.2.1.trans odd.2.2.symm))]
    rw [e]
    exact one
  have same := pair x y (mem_range.mp hx) (mem_range.mp hy) ad
  simpa only [paletteModel,if_neg odd] using same

theorem palette_model_score (hd : 2 ≤ d) (hn : d+2 ≤ n-k) :
    score (paletteModel d (n-k)) (range n) = boundR d k n + 1 := by
  have old := model_score_eq hd (show d < n-k by omega)
  have full : Complete (paletteModel d (n-k)) (range n) := fun _ _ _ _ h => h
  have nz : 0 ∉ (colors (model d (n-k)) (range n)).image Nat.succ := by simp
  unfold score at old ⊢
  rw [no_holes _ (model_complete d (n-k) _)] at old
  rw [no_holes _ full,palette_model_colors hd hn (Nat.sub_le _ _),
    card_insert_of_not_mem nz, card_image_of_injective _ Nat.succ_injective]
  omega


/-- One extra vertex for every one of the first d-1 omitted labels. -/
noncomputable def omissionFan (d i : ℕ) :=
  if i < d+2 then range i else (range (d+2)).erase (i-(d+2))

theorem omission_edges (d : ℕ) :
    (∀ i, i < d+2 → omissionFan d i = range i) ∧
    ∀ x, x < d-1 → d+2+x < 2*d+1 ∧ omissionFan d (d+2+x) = (range (d+2)).erase x := by
  refine ⟨fun i h => if_pos h,fun x h => ⟨by omega,?_⟩⟩
  rw [omissionFan,if_neg (by omega),Nat.add_sub_cancel_left]

theorem omission_collision (d : ℕ) (g : ℕ → ℕ) (small : ∀ i, g i < d)
    (J : Finset ℕ) (big : d < J.card) :
    ∃ i ∈ J, ∃ j ∈ J, i < j ∧ g i = g j := by
  by_contra! h
  have inc : J.image g ⊆ range d := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (small _)
  have inj : Set.InjOn g ↑J := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with left | e | right
    · exact (h _ ha _ hb left eq).elim
    · exact e
    exact (h _ hb _ ha right eq.symm).elim
  have := card_le_card inc
  rw [card_image_of_injOn inj,card_range] at this
  omega

theorem omission_free (hd : 2 ≤ d) (l : ℕ) :
    Free (CopyOn (paletteModel d l) (2*d+1) (omissionFan d)) (2*d+1) (range l) := by
  rintro J sub _ ⟨f,rfl,_,_,colorsInj⟩
  let g (i : ℕ) := f i%d
  let c (i : ℕ) := if g i = 1 then 0 else 1
  have inside (i : ℕ) (hi : i < 2*d+1) : f i < l :=
    mem_range.mp (sub (mem_image_of_mem f (mem_range.mpr hi)))
  have same (i j : ℕ) (hi : i < 2*d+1) (hj : j < 2*d+1) (h : g i = g j) :
      (paletteModel d l).col (f j) (f i) = c i := by
    unfold g at h
    simp [paletteModel,model,inside i hi,inside j hj,← h,c,g]
  have col := omission_collision d g (fun i => Nat.mod_lt _ (by omega))
  have core (i j : ℕ) (ij : i < j) (hj : j < d+2) : i ∈ omissionFan d j := by
    rw [omissionFan,if_pos hj,mem_range]
    exact ij
  have found : ∃ x y, x < d-1 ∧ x < y ∧ y < d+2 ∧ g x = g y := by
    by_contra! none
    obtain ⟨i,hi,j,hj,ij,a⟩ := col (range (d+1)) (by rw [card_range]; omega)
    rw [mem_range] at hi hj
    have ni : d-1 ≤ i := le_of_not_gt fun h => none i j h ij (by omega) a
    obtain ⟨p,hp,q,hq,pq,b⟩ := col ((range (d+2)).erase d)
      (by rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]; omega)
    rw [mem_erase,mem_range] at hp hq
    have np : d-1 ≤ p := le_of_not_gt fun h => none p q h pq (by omega) b
    have ip : i = p := by omega
    subst p
    have eq := colorsInj j (by omega) i (core _ _ ij (by omega)) q (by omega) i
      (core _ _ pq (by omega)) ((same i j (by omega) (by omega) a).trans
        (same i q (by omega) (by omega) b).symm)
    omega
  obtain ⟨x,y,hx,xy,hy,hit⟩ := found
  let w := d+2+x
  let Q := insert w ((range (d+2)).erase x)
  have out : w ∉ (range (d+2)).erase x := by
    simp [w]
  have size : Q.card = d+2 := by
    unfold Q
    rw [card_insert_of_not_mem out,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega
  have info (i : ℕ) (m : i ∈ Q) : i < 2*d+1 ∧ i ≠ x ∧ (i = w ∨ i < d+2) := by
    simp only [Q,mem_insert,mem_erase,mem_range,w] at m ⊢
    omega
  have edge (i j : ℕ) (mi : i ∈ Q) (mj : j ∈ Q) (ij : i < j) : i ∈ omissionFan d j := by
    obtain ⟨_,ix,iw⟩ := info i mi
    rcases (info j mj).2.2 with rfl|hj
    · rw [(omission_edges d).2 x hx |>.2,mem_erase,mem_range]
      exact ⟨ix,iw.resolve_left (by omega)⟩
    exact core i j ij hj
  obtain ⟨i,hi,j,hj,ij,a⟩ := col Q (by omega)
  obtain ⟨p,hp,q,hq,pq,b⟩ := col (Q.erase i) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨pi,mp⟩ := mem_erase.mp hp
  obtain ⟨_,mq⟩ := mem_erase.mp hq
  have E (u v : ℕ) (mu : u ∈ Q) (mv : v ∈ Q) (uv : u < v) (e : g u = g v) :
      c x ≠ c u := by
    intro h
    have eq := (same x y (by omega) (by omega) hit).trans
      (h.trans (same u v (info u mu).1 (info v mv).1 e).symm)
    exact (info u mu).2.1 (colorsInj y (by omega) x (core _ _ xy hy) v
      (info v mv).1 u (edge _ _ mu mv uv) eq).2.symm
  have xi := E _ _ hi hj ij a
  have xp := E _ _ mp mq pq b
  have sameColor : c i = c p := by
    unfold c at xi xp ⊢
    split_ifs at * <;> omega
  have eq := (same i j (info i hi).1 (info j hj).1 a).trans
    (sameColor.trans (same p q (info p mp).1 (info q mq).1 b).symm)
  exact pi (colorsInj j (info j hj).1 i (edge _ _ hi hj ij) q (info q mq).1 p
    (edge _ _ mp mq pq) eq).2.symm

theorem too_many_omissions (hd : 2 ≤ d) (hn : d+2 ≤ n-k) :
    let F := paletteModel d (n-k)
    Complete F (range n) ∧ score F (range n) = boundR d k n + 1 ∧
      ¬Mixed F (range n) (fun _ : Fin (k+1) => (2*d+1)) (fun _ => (omissionFan d)) := by
  let F := paletteModel d (n-k)
  refine ⟨fun _ _ _ _ h => h,palette_model_score hd hn,?_⟩
  have count {s : ℕ} {H : Finset ℕ} (p : Tiles (CopyOn F (2*d+1) (omissionFan d)) (2*d+1) s H) :
      s ≤ (H \ range (n-k)).card := by
    induction p with
    | nil => omega
    | @add j H J _ sz b dis ih =>
      have inc : H \ range (n-k) ⊂ (J ∪ H) \ range (n-k) := by
        refine ⟨sdiff_subset_sdiff subset_union_right (Subset.refl _),?_⟩
        intro bad
        apply omission_free hd (n-k) J _ sz b
        intro v hv
        by_contra nv
        exact disjoint_left.mp dis hv
          (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨mem_union_left _ hv,nv⟩))).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card inc))
  rintro ⟨f,rows,sep⟩
  obtain ⟨H,sub,t⟩ := tiles_of_indexed (P := CopyOn F (2*d+1) (omissionFan d)) (r := (2*d+1)) f rows sep
  have hh := (count t).trans (card_le_card (sdiff_subset_sdiff sub (Subset.refl _)))
  rw [card_sdiff (range_mono (Nat.sub_le n k)),card_range,card_range] at hh
  omega

end Pack
