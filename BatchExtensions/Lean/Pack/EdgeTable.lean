import Pack.Reading
import Pack.MainResult

namespace Pack.Reading
open Finset
variable {n d k r w : ℕ} {C : Type*} [DecidableEq C]
  {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

/-- Only labels in the image of the actual edge set need names. -/
noncomputable def rename (A : Finset C) (c : C) : ℕ :=
  if h : c ∈ A then ((equivFinOfCardEq (show A.card = A.card from rfl)) ⟨c,h⟩).val
  else A.card

theorem rename_inj (A : Finset C) : Set.InjOn (rename A) ↑A := by
  intro c hc b hb e
  change c ∈ A at hc
  change b ∈ A at hb
  simp only [rename,dif_pos hc,dif_pos hb] at e
  exact congrArg Subtype.val
    ((equivFinOfCardEq (show A.card = A.card from rfl)).injective (Fin.ext e))

noncomputable def table (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → C) : Graph (Fin n) where
  adj u v := canonical u v ∈ E
  symm := by
    intro u v h
    simpa only [canonical,min_comm v u,max_comm v u] using h
  loop := by
    intro u h
    have ne := hE _ h
    simp [canonical] at ne
  col u v := rename (E.image label) (label (canonical u v))
  flip := by
    intro u v
    simp only [canonical,min_comm v u,max_comm v u]

theorem table_counts (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → C) :
    edges (table E hE label) univ = E ∧
    (colors (table E hE label) univ).card = (E.image label).card := by
  have eq : edges (table E hE label) univ = E := by
    ext p
    simp only [edges,pairs,mem_filter,mem_product,mem_univ,true_and]
    constructor
    · rintro ⟨h,h'⟩
      change canonical p.1 p.2 ∈ E at h'
      simpa [canonical,min_eq_left h.le,max_eq_right h.le] using h'
    intro h
    have l := hE p h
    refine ⟨l,?_⟩
    change canonical p.1 p.2 ∈ E
    simpa [canonical,min_eq_left l.le,max_eq_right l.le] using h
  have pal : colors (table E hE label) univ = (E.image label).image (rename (E.image label)) := by
    unfold colors
    rw [eq,image_image]
    apply image_congr
    intro p hp
    have l := hE _ hp
    simp only [table,canonical,min_eq_left l.le,max_eq_right l.le,Function.comp_apply,Prod.mk.eta]
  exact ⟨eq, by rw [pal,card_image_of_injOn (rename_inj _)]⟩

theorem mixed_maps (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → C) (pack : Mixed (table E hE label) univ a P) :
    ∃ f : Fin (k+1) → ℕ → Fin n,
      (∀ i, (∀ x, x < a i → ∀ y, y < a i → f i x = f i y → x=y) ∧
        (∀ x, x < a i → ∀ y ∈ P i x, canonical (f i x) (f i y) ∈ E) ∧
        ∀ x, x < a i → ∀ y ∈ P i x, ∀ u, u < a i → ∀ v ∈ P i u,
          label (canonical (f i x) (f i y)) = label (canonical (f i u) (f i v)) →
          x=u ∧ y=v) ∧
      ∀ i j, i ≠ j → ∀ x, x < a i → ∀ y, y < a j → f i x ≠ f j y := by
  obtain ⟨T,inside,sep⟩ := pack
  letI : DecidableEq (Fin n) := LinearOrder.toDecidableEq
  have ex (i : Fin (k+1)) := (inside i).2.2
  let f (i : Fin (k+1)) := (ex i).choose
  have row (i : Fin (k+1)) : (range (a i)).image (f i) = T i ∧
      Realizes (table E hE label) (a i) (P i) (f i) := (ex i).choose_spec
  refine ⟨f,?_,?_⟩
  · intro i
    obtain ⟨inj,adj,col⟩ := (row i).2
    refine ⟨fun x hx y hy => inj (mem_range.mpr hx) (mem_range.mpr hy),adj,?_⟩
    intro x hx y hy u hu v hv eq
    exact col x hx y hy u hu v hv (congrArg (rename (E.image label)) eq)
  intro i j ne x hx y hy eq
  have mem (l : Fin (k+1)) (z : ℕ) (hz : z < a l) : f l z ∈ T l :=
    (row l).1 ▸ mem_image_of_mem (f l) (mem_range.mpr hz)
  exact disjoint_left.mp (sep i j ne) (mem i x hx) (eq.symm ▸ mem j y hy)

/-- A literal, non-induced embedding into the supplied edge table, with
    arbitrary labels and no color comparison across different copies. -/
theorem mixed_edge_list (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → C) (hd : 2 ≤ d)
    (fit : ∀ i, d+2 ≤ a i ∧ a i ≤ r ∧ (∀ x, x < d+2 → P i x = range x) ∧
      (∀ x, d+2 ≤ x → x < a i → P i x ⊆ range x ∧ (P i x).card ≤ d-1))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ n)
    (hc : 2*(n.choose 2:ℤ) - ((n-k).choose 2:ℤ) + tur d (n-k) + 1 <
      (E.card:ℤ)+(E.image label).card) :
    ∃ f : Fin (k+1) → ℕ → Fin n,
      (∀ i, (∀ x, x < a i → ∀ y, y < a i → f i x = f i y → x=y) ∧
        (∀ x, x < a i → ∀ y ∈ P i x, canonical (f i x) (f i y) ∈ E) ∧
        ∀ x, x < a i → ∀ y ∈ P i x, ∀ u, u < a i → ∀ v ∈ P i u,
          label (canonical (f i x) (f i y)) = label (canonical (f i u) (f i v)) →
          x=u ∧ y=v) ∧
      ∀ i j, i ≠ j → ∀ x, x < a i → ∀ y, y < a j → f i x ≠ f j y := by
  have sz : (univ : Finset (Fin n)).card = n := by simp
  apply mixed_maps E hE label
  apply force_mixed (table E hE label) hd (show ∀ i, Fits d r (a i) (P i) from fit) budget
    (by rwa [sz])
  obtain ⟨eq,ce⟩ := table_counts E hE label
  rw [sz,eq,ce]
  unfold boundR
  omega

end Pack.Reading

