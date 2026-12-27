import Pack.BatchDefs

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V} {t : ℕ}

def Lines (S J B : Finset V) (R : V → Finset V) : Prop :=
  ∀ x ∈ J, (R x ⊆ S) ∧ Disjoint (R x) B ∧
    (∀ y ∈ R x, G.adj y x ∧ G.col y x ∉ colors G (S.erase x) ∧
      G.col y x ∉ colors G J) ∧ Set.InjOn (fun y => G.col y x) ↑(R x)

theorem get_lines (js : J ⊆ S)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x)) (B : Finset V) :
    ∃ R, Lines G S J B R ∧ ∀ x ∈ J, S.card ≤ (R x).card + (t+J.card+B.card) := by
  let X (x : V) := (star_select G (S.erase x) x).choose
  have hx (x : V) : Star G (S.erase x) x (X x) ∧
      (X x).card = (fresh G (S.erase x) x).card := (star_select G (S.erase x) x).choose_spec
  let old (x : V) := (X x).filter fun y => G.col x y ∈ J.image (G.col x)
  let R (x : V) := (X x \ old x) \ B
  have sub (x : V) : R x ⊆ X x := sdiff_subset.trans sdiff_subset
  have inj (x : V) : Set.InjOn (G.col x) ↑(X x) :=
    fun a ha b hb e => of_not_not fun ne => (hx x).1.2.2 a ha b hb ne e
  refine ⟨R,?_,?_⟩
  · intro x xj
    refine ⟨(sub x).trans ((hx x).1.1.trans (erase_subset _ _)),
      disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2),?_,?_⟩
    · intro y hy
      obtain ⟨ad,sat⟩ := (hx x).1.2.1 y (sub x hy)
      rw [G.flip]
      refine ⟨G.symm ad,sat,?_⟩
      intro h
      obtain ⟨a,ha,b,hb,ab,e⟩ := (mem_colors G).mp h
      have root : x ∈ roots G S (G.col x y) := mem_filter.mpr ⟨js xj,sat⟩
      apply (mem_sdiff.mp (mem_sdiff.mp hy).1).2
      refine mem_filter.mpr ⟨sub x hy,?_⟩
      rcases root_end G root (js ha) (js hb) ab e with rfl|rfl
      · exact mem_image.mpr ⟨b,hb,e⟩
      exact mem_image.mpr ⟨a,ha,(G.flip _ _).trans e⟩
    intro a ha b hb e
    exact inj x (sub x ha) (sub x hb) ((G.flip x a).trans (e.trans (G.flip b x)))
  intro x xj
  have inc : (old x).image (G.col x) ⊆ J.image (G.col x) := by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hy).2
  have small := (card_le_card inc).trans card_image_le
  have os : old x ⊆ X x := filter_subset _ _
  rw [card_image_of_injOn ((inj x).mono os)] at small
  have cover : X x ⊆ R x ∪ old x ∪ B := by
    intro y hy
    by_cases m : y ∈ B
    · exact mem_union_right _ m
    by_cases p : y ∈ old x
    · exact mem_union_left _ (mem_union_right _ p)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,p⟩,m⟩))
  have := (card_le_card cover).trans (card_union_le _ _)
  have := card_union_le (R x) (old x)
  have := (hx x).2
  have := score_erase G (js xj)
  have := loss x (js xj)
  omega

theorem spoke_eq {R : V → Finset V} (lines : Lines G S J B R)
    (jb : J ⊆ B) (js : J ⊆ S) {x z y v : V} (xj : x ∈ J) (zj : z ∈ J)
    (hy : y ∈ R x) (hv : v ∈ R z) (eq : G.col y x = G.col v z) :
    y = v ∧ x = z := by
  have e : x = z := by
    by_contra ne
    have vx : v ≠ x := fun u => disjoint_left.mp (lines z zj).2.1 hv (u.symm ▸ jb xj)
    exact ((lines x xj).2.2.1 y hy).2.1 ((mem_colors G).mpr
      ⟨v,mem_erase.mpr ⟨vx,(lines z zj).1 hv⟩,z,mem_erase.mpr ⟨Ne.symm ne,js zj⟩,
        ((lines z zj).2.2.1 v hv).1,eq.symm⟩)
  subst z
  exact ⟨(lines x xj).2.2.2 hy hv eq,rfl⟩

end Pack
