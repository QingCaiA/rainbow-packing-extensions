/- Row filtering adapted from Pack.Representatives, QingCaiA (Zenodo 25684633), MIT. -/
import Savings
namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V} {t : ℕ}
  {X : V → Finset V}

def Raw (S : Finset V) (X : V → Finset V) : Prop :=
  ∀ x : V, Star G (S.erase x) x (X x) ∧
    (X x).card = (fresh G (S.erase x) x).card

theorem choose_raw (S : Finset V) : ∃ X, Raw G S X := by
  exact ⟨fun x => (star_select G (S.erase x) x).choose,
    fun x => (star_select G (S.erase x) x).choose_spec⟩

theorem raw_bound (hx : Raw G S X)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x)) :
    ∀ x ∈ S, (S \ X x).card+(gap G S x).card ≤ t := by
  intro x xs
  have sub := (hx x).1.1.trans (erase_subset _ _)
  have := card_sdiff_add_card_eq_card sub
  have := (hx x).2
  have := score_erase G xs
  have := loss x xs
  omega

theorem cleared (hx : Raw G S X) (js : J ⊆ S) (B : Finset V) :
    ∃ R, Lines G S J B R ∧ ∀ x ∈ J, R x ⊆ X x ∧
      (S \ R x).card ≤ (S \ X x).card+J.card+B.card := by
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
  have rx := sub x
  have xs := (hx x).1.1.trans (erase_subset _ _)
  have := card_sdiff_add_card_eq_card (rx.trans xs)
  have := card_sdiff_add_card_eq_card xs
  exact ⟨rx,by omega⟩

theorem clean_columns (hx : Raw G S X) (js : J ⊆ S)
    (room : (J.biUnion fun v => S \ X v).card + J.card*J.card + B.card < S.card)
    (jb : J ⊆ B) :
    ∃ y ∈ S, y ∉ B ∧ Star G J y J := by
  obtain ⟨R,lines,cut⟩ := cleared G hx js ∅
  let old (x : V) := X x \ R x
  have bound (x : V) (xj : x ∈ J) : (old x).card ≤ J.card := by
    obtain ⟨rx,c⟩ := cut x xj
    have xs := (hx x).1.1.trans (erase_subset _ _)
    have := card_sdiff_add_card_eq_card (rx.trans xs)
    have := card_sdiff_add_card_eq_card xs
    have := card_sdiff_add_card_eq_card rx
    unfold old
    rw [card_empty] at c
    omega
  have cost := sum_le_sum (s := J) bound
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at cost
  let D := J.biUnion fun v => S \ X v
  have small := (card_union_le (D ∪ J.biUnion old) B).trans_lt
    ((Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans cost) _)) B.card).trans_lt room)
  obtain ⟨y,ys,out⟩ := exists_mem_not_mem_of_card_lt_card small
  have yb : y ∉ B := fun h => out (mem_union_right _ h)
  have hit (x : V) (xj : x ∈ J) : y ∈ R x := by
    by_contra h
    apply out
    apply mem_union_left
    by_cases k : y ∈ X x
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,xj,mem_sdiff.mpr ⟨k,h⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,xj,mem_sdiff.mpr ⟨ys,k⟩⟩)
  refine ⟨y,ys,yb,Subset.refl _,fun x xj => ?_,?_⟩
  · have ok := (lines x xj).2.2.1 _ (hit x xj)
    exact ⟨ok.1,ok.2.2⟩
  intro x xj z zj ne e
  have ny : y ≠ x := fun u => yb (u.symm ▸ jb xj)
  exact ((lines x xj).2.2.1 _ (hit x xj)).2.1
    ((mem_colors G).mpr ⟨y,mem_erase.mpr ⟨ny,ys⟩,z,mem_erase.mpr ⟨ne.symm,js zj⟩,
    ((lines z zj).2.2.1 _ (hit z zj)).1,e.symm⟩)

end Pack.Blocks
