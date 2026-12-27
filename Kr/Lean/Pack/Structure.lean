import Pack.Overlap
import Pack.Master

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

theorem enough_classes (hd : 2 ≤ d) (hk : 1 ≤ k) (ok : Enough d k n) :
    d+6 ≤ (n-k)/d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
  unfold Enough at ok
  have c : (2:ℤ) ≤ d := by omega
  have e : (1:ℤ) ≤ k := by omega
  have a : 0 ≤ 12*(d:ℤ)*(d+2)*(d+2)-4 := by
    nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-2 by omega) (sq_nonneg ((d:ℤ)+2))]
  have b := mul_nonneg a (show 0 ≤ (k:ℤ)-1 by omega)
  have p := mul_nonneg (show 0 ≤ (d:ℤ)-2 by omega) (sq_nonneg (d:ℤ))
  have h : ((d:ℤ)+6)*d+k ≤ n := by nlinarith only [p,b,ok,c,sq_nonneg ((d:ℤ)-2)]
  have z : (d+6)*d+k ≤ n := by exact_mod_cast h
  omega

theorem outer_unique (sub : U ⊆ S)
    (inc : (colors G S).card + (edges G U).card = (colors G U).card + (edges G S).card) :
    let D := edges G S \ edges G U
    let c := fun p : V × V => G.col p.1 p.2
    Set.InjOn c ↑D ∧ Disjoint (D.image c) (colors G U) := by
  let D := edges G S \ edges G U
  let c := fun p : V × V => G.col p.1 p.2
  have es : edges G U ⊆ edges G S := by
    intro p hp
    simp only [edges,pairs,mem_filter,mem_product] at hp ⊢
    exact ⟨⟨⟨sub hp.1.1.1,sub hp.1.1.2⟩,hp.1.2⟩,hp.2⟩
  have cnt : D.card + (edges G U).card = (edges G S).card := card_sdiff_add_card_eq_card es
  have all : colors G S ⊆ D.image c ∪ colors G U := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    by_cases m : p ∈ edges G U
    · exact mem_union_right _ (mem_image.mpr ⟨p,m,rfl⟩)
    exact mem_union_left _ (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,m⟩,rfl⟩)
  have h := card_le_card all
  have b := card_union_add_card_inter (D.image c) (colors G U)
  have l : (D.image c).card ≤ D.card := card_image_le
  have i : (D.image c).card = D.card := by omega
  have j : (D.image c ∩ colors G U).card = 0 := by omega
  exact ⟨card_image_iff.mp i,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp j)⟩

/-- All equality hosts in the multi-clique range. CoreShape records a
balanced equivalence relation and exactly d representatives. -/
theorem extremal_shape {m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (ok : Enough (r-2) (m-1) S.card)
    (avoid : ¬Family G S r m)
    (high : (S.card.choose 2:ℤ) + limitR r m S.card ≤
      ((edges G S).card:ℤ) + (colors G S).card) :
    Complete G S ∧ ∃ W ⊆ S, W.card+(m-1)=S.card ∧
      (∃ i, CoreShape G W (r-2) (W.card/(r-2)) (W.card%(r-2)) i) ∧
      (let D := edges G S \ edges G W
       let c := fun p : V × V => G.col p.1 p.2
       Set.InjOn c ↑D ∧ Disjoint (D.image c) (colors G W)) := by
  have hd : 2 ≤ r-2 := by omega
  have h := total_pairs G S
  have no : ¬HasTiles (Bright G) (r-2+2) S (m-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r),Nat.sub_add_cancel (by omega : 1 ≤ m),← family_iff]
    exact avoid
  have b : boundR (r-2) (m-1) S.card ≤ score G S := by
    unfold limitR at high
    unfold score
    omega
  obtain ⟨W,sub,sz,hf,e,holesEq,cnt⟩ := clique_equality G hd (Or.inr ok) no b
  have q := enough_classes hd (by omega) ok
  rw [show S.card-(m-1)=W.card by omega] at q
  obtain ⟨i,shape⟩ := one_equality G hd q (Nat.mod_lt W.card (by omega))
    (Nat.div_add_mod W.card (r-2)).symm hf e
  have zero : (holes G S).card = 0 := by rw [holesEq,no_holes G shape.1]
  have full : Complete G S := by
    intro x hx y hy xy
    by_contra na
    have empty := card_eq_zero.mp zero
    rcases lt_or_gt_of_ne xy with lt|gt
    · have m : (x,y) ∈ holes G S := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,lt⟩,na⟩
      simp [empty] at m
    have m : (y,x) ∈ holes G S := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,gt⟩,fun t => na (G.symm t)⟩
    simp [empty] at m
  have := no_holes G shape.1
  have := total_pairs G W
  exact ⟨full,W,sub,sz,⟨i,shape⟩,outer_unique G sub (by omega)⟩

end Pack
