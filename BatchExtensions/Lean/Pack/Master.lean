import Pack.Lift

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- A single smaller forbidden configuration supplies the local
condition using only an upper bound on its one-copy-free score. -/
theorem link_by_smaller {P Q : Finset V → Prop} {B : ℤ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    (expand : ∀ v ∈ S, ∀ J ⊆ S, Star G J v J → J.card+1 = r → Q J → P (insert v J))
    (minor : ∀ W ⊆ S, Free Q (r-1) W →
      2*((d:ℤ)-1)*score G W ≤ ((d:ℤ)-2)*W.card*W.card + ((d:ℤ)-1)*B*W.card) :
    LinkBound G P r d B S := by
  intro v hv U us X star nope Z sub ne
  have zs := sub.trans (star.1.trans us)
  have free : Free Q (r-1) Z := by
    intro J jz sz tile
    have jx := jz.trans sub
    have ju := jx.trans star.1
    have sg : Star G J v J := by
      refine ⟨Subset.refl _,?_,fun a ha b hb => star.2.2 a (jx ha) b (jx hb)⟩
      intro a ha
      obtain ⟨e,bad⟩ := star.2.1 a (jx ha)
      refine ⟨e,fun hit => ?_⟩
      obtain ⟨x,hx,y,hy,t,u⟩ := (mem_colors _).mp hit
      exact bad ((mem_colors _).mpr ⟨x,ju hx,y,ju hy,t,u⟩)
    exact nope J jx (by omega) (expand v hv J (jz.trans zs) sg (by omega) tile)
  obtain ⟨x,hx,mm⟩ := exists_min_image Z (fun x => score G Z - score G (Z.erase x)) ne
  refine ⟨x,hx,?_⟩
  have m := floor_sum G mm
  have b : (Z.card:ℤ)*(score G Z - score G (Z.erase x)) ≤ 2*score G Z := by omega
  have hp := card_pos.mpr ne
  apply le_of_mul_le_mul_left _ (show 0 < (Z.card:ℤ) by omega)
  linarith only [minor Z zs free,mul_le_mul_of_nonneg_left b (show 0 ≤ (d:ℤ)-1 by omega)]

/-- Exact extremal reduction. All structural hypotheses concern only
one-tile-free sets and the extension test at a single vertex. -/
theorem exact_transfer {P : Graph ℕ → Finset ℕ → Prop} {A B b : ℤ} {D : Finset ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ B) (hr : 0 < r) (loc : LocalTile P)
    (base : ∀ F, BaseBound F (P F) r d A D)
    (link : ∀ F, LinkBound F (P F) r d B D)
    (room : ∀ j : ℕ, 0 < j → j ≤ k → d*(r*j)+r*j+k ≤ D.card+j)
    (sep : ∀ j : ℕ, 0 < j → j ≤ k →
      barrier d A B (D.card + (j:ℤ) - k) (r*j : ℕ) <
      2*(d:ℤ)*(b - ((D.card-k).choose 2:ℤ) + ((D.card+j-k).choose 2:ℤ)))
    (one : ∀ F W, W ⊆ D → W.card + k = D.card → Free (P F) r W → score F W ≤ b)
    (witness : ∃ F W, W ⊆ D ∧ W.card + k = D.card ∧ Free (P F) r W ∧ score F W = b) :
    (∀ F, ¬HasTiles (P F) r D (k+1) →
      score F D ≤ (D.card.choose 2:ℤ)-((D.card-k).choose 2:ℤ)+b) ∧
    (∃ F, ¬HasTiles (P F) r D (k+1) ∧
      score F D = (D.card.choose 2:ℤ)-((D.card-k).choose 2:ℤ)+b) := by
  have upper (F : Graph ℕ) (avoid : ¬HasTiles (P F) r D (k+1)) :
      score F D ≤ (D.card.choose 2:ℤ)-((D.card-k).choose 2:ℤ)+b := by
    by_contra! bad
    have gap (j : ℕ) (hj : 0 < j) (jk : j ≤ k) :
        barrier d A B (D.card + (j:ℤ) - k) (r*j : ℕ) <
        2*(d:ℤ)*(score F D - (D.card.choose 2:ℤ) + ((D.card+j-k).choose 2:ℤ)) :=
      (sep j hj jk).trans_le (mul_le_mul_of_nonneg_left (by omega) (by omega))
    obtain ⟨W,sub,sz,hf,le⟩ :=
      reduce_to_one F hd hb hr (base F) (link F) room gap avoid le_rfl
    rw [show D.card-k=W.card by omega] at bad
    have := one F W sub sz hf
    omega
  refine ⟨upper,?_⟩
  obtain ⟨F,W,sub,sz,hf,e⟩ := witness
  have no := join_avoid F loc sub sz hf
  refine ⟨_,no,le_antisymm (upper _ no) ?_⟩
  have h := join_score F sub
  rw [show D.card-k=W.card by omega]
  omega
end Pack
