import Pack.Structure

namespace Pack
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}

theorem trivial_score (S : Finset V) : score G S ≤ (S.card.choose 2:ℤ) := by
  have h : (colors G S).card ≤ (edges G S).card := card_image_le
  have := total_pairs G S
  unfold score
  omega

/-- Transfer a packing at a prescribed score. The gain may compensate an
initial deficit. The test Q need only pass from a subset to the whole set. -/
theorem surplus_transfer {P Q : Finset V → Prop} {b : ℕ → ℤ} {T L : ℕ}
    (lt : T < S.card)
    (ceiling : (T.choose 2:ℤ) < score G S - b S.card + b T + ↑((S.card-T)*L))
    (mono : ∀ W ⊆ S, Q W → Q S)
    (limit : ∀ W ⊆ S, T < W.card → ¬P W → score G W ≤ b W.card)
    (grow : ∀ W ⊆ S, T < W.card → P W →
      (∀ x ∈ W, b W.card - b (W.card-1) + 1 - (L:ℤ) ≤
        score G W - score G (W.erase x)) → Q W)
    (near : b S.card < score G S + L) (seed : P S) : Q S := by
  by_contra bad
  have descent (u : ℕ) (lo : T ≤ u) :
      ∀ W ⊆ S, W.card = u →
      (T.choose 2:ℤ) < score G W - b u + b T + ↑((u-T)*L) →
      (b u < score G W ∨ (P W ∧ W = S)) → False := by
    induction u,lo using Nat.le_induction with
    | base =>
      intro W _ sz high _
      have h := trivial_score G W
      rw [sz] at h
      rw [Nat.sub_self,zero_mul,Nat.cast_zero] at high
      omega
    | succ u lo ih =>
      intro W sub sz high yes
      have big : T < W.card := by omega
      have piece : P W := by
        rcases yes with h|h
        · by_contra no
          have := limit W sub big no
          rw [sz] at this
          omega
        exact h.1
      have fail : ¬ (∀ x ∈ W, b W.card - b (W.card-1) + 1 - (L:ℤ) ≤
          score G W - score G (W.erase x)) :=
        fun low => bad (mono W sub (grow W sub big piece low))
      push_neg at fail
      obtain ⟨x,hx,cheap⟩ := fail
      rw [sz,Nat.succ_sub_one] at cheap
      have plus : score G W - b (u+1) + L ≤ score G (W.erase x) - b u := by omega
      have next : b u < score G (W.erase x) := by
        by_cases same : W = S
        · subst W
          rw [sz] at near
          omega
        have extra : b (u+1) < score G W := yes.resolve_right (fun h => same h.2)
        omega
      refine ih (W.erase x) ((erase_subset _ _).trans sub)
        (by rw [card_erase_of_mem hx,sz,Nat.succ_sub_one]) ?_ (Or.inl next)
      rw [show u+1-T = (u-T)+1 by omega,Nat.succ_mul] at high
      omega
  exact descent S.card lt.le S (Subset.refl _) rfl ceiling (Or.inr ⟨seed,rfl⟩)
end Pack
