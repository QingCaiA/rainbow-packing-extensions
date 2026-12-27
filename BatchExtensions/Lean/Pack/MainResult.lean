import Pack.Bridge
import Pack.Converse

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}
  {d r w k n : ℕ} {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

def BalancedHost (S : Finset V) (d k : ℕ) : Prop :=
  Complete G S ∧ ∃ W ⊆ S, W.card+k = S.card ∧
    (∃ i, CoreShape G W d (W.card/d) (W.card%d) i) ∧
    (let D := edges G S \ edges G W
     let c := fun p : V × V => G.col p.1 p.2
     Set.InjOn c ↑D ∧ Disjoint (D.image c) (colors G W))

theorem score_identity (S : Finset V) :
    (S.card.choose 2:ℤ) + score G S = ((edges G S).card:ℤ) + (colors G S).card := by
  have := total_pairs G S
  unfold score
  omega

theorem mixed_upper (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ S.card) (no : ¬Mixed G S a P) :
    score G S ≤ boundR d k S.card := by
  by_contra! high
  have avoid := mt (threshold_iff G hd fit budget hn high.le).mpr no
  have := all_cliques_upper G hd (floor_properties hd (above_floor hd hn).le).1 avoid
  omega

theorem force_mixed (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ S.card)
    (big : (S.card.choose 2:ℤ) + boundR d k S.card <
      ((edges G S).card:ℤ) + (colors G S).card) : Mixed G S a P := by
  by_contra no
  have := mixed_upper G hd fit budget hn no
  have := score_identity G S
  omega

/-- A single coloring works for every admissible list. -/
theorem mixed_model (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ n) :
    let F := model d (n-k)
    Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      (colors F (range n)).card = boundR d k n := by
  let F := model d (n-k)
  obtain ⟨_,q,kn,_⟩ := floor_properties hd (above_floor hd hn).le
  have avoid : ¬Mixed F (range n) a P :=
    fun hit => model_avoids (by omega : 0 < d) kn.le (mixed_seed F fit hit)
  have low := model_lower hd (show d < n-k by have := Nat.div_le_self (n-k) d; omega)
  have high := mixed_upper F hd fit budget (by rwa [card_range]) avoid
  rw [card_range] at high
  have c : Complete F (range n) := model_complete d _ _
  have eq : score F (range n) = boundR d k n := le_antisymm high low
  rw [score,no_holes F c] at eq
  exact ⟨c,avoid,by simpa using eq⟩

theorem balanced_necessary (hd : 2 ≤ d) (ok : k = 0 ∨ Enough d k S.card)
    (hq : d+6 ≤ (S.card-k)/d) (avoid : ¬HasTiles (Bright G) (d+2) S (k+1))
    (high : boundR d k S.card ≤ score G S) : BalancedHost G S d k := by
  obtain ⟨W,sub,sz,hf,e,holesEq,cnt⟩ := clique_equality G hd ok avoid high
  rw [show S.card-k=W.card by omega] at hq
  obtain ⟨i,shape⟩ := one_equality G hd hq (Nat.mod_lt W.card (by omega))
    (Nat.div_add_mod W.card d).symm hf e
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
  have := total_pairs G S
  have := total_pairs G W
  exact ⟨full,W,sub,sz,⟨i,shape⟩,outer_unique G sub (by omega)⟩

theorem mixed_equality (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ S.card) :
    (¬Mixed G S a P ∧ score G S = boundR d k S.card) ↔ BalancedHost G S d k := by
  obtain ⟨ok,q,_,_⟩ := floor_properties hd (above_floor hd hn).le
  constructor
  · rintro ⟨no,eq⟩
    exact balanced_necessary G hd ok q (mt (threshold_iff G hd fit budget hn eq.ge).mpr no) eq.ge
  rintro ⟨full,W,sub,sz,⟨i,shape⟩,outer⟩
  rw [show S.card-k=W.card by omega] at q
  obtain ⟨no,eq⟩ := shape_sufficient G hd q sub sz full shape outer
  exact ⟨mt (mixed_seed G fit) no,eq⟩

/-- Exact maximum, sharp witness in a complete graph, and all equality cases. -/
theorem exact_mixed (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ n) :
    (∀ (F : Graph V) (D : Finset V), D.card = n → ¬Mixed F D a P →
      score F D ≤ boundR d k n) ∧
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n) ∧
    (∀ (F : Graph V) (D : Finset V), D.card = n →
      ((¬Mixed F D a P ∧ score F D = boundR d k n) ↔ BalancedHost F D d k)) := by
  refine ⟨fun F D sz no => ?_,?_,fun F D sz => ?_⟩
  · subst n
    exact mixed_upper F hd fit budget hn no
  · obtain ⟨c,no,eq⟩ := mixed_model hd fit budget hn
    exact ⟨_,c,no,by rw [score,no_holes _ c]; simpa using eq⟩
  subst n
  exact mixed_equality F hd fit budget hn

end Pack
