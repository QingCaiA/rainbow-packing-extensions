import Pack.Example

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- Exact integer formula, including the Turán rounding term. -/
theorem tur_exact (hd : 0 < d) (n : ℕ) :
    2*(d:ℤ)*tur d n =
      ((d:ℤ)-1)*n*n - (↑(n%d):ℤ)*((d:ℤ)-↑(n%d)) := by
  let q := n/d
  let s := n%d
  change _ = _ - (s:ℤ)*((d:ℤ)-s)
  have t := tur_eval (q := q) hd (show s ≤ d from (Nat.mod_lt _ hd).le)
  have p := congrArg (fun z : ℤ => (d:ℤ)*z) t
  dsimp at p
  rw [show n = d*q+s from (Nat.div_add_mod n d).symm]
  push_cast
  linarith only [p]

/-- Explicit indexed interpretation; only the edges within a single tile
are compared. -/
def Family (S : Finset V) (r m : ℕ) : Prop :=
  ∃ f : Fin m → Finset V,
    (∀ i, f i ⊆ S ∧ (f i).card = r ∧
      (∀ x ∈ f i, ∀ y ∈ f i, x ≠ y → G.adj x y) ∧
      ∀ a ∈ f i, ∀ b ∈ f i, a ≠ b → ∀ p ∈ f i, ∀ q ∈ f i, p ≠ q →
        G.col a b = G.col p q → (a=p ∧ b=q) ∨ (a=q ∧ b=p)) ∧
    ∀ i j, i ≠ j → Disjoint (f i) (f j)

theorem family_iff {m : ℕ} :
    Family G S r m ↔ HasTiles (Bright G) r S m := by
  constructor
  · rintro ⟨f,yes,dis⟩
    refine tiles_of_indexed f (fun i => ?_) dis
    obtain ⟨sub,sz,full,inj⟩ := yes i
    refine ⟨sub,sz,full,?_⟩
    intro a ha b hb t p hp q hq u e
    exact (inj a ha b hb (distinct G t) p hp q hq (distinct G u) e).imp And.left And.left
  rintro ⟨H,sub,h⟩
  obtain ⟨f,yes,dis⟩ := indexed_tiles h
  refine ⟨f,fun i => ?_,dis⟩
  obtain ⟨inc,sz,full,inj⟩ := yes i
  refine ⟨inc.trans sub,sz,full,?_⟩
  intro a ha b hb t p hp q hq u e
  exact both_ends G inj ha hb (full _ ha _ hb t) hp hq (full _ hp _ hq u) e

def Zone (r m n : ℕ) : Prop :=
  (m = 1 ∧ r ≤ n) ∨ (2 ≤ m ∧ Enough (r-2) (m-1) n)

noncomputable def limitR (r m n : ℕ) : ℤ := boundR (r-2) (m-1) n

theorem unrestricted_cliques {m : ℕ} (hr : 4 ≤ r) (zone : Zone r m S.card)
    (avoid : ¬Family G S r m) :
    ((edges G S).card:ℤ) + (colors G S).card ≤
      (S.card.choose 2:ℤ) + limitR r m S.card := by
  have hm : 1 ≤ m := by unfold Zone at zone; omega
  have ns : ¬HasTiles (Bright G) (r-2+2) S (m-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r),Nat.sub_add_cancel hm,← family_iff]
    exact avoid
  have q := all_cliques_upper G (by omega : 2 ≤ r-2) (k := m-1)
    (zone.imp (fun h => by omega) And.right) ns
  have := total_pairs G S
  unfold score at q
  unfold limitR
  omega

theorem attained_cliques {m : ℕ} (hr : 4 ≤ r) (zone : Zone r m n) :
    ∃ F : Graph ℕ, Complete F (range n) ∧ ¬Family F (range n) r m ∧
      ((edges F (range n)).card:ℤ) + (colors F (range n)).card =
        (n.choose 2:ℤ) + limitR r m n := by
  have hm : 1 ≤ m := by unfold Zone at zone; omega
  have hd : 2 ≤ r-2 := by omega
  have sz : r-2 < n-(m-1) := by
    rcases zone with z|⟨z,ok⟩
    · omega
    have u := enough_room hd ok
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at u
    have := Nat.mul_le_mul_left r (show 1 ≤ m-1 by omega)
    have := Nat.mul_le_mul_right (m-1) (show 1 ≤ r-2 by omega)
    have := Nat.mul_le_mul_right (m-1) (show 1 ≤ r by omega)
    have := Nat.mul_le_mul_left (r-2) (show m-1 ≤ r*(m-1) by omega)
    omega
  let F := model (r-2) (n-(m-1))
  have c := model_complete (r-2) (n-(m-1)) (range n)
  have no : ¬Family F (range n) r m := by
    rw [family_iff]
    have q := model_avoids (d := r-2) (k := m-1) (by omega) (show m-1 ≤ n by omega)
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ r),Nat.sub_add_cancel hm] at q
  refine ⟨F,c,no,?_⟩
  have up := unrestricted_cliques F hr (by rwa [card_range]) no
  rw [card_range] at up
  have lo : limitR r m n ≤ score F (range n) := model_lower hd sz
  have edge := total_pairs F (range n)
  rw [card_range] at edge
  unfold score at lo
  omega

theorem sharp_cliques {m : ℕ} (hr : 4 ≤ r) (zone : Zone r m n) :
    (∀ (F : Graph ℕ), (n.choose 2:ℤ) + limitR r m n <
      ((edges F (range n)).card:ℤ) + (colors F (range n)).card → Family F (range n) r m) ∧
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Family F (range n) r m ∧
      ((edges F (range n)).card:ℤ) + (colors F (range n)).card =
        (n.choose 2:ℤ) + limitR r m n) := by
  refine ⟨?_,attained_cliques hr zone⟩
  intro F big
  by_contra no
  have := unrestricted_cliques F hr (by rwa [card_range]) no
  rw [card_range] at this
  omega

theorem original_zone {m : ℕ} (hr : 4 ≤ r) (hm : 2 ≤ m)
    (hn : 3*(r-2)*r^2*(m-1) ≤ n) : Zone r m n := by
  refine Or.inr ⟨hm,enough_original (by omega) (by omega) ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ r),mul_assoc (3*(r-2)) r r,← sq]

theorem four_zone {m : ℕ} (hm : 2 ≤ m) (hn : 49*(m-1)+6 ≤ n) :
    Zone 4 m n := Or.inr ⟨hm,enough_four hn⟩

end Pack
