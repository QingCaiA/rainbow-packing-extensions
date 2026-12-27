import Pack.Fixed

namespace Pack
open Finset
variable {n d k r : ℕ}

/-- Beyond the first extra within-part pair the proposed large-order
score is strictly below the all-distinct complete coloring. -/
theorem strict_deficit (hd : 2 ≤ d) (h : d+2 ≤ n-k) :
    boundR d k n < (n.choose 2:ℤ) := by
  have aux (a : ℕ) (ha : d ≤ a) : tur d a + (a:ℤ) - d ≤ (a.choose 2:ℤ) := by
    induction a,ha using Nat.le_induction with
    | base =>
      have b := tur_eval (d := d) (q := 1) (s := 0) (by omega) (by omega)
      rw [Nat.mul_one,Nat.add_zero] at b
      push_cast at b
      linarith only [b,pairs_twice d]
    | succ a ha ih =>
      have div : 1 ≤ a/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      rw [Nat.choose_succ_succ,Nat.choose_one_right,tur_step,show Nat.succ 1 = 2 by rfl]
      omega
  have := aux (n-k) (by omega)
  unfold boundR
  omega

/-- With one fewer vertex than the required support, every list of
identical nontrivial extensions misses even the all-distinct host. -/
theorem small_order {L : ℕ → Finset ℕ} (hd : 2 ≤ d) (long : d+3 ≤ r)
    (short : n+1 = r*(k+1)) :
    ∃ F : Graph ℕ, Complete F (range n) ∧
      ¬HasTiles (CopyOn F r L) r (range n) (k+1) ∧
      score F (range n) = (n.choose 2:ℤ) ∧ boundR d k n < score F (range n) := by
  have low : d+2 ≤ n-k := by
    rw [Nat.mul_succ] at short
    have := Nat.mul_le_mul_right k (show 1 ≤ r by omega)
    omega
  let D := n-1
  let F := model D n
  have hi : 2 ≤ D := by unfold D; omega
  have ns : n = D+1 := by unfold D; omega
  have z := model_lower (k := 0) (n := n) hi (by omega)
  have v := tur_eval (d := D) (q := 1) (s := 1) (by omega) (by omega)
  rw [Nat.mul_one,← ns] at v
  push_cast at v
  have p := pairs_twice n
  have want : tur D n + 1 = (n.choose 2:ℤ) := by
    rw [ns] at v p ⊢
    push_cast at v p
    linarith only [v,p]
  have eq : score F (range n) = (n.choose 2:ℤ) := by
    have top := trivial_score F (range n)
    rw [card_range] at top
    simp only [boundR,Nat.sub_zero,sub_self,zero_add,want] at z
    exact le_antisymm top z
  refine ⟨F,model_complete D n _,?_,eq,by rw [eq]; exact strict_deficit hd low⟩
  rintro ⟨H,sub,t⟩
  have e := card_le_card sub
  rw [tiles_card t,card_range] at e
  omega
end Pack
