import Pack.Price

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- A local loss condition for a forbidden extension. -/
def Light (d : ℕ) (B : ℤ) (X : Finset V) : Prop :=
  ∀ Z ⊆ X, Z.Nonempty → ∃ v ∈ Z, ((d:ℤ)-1)*(score G Z - score G (Z.erase v)) ≤
    ((d:ℤ)-2)*Z.card + ((d:ℤ)-1)*B

theorem peel {B : ℤ} (hd : 2 ≤ d) (sub : X ⊆ U) (light : Light G d B X)
    {l : ℕ} (size : l ≤ X.card) :
    ∃ W ⊆ U, W.card + l = U.card ∧
    2*((d:ℤ)-1)*(score G U-score G W) ≤
      2*l*(((d:ℤ)-1)*(U.card+B)-X.card)-((d:ℤ)-2)*l*(l-1) := by
  induction l generalizing X U with
  | zero => exact ⟨U,Subset.refl _,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨v,hv,h⟩ := light X (Subset.refl _) (card_pos.mp (by omega))
    have vu := sub hv
    have ex : (X.erase v).card + 1 = X.card := card_erase_add_one hv
    have eu : (U.erase v).card + 1 = U.card := card_erase_add_one vu
    have lo : Light G d B (X.erase v) :=
      fun Z hZ => light Z (hZ.trans (erase_subset _ _))
    obtain ⟨W,ws,sw,pay⟩ := ih (erase_subset_erase v sub) lo (by omega)
    refine ⟨W,ws.trans (erase_subset _ _),by omega,?_⟩
    have q := mul_le_mul_of_nonneg_left (outer_loss G sub hv) (show 0 ≤ (d:ℤ)-1 by omega)
    rw [show ((U.erase v).card:ℤ) = U.card-1 by omega,
      show ((X.erase v).card:ℤ) = X.card-1 by omega] at pay
    push_cast
    linarith only [pay,h,q]

theorem row_trade {B A : ℤ} {h : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ B)
    (space : d*h ≤ U.card) (sub : X ⊆ U) (light : Light G d B X)
    (cap : ∀ W ⊆ U, 2*(d:ℤ)*score G W ≤ ((d:ℤ)-1)*W.card*W.card+2*(d:ℤ)*A) :
    2*(d:ℤ)*(score G U+(h:ℤ)*X.card) ≤
      ((d:ℤ)-1)*(U.card+h)*(U.card+h)+2*(d:ℤ)*A+
      (d:ℤ)*(2*((d:ℤ)-1)*B+d-2)*h := by
  by_cases e : (d-1)*h ≤ X.card
  · obtain ⟨W,ws,sz,q⟩ := peel G hd sub light e
    have p := cap W ws
    have sz' : (W.card:ℤ) = U.card-((d:ℤ)-1)*h := by
      have hh : (W.card:ℤ) + (((d-1)*h:ℕ):ℤ) = U.card := by exact_mod_cast sz
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
      omega
    rw [sz'] at p
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at q
    have q' := mul_le_mul_of_nonneg_left q (Int.natCast_nonneg d)
    have p' := mul_le_mul_of_nonneg_left p (show 0 ≤ (d:ℤ)-1 by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℤ)-1 by omega)
    linarith only [q',p']
  have low : (X.card:ℤ) ≤ ((d:ℤ)-1)*h := by
    have hh : (X.card:ℤ) ≤ (((d-1)*h:ℕ):ℤ) := by omega
    rwa [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
  have sp : (d:ℤ)*h ≤ U.card := by exact_mod_cast space
  have diff : (d:ℤ)*X.card ≤ ((d:ℤ)-1)*U.card := by
    linarith only [mul_le_mul_of_nonneg_left low (Int.natCast_nonneg d),
      mul_le_mul_of_nonneg_left sp (show 0 ≤ (d:ℤ)-1 by omega)]
  have x : 0 ≤ (2*((d:ℤ)-1)*B+d-2) := by nlinarith
  have h1 := mul_nonneg (mul_nonneg (Int.natCast_nonneg d) x) (Int.natCast_nonneg h)
  have h2 := mul_nonneg (show 0 ≤ (d:ℤ)-1 by omega) (sq_nonneg (h:ℤ))
  linarith only [cap U (Subset.refl _),mul_le_mul_of_nonneg_left diff (Int.natCast_nonneg h),h1,h2]
end Pack
