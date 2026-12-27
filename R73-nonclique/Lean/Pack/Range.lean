import Pack.Reduction

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- Explicit linear range; d = r - 2, k = m - 1. -/
def Enough (d k n : ℕ) : Prop :=
  (12*d*(d+2)*(d+2)+4)*(k:ℤ) + 4*(d:ℤ)*((3*(d:ℤ)-5)*(d+2)+1) +
    (d:ℤ)*d + 1 ≤ 8*(n:ℤ)

theorem enough_down (hd : 2 ≤ d) (ok : Enough d k n) {j : ℕ} (hj : j ≤ k) :
    Enough d j (n+j-k) := by
  unfold Enough at *
  have a : (8:ℤ) ≤ (12*(d:ℤ)*(d+2)*(d+2)+4) := by
    have c : (2:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg (show (0:ℤ) ≤ (d:ℤ)-2 by omega) (sq_nonneg ((d:ℤ)+2))]
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ (k:ℤ)-j by omega)
  have z : (n:ℤ)+j-k ≤ ((n+j-k:ℕ):ℤ) := by omega
  linarith only [ok,b,z]

theorem enough_room (hd : 2 ≤ d) (ok : Enough d k n) :
    d*((d+2)*k)+(d+2)*k ≤ n := by
  unfold Enough at ok
  have hk : (0:ℤ) ≤ k := by omega
  have c : (2:ℤ) ≤ d := by omega
  have a : (8:ℤ)*((d:ℤ)+1)*(d+2) ≤ 12*(d:ℤ)*(d+2)*(d+2)+4 := by
    nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-2 by omega) (sq_nonneg ((d:ℤ)+2))]
  have b : 0 ≤ (d:ℤ)*((3*(d:ℤ)-5)*(d+2)+1) :=
    mul_nonneg (by omega) (by nlinarith)
  have t : (d:ℤ)*((d+2)*k)+(d+2)*k ≤ (n:ℤ) := by
    linarith only [b,sq_nonneg (d:ℤ),ok,mul_le_mul_of_nonneg_right a hk]
  exact_mod_cast t

theorem enough_original (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hn : 3*d*(d+2)*(d+2)*k ≤ n) : Enough d k n := by
  unfold Enough
  have h : 3*(d:ℤ)*(d+2)*(d+2)*k ≤ n := by exact_mod_cast hn
  have c : (2:ℤ) ≤ d := by omega
  have b : (0:ℤ) ≤ 12*(d:ℤ)*(d+2)*(d+2)-4 := by
    nlinarith [mul_nonneg (show 0 ≤ (d:ℤ)-2 by omega) (sq_nonneg ((d:ℤ)+2))]
  have p := mul_nonneg b (show 0 ≤ (k:ℤ)-1 by omega)
  nlinarith only [h,p,c,sq_nonneg (d:ℤ)]

theorem enough_four (hn : 49*k+6 ≤ n) : Enough 2 k n := by
  unfold Enough
  norm_num
  omega

theorem tur_round (hd : 0 < d) (n : ℕ) :
    4*((d:ℤ)-1)*n*n ≤ 8*(d:ℤ)*tur d n+(d:ℤ)*d := by
  let q := n/d
  let s := n%d
  have h := tur_eval (q := q) hd (show s ≤ d from (Nat.mod_lt _ hd).le)
  rw [show n = d*q+s from (Nat.div_add_mod n d).symm]
  push_cast
  have p := congrArg (fun z : ℤ => (d:ℤ)*z) h
  dsimp at p
  linarith only [p,sq_nonneg ((d:ℤ)-2*s)]

noncomputable def boundR (d k n : ℕ) : ℤ :=
  (n.choose 2:ℤ) - ((n-k).choose 2:ℤ) + tur d (n-k) + 1

theorem barrier_lt (hd : 2 ≤ d) (hk : 1 ≤ k) (ok : Enough d k n) :
    barrier d 1 1 n ((d+2)*k : ℕ) < 2*(d:ℤ)*boundR d k n := by
  have sz := enough_room hd ok
  have kn : k ≤ n := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ d+2 by omega)
    omega
  have p := tur_round (by omega : 0 < d) (n-k)
  have q := congrArg (fun z : ℤ => (d:ℤ)*z) (pairs_twice n)
  have t := congrArg (fun z : ℤ => (d:ℤ)*z) (pairs_twice (n-k))
  dsimp at q t
  unfold Enough at ok
  unfold barrier boundR
  rw [Nat.cast_sub kn] at p t
  push_cast at ok ⊢
  have u := mul_le_mul_of_nonneg_right ok (Int.natCast_nonneg k)
  have v := mul_nonneg (sq_nonneg (d:ℤ)) (show 0 ≤ (k:ℤ)-1 by omega)
  linarith only [p,q,t,u,v,show 0 < (k:ℤ) by omega]

end Pack
