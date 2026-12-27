import Pack.Deletion

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- The edge count of the balanced complete d-partite graph, by adding
vertices cyclically to the parts. -/
noncomputable def tur (d : ℕ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun n s => s + n - (n/d : ℕ))

theorem tur_step (d n : ℕ) : tur d (n+1) = tur d n + n - (n/d : ℕ) := by
  rfl

theorem tur_eval (hd : 0 < d) {q s : ℕ} (hs : s ≤ d) :
    2*tur d (d*q+s) =
    ((d:ℤ)*q+s)*((d:ℤ)*q+s-1) - 2*((d:ℤ)*q+s)*q + (d:ℤ)*q*(q+1) := by
  induction q generalizing s with
  | zero =>
    simp only [Nat.mul_zero,zero_add,Nat.cast_zero]
    induction s with
    | zero => simp [tur]
    | succ s ih =>
      rw [tur_step,Nat.div_eq_of_lt (by omega : s < d)]
      push_cast
      linarith only [ih (by omega)]
  | succ q ih =>
    induction s with
    | zero =>
      rw [Nat.add_zero,Nat.mul_succ]
      push_cast
      linarith only [ih (show d ≤ d from le_rfl)]
    | succ s ihs =>
      have h : (d*(q+1)+s)/d = q+1 := by
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt (by omega : s < d)]
        omega
      rw [← Nat.add_assoc,show d*(q+1)+s+1 = (d*(q+1)+s)+1 from rfl,tur_step,h]
      push_cast at ihs ⊢
      linarith only [ihs (by omega)]

theorem tur_window (hd : 0 < d) (n : ℕ) :
    2*(d:ℤ)*tur d n ≤ ((d:ℤ)-1)*n*n ∧
    ((d:ℤ)-1)*n*n ≤ 2*(d:ℤ)*tur d n + (d:ℤ)*d := by
  let q := n/d
  let s := n%d
  have hs : s < d := Nat.mod_lt _ hd
  have hn : n = d*q+s := (Nat.div_add_mod n d).symm
  rw [hn]
  have h := tur_eval (q := q) hd hs.le
  push_cast
  have pos : 0 ≤ (s:ℤ) := by omega
  have gap : 0 ≤ (d:ℤ)-s := by omega
  have p := congrArg (fun z : ℤ => (d:ℤ)*z) h
  dsimp at p
  constructor
  · linarith only [p,mul_nonneg pos gap]
  · linarith only [p,mul_nonneg (show (0:ℤ) ≤ d by omega) gap,sq_nonneg (s:ℤ)]

theorem forcing_arith (hd : 2 ≤ d) (hn : d+2 ≤ n+1)
    {p M : ℤ} (h : tur d (n+1)+2 ≤ p) (hm : 0 ≤ M)
    (hl : ((n:ℤ)+1)*(p-tur d n-1)+M ≤ 2*p) :
    (n/d ≤ 2 ∧ M ≤ 1 ∧ (M=0 ∨ d+2 ≤ n)) ∨ (n/d = 3 ∧ M = 0 ∧ 3*d = n) := by
  let q := n/d
  let s := n%d
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
  have hs : s < d := Nat.mod_lt _ (by omega)
  have e : n = d*q+s := (Nat.div_add_mod n d).symm
  have z := tur_eval (q := q) (by omega : 0 < d) (show s+1 ≤ d by omega)
  rw [← Nat.add_assoc,← e] at z
  have ez : (n:ℤ) = (d:ℤ)*q+s := by exact_mod_cast e
  have st : tur d (n+1) = tur d n + n - (q:ℤ) := tur_step _ _
  have l : ((s:ℤ)+1)*(q+1)+M ≤ 4 := by
    have mul := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℤ)-1 by omega)
    rw [Nat.cast_add,Nat.cast_one,← add_assoc,← ez] at z
    have se : (s:ℤ) = n-(d:ℤ)*q := by omega
    rw [se]
    have zz := congrArg (fun x : ℤ => ((n:ℤ)+1)*x) st
    dsimp at zz
    linarith only [hl,mul,z,zz]
  by_cases b : s = 0
  · rw [b] at e l
    have ne : q ≠ 1 := by intro eq; rw [eq] at e; omega
    change (q ≤ 2 ∧ M ≤ 1 ∧ (M=0 ∨ d+2 ≤ n)) ∨ (q = 3 ∧ M = 0 ∧ 3*d = n)
    by_cases v : q = 3
    · rw [v,Nat.mul_comm] at e; right; omega
    have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
    left; omega
  have b' := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ s+1 by omega)
    (show 0 ≤ (q:ℤ)+1 by omega)
  left; change q ≤ 2 ∧ _; omega

end Pack
