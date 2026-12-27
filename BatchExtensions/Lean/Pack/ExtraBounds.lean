import Pack.BatchBounds

namespace Pack
variable {d r k z n : ℕ}

noncomputable def extraT (d r k z : ℕ) : ℕ :=
  batchT d r k z + d*((2*d-1)*(batchL d r k z + r + z)+2*(d+2)*r)

noncomputable def extraN (d r k z : ℕ) : ℕ :=
  let t := extraT d r k z
  let b := 2*d*batchL d r k z
  t + 1 + (t*t + b - 1)/b

theorem extra_start (hd : 2 ≤ d) (hn : extraN d r k z ≤ n) :
    extraT d r k z < n ∧ 0 < batchL d r k z ∧
    ((extraT d r k z).choose 2:ℤ) < boundR d k (extraT d r k z) +
      (((n-1-extraT d r k z)*batchL d r k z : ℕ):ℤ) :=
  batch_budget k hd (lt_of_le_of_lt (Nat.zero_le _) (batch_gain d r k z)) hn

theorem extra_floor (hd : 2 ≤ d) (hn : extraT d r k z < n) :
    batchT d r k z < n ∧
    (2*d-1)*((n-k-1)/d + batchL d r k z + r + z) + 2*(d+2)*r < 2*n := by
  let q := (n-k-1)/d
  have qn : d*q ≤ n := (Nat.mul_div_le (n-k-1) d).trans (by omega)
  have a := Nat.mul_le_mul_left (2*d-1) qn
  have e : (2*d-1)*n+n = 2*d*n := by
    rw [← Nat.succ_mul,show (2*d-1).succ = 2*d by omega]
  unfold extraT at hn
  refine ⟨(Nat.le_add_right _ _).trans_lt hn,?_⟩
  have room : d*((2*d-1)*(batchL d r k z + r + z)+2*(d+2)*r) < n :=
    (Nat.le_add_left _ _).trans_lt hn
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
  change d*((2*d-1)*(q + batchL d r k z + r + z) + 2*(d+2)*r) < d*(2*n)
  linarith only [a,e,room]

noncomputable def extraFactor (d : ℕ) : ℕ :=
  let c := d*d+3*(d+2)*(3+(d+2).choose (width d)) + d*((2*d-1)*3+2*(d+2))
  (c+1+c*c)*((3*d+18)+(d-1)+1)

theorem extra_linear (hd : 2 ≤ d) (hr : r ≤ z) (hk : k+1 ≤ z) :
    extraN d r k z ≤ extraFactor d*z := by
  let l := batchL d r k z
  let c := d*d+3*(d+2)*(3+(d+2).choose (width d))
  have zl : z < l := (Nat.le_add_left _ _).trans_lt (batch_gain d r k z)
  have rl := hr.trans zl.le
  have add : (2*d-1)*(l+r+z)+2*(d+2)*r ≤ ((2*d-1)*3+2*(d+2))*l := by
    rw [Nat.add_mul,Nat.mul_assoc (2*d-1)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (show l+r+z ≤ 3*l by omega))
      (Nat.mul_le_mul_left _ rl)
  have tc : extraT d r k z ≤ (c+d*((2*d-1)*3+2*(d+2)))*l := by
    rw [Nat.add_mul,Nat.mul_assoc d ((2*d-1)*3+2*(d+2))]
    exact Nat.add_le_add (batch_cut_linear d k hr) (Nat.mul_le_mul_left d add)
  exact batch_linear_bound hd hr hk tc

end Pack
