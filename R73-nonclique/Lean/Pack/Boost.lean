import Pack.Structure

namespace Pack
variable {d r k n : ℕ}

/-- Required increase in surplus during one deletion. -/
noncomputable def gain (d r k : ℕ) := (3*d+18+r)*(k+1) + (d-1)*r

/-- Lowest order reached in the deletion argument. -/
noncomputable def floorN (d r k : ℕ) := d*d*gain d r k

/-- Sufficient initial order, affine in the number of tiles. -/
noncomputable def startN (d r k : ℕ) := ((d+1)/2+1)*floorN d r k

theorem boundR_nonneg (d k n : ℕ) : 0 ≤ boundR d k n := by
  have base (a : ℕ) : 0 ≤ tur d a := by
    induction a with
    | zero => simp [tur]
    | succ a ih =>
      rw [tur_step]
      have := Nat.div_le_self a d
      omega
  have := Nat.choose_le_choose 2 (Nat.sub_le n k)
  have := base (n-k)
  unfold boundR
  omega

theorem boundR_step (d : ℕ) (hk : k < n) :
    boundR d k (n-1) + ((n-1:ℕ):ℤ) - (((n-k-1)/d:ℕ):ℤ) = boundR d k n := by
  have step (a : ℕ) (ha : 0 < a) : a.choose 2 = (a-1).choose 2 + (a-1) := by
    have q := Nat.choose_succ_succ (a-1) 1
    rw [show (a-1).succ = a by omega,Nat.choose_one_right,add_comm] at q
    exact q
  have t := tur_step d (n-k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n-k)] at t
  unfold boundR
  rw [show n-1-k = n-k-1 by omega,step n (by omega),step (n-k) (by omega),t]
  omega

private theorem gain_room (hd : 2 ≤ d) (r k : ℕ) :
    (d-1)*r + r*(k+1) < gain d r k ∧
    3*d*(d+2)*(d+2)*(k+1) ≤ floorN d r k := by
  have a : (d-1)*r + r*(k+1) < gain d r k := by
    unfold gain
    rw [add_mul]
    have := Nat.mul_pos (show 0 < 3*d+18 by omega) (show 0 < k+1 by omega)
    omega
  refine ⟨a,?_⟩
  have b : 3*d*(d+2)*(d+2) ≤ d*d*(3*d+18+r) := by
    have h := Nat.mul_le_mul_left d (show 3*(d+2)*(d+2) ≤ d*(3*d+18+r) by
      nlinarith [Nat.zero_le (d*r)])
    linarith only [h]
  have u := Nat.mul_le_mul_right (k+1) b
  unfold floorN gain
  rw [Nat.mul_add (d*d),← Nat.mul_assoc (d*d)]
  omega

theorem floor_properties (hd : 2 ≤ d) (hn : floorN d r k ≤ n) :
    (k = 0 ∨ Enough d k n) ∧ d+6 ≤ (n-k)/d ∧ k < n ∧
    (d-1)*((n-k-1)/d + gain d r k + r) + r*(k+1) < n := by
  obtain ⟨room,h⟩ := gain_room hd r k
  have bound := h.trans hn
  have qm := enough_classes hd (show 1 ≤ k+1 by omega)
    (enough_original hd (by omega) bound)
  have enough : k = 0 ∨ Enough d k n := by
    by_cases z : k = 0
    · exact Or.inl z
    exact Or.inr (enough_original hd (by omega)
      ((Nat.mul_le_mul_left _ (Nat.le_succ k)).trans bound))
  have kn : k < n := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k+1),Nat.zero_div] at qm
    omega
  refine ⟨enough,qm.trans (Nat.div_le_div_right (by omega)),kn,?_⟩
  let q := (n-k-1)/d
  let l := gain d r k
  have qn : d*q ≤ n := (Nat.mul_div_le (n-k-1) d).trans (by omega)
  have qn' := Nat.mul_le_mul_left (d-1) qn
  have room' : (d-1)*l + (d-1)*r + r*(k+1) < d*l := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right l (show 1 ≤ d by omega)
    unfold l at *
    omega
  have floor : d*d*l ≤ n := hn
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
  have dr := Nat.mul_lt_mul_of_pos_left room' (show 0 < d by omega)
  have eq : (d-1)*n + n = d*n := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  change d*((d-1)*(q+l+r)+r*(k+1)) < d*n
  linarith only [eq,dr,qn',floor]

private theorem missing_pairs (d a : ℕ) :
    2*(d:ℤ)*((a.choose 2:ℤ)-tur d a) ≤ (a:ℤ)*a := by
  induction a with
  | zero => simp [tur]
  | succ a ih =>
    have q : (d:ℤ)*((a/d : ℕ):ℤ) ≤ a := by exact_mod_cast Nat.mul_div_le a d
    rw [Nat.choose_succ_succ,Nat.choose_one_right,tur_step]
    push_cast at q ⊢
    linarith only [q,ih]

theorem start_properties (hd : 2 ≤ d) (hn : startN d r k ≤ n) :
    floorN d r k ≤ n ∧ 0 < gain d r k ∧
    ((floorN d r k).choose 2:ℤ) < boundR d k (floorN d r k) +
      (((n - floorN d r k)*gain d r k : ℕ):ℤ) := by
  have g : 0 < gain d r k := lt_of_le_of_lt (Nat.zero_le _) (gain_room hd r k).1
  unfold startN at hn
  rw [Nat.add_mul,one_mul] at hn
  refine ⟨by omega,g,?_⟩
  let t := floorN d r k
  have u : d*t ≤ 2*(n-t) := by
    have b := Nat.mul_le_mul_right t (show d ≤ 2*((d+1)/2) by omega)
    rw [Nat.mul_assoc] at b
    change (d+1)/2*t+t ≤ n at hn
    omega
  have v : (t-k)*(t-k) ≤ 2*d*((n-t)*gain d r k) := calc
    _ ≤ t*t := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = (d*t)*(d*gain d r k) := by
      conv => lhs; rhs; unfold t floorN
      ring
    _ ≤ 2*(n-t)*(d*gain d r k) := Nat.mul_le_mul_right _ u
    _ = _ := by ring
  have vz : ((t-k:ℕ):ℤ)*((t-k:ℕ):ℤ) ≤ 2*(d:ℤ)*(((n-t)*gain d r k:ℕ):ℤ) :=
    by exact_mod_cast v
  have bound := (missing_pairs d (t-k)).trans vz
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(d:ℤ) by omega)
  unfold boundR
  unfold t at bound
  linarith only [bound,show 0 < (d:ℤ) by omega]

end Pack
