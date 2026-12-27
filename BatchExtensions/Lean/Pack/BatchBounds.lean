import Pack.Boost
import Pack.BatchDefs

namespace Pack
variable {d r k z n : ℕ}

/-- Here z is the total order of all the prescribed pieces. -/
noncomputable def batchL (d r k z : ℕ) : ℕ :=
  (3*d+18)*(k+1) + (d-1)*r + z

noncomputable def batchT (d r k z : ℕ) : ℕ :=
  d*d*batchL d r k z +
    3*(d+2)*(batchL d r k z + r + z + (d+2).choose (width d)*r)

noncomputable def batchN (d r k z : ℕ) : ℕ :=
  let t := batchT d r k z
  let b := 2*d*batchL d r k z
  t + 1 + (t*t + b - 1)/b

theorem batch_gain (d r k z : ℕ) : (d-1)*r + z < batchL d r k z := by
  have := Nat.mul_pos (show 0 < 3*d+18 by omega) (show 0 < k+1 by omega)
  unfold batchL
  omega

/-- Even at d = 3 the excess per column is at least one third. -/
theorem batch_margin {q w : ℕ} (hd : 2 ≤ d) (qn : d*q ≤ n)
    (room : 3*(d+2)*w < n) :
    (d+2)*(q+w) < (d+2+1-width d)*n := by
  let h := d+2+1-width d
  have ratio : 3*(d+2)+d ≤ 3*d*h := by
    by_cases e : d = 2
    · have : h = 3 := by simp [h,width,e]
      rw [this]
      omega
    have : h = 2 := by
      unfold h width
      rw [if_neg e]
      omega
    rw [this]
    omega
  have c : 3*(d+2)*q + n ≤ 3*h*n := by
    apply le_of_mul_le_mul_left _ (show 0 < d by omega)
    have p := Nat.mul_le_mul_right n ratio
    have a := Nat.mul_le_mul_left (3*(d+2)) qn
    linarith only [p,a]
  change (d+2)*(q+w) < h*n
  linarith only [c,room]

theorem batch_floor (hd : 2 ≤ d) (hn : batchT d r k z < n) :
    (k = 0 ∨ Enough d k n) ∧ d+6 ≤ (n-k)/d ∧ k < n ∧
    (d-1)*((n-k-1)/d + batchL d r k z + r)+z < n ∧
    (d+2)*((n-k-1)/d + batchL d r k z + r + z + (d+2).choose (width d)*r) <
      (d+2+1-width d)*n := by
  let q := (n-k-1)/d
  let l := batchL d r k z
  have qn : d*q ≤ n := (Nat.mul_div_le (n-k-1) d).trans (by omega)
  unfold batchT at hn
  have floor : d*d*l ≤ n := (Nat.le_add_right _ _).trans hn.le
  have old : floorN d 0 k ≤ n := by
    apply le_trans _ floor
    unfold floorN
    apply Nat.mul_le_mul_left
    simp only [gain,l,batchL,Nat.add_zero,Nat.mul_zero]
    omega
  obtain ⟨enough,qm,kn,_⟩ := floor_properties hd old
  refine ⟨enough,qm,kn,?_,?_⟩
  · have room : (d-1)*l + (d-1)*r + z < d*l := by
      have eq : (d-1)*l + l = d*l := by
        rw [← Nat.succ_mul,show (d-1).succ = d by omega]
      have : (d-1)*r + z < l := batch_gain d r k z
      omega
    have dr := Nat.mul_lt_mul_of_pos_left room (show 0 < d by omega)
    have eq : (d-1)*n + n = d*n := by
      rw [← Nat.succ_mul,show (d-1).succ = d by omega]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    have a := Nat.mul_le_mul_left (d-1) qn
    change d*((d-1)*(q+l+r)+z) < d*n
    linarith only [eq,dr,a,floor]
  · change (d+2)*(q+l+r+z+(d+2).choose (width d)*r) < _
    rw [add_assoc q,add_assoc q,add_assoc q]
    exact batch_margin hd qn ((Nat.le_add_left _ _).trans_lt hn)

/-- Integer rounding in the initial order. -/
theorem batch_round {a b u : ℕ} (pos : 0 < b) (hu : (a+b-1)/b ≤ u) :
    a ≤ b*u := by
  have q := Nat.mul_le_mul_left b hu
  have m := Nat.mod_lt (a+b-1) pos
  have e := Nat.div_add_mod (a+b-1) b
  omega

-- The recurrence is the same as the private estimate in Pack.Boost.
theorem batch_missing (d a : ℕ) :
    2*(d:ℤ)*((a.choose 2:ℤ)-tur d a) ≤ (a:ℤ)*a := by
  induction a with
  | zero => simp [tur]
  | succ a ih =>
    have q : (d:ℤ)*((a/d : ℕ):ℤ) ≤ a := by exact_mod_cast Nat.mul_div_le a d
    rw [Nat.choose_succ_succ,Nat.choose_one_right,tur_step]
    push_cast at q ⊢
    linarith only [q,ih]

theorem batch_budget {t l : ℕ} (k : ℕ) (hd : 2 ≤ d) (g : 0 < l)
    (hn : t+1+(t*t+2*d*l-1)/(2*d*l) ≤ n) :
    t < n ∧ 0 < l ∧
    (t.choose 2:ℤ) < boundR d k t + (((n-1-t)*l:ℕ):ℤ) := by
  have b : 0 < 2*d*l := Nat.mul_pos (by omega) g
  refine ⟨(Nat.le_add_right (t+1) _).trans hn,g,?_⟩
  have v : (t-k)*(t-k) ≤ 2*d*((n-1-t)*l) := calc
    _ ≤ t*t := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ ≤ 2*d*l*(n-1-t) := batch_round b (by omega)
    _ = _ := by ring
  have vz : ((t-k:ℕ):ℤ)*((t-k:ℕ):ℤ) ≤ 2*(d:ℤ)*(((n-1-t)*l:ℕ):ℤ) :=
    by exact_mod_cast v
  have bound := (batch_missing d (t-k)).trans vz
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(d:ℤ) by omega)
  unfold boundR
  linarith only [bound,show 0 < (d:ℤ) by omega]

theorem batch_start (hd : 2 ≤ d) (hn : batchN d r k z ≤ n) :
    batchT d r k z < n ∧ 0 < batchL d r k z ∧
    ((batchT d r k z).choose 2:ℤ) < boundR d k (batchT d r k z) +
      (((n-1-batchT d r k z)*batchL d r k z : ℕ):ℤ) :=
  batch_budget k hd (lt_of_le_of_lt (Nat.zero_le _) (batch_gain d r k z)) hn

theorem batch_round_iff {a b u : ℕ} (pos : 0 < b) :
    (a+b-1)/b ≤ u ↔ a ≤ b*u := by
  refine ⟨batch_round pos,?_⟩
  intro hu
  by_contra! h
  have bad := (Nat.mul_le_mul_left b h).trans (Nat.mul_div_le (a+b-1) b)
  rw [Nat.mul_succ] at bad
  omega

/-- Uniform in the number of pieces and in their orders. -/
noncomputable def batchFactor (d : ℕ) : ℕ :=
  let c := d*d+3*(d+2)*(3+(d+2).choose (width d))
  (c+1+c*c)*((3*d+18)+(d-1)+1)

theorem batch_cut_linear (d k : ℕ) (hr : r ≤ z) :
    batchT d r k z ≤ (d*d+3*(d+2)*(3+(d+2).choose (width d)))*batchL d r k z := by
  let l := batchL d r k z
  let a := (d+2).choose (width d)
  have zl : z < l := (Nat.le_add_left _ _).trans_lt (batch_gain d r k z)
  unfold batchT
  rw [Nat.add_mul,Nat.mul_assoc (3*(d+2))]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have ar := Nat.mul_le_mul_left a (hr.trans zl.le)
  rw [Nat.add_mul]
  change l + r + z + a*r ≤ 3*l + a*l
  omega

theorem batch_linear_bound {t c : ℕ} (hd : 2 ≤ d) (hr : r ≤ z) (hk : k+1 ≤ z)
    (tc : t ≤ c*batchL d r k z) :
    t+1+(t*t+2*d*batchL d r k z-1)/(2*d*batchL d r k z) ≤
      (c+1+c*c)*((3*d+18)+(d-1)+1)*z := by
  let l := batchL d r k z
  let b := 2*d*l
  have zl : z < l := (Nat.le_add_left _ _).trans_lt (batch_gain d r k z)
  have hl : 1 ≤ l := by omega
  have bl : l ≤ b := by
    have e := Nat.mul_le_mul_right l (show 1 ≤ 2*d by omega)
    rwa [one_mul] at e
  have size : l ≤ ((3*d+18)+(d-1)+1)*z := by
    unfold l batchL
    rw [Nat.add_mul ((3*d+18)+(d-1)) 1 z,Nat.add_mul (3*d+18),one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hk)
      (Nat.mul_le_mul_left _ hr)) _
  have big : t*t ≤ b*(c*c*l) := calc
    _ ≤ c*l*(c*l) := Nat.mul_le_mul tc tc
    _ = l*(c*c*l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ bl
  have rounded := (batch_round_iff (hl.trans bl)).mpr big
  change t+1+(t*t+b-1)/b ≤ (c+1+c*c)*((3*d+18)+(d-1)+1)*z
  rw [Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ size)
  rw [Nat.add_mul,Nat.add_mul c 1,one_mul]
  exact Nat.add_le_add (Nat.add_le_add tc hl) rounded

theorem batch_linear (hd : 2 ≤ d) (hr : r ≤ z) (hk : k+1 ≤ z) :
    batchN d r k z ≤ batchFactor d*z :=
  batch_linear_bound hd hr hk (batch_cut_linear d k hr)

end Pack
