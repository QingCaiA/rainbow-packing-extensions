import Pack.BatchBounds
import Place

namespace Pack.Blocks
variable {d r k z n : ℕ}

noncomputable def slackA (d r k z : ℕ) := d*(batchL d r k z+r+z)
noncomputable def stopAt (d r k z : ℕ) :=
  batchT d r k z + d*(100*((d+2)*(d+2))*slackA d r k z)
noncomputable def threshold (d r k z : ℕ) :=
  let t := stopAt d r k z
  let b := 2*d*batchL d r k z
  t+1+(t*t+b-1)/b

def Flexible (d b r z n : ℕ) : Prop :=
  ∃ a, d*r ≤ a ∧ r+z ≤ a ∧ n ≤ d*b ∧ d*b ≤ n+a ∧ 100*a < b ∧
    100*((d+2)*(d+2))*a < b ∧ (2*d-1)*b + 2*(d+2)*r < 2*n

theorem flexible_room {b : ℕ} (h : Flexible d b r z n) : Room d b r n := by
  obtain ⟨a,_,rz,_,sl,bg,_,rm⟩ := h
  exact ⟨a,by omega,sl,bg,rm⟩

theorem scale (hd : 2 ≤ d) (hn : stopAt d r k z < n) :
    (k = 0 ∨ Enough d k n) ∧ d+6 ≤ (n-k)/d ∧ k < n ∧
    (d-1)*((n-k-1)/d + batchL d r k z+r)+z < n ∧
    Flexible d ((n-k-1)/d + batchL d r k z+r+z) r z n := by
  unfold stopAt at hn
  obtain ⟨ok,qm,kn,space,_⟩ := batch_floor hd
    (show batchT d r k z < n by omega)
  refine ⟨ok,qm,kn,space,?_⟩
  let L := batchL d r k z
  let b := (n-k-1)/d + L+r+z
  let a := slackA d r k z
  have l : k+2 ≤ L := by
    have h := Nat.mul_le_mul_right (k+1) (show 2 ≤ 3*d+18 by omega)
    unfold L batchL
    omega
  have lb : d*(k+2) ≤ d*L := Nat.mul_le_mul_left _ l
  rw [Nat.mul_add,Nat.mul_two] at lb
  have rem := Nat.mod_lt (n-k-1) (show 0 < d by omega)
  have div := Nat.mod_add_div (n-k-1) d
  have dk := Nat.mul_le_mul_right k (show 1 ≤ d by omega)
  have db : d*b = d*((n-k-1)/d)+a := by
    unfold b a slackA L
    ring
  have la : d*L ≤ a := Nat.mul_le_mul_left _ (by omega : L ≤ L+r+z)
  have nb : n ≤ d*b := by omega
  have sl : d*b ≤ n+a := by omega
  have ar : d*r ≤ a := Nat.mul_le_mul_left _ (by omega : r ≤ L+r+z)
  have ra : r+z ≤ a := by
    have := Nat.le_mul_of_pos_left (L+r+z) (show 0 < d by omega)
    change r+z ≤ d*(L+r+z)
    omega
  have c : 100*a ≤ 100*((d+2)*(d+2))*a := by
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have bg : 100*a < b := by
    have h := Nat.mul_le_mul_left d c
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    unfold a at *
    omega
  have eq : (2*d-1)*b + b = 2*(d*b) := by
    rw [← Nat.succ_mul,show (2*d-1).succ=2*d by omega,Nat.mul_assoc]
  rw [show (n-k-1)/d+batchL d r k z+r+z = b from rfl]
  have wide : 100*((d+2)*(d+2))*a < b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    unfold a at *
    omega
  refine ⟨a,ar,ra,nb,sl,bg,wide,?_⟩
  rw [Nat.mul_assoc 2 (d+2) r,Nat.add_mul d 2 r]
  omega

theorem begin_scale (hd : 2 ≤ d) (hn : threshold d r k z ≤ n) :
    stopAt d r k z < n ∧ 0 < batchL d r k z ∧
    ((stopAt d r k z).choose 2:ℤ) < boundR d k (stopAt d r k z) +
      (((n-1-stopAt d r k z)*batchL d r k z : ℕ):ℤ) :=
  batch_budget k hd (lt_of_le_of_lt (Nat.zero_le _) (batch_gain d r k z)) hn

end Pack.Blocks
