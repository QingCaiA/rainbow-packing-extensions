import Pack.BatchGrow
import Pack.ExtraBounds
import Pack.EdgeTable

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}
  {extra : Bool} {d r k n z : ℕ} {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

noncomputable def cutoff (extra : Bool) (d r k z : ℕ) :=
  if extra then extraT d r k z else batchT d r k z

noncomputable def beginAt (extra : Bool) (d r k z : ℕ) :=
  if extra then extraN d r k z else batchN d r k z

theorem cut_valid (hd : 2 ≤ d) (hn : cutoff extra d r k z < n) :
    (k = 0 ∨ Enough d k n) ∧ d+6 ≤ (n-k)/d ∧ k < n ∧
    (d-1)*((n-k-1)/d + batchL d r k z + r)+z < n ∧
    Capacity extra d ((n-k-1)/d + batchL d r k z + r + z) r n := by
  cases extra
  · obtain ⟨ok,q,h,sp,b⟩ := batch_floor hd (show batchT d r k z < n from hn)
    exact ⟨ok,q,h,sp,b,by simp⟩
  obtain ⟨l,c⟩ := extra_floor hd (show extraT d r k z < n from hn)
  obtain ⟨ok,q,h,sp,b⟩ := batch_floor hd l
  exact ⟨ok,q,h,sp,b,fun _ => c⟩

theorem start_valid (hd : 2 ≤ d) (hn : beginAt extra d r k z ≤ n) :
    cutoff extra d r k z < n ∧ 0 < batchL d r k z ∧
    ((cutoff extra d r k z).choose 2:ℤ) < boundR d k (cutoff extra d r k z) +
      (((n-1-cutoff extra d r k z)*batchL d r k z : ℕ):ℤ) := by
  cases extra
  · exact batch_start hd (show batchN d r k z ≤ n from hn)
  exact extra_start hd (show extraN d r k z ≤ n from hn)

theorem near_batch (hd : 2 ≤ d) (fit : ∀ i, Admissible extra d r (a i) (P i))
    (hn : beginAt extra d r k (∑ i,a i) ≤ S.card)
    (near : boundR d k S.card < score G S + batchL d r k (∑ i,a i)) :
    Mixed G S a P ↔ HasTiles (Bright G) (d+2) S (k+1) := by
  obtain ⟨lt,_,cap⟩ := start_valid hd hn
  refine ⟨batch_seed G fit,fun cl => surplus_transfer G
    (P := fun W => HasTiles (Bright G) (d+2) W (k+1))
    (Q := fun W => Mixed G W a P) (b := boundR d k) lt ?_
    (fun W sub => mixed_mono G sub) ?_ ?_ near cl⟩
  · let T := cutoff extra d r k (∑ i,a i)
    rw [show S.card-T = S.card-1-T+1 by omega,Nat.succ_mul]
    unfold T
    omega
  · intro W _ big
    exact all_cliques_upper G hd (cut_valid hd big).1
  intro W _ big pile loss
  obtain ⟨_,_,kw,space,room⟩ := cut_valid hd big
  refine batch_grow G fit ?_ space room pile
  intro x hx
  have := boundR_step d kw
  have := loss x hx
  omega

theorem batch_upper (hd : 2 ≤ d) (fit : ∀ i, Admissible extra d r (a i) (P i))
    (hn : beginAt extra d r k (∑ i,a i) ≤ S.card) (no : ¬Mixed G S a P) :
    score G S ≤ boundR d k S.card := by
  by_contra! high
  have avoid := mt (near_batch G hd fit hn (by omega)).mpr no
  have := all_cliques_upper G hd (cut_valid hd (start_valid hd hn).1).1 avoid
  omega

theorem batch_equality (hd : 2 ≤ d) (fit : ∀ i, Admissible extra d r (a i) (P i))
    (hn : beginAt extra d r k (∑ i,a i) ≤ S.card) :
    (¬Mixed G S a P ∧ score G S = boundR d k S.card) ↔ BalancedHost G S d k := by
  obtain ⟨lt,pos,_⟩ := start_valid hd hn
  obtain ⟨ok,q,_,_⟩ := cut_valid hd lt
  constructor
  · rintro ⟨no,eq⟩
    exact balanced_necessary G hd ok q (mt (near_batch G hd fit hn (by omega)).mpr no) eq.ge
  rintro ⟨full,W,sub,sz,⟨i,shape⟩,outer⟩
  rw [show S.card-k=W.card by omega] at q
  obtain ⟨no,eq⟩ := shape_sufficient G hd q sub sz full shape outer
  exact ⟨mt (batch_seed G fit) no,eq⟩

theorem batch_witness (hd : 2 ≤ d) (fit : ∀ i, Admissible extra d r (a i) (P i))
    (hn : beginAt extra d r k (∑ i,a i) ≤ n) :
    ∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n := by
  obtain ⟨_,q,kn,_⟩ := cut_valid hd (start_valid hd hn).1
  have hk : d < n-k := by have := Nat.div_le_self (n-k) d; omega
  exact ⟨model d (n-k),model_complete _ _ _,
    mt (batch_seed _ fit) (model_avoids (by omega) kn.le),model_score_eq hd hk⟩

/-- Arbitrary host, sharp witness, all equality cases and existence equivalence. -/
theorem exact_batch (hd : 2 ≤ d) (fit : ∀ i, Admissible extra d r (a i) (P i))
    (hn : beginAt extra d r k (∑ i,a i) ≤ n) :
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n) ∧
    ∀ (F : Graph V) (D : Finset V), D.card = n →
      (¬Mixed F D a P → score F D ≤ boundR d k n) ∧
      ((¬Mixed F D a P ∧ score F D = boundR d k n) ↔ BalancedHost F D d k) ∧
      (boundR d k n < score F D + batchL d r k (∑ i,a i) →
        (Mixed F D a P ↔ HasTiles (Bright F) (d+2) D (k+1))) := by
  refine ⟨batch_witness hd fit hn,fun F D sz => ?_⟩
  subst n
  exact ⟨batch_upper F hd fit hn,batch_equality F hd fit hn,near_batch F hd fit hn⟩

end Pack
