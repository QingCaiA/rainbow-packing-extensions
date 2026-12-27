import Pack.SumGrow
import Pack.Boost
import Pack.Peeling

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}
  {d r w k n : ℕ} {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

theorem above_floor (hd : 2 ≤ d) (hn : startN d r k ≤ n) :
    floorN d r k < n := by
  have g := (start_properties hd hn).2.1
  have pos : 0 < floorN d r k := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) g
  unfold startN at hn
  rw [Nat.add_mul,one_mul] at hn
  have h := Nat.mul_pos (show 0 < (d+1)/2 by omega) pos
  omega

theorem mixed_mono {W : Finset V} (ws : W ⊆ S) (pack : Mixed G W a P) :
    Mixed G S a P := by
  obtain ⟨f,ok,dis⟩ := pack
  exact ⟨f,fun i => ⟨(ok i).1.trans ws,(ok i).2⟩,dis⟩

/-- A finite test for equivalence, valid also slightly below the extremal score. -/
theorem mixed_transfer (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (lt : floorN d w k < S.card)
    (ceiling : ((floorN d w k).choose 2:ℤ) < score G S - boundR d k S.card +
      boundR d k (floorN d w k) + ↑((S.card-floorN d w k)*gain d w k))
    (h : boundR d k S.card < score G S + gain d w k) :
    Mixed G S a P ↔ HasTiles (Bright G) (d+2) S (k+1) := by
  refine ⟨mixed_seed G fit,fun cl => surplus_transfer G
    (P := fun W => HasTiles (Bright G) (d+2) W (k+1))
    (Q := fun W => Mixed G W a P) (b := boundR d k) lt ceiling
    (fun W sub => mixed_mono G sub) ?_ ?_ h cl⟩
  · intro W _ big
    exact all_cliques_upper G hd (floor_properties hd big.le).1
  intro W _ big pile loss
  obtain ⟨_,_,kw,space⟩ := floor_properties hd big.le
  refine sum_grow G fit ?_ (weight_space (a := a) budget hd space) pile
  intro x hx
  have := boundR_step d kw
  have := loss x hx
  omega

theorem threshold_iff (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k ≤ S.card) (h : boundR d k S.card ≤ score G S) :
    Mixed G S a P ↔ HasTiles (Bright G) (d+2) S (k+1) := by
  obtain ⟨_,pos,cap⟩ := start_properties hd hn
  exact mixed_transfer G hd fit budget (above_floor hd hn) (by omega) (by omega)

/-- Below the usual extremal threshold, the allowed deficit can grow linearly. -/
theorem near_iff (hd : 2 ≤ d) (fit : ∀ i, Fits d r (a i) (P i))
    (budget : (d-1)*r + (∑ i, a i) ≤ (d+k)*w)
    (hn : startN d w k < S.card)
    (h : boundR d k S.card < score G S + gain d w k) :
    Mixed G S a P ↔ HasTiles (Bright G) (d+2) S (k+1) := by
  have lt := above_floor hd hn.le
  obtain ⟨_,_,cap⟩ := start_properties hd (show startN d w k ≤ S.card-1 by omega)
  refine mixed_transfer G hd fit budget lt ?_ h
  have e : S.card-floorN d w k = S.card-1-floorN d w k+1 := by omega
  rw [e,Nat.succ_mul]
  omega
end Pack
