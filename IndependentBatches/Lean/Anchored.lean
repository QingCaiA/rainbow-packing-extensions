/- Adapted from QingCaiA, rainbow-packing-extensions v2 (Zenodo 25684633), MIT. -/
import Pack.Extend

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V}
  {d r s t : ℕ} {L : ℕ → Finset ℕ}

def WithRoot (s : ℕ) (L : ℕ → Finset ℕ) (J : Finset V) (D : ℕ) (K : Finset V) : Prop :=
  ∃ f, (range s).image f = J ∧ Realizes G s L f ∧ (range D).image f = K

theorem anchored_step {D : ℕ} {K : Finset V} {u : ℕ} {f : ℕ → V} {y : V} (prior : ∀ i, i < s → L i ⊆ range i)
    (root : (range D).image f = K) (lo : D ≤ u) (hu : u < s) (old : Realizes G u L f) (im : (range u).image f = J)
    (ny : y ∉ J) (star : Star G J y ((L u).image f)) :
    WithRoot G (u+1) L (insert y J) D K := by
  let g (i : ℕ) := if i = u then y else f i
  have gy : g u = y := if_pos rfl
  have same {i : ℕ} (hi : i < u) : g i = f i := if_neg hi.ne
  have mem {i : ℕ} (hi : i < u) : f i ∈ J :=
    im ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  have inj : Set.InjOn g ↑(range (u+1)) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with h|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with l|rfl
    · rw [same h,same l] at e
      exact old.1 (mem_range.mpr h) (mem_range.mpr l) e
    · rw [same h,gy] at e
      exact (ny (e ▸ mem h)).elim
    · rw [gy,same l] at e
      exact (ny (e.symm ▸ mem l)).elim
    · rfl
  have before {i j : ℕ} (hi : i < u) (hj : j ∈ L i) : j < u :=
    (mem_range.mp (prior i (hi.trans hu) hj)).trans hi
  have old_col {i j : ℕ} (hi : i < u) (hj : j ∈ L i) :
      G.col (g i) (g j) ∈ colors G J := by
    have b := before hi hj
    rw [same hi,same b]
    exact (mem_colors _).mpr ⟨_,mem hi,_,mem b,old.2.1 _ hi _ hj,rfl⟩
  have spoke {j : ℕ} (hj : j ∈ L u) : g j ∈ (L u).image f := by
    rw [same (mem_range.mp (prior u hu hj))]
    exact mem_image_of_mem _ hj
  have new_col {j : ℕ} (hj : j ∈ L u) : G.col (g u) (g j) ∉ colors G J := by
    rw [gy]
    exact (star.2.1 _ (spoke hj)).2
  have keep : (range D).image g = K := by
    rw [← root]
    exact image_congr fun i hi => same ((mem_range.mp hi).trans_le lo)
  refine ⟨g,?_,⟨inj,?_,?_⟩,keep⟩
  · rw [range_add_one,image_insert,gy,← im]
    exact congrArg (insert y) (image_congr fun _ h => same (mem_range.mp h))
  · intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · rw [same a,same (before a hj)]
      exact old.2.1 _ a _ hj
    rw [gy]
    exact (star.2.1 _ (spoke hj)).1
  intro i hi j hj p hp q hq eq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|e <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with b|z
  · rw [same a,same (before a hj),same b,same (before b hq)] at eq
    exact old.2.2 _ a _ hj _ b _ hq eq
  · subst p
    exact (new_col hq (eq ▸ old_col a hj)).elim
  · subst i
    exact (new_col hj (eq.symm ▸ old_col b hq)).elim
  subst i p
  rw [gy] at eq
  refine ⟨rfl,inj (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (prior u hu hj))))
    (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (prior u hu hq)))) ?_⟩
  exact of_not_not (fun ne => star.2.2 _ (spoke hj) _ (spoke hq) ne eq)

theorem anchored_tail {p D : ℕ} {K : Finset V} (dp : D ≤ p) (lo0 : p ≤ s) (prior : ∀ i, i < s → L i ⊆ range i)
    (tail : ∀ i, p ≤ i → i < s → (L i).card ≤ d-1)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (jb : Disjoint J B)
    (sz : J.card = p) (base : WithRoot G p L J D K)
    (space : (d-1)*(t+s) + (B.card+s) < S.card) :
    ∃ U ⊆ S, Disjoint U B ∧ J ⊆ U ∧ U.card = s ∧ WithRoot G s L U D K := by
  have step (u : ℕ) (lo : p ≤ u) (hi : u ≤ s) :
      ∃ U ⊆ S, Disjoint U B ∧ J ⊆ U ∧ U.card = u ∧ WithRoot G u L U D K := by
    induction u,lo using Nat.le_induction with
    | base => exact ⟨J,js,jb,Subset.refl _,sz,base⟩
    | succ u lo ih =>
      obtain ⟨U,us,ub,ju,size,f,im,old,root⟩ := ih (by omega)
      have a := prior u hi
      have c := tail u lo hi
      have inc : (L u).image f ⊆ U := im ▸ image_subset_image a
      have left := Nat.mul_le_mul (card_image_le (f := f) |>.trans c)
        (Nat.add_le_add_left (show U.card ≤ s by omega) t)
      have bound := card_union_le B U
      obtain ⟨y,ys,out,star⟩ := fresh_neighbor G inc (subset_union_right (s₁ := B))
        (union_subset bs us) loss (by omega)
      have ny : y ∉ U := fun h => out (mem_union_right _ h)
      refine ⟨insert y U,insert_subset ys us,?_,ju.trans (subset_insert _ _),
        by rw [card_insert_of_not_mem ny,size],anchored_step G prior root (dp.trans lo) hi old im ny star⟩
      exact disjoint_left.mpr fun _ h m => (mem_insert.mp h).elim
        (fun e => out (mem_union_left _ (e ▸ m))) (fun v => disjoint_left.mp ub v m)
  exact step s lo0 le_rfl

end Pack.Blocks
