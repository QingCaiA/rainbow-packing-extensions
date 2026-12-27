import Pack.Upper
import Mathlib.Data.Nat.Pairing

namespace Pack
open Finset
open scoped Classical
variable {d l n k : ℕ}

/-- The first l vertices are cyclically partitioned into d parts.
Zero is shared precisely within these parts. -/
noncomputable def model (d l : ℕ) : Graph ℕ where
  adj i j := i ≠ j
  symm h := Ne.symm h
  loop _ := not_not.mpr rfl
  col i j := if max i j < l ∧ i%d = j%d then 0 else Nat.pair (min i j) (max i j)+1
  flip i j := by simp only [max_comm i j,min_comm i j,eq_comm (a := i%d)]

theorem model_complete (d l : ℕ) (S : Finset ℕ) : Complete (model d l) S :=
  fun _ _ _ _ h => h

private theorem collision {J : Finset ℕ} (hd : 0 < d) (big : d < J.card) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ a%d = b%d := by
  by_contra! h
  have inc : J.image (fun i => i%d) ⊆ range d := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ hd)
  have inj : Set.InjOn (fun i => i%d) ↑J := by
    intro a ha b hb e
    by_contra ne
    exact h a ha b hb ne e
  have := card_le_card inc
  rw [card_image_of_injOn inj,card_range] at this
  omega

theorem model_free (hd : 0 < d) (l : ℕ) : Free (Bright (model d l)) (d+2) (range l) := by
  intro J sub sz bright
  have zero (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) (e : i%d=j%d) :
      (model d l).col i j = 0 := by
    have m := max_lt (mem_range.mp (sub hi)) (mem_range.mp (sub hj))
    simp only [model,if_pos (And.intro m e)]
  obtain ⟨a,ha,b,hb,ne,eq⟩ := collision hd (show d < J.card by omega)
  obtain ⟨p,hp,q,hq,pq,z⟩ := collision hd
    (show d < (J.erase a).card by rw [card_erase_of_mem ha]; omega)
  have pp := mem_of_mem_erase hp
  have qq := mem_of_mem_erase hq
  exact (bright.2 a ha b hb ne p pp q qq pq
    ((zero a ha b hb eq).trans (zero p pp q qq z).symm)).elim
    (mem_erase.mp hp).1.symm (mem_erase.mp hq).1.symm

theorem model_avoids (hd : 0 < d) (h : k ≤ n) :
    ¬HasTiles (Bright (model d (n-k))) (d+2) (range n) (k+1) := by
  have count {s : ℕ} {H : Finset ℕ} (p : Tiles (Bright (model d (n-k))) (d+2) s H) :
      s ≤ (H \ range (n-k)).card := by
    induction p with
    | nil => omega
    | @add j H J _ sz b dis ih =>
      have inc : H \ range (n-k) ⊂ (J ∪ H) \ range (n-k) := by
        refine ⟨sdiff_subset_sdiff subset_union_right (Subset.refl _),?_⟩
        intro bad
        apply model_free hd (n-k) J _ sz b
        intro v hv
        by_contra nv
        exact disjoint_left.mp dis hv
          (mem_sdiff.mp (bad (mem_sdiff.mpr ⟨mem_union_left _ hv,nv⟩))).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card inc))
  rintro ⟨H,sub,t⟩
  have hh := (count t).trans (card_le_card (sdiff_subset_sdiff sub (Subset.refl _)))
  rw [card_sdiff (range_mono (Nat.sub_le n k)),card_range,card_range] at hh
  omega

private theorem omitted (d n : ℕ) :
    ((range n).filter fun i => i%d = n%d).card ≤ n/d := by
  let Z := (range n).filter fun i => i%d = n%d
  have small (a : ℕ) (m : a ∈ Z) : a/d < n/d := by
    obtain ⟨lo,e⟩ := mem_filter.mp m
    have j := mem_range.mp lo
    by_contra! h
    have := Nat.mul_le_mul_left d h
    have := Nat.div_add_mod a d
    have := Nat.div_add_mod n d
    omega
  have inc : Z.image (fun a => a/d) ⊆ range (n/d) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (small a ha)
  have inj : Set.InjOn (fun a => a/d) ↑Z := by
    intro a ha b hb e
    have ev : a/d=b/d := e
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    have p := Nat.div_add_mod a d
    rw [ev] at p
    have := Nat.div_add_mod b d
    omega
  have := card_le_card inc
  rwa [card_image_of_injOn inj,card_range] at this

noncomputable def visible (d l n : ℕ) := (colors (model d l) (range n)).erase 0

private theorem visible_add (d l n : ℕ) :
    (visible d l n).card+n ≤ (visible d l (n+1)).card + (if n < l then n/d else 0) := by
  let Z := (range n).filter fun i => ¬(n < l ∧ i%d=n%d)
  let f := fun i => Nat.pair i n+1
  have new (i : ℕ) (hi : i ∈ Z) : f i ∈ visible d l (n+1) := by
    obtain ⟨m,no⟩ := mem_filter.mp hi
    have a := mem_range.mp m
    apply mem_erase.mpr
    refine ⟨by simp [f],(mem_colors _).mpr ⟨i,mem_range.mpr (by omega),n,
      mem_range.mpr (by omega),a.ne,?_⟩⟩
    simp only [model,f,max_eq_right a.le,min_eq_left a.le,if_neg no]
  have old : visible d l n ⊆ visible d l (n+1) := by
    intro i hi
    obtain ⟨ne,c⟩ := mem_erase.mp hi
    obtain ⟨x,hx,y,hy,t,e⟩ := (mem_colors _).mp c
    have sub := range_mono (show n ≤ n+1 by omega)
    exact mem_erase.mpr ⟨ne,(mem_colors _).mpr ⟨x,sub hx,y,sub hy,t,e⟩⟩
  have dis : Disjoint (visible d l n) (Z.image f) := by
    apply disjoint_left.mpr
    intro i hi m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    obtain ⟨p,hp,q,hq,_,e⟩ := (mem_colors _).mp (mem_erase.mp hi).2
    have lt := max_lt (mem_range.mp hp) (mem_range.mp hq)
    simp only [model,f] at e
    split at e
    · omega
    have := (Nat.pair_eq_pair.mp (Nat.succ.inj e)).2
    omega
  have inj : Function.Injective f := fun _ _ e => (Nat.pair_eq_pair.mp (Nat.succ.inj e)).1
  have sb : visible d l n ∪ Z.image f ⊆ visible d l (n+1) := by
    refine union_subset old ?_
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact new a ha
  have cost := card_le_card sb
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at cost
  have part := filter_card_add_filter_neg_card_eq_card (s := range n)
    (fun i => n < l ∧ i%d=n%d)
  rw [card_range] at part
  unfold Z at cost
  by_cases t : n < l
  · simp only [t,true_and,if_true] at part cost ⊢
    have := omitted d n
    omega
  simp [t] at cost ⊢
  omega

theorem model_lower (hd : 2 ≤ d) (h : d < n-k) :
    boundR d k n ≤ score (model d (n-k)) (range n) := by
  let l := n-k
  have core (a : ℕ) (ha : a ≤ l) : tur d a ≤ (visible d l a).card := by
    induction a with
    | zero => simp [tur]
    | succ a ih =>
      have q := visible_add d l a
      rw [if_pos (by omega : a < l)] at q
      rw [tur_step]
      have := ih (by omega)
      omega
  have out (a : ℕ) (ha : l ≤ a) : (a.choose 2:ℤ) - (l.choose 2:ℤ) + tur d l ≤
      (visible d l a).card := by
    induction a,ha using Nat.le_induction with
    | base => simpa using core l le_rfl
    | succ a ha ih =>
      have q := visible_add d l a
      rw [if_neg (by omega : ¬ a < l)] at q
      rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]
      omega
  have b := out n (Nat.sub_le n k)
  unfold visible at b
  have m : 0 ∈ colors (model d l) (range n) := by
    apply (mem_colors _).mpr
    refine ⟨0,mem_range.mpr (by omega),d,mem_range.mpr (by omega),
      show 0 ≠ d by omega,?_⟩
    simp [model,show d < l from h,show l ≠ 0 by omega]
  rw [card_erase_of_mem m] at b
  have := card_pos.mpr ⟨_,m⟩
  unfold boundR score
  rw [no_holes _ (model_complete d (n-k) _)]
  unfold l at *
  omega
end Pack
