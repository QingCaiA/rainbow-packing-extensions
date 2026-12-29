/- Adapted from QingCaiA, rainbow-packing-extensions v2 (Zenodo 25684633), MIT. -/
import FreeRoot
import Pack.ExamplesBatch
import Pack.MainResult
import Mathlib.Algebra.BigOperators.Fin

namespace Pack.Blocks
open Finset
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {d r t z : ℕ} 

/-- Reserve the current seed while growing the tail. The returned support
    occupies exactly the sum of the prescribed orders. -/
private theorem reserve (hd : 2 ≤ d) {m : ℕ} {H : Finset V}
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (space : (d-1)*(t+r)+z < S.card) (room : Flexible d (t+r+z) r z S.card)
    (tiles : Tiles (Bright G) (d+2) m H) :
    H ⊆ S → ∀ B ⊆ S, Disjoint H B →
    ∀ (a : Fin m → ℕ) (P : Fin m → ℕ → Finset ℕ),
    (∀ i, Plan false d r (a i) (P i)) →
    B.card + (∑ i, a i) ≤ z →
    ∃ T ⊆ S, Disjoint T B ∧ T.card = (∑ i, a i) ∧ Mixed G T a P := by
  induction tiles with
  | nil =>
    intro _ _ _ _ _ _ _ _
    exact ⟨∅,empty_subset _,disjoint_empty_left _,by simp,
      Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @add k H J _ sz br di ih =>
    intro sub B bs avoid a P fit avail
    have js : J ⊆ S := subset_union_left.trans sub
    have hs : H ⊆ S := subset_union_right.trans sub
    have jb : Disjoint J B := Disjoint.mono_left subset_union_left avoid
    have hb : Disjoint H B := Disjoint.mono_left subset_union_right avoid
    have hj : Disjoint H (J ∪ B) := disjoint_union_right.mpr ⟨di.symm,hb⟩
    rw [Fin.sum_univ_succ] at avail
    have tail : (J ∪ B).card + (∑ i : Fin k, a i.succ) ≤ z := by
      have := card_union_le J B
      have := (fit 0).1
      omega
    obtain ⟨T,ts,dis,bound,f,ok,sep⟩ := ih hs (J ∪ B) (union_subset js bs) hj
      (fun i => a i.succ) (fun i => P i.succ) (fun i => fit i.succ) tail
    obtain ⟨tj,tb⟩ := disjoint_union_right.mp dis
    have front : (T ∪ B).card + a 0 ≤ z := by
      have := card_union_le T B
      omega
    obtain ⟨U,us,apart,len,g,im,yes⟩ := free_root G hd (fit 0) loss (union_subset ts bs)
      js (disjoint_union_right.mpr ⟨tj.symm,jb⟩) sz br front space room
    obtain ⟨ut,ub⟩ := disjoint_union_right.mp apart
    refine ⟨U ∪ T,union_subset us ts,disjoint_union_left.mpr ⟨ub,tb⟩,?_,
      Fin.cases U f,?_,?_⟩
    · rw [Fin.sum_univ_succ,card_union_of_disjoint ut,len,bound]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact ⟨subset_union_left,len,g,im,yes⟩
      | succ i =>
        simp only [Fin.cases_succ]
        exact ⟨(ok i).1.trans subset_union_right,(ok i).2⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ]
    · exact (ne rfl).elim
    · exact Disjoint.mono_right (ok _).1 ut
    · exact Disjoint.mono_left (ok _).1 ut.symm
    exact sep _ _ (fun e => ne (congrArg Fin.succ e))

variable {m : ℕ} {a : Fin m → ℕ} {P : Fin m → ℕ → Finset ℕ}

theorem grow (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (loss : ∀ x ∈ S, (S.card : ℤ) - t ≤ score G S - score G (S.erase x))
    (space : (d-1)*(t+r) + (∑ i, a i) < S.card)
    (room : Flexible d (t+r+(∑ i,a i)) r (∑ i,a i) S.card)
    (cl : HasTiles (Bright G) (d+2) S m) : Mixed G S a P := by
  obtain ⟨H,sub,h⟩ := cl
  obtain ⟨T,ts,_,_,f,ok,sep⟩ := reserve G hd loss space room h sub ∅ (empty_subset _)
    (disjoint_empty_right _) a P fit (by simp)
  exact ⟨f,fun i => ⟨(ok i).1.trans ts,(ok i).2⟩,sep⟩

theorem seed (fit : ∀ i, Plan false d r (a i) (P i)) (pack : Mixed G S a P) :
    HasTiles (Bright G) (d+2) S m := by
  obtain ⟨f,ok,sep⟩ := pack
  have seed (i : Fin m) := clique_of_copy G (fit i).1 (fit i).2.2.1 (ok i).2.2
  exact tiles_of_indexed (fun i => (seed i).choose)
    (fun i => ⟨(seed i).choose_spec.1.trans (ok i).1,(seed i).choose_spec.2⟩)
    (fun i j ne => Disjoint.mono (seed i).choose_spec.1 (seed j).choose_spec.1 (sep i j ne))



variable {k n : ℕ} {a : Fin (k+1) → ℕ} {P : Fin (k+1) → ℕ → Finset ℕ}

theorem near (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (hn : threshold d r k (∑ i,a i) ≤ S.card)
    (near : boundR d k S.card < score G S + batchL d r k (∑ i,a i)) :
    Mixed G S a P ↔ HasTiles (Bright G) (d+2) S (k+1) := by
  obtain ⟨lt,_,cap⟩ := begin_scale hd hn
  refine ⟨seed G fit,fun cl => surplus_transfer G
    (P := fun W => HasTiles (Bright G) (d+2) W (k+1))
    (Q := fun W => Mixed G W a P) (b := boundR d k) lt ?_
    (fun W sub => mixed_mono G sub) ?_ ?_ near cl⟩
  · let T := stopAt d r k (∑ i,a i)
    rw [show S.card-T = S.card-1-T+1 by omega,Nat.succ_mul]
    unfold T
    omega
  · intro W _ big
    exact all_cliques_upper G hd (scale hd big).1
  intro W _ big pile loss
  obtain ⟨_,_,kw,space,room⟩ := scale hd big
  refine grow G hd fit ?_ space room pile
  intro x hx
  have := boundR_step d kw
  have := loss x hx
  omega

theorem upper (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (hn : threshold d r k (∑ i,a i) ≤ S.card) (no : ¬Mixed G S a P) :
    score G S ≤ boundR d k S.card := by
  by_contra! high
  have avoid := mt (near G hd fit hn (by omega)).mpr no
  have := all_cliques_upper G hd (scale hd (begin_scale hd hn).1).1 avoid
  omega

theorem equality (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (hn : threshold d r k (∑ i,a i) ≤ S.card) :
    (¬Mixed G S a P ∧ score G S = boundR d k S.card) ↔ BalancedHost G S d k := by
  obtain ⟨lt,pos,_⟩ := begin_scale hd hn
  obtain ⟨ok,q,_,_⟩ := scale hd lt
  constructor
  · rintro ⟨no,eq⟩
    exact balanced_necessary G hd ok q (mt (near G hd fit hn (by omega)).mpr no) eq.ge
  rintro ⟨full,W,sub,sz,⟨i,shape⟩,outer⟩
  rw [show S.card-k=W.card by omega] at q
  obtain ⟨no,eq⟩ := shape_sufficient G hd q sub sz full shape outer
  exact ⟨mt (seed G fit) no,eq⟩

theorem witness (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (hn : threshold d r k (∑ i,a i) ≤ n) :
    ∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n := by
  obtain ⟨_,q,kn,_⟩ := scale hd (begin_scale hd hn).1
  have hk : d < n-k := by have := Nat.div_le_self (n-k) d; omega
  exact ⟨model d (n-k),model_complete _ _ _,
    mt (seed _ fit) (model_avoids (by omega) kn.le),model_score_eq hd hk⟩

/-- Arbitrary host, sharp witness, all equality cases and existence equivalence. -/
theorem exact_list (hd : 2 ≤ d) (fit : ∀ i, Plan false d r (a i) (P i))
    (hn : threshold d r k (∑ i,a i) ≤ n) :
    (∃ F : Graph ℕ, Complete F (range n) ∧ ¬Mixed F (range n) a P ∧
      score F (range n) = boundR d k n) ∧
    ∀ (F : Graph V) (D : Finset V), D.card = n →
      (¬Mixed F D a P → score F D ≤ boundR d k n) ∧
      ((¬Mixed F D a P ∧ score F D = boundR d k n) ↔ BalancedHost F D d k) ∧
      (boundR d k n < score F D + batchL d r k (∑ i,a i) →
        (Mixed F D a P ↔ HasTiles (Bright F) (d+2) D (k+1))) := by
  refine ⟨witness hd fit hn,fun F D sz => ?_⟩
  subst n
  exact ⟨upper F hd fit hn,equality F hd fit hn,near F hd fit hn⟩

end Pack.Blocks
