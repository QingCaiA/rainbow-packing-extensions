import Pack.Peel

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- P tests a single vertex set only. No palette condition between tiles. -/
inductive Tiles (P : Finset V → Prop) (r : ℕ) : ℕ → Finset V → Prop
  | nil : Tiles P r 0 ∅
  | add {k H J} : Tiles P r k H → J.card = r → P J → Disjoint J H →
      Tiles P r (k+1) (J ∪ H)

def HasTiles (P : Finset V → Prop) (r : ℕ) (S : Finset V) (m : ℕ) : Prop :=
  ∃ H ⊆ S, Tiles P r m H

variable {P : Finset V → Prop}

theorem tiles_card (t : Tiles P r k H) : H.card = r*k := by
  induction t with
  | nil => simp
  | add _ size _ di ih =>
    rw [card_union_of_disjoint di,size,ih,Nat.mul_succ,add_comm]

theorem indexed_tiles (t : Tiles P r k H) :
    ∃ f : Fin k → Finset V, (∀ i, f i ⊆ H ∧ (f i).card = r ∧ P (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  induction t with
  | nil => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | @add k H J _ sz yes di ih =>
    obtain ⟨f,h,s⟩ := ih
    refine ⟨Fin.cases J f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cases_zero] using
          (show J ⊆ J ∪ H ∧ J.card = r ∧ P J from ⟨subset_union_left,sz,yes⟩)
      | succ i =>
        simp only [Fin.cases_succ]
        exact ⟨(h i).1.trans subset_union_right,(h i).2⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ]
    · exact (ne rfl).elim
    · exact Disjoint.mono_right (h _).1 di
    · exact Disjoint.mono_left (h _).1 di.symm
    exact s _ _ (fun e => ne (congrArg Fin.succ e))

theorem tiles_of_indexed (f : Fin k → Finset V)
    (h : ∀ i, f i ⊆ S ∧ (f i).card = r ∧ P (f i))
    (sep : ∀ i j, i ≠ j → Disjoint (f i) (f j)) : HasTiles P r S k := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,.nil⟩
  | succ k ih =>
    have step (i : Fin k) :
        f i.succ ⊆ S \ f 0 ∧ (f i.succ).card = r ∧ P (f i.succ) := by
      refine ⟨fun v hv => mem_sdiff.mpr ⟨(h _).1 hv,?_⟩,(h _).2⟩
      exact disjoint_left.mp (sep _ _ (Fin.succ_ne_zero i)) hv
    obtain ⟨H,sub,t⟩ := ih (S := S \ f 0) (fun i => f i.succ) step
      (fun i j ne => sep _ _ (by simpa using ne))
    exact ⟨_,union_subset (h 0).1 (sub.trans sdiff_subset),t.add (h 0).2.1
      (h 0).2.2 (disjoint_left.mpr (fun _ h0 hv => (mem_sdiff.mp (sub hv)).2 h0))⟩

theorem uncovered_free (sub : H ⊆ S) (hp : Tiles P r k H)
    (avoid : ¬HasTiles P r S (k+1)) : Free P r (S \ H) := by
  intro J sj sz yes
  exact avoid ⟨_,union_subset (sj.trans sdiff_subset) sub,hp.add sz yes
    (disjoint_left.mpr (fun _ m => (mem_sdiff.mp (sj m)).2))⟩

theorem palette_split (_sub : H ⊆ S) (U : Finset V) (e : U = S \ H)
    {z : ℕ} (rows : ∀ v ∈ H, (fresh G U v).card ≤ z) :
    score G S ≤ score G U + ((H.card.choose 2 : ℕ):ℤ) + (H.card:ℤ)*z := by
  let A := H.biUnion (fresh G U)
  have inc : colors G S ⊆ (colors G U ∪ colors G H) ∪ A := by
    intro i hi
    by_cases a : i ∈ colors G U
    · exact mem_union_left _ (mem_union_left _ a)
    obtain ⟨v,hv,w,hw,t,rfl⟩ := (mem_colors G).mp hi
    have rest (x : V) (m : x ∈ S) (n : x ∉ H) : x ∈ U := e ▸ mem_sdiff.mpr ⟨m,n⟩
    by_cases b : v ∈ H
    · by_cases c : w ∈ H
      · exact mem_union_left _ (mem_union_right _ ((mem_colors G).mpr ⟨v,b,w,c,t,rfl⟩))
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,b,(fresh_mem G).mpr ⟨w,rest w hw c,t,a,rfl⟩⟩)
    by_cases c : w ∈ H
    · rw [G.flip] at a ⊢
      exact mem_union_right _ (mem_biUnion.mpr ⟨w,c,(fresh_mem G).mpr
        ⟨v,rest v hv b,G.symm t,a,rfl⟩⟩)
    exact (a ((mem_colors G).mpr ⟨v,rest v hv b,w,rest w hw c,t,rfl⟩)).elim
  have co := (card_le_card inc).trans (card_union_le _ _)
  have ar : A.card ≤ H.card*z := by
    have h := sum_le_sum (s := H) rows
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact card_biUnion_le.trans h
  have := card_union_le (colors G U) (colors G H)
  have := total_pairs G H
  have c : (colors G H).card ≤ (edges G H).card := card_image_le
  have us : U ⊆ S := e ▸ sdiff_subset
  have hs : holes G U ⊆ holes G S := by
    intro a h
    simp only [holes,pairs,mem_filter,mem_product] at h ⊢
    exact ⟨⟨⟨us h.1.1.1,us h.1.1.2⟩,h.1.2⟩,h.2⟩
  have := card_le_card hs
  unfold score
  rw [← Nat.cast_mul]
  omega

end Pack
