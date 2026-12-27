import Pack.Relabel
import Pack.Representatives
import Pack.ManyRows

namespace Pack
open Finset
open scoped Classical

/-- The second option allows different omitted labels in the same piece. -/
def Batch (extra : Bool) (d u : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  (∃ X ⊆ range (d+2), X.card = width d ∧ ∀ i, d+2 ≤ i → i < u → L i ⊆ X) ∨
  (extra = true ∧ 3 ≤ d ∧ ∃ X ⊆ range (d+2), X.card = d-2 ∧
    ∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2) ∧ ∃ j ∈ X, j ∉ L i)

def Admissible (extra : Bool) (d r s : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  d+2 ≤ s ∧ s ≤ r ∧ (∀ i, i < d+2 → L i = range i) ∧
  ∃ u, d+2 ≤ u ∧ u ≤ s ∧ Batch extra d u L ∧
    ∀ i, u ≤ i → i < s → L i ⊆ range i ∧ (L i).card ≤ d-1

def Capacity (extra : Bool) (d b r n : ℕ) : Prop :=
  (d+2)*(b + (d+2).choose (width d)*r) < (d+2+1-width d)*n ∧
  (extra = true → (2*d-1)*b + 2*(d+2)*r < 2*n)

variable {extra : Bool} {d r s u b : ℕ} {L : ℕ → Finset ℕ}
  {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V} {R : V → Finset V}

theorem shared_iff : Shared d r s L ↔ Admissible false d r s L := by
  constructor
  · rintro ⟨lo,hi,c,u,a,h,X,sub,sz,f,t⟩
    exact ⟨lo,hi,c,u,a,h,Or.inl ⟨X,sub,sz,f⟩,t⟩
  rintro ⟨lo,hi,c,u,a,h,(⟨X,sub,sz,f⟩|⟨e,_⟩),t⟩
  · exact ⟨lo,hi,c,u,a,h,X,sub,sz,f,t⟩
  cases e

theorem batch_sub (p : Batch extra d u L) {i : ℕ} (di : d+2 ≤ i) (iu : i < u) :
    L i ⊆ range (d+2) := by
  rcases p with ⟨X,sub,_,f⟩|⟨_,_,X,_,_,f⟩
  · exact (f i di iu).trans sub
  exact (f i di iu).1

/-- First find the pools, then assign the clique labels. -/
theorem choose_layout (p : Batch extra d u L) (sz : J.card = d+2)
    (lines : Lines G S J B R) (large : ∀ x ∈ J, S.card ≤ (R x).card + b)
    (room : Capacity extra d b r S.card) :
    ∃ f : ℕ → V, Set.InjOn f ↑(range (d+2)) ∧ (∀ i < d+2, f i ∈ J) ∧
      ∀ i, d+2 ≤ i → i < u → ∃ Y ⊆ S, r < Y.card ∧ Disjoint Y B ∧
        ∀ j ∈ L i, Y ⊆ R (f j) := by
  have inside (x : V) (hx : x ∈ J) := (lines x hx).1
  rcases p with ⟨X,xs,hx,c⟩|⟨e,hd,X,xs,hx,c⟩
  · obtain ⟨h1,h2⟩ := width_limits d
    obtain ⟨A,aj,ha,Y,ys,hy,all⟩ := common_rows (r := r) R inside large h1
      (h2.trans sz.ge) (by rw [sz]; exact room.1)
    obtain ⟨f,inj,im,ok⟩ := align_clique (by omega) sz xs aj (hx.trans ha.symm)
    obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨f,inj,im,fun i di iu => ⟨Y,ys,hy,
      Disjoint.mono_left (all x xa) (lines x (aj xa)).2.1,
      fun j hj => all (f j) (ok j (c i di iu hj))⟩⟩
  obtain ⟨A,aj,ha,pools⟩ := many_rows R inside large hd sz (room.2 e)
  obtain ⟨f,inj,im,ok⟩ := align_clique (by omega) sz xs aj (hx.trans ha.symm)
  refine ⟨f,inj,im,?_⟩
  intro i di iu
  obtain ⟨li,j,jx,miss⟩ := c i di iu
  obtain ⟨Y,ys,hy,all⟩ := pools (f j) (ok j jx)
  obtain ⟨x,xj,xa⟩ := exists_mem_not_mem_of_card_lt_card (show A.card < J.card by omega)
  have ne : x ≠ f j := fun h => xa (h.symm ▸ ok j jx)
  refine ⟨Y,ys,hy,Disjoint.mono_left (all x xj ne) (lines x xj).2.1,?_⟩
  intro q hq
  exact all (f q) (im q (mem_range.mp (li hq))) (fun h => miss (inj (li hq) (xs jx) h ▸ hq))

end Pack
