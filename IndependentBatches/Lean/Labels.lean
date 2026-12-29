import Blocks

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {S J : Finset V} {d r u : ℕ}
  {R : V → Finset V} {L : ℕ → Finset ℕ}

/-- The two decompositions are independent choices of labels. -/
def PairTest (d u : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  ∃ X ⊆ range (d+2), X.card = d-2 ∧ ∃ A ⊆ range (d+2) \ X, A.card = 2 ∧
    ∀ i, d+2 ≤ i → i < u →
      (∃ x ∈ X, x ∉ L i) ∨ L i ⊆ X ∪ A ∨ L i ⊆ range (d+2) \ A

def TripleTest (d u : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  ∃ X ⊆ range (d+2), X.card = d-1 ∧
    ∀ i, d+2 ≤ i → i < u → (∃ x ∈ X, x ∉ L i) ∨ L i ⊆ X

def Layout (S J : Finset V) (R : V → Finset V) (r d u : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  ∃ f : ℕ → V, Set.InjOn f ↑(range (d+2)) ∧ (∀ i < d+2, f i ∈ J) ∧
    ∀ i, d+2 ≤ i → i < u → Pool S R r ((L i).image f)

def Maps (f : ℕ → V) (X : Finset ℕ) (Z : Finset V) : Prop :=
  Set.InjOn f ↑X ∧ ∀ i ∈ X, f i ∈ Z

omit [LinearOrder V] in
theorem match_block (w : V) {X : Finset ℕ} {Z : Finset V} (h : X.card = Z.card) :
    ∃ f : ℕ → V, Maps f X Z := by
  let eq : X ≃ Z := (equivFinOfCardEq h).trans (equivFinOfCardEq rfl).symm
  let f (i : ℕ) := if t : i ∈ X then (eq ⟨i,t⟩).val else w
  have e (i : ℕ) (t : i ∈ X) : f i = (eq ⟨i,t⟩).val := dif_pos t
  refine ⟨f,?_,fun i hi => (e i hi).symm ▸ (eq ⟨i,hi⟩).property⟩
  intro i hi j hj q
  rw [e i hi,e j hj] at q
  exact congrArg Subtype.val (eq.injective (Subtype.ext q))

theorem fuse {X U : Finset ℕ} {A B : Finset V} {f g : ℕ → V}
    (_xu : X ⊆ U) (ab : A ⊆ B) (fm : Maps f X A) (gm : Maps g (U \ X) (B \ A)) :
    ∃ h, Maps h U B ∧ (∀ i ∈ X, h i = f i) ∧ (∀ i ∈ U \ X, h i = g i) := by
  let h (i : ℕ) := if i ∈ X then f i else g i
  have l (i : ℕ) (hi : i ∈ X) : h i = f i := if_pos hi
  have r' (i : ℕ) (hi : i ∈ U \ X) : h i = g i := if_neg (mem_sdiff.mp hi).2
  have im (i : ℕ) (hi : i ∈ U) : h i ∈ B := by
    by_cases ix : i ∈ X
    · rw [l i ix]; exact ab (fm.2 _ ix)
    have k := mem_sdiff.mpr ⟨hi,ix⟩
    rw [r' i k]; exact (mem_sdiff.mp (gm.2 _ k)).1
  have apart (i : ℕ) (hi : i ∈ X) (j : ℕ) (hj : j ∈ U \ X) : h i ≠ h j := by
    rw [l i hi,r' j hj]
    exact fun e => (mem_sdiff.mp (gm.2 _ hj)).2 (e ▸ fm.2 _ hi)
  refine ⟨h,⟨?_,im⟩,l,r'⟩
  intro i hi j hj e
  have pick (k : ℕ) (hk : k ∈ U) : k ∈ X ∨ k ∈ U \ X := by
    by_cases kx : k ∈ X
    · exact .inl kx
    exact .inr (mem_sdiff.mpr ⟨hk,kx⟩)
  rcases pick i hi with p|p <;> rcases pick j hj with q|q
  · rw [l i p,l j q] at e; exact fm.1 p q e
  · exact (apart _ p _ q e).elim
  · exact (apart _ q _ p e.symm).elim
  rw [r' i p,r' j q] at e; exact gm.1 p q e

theorem align_blocks {X A U : Finset ℕ} {Z P : Finset V}
    (ne : J.Nonempty) (size : U.card = J.card)
    (xu : X ⊆ U) (zj : Z ⊆ J) (eq : X.card = Z.card)
    (ax : A ⊆ U \ X) (pz : P ⊆ J \ Z) (eq' : A.card = P.card) :
    ∃ f, Maps f U J ∧ (∀ i ∈ X, f i ∈ Z) ∧ (∀ i ∈ A, f i ∈ P) ∧
      ∀ i ∈ U \ A, f i ∈ J \ P := by
  obtain ⟨w,_⟩ := ne
  have len : (U \ X).card = (J \ Z).card := by rw [card_sdiff xu,card_sdiff zj,size,eq]
  have rest : ((U \ X) \ A).card = ((J \ Z) \ P).card := by rw [card_sdiff ax,card_sdiff pz,len,eq']
  obtain ⟨f,fm⟩ := match_block w eq
  obtain ⟨g,gm⟩ := match_block w eq'
  obtain ⟨h,hm⟩ := match_block w rest
  obtain ⟨k,km,kg,kh⟩ := fuse ax pz gm hm
  obtain ⟨l,lm,lf,lk⟩ := fuse xu zj fm km
  refine ⟨l,lm,fun i hi => ?_,fun i hi => ?_,?_⟩
  · rw [lf i hi]; exact fm.2 _ hi
  · rw [lk i (ax hi),kg i hi]; exact gm.2 _ hi
  intro i hi
  obtain ⟨iu,ia⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨lm.2 i iu,?_⟩
  by_cases ix : i ∈ X
  · rw [lf i ix]
    exact fun t => (mem_sdiff.mp (pz t)).2 (fm.2 _ ix)
  have v := mem_sdiff.mpr ⟨iu,ix⟩
  have a := mem_sdiff.mpr ⟨v,ia⟩
  rw [lk i v,kh i a]
  exact (mem_sdiff.mp (hm.2 i a)).2

omit [LinearOrder V] in
theorem restrict_pool {A B : Finset V} (pool : Pool S R r B) (sub : A ⊆ B) :
    Pool S R r A := by
  obtain ⟨Y,ys,len,all⟩ := pool
  exact ⟨Y,ys,len,fun x hx => all _ (sub hx)⟩

theorem one_label {Z : Finset V} {f : ℕ → V} {X I : Finset ℕ}
    (single : Singles S J R r Z) (xs : X ⊆ range (d+2))
    (map : Maps f (range (d+2)) J) (fz : ∀ x ∈ X, f x ∈ Z)
    (low : I ⊆ range (d+2)) (omit' : ∃ x ∈ X, x ∉ I) : Pool S R r (I.image f) := by
  obtain ⟨x,hx,no⟩ := omit'
  apply restrict_pool (single.2 _ (fz _ hx))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_erase.mpr ⟨fun e => no (map.1 (low hi) (xs hx) e ▸ hi),map.2 i (low hi)⟩

theorem place_pair (sz : J.card = d+2) (p : PairTest d u L)
    (low : ∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2))
    (shape : Paired S J R r d) : Layout S J R r d u L := by
  obtain ⟨X,xs,len,A,ax,ac,good⟩ := p
  obtain ⟨Z,sing,zl,P,pz,pc,one,two⟩ := shape
  obtain ⟨f,map,fz,fp,fq⟩ := align_blocks (card_pos.mp (show 0 < J.card by omega))
    ((card_range _).trans sz.symm) xs sing.1 (len.trans zl.symm) ax pz (ac.trans pc.symm)
  refine ⟨f,map.1,fun i hi => map.2 i (mem_range.mpr hi),?_⟩
  intro i hi iu
  rcases good i hi iu with o|o|o
  · exact one_label sing xs map fz (low i hi iu) o
  · apply restrict_pool one
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp (o hj) with jx|ja
    · exact mem_union_left _ (fz _ jx)
    exact mem_union_right _ (fp _ ja)
  apply restrict_pool two
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact fq _ (o hj)

theorem place_triple (sz : J.card = d+2) (p : TripleTest d u L)
    (low : ∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2))
    (shape : Triple S J R r d) : Layout S J R r d u L := by
  obtain ⟨X,xs,len,good⟩ := p
  obtain ⟨Z,sing,zl,pool⟩ := shape
  obtain ⟨f,inj,im,fz⟩ := align_clique (by omega) sz xs sing.1 (len.trans zl.symm)
  refine ⟨f,inj,im,?_⟩
  intro i hi iu
  rcases good i hi iu with o|o
  · exact one_label sing xs ⟨inj,fun j hj => im j (mem_range.mp hj)⟩ fz (low i hi iu) o
  apply restrict_pool pool
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact fz _ (o hj)

end Pack.Blocks
