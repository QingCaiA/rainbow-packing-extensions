import Pack.TooWide
import Pack.BatchDefs

namespace Pack
open Finset
open scoped Classical

/-- Restriction to the first clique uses no degree bound on later vertices. -/
theorem clique_of_copy {V : Type*} [LinearOrder V] (G : Graph V) {J : Finset V}
    {d s : ℕ} {L : ℕ → Finset ℕ} (lo : d+2 ≤ s)
    (cl : ∀ i, i < d+2 → L i = range i) (cp : CopyOn G s L J) :
    ∃ U ⊆ J, U.card = d+2 ∧ Bright G U := by
  obtain ⟨f,rfl,inj,ad,col⟩ := cp
  have fit : Fits d (d+2) (d+2) L :=
    ⟨le_rfl,le_rfl,cl,fun _ _ _ => by omega⟩
  have small : CopyOn G (d+2) L ((range (d+2)).image f) := by
    refine ⟨f,rfl,inj.mono ?_,fun i hi => ad i (hi.trans_le lo),?_⟩
    · exact range_mono lo
    intro i hi j hj p hp
    exact col i (hi.trans_le lo) j hj p (hp.trans_le lo)
  obtain ⟨U,sub,sz,bright⟩ := take_seed G fit small
  exact ⟨U,sub.trans (image_subset_image (range_mono lo)),sz,bright⟩

variable {d k n r s : ℕ} {L : ℕ → Finset ℕ}

theorem fits_shared (fit : Fits d r s L) : Shared d r s L := by
  exact ⟨fit.1,fit.2.1,fit.2.2.1,d+2,le_rfl,fit.1,range (width d),
    range_mono (width_limits d).2,card_range _,fun _ _ _ => by omega,fit.2.2.2⟩

/-- Every vertex following the clique joins exactly the same set X. -/
noncomputable def fullBatch (d : ℕ) (X : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if i < d+2 then range i else X

theorem fullBatch_shared {X : Finset ℕ} (lo : d+2 ≤ s)
    (sub : X ⊆ range (d+2)) (sz : X.card = width d) :
    Shared d s s (fullBatch d X) := by
  refine ⟨lo,le_rfl,fun _ hi => if_pos hi,s,lo,le_rfl,X,sub,sz,?_,fun _ _ _ => by omega⟩
  intro i hi _
  rw [fullBatch,if_neg (not_lt.mpr hi)]

/-- No permutation can make an instance with a nonempty full batch an
old ordered extension. Even an edge-preserving bijection into a possibly
denser old target on the same number of vertices would be impossible. -/
theorem fullBatch_not_ordered {X : Finset ℕ} (hd : 2 ≤ d) (long : d+2 < s)
    (sub : X ⊆ range (d+2)) (sz : X.card = width d) (fit : Fits d r s L)
    (f : ℕ → ℕ) (values : ∀ i, i < s → f i < s) (inj : Set.InjOn f ↑(range s)) :
    ¬ (∀ i, i < s → ∀ j ∈ fullBatch d X i, f j ∈ L (f i) ∨ f i ∈ L (f j)) := by
  intro keep
  have eq : (range s).image f = range s := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (values i (mem_range.mp hi))
    rw [card_image_of_injOn inj]
  obtain ⟨u,hu,last⟩ := mem_image.mp (show s-1 ∈ (range s).image f by
    rw [eq,mem_range]; omega)
  have us := mem_range.mp hu
  have final (v : ℕ) (hv : v < s)
      (edge : v ∈ fullBatch d X u ∨ u ∈ fullBatch d X v) : f v ∈ L (s-1) := by
    have e : f v ∈ L (f u) ∨ f u ∈ L (f v) :=
      edge.elim (fun m => keep u us v m) (fun m => (keep v hv u m).symm)
    rcases e with a|a
    · rwa [last] at a
    have := before_end fit (values v hv) a
    have := values v hv
    omega
  have neighbors : ∃ A ⊆ range s, d ≤ A.card ∧ A.image f ⊆ L (s-1) := by
    by_cases cu : u < d+2
    · refine ⟨(range (d+2)).erase u,(erase_subset _ _).trans (range_mono long.le),
        by rw [card_erase_of_mem (mem_range.mpr cu),card_range]; omega,?_⟩
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨ne,cv⟩ := mem_erase.mp hv
      have vc := mem_range.mp cv
      apply final v (vc.trans long)
      simp only [fullBatch,if_pos cu,if_pos vc,mem_range]
      omega
    have enough : d ≤ width d := by unfold width; split <;> omega
    refine ⟨X,sub.trans (range_mono long.le),by omega,?_⟩
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact final v ((mem_range.mp (sub hv)).trans long) (Or.inl (by
      rwa [fullBatch,if_neg cu]))
  obtain ⟨A,a,b,c⟩ := neighbors
  have i : Set.InjOn f ↑A := inj.mono (by exact a)
  have lim := card_le_card c
  rw [card_image_of_injOn i] at lim
  have := (fit.2.2.2 (s-1) (by omega) (by omega)).2
  omega

theorem shared_strict (hd : 2 ≤ d) (long : d+2 < s) :
    Shared d s s (fullBatch d (range (width d))) ∧
    ∀ (r : ℕ) (L : ℕ → Finset ℕ), Fits d r s L →
      ∀ f : ℕ → ℕ, (∀ i, i < s → f i < s) → Set.InjOn f ↑(range s) →
        ¬ (∀ i, i < s → ∀ j ∈ fullBatch d (range (width d)) i,
          f j ∈ L (f i) ∨ f i ∈ L (f j)) := by
  have sub := range_mono (width_limits d).2
  exact ⟨fullBatch_shared long.le sub (card_range _),
    fun _ _ fit => fullBatch_not_ordered hd long sub (card_range _) fit⟩

theorem tur_more_parts (hd : 0 < d) (hn : d+1 ≤ n) : tur d n < tur (d+1) n := by
  have mono (a : ℕ) : a/(d+1) ≤ a/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_succ d)).trans (Nat.div_mul_le_self a (d+1))
  have weak (a : ℕ) : tur d a ≤ tur (d+1) a := by
    induction a with
    | zero => simp [tur]
    | succ a ih =>
      rw [tur_step,tur_step (d+1)]
      have := mono a
      omega
  induction n,hn using Nat.le_induction with
  | base =>
    rw [tur_step,tur_step (d+1),Nat.div_self hd,Nat.div_eq_of_lt (Nat.lt_succ_self d)]
    have := weak d
    omega
  | succ n _ ih =>
    rw [tur_step,tur_step (d+1)]
    have := mono n
    omega

/-- Joining one new vertex to all D clique vertices makes K_(d+3).
The (d+1)-part model then exceeds the proposed d-part score. -/
theorem too_wide_large (hd : 3 ≤ d) (hn : d+2 ≤ n-k) :
    let F := model (d+1) (n-k)
    Complete F (range n) ∧ score F (range n) = boundR (d+1) k n ∧
      boundR d k n < score F (range n) ∧
      ¬Mixed F (range n) (fun _ : Fin (k+1) => d+3) (fun _ => range) := by
  let F := model (d+1) (n-k)
  have e : score F (range n) = boundR (d+1) k n := model_score_eq (by omega) (by omega)
  refine ⟨model_complete _ _ _,e,?_,?_⟩
  · rw [e]
    have := tur_more_parts (by omega : 0 < d) (show d+1 ≤ n-k by omega)
    unfold boundR
    omega
  have fit : Fits (d+1) (d+3) (d+3) range :=
    ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ _ _ => by omega⟩
  exact fun copies => model_avoids (show 0 < d+1 by omega) (show k ≤ n by omega)
    (mixed_seed F (fun _ => fit) copies)

end Pack
