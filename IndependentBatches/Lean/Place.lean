/- Adapted from QingCaiA, rainbow-packing-extensions v2 (Zenodo 25684633), MIT. -/
import Labels
import Anchored
import Pack.Representatives

namespace Pack.Blocks
open Finset
open scoped Classical
variable {d r s u t z : ℕ} {L : ℕ → Finset ℕ}
  {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V} {R : V → Finset V}

/-- Compare only prescribed edges. An unused edge to a previously placed
    point need not have been selected in the associated row. -/
theorem arbitrary_rainbow {g : ℕ → V} (lo : d+2 ≤ u) (cl : ∀ i < d+2, L i = range i)
    (p : ∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2)) (js : J ⊆ S) (jb : J ⊆ B) (br : Bright G J)
    (lines : Lines G S J B R) (inj : Set.InjOn g ↑(range u))
    (im : ∀ i < d+2, g i ∈ J)
    (hit : ∀ i, d+2 ≤ i → i < u → ∀ j ∈ L i, g i ∈ R (g j)) :
    Realizes G u L g := by
  have before {i j : ℕ} (hi : i < u) (hj : j ∈ L i) : j < i ∧ j < d+2 := by
    by_cases a : i < d+2
    · rw [cl i a,mem_range] at hj
      exact ⟨hj,hj.trans a⟩
    have := mem_range.mp (p i (le_of_not_gt a) hi hj)
    omega
  have eqi {i j : ℕ} (hi : i < u) (hj : j < u) (e : g i = g j) : i = j :=
    inj (mem_range.mpr hi) (mem_range.mpr hj) e
  have adj (i : ℕ) (hi : i < u) (j : ℕ) (hj : j ∈ L i) : G.adj (g i) (g j) := by
    obtain ⟨a,b⟩ := before hi hj
    by_cases m : i < d+2
    · exact br.1 _ (im i m) _ (im j b) (fun e => a.ne' (eqi hi (a.trans hi) e))
    exact ((lines _ (im j b)).2.2.1 _ (hit i (le_of_not_gt m) hi j hj)).1
  have core {i j : ℕ} (hi : i < d+2) (hj : j ∈ L i) : G.col (g i) (g j) ∈ colors G J :=
    (mem_colors G).mpr ⟨_,im i hi,_,im j (before (hi.trans_le lo) hj).2,
      adj i (hi.trans_le lo) j hj,rfl⟩
  refine ⟨inj,adj,?_⟩
  intro i hi j hj l hl q hq e
  obtain ⟨ji,jd⟩ := before hi hj
  obtain ⟨ql,qd⟩ := before hl hq
  have ju := ji.trans hi
  have qu := ql.trans hl
  by_cases a : i < d+2 <;> by_cases c : l < d+2
  · rcases both_ends G br.2 (im i a) (im j jd) (adj i hi j hj)
      (im l c) (im q qd) (adj l hl q hq) e with h|h
    · exact ⟨eqi hi hl h.1,eqi ju qu h.2⟩
    have := eqi hi qu h.1
    have := eqi ju hl h.2
    omega
  · exact (((lines _ (im q qd)).2.2.1 _ (hit l (by omega) hl q hq)).2.2
      (e ▸ core a hj)).elim
  · exact (((lines _ (im j jd)).2.2.1 _ (hit i (by omega) hi j hj)).2.2
      (e.symm ▸ core c hq)).elim
  obtain ⟨w,v⟩ := spoke_eq G lines jb js (im j jd) (im q qd)
    (hit i (by omega) hi j hj) (hit l (by omega) hl q hq) e
  exact ⟨eqi hi hl w,eqi ju qu v⟩

def Plan (both : Bool) (d r s : ℕ) (L : ℕ → Finset ℕ) : Prop :=
  d+2 ≤ s ∧ s ≤ r ∧ (∀ i, i < d+2 → L i = range i) ∧
  ∃ u, d+2 ≤ u ∧ u ≤ s ∧
    (∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2)) ∧
    PairTest d u L ∧ (both = true → TripleTest d u L) ∧
    ∀ i, u ≤ i → i < s → L i ⊆ range i ∧ (L i).card ≤ d-1

def Room (d b r n : ℕ) : Prop :=
  ∃ a, r ≤ a ∧ d*b ≤ n+a ∧ 100*a < b ∧ (2*d-1)*b + 2*(d+2)*r < 2*n

theorem place (du : d+2 ≤ u) (us : u ≤ s) (sr : s ≤ r)
    (cl : ∀ i, i < d+2 → L i = range i)
    (p : ∀ i, d+2 ≤ i → i < u → L i ⊆ range (d+2))
    (tail : ∀ i, u ≤ i → i < s → L i ⊆ range i ∧ (L i).card ≤ d-1)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (sz : J.card = d+2) (br : Bright G J)
    (buffer : r+z < S.card) (avail : B.card+s ≤ z) (space : (d-1)*(t+r)+z < S.card) (jb : Disjoint J B)
    (lines : Lines G S J (J ∪ B) R) (lay : Layout S J R r d u L) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = s ∧ WithRoot G s L U (d+2) J := by
  obtain ⟨f,inj,im,lay'⟩ := lay
  have pools (i : ℕ) (di : d+2 ≤ i) (iu : i < u) :
      ∃ Y ⊆ S, r < Y.card ∧ Disjoint Y (J ∪ B) ∧ ∀ j ∈ L i, Y ⊆ R (f j) := by
    by_cases h : (L i).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨Y,ys,len,hit⟩ := lay' i di iu
      exact ⟨Y,ys,len,Disjoint.mono_left (hit _ (mem_image_of_mem f hj))
        (lines _ (im j (mem_range.mp (p i di iu hj)))).2.1,
        fun x hx => hit _ (mem_image_of_mem f hx)⟩
    · have emp := not_nonempty_iff_eq_empty.mp h
      -- Empty targets also need a fresh value outside the reserved supports.
      exact ⟨S \ (J ∪ B),sdiff_subset,by
        rw [card_sdiff (union_subset js bs)]
        have := card_union_le J B
        omega,sdiff_disjoint,by simp [emp]⟩
  let Y (i : ℕ) := if h : d+2 ≤ i ∧ i < u then (pools i h.1 h.2).choose else ∅
  have yp (i : ℕ) (di : d+2 ≤ i) (iu : i < u) :
      Y i ⊆ S ∧ r < (Y i).card ∧ Disjoint (Y i) (J ∪ B) ∧
        ∀ j ∈ L i, Y i ⊆ R (f j) := by
    simp only [Y,dif_pos (And.intro di iu)]
    exact (pools i di iu).choose_spec
  obtain ⟨g,ig,keep,ok⟩ := extend_injective Y du inj
    (fun i di iu => (us.trans sr).trans (yp i di iu).2.1.le)
  have core (i : ℕ) (di : i < d+2) : g i ∈ J := by rw [keep i di]; exact im i di
  have hit (i : ℕ) (di : d+2 ≤ i) (iu : i < u) (j : ℕ) (hj : j ∈ L i) :
      g i ∈ R (g j) := by
    rw [keep j (mem_range.mp (p i di iu hj))]
    exact (yp i di iu).2.2.2 j hj (ok i di iu)
  have rainbow := arbitrary_rainbow G du cl p js subset_union_left br lines ig core hit
  let H := (range u).image g
  have mem (x : V) (hx : x ∈ H) : x ∈ S ∧ x ∉ B := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases di : i < d+2
    · exact ⟨js (core i di),disjoint_left.mp jb (core i di)⟩
    have y := ok i (by omega) (mem_range.mp hi)
    have a := yp i (by omega) (mem_range.mp hi)
    exact ⟨a.1 y,fun m => disjoint_left.mp a.2.2.1 y (mem_union_right _ m)⟩
  have prior (i : ℕ) (hi : i < s) : L i ⊆ range i := by
    by_cases di : i < d+2
    · exact le_of_eq (cl i di)
    by_cases iu : i < u
    · exact (p i (by omega) iu).trans (range_mono (by omega))
    exact (tail i (by omega) hi).1
  have size : H.card = u := by unfold H; rw [card_image_of_injOn ig,card_range]
  have sp : (d-1)*(t+s) + (B.card+s) < S.card :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left sr t)) avail).trans_lt space
  have coreEq : (range (d+2)).image g = J := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact core i (mem_range.mp hi)
    rw [card_image_of_injOn (ig.mono (show ↑(range (d+2)) ⊆ (↑(range u) : Set ℕ) from
      fun _ h => range_mono du h)),card_range,sz]
  obtain ⟨U,sub,dis,_,len,cp⟩ := anchored_tail G du us prior (fun i a h => (tail i a h).2)
    loss bs (show H ⊆ S from fun x hx => (mem x hx).1)
    (disjoint_left.mpr fun x hx => (mem x hx).2) size ⟨g,rfl,rainbow,coreEq⟩ sp
  exact ⟨U,sub,dis,len,cp⟩

theorem prescribed (hd : 2 ≤ d) (fit : Plan true d r s L)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (jb : Disjoint J B)
    (sz : J.card = d+2) (br : Bright G J)
    (avail : B.card+s ≤ z) (space : (d-1)*(t+r)+z < S.card)
    (room : Room d (t+r+z) r S.card) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = s ∧ WithRoot G s L U (d+2) J := by
  obtain ⟨_,sr,cl,u,du,us,p,pair,triple,tail⟩ := fit
  obtain ⟨R,lines,cost⟩ := get_lines G js loss (J ∪ B)
  have large (x : V) (hx : x ∈ J) : S.card ≤ (R x).card + (t+r+z) := by
    have := cost x hx
    have := card_union_le J B
    omega
  obtain ⟨a,ra,sl,bg,rm⟩ := room
  have buffer : r+z < S.card := by
    have := Nat.mul_le_mul_right (t+r) (show 1 ≤ d-1 by omega)
    omega
  refine place G du us sr cl p tail loss bs js sz br buffer avail space jb lines ?_
  rcases dichotomy hd sz (fun x hx => (lines x hx).1) large ra sl bg rm with h|h
  · exact place_pair sz pair p h
  exact place_triple sz (triple rfl) p h

end Pack.Blocks
