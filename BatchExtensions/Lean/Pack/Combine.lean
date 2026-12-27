import Pack.Layout
import Pack.Finish

namespace Pack
open Finset
open scoped Classical
variable {extra : Bool} {d r s u b t z : ℕ} {L : ℕ → Finset ℕ}
  {V : Type*} [LinearOrder V] (G : Graph V) {S J B : Finset V} {R : V → Finset V}

/-- Compare only prescribed edges. An unused edge to a previously placed
    point need not have been selected in the associated row. -/
theorem batch_rainbow {g : ℕ → V} (lo : d+2 ≤ u) (cl : ∀ i < d+2, L i = range i)
    (p : Batch extra d u L) (js : J ⊆ S) (jb : J ⊆ B) (br : Bright G J)
    (lines : Lines G S J B R) (inj : Set.InjOn g ↑(range u))
    (im : ∀ i < d+2, g i ∈ J)
    (hit : ∀ i, d+2 ≤ i → i < u → ∀ j ∈ L i, g i ∈ R (g j)) :
    Realizes G u L g := by
  have before {i j : ℕ} (hi : i < u) (hj : j ∈ L i) : j < i ∧ j < d+2 := by
    by_cases a : i < d+2
    · rw [cl i a,mem_range] at hj
      exact ⟨hj,hj.trans a⟩
    have := mem_range.mp (batch_sub p (le_of_not_gt a) hi hj)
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

theorem grow_batch (fit : Admissible extra d r s L)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (jb : Disjoint J B)
    (sz : J.card = d+2) (br : Bright G J)
    (avail : B.card+s ≤ z) (space : (d-1)*(t+r)+z < S.card)
    (room : Capacity extra d (t+r+z) r S.card) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = s ∧ CopyOn G s L U := by
  obtain ⟨ds,sr,cl,u,du,us,p,tail⟩ := fit
  obtain ⟨R,lines,cost⟩ := get_lines G js loss (J ∪ B)
  have large (x : V) (hx : x ∈ J) : S.card ≤ (R x).card + (t+r+z) := by
    have := cost x hx
    have := card_union_le J B
    omega
  obtain ⟨f,inj,im,pools⟩ := choose_layout G p sz lines large room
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
    rw [keep j (mem_range.mp (batch_sub p di iu hj))]
    exact (yp i di iu).2.2.2 j hj (ok i di iu)
  have rainbow := batch_rainbow G du cl p js subset_union_left br lines ig core hit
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
    · exact (batch_sub p (by omega) iu).trans (range_mono (by omega))
    exact (tail i (by omega) hi).1
  have size : H.card = u := by unfold H; rw [card_image_of_injOn ig,card_range]
  have sp : (d-1)*(t+s) + (B.card+s) < S.card :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left sr t)) avail).trans_lt space
  obtain ⟨U,sub,dis,_,len,cp⟩ := finish_tail G us prior (fun i a h => (tail i a h).2)
    loss bs (show H ⊆ S from fun x hx => (mem x hx).1)
    (disjoint_left.mpr fun x hx => (mem x hx).2) size ⟨g,rfl,rainbow⟩ sp
  exact ⟨U,sub,dis,len,cp⟩

end Pack
