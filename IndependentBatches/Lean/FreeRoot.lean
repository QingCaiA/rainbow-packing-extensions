import Switch
import Scale

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V)
  {S J B : Finset V} {d r s t z : ℕ} {L : ℕ → Finset ℕ}

theorem relax (fit : Plan true d r s L) : Plan false d r s L := by
  obtain ⟨c,h,cl,u,du,us,p,pair,_,tail⟩ := fit
  exact ⟨c,h,cl,u,du,us,p,pair,by simp,tail⟩

/-- One input clique suffices for a new copy outside B. Its support may change. -/
theorem free_root (hd : 2 ≤ d) (fit : Plan false d r s L)
    (loss : ∀ x ∈ S, (S.card:ℤ) - t ≤ score G S - score G (S.erase x))
    (bs : B ⊆ S) (js : J ⊆ S) (jb : Disjoint J B)
    (sz : J.card = d+2) (br : Bright G J)
    (avail : B.card+s ≤ z) (space : (d-1)*(t+r)+z < S.card)
    (room : Flexible d (t+r+z) r z S.card) :
    ∃ U ⊆ S, Disjoint U B ∧ U.card = s ∧ CopyOn G s L U := by
  obtain ⟨ds,sr,cl,u,du,us,p,pair,_,tail⟩ := fit
  obtain ⟨X,raw⟩ := choose_raw G S
  obtain ⟨a,ar,ra,nb,slack,bg,wide,rm⟩ := room
  have area : (d+2)*(d+2)+B.card ≤ 6*a := by
    have := Nat.mul_le_mul (show d+2 ≤ 2*d by omega) (ds.trans sr)
    rw [Nat.mul_assoc] at this
    omega
  have size := raw_bound G raw loss
  have cap (v : V) (vs : v ∈ S) : (S \ X v).card+(gap G S v).card ≤ t+r+z :=
    (size v vs).trans (by omega)
  obtain ⟨K,ks,kb,kc,bright,good⟩ :=
    switch G raw hd js jb sz br slack nb area (by omega) cap wide
  obtain ⟨R,lines,trim⟩ := cleared G raw ks (K ∪ B)
  have kB := card_union_le K B
  have large (x : V) (hx : x ∈ K) : S.card ≤ (R x).card + (t+r+z) := by
    have := (trim x hx).2
    have := size x (ks hx)
    have := card_sdiff_add_card_eq_card (lines x hx).1
    omega
  have shape : Paired S K R r d := by
    apply Classical.byContradiction
    intro no
    apply good
    refine defect hd kc (fun x hx => (lines x hx).1) large (by omega) slack bg rm ?_ no
    intro x hx
    obtain ⟨sub,l⟩ := trim x hx
    exact ⟨sdiff_subset_sdiff (Subset.refl _) sub,by omega⟩
  have buffer : r+z < S.card := by
    have := Nat.mul_le_mul_right (t+r) (show 1 ≤ d-1 by omega)
    omega
  obtain ⟨U,sub,dis,len,f,im,cp,_⟩ :=
    place G du us sr cl p tail loss bs ks kc bright buffer avail space kb lines
      (place_pair kc pair p shape)
  exact ⟨U,sub,dis,len,f,im,cp⟩

end Pack.Blocks
