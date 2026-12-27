import Pack.Tiles

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

variable {P : Finset V → Prop} {A B : ℤ}

/-- Every representative set at a centre unable to complete a tile
has a cheap point in each nonempty subset. -/
def LinkBound (P : Finset V → Prop) (r d : ℕ) (B : ℤ) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ U ⊆ S, ∀ X, Star G U v X →
    (∀ J ⊆ X, J.card + 1 = r → ¬P (insert v J)) → Light G d B X

def BaseBound (P : Finset V → Prop) (r d : ℕ) (A : ℤ) (S : Finset V) : Prop :=
  ∀ W ⊆ S, Free P r W →
    2*(d:ℤ)*score G W ≤ ((d:ℤ)-1)*W.card*W.card + 2*(d:ℤ)*A

noncomputable def barrier (d : ℕ) (A B n h : ℤ) : ℤ :=
  ((d:ℤ)-1)*n*n + 2*(d:ℤ)*A + (d:ℤ)*(3*h*h+(2*((d:ℤ)-1)*B+d-3)*h)

theorem nonessential_bound (hd : 2 ≤ d) (hb : 1 ≤ B) (pos : 0 < r*k)
    (space : d*(r*k) + r*k ≤ S.card)
    (base : BaseBound G P r d A S) (link : LinkBound G P r d B S)
    (avoid : ¬HasTiles P r S (k+1))
    (all : ∀ v ∈ S, HasTiles P r (S.erase v) k) :
    2*(d:ℤ)*score G S ≤ barrier d A B S.card (r*k : ℕ) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨H,he,hp⟩ := all a ha
  have hs := he.trans (erase_subset a S)
  have sz := tiles_card hp
  let U := S \ H
  have us : U ⊆ S := sdiff_subset
  have eu : U.card + H.card = S.card := card_sdiff_add_card_eq_card hs
  have free : Free P r U := uncovered_free hs hp avoid
  have hn : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,vh,mx⟩ := exists_max_image H (fun z => (fresh G U z).card) hn
  obtain ⟨Y,st,sy⟩ := star_select G U v
  obtain ⟨L,ls,p⟩ := all v (hs vh)
  let Z := Y \ L
  have zu : Z ⊆ U := sdiff_subset.trans st.1
  have st' : Star G U v Z := ⟨zu,fun b h => st.2.1 b (mem_sdiff.mp h).1,
    fun b h c j => st.2.2 b (mem_sdiff.mp h).1 c (mem_sdiff.mp j).1⟩
  have blocked (J : Finset V) (sub : J ⊆ Z) (card : J.card + 1 = r) : ¬P (insert v J) := by
    intro tile
    have nv : v ∉ J := fun m => G.loop v (st'.2.1 v (sub m)).1
    have dis : Disjoint (insert v J) L := by
      apply disjoint_left.mpr
      intro b m bl
      rcases mem_insert.mp m with e|e
      · exact (mem_erase.mp (ls bl)).1 e
      exact (mem_sdiff.mp (sub e)).2 bl
    exact avoid ⟨_,union_subset (insert_subset (hs vh) ((sub.trans zu).trans us))
      (ls.trans (erase_subset _ _)),p.add (by rwa [card_insert_of_not_mem nv]) tile dis⟩
  have light := link v (hs vh) U us Z st' blocked
  have ar := row_trade G (h := H.card) hd hb (by rw [sz]; omega) zu light
    (fun W sub => base W (sub.trans us) (free_sub free sub))
  have lr := le_card_sdiff L Y
  have := tiles_card p
  have palette := palette_split G hs U rfl (z := Z.card+H.card)
    (fun x hx => (mx x hx).trans (by unfold Z; omega))
  rw [Nat.cast_add] at palette
  have id : (S.card:ℤ) = U.card + (H.card:ℤ) := by omega
  unfold barrier
  rw [← sz,id]
  linarith only [ar,mul_le_mul_of_nonneg_left palette (Int.natCast_nonneg d),
    congrArg (fun z : ℤ => (d:ℤ)*z) (pairs_twice H.card)]

/-- If the target exceeds the no-essential-point bound at every stage,
it reduces to a single-tile-free induced core. The input P is arbitrary. -/
theorem reduce_to_one {z : ℤ} (hd : 2 ≤ d) (hb : 1 ≤ B) (hr : 0 < r)
    (base : BaseBound G P r d A S) (link : LinkBound G P r d B S)
    (room : ∀ j : ℕ, 0 < j → j ≤ k → d*(r*j)+r*j+k ≤ S.card+j)
    (sep : ∀ j : ℕ, 0 < j → j ≤ k →
      barrier d A B (S.card + (j:ℤ) - k) (r*j : ℕ) <
        2*(d:ℤ)*(z - ((S.card.choose 2:ℕ):ℤ) + (((S.card+j-k).choose 2:ℕ):ℤ)))
    (avoid : ¬HasTiles P r S (k+1)) (big : z ≤ score G S) :
    ∃ W ⊆ S, W.card+k = S.card ∧ Free P r W ∧
      z - ((S.card.choose 2:ℕ):ℤ) ≤ score G W - ((W.card.choose 2:ℕ):ℤ) := by
  induction k generalizing S z with
  | zero =>
    refine ⟨S,Subset.refl _,by omega,?_,by omega⟩
    exact fun J sub sz tile => avoid ⟨_,by simpa using sub,
      Tiles.add Tiles.nil sz tile (by simp)⟩
  | succ k ih =>
    have ess : ∃ x ∈ S, ¬ HasTiles P r (S.erase x) (k+1) := by
      by_contra! all
      have q := room (k+1) (by omega) le_rfl
      have p := nonessential_bound G (k := k+1) hd hb (Nat.mul_pos hr (Nat.succ_pos k)) (by omega)
        base link avoid all
      have gap := sep (k+1) (by omega) le_rfl
      rw [add_sub_cancel_right,Nat.add_sub_cancel,sub_add_cancel] at gap
      exact (not_lt.mpr ((mul_le_mul_of_nonneg_left big (by omega)).trans p)) gap
    obtain ⟨x,hx,nx⟩ := ess
    have e := card_erase_add_one hx
    have id : ((S.erase x).card:ℤ) = S.card-1 := by omega
    have b' : BaseBound G P r d A (S.erase x) :=
      fun W sub => base W (sub.trans (erase_subset _ _))
    have l' : LinkBound G P r d B (S.erase x) :=
      fun v hv W sub => link v (mem_of_mem_erase hv) W (sub.trans (erase_subset _ _))
    have ch : ((S.card.choose 2:ℕ):ℤ) = ((S.erase x).card.choose 2:ℕ) + ((S.erase x).card:ℤ) := by
      rw [← e,Nat.choose_succ_succ,Nat.choose_one_right]
      push_cast; ring
    have big' : z-((S.erase x).card:ℤ) ≤ score G (S.erase x) := by
      have := erase_cost G hx; omega
    obtain ⟨W,s,w,f,t⟩ := ih b' l' (fun j hj h => by have := room j hj (by omega); omega)
      (z := z-((S.erase x).card:ℤ)) (by
        intro j hj le
        have q := sep j hj (by omega)
        rw [show (S.card:ℤ)+j-↑(k+1) = (↑(S.erase x).card:ℤ)+j-k by omega,
          show S.card+j-(k+1) = (S.erase x).card+j-k by omega,ch] at q
        convert q using 3
        all_goals ring) nx big'
    exact ⟨W,s.trans (erase_subset _ _),by omega,f,by omega⟩
end Pack
