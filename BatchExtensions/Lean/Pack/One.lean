import Pack.Arithmetic
import Pack.Unique

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

def Free (P : Finset V → Prop) (r : ℕ) (S : Finset V) : Prop :=
  ∀ J ⊆ S, J.card = r → ¬P J

omit [LinearOrder V] in
theorem free_sub {P : Finset V → Prop} (hf : Free P r S) (sub : X ⊆ S) :
    Free P r X := fun J s => hf J (s.trans sub)

theorem pairs_twice (n : ℕ) : 2 * ((n.choose 2 : ℕ):ℤ) = (n:ℤ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linarith

theorem single_clique (hd : 2 ≤ d) (hf : Free (Bright G) (d+2) S) :
    score G S ≤ tur d S.card + 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · simp [h,score,tur,colors,holes,edges,pairs]
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ne).ne'
    change S.card = n+1 at eq
    by_cases small : n+1 ≤ d+1
    · have e : (((n+1).choose 2 : ℕ):ℤ) ≤ tur d (n+1)+1 := by
        have h := tur_eval (q := 0) (show 0 < d by omega) (show n ≤ d by omega)
        have b := pairs_twice (n+1)
        push_cast at b
        have div : n/d < 2 := (Nat.div_lt_iff_lt_mul (by omega : d > 0)).mpr (by omega)
        have one : ((n/d:ℕ):ℤ) ≤ 1 := by omega
        simp only [Nat.mul_zero,zero_add,Nat.cast_zero] at h
        rw [tur_step]
        linarith
      have hp := total_pairs G S
      have h : (colors G S).card ≤ (edges G S).card := card_image_le
      rw [eq] at hp ⊢
      unfold score
      omega
    apply le_of_not_gt
    intro bad
    rw [eq] at bad
    have low (v : V) (hv : v ∈ S) :
        score G S - tur d n - 1 ≤ score G S - score G (S.erase v) := by
      have h := ih _ (erase_ssubset hv) (free_sub hf (erase_subset _ _))
      rw [card_erase_of_mem hv,eq,Nat.succ_sub_one] at h
      omega
    have sum := floor_sum G low
    rw [eq,Nat.cast_add,Nat.cast_one] at sum
    have q := forcing_arith hd (by omega : d+2 ≤ n+1)
      (show tur d (n+1)+2 ≤ score G S by omega) (Int.natCast_nonneg _) sum
    have cost (v : V) (hv : v ∈ S) :
        2*(gap G S v).card + 1 ≤ n/d := by
      have := loss_gap G hv
      have := low v hv
      rw [tur_step] at bad
      omega
    rcases q with ⟨small',lim,extra⟩|⟨q3,zero,mul⟩
    · have full : Complete G S := by
        intro a ha b hb ab
        by_contra no
        have h : b ∈ gap G S a := mem_filter.mpr ⟨hb,ab.symm,no⟩
        have := card_pos.mpr ⟨b,h⟩
        have := cost a ha
        omega
      obtain ⟨W,sub,sz,rain⟩ : ∃ W ⊆ S, d+2 ≤ W.card ∧ DistinctEdges G W := by
        rcases extra with e|e
        · exact ⟨S,Subset.refl _,by omega,waste_zero G (by omega)⟩
        obtain ⟨W,h,s,hh⟩ := waste_one G (by omega : waste G S ≤ 1)
        exact ⟨W,h,by omega,hh⟩
      obtain ⟨J,jw,hj⟩ := exists_subset_card_eq sz
      have js := jw.trans sub
      exact hf J js hj ⟨fun a ha b hb => full a (js ha) b (js hb),sharp_sub G rain jw⟩
    obtain ⟨J,sub,e,comp⟩ := large_complete G (d+2) (S := S) (by omega)
      (fun x hx => by have := cost x hx; omega)
    exact hf J sub e ⟨comp,sharp_sub G (waste_zero G (by omega)) sub⟩

end Pack
