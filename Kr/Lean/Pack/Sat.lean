import Pack.Deletion

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- Vertices that meet every edge of a given colour. -/
noncomputable def roots (S : Finset V) (i : ℕ) : Finset V :=
  S.filter fun v => i ∉ colors G (S.erase v)

noncomputable def waste (S : Finset V) : ℕ := ∑ i ∈ colors G S, (2-(roots G S i).card)

theorem waste_item {i : ℕ} (hi : i ∈ colors G S) :
    2 - (roots G S i).card ≤ waste G S :=
  single_le_sum (f := fun j => 2 - (roots G S j).card) (fun _ _ => Nat.zero_le _) hi

theorem root_end {i : ℕ} {v : V} (hv : v ∈ roots G S i)
    (hx : x ∈ S) (hy : y ∈ S) (adj : G.adj x y) (e : G.col x y = i) :
    v = x ∨ v = y := by
  by_contra! h
  exact (mem_filter.mp hv).2 ((mem_colors G).mpr
    ⟨x,mem_erase.mpr ⟨h.1.symm,hx⟩,y,mem_erase.mpr ⟨h.2.symm,hy⟩,adj,e⟩)

theorem roots_le {i : ℕ} (hi : i ∈ colors G S) : (roots G S i).card ≤ 2 := by
  obtain ⟨a,ha,b,hb,t,e⟩ := (mem_colors G).mp hi
  have inc : roots G S i ⊆ {a,b} := by
    intro v hv
    simpa only [mem_insert,mem_singleton] using root_end G hv ha hb t e
  exact (card_le_card inc).trans (by simp [distinct G t])

theorem gap_sum (S : Finset V) : ∑ x ∈ S, (gap G S x).card = 2*(holes G S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|⟨v,hv⟩
    · simp [e,holes,pairs]
    have row (x : V) (hx : x ∈ S.erase v) :
        (gap G S x).card = (gap G (S.erase v) x).card + if x ∈ gap G S v then 1 else 0 := by
      have eq : gap G (S.erase v) x = (gap G S x).erase v := by
        ext z
        simp only [gap,mem_filter,mem_erase,and_assoc]
      rw [eq]
      obtain ⟨ne,m⟩ := mem_erase.mp hx
      by_cases a : G.adj x v
      · have h : v ∉ gap G S x := fun hh => (mem_filter.mp hh).2.2 a
        have h' : x ∉ gap G S v := fun hh => (mem_filter.mp hh).2.2 (G.symm a)
        simp [h,h']
      have h : v ∈ gap G S x := mem_filter.mpr ⟨hv,ne.symm,a⟩
      have h' : x ∈ gap G S v := mem_filter.mpr ⟨m,ne,fun q => a (G.symm q)⟩
      rw [if_pos h',card_erase_of_mem h]
      have := card_pos.mpr ⟨_,h⟩
      omega
    have sub : gap G S v ⊆ S.erase v :=
      fun _ m => mem_erase.mpr ⟨(mem_filter.mp m).2.1,(mem_filter.mp m).1⟩
    rw [← add_sum_erase S _ hv,sum_congr rfl row,sum_add_distrib,ih _ (erase_ssubset hv),
      sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub,Nat.cast_id]
    have := holes_erase G hv
    omega

theorem sat_sum (S : Finset V) :
    ∑ v ∈ S, (fresh G (S.erase v) v).card = ∑ i ∈ colors G S, (roots G S i).card := by
  calc
    _ = ∑ v ∈ S, ∑ i ∈ colors G S, if i ∉ colors G (S.erase v) then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [sum_boole,Nat.cast_id]
      apply congrArg Finset.card
      ext i
      rw [fresh_mem,mem_filter]
      constructor
      · rintro ⟨w,hw,t,f,rfl⟩
        exact ⟨(mem_colors G).mpr ⟨v,hv,w,mem_of_mem_erase hw,t,rfl⟩,f⟩
      rintro ⟨h,nh⟩
      obtain ⟨a,ha,b,hb,t,rfl⟩ := (mem_colors G).mp h
      rcases root_end G (mem_filter.mpr ⟨hv,nh⟩ : v ∈ roots G S (G.col a b)) ha hb t rfl with e|e
      · subst a; exact ⟨b,mem_erase.mpr ⟨(distinct G t).symm,hb⟩,t,nh,rfl⟩
      subst b
      rw [G.flip] at nh ⊢
      exact ⟨a,mem_erase.mpr ⟨distinct G t,ha⟩,G.symm t,nh,rfl⟩
    _ = _ := by rw [sum_comm]; simp only [roots,sum_boole,Nat.cast_id]

/-- Each non-singleton colour loses at least one unit of double count. -/
theorem loss_total (S : Finset V) :
    (∑ x ∈ S, (score G S - score G (S.erase x))) + (waste G S) ≤ 2*score G S := by
  have h := sum_le_sum (s := S) (fun v hv =>
    (show score G S - score G (S.erase v) ≤
        ((fresh G (S.erase v) v).card : ℤ) - (gap G S v).card by
      have := score_erase G hv; omega))
  rw [sum_sub_distrib (s := S) (f := fun v => ((fresh G (S.erase v) v).card : ℤ)),
    ← Nat.cast_sum,← Nat.cast_sum,gap_sum,sat_sum] at h
  have h2 := sum_le_sum (s := colors G S) (fun i hi =>
    (show (roots G S i).card + (2 - (roots G S i).card) ≤ 2 by
      have := roots_le G hi; omega))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h2
  unfold waste
  unfold score at *
  omega

theorem floor_sum {t : ℤ} (h : ∀ x ∈ S, t ≤ score G S - score G (S.erase x)) :
    (S.card:ℤ)*t + (waste G S) ≤ 2*score G S := by
  have q := sum_le_sum (s := S) h
  rw [sum_const,nsmul_eq_mul] at q
  exact (add_le_add_right q _).trans (loss_total G S)

end Pack
