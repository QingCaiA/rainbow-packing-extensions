import Pack.Classes

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

variable {J : Finset V} {q i : ℕ}

theorem abundant (hd : 2 ≤ d) (hq : d+6 ≤ q) :
    (d+1)*(q+2) < 2*(d*q) ∧ (d+1)*(q+1)+4 < 2*(d*q) := by
  have := Nat.mul_le_mul_right q hd
  have := Nat.mul_le_mul_right d (show 8 ≤ q by omega)
  have := Nat.mul_le_mul (show 2 ≤ d by omega) (show 8 ≤ q by omega)
  have h := Nat.mul_le_mul_left (d-2) (show 8 ≤ q by omega)
  have z : (d-2)*q + 2*q = d*q := by rw [← add_mul,Nat.sub_add_cancel hd]
  rw [Nat.sub_mul] at h
  simp only [add_mul,mul_add,one_mul,mul_one]
  omega

theorem count_columns (J S : Finset V) (p : V → Finset V) :
    ∑ y ∈ S, (J.filter fun x => y ∈ p x).card ≤ ∑ x ∈ J, (p x).card := by
  calc
    _ = ∑ y ∈ S, ∑ x ∈ J, if y ∈ p x then 1 else (0:ℕ) := by
        simp only [sum_boole,Nat.cast_id]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum (fun x _ => ?_)
      rw [sum_boole,Nat.cast_id,filter_mem_eq_inter]
      exact card_le_card inter_subset_right

theorem no_large (hd : 2 ≤ d) (hq : d+6 ≤ q) (sz : S.card = d*q)
    (free : Free (Bright G) (d+2) S)
    (uniq : UniqueExcept G S i)
    (bd : ∀ x ∈ S, (part G S i x).card + (gap G S x).card ≤ q)
    (js : J ⊆ S) (clean : Clean G i J) : J.card ≤ d := by
  suffices no : ∀ T ⊆ J, T.card = d+1 → False by
    by_contra! big
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (show d+1 ≤ J.card by omega)
    exact no T sub eq
  intro T tj eq
  have ts := tj.trans js
  let hits (v : V) := T.filter fun a => v ∈ part G S i a
  let miss (v : V) := T.filter fun a => v ∈ gap G S a
  have le (v : V) (hv : v ∈ S \ T) : 2 ≤ (hits v).card + (miss v).card := by
    by_contra! small
    obtain ⟨vs,nv⟩ := mem_sdiff.mp hv
    have adj (a : V) (ha : a ∈ T) : G.adj a v := by
      by_contra no
      have av : v ≠ a := by rintro rfl; exact nv ha
      have h : a ∈ hits v := mem_filter.mpr ⟨ha,mem_filter.mpr ⟨vs,fun e => no e.1⟩⟩
      have m : a ∈ miss v := mem_filter.mpr ⟨ha,mem_filter.mpr ⟨vs,av,no⟩⟩
      have := card_pos.mpr ⟨a,h⟩
      have := card_pos.mpr ⟨a,m⟩
      omega
    have add := insert_subset vs ts
    apply free _ add (by rw [card_insert_of_not_mem nv,eq])
    have common (a : V) (ha : a ∈ insert v T) (b : V) (hb : b ∈ insert v T)
        (ab : G.adj a b) (c : G.col a b = i) :
        (a = v ∧ b ∈ hits v) ∨ (b = v ∧ a ∈ hits v) := by
      rcases mem_insert.mp ha with e|ma
      · subst a
        exact Or.inl ⟨rfl,mem_filter.mpr ⟨(mem_insert.mp hb).resolve_left (distinct G ab).symm,
          mem_filter.mpr ⟨vs,fun t => t.2 ((G.flip _ _).trans c)⟩⟩⟩
      rcases mem_insert.mp hb with e|mb
      · subst b
        exact Or.inr ⟨rfl,mem_filter.mpr ⟨ma,mem_filter.mpr ⟨vs,fun t => t.2 c⟩⟩⟩
      exact ((clean a (tj ma) b (tj mb) (distinct G ab)).2 c).elim
    constructor
    · intro a ha b hb ne
      rcases mem_insert.mp ha with e|ma
      · subst a; exact G.symm (adj b ((mem_insert.mp hb).resolve_left ne.symm))
      rcases mem_insert.mp hb with e|mb
      · subst b; exact adj a ma
      exact (clean a (tj ma) b (tj mb) ne).1
    intro a ha b hb ab p hp t ht pt e
    by_cases c : G.col a b = i
    · have one := card_le_one.mp (show (hits v).card ≤ 1 by omega)
      rcases common a ha b hb ab c with ⟨e1,_⟩|⟨_,m1⟩ <;>
        rcases common p hp t ht pt (e.symm.trans c) with ⟨e2,m2⟩|⟨e2,m2⟩
      · exact Or.inl (e1.trans e2.symm)
      · exact Or.inr (e1.trans e2.symm)
      · exact Or.inr (one _ m1 _ m2)
      exact Or.inl (one _ m1 _ m2)
    exact uniq a (add ha) b (add hb) ab c p (add hp) t (add ht) pt e
  have cap := sum_le_sum (s := T) (fun x hx => bd x (ts hx))
  have low := sum_le_sum (s := S \ T) le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,eq] at cap
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at low
  have h1 := count_columns T (S \ T) (part G S i)
  have h2 := count_columns T (S \ T) (gap G S)
  unfold hits miss at low
  have b := card_sdiff_add_card_eq_card ts
  have a := (abundant hd hq).1
  rw [mul_add] at a
  omega

theorem empty_root (hd : 2 ≤ d) (hq : d+6 ≤ q) (sz : S.card = d*q)
    (free : Free (Bright G) (d+2) S) (w : waste G S ≤ 2)
    (lo : ∀ x ∈ S, (S.card:ℤ)-q ≤ score G S - score G (S.erase x)) :
    ∃ i ∈ colors G S, roots G S i = ∅ := by
  by_contra! none
  obtain ⟨W,sub,ws,sep⟩ := spare_two G w (fun i hi => nonempty_iff_ne_empty.mpr (none i hi))
  let c := (colors G S).sup id + 1
  have unique (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (t : G.adj x y) :
      G.col x y ≠ c := by
    have m : G.col x y ∈ colors G S := (mem_colors G).mpr ⟨x,hx,y,hy,t,rfl⟩
    have := le_sup (f := id) m
    unfold c; simp only [id_eq] at this; omega
  have bd (x : V) (hx : x ∈ W) : (part G W c x).card ≤ (q+1)/2 := by
    have inc : part G W c x ⊆ insert x (gap G S x) := by
      intro y hy
      obtain ⟨yw,n⟩ := mem_filter.mp hy
      by_cases e : y = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_filter.mpr ⟨sub yw,e,fun t => n ⟨t,unique x (sub hx) y (sub yw) t⟩⟩)
    have := (card_le_card inc).trans (card_insert_le _ _)
    have := loss_gap G (sub hx)
    have := lo x (sub hx)
    omega
  have room (j : ℕ) (_ : (∅ : Finset V).card ≤ j) (hj : j < d+2) :
      ((∅ : Finset V).biUnion (part G W c)).card + (j-0)*((q+1)/2) < W.card := by
    simp
    have b := (abundant hd hq).2
    have a := Nat.mul_le_mul (show j ≤ d+1 by omega) (show ((q+1)/2)*2 ≤ q+1 by omega)
    rw [← mul_assoc] at a
    omega
  obtain ⟨J,jw,h,e⟩ := greedy G bd (empty_subset _) (by simp [Clean]) (by simp : (∅:Finset V).card ≤ d+2) room
  exact free J (jw.trans sub) e ⟨fun x hx y hy ne => (h x hx y hy ne).1,sharp_sub G sep jw⟩
end Pack
