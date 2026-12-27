import Pack.Dispatch

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

variable {i : ℕ}

def UniqueExcept (S : Finset V) (i : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, G.adj a b → G.col a b ≠ i →
    ∀ p ∈ S, ∀ q ∈ S, G.adj p q → G.col a b = G.col p q → a=p ∨ a=q

def Clean (i : ℕ) (J : Finset V) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a ≠ b → G.adj a b ∧ G.col a b ≠ i

noncomputable def part (S : Finset V) (i : ℕ) (a : V) : Finset V :=
  S.filter fun b => ¬(G.adj a b ∧ G.col a b ≠ i)

omit [LinearOrder V] in
theorem self_part (hx : x ∈ S) (i : ℕ) : x ∈ part G S i x :=
  mem_filter.mpr ⟨hx,fun t => G.loop _ t.1⟩

omit [LinearOrder V] in
theorem part_swap (hx : x ∈ S) (h : y ∈ part G S i x) : x ∈ part G S i y := by
  refine mem_filter.mpr ⟨hx,fun t => (mem_filter.mp h).2 ⟨G.symm t.1,?_⟩⟩
  rw [G.flip]; exact t.2

/-- The relation "same vertex or common-colour edge" is an equivalence
on S. A transversal has maximum size d. Each class has size q or q+1. -/
def CoreShape (S : Finset V) (d q s i : ℕ) : Prop :=
  Complete G S ∧ UniqueExcept G S i ∧
  (∀ a ∈ S, ∀ b ∈ part G S i a, ∀ c ∈ part G S i b, c ∈ part G S i a) ∧
  (∀ a ∈ S, q ≤ (part G S i a).card ∧ (part G S i a).card ≤ q + if s = 0 then 0 else 1) ∧
  (∀ J ⊆ S, Clean G i J → J.card ≤ d) ∧
  ∃ J ⊆ S, Clean G i J ∧ J.card = d

theorem proper_insert {J : Finset V} (clean : Clean G i J)
    (link : ∀ y ∈ J, G.adj y x ∧ G.col y x ≠ i) : Clean G i (insert x J) := by
  intro a ha b hb ne
  rcases mem_insert.mp ha with e|ma
  · subst a
    have t := link b ((mem_insert.mp hb).resolve_left ne.symm)
    exact ⟨G.symm t.1,by rw [G.flip]; exact t.2⟩
  rcases mem_insert.mp hb with e|mb
  · subst b; exact link a ma
  exact clean a ma b mb ne

theorem greedy {q l : ℕ} {J : Finset V}
    (bd : ∀ x ∈ S, (part G S i x).card ≤ q)
    (sub : J ⊆ S) (clean : Clean G i J) (size : J.card ≤ l)
    (room : ∀ j, J.card ≤ j → j < l →
      (J.biUnion (part G S i)).card + (j-J.card)*q < S.card) :
    ∃ T ⊆ S, Clean G i T ∧ T.card = l := by
  have aux (j : ℕ) (lo : J.card ≤ j) (hi : j ≤ l) :
      ∃ T ⊆ S, Clean G i T ∧ T.card = j ∧
        (T.biUnion (part G S i)).card ≤ (J.biUnion (part G S i)).card + (j-J.card)*q := by
    induction j,lo using Nat.le_induction with
    | base => exact ⟨J,sub,clean,rfl,by simp⟩
    | succ j lo ih =>
      obtain ⟨T,ts,c,eq,cc⟩ := ih (by omega)
      obtain ⟨x,hx,out⟩ := exists_mem_not_mem_of_card_lt_card
        (cc.trans_lt (room j lo (by omega)))
      have rel (y : V) (hy : y ∈ T) : G.adj y x ∧ G.col y x ≠ i := by
        by_contra h
        exact out (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩)
      have nx : x ∉ T := fun m => G.loop _ (rel x m).1
      refine ⟨insert x T,insert_subset hx ts,proper_insert G c rel,
        by rw [card_insert_of_not_mem nx,eq],?_⟩
      rw [biUnion_insert,show j+1-J.card = j-J.card+1 by omega,Nat.succ_mul]
      have := bd x hx
      have := card_union_le (part G S i x) (T.biUnion (part G S i))
      omega
  obtain ⟨T,s,h,e,_⟩ := aux l size le_rfl
  exact ⟨T,s,h,e⟩

theorem budget_part (hx : x ∈ S) (abs : roots G S i = ∅) :
    (part G S i x).card + (gap G S x).card +
      (score G S - score G (S.erase x)) ≤ S.card := by
  obtain ⟨X,s,c⟩ := star_select G (S.erase x) x
  have di : Disjoint X (part G S i x) := by
    apply disjoint_left.mpr
    intro y hy m
    obtain ⟨t,z⟩ := s.2.1 y hy
    apply (mem_filter.mp m).2
    refine ⟨t,fun e => ?_⟩
    have : x ∈ roots G S i := mem_filter.mpr ⟨hx,by rwa [← e]⟩
    rw [abs] at this
    simp at this
  have sub : X ∪ part G S i x ⊆ S :=
    union_subset (s.1.trans (erase_subset _ _)) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint di] at h
  rw [local_loss G hx]
  omega

theorem spare_two (hs : waste G S ≤ 2) (good : ∀ i ∈ colors G S, (roots G S i).Nonempty) :
    ∃ W ⊆ S, S.card ≤ W.card+2 ∧ DistinctEdges G W := by
  let I := (colors G S).filter fun i => (roots G S i).card < 2
  have size : I.card ≤ 2 := by
    have l : ∑ i ∈ I, 1 ≤ ∑ i ∈ I, (2-(roots G S i).card) :=
      sum_le_sum (by intro i hi; have := (mem_filter.mp hi).2; omega)
    have u := sum_le_sum_of_subset_of_nonneg (show I ⊆ colors G S from filter_subset _ _)
      (f := fun i => 2-(roots G S i).card) (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at l
    exact (l.trans u).trans hs
  have ex (i : ↥I) : ∃ w, w ∈ roots G S i := good i (mem_filter.mp i.property).1
  let D := I.attach.image (fun i => (ex i).choose)
  have bd : D.card ≤ 2 := card_image_le.trans (by rwa [card_attach])
  refine ⟨S \ D,sdiff_subset,by have := le_card_sdiff D S; omega,unique_on G sdiff_subset ?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,t,e⟩ := (mem_colors _).mp hi
  have ma := mem_sdiff.mp ha
  have mb := mem_sdiff.mp hb
  by_contra! sm
  let j : ↥I := ⟨i,mem_filter.mpr ⟨(mem_colors G).mpr ⟨a,ma.1,b,mb.1,t,e⟩,sm⟩⟩
  have m : (ex j).choose ∈ D := mem_image.mpr ⟨j,mem_attach _ _,rfl⟩
  rcases root_end G (ex j).choose_spec ma.1 mb.1 t e with h|h
  · exact ma.2 (h ▸ m)
  exact mb.2 (h ▸ m)

theorem unique_of_empty_root (hs : waste G S ≤ 2) (hi : i ∈ colors G S)
    (abs : roots G S i = ∅) : UniqueExcept G S i := by
  intro a ha b hb t ne p hp q hq pq e
  let j := G.col a b
  have jm : j ∈ colors G S := (mem_colors G).mpr ⟨a,ha,b,hb,t,rfl⟩
  have inc : ({j,i} : Finset ℕ) ⊆ colors G S := insert_subset jm (singleton_subset_iff.mpr hi)
  have pair := sum_le_sum_of_subset_of_nonneg inc
    (f := fun z => 2-(roots G S z).card) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [j,ne]),sum_singleton,abs,card_empty] at pair
  change _ ≤ waste G S at pair
  have sub : roots G S j ⊆ {a,b} := by
    intro x hx
    simpa using root_end G hx ha hb t (show G.col a b = j from rfl)
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_insert_of_not_mem (by simp [distinct G t]),card_singleton]; omega)
  exact root_end G (show a ∈ roots G S j by rw [eq]; simp) hp hq pq e.symm
end Pack
