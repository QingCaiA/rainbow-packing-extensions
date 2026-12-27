import Pack.Sat

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U H X : Finset V} {x y : V} {d n k r : ℕ}

/-- Equality of edge colours forces equality of unordered endpoints. -/
def DistinctEdges (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, G.adj a b → ∀ p ∈ S, ∀ q ∈ S, G.adj p q →
    G.col a b = G.col p q → a = p ∨ a = q

def Bright (S : Finset V) : Prop := Complete G S ∧ DistinctEdges G S

omit [LinearOrder V] in
theorem both_ends (h : DistinctEdges G S)
    {a b p q : V} (ha : a ∈ S) (hb : b ∈ S) (ab : G.adj a b)
    (hp : p ∈ S) (hq : q ∈ S) (pq : G.adj p q) (e : G.col a b = G.col p q) :
    (a=p ∧ b=q) ∨ (a=q ∧ b=p) := by
  have z := h a ha b hb ab p hp q hq pq e
  have w := h b hb a ha (G.symm ab) p hp q hq pq ((G.flip _ _).trans e)
  have := distinct G ab
  rcases z with rfl|rfl <;> rcases w with rfl|rfl <;> simp_all only [not_true_eq_false,
    ne_eq, and_self, true_or, or_true]

omit [LinearOrder V] in
theorem sharp_sub (h : DistinctEdges G S) (sub : U ⊆ S) : DistinctEdges G U :=
  fun a ha b hb t p hp q hq => h a (sub ha) b (sub hb) t p (sub hp) q (sub hq)

theorem unique_on (sub : U ⊆ S)
    (big : ∀ i ∈ colors G U, 2 ≤ (roots G S i).card) : DistinctEdges G U := by
  intro a ha b hb ab p hp q hq pq e
  let i := G.col a b
  have hi : i ∈ colors G U := (mem_colors G).mpr ⟨_,ha,_,hb,ab,rfl⟩
  have inc : roots G S i ⊆ {a,b} := by
    intro v hv
    simpa only [mem_insert,mem_singleton] using root_end G hv (sub ha) (sub hb) ab rfl
  have he : roots G S i = {a,b} := eq_of_subset_of_card_le inc
    ((by simp [distinct G ab] : ({a,b} : Finset V).card ≤ 2).trans (big i hi))
  exact root_end G (show a ∈ roots G S i by rw [he]; simp) (sub hp) (sub hq) pq e.symm

theorem waste_zero (h : waste G S = 0) : DistinctEdges G S :=
  unique_on G (Subset.refl _) (fun i hi => by have := waste_item G hi; omega)

theorem waste_one (h : waste G S ≤ 1) :
    ∃ W ⊆ S, S.card ≤ W.card+1 ∧ DistinctEdges G W := by
  by_cases ex : ∃ i ∈ colors G S, (roots G S i).card < 2
  · obtain ⟨i,hi,small⟩ := ex
    have := waste_item G hi
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (roots G S i).card by omega)
    have u := mem_filter.mp hv
    refine ⟨S.erase v,erase_subset _ _,by rw [card_erase_of_mem u.1]; omega,
      unique_on G (erase_subset _ _) ?_⟩
    intro j hj
    have ji : j ≠ i := fun e => u.2 (e ▸ hj)
    obtain ⟨a,ha,b,hb,t,e⟩ := (mem_colors G).mp hj
    have jm : j ∈ colors G S := (mem_colors G).mpr
      ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,t,e⟩
    have inc : ({j,i} : Finset ℕ) ⊆ colors G S := insert_subset jm (singleton_subset_iff.mpr hi)
    have pair := sum_le_sum_of_subset_of_nonneg inc
      (f := fun z => 2-(roots G S z).card) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [ji]),sum_singleton] at pair
    change _ ≤ waste G S at pair
    omega
  exact ⟨S,Subset.refl _,by omega,unique_on G (Subset.refl _)
    (fun i hi => le_of_not_gt (fun t => ex ⟨i,hi,t⟩))⟩

theorem gap_mono (sub : U ⊆ S) (x : V) : gap G U x ⊆ gap G S x :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem large_complete (r : ℕ) (size : 2*r ≤ S.card+1) (low : ∀ x ∈ S, (gap G S x).card ≤ 1) :
    ∃ J ⊆ S, J.card = r ∧ Complete G J := by
  induction r generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Complete]⟩
  | succ r ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    let W := (S.erase v) \ gap G S v
    have sub : W ⊆ S := sdiff_subset.trans (erase_subset _ _)
    have sz : 2*r ≤ W.card+1 := by
      have := low v hv
      have k := le_card_sdiff (gap G S v) (S.erase v)
      rw [card_erase_of_mem hv] at k
      unfold W
      omega
    obtain ⟨J,subJ,eq,comp⟩ := ih sz
      (fun x hx => (card_le_card (gap_mono G sub x)).trans (low x (sub hx)))
    have edge (w : V) (hw : w ∈ J) : G.adj v w := by
      have e := mem_sdiff.mp (subJ hw)
      by_contra h
      exact e.2 (mem_filter.mpr ⟨sub (subJ hw),(mem_erase.mp e.1).1,h⟩)
    have nv : v ∉ J := fun h => G.loop v (edge v h)
    refine ⟨insert v J,insert_subset hv (subJ.trans sub),by rw [card_insert_of_not_mem nv,eq],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ea|ja
    · subst a; exact edge _ ((mem_insert.mp hb).resolve_left ne.symm)
    rcases mem_insert.mp hb with eb|jb
    · subst b; exact G.symm (edge _ ja)
    exact comp _ ja _ jb ne

theorem loss_gap (hx : x ∈ S) :
    score G S - score G (S.erase x) + 2*(gap G S x).card ≤ (S.card:ℤ)-1 := by
  obtain ⟨X,s,c⟩ := star_select G (S.erase x) x
  have sub : X ∪ gap G S x ⊆ S.erase x :=
    union_subset s.1 (fun _ h => mem_erase.mpr ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩)
  have di : Disjoint X (gap G S x) := disjoint_left.mpr
    fun a ha h => (mem_filter.mp h).2.2 (s.2.1 _ ha).1
  have q := card_le_card sub
  rw [card_union_of_disjoint di,card_erase_of_mem hx] at q
  have := score_erase G hx
  have := card_pos.mpr ⟨x,hx⟩
  omega
end Pack
