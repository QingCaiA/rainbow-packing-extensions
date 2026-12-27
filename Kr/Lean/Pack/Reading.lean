import Pack.Structure

/- Input encoding adapted from QingCaiA R73, Pack/Reading.lean. -/
namespace Pack.Reading
open Finset
variable {n m : ℕ}
noncomputable def canonical (u v : Fin n) : Fin n × Fin n := (min u v, max u v)
private noncomputable def graph (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2)
    (label : Fin n × Fin n → ℕ) : Pack.Graph (Fin n) where
  adj u v := canonical u v ∈ E
  symm := by
    intro u v h
    simpa only [canonical, min_comm v u, max_comm v u] using h
  loop := by
    intro u h
    have ne := hE _ h
    simp [canonical] at ne
  col u v := label (canonical u v)
  flip := by
    intro u v
    simp only [canonical, min_comm v u, max_comm v u]


theorem edge_list {r : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 < p.2) (label : Fin n × Fin n → ℕ)
    (hr : 4 ≤ r) (hm : 2 ≤ m)
    (hn : 3*(r-2)*r^2*(m-1) ≤ n ∨ (r = 4 ∧ 49*(m-1)+6 ≤ n) ∨ Pack.Enough (r-2) (m-1) n)
    (hc : 2*(n.choose 2:ℤ) - ((n-(m-1)).choose 2:ℤ) +
      Pack.tur (r-2) (n-(m-1)) + 1 < (E.card:ℤ)+(E.image label).card) :
    ∃ f : Fin m → Finset (Fin n),
      (∀ i, (f i).card = r ∧ (∀ x ∈ f i, ∀ y ∈ f i, x ≠ y → canonical x y ∈ E) ∧
        ∀ x ∈ f i, ∀ y ∈ f i, x ≠ y → ∀ p ∈ f i, ∀ q ∈ f i, p ≠ q →
          label (canonical x y) = label (canonical p q) → (x=p ∧ y=q) ∨ (x=q ∧ y=p)) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  classical
  let G := graph E hE label
  let S : Finset (Fin n) := univ
  have sz : S.card = n := by simp [S]
  have eq : Pack.edges G S = E := by
    ext p
    simp only [Pack.edges, Pack.pairs, mem_filter, mem_product, S, mem_univ, true_and]
    constructor
    · rintro ⟨h,h'⟩
      change canonical p.1 p.2 ∈ E at h'
      simpa [canonical, min_eq_left h.le, max_eq_right h.le] using h'
    · intro h
      have l := hE p h
      refine ⟨l, ?_⟩
      change canonical p.1 p.2 ∈ E
      simpa [canonical, min_eq_left l.le, max_eq_right l.le] using h
  have ce : Pack.colors G S = E.image label := by
    unfold Pack.colors
    rw [eq]
    apply image_congr
    intro p h
    have l := hE _ h
    change label (canonical p.1 p.2) = label p
    simp [canonical, min_eq_left l.le, max_eq_right l.le]
  have zone : Pack.Zone r m S.card := by
    rw [sz]
    rcases hn with big|⟨rfl,big⟩|big
    · exact Pack.original_zone hr hm big
    · exact Pack.four_zone hm big
    exact Or.inr ⟨hm,big⟩
  have pack : Pack.Family G S r m := by
    by_contra no
    have u := Pack.unrestricted_cliques G hr zone no
    rw [eq,ce,sz] at u
    unfold Pack.limitR Pack.boundR at u
    omega
  obtain ⟨f,rows,dj⟩ := pack
  exact ⟨f,fun i => (rows i).2,dj⟩

end Pack.Reading
