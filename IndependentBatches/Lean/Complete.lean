import Four

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S F B K : Finset V}
  {X : V → Finset V} {a b d : ℕ} {p q : V}

theorem complete_four (raw : Raw G S X) (hd : 2 ≤ d) (fs : F ⊆ S) (dis : Disjoint F B)
    (fc : F.card = 4) (br : Bright G F) (_pos : 0 < a)
    (slack : d*b ≤ S.card+a) (area : (d+2)*(d+2)+B.card ≤ 6*a)
    (large : ∀ v ∈ S, (S \ X v).card ≤ b)
    (save : (F.biUnion fun v => S \ X v).card+13*a ≤ 3*b) :
    ∃ J ⊆ S, Disjoint J B ∧ J.card = d+2 ∧ Bright G J ∧ F ⊆ J := by
  let D (v : V) := S \ X v
  have step (i : ℕ) (hi : i ≤ d-2) :
      ∃ J ⊆ S, Disjoint J B ∧ J.card = 4+i ∧ Bright G J ∧ F ⊆ J ∧
        (J.biUnion D).card+13*a ≤ (3+i)*b := by
    induction i with
    | zero => exact ⟨F,fs,dis,fc,br,Subset.refl _,save⟩
    | succ i ih =>
      obtain ⟨J,js,jb,jc,bright,fj,m⟩ := ih (by omega)
      have small := Nat.mul_le_mul_right b (show 3+i ≤ d by omega)
      have sq := Nat.mul_le_mul (show J.card ≤ d+2 by omega) (show J.card ≤ d+2 by omega)
      have room : (J.biUnion D).card + J.card*J.card + (J ∪ B).card < S.card := by
        have := card_union_le J B
        have := Nat.le_mul_of_pos_left (d+2) (show 0 < d+2 by omega)
        omega
      obtain ⟨y,ys,avoid,st⟩ := clean_columns G raw js room subset_union_left
      have ny : y ∉ J := fun h => avoid (mem_union_left _ h)
      have yb : y ∉ B := fun h => avoid (mem_union_right _ h)
      refine ⟨insert y J,insert_subset ys js,disjoint_insert_left.mpr ⟨yb,jb⟩,
        by rw [card_insert_of_not_mem ny,jc]; omega,bright_extend G st bright,
        fj.trans (subset_insert _ _),?_⟩
      rw [biUnion_insert,show 3+i.succ=(3+i).succ by omega,Nat.succ_mul (3+i) b]
      have tot := card_union_le (D y) (J.biUnion D)
      have c : (D y).card ≤ b := large y ys
      omega
  obtain ⟨J,js,jb,jc,bj,sub,_⟩ := step (d-2) le_rfl
  exact ⟨J,js,jb,by omega,bj,sub⟩

theorem repair (raw : Raw G S X) (hd : 2 ≤ d) (ks : K ⊆ S) (kb : Disjoint K B)
    (kc : K.card = 2) (ps : p ∈ S) (qs : q ∈ S) (pn : p ∉ B) (qn : q ∉ B)
    (pk : p ∉ K) (qk : q ∉ K) (ne : q ≠ p)
    (br : Bright G (insert q (insert p K))) (pos : 0 < a)
    (slack : d*b ≤ S.card+a) (area : (d+2)*(d+2)+B.card ≤ 6*a)
    (large : ∀ v ∈ S, (S \ X v).card ≤ b)
    (big : 100*a < b)
    (ku : ∀ u ∈ K, ∀ v ∈ K, ((S \ X u) ∪ (S \ X v)).card ≤ b+3*a)
    (pq : ((S \ X p) ∪ (S \ X q)).card+16*a ≤ 2*b) :
    ∃ J ⊆ S, Disjoint J B ∧ J.card = d+2 ∧ Bright G J ∧
      ¬ Fault J (fun v => S \ X v) b a := by
  let D (v : V) := S \ X v
  have sub := insert_subset qs (insert_subset ps ks)
  have dis := disjoint_insert_left.mpr (And.intro qn (disjoint_insert_left.mpr ⟨pn,kb⟩))
  have h : q ∉ insert p K := by simp [ne,qk]
  have c : (insert q (insert p K)).card = 4 := by
    rw [card_insert_of_not_mem h,card_insert_of_not_mem pk,kc]
  obtain ⟨u,v,_,e⟩ := card_eq_two.mp kc
  have uv : (D u ∪ D v).card ≤ b+3*a := ku u (by rw [e]; simp) v (by rw [e]; simp)
  have eq : insert q (insert p K) = {u,v,p,q} := by
    ext i
    simp only [e,mem_insert,mem_singleton]
    tauto
  have save : ((insert q (insert p K)).biUnion D).card+13*a ≤ 3*b := by
    have same : (insert q (insert p K)).biUnion D = (D u ∪ D v) ∪ (D p ∪ D q) := by
      rw [eq,biUnion_insert,biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
    rw [same]
    have := card_union_le (D u ∪ D v) (D p ∪ D q)
    change (D p ∪ D q).card+16*a ≤ 2*b at pq
    omega
  obtain ⟨J,js,jb,jc,bj,fj⟩ := complete_four G raw hd sub dis c br pos slack area large save
  rw [eq] at fj c
  refine ⟨J,js,jb,jc,bj,?_⟩
  exact no_fault (D := D) (u := u) (v := v) (p := p) (q := q)
    (fj (by simp)) (fj (by simp)) (fj (by simp)) (fj (by simp)) c uv pq big pos

end Pack.Blocks
