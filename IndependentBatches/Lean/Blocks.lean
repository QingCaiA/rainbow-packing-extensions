import Pack.ManyRows
import Pack.Relabel

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {S J Z : Finset V} {d r b a : ℕ}
  {R : V → Finset V}

def Pool (S : Finset V) (R : V → Finset V) (r : ℕ) (T : Finset V) : Prop :=
  ∃ Y ⊆ S, r < Y.card ∧ ∀ x ∈ T, Y ⊆ R x

def Singles (S J : Finset V) (R : V → Finset V) (r : ℕ) (Z : Finset V) : Prop :=
  Z ⊆ J ∧ ∀ x ∈ Z, Pool S R r (J.erase x)

def Paired (S J : Finset V) (R : V → Finset V) (r d : ℕ) : Prop :=
  ∃ Z, Singles S J R r Z ∧ Z.card = d-2 ∧
    ∃ P ⊆ J \ Z, P.card = 2 ∧ Pool S R r (Z ∪ P) ∧ Pool S R r (J \ P)

def Triple (S J : Finset V) (R : V → Finset V) (r d : ℕ) : Prop :=
  ∃ Z, Singles S J R r Z ∧ Z.card = d-1 ∧ Pool S R r Z

noncomputable def meet (S : Finset V) (R : V → Finset V) (A : Finset V) :=
  S.filter fun y => ∀ x ∈ A, y ∈ R x

theorem meet_cost (large : ∀ x ∈ J, S.card ≤ (R x).card + b)
    (inside : ∀ x ∈ J, R x ⊆ S) (zj : Z ⊆ J) :
    S.card ≤ (meet S R Z).card + Z.card*b := by
  let bad (x : V) := S \ R x
  have cost (x : V) (xz : x ∈ Z) : (bad x).card ≤ b := by
    have eq := card_sdiff_add_card_eq_card (inside x (zj xz))
    have h := large x (zj xz)
    unfold bad
    omega
  have total := sum_le_sum (s := Z) cost
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have cover : S ⊆ meet S R Z ∪ Z.biUnion bad := by
    intro y ys
    by_cases h : ∀ x ∈ Z, y ∈ R x
    · exact mem_union_left _ (mem_filter.mpr ⟨ys,h⟩)
    push_neg at h
    obtain ⟨x,xz,no⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,xz,mem_sdiff.mpr ⟨ys,no⟩⟩)
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_biUnion_le.trans total) _)

theorem two_pairs (hd : 2 ≤ d) (sz : J.card = d+2)
    (inside : ∀ x ∈ J, R x ⊆ S) (large : ∀ x ∈ J, S.card ≤ (R x).card + b)
    (ra : r ≤ a) (slack : d*b ≤ S.card + a) (big : 100*a < b)
    (single : Singles S J R r Z) (len : Z.card = d-2)
    (maximal : ∀ x ∈ J \ Z, ¬ Pool S R r (J.erase x)) :
    Paired S J R r d := by
  let W := meet S R Z
  let H := J \ Z
  have hs : H.card = 4 := by unfold H; rw [card_sdiff single.1]; omega
  have ws : W ⊆ S := filter_subset _ _
  have wbig : 2*b ≤ W.card + a := by
    have h := meet_cost large inside single.1
    have e : d*b = Z.card*b+2*b := by
      rw [← Nat.add_mul,show Z.card+2 = d by omega]
    unfold W
    omega
  have ample (x : V) (xh : x ∈ H) : W.card ≤ (W ∩ R x).card+b := by
    have xj := (mem_sdiff.mp xh).1
    have u := card_le_card (union_subset ws (inside x xj))
    have := card_union_add_card_inter W (R x)
    have := large x xj
    omega
  have margin : H.card*(b+H.card.choose 2*(4*a)) < (H.card+1-2)*W.card := by
    rw [hs,show Nat.choose 4 2 = 6 by decide]
    omega
  obtain ⟨P,ph,plen,Y,yw,yl,hit⟩ := common_rows (fun x => W ∩ R x)
    (fun _ _ => inter_subset_left) ample (by decide) (by omega) margin
  refine ⟨Z,single,len,P,ph,plen,⟨Y,yw.trans ws,by omega,?_⟩,?_⟩
  · intro x hx v hv
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp (yw hv)).2 x h
    exact (mem_inter.mp (hit x h hv)).2
  have two : (H \ P).card = 2 := by rw [card_sdiff ph]; omega
  obtain ⟨x,y,ne,xy⟩ := card_eq_two.mp two
  have xh : x ∈ H := sdiff_subset (xy.symm ▸ mem_insert_self x {y} : x ∈ H \ P)
  have yh : y ∈ H := sdiff_subset (xy.symm ▸ by simp : y ∈ H \ P)
  have side (u v : V) (uv : H \ P = {u,v}) (vh : v ∈ H) : (Y ∩ R u).card ≤ r := by
    by_contra! more
    refine maximal v vh ⟨_,inter_subset_left.trans (yw.trans ws),more,?_⟩
    intro w hw p hp
    obtain ⟨wv,wj⟩ := mem_erase.mp hw
    obtain ⟨py,pu⟩ := mem_inter.mp hp
    by_cases h : w ∈ Z
    · exact (mem_filter.mp (yw py)).2 w h
    by_cases g : w ∈ P
    · exact (mem_inter.mp (hit w g py)).2
    have z : w ∈ H \ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wj,h⟩,g⟩
    rw [uv,mem_insert,mem_singleton] at z
    exact (z.resolve_right wv).symm ▸ pu
  have xl := side x y xy yh
  have yl' := side y x (xy.trans (pair_comm _ _)) xh
  let A := W ∩ R x
  let B := W ∩ R y
  have bound : Y ∩ (A ∪ B) ⊆ (Y ∩ R x) ∪ (Y ∩ R y) := by
    intro p hp
    obtain ⟨py,ab⟩ := mem_inter.mp hp
    rcases mem_union.mp ab with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨py,(mem_inter.mp h).2⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨py,(mem_inter.mp h).2⟩)
  have uni := (card_le_card bound).trans (card_union_le _ _)
  have sub : Y ∪ (A ∪ B) ⊆ W := union_subset yw (union_subset inter_subset_left inter_subset_left)
  have u := card_le_card sub
  have v := card_union_add_card_inter Y (A ∪ B)
  have w := card_union_add_card_inter A B
  have ax : W.card ≤ A.card+b := ample x xh
  have ay : W.card ≤ B.card+b := ample y yh
  refine ⟨A ∩ B,inter_subset_left.trans (inter_subset_left.trans ws),by omega,?_⟩
  intro i hi p hp
  obtain ⟨ij,ip⟩ := mem_sdiff.mp hi
  obtain ⟨pa,pb⟩ := mem_inter.mp hp
  by_cases iz : i ∈ Z
  · exact (mem_filter.mp (mem_inter.mp pa).1).2 i iz
  have ix : i ∈ H \ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ij,iz⟩,ip⟩
  rw [xy,mem_insert,mem_singleton] at ix
  rcases ix with rfl|rfl
  · exact (mem_inter.mp pa).2
  exact (mem_inter.mp pb).2

theorem dichotomy (hd : 2 ≤ d) (sz : J.card = d+2)
    (inside : ∀ x ∈ J, R x ⊆ S) (large : ∀ x ∈ J, S.card ≤ (R x).card + b)
    (ra : r ≤ a) (slack : d*b ≤ S.card+a) (big : 100*a < b)
    (room : (2*d-1)*b + 2*(d+2)*r < 2*S.card) :
    Paired S J R r d ∨ Triple S J R r d := by
  let Z := J.filter fun x => Pool S R r (J.erase x)
  have zj : Z ⊆ J := filter_subset _ _
  have single : Singles S J R r Z := ⟨zj,fun _ h => (mem_filter.mp h).2⟩
  have lower : d-2 ≤ Z.card := by
    by_cases h : 3 ≤ d
    · obtain ⟨A,aj,sz',good⟩ := many_rows R inside large h sz room
      have az : A ⊆ Z := by
        intro x hx
        obtain ⟨Y,ys,yl,meet'⟩ := good x hx
        exact mem_filter.mpr ⟨aj hx,Y,ys,yl,fun y hy =>
          meet' y (mem_erase.mp hy).2 (mem_erase.mp hy).1⟩
      exact sz' ▸ card_le_card az
    omega
  by_cases h : d-1 ≤ Z.card
  · obtain ⟨T,tz,len⟩ := exists_subset_card_eq h
    right
    refine ⟨T,⟨tz.trans zj,fun x hx => single.2 x (tz hx)⟩,len,meet S R T,filter_subset _ _,?_,
      fun x hx _ hy => (mem_filter.mp hy).2 x hx⟩
    have := meet_cost large inside (tz.trans zj)
    have e : d*b = T.card*b+b := by rw [← Nat.succ_mul,show T.card.succ=d by omega]
    omega
  left
  exact two_pairs hd sz inside large ra slack big single (by omega)
    (fun x hx p => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,p⟩))

end Pack.Blocks
