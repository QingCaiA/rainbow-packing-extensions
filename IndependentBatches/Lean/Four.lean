import Raw

namespace Pack.Blocks
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S J B T K : Finset V}
  {R X : V → Finset V} {p q : V}

omit [LinearOrder V] in
theorem shrink (h : Bright G J) (s : K ⊆ J) : Bright G K :=
  ⟨fun x hx y hy => h.1 x (s hx) y (s hy),
    fun x hx y hy xy z hz w hw => h.2 x (s hx) y (s hy) xy z (s hz) w (s hw)⟩

theorem dodge (br : Bright G J) (tj : T ⊆ J) (tc : T.card = 3)
    (pj : p ∈ J) (pt : p ∉ T) (c : ℕ) :
    ∃ K ⊆ T, K.card = 2 ∧ c ∉ colors G (insert p K) := by
  have sub := insert_subset pj tj
  suffices cut : ∃ x ∈ T, c ∉ colors G (insert p (T.erase x)) by
    obtain ⟨x,hx,ok⟩ := cut
    exact ⟨_,erase_subset x T,by rw [card_erase_of_mem hx,tc],ok⟩
  have aux (x : V) (xt : x ∈ T) (hit : ∃ y ∈ J, G.adj x y ∧ G.col x y = c) :
      c ∉ colors G (insert p (T.erase x)) := by
    obtain ⟨y,yj,ad,eq⟩ := hit
    intro h
    obtain ⟨u,hu,v,hv,uv,e⟩ := (mem_colors G).mp h
    have inc := insert_subset pj ((erase_subset x T).trans tj)
    have bad : x ∉ insert p (T.erase x) := by
      intro h'
      rcases mem_insert.mp h' with t|t
      · exact pt (t ▸ xt)
      exact (mem_erase.mp t).1 rfl
    rcases br.2 x (tj xt) y yj ad u (inc hu) v (inc hv) uv (eq.trans e.symm) with t|t
    · exact bad (t.symm ▸ hu)
    exact bad (t.symm ▸ hv)
  by_cases h : c ∈ colors G (insert p T)
  · obtain ⟨x,hx,y,hy,ad,e⟩ := (mem_colors G).mp h
    rcases mem_insert.mp hx with rfl|xt
    · have yt := (mem_insert.mp hy).resolve_left (distinct G ad).symm
      exact ⟨y,yt,aux y yt ⟨x,pj,G.symm ad,(G.flip _ _).trans e⟩⟩
    exact ⟨x,xt,aux x xt ⟨y,sub hy,ad,e⟩⟩
  obtain ⟨x,xt⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨x,xt,fun g => h ?_⟩
  obtain ⟨u,hu,v,hv,uv,e⟩ := (mem_colors G).mp g
  have inc := insert_subset_insert p (erase_subset x T)
  exact (mem_colors G).mpr ⟨u,inc hu,v,inc hv,uv,e⟩

theorem fourth (lines : Lines G S J B R) (jb : J ⊆ B) (js : J ⊆ S)
    (kj : K ⊆ J) (pk : p ∉ K) (ps : p ∈ S) (qs : q ∈ S) (qj : q ∉ J)
    (freshQ : ∀ i ∈ K, q ∈ R i)
    (way : p ∈ J ∨ ∀ i ∈ K, p ∈ R i)
    (br : Bright G (insert p K)) (ad : G.adj q p)
    (new : G.col q p ∉ colors G (insert p K)) : Bright G (insert q (insert p K)) := by
  have safe (i : V) (ik : i ∈ K) : G.col q i ≠ G.col q p := by
    have h := ((lines i (kj ik)).2.2.1 q (freshQ i ik)).2.1
    intro e
    exact h ((mem_colors G).mpr ⟨q,mem_erase.mpr ⟨fun u => qj (u.symm ▸ kj ik),qs⟩,
      p,mem_erase.mpr ⟨fun u => pk (u.symm ▸ ik),ps⟩,ad,e.symm⟩)
  have old (i : V) (ik : i ∈ K) : G.col q i ∉ colors G (insert p K) := by
    intro col
    obtain ⟨u,hu,v,hv,uv,e⟩ := (mem_colors G).mp col
    have miss := ((lines i (kj ik)).2.2.1 q (freshQ i ik)).2.2
    have both (uj : u ∈ J) (vj : v ∈ J) : False :=
      miss ((mem_colors G).mpr ⟨u,uj,v,vj,uv,e⟩)
    rcases way with pj|hit
    · exact both (insert_subset pj kj hu) (insert_subset pj kj hv)
    have nope (j : V) (jk : j ∈ K) (eq : G.col p j = G.col q i) : False :=
      (distinct G ad) (spoke_eq G lines jb js (kj ik) (kj jk)
        (freshQ i ik) (hit j jk) eq.symm).1
    rcases mem_insert.mp hu with eu|uk <;> rcases mem_insert.mp hv with ev|vk
    · exact distinct G uv (eu.trans ev.symm)
    · exact nope v vk (eu ▸ e)
    · exact nope u uk ((G.flip _ _).trans (ev ▸ e))
    exact both (kj uk) (kj vk)
  refine bright_extend G (U := insert p K) ?_ br
  refine ⟨Subset.refl _,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨ad,new⟩
    exact ⟨((lines i (kj h)).2.2.1 _ (freshQ i h)).1,old i h⟩
  intro i hi j hj ne e
  rcases mem_insert.mp hi with ei|ik <;> rcases mem_insert.mp hj with ej|jk
  · exact ne (ei.trans ej.symm)
  · exact safe j jk (ei ▸ e.symm)
  · exact safe i ik (ej ▸ e)
  exact ne (spoke_eq G lines jb js (kj ik) (kj jk) (freshQ i ik) (freshQ j jk) e).2

theorem fourth_outside (lines : Lines G S J B R) (jb : J ⊆ B) (js : J ⊆ S)
    (kj : K ⊆ J) (ps : p ∈ S) (pj : p ∉ J) (qs : q ∈ S) (qj : q ∉ J)
    (hit : ∀ i ∈ K, p ∈ R i) (other : ∀ i ∈ K, q ∈ R i)
    (br : Bright G J) (raw : Raw G S X) (qrow : q ∈ X p) :
    Bright G (insert q (insert p K)) := by
  obtain ⟨ad,sat⟩ := (raw p).1.2.1 _ qrow
  have first : Bright G (insert p K) := by
    refine bright_extend G (U := J) ?_ (shrink G br kj)
    refine ⟨kj,fun i hi => ?_,fun i hi j hj ne e => ?_⟩
    · have v := (lines _ (kj hi)).2.2.1 _ (hit _ hi)
      exact ⟨v.1,v.2.2⟩
    exact ne (spoke_eq G lines jb js (kj hi) (kj hj) (hit _ hi) (hit _ hj) e).2
  refine fourth G lines jb js kj (fun h => pj (kj h)) ps qs qj other (.inr hit)
    first (G.symm ad) ?_
  intro h
  obtain ⟨v,hv,w,hw,vw,e⟩ := (mem_colors G).mp h
  have miss (i : V) (ik : i ∈ K) (eq : G.col p i = G.col q p) : False := by
    apply ((lines i (kj ik)).2.2.1 _ (hit i ik)).2.1
    exact (mem_colors G).mpr ⟨q,mem_erase.mpr ⟨fun t => qj (t.symm ▸ kj ik),qs⟩,
      p,mem_erase.mpr ⟨fun t => pj (t.symm ▸ kj ik),ps⟩,G.symm ad,eq.symm⟩
  rcases mem_insert.mp hv with ev|vk <;> rcases mem_insert.mp hw with ew|wk
  · exact distinct G vw (ev.trans ew.symm)
  · exact miss w wk (ev ▸ e)
  · exact miss v vk ((G.flip _ _).trans (ew ▸ e))
  exact sat ((mem_colors G).mpr ⟨v,mem_erase.mpr ⟨fun t => pj (t ▸ kj vk),js (kj vk)⟩,
    w,mem_erase.mpr ⟨fun t => pj (t ▸ kj wk),js (kj wk)⟩,vw,e.trans (G.flip q p)⟩)

end Pack.Blocks
