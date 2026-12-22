import PubLean04Normalize

namespace PubLean02
open Finset

lemma five_remaining (B R : Graph) (count : B.card+R.card≤5) (pm:selectedTwo⊆B∪R) :
    (remaining B R).card≤3 := by
  have sub : selectedTwo ⊆ (B∩selectedTwo)∪(R∩selectedTwo) := by
    intro e he
    rcases mem_union.mp (pm he) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,he⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,he⟩)
  have h1 := card_le_card sub
  have h2 := card_union_le (B∩selectedTwo) (R∩selectedTwo)
  have h3 := card_sdiff_add_card_inter B selectedTwo
  have h4 := card_sdiff_add_card_inter R selectedTwo
  rw [selectedTwo_card] at h1
  rw [remaining_card]
  omega

lemma matched_five_avoid (B R : Graph) (hcB : ∀ e∈B,e.card=2) (hcR : ∀ e∈R,e.card=2)
    (count:B.card+R.card≤5) (pm:selectedTwo⊆B∪R) (F:E) :
    ∃ T:E,T.card=3 ∧ Good B R T ∧ T≠F := by
  classical
  by_contra bad
  let S := (remaining B R).biUnion badTagged
  have hcov : transversals⊆insert F S := by
    intro T ht
    by_cases h:T=F
    · exact h.symm ▸ mem_insert_self _ _
    · have hnot : ¬Good B R T := fun hg=>bad ⟨T,(mem_filter.mp ht).2.1,hg,h⟩
      by_cases hB : ∀ e∈B,¬e⊆Tᶜ
      · have hR : ¬∀ e∈R,¬e⊆T := fun hh=>hnot ⟨hB,hh⟩
        push_neg at hR
        obtain ⟨e,he,hsub⟩ := hR
        have hm : T∈badRed e := mem_filter.mpr ⟨ht,hsub⟩
        have hn : e∉selectedTwo := by
          intro hsel
          rw [red_matched_none e (selectedTwo_sub_matching hsel)] at hm
          exact not_mem_empty _ hm
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨(false,e),(remaining_mem B R _).mpr (Or.inr ⟨rfl,he,hn⟩),hm⟩)
      · push_neg at hB
        obtain ⟨e,he,hsub⟩ := hB
        have hm : T∈badBlue e := mem_filter.mpr ⟨ht,hsub⟩
        have hn : e∉selectedTwo := by
          intro hsel
          rw [blue_matched_none e (selectedTwo_sub_matching hsel)] at hm
          exact not_mem_empty _ hm
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨(true,e),(remaining_mem B R _).mpr (Or.inl ⟨rfl,he,hn⟩),hm⟩)
  have h1 := card_le_card hcov
  rw [transversals_card] at h1
  have h2 := card_insert_le F S
  have h3 : S.card ≤ (remaining B R).card*2 :=
    card_biUnion_le_card_mul _ _ _ (fun a ha=>badTagged_at_most_two B R hcB hcR a ha)
  have h4 := five_remaining B R count pm
  omega

lemma star_five_red_avoid (B R : Graph) (c:V) (rc:R.card≤2)
    (hcR:∀ e∈R,e.card=2) (sb:∀ e∈B,c∈e) (sr:∀ e∈R,c∈e) (F:E) :
    ∃ T:E,T.card=3 ∧ Good B R T ∧ T≠F := by
  let N := neighbors R c
  have hn := neighbors_card R c hcR sr
  have hnot := center_not_neighbor R c
  let free : E := univ\insert c N
  have hfree : 3≤free.card := by
    dsimp [free]
    rw [card_sdiff (subset_univ _),card_insert_of_not_mem hnot]
    simp only [card_univ,Fintype.card_fin]
    omega
  obtain ⟨Q,hQ,hQc⟩ := exists_subset_card_eq hfree
  have hcQ : c∉Q := by intro h; exact (mem_sdiff.mp (hQ h)).2 (mem_insert_self _ _)
  have hpair (U:E) (hU:U⊆Q) (hUc:U.card=2) : (insert c U).card=3 ∧ Good B R (insert c U) := by
    have hcU : c∉U := fun h=>hcQ (hU h)
    refine ⟨by rw [card_insert_of_not_mem hcU,hUc],?_,?_⟩
    · intro e he hh
      exact (mem_compl.mp (hh (sb e he))) (mem_insert_self _ _)
    · intro e he hh
      obtain ⟨j,hne,rfl⟩ := other_of_card_two e (hcR e he) c (sr e he)
      have hjN : j∈N := mem_biUnion.mpr ⟨{c,j},he,mem_erase.mpr ⟨hne,by simp⟩⟩
      have hjT := hh (by simp : j∈({c,j}:E))
      have hjU : j∈U := by simpa [hne] using hjT
      exact (mem_sdiff.mp (hQ (hU hjU))).2 (mem_insert_of_mem hjN)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<Q.card by omega)
  let U := Q.erase a
  let W := Q.erase b
  have hU : U⊆Q := erase_subset _ _
  have hW : W⊆Q := erase_subset _ _
  have hcU : U.card=2 := by dsimp [U]; rw [card_erase_of_mem ha,hQc]
  have hcW : W.card=2 := by dsimp [W]; rw [card_erase_of_mem hb,hQc]
  have hne : insert c U≠insert c W := by
    intro eq
    have haW : a∈insert c W := mem_insert_of_mem (mem_erase.mpr ⟨hab,ha⟩)
    rw [←eq] at haW
    have hac : a≠c := fun h=>hcQ (h ▸ ha)
    simp [U,hac] at haW
  by_cases h : insert c U=F
  · exact ⟨insert c W,(hpair W hW hcW).1,(hpair W hW hcW).2,fun e=>hne (h.trans e.symm)⟩
  · exact ⟨insert c U,(hpair U hU hcU).1,(hpair U hU hcU).2,h⟩

lemma star_five_avoid (B R : Graph) (c:V) (count:B.card+R.card≤5)
    (hcB : ∀ e∈B,e.card=2) (hcR : ∀ e∈R,e.card=2) (sb:∀ e∈B,c∈e) (sr:∀ e∈R,c∈e) (F:E) :
    ∃ T:E,T.card=3 ∧ Good B R T ∧ T≠F := by
  by_cases h:R.card≤2
  · exact star_five_red_avoid B R c h hcR sb sr F
  · obtain ⟨T,ht,hg,hn⟩ := star_five_red_avoid R B c (by omega) hcB sr sb Fᶜ
    exact ⟨Tᶜ,by rw [card_compl,ht];decide,potential_duality B R T hg,fun eq=>hn (by rw [←eq,compl_compl])⟩

theorem five_edges_avoid (B R : Graph) (hcB : ∀ e∈B,e.card=2) (hcR : ∀ e∈R,e.card=2)
    (count:B.card+R.card=5) (hd:Disjoint B R) (F:E) :
    ∃ T:E,T.card=3 ∧ Good B R T ∧ T≠F := by
  classical
  let G:=B∪R
  have hGc : G.card=5 := by unfold G; rw [card_union_of_disjoint hd,count]
  have htwo (e:E) (he:e∈G) : e.card=2 := (mem_union.mp he).elim (hcB e) (hcR e)
  by_cases he : ∃ e∈G,∃ f∈G,Disjoint e f
  · obtain ⟨e,he,f,hf,hef⟩ := he
    obtain ⟨p,hpe,hpf⟩ := normalize_two_edges e f (htwo e he) (htwo f hf) hef
    have hm (a:E) (ha:a∈G) : a.map p.toEmbedding∈relabel p B∪relabel p R := by
      rcases mem_union.mp ha with h|h
      · exact mem_union_left _ (mem_image_of_mem _ h)
      · exact mem_union_right _ (mem_image_of_mem _ h)
    have hpm : selectedTwo⊆relabel p B∪relabel p R := by
      intro a ha
      simp [selectedTwo] at ha
      rcases ha with rfl|rfl
      · simpa [hpe] using hm e he
      · simpa [hpf] using hm f hf
    have hb' (a:E) (ha:a∈relabel p B) : a.card=2 := by
      unfold relabel at ha
      obtain ⟨e',he',heq⟩ := mem_image.mp ha
      rw [←heq,card_map]; exact hcB _ he'
    have hr' (a:E) (ha:a∈relabel p R) : a.card=2 := by
      unfold relabel at ha
      obtain ⟨e',he',heq⟩ := mem_image.mp ha
      rw [←heq,card_map]; exact hcR _ he'
    have hbound : (relabel p B).card+(relabel p R).card≤5 := by have :=relabel_size p B; have :=relabel_size p R; omega
    obtain ⟨T,ht,hg,hn⟩ := matched_five_avoid _ _ hb' hr' hbound hpm (F.map p.toEmbedding)
    refine ⟨T.map p.symm.toEmbedding,by simpa using ht,relabel_good_back p B R T hg,?_⟩
    intro eq
    apply hn
    rw [←eq,map_map]
    simp
  · push_neg at he
    have hne : G.Nonempty := Finset.card_pos.mp (by rw [hGc];decide)
    rcases intersecting_family G hne htwo he with ⟨c,hs⟩|⟨L,hL,hsub⟩
    · exact star_five_avoid B R c count.le hcB hcR
        (fun e he=>hs e (mem_union_left _ he)) (fun e he=>hs e (mem_union_right _ he)) F
    · have hsub' : G⊆L.powersetCard 2 := fun e he=>mem_powersetCard.mpr ⟨hsub e he,htwo e he⟩
      have hh := card_le_card hsub'
      rw [hGc,Finset.card_powersetCard,hL] at hh
      norm_num at hh
end PubLean02
