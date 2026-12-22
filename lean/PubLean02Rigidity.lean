import PubLean02

/-! Independent extension of PUB-LEAN-02: rigidity at exactly ten edges.
    No modification of the verified original source. -/
namespace PubLean02
open Finset

lemma positive_case_of_missing (d : V → ℚ) (ord : Antitone d) (zero : ∑ i, d i = 0)
    (pos : 0 < d 3 + d 4) (B R : Graph) (h : Compatible d B R)
    (q : E) (hq : q ∈ firstPairs) (hnq : q ∉ B) :
    ∃ T : E, T.card = 3 ∧ Good B R T := by
  obtain ⟨hs,hcard⟩ := firstPairs_subset q hq
  refine ⟨top5 \ q, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff hs, hcard]; decide
  · intro e he hbad
    have hinside := all_blue_inside d ord zero pos B R h e he
    have hsub : e ⊆ q := by
      intro i hi
      have hh := hinside hi
      have hb := hbad hi
      simp at hb
      exact hb hh
    have eq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard,(h.1 e he).1])
    exact hnq (eq ▸ he)
  · intro e he hbad
    obtain ⟨hc,hn⟩ := h.2 e he
    obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hc
    simp [hne] at hn
    have hi : i ∈ top5 := (Finset.mem_sdiff.mp (hbad (by simp))).1
    have hj : j ∈ top5 := (Finset.mem_sdiff.mp (hbad (by simp))).1
    linarith [positive_pair_propagation d ord pos i j hi hj hne]

lemma positive_case_rigidity (d : V → ℚ) (ord : Antitone d) (zero : ∑ i, d i = 0)
    (pos : 0 < d 3 + d 4) (B R : Graph) (h : Compatible d B R)
    (count : B.card + R.card = 10)
    (bad : ¬ ∃ T : E, T.card = 3 ∧ Good B R T) : B = firstPairs ∧ R = ∅ := by
  have sub : firstPairs ⊆ B := by
    intro q hq
    by_contra hnq
    exact bad (positive_case_of_missing d ord zero pos B R h q hq hnq)
  have hcard := Finset.card_le_card sub
  rw [firstPairs_card] at hcard
  have hc : B.card = 10 := by omega
  have hr : R.card = 0 := by omega
  exact ⟨(Finset.eq_of_subset_of_card_le sub (by rw [hc,firstPairs_card])).symm,
    Finset.card_eq_zero.mp hr⟩

lemma relabel_card_eq (p : Equiv.Perm V) (G : Graph) : (relabel p G).card = G.card := by
  unfold relabel
  exact Finset.card_image_of_injective _ (Finset.map_injective p.toEmbedding)

lemma relabel_trans (p q : Equiv.Perm V) (G : Graph) :
    relabel q (relabel p G) = relabel (p.trans q) G := by
  unfold relabel
  rw [Finset.image_image]
  congr 1
  funext e
  simp only [Function.comp_apply,Finset.map_map]
  rfl

lemma relabel_id (G : Graph) : relabel (Equiv.refl V) G = G := by
  unfold relabel
  ext e
  simp

/-- At the threshold ten: exactly one monochromatic complete graph on five vertices,
    up to relabelling and exchanging the two colours. -/
def RigidTen (B R : Graph) : Prop :=
  ∃ p : Equiv.Perm V,
    (relabel p B = firstPairs ∧ relabel p R = ∅) ∨
    (relabel p R = firstPairs ∧ relabel p B = ∅)

lemma ordered_ten_rigidity (d : V → ℚ) (ord : Antitone d) (zero : ∑ i, d i = 0)
    (B R : Graph) (h : Compatible d B R) (count : B.card + R.card = 10)
    (bad : ¬ ∃ T : E, T.card = 3 ∧ Good B R T) : RigidTen B R := by
  have hg : ¬ Good B R top3 := fun ht => bad ⟨top3,by decide,ht⟩
  by_cases hb : ∀ e ∈ B, ¬ e ⊆ top3ᶜ
  · have hr : ¬ ∀ e ∈ R, ¬ e ⊆ top3 := fun hr => hg ⟨hb,hr⟩
    push_neg at hr
    obtain ⟨e,he,hsub⟩ := hr
    let p : Equiv.Perm V := Fin.revPerm
    let d' : V → ℚ := fun i => -d (p.symm i)
    have hc : Compatible d' (relabel p R) (relabel p B) :=
      relabel_compatible p (fun i => -d i) R B (potential_duality_compatible d B R h)
    have ord' : Antitone d' := by
      intro i j hij
      simp [d',p]
      exact ord (Fin.rev_le_rev.mpr hij)
    have zero' : ∑ i, d' i = 0 := by
      dsimp [d']
      rw [Finset.sum_neg_distrib]
      have hsum : ∑ i, d (p.symm i) = ∑ i, d i := Equiv.sum_comp p.symm d
      rw [hsum,zero,neg_zero]
    have hem : e.map p.toEmbedding ∈ relabel p R := Finset.mem_image_of_mem _ he
    have hm : top3.map p.toEmbedding = top3ᶜ := by decide
    have hs : e.map p.toEmbedding ⊆ top3ᶜ := hm ▸ (Finset.map_subset_map.mpr hsub : e.map p.toEmbedding ⊆ top3.map p.toEmbedding)
    have hh := hc.1 _ hem
    have pos := positive_from_missed_blue d' ord' _ hh.1 hs hh.2
    have count' : (relabel p R).card + (relabel p B).card = 10 := by
      rw [relabel_card_eq,relabel_card_eq]; omega
    have bad' : ¬ ∃ T : E, T.card = 3 ∧ Good (relabel p R) (relabel p B) T := by
      rintro ⟨T,ht,hg'⟩
      apply bad
      refine ⟨(T.map p.symm.toEmbedding)ᶜ,?_,potential_duality B R _ (relabel_good_back p R B T hg')⟩
      rw [Finset.card_compl,Finset.card_map,ht]; decide
    exact ⟨p,Or.inr (positive_case_rigidity d' ord' zero' pos _ _ hc count' bad')⟩
  · push_neg at hb
    obtain ⟨e,he,hs⟩ := hb
    have hh := h.1 e he
    have hrig := positive_case_rigidity d ord zero (positive_from_missed_blue d ord e hh.1 hs hh.2) B R h count bad
    exact ⟨Equiv.refl _,Or.inl (by simpa only [relabel_id] using hrig)⟩

/-- Universal rational rigidity theorem, with no hypothesis of sorted potentials. -/
theorem potential_ten_rigidity (d : V → ℚ) (zero : ∑ i, d i = 0)
    (B R : Graph) (h : Compatible d B R) (count : B.card + R.card = 10)
    (bad : ¬ ∃ T : E, T.card = 3 ∧ Good B R T) : RigidTen B R := by
  let p : Equiv.Perm V := Tuple.sort (fun i : V => -d i)
  let d' : V → ℚ := fun i => d (p i)
  have ord' : Antitone d' := by
    intro i j hij
    have hh := Tuple.monotone_sort (fun i : V => -d i) hij
    change -d (p i) ≤ -d (p j) at hh
    exact neg_le_neg_iff.mp hh
  have zero' : ∑ i, d' i = 0 := by
    dsimp [d']; rw [Equiv.sum_comp p d,zero]
  have hc : Compatible d' (relabel p.symm B) (relabel p.symm R) := by
    simpa [d'] using relabel_compatible p.symm d B R h
  have count' : (relabel p.symm B).card + (relabel p.symm R).card = 10 := by
    simpa only [relabel_card_eq] using count
  have bad' : ¬ ∃ T : E, T.card = 3 ∧ Good (relabel p.symm B) (relabel p.symm R) T := by
    rintro ⟨T,ht,hg⟩
    exact bad ⟨T.map p.symm.symm.toEmbedding, by simpa using ht, relabel_good_back p.symm B R T hg⟩
  obtain ⟨q,hq⟩ := ordered_ten_rigidity d' ord' zero' _ _ hc count' bad'
  exact ⟨p.symm.trans q,by simpa only [relabel_trans] using hq⟩

lemma relabel_good_forward (p : Equiv.Perm V) (B R : Graph) (T : E)
    (h : Good B R T) : Good (relabel p B) (relabel p R) (T.map p.toEmbedding) := by
  have h' : Good (relabel p.symm (relabel p B)) (relabel p.symm (relabel p R)) T := by
    simpa [relabel_trans,relabel_id] using h
  exact relabel_good_back p.symm (relabel p B) (relabel p R) T h'

/-- The converse does not require the potential hypotheses, since both
    monochromatic canonical obstructions exclude every triplet. -/
theorem rigidTen_no_triplet (B R : Graph) (rig : RigidTen B R) :
    ¬ ∃ T : E, T.card = 3 ∧ Good B R T := by
  rintro ⟨T,ht,hg⟩
  obtain ⟨p,hp|hp⟩ := rig
  · have hh := relabel_good_forward p B R T hg
    rw [hp.1,hp.2] at hh
    exact potential_bound_sharp.2.2.2 ⟨T.map p.toEmbedding,by simpa using ht,hh⟩
  · have hh := relabel_good_forward p B R T hg
    rw [hp.1,hp.2] at hh
    have hd := potential_duality firstPairs ∅ _ hh
    apply potential_bound_sharp.2.2.2
    refine ⟨(T.map p.toEmbedding)ᶜ,?_,hd⟩
    rw [Finset.card_compl,Finset.card_map,ht]; decide

/-- Exact classification at ten compatible constraints, including the converse. -/
theorem potential_ten_iff (d : V → ℚ) (zero : ∑ i, d i = 0)
    (B R : Graph) (h : Compatible d B R) (count : B.card + R.card = 10) :
    (¬ ∃ T : E, T.card = 3 ∧ Good B R T) ↔ RigidTen B R :=
  ⟨potential_ten_rigidity d zero B R h count, rigidTen_no_triplet B R⟩

end PubLean02

#print axioms PubLean02.positive_case_of_missing
#print axioms PubLean02.positive_case_rigidity
#print axioms PubLean02.relabel_card_eq
#print axioms PubLean02.relabel_trans
#print axioms PubLean02.relabel_id
#print axioms PubLean02.ordered_ten_rigidity
#print axioms PubLean02.potential_ten_rigidity
#print axioms PubLean02.relabel_good_forward
#print axioms PubLean02.rigidTen_no_triplet
#print axioms PubLean02.potential_ten_iff
#check PubLean02.RigidTen
#check PubLean02.potential_ten_iff
