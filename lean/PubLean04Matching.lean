import PubLean02

/-! PUB-LEAN-04A phase 1: a perfect matching rules out a six-edge
    obstruction. Only the local eight transversal counts use kernel decide. -/
namespace PubLean02
open Finset

def canonicalMatching : Graph := {{0,1},{2,3},{4,5}}
def transversals : Finset E := univ.filter (fun T => T.card = 3 ∧ ∀ e ∈ canonicalMatching, (e ∩ T).card = 1)
def badBlue (e : E) : Finset E := transversals.filter (fun T => e ⊆ Tᶜ)
def badRed (e : E) : Finset E := transversals.filter (fun T => e ⊆ T)

lemma canonical_matching_card : canonicalMatching.card = 3 := by decide
lemma transversals_card : transversals.card = 8 := by decide
lemma blue_at_most_two : ∀ e : E, e.card = 2 → (badBlue e).card ≤ 2 := by decide
lemma red_at_most_two : ∀ e : E, e.card = 2 → (badRed e).card ≤ 2 := by decide
lemma blue_matched_none : ∀ e ∈ canonicalMatching, badBlue e = ∅ := by decide
lemma red_matched_none : ∀ e ∈ canonicalMatching, badRed e = ∅ := by decide

/-- The matching consumes at least three coloured constraints. -/
lemma other_edges_budget (B R : Graph) (count : B.card + R.card ≤ 6)
    (pm : canonicalMatching ⊆ B ∪ R) :
    (B \ canonicalMatching).card + (R \ canonicalMatching).card ≤ 3 := by
  have sub : canonicalMatching ⊆ (B ∩ canonicalMatching) ∪ (R ∩ canonicalMatching) := by
    intro e he
    rcases Finset.mem_union.mp (pm he) with hB|hR
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hR,he⟩)
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (B ∩ canonicalMatching) (R ∩ canonicalMatching)
  have h3 := Finset.card_sdiff_add_card_inter B canonicalMatching
  have h4 := Finset.card_sdiff_add_card_inter R canonicalMatching
  rw [canonical_matching_card] at h1
  omega

/-- If all three pairs of a canonical perfect matching are present, two
constraints of the matching may share a support, but the result still holds. -/
theorem canonical_matching_rounding (B R : Graph)
    (hcB : ∀ e ∈ B, e.card = 2) (hcR : ∀ e ∈ R, e.card = 2)
    (count : B.card + R.card ≤ 6) (pm : canonicalMatching ⊆ B ∪ R) :
    ∃ T : E, T.card = 3 ∧ Good B R T := by
  by_contra bad
  let restB := B \ canonicalMatching
  let restR := R \ canonicalMatching
  have hcover : transversals ⊆ restB.biUnion badBlue ∪ restR.biUnion badRed := by
    intro T ht
    have ht3 : T.card = 3 := (Finset.mem_filter.mp ht).2.1
    have hg : ¬ Good B R T := fun h => bad ⟨T,ht3,h⟩
    by_cases hB : ∀ e ∈ B, ¬ e ⊆ Tᶜ
    · have hR : ¬ ∀ e ∈ R, ¬ e ⊆ T := fun h => hg ⟨hB,h⟩
      push_neg at hR
      obtain ⟨e,he,hsub⟩ := hR
      have hm : T ∈ badRed e := Finset.mem_filter.mpr ⟨ht,hsub⟩
      have hn : e ∉ canonicalMatching := by
        intro h
        rw [red_matched_none e h] at hm
        exact Finset.not_mem_empty _ hm
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hn⟩,hm⟩)
    · push_neg at hB
      obtain ⟨e,he,hsub⟩ := hB
      have hm : T ∈ badBlue e := Finset.mem_filter.mpr ⟨ht,hsub⟩
      have hn : e ∉ canonicalMatching := by
        intro h
        rw [blue_matched_none e h] at hm
        exact Finset.not_mem_empty _ hm
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,hn⟩,hm⟩)
  have h1 := Finset.card_le_card hcover
  rw [transversals_card] at h1
  have h2 := Finset.card_union_le (restB.biUnion badBlue) (restR.biUnion badRed)
  have hb : (restB.biUnion badBlue).card ≤ restB.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e he => blue_at_most_two e (hcB e (Finset.mem_sdiff.mp he).1))
  have hr : (restR.biUnion badRed).card ≤ restR.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun e he => red_at_most_two e (hcR e (Finset.mem_sdiff.mp he).1))
  have hbudget : restB.card + restR.card ≤ 3 := other_edges_budget B R count pm
  omega

/-- Perfect matching expressed through a permutation to the three canonical
pairs. This condition is invariant under renaming vertices. -/
def HasPerfectMatching (B R : Graph) : Prop :=
  ∃ p : Equiv.Perm V, canonicalMatching ⊆ relabel p B ∪ relabel p R

theorem perfect_matching_rounding (B R : Graph)
    (hcB : ∀ e ∈ B, e.card = 2) (hcR : ∀ e ∈ R, e.card = 2)
    (count : B.card + R.card ≤ 6) (pm : HasPerfectMatching B R) :
    ∃ T : E, T.card = 3 ∧ Good B R T := by
  obtain ⟨p,hp⟩ := pm
  have cardB : ∀ e ∈ relabel p B, e.card = 2 := by
    intro e he
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    simpa using hcB e' he'
  have cardR : ∀ e ∈ relabel p R, e.card = 2 := by
    intro e he
    obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    simpa using hcR e' he'
  have bound : (relabel p B).card + (relabel p R).card ≤ 6 := by
    have := relabel_size p B
    have := relabel_size p R
    omega
  obtain ⟨T,ht,hg⟩ := canonical_matching_rounding _ _ cardB cardR bound hp
  exact ⟨T.map p.symm.toEmbedding,by simpa using ht,relabel_good_back p B R T hg⟩

end PubLean02

/- Axiomatic dependency audit. -/
#print axioms PubLean02.canonical_matching_card
#print axioms PubLean02.transversals_card
#print axioms PubLean02.blue_at_most_two
#print axioms PubLean02.red_at_most_two
#print axioms PubLean02.blue_matched_none
#print axioms PubLean02.red_matched_none
#print axioms PubLean02.other_edges_budget
#print axioms PubLean02.canonical_matching_rounding
#print axioms PubLean02.perfect_matching_rounding
#check PubLean02.perfect_matching_rounding
