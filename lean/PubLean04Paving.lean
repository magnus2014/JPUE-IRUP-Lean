import PubLean04Matching

/-! PUB-LEAN-04A phase 2: four disjoint dominoes must cover the eight
transversals of two selected matching edges. -/
namespace PubLean02
open Finset
abbrev Colored := Bool × E

def selectedTwo : Graph := {{0,1},{2,3}}
def remaining (B R : Graph) : Finset Colored :=
  ((B \ selectedTwo).image (fun e => (true,e))) ∪ ((R \ selectedTwo).image (fun e => (false,e)))
def badTagged (a : Colored) : Finset E := if a.1 then badBlue a.2 else badRed a.2

lemma selectedTwo_card : selectedTwo.card = 2 := by decide
lemma selectedTwo_sub_matching : selectedTwo ⊆ canonicalMatching := by decide

lemma remaining_mem (B R : Graph) (a : Colored) : a ∈ remaining B R ↔
    (a.1 = true ∧ a.2 ∈ B ∧ a.2 ∉ selectedTwo) ∨
    (a.1 = false ∧ a.2 ∈ R ∧ a.2 ∉ selectedTwo) := by
  rcases a with ⟨col,e⟩
  cases col <;> simp [remaining,Finset.mem_image,Finset.mem_sdiff]

lemma remaining_card (B R : Graph) : (remaining B R).card =
    (B \ selectedTwo).card + (R \ selectedTwo).card := by
  unfold remaining
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective,Finset.card_image_of_injective]
    all_goals intro a b h; exact (Prod.mk.inj h).2
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp hb
    simp at eq

lemma remaining_budget (B R : Graph) (count : B.card + R.card ≤ 6)
    (pm : selectedTwo ⊆ B ∪ R) : (remaining B R).card ≤ 4 := by
  have sub : selectedTwo ⊆ (B ∩ selectedTwo) ∪ (R ∩ selectedTwo) := by
    intro e he
    rcases Finset.mem_union.mp (pm he) with hB|hR
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hR,he⟩)
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le (B ∩ selectedTwo) (R ∩ selectedTwo)
  have h3 := Finset.card_sdiff_add_card_inter B selectedTwo
  have h4 := Finset.card_sdiff_add_card_inter R selectedTwo
  rw [selectedTwo_card] at h1
  rw [remaining_card]
  omega

lemma badTagged_at_most_two (B R : Graph) (hcB : ∀ e ∈ B, e.card = 2)
    (hcR : ∀ e ∈ R, e.card = 2) (a : Colored) (ha : a ∈ remaining B R) :
    (badTagged a).card ≤ 2 := by
  rcases (remaining_mem B R a).mp ha with ⟨hb,he,_⟩|⟨hb,he,_⟩
  · simpa [badTagged,hb] using blue_at_most_two a.2 (hcB _ he)
  · simpa [badTagged,hb] using red_at_most_two a.2 (hcR _ he)

lemma badTagged_subset (a : Colored) : badTagged a ⊆ transversals := by
  by_cases h : a.1
  · simp [badTagged,h,badBlue]
  · simp [badTagged,h,badRed]

lemma transversal_cover (B R : Graph) (bad : ¬∃ T : E, T.card = 3 ∧ Good B R T) :
    transversals ⊆ (remaining B R).biUnion badTagged := by
  intro T ht
  have ht3 : T.card = 3 := (Finset.mem_filter.mp ht).2.1
  have hg : ¬ Good B R T := fun h => bad ⟨T,ht3,h⟩
  by_cases hB : ∀ e ∈ B, ¬ e ⊆ Tᶜ
  · have hR : ¬ ∀ e ∈ R, ¬ e ⊆ T := fun h => hg ⟨hB,h⟩
    push_neg at hR
    obtain ⟨e,he,hsub⟩ := hR
    have hm : T ∈ badRed e := Finset.mem_filter.mpr ⟨ht,hsub⟩
    have hn : e ∉ selectedTwo := by
      intro h
      rw [red_matched_none e (selectedTwo_sub_matching h)] at hm
      exact Finset.not_mem_empty _ hm
    refine Finset.mem_biUnion.mpr ⟨(false,e),?_,?_⟩
    · exact (remaining_mem B R _).mpr (Or.inr ⟨rfl,he,hn⟩)
    · exact hm
  · push_neg at hB
    obtain ⟨e,he,hsub⟩ := hB
    have hm : T ∈ badBlue e := Finset.mem_filter.mpr ⟨ht,hsub⟩
    have hn : e ∉ selectedTwo := by
      intro h
      rw [blue_matched_none e (selectedTwo_sub_matching h)] at hm
      exact Finset.not_mem_empty _ hm
    refine Finset.mem_biUnion.mpr ⟨(true,e),?_,?_⟩
    · exact (remaining_mem B R _).mpr (Or.inl ⟨rfl,he,hn⟩)
    · exact hm

/-- With two selected disjoint edges and six constraints, the remaining
four constraints give a disjoint cover of all eight transversals, each by
a two-element forbidden set. This is the paving condition. -/
theorem four_domino_paving (B R : Graph)
    (hcB : ∀ e ∈ B, e.card = 2) (hcR : ∀ e ∈ R, e.card = 2)
    (count : B.card + R.card ≤ 6) (pm : selectedTwo ⊆ B ∪ R)
    (bad : ¬∃ T : E, T.card = 3 ∧ Good B R T) :
    (remaining B R).card = 4 ∧
    (∀ a ∈ remaining B R, (badTagged a).card = 2) ∧
    (∀ a ∈ remaining B R, ∀ b ∈ remaining B R, a ≠ b → Disjoint (badTagged a) (badTagged b)) ∧
    (remaining B R).biUnion badTagged = transversals := by
  let rest := remaining B R
  have hcover : transversals ⊆ rest.biUnion badTagged := transversal_cover B R bad
  have hsub : rest.biUnion badTagged ⊆ transversals := by
    intro T ht
    obtain ⟨a,ha,hT⟩ := Finset.mem_biUnion.mp ht
    exact badTagged_subset a hT
  have heq : rest.biUnion badTagged = transversals := Finset.Subset.antisymm hsub hcover
  have hbudget : rest.card ≤ 4 := remaining_budget B R count pm
  have hmax : ∀ a ∈ rest, (badTagged a).card ≤ 2 := badTagged_at_most_two B R hcB hcR
  have hsum := Finset.card_biUnion_le_card_mul rest badTagged 2 hmax
  rw [heq,transversals_card] at hsum
  have hrest : rest.card = 4 := by omega
  have hexact : ∀ a ∈ rest, (badTagged a).card = 2 := by
    intro a ha
    have hle := hmax a ha
    by_contra hn
    have herase : (rest.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha,hrest]
    have hremaining := Finset.card_biUnion_le_card_mul (rest.erase a) badTagged 2
      (fun b hb => hmax b (Finset.mem_erase.mp hb).2)
    rw [herase] at hremaining
    have hcover' : transversals ⊆ badTagged a ∪ (rest.erase a).biUnion badTagged := by
      intro T hT
      obtain ⟨b,hb,hTb⟩ := Finset.mem_biUnion.mp (hcover hT)
      by_cases eq : b = a
      · subst b; exact Finset.mem_union_left _ hTb
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨eq,hb⟩,hTb⟩)
    have hca := Finset.card_le_card hcover'
    rw [transversals_card] at hca
    have hcu := Finset.card_union_le (badTagged a) ((rest.erase a).biUnion badTagged)
    omega
  refine ⟨hrest,hexact,?_,heq⟩
  intro a ha b hb hne
  by_contra hn
  have hnonempty : (badTagged a ∩ badTagged b).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.disjoint_iff_inter_eq_empty] using hn)
  have hpos : 0 < (badTagged a ∩ badTagged b).card := Finset.card_pos.mpr hnonempty
  have hcu := Finset.card_union_add_card_inter (badTagged a) (badTagged b)
  rw [hexact a ha,hexact b hb] at hcu
  have hmem : b ∈ rest.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne,hb⟩
  have herase : ((rest.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem ha,hrest]
  have hremaining := Finset.card_biUnion_le_card_mul ((rest.erase a).erase b) badTagged 2
    (fun c hc => hmax c (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2)
  rw [herase] at hremaining
  have hcover' : transversals ⊆ (badTagged a ∪ badTagged b) ∪ ((rest.erase a).erase b).biUnion badTagged := by
    intro T hT
    obtain ⟨c,hc,hTc⟩ := Finset.mem_biUnion.mp (hcover hT)
    by_cases eq1 : c = a
    · subst c; exact Finset.mem_union_left _ (Finset.mem_union_left _ hTc)
    · by_cases eq2 : c = b
      · subst c; exact Finset.mem_union_left _ (Finset.mem_union_right _ hTc)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_erase.mpr ⟨eq2,Finset.mem_erase.mpr ⟨eq1,hc⟩⟩,hTc⟩)
  have hca := Finset.card_le_card hcover'
  rw [transversals_card] at hca
  have hcu2 := Finset.card_union_le (badTagged a ∪ badTagged b) (((rest.erase a).erase b).biUnion badTagged)
  omega

/- A two-element forbidden set is a domino: its transversals differ by
exchanging exactly one selected vertex (one coordinate of the cube). -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma badTagged_two_diff : ∀ a : Colored, a.2.card = 2 → (badTagged a).card = 2 →
    ∀ T ∈ badTagged a, ∀ U ∈ badTagged a, T ≠ U → (T \ U).card = 1 ∧ (U \ T).card = 1 := by decide

lemma badTagged_two_is_domino (a : Colored) (he : a.2.card = 2) (hc : (badTagged a).card = 2) :
    ∃ T U : E, badTagged a = {T,U} ∧ T ≠ U ∧ (T \ U).card = 1 ∧ (U \ T).card = 1 := by
  obtain ⟨T,U,hne,heq⟩ := Finset.card_eq_two.mp hc
  have ht : T ∈ badTagged a := by rw [heq]; simp
  have hu : U ∈ badTagged a := by rw [heq]; simp
  exact ⟨T,U,heq,hne,badTagged_two_diff a he hc T ht U hu hne⟩

end PubLean02

/- Axiomatic dependency audit. -/
#print axioms PubLean02.selectedTwo_card
#print axioms PubLean02.selectedTwo_sub_matching
#print axioms PubLean02.remaining_mem
#print axioms PubLean02.remaining_card
#print axioms PubLean02.remaining_budget
#print axioms PubLean02.badTagged_at_most_two
#print axioms PubLean02.badTagged_subset
#print axioms PubLean02.transversal_cover
#print axioms PubLean02.four_domino_paving
#print axioms PubLean02.badTagged_two_diff
#print axioms PubLean02.badTagged_two_is_domino
#check PubLean02.four_domino_paving
