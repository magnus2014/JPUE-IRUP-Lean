import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! PUB-LEAN-02: exact nine-edge potential rounding theorem over ℚ.
    Edge = a two-element Finset of Fin 6 (enforced by Compatible).
    Good B R T means all blue edges meet T and no red edge is a subset of T.
    The theorem covers arbitrary potential order; Tuple.sort supplies the permutation.
    Mathlib is pinned to v4.19.0; the source uses no axiomatic placeholders. -/
namespace PubLean02
open Finset
abbrev V := Fin 6
abbrev E := Finset V
abbrev Graph := Finset E

def Good (B R : Graph) (T : Finset V) : Prop :=
  (∀ e ∈ B, ¬ e ⊆ Tᶜ) ∧ (∀ e ∈ R, ¬ e ⊆ T)

def Compatible (d : V → ℚ) (B R : Graph) : Prop :=
  (∀ e ∈ B, e.card = 2 ∧ 0 < ∑ i ∈ e, d i) ∧
  (∀ e ∈ R, e.card = 2 ∧ (∑ i ∈ e, d i) < 0)

def top3 : E := {0,1,2}
def top5 : E := {0,1,2,3,4}
def firstPairs : Graph := {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}

lemma firstPairs_card : firstPairs.card = 10 := by decide
lemma firstPairs_subset (e : E) (he : e ∈ firstPairs) : e ⊆ top5 ∧ e.card = 2 := by
  simp [firstPairs] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma positive_pair_propagation (d : V → ℚ) (ord : Antitone d) (pos : 0 < d 3 + d 4)
    (i j : V) (hi : i ∈ top5) (hj : j ∈ top5) (hne : i ≠ j) : 0 < d i + d j := by
  have o01 := ord (show (0:V) ≤ 1 by decide)
  have o12 := ord (show (1:V) ≤ 2 by decide)
  have o23 := ord (show (2:V) ≤ 3 by decide)
  have o34 := ord (show (3:V) ≤ 4 by decide)
  fin_cases i <;> fin_cases j <;> simp [top5] at hi hj hne ⊢ <;> linarith

lemma negative_last_vertex (d : V → ℚ) (ord : Antitone d)
    (zero : ∑ i, d i = 0) (pos : 0 < d 3 + d 4) (i : V) (hi : i ∈ top5) : d i + d 5 < 0 := by
  have o01 := ord (show (0:V) ≤ 1 by decide)
  have o12 := ord (show (1:V) ≤ 2 by decide)
  have o23 := ord (show (2:V) ≤ 3 by decide)
  have o34 := ord (show (3:V) ≤ 4 by decide)
  simp [Fin.sum_univ_succ] at zero
  fin_cases i <;> simp [top5] at hi ⊢ <;> linarith

lemma missing_blue_pair (B : Graph) (h : B.card ≤ 9) : ∃ e ∈ firstPairs, e ∉ B := by
  by_contra! hcon
  have hc := Finset.card_le_card (show firstPairs ⊆ B from hcon)
  rw [firstPairs_card] at hc
  omega

lemma positive_from_missed_blue (d : V → ℚ) (ord : Antitone d)
    (e : E) (hcard : e.card = 2) (he : e ⊆ top3ᶜ) (hpos : 0 < ∑ i ∈ e, d i) :
    0 < d 3 + d 4 := by
  obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hcard
  simp [hne] at hpos
  have hi : i ∈ top3ᶜ := he (by simp)
  have hj : j ∈ top3ᶜ := he (by simp)
  have o34 := ord (show (3:V) ≤ 4 by decide)
  have o45 := ord (show (4:V) ≤ 5 by decide)
  fin_cases i <;> fin_cases j <;> simp [top3] at hi hj hne hpos ⊢ <;> linarith

lemma all_blue_inside (d : V → ℚ) (ord : Antitone d) (zero : ∑ i, d i = 0)
    (pos : 0 < d 3 + d 4) (B R : Graph) (h : Compatible d B R) : ∀ e ∈ B, e ⊆ top5 := by
  intro e he
  obtain ⟨hc,hp⟩ := h.1 e he
  obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hc
  simp [hne] at hp
  intro k hk
  simp at hk
  rcases hk with hk|hk
  · subst k
    by_contra hh
    have hi : i = 5 := by fin_cases i <;> simp [top5] at hh ⊢
    subst i
    have hj : j ∈ top5 := by fin_cases j <;> simp [top5] at hne ⊢
    have hn := negative_last_vertex d ord zero pos j hj
    linarith
  · subst k
    by_contra hh
    have hj : j = 5 := by fin_cases j <;> simp [top5] at hh ⊢
    subst j
    have hi : i ∈ top5 := by fin_cases i <;> simp [top5] at hne ⊢
    have hn := negative_last_vertex d ord zero pos i hi
    linarith

lemma positive_case (d : V → ℚ) (ord : Antitone d) (zero : ∑ i, d i = 0)
    (pos : 0 < d 3 + d 4) (B R : Graph) (h : Compatible d B R) (bound : B.card ≤ 9) :
    ∃ T : E, T.card = 3 ∧ Good B R T := by
  obtain ⟨q,hq,hnq⟩ := missing_blue_pair B bound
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

-- Relabelling preserves compatibility, and a solution pulls back.
def relabel (p : Equiv.Perm V) (G : Graph) : Graph := G.image (Finset.map p.toEmbedding)

lemma relabel_compatible (p : Equiv.Perm V) (d : V → ℚ) (B R : Graph)
    (h : Compatible d B R) : Compatible (fun i => d (p.symm i)) (relabel p B) (relabel p R) := by
  constructor
  · intro e he
    obtain ⟨e0,he0,rfl⟩ := Finset.mem_image.mp he
    simpa [Finset.sum_map] using h.1 e0 he0
  · intro e he
    obtain ⟨e0,he0,rfl⟩ := Finset.mem_image.mp he
    simpa [Finset.sum_map] using h.2 e0 he0

lemma relabel_size (p : Equiv.Perm V) (G : Graph) : (relabel p G).card ≤ G.card := Finset.card_image_le

lemma relabel_good_back (p : Equiv.Perm V) (B R : Graph) (T : E)
    (h : Good (relabel p B) (relabel p R) T) : Good B R (T.map p.symm.toEmbedding) := by
  constructor
  · intro e he hb
    apply h.1 (e.map p.toEmbedding) (Finset.mem_image_of_mem _ he)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hb' := hb hj
    simp only [Finset.mem_compl] at hb' ⊢
    intro ht
    apply hb'
    exact Finset.mem_map.mpr ⟨p j,ht,by simp⟩
  · intro e he hb
    apply h.2 (e.map p.toEmbedding) (Finset.mem_image_of_mem _ he)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k,hk,hkj⟩ := Finset.mem_map.mp (hb hj)
    have heq : p j = k := by rw [← hkj]; simp
    change p j ∈ T
    rwa [heq]

lemma potential_duality_compatible (d : V → ℚ) (B R : Graph) (h : Compatible d B R) :
    Compatible (fun i => -d i) R B := by
  constructor
  · intro e he
    obtain ⟨hc,hn⟩ := h.2 e he
    exact ⟨hc, by simpa using neg_pos.mpr hn⟩
  · intro e he
    obtain ⟨hc,hp⟩ := h.1 e he
    exact ⟨hc, by simpa using neg_neg_of_pos hp⟩

lemma potential_duality (B R : Graph) (T : E) (h : Good R B T) : Good B R Tᶜ := by
  simpa [Good] using And.symm h

-- The sorted case, retaining the exact threshold nine.
theorem ordered_potential_rounding (d : V → ℚ) (ord : Antitone d)
    (zero : ∑ i, d i = 0) (B R : Graph) (h : Compatible d B R)
    (bound : B.card + R.card ≤ 9) : ∃ T : E, T.card = 3 ∧ Good B R T := by
  by_cases hg : Good B R top3
  · exact ⟨top3,by decide,hg⟩
  · by_cases hb : ∀ e ∈ B, ¬ e ⊆ top3ᶜ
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
      obtain ⟨T,ht,hg'⟩ := positive_case d' ord' zero' pos _ _ hc (by have := relabel_size p R; omega)
      refine ⟨(T.map p.symm.toEmbedding)ᶜ,?_,potential_duality B R _ (relabel_good_back p R B T hg')⟩
      rw [Finset.card_compl,Finset.card_map,ht]; decide
    · push_neg at hb
      obtain ⟨e,he,hs⟩ := hb
      have hh := h.1 e he
      exact positive_case d ord zero (positive_from_missed_blue d ord e hh.1 hs hh.2) B R h (by omega)

-- Universal rational statement: remove the sorting hypothesis by a permutation.
theorem potential_rounding (d : V → ℚ) (zero : ∑ i, d i = 0)
    (B R : Graph) (h : Compatible d B R) (bound : B.card + R.card ≤ 9) :
    ∃ T : E, T.card = 3 ∧ Good B R T := by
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
  have hb : (relabel p.symm B).card + (relabel p.symm R).card ≤ 9 := by
    have := relabel_size p.symm B
    have := relabel_size p.symm R
    omega
  obtain ⟨T,ht,hg⟩ := ordered_potential_rounding d' ord' zero' _ _ hc hb
  exact ⟨T.map p.symm.symm.toEmbedding, by simpa using ht, relabel_good_back p.symm B R T hg⟩

-- The ten-edge counterexample, on the same formal definitions.
def sharpPotential (i : V) : ℚ := if i.val = 5 then -5 else 1

theorem potential_bound_sharp :
    (∑ i, sharpPotential i = 0) ∧ Compatible sharpPotential firstPairs ∅ ∧
    firstPairs.card + (∅ : Graph).card = 10 ∧
    ¬ ∃ T : E, T.card = 3 ∧ Good firstPairs ∅ T := by
  refine ⟨?_,?_,by decide,?_⟩
  · norm_num [sharpPotential,Fin.sum_univ_succ,Fin.succ]
  · constructor
    · intro e he
      obtain ⟨hs,hcard⟩ := firstPairs_subset e he
      refine ⟨hcard,?_⟩
      obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hcard
      have hi : i ∈ top5 := hs (by simp)
      have hj : j ∈ top5 := hs (by simp)
      have hv : ∀ i ∈ top5, sharpPotential i = 1 := by
        intro i hi
        fin_cases i <;> simp [top5] at hi <;> norm_num [sharpPotential]
      rw [Finset.sum_pair hne,hv i hi,hv j hj]
      norm_num
    · simp
  · rintro ⟨T,ht,hg⟩
    have hsize := Finset.card_sdiff_add_card_inter top5 T
    have hle := Finset.card_le_card (Finset.inter_subset_right : top5 ∩ T ⊆ T)
    have ht5 : top5.card = 5 := by decide
    have hn : 1 < (top5 \ T).card := by omega
    obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp hn
    have hip := (Finset.mem_sdiff.mp hi).1
    have hjp := (Finset.mem_sdiff.mp hj).1
    have hpair : {i,j} ∈ firstPairs := by
      fin_cases i <;> fin_cases j <;> simp [top5] at hip hjp hne <;> decide
    apply hg.1 _ hpair
    intro k hk
    simp at hk
    rcases hk with rfl|rfl
    · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2

end PubLean02

/- Dependency audit: all publicly stated lemmas/theorems in this file. -/
#print axioms PubLean02.firstPairs_card
#print axioms PubLean02.firstPairs_subset
#print axioms PubLean02.positive_pair_propagation
#print axioms PubLean02.negative_last_vertex
#print axioms PubLean02.missing_blue_pair
#print axioms PubLean02.positive_from_missed_blue
#print axioms PubLean02.all_blue_inside
#print axioms PubLean02.positive_case
#print axioms PubLean02.relabel_compatible
#print axioms PubLean02.relabel_size
#print axioms PubLean02.relabel_good_back
#print axioms PubLean02.potential_duality_compatible
#print axioms PubLean02.potential_duality
#print axioms PubLean02.ordered_potential_rounding
#print axioms PubLean02.potential_rounding
#print axioms PubLean02.potential_bound_sharp
#check PubLean02.potential_rounding
#check PubLean02.potential_bound_sharp
